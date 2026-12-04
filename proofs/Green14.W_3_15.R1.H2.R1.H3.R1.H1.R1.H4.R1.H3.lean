import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1.H3`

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

def rootR112 : Nat := 0x11800000000000000000000000000
def rootB112 : Nat := 0x200000000000000000000000002e020000000000000000000000000

lemma r_bits112 : ∀ x : Fin 218, Bit rootR112 x.val → x.val = 108 ∨ x.val = 112 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits112 : ∀ x : Fin 218, Bit rootB112 x.val → (108 < x.val ∧ x.val < 112) ∨ x.val = 217 ∨ x.val ∈ ([101, 113] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed112 : ClosedState 218 (rootR112, rootB112) :=
(br 121
(br 98
(br 123
(br 124
(k 7 11 0x26c5794e29e7ac720e84d14638c326e6ea11414e8bd9289b1513ba7f238e823a859bcd5230de15a851b66a2b64725848ad5061628295a74ad13937a471d4948f8de47cf626ab04ecd54e15b25838a72b45594a56c9626f1)
(br 94
(k 7 12 0x578a5a054e7b15a5793e4dc1c2bd36119639ed4f232124051622211e40d3b4d8c895a069d919ed4ec91238984d6aa9fa148b44e2248c9fc4e1230ca72948488553c8c44d4a8b8c92d2328da3e32489a2e7e7b11d4e92a4683b94e37c750b231194b516a580842c05110db3f10a4ac8c45a964aab)
(br 99
(k 7 11 0x29d1115f09060c6d3e22c9f294a321220d16af0a5459232472b3da9d1b19236265461bca520e1b54b1945a8429525898af14a234f6a78c8a788bc484a221b429d0a9d8c9132330926e91c467a284a7143090f64494a8b0a580a22999682666a8884cc06467b13241a26898e891a5a4a9ec958f14a9b485a964aab)
(k 7 12 0x41c6489fcf52555c240de7d83841d6a818e8c118281294ff8c8c13fe1242484a222746d80aac44426e6d4dc067e60ad416a6d88bc416affa6861cdca79888520d83199aa7c22c45ad4a528c2347b40a9c5c94ec31334de220fab526ea7a6a7e32232a30d23da9c4056a78856a84832d6329f23e8c96ac39a8a730c508c141a7c26d4f2310240483983194fad63b03))))
(br 81
(br 124
(k 7 10 0x84d1445d5e77ca49d27a83b1c3993a63881c5c2149d95937099ba84496262569ea7449a34ac926ad84891a362aab24a2762e1564ecf62609f93cf54511a1f4ad24e8d39ca410b3556aac24e4e0baa19aa7612fb07d2b64a0a145a4ead8b8468fa4ece4ad27a56c96264f47d08b9ec4c14e8d57cae2af1)
(br 74
(k 7 13 0x44d23808c184a74898fb838730a57d877bed2339c6c3ed23469073047b5a9933904fb056b0324683bc6223ecc9156891927dc1c4696ac184cf446e023c622848fb2d4c91263ebc60f250b516a3c477d067aab206156c395b24ba29a9f14af13e91740444c4c91912ef0a09e35b52e2f07111788a59fc8f6490991cad1b15)
(br 99
(k 7 12 0x2227fa7c77871ae909a492b41d095794e51d490a3a47093fe92c10ff48cbe3da9e328d053c75262468aa9d1a4ca8449445c54fa2463d895cb48b8aa354e4952b11b0757bc4449114691b14b15257111df134588ec05114c84b64e8923a10644cbe38a748daec8c2325d448898e35d46c5612ab)
(br 119
(k 7 11 0x46c7f96447612237014265a4048dc76464748d8aa848d88d2c88b21c9f1fe8d8a8274ad9a82c9ce7b0910e4f91b150ad9ac4582b512704cbd6931b808b524b2d88897a2629449a365a8b0f20d65946ad62a4b54b25a4b4f73f09ed04ba1651b1584aac3b87f8ab2c860a36732d888ab292968ad2766a8913e444ff46b0612fb)
(br 79
(k 7 12 0x2acf144cdcb916a78c0c8c91a0e2ff5a9e31711a5a88d3fd5627a96bec4b53d455feb508d8abc62e20cb520e8dbc606590ff8ca0e848b52362a07b3ea0c8aa32b53c60614a8312b7fad41854a8387d2362af120e608f152bee2f5d1e229632808b78488d2d4f1818f11e3171f6a6983197fd24275f64544c62e8ca75e22744c9ec7fa122162289455562b6ad454274d6274e28cb056b35)
(k 7 10 0x3d5828384390746d2e2ab50c141e97191122354a2362ac914a13d3a11aa530636fb2628a8a5c560ef113230c838c8c3788ad2759240483c745b92946c549f88d2b6364eb2446ca59069d3f91f1926283bc51703))))))
(br 137
(br 99
(k 7 10 0x3c516a51174952623cf145a844690652c4b51af135897c64f145a9c4e91a425253684ccf5f21e49922d2552837c2512212504f14597e7e27af94544753242d04448a5225332d779154b496a2aa7265feab)
(k 7 10 0x8f2ac5b8ad27556f909d54c7ccad56bd0f97d91522a9a93d4ebe556ef17a2f49ea549aa7a813d96e254275f2b70f17ca9d867f0897798624a672f45062aef55c6c4556a3256e1f2b7789350da5e89356c942f6df2d27a505123e539566571513d7cbc55616e55af422b5922b2d55bbe368b))
(br 74
(br 158
(br 132
(k 6 10 0x127538609cc9d57becc90ba26cf60e67f9ec8f15e619762a22caf45d0383982b504cc9d1126e3dc967e1932b4962a24aaf24a4cc9df2ab)
(br 138
(k 7 11 0x1fc5ac0cc71861fd6b1b14e6388dc45568b03cb9e06638c72ad1639cb52ae36126e72ad5e8f08dbfd1a2bca7789921414955ef95584ad16ab24a88abdce6716a1fcc71ce8b5389fb1c8b558e708b739e2f91e21272b73c1d5e5d15e1368d27d6a0e6af46dcec1)
(k 7 11 0x8195e92c1c24ae724af124afb5784ec9c93abe2e30c3c63e27646a781be4458e7579923056a0e645b9d231564e55efb3244ac7b9cad6361723054ee708b839233d89f60ad60631d1b2bc5a89322d5e31c8b55cfde311)))
(br 138
(br 94
(k 6 7 0x638f95787926c8fa2682ab0af398a72bd1e8d91b25692abc95a2d56e708b53847d119f93f95a2d56c9)
(k 7 11 0x25680ad4c90c74ad565d24aa50a77896a7d14e0a14958f2f5055612b81a9c49abc2252b45aadce256a76488b26c46e061576788cac4595e81c1d6b4d18e16b2b26d5e1cec11cea53251619c4ad6a73182539568b08b7892b91b1c80a0e444e748d4d95abece08b2bce2608c90ba3888b60d1eda29c8b3e69b2b0a6cac9357c1e968d))
(k 7 9 0xff13653c0cf911655893aacee325034d87b22c579de2f0124e3257b11192214c14e8ab3257b0920e41de2848a709f83ad4fa42d1118f0715e88a0f2746e9a22d1b0f24da0eaf24e8db9c85a228d8f948e12ab14e55b257b25)))
(br 151
(br 99
(k 7 10 0x6f85abc7fa9c53c8c53bc452972539074548aa952d5090778a2c9291914f157f84386d2ea844651545a94295358ca7499809332828b4552d0da5e8a596c9616234894a421e473f1259fa467c9e612ab)
(br 87
(k 7 9 0x13d47452a2c7da8e9189d5288e9c452c948ea2b0155be4849723890953a4a29c5391f251c51623cb91c52555af41f691a35f227473a3d7a113095591b42464c544ae2a11b097d9e2f914b326123ee3639e2a78c5d165d)
(k 7 10 0x9b2ac3e47daf54e4f88490926b014eaf48aa12ef2124e8f2f9558811567dcd422ab53ec8ac2556ef13e39c9d1e556bd8d9cc4062a27ca78b839e2aa7778fb39cc910152a2aab5e92522ee73c48a89d2b66aab7c91d0fb4fc5c7d9921932555c242969aad53e494f9040a36c30155c567e0f1529352954222b4b4d56a4d4a57da7c425154b44fca5a4c05de3ed015eaae368b)))
(br 67
(br 99
(k 5 8 0x1069f8c915508ff78ae480a129f9de27c276033f212ef8d896925a5bbe1621488ccc9ec25feab)
(k 7 11 0x60a2a3c4e708ab9eb31f8b8f11f645de29f0ab739e31f7c94b1f227aa78ab9cfb778739e2808ab156f17cc7c7d92578c1c10278a7dce2029d3c478ae69626aacbc5f7179fa2c7d8ff8c8ad0ff3ecd228a742d4fb289b67a16a7dbfd09ac8649e28b13a22d42c316a5298644478a04509e2a545a7e2e1ce8b1425a9fc294ce45adc849f65a94b222809f73f45aaddf1b))
(br 158
(br 60
(br 124
(k 6 8 0x509e32511615ee709d57bee4f17127558ab2bc57c9df7090735789b29c49d1eaf73892abd5608b46a9caf78c5423e832564dcdd6e29f233c4a7b9d4f03)
(k 7 11 0x1fcaf15e538a730a2a8b22a09322cdaab84bbc29e32232b93c60e1379faae12c708ea4d722d5364dcb9618991de930a5266362da0c41a6c5c9de8b5b848cf6c71e2115ce8b08d8a94a18f233d982590174f74d3063229a8d8a9233063a8153c0c14f038e88c9ce7fa9cab8a8274baaf29ca9a568a8b0bbd379faae1229cab2964abd))
(br 99
(k 5 8 0xa5116b913b3da9c46cbd3053e3054e83088a354ef10339851a44844c253aab)
(br 129
(k 6 10 0x29c27e6e1829f5c88b0ba9d538c1116244814e982a741c645688b1029d53bc422c2e63a8ca742349d45b053e45c8b3048ca754ee711660936265861a4992347d1154451960ab24562e3ea053eb5)
(k 7 10 0x2ac7f8ff4f84eaadde109959159a909305f29f0ab84bbe4e7316e45cbd1f6ef53883a323e4b784a745aa328120ef14f8b70a541a7e367f0f9a7888b9d071065a9cf174f909455de0c92f69e324e777adc3be9e4c5158ba7e3613f153247c8ef888ef4ad1b8ab9c8892583bc4525254fbee7e8b))))
(br 99
(k 5 8 0x11d24a42e5a8ea845089357923304819fe7b5394b1924af112d8d9238e9197f8af3be16ab)
(br 94
(k 6 9 0x294988a6c0e3284853d1981a568b8aa9c4250b45aac48d19848718e8a711e2ad125d20e718a883a3c41d1e911f65ca4e4aaf)
(k 7 11 0x45453c741293da362a928938eabc4654e29c8d8a87aa32a7a9e3a36c0c12641c0c929fd6e5591547423cab205432557be4204f65b8812dc4b51546884cb525454da455027b57840c6c2d62a85846cb612af55bbc14e8d8aa4a2bca78e860a9d25968b92dc8b94d2362a182818ea9e064b42ae16f54244694e39d6e4ac46a5b0b55c55de1e2b724a8a9257d9e2af2adf28b))))))))))
(br 94
(br 74
(br 146
(br 90
(k 7 13 0x2bc9faac26e1209bafc267e2369b1ee9faae467b2124447383daae7e7d88f196964fe6f099e8999cc3daad36970973dcaf4089749c8092333bdd5649c4dc0636b310b5792b26ce627e579a73d15f2b47891cfc459a64455f2b1a69b5589fcf52b1ce91a6e37150b34b8835784bb0cd32bd1f07)
(br 100
(k 6 9 0x445153d916c712ead11129645937094b8849ed8ea712e2049793884a2a7f2968b8dacc8591b809278887927e7726d2b8a88aa3c598f67915f52d173f0a99e65e779339fa5e12ab)
(br 60
(k 7 10 0x7b0974f88b22284a5d4e24d5efb0734f933539661fcb31c445a3d5ee717220e7b6392b1da49cf485a12c72124ac774f62a8f4f8ed237232946f24c7123d5ed32227ea1219c49d1b45683853b91114b151f2598f709a7884a26974543ec59cde1239d235062a6722284a2a7b9e87b19c3d8ce6914a59d4e56ab)
(br 160
(k 6 8 0x1ccb94549f9213f55e27e36fb27e3f51557a36e70f789a163bd232ce3626c309de2aab1f21dc9b8a8af31cb983890c1d159e857c5646d3)
(k 7 11 0xd325c2b49199d566109731d560c2979f8b90e225cc2ab7b839cab33984811567157845556711725590763985a63d0ce7b89b1ee7e848808ce27e8584a5c88913445ee8da13235582ae7e8b25e7790720f559fa5c8394a42d2eaf7d91b1fc41e7e84a5c2ae669fa368b212af7385c8ab294c28b1627f06f1860e52abc4fcf94860e85a12972467ca0e84a15a665)))))
(br 138
(br 128
(k 7 10 0x26c17e5e7c93f46cafa0aac4b95ee71354fcf959d56d31a61a71b23d5e184538c29722d568d1a61673d26e36558558f62d9673d41d0226ce2b508b27e9b8d8d34fc1dcd238a2d560de1a47145aac424f645a9d8ec9)
(br 152
(k 7 10 0x27efd14e4d95e30c8b2bd1e25caf23e95a168b558c345e36e71566384dcedfe4ed413787fa7caf8b8ab31cff1fe3f556797686391e9f18eb10beab618a513f47cff99aad16d318e22d663b4a78897fa228b558c73fd4ec9)
(k 7 13 0x12e57c8c818ab1ec8bb08ab23caf958af22e0ed311e338ba1e54114e46cf93055e8d0be2bdf2ab9191b19c5392e4595e3ca3c8d88b579565d0e62be36c17386118e5c9574129a9c9828d09f609e5a61ce5d1822bcba73222105071a72bb0a3c48c571ed36305114f9663055f1b222ab29669bfd6a31cb50578dacc4ae1244c39cad6a17516ab1fe424c163a9d933d)))
(br 126
(k 7 12 0x12b1f26f09731e2688a9c88a364c616ed1f3092124c5018d84ba3c8dcbc4b916809273f89d049a8c33b53398a0252535272a53e5018b84ba2ced27ca4cbc808f660b0d310b96192b45e5e7bce63ed308bc04ac86580c7e6a24f1f1871b98b9c89a3609f2ae4e15e8930637498491b8892f2bd1113f4bc4c80ab699c6e62fb)
(br 118
(k 6 9 0xc92d43eeca1f765534f23fd0b64cc41e4c92d5fe2d44bab6273d04bcf4f2aa8c79193346df60e64ba04615ac44a08d32ac4ad02b5a494134c22d5ac912752cf64bad67b09)
(br 128
(k 7 12 0xfb246a723e3db0c3dc59c9d3f898d32ae3e0afada7e59b9c9fb4e2e14e9d2e4c72ae4741133426b622e7e214610f673a9e466505f559662743d9fc478f688a5d4e0d2851667145b248f89b59881102b31ee7e4bc59936e71ee46b5)
(k 7 11 0xb50f749d035396a29c8b2bb2499a36fb16a46df69f2aa5a9f6c30c92d4f65992e39c2cad446cb2c9608d32ac60994208d2304b2b5102348b2c92f9132cc489ec89305161134ba46598d339d834125660ad69309))))))
(br 92
(br 105
(br 138
(k 6 9 0x13d5544b95d52c648fa4a958979790b12f2f5284b90b3330c42c95566b0f6859261ed0b2dd4a4f519494619168fa4b3f18617c8f45a4b2b559e410b2530d2e1f526b1)
(k 7 10 0x11126697c6422eff3ee33211561eeab459352bcb74e92f3dc3de0e754783da0e7915eb120ef74986199497962232c320e8b7ba152f1d14a10aad2a421632a54787948485bdcb149890c4458a9290c2c484ca216824fd213cc1c57a5f194bc9498a4a23caf18645a4aab25e5e4444052f1d495eefd))
(br 125
(k 6 9 0x119237134844bd5e4b8972be4e0e7358da22ed23641c4fc6c4851355cfd164cc8ca0e4fc9c8992183cfd2e0ca41e33211e44652e49ac55f25022e631b9793122c93a5e0cb314d5259fa5e26fd)
(br 115
(k 6 8 0x12109d25cd689c0457885abc93a7f014bc944cd0742d2e1e55e0a74e92e6b10a7981c7498a4a45c61c6e5efd)
(br 85
(k 7 11 0xef27c88a0289d44449e454c6c909014642967a8ccccce484fd1fa465da92c9c8c919a9cccf2404c322aed2823cc967e9713f80825f0b3cccc89925454f31b8ca2c908ed444fd4948ca4b153c8ed58abc768977e8fd12e45c4519a296b4444acdf2314efd4288cbb54a2cc9f8428f33f91a82216329708f85a964af7)
(br 140
(br 75
(k 7 13 0x3585398699cd4ed4e95e7b859bde4b4b0d624299a066b2067b3c8c33b53a3b43cc9490c555f3b22a61915768af10a24e42f792c2c8f9033c90b41c9ac565e898ff0fa29d0b1525e83c9642514a52142870b90c95ee8b)
(k 6 11 0x49a7427d26f71ee8b1eeaf097a2d3e266afa2d4e57c5424a9f638494f29f8d84784ee06a5c55fea7107928479e67a0fb15296429f4592149d1b26ac72464866b034e89342d3d217211da85ac55e83))
(k 6 10 0xb18aabc7b83d99e062be2aa70f71e63a589062c5660f78ea2b413b47bc94b60ca8aa4ab335840e0215f3d8aa9ced494f697))))))
(br 86
(br 85
(br 75
(k 6 10 0x4ce5aa299445922a5212465ee4590922e261630977a144465a8c87b48884c849fc4c484f94fcca446aa8cbdc3de323bd1984ac50b25)
(k 7 12 0x8dc9488a128c8b192b4c52a6a92bdc5891144ea24961213f253be3621292ac5a623a88a9c44cc990a3a849f34924623a9aa9e9b1924648cca44d11aa8a548e33257ba144d4a596a12294215120ff3e667554fce24f9091f2cca50712790b3f8990b4251d47c4296652c649ea5a9aa7f131222ccf938c95ee8b))
(br 127
(k 7 8 0x46444ca745bec2954e46d0348536c9119359f6232b10ea53c8496a32f74d9192428ca9d1345a5c98a1226af78888d89796cbc4992eb103ad25362932f45bde3223c930e28b1f63ed169f1073a86152a6c3a8a59ac8b2fa5e42d3)
(br 141
(k 6 9 0x48c2796222d3e0e292c855efb0fd1c52544d162c536e707da4a8f0fb92a2d5e59885116399493f9ad36c911e0a947c855e23cb14f9254bc54c8481ac536d3)
(br 71
(k 7 10 0x2bc1ec96be54e4592157bec81b9c49492a8a27c855e22ca77bb2442cf79294e29d134589bc84b12164de32f74da5c84a4e8190b4743ee5b1926a92c265e1da84d2425cd254c947d913452127dcde424750941c41e923b66f1922225e1683c95eed3)
(k 7 11 0x3dc57c8c2254e4db241132157bec8488d2448926846a7cbe45c3f662ed25efb3893148e4ad30ca425232168f97cef3aa5c2153649884903699ee9b3f840d3f9087f589ee9b1da4b6124b4fab31263590b3ecc6d34b8c93ec48dee9b13e3bd36970c14d85f4b87da4b2d4fb4ce737)))))
(br 128
(br 123
(br 90
(k 7 9 0x8148c26e468527e9ea6f1127ea489fa2c8fae9c44691e1373f3288f12e59d4c47cfcfa2cc4f9564dcfce32d1163d91e2cc26f1d9fa3d02194a726d0a26c4dc8c4e9164dacce33511e26e4659854b4c4dcdc4290238aae7f25)
(br 85
(k 7 10 0x1173f3e4329121377cdad110a7aac8e3a850a70f632a2cf996a944cd0930d1222e7e1eca0a26464cc3fe46a7141448658492353d449fa2d0a29e7b52cd423c9fa6d224649f995021ec3dbe54a50409e9b9f9f2654650b25)
(k 7 11 0x2475509b9b9fe0851966a92a6c428b39aa4b4b8c87311629536ff1364d5129d1094d8a53fd1345a3e5a970b308b1eea6a596845abc18e7b91a9cb39ab248f8c31371f9a89b1168f8e8c723e4a2232d1371d09b8ea142328544cd463c953ed3)))
(br 137
(k 7 13 0x1313e5f6a72a63baac29d1a2ddce20e8f0e29d5a9fc2956e599571b08f1fa96bed562cd150aba09f73f8da2c598b354ebe54c96a2a32a7aa3a0e8b479fe1948123c84aac7ea6a9d9389e8ca3ec8ac2512ab9fa5c30c6b42c8b4b88f29445a9d924fca51131526a8a9c445a1556c7)
(br 151
(br 46
(k 6 9 0xc718e8b05aa7516b318e39cfb45a9c23e3626a59e2a896384d5133316a52c6d150898acfd16ab0b59691f4666a1173349c5a94f09153b0cb455a0f3f928ff31c2067a3b9334248b44aae2a97)
(k 7 11 0x24644aac3ec52a2ac927eb54d966454a511eb555c6c4d53a3edfe3ec4db24ff9f8fb14a5aa7cb38da2c425563d88cbbc84a4b534784566a9194aab93854d0aab9989d2466491d32912ab22aff9fa5c2149998684a255629c44aad92c7))
(k 7 10 0x29cab1038ea7415689206b0a74cb351162cc8caad232516639c8d4f8815384ba24998b323e4e8d92d9fa45571513a39c30b24fe638c927e99b9d1649cfb1562ac9d2eccd2ea513a3e91a09f8d9f48d308a727452a3d02b5))))
(br 140
(br 62
(br 138
(k 6 8 0x13d11e77ac53607939bbd3f1b09b8d8b14f6061629b27c58a0da6ff1a61ad3e0d69708b89a0d4e24c40e768334d62c7)
(k 7 12 0x60cb41627ba26c74996e49c93c251b3dc63c1dda8518229c9f2a87fb04598ea9796891b1d0b5520e4b8c12269740a6e1ee8f04f162734db04b30f77fa5e5ab529a9c90a46c7bbfc49916c708b8d91e1a67ba6c9f7f98e4f11e4bc9f7f90b63a5e5aa508f1ce4e14a83a3da634d377b9232cc59a7c2790aa58d90729c83a7c4290769a958e0f7093bc3de17370d35290944cfb5389b7ba3c0f30b52b1d2f25))
(br 68
(br 138
(k 6 8 0x40cf29f242af060c0e7a2acff90a0c57966558ab978c123660c267aef1563fe423fcab3ca9c7f884a5c8b55845aae36212ab29d8f13)
(br 154
(k 6 11 0x60ccc39c6d0311b7d88584cbca6860b4c9712ea77f84d93e7122e849168318660cdc10b5345a9e062bc9710aa77dc846092d4258e8dc4c578819ec8b53842a7da6246855585f11622d0aa744d2ef7)
(k 7 11 0x9d12f3dca9c4ec244cf7889133fd832d24e3bd2e8185592679a58fb90838a2c207118ea9def4507125ea5b065a4b6aa4dcef12f2115ef7a29d44f95653a5e89859e46ab7b91329b2176a14a689d938909ef4d4282169993ea67dd854d0af7dc9e5aa5)))
(br 56
(br 88
(k 6 7 0x1fea715e3b5669d10a22a837fa7c969da3fe2a92a6c3d8ed838ff29c8d98eed8aa3c2154e7d88576a2a1ee69a164a93)
(br 123
(k 5 8 0x49493a06b509f76a4b07156234839828540d6a9b0932364660a9c2448b558a5a0693a756ab3)
(k 7 12 0x53c0caabb42cd6a24ccb2d0ab27dde3fd4f15063a7e0e7dc94234b54f8d35596634c96a6a8ac6d3649d4e14e8b24a5aa2a8f2e8ed0b35acb493c9453c54f32f0ff4f907478ff3ec8a94e8f0ab85a4c609166995e9b408c11e48da6c48cc17da9c91a2aab428b53fc499fefb08339e067dcd42cecaed4ec843993a5588aaae361828aa9d8f13)))
(br 83
(k 7 13 0x9d20640d168511a4d440cf7394e9454cd030f6c715fa294531cffaabdd0b2301ec8b9a9753a474496970925e7fa2cf74287ba156244d2128aaaa96a9bdd023b496d5488d15253ca5c4b892a8a33a5d021fc794eacc15e7bc95020ba1ee232d1533bc7dd152f253ca9452cf73f890c0d0652cf740cf64bd133dd0a0f6974087d8f69712152d133f9063da765ac1)
(br 77
(k 5 7 0x99bbc77c0c99cbc608c1418a53ec40c1e4b21076bbe7260891a5e4ab110a608812164af7)
(br 89
(k 6 10 0x103254e50311657a4c2ea4e818e74dcef44c7f2c67224e81a0d829d0f228a9a9749ab053a2267bcd54506714cf27bc950297)
(k 7 11 0x10ac7588b157a4c9a8838c328ce476a15623c9829d13a4596e12585d2c1db3985c855ea511f3fd4a073a16811e68a4ec855e10aed02e9d43ecbaffa9cb52558a5c215394e84ece48558841a269d83897a430b3dc77aac859eeb528e7f88576ac52e49c8887bbb6722d4f792a054a8f)))))))
(br 146
(br 56
(k 7 10 0x3dc790d358a4c4287d90a53488652d44456b152364bda64dcf97ba151eab1f24ae2a31caf498b539cfb45a9c7b8f22465a2bc588f31b41df62c5ce0acbe50a790c749ac5a6445075aa7c6984595efb39cb534e4216b1b2bcd358885a22911f291a142ae7e83b4c9189ba468588ad5ee9b)
(br 99
(k 5 8 0x1e5091ec85cb47ca2a2160e2168f54897c2c968f2f9529092570b4fb4cc9)
(k 7 11 0x27e8b21239d3f9088b1ee2697296648a97d9ce9391342d074b92112f090a990c1d0b698649f64bcfc3e4e64bc9c5496a3cb4c8596a4450b69bdec28f085be4b39393f4850b0fb9e937094b8528fb42df29f2129b14a9f93e976989b27f1142c12f0944536b513e13ef98593f88b4def3714a424f707b84b9c29616d33ed3e213211a6739f6b13dd371b)))
(br 152
(br 137
(k 6 9 0x5490a8aaac1617da9c3f53aab39c9c529523b48fa2d571b08b7f91e24e7ecd4854e8fd4d445c547ea3a23b4b3c8478de7fd2d168555a5c539354545398645a1556c7)
(k 7 10 0x106a58dbf48da6e4deab1d0a74793f3bd561a69f7fc548e903888ab13e529568311b73956ef0e629d1e7f911559e62b3d0a09da56df71b7e853b24e70e2d38acbc8a8639ff159992d4d515618e73262e192851a70b7682969a42bb5f721))
(k 7 14 0x8192e7395644df24d61375248f94d4ba29c9709d539a735608699f6af0af7da9c9faad030ef469378e92d61a5e22651f21f6699572d40e22a509b6995618eaf2acbe31c27dfe55c7d061ce6488b55974479fe25d56795384da5c8db9c1e54e25c7912e5797612ab77863a9c25cc784822d04b0a825d45aae2715))))))))
(br 122
(br 99
(br 100
(br 74
(k 6 11 0x2cc928599f4ed93c2c60a4e5d4c181c5c4069a125a5c067a3fca92cddb1b1564bd414592b539034ad3f6195d1568b13f1ecab2a69ac33693f34c6d2826197461b067a272a94689caa4b32addb15)
(k 7 11 0x29cab08bc2e5a0fb0b92a944688d2368a9ed4b3d15e5595d5294e0f629516af12e2168b52acc4948b52aac22e2e2362aa72e8ab10a4691ea91562448b5991553a94d72f0b35281b4a52ce971718659c6d523fd1514b1b55a1c5490a1fa8b45d4a2a51914e20ca754c544494a2fc5d1aa3))
(br 105
(br 96
(k 5 7 0xfd8aa542e919409267f9f4379164b5150f999c8442e93193ea941ae062829508b97a962aa7)
(k 7 11 0x1f31d46446e021db1b7f83b66295859f2ab1214492a7694eaf15e464859ff313e428c874286d4ac5556a1053cbe2a4be1646dfe1257cc5507139174ed24ea5c952b0b57a944794e25f152031b04d3b52597c2d0e46c46a5f154941da8d8aa1692a3c61a1624e0e8aa152a1f539496420fa76bfc979ff150fa61c1d46a9))
(br 85
(k 7 10 0x9d097a94fd1daff96c6c4e87b4bd4a574a73b44e94b211db1b7fc6428d168d8a72a4b14692a24aae88b53cbc24a53cbdf32d52c54778a12bc21682929daefa582e9faa1234a09869d14999a4aa5978ed588ed05d948a17ed052b0b)
(br 140
(k 7 10 0x2bc61acc4092630cb39794b438933fd46a123a1fea33e8834eb0497a42518a760853cbd66a50aea84fa25d1a4e8972842354e534c13eced2645c3da9d4a1de930a59298676a5c61a86162849723622aed9da0dfeb1)
(k 7 12 0xfaa354853a356222c7d29d4b1514a548ed58c2c978b11872f07d5887d3fd473b0a597a2d2b8a83e5074f56c52c952b0a38aa2e2e1ff3949d15146a98d9173bc5290f4b1662cd4b2f0e292ac6160fe95c5c40d871b16211b4b51eb161c2e6ea1)))))
(br 100
(br 74
(k 7 11 0x257070c177c2c13c60bfd47170fb8b8a30fe94ace0e2acb385c9c468549fd863bcb38588b952a30ed77aac55cc5fe53459cf6031b05694d61c6c45d5aff988715b4a0859974a323e7b5a9874d136458f65188b34ce6ad94c0c6192946d664a656236b30ba609da46a8e2e2ccb51fea7236c31866d14308b2bd9e9a61a360715)
(br 81
(k 7 10 0xff13f27ead92c1c4067f1508aad50216b018dacc294c2304a5a585f23cff428a7a0c7f846c04b34b8a8750ae8ac6d6616653cbc2ce367f22a52bfc52a3d522148a91576ad427aa2abd128d40c5c408572f846a0453d377e95b1b3f8b53f454a345be3222ca994ab5ff03)
(br 151
(k 6 10 0x5ccfb52ca5c555e52cfb53a2c3047fa5e662d6362668b5391b55bbc4dcfb339562951622a8f29da63bcd34fcab4b89fa5c23e2ad315661c6d0ea91292ad2e1e48157949296fd40636b3)
(k 7 12 0xa70da4688d40abc53c0c25292852a0e5b0b5782965b0b55bbc55855cb4daae902b316e5395e1fea72bd160b72acaf8dc05de4541ed4a80c6d673d11b22a8db0e7e4fc54a9e0a9cfe4a7fa593f80c6d662662533f3fe968b07f598a122aa961c6e2e4cc468f62dcab7fc6dde1365722e26c8b8fb0c919ec61c6c5a94a2ccda2a7293e894c5c61c6dfa45d194a51b54d5a152c346d2e0687))))
(br 96
(br 105
(k 7 10 0x4e95a23e4fa9c1c2d4ad388a52b692ff2168a828cc3a9c1c5196aff90a54519154a8ff9a84e95aff90a7c56846cde9b5a96e1ac951024ac7d4e46c4e91b4acf49ba36554a54ec853e07d8ca1c8fa2a9514a5055a12a9f13e43a6d6b217fc0c14652a0721475154090b9b852a3b0742d3af9)
(br 125
(k 7 12 0x465027fc6c8da54f915a4e93d8d9fa09329516af27c5a89f41a8e5b1704ec9d3e13ead0afa9a04204a5978fe3793e9d8387329c8b26e10252ad53aa3102af8b8a314aaf14a9f8d85192e9514a518a553a2c4b8979992d8da7dff21)
(br 90
(br 127
(k 6 9 0x2560628dde7d0fa1464dbbe3629cb128e07191174f94b26c8aa66a377cb45391640c972064592c8d93781d4d361653888b3e903194dc12b4b3f94e17c6799cad4721)
(k 7 9 0x9d4545683f95f53409231662dd174b4ec8412a9f12aaf8b84b54ba4c6d6614b1b2371511b25d0e26d4b2d77c2c28c9f23a3ea9e322aa27d4b2124240c653a27290bbc519173f11577c8c28e9b198d840a8c4da3e282a37793b4fc866f03))
(k 6 11 0x77ac452877ac4a33e852c84b114ea34ec0c4655a07d4d840a6e330320677c2e6e2ccef13f3be07230a581c653a20723052cb5df1514e26c6b1ed4a29d3a1dc3bccd5a96c841f4a781c65fe97))))
(br 97
(br 90
(k 7 13 0x20e24aa91a6958acac2542668e5ba2c25e7efb04e9bc8f4a88154b4e0f211253f8f6205468389f88fa5a2ca5a8c0834aa3e971b8ac5c9f88a975190ff4b8dacc599212fa9247e0212b47d1c47cf6429bc23e425d4a8952cc3c88ea42b34ed7c46e2b4f095a562a8f0958d8b7272811c63a4f51d94cfe96454972ce3213f94a1c9fa368f847a862b3d4841ee529088f1762a956984ea5e6f03)
(br 78
(k 6 11 0x10b0f98ba0ea31f73f0f9558ab5193523ef94852f3313e5484bdfa80aad669ba322a5f71b2168390b2368ccd53e9090754890c1d0b7cb4c8ba364f63e8c8f908b43adc4aaa5a703)
(k 7 11 0x14e9bc0c8ebe50a8722e599f2819e4819164b80e72b8aa9da69513f2f8f912aa747a8c3f92e5987d956a30ba977c91981ac48d92a519561464b9f476a365a28d3f27e44c6df622a9b29c8d93e9f91597a1c3ec842060ea30ed1bd0a4ca55a6a9)))
(br 90
(k 7 10 0x8aa94433e8d6a3236839018aa1c97a162562a16ea30de9583cac48c4d8fa27d06a50fa4a8952e89527ce3157f89b21c264874d88f20d6ea914a3fd463fc9fa3f535ba2e0f210d6296421ed2a26e8f09591bfc1b6368ecfd0e235152954e20c8aa3c8394a8b116875b9290db1523a1e43fc813da562b3d13b7f87d52c853f03)
(k 6 9 0x116449029d27e22e0640d077ca1c41c8abfd5241c2964f157ca8c46cff3e8993b47697c769c445a9d3a106ff0fa92a7c92be54a22c505170714ea0c0d5b21))))))
(br 118
(br 99
(br 92
(k 7 10 0x4450708ec1c4a9ef114552641d11454f68d09f8392e8a9354e858c551a0f27b22c3c9169752c644bc4a897a55172b2964be57177e828c9545c544681ed174b06d45ce54b197f84aa333b04fcfd2b2b888f70f75293d4ac445892b151624988b1ed3e2a4ea24d4a27c931267b4ac960ef1)
(br 140
(k 7 9 0x2cc8515e8d0971c44e5ee479966a1feab42a7423caa91e7111e7d8a90b107079284f9f44d2427923d0ab11e28a8f61ed0b1623dbc566242b14781e6969d91a42cff69ac4fa28c8b2427b2cc889fe85aad12a5)
(br 146
(k 7 9 0x2648520eb1166528a4c1c22a9327e16d3588455e264bf4648a525da70b04b9ac5b788b364c1d527d11544495a830b558fd2a63b8a595c2da6292b0a9515099b092b54c44598935483dc3dcfcfeb358c1de21deab2cc9f93f59c1d9295)
(k 7 11 0x222a52428a846dfb354853a2168aaac8890b90a2ad33c54b3121684909839213f46983d92eab2cd9309444889e264c1e7a4444861648e228aaac132793f6162bcfd0f63890a10a651ddfeb18ab4c8abc44550b5591559b266295))))
(br 92
(br 119
(k 7 10 0xa955c6c57a2628caf8dbed1d05a88152a8df616a9729253502a32be4e14b45946a5166b51467dcd6371914616aa32555611b2346457946fb2329ead637110a34a845d844592e51d2d6a2c2972bca391826a8b20696a314b459471b139272814586d4cd2e57c2e3315)
(br 89
(k 7 13 0x20eb511f41d0e24c872ac838ab889ed2a2965593e26f11fa11d78c4c24b137896a4ac4447c4ac95e3079fa5c20eb59f9fa2569f78a8c518f14aabc22d56509152a50b5a845946a527a951464e9254c54a23e9f9ec9f4abf5e31b1424b9e2284ea28483bc52a0e31d0e3195a84b916a111f45bc48ea22b50a92d48b8f8459124f89aae7e3c4ab09f40ad656f7)
(br 139
(k 7 10 0x5b93e8d9cc8394e14a9f8c84962a83d2c44d25a5cfde20f33f7da2c49531297077890b8c888a4a7b918929e449a54b17dabc295278c90748d195a83e9354ea0c83ad441892c1e968b20e92aa49aa6292a55e222507464929e49292aa12228cad5f6a3)
(br 84
(k 7 11 0x46c48e4e8dc4c89c544b94244c4bb0c8fa261f47592a2de225c83a8c83a2d6a3dd2508d3b915475352dc8b44c4d5614189a0f2528aaaa4b117dcfc838282674aaae361e22ae7f13255162945052aab0eaa108f40ad54628492bc48ead48e86d92aadef2b)
(k 7 12 0x8b0a6a2a678d9ee1dc859bd3f27e7b1ee5067e6707b9fa3d16ab2224945b78892c1d15508f11e3131e31145556445155aa8c4e931456367b83ed1a4456b3f236455253f4b70da5a9c696790a58c8a541de2f745919444229114a8750f23aa948aa22952dbc44552aab22283a2ab55180a34abc5fa565f71b11b4cdf71907ea55e25a8a38cc566a9f)))))
(br 97
(br 89
(k 7 10 0xc92d4a12268faac1c6265261647c409614e9e255c4c78c1e7e971524e88b50850c656a3252b1b162548788f19fc94548654b9d5424d450cc49ac653a2a4a107f1c65290b252a4f48f9293c6921767aa109d3889750c656af7)
(br 84
(k 6 11 0x27e94c4d0722683851cae2aa122a838438774bcfcea28434d4b4842d9a73f78c544fde3070fb0fb7894d079fa5cfa1cd1b12e0da779faad2b25)
(k 7 12 0x1192d446ca722ca35090964822b3f2fa8c8f8c99fa2d5610951c1d155a90b4242aeb22ae97156984fd2e69ac4ab1f67922a11e8fa7f314f52555b249f93625c478f64bcfe7ab590a5490a6a4a844c8444cd63222c92a2ad31a695084a32857b9154acd54212e8aa0e9522a7d89595a856a9f)))
(br 100
(br 89
(k 7 10 0xcaad78c4c2ae270910997a1642d5615b134248aa4a78c1e7e970ad25696212839fd0241de2a3102908812d478ab546af0ad2567a2d5158c9354f44c8a0a8d422a4fa2a4a356c95fa24b2107f92a56171b08da85193a894d5485d14848a925e27355684592e4cab56a0975688b25e7a85c84949564bc252af7)
(br 119
(k 6 9 0x16b1b29c13b199395b15c8b8daac2b4a6a7632af2664652e2d498adc44885254f6ab8dbfc2631b55856c855f0b09393f45aac8cabcf61573d1279e9354f626ad4652f09)
(br 84
(k 5 7 0x44d2e83a4a9526a44d0794a2a4549741e4aa108797890a4b134b95513f78c960ead)
(br 74
(k 7 10 0x1251554d64627aa383c242969f8d25f22547171164d889a254642d2f2122627ea3838a38b89acac28e0e4bcf6128a923226165fe7b2269707b89a174990ad489a162827b48e128a8a488b25e7a92c4c4b86d25e7f0927a52d3f5246992e9f93f52d173d3dbfc1e6628f89747c2e42ab)
(k 6 9 0x2747d089a155653a24429123fc25c8592c2e624267e57d1f3fc4d5123d92f3f89ab411551a848ca7a89578ad15e3c55b314551717)))))
(k 6 10 0x27b171524553f2b22e1ff3d90a128aa54485f62a646ad14a29516286711278ba95154fc6436912528a52622b4a58cbfe420898ba3e8b26a464ad226431b14256a7a51a12486232b4f9253fd52b7)))))
(br 126
(br 92
(br 125
(k 6 10 0x1174727cc52525292c6c4a8cb1112f10f3f2bc99a7e360658dcbd3f89cd4518a54d53e2db2949457cd52a4be16256232b0a32be7e2558227e8b34c478be4fa8d4b17)
(br 120
(br 137
(k 5 7 0x8b14b4588b12ec39faa424b3f45c5c22e7e27e8b8facc4998611715468a725e8b4954ac7)
(k 7 11 0x26a97994850a59788b30e7e186852566b1522a528a96188b99c6c52842b0e6a1464bda6a514a2cd2b358b842cd63a2949512b3d8885993e7915652a8c4694a9aa562b2b23611456a95354589f45e5e40cb345445cd67a2cc55ccc5595a2ccce3da2c45c5d2b1f12f9fa5606ba5aa4a383dd256127e6a958d8b30e727d46a54bc27c934a95a079358793db1ca31268b52d2e2f25))
(br 115
(k 7 9 0x46c8fa3646c8da3ec39faa44fe3e85acc46e7a97861c6c30d56d32bd2b2b13e4acfa4754e14f4291b4acc44acad87031465789f2bca3146579ee7e28a2367a9aa55821473515e95598670d6d328d4b17)
(br 105
(k 7 11 0x92aac26a6d47a96c311a2ae5e26aa361c54479255595f0b15e28d0a528a5cfc46842a1d4251c5497a4a8fa95164fcc109e30cbea32bd2b1718614a36cc429d4b3d3c8a72623691746e6a9d21445a950e13f9889aa3e561ec978fb0d2b0312f8aa3a8594e29c9aa743ba9e85236956191b27f17808408de951864595e4554e8d22a9314e4591e53c45cbc85d7cdea59588724c49a5485a964ac7)
(k 5 8 0x31ca653cc485a5c49a944a94ab324a4f92b4955225d66ab)))))
(br 99
(br 74
(br 120
(k 6 8 0x14e45a4a14a8b11a52a9c52e532595c54528a9065a5acc4fa5ea592c5c9f845a833f59853a8245a4b2f28292cfd5713)
(k 7 11 0x1be5e85acc49e168d8a12128ac9d1b80a4a0bf3f13544a2aff89859c9d3f51c8dcd4ff9591346c4f885a84de46cbe99222a712750c244fa3685c966eab0c1216a58a885a64c38d89fc5c57c6e021b4891871522e8a91553b048a89985845cf62ea59589710b30cbb1512b85a964ad3))
(br 80
(k 7 10 0x750a74dd661871b98855c75178088494eab0ea23c8732b0e2735095c74195f313aa86194ea30ff51cc44fe83138aa3428d5223689a2b7322b2b14e3fc5d1be828955a1429d0b9288bcf43e6968da17253c92f42cab43842c6dee4bc1172f53aae26a5)
(k 7 10 0x30434c8bb266a0c95066aab89a7434e2e2ae26a50a75488da3a899bc5595289bfd3a2ad4f226a752cc45483d92f2a616c904f9617cd2d2f8b8f989bc54b251522a429e273512727f139aaac969179ab24216368bb4d3a112ab1253d845c5d259792585b254b01)))
(br 100
(k 7 11 0xb713d44a2aaf3045690110aa18a8a49139aab582018692f151ab48a9e2af52a2c28d5a22ab780c0c24b15508ab4544ea5c55a960222692a5d5aa90b5a9e39e2e65116ab9ea022367d236579964a22c7f0459d4aea30998da12f71179ea5e7bc7c23f1b3c5164d52f1311f13e7e236873f8ab4b95e1d4f151c955ab3)
(br 96
(k 7 12 0x39c8da2ed39a90327d1a891664d473958a70e6af14e59c7e7a166819948188aabe567309f5195f1b9889d46d1528a9aa2aa70a732a949e94953c7c40e3e25e8f9ccff8a88aa8e37316990b15e52c6c15e739ec442bc57a34a59ec5df695065599f22cc81a1c49d032065b25d3a2bcb332a54a3738a323688a545192b177d852c0c9592b51a7c8f89f8d9350e74911b3d8ba55a6ad)
(br 97
(br 80
(k 7 11 0x1d4538a94394715089aa6aa22ca908b25e267bace6a9d12b8987da1ca33dd139a83c62aa347d13aa8f954c4fd2b8aa26f114b5053554c6e6210e7ba7c7b8ab9faa428cf75591378be64a850552364c9966a4acba46c2fa664fcae8fa2c47a8c8fa5dce46ca325df61f28acac1cc5f0bb1595aada695)
(k 6 9 0x226739a645df6236fb34e629524e4ba2e818e759c047882ce6a1139aa5cca9d80889cfc4acba6f12b27f1f4593a8db9c4bbed2aa9))
(k 5 8 0x45e7a113033e66240d1780a741f2899884f9f2891f281a2ea19e81962ef992a94ad))))))
(br 90
(br 146
(br 105
(k 7 10 0x539462946d5cc5439a7e2a68f14ab9838ab0da42d4ab98ac849fa4645c47c860e17307043ae60e46e7b171861756255cae2a952222866a04a9b66b0107ba3c38aacdb119f888a3d4a4f43e8712228f2c4da4acac55c862a9f1114789b43a465285d09f4794a7d10e4f93642d1e6d8a8ad11643ca421d46b910e4c94a2a7215ba3e0ea9)
(br 92
(br 79
(k 7 10 0x11b14a3ee7e8b13d0f7079fa5c8ca024cc7390c99a960e4fd3388a8c9ea3222e0e95bdc1c90246c3c67e8b478af1e33f0d7272967da331b3d93d41d194adee6d13d9f8b33de1627b3f3de22256f783c748384592f3349cf71ee959213dcfe22ad)
(k 7 12 0x2bc0fb9fc1cfa8ea8c8a8fb9f8a35283ac1ca70d243a5c53a9415d566d2b6428b08aa0ea320e97619114549fab42bb3f88a2b2b55a5411f072954642c9fa566d2571d5589f8db15117070811f67e9761aa42ad2a07b529f4a58a5789b5161033f04fe3af740aad2e1173f1471b23e9091d24711405079fbdd0eb3))
(br 97
(br 89
(k 6 9 0x4f4a59020e311559077884a91332c4478c1d2f3f0953fc9c26ca5a54ff1b12e32936838971fc40a7e4e26a6512aab2963da043e942f19e89fa32ab13f32cdc4fce23ebc622f7)
(k 7 10 0x4fc8da844788aa3cfaa3051a862a9f89b41c3c60e222f14d8f14b9f6428b212889213dca11f52e2572712f3f3de0e2962dc818b911909f4a18aa7c25d151e3075089b2369fc547d93f3dde307113789130cb1141e7e973eaa48d87dcfc52d169fc543ee7e7bc1eba222444f64452f3f1274793fbe8fb504bb072369fc567a1ed2b12e46cf625d37092571507da3c7da067e7bc1e9a95))
(br 86
(k 6 9 0x117788ab4bcfc2ad2eef0559473f3d8a38393f0593bd57094ba5413f43a8e0e4450b4baa4254979488b55893c26360fe254f73f0fe438af3dc1de2b3)
(k 7 12 0x12eef2a483acc446564fcb383a5414e9f94a65458a525dde598b326855c9d3f1671b0f63c8d2a306722a9fa2d564547b2130722a3f840c1cf73f519094fcef4b8458ff3f46d665d4acf47784bbbcb338cb40f71b4d88b2a4ef4b84f5e220ef14bcfd270a93c5364f4f14ac6d667d)))))
(br 138
(br 92
(br 158
(k 7 12 0x45a353524228dde12b2183d3477a061ec358f6970f6408faa31fe8ea2e7e2969f28ca693f91a5636578810f646a55a7390c34593f46d3e4688d4a8ab25c77a8caf9188114e51a2da711095268a723a97102a30815192ec3294fa2551ac1)
(br 70
(k 6 10 0x1b63283c0c2333345bbc2c29f29e06465de959e483a2e081575171977a572f27e77c4c888af15e0e95)
(k 7 12 0x4ad074049ad845593f1925621c95838ef41c1ed2b2bb0855bbcb327e334d129083d2d533943894c1c549032b5189f29694c1d2a4652b0bea04ff0c2a59cc1e42045a7e8290c1c2cc9fa59334bd171908b3d9212cd8622d3f2bae827dfe77c645852aa588b13e45c66430707b5188f28d8628d3f2ba69f48fa0289888c069e1029189f28e2355958405034b08151b4e0f1d)))
(br 128
(k 6 8 0x1373f1568dacc9ec5d031664f9334594b14b9ec6e2e2548f14b9ec6e06c31075190e1b49f27a959a87fa2d1b29e28c8db0d2c508a7458874f93914e5d4acf62e26a9fa1c9509f8dcf606d3)
(br 140
(k 7 11 0x28d3d0a313b51b4dfe7d14e13b7f9f6424b4a34f66a9f0da484fab314207f5093e2c536d3368a33051a2947fa9c8da867a4a451e722c4a3a68839ec6c4d94653836a6c9da7da6ff3ec0c8592d2cc9b8d89b7f822c81519214dbfcfaef)
(k 7 11 0x4cd3f22dff4d0671e27fa8d1b34c4445a128d87b204b309722cd2ab9f974205462e93f22d1e4fc8b55895b9c22e574b8db0c2d8792069a41e721024ad1e7fc1cbad30ef4ace64fc83b9c77a56732e8505163facc9b0aea327c46abe36c1107819de3c65640c6d2071b3c495827d2b038d89f7fb4e7aa1))))
(br 142
(br 92
(br 131
(k 6 8 0x9712e40d2b51a0452e4281a2c518a322d86a91164b9033dd0eb30a37395b42e960e34b7b8a5c84f737890b9e229f)
(k 7 11 0x91aa4b323e12e56cfe26045cfd3f21959274ccf78c8c124277ce41f53e59bc4909de979ec442569f6092e25c95bdd670b051bbe461ee5d598ab0da3dd3c2ccba88cf67f01123538519673f1671f12e46d3f59bbd0e13a8b28c9fa1c9723d8656d3f2568ca7ac111960a043de321ecc12573f9ec453f03))
(br 128
(k 6 8 0x7bc0c4ee070724e2aca5a05ee2760626e36b31351ee6da789f0fa5bc0e7a1377b9b53691847937032a60ed3)
(k 7 10 0x12b136898b128e57491668985f81cf47ba7a3dd03aac1c4f60648e5608120e7a23e93032a60ed31132074923516599492073527b114f8f72462229f60cac5b8b7458b754c1da6ad12e0fb03839270e303142388faf75992308f26e0707698a329c53a2c9a93556a7c3dd2712e7d40acc4e853a049f94c0d8319)))
(br 128
(k 6 8 0x8fcfc9188f1ee8fa6e7ea915629a324d84ba6e5e11a591b67aef13626c992b8f725c38a2d563dc44cde2ec6c24e9d7bcd586b3)
(br 140
(k 7 11 0x14929c27a945190656897b4c3d90f4b5381c5464dbfc3fd4e7390b04568e260a5c1c5fe4b87f984a1529353fc8896f4466a26aa3485fead60a7c7fa165594a29c9727c2b53e5389d3fd2e8b23625e4297a6c2349f2dce64e829e976f51dfea360bbc8d93a4d5114f89a92738a744e93e4b9f47ba858614b1b09756aad92b3)
(k 6 11 0x2752eb33bca934c608c139a4e4b8c11827325e421fec14f8c959851b04b314673157270e64e9fe1571364a5dde0d322e567dc84f7167130a989d842348b27d82ae89f2ccef4bcf622ad))))))
(br 86
(br 142
(k 7 11 0x6d81ac49888b83c8420f21699e2146e73c53e2ac45a169777851b9c4fd2188bc4858f783b4d520f722e32970854987d519164bbc45392627546e714e4996ed381ae48191124d494f9f213e459d423293598934d53e9d13eb94b8932cc4450e9f05cc0cf93a89f2e49d9aa8dce25c9322c7b8a3212f749921889192631b10b3714e9d9aa7da6c1)
(br 100
(k 7 11 0x78a94429e29892e3c51142d4a15678c442acf7099fc846991b29cfe2367b294849e33f4588bc1c49e7f1120e4fcf7095190b11e55c24694ba5426cfe236a515684cfd1646ca55789fa4f11157094bbbc4fd2115e5044dcbda6f1838af3bc8f1411372f83a26f14baa452ca5a8caf25e5242484a5d5614b4594657c263615e44c9545cfc4b8fe57c1de2b3)
(k 7 12 0x549e33f3694b2142423cf19088f54c1c4fdf673921126a9698953dc69c86aa12e1854a25e0f2114a838a54ba7e3227f111270713f47cf641e5ea51165192e54c9f9ee2224e0e2acaf95a542dc6f24c498df2b8393d486229f27e4fa26116b724c3688b3aa7e0ea90932555e4fd1612f52a2c9569c5de2b9)))
(br 82
(br 92
(k 7 11 0x7d12f3d4bcb11034b98e8d2063bc45b1d033686d9a827d17393053d0973ec9642206790c73eb049592b4f93344d2b4686b13e5e8baec646384fd7516277211466393b27d2f45d749f9079088b95d34fa2568ba2c25516c746bc4458f645c3da168b0f658a17253680cd1f45c1c47d168ba062bb19639ec2158eb111f0b3e82728b83b1c499564594f2b14f0313d4588b53c5d1ad3)
(br 99
(br 62
(k 6 9 0x166a10589f2b35089ccf51b230a158845d749760c642766722e322c47b19c8b3e64af11079e8a78c8932169f28c0c70b479464faa64ad3)
(br 146
(k 6 7 0x25a26aacc927a651a641c164f73d649e29507ccf49a16649ac4da12a49c77aec2c22e9e3b88b9ebe4baa1)
(k 7 11 0x8d4644bcf955cf4ef0f955c0417556a111a2ac60b4e7a216932acde95096db42ecf51210eef0bb1350820ec146cc464cf52a27b2f32497a672d80a2c34e7a2c53d5088d3c460b4c305a73d4aa03170b14be3216665226899692b05599c7b4acc519468d31a66b2ac6991a2ea2c6491a96982579ee7aa7)))
(k 6 9 0x9688da7cf99ea2481836ac53d4f855c95f2a11197f9f45488927a92a569512580aa5563c445aad66c908d26d165387fc0c8d9feef3e8af91769bfc45ca77390729da68dcf52ac1)))
(k 0 0 0x0)))))))))
(br 141
(br 97
(br 122
(br 74
(br 96
(k 7 9 0x3ca0ad31150e68a9767a0e68ac5e1ac90fe4f50da59532461b5922e8df3d82acc7d89aa0c4e9be0ab11054e448e63034569a1fd074544f8de1762e91c0c95a2e039368bb5981c167a4850526290d2c87a0b392429cc0d3ab5)
(br 81
(k 6 7 0x32505113370ff2317e2b8448b53dc5cfefb0fb415122fcf60f6bf91bdc2b264c5df62fe0a0ae8bafe4707)
(br 66
(k 6 10 0x45c879f629a91c3e865faac0bf869db3132876cc476c554226a25f5b919da7b0df0782ac4a6a6a099869fb35328871bd4222aed64aa44ac5662a98c0e9a2632b485dab5)
(br 76
(k 7 9 0x2b9b60a878ab27a86acd928b11a7f0fe0fe69cf4c241d4d29a6d27298a34e62634d13e3f94b8ba0a91cf606b50fe3687dc1cb3a3843e62fd9a84f34c731fc3fcfe460ea39acc9e832dd5458697c3f9b592a9)
(k 6 9 0x1b696ab0439cd39247035ac1c599624fd15247035a8ab22e8190f34cbf9aa85fa7b08b5587da0a50a744191a5f9fd6214d87a17310e69cc1c9ca9a1bcbea9a5d98a0f0314b29b3781c556a8f)))))
(br 84
(br 81
(k 5 7 0x13e2147d5fc1c11a429d54225e3ee7f233e97c698ea2474d46855bc476a850a89)
(br 91
(k 5 10 0xa5a6e48cd3143379fa3e34d238383b20ca12261e87106b108720c78a2e0ebf)
(br 76
(k 7 10 0xc90ca21d6a9b10e3f9233b84b49b2321f3f4dafc6491710a26b57268f732cc50604f418ff234fd7e5f0c934d0e3dcb1418b53253621c1f4ce9b1a633a0c8b5fc1c09af75a88309a24a96a7b573ea1d921347e89b339f57eb3)
(k 7 15 0x274de64a6c83284879f6649f426a8341e1e7dbdc10ec91bcfa1bd1abf09b20de20def12d4c916a648b20ab7896a6d12fa8ab290887c8e92989449a9b24a4948645d351da7dcfcbea143848c6f9893a835889b26e7d855e3b318798c92a6aa68789934d989344d4fb98bf5ee10d4d92583a2a4d05b10d424f8fb41d3643d173f0a4cfe4a9885f9abf57e85))))
(br 78
(br 89
(k 5 9 0x3dc9902866afd7bcb460c64978ff2302eadc41b0455906999ec1417e7a1bc83839eef1)
(k 7 12 0x1824da1c52cba37a3c26e875a9a64fde227eadcf60ab7071698ab2de6226c839189909e9751eb516ab736b9410d27c8d5616a789427b1428726d6e11a50cfc7f51a0427a8911241ca338ab6f15b841e1e7313f87a0ef113f8288f11ec10bf3fa5c0d6a2163961f3155a2c26e87a9681a3c21ec1a5a0d620837ea7242cc556c71f6264b7a168f0b7369c662106f13ee0e3c48544837b4c8920d829f))
(br 80
(k 7 13 0x2d48797e4c8e28b2061f58ea302fc760641c894758e850859c84588f5a90b03a69fa768bb46822cbab511651a3426f03a691a4c5fa76a16e25904cad5662142657e10b592e8bf64a2cbb8b8856394d4749ebdc9ec16066d10a132b55998e296fd4753d8b880cf491aa67d823cbab59ea1c1ee7af728e068105d1b58a23ead86d9bc0c63a071d3b45f85fcc4be3dbf50b35)
(br 76
(k 7 13 0x107041e3b535ac3c32482a0cbf5b8306a646c3d4b5a83f53d649e2b71498ead5031710a7888b6497e2155620a7d9e285588c92fd465dc340a39fa3ec95b8fb5885f06d3fa6c1b4d33ee928084c69a6d9ba3d6b0317e1348d1f444a145f9b5921f70714734cb74d97e6d5a840c9ab560a7c225235592358887a0d8243d031027b0cac11064dc8d6ae504f1ccfa1748e91f9697e651e2819356ab3)
(br 88
(k 5 7 0xc7106e51ca8f18e2d48d2ad1ea30c13e88d1f6060bf3d9d48d729669b)
(br 90
(k 7 13 0x8f21e608f18389f9160e34748c8fadcda870de28e6f479e60606f3eb05661ec87adc3cb05ca9b0f18385f91547a062e2347d0fa409fc40a3e0624640bec4787d23cbf0372a8c408a6c0c81c54f21e4811f54641c815b88d1039f9b41f48d78c1ce21cd1513747c0c816080fe69bee7e6d0a8c163ac11f682c1c5fc550a9f)
(k 6 10 0x13e2ec72a1a8555864a7c1c4f627e5f91b944f88d11b4d1165d214be156771568b1569f38a2546c50fa42882a153e1f546c1))))))))
(br 126
(br 74
(br 130
(k 7 11 0x4d4378f2b328c6796638d2447d063786f9289941c9ac9546c11159a88fdac9fa2b355f91f2fc4e9163997e16f5f9ce925d1273d9bc9ebb566a10b3ac93d0ff354182ce3f3d4960e04ec7ccf1fcf76b11f598bf67cd692b9)
(br 135
(k 6 9 0x4d4791297687b9a83dcd57ea10ae4d57e9581ee3f4b9f89b4ac42afe6267aac0ca50cd45f97e628386f2ac98a4a9a9959e2832517e2fcda0febf67cd532a9)
(br 125
(k 6 9 0x3fcfc7bcbc5c885548d31fe7e6d0ee2857e1473f2b9ee3f9ec429422157227c1ce8ebf51843afc6f54c1c4968e7b9722227923546c113e5587f1cc92a1552cf)
(br 115
(k 6 11 0xab2624caa45582866285548a123d726d0a14285093d3a51850cfcae3f89aa7455ae422e6aa18f9ec275722fd461165d1bd530713d41d46c109890a8b548215528b5589b21abf10d496faa0c1d46cf)
(k 7 10 0x67bdc33def251ef0119f134ac97a2e15992c5d0d858a91525c9940f6b37ba866a0f6ab2cc10b078b9662ce6aa11163fa6a41d464c53542aa682bf14642d5628d7245d3526a8526b0322e9ac55422acbf15623c5d5c9b45590a51c549aa067b146c1a58bf143151ec479470710751b0682d3)))))
(br 92
(br 78
(k 7 10 0x2f5ee8d1315e9526520e4ad073c61a98a147da263c4378f6a1958348baf19e83f91641c4c898c79ea1ccb351294c4f213f4c4f34b073368f7696984fed33d4adce4a5354c5f6e5045966659a878907353967a27ee531ccf2cc95c1e9305)
(k 7 11 0xbb27c13f0543cfb9f90f3ed0595827ae760a8c9f729f43c952bd19e0bf2199ef15492b20b074544fe9682c953107b2ea4a0dea95fcd54234cbf454788f2508e55f9ec7d82fc5da623dce828a95fc1d4685105458a4c15764544397e855483bc344359e8290d8a93556305154153e8d))
(br 80
(k 7 12 0x4950abf1768111a3dc9293124a82c1e924c5259aafd0a9f2268f9139889ec14814e9055dc0c4c50a8a9155db1c2fe4a2341bcb7928f72fc1f6a32e8575f97e6a859885197f450ea13f45c45d4d7f4142c960e4bca344c429474b226f114643a7ae724a46afe2aa90ea1ef4511f7b93d89cd420d3523e9a9bcb79ec153ab3)
(br 128
(k 5 7 0x514ca8a85fb3cb372aa4122bf4f88aa0472a2a915587ba6c83afd52bd20e5982dd37312cdca9d)
(k 7 11 0x1365f94b2fe7e59aac699f62cd0720e855fa7d7a30439dca990cf7d8ed789923252d3c467a0e8ad057ea93ec945489d47966166bd26441966a91e296a7a4f65e2cc41966659aa762613e55af44d88511ae5454faa90b73ea750e2344e9c4235f6292cf275ce305a67d51842922bd11a3c50a1e28519ee53e9354444d8854593246d6442cb799f354291b3132aa57f0d)))))
(br 118
(br 131
(k 6 9 0x11e4fc15231530f10a5a9f64961ebd09f828a987892aa5f73f16a789418284ac950513ea37d84ac142852a54c961f2b12343cfb3c5623ed4643cfb3252a146b90854aac413f27a2a760b0d)
(br 134
(k 7 10 0x34c4e92ac90a3146b910a9dac8b3276a30510a4bd4611285549314ebc45496247c9f5585593ad329b194151f0b11e2ec5892a85558b14d8732464499e850a6ae516f14e84d9128554c3c2e4b126227e32788955897a9d47843d564faf4a791e3e8654aac4256462559e25512a94289534cc915c28f353a8a942bc546fb)
(br 125
(k 7 13 0x9505a8ef210e66793136cad2a262732ed7a12ab5262b10829cd3a3fae458aedca8f04faf4b119e4aaa410e4f9363bb3c3bcfd5233e56a19283e8e244d122ed06bd8ca142e51222552262574a9191124a95dcaa3)
(k 7 11 0x51a544aa842ccbda08712166b1922a678b759828ec2b94f5cb050c73960a2e4f112a549433f48ccf9294d3c45e9e28933e330f0892566211f2511f1972c2c558955a848d2ab12a40ee4daa59ea10b54a943310b1639ca2257b19429190ab67c4d46f7))))
(br 114
(br 125
(br 96
(k 5 7 0x4345aa643f90d589769b1124a8993e82ea547d5a8a4c351aa317a4492a1b5729f)
(br 145
(k 6 10 0x2fc4692a1ee86a557eab2a49d26c559762a4ab2ec9e2ecbe3fa643b89e1f4772247b3f93d1578ca7b3f2f84a91b392a57ea3)
(k 7 9 0x254a30a986a144ecd45a93a5c89f176ab428485a63fa55321bd35216626d0fe2c4b916295ac85ca766a24ebf0f72fcbc8092a275730fa684d92b592b2a302fa75a61dcbf51d6c314955a89558886a8c9d5c9fe7e7b13a5350a4c8bb25aa92054628d312629ec8428c999ea63018b84a93eb98289ec25054666a89)))
(br 123
(k 7 13 0x5aa6c2f60262aac8e82a61e314b9559135fc766243e4a8289d8ca144167a48cab628b524667c3e4a2cc3ba1e4f99eab0a5cf59e4f646b580a6433d2324667c0d6a27c4ab3d562e4629cc899728513d4b48d80aa57ea314b40d6a26e1e8285ea7c46a8e32c1)
(br 129
(br 115
(k 6 10 0x11521a9ea6e8912a4dcc44c4fe4f50d0895193731b7a3c26420a5f4eadcfe4351943889077289130d4654610a5193471255373f0a4aa5193e846582a310d4f51351aa5120a382cf5310a354c352acf)
(k 7 10 0x16226d470d147010c551c648c8b10b74e9be1a182b32c52a4f573052022e60a19e7d8c9014144f93b193788f11f4f1825bc7c478fa4052acf09521c9b2dcfe961b4b3232c19b83fd3c4ab3e46b50a90fa4aa749b27d0a1133d29a9ec05322741b4feb95b8b927e25662b51194c56a5c87b5ba751ed3))
(k 7 11 0x53428c99146c14acf44ec64226b256d6e33d630d042cfd4616f2b1465bcfd3a2749aa8d1260ae43ca829696a6992d25f4d918b348e0a2acb6a5acf4789927a28e3228c9996cbc26467912a996c44519324ec16262d498a3c5aa64b719e5baa61f01))))
(br 120
(br 98
(k 7 12 0x9b0bf7ba0ea321e83a7482a5a519054ec5c28d3a26aa6cae0a1729b840ad5ce8f11e0813d9173f4e936b711ea7a8e7b031762fd2210a8b27e26d0239c5ca270f45add3a23c1de5e8791e5fa15562ac44d12bf0bf2e9222fd0a7751c345185bc14a3818a34c5ee146fb14612ba69c4da86afe0e9f)
(br 90
(k 7 11 0x1031039eae44845caa61e45c42aa49aa46b981cc445a568bc5495a6a089c0cf64c9b67a0cf95a0e8b13ab327d730516641d5241d0f20eb327c43d7e2ce0aa117e7bae4da2e42e89f2ccdaa19e8508a126d530f8e867a8c45d468b0de4dacc8e907a690733d46a90e6519f67ba7cfb25)
(k 7 14 0x4f867cf606a10ab4593eb913e0ef2358c34226b7136a3388409ed2341c5cb3c91cfc26d524fcdc4495b3d87b1959f2f113548894fcc43888b5c91365428b72e48f0b7448855ca1c20d5259ac41c53ea39a8b313e0df492dc9959cf483837c1d3e2dd66b90894fd6e0e256d12b72b644a0e1bd9eb94593e13e990f6194feb759c360a9d)))
(br 123
(br 94
(k 5 8 0x4742763a26c8092a62aae227b23241e3a137231364fc1e4a8509b12a7da7e4ac1)
(br 98
(k 5 9 0x4653110f5a8a35f8772fc6d2255613b054a93117f074fc8452d6a1fd365193f03)
(k 7 14 0x494a59531d0a989a228ccd4428b954c8444c91cc54252d7252d2380c0c2759e608852e44fa7420ec91f62153b23a493b4d64a95909270405927b0e6993048397e5da69351432fd1639a64c19ea5491a429aa7566203232cc5c92ac10a4c053a0da4ec052b3924a8c8b983a158e33c3ea54b91424a9733d13d3e949468794ec660705)))
(br 125
(br 94
(k 6 10 0x2d5365593a7b0ca5a85fb16128c88726c33a1eab27e1a17e951475fa6c9f92a1433844a7c86a6a9d698274da44d6ce68f10d4e892ac5361e48b81dce74792a553ec11564d9822ad1ebb)
(br 134
(k 7 11 0x123589dc9f1021d48508951cd5054f883147b2a6a8554a742ed564f848a242257e7751b14828c14f931263352342169223c993045fa16a30558842afd560fe6508743d0733ce63fa65520b6a6afc5f95b535128398291c143fa344783aa3c8623c39afcae515252a439cf6bf3fb254695)
(br 98
(k 5 10 0xbf3980af3d9f97c2bafd461ecb9246a33fa5417d4628cff03088a8d12147254160e9f)
(k 7 11 0x22e9acf43f99eb7a564fd348ba424ae229a9532d16a33c5da354206f47a84da2d45ca74225014e95c224b9609fc2166a88b3d3e4fca32ac40e9e34d039ea0e8f08f3991751afc3053e5f86485da693aa3b795c929622fc4f62f3f3d8b9448b52c4b9918519633d609fc4f842d24fe24a21692bf0b14791727d833d2430739b3d2b05))))
(br 130
(br 74
(k 7 10 0x24a879fa5ed328c9f97e43cbf16a6fac89fcf50d888369832541d0db795c444f61cc5fa2d3210683ae458c350a22d831f22a1835b4352b8b82574d5a9727b225155f9fc23c3894347ac4ab3989b3f895a0eb52ad1616b4941d46cf)
(k 7 10 0x5db1443447cf6de679194367e28447b141373f4e9630d36c0c0debb508519f49ea856a12244adc06586a256e9911a43532ab1032ea6aa1628cf10344cf48393d5bb151919e26c8944c2790b5b5bc353a8b))
(k 7 10 0x11512abd12ac518a2a4a34ac345e9194758a31450a562a1942c4fe8d868c50c58384db16631d14262858cc5074ac54328b146c36de8f083a1ca35c8a11163fa562a2549b5e84dc7426e2a956285ca7443936b10fa4d912a30be132a93fa561b3f028c8b4a84ca2ca350cf410e51cf513508875cc756a15251a561acf)))))))))
(br 81
(br 103
(br 74
(br 90
(k 7 10 0x91a96ff444204990f65d9ec0488878cf478cc5fe83bb4839fe7688ba069a9deff9e82ecf6031514d95a024ac164e7492bc409392c8d2f19e89cd2423d238ba573d83c1405d9ebc60e1760205d1a5e33d11710234adb2b789f60b25)
(k 7 11 0x839ee0a24707415daa1045a360a22b0327a46bf50573b04405254f62a1e255a2e0a2648b2ace78688b92386c1c41e9641d0d91ab44852b7fa1aab76b24115a0bfc9e91b01729250e620e789ed173d234429e27d8288b93145d2573bc61a17c4d9d4869f49ac94468731fc4de824b3a8f717098a4af12ac8d54a2c9fa2e39c9ebc61a504f19aa65fabf))
(br 86
(br 119
(k 6 8 0xed48c928e5849daa112510a23576e5849174961ae71da84aac889112471d8188f21c8d216124cdfeb5)
(br 114
(k 6 8 0x23286c8c3fe1276aac495ee2827b235febf1fa12946c0e121f4bb2164ae7083c65da4ac5dbb491c0e12a113e4782fa4a691ee7f919819c50e4251ab5)
(k 7 10 0x1355247143440d6a92bdc4344490b355f94926b0d49592fd1074347149592ed1357684f8eafd5f83a912fd075438731fb4b44bb59241c81bdd6ab321a22e3fe82750eae70eac97e821626c9768f71fabf10a215fac992889c0c5252591a6ef73fd6aa9)))
(br 80
(br 114
(k 7 12 0x494993acb410931aecbf2dd0a26531494eb1d2028c884aed020b36d2ec4051684afdfe8d20e2d6062d444e069ccf60a0811d606b58c87121491a329ec0e129d0bf2589d91891aecbf408bb20a1ee7abf7f82f8ce31d052f0ffa493d839ec81c756e7d1fe82a0e2967d12591907a59d5662a56a41498bfd76ed)
(k 7 13 0x17e2750222e0622ef159c142753d4084653d3dc151d20ee727a73a06064d50310e174f64553d49502f159839c81a0f1d439f492a02811258e9d5524551d25a2de3b2b07da693a4d4ff96c65deb516a409132261d64a812967bcd56607583c9552494455665d8815ac65deed))
(br 62
(k 7 10 0x294b11ca549620f741e32e560a342956643562f121a465255290d589033bc7eb9582e7092aa5fa09e733dcff21a92aa5cabf16681891a052d77848e7b0372815140c5e0ef13bc5ad23599de41656f7929072048ea5b4924a52e7a5265a4fc8f4f5078eaa427e7a4b53da492513f3d83b9602b5)
(br 68
(k 7 11 0x12d3f582e7152bf192ed055a2dfa768ed64a143a9da828c172a341933d9a8b3465da103649ce22e7378cd4858691727c3b5e2b31ce55a2e0a72a7411b012028b828ab39c2fa273d157017e8f10a955cf42ce2677c65daa5)
(k 7 12 0xbf2c478a14589928d25a2fc54b250a1cabf17ec946816592b352846b948e92d47477a073d468549ca8d26a3c9e8812cacd6b011da428e5212768b14dc351a16ee53b46088b4d9670d4e88b23427691a6ab6c0dca9d081558ef5b566ed052dff6d729498ec047b9de1e282cac72c1cbf8ec956a71))))))
(br 115
(br 134
(k 7 11 0x7da248a9f5521f6871ca8d11b3f1fcef56aec20e98a46e511a957d84a9ec838f69f03da55f68d56afc20a9f44923838814441fcea873d82557e3c55a7b1e3079285589f2ac8127a250715948dca4a9354f9027b7dae43da2a448fb22d3a1167b4d4459d44f8eb255687da245656f3f9254f9ec4962a0e6890ae7b7dafd2ac9)
(br 114
(br 92
(k 6 10 0x829331fe0f1711d819fa282a58283fcf42de3b414cd25839f44f6068283fc749cc160eb513aa688996844d250782827f354fa74ad14b2d8c8a17e87f23cbf1029aa7e4afb)
(k 7 11 0xa107f3fe0e7d1317f952b520a7d8b50fb194145291941512fb9f87d3f413d12fb979317f87d07d3da843fcfb5294d47542890f6ad77aec7e9f60f6955a87d2ac9888b9cd124fd173ecf68d5082ac9f7da242b9257e9497f9ec348d64651b0756afc468fd928969fb31235121f7190817ec94fa08b7ecc417f4b7ec9452df6818a57ea0b3d4a8fb3fd031f692bf55ac1))
(br 119
(k 5 7 0x119494fa1f582a50929eca55d982ad14a2862a04cd033d4ac5582b5)
(br 129
(k 6 11 0x9f8eab441512528b527a8ca94ad9f9febb13a103050811f645c660a9d448fa11e4fcf5050fb2666223c9f9ebf52a294954d44fc755ac113a2d67a13ead1074fad63a2a250bedfab9)
(k 7 11 0x24b050c1172a592bf45f8ad3f572fb1318aa0e7d84aafcb91925cc1c5c8bf2e4a59abedfaa90fb0fa8ec1d6a3ec83d242e4bb3e87d22d3b1910711941d3ea53e81f60eb92fcc14ac960b210bf3255a8a9f6292b917e2749560cf45fa7a5cc1c5f8b5838aca55821767d52c960a27a5d9925ca245d972a527aa492ac115a4f52a5f93d648a55cc1c5c992324956082c2574a8fac12ec1853eb952c95fb17)))))
(br 127
(br 118
(br 92
(k 7 10 0x1232d412b3d77aacfb1397798e2d66b191155a895d0556919357dccc416968a8b1508549ca8722a54a969f5ac1c2530720b3d4c62e177314666a089b0bec9cc1c8a9773172a0c9e9524a92d4c62e13e7522a98a566af1)
(k 7 12 0x1c55a9f3944fc837aaa4216623d62a951218c9ea3d55272adc4f90227ab727aad909522528abd448c8b9e254c1d6b3d139484f11995117cb2a14b2bc5155a957314ab24275ea2328545512184f54c52a22af51ea7d58834d23469929508369992f554b1c31e32262ef2a418e62e5508919f6e53bd5a14ac70a5969f691aa5eabb))
(br 126
(k 7 13 0x394a51565fab45f9829517612a50b1d56284ad6487d2547b5f94b12abf60d242965a8282d956a578ae431e7a998c72a4a12b48a97e60a56831304295c8d1ed7e26694afd2a252bf568b71425495a7288d27c7b4aafe7a415730712a3c47ba66bf4584197f3518ea118252cf15fa55333122e45d924cda61822fcc172dbc265cabb11252aa65a1158bb244562ebf1323eaede2f5)
(br 122
(br 125
(k 6 10 0xbf24272b049a9cac511645c3069f214d53e18c9695cbb5b5ca710c5908bb728bb8ba0c6284f8a94697c7b5f8c94b5822c48d2a577490be3d94d1573d11798ab5921ed7e192a693b3119282ce58295)
(br 90
(k 7 12 0x45d0327e83c8446a5aa939496a0653cb2cc6424a5314b5ca45d0322a94a044cd8283c8496b96da7124629691cf60e27e624eca51fcf72ee062524565b4f50c838818acf4235164f88d54cc62e48d2105d9ea9b310e61ed175dcb5ca831239e807fb0a35533d8b93105d91cf40f35352cb5cb011324fa2a27c4fb4c56a9a14b2ec5e7ac92f878bdcf627d829522a17c418faa55d8919fc91ccd82ef)
(br 139
(k 6 8 0xa92eca7a97151762ed1b231825dc145681f506a95dbc42965a20d1a2932d56b241224cb165a22b3d3e878a7d5a1ec94c1d310be3dc551abf)
(k 7 12 0x2ad5ac9192c10ad60afc304bf106b7358c5304fe2fcc17b854c8cbf0f6835d9f495a024ae5a4b4bb98872b14c92fc5fbdc549cabb9e9050f1a6cc4b6c84808a517ec1b7cb4629925d923a58c52ecbf219633da7a646387d549ca17e64aa49e8fae53be464d45fc84ef788274ad4f8c746963311522ad7689454639921ca77a0cab5da945fb065b33))))
(br 114
(br 128
(k 7 11 0x5053927254898a257641d15629154c48aa62715fa342dcc79c863ce60a9d13a4140f64d46afd162ecc54c898a72b90573151abf08946aedf74d1722dcbb2acfb528829a6b91a6b710ebb3e8b907d69add3a13e3d94a7d0e69d1239785f294ae2ecf65d5acf42ad4a4682b9528d2e452aec91b15f62e4c51725b88723577231725da94fa3144f49b91aed3224652aa418d0e38aed6b2d)
(br 158
(k 7 12 0x5fbec7d2643ead48b9f64c8bf3e93c48c3ed2d6b390995a8ad5f9cca097e112ad0fa3ca95f62e4ad14a7d5aaec4487d97e7383c243d8c72fd2a14abb4487d20d722e44a8218ff172d573391ce0f051722e4bf4a85d6285ca0ca134c4fafcfb15)
(k 7 12 0x4244565a242fb25b2b20a8ac1edab9041edab590a2a1832b24307456829194b2ed159693515a306db217db14a094d7d8730a52c5f6bb968c511abf1f6bb8481ed235f83da347d5da0ea11073e94d4b5f6b982d242e4a53145f976ad968a9a96732ed6a1169996b2d888a788d45cb62b31)))
(br 130
(br 74
(k 6 9 0xa4bec5ac1c45c045292183a2a13eb92fe9a7d2564ae9a8d29a2127daae9280a744ad8a4558e2073f48d150c99ca57075a85aaac50d6a41e769f5c87322f231398bc1c565618bc557f3d)
(k 7 13 0x16e9d16e5da942fcbb9ea064f50763a84206834f56a40cc7468c12d4608fb2d4e29f22c50b1d3a27d0316252b1cfb190fb96890d04a4cb43c9f64198e4fd34fa20d171068b9e92112b4fd352d116409074fcf56a107214d46391629a83a0d3f4911620d8e20d3f3d4eae42c85a94a4ecf5021f49d63c0441a5620652a7f4914d41cfa106891c53b211f6268fb4ecd53e4543e891a9b494692b4caed8ec5))
(br 138
(k 7 12 0x1314049acf4648b955a2c8085cb4cc99ec5c419e246517699f480a7a12b3d9a9294c446c04809724a84adceb22542e91b014196134d4b83cf62e2465ccf42b87d41c66061e2419fc4d49f27b235cccc55906bb77ad43e9032031746855b1c96a7aef27e6a1565acf42fd3e7d12381889778a5c1c418f6bf8ba352ac5)
(k 7 12 0x26b1940499982ef0c18ca02779cc52aec98a02a92061f48d63863c642edf709a48c91cd0320f093c52a31c9518e4a95c91a0e52d045a8bf638f1778f14a9ec2255a2d4fa9f908c705dbbe02052ccc7f91a9aef78d245d84e9ec31a95e252c4ce621077752bc53e63c865a176fb1f627cef568fb9ec24638fb10ab54fc642762e4f4348e29d5a8a514a9f7dbc66ac5)))))))
(br 91
(br 119
(k 6 11 0x3e9daa503ec0509729ea23a994258a425daa11ea7693a3d54a0e580a1a991761412ea1a898ac258aab1ea112113174bd170d62bc41f54a20c50cd441aa4818a8f5283234558a455033d582b5)
(br 129
(k 7 11 0x7aa0a3d531788f59bc5c829fa0faa12328372d041f66e41c7aa9506b50b97288e9fae523a7e87f7ac5c8e93a3ec2499508f5274c56485726e48dea7f5acfc20e0a78844bf49d315920a5a6e714eb14729f56a9f)
(br 131
(br 95
(k 6 9 0x4343e88eaa56a15247502b515b8ea145a9523f9f62ef50a0aa6a942bf44283c9cca95a8b53e81ed728520aa09f5fae5)
(k 7 12 0xa594b3d4b32a592434b30fae53d5a61425a9a6e51a6a92fcfc8b83b63278d4c5995272d05061fb1722f0d28ee5698c93b464bd42d5ca3f62ed39f8829e28a9212a4e5a0a0c2a50d789cb231020faf5598a9a468572b4e9e7f1e21ea9d4085a93af19083d5029d08b78b161aaf1da1dab90fa4294a838296a274b53159213276c342e5fa86c5de29f))
(k 6 8 0x699930d1a6b316aa9082b4d6634cc9868c928552ed1a60b921556fd548c934c4cbc427a7d225a6ed86cbc86845aa5fabf))))
(br 79
(br 139
(br 125
(k 7 11 0x444ed0d6c91112057e2e4c53f9ec568fd444ed107355c87b4fd8a26a82a74c52fc506b64a8e2ad64a247e8b9408949fdda21a9e8af92e0c6364c1c1ea92cf4fd0d692ab5921fc495e26b5c841cb47d2748d192495e2ad62a947ea7a868a521a9ea54ad929471021e4716494b83079528950e2ad6498cae09e4f4f5434fd30e0c86dac52992631124aa22529ecfec1)
(k 7 13 0x3b47ea82282fda3902bf2025698a4a95b58e4a24aeda5b24608951f48d5f85cbf68e3d460972fd408fd5299224a5cce5db0521a7e9154950d24afda394a4c539769470b6a562898c550d1da56c9592455052b50d28efd5fbc484a02406829b8a57a8c12960a1eac5788fd1fa56bd59303115848a54560211586b15e2ef))
(br 157
(k 7 12 0x60a8e24ac12e5023954b052d4469eabf056c95fac916a3e8c52fc813261af10c53e91a1831914af582905294c5788ad1ea996490720283a6e5b53d8cb94628f16483ea95159bbd56b0315a7a880b251240525528b5282c9988c924b05608b520e0e2027b3053141d7ef7)
(br 151
(br 125
(k 7 12 0x16abf1fa76ae44ab245f8f15c8ad2e4c5324d67b9ec7295a0f2ed095275e299cd57210d9fc458a3f4b7c343f5054e95a4358a51404869fa82afd928906b1ed925247ea6af10c7335c87b2358aa52123153d8289edbdea5bd4b7e9de4b6424e54b7288d4445685f4ab261ac1)
(k 6 8 0x3c4c922ced202b51053f6823c4a91e2635acdc4458a13a5698a8b44aac282c55590d454c5788608c58ac24528c58ac0480bdd6aef))
(br 163
(br 125
(k 7 10 0x1031398287ec0e53831722b592631ca4d55a254852fc1c66aad648a0bb43b4ea958eda0cd5720bfb58c62fe7f350b995c458a890ad6486117c4b4ad3b4ea5b0ea3c98d724d58aa525a92925255fa3149512a638284e8959ec145c95a4abf606292fd27a8cc15ca58c3ce0c634461ac1)
(k 7 11 0x2ac60afc59982528a55a9db05141608bf12ac1256a582c94728b514b25106ed82c645a98e2fdcb010e560909629062e43892a8d20e0a1faa5315e215a8b648314b7053c4bb9ca3ec65015ac0c8c939828a53b5e2415823b50d648958e53f6823f64b0516a64bb69628292c157f07))
(br 123
(k 6 9 0x62bc488c6505182529191c888a6b193dad48c8c93dbb4326024d4c93b6323b4c983d042b5924458a4cc62993411925cbb512ab2029991d41459a623dc4421633355a93532682bf)
(k 7 12 0x11b053c47aa966294a464f560ad42b4e23d52a80b248ca0a262f150505a7a0c2e5da296ed5a9e22e4c1125609725aa0445a4a5aa9420d72ed828b50e24abb476d2c24b057a933495fa76a0d925042d60a812662b64ac95fc1c869565a9412d488bc58a2748d21288ad582ef))))))
(br 85
(br 119
(k 7 11 0x4458a9942463972ed18e4458a15abb3161276a2476a4a4652d88a02a5086bb4b55c98a2542661a1ed417d87780b14d6494ed2e41ee02c57bc8ca093245612254ad3dc9695a86bec476027bad5720e2870ad224e23c97c8f11e4044ccb6a212d7da12893d4be6b13d288a59687292a7b29602f76288496a8f0a56296a509dc15984a24996296a5297d772f)
(br 123
(k 6 9 0x809014ab1452912b90a12249540532c71ca6498a1e32f324c552a3c628c55292a18a7b2958eaf0c525532227319d84d52afd4144a98ec5395122a47db9462b1e46bf)
(br 125
(k 7 12 0x1ca8f1726490d62cfc5488d869cabf11ea5058c3450576e521aa99f95e214953944fdca8d05691b3f72d057f2318a5f8f50a596b1438ab4829ea95908bf2e456889629dc3da5422499628939e2c52e478b252a5f1725f84ab24c578a2e1a2e4f50b94a90a2e54afd12b0d548850e642ab4a91fa86885a488999ae42e91291b14508634494a2faedcb2f)
(k 7 9 0x2947694a3b62b4727611212ac92bc15da51c76a66b911256b25fb3f10d7893f1ca458952362b477eafc969321ed6a8493d132455170d788852a4950855f99263a2c64889638855fa641ca9fafcbb44c25fb2f))))
(br 67
(br 151
(k 7 11 0xed3c4549666395a7888ac25cb3713d7e9e2d32324660a396024c519141264b572c0646394b3132c79bbdc29572204bb8b8c52e4bb8681cd6ac510a51e960faa51ee72b9031a251a5aaedca15ac9063448ad5aaec52856cd512b954bec1ca7ab1cc5508c57d94b3ed6a0b92062ab53c462982788b580c8c4494a48ca562bee662d46296b011da62bedeeef)
(br 139
(k 7 15 0x1126098a0897dae5a60f6fd3b4fb0fb72b15422b59234cc91235cbec3156a2a48b649a67d95cbf3f0c9808b34dc59b25ea3c541172408a5599e2294ed2cca92056a2cca964d2c3da83231722e5ca59b4e0e2ecc9314394f658ae434d4144872d06462e4f74f7d9fc7a84198a60c14f107a95aa0ad552c983976324bb7da3c789234556a2d4f1052904892b4fefb5c87aad582ef)
(k 7 10 0x1ea76accc73944355272bec82a2a1128d2d4c1282b97284696abb305eb0321a809722d5ea40c5047b5c8b123456973415db942b489469925caa5f73f080a858e504c50b148860a362b0d0b55cc06662848aa82b530486a021ed417db14fe474910b97296a62d05eeef)))
(br 61
(br 151
(k 7 11 0x434e51da15aed869cad310912b417e9e2bf18a5d9422ede2ef29298a32778b580bdc7292a274a6a2291a344a9dea5629272b231495888955297c2361aaf6083c4f26b5c886a2c434b52fa559231464a2c2224350564dbcae9511a7aa1a8124640b957efb)
(br 139
(k 7 14 0x3ecd320a2e5f65a9a63d50548cd318a60becae5f0c52548d2847aad4838b9a7bc696058bc5674f919a63144495a2352ac1162b97d9fc698d33f82958a5ca2c5ca05f6af07a9fd8a5081fe1ac11114694ac57d8f52e48689aa4afb52b15e2ef25a3e895869e24744292b0d1f5ea7e815d2a175ca43502fb0e591929454a140bd51abf)
(k 7 11 0x1ea80a6480c247a91d4f6023d5013fad45d84056af53fd3c59a06638c7578f54a57f071399f97e2bc4f52a3bafc2b8bf42cfe1a172629fe061fcbf72bec4d5926298e3ec5aacc62b1ce55fbdc0f152bec996288d1ca86bed820f2fb28572ef)))
(k 7 11 0x284b5414c93f4f116a64c04324be314c93f88d2d51ef507f2bca11828d82812aaf46b15e20ed4796c46c8d921927f1e2af69c1c294c9234b12f85c9825f97860a94839828d14a3f593410ad6094ab111ab6860a3472ac5a6234ad3f6833f3f8c12823d50d4f51ac947bec4561a7a98a1128aa464cb14bb50915404f55a862c35e215aa514ab91234694ac51ca86b05f6ef)))))))))
(br 89
(br 91
(br 119
(k 6 8 0x17a72d0464c243d592788a11eac920d523c53a670a9768a172842556915e8a110955a455a0e584aad3a7304353a52b3d5627af513d869eaad648a52b5e28b)
(br 129
(k 7 10 0x2f4ad27a82bf4699194de0ae54244f5fa829eb170bd1faa52324f5a6e53c8d33c56251d1782a7c8ba1234d3245905105729f47ea0a7ac5d093fcfc1cb4105cb968305b5c7c2e60a0f243d040f67d2930950c15ca295e2cf)
(br 131
(br 105
(k 6 9 0xa9125328fa449fc7a87d72a841ed7e1cc505fa6112556bc4fe9105fc75ea72a643da3e29e7b378a09f478c5cfe9d)
(k 7 11 0x82c7c395223b4f14eb3c48e4a07d91a45ca1ea9156afc14a4e9bc13d3a52b3e0a2941be922e54acf788505caa92f47a82a6a72578ab57e8b0a5769235092508792bb4f5648f51ca495eaa924a7a9caa15f80fda09f5caa11fa7aa949194137a74528b94e92b2769eb9542ed8284889154c94505727aa74829fa7a8fd2b4a9928929b4a976a95e27f))
(k 7 10 0x54c6495669cfc26f414755a49499a9afc283350e6ab4894a282734153acf26e13a569cca0a2d561cc8b5f8991431569cbc22d524e93f52bc42a5a60e2ab458d33f941284c934cf11159aa1b058f8c913a54b4e5e22a28e9f9fe0aa1082a751248aad9eed))))
(br 86
(br 120
(k 7 10 0xff073bcf714a589bc294de224993d92a1ed7e244bf58c5c474fd496823d57624a7f5f8b51da26d6a7f16abb91a1c23e7b9de8b648f73d49528e88a457eab0f50e32522e95112af04ac960e819eeb56497e9f)
(br 85
(k 7 10 0x45cfccf12247cce45890c7ce70b1538fa5e4bd7e135504e69167887282952fe16fd0956488b5fbd46489167896cbc5292b0b45bbc76877c945247b92b3c48c7392afd224941c49f190611fb2f8f9dec926a88a1642e8ebf458870953db3d6af7)
(br 95
(k 7 15 0x109504e65d9413dcbc0bb1cd0e37933411ec9fb58c9a9b3c37c5c1414a9532512b49434de22d930b1214962e264438f695919292632d01be5a64a64912bd242ed3221d224ac3616f524a132578585aa54494f69116a3da659e2d53ef7)
(br 105
(k 6 10 0x7f0af0614e52a7f8598c40ca52c5364c8729c513448fd2067ac8c184e53fc2d2a6f0a5c7e16283130de957e8bb0e54365e4ac2dda25437c2c4acbdea7b0733f4f54a88ba56069f)
(br 100
(k 7 12 0x9292b0b0878e8cf42e4b0903da649f90a261fc4c9cc8b25ea94388b116a94ac342bc7fa591339895548870e645c4c2a6ef39a561210f251393f8e6435529583892c84399529585bb492a5e8992f25e678a08e72544ea74b4dd0efd0de4f8f629677d4d0e21c7b42d234abd44584cc8cf648d0e0a97696a872967b678254feed2d53ef7)
(k 7 9 0x1131de42dda48deab10878c92540d097788c90791c95ee44d070fe3d952f776b3c8192a3d50326ea5bdd3e1bc7b08cc2dda1330b7aa1d762548ca9691a1c4a87f40c32923a09cd0eef0732ed0e44c9583bb44f89491d3b4ff4b4389a9db4b3dbdd9eb5))))))
(br 96
(br 79
(k 7 10 0x37c147bafc225a64948964af47a82e5fa6f828f569a743f5ee17f0b3d5a63dd0d3d5920da1b64a49d038bbd40da3c8e6999e88122e6f92bf60a9512a4643cae440e7a957789d49482a5440a22b97b8399e44f60a9520440a75eab5)
(br 67
(k 7 11 0x7d2f4216f53dc91bbcfab512327976699ca25a655aa6485a464bd4118f0b7e92f25ebe865ac97f0b25e5a616f56988bc3491a5ef564885bbcf725e8592591bd56a1173d091c0cf79e9b481c349e90b92bf60a95)
(br 61
(k 6 9 0x3e892bbcd35e96a9b1ea698f58296a9d1a65a845dea6f8283ec34f7216f564a548296a728e50f79ec1477c346997efd4a917176ad8bf7bc8c2fe4634cb51cb2d414de4343ec752d64c2dea99)
(k 7 11 0x26c9513a325363252abd1ca434fd4a8b52fcd325a7eb25ea9913634c3f90b77b252a1eac934c7aad532631ca5a97a3d4fd10558c8c829930b4a8415eab14e8ef20a4152a28269a0a9585bf4415165d8af206d32ee4619498a3ab51fac934c868b5a49ca69cb50585bd5326f))))
(br 76
(br 122
(br 95
(k 6 8 0x99c8c2a6930b0a985bdc85b4c86a92bb10b156f734d52578ab1ed0b45a549191748c54c760e02e8df2d2687b5dd2616b5)
(k 7 11 0x23a6f13b4fc0c80959928254de4fcc60652c4a9be930b0ef1e2829be2e17c9e9be462c425b1f43ad443b4c8fc1616bb04aa02ab1de87a9869a1c8b9bc379561950eb58e93b1dead9ef233d87b2ac9694b86bbe5e0e669ad53e4c4fd2931d095a4a630d0acd2dde4bcf7a4cb616c9))
(br 90
(k 7 13 0x4dc2c83bc49199ef7067bde4a3dc48e0ef112b2fde22fdef059e8424ca2ea2c3d99c839cccf34d3176a548e91d7791d7b89ec148299e44d7f1d788f12eddaa1025682ef41448c5d67b967a48c6999ee52169792fab84d93682ef969492863b01)
(br 114
(k 6 11 0x6f52485a4f0d0df01202bb07322d124aa0210bacd2cef1ee4b5de891de954058eab25a2ac871bc2ac6f36ce455c9d8e16282c2d2320680b3d76a112a9e8fd9286f27e02d3)
(br 118
(k 7 11 0x951164aa4af710b52cca4965ac70ab0df0b9290b868ab27e57c96725dc14254f767bc44591341576a125e2ca951524aa432585b4c216a99283d92185c945490b1ee970d3a87b4e4a98f652e5e67a168b10b9292b4bd0b86aa52ac9)
(k 7 12 0x1934d11664855b1c1b516c97bcf442c4190e39936a91179ea2d9215c7b27c8ba2c45afc438e6578ab2fd16cf78c343da1642e0a698a95589f4bd1712737a230b5f9410459be82bf3c59efd202679e240da63bcf186855c060a9d23e5797612ac7495ee4be0247d3b45c2adee5d89ec059269cbc12ad39885da84c98091f1bcaf92c2c405921168955b3dfaa5)))))
(br 126
(br 61
(br 82
(k 6 10 0x1db1f0fe7ba7c81892c7e273b14955925648f54c417230d2697256992582c2c17713227491a73119301a08d376cbc254bb0deb9828828bba5ae5e20af83c95a717)
(k 7 14 0x7a9f4b91da1bced72a84448699fcaf4f896a830114b6987155896992715fc9522bd08b097a2e85dacba9aa843790b1bd3550d057e1093b6a6bd22eb96986f4d41fc79838929fc8ba4ae60a0bab978a542628098e2559f4155811737a567acf0de76ae60a08937d05173b5a63b42e60a22e5d3b49ea0e6f4ab3de29d))
(br 56
(k 6 9 0x2e45d97227dcaa105fc2d361da42c85afe4a915587924a6997e49592914faf42ac9f5f8496a685afc9793e85b4d7a950de678f134d3e3c5093b5569d)
(k 7 12 0x2943c897a960a4a9bc0a15dc960a698952fd7a22c7aa4426cea37a842fd36bd149405252b90520b4937a95930b13d50a0a69aa63242949b648f750cdc2a52abf27a4a942d3979051253d54a50b4c2829554afe168714a4e92a29437a55e22a492a02a5648a09d42166fa0a557ecf0a15293a19f054bc5f99f414a84abb4bf0a0aa5172f03cd052acf7b8a51ea9d17ea125e6786f5fa5616ab)))
(br 61
(br 136
(k 6 9 0x1a6af448ed4d90d4650148af4869da82845a2f0d3b5e2951e282a2e4b4d34645cc14f176a943c5722e4268fb014f83ec053627b050699ebc52ab5)
(br 118
(k 6 11 0x52c142556abd1390959cc149ca4af18ba464ee3e2d45064a27445a4a959cc1616b9122509254f89da473d4ab24789925a892a274b45c49513a5b95420739e94b928b51be730514b4ec8e37bc52acf)
(k 7 11 0x20a5f96b3b20a5a905379a70b0a1274decf07f80a17230b5414c916abf858a4a74e517e204c9a5ad59e2d44957a5aafe46f71175287f42da6254254e592a844fad57e2445292b2513e48c91cf52ab564bd464819e91c967b0512392a2f0d4a94d5289d9168f85d1bd9f053d53a20aa52fc4f92ac90fa41454cba40cf5422e53a4153d4ab3d6af1)))
(k 7 9 0x10b48cbd09f48d6b1d13a49d6b0508733c8b9599da7e1a4153a21c4a93acf14d8aa0a9f5abc4678cf27c4393ebf34e8e2333b42d05378bf1424eb3e46e509b255923185ac2d234385a9caa11925a9e295216919e29d3789d0989fd925aa54829e21fc8722e96a16792525498ad4589ef1924a496730513a3252a263175abc53eed)))))))
(br 105
(br 79
(br 96
(k 7 11 0x11d12b1524a4484f52b36c952b050e22f5125689892b92af4ad0735697f0b22f034abf43f55a26a529332652afd4566225ab52b632ff0ad5a89ea663fa55fa1173fa544ec660a15a1cd054a8955ed1c5e92a56c5e4a0b1416de3fc5c2ba672f86bec30a4a4c8ff04acee7a909394f60b035a84aa07473fc86cbdf6f5)
(br 82
(k 7 13 0x12abd2d4232ff494ed24b0525e82bd56a1f7255e8ed232929f5628510b7a87da2519494955e8a120685bd49eade5b68e8594739e4a185eb055aa3c1070307941bfe324648c83ec567b033f542106ff27afd27aada9241c151211256d253e907057aadc26e92ada064a962ad)
(br 138
(k 7 11 0xbf1314492abd0892557a5a9ec092bd4fabf54880a4aa9125378fa769e57a1b52b4d47a94b1fe10e773d3ca0a3d44c5fe6d4ac0d6a8f1522ad920faff2a57e284953b5623fc4650b5092aed22f01206f55a820e067fc647e9db0d0ff9da1a952828c8957ec947f97e4ac057a850451f4ed728ff07d9ec0d6a1f441a257a4060a2a4448fabd2d57e4345a9daa11da869f562b7)
(br 68
(k 7 11 0x852bc7aaa44e90a4155e1f6ed1ea86a555ac91ea3b4f256c7b214808edada760ab703dbf485729521eca956afc3b4fd1337d9db0d404808871e61b5b3a90d0837eafd0a0ed7fa07314649ea628cbec888fb5fc05ca07986a141be1a9a8ed98bf52abd)
(br 152
(br 54
(k 7 9 0x2643f92547ab46496e5e90b27a7ac0d6a791925e842bd44287f95d36715aa1c3ecff3b4e23b5423ecff56ac48ba5e9a8f5858b53f45095ae51525693215ae55abd5febf1fe7687ebfd7e648ed3d49ec056a95)
(k 7 11 0x2743c93a1ca819e51eb511e9508e9da7aa1c955a87fa16ed5890d3f57e8516a478bf468c92c47eafd0aad0bf509622157a2fc790f2f517a769c45b9fe42ddaa15a93d3d4729ea714e89910ab11324fcfd42afd5a1da3b4fb56b2456afc7e9f676af442cff7a8ff1eb0b76ad52a7b))
(br 61
(k 7 12 0x16a2f45095ac97d8f52b65e7387aad5fe4342d5fef5404875b17a5a8b55095a2c4bd24a7aa02b54a9fc4156a415cf1f036a4f5314256cbce715a809eaff0f57f90eb62f47aad43fd6aa10e258ab47fa02953f9091057aad46389d5b97e2fd5a2fc509ea791ea955abfc255fa2d60ae78f9193d47aafc4652576af48ca4a7aad6174d)
(k 6 10 0x4392afd16b0516e5aa3280bfc8b84151e569014a96c406a69da6d6b0317a2d480a4abd1dc86a029295c80a4a7fa988f214ad11e4295b472d8284954295a10382d1d1eb511e56af4c6fb)))))))
(br 85
(br 99
(k 6 8 0xed24a768a12562afd2023d5010fda0a54de142fd928ff2243d9fe4353185a55da85092c2d2a226890f6957e872c4ca107b9ea62957f8953960299)
(br 94
(k 7 12 0x1132544951e4ac2c8791f01038a6c898793f23e964265e2b443d2f37a12769494ac42cfe828914792a12505da8f898ed1da2830f3795e890c2a50799995f154abf4a4a628083f6629ea02879f8613b9012556a40612464952c5daff)
(br 114
(k 7 10 0x1fe8087fbb50ea110aad2024492f10144cf6ff1da89a3d42214379ea892348f1ea89bfd5abb202176fd0fd404de859989512a47a7efd92ae43d9721ed2a0ff3da543d8be8d5687f93d80cfc2edff312951eb5)
(k 7 9 0x234789da9d0ed4e9721728f5dab482a1a21495c95fa4343fe82434f685bb5923b4f51eb2b5aa54495e217280ad5fe217250d623d4a4aa644288e9ff214792ab57a8954944492b0d10e226424abd5daa9))))
(br 91
(br 84
(k 7 11 0x891da294ed78876a247296a76a842f62a72ae5fe27e7f97ee58081daa11f4b75b2ec24b53878992767e6b7aa1c4048aa027da08e52061ad4a83a02f54c8f10a5c760ef5928e715b989154f4bb89bfc978a9c1e3af52828ec056a3fc86c4dda8f17a768ff45c44876bfdea4f60f533590753c26b537ac3c98a7a7a9313d4d2ff438e505ac1ea6f55f96283)
(br 114
(br 82
(k 6 8 0x28303232769faa1122484fe4851ead22a45e0627a27ae7839f60a45dfab90834c8a125e8f1537fa0d6af5)
(br 78
(k 7 10 0x41480a0a45d0583ce45aa2f030b53b542214fa871035a93176a3c93a623fcf540646505172722150e7d1325aa3e0e6b0ff4056a768ff9183f91eb50fa3bd04a99ff17839cc5ca0247c90a0b0720b013e883ae48286f9ec062e27a8cc0d0510f3fd2fadbd42067b015a9da7b)
(k 7 9 0x735057f0710924aed588ff5f9ec495092d4da244f62d54183a3c1ac8f56841bd5011f4484fead83a6416d1e41c36cf50627b0927ab527aed3d8732123e96a7b5f83695b093b47b06d819fe83a0d6216a3e94416a215db317f97c8e9fa3ec1c1feedad9ed0ea1)))
(br 94
(k 6 10 0xfda0a4a10b0784842a25da4d5250f67fafd22ad1da1da3e972871da8f2a673a0dfe0ca872b4429253cae5faa50892e5fa808b94062e5a919435da9d)
(k 7 11 0xff1425cbf47e93b010ed08bbc562915691707b7a9f4415333e885262f18b9da774ec3408f9ee0a7d4e95a2b47ea9482a762e2448f8484395a2b67a2b66280bf4f54c8a123c16289a849d8c87d0daa19e95aff132478992760a10236cfcad906ff43bd56b03))))
(br 87
(k 7 11 0x10d3b4f513a1134921a712e57afb0a97a8f583c8c4e92a2544aa95fa20289255321fb07294435e2769fa955684a94afd264ad3189d14286a025ca04c708913a6b7daf4f7171158b86f86892b1dea254bd45c256622649592c842622a68ac92f51e2555b0d76c2c50972869523f41632583ad52a2130d4c445d258aa557ae7)
(br 77
(br 115
(k 6 9 0x95099728fd26525528e51cab156aec378957e895928979621ed2aad84af45e9ca395154a83fe0e3da560a0389fd6243a84ad25606b5)
(br 127
(br 99
(k 4 7 0x234990609f499a48c14aa9476932a9)
(k 7 12 0x7ab04304997aad44056a2d421ea65f84a9b436cfd6a997a8f5768c956aa43f4f55d8ad254f5609194f50506d43bd47aa556b0315258846a84ad2c4a4887988577aa957615a0da991ed2b3d12b3112d469310e26d4394a17f5b0fe953dbd44689e9b5322965bc7f9cd4c9ca7b3f3dc056ae50fd4269206f4aab67a3eced10a7d9da3b4e2ad1da959888316a8a9da718c88aa7b3f08772d4e02bd))
(k 7 8 0x2f472afc4057a608f55dc3c609770316aa787aafe0e3d45ec061e21aed12a63bd416a715e92afb979ec8690d7e8b516aa97a8952a4478e2428f6bd7d901176f521a5e8bf72c1c8096a0bb42932e5a7c0e4687)))
(br 93
(br 84
(k 6 9 0x21ab12fc7aa645c8f53e8f50f5529f532871da17b314542fd1af57f8988e544bec2d4e5808e54488d7abfc81a027688d2d4ed7ac2d0e8f)
(br 82
(k 7 10 0x2848507d285ea990993f512414fd5ca044c972464fd3d54252499449212c51356b94bd1194f50520a3fce79ebf4f58187ac2ce71724c53d4484c8f73d7abfdca5ea0c395ea3ec7f9ca306071927a292ff72bd4fa0497297afd265121fb0313d7eb957287)
(k 6 9 0x7f8aebd1ca42c40cdeff5ea3c1fef55a88f56902404f52c48912544cf62d47fcb4da1ed1ead72a6444c8aac6063fcbf13d3d8ff89a64369f6769fe3fd063b4ff3dac5caa1)))
(k 7 12 0x1720f6fd3d54a54cbc3f4f5232ed5282354a87044cde1aed54c2c7f88bad5321eaff1ea995485eab4a117a7ac2c3d5521eca12a5ca16aa95ebfd1e2542147b1ca1333d82a2aff21af14aac47d87b7e842bf58e214a38fd8b9cc4049abee2e7f9edcaa1089c55fe78925435f60ee639347da473f7a8fb2a6ff1eb0b47836c044d491cfcdaf54caa50ebf)))))))
(br 93
(br 82
(br 65
(br 119
(k 7 11 0x7fadc7b0f6394af0b1538188cadc997f8a096a992329bade022d5ea3fcab1031cb01a0adc7b22a88b9cf33d05b8f660c64fa3fd121e34d4b53d6288b9fe7b7ac845b8c509996a2454d414ccf4768f63b50b197fc4c78925509251f45bbb6323fcc10fa76addeab1)
(br 129
(k 6 10 0x3f53d10af520b0b39c8ca7a2c5eab7058a7ae53f44853d8b93d918b185bd4df4f07b5a8e5a08f53f50585c7c82a262828b90f059e8e73c4a0bf6622dc8297a858c84ccf49ec15eaff)
(br 114
(k 7 10 0x42c9e9eb171f6e71ea12337c5df74f121416160b9a0c15cf1f087484829fb3d448a09f705099829fb3d4c54220afd5c9130893d91a26e830502b91722ddd333d8080ba999ec8c484b15b85d4ccb442bedeaff)
(k 7 11 0x27a5cbf443962f50969db530850fa7694996a66a6ff7a8ed1ea991da54deab742c4960ae720a7684c4af537abfd17210f120a1de1eed20afd92860cb47fc14ed3f5f611b0521efd80857bec809f6ff9e8b7132a995c8d42c4c92d1534c95e422dc994388558aa5eb170c17d9fa54d1780840476c66a673addfebd))))
(br 137
(br 85
(k 6 8 0x3d90ab91fa0eeed7788527a9972a84428859992d4c8857d9333eca0a2dfa891f6505fe4b487d04fb25aff5e8ff3edca0a0bfe427b10a6f1dddead)
(k 7 12 0x639caa110a4c941569bc5497ab720a153412c4224cb537d96a508a92d4fb10a56bb51acf21e7d9421f6454855a242ad3784486f4855af12430f5ba2c8f921879de17b413b50f97890a2c5c8fab50a18c9ca90bb5fe7b07780872c144cbee7a40c7fb04454ed7fa147f9ee323c4fb62865214c10e57f9ed721fb331e299132fb4487fa06f117a72bed5a87))
(br 129
(k 7 10 0x454fd1fab91f7011e23f5f6f503ec64b98a9172d42b4fefb7aac4628ad7ac843fe3209b5aadc3fc5e6e23426d6e3d532b59186f14f37c5ccf7d8729f71944460c549b8fb2e53743bf5cf3d1ce7d8891f6c52467dbd6b62dc859bc8c9177aa1c7a9fe6e16a224de7b16a8b889285333d282738a11bd0a1bd327d2343fd42fda488526e8d1833d3f57305)
(br 145
(k 7 13 0x26c285ea4495a464f5224b91f6ad4393f3d93720a304ad7fd25014db94525fe7da02bd132c718e3d4829eb492e487c9472c04f631cbd2323fe7a3c4ed3bae49285ad3e02214ee30632395ea7d16e4ca247d8fb5eab50e1fee51f680af47fb1d3643125859e2808429330f395ea173210a99e8a9a4bd5191ca5e90a15226dcb3d4cc05fe2344caa49784dd253d7fb947f90197af5f663)
(br 153
(k 7 12 0x7f8fb679494647ecf4494fa62c85ce8b1fe216ef3781e5de6f67a6c739fe1e27ed24b918e5e88572c065e2249921642ab12d2adfe3fdf63c519232395194b602ab43c3f501a6bee5e42cff3c45052d7faac1de9b7fbee4221e7da6d621feb53c4788ad7ea023fd3545deb0f2024061e2f8ad678f5214ad7fbed0e63)
(br 161
(k 7 10 0xef0f3bc2422360afb45b3ce70993c83b4fb3d50b211cb053baac415210f582a4317879213bc5e9ca909df0b55905739ec2d4f177a6e217214155622ef53b4768ed7893b45deb2103bc5deab105b9f64a202235ea8b1de2f058791724222c8d8296243b3df663)
(k 6 9 0x464f10877f9deb50e57fc143960a77aaca4a32525ea7790580905484a089abd4f190db4328fa569435992c3c26cce05ec04ef42aacee2146095ab1242ff16290b3cfe2030f0f54295aff33d0efb)))))))
(br 76
(br 103
(k 7 10 0x17f0d328faa940c928ef50bb47d9ce15673c34739f7257784851e6539c21e8a8d1fe4d5177eafd52ad04de7aef40c8bafe0220481a2d4240c7f8fb40d1e40d0ea956ad425a9ec0421d137fa06ad5a901224898369ec7377ab5564347d2244f606ad738ff27b0325b0126e96c4d42e5)
(br 96
(k 4 6 0x45c34fd3944592d1e5de72bd477a0a415cec5)
(br 68
(k 7 10 0xda854d481c14f51567f8739b4558de918368fa4f7fd247da2f0182b945087dd145f9f735156f545821b2d55cd4f57793d4bc8d39ca10be485de0defb4b626ab72ab482897aadf641521096a0e0b0d7390d284738e77dc1502638a12ace710e559ce21e5e27b0925b217fbedca3ec20d6ee72848988b1ceb228321a188b2264f96aaddec5)
(br 61
(k 7 11 0x2ac56c3c78a028290126af58b862c7511415cf430a12b5da202e508b56bb676394ed978ed20ae57fc4c435cf0318a3c55a43ce7868c563876ab4388a1808f541bfc5095ae7728a139458bd42ad62ad03ccb55673b15de0ff508f541c1456b9e074d1da62873c0cda4843bd5673b14a10ca2d47fbc6423c4ed3fe26ad22e89afd163158f311ea17ec5408ed3158e49496a7b0113d7fbd5cb23)
(br 54
(br 145
(k 6 9 0x43bd4829da729037aa845a8651f5eabf10d7696a3c4652d48e8ffa9afd037a8fb40c37c047d9ea80cfc80bfdca9b1fe495f6484b515343afdea242fb3fdca1fc5aa1e06ad)
(k 7 10 0xfb414769cb0d04dcf51d5ac0440e3a31ca4c0e0a0ffa4c14559ff017292576a848e9173ee4a206e713532bec585512de4af186ab41fc81a1e2e20b035b80874dad4a19ed4c9ea35fef50ca508a17687fc045f895c4dde39e06a15a81be06b50b742c43bfd6a9b15685a2e7fafc5fa85ea1bc899fc3c5ea3ecf53fd6a870d63c4fb908651feb54397e3c497becff89a2c789f673c0d5b31))
(k 7 11 0x3d416ef53fd06b527ac5077aace7628a11eaf139c39e1a4bd0b3fe4265568e71ff351ce7fc856a8b096bfd8ac707fbd57e0b79d9fef55a8b525e7fbc443b9d5aa920617eb52065f8831947fbc4bf3ebd41feb53f8f5206b543ab55227f0d0ff628fb3d10e7fbd41eab543ab5ca21a9e9f4e51fec52fd8f23))))))
(br 80
(br 91
(k 7 11 0x1fa80892a823ebf4b527eed89aa47e8b14162e8488123b130fa39d0239cdb050fa26c8336ac56b0318a7684dad480a12c53b65e494c523a41ad41dce220c8aed8986d45436c7492ab4428faf5043cee859a8daed58bbc77a024b480cf5fe4dc4516b4d81880c554348cada6e2147da4c0c1ee3e8382840cde849da8523c428ff36a0d62e5)
(br 88
(k 7 9 0xad106f50ff8295a6d0ff4191e4d5ea4d49f93567c94f5569311ff1515a42cd4989358c9b5daef31c468fb494829ea8d2b4496123d4df1d24a98bb50a42ccf22633e066f1314695a4565aff22a217411dc4f3dbb51ee5)
(br 103
(k 6 8 0x8540c4169a3be3a20b0347ad43c8858291354842c4ddeed0f2116ff5f90323a236129289fcdddb1347b945f9031da92bbc76b9626ad)
(br 85
(k 7 10 0xfd1f689845bf57e850bf7a836a2ca0a15fac70fb2b65e23c92ab44c50a56bb626ef11a2fc6d3d90b1053691a8311a494da76a6f13479490ed8ec4c1edda791257d84adfe7346a3a2626f3fdfabf429093eced3fc39dfa225237d9097fafd5ae5)
(k 7 9 0x1fb451177ea0277c5445b144547db95ff1322a1b50a1126f20672bfd1e56cb9404f51ce919417fc0c41a2680b94f7051fa7a87e9b47b22a7a9cc568f7238b8ff639231fae706d4591eff02c749459cdfe899edcabf)))))
(br 77
(br 96
(k 6 9 0xbd414bf16ef516e91a0b0320a2328aaf4e54697eff0e5468f52de1eef2062c5ca4957a39472af5fe41477ab59efb)
(br 103
(k 5 6 0xe50bf42aa4739f64947db9d52728495f673ac5dead)
(k 7 14 0x18a5a97ab71da7d8e28187fa15520e2fb5eab45e85ac0d1e2f45f880c0d6a874290d2c4bd1357797ab55bc5423c8554840453646f5548ff8191e875a8739ac0ff38c65254048f5aa1d7a588e70e70e292c8df61f67a9fea91f61c5fee50e79ec0d6a8707f92591994919bdf6b1568bd2b4729dab10bd878bd262e57f8a9a468726223e7a792c6062c5deb55b9b410d40d06b7628e710973adc5ba1d7a89)))
(br 84
(br 71
(br 103
(k 6 8 0x16285194729daab1257d8857e9cabf3c445dfa2fdca7d90d1f71376a3458896c4dfe44c8d2c5f6819131023fd1b3d11a89afe02b5)
(k 7 11 0x8d16eb51da4056aab1f6474872c56a2f45b896bfd1af525a78c943d50e2f4f555bec5e913558f55b8789feb94047fbd50eb536cc45b8de5f8a0c4d563ec525f6e510ef546a24162ef4187ed04ed89845d1afd1caff22e7fbd57e21c435da8d78844dfe85ae4979137fc0440d0e0b27d58bd56b15))
(br 86
(k 6 9 0x39d6e8b246679e222cfb738f522692bec8b5f96a87042becb5438e52bc5c8e6a29ca48cff7aa1d122fc7e96a7d91d76c4caf13f769fa86a1d9e8d)
(k 7 12 0x2245fb3c11741972f139cbf8a8ff3ece708373afc729133aa1d121ca891f49dc4c5fc048aae59e8d10d448cf2ac871255599ebf7e9da10e55afdea10ea59567387aad50b2ad7f151ce2826f0a09bdfabf55a24739565a9013950d28650666fd5fb3d163eced039916cf5fc0448d7ef522a0bf45b3dfab946a142d6027a8fa2ace7044dfb41559cebd3d512b7)))
(br 85
(br 71
(br 137
(k 7 9 0xad1feb53142b5e284845ab5f62e445ab5db0d042c855a2e4ad19f2125a8e9c56a1feb54258aef10a3b5252157211b0962844bec46bb55a08d29887199b47fcc42360256b3d6ae51da27a92a6afb3687689fbfc9acbdf66d9887ec244289a8cc8b72bed12282ef3f5013fe2abd)
(k 6 10 0x3d4c5112ad2e4a38cf85b947e8897da02bd1416296a568ed11d5c9eab521640b1462af4f22b4f558bbc22e1a3fdca1f67fcc5155e817cf246a2ab516a9eaf42c9155eac5de83))
(k 7 12 0x76ae4c52d421d125cbf43950d588e55f83ecef3bcbc7fc4c45a1c3fcfb72a1abf62867becef5ca147d8cf76913458589ddde112fb3bcff5e8899de7b10939a247f9dacf72ab47a880c5491a2b1907f90977ade2a44d0a895e8bf27f13027cd5258985f1bd62ef1fa868fd3ecff3be8a1bc879a843cfd2392af55a91))
(k 7 15 0x434f52c43bd823bd055bb1441a023891262af43051a1eac14385bac41bdea739e2769f689a1c7d9e2738e75b8c146a2e1a0de4399efb39cf18193544c3dac5de48c7787dd158291a3426a92b04aee75e85fc2c2c5f6cf11a3fd0f2fcf62f4de394bd4396e3bd9e7310e434ef2d56e3bc7db94235f6bd7f8fb032c85f64856aef16ae567c4c3d4e5378989ea6f788cf4dd6a7dc0d1ead)))))))
(br 85
(br 145
(br 99
(k 7 11 0x529434abb47f9de47602464ff29a86a3b01998299368e89b5e8e52f57ef709bb38a923b017bbbe4a0e3253fc7b952ef0ff8ca1a8323286931436424c5ee8921e779fe9576a14878c53b45f8e587c95ee7f8928c588bdc26e4b0b0c53c9530d7784ac14a525a8687720d3a4350ac5041d2cf2284893683ca0d3a12a44d350d42b960299)
(br 119
(k 7 12 0x42d0b2510d5e972ed17a3153217aacc3c5698a5ed9e4a1ca56ae4c5086a16b6bd33df62b4859529515a3da16bd2e5da2348724a56a5450d014a98c6796e52ccf4c9e56a730b97696e2249b4cabc5e98a31462a4abd23a7aa4aa923a282bd92c050a494b55682255ec90e642b1532f7)
(br 94
(k 6 8 0x2150e5fc3c4e5512be16ed0ed8c88496b2f22a8580bfc24a735690123280bfc51e1a92afca885fc96666742bec19c7dafe3223a8580821d3626cee254775fa164af7)
(br 114
(k 7 14 0x2b4928f5629722e4c580a14a903ecf54949a4aab42025399a850a3ed52284951fe285f6855c9251fe9510b016799c5c84f2e5f604fa6a1b4724ead5f99e18a5c96e4257f0116af5878ad315311f64c96af518a2d49d5bc05fe73092d351d4284ca8442c3cff628ad6787da4aad23aa094d7d9412b51d92a157ef7)
(k 6 9 0x4f44ec1498bb4f50bf4c8997884ab24b9768c90bf4aae42f8a3a157e0bf58a159e730bf25532af7dc3492a3a23abf7a86797efb869da1da86a54429063b50d4ab241b48d7aafd32434ff3d56ea9)))))
(br 137
(br 103
(br 57
(k 6 9 0x5abb43b4a0bf52a3b6423b45c92afda9aa44a9473b876a54992747d9daa9a9c344f56a5f87b9fe771db5356b942dc85769ca132b54a9723ed4116e9d2444452a46ad55aef)
(k 7 10 0x3f4ed3bc3b50aa93944e84750aa10a14295ab115ab5728ed11d4ed2747ad5de1fa6f3b5525b0ed469324e895ad43b464ab50a2b4ed22b3d5a98d2a10aa120a7fac42355a4152ab57292b1013f4eda98ff95876d067e8f0c27d8954c8b97683fd1eb91219e9da955a9dd5267))
(br 82
(k 7 13 0x24aed1fa85324c528215242a3cad76af4549926290124a1de82fd3b447bdd7a5b08572846a7a235da4bc8d7eae552671213bc6d9e93a7e95a505013dd0511b2d16eed1053c4ee32912fd0e54b5fe52dfa235ee495e2ad5c89522a891727fa02b716d44a1452dfa43dee1ddfead1012b8577ba3d7a051d4b8ccd51ef7242f112d78a2aef62a2c4a8fd1fa89429014144a94144bf532c7)
(br 138
(k 7 11 0xed2fe8e97c347f97ee51254257f2b1da5aa822f4c52d56eef09da54ed8687fad4ed17e64a82fd5487f9dab9315ca671013fdca3942250a5051afd54895435923bce51617fbb4215e30d10d78a0afd5c94108d809c4b9254809fe27f417ea257a3c5013bd8a8b1417f8215424ad05fac7)
(br 152
(br 99
(k 5 6 0x10f9287ed0512850ff6294149454a5444a15fa99)
(br 69
(k 7 10 0x10f2fc7e97a72bfc7797b1f11e5faa6395fef708f5e95ca9886bc65e3b4e57f8bd314ae3c5013b4fd8f8c911e5f8bf9db15ee7b1ca5683fd5a9d648f16297c52d5a3f4ed428c912f7eafd2a3f4951f6769417ea157a1ee8f11d4295abf21e7faf5ca3dd8a89)
(k 7 12 0xa9942e52a4c911d42ae4c517a1fa86a16662164a76847bbd6a5b07d9e30d3f4ed18a9d24a3fddab54a899ae4c52745691eb572895404fb17efd3945cad552671251feed3f49797f0d4a87fb147dafdca3fc3eced3da547d92f7e8b77fa757a2d4991feb72fc5f16e89548ed2e42a2fb3b50abd3144cad5de73)))
(br 159
(br 68
(k 6 10 0x424ed132c70ff3b4fda59520bf78c345cbb4a095278bf52a2760a3ec9ea1af1628fd1f678c35051723b632628fb4161b350fd4068276c750a8b)
(k 7 11 0x425253b4428c9314b518d2a1ad534e4857283265efb1357da4afd3b45cad5526707ea0b2542932c70ad31482a54c24cc46c7c574288eab4b910a4aa0abf27a564bf86b15e28b1da2449d3944c9f6325da27af15aa54ce21c4d5725e8ad64cbc5cbfc5e886bc58a570b976876c35e241450973611e27eab4bf9dc7d167b))
(br 99
(k 4 5 0x11d26afda0a14628fd43480c750a99)
(k 7 12 0x2233d4b54118b1d2826497e62cd412a5690f5e9be82506122e5da5b1355ea2226afb3b4e2282bd141143357ea3abf1925c91d4d5415e9bd0a12ac909537af4c512a72afd5a3bcc54c85497b411de9915277bb56e7312a72839b955a2548e92a9aab44ac35921fa86a1496a82ad5c94b15a505fa9514b47b9486a3a9a93547682855e8f13bc4151da39ce1cc8ebf1de2b5e25f1357ba3d8a8b)))))))
(br 153
(br 138
(k 6 8 0xc921a12b7399d2abf09512b2573af44661a4c5013c5fe1fa9512abd314495fabf73a149f97a505ca0895eafdceb7)
(br 103
(k 7 11 0x4da041425c8e23b50d4acacde851e23f5521ee54cac2e656670e2928fd43572774294c5b83ba549156821a7e9da774a99c256623f57226d2b92bdd0a631422a450b957e3f42fdfa855c8e5125879f6ed1f62fde30d17efd4aa2c4e96a568ed0b978a82fd4a84492aed2b64217efd17e4abc4a38ad172850c954a565efb868bf2247f9eead1fe7ea55ca73)
(br 82
(k 7 10 0x1013ec90a7aff3f4628ed1cb016396e1ea7b86f7d8e5283217fa2d5b390ff56892ab4fd4abc4648952357220cc74c845ae56ea9152097a8301a6b944bde272bf5721f6495ee7eae47ea4b015e8ed0a6f51ca7ac058e85)
(br 68
(br 66
(k 7 10 0x5e9c4b90e55ec047ea1a4358a435434057a64a5439ca6cbdf63b4e53d5fe29afb47c629eaff39c8443dea39602485fec70b954a02474fd23ac931476b1e62242394f227d935918e5caa472c069af70fd394de1445d23a3ee1a7e9a46f458e5202bd1e30d20286a62fd418ff42472a1a450ff34a2c4757a4d4a0cadfa4be1a729bce6bf)
(k 6 11 0xfd3fc951fa9aaf4c515ae50955e87f9cec54c87fb14c912abd0c0cbdf67e895395febf5687faf56e7307eafd2a1214355a8b62bc44d57aa9))
(br 152
(k 7 11 0x1ff210737fb94486167d9ce395ff392428685fcecff4abc44a97e12abf4c96ea911625456af52116ee53989dbdcfb17a90c2cff39e723147fc843d4fd7fa550d7884aafc992dd520fd7bd4d1d10d3d4fd87cec7eb9c3dd3e5fa1f0b1da4adea7ebfd0a6d)
(k 6 10 0x1f68b095438bf1fe9b339162546b12a9b3190d464a6c05212c47d9fabf29a1480876a1a857d8b949414d7e85255faa926a5a85cbf52a11d5fbf64a2e44aafe1a21e8b0ce45c358af1))))))
(br 65
(br 138
(k 6 10 0x1091165a94b768852f4c78c8254ce45ad44a962ed8fbfc22ced212a0c04f57fb943f4ed85c349296e24b0b57885216af0a5858854aa2d8a2158eef)
(br 82
(k 6 10 0x172fd11982a4a3ecf74b5055c87b9ea7d9e28b62c8421f533588f215ee42d16e52023fd0b7a88b62bbc7ea027d9fe404fd578952dcfd21516bd)
(br 152
(k 7 12 0x889dae51fae712d31642868bd76c2c429ca2f4e50635aaa4ce55c429329f398a928276a158eff08b31c5798eef07b5aa4a31dfa31ddaf79d90d282fd3edce4346497aef17a214bd77bb6176309f0e5a0a2cc77f863bbc7db9cae1da1eb4b2158a5ebbe17431210ce1ed5e4f91ebd7682657efd7386497b4f7d8b721a88a3e2d4ed85abcc77794114162a64fb05d3251e27ce53dad44f9de5c8fd63bb5ef53)
(br 68
(k 7 12 0x42c84a917ee506f4285ebb56e4c9cc5e9fa5babc10d62a64b7968ff10ae79aa2c3f5ee4d5fec717a24ec717a62abcf65b862a2c3dd8a63a7532314bd15339e6b0f3fcbf12aef17262bdc628ff4057a5c97e17e9f23e7bd4ce79aa2c404ff3dd32a08909ef1976b1d0b4d)
(k 6 11 0x4052a77b244293ac5125829da43d4f0c52fc4c9dd0b1f868a1bfcbf72887bb4fb5e99c628c52761a77935123252d4c55eabc465da809ea26480a15de494808f576d4dee13276a15fec7)))))
(br 57
(br 103
(br 169
(k 6 9 0xb91eead0b97eaa4828b97ea54769053b52a3dcfb56c8484878a564a769351594ac3c2fd2a54d1c4aa6a324b91929545cbdf70d0bf1daad929253b52a80b9412aed10aad648955a856c256eef)
(k 7 10 0xb91da7ea545c8bf4a8fb56a7c5a83fe7a95768ed1f676a7d5b21095928b580b94568fb4a909264a3becee424ed3ed254f8428674aae442afd170d1722d53239444bb56e24af721a92a555aef05c95afb4f8ed4144fbf52a20af120a56beced9092516b01728b92b45a9da56a55df43))
(br 138
(k 6 8 0x4342d52ae718a8c9caff282224954957a2d5416294139c5aa132f5bbbc31462a543698ae57f8a092a852dddf43)
(br 152
(k 7 11 0x3d5015a85ebf6832f1fa7db9c5e925265de3bddb0b0bd7e8bf2f476a82437f87a9daef85d0c1252557aed8f85c97afd7385692a4d50d395724457a435932f7d8fd3947a8bf72bec5cbb5ee3b43ddf65a9da8518a9921a80adddf53)
(br 68
(br 166
(k 7 10 0x17a4a9bc3147faf5f64c9dc628f22f4c94a9413ed7e8b0fd416827d9db2b212768c5a0bbc7f877af6121926297aff7d8ff42ddb430ef325322225bbbe1225488bbcb9222bd1dec928abf7d85bae44a96e5cc3c4aabc5c9925bbbddb53)
(k 6 10 0x4d49abfc7f9de808ef1deff628fd5fc2485bb4908fd0bf4a98aff958c577d043957e39521859fe77d0c7698a21eed5e8fb4386497afd2655e504ed5b89ea8a9abed7f53))
(br 169
(k 6 10 0x44424a4aaf63eed2b69a992fb0b986892a847dab4b9728929c4ad5e8ed2e4c91fa7a9f6bf4ac3c0e2fb3b55a3b4fb2fd2af712f18af77d89515a4ab2612284b94f4f7255daef)
(k 7 11 0x4bcff2bc5095a4bd7247c7ac3cff4a87fd6d1f5fa2c1c4955e8b51c495494fb62876c2cfb5c91f3dd7e9f05fbfd5a50a4a2bc62a7cbf389721fe671f6bf4acac728a0b14b9778e511f9a8c588a5462bbdce4d49aa543ed8aef16f62b95ff43))))))
(br 161
(br 49
(br 88
(k 4 7 0x15f0b769f6bd31c828955a9f6cf)
(br 130
(k 6 10 0x1e2c52e45a98a9f1f61e28b9e9393c485455da22caf5c9393c515628769728b2bc10b4d3b65623e7ab567a545a87fa2d72e5)
(k 7 12 0xbd1fee5132ef0b95a8992158a568ad8484495b0b768a52d4ad282c5789537a8448e2bd314b943ce733df72124a3fd6a3fd0b769f64547dbd4505fe23c677dcf43edeaad07b42ca3a168f15d1642cff33bb592454809f68ad347dcf58a21eed3ec809f6b522c89141769f6a54557a4947ebec3fd9257bb43fd15a69da56878bfcfb9ead59e95)))
(br 103
(k 5 7 0x2b5254045caa482952af0892e6422d45291a42ae60a172fd3957e8b)
(k 7 11 0x7e9ea82a029dc3c6498a1e2c54598eef1525e9de2f55ee7121458fd3c4a9a98ed324bd276c52b5de2f5ce11545af4ef14a8ab1dff1f1e25798e3fcaf31d4a2e4e531e2b47242729de1da52a2abd22ae5338495fabf1fe82b94295722e4a6ab2c53cbbc98852ae49894ac577c851618aef202fd424779ea7e8fd3bd4b2510e9092144bb58f0b)))
(br 103
(k 6 10 0xa91fa8510a5cbb42e50142ad44692224a5ca02a947824b0595ad4ed15a4d4eefb4a99caf14a4056a29512508fb1fa42c14f75c8a91da853f52a8b)
(br 82
(k 7 11 0x3d4769ea9516aa0c04789ea90895314c782c944664209cc3caf9289cc3e02c782c2ca38c52e65e2f4ae33bec7a88b628bd1f6c54a821e774cb1c3d90a22cb547af6021162156a8f5cbdc6385aa3c6298e991da7aa15eeef)
(br 68
(k 6 10 0x2f552414b93145cbf4bd42bec429195e972ed0955e8fb6289531480af4b9428c52e5e223d528b08ca62ed42952c7)
(k 7 13 0x3c4fd4150d1db191e23160b2540463bbc27c8f45bec468a94792f47c8f31cf74288f1ef39214f145cc47e9e21c4c9808c931dde1394793e2ba2df6232f725e87bd44a98a5cbec57bbc3d517011ea829de255ef270f7494ef288f73ec2860a7dc94879f6952e4ce4bc64c14f780a147b9def1a6857a3eed15eef18a768955abdc22d723c48564bee627b))))))))))
(br 77
(br 129
(br 90
(br 96
(k 7 10 0x8f3bc0f3379da7c3892aff0c57f86f21e4650531526162f477bfc468f73e87d4a9bc468f742847bd4f24aa7e762de3ec64c507d58bd56e5b06f8593e11a792c4957f83e9e41f5eab15b9cc3ecc610638a7ea60d682a7e763d47abbe16465051058c9ea4ad2dfe8b)
(k 6 9 0x809ea791314063a2a5ea871eb0509d3da540da8f469321fcf61fe8f9e56e1b473a6e809ac16d3747bdc4550a3da553ec526221cf72c4439627b9c6320f65bcf602bd))
(br 125
(k 6 10 0x892950731af42c47aa1a95414c6c118a1cc41a2d7a314f54147298a490b12568e730f282a2d835312a6298208577a1c6f5ec8c4a98a28e9f0e28f23286bbd7ae7)
(k 7 11 0x3060b5323278a0a48495415933b1fa789158c8b182bfc45452b9452b1422d06bd8c852b060a3051d454fd415930b0855e95a39582474c71cac131533230b71faad64856b2416e7d2b5cb190838cc15823bd010de91907193243be7a2c47ea56624f456ac632e75ed04828c95683fd234396241c64c95e8bd284c911f7fc156e2b42c6322c4858692a0da872c49556af5cf09)))
(br 125
(br 145
(k 7 10 0xf527ac51e2568bf0714ab3cf158c343fd8213c0e69558b04855fb942d42c89e4952aad6490d1eee560bbc6086f5683592a6721cbf3dd0abd10d4957a3d44ac3476b24399dacf4c83f895494ef43b2477af55aa9)
(br 103
(k 6 8 0x60a2c76aa47688b1e61a24aa91170d7e8c12bea7330ad6098c4e92a1fabf54860a543047b4ac356225412ac9a9c844ac34a9bbd5a73)
(br 115
(k 6 8 0x2bc5a8ad6284388b4aa157a5498c5ea0c5e8f639495324b7af6621fe40d4c86b244150d4ab160e73)
(br 127
(k 7 11 0x9f2a4ef0f6950f54a9dead2028281cd3e7113383a62957a8891ec508854a84c56b6d1315ad34e30772afc215ca20e1fcf6955a95ac50734784aa2c735688cbb452a628ccd50abd0712568639410b2145bd66620a7a858bd5ca71131485ea953bce6c1)
(k 7 12 0x5ea242a4c639c1c628f75ea944145e9caf73192d2fc2f4e5a198ce6c114a14aad6297e085808e33f41d7a4947120d821533320d5e092c13f84344aaf68ec10c5304c91fe8f0739d4c5694a16a852a57a6082d464bd4e24aa8ec11315e92a7b3989f15a5e98c5ea247e98a202855ea9418a7aa1a4897b5339b06672f)))))
(br 119
(k 7 12 0x123152c7022532ed2755e25aa55a8a533d5ac903ec8d1a16791c95097392321a92a559221cf72548f5aaf44b5ea1ca4eac4bd12d8c9194b5ea8aa9506232e5058d9e331526691c351a12b0d15af56486497a52c947f93a13e5290f650da3ed363227c872964af511a4957b1514b3c90e2f62a13e7939cb56ac1)
(br 134
(k 5 9 0x15a12a7aafcc954a6464a0a41ccf73a4725232648853f57f3317a1253d932af2a44aab592ed)
(br 114
(k 6 10 0x10550d25194950131c838671ccf6246870ff91bdd5ac5242588f72c51a738f7247254056abd1253d61e8ca0a16c23292a7dee611627f9cd6ac1)
(k 7 10 0x404495da39dfa950b576ac411731193257eafc16b257b8c90c942afc5fa546497f257ed2454a963252a494af82899bd4fd5f8af295231fa82a844aa0ac90857e98a7a885314f59990591afe92c70a5629fe415310b582c642fd7a5690f20d4a2d441a960b257b84ab245a90719052c3d7a64c95db21))))))
(br 69
(br 129
(br 91
(br 130
(k 6 10 0x831f53d7aad473906c50fab90f5315823d4c544a644f4779f913226771c5821dd3d4490d113496788933d729d1ea314f5a4a2627b415c87aa7d06465cea5)
(k 7 13 0x72a943bc839ea26404809f4ada0817aa5418ef27ce53ec64c51dead10ef5a5ad4434f53e921264506269d4487ea24a927d0648437c4d5ac910d4e90d474989fa86a155a5296a7a89aa744ecf51762bc4868ef628bd2d499106a53c95b3fe26e7))
(br 92
(k 7 12 0x23c9eb04ad2021e53d8a898a728f1c4c12b63b4b16a434f29088d1825688f304f235ad4839e8e57bc6407b9ead63a3161a7ebc42744ec64528fa20d3b3d4351e4adfa2d48d20d830521a4a5fa4ad3982856c5c274fd82d1e6afb)
(k 7 12 0x77cd47ea14a54847abdc3d4fa484f75690120a8e83d9326d9ea842034b8aa3a4660a1ee7a7d67ad44543d4e27b828a59f67b23b077b92108ed2d6a7dbdd5ac51054188d11a41c158a0718290541bd44feb23ece782b156a324b516b3d1927dc855ac10c123cad738c521a9aa249aab5f63148698b2123cc1418b526286b9c728b5909ef1911145d3535a8e7bbece221c7dbde02bd)))
(br 95
(k 7 12 0x1170872355aff27c4362639b9c1faa94a96acf1fe678ff8992c2d59e056942e57f8af8bd6cf733ce613572d6c97b9c72bfe267b112608bd2648610d1715b56bfcf61eaf12623fe0e3250a267212270d78ab472a84a9438af08930626ad1caa11fa86912a97381ee6d9884f3de0e1ad82734f843d1cc94d50505d0874acd4c954bf47892d548a939ad59f53)
(br 87
(k 7 11 0x13f0e6791125c8c1628b556c850515a314bd3897241bdc608bd15cf6264ad306672f01e6b67b17a64983533989f41c5c17a95358484bd60d4d064e43058a5e9cc5eaa666e7152234b51da90a1a3b535a9a54e6cf)
(br 65
(k 5 6 0x10aa5314838a9bdd1eb920e448e220e449e50abd0f245e425060ac1)
(br 57
(k 6 8 0x56af4b915a2b57a4bcf75ccc40eda9bdd73072023e88d2d572cf092ad4e27a86b6283693ab520a8d5c95ac1)
(k 7 11 0x12519eb507b2955ac51011c50abd11e54d5a3dae4c10f2304b982882ae482ad59e7bd0c929259ea4210a3d9f4ad10a2a51ecf5a829672494ef78ab58a2149c90a62a9490ab58224aad089808e285112a95e8ad50d530da7688f3054a2d4fa3051a4855b392a47e8b5568fd1fa2358a5a9c4ada9bc57263))))))
(br 87
(k 6 8 0xc10f7779ec1fa8d2c58213abd3dc5c2f60e1925ec1ea62f4839de315ef533d8bd53cef1ea7ebdca0c5d829f20a7e9922949e9fa9560890b058a3f4c12de939ad7ae7)
(k 7 12 0xfeff1ecc51123dc94a8ea09fe7f83854def07478f6b90f62c50a10738a742ba149e214e6bd0e64f52923290a729e895a08f7058190751c8390d1624aaf68e730e5434722960a888e5a09fc829faf7a98fd4f427c14629ca82895316825e9cc9094154dca7f738952c44f13d5e9cc21a7a8e706414fda09fe2ec1))))))))))
(br 125
(br 96
(br 134
(br 81
(br 79
(k 7 11 0x889fe911fe991727788bb4c9da663d5a6ff1ea92b24e2ad0ff699929d126a39fe88897c860a2632740d922fc97a2e5fbfc8294d494f230a4c9093b4997e8385f97a4ac9a587fa5ec984a54419de568ff414e2266ff6288922e951174ab248295a1a58a31505388551852a930e24cca677bfe964a494bfc4a839d2d3362cbe128d)
(br 97
(k 6 8 0xd324627f25a394b1033f97b947aa7423c40a473f2972f72a34408936990926d1a49c93a069345d9295)
(br 73
(k 7 13 0xf53149fb9481a4e950f23fc34b94fa1ca695693a3fd170c249d0324294a0e92d2cf26495d2b6518a1ea7d1c55a4e85f851ed2b898457164f3274abe44e95a72ac46293b45cabbfcb1728729c5024585b15c5d24e95a2e81954839fa612527f8f991c252a8d)
(k 7 12 0x17693a642b8c93f9768d2c41e5325889da46e529684a551a1763c92e255f2991762ee5a39419ce2778bec5998b79772d0c25d8952b92f334d894a56128d31bfc849621e48d40a2227445ab42fe968496f2fe4e95648939fa814462e25f570c5538a74bcfc8289d13a3eac5ea1dd8a4ac9c77c0e4655c468a74bcfc53d2c4bcef4692e5355712a4ccbe4227446b942691ac596dbdfe7b))))
(br 93
(br 88
(k 7 9 0x264a39fe9720a728ad92a4c1f5ea4ad2342838a4dca25c9917a569bc56a4e4b6b0933b9ca11737927255ea3c389476786f24c4b51f4785823ea7211cb2d7fa4757092a6d7a25c8f0df2511e855683988d61a3dcb2f)
(k 7 10 0x979bd321bd7a42ccf0838297e97c8d1a414bf102c52f45f8b982a3526af0f918e2e20a633e5fe0fa32b943c8cac597842bfc224c611242c8cdf2f5e89f91e224812665ee50ca4492f42af586a7042a5e5e12569a472f37885c4c47aae5ca4abf4983b91618a712e4d72f2fc7f99e49c4d1aad))
(br 87
(k 7 12 0x1113244ba2c52e2e8584f9de33c64cbd170b9983d93f1115a46b26a67317a4692a494955f89f9ed5717b2f96c8c41d2d9d8912c48d254674b61620e33a559e414b1222958b8bd2548d0655e91b2d45e468317e27e8920a8108b2e8da796297a0459752f212fd5a162e5314968389b49f93c151a2170719c83d2c47a222348f2465b3d493c2e0e2633b48d0bab984478a5cae0e0f30b0f323ab9cd2a93)
(br 83
(br 151
(k 6 12 0x18d7a58ccc99c3c6494b3284f2324cc9c0fa5d205ca5e87b1f52b3f4b8a49bc813261ec309743cc64b487b26260c6bd33c9f99a2c589021f4c90852569281619052b48510264a553ed3)
(br 61
(k 6 9 0x2b4858989dc4d234bcfc3fc908ad89ced2e12ab11267fc85134288b3fd1709594a2ec3a5c3c3944baf432a55861fcef91c9c8892718b3f949314a49495790c3cef06f4bc9e7612a62bbe4703)
(k 7 10 0x27cc304ab0e7e9713e0973ecfd864fd270312a22e954fb4c678b134d27571de8b93317a8b7f88124282a2d9e1025d2f445ab42f4f28988b82a148790f49df2954984ea04b5b9422642bd6199c7f99e4f89f2c46522ef541905255a603cc5d0b0f10a4aa0b0312ad3498e521482a742c4ca2c52ebd11732a55868f)))
(br 88
(br 105
(k 6 9 0x12b12b3b12b2f4d84acbd2e2149512b6b25b2f4f9bc12c7b4a905242954d8954fbfc1f4554e292ab50a8289fa4e929ec30aaa82d5c38aaa82c1d2a93)
(k 7 10 0x329ca234654aa3c7292abf27c214e52549f498e512692a55867f07f618e53d48514d4296d270f07d378839bc37a3d86107474f8619bc9da0a8f12a9da0a9f49c0c4a89d2559e1c4bd0e29d105394e28d07b5fa55361dc46b942148332af493a4a51e5e83a55862149d2fc7a9caaba4a83ab52697))
(br 86
(k 7 11 0x17b0b2264a884a551aff33c1852a0e69507f42e268d45afc43cd397834cdf2f33c38b264a48dde25d0334c3787b1c592246614699d2a9b0712151639897872ae57e8b99888c8495818bf25e8b9fe4952f45d929569a7c1c4b912785a7725176428990f0c3550ff4eeaad31174cd273989f81b24398679cce20fe40d3339d4cc28d4a828a1416dca3b88545c4c1f48572ae44288d3092739a557e93)
(k 6 9 0x125048526711de893ca144f62e4f5264b89d8e69381864cbd170e63c8772a9fa92a4da695090c14954984991283a55861e4bf20a8d0933fc939be0a9d25e49d0382b1417e739392e20e9381a553eb9)))))))
(br 122
(br 127
(k 7 11 0x2b424d2b4d8790f8bcc5190bb45c25d4a5397e58c3df245c24d2f0f72cb44cd1643d2334d334d94622d7612627da651a744f8d32ca9387ab67243c39a668b20aa314626c975293ed39789707d09fa9ad44fab6668b13e3189749a8c26c975293f49b4e0f21)
(br 78
(k 7 11 0x1059ca5f192168793982a54204b1416321bc49b3e470314a58869cbe1e07196c8e0af924e30e1e2c51913f058186193e46502b551c5c4598645e0e414619a62d5473f25f552a69d9078bdf50254d3b45c67a7e47c153920a8bc1d2622d2f45c4095345b3c3150220cc5288829f528c320e7f14e529bc4fd2a81b3e4721)
(br 71
(br 139
(k 7 9 0x2071917653c844fa42819b42ee421763ed864e0db31486073d16a2d4da29ca33e89320ca352cb4538c94852a32437aec4a96154d7e93192a392ab4192ad5f85395e52d052a1e452b254616156afca32965afd)
(k 7 9 0xf92a649b94a98ad9795319e4ddf33b81849953529b60b211f28195334e5e1f49512d97ad496ac5870f0a567890ab4699531a72f7b9b53e1b60630dcb191a624c569cc56b4dee21e7bc95053f52a29a3e95b27137568d352cb5f213e588b16187949c942b5ef190ad58cb5cb0b))
(br 64
(k 6 9 0x1190e24195e13e832329b529254669a6d21e28e2e29e322d6427d0f915391c860e1f3238282bca3a5c852740e2f3d09528e2efd)
(k 7 11 0x3e59e538e512b1757a0c2c5cabb0e58599e9b1f225c96a6ca7729174ab0c4f9ca909f20e549ab6463e52182a322bc3dc9556a7cf90955789527d5ae58585d24e954b42bd2afd0bf4993e52d274aab62e2067ca43051365792f4f92d2b44a8f2af7c8b130c7ba4e9f72c2c4b4fd57890a657681c5e6e73)))))
(br 114
(br 140
(br 92
(k 6 10 0x81539460ea2eadaa34992f07928e2e73a5f5d529f44b9461467d4993e48473a171322e73a8c17663459472f52cb4518a32fc5fa2d26126712253ead)
(br 148
(k 6 11 0x13ce2bf3dd1314e29dee89af453a26ad1465fa272d0c327c9f96d4f3d0933e84f9e513216498a76193ef75e86f27c38a4d5b250de28c51a7cc3a393d15e5194f5d4094b2f)
(br 71
(k 7 10 0x415471215e8bb28d1a28d5b1712da58ad7bc2c2360a44d0528ca192da5d962e18651a04a5978c32946d0ca8d25e899eebd09392ab68e234ad25f2d43c5e95af785d844688b4f8af12f5ea9c9f40846abc3ea9cad4984192f2142d4b53)
(k 7 10 0x73a2e85dac4685fc5d5a932d65188d83d1c5e85f9ee9b469253bd5b23091a0cef1174ed2357923519c51a091c8506af1ee9b12e8ba9d7a145388bf3edb42bce22fcfb5d08bc852f538448caaac855ebd12390cf6a681))))
(br 130
(k 5 7 0x5785ba2c8c8b8c391cdc91a261bce730c9f9ba241d441a965ab9)
(br 144
(br 127
(k 6 10 0x2fc79a6a15270f14d428ad0bf56c1e668b22648d362e4c52b50749a5c41cfa2e4c5968932d483a5d5aa3096a95721332d5358a2c489a4d5abb)
(k 7 13 0x24a7d13ead1ee39856c5d769310a42d2ea507d20e4daf64a25cbb24707177179ea0414653974a59e8895e893125499cd5a48c44af448d26ad8392d2f439ab6174518687856a8c1bd5a9eaee2f3711356a7aa4ca48589330c4f94b0ba689708ba8cfa9327c5da965a1ec6f14a37a7c0c64f9a6821764b9a45d96a4d5ab9))
(br 126
(k 7 11 0x28e2e85885a949389ab42b5264f91744d4ab9186186b91872f89cc4204b94f92687861ae52f898bb1464a95a2ecc3328795cd644dd2b418b824d2aaf2e43dc9549ab617250e25f8959e8bb12640a8e4a1e424d7e294f3615c87b12a1c55a2fd729309553b0e1e09ba4a54ad13e52ae61729)
(k 7 12 0x4bd4d12789cf417e97abca346b148990f16249c4ce29e8a314658a1ea711b1321624e1e23493899c6c2ad14697a1e85cb40714f94e739385f92a93578ad5d87d126ad5193d28cb12f423d26ad89849d268f2060e12d478cab11624aabc478b1378bb32ab61725)))))
(br 126
(br 94
(k 7 9 0x4bd1315e3dd3629c7ba6d0325266444e6495a64a449c95ee11754e4a8f89ab44a69252ca5c9c9ba530f0c397c4453987139891341c13673309071ccb3412562048f839e430e7e294afa98af8b9964a95)
(br 129
(k 6 8 0x4acf413e27d2b379e9731106189d67a5467a96262949b9729588cc4146b95294927e33cc387cc48bcf52b29)
(k 7 10 0x1024ea248887392ab4494a585a0a88ae4a0a5227cc3848c38794924ea294b3128282c96162aa51984b909357a667388a542049d8289d41494a92a55c875295290a352cf55a1727909f5ca8c1d493518a5afc5f9ccbb13d16ad9288d0539cda64a69693cf42e6b29494b544a5d64ca8286529693a3ca5a4e73a0c952b17)))
(br 130
(br 92
(k 6 12 0x49c9d4b493a544f8954e8732bca324a8b96c5c14a9f9689301ec6f4b994855289749a2c12e93146ffa584b8e727126f737a7d3b211194f84ad044f92b39126678934fc853b03)
(br 98
(k 6 10 0x40c26c41a7cdb211f22568d073cad5e934a89306f81aec9b408a34fcdc8188ca054e48c93519030a5a1a0c93a069328d3e9d02753ea32ee42ff)
(k 7 13 0x26f031174466e9f11348e0628e2e9d13e40c94494da11a8113e9d8b8529b427d062869f53a764227c1027146a3c5396f57413e8153d54e21b4ca9d81c6434e4224c9b9b92326e1873792c244de132713a4de4a27415ee748d26619473793be44ec5c0a737c9d234e86192757126445868ba3c89a228ba46a39bc0e7a95)))
(br 146
(br 94
(br 71
(k 7 10 0x8b8de528bb49c84838d38587989c9c89a8a87832ac485c4cb0cbe5a2df3b45c2eedeafc2c528bb498811cc28a15935390869cbc6988549c2def1915e698c34b9762bc9734cbb9090b30c61a54699872f87869cbc9f42def112162169b1cea7126b13e825e17193241ef45859ce65568b53252b09)
(br 64
(k 5 7 0x7b9f4952944665e85a6c2c865848429c439d164b99632a71214187b4d89b24ce224d2aaf)
(k 7 10 0x2551620e952b52621e953dd366103eb26128cd2c29c9316297a6cfa22c9356aec254a714abb45887d4cef4fc37888cfd87374b85d92b0921661c3c30cfa4fcf6f70c643d861f4df374d99461a468b856a5c4aa9c2b8f637a6e5e03dc8dee9b77849ab43787949a555e2147ba5f190ea42ab493a163dca3a5f33888c984a553e73)))
(br 86
(br 124
(k 5 8 0xde732670b24ca30ca21289d54459966729051ac49fa38de50d1312ea35283aafc42945268f)
(k 7 11 0x1150938911464ea42d7423e326d09f398938787584a54575461cda624ca543d164ac5c5d891a9439a7dee194bb5887b14ae721288a7d461cd0f13e1cd93094abbc254519d5924f89522e754984d92acf24c9f9b8d314a5d947171a6528a5256a70b33c324b2931ee1d5462227569a7d1e22e2ee1649a2c88a7d7321))
(k 7 10 0xa6a54459111cd3f2d0c34a8953bd361cc7ba3c5fa04a3a229510252a22b94f9b44090b39cc390840a8e2e0e75193737779f4878ef17e57a422fcaf7ca4c36a7ce60bb52841c653e13f194d9b48c96a7d40849a2e8b25436a7d72c5)))
(br 150
(br 98
(k 6 7 0x73a948589d73a4c5292688c5c28e3228e2250d2f12f51bfc1d4e71190a7c978bb858a37f8af14abb13e11a6312e7b7fa8e22ef)
(br 90
(k 6 13 0x2429f09f5684699e8b27d73110a57f88d2962e1064d946a519e7fa35de0e669afcb14bcad296b929511143458e657521518909c5a6ff4f829e5e7b12f0b27c34c97a3b0c4d89b69bfd7b19)
(k 7 9 0x1a72f4f88f57c6434c734f8ef44c899de734b8d33bd1347ab42be2229e6212e9d26c41abca3a227f94b4868aa78c8710e6a59769b1fe77a6e89a5c399a689a3d5a6507b14e8b1a625e268f1ce85a0c23c49bfd2e25e89bfd767d8c869a5c8b12f889ac53c844bc4d5aa5)))
(k 6 10 0x1471744c4fc0c2eca38b873275264090791c844f9ee0de4fcdd298189310391a2e7b16ae727e43110818b85f1be06274b594697d24a74fc6440c93be5261294bd1a730a397a753f09))))))))
(br 126
(br 94
(br 131
(k 7 11 0xad15e87cc415e4b994a55c84b994791534ba07310c246d252b29061c9eb21262558727a4893c2d2f988872fc4cd2e51e069594c345f89f09fa9a16bf9988b0c98690232ccd3627caf418a5a7d1713b4f8bf85ccc2fd2e172bf4595f53498970b9339eea9618a510b4be1a42d1ead22e3cae5a725)
(br 152
(br 137
(k 7 13 0x207474fd728f0975592f53861a5ea738843d3f5ca5c45a9cab3d95315255c34539565290b54d851e6513a1944ba544597671559dc5392f23d7643c42a5cbb25e4d427a167e87a2d568912f4592e4bd0b5d8972a6bb25e13e7e87a2d56ad1a642d2e42d1654849a1e99a2d56bf)
(k 7 10 0x10b3f206952069f90349d2b0d2829d84da55870f27625cbb739862247b15a974f81e652c3878a99168f0ad4ba7e174b0af8894b4449b97218c39dbd570fa184fe1a9722286aec9f88f29c95959370f6185795a4d8bb52c3c4dd1225d73110baaca229ac35a72f266938d3978af34c5593f338883991621aacd3152c38784ce1a5ca5c51e6687a2c49abc4a95a5792f4b895ae49f42b4e16bf))
(br 82
(k 7 10 0x5591f4110b7b825e5a8f89ab425f0f44d4996897c3c459a621f535252f0b9481e52f2d88ae425f1311657977179a81ed537bc44329537bc3c458b94b91f1396c04a0895a993334cacd4e5e27e8b2bcbb34e2e1a68f2bc5261e4795f778582eea6a0ab62725)
(br 75
(br 146
(k 6 8 0x2268f25e4a9dcbf10fa99ce44d094365e17e9385ab461861d2c49986bf2932f8695324cc3848584caab0ca55ab6273f)
(br 134
(k 6 9 0x87a1cbf27f131ce186959d91385c9c15a872fcea17e8f27e7b1ce8599d2b2912aa6ab64fc56aecc627e654d45597f49898bf10a4a9294e9044ad25864a42ed6535445490f6af6985593f35446672f)
(k 7 9 0x10b2530f44c9a872cb535938618f697cd6261d42a6a6650ca9acbe23010e59489a88972cb5298786518627f5597cd6260f72d1559fcbe22b91298584d65b558789515342dee5fcb434eab2f8884be7e72cb44ce5eb0cd626ad)))
(br 68
(br 134
(k 6 9 0x15e3f156579ec22f2d89a3c4ad2a89a2224cd38b89512699afc24cab478f7139acfc4a8955f8bf0bf558af49a564f4d116578ab2bd7627e8b156bb8989a99349446662ec9b176af27da72f)
(k 7 10 0x4dca70e59688ba4e8f19255cfe6b1321e11e2ed3f55cd6262a62ae7f2f88d5444d0b22e85d85ca45c97aa20f73fb0c4e6a4d42fe5697d5622b91139a91345c93c252b4909fc9c5d95e3267f179a82bd1e750bb3dd56578bba9855927134467e6512f878ab89b965b01))
(k 7 13 0xd34f97e4953644d11495570108f6193e23c47a155621516b925a44e6a22cd32ac4f913a9a4e4aad21e809274449589aaad7f0f5c857cac2bd7f2724e579a72f8682b5264d9564354e85055c952a2ae021571356bdc14f139a90d94c0c9a90d4f88556b4c1855a2ad2aa58952b48ba5eb942894a9e068b1a693abe7e7b))))))
(br 92
(br 114
(br 131
(k 5 8 0x79524147618bce421e5f3109fc5d2f518a9ab2651e45192aa14986d0f6a11e53f25)
(br 82
(k 6 8 0x53d2f69a57292a63da162b65f131164bd761e43da0d461b5390fe1ee7f6169c5c08769cbd4e19c56a5c96a528b0a945cad570f)
(br 61
(k 7 11 0x28e962045d4b51342da72f2064be6217f0da6c9d1725a4949dcb4a4ca497cd52e4d5294b42758649cae9a256c31172f98c3c30cab2e90213a53b0e1e0ca5fb0c26a8551aae2617e50a8e2e1e45fca45fc3d052771313a57c5d273f)
(k 7 12 0x4bcbf25e2549d61c3c21d864bc5d9171312f429170f0f742cfd564f9b4a58de0df2fa48a32ac549169327e5a2ad2f12649d3f55c4c80c5e6a1535585da1e5f130ab97c3e62890a39d8d330e5e09aab6a6ab094bdca610e38ca5353297ec387827f3534aac5d8a334c6b2ed0f2f21e9f89da6aa3cfc54d439ac3d2f329355fb0e2630c9314b29a7c93a4a8508955a3c49ab61697))))
(br 139
(br 82
(k 6 10 0x499fc29cc6898671ed268787b27d2981a2c97b4c4bc41b3cce3f8674394319c69cbd16bb1a63c90234e5e3c4831e4f625a8f24a7f73883252929e53ea3)
(k 7 11 0x5152d10343cd415e6549893698d309d4793ec3368579468114653871275268b1462fd5a4ea7c4495a1fd7e953dcfc34d2fa2869a344397e51a14a2ada95146579a7059c8650439fa061fc9310e431bda695948930952160a15c7f21c43a4e96a32bc24d2ad392c1c2552625424cca2750735818214ca46a9c9d45849a555e10aa92b576cf))
(br 134
(br 74
(k 7 10 0x7b33c2acf72b156518a31ee4e28cd3978ab28e56891350d27b25ccfaa8ab1ede21a45946ab43c43f9268d9890f4bc28d123dcac3c89357c9e9a27c7b13599aac3fb0c3da4e7e08b97c3c19d173367afc9da1611651d1e560de8d94897bc64b07)
(k 6 9 0x8913e9d08b9788b5fa3433d1625644a8d3e0f655a2c9f1155b3512956516545593e8db25083a8d0233c498bf6195624d1b3f275524942ad7f2b15944556226871359faade207b25e234546cbd1685))
(br 129
(k 5 7 0x618cf52ca461cd4679868283da4c32b0c418cacf9ac4c4fd866789594a5711)
(br 149
(k 7 10 0x97aac21662c325e9f94b1110a3dd4b0b0c392c1c618932529aa5eab11e3d8fec3878c3116ab15649abc55986a3888d324c34d1ec321e7b88f21516ab15649abe169514a4a8a3255e2254a53c8952960a09d2be0b2709598a0e52bde164cc5192a82cfe229f)
(k 7 10 0x4b9e33f4cc4f92661842b3cab2529324a94b0e1e30c6786561cec51885559872f89830e62aaa5497a14499866588857a7e555172f05faaccfa9845b3c99aae5e61c3c49956678bf1169faaccf97842afc6561c4e6aa9))))))
(br 97
(br 84
(br 131
(k 5 9 0x2850d252f50a3b1c9432897c350a147297a897102a3928654acfc2ab0f9792a9d24af7)
(k 7 12 0x88a26f7065929ea4a9fc8989aa14658690d45dea1f4a19299c40c7acfcf73951a2346521e832853a2269d3c42fe7f0d428f73952a1ee9521420ca19a93f2850a1ef0f7a99cdb310832fcca4344be1ae53d5253e9351d4e53d493a1e81cc4a487d53a4a29ca11f6273f3389544c4bd271eb3f3e92b0d51a5c428672149d3292d3de024bc969d4851ee1e2ed9fc94fa0654e8ab7ba152acf))
(k 7 11 0x46a9cab20e9f1274f9ca21e7324e9728d2a0f53c86f38a5c4ae1a19f177aa049f09fa073d89a4e21a879ee560e6cf8ba554e9d0ab29e1e20e85a3ca7699463dc85b4c974f8a734ca307369c1e2e2551726a98c4e06a1))
(br 93
(br 82
(k 6 10 0x12d2be5f0f42c448cb13067226a93292f2a5e24f52525f132c6699ac428ce69a1ca340c5c0ce6f8b83fc5dce45d1367c0c94880a062e4f4224ad97aae26e5)
(br 84
(k 6 9 0x11139c11f2d4391b1708586a6a10f0d72cbc8988d55872a1e5e12b5f9461ca872365f0d7387a93c5fa26654ae173111712f44ccb0d4692509ac062e92a2d0a4dc2a72f86a2f2510d2a73596c4d5acf)
(k 7 10 0x23482a048b9cf0310585851a05ce28c89a2ebf4984be631355b9454d264ca06729031ce9794e39c2ae6b2fadc344365e4d4938ba62e5448e70879792f738d385c3493869cbe1a8590b13555cbe26e54b91308f89c0d9ead)))
(br 95
(br 84
(k 7 12 0x27ce721b0b1eecf089cfde244d538682648d31c1e2e2670d45c8b93354e4b074f9074cdce23c41e670d85899c4478925a9c3d0b2024ac5c1929ac3ea6216670d67a2c44483c5c459cb0d4f90773a8c3de2623487a166d988444e622e2685222a34480ef0f8986592a1422c1166a7387a559eab)
(br 86
(br 114
(k 6 11 0x44ce720f172668720e28cd38b869c961a9f03b6a72583a1e89a1a1c50d43e52127579a66d225078ba4c86a1e1172f0f628c8b44cd626ab)
(k 7 11 0x69c2c51e0e85a4c87a16ab0a34a8459470792867c944ac466a9f078a55461e2956988f126f10634792524de26d113479e2890953d6521275334e4b0745c5c34d3e24cf624cda24c3d9a69f1a44b9169998899a6485a4c459469f83897678559273f33c25cd385a6b3128e8ba5e85a2e260af4988d5191642da73110e699463d9561ed273f0de21c8d28e8e15e69c2d270733d2b0d))
(k 7 11 0x46c349288d51a7c41d267387b43d5624c98aae1622c9ac242151669c2d3e04f2151e27c7b34c254f69378cfc10a1ede33f24d1613f49a554614724ce678a55a7078b84bceb0749c34e0f1722e438d34f8a9a2e7349a3c10c93939354be1e54c8789aadcaa1)))
(k 7 11 0x29434e7a224a18289f2242253ea551c5c88a2e979eea91ea1ccd39789f2247b51869cbc27d12a34ec344950a284cf1169f90b7aa955219e651e24064e8986aac4d51228d4a44428e22a50a392c1c88cd4459a629547174f88ba8c67c4e0609328e4b071132272549b3d524d453a5e22d0343a264f53527622e5e7b51cfc518870eaa392c1c4390389b3e1aad))))))
(br 131
(br 92
(br 134
(br 81
(k 7 10 0x7b02a5273f72b9c49d2ac31493e98a0eaf156888a8e9f09390c144fbc52a591ce978950f23dbb499bfd3e24b3b45c4fe42ff0539f9473ca7c92b9d274b0ae0f32ba3a2e27f214cdfe24292cfdce45c99bfc4967ee72969fa672f43893afc9734d868515a4e890c1453662ac9e5cab1)
(br 105
(k 6 8 0x21645ab442d1643aa44bc9d3dabc3da661cb3f4cdfe52c4bcc72710b3385a5c25292cfe2e2572715a42cce16931262552e5484aa4d3ac3)
(k 7 11 0x24e9991181a7c24eb152e621cab1414959da66af03fc6f21e66ad5f8cf57841d2d3f0fa21cbf56ccc88c0d3e8b21e2744ea560610542b941fc979f87f25dca0c73343d3f45ab57e20a8b24e2c6067f20a628712b5ca974f84e97a629e4568755e9cabf2c4788f12168d56a5427e4e54e7f0557a4c5489f12b0f10a23d63034e82793e51e0687a744a8b22556228e9d42cfd2ec3)))
(br 130
(k 7 14 0x5191f3944428cfa76c94519611db2593a7d1709fdbcf75189357830d2e1eec30ff45da67ba7e9351a543fc935194a8b09356d46458b69c4a37ba7cfa10a2e97c750c3379fe49a7c528d37f93f49a2d3b212722bca391849a747d938279169728c7ba4e9f12649d3e9d24e27451a9672ed8c8b790ea324c28d0a7d03fcf6a327c93a4a7642e5)
(br 118
(k 7 11 0x30e1f2b0c3878f7a2af51704ad74459ef455e8931652d57e8b28e568bc444587ba957a3dca594320c937ba7c998710e2ad49afc45d2f9f87d206721ec93a5a8dcb1914627d266183dd529319e4cc793dd3e8b06927cc35492aa39585492aaf095a5a8e2e0c39fa5c28a752a67949abc2b6668b5e84cd069f1234b8a0a555e4cd3e9325e50526588794fa8dcb25)
(br 114
(k 7 11 0x174714e42e8e2bd2b44f834e2f7d2828ba4d5a2169727ca08d38ba4d7b250919269d348919fea342824b0b699269727c73a467fa8cf217f4b294529fe9f5ad345193e24c49d055a27d7a1468724c3a8de38a7c22d3e3dd5e4952ebd0f72fd260bf27d2671a58f70e2bf37ab68a147331465fc5c4cd7e51c8c7ba6621da651cbebb19)
(k 7 12 0x2951630d2a21c9fb0d521ee83266731eec31ec52a22a34f9f433d166998620cc34f9b41f51612661a8d2a1167b9f43e9ec5aa8d3ec5146444a524e4224cb5093958a334e2ef14a9331627b92a90a4c295e28ba42a34f851a1c9f2429f89f78a4d52ad15327e661ec9f30e7e3c88f10a9322c9f126af086588ad0c687a7e8549a5e32bd)))))
(br 146
(br 94
(br 71
(k 5 8 0x21e8b20c7b95257a4c1479fac52ec30a915e278a54b9ee5e6192128a86c9e16d3)
(k 7 10 0x30c2558649bdc56a2c56b4c4d88b2bd2624d5226687d4cb1aa618cd324d5b3f4b9940f74fd6ac34b93607129753419ec54cf69357a0424449aa5a60c2bf27ca9458e727c2053652c69c9d227b03d9e696194712b4c254a4d5e0ca8118a792c4b1a7c24cd3aa86334c9332ab52e13e9f867aa8b1328f2970bf999265493e8b10e6192e4d90b49b4d0b0d))
(br 97
(k 7 10 0x1f53ec52524261a95117146f9629daa113f76886a1449cd3869cc424d34fe1a974aac425ca393a1e5f4a3698789f5ea12f506a29fc3cf71e286a7ea376aa41a7531a64a5472b45d2a257271e2f74f87517552b5)
(br 95
(br 134
(k 7 11 0xda9372ac4a908b28ce5549f419e43a2cd35483f95e9312642cf6d35884da964be12c951a541ec4aa4c4c92a9f51b143c50f13e73a988727e664cc4b95e27e6669032b952e57848bc44ceee87a626545d4d2627c212694ab254627e85a4da6ad)
(br 86
(k 6 10 0x33c1c52a9327c24da615e9334ea68f13e0da730933289327ce67145d2a549f32928e28e8727ea627e661ee9f519a648436a429f0e2908d38ba54c18afa9be526f1)
(br 118
(k 6 9 0x142a308b50a7c7890a3c516588f1518a38ba5424d1e12e93a9962e526627ea610a811cca9a3d3627d46a9)
(k 7 11 0x22ca927c458e63d9a61927b2529f51a54116a17c9521cc8f3c424c7b51d2428cd33d8c9126f945ce6a11f34d4a8a92c5ca5d13f535ca12645a858a5a8e51a6b54784cc9350b1499a4669ad65211724ef949b1439ad5e26d049b94a92d5161a6b539434d6b534789990951ad6522a517314458e651ad5e27d))))
(k 7 11 0x4fbdc86abc54d334588b9ec47a1da6b50d35483da55461cca34f867c3c3c47f4a92743d3f54a4cd303dc851727de20f67f23c1ce7f3da549f86a8d5a434a9294b5038a4d3e24d52ad57b24a98ad999260e69539439a7c3dce61ee9f3e5e23261aad4d87b0952b53e7321a528733c52a4855a93578f927c7cca44f83ea7e428b89f126af7cbc44993e3c44993ec956c3546c5))))
(br 134
(br 94
(br 66
(k 6 8 0x9330c589362548ca224f4fc0c27ec32f8c34a899a4e9f41a5c4cd7e17e3cccc90c0d3e8b0c324d0b9585fc2e4e9988b23c4a95a9726e5ed3)
(k 7 11 0x9724eaf13a8f2b42c493579c44b93a1629d16249abce2568ad274818712b64f8d13394dd43895b21aa9d410665578af093579d420d52654789d2068b24e49abce22068b2bd5b4515e56845a7caf38b144e92e4f857c9c49d2161a5c244794fc0d1e13a9f06149d26af388d3126af10b69a5c308859852e81a2d5a95))
(br 95
(br 74
(k 7 12 0x34cc342842c6399a2d32a912614b4fd267f25c4f5312eb4cf62bd3225c424e69334d0ab11ce4698628e73222a6db494a9a24cf190d9c1ecd2309322c8993ccf58a27ea5c8449c9c4993f330e69393d2fc2592a307f42ea6234879990f216879fc309e245ce6af1e28b4987b296226128d13f2b8731d6669f0b2308849cc8534a4d463fc49d1b0b13385a4da6ad)
(k 6 9 0x61a6669ac425e853198669aa413f3362a8c578f511a3a91ee5215621d4baa141a68f4688d1f5323c4512350af53955349))
(br 97
(k 6 8 0xa325c6d2744244bcfcd33ba1413a939388d818a3c24a3cfd6f4b85d1c48569a544e8699f48d21e9fa65ea1464d17c834290f34c9927e2fa8d2aa9)
(k 7 12 0x10326c389064aabc5187f21e81b3c40cfe4ea6c97b4c999212a9176992f8492f45e7e1fc7393cff3a89f23c939fe76a34a8991ea8d0a932a0a9d2b55ec92424989fa1c7f3fc90a529f5184bd3338a7c97a467b1921339db253ea314620a813888d1e4399e2714aa4d5ec5))))
(br 122
(br 144
(k 7 11 0x294918d37fad42a57e0e281246f11a6ff5a9f407b27dfeb529672186b52c4ba2071728a30de3230a334d7e28ca9a2cd35abfd333d09f418ff33d6a1465f1c58a0bf230e24bac44caa5869d1a648c45bfd7e33c94afcb522e9192624d3ef114667899a2d7e69bfce206f24c22e66ff78afc22cd37fad52aad)
(k 6 9 0x47afdf32718678a4e3e47fb942549367c0e460f15f9873f19e23c4aa7587038bcc40ad64986959585189f5fc9df230c61b3e064fc2c59e325461628f1619fa8c5193a7161c0e2f29))
(br 130
(k 6 9 0x2461c49fa8632bf14295bdc7c849afdcb271021f46d479fe1c4af0d338ac53a13f7f84fa04ff3ead45a9869d8c8af09fa5546ff12a38a758b21)
(br 114
(k 7 11 0xff2b4479febf0a2afc5195e40e8ac591c242b5fe13d4abfcb112624d1e22c99926a334dfead5f84e9fe45d233fe7a890d325dfead5e8b517a2b4e74507149a7412f4cce36d12b3d51bfd8b2112f4398a2bc4bec220d0a1ee49abc9f38a74a5a4e42e4212ed397a3d7a0e28d2b42f4e281076ad4bd38a3d7f19)
(k 7 11 0x30c91890abd2661a067b2228b84fbc49d9089d7ca8c8b89d2949913a3ea8e436d20690a122d622212b54c921206174af2927490bfc88bc546950bf4e45f8b561c3d2a12aad548af8b887a4e9521e7b92645ab57a09f568ad5484c56b293c52abf30c4be1e48d297baf62216abf09f4592e42a4e24cc3878b28b5276aa7110b497baf632ed)))))))
(br 136
(br 94
(br 61
(br 129
(k 5 7 0x26ca727c23ea68b9213dd3e10aa72d587351230ae62cfd4e4852b0799ecfd3f0d)
(br 123
(k 7 10 0x9a84bcfda72f0389df439287330cd39787391d144f95e2b4c248ce61f4aa8e648ab4954bca427f2f6188b0aeafcfe265553d12fa2bbc4050a4bcfe46ab097a052e48ce624697d545de4697cf42167e97c65da2d45598423cab56a0262a5ca298a739684067eab1cc4a83d578ab428955ad748092f44d5a4a92f62a5e6b53)
(k 7 11 0x156bf27c8993c5593e53926851561957243455a5432ae6421ac9336865204b7a42b918691a26ab62a5cb1839a24f22473f5fa5e2b5253161242d2f48c91a2f6312f3f90abc90857c355314a84dbe5e23cb911e5c8c36f2265ca5d219fb4c8ca0225f199484ba94b55585f8f220d4a975c897c643992d4bd2eb97682bf214bede1e57256509a9d0c6998629c93a9cfe4a12a4a5535fa4c54e4297a9e6b0f)))
(br 71
(br 75
(k 6 9 0x56972d30c6ab1a618c2d65b1355a3444d562fd2f4252112b0f12af731c2c172852246d5586525e90906855396a29d2ac3)
(k 7 13 0x2bcbb2a50f13e1e5870321e8182eca996a7ab51262ed5626cd316a56aec45a8689aae5e3dc7ba02d340d3e61cd42ad761a68728689aae5e152d34f8bb61c967e6d12d1572f28b0b5489f34c579cc34c8b4fc0c57aecea17681c34558ab9788cbdd3e61cd50a8910b4be1e6984fcd4499a7257b89f2bc85a42d32170f0d34fa16f75487ba7e06a5))
(br 86
(br 151
(k 7 11 0x87294f72bc7fa5c9886f919cc4b8ff2e54a05ccccc6972785f92e6312e870a525e667ba7ea68b091bdd0a4c4f73988926a3790aa54589fc94468ef44d12c50c52965a86a6a56d2392ccd2eab2664364646889a66ff4b93511309544aaa8a9287121e6b3f043964929ad22389132d55aec579364cc6f4b84590a571cd3ed3)
(k 7 11 0x634592d08b1d65a634bbfc5f8ca870c54952617645cfd5634c45aad121fe8b2bc699ee85156bb5295c5f95e2ec39abd121573f2fc86bfc1be46af0ef558bf44dfe44cbf3de46c54ba34878ef7b83dd0a39c3d5644d764850f1eeef4b89315349bdd5e15669916890b9499a6975fc2c7ba0669849cfc9292590cccd3243031374b8aaa4ab99fbdca61733f0ff99a5caf40cd306139bde869f))
(br 134
(k 5 8 0xaaa246193e9707997a7ebb04bafe1612ebf4693e4d4449694bd165f3311a4fd864853f03)
(k 7 13 0x909ee5fa4d1717e90bfc4861e7baac5ac528b94bd4d0e27e879ee99a6cc629c52a6cae4c445cfd572f0714588b99a062fda60e72f465ee9f17669a062acb9878538e244c65eec3232ed0b94389b21ea52b8bb116a725c9b086398973185ca95312baae5e21e7ba6c7793187aac4bafe1614e195360daf72ed573f1023155643d3f5ca5d8609755bdd3f25)))))
(br 98
(br 134
(br 159
(k 7 11 0xc31748d55a5c22d5646aec0da8b78a0612655a24499566d5d897b9c45a1c5f9ce932ac9f4bab42269330e0624cab14ec34b8514648d5d88724c89aac9f08799a272f45a145390a24c9f2aca7788f15783b90c8b25a2560b212462b626f14b84a92e4289545a9e067b09b3d9190ee4f9448d4292f186775d83da36060ee4a9ec9792a8d12ac327d2ea3)
(k 7 11 0x12f3dc844bc8d4ba472d12e25e4258de2af25e2269748c30d224491aa309745a665a4bc97a242beaf2390aec4bd564f95e23442a7d5b51896cbd7617e97aecaf918870ff4bd565695f0b0ce5792f45a349787551a7d2f330e726c9356891bbd4e2467b30d460f651a2d3f03))
(br 129
(k 6 10 0xc31b521186f709f39ab45a93e2574d28e6e5cc1425d4e25d6a08b469bce712177a4c9f5684fad44f93b48dde12e5aa067ea73d8919cc618f74fbc5473d)
(br 119
(br 81
(k 6 8 0x156ad0ff12f9f9eeab56cd49185a91b3f7f88d5588907b7bc8de33d0bb0973dcfdfe2962e11aab1ec18d2e52bdc7f92155cfe5e0f73dc843d91a55966472d)
(k 7 11 0x73c8452878c4cf68b1ce2b65e3d92f07b9292f9687b9ec4d16ab085c85570f0f620c7b4f86d07b89a2c48e9a851233d892a8b2397a5d56f712605da1a47210a591bdcf6af029c56a5cc655cfe5e25c892944b5567fa64939087893f7f885a5e8b55ab626bb))
(br 139
(k 6 9 0x13909f51bc44844ccb54abb0bb52c3c3c55e173392142265f9ee5af145814a8da198c93205764f42e6725dcb5473f)
(br 144
(k 7 11 0x224b5428f73d8c33fd474d0f630d473d09faaea615614aab92ab44b8b952851a95572d97843d6b4d14a4ccb61653455cfdce1ce97abc978ab89bdca68973c65a54ce79ecfcf68b12d1fead2243fd46a508ba79fe51d36662fc3dcf4ad2242168699d3451a95ee0fa97214319267b06324de20da8b25d56ad0448e2ad559722b53d7fa8e7e9f)
(k 6 9 0xda5695e50d1651cfc9e8ad978ad51ccc1b5e2f714628e662bc559e25ca2c9b972a39f887d3428e6678cf52b2b))))))
(br 90
(br 118
(k 6 10 0x33c8128c9f38c5c67bbc1ed9e6193698a544852e27d21254f623c4faad9ead19e618f61463dc5c2570b47946ef2193325a9fa1f171165d946ef27e1b51e56aa6c2b9)
(br 150
(k 7 11 0x5c9eca533c52aec17e7b2ace22ac4ba655a25ccf29573211a63987b1b4369f45fab436ae656136711a66792ead2e642404b90b94bab66a9f1325682bc9736a3c56a2c25c8b5590e4fa8d7229436a3423d723895aab12f80889a5ccf56a6576ef0871a69f4785fbfc419943ea8c33cd34c8ca3e8d336a3e0212f6109b4c93e3fd0f3109947b3d5a21c9f1062ecd336a3c6193e3a92b52a8d72a9)
(br 130
(k 4 7 0x950daf70cfa1a7695a9b2119e23c7d8c97303)
(br 86
(k 6 10 0x51a1c23d7613f54aed0e22cbb55823deed34f9b442ca93bd0e4bcef559334fa5c4c84b8bf38a66420e70f2fc7117e994a8789473f3dcd34f9ec4f89994339c3cf74a8992a576cf)
(k 7 10 0x9592e34d3e4d9c44fa3227e56b90f62acc39589f9ed3695176698ef7b8cf87a6621cc327c5ca8c34cae4f9868f1ee26c8b789ee7e7d0a377877bdc3c4ab4dc84da27d724cc7393f4fc847b946ef3e83993343d0b2b1569b13395afd2b4d152998990ef4ba04a93283bd2e52a049086995c69a7cc39fa3c909ecfa13651c8c970c31e3354cb3c3c67e25cf17b9ed2b3d)))))
(br 86
(br 134
(br 93
(k 7 12 0x26a539df3d44caa0a32142d4443825b2f55a24aa2ac97a1c8d42a2c4fe269789fc4c9fcbde210e454b8710fa4bc6d4ccb59f2512124c479fe97a7e873682fd1385a4c2feae9fa1c8d44885afc85c8446a1713056d231dd5e5a998e718c879f9a72f4b93326e99c2ce725a99cbd9e75)
(k 7 12 0xf124c979262342350aab89a2c1bcff27c4bcbd173304b9e32149abc4a9139f917030f640dce2155613f334ba8c4b945978a349b4c579a62268b25ed39f91324c9fa8ca99265183aa4e46af112d39085392a898da8b13544a8e6644c9b34c89a2c9fa8e06c925a7889348d5e22d2312a931724aa8c1ed461ed17139f89f2bc97972898931728727d2e8b11a25526214955593ea3998b927e5ca4c4ba7da6bf))
(br 118
(k 7 12 0x89bc4295e32119ea93bc0939fbc4f613f3d9942a7253dbc642092bc51651cfcf710a92b4d3e4944f99e733c5524a4ab12e10b3f3dbc52abf1125282ccfd333dd3e1162cbddde2aa7311b5d3c52a0f749c8caab3d52b9)
(br 93
(k 5 7 0x97a1697097bc642a5113558ab4b8ab5284fd571367bbc10f2f7892d2fd9ea9)
(br 100
(k 6 10 0x156a54594721146308614788b55d7443cf6679cc156a39f9a60a555a2c67a561e27e6685015f5390a2c9527d4a08b9fc848795eef3dbc42bd9ea9)
(k 7 10 0x44e7e7b2941e33f3d8454b8972a6f152c8424caf6792e14a4b89367c86aa1ec3d965e29509712ea39f88b25c4ba8e661bdee9f13e27d9ea9093788710e2b9264a6bc6424bd0b4b8931e2a33dccf26a971e24bb4d3e43cf70931cdeecf25c4bbc52a0f14cd0b4393e9733d52bf)))))
(br 118
(k 7 11 0x3bc4fe46528f16798619e8f19ef15f93f33c4b8879f99ebf30c2fd0a59868bf4a89510ac344aa45495e2961e225197b89f2eca9a26ab24cc39f84f09f9797e89bc478a5c3c67eaf0ab4ac3cf64fd05152978f64f9d44fe2e77a949fa5546b9)
(k 7 11 0x1134592651cfc51ccd030a381b0c0f6ab788a999844a472113e5fccc54cfd461eca381b244cd5640d1e40cf63c5462bc3da8e5640caf1ec3c93548de2a34489333cf10f6518794289378cfc558a6aac9f51ccd7eb9086afd4628cf75588b27c9f93f0313f5190d579ee81a55722bd0324281aec04b9ecfb214592a12e7ba8d3e2575d10a8d81ae54b05))))))
(br 86
(br 146
(br 103
(br 93
(k 7 9 0x4d9d49310e7108f3288f96ac423c90a4e2e4cc24d573f899134cc93266638493f10e49ccc4ccb61af925a1cd338489390886a5ca1a4c3baac42e5a52d3f90a3e2621b3328e998c70958bbc8781965a8f7c84c8eb2d089a3d32499961aa9)
(k 7 10 0xe6f72467f099c25f254d234ce1a9715ec90b5214a9a1a734a899a26851de737b923465091093e6c71304ad4e1b0f1def70f927c63428b13bccd2eab27e21abf9980c9a99ecfe951335caa61e27dee2a486a555e93))
(br 124
(br 93
(br 134
(k 6 8 0x51d3f08724ce23accc3bd2f998a389348e7f5584994998872ad2324e7ef128e2c4995fa961d424ca3a59c6b32d)
(k 7 10 0x1ce439334fd272915f9396b48e7e4b65eab09fa672f25ef1439094cc2da3c1c67ef148d262a6ef24f2f2ca529539aa473f55c4c1946f25a1b5423952d0cf2132a4d1e1bcb10fe37a9418e7e872a6a38afa58bf48436ac67e9378c5c4be662b214232b9509a3c4c5f86d5094352d572af5332a4d1e23cbf286ef24652cbd570b))
(k 7 12 0x28c28d4224e26859cd0d2261139fa12714b92f2273f458898a1849c546ab063518af13e50a8e2e25ca315650a2e26f11560ab27cbc2a4ca55cfd162b32d0937793e97ccc4ce5e4b53e77c2c9fc4c96c252e1cc9357af486a2e85843cfe2622d563c4789fc8b27e49d3f869e29710b45d1e869e2af49935109948969a61a2971778a4c38aad46bf))
(br 82
(k 7 11 0x2ac44dde8b88ba2e42f10a38b89f0fe4595eef8c851984852ae424bc22ddf1315e27d16699471778b2444d2f788379852f14387a5eab908652ac4862ef177aec9d90f97977186160debb34ca38b91721e8bbc52a2168ba2ca34fae430917a290a12eb90d347835cfc89cb4f755a4632bd)
(br 75
(br 134
(k 7 12 0x2157f315645fa17211455e8871f45e9d57621421ce24caec3492f9995e4fae43e8c234afc7a545210fab9266bf28d54878939f8d34fd0fba8692c50b4be661bc7b24d5e28e91ac4e742c99a2669a472f5d885a467b21c3d8d285a4d7e6513e2fe6227e939088994669d665e44cd31760cb475fcc616176bf3bd2f4fe472d0b127e764cc43c4c98d4cd3978c52ee46f1)
(br 133
(k 6 10 0x28e4795f0912676c3c978bd478bd559732110f0e69f1628f2bd7a2472f5d89f132ab6284129a919a66d126af5cb94628935e87baf646ef)
(br 132
(k 6 8 0x9313f352a69f89faadca2ad3f4713344d7ae708727cbd398990d33daf51e25a711de72aec8ca5abd55cbc55854d572f12f55cfd7b23)
(k 7 12 0xef1de90cbc34d7a2f5ce1335c9e32f438b94f897d0ca30855e93f33559474ed3349cfc25e672bc2e6baa2bdd7a17255cfc55a8af772c8c4392f54c21d573f5e82473f4bd0eb925e4d497a1e7eab72897aac27eab7bc8dde4d45c93f3bd573b90c4c768429218caf4e59a89b17abb17a7b2a6315ca565355eaae5f0f))))
(br 61
(br 145
(k 5 7 0x10d3945597286cfc265ca5eabc11955afdca7787311942aad7af7)
(br 159
(k 7 13 0x5ca8cd308ba2d0f3de8621abf038a9cf745aae264344290d5faac8cae54669cd42adca34cab878e5898f1868a59e2a99fe2e2268b28d7210a8b2bc57b4d7aed21a7888bb4d7a2126523c69885486a70d036b4c0da9094c4b0aa47a9a2e2ef15f82da426121422e2ef15ca4c5592f8792f84897b4c84a4ea3869351e33b0a355a1a78cbe26c9)
(k 7 11 0x3dc4855e7b9a72f12f9097a77c9c11ed314669b265f09042592a31e2d39785f992a334e4f0d0931cdee9384fc9c4fcbda70b135a9a86156bd116a9a56b9858c91e3431362f55ed397c3c54d2f729218588b2f4e5878578f169cbd0f0a334d3f27868a1c3c2fd26af28c518733c53e434b93c52949b4e2f31)))
(br 54
(br 145
(k 5 9 0x2f5363bc093aec650abd55bdc2fd26af17a465ca0ca78cfe1abb)
(br 159
(k 7 10 0x22c58aec5db9c738f1a98bd4d88ba5e6326b135da1c17b3545847c650d69a7c9a89126a8544dee4cd13119aea733545889d1c8ccd576ab156788b115669d4d7a15350e5254e1a27de2531533f9535789f69a3d7e21a8ccd42c63289d1ce72862645d2fea6349ce50c5358c5d7693)
(k 6 9 0xa1aae5f0f42c50e1e3c50f2f5262645ea3c47942329e2935d84993ef169c5c558a9a4c54d264fb4d7e0bf4996222d32653c5770d)))
(k 5 7 0x8caf50aab0bd5fa4caf139215ca21d5232442afe1aa3)))))))
(br 151
(br 134
(br 105
(k 6 10 0xe6955f8e55d9922fc8f2bd7a890c67f9624cc999bd7a970518a745b24bf448bf4ba7c4a88525c572bd7a44c78a559212e57af457a35727b)
(br 81
(k 7 10 0x5108552de27b112ab1339fa5a72a5c4b87c98c2bb951a224971d49abe50e112e53e556bb0ea266ff4f845a1c7b1f2ff25b23468779165d27e99bfd56c52aa7893315d1a8988b27d72bf27e44c2ae7e950e29f13e55a2d1227c93a129fa5478a2cf6c9)
(br 93
(k 7 14 0x55a2487a1296be432b3c909595165a0ff38a5ccf849213952dab89acb462a6b09878a704f458973a9c44b91a56cca3e54e5ca1e7e631fe172ab07121c8d214753398d2e4d4ff4481d65aff25b357c93511a43bb59f3315e7283383a98d2e57d4c96a7e25c612be664f389720a244ccc46abc4690ea911a4490a43be54f2310f459ca4f5358492333e5a1c4cf08b38aac848861c4ab2aa659a833a9a1e7f13)
(k 7 11 0x77ccc0ea8729c9599af4c50c94a8bd3254e3259e3fcc9256670f07b5392aaf0859985fbe4a9a670f39818af991a273f0ba89c3c2aabd2e535338b9226bd96ccd2eab07b57843a9d5b878a714f0f09753b14bf2e4c62fcc90ab5c8ab5e97e5553f64a245f855a9d7a2ac3fd0a871bc635ca5c25427d55fe62be66625cf90c998a6b0f10e1e2c93d8bd2b2c5325565fcfe268b))))
(br 122
(k 6 11 0x949a6e517ef911611655cb6660977c9caab1e23fd7e8b3192153464cc4cf0adbfd7ef9398c92fda70f0d31a73f33c69a9d3e29dcb1914e6493f5f8f9294bf3254717)
(br 114
(br 140
(k 7 9 0x17669a9c5f9769fc4c43d4c9d07b9f90f1a73f4b94b291163992e4fca76288b5f843cfc5190ea548d76ab13536844aac45a7c7ba1e8798842aac1f5469f17651a1c7b9fa4610a4ba2cd306343aec42a8d4ab9)
(k 7 11 0x4fca544c698699eeab0f21e11398c3d560877f9570f11651c4d7e28c24e99aae27356292942c559554fdfe1173349e523fe6b135dbe443e6a7f8971ec999466985d9b65aa55c8b598825d72ab246bb14ad30de21c997f94a5587b295a70faac8444e6aa283d92e8d14669d041c6534d516c228c9734cbb0f61f27355c9e7b09))
(br 118
(k 6 10 0x176ef49c549555ec3c5a92a5e84397abb5299f17176698a2b4e172114a192a790834d7e9733ca71169aae53e1728b28c67aedde25cf70ae99a2cd32bd7b19)
(k 7 12 0x34d0f3dc9188b5cccc19cff8cc242f6321564b91a64bbc3d913449134baf451a26f9849131274f844aed2744eb61ec9f28689aacff9f8bb91c24559fe9ba1e28c7b22e26f99ab14458da2ecde2ca2e12162a7c6783da8cbb26a7fa5d8aef09ba5c8944d2362af612266918458e65dbfe1f557c8a51fe52c8453899cd5729f0ff4b99eef0a5cd4c52ee7e1d43bceb353152e06d5ca5cbb52af6332d)))))
(br 161
(br 122
(k 7 9 0x10f17651c5c19e733c62e2ae1f211ca87843aec64976a38b93b33c4fc0c505771790cdc2fdf21fee51625fbe61e19f030735fb96324d4589463c57f310cf8189393ca62e1564fb148b956bb13b8783c5267b8bafc5a90f55b3e4271087aacb567890c3c3690f49c49bc4f667c5d7e2570f0a551c5d9295)
(br 118
(k 7 11 0x99a4eef14a3db953514b3d9e24f64f1728a1ee52153459ec55a24a533e2623ca9afccf1461cc7b5787b699532c57678c5d0b98c8426aab1136497e7b296421eccf1ee69a9c45aba9aae53e1ef5f14b33172af5e85da9c478931123daad7f1309f2ad123dae5cb19)
(br 114
(br 140
(k 6 10 0xf728c39afc1ee6a529467ba9c2ae1e2ed1e24c8f1169fa46ab5fc4c9a8518895faac9f13a27cbf38a4e62267359f8519f46d52849afe46b9)
(k 7 11 0x3fe630f07355a53131561ff1351b142168f89aec5197625aff878af8ae8d17693ca487cd626bf0bb4a53b26654c519ee7f35558ef0f749afe4612652a6aab8785195c52a9c579a64a5452e57e9314a50526bb8b897294918bac50f925d26918bb52d56172126a51e4e4d49ad4d0b908a89169727e7b18a5d9131c57ef9949fe5144b95e519764a4ff5fd564709))
(br 150
(k 6 11 0x919feef17616355294ff87be44f9de5e85da267bcd5470ef2f5270b3fd2362c249da163fc62a9c9aae53e515353fc4788b216977fc4c4b95e7fa9c4b93557ae57b19)
(k 7 13 0x2fcb148491bdc6997634d2e458ab9fc4c49a8e4fc9799ae41ecaa5290aa72527f842a9e33090bd8c89f909177c9097788193f5ec650919252a472107d10478a242eca31cc8b55965de28c9722d7e7fbe62627e4fdde87aacff2a69f48c2ac975e90f2fd162144f9ed4f1912384855bbc45a7ebf3fe2687be66ac5)))))
(br 140
(k 7 10 0x1359f9ec51a9442d2e324b9529132e47a9c4f72107b5389333deb030bf7a92e2d4f53d8f56783dd8a7b33d4e5ca7c3fd2e678b926a3fd7697173232427bb3ddaef043a3c48d0b89aad7629d8a48c1b493a7e7b55c4d7e4ec4fa940f68b8b89327e77312761b68f3f12651c8d72e5)
(br 122
(k 5 7 0x4ed2333c7b92372893afdf30b0ff54a061267fafdf23c4a9aac1eda6ff0bf2d6a681b3e430f)
(k 7 11 0x4acad3567aa46499eef3943d94a67c5c45dda48d1796bc42548b1163252a22e2f317693b17e2aebf588f72312354e7a5a87b177532c6aaff27a4f64698c5c5298a25c5ca945dc8eab0b72c840ff38d561606553cf62e4fc4d6c298aaa8f0a19e8991c6aaff89828dfe7111749e5228c55d0e46aedfe2ed57135f90b45d130bf2ae1e24c9d24e9faae273508d2862e142789565989cf58af9))))))
(br 81
(br 146
(br 134
(k 7 11 0x85097619331ed622fd727d17e0fb3f618919d56207b48cfa42afd72e50f148d7221323649364bd0925c84cfc2ac9327de21ed93313e484a67235fa541e64e9785d17e931322fd2ac99f83dcbc9782e9de7ec327d2e10b3f12a428f643cbc1dc959fb0e462ac9b0f2bf2c20ee93267233ca65f2c5)
(br 118
(k 6 10 0x4a94b211625081ecfa91b957252c649f8932ad7627ea9395863943c586a95f8bf12f1496192b3f4b85fcfcf6e55cc4c5d89327c789ed7e48c8c97e7b2957317)
(br 62
(k 7 12 0x77bc409372cfe320939fc14e55fae41864fcece70b540cbe42315de08cae4ba265032f72a5c5f952729de2fc61ad5023bde217e952a4e55cc8c45dea7297e2fcf162be43bd7645c8b93f1907b82a2e22eb54fcad72a5)
(k 7 12 0x7b30cc909fa55921e4991563da5646b5176a511e48d72157235a8931cb23628bb156c513eb952cb45c97e22e957a87aac4b9728952ecb9528e51862042b956953dcfca51ea2c94230c7b4ac8c2a676152972965e1eca58b8b991cb40bf4ab94ef84a334d5a8a129455a64186f948ce67890955a548cd358a5d))))
(br 156
(br 140
(k 7 13 0x42bb42765e7fbd42748da389d2e5dae512f3fdea45dda1869d1dab9728c33143958b6f13562aac13b0510ae5b79dab91725abfe7e09f5ca743e8ef1f572ed3d41f53e81ad42747d4fb169a7b1da1feef27d6a11a9f6289d88197ad4c513b4bcfab972a5c4e9027788d2ac9d2e5cb230ff3e992395762ac9f6283e8e542a2c124613ea7c76a0572a5)
(br 139
(k 6 11 0x2758a770ed5cafc255da404ed72cc40ff5f89d61a560a76901728b0d04c313a1dde27b62c8c8084ec152d3b57262a9411ea15d97e2844a8fac32fdca234f1161828a19ea758af9)
(k 7 12 0xb93fc5c8c34e8b99fc0c1fea15f92b5cb943d542275865f8ab2758af91f23be461ee4eb0dea3244fe46c31febf0a59589f1ed235fae43e8b9246714eb147f8c530d3a48ca576bd60b210bf3e58a4f49183bcb53d978b92edfe1fe8d5fc0413a7d6198a1427d2357ef97289f93f7f85ca9430cfa3b97e9ecfe5e1febf91b945089d6198a5fbe60b13)))
(br 134
(br 98
(k 7 12 0x1fe64c844d4c978d2d2703ca148d2e8a77f94b4243b8bf4ac9d933f16f90a4e9981dd5655d0e3d974c9ad84ad56565353d9742ed56ff07b93b267e8902366672d344293b1251a18ceb3f7f9214ccb4c241eeaea5b94558f6438a761cfcba9717e212579ec53a1cba0f23393a8d0f22972946c25fef912a2ecee3952d424c621453a5c728eebb9f88d0be7caac2ec9e879985fa544298660d5b3d9de4f23)
(br 100
(k 6 8 0x2fca907b15e897aa3407727e4f0507327c7793cd5129d13f5589fafc99a4e49e7eab44893aac2bafcf695)
(k 7 13 0x953d47aa347a9314fdca42a7c4a90aab03e9135b4c5a61d4850973e93152512e525a46bd42fa547a87d2149240a9e7e0ef3f08fa5842a9e7ee558876d2c3ecfc950f68127d3ac30fa12e757281d4a5a3512e554aec17f353a8b12967d7283fe9a58a6a9f4e815d7e30d3544d352a1a69fb0c870ea319568923234de23fc72974813c9ec4652172a5d0ab9)))
(br 130
(k 7 13 0x27e7bc6484cac18a64a7476ae42e4f6819f84092a5cc9d4b170b79eeab648ed6197e1da3ebfc9d8c891b0cbf7a8ab13e224a5b7a74276de4fbfd8a29a8109d5be9aff48c4287ba7c8ba6a95732123211335232ed48d862857e2947d1567fa243fcab9fa46a15d8226932d45c80c8c4d4859fc644ea5a1fe5bcbb49a6c8572e508da29561570108146a857624293a758af9)
(br 118
(k 6 10 0x4cdcb29172448b95292113e4ac9cf198c5c9f87b324bf2e5162947d224448fa5f07b25d6a7114a3a9624ce6ab94f83d96210f339aae5de4fd292744393f9aae5cb19)
(br 122
(k 6 9 0x1033f4c4f924e78a5aa50f67cafc4d4819fb0c93b243fca5325164c53f1ee99a7e855345a992714f93f4d523295cb19)
(k 7 11 0x13f89c043bd2e2e54b19052cb62e80827e9d9aa7e3213f3513a175567fbbe122329d12384a332d9089d22e84cf5f2c51766293d80a423149a8bb4ce7b0117e5c8ff48ca55dcb6262d491a85011234689aa24f948d3ac50fa4e8b52ecf6123dd3d4b41f52e25c5ccb53d2ed1c4f67e810b08b942cfd3b3548c4d4855ca9632e5)))))))
(br 76
(br 146
(br 134
(k 6 9 0x11657b243fa1e43c4bcb132a5dcac30cf2c4fa3284ba466572aec5791625c33d52bb3e87f097b3cf954a2c91926af4aafc4d83ca5d5625c959365fbe576c5)
(br 118
(k 7 11 0x4fd1619e958795ec90ef15691b962633e1e2a697962a110297a9432845cbd42cf8b8ef1cb2325c2062e909dea585aec3c42267b7b91657aad2a1164bc2cd34f8479e255c4d0b5488b2bcbb19e8f0d3368d32bcf622cbb67bc62ebf)
(br 150
(k 6 10 0xf1619235daa4116a11de8355a944b8da1f27d549233e47d156479b576e51de558a590901548ef48442cc34bb9485aa4ba26cab22e216bb30cd32e94a8f36ad414b2139556c5)
(k 7 13 0x3142a5865db943bd4a3bd6a14ef9628b520b2b3d42d51e55afd2a0f54bad5ca1ea72b0c729eabb0f97aafc3c472b0cd33b890c14f1959093c536216e57a88f3c57eb5368bf2ecf50e65db14fb4d09bb0cab33c4dcda33cbb2f5a85d956f962891bc4c51863e5235d956e5898af2ecd314a2ecc57cc9c619a61426d5db962e42434c9536a7d173e60b3d))))
(br 134
(k 7 11 0xaf1cc4cd164e88933d231133357b24123202f939c9c4fe464fe2628b012263ccb6669755b144cd564b855ccc955790f14919e9590ccc255531345afc55889538a70da67aa45399e738793f43c27ef52969fb94faa90ca38ac47a89d4084093c1c65a449ea9e975caa74bb0c27ea9769ca10245be418cd69717e13c8b96a2430d3d4b843cfd097ca9d8abb)
(br 98
(k 7 10 0x43c5fa2c275ee399210e6485023b9214254ee54bb0c224a525a80c8dee24296a24394ef93c8c43d3af93984494af74cc9aa5b0f1f31345843e024f612e51134e84ec4e7af90a4c2438a874f3d53a1c477a265b214baac45909485de44d2342444c85ca5348bcf5f2bb)
(br 122
(k 6 9 0x17e61c84728bf7cc2c399215a9922bc96aac3b6428b5f84b5214dad4548a97cafda613b212de54cb5870f078b255e515533c57e4b58717)
(k 7 10 0x11348c43cfd5277c0427b0912ea6a470161889a133d226a69230ca44c4e5a26e43c4c9fc5e7b015db943dcd3a684bafcc30f93965abb508c930c728f92962ebb17e3958614af922e89b9576890c37ba4e514ff69a567a09748dcac31f227a7d19449e7a44d2396a25cabb80c14324bf1cabb828b50af16ad34acc642ed)))))
(br 94
(br 124
(k 6 9 0x24c5392d58b0c8b15330e1249d3f486260c358d1ca585a5c20cba52926af0858092d1e4e230c50e4e9faac849ca96ac4a932aec378794a909428935790d28e49c2d5242d4ad3)
(br 82
(k 6 10 0x11325e2ace789a16972264588ba9a2e11621aac9b9788b26e170f0934b6024aabc858a949845aad0b89bdc87a162e632d3)
(br 75
(k 7 10 0x29c9b10f76d4d1334c90a1e25e58c66864fc4fe8f632772189aac50e1293a26e702569b09233219782554e63162369de4e4bd538784865e430ed97aec8ca9c84a27479fb0cb08d35fa321dcbf1063198697d35022c43958669cbc55bdc69893a134961afe8e1f4969cab925458995db0b)
(k 7 10 0x97a16f710ba1a5ea5c3c3de16878a73dcaf34e5e730e61cd6a24d5e69c9c69889aaca74595e2be4e21cc324c49abc4588569a7c9388cc04654289ac4d76ab11780aa4db3f072a14ab2bc57976b12a4ca22c4a9cc43d275f9e4f616a850d35faa4db31))))
(br 82
(k 6 8 0x23282a7c20b3f4584fa0dee58b3c1568b2bcd32e887a2c4fb4cfac913e8b9a606d90a2c50cf745a7e321ef4306d45aac9334e56b9)
(br 90
(k 7 12 0x22ef50959a99222ce5186698f5212bfa6a54ba34c8b08b879ef2b11669cfcfa7b15617420d024a838902432ee5e85875204fae561a5c2ecd32ac9f22ec39f85d9a6a92325daac7b93f69a7c1cb0e6a25642d76ab09734d2ac32e88caacbb1761044f2fd2ec3409b454916778c310516d78c5e868b9f85095658bbc85986812a5761022ec2c85a0c77c4deecf)
(br 118
(k 6 11 0x22e72a84b1254f50d34f885aad76618bb54885aac7ba7cc35c9b40f14a92772afcc3508c35890f1873f22caf5c9ec4a95609558c3417e9558b958697054afc1d57e4aa0ab9458a12a5762e5eecf)
(k 7 11 0x4b9a6c3324b90ab2bcba2c4fa425212437d54cdabf097618619a73f33d726487344c57a4c879094bb0cd35fc342fca9369170cf21ec3589925d22e549866d4a87cac4a93ebd42268129a4a9ee9336815c432ed5610fa99cc8baed266d5f8bf5484bc342ea1abb07ca1e5d3f8f95d90f42c9793fa3c352ec3588bf0f64652e5d1f42ae561e52d2857e8c9b572e5))))))))))))
(br 133
(br 131
(br 105
(br 126
(br 89
(k 6 9 0xa106f3285d5ca544a93abd0989bd3a26292d64929bd8e9912f4a84a9848b5e9328115a489424cb24186524e9131494c4f6950c24c8a99ed2b256393113a3fce572a5)
(k 7 11 0x1bc8745a669724c4350a4a84ace60ac324a24d8e10b17126c76188511e2e5268ba541951623d2af90ff4c83ecad26c75fa8423e4a5c86107919516b95e8953d4265414acc424e825086125c37a4d2a52d5347c944bc95d7d16479265153924e2eb963a942e52a7286324c7fccc97a3e89a2d7a24c2e51717099a968b46c3414b92a4cc224cff45af57ead20a3244a9cab925ec73789592597b1d32af))
(br 114
(k 7 12 0x12524aad0939c823cc339458184fa7b11d3e9748ea2a852b68292ae41846f5c895274b90e6e724e41672979ed6aaf1014c8ad2642be4e9c9ec809bd3a86972b307fa4ca55c94124a80a656614a610714e94a6f2029957886bfd62c7)
(br 122
(k 6 9 0x12aa912aaf04e9bd2a23a8115b290f649cde9da4acc11abf93be48a9862b44a992b315aaf08b5488d56afe670d049cde955986f5788f548a49274552b414cc57d0536849d7c8f11f2f3ec954ac7)
(br 123
(k 7 9 0x2cc22c935ca5659ab43289724295a4d7224d8e2951147af45985f926a917eb35689d2b43a94142ae44b8c74ad2624d1f255ec742752b4a892ac5f2254a56384958e95275664845293ac713a52acd7305)
(k 6 10 0x2569557857cad154e567051725a97a4bd336388b45422d5212aaaa5caaa4d622aa6324c8b56cce1aff11e2bca925ea563863a949d829250bf58b0c25c935895e2153a1557f986b12ccaf4acce1af9)))))
(br 97
(br 123
(k 6 9 0xf53b494972b520a5096a3f50527d2e9d05cc652e4a56a10ab95faf416a5ec657216ab9172c58e833d274aa744a89f22d3ab982c847ea0af90ed9191626c8b979053253ec7)
(k 7 13 0x1bced21b19042aa61a5cafc3b50d2ce468c8fd2f5210389824aacd928cc365e24286b25194f8b91da7ec357e971922549f4850d182589014ebe60a0a8ac482a761aed2464349d82be52f2712f7688aac6323b4f52547692ab36484a93a3b4952752f2f1274e8c14a9bc23ddab127210a8b276920f24b93a8f76ae60ac7))
(br 89
(br 99
(br 95
(k 5 8 0x58943251520fb254cbb424c4964e7b7a86f2a6a1a4e49696937e9250df332ab153f5da95)
(k 7 12 0x16240532e51db19037a4c8ea65ca7ea8439880a664e2949315e24a4aa027b27a66961c4394e645a3e57a65422652e454264a5afce44c92e2951612b454e6576f12aa08a0c0533270e2508fd5c89560838a749558925404b90da95528fd12a86a02e54cd2cdf0509506f4ab05ea25c1bc7fa5a95fa24499414f72a27ba55dac9))
(br 123
(k 7 10 0x2b4cf2928c89cc75ea294ed1dab50970e2bf92af68a8115a17ead1335faf64a254a4b25fa056d24fac97a92b1031d3d56b292322d5821170511952696b567a74285da12eed097928974e5dae58c89cbb60a21ca5a7d6a13e4bb950512e4fad582b9)
(br 147
(k 6 9 0x3944750d60bd45287d4e84ac35256087d49573051ea4081f5eb4915b250fd929329586afc4961a4a4a492b0d7ab244e899292814a44aa9260a75eab5)
(k 7 12 0x3f4ed0fd60a0460a744bd31193257ec34275da1da97a1c931da9f728fd60ae4455ce908950ed3da743dae45c864bb61b151257cc8696af073b04de1154a52ae7678fd1da811ea2b5db0d5f8fd43486b247eae44e8fd60a7c568fd0f30d648fd609732f1023244abd456bb61abf4b8f5434508f54056a094b3cb937bf5ce951423d4ed5a892c35932f4843b50212af512655532ed86afd5f33))))
(br 77
(br 153
(k 7 12 0x3147c9ca3fcaf86b042bc7693a60bfd2ebd21a768957fb1c2f46097a5693a63b95ee25cc776c64275ca5e9217fad4379217f897c352157886bd457bb58ec91da90894bdc45480d5516ff5e8c118c555528b1823d431a5532af86880b147baf4494fa46a1af512554bb58ebf)
(br 123
(k 6 11 0x12518f1924294a0c638bd8c828e615ec95211fa829db2b5fa4c4a57e82876d263343011ac15799ee53e42fe4abda287cab4bd3d6521da4cabc82a4a76afd8f23)
(k 7 11 0x14348c4745fc95fa0ff72ad52590d4c2958220d7a8b1623f4e54360a9090504caa57e4960afd105959253b61b151057cc86c61cc92a32a1a2c8ca4b5321b15125415f321a5abc909da3f52164925296af82857a544cc864617af90f512aeda1c5452cc93b68649bf57ec7)))
(br 99
(br 95
(k 7 11 0x1f4ed24a790fd454e28b24af71fa1153e8ea46a2c7976ae41c47e9dab9468928e26117244bb57a11af54058a1da5b0f53f5826f4aabc24b054a8f9029a146192bdd7a2551712a3ec944accdea06d3ec94468fab91193c9257b9c499a7210b512be4e8aa55dab103691a454fa717a8532644ad41929f48aa2dfaa1)
(br 130
(k 7 11 0xc5037bf64a951421257b9f44abb6be272a0a54928e23b490a73254ad7cde1bc952853e24e9c8f2ed0e249d2a496963b6be6f47ac48b9da294fd3b6be50495bb4769497ed7cde495172723f64aa09bc2d8deed4791749493bb53eb92961c44e4e26f62837995720df270df2b48d2aaf)
(k 6 7 0xf70deed2bc12b33869daff089c55fe22ab176899b945cbb4a17bc647e8957a87ba7d7a44cf72847aa1a495da95549213dd5ec9)))
(br 87
(k 7 12 0x3950d2f4c52e44c9db534ac0de92972e51dabd7bc6429292a427352d2a3f4e55c8e562b9c7aa1a4950d4a98a2547292a6f1ca8bbb48691a769fa8b5cc148ba1a9089f4360a2a476af5eec90bd90a1a3e50d24abd10d4aa64998651d49524ea5c957aeda983f5729521a5e9840c30d4aa66561fb390614a973150812e62b3322b4b8b8ad1156297a8122aa5897186670d1da7eae516bf)
(br 95
(k 7 10 0xf53e55b2521a991511e5725e9512c61aed0ed5c9f26f1333b57a494ed21a5c8fa76c9c3c983334fa5c7c92586a42284485fe86ab42b5da7eae6668b0957e892a5445ae5da25442ae60a2e4ad908fd2b5f21da23e4ab11da0c32594ab4465da5252b92ae57af7)
(k 6 9 0xed4a9621bce6304768e6b982c9c4957a395729083964eb98288cab4bd15ab958a5c37a4a4960a5e85ec94ed266e506f9587d909da92c15723b592f7))))))))
(br 126
(br 95
(br 134
(br 105
(k 5 6 0xca9512abd2bc12a44a157a9f08d6089f10abd12f45a3662ad)
(br 153
(k 7 11 0x1e4c115a60aec132cf2ce5a6089315a60a2aff166678bb60cb555458ad3d485116609952e5325a6092d166c14b89b2cd5e51cc925b113fcaf45cbc2cc534cf549676b378b328b2d8884b552bb116ab7f859a5c9299e8aa2d9267)
(br 165
(k 6 10 0x3051730c254f6b305ec9492a7d2606556c9432a65664b5869709949860a5566c715a63952092995264b5323dab566bb029c944c95a479ff1398847d5b2545c61a3c599ee5a2ce5e8b)
(k 7 12 0x454958a930444c932cd5b5516649cb64a2cc4dd2f59cb5324ad5505cab4a98b89392cb6c6bb15625b47133374982666e9559b1c054cb62e8d07f23c835498e995d93115a4ccb4c1132af498a4a6e2464aad1829515a4aa65664b58727))))
(br 99
(br 89
(k 6 10 0x7d0a9338611499792d116084599d563052652d273d92b2568fce48f9db311521ee963088719c7ba9c951149d3295)
(k 7 11 0x11f4dc5497b2510a448f6ab0428cb3149532bb2627aa4a07d92aa464a84a610ea902e98d42995d842a84f505342c949555d0c549322842648b42a2444a2a9555c4c60822e028908b448f6955e88d1f49511a4aabd722344ca2a9550a4c4487b4a845526952655e1f48b11629a7c455168d04ba391f4c5fe9913247a4d42d3))
(br 124
(k 7 11 0x2ecc68987f2268b49889d551569a842ae4abd1273dcd318669a8433aa4ca24c8b142d37f8af087a2d42c315e30d42d3478f72bc931eeff55a549682ee56931571f1ee1ff414257713aa9751161fe8b9ca13554a86f0328eb1347aec5daac0ef397b89bd4d2e0ee1174ba9994479d5762ac8f93a4e4aad)
(br 94
(k 7 11 0x57956598ab42c9434dfe4786523d5e0719299566215491da673dcaf06799aa654e4a22433986928b55a542bd1e22d5701084a5caf22d2624c479eda625caf2ac7f889185568b15332842a2dfe47b4e62184458614a92e6506145aad66ad24a2628accd1611e3da2dda3dc7f2a6972bc8a897568f61ed0a8b498a925d86042a2e624ccad927254bab5a6b9)
(br 139
(k 6 11 0x2ecd359ab457a5404c9274b92ab56634cad1a6b32bd2a2bc8b549948791557867aa5768f15e22a93458ad19ea95d9a6b9)
(k 7 11 0xa91a67ba9624e66ad2543dd16ab17210a6098c5ca4dee1da56a3da60933288b55ab5664944caec45a2a22cf742aac5cb0c56acd5215c549a6599861ec59ab5266515e61851d8676c54c169a3c3b47f9da671528aa2e1e1edee4cd1124d5eab1da998f71fc8b2bd2611e9369847a2cd361ae52b2b))))))
(br 130
(br 92
(k 7 10 0x25c9f3ecb42ccd3297174ac942cccf8b8a52cc52b4c4a99e2ec8b34d4b17928952bc5595e7b13e1bd3a22d2ab310a3f916af8852be8b92a96573903ea5cb3768c734e2e1da8953e3e156ed13e55a2424c6f4e8ab4aacc31cbb34e2e31cbb7688f21516a59584bacc952145d84ba1e7b18e85458c71ec8569a964b49)
(br 146
(k 7 10 0x31cfab330431c6398655aedf259a843e556256b363893a4c9384dd2d2763acd829512b26d82029d4d4233d068115e4bd56f95d8bb0a15da04ab59849d4b3c8673792b69acc0ceab8992619d66a10c14992b6994b4e52759a558ea5)
(k 7 11 0x23e08118556a515637ace56c730c59889aac2be939581dd331f06fb587797cae92b36385593a25f2b47d8eb361895a048fa26e523ef91f2204c745cc311a488f7098f855be4ed0fe57a1ea50ab529dc31d4a2128f2adf28d0b337926529dae595d2576a1)))
(br 123
(br 149
(k 7 10 0x2cc24d66b91825e8ad494548a952b1cc115eb949c3c608a1abd2f07f56cdd66c92124261ea092d568b392889a24a52cd8e21e47bb57214a59ab452bd592ab17221e930b937a3d4a15abd1254a95ac14f897a9452af4c92e5564bc9cade97a7d66d3)
(k 7 12 0x139504639cb1d17a63867ab447ae5cb2d0ea4a8c37c84a9729330c4c986a114a11a65214a55087699d2aab0ca4292a1f244eba8952b4d8f310ab156ad1a6b94b8b92ac76b4d6612652966a114a59aac3bb4d8e2b4b909b60c3ca10ad67aadca16661a8431d0a4a94a2957a56aac529422ce9e12abd3bb4df3251a615b29648c121e55b0dca116255566092f59d04549824bd66c31562cd42284a569c958ef5))
(br 137
(br 105
(br 86
(k 6 9 0x22cc9042a3d4abd11e185565c8ed22dfe4cd2586892a5abd72a5c8692d7283da5c8f5eaec4dca53f9093b5173950d8f84bcdc64c365eb3)
(k 7 10 0x21a72a5c4bb0c23d861fef91f2e55da845c83954222d12ff10272ae5761725312a448855ca2c4ae4a8f63a94508e55c8b912b0d26292be4ca11f4721b1f3b93117264c34e523e22e5e3b50947af48f8a49be5ec744822aed4248ad1ede8f0ce22ac342525b7cbe56ab13a0c75299c295729d9ecfe45c9c9dc96a263e1bc8b262254b9396921cb4986a265eb3))
(br 100
(k 5 8 0x67aacb321a979fe8b15a1fe116aba4ab57a2ccad4542cd5956c961a97125529862948955966c7)
(br 85
(k 7 10 0x274ad2e497af4978b97fa2c25447a24459414b612ad5e852cb4e55ca5c8a90a528852b61a1fea1112a52b5f20e222cf932a3c5051684a2476a4a7c92d52ab57a294cf14a2b59f2d72aec4252d504a0cae5e099509154ad05fec7)
(k 7 8 0x4497254cff56af45e8ea9294ac72662f5862cc54b0cea06f59926ad92c3430d52434c7598ed30ca55c8379272556b943da56618a914ab31da528ed7fb940fea5598b30ad96a95cb375d8c32ecb317659b941bc72a6576a514a5989922e849328f49cdd8ea1))))
(br 151
(br 105
(br 122
(k 6 8 0xc118261c34e50c35095e07d1852b41060a5496254c32552b1c63a1a24ac7436fe1414ab1cc2295cab3)
(k 7 12 0x1311662cd3a30d174ac342f4b3988e51ca8f928e515f175c829a5c9f192af0815e992b386d3ca48ed0a5256bac73e6621664f8fb4f4cc256931786a246097a4c8ab2bc9d868489324e9c56617b452630d448b33e8a530c5d508c30c21cc39d257a9f13eb30deaf1023794a24aa533aad2a2ac37a2c2849d61a3d732b1ca2bc4b4c6975e85599caf1ca975984f9848d11a8bae4a089746b052aad))
(br 89
(k 7 14 0x1014940e244a936b4c98630d3a4457b0d092b951143ab472a1a2a49d6198ef50c73a8ba768c75287290e52b1cbb9ba8440525435161ea9d2e44ce22bd4b8a0a549d1013d6825052d92a958eab055c95014595f1bc4ae4a1be93294dd5e3d52e25d4912e52d16bd2b61a06f7a9f48088b92a958ec9)
(br 97
(k 6 8 0x72a1a7aa5c26c955484ba2ac7508454c145cad730f12ec92028690d24a88992c74d850992c77a88ac3e56ab)
(k 7 11 0xf91170d1f30f101999254043fd2a80a361ebd0494954054b4387942c70c7434e612d60c3666c92023e456c3463d0d2e23515494495f263a9542bb0e24a901a0a1231cb92f4c9928c90ad45af495abc5c852993250c992c257b0f0bd24ae52eaec4a895989ea3d5012568225612294a10ba9592b1e860a4a95cb011f32543666ab))))
(br 74
(br 105
(br 165
(k 6 11 0x29eb92b4a7acc2f4b92b4a52ce7252456c34f5948f93041fab27a86f56ace4b5714f989171734f9284bb0455ae43d54a55b1c92865948a11967298ace3e7b116618c3434f5948653d45eab64a8f)
(k 7 10 0x37ca44f8df2518e1bd6643cff5599c1733b92915989eca09da504c34de521721945d5ed1c5ebb463a964a51ced24a8aa96568f24a8f820672a54555e45d1f5998618e4551f59cc4478792cd8e18ea5096b332c958223e2ce4b5723e19479928b38b9ec92a3d7359))
(br 115
(k 6 9 0x98c0c9492599a2c37abc8489719d09558972bd6623c59d2d16bd15e55966b91032bd26257412625c9e48f903989599299566c1)
(k 7 12 0xc70994ad8eb31253b57242476a12972bd7a1da4cd0c295265999d8e15ebd08f4ae4ec324a959251ee4e7fb1e82ab08b0a592d9d36405251495064aed2568b212496a645d2d5624c92925729f29587fcc4a0ab6069b6088ba4c72a56ab5c81eea6a1aac4cc0c22c999883cd0e4a1164ccc43d8795298325a5a4d8e13aa912532a5660ae4929ea959254ae86ab1423d52b55a3d870f)))
(br 67
(br 172
(k 7 11 0x29455aa47a8879f552c30c739cfa31c9bb4d4ab308573a4a4484690aab7a863a027d0c798a24558b369bd54abb043cd363a964a0e531d4b0f12563966d37ab041ca59a5d822629b92533e5b0d23e92be4182e792b9443df3430729948fc35ceb35dab47284bb965a0a55dc5c4b90d2cce55dc95ce30c53d4b0309352b1c92b961e18f3143452c95a6b9)
(br 122
(k 5 8 0x26c819ca9734c34dcabb152c310d4b95669acc548b3508a191e9340cb334d4ac7)
(br 86
(k 6 9 0x4ba2c22dce40c9322d2e1ca9722d56bd0ed434e51ca86a2d56b913645e86bb08fb952e1950d73956b3)
(br 68
(k 5 8 0xbd80c744561b330c73960286cb41957a529032ccc723cde2953231ddb31)
(k 7 11 0x23cb31c4599f498a4a61a8498852c3e4ab9047af5564054a1871f4c48ba94ab5c892b1c8b9f2c3508b928498a95666517a6183ea957610672952bb1828a9cac31ca8b94252b4d7206592a1a25d72e724a86972d359d3c1864cb1e623e460b9455af4878e550b1e4a2ec9b8812963e12f53928a587af4928a58f92587b1e023fcab39e1a9b)))))
(br 92
(k 6 10 0x61cc4728e587c940fea55987f4995624abd40c92b952e6518624a61b948e852a2cc398c0d2e4f8e70f637b4d674f0459db315e9ca2cc9f2ae1a89)
(k 7 10 0x27cc712563a4c31e4ad30e531dea80a4a9b1ca64861a74a526476a2430e864c4a5494a6a163aac558ab8683e553459daab11655c3512bd13a52867bd5321930311f495ca9731e864dd250bd2966e7f13a5e94a17c5725c6f4cc7ca617a72c34649a6f514b0114a5ec94f6b3)))))))))
(br 96
(br 122
(br 134
(k 6 10 0xb181c64d324e12a3eda4989e666bf26e93c14232275a7331a72d438c94a899cb413e8399c656282d5c48e5a0bf2c693199983e9274aafc3ca5ca494993b256612a59a5d8627c3e9334aacda72f)
(br 78
(k 7 10 0x2544da948192f2564eb308cc0e0a58893c15668311630d62126c70f996a328b5283e5493bed293dad669713e12d3eb1d4a29e7b55c96cbc414de4fdad66d305d4152a8b898a5aa521dde2931d05da4c6421d374312a26d3782ce60625e96a0a4d105254de4fdad66b5)
(br 99
(k 7 10 0x32462892c152a930bf25cfa34c49cfac927292c152ab312a2544dc8ea5b432a7255f9f5262544792a9761ac40f32d1034cd2e4943ccb5927d4d89b23c4960a64a54649f526127929b40c224e4f2536a548a88b23c879684b91f2f254f72a687929f5a6a5)
(br 127
(k 6 11 0xf743cef04dad69a32443ad55b03026f5d3ea94ad2c4574439b536b581c645a8953e4e51194d976ef3ec542ec56a5cbf34df217645a5c58ad5ca12f332eddf2d)
(br 71
(k 7 10 0x4cad4a51ee6989f8b8b12d6062c4b572c7424d5e12d4fb4c9b20640da640d37375a90f1929340c81a4e96b4d4a6d1034d92d3bc955887b8aec66069b34d4a7d119729de466061f2935f9035a99240da6ad)
(k 7 10 0x295f22edcb2d1362d53e11683132b312b5aa54ba25a8cb94b51ee49d2ac91664fb4d5a25c69a7c4c93e9b07d4dac4254de4c926af1626492669ab4bb9b9cc0c338a5c8aa556a4dc5a97f2520643d03a6c64da2cc46536a53e8a4a729f09b57869bdcbf4fd4e3a81))))))
(br 119
(br 93
(k 6 9 0xb9314bd0cf1ee26ad18a568ca4cd72a50795e95a494bd588e515a5c9133ea5c4092d32a0d4b1905ca962a172a5909630f166172a59091539562e7)
(br 89
(k 7 11 0x1f463837a5e6681b249d088a1cb14b9924b44ab261aad0af7390d495922b47d19499c3486c544392f999ee2b495648a2bde221f4439949540c952ebd056c94868ad92cb4568fa4f97b194b82f4ca56c95192e5cee50bd27e3210ead2e427eaf19969192e62a21c4baf4569cc8ca064ab5)
(k 7 13 0x1728c93f151930d14a0e699c656a2b4909332d45a929529f5ef197287f97ab5040c8b31eba7d5287d2356a2d4979627d5ec662a13331cfaa511e4cc43d4cfa1cc8f96ad458832a54879ee96a667d4b99221c7323d6abd0b18784b9926599865918b5324e6ad92829261979334b64a3e9031455265f3346c8c45a6719033ccd034ab261a9b)))
(br 124
(br 134
(k 7 10 0x1454a98a24e4abf13e1953a27c4f8deb32fd2ad313a30d2a92c149289b2ce5e314955151a2cc9f27425cca1bd664fa55a733095b0a8a4689529a8d5f89f28aa693e195669569c5411a9b1957a0e3054e8712fd5b2d)
(k 6 8 0x23443c4bcb5caad15e5689197e89a362a53431e829ca349d82b14136a582a5a2cc4d8c769a94fa14a7d246529944a8935892d11e954f87d1954ad35e872aa6651599bcb423d265dafd5b25))
(br 123
(br 146
(k 7 10 0x12669cac34d5a34e569f04f92e8112e4fae56a34cb556acc1bc69966bfae94a2bcbf62b1c2b46511e88c652e12a4bacc9b5a89712e4aacc4a91956a7cc714a88a3da6bd15a15a930ca3ca6e1e13e830b33e97a27cb356a5e3225c9f0ca25c9f5cacc27e5247a6d6ae5)
(k 7 11 0x44b0c7d1195e898b251911984b4d3e464c959ab41375717a599f6321a69f2cd5a13eb35cad463b145a937628d313b211724eacc9c84f9675d9bc0c2361223586c78cc1482a2626c4191a56a4c499bc106a54d9667d1292068f4dad45c92f598b54d8bd224b94fb0e32e5))
(br 127
(k 7 10 0x1a662a7c5c936c70a58c95a998651a65dab6120e269c656abd02e54a8b16a26cfabd8c82551a5ecc40faa5aec658e0b54da542d52abd0fa6289b5a8710b19b9f57b1981c544b9ce5a8b588a2ae50bb81915698456071915ac92fc4852d56b4d164c8255629320663a6c25536454c596a5c25536c9176bf06331d2e498428674aab5162b4954fb4e670d)
(k 7 9 0x5db94b525b17045abe564ad76c5242729661068b2cc52b95761729d69c645d91634d3e34d2a255672515a2e56a629198a84dcb9528599bc8b4ec660a4750514a9491e2531d574f21733982c64525624ba3282c35cb03))))))
(br 86
(br 146
(br 123
(br 85
(k 7 12 0x5a99e951555f9a65a8d34f823e26c52fc52ae5172124644d2367bbc919236295948cb567b946289348c8b5fbe4698ef2232f23d2e195f21168f3bd4a122bf12d4bd2eef91af425c4bbbc9f5e819cc28b5f89506739a459eb3)
(k 7 12 0x1ca778a647a5c730e6c52463bce647af4b50ca5c92112b91af414b36996522bd1ef95fa4c21caa9ce6e948a90ff37509295a8931263e4cb295facc2e64208f3da5d7a23cb529a52af53e27d370f64fca566d3))
(br 124
(k 7 11 0x84af486aec3983ad261a4793367833d0e47d630d5dcb44ccb367884a5ab15da8429477394c533d2e0e5a08b196a5e4e21c4cc9358cb47286f4386f58c8d76ab2a654d662a647a4d5e2ac4795651d4b32c241225d1b475091ac9961a48d572d5d886956b32121fc47aee5a57a4e4ebf)
(br 119
(k 7 10 0x731633312a58c8d2e21f2364a6c52850d2a7391909246e512a58c3c91b24a68e591b152eab072d2c21d2f91ccd2e25a9722c9564acc14344ce6ab4bb3c99859a5e5a2d429431a5e8649aae422d48691e2968f67a5c4244ccb59eab898a121ae703b8db5967aad62bb)
(br 122
(k 6 10 0x1cc69a4eab05999eb524e2ae1e458b369b252a2ed632b17649d67172462556625cb314255ac5760e6b31324b962bb166ac88591aad9ee5)
(br 105
(k 7 11 0x8f2549f07b4887b2950aab25e54c2156349938b17286947cb190a5c91893c3447c852ec924223c47aae260654baf4e558aec25d7a12b3148caa93132a5e1a49c49d7a9747afc16225d3f0d2ae66264afc344baae42b3)
(k 7 12 0x24299a1e9b2961951999acc39452a161e10f58a4267122e54b838c3d16ab030b942561e8b55ae44595e918ab2275343425557214b89792a4595f3359b242470f3f9165792e22d560ca2ad1657ccd66bf17a90a1a728a912358b954243487af491b95562428b2a41326586acd7ebb))))))
(br 151
(br 122
(k 7 11 0x21b2321ac510f4ab24232e53e61e1ca378f77fb1486a6267b24e62fc18d2e990f777ad64633cf91170d99aac558af1cd6a25caf49d7e116ab149458f749d2b2926693c3592b309527c96a2e1a3956a2666322c9f5f89d2ac22e932909564c3566d3)
(br 118
(k 7 12 0x4c44ac8c5250d1eeef9193148d92bd10d4669a988bd232e5121ba8775789772c3646bb17a485175782128cd24c6bd12131a32e54b9114851924331459212334d243314f88b2ecaf133459332c4aaaf4c6971925897e9f86b4c95a6242531a48c9778e514588945849ce6e4e88c9a6bb17e27da664cce1ab3)
(k 7 10 0x1495aacc90bfc4cd2e2d4ab16ab37b85a97576ef2aaf91230b567ace321ccf744c2e52e4fb4ca685092f0991aedfe2434348cf712e4845ac65eeb316a2434d55d5644cb34baedde25c87a26ab25689aedf2e5072c8c31cb5761928caaa96a2da62aad312e5dc8e660bd324b399a5c33e5abb778bb49c57976162bb99cb5f30d)))
(br 136
(br 123
(k 6 10 0x17e8b474ed1330e644d2f2d459db190b5426ab210b98cc0c24cb39b82ae46b976862c2459ad65aef12d4b96a2ccab9b86299eab898972acc533e32e5)
(k 7 12 0x99c4d7a90889cb4d340c44ccf969a73386869c845d8b54cda71372bfc4a8b948d2d176ab09553e1ac909733cb3aaad6421568496b2d89bbc899554cd0f55845aad720e591a324c56b135d8868b347d564c51f136982f61e7f25c1d57aaf2ac8b13386aeca296ab31134dd1e28b3786b4d7eed))
(br 161
(br 122
(k 6 9 0xef4ba1ec510f8b92d7ca06bb045c3c81ca592951564b8e521e969ca8f1caab5dac409991b95361295aacd9e11e94a4c3d92a1de8b25652b364bdc7ba2e2ec96c3df2bf)
(k 7 11 0x84af42eebd458b55984baf4b384bdc558c924d2e59976ef0849d4a54b976484f72fd16f90b52acc944c879094b8ab5dac5df1d1563de5a0ef5dac513849133dca0bbc8785d2950f2eddeab05d559eeb590867bde32e51fe4c4b35f864c84bf5785fa244ac8d1d4645f8a555c861e1932117a729364c51659c65ee2cc5f9cb192462c4b52fd670917e22cef394a555c8576ed))
(br 122
(k 6 8 0x12e43df272b1422cb3728969c4e5acaec2cc59b4d6a4a5929524655881a6c729deab628d3116ab1263fd170312355bbc94956b364bdc0634caec4b8995d95e932cc87a2df2bf)
(k 7 11 0x89bbcf73e43dd133bd5644c6796691bbd6a5552b44da6226972845d9ee89aadf221d030ef2be4667bde32e504657a8191944d168517a81b15ee19291c85130cf3250a2ad8af777c74778d32fc69ad42ad6691b245f9a611ed35a88f64cc6421765e92127cbd5fa14176719097eb517aa516a52acc908b97bb9632ed))))))
(br 136
(br 118
(br 92
(k 6 7 0x14ac717f2718e232ab77bdc52c3c1570f4a8a922d7e43ddf150792bc86c8e4e24ebd31c44d2eef96855af4c70ab4abbe1e7b)
(k 7 12 0x8f69956bb31cbf25448d0f63a942fc54b4d1e4546509723c7b559e52a1a69f12a48d0aab38af434c1ee46956385faac5592f699454557e8903395eab93a66955ecc42cc4790af76385592e599c56a14ac711e99c4c5a90abf0ab3988f4b90a29672f75ec6491842ccd275f8bf17e891128f698255562acaf5f898a3c4be8a8913ebf69c9c4653e26c8b34c975fccd7b0d))
(br 123
(k 7 10 0x476624b5038c838aac879a696ae42ba7125556ef92ad44dd330975acb6322542cd7f2112e16b234d83dc8d5659bbe4abd04bcb44b5365fc96424254f09784cb525778b92d606c509561847a5cab5e86f53c5ea6d6a136b50898984ca5d2392aad8a08d55b141ec855587b23d2ebd0b326e8625ccf47ad632e5)
(br 119
(k 7 10 0x31cc91670317663972a518e44ca55db948785da272d43e4a21e9584af44f95e25aa55d8bb21e8b22a87a5b251374b52e8ac2556c50ab85cc844ba2a95a194347aae1e2e48f2cc9b8188ccb438899629732109733c9996c4d76b5)
(k 7 13 0xb53145c98b0d12ae50b92fd0325ac58689cc8d331562463daad8a2ad8e43c8f6195d5aa54576720de63a64cf1865aa3e5b13047b0cbb0655a98aab31e5a1869724aab5e89725a99aae1b2f72c04132c7628899a6a542480ad57a25422d2b038a8bb25abd0cf26e5ab5096a655625a975ab15ca243030b981a2c5da6409762aacbf4ccce1aff))))
(br 76
(br 146
(br 118
(br 99
(k 7 10 0x7b14a4baa5a648c975d9f42c60a6487b295a639491a86771399190f52cad569520a9683792e7d0d3324fa7721a969ee72996c24be56b30a55584aacd929b0da12b5325b4306d2569a25a6dadb4cf634d2e26cbb2acd321e7b9ee4619234e427b86d27695aa65a7d272aaa5566bf)
(k 7 9 0xa10d348d2aab090a5a7d4b9334855e255a6b30e2328fa105409f54a34c90c156621e2266d96bbc40a5ab3137598195635191b9542bb24e5d8a991a2e12e8f06d4aaae422ec4bccd2786832a5c196664aabc329211961abb34c55bdd66bf))
(br 134
(k 4 5 0x1331f3270ef3e556c50c555859cb5dee5)
(br 122
(k 7 12 0xef16ab302eeb2cf2cd6ae50bb2fd422fcbb2ce0a2b30f41433e1e69d4c5d98669cdd6a0bf2ce4e879caa1159959de565cab5a69b43be1e7b9a620a64a3c6197669cdeba7d17e33d1e1664159291ad491b95563bce59bc747c8a554959728b52cc5d9b45d9f4e616a69a7cef0ef5a9b4a93e45d8bb67b94a5478bb10536841b94b32ead42ccba2cc59b3cbb36a95572d)
(k 7 13 0x31c2bcab2fc795358f2317ef905fb1dee5764eb3040accf95d87d1372d1a62bd66f763a94698d317f2759a02157211662cda667cadee136b312e52966bb17616691bdd56cf77ad42960a48429556c77b84b94abb23aab778bf1f5f2c50e22858e0ba9762a46194c7598bb678b52ac55b14cf15628566c77b831d667d25f2d0ba2ecdb4d808126d3509b431d667d05d9b5423ecb5f2e5))))
(br 134
(k 7 11 0xa4b242cc9b2ac972bc72aee93230bf325ea48df26187d224bf415763d4e559c9c3bd2e48ced5f8ab15659bbced6485dace0b2126639489a46c51ea7298b33558f561832a5d052b22fcc925e92f512ee559832912e5315772d)
(br 122
(k 6 9 0xb33e44e9de7292b829234ccb31a6bf7cce4959de274ff3e517878d329a4eace4f3108b6787baadde246c534c91a6e2c51e55b0dca1a6bf7c9490d352aac52452aad9e69a75672d)
(k 7 12 0x3bd010c77fa0207344d2f092eddec51fe8487fc25421de849f2ab2127caed8a51491d342258e6283b912c759891994895d92361cb602e50d32cdee30c4b513638849ca96d25135dbe5422ac275565dbe58a21e93afc59b1c96aec50566618895db96030516631e422cc1ca599debba4cb5423244ab4e62ed))))
(br 105
(k 7 11 0xe51565fbb47b855964bf1566576af45c8e55a8ed5e85caac5f9ee76af52f4d16a7a9da10aed5ecc415936ad52a1f5520daa12a58e7283e8e25592abd05fa7cbd3e8c94aaa44a9caa176c542e4c72f5ee16432b1dda152b50c23243ecb46554b1deaa51ca395523d54a12a3c95e0c6328ba7d54d1c21479618793e952930fa32a957af9)
(br 97
(k 6 10 0x5c96a4aa5c8b84ba2ab1638cf21e67813e965d4bac5caf505faf49548464c3487956e58a896af4255632115193c345c962e54bbb45597a2fd051ca1957b2d589094b542f9)
(br 73
(k 7 12 0xc72bc3b5725e9cc50aec628957a8a10bf7ba4e957697b310a17298e6288ca0cab5e86d1f5ea2fc5e9721fd7f0f1720f2bd5895239542bb31c2e57e588a0d8c792acbf4aabddb1518a15e953157e3dc6395ebf5ebe42f61e2a4bd7b95e3258ea5)
(br 93
(k 7 10 0x10ecf1135096262881174b10ba17562cf5a8559e4b1157135ebbc728ef3956a16a875483ec54c72a42d4ba1765ae558bd4285ca1b58a5ebe4156bd3d8a19885f88caf562831065f942395574314255d2755c4e2aed)
(k 7 12 0x2c4a5314779cab50ee72af42fd8ea586297aa5878ed19ec939d4c3ddf22d4b1728bf768629caa110e76aa4a563843d7eed14a5a92ef75ed0c17a97878ed57852c3d16394ef2f47a9de76aaeaf1726297a2e6b23bcbd648ef1debd528a51ca90c55db0fa18bd1725e9da2e54a8b242729de3d4ed3bec63b476cc45ea94f9a9abc778e519eef369daf74192716a6288cb154a2fdda14b51e32a55ebde26ab)))))))))))
(br 129
(br 126
(br 130
(br 92
(br 149
(k 7 9 0x23a931663d9469f23a51cfe87852a8dfe5b82da9451ca68d4fa2c699498788d4768e11e8b14a9bced3e3949d1e48eb4d6e1433514b3914246d25fe09da4c7442c45cea71825991543d262149d5b89d2866a28c8d25622c3)
(k 7 12 0x50b0c67a2e4d53d61c9c166932de9233e731d00fab39e9ecbb8b8b59ac43aec1966a5ae7a7b53816c975391709767dad3a528974a9ec9f08d338ff29278dacf65bcf5161593d96f3d0f62d67b4a89742cd5871f))
(k 7 10 0x2d67b8fa743fda62d71f0f647da7174eadc2a69bc5d020f71f7faec14f1f26a40c5d3ac124e8b80df3d3dc7d9e24f3d4ac3dc7d860f72715f3793e73893445872b19e1ec8b8b87b275871f60a5428d17639172756e2dcff27b171fe21ee73fd1672cac4f4f63949edad6e1f33d8bc7d765842753f93cf44fe921e22dd1f3f89a1e2c28f31e2b2b1356382996e3dcd429ed61b56f3d4ec7d86a1))
(br 137
(br 105
(k 7 11 0x5293b3c5320799da1e8fa2d4e4dcf1a0adc5685b977314c8b72ee82ff27a1cab92b63a2cc7faec7fa7eb713a509612e5665d9ee6b1708b1f42de628b8653963a16e3d9966ab94e89d2349a89d256626523f3d4ad4e1f24ae3b550878e98e47c544298e1ed3a47cd542c3)
(br 100
(k 6 9 0x5293b3516e31c83a75867fd548e8c716e61a766b0103da9c4494e61a766b0d0de8790d67941598ff519170f6a9cd51d10f47e728ebc50d15529672a0bfd16ad)
(br 120
(k 6 11 0x295339da3a9304e90b1d45adc5384694b3145bfd171fe22eb917298a952645d66c728223a4cd413e6aa2a48b98ab4ea52422e765048b7fcc54abb0a98e8a13a84c52b8ea848391d4bae50ac3)
(br 135
(k 7 11 0x3044551a8eae41ed72ff1412355a29d72cf13223a894ad4e7fb1c3c942b709aa6246af4b97f8b91724c94a795ba2c3fd4e569424c54a2dc99a56ff458679fe5b91b330ff56d0582bb04ec0446a6b0d5389da6a7b2a52a0ba2aa9d3c8298ca83a4d1b3115532c740f61eec36b32cd5722633b13a63d05152a683c741ec8b21ec24a9611f32b4ecd542c3)
(k 5 7 0x9d8f98bb1cb705296e6f3fe8245c989418abfd1abb)))))
(br 81
(br 115
(k 6 10 0x2e42b5e25cc742558611e7fa5583150c92e6524a62a4c464ab43e90ab98ec1c4fd3723e2a33cc319ebb26ab98b8b91029aa763b011162e4c90b92549d234c99fb0e520cf4eb0e4f0d)
(k 7 10 0x24cff2dc454b35dc5c26ab94f9861869aa764e17261cae2230cb910a56935a7cc46199e93bd63a33d291866397633e9633e3a22c61a766af58bbc48aa0e41d5a09d9ac5c45e6f150854d53b1d808c73fd2909fb0d1a56c743ca7e2ea834de762cc794fc8ea6ac1a591d4d46794a3fccfa5ca517177a92b1872925694a7422ca794ab61ac9))
(br 74
(br 97
(k 7 12 0x95a3c3c8ca4d9ea959eca901ee6a651e53ab903ddae628f9ea8384d5727b23e56a10b39382cca13dca4b92768f9889d91f290f659c9e1a1261cd4e2e4ff5721e86a227b088a6b0f5391550a3e564c4548811666f9d9372921a87cae0ee703f26495aaec12568f53826a7b8fa2e651e44a51747cf626b1547a8572d3)
(br 105
(k 6 10 0x10f45873c3d4f2907fa2e6222d7a0d6e7598ff5c873b054f1509b27c5c9edff1f09f2ccf62ce022ce0f17)
(k 7 14 0x2e4b31fe1e5173fd4e2820c28d56bfc45c43916498f6ffa0a9d825c89593253bfc538a72a4a1a08539edfe3d62e936387f94e8b1531ec8d45ae59f0f27622ef94591f45cf624c8bacd8e1f419c7b67a2c0f7079ca6b175cbc4274f620f29458a71018bacc29cff11e7fc5662808a786a2d7a1f459c5d720e6a741c555413087353cac0f649ca43d9272b53a2c4f62a4dcb988acd82e7)))
(br 67
(br 165
(br 139
(k 5 7 0xf115ac915a9e8d322d730714e34d7234d8e6196701116638a1618b730cb30a75ba2d92f5)
(k 7 13 0x2dd16ad0c12cc7b53859b24b799853972738f564cfc539370f61c3434c9bb9c45986a19a85ea9c5b9728b7f89b21a7f96e5ca2c7fa1a5cb0666194469370d16e61bd653150e705d24d86655c8b74d8f14485cb9cf156931116b983834d733f1925ccce02166cf1662630f54b0c699e24c61eb77ac740f6c9305fe5b8cf5985cadc598ff5cbc42b6728ea52c94587a9731d4a47a8f594b25871f))
(k 7 11 0x8d7f9870f39c3d5fe4d5733310f41d72172d339c6194e4dc3d3786864b0deb2908b2ec22d93358085dbc4c97ac5c5c9365d8f95b84d6a69b26ab96189b0ca8b26ac309b22cc39ac043d8c34d8ff43d16f56483d54ab30a97aaec2ec5290a8b9aae5e31f0c33c444586e79fa6e34c5d9824dd4ae78a82e5165db4c61976e78b82e5161f2ad5dbc63f3d))
(br 60
(br 158
(k 6 8 0x304728e747d174eacc23ed311f69b953ab714e4e85b8f647d86d322ee772ae423eb723e8bae5a62dcc12e5cea5)
(k 7 11 0x2cdea809425cc5412b42d457231c78acdea13ab32e6031d1330b9305caa78688b99eb37aca41fea56084550f1cb1d49a9c24d0a3fc9f468ff52a2d723fc1129f45b4c224b94f89f25d6622d4ee75e89914a39cd35ea24a107b5388ea14a545ae56e29d012841cb0f2985d2dc2f61e9332ae58731))
(k 6 9 0x7aa349a9353fdea8fa744f9864451ab90bb7fab423e9d5c8b97f8b92b62ed30b3619373fd7609986aed5a6093539452c444ec5d72e7)))))))
(br 131
(br 122
(br 145
(k 7 11 0x3042d45ab14fea318a43486c3c869bd8240450c7d0f0a18fa1e8720251529699826f5aa6c404f64a50d648254df0d60acc699172d4d33fa3e504a0c84b187adc90a72948338b14b9ecc19e93d12a38ca5ee1ee9e1ec274f687162970e22729d8092a9b8f84dd250121a9587b0c5b9862750d07d4056a4ad86811820f24ae528d5a98695518619629d3244ead47893a2c6768315a9540566cf)
(br 105
(k 6 8 0x3044a56a0faa52b49da08a5c752943adc4745a96f299f8379529b8f847ad4b71525ac845aa5656c3)
(br 100
(k 5 7 0x1152630d45c5467643d4b9c8a5cc61a28d8f1d1862d4712b52a0f2b530ca8a7f17518b530def29)
(br 120
(k 6 9 0xb1618cf2664f0d0b7266b1678a307116e38c7d16cf5a89d61ca4518c74a851a3422eda5d1c4ad9494b1ec4e8a2a7c7b56a2e4317)
(k 7 10 0xa993a9f0c12651612a9d3792952b3c56c9b4ae8e17d4911f0107b94a54dec313e107214d83ea75461072145adc4844587120ea71d5b88f14a8322e9089d5b8276431740a8c4753ab367d2c6088e91d3091d3eac58e6785ac745aa83212c56e4851d086c551d58ced870f)))))
(br 114
(br 92
(k 7 12 0x73a7c0e75193f338c93d27b19436462969dc6515a089f0799da4c4993e439ee4ed2309351e96e751d063a7d0a10fee751851a84e73d9a71711748d4645d233d8919ec4f6769f8c825ca3919ec518f69f8ead42dc3ca7e3227cd310e8994647e7b198b887147a58a5d1e329f0794f9a687a4c69ade3a8b)
(br 134
(k 5 8 0x256e7051c8d2b73ac451b1451a1e06f58a6c2c4deb328e46c104c9e4b1879ce2c5a6b7)
(br 78
(k 7 9 0x14516f0f34c48d8a48ca9cc491cf57a28c91cf56f010a39ea827382b59e62d164709051ad4bd2de2e1465996f4b17a5ba6e462ccbd0b72d59ea316b1316e2e95b3d9dc64226a12329eb9d660a3509393eb3d6a0f738c657a0e319141ad8a32c692a15b84d946b50b551add8b1d)
(k 7 10 0x39c91a6c27b1d5095ab724639d6e28ce72dc9f5ab14739012b4955ab3c17a48d6b019c91f48e7a16ac58e83ea8c51adc458a11f546b5136bd0a35a8835b89b60cf63218ab71a651ad446536bda2a046985ba2c88ad51798858adccf222e7959193145ea1e2628b26d6a69d4e3a8f))))
(br 134
(k 7 10 0x49c4a88b62ccc3153e679872b28a18e994a98b23061c9eca30eaa2e55a27c26566b132445ae42648b59b3d2a22cc362cec9e851c7676254b7314bd45895a7495256b115a26cb34ab24c54c8bd255238481ee7b2312958cec515632b1722768f58af45cb140b138cfe524a676274a943ccf9185993cd31528b95a5586e7)
(br 138
(k 6 11 0x8bad4bd16b2b16e4f42765d117119ea548e91d4ee7b015a84d89548586b52dd8a1864db14955ed141828d4ed2a255135097a2dc9f26d8b29)
(br 142
(br 98
(k 6 7 0x9b28c5b9870f136404c913b80ad53e09f40ad4b961bdc16b211324eadd1626422e26a117a4f5169d61936e7)
(br 90
(k 7 12 0x14944d1e1b438871a2adf494eab43d843cf51628ce21a61ed9f2989a85010976189f5993b13e3f9ed46b90a95089f09d59b3d5a13e4589f4091f53023e9fa5c8b61dae33293e8c327d45246518ba389329d08b67a3e020ad1c51145a7c2768545b0d72f7)
(k 6 9 0x13109b27def1911e1ce8b30c7ba153a2158f0118630da6215ceb921e698e734c7bb253a4850905bc4dce75948bd34c5b97ae7a28d31a61448551b9d72ad)))
(k 6 9 0x12314628d2af9146498b525422e22b94f81be268b5b89da3c9d9ecb70b737c4cb961bc44a96e484b74582751eb91214451eb51214eadd8644536e7))))))
(br 136
(br 134
(br 97
(k 6 8 0x13e23485538a7a2d46c507b28c519548b4a84cadc9fa9d8ae72462544da8d194b84aa9c4a946a97393f6993f29aa8cde0ae5)
(br 153
(k 5 7 0x4644594519e22d829531546c90de4fd6e4f8c72e49f172cf4a8b727d8af1)
(br 83
(k 7 11 0x45a76952771911a4a895314a3358ad21495314f6214954dc8c2565626e6e146c58c92b23490b160aff16e679a64ae0ae5067a46c94a89f48cb75687787b9fc8d8af11ca25645b252a254155773d44d5a2549125c9b20abb27e4b93f3da2d8ae7)
(k 7 9 0xad0855e8ef60a6c4288cb9582a30f10eae74a9cab310a72aec11b0572867accb94a87fb4c3fd2ac927e4abc44aa5689b9d5a3fce71e282cec33de22ccb982859a55cf2ba7a2c728a32ed1a12ab31febb2de0a44d2113b4de42ff64859a5490976ad788e511622d1356b24b731462aedce99))))
(br 114
(br 140
(k 6 10 0x3eaec11e9b3eb043ead4c519e39d1ead0b577a7e9b8aaab428cada3d765218a5ea9cb5060a362e67aec176975ab0d1f131766096b0518630ccf459232529bb0d36f7)
(k 7 11 0x7396a51cacf71a611ecf116c173c4c51861ad45aa8e5615ae789b14468c315a5398a61a561e2ec51b04235829511a4ab14314b322e26ad738c32f4ad6989b1361dc5199e61cac3da6e9a951467b88d89ab56b31093b9c5554f4dc8d021870f26293b9d1e26c47aec08f46b15874d18644d764daf66f01))
(br 130
(k 7 10 0x10a39c6185b3d93ef1ae91b2b09b84fad4a77889929c9f982b57fd3656c505aa7cc326e2d5e22d572e70e75d98a4fc5291a8b5c828d9e9513f3dae56aff95cf46194e1b67a0da3ea7c29e6a9e9ec2cd4e45bdc0b2a7a68b9ae93722e7ae752833d1e62d353d1f4134c5a68b99e89bd353d3ebfd6a314b9172c118a22d7210236aed6a4dd82ff0b530d3645bdd1b19)
(br 98
(br 158
(k 7 10 0x1327b23546ef0979f89b22cc37bc644dd3e1ed8648dde2ec9b147377fad499a7e91891a9d260f6ad28d6e15a5b9463dd353f4f85196e3dd6d230a73d96f3f61bc41ed2e2527b4ad820f6a72dd8629c954d89930425cf6205326b5d8672568f48447a62adc4c5aa5516e7)
(k 6 10 0x1210b54f8b561bdc116e78989ba329f7bab4186f78c992bd0c34b91a6496a19246a9c45ad5ce1ce5abbe422d4c91de8d51c543047399222d6aef90853b9e26266204b961c644c5014dc8def1d))
(br 138
(k 6 10 0xbd0ef5a8c3256c173a547397a26c51b245a97a61c3c2564da353d5ab9d2b3116a698a743c7f99e91ad5deb90a7919235a8bb26647a6e2dc8f9ead5cf01)
(br 142
(k 7 10 0x21646438f2a742513097324d380823d3e8b28a9b8cbdc7790f34ce7478f70f78ca5cd31452154ee75c83de7e2ecab5527a8cd1416e8b5ca15e2ad0f719426dde7d8c8739de8f5689748c8f0cb458093f3dd3d2261c4679f51633def19788e70f61467b2edce871133dd2e53c73cfd46c307b4b86d22ca947b3c4d67a7ba7d72b5)
(k 5 8 0x119324d316eb5232649ee7b2322556a9085a847a247145c65ee9f08b1ee32c3)))))))
(br 96
(br 161
(br 122
(br 90
(k 6 11 0x67845ade3a22c7b8b84591eb72329f33e769d09f19ea323cf62430f27ccf27b1f23d160b790c3d1f4dd4c2dc90a2a9f9d89f23290a3eb74dcdc988ac9f62a4de32ff)
(k 7 10 0xff1626984996ed3909212c4ff8c85bc3c5bb4cc98e9f48293a13a9ec163e13b050bb2dc9fa9b4e42414d33263a99033d47192765b99f054e9053248fb4c8e8cf90c3ea647c528fb15465fe8b242a588b2ee1e4f51d11e9b87b22d3a83828a322d9317))
(br 130
(k 7 12 0x73a749389f39ccf95a3e9510f14e8ba3d264f96e7b9ce12b51937357fb149a91a8e829dce8f33e7a4753d8f8e709f1ed6a9d234a0c7656b913e67867aed0918a1ed3aa7738539c48f4dc27e3ab9728c50f6574e23b853a24c54084ba9cb945a7426d028d126459374d9b5ff19)
(br 142
(k 6 9 0xad34c5ca1e29c4993eb90cf53c4c27d0247972a38cb942d55a4ee321f45aab453976c59485190f352144fb141e54e4f946e509f51ad572e7)
(k 7 14 0x58a2627aa7738b529def1916a44dce28c20d3ef7226e78c82ee32e79eb1489a1e09f33ce756a8c1ec8d499ce15a7b2ed9f131354f99ef71131172b83cadd173d99e4f9cea7948932dce706d3ca7d733d8cb942e45b99e4f91b197284996ec57c822e66951164d912bd08b46ae42349b5ab143e8a326f5d4681c536b15ec65ff15))))
(br 156
(br 122
(br 127
(k 6 9 0xb50c95394628d6a9509090e4aa6d6a6d0a74b8b769890a3f595aa740f6b590919242d349ab4698955a923504a0b4c15c7baead6421645053653946451364796e57153909467b9ee327d)
(k 7 12 0x15b191358f9059193518653c16329d19e2d4d390829e5147b4cc919e2051eb58e8205467d32453949102a7478f74fb4c23a7d4093a838c91d0b58ea3c5388ea2d6a4851d465a69d87d4c14ed30b3296766f43d261bc275a6a74f8d34148fa1e9508f69a7586c72b2136479774749882d75415b8d32330561851bbc4153651be49e8efaeade4737))
(br 130
(k 6 10 0x15f19f1348d170ff4ea3a9e8afa74afcf656b91ce2dc274de9339e56c514a29cc322c61bdc538b945bfd3a51c45bfd1a2349d13a46ae4c5498bb14e328a521572e50b946bfe2f19)
(br 142
(k 6 9 0x5a9eeb90619cf3d5a8e7628e756c4c234b55ccc462885315ee27c2d48325ce28f16a24d0a20ce711f43a5c9f91ea33eae5cb19)
(k 7 13 0xb1485133dc899ee23d628b9942c51e639fe20cb5a99c413547c4dce2269eb9e32c5024d9e7fc4dce45c574f738a264f54e7791747d4c918bb8bcdc1ef5d3e8459768727c93569179eae632e505f6665ebfc91cf52a234bd05e9cb239b98e24240ad446962bd7f9f6320d3528872947b30d6a7d16a4aa35723e424cb77cc3d192d43e8a59eb9c39d4a4d89345d3e48d1751a358b15))))
(br 171
(br 93
(br 130
(k 5 9 0x234ca479ff1906d7fbd4205322054ec51323954f0d14eb9)
(k 7 12 0x4551d0ad1f5fef515a3e8ff90865588b146c348e8b93162a162ff8682dd1e7fa1b2115a3eac5eb0f17a2b59e10e1f5630d16e6187d58a3dea1947d20c529e448d3b3e90630d1aa308d61c4dca15a5e87b504fa9722a8d7fc642b4b1868868a5265ff2111e7fa1dead30b98e93114ec58a89ba1c3fd7a22ca762c841962ab107d26ab972a8e32e7))
(br 77
(br 127
(k 7 9 0x4145e88d62c5429b318fa2a43d0534c2775d9895328e6eb590bd46296a2c48d162bd8a837a93410fa36ad5ea2748d06d46cde0b192764ec325059dd751624d2147d321624ac8c5891b37848b1234518674ab26670d)
(k 7 11 0x48d191236283692327a756b1d09f62a3e30e3305087a3e3a8288d21c1be6ec32dc5296e1f51d539468105ad1ce29ba3e3228e5bc6429e330509528cfb2386b948ca1a45428dcb191930d5bbbc4148b1a68c8d326eb5478a763ced3e163191414e90705324276428289d8ead56e1ee4ee666f16f1f11f4ea1b0f9187d1b443e428c8798ea048f07d1b63ec704f8f836c7e1e4797f23f3d37a7586f5))
(br 69
(br 130
(k 6 9 0x14ef514f86c8405f5ca4c0be9d73a9e771905ca7453c366a29c9f30c5cade7b1f0aac75ea8ca7a4653db0867a9c539cab7869732b)
(br 134
(k 6 8 0x52c4f89f90cec2153e831468d0cf5383ca9d6f0f13532a2a3fd2a28c957ab245ba762dc9347dfed3)
(k 7 13 0x39c8485ab1642242bd8ccd48788f0da4f676b915d3c87b27cc34ee7a4ed4639cc389ca632e5073cac5ecc477946234bd89c66521f48d5c85ecc42ba7d5297b197fc548c91947811ea728dca7d09f39d6ac51cead9483162644e32e74e821cfa9743c4fad5731d02de971d34c4851d67c3c27e4220d47194e90f48410ea78791e4f94b20d9f190d34ec7ea60a399c551908cced6a8791f69c85fef5)))
(br 61
(br 149
(k 6 9 0x24cc31723de52b51ea868f58eb245b99e1bd2631cb961c14539292e5870f0992e4955994618e6f4990d28cb953c8c8a84ecf60a2d44ab0e52e7)
(br 157
(k 6 8 0x8aa422b53d8ec4c2e463a24ad8ecc48a8b553c69cf64214ec78ebd412a934c8c94154f0d0a36794130d26192379066707a8fb1d61a5c67a8d4f19)
(k 7 11 0x4f632476624353d26a3bc4ba9d631994cfc4151d8ca6a4366230c8ca0a73a4c8c90d2e60acf9ec9c8690f539197bc8c4a4b94364620a7331c4a9ea5ca5d871f21e829a620b1f3d58621b0543d9e1ead37f93144dce4d4f54347fcc6475b23e39472c763212aff7a8b71ceef0b534d6f1f9e8498f5adbfc24d2f0f9a8e73fc3fe2687dbc8a91f7ad64898bd87a4e634b)))
(br 37
(k 7 12 0xf54650d4fa0c12a3eca4b9738b74187920d3eb30951d4814b9314f5194351a246952253222a8e8e58cb9cfa23d6a1ea86a329f09d7aa1acf41a8c649193e93121e829930d4ca4c2d4cf0c77aa7d862469912a5aa7d664143991eb5325235190f20a91a1e8d324d30c39483cc75055cb9d272b)
(k 6 9 0xe706353adc678d31ca4ab9c4e86f4ac154ec3091b3d1a33d6aa318a2c52a0c52554f053c8a34685cc15a6173051cdce93))))))
(br 134
(br 127
(k 6 11 0x64a9c4796e1e48d4647a92ac9458a9a9c3da5c8d4990969d2c43c9dc652e0f69564856a55a7211193949d25425ea6c553c142b4951f52e1f5194151a27445ab44a521b7a5592a3)
(k 7 13 0x132539ec4292ab130c48ccf3c87958c3c48d5310687539861f5462147d58c6453830e7aa73e95a4ab4c14ea356867276919ec30e46a34ab244c89930c4593ea989f93889a8a9d0a4ac149aa761623cade1e13b3da559226c4aa644d8a33d89d9ec4e90a4aa6ccea712a5191a454f5589f646ef1320ce4492a51a358622ca72dc5b8a749986b18784991624d8653a240dec3938c391a560ae5))
(br 122
(k 7 11 0x28c9587d2d536b711f829515263a48d354ee322d4a727cc32dc8ca8e6e812628a8830a72dd0a56b4c5bad63a2145aab42c4819d9f45a9b6328f11e23aa74f893126a52cc8aa32126858ea9c8ea32879f6760812263aa70c98ea327d03dc163e8aa5586c726282a46296a8cc63e23e9ba9ca31a65a9467d8a83695a8b1025191656a9c3689b28edeb52a6a08f626dee102b5519f632ff)
(br 140
(k 7 10 0x2b438ac4568e738c853d3dc1865f7b828d02186814e91e7d5ac745a84f962712353d5e923053a3d7ae716a46a4239c90ad546ff3ec5408b3d8de40a9c30e6e5399d3a28c6194e29dfe485ce9d13a4796f7fad4e30526e419163fd6a0932d479a9946ff20a9eb9d4ec5)
(k 7 12 0x1cf1511f39d3b0520ae5028c8f9b98f1513731e2a30cb7aa6639ec678fc167a954c47288f08739d3a4c51eb58eab48a8c78e8933fc475213cade1e13d53c551d25627aa73cc85ce0b739e531d1ce4d8ff51c556a12a9ba649b9feb513e7c93d739fea713e2edfe5bc7e0ac5)))))))
(br 91
(br 166
(br 130
(br 122
(k 7 10 0x3d93e911417fa844786786ac46186f20d621f49929c9ba3ec350a147c899204915384dcce2a8da8961844c748ec3d1f45b144651f4587d1754e47e82a50a48e2779f9a64751f4583db4c8fa3a8b4085d8ff4dd373f23e8b34cdab5)
(k 7 12 0x3c9a71f0a0c7dfea527a274ff3d936282ff5d8b508fb0df29d09a3693ae509d3954e5aa82ff95a84454e23e54e3e66e485fe8fb144dd8a5bc714dc4ee7aa74e87b26c4f8da4acee7d0d338a2c45a9c4594ea53141b58a286b79ece215c38906539ec958a79d8f69f3ead5ff190da4ac9908b4489f22c959ec9b38a9c3693f49c1bcdae7449270dae7394e2c34e92b29c1b52249c4eb9d12c30e744a658b0d))
(br 88
(k 6 8 0x78a142eddeb507d2d633150da479094e90f4255ae51ce788e73c55a1a67972c348c87d07ca3d8685508857881dc7b7883d8e31d47cfc8eb956af5)
(br 81
(k 7 11 0x3248b0812828cbfd427d3941e50a7399272a74789cea502763b23465420899fc34ff6484fb0c8b78b141df1d45542475156287f9de67a844eb14455fe7d8c83ea2aff0678f6593e8539f5028aa3b3f395eab5)
(br 144
(k 7 11 0xd35297a890fa1f56a0fa38bfd7b1904eb24f12d63aad10a5e95b0d09d465ce12b4cdce8b13ac364813681224714eb0ca1a763be668b7883d8da8b0f6619369d5a8c30ef45a949ea56990bb22e7aa723e1f5fe47cff53a6cf2c5)
(br 67
(k 7 10 0x47d231370b58f9ddea72b0cf907b509e24fda60f6a10ef8eab48ea462ec8b8fbd56b3d23a56a7a16a72c76620da5297b1516b1d8c869a244559269af4ad3961a4744a5931f14229cc36496b3f394d311d15b29649295aa2deb4b)
(k 7 10 0x4748ecc422c9b9889b2532b8a872a6d2b17a72cc63ac501b4fab5116106ff25af62a29d8b191332a6a75e9ca07b3954e9b1328b62c3426ee714eff4494217a509413ebfd4a1093693aa1728475caa15a8c30da7ca6c4c83da75865f13222aff5aa0c5abbc5aa4621b15739e239c5d8ca9d8b3d))))))
(br 156
(br 130
(k 7 11 0x4ed845dcf41dc8b4eae44fe7ac5172628aeae4c54e85cd7c4dcb99f8b17fc8e7b2b13d5284facd3f4e87d2942d465a2a6ea113f3899e9d14b2148b2567f3e8b348c16e8f3f4eae5ca1173d2d41ec9b9199e9d7fc6448de22d5fe2ecc39b93723290a46ff3e8c39e81047d0f6a7408cf38c849f99f191f261c8d3a0cf5ad0e3af5)
(br 122
(k 7 11 0x5295a22cc34ebc4474ff454a513253b3d160e2cf26cc34ead43e94a23c99568539a4651fe7d23a714e84cab44ca94538e29d2eb4c3e88b4855a22c879cac315b3db4d3a48461c7c2754e5a8b527587239e8b534c5a93d69ca45a95a33d3af18ea1c5a8a12527fad4fa1ec5aca4f18e8a108ecfcf65287d67ad53aa3)
(br 114
(k 7 11 0x26e468ead48aa3a45e02d30f6294ad5d91d4d823cfab51a69da5c642d6028a877a84b58e833cfa528cf5aa044749db9c833eae4779171023da9e7e1f59e4fca533d6a4edce9d8ca8c8a852e629ea863ab1)
(k 7 11 0x59a7f134048fa3209d73be6263e546246f1045c4dce2849d78be67ac50878c8b91428c93a69d143c50e34d6239cd31161bcf6f189a155a24667cf406d5dcfccf78c642b45dc85e3315a8739ec50be58b1d0ff8c8a134ce79e84dcf43fcfa8b23a142811f67ad35a91d0a173cf4a3628711369e8e73fe327d192c52e57b15))))
(br 86
(k 6 9 0x9aa5267bd45a8b53c6971d1ea3bc5b8e877c759223cbb33d6a116a096af569c841ede2738e7424f99a8c92d42ecca2ed6af139c22c7b78b4e3b131761771d789ce395a6b1)
(br 94
(k 6 9 0x1192563fd128cc544ea628c91939d731d23a5ca028ca1c848d38aa3a456c222d1d456331318a698f94c5cf211015a84fd4e7b2ec9b7390109f8ad843e91e2e54a4e975a73d)
(br 142
(br 76
(k 5 7 0x7ac3cc91ead316a62d14519663e4b3698d345a745a820d16cf34deaf1)
(br 66
(k 6 9 0x162f521ec50f667ad4242e762d14324e7518a74d87d29da61f2d345a7439d8a2c4a3415cab9067a2deaf1)
(k 7 11 0x22d727ab943e8da1b6620fa8b67ad43e946698538faa30ada856a3eb4cf64d829df2d345a74146b97289fa12a162843a840ca3ea9ca967a2c698a13d57667a3d6a24c4b1665b23e8496a539ec7a98a325128b0b32d8b529cf61ea6522517754e97407d5190545ae5ca28d8a414f143c7d0a33d936a71ea8b14e2327aa3f0545b4d3a18a80a327a9ec7ac54174b14793b311464647d28c3d6969d45b3d6a71)))
(br 78
(k 7 10 0x2d96a64a2c45c4c649e28ca8c26c5d8c8f97891973cf45093d80a120b62e4a73d9373d1170f7359f8710f6a167a8e32e51324851645d4210243d16cf5a84596a22d332169bd47a87b938cf90833e830f486560b6b326c7aa7a297415c8f9b5a2c45e6aa08699767a7b8f87b22c38a3eb30f64588b9aa7a8fcfc09f4b3d8c945b3e3305)
(br 158
(k 7 11 0x69c5c99509721057fa84828bab9264fae50f5699ce282d339cfa414e71fe418f64788f3fd16d32e87fc1532a51062e8ff3e60a789cec5043c64da45482b3c7889b27e0a284f5699b6c233c3da1c2d8f61ecb15da3c33d4e5494a8b2e8a51ea6d1217ab3d32b5)
(k 6 9 0x45ae4b523305226324b5908f98a9092d48b82b148c8f11a6b59092182bd487a32465a65a8b56288ca8dca3140b38fb9682b91729b93f73867cadff198289bc6469c85ea7d))))))))
(br 86
(br 161
(br 142
(k 6 9 0x10e6789d2e5270f10e2e53e67ad4d308990eef9493ac90bb3d99214659b24bb4389b2c451b244fcca164a942ae526f11365d85aa74bb324439263bcf6b9518b324cd32a2698b326acf4e9ee26e7)
(k 7 10 0xf722ca70e73fe3309050be4e78984fc65ee0f75a9929f908ff1ff191363e526f139e7ac50c533e1e45c23cff3dc4dce1feb522e7fb4c1ee26e7848e724c1ed665db3c2d45acd53e67bdc529262e5ce4dc9aae53e26a7b23c7367a8e32e507bad65233e1e0a35ab3c3fccf51b2478aee2e33c499925d8baa974967a8c7899eb107b6788b2d5fef78c8cf176f119eb534e42f5))
(br 122
(k 6 12 0x2cc9333c3fd1f64a549199e325fe2d4c94a4f18ea8c27d8a0499b63af11168cbfd92f718a116ff5d89182835b53d533dbfd16bb7884cbfc7b24da627ccf19e438f7231a667bfd6b21)
(k 7 11 0xf73fce7113738e748de248ce709d919e244dcf3d7cb141febb91867c4dce48ce733c9d851ae6467d13a4785da56e75ca4c5c9a623cb92951611f135d8c51ceb933d47178cb947b847a9e3243ccf8987b26cbb7787bc6439d3a7bbbe8a1cf131ce5acf652246f70938ca4648dee9734c9a849c4d0ae711669ad5723bd1910e3d93116526485928513e64919177318bad5e31d)))
(br 78
(k 7 12 0x262b90f667c645a8cf30c7f99f13508ff13f3fe472b5c82e5fe7b09f22c515ca94b30fa2cc5aa2ce2cf8cc145892b4756a1c47d081b08719aad63240448ccf3ec65861cf1748c95a470507b5a9ce91c749196657cef4fcf61ce8552c6572e51174f891cf491a7f19619f25293b2be9fb0c8cc5c4ae7e77c8cf6c507885d20542cf5993f33c9fc8d8648c91b0cb09234851da5b3d6af5)
(br 114
(k 7 11 0x34ad44652e73840869204409ee9658cf56a5d22e8a93d918bb284c50c313da9b3d02b514729491cf6961eca542ae6327d2027aa325883fe2aa1404f507d45cb540c65764c5013d519619174652362a3411747aed4228433e327d3d56a0f691ad58a4143eb9c3ea9e9ead451cb348d3f3e81c5869742c65731d)
(br 122
(k 7 10 0xa52d46797611693628c52558622d6a31448d42c32d67a5d2468c9054652e295e231c3daec67b0d422044a59e7fa2d6a7d08b4fe767f8ff4dc9b8c3949ff3f8a85a9869ecfcf791a342d4f6678c9948f763830ccf3e90aa12d5e31d)
(k 7 11 0x23501176639f43c4e73eae47f898a7a1f632ff27a3c6325c867c64fb1d45ad42d656116b59e89f99e7fcf430cff9f9ef2b508ff1fe48dee3fe7b2b5c8b1172a50b59f83eb3c3eae516ff3de33050f66193e1eca54585291b1730d5f27c82a6f3f7c89f48dde27c5cb0deec5))))))))))
(br 137
(br 93
(br 126
(br 86
(br 114
(k 7 10 0x12f0717f846bfe6ea125e928a51db3133e6eab1fe4b87747845aa69722e768a28f4387cd1c5ca1a96c5c3b6564b62e1ed16ff498769f2a1212895588bce48bcb4998ff4dddb3146afc3d84ba64a512e98a34459da8b9edfe51c76916ff06f959332796345cbd56d3)
(br 89
(k 5 8 0xcf06f2fe2e67825e6a879799454d1725aaacbd7e69c341bc5fa4c8f87b37a962ef1)
(br 94
(k 6 10 0x182ff21a9b92d7fa5c4c5da3e531a083e42891b3138c3d163e61224b31112a596aac3d9375b88911b311161bd12a55589791a8b45dfed3)
(br 124
(k 7 9 0x6519dfe8b07f9c438a1a7fa1d1650455a1b3584c3c4392f33d17869410ef2526b0924a4bd0f9aa2d562aa1544c994755766a8b7fafc2aa98a65173a94a052a1e3e5f87737d8e4a0933890e750d698a94a58e21bcbfb1c9516f1)
(k 7 10 0xbf12669b041bde208af13fda6a50ab426a6a390f4b4f14cc87c265e34e2e12f3fcf6bf262ab11a21e96aae5e4bcff1fe9ac3cf6711fe1ed7e097a9cd61e2fc99a5d0f97a1d170d0789d65a3c4bf4b48b98896afd9ea9)))))
(br 80
(br 89
(k 5 6 0x31d3797a9447c9e9fc5ccbd4a7b0677687f8b97e93)
(br 114
(k 6 9 0x4bcf912e5f9722962e7b0f98291d21245be5175fa4c51d7e4965e17f474bcb61db319baac4bc9aa727bad84ce5e3b4f749057339173dcf54a14b3d7c93325e3d95546bb662ff)
(k 7 10 0x2041ec3c4d33d96d3740a942366222c45cae2aa908b559862aa8911715468ab45c8ba82ff042a9c8b3788b55cbd4ac704d502ab848b725e3786722dfeabb18ff6987b212ab11684a4c22eaa5062aff4692f18e7f18e789bcff0f13fcce6996d4af9)))
(br 92
(k 7 11 0x112ab09333d662fc4158697729f4558ab5f9a62a44bcff2fdcaab32830d2ee582a141c5161173da2cc75388527645c55528d0ff699e221e5599f253b43c50717a987fb1c828679688b69c5d1a022e7aff82b9452cde419394b4418df257884099489296a1cf5a7173d88b292890d3a4a4b2b25a2be8b06f3b5cb49828458f6e50f6b369cf65ea5)
(br 82
(k 7 9 0x2ae6a63a2e6510f6393b4bc978f71778a027d1026388b3955608b7fb4c969a64cdca45aac22d522666734c8b7cbc6621378ba041027b72bfc4b58e29d337283dbfd16ab15608bd048bcb48a8b7fb4e7a89)
(k 7 10 0x25c24d46bf234788a088945aac678ab45afd0a17e3e51633e5b0d4048b91517e7533a251a10e225563e48b9da7fb3d1abf72aa44587fa248d538b34b9a621a7c861234a99899434e2a34df27112b505a64b5337286508a32d552d08b414590d84a2556bd)))))
(br 127
(br 136
(k 7 12 0x45b4c4cad6aaad20a698c526aad5acfc82bc4629ca86c845694a15a7516e2ad5aa55e90117a469164ca242ad3254d3b45ab5ca116e53bc3dcac394a922cd2468c52b4f73f27a4c67633c7b958809c4b9116548daad9fd756a54411363a8cdc518f73b0459ec69d96c29ecfc5a8b59f9824dc8352d4e2f2d18e9a856b4dca2aea8a3446b4e1a0ad729a4639614f5165867f2f16a62856ac33f72a365b33)
(br 151
(br 118
(k 5 7 0xe52465faa469942b725a98a1a9908b2966611b0f11e458f6d34667ead)
(k 7 12 0xa5086c3d154098ec522abd1de4557ab514a7297a23487956b73058a3c45497b2d25ae55683ea948c9a65fb044361e1823ac365a78ab5160fa5ec6478ae472b14ad5a83798b05246394c512e5fdbe5a87c35335d099132a5828639f4c50d3529de63cf62a4545a95aa9132c796d043e66a72872a7f019685ea253d1125fa7aa33062a0972348b306930f15ad316e4c93f5688b60cb61b33))
(k 7 11 0xe5242294ad96a2c4b5df410bf8a8d32fe1b332329e88131e0a22aef2a43e880aa65a15301152a10f67d9eadd6a2029ead44acbf50a342fcb5348cf4051a2fcf67d17ec172853c64809538cadd7a0da5e9e32d0d39996a22f237cb955b39)))
(br 124
(br 86
(br 120
(k 7 10 0x16f334beab1d02dc6faea2d8b0d13b90aae1327b21c1bd22499dc4c85fa646f4392667b19172969322e97a9449d1c47e963792f55add1610e55a94539612a533232a6a393d54ca94c8ab2fd169306d22c548da45d2d233286d55ade7f25)
(k 7 10 0x10e196432524a849258bb948ec3c729092864a1171d879170a1a4d16c52128bb943294b84c957f2911f0cb2f2361249432a5f095f89993584cbe1f0d2664be1222c848bf45d0c45cbe6a08587a2d338e9334261a213237286d1428b0713b8911c5175548c1dec61a45990d064aab))
(br 98
(k 7 12 0x2ad7ea10a1246c72ae7a2ad7e20448e3a9eaac4757e282ab2fd239eb1c26b0f48d570d97a642ac45d1abf7284687992923112ab97cf44993246afd8ea30998ea52868998293d4a5422a645c7444c349594a4bd12bd1168697a36cf5562253d78adc95a7a9490f8697ec1)
(k 6 10 0x13d505094c8a39ca84c1142808a11465bc060a4f64aa511a28480a7a999788e893156d348cdaa192982e5029e4649c35824348694ad31614062a5561a92aad6ebd)))
(br 120
(br 134
(k 7 13 0x111075549620b33eafd3214e469533f8888aaa44fcfa32a665eed24a1339ea348988b148b93b0f676cfeaa62843a2d1716f33097459da99a7f552669f837d745bccd16c5979474bc55951585262acd35b837a1c9924c37ade626d0ab12245bb4932de7e7b28e1ec8797a5c438b0cfd4910f513bc8c4c8993d9234381957f5349ace4aad)
(k 6 9 0x5b85baa4ef56c74918ef2a56e2dd8a2dd4a22d2f1de54add2356c94568ad1162946d9fc9552ed1321bcd3264b75285a87b52c948887b29672c5408a5043cbd46c563823e1ee7e5f9f64a9928d6705))
(br 119
(k 7 9 0x5096ab70ad67a53254442b467ad43da5e5a3b44792f5331e332f1195a888a257a49444c442228996cbd8a4452f18a4be6a72a249aa4a54e224b65e971194b64acf56aac2b65e25ead678ad2a711084a258a55c22ce33f33d5b2f558c10c192ade1f0d)
(k 7 10 0x1351573b1872307b3e91b1727296a2e2848d84852aae6620a91cf499cb5332f052c64fa27f5513f3d9135d4688d2ac4fd567b26e8ca3d7a2361a30cb50b5559ec30ccf5aa3c679129996c4439491a2e7b17eb35682056aa30995988f4ddcaa11330d1665ea1a12e8714946b3c91a327b72ab65e1cb558891904cb944b532b397a4aa1097acce55182fcf72d2ce22b90b39283ec95115cc360aed))))))
(br 85
(br 126
(br 99
(br 68
(k 7 12 0x852f498a5ea517e7fa5e14c2fe63572032f3784acfd2f26aff51d0422c795e92d4d53a116498de41ceca1a82ff0df2f42a9c9a9470901a6771952e4be4f354e90d2927ca1b5513750993354292a43c1be6e87cbd2d728428c27708b979bd4a99)
(br 74
(k 7 11 0x16652a64a99533b97e7111f1b58654c879359fb0ce21b4b3095d04f2a54c8fc236761173f045cf63e5facc45a96a60f295a94bf4fc8abfe82672829da8e5f89913f98d05fea325622cd32667a5f8654f52e22c7920439a64204ce54cac3c916bf598a09dc4ca8234c8ba494192cac2643094e6782a6e1a66f1ac79a0cf54b2f)
(k 7 11 0x9d24a851f225d4e4bd665fa64215322743692e99294cb01053a148d5e84b90b3526b014e9c44c81b66a72cc48f8de97acc3b8ca19e7af94e93d1cb310a73393224e0a1dcbf72be46194f154688e98622c5fc949fb0cae6d1fe14f352766f3fec2f9428ff1bc298ce1bc8b9795c42a9d4aa1)))
(br 94
(br 105
(k 7 14 0x974051e651151da61a151e7127e7c8c246947504204f7353b88aa3e569510a4b89525e4a26a23e8e7f9dc47d8447cad1625442a2a8f25d86b91313c9312551509da6b772986f15598bfdf297a149a834a5f3542a2ab7998458df311619ac068228331769014361289141448c95054a25eb34fd2211273112850be1ed0d379fe6107b309314d52f5052d448e24f4593f112c908997acd2ead)
(br 69
(br 135
(k 7 12 0x5cc74a9cd47c8e21ed2a15242a2b3b4bd355ccac3892a4bd353e48ea6aa0c549a214b749afc4b551525724d52f809351732f0f95ba5f3326b09869413e497c34554e57ca5eff98a244bd419291f24e9225b3b2a284a929ccbd412a71dad89c92e2250a4e54152509309eca49b49aa5ea4a72719f8a0a249c9c5f250438ced0d08d99bfe62ad)
(k 7 12 0xff0c956c7c1b422a25155f8f9187358f92d0bfaaa5b0d97931454c94b5ff3324a2dc552726547c2a4cb3513344a16aa10a7122a892722a67b47696ad64856c941b55aa526a8e9fe23d2e9c95265968652143d8bf47a5447ac3010c2184eeada0cfc5ca4a4947f8df2d5686d224f92992d4fc9aa5b1f2a629735afafcf632444d0438a767fcb51ef7))
(br 75
(k 6 11 0x30d049f92d3bae49f8a5a7f5f4cd2a5c92f47d3f43cf60f2a7479943fe7e4261e6493f43d2fa081e67ea73b50947a2492829ccced495ee184ed25b257292d2933525a64c9612ad)
(br 123
(k 6 10 0x26aa0a14a52cc4755a92be42552538912568a0acc56a4af939d5c2151247491495f2532829a91d0c9b0cd4915690f4fcbf8085fa464a7b11d4289ac2525a589291d4494a7ca14b68f)
(k 7 10 0x212891da9a8a742a125f8ed4253511e4992f53a155b3f25e2b8852b6667728229e5e24a849da5729cf60ed2b9414994e8524a76aa51f2b0f6a09f2598f98f8a09675f213471db535f84cd7f555052d9792d4754123a9792ba0cc4504f3150569be823954e84be61e73)))))
(br 89
(br 105
(k 6 9 0x9d93b3d8ad1e29d5bcfc13545ab63b1f14229572079178f66f4a96f958b793c4eade6f4490d5bd5b2f)
(k 7 12 0x849117297ead12f0df413e4e567a547ca5e4ca663e5534be122b495a0a7486a6a7c8aaa5b0d97867194710f69508f9ed4ab91123c55ac91123295ab725e1e35f4bd5abf9fa2c4e897ae52a282894955a97056b25162558626a52b263e22219c7b9a8671ee82952be0514b5553dcd51148ab57e1dcaaa5aa099c4b55a4e9ed9ef7))
(br 114
(br 92
(k 7 9 0x1428508fa5a2c4ccc342cfc6988522e1e3b4a77f86194e859f9ec4294625e85539da2973523a8523a1ff4b43c8b3145a24348f6378da23aa714ec31359fa5e87c950a0caa726b253b55a9727625a98bb6a6116a709796bb4f612e4f5a645a9c96cce5ea5)
(k 7 10 0x24a459947ca5445a241b67e7c8f93785724e1210a3dcfc2b94731769313e516a109abb5257b867cd61e26a7cc949fc2522214448d30913544bb54608d30913311357bbe516ad0ca4053a2629ea5624f3d82a752ac3))
(br 124
(k 7 11 0x26f3d528a328299b4d3a8914ea109d39ab4116ff508133351bccea91354ca12a307b8f87fd05357ba2d2a494950448d238cd612a311226b0f4fd2643cf124b4b8f95f3fdee8b56afc29c459ee6f057b0cd5424145188b34e865f8a354cd52a4d41953d9aa8498a6a4d4a39e8a395a553ac3)
(br 134
(br 74
(k 6 9 0x1354bc979bc3c4d356c949793554d2f878ac915e246a2c8492f13284cd61e26525425464cc9aa5f3f11b1545afc459354acbf8792f4d5a6c3)
(k 7 10 0x13245afcc3067788f2186776989714e7b1128893f97bc516b90654c916618c317e4bc8fa62ff8aa2d728d0999cc22d4ed344849c80ccc406667712e8b44cd5922153561a74428979288524e7317e64a8cd3192979a84be4a4cd252350ab913f27e979a8f115930a5e4ac92664d4859fafd16ad))
(br 84
(k 7 13 0x5f94167c9c8a8b95285fa559f0f1732d19233c9761a745085052acf146895f8cf61bdc2562a4b91221eb952a2c22e2a454c34a81150a8b449151ee21516890a49da99c3cce7b8a9a5f0f45a95732b0a164851916950ee14cce45a157e2944a824e2a7fa3440a948545ccc4294b2512a46bb57221433d0ab910a51a55873f)
(k 6 7 0xdf253b4498a533a2c17d461b51569b0c4d5464bc9acc4da15cf73d90f3dca8a8c348f68b449474d62abf))))))))
(br 136
(br 123
(br 114
(k 6 8 0x2fc61a245e8bd2d4c396c04638cf5a844cfc9f9ec8f5ec644c91e23e320a3619167b5f9330a35fb0d12c504cad4f627e7b2357a2d52522d8a3b52522d7ead)
(br 94
(k 7 9 0x13f92a6ac3092a4e46314b94652e4dd1927629cc39fd55131d12d468a74943151259a2c978eab42263a25a8b2345a91992c767e8f13daf95ba995f0aea2d132d9d8a9a3f3d9182bcb44b442c65175348c5fd7e7e7b)
(k 7 11 0x214c97796633cef19eb392ab43ba3212ac39e95a19eb311aef2a65a46410b1977952651de90ae433dde25d66ad8ead44497219c7b59861a552517e5aab6422d496ae5deed0f615356a3b553c4529120f6711b4899fcb51624aad11291c743d83da5e462347b78cf454e132d7786d4b444c7496a358ec5)))
(br 99
(k 6 10 0x99cbc25e19d2f9fc352a529234fd8af11463c52d4c8c584bbc628a5315311324b66653cfe5e22ca72651aff)
(br 105
(k 6 7 0x3945aacc2b612ed0b50f630d1ebd72c042144fd0aad86bc4266ad869ca113332357a48456b956aff)
(br 81
(k 6 9 0xf18293f76a54a915a3fc6497ef14a8f122d8b0d0ed5c96a62bbc568ad5f901618ff62b94769df09)
(k 7 11 0x2cdcb011254ce1af117e67bb442a6a2b4c584bbc396022cde2434e54c496a95fe3150d21282bb48290d64899cb48d5ebfc4a94a4955a5a90515a3da54a8b14b224b534763e11f29cf70d42bc67e8b06298667b9602769e21255698b0977935085315e30d998992d425aad928c9125afaf457d2f96b1612ef2122e60aed21a5684a8a742c35726198af10c52f54e10abd12d46b166633c9a90aa75abfe7e97)))))
(br 146
(br 123
(br 86
(k 7 12 0x17aa52cccf09acfc49c8cda1cab925abd4b99e4d523599a452d9e232bd1669fafc7296a59b3e6a3967609172966bf0614baf6467b12e72891922e55f848c8c3b87b778539fa5d7a09125e32ef3959e1cc9759ac4214b567885149aa8938ca5d7a2bebf25cb559c74508e23991622c91aa848afde21264fd2e48af428c7348afe46f9)
(k 7 11 0xcf50b9433e7a4b51d38ad49683da557eed12d9e8f95fb14348e52e4b52f63a1da72ae4c5162bd4b85ed054a17a1de973c58b3d27e3694a2957ab99d84754258b9454972ed2822a63ab567a3c33d6a48d8a969192d4778f931d7ec58e850afca507b5fa55daa3))
(br 124
(k 6 9 0x6397e6d11e51a1a9518ea513f435164fc8f475461b67a264504f2c728d7ec5116295a622cd35baf43952239449ce2c5212cf4b8348e2c50e2bf518852644cd3f789c4bd0939fafd16ad)
(br 120
(k 7 11 0x172b516ec54742fd2aed123959214593f48ddead08b34e7e1b4c52958e17e952dd67051865f8c90c9b0aa32b08b0db3f4c5321ed1551afd2a146bf628a334ca3a5e87a2c2dc916984756e6d0ae53a3e7b45cfc69c8c4a92324d0a264956487162a5c4cc5bcfd1669acd5b0d)
(k 6 10 0x395626497a3946392764a54bdb09271933f2772d5686d232bd0da3dab48c8b796cbc25d5ab317b15052e6a4b65e9728d5acf84bbc8688fb4d275992727e93c3445acddb05))))
(br 151
(br 86
(k 7 11 0x3994f271354343152f2d9f90d4d52d93c245e93f2ba22d4f0f27f3386bfc779274b462d744b8c92de7f3386bc42749ab9439a643154e8b87935938971cc78a4e314bd26ae587a9c3161e8baea8225c62c34e517e43d275bd8b35849352dc72af44f5554b94645b1666f9)
(br 76
(k 7 11 0x25a80831d3b3d7cb14112c526f3d8486198f3d1866298f2d80b9421e99b15f280c747c9ca1f24f52d52b1ce550831e935d146324b36998f3d4a8c727a4f53af9628f93943967a96b1e030513d4acc70ca82acc80893cd50596a253a2bb2718e399170f1f278ccd094a8c312a59912c7729094cc998bf87896a258f5d0e53e4ef398f95188963c9c9fa664065a1ff2d449274cd091172d9ea5d8b0d)
(br 81
(k 7 13 0x2fc8690d4a94ab914ac71f2c50a5234c58ad0462842a2e2a17227ec5638b972c550d7f896b1caac342e4c58ab960212b0d315f33306b33e0a11599b9602c322a396663960a4b496cfce580ad45a84ebe60a2ba42a75ca27a96bbc9193af96283252a42a74778857cb161b09)
(k 7 11 0x2750d13af917a2761a2f482a75f2077869f29d1fe29df2bd879cc435e284842c24ae4e46297b1521486bc54e2f50d1f25ea1b5b1015e8bd7ca9e1e17ab93c459827cd5154fd7b011124e90a78c348688962be6668b0b9274b50898aaf50d7f822d130d78886a0a9d27a86af5f2d3))))
(br 156
(br 86
(k 7 10 0x2d4ef0bd9685ea9c8b9a8cf18a5f99e91c65ca246bd14eef17a59859a2e3335030a5d7a25ddec58ebdc4cdcaff13254d1629c990855090f39ce28b9a8850f753a6611b0f39d16c58e8428d35d08567ccdcaf9)
(k 7 11 0x1fe7cc543fd8e30ccf2fdf3050ff5c8f73fcf95f93205fc8e027ca0a9561b9427a9509a96ae5fe07b9f9fe67b9602b51ca7c89ebe67e4044a9caf711af95f8a0be5dec51f23e505528ef4056a3e44e89a9f2a9c3d3f458428ca8b2d5a7015e9053c4ef087cad3a5191d1b4bd2569d45be58ab7))
(br 86
(k 7 9 0x1df1d17a2f5124fc5ec8cf634d665043952f290a74ba7e87cd5df090ed5e9caff1538494b3c51627e87c249fa6654e1e8b9a89921ea71165e99f3326a87a465e851917355fc25ca29c24c78ade1e8b19e5bcce3af9)
(k 7 9 0x2d5053145cbb462be44057a315f23b476af45e98af917262bbe1e731da7c8424999eb15dea316a1fe89768ed598b33fced5e882a74bd7cb4c5ca0a11d90c3de214b153b48aaf5fe2e4c57783fd018aaf44e97a4ce3a2f4995f8999eb15f28b)))))))
(br 105
(br 61
(br 89
(k 7 12 0x1cdfb171f27ecbc4d4e5809f20be4bcde8fc9e0a7688f8e7177ed8447ca0cbd5a2f49d7c85ec94b53b5ef2913949d4a4a8b74e8e58093f24b3b4bc8f81954a613fc5dfab90b92c4fa0b77ea455a10997b04fd4a8fd4ec3403fa3eb748933255684fd1f5bc153a48ce71da7ec5d2a3f52514b8b9fc8b8b0bf6773f22e3f51256c7d4af1)
(br 91
(k 7 10 0x3c476bfc2e54a3f53a2949f8a5a5ab5e21fa78a7478a963e414508b94f54a4ebf5031710a22c915687f9da78cbc8bbf53b0d0ff0ff9ebf48ba847d52849e030513d44942fd1fb0d4ebe47e8f94a492a2eb95290d4047c9177e9da892e53abd)
(br 95
(k 6 9 0x242ff1321e27fc1c7fb052ab121a434ff4a8ff5a84d52afd5ca8c1fc957e8ff7c87ebfdcaa11294365e27e5cc5dfa7b91778876c8445c342ba3e58b95fead)
(br 97
(k 6 9 0x4e87ec352aa311e405074ead47c883a553a869e2b11ca434e58090d7893f2143fa54a121a8b832ce5314f5ca4f44fd2e659aa75fab9)
(k 7 10 0x255da1d49592c345290d56b047fa1a495cab90ed4a8f93e876a55625c8f73b55abd03c5172f3fe1a16f7e9f29d04495b2f7ec34868fa22f0d4a84ac355aff6087b89fc05ca9d2422727f72bfd6a1e245c8b7ecbc458fd12af18b9fc254428a19cb962e5a87f45bfd72a3)))))
(br 69
(br 97
(k 6 9 0x225720b931d2afd60a8c3e4b97ea848688578aa451882a2482be56e0caf906f5ca5dfa0b99fa3e4bbf5821e30512e2e50a78bf60e9d)
(br 91
(br 124
(k 5 8 0x9288786af44fd3386a6a4360a9d078bf42c3151173ca82fd7fcf512a5)
(br 120
(k 6 8 0x2a61a851fa166b9829171334fd132f86a74928fd4351224254c960e1332559ab44b488a5eed3f5124b4fd5c84527eb34855aa5)
(k 7 12 0x10143486bb4595414e860a74a50891453a4bd4abd12f52acd722742167e59a2b6509d3988942a2b2f86bf42b5fa2a62a27442ab4da20a296737ea7452e6aad1da829357e89d86a142161a769119aaa454c551220a4be1a9d6089ec54ed26a9d8ad55456cb519979cebd1fb171415c941568b9ada96504e79dc854aff)))
(br 115
(k 5 7 0x1fead121394a57fad44cd5abd24a2760a22aa32b5fec1)
(br 127
(br 81
(k 7 11 0x9d2b4fd5c8892b5833b0bf2b51a2e4c916a5fa362a839127c90d12afd4141f49546c55824b1415c92d3f5156096a1ae5e224bf2b6664547ecc4455ca7c8d72f0ed394fd52a2a455827ccced62fcad11b152244f47d3f57256a94f920a7e9558ab067663)
(k 7 10 0x3ac347e856b954152856c351ab91338385498d1e4b4c91928d56af4254b9529353f446c355ac1041d0a60a75721e2ae90541cfd42ae48a92a2bb153f572c152b1c13372c1d523e48d508a12d5325552d1bc97a643f62e41dca86a355abf))
(k 7 9 0x15a7eacc529f23f5672f26631dfa3f5e30705ca955a608c12e5462e42e5faa5638f9142fd2657e630f120f4b3f90728e7e142fd264c141d7e182f917efd3c4508c18697214ab97898c3e50d17ec72e4c75b02767b0d7e8a543454afcc778dae5e87)))))
(br 149
(br 91
(k 6 9 0x21aed0b34e8bd0a1538feb39b8bd25e4bd3ab35c8a728c9d86bf49b93d0a19bbf54a2957a142fd4153a25e7ea761af9)
(k 7 13 0xad2643c65ea70fd0a57e9e3073f8c13f416652c95e27c9fa6f02e4df4917260d45fb2f538fd3c4849fa78cbc3c532bf51c5c172599830513af953b9c4c8f960895454254814ebe42052ac17e89d1fa7ca84454c13e54e6b4790543476a0af112a077a3a560e2562a4349d1029aa5582fd1ca7e8224fe810fe954ebe546c3))
(br 157
(k 7 11 0x132a909d4cacc569326096e7f1fa4c8a76089089564bfd5a59a5c3fd327e8e76085faa4b35ba0c3e4f19797e2e4f13f9053e4609fdce11241acd6e15b331fc4ce1a729f263060a64ed1cab53fcfc46895609f317095308fa4cb1dfea30c11827e9fd6639c11ac77e89d25582c31fa569bd4e1fa7c9e32f2fc15d8e2d45a983170fac733bfd463b4b50f953b9d1e5b)
(br 53
(br 165
(k 7 11 0xf97eacd0728c31e0e4782c58e31d824b51bfc7f88f928a32ce0ee70b3569822ce0e51c8c7888f7c84e95af18383facc2e4fe9fa3f177e9051317cbf5fe3e4b323c3e62effb5856bc44ea7ef909ca74a58b932ff91adc808957c8b71ca6392aa31f28f92814f0d2e6ef3f45dfac3)
(br 97
(k 6 8 0x60b1d4f2f41c4eadc3941033d7eb1e5e1fb0d1fb2f9fa8c389259093a43444b944e9e2c7978f912a5ebf431cb9435fa78cbe7e8f)
(k 7 11 0x17286cfc972cc7eb1c21aad5e972539664bd0743c8c172283215698d2eff1ca5e8e53e54e0f99798d4621a305f32f59b9c789da1fea51fa76a757a2a4ad1129e9fa9d8685e9fa3ea944f49e3ba75f247d2f598fd21af90993f91ef10f11db0d47cbc112a9768a94cbfe7eb7)))
(k 0 0 0x0))))))
(br 81
(br 69
(br 95
(br 73
(k 6 9 0x117254ad31cff11a4355a434c72e52a6117211aff2fa14508fd5c9253f61a6388d7fc54568b92b50a21a7ecc4769fb071faf94552a45c8ba4263c1c2e9153ebe58af1)
(k 7 11 0x1da81434b931c4098e78ccc3f52122a8da38f97b8c1454449827ca6430486c56667ba34c6ff15a4c90d46b9c2e4f1ad8f11e2e73f8e53e5ee7b1e2869722a48695252d153eae5da202ff3c56a21af162adc3e5ca284897690120eed3f462be51e3f43f62b330c97ecfe1a3dc839258abb48a88552cf6fd5c8fd0893a8fd22b0d429154f4ed5a98b3318a7cbdde2c3))
(br 115
(k 5 8 0x455071127f20e8f11e7fb247c84a95af93f83e95af94789d779051394cd5ae5455fec1)
(br 65
(k 4 6 0x25b243f676b91153f5727787d214b5295feb7)
(br 165
(k 7 12 0x8730cb71926182b5fac9868c36397c3f5721fac11fac3468b95096a172932dc1f62a7c912c320a3e64a4b5fb1741de27f1928f0a110d62bc4f65bbbc1fa0f6a52dbc4a15c92d235823056a20a4f62b392b48aa1ac121a56bf592ff)
(k 7 12 0xc1434c721a304b5324c32153a78cbc7887b5c982619fc5096a4bde2ef0c98693a434b9234a12d4fe778f778d7c478ef1825c98f2f4383250a869733f3d90d0f162972ef498f131c3261a172fd27cfd8607b509e2b9192b51053088d8ab05fe5b)))))
(br 149
(br 95
(br 61
(k 6 10 0x4a43960eb94348b81e4a161a5572fd0c52b652132952b44ab161af92727ebfc6192d12a629e6b62b4810f29549bc4769253b4e52d652788a0bf5fef7)
(br 37
(k 7 12 0x12aed09fc352a3949547b3c728a9395121d4791fd2ac32dc3e8a9284c37284364a285dacf30d2a33d6a8119e1da7ec34f13fa6452cf77f8fd61a34629254255a3b5023047ea84c563856bb40be71468fd8e873164817c9f45cb0dca2133d3fcf127e84c1424af93e986e50f93c64aad222424f192c348aa22212713260eed109468c1a087d264ff24a93c5df261bf52a93)
(br 45
(k 6 12 0x314953b5fe630ed2d502cf102184ed4a876862972854e4fae51121ca829f4ad3f49dbb60e95348434b97298e7d8e87ea1a95314ad0ad2c92a409f5f293)
(k 7 10 0x76a349912a266ff468ff4c98c2851a5a87556915395054343a8f252d02234feed4ab3c3b50942adc7e8951fa8d22ead7c8868f97ea544952aad308235caa107172ab4838c93490946a55da3143e61a768f97ea5532931724a9e23945ca55fa2544ab15f2c3))))
(br 45
(k 7 14 0x64c34b9978c52e5de7b10d648508ed828fd3b5933f0fd5089fb045cbf60a08d2958e54bf59278d1c18a52bc4fd648f960c5d1e315de931e2588fd4b47e87ea55daf11fa3f5daa15c882a35824151162886b04c56486098a8d062a358263095539ee7b5abfc60882ce48aa0a1f5cac14684eacd423b5922743e942811025251d31a3d6acf)
(br 145
(k 6 10 0xa130d2f21b3f33c8a8569fc3fb151a4fd42f93bc41482ad672ff18a3d98614e7b979050f296c94ef0c59ea0a9cbfe963fd8ef124a49672495de7f9394959ef7)
(br 155
(k 6 10 0x88a5ef125e13d4ab04c54692f30de21868a8817298b3950be44ce2241433d425ab9672ff16e544a52dd72468b92dd422950d166a12b592fd)
(k 7 10 0x3051a29d924b04b50992b70c9358c949496cf24a3f51a495173fde23e41f5caff19e33df3253f542152fd64a4c7c88d284c97e88d3c47eb24d6c30c5498b516af1618c131cc921ab79f8c93e464bf4f197878b14c12d45aaddde39492bb49cc143dd6b2904abb4e54160e416729d4359e47)))))
(br 61
(br 165
(br 119
(k 5 10 0x4eb9d2a86b04435ce78ae478b14768e760a2460c647f9e25c88d39d823fd9ead)
(br 89
(k 4 5 0xc91423c56a7f0ae3fafc5aa521db073f53acf)
(k 7 11 0x30cc12fc9f9fe5fc34304b92d4fe7f9052d59e143252d57f170b9839ce5be2e16a64a750d2e67e3e4fd678c52e441e42b51fa56b05fe43467bfc495f276a1a1daff7ed4c86cfc3c64a86878c95da1e3254d5fb175fa5409ec54e8fd869721db531f2808fd868c35ccfc3b5012e50d49c5d7e2d45aa742fdf32967853ae4c51174695ac112156a0eb513d8bafdfee5)))
(br 157
(k 7 12 0x4f4ed2cc8a9e30d0ff3c58a608f15fbe42e5ce25ce79785aa04b95f8b57fb944ea1a2d5723e48513d0d2e48c8c5509925abfcb6404f93fe460f93955aff1072b5cab91930d4b83ea02e520aed10172ae476c357f3f0bf788c52fcf17c9232d4408ed7fafdcaf7)
(br 173
(br 159
(k 6 9 0x7e9dac91ca285dabf042d7e0a5a9921932f0fd82c5cb69d08d1626098a5b25e0a2b4ed64c345a892d7c5b1ca97828ed0fd61b957eb9)
(k 7 13 0x1ca3c5f2bf3bc4f61a41501728f115ae77c8f125ce7778e51e2f95fcbc20ab91fa9d3c4284b59aa7a414ed5fa062e39c1927718281a484eade7b2f20a648c94ab3e1a4345fc146497efd3c56621a4f53b0539c62bc44342267a9d82b3c78afdf218262c8cf139ddf2719e3b57e0b596b3c77c8d3a27aef30de2f7))
(k 7 11 0x1099ec345f9fee51fe9797ef90c578bbc5c8fd4153a7886096acf1dabf4084197efd3c566324e72fc3b4f1978b77ecf61a39cf129cc51fc82b3c4a90d3c55a62afdf2274b921ac121a78b15df2724e33cef4b87696b293c47fb94f95f8bf18a5fbe45f9397fb9462bbe46f7))))
(br 157
(br 45
(br 99
(k 6 9 0x64942fd3c4454a7505fa1f5e22827d5fa4c448ea468973c65ec31622246b4692624cfa284b11128ca354eff)
(k 7 11 0x3fccf1f26097e4e4fd305fe3f4ff1fee50ff729fa8167c5c1f27ea759eb30f9739861ca86c04f15f8fd3e464c359e224bf13c41d6a6298224d7f177fccc5f8e53e5fef71f23f47c966232c372d853a2a4e51cac35c846c8c44c1456b2476afe1a20aa094a58ae41ca7d4b872a24729f49546b0488b1454b248cad5ff3f))
(br 53
(k 7 12 0x1f2f125c599ca7cb9c789ce4351764bfc3e5825b98612a7cb9d1747872c044095af93f59e394464fa8283e95ac12e5cb3909760992fd7fd2c394c530476b25fe324b567bdc6188e918c3315190ad7fa1b234688f16e9d2e56a30c40a1a471ff236483261acf09560893628b15c992ff4bcfc46992789261fa8d3c47eb258629c4563244a0e8314e3ea5dfec7)
(br 99
(k 5 7 0x234bf062a648a9f57e93246102a71f52e13a62c65074187d12162a657eff)
(br 89
(k 5 6 0x7392f3316f3f16ebf21a39d3a3f515409071f27ed2d06cf)
(k 7 11 0x20e67ad4bf0c97eb045f9830d1da679153b5fe192ad08d7fb0424de23062a9fafe1a24af13f53f1e273cce2e950636290d3fc4ac1456b9d822548b9264cb148ba4aad5fbe43dcff5a8789cea55c83fceaad6485a9db2d4fc5a93576bdd7ea911940a1a11a890279c51aad7f84c92d4551aff6292f0ed499ce7f162ff5c9171eeff14b8b91576a4d7e060a0e971716250856bfd6a5fcfd9ee5)))))
(br 165
(br 53
(k 7 11 0x19e2cc67b95cf010c345e7a45d5af923227a8cb1e0a1f48d07d5ccf5ca56bfc9f9de0cf5998f050c130d2a3c58af99ea323c4e733d5b251921933f5b8b93c4c961844c142b55240b259e16eb920ac10973c526c715ac97fbf44796e1ca64a3dce4f484a2e5aa3d9e254a91336098ae531dff07)
(br 97
(k 4 6 0x19f1709d7c85fc34b97ecfcc7)
(br 73
(k 6 8 0x17e67bf4ed17e9199ef93fc648956283ea04539fe956090d3fc285ca810f97f87d494fda0a557f171f27e8f13e64a3e62e1f325282fd1417e9f3175f9053f4789425fc5c9c8a17ea9dfec7)
(k 7 12 0x304c718f3f0b560bbc768c52b5f253862be5df23063c15153e4e59c8c77e85891b3991863d04f918ea0b245a98a60a3463ac496ff1073062e2d4c17f90d1ca92b05de5fb9c779664dcff4a5ca2a4e5102b33e5fa3bc7cca64a414ef1fee51caf920a7cc942062e59bf6d64a45a9ca83bfe46cf))))
(k 6 11 0xc948c7899291a4c778c99fadc45ebe31e5e21b5f044c34c7649e32f2d8f791b0c254ad5a9923249fc15029492d414c986b3c599e2729f2778ad15a914564ee7))))))
(br 97
(br 69
(br 84
(k 7 12 0x1e32f17278afcf70751952e234869d57f3f14249486c5499a5cf93e84d4ca975cc3c05097e7ef11e28689ac34b98a90d2a6b0a85f30f10d8aafdfa1fa9d2e4769334fdfaf183a145a93a27e979961a43d2a991e22e45c9929d7e8bf3241d57221512f17696ab7)
(br 80
(k 6 10 0x789ee7c9db250f77c88bbc47cb164a8e93f43e0a8a88ac3c7b93f27ef138acddb0722e10a6f23d8e2544fe0a78a7566324b93c57efd)
(br 78
(k 7 12 0x314b31057cb044f52e78897a3f3506f4bd1d26649cd52f0f10a9c81ee3f3d4bc143290f95bc572fd27e3790511938bb56a10f42c74fd1338ca1e78bb43b67e4ae1f055cc1c5a8fda58f93f5059c8c921ae7428224869f265a5cfc2261a224c57cc3de2b7)
(k 6 9 0x7ca1ac51026091e20e41d72f714783bc64223cc1729012028f0daf14cad44151d3b56a7e8bd2d58241c869727b10d31e0ac14a90517f0d39478ad532b3))))
(br 99
(k 7 10 0xb978c148398243df2bd13243cf960b942845494222aa187a4c60a9cb39584a91a64a9c439e221592a9032a6ac15c8b9829929d359074bc25d8211aa721e9321e1fa5e973282861e9383cec5388bd0cca1729d09729d0aa129d2cb6fd)
(br 123
(k 7 11 0x14e12ebd838bd2cc2769772ae5fa2e4b516a4f5194eaf4464814b94e9489729d72e56096c1e2998884eacc2756abd14ee5608b9325fa839ac22241e42975a9423f69614e59af4494e2394fa509114aad6524651d0bd2ce3a2cddb0717a59bf53a0a15aacde27b)
(br 75
(k 7 11 0x3e50f1722cca978cfe0e41c97a0eb343c19ec22849d2e60f3f19e28495434a1ae67e2fd674b7e8254b3868b35cbf49f89eace96f96096c869f22dab62027eaf460c34e510d6093af9bd8f954c3f61a3f57a3049d7c925304b0972fd72dee1e16b1141c86bf458bc428426a954eae5fa788cf7ccee7e162f91f2c112a869422f4e55cbf6967b)
(br 135
(k 7 9 0x13af914e4eb947c9ca2dd07192fd548f91827eb94f73b14e4e8868a17ea75f22d49d24c275faa7728fd24a839fa9354cac7c854bc64a3e5820a9274cb3b14e3e4654e9534b15225482a6ab94ecadfa7f13a548b92842e4a727a7419e7ea97e8b11fa7ca9d825b)
(k 6 10 0x3150512a7cb0418276a54b38288f43458b9c38a1b057c89978c940b33db96022a5da78c442cd3a13ab3255722e57e0d62daa47c90559a75e2fd))))))
(br 69
(k 7 12 0x3c5926741cc70de31d075f878c1e963253f21a305721833d4658e970ad8684abf58ebf97a1c21aad5f856bbc638991f2ad78afe861fa78cfc648c778c5cce20a789fc4098e78afe0e931725096a22aa5c35925f8839fab92fc7694a889fa3b4ad2d57f17789ee7b0c10ad7ca0f290ad83bc666e70769df0d648ef4a5ce0e792ab4a5788f15f8c90a52b696f121a5051d0cb2578afe7eb7)
(br 61
(k 7 12 0x4245ba9c4a8fd4e9bc8395a45dfaa12522561abf2d45a8ad17efd8b87ea0a9d5bbc41253957ead488bf1925fcbc43622394b55698323182e717e739925ab3d2a0c986b04cf4c82f4defd16b2f1832306f47e0ab7037cf5fa5ab3c5b982e74e9cc5a87f1cdda2f42457ead1925e9cac112ab59493a2d525788296ed4a8297255fa455a2556b29142297075aa759ef7)
(k 7 14 0x304ad4b98f2f0feb70c733dfa1fa970bf4999ef755c2fd27435683f4f93f8f93f57e9307cbbd2ee76092321c5f8c10fd8bb1ca09dab91da56bc4fe9339c1f29d7bb3e0e13a7f5bd2c1fa6089fbf4f93c55a394bf4fe0e9310d3c55a17a56be50560b9d2e0bf49b04868f1829ca990de1fd26fd63cec5b97e20ecf2dcfe1fa4c87f56982bf0932664a2fcb583b3dee3f47ea7e394fd5fa4d8f2b))))))))
(br 105
(br 131
(br 149
(br 97
(k 7 12 0x21eb949a545180de8549ac451aa52a10d49ac44aa760a2548526ca95ebe45c85cc153af10711f427a2a5fa55460e647a55422549792a82a74429054aa8d72fd09e2748131e5e478a11491c5169d5b94723e2f89b3788adbd4747a556a26c1e29b4c96e6b0de4ca5497a8d52f5)
(br 91
(br 122
(k 6 9 0x21b2f14b050658ea0a47521a9905a2a645251e242ad948359bc3e8eee52cc1bc85a4a2d3b412a611f1d729534a552b50912165e4bd4116a0bab550516152652d4d753478f92a65325)
(k 7 11 0x10d126b90a6a7a133498ea85ca2761a23ca51262a51ebd92be43e89d43512568ad25297c36b62b53d142a312923d5a39542bf4169214a7d2829784991ebd22cb35fab43991ea19294b14a8ea2ea3142bf07945cbc4288b529494ec1572fd))
(br 115
(k 6 9 0x254a08952c64abd2d458932978828e25c9de3e1e2274e24a9731f37acc7ea1a9288b9c4ad23d255e96a12a7f23c30a4d72af)
(br 73
(k 7 12 0x3d63aad0e55f97a7120a2128d2c62a9517e0fead0febd2bc568ad5eafe523043e52a72afc54af51e2fde32517a829057891d20b257eae4729ea1ca711ea82a5532436121e2af0bd7bafc7ac3e4b23172588b97e8952f4ad0f24aa0a9eae44557258bc43e52a5e962568792553d13b0513af15cdbcfe2b47e97a951fab95790d0e2e515af115e1c463a55424a50d3c55a18e7297a715cbf57f17)
(k 7 10 0xe25ca7492a6478a547a9e2af12a2561a929ea1254ab04b52f5ee78a6c5c8ad1e2995f852839be5414abf45288b4abc56621a4955af107f1aed6fd578b9172649fc254feb315a23572af1fa24a9978afcc717)))))
(br 165
(br 69
(br 73
(k 6 10 0x5e95a45d726f1725b9214962e7f1fa868e545d0d1825c97b318aa3213a5292ac12f45b97aad29a3898256ae642ff1f2235214962e2847aab63abf)
(br 91
(k 6 8 0x2322e47ad4e423f4a9bd498ae63b7310d8ea421f42cde2ad92b9c7894a1753a2643c682a519892bc47f9e23f47ec1572a51722ea74f62fc7a8f5789fea71f)
(br 127
(k 7 12 0x9ec045fbf50d0e57a8b0b9572868c12e4b51caa521a72a3438af6622e4b51726096a8d1ca8ba944398238af4e799c5463a1a4557b191822f55a1c44a93a5eb04ad1825a95a99258609554f56a5e9734717a5c95a868877accea63dc84242a5608a51ca86a355a2b486ae42355abd258bd15a5c97a4b0b96395ea631c728fd568e55aafcf71f)
(k 7 10 0xf72f47e9212cdea86b043d502869e2bf10d495fa7bae405cbf57b1fac8573dc5c96663c7d4a7b0fe2842cdfb590b378a963e1fa78acca38febf438ad0b97e9e2b313a254b952b1cdf1724a23ee545e020fe47a8c37acd8211d80a741bd670d23d7ae7))))
(br 61
(br 139
(k 7 10 0x56cfc2761a4a82de1af118e5f8a15bbf6923c4a8a92fd5ccbc809012e60a4062a2e63a17a4aab50109d8f8953f926b97ece45c905406461fab716e9d1fab38f84a85ca4dcaff90cf4255662b49586849b945092a25526fd5c8990e558a4c2e4b37ea958e0a11b47d59a945f87f59a5459ab5e325)
(br 99
(k 6 10 0xa57a8c92428aa94ea7c9f4729fa8ea642f6b2648185eb5910a308f1369f54b251413e905202e54c85996252bc452bde4b23121499622c472a2ab9a0932ff)
(br 89
(k 6 10 0x8ea831f2425064a1724ecfe3a4745c9e3418fb9c2fcaf358254ad92bc4fe2fdee0b5275ee78d244e972e54363f230b5389729289515e519224ac345aa74d61724e93caf8f9ef2f)
(k 7 11 0x4945abd45cb9c5c91f28cbf5abfc4e97242458afc92ae52b0d1254a87aa843d4fa9d08f92a956ef9153436467f8569424e9f413d4256c242448f5688f50c956e39d2316f530a32ccfc485ce4f25e9196e48c73cfd27255c8e70b95288f5bcbc47ea72304dcfe428fbfd6ae51ce4364624afd21af997886c8ece0b98eb9c5a90d2e64b2f9f8f706494b2f92bf44353d8488f92be6a6bd))))
(br 77
(br 115
(k 6 8 0xa91fe5488fd4d3f72ad41fe461627fa99259faf40f14c9ad5e3c4568fda4a4a2b61b2f1e286c7cdeb3)
(k 7 12 0x182f91e22b4c186d9c17af9a2a1a78acc4961a22a92d84f14367e435661ea5e96a711ea86a5416abd479e325a9860880a750d5e93c7a895869e2b391a1c23a991ca5497b259f86f2fc5fd4c57b1e469305abd4952f64217e5897b33869217c83787f49c8ece2427e8858687d72afc7ca1ac1042c34c22b612bd0608e2874a97a07d27c85cab5a98b5464a09325ac867e294bd4342b8c1499f490a658eff))
(br 139
(k 7 11 0x17a54c345b9327c9fb3d20a7e8be8c8a30b7a2cce1a3955b6d0ad126a39e9454f61a9505b966890a378a560a1f33316e388b74295af1868449669d2f4a5254ad7ed245f85ea4c99578a2a549d1fa99598b53245fa4d470116a5689124c958687ea4d8e0faa50b328d929514649ab5e325)
(br 127
(k 6 11 0x15a51a546097e5896f0d3e41bd2ebd1276712e5b921394868e53d643333e82fcb77a9cb214c858c34ad39456af6135307a9ca9990cfc1525194b154366628c90a4cfac7)
(k 7 12 0x78a1b3f12a92d4c2550286accc717a5790e2fc5fd4d262029d434f11323fa1d672313a5e9ca2761a2a64fd539793f24b538eaa49f847ad6a654e4621c929255aa3e5ee514123a99a4a4ab37a892aa449646b3788485324853af517a4cd3b0d0f55488f5e94b257cadc2de1a21a9d1254ab05f213a7d2b447ad5ca274af15a2553a9723d7a434869c4978f1436428fa46950912561a255e3251024ec0566e7))))))
(br 77
(br 145
(br 146
(k 5 9 0xe503f97e54af5f3293c425e5797b337c9e30d0a53d8af2fd26c7)
(br 128
(k 5 8 0x3e4bd20ac717a5f89e87b23672b52f5fe2f58ee5)
(br 74
(k 6 8 0xb5424f904eb0e72132f139461be67b050b5729337c852b04b513ac390bd49e986516121bcc31522b4eaff152f93c6670d)
(k 7 10 0x394ad07b72cf4618c17c8b572bd42a5464286f60c345e9ca428e52670d3e8a51825a9664854a7d7a81be670d3955a16663a1b05042afcbd2b5fee51827c9ca2d4c3548999bc4ca1d66f526d24828c37a82743d6b6ff5ace43e6aaaeccdca187214254517a589f22b5ea78cce1a71))))
(br 153
(k 7 9 0x599255ebf4aaa1ef53c45e8f560a222a5930d15e2f57e931ea3d642638fd5e864cbd11869250aaca57a6f43df2c31537e953505ca888a92b458a53558685888b1927556c3425d825abd6422f45a97a7716a6097a8b0712a56a1c57a2f445a55833f1825497a52b1e2aff)
(k 7 12 0x3d47e8b57ad247a96a5e9c416af590a2a9517a7a8a0a12fd1eef5a48fd31cf92f4e20eb1f4a9ec5e95e5fa4c0954b90b095e96ae709cb963e4bc2f56b3f3962aff11d7a89516a54bd64263843deb1d7c9153f57ac3)))
(br 69
(br 153
(br 181
(k 7 12 0x39c2a4b942b0c9eadc21586274f17397c2e4b52a5865bc3c1fab939d7a21a5ca1c4093a52555869726f598bd435862b42153b0d09d869c45695278c94435e2b95b98f2f172445155e8a56390d10a2e54b155bbfc7a85caf5177e856d7421d42851fea97283fd0aa90ff469265bab61abf)
(br 173
(k 7 10 0x17e888fd3c487be56f531ca4a57ae70bf2e50e24254bd4fd2f511618ad49456bc456c34435e2b95bcbc4e5fa2fdca88846ab454ade1a2dc728c75293d4345fa15526317e938a84c95b4116e56d5642ff)
(k 7 12 0x5996a3f5723c56f2f05b9e345b08c7aec5c5093a78b9c4365e456b23c55590bfc2fcb91e2b79790d3945cbf62e7388a9eaf10a12b5152a5ca7ada42fe2a90d55fe6317e172bf4384f739312631f4445fc34426ab217f90f18c4b15c2761a3c64a4f5bd4c7a9fa86878c95f222a9797efd8ba22c3)))
(br 173
(k 6 11 0x2fcb52e4568fd4554abd05fb963eff0b52fcbd2e65e426522e6428724c8aa523963a139a0b963e2ba3c49da0bd642b722a3d6523e63a2f63e4145496a4bd1f4ebd642c3)
(k 7 11 0x17e45d1547d1a5e92c5c9e28b9fe17a5a9c490a543de0a45dfab9a9a1c23a9095d1fa9adc52478ae65e1e3173fc8a9fa78cbe3e2d5ee7b0f525efda3888cbdeec325e39529848e58a82f5872f7b85e9528b97c7e9e23d4ad94afd276b)))
(br 173
(br 61
(k 7 11 0x41461bd45898613af55bbe42b4e78496a23a9d61af44bd215c91f4856e4ca123fc4e9274752147add6ae5212425157f8b92c586c71865a9722d5ea5e85fc141f53a5f986f52f5f227a7d42449d3a58b0e1a17221f415b97e7d2643fd7f090f54053a5195e2557eb57284952ab113ab9078a55630d162e51624052557af427ab98287d92a958f23)
(k 7 10 0x50492a1af91e2435257cd4c6397a86a227cb0c8698e4356e2049d1525bc350f2f24a8a9295e9cae721a1630d608852b57a24d8e1eaa92b57e14b153950d5bbfc30d2a2b4438de990a361a55ea1865bc145f9862a4a50fa9d5bbd5f25e939273011325acf41f56e2dd6a9d16a5fd142b57e2727d202995bbfdca10964ab460ac4a32bc4ccfab705f51b0e1b23))
(k 6 8 0x7e9e245e2b311fa2562b291ca3d495405f3270bd31c27ace5ef71e220af159909203271f24a966f1358bf21e7745cc7498bd25e26439a557eb309559b1def23))))))
(br 127
(br 161
(br 140
(k 7 10 0x13ab7304ad424ed0ad9ba02b504fab44fca545adddb17182292c17a8b1295dac70ab848f7458c15a89715a60c245b949569822e54a8b16e1f47160ad65a27cab2943dcb1a4ab5da2949f09b58b062abd)
(br 122
(k 6 8 0x15a6096e2dcbf39460b1ca996c3c3b96e2ac55952a309552b058e2fc52942b7728bf15222d4ab70a53eb05f315)
(br 128
(k 6 9 0x22ab91174d62ab504dcb44f53f3545c51b956a4545abdd7b1112d22f3d5a97a4548b87d8aa8dca2751722a91b960ab7)
(k 7 11 0x84af4514955ea0b490bd5696a1fa95828892543f516b98acd422a9f3d90520ac127b1545c5c142bf0f6b97e85fa2c9b053517095f9ed5a22a5c909569ec529055ca2d6ee51fa16ee53b62e31cb525a99a2e5aaf40e2ad5f8715ab96222a46396ea527a24e2e27cb77693d45af42d436bb66a8b88d02ba15dab772a845a85291a8b8b8438f6a5639ca10e5fa2d7ab927a768499dac72f5fa22f3360a562b31))))
(br 145
(br 96
(k 6 9 0x4153108aae49d6389b4557b1916a519157cbd42c4ad4987712aad12ab14b89d5b89d2b47d2554625ead5d91508d2c6ae3e65e0f9979852b330e228ab15e8a343cf94ac25370d)
(br 91
(k 6 9 0x1324f0d6a309935976871f22d509729ec4e95a06b7a9f4b55488487d2e50f2f39d7a2b450ad49972d34454f5548f57c8bf17245d433d3d4809ea7d2b5ca1dc5d9f3172d57b39)
(k 7 10 0xe54c41529b5a8a95fbd42fcb935854afcb512ac74d82e4bf728e55ac045f9213956af50ed63c6672a31da729ea3b6323d4a92125d909559092326f4daf484b943a95b3d933518634cd56254bd4d83a8be72a5c9b5dc365ead)))
(br 153
(br 134
(br 96
(k 6 8 0x24c4a9153ea8c5193e5b0b7498ad2c52e31d466b16e2fd3e4bc9511a4fafd5a2544ac55468b14628cb1268ad22ab122aa3388615ac5899c8786f1f261aacbca34aa6c26d622c446a2d5abb)
(br 91
(k 6 11 0x9a90a2edca6d0549ac5490a8b2eea652d3d486ca1e45490a8b4f8a327c214e25ca2c4f95545d6e5e890a92157a1f53af90855196254897aa43ca7d7b15)
(k 7 11 0x71254c92fc8aae41928b2ac45a7d122acbb29a9fcec4d976751924a51a9694d56eaa192712e6d28b4bab45f92f5e890a5f5b0bb2f8eb3726ab956c4428d5a22d7e5d8559948926c4f94cad096aad12149555f2714d93f56cbc4d95abf5e846926ad11a15a8b97aac9fa628aa8d72fd)))
(br 122
(k 5 8 0x54a6cab97c3c2a58e395215f84ec8b9cc856a7e95d48451be58315)
(k 7 11 0x2f4e584ab47694ab71cb1126a4d4e5a68bd4b8bd3951752bf49694945d357eb047e8a56084593ea522e72a8413597a7a90a9516b95bc543b62e117468bf76a8cb78a85fb95157e85ca94b52b427d535faf45f822cbebf56b962331046afcb926ab58a8e50fa5c9425a89327d7b155b85193d4fc545baf451844a34b513ebd5fb962301)))
(br 157
(br 136
(k 7 10 0x394ad2e42fd7a72d6c6095a41572adc345ec0498a02990bf5485d96e8911a3dae54a568e5294ad17e56a35462f45297a7d0a55b9825ea246097abf13d1dab53f1717207146b9454ae66228cb7a7cbd8c896cc41f49b09abf4fc5602b5)
(br 126
(k 6 11 0x9e8b4a8c77bcc415651b1c4aaf663152621728d2b42b51a9594896a2a7f24cbb1f69f0d0f64d97621a6f105bd99c569ed1612a3e9727b638c14f88b5b9db1f27a60a2a2545685360a8e1b17)
(br 96
(k 6 10 0x2f663150c73e89d8285b6425ca2c9695a9f5a8b2a2e5ac852f03ead536b15ec648fa323e62a2ec8fa2a4b8f756ebb2f12a568fb3990bd48a8959085ccb44b977211465c92b1509590a2b5d45a2f0d)
(br 151
(k 7 10 0xb52e4af1543463c644788ac34e53d8a10f67d23290a3d6a1427b10d54a3dda14a7d2247aa1b5b2b62d49d8f9c4ada3eb945adc7a845bd45dbb476af63225a2eebaada2c5d94d878bb9fbb61aad0adbd6424863e99)
(k 7 11 0x17b1917a3d51952941768fa5ac5410638ad445bb6323b61a8fc84106a53e482d26428a851c55178087688396c5c5885aa2e8d3b5471598813e7b5f962b78f84e94a8b1ea9f17ebd13e0e21c5ea8b908ed5eab41f4a590917408b52b4f54f87d0faed63a8e3339)))))
(br 151
(br 140
(k 7 11 0x9d09d2958212d60a94b55c86d23ef514aed568c11829d13fa4ab4b986a2c529da5a8ed568bf2d4c12b66a0eaad86a7c4e8fa7684e8b952a2d82c704d8d7539b9153889aa2d0912e1c5162956eeda485286d56a2d72bd)
(k 7 13 0x5a982f516a285da0fd304bd26a24712e4788da954593f05b9ae9e8b182c77ac54a487a9728b1727ab04992b6422b49927c2e56e4c95a8b0ad849edcb1f0c19095b304f9a4856d6c1bc872dcd62a4b909ead5d856a5d1504fc1b063f4f458485153e912b72b5da2f409a9b5e88b4ab0425ce519260a549e47d5b4f84ac7c469935b45ab6130d))
(br 139
(k 6 9 0x4556e60ae460ab5011355689f172a30d63dadd4a4b583190b94f4f6045a246b5ba745f92aad15a5ca2a7c89560a8e1afd)
(k 7 12 0x60c249cc845356e608ed7ec546085ab04b28ed2d6a6b75e8c14fc64729152f426c9f22eae2b55325ab93dc842c49f84c358231c738bd2fd3ee513e2aca69829f84c3484d4c09556c261a425ca7b7e852a0c729ec20d6a768ed868a12b5ca9f2a622b390a5449193895a5cd36422b4b97294d86a2d6f1f)))))))
(br 123
(br 136
(br 94
(k 7 11 0x734f87155ab41bd562ad86b9038a7d6a27c7b76838a6d861ed1d91885042d14e29b11642aae671905593f35999356189b27c3daac55a3d6b0109b038cfd369f252639ee5e0ae9b6192f18e9f12e4d982c30b99f88556aae660ad4fa944d8ab5691f3f15ac117e4d8ab5552d569ee7626c31d2f30d363d8854bcc312e7b55cfe4725)
(k 7 12 0xa52d41ec6d2153b478e655ab413f2556855c04808ab5cc744798643847ae557255a85fc95da0dab513ead9aaa42d65e4952f3d93554d3e1ecad0adae9522b66ab555acc30ca511e55972b51562ac78ced3ead92c842e5fa7684c51976a249dae54ac7))
(br 126
(k 7 14 0x1054fcac558c12f656f918e608c12f5f32f0bd2b64a7a8b309d25c55a1602bd3e666039b055a9f2ae571d1535982f4c14d95b4b4d484cac2f439ab613534ed3e1124295ac92a6b31254265ea9a76c709549612bd5582e4da3d982c72f5871f18e5e8c75c8bd1255294e5cb1e5e1313d676c72f4b961901494574857ab1cf90a519c4492552cbd8e14aad4957a25ea55ccad570f)
(br 130
(br 96
(k 6 10 0x52d8e9da54b904fc7d235982d4c3a1a76422432f47d8ef50b92756648d8f191720db2f0db3b06d4ac8d8f250994754e0e2c72e47c96295498954644e8b5369418ebd463c953f2b)
(k 7 11 0x55cac6196616a59c7d2b3d1861c4955a94959bd418e5ccfcbf9192395855a54b91865a98e274c759bd44f966638c75cc665ea30957889d9ec91a8c8513b48cf648d3b4ac3dcfcda9563897cac1f5473b0b33d9f251c8d4a2569f13e27e6d48d2a4bd2359aad6a31c48d46952cd7325))
(br 132
(k 7 10 0x2cc9aa462ad67250c32cc29695cbd1e9f92b045a89959bb43e65e26b1912324cfa2d52b2560af44ad8212ebd2ce5e49449652b304d39a52bd91847447c95832b23e23ac195d4c60a8a4ae521ec8ca4ac147cbd3e2d45aacc4666abd09748d7a4bd2359c9556ad)
(k 7 10 0x48c619666394748c478b355cd56a5ec94090cad56b5152c37a85598ec31525e98e296572f0b5254775498f239289b1255e9ec3d52a2e55223b255ea4c5c897a4264bd52a26719232ed14a91c957aab5685ec9424a9b5e95b1d0c325ea563bd5830f)))))
(br 135
(br 126
(br 95
(k 5 9 0xbd4a4c72e50d21c24d5a24c7b50c5c08f95a54f950b0c2e5162647ca8656b7)
(br 130
(k 5 9 0x256c70a57288d2942051a4a88b52ce45b87d1bd1f22f6f52d2656b90b94a897a958f25)
(br 151
(br 149
(k 7 12 0x854951508b5b9f415a52af4f92d9864d82f4b94a9bc9924a3c95d576f1725784e9728b1f2274a28f5b8671ca639722e52b6f559ac29516408c32e50a31c52ae51a434c72e4fa18ef519246c3472ae4ba204f939431cb952d744c50d5b9861cb315ca1445903153c852aac4cb049aa2a60b0d2aa71725290d494babb)
(k 6 7 0x3e445b9429536c71ca45852a6d8f4305eaad2a54c52b1d37250a729333448c12f48ab253613b37a555b0d0af2b6ab29d8ef5))
(k 7 10 0x2ec5eaac8bae444972b70b9618c7928a72e4bb8bd0c304b973863a6b250675eccc0f933ccd7a4d5732b5582acbf3316f3b51f2b618ab22ac130cb92827c88faad8626b2573892a2e2f430e730cc21ecc38688d1ece70b93db0e3e8b863a0286af4639eac1186b98aceeb295))))
(br 122
(br 91
(k 7 11 0xbb9f883528bb60d4c91854e566b9789d9b57e25e9dcdc52a475390aa42848ea9e5e8289b8a755cb54a17e97a43534dc82cacfa2872125622c4c8fa77a1c14a996d9595345cbd3af90ad27525908ad5f845d0c45dbc2748f959ac274f64388ea829d45d6c3e41ad0aa595a9e5ee509d88b56afd05a684eb0c54bb422e764d48595a9e5f0d)
(k 7 12 0x549caab11561cac368a55589539646156a905bd4b2b12ae555ad426d527c8f6bf0a74a9ca26d52c397a642ae46434aca1aab64891aac0a5a9a2d56bb9097e1ca869ec4a9237290d64aae5ead272294a7828a74a97e14e4aa742049553c364612a47b1c434c73d863cccb543a6c26c8b43a9e5e12ab509d40897a1497a758e06f95a3c3e93a5261b2f4aa9d86c1))
(k 7 10 0x256b90c14ac941161b6569d5bc3456a328685b956ad44886ab64612a0f6b112aa563c942569d5bc360aed0bf7289996a828b52a57ee5889231ecbf1231434e9edcb055bc0417e4d51597b945e895a9dcb3117a5f8409161f4ef4382c042165e1339acbc53657054ec356e0fa25ebd4d94e24c9b30c30c9395936a74a85b94f0520a4d65e854ec3582f9)))
(br 143
(br 126
(br 130
(k 5 6 0xc12dd250a713240acd829512a2dca5728a516e9d25566b9)
(br 74
(k 6 9 0x49676b32ac0e6c129ca5ace2e84d0c9a8c349459c5e7630d254a42f53e17c6f59c5e967b0bd4d8c319d56256c15383999ca594b8493c436b3155982ae930901ec5d5e95b59a5c352f2f)
(k 7 10 0x2cc5997317172bd1725bb942e4f629d295bc342949d5b88d22ea516ee53ccf429572305161865ba74b92b61a14abb116b7728b91564bab49b5e86f099284ba454f2672929a9ca3254b86a5c3e8a52b51629d33425124c93d672f)))
(k 6 8 0x4a9622ec5392ec997ab41ac59ac55a52adc4ac044a8b392925202b5166b988829e329d1024ea5459ae5820fab515678972a516649d2b52e9a166730e5484fa7ba1a756f05))
(br 139
(br 126
(k 7 12 0xbb0ad788955ccec4f4e678860a9c37accca29ca324cc12945292ab35c8c930451acd5b4b07b5c8c92f62a26a9d25567010b329e5e30cb329d2a22ac9518bd14e51ae464ab42f8de4face970d12a172a1abe7a304b98282b4de57aec1e26f529f28a8b9454c1182f927a9e5f2b)
(k 6 10 0x146978a364976ad09dae50d51a22051acd72a5928952e429d3b1949583051462c4a52f64a17a52c9582f903dae5ca5a8e50e52cd72a3928829469ead62301))
(k 6 9 0x3b966b72949524a12664c952aad05297b258a829d3ab786be41464dcfc2667eb35a97a1fc4c96e2bd47372e5ca4444eade1b01)))))))
(br 97
(br 123
(br 157
(br 131
(k 7 10 0x172ed0952e61efd0ed5f9e32525278bd408ea1516b987838ca5254056a4a4b95faf425d8a12abd9490f23a91c153a315e2f9050972fd172ed09b54bd61e3d5921254aac427eba4e48545ae60a172ed3d5e2c7)
(br 136
(k 7 11 0x2f460a54097254f6b54088b25e971ed56c51510ab4ac14fd42982b90957e8b53166a254ed6393731c2158aab72cc4638a9768f125a78c858a12b3526e9687b78c856a2ac4dd36b50975a952bf72860cdd2d07b1563da6e7e26cab1ed7f235ec9462832aa4815a822c912d5567b5e825ca98797e1ed6a8112333d322254643d2f3daadcb01)
(k 7 11 0x474a30ab5ea3efd04ba8cc190a46484f91465cb1e4a1932f18e284950855092af955972fd0954e84aa9d8e5cb063f05121102e57a8234f69b1f2a112eb90f6559524d54231c49b9573310975e8b972c0427e4ba74ab548a70cea963bd5fa3f431dcb31105639cab904754e817283da5ea763bd5830f)))
(br 145
(br 85
(k 7 10 0xa94c5090f596c145998e72c044152a1dc8fa7e67acd6a6287ac3dcb251527298e2559e0ee4ac141dd2b255fa8c264955a81dd2b2554a424f4ed638c525462c6462c9433d323dc05ca3143397f1909517e4b92a659fc9429e324f60212b5d12f3f929ed7b11)
(br 77
(k 7 11 0xe52f454a64425195eb045e98a4c8b3608e5518e52cc88a0ebda2a045aa0e3b4b53954609f994b592af487a32e560ca42f4a933c43d7a7c93c67ace0e414f90658caf4b360a74494f55491141d66f1095608a9768c17297ac7)
(k 7 11 0x5ccfc82b1c729ea2329ea74b982acc54a0e29c7290f41deaa91ea729074e94b5aacd3213ab317aa7608cf15240afc204b95f9dd466b13a20e9d20e53946c57c9292649d2c45fa8dca40495097929074aac4a991960a9c8ca0e9d5e87f17a254a15a85fa54e74509588ca460a0e9d13a24a995abc5664649504bd3980c153a20f054aacc5e92512b3d4660aa72b62fa8d8e7b)))
(br 131
(k 6 9 0xa92d4bf24af11295057e13abd0b9929eaa9878bd13a25d6a6393913a855ebb6322cd211464e9f2c5242f50b58ca4aed78a2c8c90f4653a2fc5ec3c7697b199498e444c5242f53b5e29b)
(br 136
(k 7 11 0x3c52f1e25fa8c5c85a952f10bd4fc650a2d4f14c878afd468b17a4c45ec6652484428a354b966e6382a4b392ad490b15e29b080ad480b94c54c8c526e7892e3959f254c498c650a25d3117a4056ab3172cf338c52548933d46ab)
(k 7 12 0x648e54d4c996cbd1d1ea4fcb533cc73964b0f2024858a3e448496acd56b592c243e63a18f1916b2584a8c4d49b8c8a592a4dc956a31c4657a63a6e1ec12a67286492d17e7155ace6a8e94954cf92545fc941932f2fd670184953080a62652fcf554a2c4c6529b032a5d7a72ae4729f25f9367aaae1efd)))))
(br 131
(br 149
(br 99
(k 7 10 0x6f43d72126b9b5c1451b242a447ac61e12ab111622d1a27cf24e53ab98289512aa964bb4498de21aa32a5921da11a9549ac61ef50935c8b97e851aa44792549ac5ea146a924ab11521e53e51ae5daf1)
(br 81
(k 7 11 0xed1da3b5728689d23c1449d3e07793a7ebec919e1269f33c2a59e4fc9ebef148c49d0d628a927e15d26952e4c97e88296ab94345087d92a1a5caa44a50d506660f3252e50d938a0ca482ae464c367e22b294361295768c91721d48554bb49e840c94fa2e5dab508b92b15e2bf)
(br 69
(k 7 11 0x1053c422aa12a4b976851d428f434b97e854bb4c52227684c97e8eb578afc4853a1525bbf65213ab72a61a16a5f04c89f475aafde2e71e21525a97d1f33dce555412e45b8e2a0bb4284b9768ed5a98af15fccc4e8f55a8f5549051535a952f5a484cad4a122267aa64a11eed1ea27438ca5dab52a52a4350520a445254553923d2aed12a4bd7e82bf5730f)
(k 7 10 0x20a6f04952aed648478c14fc944f53a86a5476ae60a23c82a7de35f0b9a0a0a27de21fa76adc9fa98a93c44352af913e54bb6bebf1f23f4ed5e8b12f47aa4aa94d8bd2a42c57a54ae5262741626b4aa3c509624090d20a415729d4a89554a4ce70f))))
(br 157
(br 99
(k 7 12 0x2f40ca831c4a193c142a4a3147156488a92e47526b187bd428c9290a8aac6321518692a8aac44ea2ab982851aa5922929cc14a91492551e4344bd24a4a2ab921a8aa54f6b187bb4126b92a52a2a450a8d9211f4aacca127a8fa4a4967210b1d0f71fa4ae60afd0935c8214d651aa42e926b97e851aa449526b17a8b9146a908f2161a5c9054545191f253eac5daf1)
(br 81
(k 6 11 0x929ea812e42748abc5ea3c4e77e8fd102e79fc5c234c973894b245cc64e78a9192aa5c9237aafc5f8bf4db241d47d204ce2fd1627d3af19985492aed2a24ebc64f0d1ce3157e315e2f9)
(br 69
(k 7 11 0x39c5a97254bc43b56a0be92aa5e2739ac17d1573a545250d495e225d730521a5c835ad4c54344a52554bb5e2bf12f8c86f2dc7e8992a67a8113d255fa9d7394f33c7ea1a24a5d54cbde21ea76a04b92330d1668a8b52a5ea628b52a5da3161af15fccc5f9724a8957a9532e57a23abf415f220ab90d65c842bd57e4aaa61b0f)
(k 7 11 0x58be44daf4498b121abf4daa45e8bf5496c1194ebb44abf4f59984653a999492e61eed10f4abf57a13aed2a24ebc44eaa249c3c274c14a9625fcce1a54c8fc9c4a963337c8599625497a2050d4a98c5995221572434a910a60d652a3b4675f8b3166b98296c589f2254b95e9ee7e97))))
(br 153
(br 77
(k 7 11 0x909dabf4643b52f231f25ec3c246a37a845af5da17a4ac3dfb292428c8ed1f259946f5918f52f4f987a740e24acbd2e3d451bb57e324bf17e9791871216322465bafc768714bac40e242bb4f5a4cbe1f0d12f43dea17a7128ddac7031642bf4598e09d86a14b5246f5a48670b590a2cc741828d3b0d3d4b538891bd42a4b186bb4c512f9f87129b2f90ad64af1)
(br 69
(br 181
(k 6 9 0x454f52ccbd09d739291735987a548c892be5cf3d22a214978c85cc35e23d52531cbd07ad25530d8787eacc3f53abd73cbc7aa4a3d4fd1425a92aed5985cbf57a3d4ed17262bc61abf)
(k 7 11 0x125172bd31d0d97c3ca38bfa99252e4b2aba7197c642d5154957e7c8a927eb5316225648321a3d5fabf8b90d5247e886a14b78aae487c965ef101f4b378ad4bd92862bc62a4f480c545ec95fae704a5fa76d057e13e67a8c0deb76284fddccf1bd6b211ea8a8b7868851c45d4bcbc4950a3d4fd8b83ead451b1642bf788fd0c54f62a12aa97ec5c4a98af92f5cf5b))
(k 5 8 0x9f1da27d9227de24be467384056a811da205eaa95fa8c2c5e2c7)))
(k 6 11 0x9d2a42361a48a82a305fa4c1626f3c61a7cd6e4e12e951054ebe4bd878930f158d6d8e7b19e3e4bd4347ca1a4f8791f43d8e9b))))
(br 135
(br 149
(br 126
(br 74
(k 7 12 0x55c399174315645cbc116a19aa228f1525c9562e4ab479b45c956116a147c5455855a2e861caa71fd052fed613b3547be43c839a4e794e863a9c3c95cb78ed4d6869d5587942416f1766b315354e9d1568b50816526a6a2c45aac508f29d5c9ec14b639e54ec1)
(k 7 12 0xf517a29d832509d3b4b794ae42ac19cda3eaa411a8b5488b4eae4d6284b9305760e55c9ea86d345e91a2f4a942885235cb3117a548c79f8f3150f2c153cbc22ac72de5d96e5393af9508469424eb1ce55cc142f5564348ac955208539916a9508a111a45aa572bf))
(k 7 10 0x2ac9d3942ae2260a54b90e55bc3445a7e2e622394729533f4556eed131868a919e8b0dac514231c6d5cbb64a3b422ca992972b50ab45b1622f11ca484bf26e8693b056290d60be49889db785aa2d9e394a9539233945a88b55b3c54d2a72a7e2c4e58aa3e4a48cf91cb37292262e5978f99ca74a6c356e29ca6858dbe5a8f1365392d534fe5dcdc3e962c725f0d08b2da5b672955aa7582f5))
(br 157
(br 126
(k 7 12 0x5e9cab909314dcb3140498842c35372f0e55cc145c95250cb6222a712e50ae4f618227f6d584f6b9126548cf7c8ab2a5ca2e74b9acc472a6b012c255845cbd530d3288d4145493a1bd5615c7b24d8f3107b55c043da5f0d4da542adca31cb72a452531869315258ea79789d11b0d0f6c712637932a926a8aaad2af5)
(br 96
(k 6 10 0x954161af91ca4a88e8faa7409172544a962f94789910aa71cab10634b89758a561a25e8529a86a544a92609386a3a852552eb1638831168bad42c58e22c9567a5d3af5)
(k 7 11 0x21af11cb010b52ac55a1ab5b3d16242cf4088b2a445c3592f51e22044596a53532ab80c4414d4ec35e2214b527e9d7a90d06d7aa1a99082a247178a0223286bc5729d458f1112ed10a4e88336912f5548a6a744eae45a9325492f4ec045496a4ebd5cab7)))
(br 145
(k 7 11 0xed152f140424b0d7882ee5f0d063a6c8955b9602055cb6927284d94f4986ccc1e33f4b55212aab72c95ea99026d3b0d789ea176c520a629ea4e47aa024f4da75f229cb527e4e976f55487b09e9b72adc3950d7c84aa742554e5dc35eac1)
(br 91
(k 6 9 0xfd13a7e8b913a3c5372f1325cafd170d086bc4fd3288b5f8ed44aa43051630536e510d4e9ca264a12758af9)
(k 7 12 0x2fd52f11e27c8e508b9f878a1a8b67cbdea991165d898b94f90a11cab9b0a1d2f1172d897ae5162746b26b4355a54ca2ec4a9caab12e2552f42855cbccea97a82f6862a4ce87143558e24ca5492a025e8cf2933522ac986cbd3604fde28699d362e42e6869897c3d47533a5c4d61a21572cf45aa44a84fccf4299d5233cb9729154c57aab5fbf45c82565f0d4d84ac35f210263cbcb51ca4a98eb12edeac1)))))
(br 145
(k 6 10 0x99176b725e67a8c608a32c4c52f64a1473f86be4314e543472aed321cabb5b88bad44252b0d11a9e88aa66a99ba1a13d3a0f6bf5cb954701)
(br 139
(k 7 10 0x1828b1e23e50241582bb19e8aa4a183358285ab3d394560221a95275f2a30b321a9528516102a7285764d467a04c913b3d26a304cf409925351bf42230513af93f51e0f992a227ea3cfe182f922305142fd5dcac1155fa8e0226a4acf451ae48ac05fb33)
(k 7 12 0x72a641165fb9666b70812ad8a8689560880b9499b156ef924e274599cab96088b5b8b72225bc9c8884cc356ebb95c1403caac9b59d2c2b27b4a89d2e60b3f4b832acc9b0ca5bcfd162c68b415762dc4a8b93fc9c3956397a0abb9582ed4225d2aab05c92aab4b9774326a2cc59a5ea72f17645ade66fd))))))
(br 93
(br 145
(br 127
(br 96
(k 6 10 0x25ea762c3428ca711a3788d1bce253ab61a25cbf29deaf9292989ea26c8d45c5251a979f49088da4a661ae511907146c35360b14be1a72a341f61a8c9099ba5d5a2429716ee70f2112634bcbd4ebd)
(br 91
(k 7 13 0x4cc358a4355af91015a95aa90993e93d5088756b942d50e5381c50eb54daf445d052867a2a4a1968fa2843eaa5ea1eaa95a95a26c1b67aa114a26d6a509f4ad72843a9c2a6874dad57b390f24c850bd47aad55214eab136b5232848a73c96b5314e4db9d7a284ad15a3c90641542992d5cb4d)
(br 86
(k 6 11 0x96bd453be48caf498b9406396a64216930925aa786843d2d4394546c35522666710d4654f3f05592e4dccca786cb4558634b86b5352d5151b095e8559324b96746c35cb2f)
(k 7 10 0x80c14ed1054250163b1495aaa62a7a112a7cb53d80b94224711f26b1ca4fd025f04dc052d318319367963a9d8b0d18a3b5522570523280a56c5172ed6385cbb44c9094689911aa763b161a17c768fa225014c9ac84cadca11a63c1440552b5052b1e324ad72ed13f54bd41f4bf26e027a8b995b9672a3))))
(br 115
(k 7 12 0xa916e1669929cc504bcfd6228cb159c955b0d0e55084761eb714ec162872c5d093c55a2f428de2ad18a5ec542846556c264a2b49698a991094b55aa704ccfc9f92f4fccb0901d9c428ce24c9d69223e71accb55b2586be45998a5e86797f5d4f4bd7284f56aa30995aacc27f1d16f3d5aaa4bd12f4f5325b88d07daea7a8151b966e27b1728ce55c8a90ca992f42456e4cb161b01)
(k 7 11 0x56c949795b0d24a0ed639532524b0d4c848c356e25f250218b70da7ba8ac64b0d56bc44060a4758a3161a20286af45e9538e89986b156e4745e89929d8b0d608ab29c555572d2a6989e31d12d2b7092aa9910aa797c355af9036a64a7568b7548ad15eb77883bb061af5)))
(br 149
(br 127
(br 81
(k 7 11 0x11910590846afe670d02661a7693f394fb05909052d4ab304f984cbc3b40e2a17cb95058b876bbc5285ca95dac78cce43e5e229c969c5420e2f95f9332644c8c19b972bf86bf4468a5315e242462a65562b4c50fae55f846cb481172a915a62b956b11)
(br 73
(k 6 8 0x2fd050e5314f23960ab717e87a422c632284b982ce4569723951e22eb982bf4394f11ca799097e31445ae60b11)
(br 153
(k 6 8 0x968b59e89b2ad7f1122211a44aadfa588629cb111364c844b9556fd136c15fdac6292122dce22c9b5a94221a88cf488c8556b7)
(k 7 11 0x1fc484fe53b9c4cafc26c3da657f6f25e458713d8a1484fe26c8b0f25ac856e2947ca64569ec3c87990adc2f4f2c153c3c142b7968990f2b7448b52847e8992869b4b2fc2b69b0f3d917424629ea7ec3df2234e7162bf608a117e710f2a713286899848f14162211772c14bf7e8ad5049929e9a8921a5b92d3c4bf568ad2845088d56afdfaf913253b06c673))))
(br 119
(k 7 10 0x2b5ce0a392ab4c57884cc9311ac162b9c62bc62af90e72ae4a5b8a09f2ab39c738a53ca4e42182286ab5696e631437a8a592a4d630f18a22b2f4681ee96b71153e56e67c9463851c54cf9bcbd4208151adc0fa8151b3d6a1254bd42e50cf92ad444512bd1f2475123e64a25a89888bd2228d50e5ec528650e5e4bd43588731127b1194b5124b5f27751ab55709)
(br 135
(br 73
(k 6 9 0xed30476c947a9252b5e218a71494b93cc844355a2b5f2116ad7685095a45573177eafc2b5f276943495eab10c79b8f5434be1eccf304a5928739db11116fd3057305)
(br 153
(k 4 5 0xcf18292ac46787355d0c3e562b7)
(br 161
(k 7 12 0xf13b42a6ab7a8296a6ab76911264a52b4ed78c84789ea2e43dbc5da7916e0f667d4d020fd5098af95583f5427b265e21fa76a2d73051da2b5f215f153e62e3f5ce13256bc4f53f47acc4789fb1515af95588abb4f518a5697af95b9cc769fa152f517efd0c5848b74c8a52f4c53f4ad53be55629c44a944695252bf47aa4a990ab9097e58ab5e263)
(k 7 11 0x5cbf43e97e96bb4f505cbf6225ba24568a4a84ad1c5fa24250ab4f5242c55bbe44c8f53e55a1497ca84bf7e8cf14ee7608a1434f51057ed247e8cf769ea7129c242a55599f253d84c95af126af90992b54a67bb4579824269286a4afd97850bf49abe47cac47a8f57cc856e63))))
(k 7 10 0x12659ab4629e24be1a24ae521ac518ac12664961a495e2ad8bbe40f6a718a86a662229cb9608ab4356e29c5ca9424d4a7c9272d56699112628a729572c18bc145284694a5bcce3e264a714e2bca72e6c659c5e5e14a8925e578b1d263ea114a72966b982886a64889320e2a1ab4b949c5d7efd))))
(br 127
(br 136
(k 7 11 0x1357eae497a425fb145a85aa2cc7789cf3d17e2fca311a892b5526397a15ab5146e711a1468d6288b56afdcb3118e8b89e93426e7b3f45d6a09996b1d8a25b2f5e92d14628ca644b9c6296a2251abf72c042b4c53957e0e560afd1a2b4ab15abf089558c52f52f2f1123152e60a365b0d)
(br 126
(k 6 10 0x3d5151165e9ca2849eab5f31f0ad17221d5a8b2f4ab968b718254e5a45821d5a42d251b2f8792f1525ca344c553530b99784d20cb946a2d7f0d115294c17aa7a518a12a467a8d7f17)
(br 96
(k 6 8 0x96ab447df2c53947284bbbd8a394bd98c543e5de878e55fbd44597a08d5698c32af65e1e44d95b2f878ab93623546e508d56a2d7f0d)
(br 91
(k 6 9 0x11718a2d4c59ec541cacf84850b94c57c8bd28420ddec58ac7c8ba2b3117a25abd1cee58fa2e1ce5aa8c394a996844aad7b2f045b9d4a5e96b3d8ac043165e096a257a6292d56cbd570d)
(k 7 11 0x25a9712eef394f962c7c5a85acb45a94d73b963f0117f0d09f98e779f21f48d72c062a0eac72ac8aafe1a27a5fb941deb522e8d1de7d338509f4809ea2fe2e8d72c5672a307cb962e12d5e897779f2225cb1f063328ef3a93f22d5629222eaaa990f2d87831916b95fc365ead)))))
(br 135
(br 91
(k 6 9 0x15afd3c5012023f4f14c55af90a921a8b78841b15311070d7c90d24a86bbc2634d62a1af93cd2c22de22f64a14aa93e455af6024045358a769e410f3f5698af186cbc14a56bc5de7c88abb61ab1)
(k 7 12 0x4042fcf592a645e97efd05ec95622a4bd43ab45e9022c61ac10f9608990fd3062e932ac7a90d116a97eb3d7e5318e7c8f22b56217efd3e59e3e45e9f2871f2b1738931fa4c8f56095a871fa3049918e937aafc24d5ab18bd0c22cc778856bc4fd928c11553792d524a79aab456bc4aa842a245ebe4cf3069217b499abf456bb61a0f962a1a9917a86bf6032f))
(br 119
(k 7 10 0x18ae70a3738e75156f0105696b25678b52f4c12b5ce1f3532056e2d440adc2b68a94b9e5f09097ab4568b160c64f167862bc56f0d16a739e228c62be67252480ad480a1b1918a86bc439542568ad315f280b9e5f17)
(k 7 11 0x39532156bd5bc0428455b156e2aa2de4aad848b780be47c9ca11256af4559e2f914e5cb9440972b3978a9af41957a56cd42e65ee53e50e08b54cd450b957efd13d314ad7c8a52fc72a644f56a08946a7b2f728e55fa8e0217ea110e78ab44686752ae45c96613d46a84bd8a8674bca315f3d52c05fb17))))))
(br 89
(br 145
(br 123
(br 131
(k 7 12 0xed1f2af2fc78a1c4c9cacf1e27695e4a476b1d7e23f293c50e07150a75293c59e9b0f1928954957e1da9d2d4f1254b917278c959f2b13a4a85a9fcaf4a4f164813da5a73012553305132e509564bb58e12aed2d45e8ed39d147a8a10e69576ca42649576b1d7e7b)
(br 136
(k 6 9 0x12f2f33c5a8bd414b5978e52b4bd2d63a9b13d4965e8e872a44b523b2556aac31d4a5697a728bd15a4aafdda2ad273c56a394408e6639575d3c64a7b)
(k 7 12 0x63c945ac74274f617292ad63aa30f6405564f501638971ecab15697832a94ed3db1e4a18e992d48ca565092eed04ebd4f69594e4addb390f63c59f25518f529d2512a4e972b560c147696a4c8b52f64a16a4d57b1916a464b55ec958225c7312a4e8e67b2ac5a9924999e55cac4e95610e55cd66f190e6284b5948912fccf55c955b09)))
(br 131
(br 99
(k 6 9 0x3d9629507f24b1f3d8af499014ec14495e2a50a11f6921f64a17e9b20a5f9ee02e50de2c46f2bcbf498bf4242563e57bc4f6ed)
(br 147
(k 6 9 0x1092bc5e9bc3d4feb71cacf20a41460a561a17e5ad25ea78a026b1292c51d7a858bd61a2e5ca11d12b3d435825e9bdf33b0bd0b937a4d5e395092d4fe7b)
(br 153
(k 7 10 0xbf13a86a5c2750d378c149abc274f1678e71bc93578e74b96c505da738bd7c8bf0f5434f12c506cf518b121a21a6f5ebe4e74bcec324bf0f2f53c59e1f2bd17a3d582874b82fe4a2d52aed08af50955ebe55e9b)
(k 7 11 0x1daf13d9fc3c5363b4f195b3c4e97215ac92564db3de20de992d4388b521a78a652a9b908294b5678ed4352af109d33d463b4e7090f54dc86aeaf0814357e0f2f13f8ed20420dda9d1053d53af1678b91f273c84929ca76a1b094b8cf24c5c9ec255f216a81275ea86973211ca255da17af939c9386c2456893929724144cbd4ed67bc55f4b))))
(br 115
(k 6 9 0x2f55a972bca3051c952a4955af142472886abd5a04b64b0d4bab57a1095e93d8aa5449612ad60be413ab539472c35325b85a9cb371cab9084b252b0d2754701)
(k 7 11 0x17ac18abe4638b512d5a9eac931d325b8b9274b551c0415a4aa5d623d96e2f4519d4519273da546098ee5888e512ebd2b22647b2de96182454f695b0994519ca2c57a28d2a9b099a5d6225e9651ab64a1ec9b0953db1c63aac296f960860a6d0e55a5e5f0d))))
(br 123
(br 103
(k 6 8 0x4e478c942d5324d4ab324b556849a5255ab64b0923a16a5cc7451de325a58ad23a712542d5419483dad4ed78c957f07)
(k 7 10 0x4957ead20ac11e2324f157882bc57f07105608a4b25fa4160e414fd9b87696b055f85ab045f96b250b951983050f12d91d1e3255fc1e8e9f0bd5a92914a4ab1d92284204b9a5ad440873206964643ec266ec94fcbc2429299e5e496122fd25568424ed22e0b1f1925ca4a26a952f4c984cbdfaab))
(br 131
(br 92
(k 6 12 0x4fd2c4993e5ba2e22c4f9269592863a9493524de1fc24cb727cb73f13a49b1ddb050a09da5b01ed2a52b1ebe6f2bd2609d579ed9e16a579ec5aa8d3ef10e54492a25526e7)
(br 146
(k 7 13 0x1ed8e28cc77694109f51d7c8b8c797d2dfac909f33cafa5a4e86822f6f4a9bc939da254af16f4a9bdfa9363c142b6127289357873938c918e9307f22ccab77e84a902a3039d55415687350a2c49b1ddabf02f4fd4aa0456c355ee70ad255463f8ad5787f12a57cde57a4d8e26445a4c9f0a31ec49976c224dfa27f3d51e0a13ea322dda9513eb513e2bd26ad5f8254a59f6a2a314a99a2c4c94a4aabd9ef1)
(br 74
(k 7 11 0xcf14b67bb44261a18e937e84ceab29434aaa82c776afc28e528691763894a1aa322ac776b243d4fd3b50224293b3d3a49e1a1bcbf0de5fbb48aa4c8ac5d8f0513f265410b137a7eed63845c1445bb57e1fca32fd3e26657afc5f8b137858d44f6c78b8869da10234bb6a22d4ed4ea8c2fc6f99a2c82a7a86abd9ef10f15f8bf33e66414fd454f11328bc355ee7)
(k 6 10 0xe72d4a5a7f051ce9d0ed1da815f8a1738f52860b451fb2919282b1c529ce08957c14f567bc4649e28296a1cae7324b53c55a39cf14161a2fc5f992fd0c7aa992ed1cee5296b516af14169271))))
(k 6 8 0xaf24e8684955ead0955e95ac18bbe4609e2264b713a4ab064e2644f52ac157c145fa3e12a828ab5f85bcf4bf99c7d1625ebd126bf2e45fa7b3320a9ec9d5efd))))
(br 123
(br 136
(br 142
(k 7 10 0x2d4568712e4ad28d6a12eb52642052ea762bbc13253a158ac70b52658ae5155628a78c89dd745ad46022fc9713faaaa23be8a1c6ba9b928c52324fd5daaa144bc955a3145acf51910a5ac044bc94f6bd)
(k 7 10 0xc739429d8aef1257284fe4ac577892a949eb158e7b132394ed4894612b0509963b145ab94d21da62bbc62b9498a3262b1cbd46877cf45a9db194c45e8e54c96b013dd4c1df2d62880b1e0a4b57a464ad728aeb1c6295aef0c556b94555455750a5155d09f3f3daf64b2f))
(br 146
(k 6 11 0xe52d4414828f6ed4aafc16277368f61edda7283d9f30552b1c18f1d80a5a0853db1d7ec50ba8e8bf17ef912a5797ec78287cb1612a317277929728309ecb14bd1d5e8f9049cfd0a48af612ad)
(k 7 10 0xb520a2a4ef7ab242544753db5c060a4f50172b1c3be5a1cb4d1cb2d18f1d80b1480a0a3149683bb1e03054c87710ab9255515a895202c5848202c7314628f94aafe0a9909582bb672a3014f4977c74325def517aed1eb2f87a12ad)))
(br 119
(br 81
(k 5 9 0xc721ac5049b1d8a316221ca4ab1c3da424464e4965ac586a6463972ed1fe11562a3493c7602b5)
(br 91
(k 6 10 0x12529ca096a929cc92892a1b51274e5399154345ec94f34b1322b50d2754e5ac845296a4c86296b1521b4b3ca42af)
(k 7 15 0x43cc74844b880a9d8f2f0196024aaf4b90a52567ec54ba1e5791f6389fa5d0f0f21cd2ac7538b9769ec8881e686c587844b2486a1e486224051127e96c365ec54b95e0969e52f629cb011ca2c4953d8733e496c965f0d12a3163a31480b965f1163a644be1a0f652e4a14f3f4b65f0d4b8a5a42530f549592435255e9ec2149d53892a545eac4874b9554849539d0e1ead)))
(br 127
(br 81
(k 6 8 0x12f4e44aa025c92f62cfc848c72c5da930e55a8e5a0962cf0e50c53965ec73e60218a5c83bb156e7ccbe1b33)
(k 7 11 0x434829ea2561ac9202969012fe1ac5035cfc3893f5460277202f90d61ae02e562a5c80820c05ca21296c7c96c060a29c55446d2666adc3c9a98af986b1c5ea1a729f216297af4e53e453c367e1214abb4e525a729cc72cc4908bf7c8b572bd4848a4aab2d99c361ead2423d84869ae5a08e51caf509b224775ec0453cac27692112774c94f0d9790917e9929df2b7))
(br 91
(k 6 8 0x54d054bc42afc928ad3161af112f4c952264b5495caf515a474ad434808e69d2bd8a256c54c45fc0453c357af9)
(k 7 11 0x954152f0c284afced1255492563a1af13e4f50b53b50d31de27ca027a9ec4950d78a0214d97a544352a495cab17a876a550d6482164aed095578af54bd57e3d4869014e9014bbe58a18b0d097a561af103da564aed21a255114bdcb0163a640ce5cc944a99262c35e22743393a9518a5f8955ab95ea4bc5390f4325a86af44cafdf2ad)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 112 (by decide) [107] [101, 113] (by decide) OMA.W315FirstRed.r_bits112 OMA.W315FirstRed.b_bits112
      OMA.W315FirstRed.closed112 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
