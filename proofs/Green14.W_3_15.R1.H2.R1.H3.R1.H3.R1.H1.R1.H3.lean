import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H1.R1.H3`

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

def rootR117 : Nat := 0x201800000000000000000000000000
def rootB117 : Nat := 0x20000000000000000000000001fe080080000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 108 ∨ x.val = 117 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 < x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([91, 103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 121
(br 94
(br 85
(br 128
(br 104
(k 7 10 0x4698a16b354b4e3131375066a0ef2f27e5a4d4b5389a62758a5d0699948d23e84ad66a1598f8ded310b8492f919a63d0e284ad64a424911a47196a545064a2565a46c96cbd3f07597a3e674d94d127394451a13a5c52b55246256aa2551196c9496ad4e2cd)
(br 159
(k 7 11 0x25a952449aaa434e7a85085aab342a5062547715e4fa0e9e9e88da141ee469f27a919334899c8292aaf4d877152831069118a9315e9b29c944950a46892a158b0923e8984f8be6d07189d74c2234d3226c512d469a644d8a4f9c869bdc9511a629a64f27d0a4144aa0a8d668a09dd528b07b4a8424be7b448a919a71418711ec7b92a4bd1f6699d36b5)
(br 79
(k 6 8 0x12ad31229b24682891889a0bded61ee53e0a410c234a56aa8512a495357b9274bc4449b4f829c4448a912ad3b5941117052d49a5d)
(br 87
(k 6 9 0x8dd1c8dd3c90c7c52cbc20c951c64a34c715ad9c3dc4b4c29599830a0440a5c9d0e295928f744e1277089cb4a394f97c14e28b)
(br 143
(k 7 10 0x46936cd25af71a64d5ee9088d66d549aa4a25e5aa50b51bd36b312e554a5998852aa4b54a9714f25a93d05ee66a7434d2d30a564a7725a8e99a26b3719b412685c92f98ab29526a8ebdc428e2cdaa92d335212a47bb154a27341475152c64698a09f3538cb6268b)
(k 7 12 0x48d271164498a38c4c1dc7caa71193a46282cd41433536549a7538dd3c4d89526cde10a4891ab90de848415aa549992d3dd6a84a244954a46c52cb509a9a6c9e1c437a6d662e4c525448489cd57265226a79c4548e2894590545444e6a46e93411154d49a48d4a25471216aa2965b330e29aa424d4aa86d52c86c24152da9c9489c24ef2f))))))
(br 146
(br 130
(k 7 10 0x121067b092f4fe42d32224894f4bd3f3d89f09f3f42a6c15e81b0885a0a4221429a7e9169ae44fc93a7e9d09b30abd02c527e51c9f0cd49cf249e272f116274ee244a73fb0842e8eaf08190cbc279395793e15d6a4ddef3f4d88da17490f29fd8448a6a9fd4454c9f93c469e71)
(br 136
(k 6 9 0x4b44295a68d047b99a24e9fcb5234aa6c10a7711665a0aa48994724e9f19a7bd3d3f968a1be49f919c44fe4613ead1c425d5a79908adc7c4fcfdeed3)
(k 7 11 0x4b468a82cd283218f95e2b49509b389a32d1a3414fc2c25f2db092f988531264db143cab68215e9b13ead90c5424679629a618a790e248a562a49ca91a2c58992f2bc2b64268a948f95e254568951e4ee7309e57d3e5ec985be44b6265c85f27d5a0ce22c9e3bcbc9f6886124491a5416b234b52ad14d8898c91e65f3112f4fcf2d16283e55315b2f988b92b522909e409e95a783da5424d2e7997b45a709)))
(br 137
(k 7 13 0x969419ac451511b093b49fa2f3d1354b6228aa1215f0b76884917424ed3bc2c7c8af828ed3b9c6922367a9504fdda9e91f4fcaf9ad06228a89aa3612217091173f216af82ae412f9c93927e979c6a28b08b2ed060a14e4f68285112717c85d0c925f4137a1612c50eda08ed4465a3e48fc451a629112e862be44fe5b1138b440c28b2f88abe496a6a17c574698b099787b22e732ba8aa2c46a5e3ead)
(br 143
(k 6 11 0x2b4a512ad145462868a961612238a54ad3162af908d34e7a11b234a8d30ea34cbe610ea12e48b4cbeed29c69a2d5a34c4f6429aa7f415c85888d3cd0425e4225d62d308da0b35a311)
(k 7 11 0x2565e8b1123249a584ad3cc5c334794f95e15a792be42ed28a49cd34a814e853ccf58a32616f91da344978f695a6889254d112ad3314ba242979849128a629e497568979219fcd4ed4290b45c3ccbe2b092be6990b2352334c9fab4d158885244794fd230832e51ad166827e2e93a172d1f24fc8d2b11)))))
(br 105
(br 79
(br 78
(k 5 8 0x4a83d1e54168c9412a85b464af907192c14225ee24e412260a2d52b01)
(k 7 12 0x3e47bc443dcf938a42889f44943ccf62e484b11c4b58a9254c4989e6125249982a5492a2a304b1246769e6122b71f1173cc9622ad24a48c568494acae1224f25125a1ab71f88b444aa4a495da1a32b4c4345073d8884d485a0ab4d12548a92b312472584895216909214a8a4aa34f4fce325829254fc5a92196a5448d119f87b16c73a7c16031b))
(br 87
(k 7 11 0x45495c148aa0a415094acf483a0ac54048888ac2438c144561295959112a515256621224ac164a24a990912667f050999fa56031b1170e24aa17257c838c960a4fc9580a74928958084acd44a89724cf3258484acf258a5c17d314f62e95898a4b170e32b3ca4c4bcc63792618c9356a562a243070a09f42fc25272b04315d0b4892a4e93f0fb2b49c960ab9)
(br 75
(k 7 12 0x49cbda223ad158c25010ad2548acc44255b259791515a68c463e2b44ac9a83c8fe4b2f56c25019b9cc3b5094a9a280a0482a029d20e4165649490a0e13b2192c1492a0e4950995c565e4d50125ea09555064258c563eb9)
(k 7 10 0x45468c25050a0c84f72c62280c7c8f9028d892cbc484b188a031f1f93f4bcae4f08ecdd1b848f78891b8a91111b92c154a20f534ac88a0b3f222d1589fc929a22224ae0aa53450140921425012022964b058d90120292c153a6f))))
(br 130
(br 92
(k 7 10 0x14a2fa0c49842c24c69709d939bc4ad252468984ecee575f37a9c46c929e44e9564e1db07496160de910f276883928792ac9c8088325e4b0b2e87922c48517071224ec94e29f26a90a0e0973d92645cbc12e7b24e5e1c5173589891254379c4a08939c838a4c8b88a344e51549916c5958932449513aa19c4a590753d064bc2c4e440d74de53d3f41b164aaf)
(br 98
(k 6 9 0x1027f24a9d03c8e28113222c9b408cb373f850656819fc2047195a066f4ea9c4e6269287112641c953a0e28b1ec92c8c4fe0292a0e36af)
(br 128
(br 141
(k 6 10 0x771fc6f14f3fa9c0b641a367e20e16af29e4686f09d41cfe4e85a7c29f2737a4251d374bc2bd02324f64f96d1f44d3794b4fa484696b3907f4c96a92c9c4fb367e9b)
(k 7 9 0x97a2c4b9274bcdeb3226a70993286f5a85f24e6f0de7f598399666f113408ca7f53cdc8e8733344ba9429c97a9c4e5a16b1d48c20ce24dc967e29c3893725908b505d2d4a0a24deb324a0aa834c838a0d6a9f0fe1126f598a54fa9e4e9d))
(br 146
(k 7 10 0x9f14e27e367f10246d5e4fc2c5792e24254ea32f4fe6e1226f27caf192328ae40cfe369b1024f95e24481132a72bc9f3f921858852648d985112364ea441ec573f87b3795e814da544d94e5786508b3796a9b29e6e0de9fa6c37a9c91abc7694f4fd0637a469f8d82bc9fac99b2114e5787349c9b5ad453a71)
(k 7 11 0x9727c5286f4e840a949d5789d4f873166811829d06f60cdd4e7f2264193e53a34609452754e2760e3066e9b13a14e57ce45a94e57a136140891a3629cf73924e855882aad489a9c2be270960895a051b8889112eb148513121a989b58897126af26e5e85a043792f27e6a85c6e9295)))))
(br 100
(br 87
(k 5 8 0x52e172542462c55012269293d88a1244e2a2a6031b109628773de029d)
(k 7 10 0x3e51526292c2454d3f92a2b01212889094464a10b3f80cf42b64a13aa58090124aa526ead27c844b88dc7d2f26e57278849da7b15cfe24b0144460a94de951f28a91b8884953aa513f2a66f8dad602cd1257c89526c5692a7f8490945422e168aa13251139aa4a24e97cd525a9c050210b8fa0c979018fa6c24e66c05366f084a03214d94a15d0b4a9fe36b3))
(br 90
(br 128
(k 7 10 0x89a9ca9a4a47c57c4e6a3dc3891b4b13e4bcf737d4e3a9d08b54cde1bd6653915578cd4f42965a545279186fa9a7e9b2460fa41c9e5ad14fc6c2649d2f91649cde42d2e26a8e91a6f53847d2f9a95c668fc4be5a4d52f54e4a4b525668cd8e9bd3737)
(k 6 9 0x26a589030922a11a81136c18489b88860c2426e47114acf42a49ba0a1226c4a8e29f2468188c9457c8dc7d4e46d362571b4f8a725692a7c254de92a6e12d1))
(br 75
(k 7 9 0x1131db3d23e97c9484b443c84fc45ee27e127320629cf78089b84cdc819353444dc961240c929a29f80a744266a4044fc45155484acd51142457a131546ae4262f98592f8482e932a5808378fea71a249511569094452a9f399312627ca129520e4d52584b443453e4d51a344a54dc053b2d)
(k 6 9 0x6f0889f3173f9114244ac069e2049d22ab98fa9c425014ea3611195c5572af0c14a911568e2425a21a3018d90919b014e838c55729f)))))))
(br 100
(br 89
(br 85
(br 143
(k 6 9 0x3e48b8857cbd44065a9ead421d6a1c50b458f90bf0b4bab44450b9287ac2ca98b8f91f2808397ac2c404baa9458f54449fc056acd066a272d24a3bc8616ed)
(k 7 10 0x12d80a32b5096883138cbb44f64e8bbd485a26809177ab343e50b4a876c2e0a4451b45c254a17ac2d9b4f12588a12808711daa9898712fcfc26e4a20b194049691942cbb255289525a9908b859742e917424da857a838c64f50e24d89b9ec056a42485a12f512e4596b155692515af924b0522e24b27116929de16f524a13685a0c059b2f))
(br 120
(k 7 11 0x17c53cfa7f0a99f27fa79bc808951f27d92a9480821d524d9f64a27e950fa9b9ead44aa261f4a7a7e959283792d3fa542967d255532583bb447e22448a325c9311f53c854a9be4e54cf938893a366f202445f258c7d3622e88a540af1141d2b25404fecd15e3f866a4c2a67e8fa1e8221c8a849d2e4a7f19a92c44ae26c76a2a7f5883fc5c47d171504bc7d0e52c95f2ad)
(br 64
(k 7 10 0x4250a6f1f41f6021464bcae0a505018aad44285f42c5ac644a9fcba54cda49caf98c9b2a4faf51154a84a9fc9b9e842c14244fa5092b0b928a924450a1447caf51ad410b2eabe4a7d8c88cc248dc1446e0a5892b0b7abb454d2f829153e52a3e67a504254a185bb44bd0b50c164a1541762e41d0b929fd5f07f8ba2a20c50c9617411498d83fa44a192c15ea2d48ac9492d0602cd)
(br 141
(k 7 11 0x992fa0caf12a7f09b9f536162a1418fc9796221335aba2a334ada0a1c1eaed335523d54a22aa53b442b3542216ed4c9bc8aa0a4d5ea4555a0d297a83350919aa4319082a4299254df0b7685f21c24b0b2a6426f669944964e244992a49392796a55ea1eb390954d947271364ac54a95a89aa44992168aa548c9eaa97694f4fc254fe5b213375688b1019ba6c83088a54ad9a93754a1c548714a9bd9a57)
(k 7 12 0x7f84ab49eb3415d8ca4a7f3ea7a4852566c141ef19859214660a22cb50e252d5a7f2628ca1612ed06d24a8cd7458cf41be7a958293d5a845e4e9acf5ea4951124b051524abd59a12a6f143412332f76892a44a912548925549f48c89b3ead4cd15220c66a8c5d488489f532f522257485d3d2513527a4f3d828b17a91128d9a22e7f1532f76a54af29)))))
(br 84
(br 118
(k 6 11 0x1152172110b90a2aa111390ab47895e25c44d21242778f91eab2260baad90abe17251365791e58a260af929f64283856cd5ef1925223caf4d616f5)
(br 122
(k 6 10 0x55b4caf12a8b88f5ad3423280a6caf97857ca5627d19611eb5518cb57a34698fe8d90b4551ead0de459079fa36202b50fe4dd1f17519150771c66b0b45d56cd)
(br 138
(k 6 9 0x4aad480a824ae5e2568f7cb14808ab2bca4a63176296a6d2025092a8d03b9bd564043b9254069eab4588f8db34478b515547d2544df28b7888f2be36ad)
(k 7 12 0x226f915e5a88fa268b2653b01145156959891722638ab5f21bc3891132a2cb580b344fe0211f177c9115a897069a027ccbd3644d5ec53e81bc37b4e5f0744c97c043590e2ea26f94e869a3c4e9179bbe43f87f578a312e49c4c87a09410fb112b8991f65e22e89cc47d7cbc55a0ab9fc8c9f88f0ef3f55c059b25))))
(br 124
(br 85
(br 86
(k 6 8 0x216790be4787723e164951562c5c45dea0ef2f53d3f9298b0922225f438aa2617c8aa3e162829ec5c849e32526a929e3132824cd2f78c558a8b)
(k 7 10 0x34d0b96c9496a7a216699372d92a942026f4a82152a6f45c9a22d0945cdaf5082a848508b8aa2f4d0f18aa268488f262858bcf4dac510b25e93a7e9b34e4a23e89cd42128589cf45088b299094fd3627ea123f0122ef13bc958a9d10b4590b8b8a7a54459c49b8088b10b4ac5deacd))
(br 87
(k 7 11 0x4062a414faf53144551340469c954a25d1556834e5f0b25f15083858cb20d1b177a90b25e92c4ca0a971710146c558a8f0699de4a20a69c952e9d03ec960a4555a097ab51695a4b1514d958ad2744e95aa392c5c9e8ad92c4d8af1)
(k 7 10 0x51bd427b098299a08f51c5c1fe6e137374a9454f50247c25eab1049657092bf173f8519173513642547253289b2129ab149398a42d094dc953a22c25e4a9ba6d1e22f2d14f0714d89765c7d1345c5451845c548fa47114dc95e2ad)))
(br 129
(k 6 10 0x2b40decd0cd8f8889e2cd37a556a3348487d42502f5588f11e31f09d3c59a7f56a6c8c9097a982046a54c59493a5f19b1f5a8424fe7324a9d0459fd1f92bc55aa3)
(br 139
(br 87
(k 6 9 0x8d157193150b18a46450c95da42dea6105d2b58a85c54f112524a5ac65da11a2ec558a18cc51265193d418c5ae9841468d8488385d2c6294146c55ea81)
(br 85
(k 7 10 0xad16a7692f7ac6417d5ad30714de5e184859ea26c522a1ddea11250bb492ab6420e642bb626142f566c2c5a8929358cc2dda6698a08f589c42c5da66c2dea811312df253d64e4f58a6983b95a2b663151253ca262451eed14b3b92d93bd61695)
(k 7 11 0x3e91af52fac42b91a255628f0891e2c523d6a03fb16bb374451356850bb4cd08f8cad44dd1e4198220c8f5abd5021a6a991b31485111a6f13049fa3e3c484982889e28d2f8426c29e9ea8d47ad52aa3)))
(br 74
(k 7 12 0x84bd47688b8a9e24d428cbe3f9c4c184892bc48f88ab482a1240909609e249d5f888c13c5114d8813c511478813c47891f114bad43c5da3b5154450947882a12ed4b87f4dac40959fd1e4ad2e1fd36ed589114549909788c949b8d347a7e34e5f0907f26c47b4e1223e16ed5690511f85a2c8588b8accc20a6f4d897c15a62748fb34ad85c949f89b82c2456936425a623d1f85bb55721)
(k 6 10 0x528cd464ca3b5122948a93a23dda47d9b0b34d42ab2025762a2167d928a176abc17c4bc948fc4e160d32ae3f258892f32d1328a1d4852de619acdc34e5e9bc96122ac8fbc62aad)))))))
(br 85
(br 98
(br 124
(br 139
(k 7 12 0x8b2a4184d12fa8ccd28a4c49cb463a272a12067a6507933a9c429124753d328f22051a4f24ad315a668929dc7919a6f22666a06fa10a92a743c916ad336b34108d98a2a29e9d2b64af113d3369e4967e4949fcf5158f89d2344acf55f23)
(br 137
(k 6 9 0x4f4fc4e51e5063e415419fa2c283354e88b8ea24979ee3c5099f89d1e24945cf48490922b413c516ad2a62794523a46ce54113997bc51621c931393c50f1f1164f1023c526274a39197e7ed1)
(br 143
(k 6 9 0xca66a727b8659f89988d9c9dc8e99b3f9187b843cd67e9d33683010795043cbc4ee2b4cd15a234ad9ebc51715)
(k 7 10 0x3dc9f9ef3709e3b8d19fc8c92840c965e23a4ec04a725ea786d2751d9fc9647050698a182c965e4bc97a9e771a33f91c2427892b4e4e4248b052bc4da22d5b251413c95e50d170197c540ef2f335ea41445b366e19a97cd50129a1bd9af513280c164e3362a53cd113668cdd05057d4d362832f079a092782d3cee68a747bab64b0b))))
(br 104
(br 132
(k 5 7 0x9f97c8f1139f8b52de8b9793c13c7346ca445a2e13d4b9f879146459841a55a449234693e5f1d)
(k 7 12 0x1be3a47d0e2728d4a43ccb65e25b4113296cd44b62ea9ca59b0b0cd9292f3c49d2a434a8c0ee9f93c8f8da3ecda68693d4a6a72cd24a1e65a99a0847d4652cb48994a25f273c5029d12f8c88b13e3e17c4fd164f89a366a296668a33364e8f096b34ee102a4b35171f0673b8cd45891d452d27cbc3c8a55185aa04a56693719b412e9251c4a09750e1c45f19b1b91cfe3b01))
(k 7 10 0x10b262176331512525ea9a04da44ca50ee994e9131363bbdc8ccbe3b011350f748c408ba49d04ef1d80cfc40866a068212a8d9894122a8114d47515409e48a90a5488540a1c9882fa0682cd7a9592329bcbc1851b3d0c242c4c98a561317)))
(br 102
(br 89
(br 133
(k 7 9 0xb0a3eb92227c8b9255db31121b09214d9114169f25125829417cc0492889a43418882fa2df2ad08b3b5225050223e5069e8b7c92d0be92d062ef50f93b66e1171109192bb42764ef507988ab45094f4e893bd4ed4896a67a08508e28b0e29d1f2889e476a465ad1)
(k 7 11 0x938b9a2f91ea2844fa064b051114164a5a911689114143453af937882cbc7cc7e861dc82a227cd3c7cab4d19a9c44f905444de08192c1492c565e4442064b05085a096a68c06360812963a7cc049283ab4492ab683118fa6c346225060211d80cdce2a9))
(br 92
(k 6 9 0x11f3c5050ee56c2c44515999114164a10a56a0b0b45c843893147d3d469313b617170a0c95da0ca47c92cfcee1dd1f4188aa42448b3793e1e48ba0a022a48d27c24c8b8595227c8f0cb1f46d0622d1)
(k 7 11 0x82a7c889177cab47c885a7ca98bbd428b137c88f8a927d1347e8247ccb458892726e41a5227e5b0b7ab448895a3d488a3b0154888a54ad3d62e252f52824fc8f26c409c63b0123e4f841aa47112a8d24a9b9f885a0c8f0ea9ba088d1c485c951396c45a2b5)))
(br 92
(br 118
(k 7 11 0xbb413aa468d8939d64b0512a2564a859257b9192825064b3f89aa454a268f92547c8992b3585acc4695215325789394f63213589a349a8815ac6612047c4e133724a899631985c5c5488da093346e3204fd2cf32522658c6616d1)
(k 7 11 0x202812944aa7b11094b4612809191a24a9ef4d1a73d889741e23c4eb21254459274792ed108b3a8f14aa7e22ad06d9a890a2e3d8a997a166d5291746847ca545c8469911928d38fc5d5b1504f56a9f097a166f4293d5aaccba21653c651b05))
(br 104
(br 90
(k 7 11 0x2f92e13c97588a5c5d2f8e85d4fc0f685a75033504f25e5e9fc764b091092366a4954a2044688fa8d027114a1467140c94ac8d32a6ea0e269d6541929763b011278ca264049ea273f09f699334e51644c2c6aa7124e6997e7f1f8e84fa174f45c69a671f25b27113a18614d88769a4e475533f92c44102711a6939763a34c8d22eb18484ea3a812344b4a9ce50ea511d4088f2eac616f5)
(k 6 9 0x10b2742248b1dc9fa1cbaa9152106b114152e165d4ebd454a26294910a0a2cee484dea90de54a7616ed04f3c51647d2e42dda0979c49e8b1f2889e44ba1e4aad))
(k 5 10 0x184691ee4af788ab4479362052b012327a93511f1d80aa488a4a2b476a263317)))))
(br 79
(br 92
(br 130
(br 140
(k 7 10 0x8b49445d74206569a8818819a9767a0e252d2449e0613c5595a04fab5041c0e6a1be424844bcd4e29d0b525e5e2847925c50ad4a48b540954ae8b540875102b5a49c65627411c7140ad66aed14fa69397689d0d649b04572beba126af408888c191d743050645a060615eed1270922c488914e8e64589357d3e6a8d)
(br 131
(k 5 8 0x2228d08d1f49d27e4ebb5264ad217bc9c76866c96430b)
(k 7 10 0x4696a2764e29e47354843b93d27b2f13b4f9a8ed3349d1da1f4556693a774f64e274cd4250324e25ccd97866cd503a79de17251da509115a8f12d4b63b490a744ea7ac1378a51f4cd222b512e1e6beed09512ab52e86f12e952d5da66cd4c62227d127909259aa743c96a4464e274b59abb4e246c38871b093d585e31515e53e52306124f5e32313f2b859576be1cc9716a5b4a89357c451b2b)))
(br 118
(k 7 13 0x11109a9c54184a232b1618a92ba0c1c4acb522e335a225d3d336568d8885a8b53889715a4a9ee7346cae132324e13a3c906d12a64a24b1727a2564e54cae22f122e6889a9544b8f2a50d6b59e8b51e44d62a2056b090b58b9a22d4979ac2e5e09a9d4a52769e41e968325c206120e240ce53d88ad5460f24ba95622d45acac389062764a1468352b45ef19)
(k 7 12 0x2331113d48622f11a20bb01465024d43589d51bc54a24e5be32a33dc6d127465464fdee5d1eead07d0faa520499976333d88ad44b9461e490a2ca38c88f2227d235e24bc9510252a227d1194d54a88cf48d5a8a52c491a3422d4a27b2b48622f10a34f622b556c54a0a0224a812b53d08d9ecac8fa569e885a064ad188901079688534fa41aa56a46c46460799283aa566a4ad3d46c45e2cd)))
(br 96
(br 130
(k 7 11 0x1cd0721229d3a46d422d5094acf432c7140c424e33546823b29409c56a29c5a92310327539c53b1916a4863609a9924627a6f14a8393a9c49e6ab54ec04918ba0e2b5232939bc9589529e4ed31274f4bb4540895ad50953e3613540e474f4fc2045d2954f270fe85a320551c49aa7939bc2548393ad491a3697a7e2d4268f94d506a793b4d3af5)
(k 7 11 0x284236568d8a29ce22d32021a68ca0469a75a2a503993aad102d18e868c760e234b113d68a06320e6ad1469e91b11a4a9ce5ad18884ecd46882364ed18d893b453b1d80ad45894a2c53a5082eac42c4a593a3249e471b2168c858a0e4e9d11d3890ba08718ca056a20468a0284c6c147278e9f221c9585a75a6f5))
(br 102
(br 90
(k 7 13 0x83bc428d1b111e21ef05959054a4f183a84788256576188ab425493a170708dcb52b2b88b448594a20493a16a1828a924e85a0a91a04952b442d0296a46d188899345271354ca6de325085bb65a1030ba0846b4440a4703132344bb0b9488dbb5232168182bd4529023c481222a99f94120e4dc744790291c460624741085a064a494bb1d0a2a7b1b24e8f24e85a06820f28f96c45a301)
(k 7 12 0x7c83cc9622f11a2769421014e9427d11b7abb427e37964409f53a49c9b0aa4d8fe8150c960a32cad05b42a6c445174a9a335222a09318b8a5415110a140a6a82a22599284a54b0714b0168c9de2b31da569a225af52528dc5542236ed49d070999189fa4f2176bd60a12795c148891183ab5e2b1))
(br 101
(k 7 11 0x28519769ea82a0476bc4769214ae0a9d0a52329385552c15023b5e23b476c64f1119959410fea793c153ab305794aa141d19828f10f14ab4c4788ac1de2a108550c65da274918813b64e48c2653b2741c15eab107184890c65da69824f25465db0724648e3b0322a83a3e8c9152567a11934cf33d1a72192c45e2ad)
(br 104
(br 90
(k 7 10 0x29446a5a1631d0ba69ca42965eaccb616f5052cbb259492b1cc52ca5a7503259a86f34c4f6336f27a1a75b518a3107389cd1b4b20e978ec242e9237a94a0714ea0438a366a2040aa7b28d032511a409c44bd27a99278d94b4fd415653d789763b01069d64a542469cf4ba1a68f56869c9d3f11f5187d58a7b452031b8e91b0a51a67d3088d1f67223283a4af793a3c496b29e9ce5b11)
(k 4 6 0x569291071b275db19146569daf1))
(k 7 11 0x3dd1b56c94f523b010465ef115689d29c9b09b27a4193a3c4c9029580cd49284f503090e3118cc5c095769c49185d10a634f5daa1246255dab1095768718c82da567a3b5417aa061229c3d5027d1eaa487b96ec258a547a86346562204409db190ba91c96c271829051532524a712b6232b))))))
(br 88
(br 104
(k 7 10 0x8f11e9715f5752725d1f1109d4b94a29c9714e4ba3c5390747c456b1d09791889c9c47d7c9b5a94526c89a5df2cd22225b114b90b475422e44ea368510a4187ba5d72a58c9a6ed1668489d0b385b343fa1737509039190b2928193653c7447c8f81a172914e4dc256af5)
(br 92
(k 5 7 0x11159bc48ba0659c5423519478af4252a17c8cc24a759c148c88f2bd2a42c47d064bc6566ed)
(br 102
(k 6 8 0x3d45687f23d42285052d5eb0308bbc55a4551725d057abe408f94ad5eaa908da6eed5087f0be3fbb4a79daf5828415da7f22225a7f8bab5e2b3)
(br 101
(br 122
(k 5 7 0x40c23e07191279088f8189b2467f235f21fd670508f8188aa3caf4a88ea3d52b5)
(k 7 13 0x14211f032a56a1e2f91e2b356c74255a62d65225654ad51e0a77c966ad78c5411eb507384a4e5290aa18c869942789fc5a9e28f109509e3210af69c5d2a2128a9fc2154220d3b1920e8cbc566ed11a23e061da7f598f941c34c94d3c12d4e3e896a42a176a135f3f8b79e2ed235274787f26c3f98d5f2b4a88f050a15da1da7f4eace3305))
(k 6 9 0x11550abca72a457a5440c88a556a16a53a560a1024eacc20ca77c89d599094ac1453891a6caf4aad5eac1)))))
(br 82
(br 92
(br 130
(k 5 8 0x970d34ba3c34d2e6f0d33e8de2168f2751653c841ec8d42d1f031273787724e6f978429be16b3)
(k 7 11 0x1011358c9355a8a934420c970f768b4d1f1912f238889d047a8e0f4d09734d5b1178c9425c81a9c25e3ea39190313597acc978aea2ca7a6c86321164bd52a32cde214278a232b14653c5c25ca78f822e669295a979790b23292cbd1f2169c5483a4a2862a25ca9889251531178822d4e51c5c37845a865eb314e44cf74b87ba5c8351b4632ed))
(br 98
(br 120
(k 7 11 0x12f1157cab44651347c466074f45856be64a22ca6aa42b64af98b9a2a308d82a4a0bb2554825e5d54903252562e15b1722b1f44c82a9e3b853b68828f2774e95b257cabc9aa9a8188f1ed038285689d344ad92c4c92c15f2a7)
(k 7 11 0xaf40917608a3275a2f920629ca368c0429da28191740e2a8081954e7f2bc4951d6588b53cddf2a10f728d1754840a9d3d28e062074d3042049d5394628d1e8368c648ea166888ba062a45c18c8b47903157cb4c2bd022851e14f4d9bc53d02119409bd3a49d3747a9e0623a8b22a4751345516296812764aaf1823048b9b893a2a9b9fcaf4092711737479274ea9df305))
(br 96
(k 7 12 0x80b4409ba34d32d54653b45020b581c04468a75a9a6d14ec748191b5088cc0c4db456a42da6f5053c6437bd60614e29d3b01136538a740869a9d3af57c885a3680cb48190b8da2c9592b3f8969fc817ca9d2b05)
(br 90
(br 104
(k 7 13 0x3c494a167889b99c7d1ac4ea6c40ace032f0274f18e9f48ea2289519110f7014d847602f12161963ab31123e8f6464caa34387b26d2e1ac871ed4f1f1530878fc752f26e22e52336364ec2d66274f14d869d4c7b23489c754e6f23a8390726f0b7a897a173525e2ec760223aa33dc9ca4e4b99b2d14e92b4e228f)
(k 6 12 0x2331109ec46327aa048893a235024748d2230547c0c9391108fc74de9795e8127632b30f74b880c4cf747aa440847c0c4390b37acd421e2b323e26cde4751f0380b3415e53c650221c88a3d52d3))
(br 89
(k 7 11 0x3dd031d13a26f5f53ddad104595f291da818c885c6c8e90b76cdc4290b4bdef196891b2033766a841be5e1ee97c655e3b5010de1027f50c959b051f2226929fc4b626697683fa7e8fc0c4c86f1fcba51c0406557e865d2b4ff138e883083318f94dc7c494d1939366f24a88a0212d4960e80b44d21432524ad14063a45cad1378ba26d17c9fd9af1)
(k 6 10 0x977c84a8f57ca34254f9468f554c8c4593244450a027abe51b052a62065e0f2818b913484f754c64769193d5523d5054a88f12197c9448d2b40a2af57cb4d5ecb))))))
(br 76
(br 90
(k 7 12 0x1071db091da2f9233b46f4d91e234d357c141c64b111ea1a695314f50c53d52a5f5183b52a929eacb34d5f171823c59a15b359f92e12a1ea8095d1f62a8cbe11d1b60a3d5113c59a9b378cd13a4699a404f58eb2d1f031ea41880a231f3c5364b8404f53163a4459a9b37888b4c809ea404f58eb2d1ea911176a0a10f1f8e884ab52544444c066a25e4e1bd524144ec04968818ebd582b3)
(br 98
(k 7 12 0xfea308d93da2a7068cde3a26ef95692d22e819a31d53a8468a1647449c4f8ea9c2767e9a93f27e20f414dd1ef78eaa60209ea314e958481ef018eaa48ba9df2d308d84a0626f1d275f21f44ae4e9d23b032061a6509835d11f2d95a554f05)
(k 7 12 0xa111f819f254a5c84a22d32422a4aa92a2a4d392c86221fc54c9492c45f22232523f1d81bc404bc4d2188c95e21e269c85da48c83b4dea254f982abc3b5423e51115e21e3f1d3b5e215e9d8289d1ea76a848e9daf168acc28e6e344f90f93e93aa36988d12d4a8a72cd3b010da59839a372d4a8d329c42cdeb34ebd60ac1)))
(k 7 10 0x13f90b4cf11e2952bc7884665e974e88e89d97c65422744665e9722652c7ba4b3785a84f16889d13785a841c4f54e90b50c1489bc59ab324e46885a842bd031911a2bd2af18b813a9797c144960b0b09d378a59755e2744ea849797c65660af88c8c4a85d9293f88bc423caf899464adef19549113c43791e97c65a2b9))))))))
(br 118
(br 101
(br 79
(br 92
(br 130
(k 6 9 0x3ed2f8da4e19a8119ab13c6473509e9e458a764f0d0de4b94349e8e97927af88c9e4589e29d26a8ca5c2849aa4ca33c69e7f91cac418792764e294cd276322bc8b2751b17)
(k 7 10 0x1fe564bc8c22f4b4bceb1922e54d0d04f52a4b178cc1ca983f9e4ea54c4452b5f31899c1c518c72724e20ca33a895cd52757cc7470a8a6a9528cea28c4aac44452b3d31c8e1af129e0eb2f8c94757d3549c46a4f07162a5c661a20d2324c3ca8e2efb))
(br 86
(k 7 10 0x8ba12c909ac66132312f45e12d324e0ae63698a310a6334e4228c3ab4c8a90a639abec465928388bc648bc85f69d0714451a52c978c8308e28d2a245d234ce32939e5f649c318eb231623cc5da70d1a64be3246497abf2b83925455f246d0712e1d5a72711b146588f32ba8818cf2a393d1c698af2348fb4cc61fc8ca144295e8d12a58b4e7e22a7d1333115f3190e1553252ceb453cc8e1af1)
(br 88
(br 134
(k 6 8 0x13549c29af5939e445d0b1912726cfa24e9a98c266469b4abc4959358b9194d64646c9d1513e9e64f0509512a8791a0a257054662ed3)
(k 7 11 0x838f9425a627b0941d9241c478959fc858dcf60a48d114150778a542161248d278291e214fb41d058d8fb24f0522b0778a840da47a94599a6479e28550c6423c9d13545d0631c6df620c791538ba3c9399a1bc8342c6c1c48393a760a24e8a8fe951358d9177ca1592f5))
(k 7 11 0x205053c4f524a7a9f47a881237218c84860a9522482c648dbd5a6a51093ed0746505409e2a121a34d2e24b052368fa470d78a741fc71236a182895204a188a90b059ac6d921424ad2b0720a86cd5e20a9c6c42a060aa51064ba749799a84a0aa18c83c64a7ac14829eb2f212868a513af10c68582d4c2849584c7c5092a7ca1a20440a949d82c5da6b3))))
(br 139
(br 105
(k 7 12 0x2050d21ca7126ad102434434be8125526027e87b09961a4fe328111b0cb0d37a554eb10be4bd0e1f258a541f29598a4a9910a7ca94deb312a408b1418993b891112a52642054a58a54de2321398ca95123ed0950a04f6af)
(br 70
(k 7 10 0x21d1f1165384093ab11164eae5265f1425887a99c89ad54e20a53a05766f0436722d47aaeea295272334bba8a060a0ee2c67a7aa545d946817d8328fb7aac5f28f08b898772989508158aed0648c30977133d91914641d1958ce5150f591aecc6af)
(br 140
(k 7 12 0x10550acc5099a19ab34eae4ad01bea6635797221c832445ca84f515e97c156628ca5a0ca98af3d8599be5f0517657bec1bd66471665d95e4767e28cb32bcbba998d02a508f91e815195a18d5e20aa11ea9159b244794d3c8a324ca723e7e18d5e4e893274be2944e851ce5272ed1eb5a8884ad4a51f683a12855082fa4c8714a212a1429bd66b1)
(k 7 11 0xad2644aac44c84e94621566f52e43795e9558c143ee624c5054343da5efb388a327a7da5562b51463d5665789318d5a424fb2b44a88f42bd562c9146538414a1325625f4983d507050f621a8158bed1f27))))
(br 73
(br 151
(k 6 9 0x34c6f16256c845082152b3526c88a2ad35895af9192828c91bc329425693a5c881274b938a5e32b3)
(k 7 14 0x8a92b3c4fb8886f83a541169d5c86991a34d2a7f56878d7cd326e7d8829e2671e47dbdebe57da6631ea429191fdf619495788652147f255a73f58c34869152b5f6f906725ebe9f8f1414416be9fc64feb30ad2c484a0a9f905446bf2b3f84a9fcad0c695ae42343fbc446a555a12af15c8329e246a545f58cfe1a15a7f162434f15682361aad9a90d69cfdf323))
(br 67
(br 89
(k 6 9 0x86cfc3c5f31f0c99f90d14b4754a295633f8cc1c5696a64884ad458c14c99a84b8a4ca546c90c240942a4a42a58c949414929122967af9242829eb1b2228cbdda72f)
(k 7 12 0x648fb192789f72f45ab42ec7a9ce5e4fc7a9fe4669ac42348fa7f235a88318ca334c8f85aa8c42576788fe469a6959fc8d630d1133ed4a44d2309791c344fe4644d1597bc55a1e31f113649f63ed13789a72f04f978c627a7aa042567a56bc43f8b09fde24d44ad451a585a70d9fc8d62f9))
(k 7 9 0x14b3c44bc14888c9848b1828b12bdf62b4b169c847d8f13ee26226c91127aa94b169be44a4f1278bb2e478ac4fe06357ac458cacde07f4aab4b50c6af07f53a3e2349b57857e0a9b13618d5e9537ac61a2a2f111a3f94abb086a9e7643532b121a2c4ad9a881142f1435a6af14a18c205a6a5578868f14aa6457d3663589bdf323)))))
(br 86
(br 85
(br 95
(br 133
(k 7 10 0x12544c64a5433af43d8c69f0ceb311a0f2777c8aa99c86a42794aaec3b8429de869d2a61c6722f521a190d8891928b2128a90a67112333928a9c9ee879324653799c94c2135b7d0c586870f17246cde2a8b)
(br 140
(k 5 7 0x849339d8f7a98852351186a2c50e3e3ed439990d3de469f03ba153a1c516b3)
(k 7 11 0x556930924a8aaf448e121eb538791543df72109bc7531496261154aaee464449d22a9c9e25551544916a38fbe41f313425125d8511cc4ce42849851618423e1eb142887a268b226a308b2761e1ef2589d54e33521247d118684e4e31f1432735f8fa2c89888a5646bb7ca343d88d222589e27b0992748da39de1a24b53146398c75f7c97a26292c449293a224889e46151c353f27)))
(br 79
(br 92
(k 6 11 0x3d909444e6b52c439bdc8da4e1e27da33112331b99892a5e46a18d14351b49543859e47d8448f30d93858d34890c2789d6324348ccd4e2a3)
(k 7 10 0x611ee28d1b869c41277b9c61b11344aa885a08fb2467dc9c47d25a0a870b125888a2c35254c61617c98a5612d33caf43ee2e2c461859171ef0b388fb07c9c63f09039a14795887990c2e862427924278935484e6484f2951318b9554649fbee6a718d8fb1f24a87990c2e4ac9))
(br 71
(k 6 10 0x44c9290b89aec78a16b907bc6444e331742d7242c8590f3dd0b69c85928b0f658917324c60f2b917717468b932616325a69511346a1622e8542c9b64be41e5f685879146550aa3cc2d76d1)
(br 135
(br 104
(k 6 8 0x12585a2c971f22271549682910e217e1626a734883aa5c9143acca08ae468f61e52e2551345ae4254872a8771ee7e49443d0cf2bb)
(br 94
(k 6 9 0xa4c5422f1b9ea6b09122589354e5518dc345289529549a188b26a48d3685a163721057df3558fc441c490a6ea652cf74861725)
(k 7 11 0xbb1263c51ab91175c82f92544d432a92550da72164a2ca9a46898234f277a18b12244b916710ee4e9174364be4a891348c7b1ea5464e1e643435d878a228d42d7242c4fe72f92868bac4f10f62c42bd4d0ba189b42cd38dc85929512a22c1d471458952c50a672267b9dc92a5c9fa1d92b3)))
(br 143
(k 7 12 0x88c34859ee4aacc2270b9090b4a9091164b8ef0b5991744d0b48c2c50a18d123dc7ba5c8b28ce33912a1e4ee2cd0e1dd3a112af98d461c4a0a43153c517437cb241e288a350b08d789dc8c91a85a2e1ab90f914190a730b458859cc8748972d10d3868d388850626254f2d384833d7d2727e3c94a8491650523437c83ca2652a14baa26a5a44a294190a2c88a5e16bd)
(k 7 14 0x38895244ae89ccdd553c4e244cf78ca2c5c8a368a345ea14ce28c91a6689bec5ed0c68a343eda319438a310a48e8616b4b48c50e27559a9c45da345c889a35771934cee234d32c491a2e57c488715dc8e26f923652e4650ca1a33235dc24bf3f))))))
(br 79
(br 92
(br 120
(k 7 9 0x11b48c3465f1903aa5657110b14982fe4b2b25ed13a8a9a5e456bf2b25ed131c1c958758d8592c64e0bf3a9cc1d64ea316247ebe28e4e63a388f962631467591c34938a549632495119194b4bd1a0ea38a8d6b17)
(k 7 12 0x988bd92c2d0d4243de224ad3584a1a8d1ee3894b4d5a254c388f3234ac2c6168498d2f1921a8a9518887118e323451125e6345d1a45c434d13a97a2362e73162630b258c8cf2fb0e23c93544458c3491c548a962a0a33071170b22a9ac24c6465152630d08b54c44ea0a1c2e828b5eafc1d4c223442cfb31a2e8b388426568698cae95247d23869d491c5e22b5))
(br 94
(k 6 11 0xbf1252929584d17e630924b0b3cb4c242214f32585a12c90f24962a1e622fb0712167dc95924c52512b090c62b8c90f47939beda71b0797d955216795f858a235528a45d0b48e4a2a2958d9e5a70d)
(br 95
(k 7 12 0x4441a7218f8a1d264695c245346395c1c26b33398734248b31863519a60c6699ef111114955307a98256628c93592b4e168f25e92871848710e292a335383821682b32424864ad385a74309621848cac60e0e68d247270f70b34d2a264611238590b48da67992c343e5197d92b2cd3354c97b4e2247c4aa4b27869151461cea72549ca9c660ef1)
(k 7 11 0x12f2169d21288a168f0f21c5460e3094ac6c22e95308a312b1b388f788c344352e45d07788f7119284f742c2da6d11a648d2b8489787990cc525859093ee2e42c49c5c8bbec84a16d34790b45c42e863ed0b92c848389ac650e34e2eb14e885b4c84c8c91925a3bec54a42424fb9aa1c4c52a424fb9aa4299095c25a64851549492b4df7178d892c5c9283e68e8bc962afb22e153474bd1792c1de2c9))))
(br 73
(br 100
(k 6 9 0x7f1522fa272f10b28b173288bbe50b928b324a8ad548a9531397cdc9291648490c95524852a9d0af16285318f5215524aa3c4942be4afb8b92f8988bc961e45e0ef1)
(br 92
(k 7 12 0x43caf1a2344958b9fc495154bd520f78ccbda242c548c72f5ea5c12f9ac6495c455241c2be471186911465a21623ed0f4aaecaf8ba34469071132567f110758387587a3288a2b2f5491508caee5f076882567f112c42352a58cee1a28c83a5ed12544552a58a362ef1)
(br 94
(k 6 8 0x86c3caf084a16659b858a430f15f2342e1a970fe17e5e43c1ae4b0b4266e5545722e7b15f0b2c61ad3)
(k 7 12 0x86bdc928f724a8ac2e6ea10f98ba0ef104a8fb68994599f684cbe6e26ea11524ac3c689524a8d12a42c51a958bbed1e23249507a895f1715e9722621f3b1f687c5d2a8d868a9434afc55254641c5664852b0f1512a5199f89524aa987c8c16255a8855478b12561e52d2124a8391f132c43f931494aa959f91311a9557c5c26c7dc65a21948d4a8770ee2f95e7554cbde2bb))))
(br 67
(br 95
(k 7 11 0x4c8fb649e2163230b131c2e1a950f15d8e63b84bc34f11cc919e2bb31be43191348e7e39aa49aa1610da889584c8ce6bd087a3ef978a662262a57a731529d24244c8ad0df2f19789d2270d85a2c889252561a232f1878b124a8ccfc8cc360e42484cde5e0674c9628891183c3616b3)
(br 100
(k 6 8 0x2425e9f3331525e89d3c5f3230f18b89d23e8b92f89bc5f21f71b1f28bbc552a325e44cf716b97c266e2133722e9dc3e3641c54c5de2b3)
(k 7 12 0xf742e6ea107f8bbc43ee5e3eca1c3c2ce12485f72f9b8b52270f242689f29fa2efb4790b45c7da3c8c9137d8b527a89a36473f2470f86859cfc59c3c7c886d461e286f9344a99fc8c5290d4651141c88c4d1a2cc9558c5c44c9b226879257dd0df248d4344da247521495532f78aec43576217372470d4b90f079398654dcbdf6bd)))
(br 61
(br 94
(k 6 12 0x216af29c23e3ca124455f0d216b991a5c57bec1239292b1b4db24099a89fc25e470b8681e616975cafc4d90b4bd2e2162649189abe362bc446aa47e469726e1ad3)
(k 7 12 0x92c8c85c4c5c90d5f8d308fa4a4a17f4389c2d928b1437889723c4961689845c2e1a18de2995f80ef0b92a749291544e5ef164be45c886c8c435330f092c3d0d918988aa7f43e2e2265262b2343e86f15d92f3c41e255319a73b25e44c3cc8e1a78a657e2c49948cf9092d4d1b20923319332113291bc5929510d87892c8d1350de20bb879f64bac572d1))
(br 133
(k 7 12 0x12abb2cc46cfe47b4c12a8d5d96a2cda61dcb35fa64578954d8751a6994589512f69a6566c90b326d921fcaf6997ebd1a62cd6a25f375d8b95287ca3c38a542be3643cd347c859215e2e65e87a5c15f1b90b24254fe0ee955792111189a430d0e72f4bb4d7a324a109546942bb23e87a6c21e97af4e634e1a5ca5c8f588f912ebd03ccc4694b9162f445995320f29758c3450d7ab9090b4d3258a3d7e63)
(k 6 8 0x3245887dc6c58a3c46962f164a8c789a628c0419cac52a7f64acc2e4f15289b97220ef14a9fd62bb)))))))
(br 131
(br 133
(br 134
(k 7 10 0x2649f2c53954413a7b8f2714fcc45d96a3dd7211b15176852d5631909f418b316641a7d720919caf4b9928b92ee4f0527293827e634b10a13c8c98d624e50552d333b105086994fc9d0651d4b4c44593a41492d2d333b59841a7c4f87992a642a29f495335513e524b142c6666bf)
(br 104
(k 6 11 0x11b12523683599763dcb10ea9f2948d5cc648ea3227e4a09698c9f8ad0c4fccc27e4b534792d13e8325ab34e87b24a1c62a3d845c552541a7d72bf)
(k 7 13 0x8ea4b535f91d49592811329d12e456325a89724c9f82ae413ec92824eafe4a4941c64a9da4820c9713e71a4c1420d3e125a9a5ca9a7cf6bf5caf45988f5d8af2cc668952c62a9f5c813ecd44e632d5a85d82967b588e2b9a4cb45dc94928b327c4191eaf5cce60a2ccbb13e24c5aa0a9f38858a0d1eb98c84c539a9ac4932368308347abc13f258dacd9317)))
(br 139
(br 140
(k 7 10 0x42a7cb110651a941e29f5886f2c49f59b345a8a1548509068510947ad53e24c18d02a3579250de4f9c45aca566c901ecfe8fa8d4a11352e4a82abc788a9508812a6961e254cec54d2df6a3498830fb499067b1e21d525a58928eb4b4196aa3079a588fa8d6a829c53eb916a428a94783dbc4b9528a12e43c5425c885589fcaf16254a3d26bb)
(br 84
(k 6 9 0x9f9faa30d16a8ea2a45427e7f297a89d92b2417273162834f9762f4bb2e5262c45898c5ca4c64a7d46fb1a2888d109f51ae62a2e4bb2c61a1264fae4bb0b33eb264af1)
(k 7 11 0x32902a151966cd0714f96212a51a7cb17d8a325449546a512a38895a967951a7c2565ab178ae42e5622c60a14b3da5425696992ca3da9496ac5e212ab17daec4a95e1c427d469559b243d5923eda20991c6a29520c15f98b252aa35a8f557838a7d720592c5e282a0c1a32d788519fcaf86d2c51926fb0b9172969e2d1254fe1629347d7d768d)))
(br 79
(br 169
(br 92
(k 6 8 0x5098c931195f9f649e0a730558c84abeca6bc450c14fe7b11908f277888cc152e4643aaa56a4a52549d195fa8c7885f8eaf125e948bf3ac664a1d5295a94327e9cc64284974994639c9e0a71)
(br 94
(k 6 8 0x17e5a92782c3416b0d46d363250593a545f9922fd52274c92fe4f2517e5a9256488da4f0d4960a71)
(k 7 12 0xa13c42860a46566284955ab348ea0a13242a6c712556a46494bd52554871474414e319071266a28cc9566c91427a9a228aa590a9cc741cda2274f786c9c8288f2856a42c66922a3291371149d2a13f49eaad10a31ce964fd27aac744cd0a2cd6a82c64e221436a8450c65271361c42aa3c851e28b318710d67d519330eb510e29d39aa64abf)))
(br 151
(k 7 10 0x851727105a9c573190b9318bf2e5462e5260e22d5731959cfc829e212ab52a4b36482a54659cfd7e41449a34498b551aa5732b0794a85aacc93388714e849e0a715caf43c4388f6b93188cae526096ca52eb90f14c892cfe52bf5185cc6566d1)
(k 7 10 0xb12cc49475388f151ae40e2b52e4e6345062550d252d151a349987110a2fce2b3958b506122d321036d42afe1a9b0bf4d8bf3c4b9318b9115494e2bf398c927ebf21a92af478a14325ea2c478afe1a252bf68a65060fb251113c4fb0d0634a57ed10fb2d65231ae546a917e3887d9155fca52a0952845f9c62b29a48fb07194afda22fcb5414631ec2c5f64b57e2fcf75a929829c57343)))
(br 73
(k 7 13 0x788712561a464a121af1549191464abc5a2bb10f57cfe4688ac647523451a2c7da0a7891a9586893bec51bc429547196889528d52b910d93af44a91d5882561a8aa5292bc4c95488289d2e562718cacc235761e29527ea13243c656b954840a841c44aaa652c90deb9599193ec54bc413a718cacc495e27d8378a54b94cbb8cae5a23ecc9172a91a24093a5cc9d7b2f)
(br 67
(k 7 12 0x192a30f14aaec13254afe520e250d3329a4acc4a8712049d4d92554af42c4a95f88c91aa311a78aa5761528cca566d111650cb11e286aa4c62c4a9418475254c91e83252bd11e23cf154b441328354c35762ec4a5ea8cad446d2938942c908354c343c576d15191d41525092aa5199f91d5045f8715a95e9329092b25528cc6c8c941232b1a48a568bc45e878aa51958c35673b)
(k 6 8 0x13258afcbb0e65d8bb2fd468d16a2c57e9b1622e45c897a9ac6320bf51a26bb46b44a183892a92d4d36bd))))))
(br 136
(br 92
(br 81
(k 7 13 0x8c88f1fdf71722e599a2b121a24f0d788409a3192a5f6434d14ba4c15e58c65024a91f2c61a6887ba3e5754aac3ed522d45a8bf3e962fb232938891d47f1c6ba4092b059585292a972fc48e2a2526918d4a4abeda246d272c4254b5afa471f8688cbec589398cc14939528cbc45491f8cad62e9f)
(br 61
(k 7 11 0x22f131e32b13e2ac9527e2e5ebec9597e16295235e30d13e29c82a7c7f5e8ab2bc9f68d0c49445d261e3534fcae0a17eb127eab1069f1560794fea691c153ef186c9c9792f27323828af29436aac398832be0a8113982a7e2e2d422d2653d3f5588da4f5348d3f05868a568c6449513558975f8bf09f22d9a4e52d43ea6ab6891907993afe1b0b)
(k 7 12 0x8d434d11e27daa42b88d2c5a2232f744d272344aac61aab0959a26324e5e21ab523293c147bafc232638d86393aac459263dce6fba9a7c58846a04d1254a723246abc78aa526127051058ca0c49bed3e22666c64712a499a7c414e28d11a4aac5571717e878ab928a58c85ac661b0b)))
(br 104
(br 133
(k 6 8 0xbb042a0d631917659c3c4c90d4f88da5e9f2369959b4c21e99928954644cc951e23c20d254fa149986afc5891a52896a1ecd2ed2a1d4a525a89a3e95246878cd96c953225424f314aafd1eab)
(br 125
(k 7 12 0x26c1e51eab2da578875487b21a8758915234750d33debe58932852553e1d48d1234cd369555afc5488709547c5d6210e8d1d486a14954c87523420e8647a5556bb13e27cab24627e8e87a0c96a553625ca512f3dabc3993227e99c351b42a7da6bd)
(k 7 11 0x24e514a2a1abb46c8c4f56247c3c23d6221d234c92748d3ebf0953363e0bf91a1eb117f1f4691f4d8714fd2d93aac898ab5297e1231ce27452ad0d5891744c0f691a7d0b0d2ad7ad314591a1e8c84993e970854fb4d66136971365990d4fb4d7a092b4d32589ec4950d9984ac9ea62552591a7d7ef7)))
(br 94
(br 134
(k 7 12 0x127858a991afc19536fb087588714f93185ad449849c9d62073a9a47274fc1498a7a1e68a17e93a3731516162c48da7c4fa6df6126559624fc9e0a14558a5c9b27eab24e3dd3d9f923494829c6ae414838da7da685123254658297e28aa8c8c4ac3fa254e5597e1335328b234fc164e49c7dd1c93c8d362632385847d06972ac9b0839c92eaf0fa4493641a7da67b)
(k 7 11 0x9327c4fc6c53a26ab07caad369512a11b43ea62d65e20d5191a553620c4fd5713699ec5994e1a6fb42e361f285c4cbf24e4d9a644e167b5584dbec26df71b1f226df649cf62a67b85aad2b310f64c84fb4cbf388bf0e2fb21e1e57e26c71828717dd4d021f65f9a72f20a9f0e221f534d9a67b948a9a6ca9a1f0b1234b52117f53858a9a45367b21627df68789f8285d99a95136913d9c55725))
(br 102
(k 6 9 0x5997ef93ec4fbc47c8f9485f6ab10b8d893be50b558bf2d6461f2ab7dcc43ec85aac4dbc52a2a57e2acf159c94538b14f88d93f55a14559c566058a3aab5aa3d5319)
(br 95
(br 88
(k 6 8 0x16627e8554c6427cfa10ba2a34ca5a8599524f97d0b0d12144d2b478a6d4cab3c4f625af912d7caae621ee8515691a16672262ae4e85a3c93a165453f919ee1a95)
(k 7 11 0xf1246859e27d25491a164ac3442a323c4850e642d5347a5228eb5b4d53789f64a10e8d15347947251d448d0b41a4a8586a7c494a33a93f0f19fc95192262cc350a3c4a99f2469552aab12a4fc95a553e48c4cd31899314ac2c9387b85a7e1ab5))
(br 93
(k 7 10 0xf116228c51aacb154c642c632414f14656610e8bbec4392f23ca34662ef1549f41bc937891a28c42a3d5646448ca8c5d273ec156222e8f0a344d5658cfd6b0d13d3c91a5a895c144dbee5211782ac48bad51e2567b24c4aca91536126d4b25788f1234b51f648d177892782ac61a49c90a1b0b4f48590543d0a849dd5695)
(k 6 9 0x55acc8b8a945d573d0b3528a945d5629d3f190875393626c26e3e9f9c43da247ba4e85a3d562c4a314e29e7ea2c149388f99bdd3f0d)))))))
(br 81
(br 151
(br 92
(k 6 9 0x15222f29465a2fb16668ac4465358291326a54c5c295a254c65f6930588b59ac65f60e2b503aa056b1984927040d04f15fcd4488e21c6922466a2fc5a91c5a9c50258c660a9f)
(br 95
(k 6 9 0x94b449aa5224e7134de2f90f590c142d653091f241484a43293c52ac913a78a52494958a838d34994a612184811327d22415d0234e4278a54958d39084ec944ebd66a849c60a9f)
(br 93
(k 6 8 0x92a26f10f192a27231425992b136f14ac14235424a8b38cc2415268a4e262523c50ed18c8a107d4393c204d1254a949a3e2efb)
(k 7 11 0x11313a42c5df2d304b9e2f92322cdeb051025483dc6da2fb58b34292f58282bc5df620443acc7d9eaa911e38a7c4f4f51f64e91f314fa55a6b5089285f24f824e2ea1109388718bbd48ca7d620e2810fb38a7d6a0937dc64a122e8abd55244c50a3245d497aca47ac6c44840ad4e29f598d321278a0a525611517a9c4848fb8bcc4f14fad52ac9))))
(br 141
(br 85
(k 7 10 0x424f51ea9511f3892b0d023da2b17da0acd24a7a828633214588310a890859a9c53e464a13d5521a67b1525727a45dea9f4ab2422747579e28f89f3c64e1353aa7e321630d3447896a9f3887da7d52b9)
(k 7 10 0x13f59c150d0a934454ad4b99f8d157c8c78a12324b9829254250d6984795eb52e4869ea9e8f55484798da2b17dc5c45da66687da0a892a649cadcd4a98bbd40c70569a55921348308fc35a6711517aa627899a3d430d855121291a2f3169a556a162fb13d86bc4919357d89abede2b521a789f6345354344fe6a869d646089a3cd60a26af13ed058ba0d729f))
(br 146
(br 139
(k 7 11 0x12b4fbe5a6b30a541942465563c4a90f9a59f6a10f950a643ed021e5e2a53f83e52a54aad1ebb0834f9562ac9f0818cd844fa4ef18287f23caf2948caac0f34b8ca7df6b91f24f8a15785791f0547427afb4a9ea9f0752555269be556c9)
(k 7 11 0x24e2e5f6930b97d878ae4bf86927828bf416a69f05f93f218285493abf8687ca1b3f1a25792121a68c9c5c9a24152b351eea95fd1e263e4549730d8faac829e20ae7f5c97e0b92ae7efb1568f9415fbdd5268868aac55b244c9352a556bf7c82ad533f0a955afc2a49555ae61a12ac913a34ca98a82153a71828a986afc27f197d93586919584f182ae53f23))
(br 139
(k 7 10 0xb92d434cf14a84fad5722c495aec55962b9868bb16a48b24cd12222caf40962b98cc1468847aed5612abb17657b45e2214a569855a5592f91314642c61ad35a8295f2254d1469627f0f955919232a911a32b45628f5d8ab162651f28913e154f955a559203da24815594b6514a558950d6811c56a9f0fa52ac572fb)
(k 7 12 0xb99f8f12e5a23c45296ab94fc8c2e4ab548b114ab968cec3d42fcafafb463e293237dc543d42d4cd7a8711eeab8c9729f9189fc8c2564627f235ca7e57050b94f816a71479ee414b92d67e698855faac16a55a88bf7b8b569a7e4e27c2557e5caae3f0d)))))
(br 76
(br 146
(br 95
(br 133
(br 104
(k 7 10 0x49c3dd2d0f0a643d065556615c4b14da69d065b4a5a5495625ed34cd1f611397c8f90ae5588531d9ed293cdc4e9333c8b39ba462673704d9e47e3dd2ed21dd274e6ab0d063a187722c7f298852eccd49cce4e52d53c55c3cf62a45318c54b4d1f53)
(k 7 12 0x7b4bc4ab242547d9cc14651239c84ed25661949d5e9f2710bda48cd4a9274dc951e5051961a2746693b3513abd38d44598657c89d5e8599961b310772cd3a3c895649432cd610f3538795327697accd350e0a274ab96c8423ca78b37b9332cd434faae4225c8b0578ce75a2a0454e5a69a3c5daadf2a1))
(k 7 12 0x4fd351ec34cbaf90579edee2ecd32a49d7cc8c2a5ee48df2ab152598a96985797644ec2814a44d54368bc4f64a6461ec5707b68c8d570f02bcc669c84bd2ce5e919561a6a9c9d2f13a69c8d3f0504dccc4dacd534f84ec9c9b07568aa5561fc9b2a6470d))
(br 93
(br 133
(k 6 9 0x344f30f0bd3292a7a90d4d92159c145491e15f4f3d52a15e9510f4b52a8f68aac55a1e43d4f11e958b9454b5f243d2d2bd661438795eab2864a99a97cdc50e1e96a3da2a1)
(k 7 10 0x2a432a567a8f154bec2a6462a5f7131f61a23e92aa978c343192b3d4fe0e691cbd370515268854a3cb30a1959a293953538b850cac9b3d4959360f72b26d2a26d5221da2f1918a90f154cac598ca3c9422a5e29b1524db465f0f))
(br 94
(k 7 12 0x25229f0ba88879930b34d2b90864aa42052e0caaf64c2c41522d3b09f44f95e13f05324fe20cc98582430542e369f2bda69503fa4e7b09d37d4e0a4adf6414c925e85b4d6604ed8616d30d395bec20cd33993b054f9c4499ee91a1a21e57c8c0de419a7478d8611c6469f15e9ba532f829050a9334e212a669c465b0a6243e42c985a6c8690b8784bd3e5992389be50f13e59c2da6d1)
(k 7 11 0x242f186854bc4d38987bcbe1e1ef372ac9790e285ef0f13a2765ed385acc13e2848f85a062e10a215170b908cd3d5523c47da1e7b07aa160a9f0a938aa2988a134e2e1de430b4a89a87d2861669c5c1a69f3ec8409f42da7213eaa55e22e26cd3978489a71b4fc1454a6a20489aae922267d90898a14a94ac2d66c9))))
(br 141
(br 104
(k 5 7 0x13e5584d93f0b98bd42bc3c90669a7df6bd1e26993e43cb144d5643c90b4e16b3)
(k 7 12 0x4fcac8595e5a8c91a6b54f90934c485a70b59842c244ad3e27d1742d564250b59b245ab352a4bd2312f4ab4c13e956484fa55a70b15e34d3efb5ecc42865622eab2bca91ee828d3979358589ac15064e4a1217314aacd922c44b5054f9318ba42ab66bd43c89b2bc9f5a935038a0d3e4dc9c85c84136b318cde42c9f41ce60a152af04aad479398b53193141a7df70d))
(br 122
(k 6 10 0xa9254829f69f12954abc2129f95850d7cfb2be2eb510b6490943d0b69acc2866348cb334e421a723848b316648552d31027b87858a6335166262a169be449e6296b4616bf)
(br 104
(k 6 9 0xd30a9499a6fb176948448af2ee47451f61ed7e6991b357cc4c3c64294890a5b4317ed37d8b32ed2d4752989c3c4c53a4d66f0b)
(br 152
(k 6 10 0x334bd06585992425a6b3069882bd84ad45f8bf4f90b599232cd5510b0bb89a174532afdf221669c5c85acd6aa10d37da264de160cad32522366ebf324949359bad61295)
(k 7 10 0xc92d4bf12b7d9a6213135fa3c968bb2469b2fe0a2d612192fb4250590cdc3245995ed32fcb58787da1e9b226d382ca44165642cbb7c85d90f16b094157e711215fc2c20abf2ee42256bb7c9669b0852557e4742cce7095ab4e92a1))))))
(br 141
(br 66
(br 94
(k 7 9 0x12a8709ea550ed310f0b12343931434d185a6c414fb8b8871be46a724221f094a8fb42e62485312630b20a8789cc3e1671928d324e549a73f47c3d8ae58c3e1aab20a1a64ac2cfb98869c2cfb06338c164a34c3190669bec6990642e43058694114141beda29f)
(br 100
(k 7 11 0x950837a9314a869a8469a5441c6445d353993541bd5629f2325849546447bd4254fb4164a9f9a827e324961609fa0bed52a11099e9524da169590869a173115269a17251068791e4fbd62eab1363f827ab14a9fe2e15385a8469a169537834e2e9dcf50e09abd52585c3d1f16287090c2d421eab12630b4a9bd5604ab4e7a7aa330923218e7a46525a9c147a90592c2d3eb3)
(k 7 12 0xd110629c830c641bd60a9f1054f898c5c2a67e8726c255614c421e6f4aac61aab0712c61a27b091f685cc52a4bdea4fc98c5d429f69ad4858d3242485a30b3788310b689bd624ed0542cd343854e330510678b440e2632561225446562d185a0ad34f90521a9fa1c9527c0e24da2f2587a0a7a83793f538c9253d51985b3556b3)))
(br 100
(k 6 10 0x82883335ea4a90921245d0b34e629525629e838bbd56a9f1521ea638babc1eaa90914fa566a2166995295908712a4928957ac2e2eab)
(k 7 11 0xf582a7c3d55268a2eab13f5593e071a8bd62e04ad4c4ac2e1aab25e2572f848f582a160c2952a298c2e1a9f69ad4858953456222ea998ca9a0a46505859cc5b12f3dd17416a645c464da99cbcc6fb0d146616834f82c6670d152689272a61b5310699c5c4162e4c4b1688b116333464246730586c2d56b9)))
(br 100
(k 6 8 0x9f05d4593e7cc2c13a739793e85aa40a13ac2df218e2e1f552af1137c89f42c85c8434d0af950869a155244c2bc3c4f953170a9208a9bd54f48c2d2aab)
(br 92
(k 7 11 0xaf2850245c50c2d2a6884abc4978698bbed0b54a4c2a52786882c36a641482d4c93a33138b89ba0b0d13982a27170f296916579524b52ad185aac049aa53597c65f686a0a15641c148cbee2e46441c14ab135a1afe169f)
(k 7 10 0x216f934440b343fa1695508f1284955483e4d185a84688f93891725a87b46169527e4aaa556bb1154165e25e9398c93a0c97a4ed3021a6e661d48769a86163444cd272193749d070b1a27c8f749d4f0af31b44f985a847b90f44ea61429585aa556bf))))))))))
(br 100
(br 85
(br 86
(br 124
(br 69
(k 7 12 0x2231f12b0f089446bf1322a8788f9f6cd8895f2672f89892c451543d132128892e78a2a66c7e867111d97a4a142389e31f8a9531272f17e9793790d0e1e214f1454428e3394962e47d1d4d444c548bce48e8719a8f18acbc788e32589b1449442a84929c65e49492cbe2227a90d0e1e58e2e4752589bbc969332672512a5f99a2bd0c7aa4a96a2a1c59b2f3b8f5496a645499c96230b)
(br 125
(k 6 11 0x2229b3144e6261270f042cfcc624ce31366cd484bd499a4e0aa3cd0de29bc547890e4f8714e66a4fe4e629134244cd134249f3f1368f0f29fa129f16f3ca12ef428ef27d3b25)
(k 7 10 0x51a84f125a47cf31112f47cce3c93a275df1308f1114869e973cc2c0ee39a4c892165e28c859288f1ea92a4c3d65e9291f0b0f247d464eb144953aef29c5c8a8ef0f2717a84110aa11134b9c58a12a730c5908751b562114e29714642cef589354551d38a16864d5158887944c5088fa995588c2c584e288813d3f62a8c8550c8e4b09)))
(br 136
(br 119
(k 7 10 0x25c1ef454256b2d14111f7bd75162172147c42cf6121ef5d1197b8899ecd56b1d039a556a287212867310b398c35d4590f22c89cfcd324289a5f0912f84c750a42d2e0973a84f4296f47d473cc849788b3da55e325)
(k 7 10 0x38ab61cda6f73ec464d37b9258491312a47d19388bf46e26f79aacc8989543c9b7d843d3643da709136fb0734590f4292f0b92c8449489cd5f684c5c45a2622a4b9e49526b130853084bea6d33cc961213e4bc9f3887127d0b3524a4aa6df6bd))
(br 133
(k 7 11 0x11d9089544e6a22690cb51d7792112eef1133bcd5159791d456360bf106633522630942ef21e3b84d53223cea8b21497a8eac9e4c32192c245f99a58898904b114346c698f23bcbe6258d256619c8f46c0ee7959cbe2e282790f295142f72124bac5def5)
(k 7 12 0x22afb4244d52584a7c4846184af4879257abbc49566495de7b813669a8258d261eb31167b962ef7a825f194950a4966ab32f5210b147e864f5430858cd4e5e26f2f8dbbe131d04a99a939284fa832511b4953f157d95b19a97a4c27e4a24e5efb7a85a9eb1910a24d338aa265eb14ef07944d1619d0a49b4c56e2a7a9370e62c50b3d77c6e1317))))
(br 136
(br 74
(br 102
(k 6 10 0x13525a5152d45be45493f3e536057389dc9b0aebf9abec2a5ee1528b7c91757d0f2fc21946a90573da6df73d26aa1854cf44ce6abf21e4853f97a6df7250e222cb292d5ead67e2168b1524dbedf301)
(k 7 9 0x1011f27dcf442e624969a1a49b0a334aa4ef9e9012aeef96ad449c9b9688516a36cd60245c9b9ec14928fb98a022162bc94af90b998b52bcc4e21de6f489131230922a26c2bbbd0afb15331a261c6862134344e168b0aa84ad4f6bd))
(br 94
(k 7 11 0x48c57d4d7e9110e8299a4143ee7ecd4d88b1f73f5fa144d8d38982d63af777869c4c215f6ef3d89abecb52265fa16628913614ab522d121a73d13627e9b339a72509899b3f27b1b4dbec21cbf2369fb35366509fa6d0e1171d5f88d9259fa6d9a7113513677cf54a8ea250b01)
(br 102
(k 6 7 0x2cc1373f4d65ea922e0e2f75988f26a7b9c5531916a42c42a6df2194195073f0f7328a52d45a916659fa3d5301)
(k 7 10 0x77c748e8d32ccf93be7a89036c74439ef35428195ee2654111e659fc7552112549371d7c847bdc428f3250897ba65df01047bbe3a047bdddf1d494e213226b1d38acc1ee23e7e658eaa4968f70f7479963aef8083691310fa1a5f019aacc8993122669a3dee574575ef012267bc663a23a8f9ebbd12b5))))
(br 81
(br 124
(k 6 10 0x29445a2e5283890a44849c4c50c7e73174958b1d24a495a645c8b212809dc9e92345d1f3b97f2562a742272f7d854cf438bd62ecd)
(k 7 13 0x82a544aad44652582a74cd11516b013d67a032a0e4b016683dc2d4ca8b9788b097975164cb143ba94388cab59fc063aa92021154ab14cd7da124263a2368b0cd97a13190cd8c92f62bec3165e4b49d3363627e4f2582c846293d15ec511b47b362a13dada261dd3d4aa36c5848d31a73d2264ab143889527e4e6994f1e27762c94389624893e49c660a1c4c546493d6d093ec9e9f6adc6c93a3254c95eb17))
(br 76
(br 146
(k 7 10 0x20243deaef1eb1724e69a2e3144a8eed390c144156a212ef62885a84c590885a2c3be02b54acb43bcbf1213bd2380a0a7762a7482936246c55f92f4141356654afc54a9497a0ab57ac743890b217211c60a12a38c2c54a16a0c5deacd)
(k 7 13 0x25496a3aef62c241dc77cb58a26c77936b517ec58ec044a84ec858a23ab32da529f72180c1485a3a0772fe162ce0a4a9b44ce031d216cd9a896c741de5b0b0399de5b097790b0953699a9324e54acd338bbd46299a166779523bd6a2a4ef62c063a2544ea2ec509b34cfb90c060a1eeef26b0510548c5c599de3c62f2d078afe6a202f777a2f1d08f8bb35eb1b))
(br 141
(br 66
(br 142
(k 6 9 0x2244960a84a84242ef84b1426e5e49d7e2fcb5a48c5426421a6b31124d8c55faf421d6aa99f884cbca097a1e4875acf41956af777c0492878c3e6a2922c61680ad5de5262ef5)
(k 7 11 0x4fe7a3ed7ea921221e9fa1c62afe02bd1153d5f613f92af60224abd84a7c3d5eeef062c245fc057a28b213d59b0b13e62915495e21df3d17a9eb1612245150b19a952629df3d216cd7ac5c808a4acd177a89aa2ef54a85aa6a4951934e92b31a7179e834e2e9522c225a69f4e8a11eb17125509254d92541a7c46421a1725a989f1be4eb36689509f42ce3250d39e83895c8392c057b05))
(k 6 10 0xc5266f50fb908c58bc143d5534ce2f3d2427790522a99bd62f2d02262e9097516404f754862a2c7aa02a95287ac5c93a7278bbc1b49b8086d7aaa56b1d1059089296a9ba830154899bd62ecd))
(k 7 10 0x45c34e0a950d37ca94b5048616f9528f945c4b92245c2d2a5acb4629a644e2e2d4459225aa56165d044d0af922680aa58a1f3391525d52889c5c0e23cd4cae85bbc80a26a95ac744cc938089f8291324e2ecd))))))
(br 133
(br 71
(br 79
(k 6 10 0x8aa4aa50d39297e465630511736848a548da14419f562234f95fbd457cc64650149492c5c8c9eaef3983e9ee82c64ab91b7b9258bbd50669ad49293b18c3d51539927172d8635f895485a6ad)
(k 7 10 0x18a5ac049289956bd4529250635fa560a23a8b24aaf125aea3aa96289507524a9984a2d5b210c618e26414f5418c52a5271702965af560857a94549173d505579f45fa764a4543e91545a2ef511618e768bc955af915a4bcb118d6a22644e4aad089c64ad31ad42870956a4ac5099a6ea198c937bbd55eef))
(br 86
(br 78
(k 4 6 0x2644bd3f171235053b45e4af9)
(br 141
(k 6 9 0x3bcf645abc5483fa557a0ce631ea6695dde9b0953f8455164d9d44d9094aaf45fa64aeb30d691877a6c909df431df23318bf5991724abd1de3d5324957b233995b255250994abd5a69f)
(k 7 10 0x4d9672f11988a8645c4c97ab5d3e4a7f05ea5cc6334794dbbc97a228aa322075f2469945dea50c91a2ef5445de1a72145c90a5e4452abd92a7c59863458f92f4634d88acbc4a99b254981fcc6b30ef25ebd2ba6c3e4bd45cef9ca4a34d1397a4ce737)))
(br 96
(br 122
(k 6 8 0x116af26c1bdde4f8318de7d599cc22eaf11931accfa1264d84d8e2854fd4e3a811de1f4955988ba7c2b8de264b54face4e2cc4fc5e3b1b)
(k 7 11 0x1429f02652b2d7790106f96a544741cd2b2d37a6d663bc1e536b357897c0483a4a954fad42544f93709988a51364fa551d0b32952a27d3b358086520e9520e264caaf0711cd074aa7c9b8529f64243c3d8aeef1fc252a2a5f2339a7d2a9b92af427d6a22c9f4e8b326abd14a5e93a8b13e2766ab5808a51365fa5452c7457895107074f92f1fcaf14a1c6529f4daf43f8de8197e20e954fa764b05))
(br 76
(br 122
(k 6 9 0x54abc26c9f5a897cb5667309acbc57c96ba6682157e83d4e3a8123a3bc4884acbce6b3968bf66ca42d53e1a7275983bdee54abc7baccbf8e841afd9b1b)
(br 130
(k 6 9 0x292b345c4b6528d9495ea2e2cca1316430723aae99a2fc4a8fab317e9baf6a2334af2cc0e2af27c82bdb08cd19b1b27643250af909074951b5992d26a90cbc2fc9fa9c9490885a4c6d7b01)
(k 7 10 0x2f4c501e52a32a4227ec2415ec947792a46c43e6a955e89f2f48dafd9a0954fa5ebd081afd7a40d9b2992c444855e11b5992f46ddf2d2271d5a89b152bf6285fc949797e9d0635f9354b65f3725a13ebf8ec6d7b01)))
(br 131
(k 7 11 0x125081379294fad45aa36850fa4a8952949d9292524b0542c8425290c1426caf27e37013e88acc4a9c056a0fa38c1420aa0a15362153e4ec8469838c155e26c7b5f91b2753f5392af433885378529424ac14f53f88d1029357820e0b1b2527a85997b1b829c53f17)
(k 7 9 0x6366bbca92424a99a4060abd08322d525eafc4d8fe2845092acd37acc8e8bf0839dacd9a4ed177a9013d45fc960a4c44860a5fc946697e9294f4960b015ea7c12a9f5a877a4a9b24a9f5e91d3344fa02bd8d8a512a27e06b511d8085793e4d97f2992af4f711))))))
(br 139
(br 79
(br 122
(br 141
(k 6 10 0x13d7dcc41472d78a0a234ad7dd4428cf129436a14cd828ad7dcd44194d1073d2b546584519235182c9cef)
(br 120
(k 5 8 0x2e99a56a8c12556a4c56a8df72f27e19a46a8c1fe5a92ab45a95e71a885193238ca5154955307)
(k 7 12 0x41c418e29292aa315e54b2c2542a56a56983255182b4c1a2bee5e544a9839cc97857d672f6089512a7dcbc49ca91c56a669234ac9546334a895e8d0a394aa60e1c458982950b1549f48d65a0439871518a8bee4a20ca98384250a214a93eb2d075889324afb568428db191f72712a4cd6a7108399bbd828f)))
(br 86
(k 7 11 0x928d38abec518d33be5f0905a9318aa35190e649bbe1228c93455f68f0cb8c9de183257ca7427a93a6a24b471cc7f69c55f648c988859eb4c69c56131b10749cef968b58e9075262a52ca51233992621546a90a37dc9c919661cc937dbbc52b4e4af1)
(br 140
(k 5 7 0x28d072128f38ad4cd028ede71408c107d1476f38ad51e32d3b05)
(br 146
(k 6 11 0x8a9dcf10276569ea5434e227d5a84bce7115ebec12ac12757af91462f4719a85a8b34897a77126519672b1833d2864e242a89f4218fe951823ea74f169c145288f4543ebc55307)
(k 7 10 0x7c8cb16a5ec6e2a32d1b14665a36d325e34e36fb82a0e951152757a2cca16696a11b9aaf4889f2cd10746d7a4452f41d1b34d6b154acc42bd1117a5083fb4d2b1b8a857d2acd4560e0c15e91b8aa5612454a517a957c89ac6c24e956096a8f0832ce3620ca11f683a558227460a55467f09d51982658a332c97a36c14ab4e0b3d)))))
(br 81
(br 73
(k 7 10 0x204a9078ab5163d4ad4a8f54dc7aca456bc55218a82ce529062be55a9d9f97c4a939628fb2d63e52532cdc27f257ca7434cc652bc55a7f1024a952234cd254829ea62be44fdf2a99b854b3492952304f1164574aab5f68f078b142347db15e2ad45902af)
(br 67
(k 7 12 0x274334ad3d5667c8f55495c328b5335021dc204a95a98a832b93c628f93d44f0c52b5f7832bcbc0cd38ad5022d4ad1f2c53d5528f212315ea7c841d52f59487aad4cd408f94e925152f507554ab4839257cb15e31f142628f10fb8daa4272f99b9f68b5684dcf144a9492a0e495eacd1099b87a8cb5178ab5667f)
(br 71
(k 6 8 0x23a58c14316b70914a469ea3d5154955a4953962be42b68224aad7c8f50a4bd636cd2b562237153d51afb)
(k 7 12 0x2043591d334ca0cd828fb7ac6c234b17aca4ae5f1093d6523d502494f531420e4b6265f469a6ad78c7c528a1668b37a84e66e69be47ab052a46cf16283e64a11d454caf99ccdc45458bd5f71b1129ca363c8a57d9256993734e3e23b39afbc55a7f1ea5a8a52458a4dc3e66ef15688ac24f518a7abe51aaf))))
(br 87
(br 73
(k 6 9 0x7aa0a58a0446bc41e27d929ea9917a7ab0452a0a204a9225ea204a962a3c7c9e22748f08b6287554bc4d6ad)
(k 7 11 0x234059c14f13eb4e4a7aa642f4f54150659b04454f94154a5a88d2a5ea44c7aaa4899532914254a058acb11a20aa52d450922f5609053d5322348da2d5a116570c527af548916469940bb3d2850562899162a97aa05960f956c845a919316730523a5a98a56c4c41626cb16a414fe314b599a0d1e63))
(br 89
(br 73
(k 6 8 0x12abd33465bd43d53283877be55a3e5053d47cab596650f560a0e0ef3ebd5968120e43c474a8c96727f1ea92bbd5af1)
(br 67
(k 7 10 0x41e4a1a677c957a990f9698d33be4a0cacb8ca94829f241d9aa119a3e64a1f331448d31fe0e20b1b41c7c897b4e0ac11a677b2e7a950ef8d8a925e87bbd325151b608ef65bd425f0912577be66e3d5351eaef8d888a4aa522aa91ea3e64a88bbde2ad)
(k 7 12 0x1e2a53d47abbc2556a7a97c3d59634c3360ef18f89932e1e770f1528839eab14a99a11b7aa5582162a12127c8f558a555a7f020b193d516cb52882b0477996a53354221224b2724ad3828ef49deb1b0ff070f95e841cfe4bd0769cf60a54c42a4f1b7ab042a47cb4e2a8283990aef7ab2d2a1e3252f51d0d392c14939de54bd5326f)))
(k 7 10 0xa19ea33053d4998c53be3a20cae4687dd4cc6b51ea409052a63bc8d99bd52a12b0512ab51f6f531ac409fcf51331b15f20fb31d4d337aaa42560a7a847be51d275520d32752b051de0ce8d1f502212854a88523552f55887799c2fa1e779cc62a755a93)))))
(br 145
(br 79
(br 120
(k 6 9 0x2021a67d92c142651a414faf503eb2deab10ef7a895414cd4d925888f519a954c8f513a9551ad41de1f5f325888f511fa891f77c9606ad)
(br 141
(k 7 12 0x2d63a10a5d5331d14642cf5ea66c044f5157d8a88e30512a56c264a0fe952fc6690a2a47f216a69b0f6358a949d069d12a5f93613351336927380af410abd33602292952f43f9a67dc0466c660b2120a0859e93a5ec15157d9193d52584cd415af7888f53348ea7a33499a09a6b50d64a9ee66af602ef)
(br 148
(k 6 9 0x5ec246697b050cd92892af4b51255e96a953dc445a866c95ea3ed0949438a22b54aa8c496124641c57b2582b042547d2760a20a7d2c5eacb)
(br 78
(k 6 7 0x56860ab51992c243057a668b52f64a2d422582bda9c044a93216a7dc05824f501465964043ea3269d864b05)
(k 7 10 0x92af5053d47a8b54aa8c5e84f52f5ec94fa2d4544ef92a7abd4ac44212957a8955a849612955eb048a881c947ba4aef88895a627aa545ec9612ad0fb9e9051831907184c956a4959a206991deb54f465a34549967d146cd7a8496068092584bd480a4a16b252558213292a54b5335462547d65c16a681)))))
(br 73
(k 7 13 0x2541f5034ea94196f57c8c11093fb2d2ab11157d9254561217d37494495113c5f61fd32958192525f3724af17cab45183fa3ac521e1326b80a75960ff372741fdf643d3f92bc55aa921e978738898212f84cdd5abd12f5ea224453727487a2688842964a95044ca54cd44e4af1568b1092c3de2ad65bbc4e95a11378ab55207d92a64c12b57a17b111e27bab5deaf)
(br 67
(br 95
(k 5 6 0xf50857da5481873275f2a10fb8d901236f54caa45e8bd424a3bece6ad)
(br 81
(k 6 8 0xb540cfc568b540c7c56846bd4c52b61226e78ab5f6f91ea23e9fc044067ef55a93d1018dc758a23678bec9fad55aa9)
(br 77
(k 7 12 0x3ec6591f43ccb22265a556a2d443e4a9d6087aa4a8fbc55b031962758210392a7414e4a455f6f156be43ecb58d90133446c27cbe031d4c92f4951b25e87a3e474a087d09e718ec967ef156aa4444828c184a23250cd8dc067e24b0542446c9f0197a1e26f0115b098faf43d562182132a98dc0432c457a3c51120624af1889f478a22990f192bed5a4443053a3349eaa6370121e27acb8093d88bc56aef)
(k 4 5 0x80a22ef2063c5de1e24ebbd6acb))))
(br 87
(k 6 8 0x314ad20b53274628fb568c52b64af11e211392bc55a628f715b251ee997abbc20a9b10592a029932884c95014093abd)
(br 81
(k 6 10 0x22a669e31109d7d96b0513a1d55b0920a668ad17ecd7da132109d24a812327aa029295e7e21278ab4fe252c116a628b53153a56c963f0308d2b462a76120cd5fd1456bc5f6f9)
(k 7 13 0xb51de4e8f93bde2ad078ad49d829022127dac4242789fdf60fef14cab48f89eb54a865ac4495e2ad7c8b113a1fe361fc92c7de2ad778812744093b2f09d80bbc279df47252425014ec7c194ad929fd7a9b0fb5895a284ad7c97abf))))))
(br 79
(br 130
(br 151
(br 105
(k 6 8 0x90bec1b61218288a25f73d0bd388f13ec941f53a1ee715ac6424a8f5295e0e6990e646d2ac15988108f60cad6af5)
(k 7 10 0x9d1ac7da245aacc4ea4c12701a784ea8df62d4bf2ce4a2d4429f4cd112214fa9d8c95424cfa24c5fa8c4ca1292acd2a4ac8c925466575328c9286b8cacd6a20292acc929cd7a710b52f64e19ab124a3892a9aad480af6a616a609274cca51b0bd2d5821cd3242d4d6615e5ec95090735ebed269b))
(br 157
(k 7 10 0x9d1c535464255466591ed31ea928c1276330309d2fe027a9013d5195a827632c132df63048f12a3ea745abc64b2711e475250c65aa4b27466a61fd27466521665ac9de3070fe8c84f4fa7f698939a7013d5195a927243191664197f3527a1f4c21f53a21939214f13fb4e4b1b)
(br 169
(br 141
(k 7 11 0x166b516a5e90912a479194d536b520253d254a9014daf4e624f2b20292af5666f23215439a6c5e9c64abf0855e84e92b545354aac4b50e24daf4e6fb1ea1cc65abcb12f4fa2c260aa2f50bd93c056a3d6122753d202bd7d83c52a214fab30faaf2929a92ab50414a8853e86090b2b388854daf64ad3)
(k 7 9 0x16b1907b7d8a35fc949288cb05ef2b256404b58e94f142fb9095192892cfe33070b32f60e6582757e5997b014c883c6488c056a2949d0a30facb78acc398c22193abf11e34cfa268d34e847b4caeb52f64b27))
(k 7 12 0x2223049d6594334e4b2b19617b013d5324056a7d859bc64b2707da569b50e5278c1c809ea929f61672b938fb112508b54a8bd2d4e21cc637d8951c57f2b20292c86862545252afb13a5e961544e32510a3699af59a8424c6950c1182899ebec7d96b01166304854ad6af510a3d5061eca52f4854d842af4e218278cf52d0e642af460a752a27b490c678cac42af5213ec95a71b))))
(br 136
(br 120
(k 6 10 0xb511d2547d5a85aa559b2507dc551daa866c1cfb3be7a0d39fa4e631f74726697aa68724e34e66a3a5e9924e779a63bcd347cee4aad)
(br 71
(k 6 8 0x955fb3422e7625483c957e27697c95f63ecf769ab47ba027d92f27b013dda61a7093ee5625efb232f709b019a93b4ad274bc15b2f69bdddeb5)
(k 7 10 0x97af42f4cd929f45ea2a40c5ea8e97bee4a28d9a951de22aad8489ec55f62d515334978c133485a9af6024645fa127da54668632ccd35ec04931b080a4b2f388fa2132f0ef80cb5250c69a91b77cf52a16a954059a2369792f46cfb9ea547d8fba981f68afb97c9412a42cf49b2fea7015e9271257dcbc4bda67b9de26b157dc6d5a73)))
(br 124
(k 6 8 0x24b2747c90856a74f18e856a7456bc64b0324a1f697c94ad5e82b5f72f47deb0924a6587dab5e315)
(br 132
(k 6 9 0x8f18ce3538c91b23683d4e02b50bf13242c6e02bd0ef9791e3bd3a207190b1a1a5f2b41c34d8325a99353bcbf28e97b4e36ad)
(br 128
(k 7 12 0x10316b3b05f9473b93a07254bc65a4a2d460a7417f2593a3e7626b332d4bf97d142fccb30606286c117a5fc964e08f52b05252642cebeb52f65e2f49913a5ec942ce7e4e91eb583d4c1ea5fa664e819962fc51ad65ef10fa2fc215de6f1ea7da6883a94f52fe761a6ef4c818ca320d5269cfc6987bced0a4cbbd6a16ac116a991362cee6419a65fa157b1b)
(k 6 10 0x46d6a26454cfc1c56b2b2771b07ba5f273797e10239d0438ad6bf537ac1c16aa32c4bf13265838ad547297a9312627ab2c5f9271533b56c95e303))))))
(br 73
(br 151
(br 130
(k 6 8 0xd3314699464ad629514a2853a1f69523af55889d3155ef909d4d880a6c928e2c557af44a8fa668cb23a5ea64ca304388af4da6502b3)
(br 124
(k 7 12 0x2b4b37a8c57dc3d094541627d7a887aa58a569449b8c53d61e3344955af188a2b3b1256299a43dea1f687d4c928f587a268acdc92a2af1569d4455255299a7a98a4250f1e2a0a1292c4c88a26fb56a1c3993abd)
(k 7 11 0x15a92bc449478a661e599def51250a5a6e6562a65525997b010b310aef5698a182ad4057b092022a4f18e87da26ef0fb549de8f1254755277bc55a15aa92cd9a2b42cd2a073879f69b34cef92ca57b11)))
(br 157
(k 7 13 0x1eaf165c3c3364b0105f4954703047c0525a9c1c92878c0e3a19656bc495a3e2a304474ca2a4b14788eab5e2cb87be43d519232fb60838af4a99e2b38387ca949d12ab124e4a4f187acd962944aa74bd24eb320eaf92c148299a5e84a99b250589fcaf41cfb3beaa41d0f3be7a34cef92ab5e2334ad15e56bbc56a548e99a56aa51f11)
(k 7 10 0x44d9692c05091830317a579094e854bd454b1653071f6929151e3130fb84a27255683d69a5ec75136091365be42ce4a2cc9493abd83895049d2b253facd9629436a5459af4425254a92750a75820c52a7255ec1d5f0517a3bd5a0711ed7b251662cd7a41562959487795f250fb494fe5792577ab5e311)))
(br 151
(br 61
(br 124
(k 7 9 0x56afc424fb588f1568829eab124a87a12ada99cc5895a125315e2ad5f88d0f1658f156b155f131ea4d97a1f69b5891318afb494a9902f557b4c2b478afcd34588d2b45698a9d8488d3342be0a9d3c5f6a3)
(k 7 10 0x4ae1282946c50fb56b4c2b4e619afb09966afd463145a93a9b09d5a98a1357ea31a62fd472182a541a70912f1156bbc4b88a9c4c52029d57842501416a69b39909132425014698aaf898849258892582a6c3ee222b6123152582abda6bd))
(br 89
(k 7 10 0x4751116a5e95b130bd84941425257c913494bf26d1982cdc133015e9194056a43dea7c82657a7126c89a7a7aa32d382a0480a1234e2234c3d51969ad48cc260b1b0b50a93367f2588825582bd8489b34c4d8bd255a72524a5ac660a2650941c4960f493bdeb29)
(br 81
(k 5 7 0xb54960e494b5808669c43c5f6ad88aa44de3e45513a0889ab64a116ad84889ab5f6f9)
(k 7 14 0x152991e2ad20288ccc3e55a3e5531318a3047d91345ab5f23ed095e8309117d9dc1f29d92888d5df7530f91f31356a2d527318a11378ab5f2222b52b47377b2c5488b21f535e85497a7c9defb0445015aaf4a94c8f156982330a9889f25ed4c54d522a7015e9537c9de5399a6c16c735a8bd4b895162f93bc54e0e7c8b588aa45a91142892c15323bd3113b2560af536d3))))
(br 124
(k 6 11 0x3d4ad15b0f1964e862838d0ccb8aab5e31f07a98abf1e2b3879152742b62af18fd048891115b1f65ccc4e8319962956651ab5e24fcbf81c942b57e4fd46fb)
(k 7 11 0xf5459a613d56bc5670f032de2b328e3e2a4bd27e5facc3d53d59bbe370104a4e2b55197a46d2959c1c2b5e21e2ad305075f8929fd47030b5808b3166a332851aa4ef47877ad425566528a93bd6b250a3549664960624ab377ab5e31124a7d9191fc58afe062fd7a495190852657e4967f1b0ff0743d6705)))))))))
(br 94
(br 136
(br 85
(br 86
(br 125
(k 7 13 0x45cbc9f42c944fc544f97e54d258784b90a44c865e214bb17e489ec49ac42fc4f45889a668b3985742848cb5772f10a39a7ce33511596a5e2c4bf3dc9fc4d2f9a8a1d151513e51d7e97cd66628a85099afce65dcd45fc56be8d0951259f9ee7142925255229b02bc6d234bc27cf24bdef25429254b52f5d93b1ef234bd2eef)
(br 119
(k 7 11 0x7ba144b9e41e4f736a4426e5a698973c869a468527c97a5dee6125a8d86d29c5c43e7a11b87cf66a21e2ee2f3d1760eb2f4bc4e5a079a9c3c488f32d92c24898af9ed2e43c21c7b9fa364f5257bc8d0a44c2dc8c97246873c821e6a92d4c3cd04a191757e272d13e7c88510a798ec8ce6a70a191396a54935d92d23e97c252ed1)
(k 7 10 0xd109b87a17550a1a2c3ca9e2b1f44c48d1faac349192d9384ce467922d2d8593f4b5372521a34c1735d69c7c5fc4d1647d4e43d2713e22c915fa1f0b2469b23e878aaa429797820a148b4fb4e4af7069c5e2a34ca1c3e6a29c48d1a69c563e514a0839913414b65e5fcd6260e75315387a469b0798790f2bb2f96c2c1852e4292221f533cb4e4b09)))
(br 61
(br 105
(k 7 10 0x12224497298978481bcca3bc4c43caf054589768ae45290a404ef2b880c7d5e47c68bbd01a18910de4f54a411054894a570de2fd7c4145a94a4fae88bc1672af89a24688d17788291d7bad4d18081950e8513f388717ba464a9b)
(br 137
(br 119
(k 5 8 0x4894f0d1224bae41e54e7d8a796a5453846d0b3da0842cd5f611786aee5a891f625e822ee5ad1)
(k 7 12 0x5aa54116bf2bc344bf4a9125747c4a912f79a98c5c88b2d52a5049ac24b54492d2bc50e5a95688afa2d7f0b16a45882a249a93f22e0a54d3f92afd2223e8b04497ebeb51bc96b4468916bf4a9c4112b53463e1dc21d6a8925a9aa3e9fb449e344689e50922cbe0eab926a8291f42d6a89578573dd093447b95f85a2d7e8d))
(br 145
(br 119
(k 5 10 0x10d45525214869e4af22e4fc792be4a68c7c68c2c9f8f21e52ea70959e89528e9fa6e4af7)
(k 7 12 0xfb1222467e57c043c95f251a284868c05768f9534fd4e2e50d0cd5396b01a88a70a73c9ee57a247dafc8fb46be8d20240636496122bb2557892c263e0e69f5383352afb2133114e8fb443354f0d15e96a7e7bc06be1cc890cd53c34335f65396b010e63695e3892325a8a6c2d4a786826d6a7180c9c4356a4050d68842a7c9116a68a545a8a75110225522a8a6c3c95e7b9c64b0b))
(br 161
(k 7 12 0x254b9344a288a97296c2c9ac3e1331172688d14d91f414e212ad12fe17250468ca42cf4b92561215312a44d7e1f3d5385892b0f27a97cb5a2ef0899691b4b42349b9e8a568c3d0e3448b2d45aa7a2d65f2d4a91b2364be172d16a495a30f66927071a9c3c3356a235172f82c04b799aa3831ade5713622d12a7879470af38dbe5efb)
(k 7 10 0x11b1f203273bc23602505df1b2625a94f3bda30b0afa3a1e8f882a362e20292c3e1763077c2e62254d186843d36b513587b460249c77a1e5fc2e4a3dc5468e9b21e4bc9f2fe8e405ef3512eef7d92742cef0e285896a25de5325a878ef4063685a6c8797e20238cbc38aa31b4d87bcbc4a97253c6e6a1e49521c4a912f777bece753)))))
(br 92
(k 7 12 0x3ec69a2c3bdf6879430df2782893952699df6b17e77d0e821ee45d5477a13410e2fb07189a4e22e8669c165e570aa8cafb13f7da2f059a8a7938329bda60a6970a6329bddeb10efa28b19a8578292f43cef298ee2128315c715fa345f887cd5258483a94331afd170b)
(br 128
(br 141
(k 5 7 0x5d51d29ea089b2ce7b05069cf60a2fe3b3f0f78ebbc9991d3356a27df70d)
(k 7 10 0x24687a9d0c4f8929f65a9c50f2f23e87a1647d3f43e864e47dccd0f17f3f97a2c3b8ca53cbf388f9475123e48d0a9d067f1d29824b239f93599d849a8b39e8fbaad4e5ef71054d90f10f3f2990f27f0527f13a1b4c8fa4e45499917359795f1f32327a9acbe7e29f3317f2709b8e89193cbf46cfe1a49c7d97f3f12a468fb4d891c95050fb9fa4f5538cbc9792f9a92f9e93d42c4fce25792c3ea667))
(br 134
(k 7 11 0x21632c944f6be53e8a938a79f82792e7949c53cfc8ea171b77c8c495139f86f2d5257b844ad5ded3053ac48d9f97e48ca7a2f1b4fc14234b19a95f3788d5f89ac6d3e27a793dcafa473f27a3ac6ddefb)
(br 146
(k 7 13 0x27cf917f2f1ef272127b9f254d234f8610c25797a6c424f74f9237c8a2bdd093ee5eef0a9c2497bdc8f97e67918458af4354e1f0b21e13f3ddde69be477c2c59cbc9fb08254cf0b43c9793f05a78a9c3c829f72f34c4154f514a2d565ef724643c13e5e575f24fc8dee48cf727df610c5727e0b3f4d8570ae4fbec14e164fbdd7e71)
(k 7 10 0x22e167c91b8ec4c9aa12bf14e22cf91ee7caa4d389887c2497a82246b55063af71f228a5b21eb38e9e5df3d21627c4fa6cef7d8fb9a8fb8a8fb41453a125aa0a4bcf927df69b2be8baa68da467d9095abbe7a95)))))))
(br 92
(br 61
(br 79
(k 6 8 0x1e492c2441cfe425de22d0985cb4a9a869189754c8348e16bf1471c66a25e9777bec225167da4e41c893f86f1fc22c9a2acd453d0ce305)
(k 7 11 0x85a26839fc486171f276ef2123ecb1b08fb688fb11584d7d5a54e0f2f0fb1a6d14b93557d0742c95a0e9756afc8286997f3522e48c16721df2326a858fb699de938a865090cbda61a67d859ac6991577a4d2eaf0af22e0a3ed0f46851e569fc164e3ed0f7790311a77bec388fe46c162e20a14a4050332d452e7f2021948982c9c3c92eef10a3bcb18a9156695f82a3646a7))
(br 86
(k 7 9 0x20e11ad3578495a696c249697e8b4bc2c4cce63dd091a297918630f7469cdf63ec7d0a9cbebe40e0e49458617154d6668b5fa7c84a6657a1e2bd0f14a32cb52e1ee1f52e9f22aaf7d899a0f2f1359792f35abda693)
(k 7 12 0x58b4d0557a4c454a97d87f22e0a9f035ac52e5387da0aa78b89708b54afe1642c3cd4c4252758c1457df60f737a7f270de8d828b123437d4e1e256fb1627bc3ddea70b1af9237782fac50b97b4d2685)))
(br 134
(br 145
(br 61
(br 119
(k 5 10 0x32ac49f0ba954c113d2a9e6063993f514194ada2a350aa72bc4eea2494959695f53e8a97)
(k 7 11 0x4c9f69527e96c046692ea725a3367eb509b29d3f428af06f2bd4f2d4ba068d12e5797623e57a5d4e12a99494818794b99aa73f83fc0c5a94e57a5c25d4e928715ab3537511014d93e41841a7e2e20a9b162bf07182a7d3219496a6c4dace2156289a34a79451f51227d3f4dc154e2ec9727c44a9c53a6d6b2715e265254b8a7a64d14957e2bc5f99a9f5ac2c6889b5aa4ad3))
(br 79
(k 7 12 0x28a9b09ed150a19b2d305363b1364cd0a8f9cc21526358a92bcc1215360555492e3c8794298283136d31d893945859e48589556cb4c128ad339d5c85a4e778cd2a4c12168541933698a2984c12144db4c9212b5128e80c9c66c2c9ebbce71b)
(k 7 11 0x1474cafc4c8ef56a5c2c5de10a675fa6ca3abc548a95d8d34b95e1f246d3d5f11268883a7c9c899623e4e6ef53882a3466be43292ab108d8283ea9c953bd62c14d9bc2a454a64ad5f8548e68dbbd4e4fc4696a8fd450b5d8bf1763f952494c15a8d342cfc9fc7c9f84296b3f8dbbd368711d54d4e19d623f846952255626fa78569327f9f853085538855899dde55d0b15a77a5c56aa55e93)))
(br 105
(k 7 10 0x162569de57a4c2c443916a92b57e12599c1d5f0b04e4f691578b1415271703e95af7938429df3d8b882c9c0edef330831d95b3b01dccdef0bab89120a891dead1174fdf63ed1782a163607d2fcd12b67649d17a98ec0e2ad2729e9f49ba99ccf69f)
(br 125
(k 7 11 0x26681952bf15226ca914f5f3789720ea95793f1575dc4dde931de4fc3da5a8dbbd4e3bc234ef49aec49aa55f170a98389a9de852a63651c4dc1e6610a5720f334187b12e54c1d2641c779ec8395e061ec1364a8b538d453526aefa9c6ce69f)
(br 130
(k 7 12 0x11b41ac4a72cd0308190aa746859c9c195073f20695a9c959039dd3d6225caf2d69290749e9e6fa9a4c93a0e8d87b8181d9ec59c6c93c1e7649c53d258181c56a929245f9ce4e7b24e49e9f1b12593c1ea69f0085afa4d627f59833810b3d3fc4cf75f538711262ed068d578b30e23c9cca891b9a97393a0d3f17)
(k 7 12 0xbb3bc2eddf1711357c2c3e8f7938399ed9a9f0af3bd2654d133d859c9cef24e77ab4959ed074f844925568f624a5916ab183a7c51e0eaf3be169723e839078191b2cd0320e8d8ad1edef530ad599273dea626c972b6672d4f889a675f24f510994196747063a3a4e44d2556901495133dd4c3c94721c9f459137ba3622d5a51d2720c18d2e53e7293acd03127a3c4d324b54749c8328f133dd5616bf)))))
(br 141
(br 128
(br 79
(k 7 11 0x2a6612652d10abf3ec59a862cea70527e5f826d0b5382b4c4d8bf068a7e9b91ad486335051554f536b522a5490afb3185ac144150abf598852d442afc428fb9fc15a6491f6698855f8cd4f51d5a8bf17e37acc71828d33ec978859ead5de4b48d23a66ad5a273)
(k 6 10 0x2d4a71ee2354eef16643d3669859952995f8264b569c74598cd48d3669c167e12397ad4b327e9da9dde870fb13d4764651d2fa9ad5364fcef578832a69f91577c8d4e7b0b59799a23ab53457f0b))
(br 104
(k 6 12 0x3bc59c5c3bc99578fb34c7b9df234d94e7b095988262575aa6ddf0b04190b39bbd6a5f897bbda61ee850c6419de0f34769c5414d4a8e3473de860e34769a6a5bcf7779cdf69f)
(br 86
(k 6 9 0x3bc598f742caf29d1b0f09f48d0b84afc26c4f5de9f84b4c2fc77a9caf3d8ef26c42a2a54afd0e3bc77b4c3be2a45d472672f9a9cd3efb)
(k 7 9 0x91bbd4e6f1de10669bbcae9f05aa1d3653869a153ec10ef578d34f88ba34879f6ef539ec53905598b32fd620e6fb0634dc153e1666f20a872461ce0a214779cdf69f608848737d96a9b24648ddea70f25a8bf3ece69f3da5434e5e34e2a25e9b0aeaf29c42a7df68588785990f4dbbd6a5fc2c3bcaf8ba5e18c9a8ea734fbed2b31))))
(br 148
(br 104
(k 7 13 0xbb2bc930835aa7c2d54e1a69357896bbc52b4c9dcd52e3ecbf14ad30a73089b38ad4ae10f2fcfb4b52ab10e24aa344252a308e2b53984aa5cbf15e4b9943eca79aa349aa1669ad5027b09b7d9a64b51a29c418e69f24a9b5a8d307d4d89f26d2ab5248b540b04176fb9a8bf25e85c3c4b8e6d392812f437bc4c5f8af25ccb071a6778735dbee5a99)
(br 146
(br 56
(k 7 9 0x77a167907b5392f1ee7b578794fbec3dd36d32161ed0b57826ccb0b5488aa06794fafc216bf4c92f42d362fc26da72f27c15d7e4dc2e6250c43cfb97a6c9f42cfab50a726d0e2bd2626c9397881a9c26cd3aeabcf641c7340d3f05)
(k 7 10 0x1052fc26df65fcbc5f848a6e0a9f17f0b30415e4b995de43c3dc8732becbf1034b90f052d5367b21e3bc9b7d97e43cfb2fcef978fb1f6734f8bf26297c3e1643c1bd36fb2d44dcbc1cc9b7da7d0b6089f1078297e7f21e5fc2c29e1e25c209e49f7dbbc5f8917d82cd760a5aa6cf695))
(k 6 10 0x4bc9f0bf5894e176b129c53a127fa1853c14fb2d66a12e5a9250f335364b50f3edde7b2460539ee2eb14bc53e6b0b878a19de7b0733dcd5f731)))
(br 64
(br 169
(br 146
(k 7 10 0x26e5e4bcdf050a75a885abcef4bc8c5994e4d95112b0b1524dcbd2e1f485acca714e7125e858f6955a885acca72163da54f30f1de389521c55e4aca9079498f6ef5387b07b919bc49860bbcaf9199536fb087a0eb326c38aa50e10a87a2c9b85838abcf6bf)
(k 7 11 0x53c14b50fb414b5539ec1372f41e0a60887c5d2f06f3eca72d6bf23484f6951f609b4a9ee7a294b58e8d343c1c45aa1e5efb9ab4416a7b918d32d63a1a687a4c5fc2c5a9eca8a1f2f9a84f4713dc8c22d3659cbe0b01))
(k 6 8 0x414829055294e5a9ec22f053ee5e0b723484f69503dc0c4b8f6ef09b77c2e463bc4d89b2bce32f1234d8af779edf72520e7797e4bcf725e8bc1da6494f740cef91850cef3dc8c2650e38cbdf6d1))
(br 104
(k 6 8 0xd323e7da7c7d8a9a7da7171365389b49e9e26cf78f869a5c494f73da6d7e1a6a1c24fb0d392bdd3e26ca727cafbdddf23)
(br 86
(k 7 9 0x1133bca8925848ef7b885c9497c4c7b92585bbe5a9710e21287919034fafc4c89327e4a17c2fcc52507b4bc4e1224c3cc25ded3049c5c4994e57def237784b9ec388f725dde932662357687978a7abe779ef230ef34cf31703cd4cd32b93299cbd3efb)
(k 7 11 0x3047d9de608f2414bf3ecef26cb2209ec3790e498d32349b29d821dea73da242cca7898d33ee5e5f923216b5212bf24629e2e9792f4fbed2b3104f4bf3cb4d3e1269b608f634d3204dc2d6b230791dd3e2432f4dbecbf4a8539364fc8c4f89f4dbec4f8f74db4c4fafce325)))))))))
(br 130
(br 96
(br 128
(k 7 12 0x37acca7049cbb1fcdf234d8319bd5e15337c8d4e651235292654cde5386f59892c7491a5e73106698e647441c8e863ecb597883106d39288383c9d3e9d1134852749492c7526126419a7574f92513f4f85848cb51d27ea790f1773f4dc96470d24618d4a3785aa1c6f59854cdf235386f42d5e4b53d0e641890a65a74f123419533784dc8ca99bda72509b319234195339892a5b4769bed3f1b)
(br 134
(br 79
(k 7 10 0x8bb4c4d9cc4390b4d55191c944ac4dc9606276a3de44eda7259394f09b41c96162d44da9c3889b859a6a8c96475726a34cde29e4651c92a9f234d4e62164228e85a0c1be4a8bb4e731b147418939bd664a52707)
(k 7 11 0x22e7da5415f37bec37ad52591a169b1320df4f495268580fed34aa1c544f2930990aa959c8670f44492a732eea26f8bacc3d9261ecb154c4189d246893d927273889caa26f21c4391d3dc8cfe12627b0f57cdf234da9c2267b9a89a9067ba887b157a8aee4655d07224495179c9294e4c2714988b10725107171234dad616af))
(br 146
(k 7 11 0x2ccaf02ccd6369f06f539075995e1071b41d3e7f0de54d3e16a53cde7b27e46252b52524e902399be5e9b15e2bcca20e0e43caf27cb54dc2c27e871be46978871bd664bc9d0859050610b30905331b4fb4c85a5e3784e9370b21c6f13a935981bc83533e44e8ae419a51d53837926950de9112a27a055e10a6912a5a85742d641052a48ca4418d3958ee83a753e71)
(k 6 10 0x7b21e89d5c07b3ca9cfb91d0c26cb35a891a6df6256599bc91a7ebe1368157cbc9194e59848ea2fb4f93957c6c4993e8bc1c48d3624c6f5989b06146a4d5e1bc9b538fb24e49106468fb69a753e89))))
(br 131
(br 56
(br 73
(k 6 9 0x13f69c94c5085c555e8107f22d3e42c8bb4c629a645d2585d2c45e166157c3480a4242e4a485254292593a741fe164e492a2e3ee5ed324a8bc2d5e2530b49d3eb9)
(k 7 13 0x125404b127424b476984e6de23b25a39253db4e2e2048324ad3091459326385abc45642588d312f69a650e2974912a4e8af2fd334712a2fcaf4ca0616b3125408de4352511654c8392a06169b172a98ba22cde1472169da2e7f2161a9295c93a0292a742747f22d25a3ae5062648ba4a5ad1c3f885252792747f939bd669f))
(br 76
(k 7 11 0x22e296171b0611be36b112f4d890cbda648616812a64bc8d90224ccb534d91b20495859a72524e51c932528185885a2f394a4599bc9c87d94a4d6226ca3c2e430d1295865e34d365db142fc699bd6627f1d1a72512f2d18a69c844f927274e82936b51d7f0b10637a7e3701)
(br 66
(k 7 11 0x9d13f25149589172172508bcbda62d52585d25022748190a54598b34a922127a78d38bce5621369f11627e4b0b90c3459890a2c859a7254e85fc2c2d46f599069f8dc041ec939797e216930b1699bd66b9)
(br 146
(k 6 9 0x932753f5328224e9644d2e27d065fc2c42d2615e4ea4ea69b17e242af4b8af8984e9025cabd26c509314742d72915793625e974e8b92445cc854ad3)
(k 7 13 0x1a74931442e8290ae42e65a2e65f0113b102455732f45ec61734114a8b45e1608ba7a2f4790815e812c5265f44c5891790a545293e58a42b924e8da430124d842025ca7e4e2448122f0d22eb9243018585ca5c4a5215cabda6274b08b9a0a42af62974408b122e5aa052a24cd31a6b510669c5e1a44c40abd8a13f1b8084bc97a2da69711722e169f097629176994f22d1785abd7339)))))
(br 76
(br 146
(br 77
(k 6 9 0x49c5790d49c54c6337c6d3f4717e37832a4e6e2445f8de8116a7194cbc2047b9a671b0843a5e2bcf6810734f96a13c65579c6a20579967f3746ca8c3603231015a8f751c868cb2306357a057f0b)
(br 95
(k 6 9 0x16669c6d030c53d8b5319a659cbc6987f1c44eb4d5f231353883db4c8690263579474d4424c638a05670b21a07d428af1b275a6274e29f)
(br 149
(k 6 9 0x7d24295286484909bd2a7f09d37966578a3d2d3548c81a4e6f4f9c43789187b4e9bd4ec51661bd5e27526254948de27457b09c53ed3)
(k 7 11 0x34e2e52c9734e16af10b21b2346e024d48d9bce29f0de4b87f2bd2a20caf2cce2629474fc9d03990a42e4e414fc6da642cd30d3598d3579c442d7653b14a62ccaf15e7116657c2c48d0b4bd5ed332d843f84e9bc498deb312648cdeaf02d6467313a8320a7ce248c936287115e038984e6414fc6c62a75a74f))))
(br 141
(k 7 12 0x97a2f2b0e24d89f69bec53b14378bf26e924d4c542c27d0b4190b5fce6c205fc2ed62ce2f39123539665f8fb48d3f271364f97ecda889f48d0b90c346994e5f8bf12720b4d3e2fc23b3b698d320e469f428812949f1065f90252c2c3b94f43d2fa9a7e2150e2bcc61cca79253f234d8435539ca6c9189f2ce76d309f86c9cdf01)
(k 6 10 0x26c792d4bf34c2c56a26cde1bc48d2195a7da6730b35a97e69a04909f6899139486324c45a6e6e4eb1453cde5a9665f8459bd36242872bcbf16331aa62be469b2cc3286f4da4e6e2ccbf3153b01)))
(br 79
(k 7 11 0xd33ec1a6b14acf4919224d53958a430d0d31a661484913e9214a834ab291d852138c94379f63190659a8618c7dcfda615393d553f136630c63ee7ed3ac89fad424bec4f539a9a7f2591893a168326d4b01)
(br 95
(k 6 9 0x20cb310e9d0f648d0e9b09abec10c57a9c94e24051a202fb16691857a9c95361350d323aac9616ab)
(k 7 11 0x12a255a6871728092734d3a1a52f2c52a6f08d1fd0f4391715754e1f3537a9c3ee0214f0d49487a4b0116a69a1e4643443d6b0185a6c219271f692a6c92b4e8e0e2830e2d32b88d29286a4a1060271125406469b538952e426d6a7dc065e1a61c537251370d11a4d85769cf44d857698a585c061e49c1130fa4a1a1c64a80b4cdeab))))))
(br 124
(br 96
(k 7 11 0x1551a3450954fc344d966346523453a14e59c5c938958ba4c93c8e1b0f286778bb87897c9cef8b85393f2706f196129b0a7898254f6a78b9094fbbe4a29c5395f231764d9454964e9324e91927494f69f86bec48e1e8690b0ef4be8e8721a24a86a562e6f5984ad3d8ba124250b2764a952468b89545d0b948954944ac2d3ad14049288b8d193dad234282129327a6f8ba467b4ac353ed3)
(br 86
(br 85
(k 7 11 0x11744c22d8a1a27977c948ea4a4752584a2b4322e45e1e1a31d779270f721d22ef9285daab2d22e77a271d45422cf7388873dd232597a4c4291218a7d94f43494f245d151df254889168a942992d475155389511f3be5a97245a222b0923a2565a8ab444265a16297212851e63a27cef8aa9e86475153ec8ea5a4de2ad1978314f3311763ca627112a4b8849de973cb448fa161e4f777a464b23)
(k 7 10 0x4b616bf14a0c6974961612e6391a6c25b0b4bacc8e92e97877bee4a9317e8b89785897212bf919254bd26731623dcb1b58b18b9a224d2d3452e2176b5f8d110b3ca5a489a32315e4f9defb24e8590b48afe4b0d))
(br 146
(k 7 10 0x12725eef42c8590d1ef011ee89b45de195523dc9d62c8c13f273887d195524341c6c3132c309778ef4bd2b628979bc9799536fb1366283d68845dde1be5eb3328ef1bc9b25e37acc5152a9f398651c4c512f8ba162be26d14eb4c598ca4e8ae18ca934d0b4f881cec34e1289cbcde21c49e1a9f0795992d86879194714e8831453ccdc68cb5412ec2e8e42ca298a54c3441a7646bf)
(k 5 7 0x4dc4dd2a34d4ad140424665aa94a136d32fd8b1d04ac2e6234d097d8fb34c37afe2745))))
(br 133
(br 134
(br 131
(k 7 12 0x32a644cacd331ee90962930689834b9c857d2e62292af40ad4262832ce9622c6326290a4a2665a25a99272d1b982ea66668305718e66688795552d92ace8e132832cd02bf12e52d295f857ccc16a9525efb394088babd26d3)
(br 96
(k 6 10 0x3bcbb2bcb393268a7c1de954384a53981a1c5ad0eef4d93909b3dd2d5e49cd107b4d9a34b0954d9a3234fad44a8892b44d5257bb453ed3)
(k 7 12 0x14f1dc654b4a79361372398a02b50832ce8e3383296a4fa0c328ce40a6c345eeb3b58f627c21cce9b1ee46bf0ef5585abbcab24a468fa4056a68a7e466988307e43acc9ad54d324a5a9a3235f857cdc578b54fc8c205362a50610a3f5984fc9ca991afd331b03c8ef96c952e1512464aef558484d192a7da64cc122b39993245dac2b93e59c6c44c2ad22b3a38915566a91c957ead)))
(br 128
(br 96
(k 5 7 0x11b2742566a8d13a2424ab444b52b1b4fb4c4d52a4e89acbd3646d5e25497c6d3eb5)
(k 7 11 0x43d415596acd484a390291923a0afc27d9a4dcaad1d7f1d12e16a5d24ca59b8b0a5c59afc46cde6a1021dd3a4bcca9713ad325eb512f459062a7412a6b54088b24e83282a94eafe4a2cc8d25eb509f90b4c91a8209d4fc9e5a06542d1d278eafe3699155081a9d048d9031d5f8a5a82bf296a0d1c932371d6989329469866d1d7f1b2e65b07))
(br 132
(br 96
(k 6 8 0x96a54d10d14b4654ac9444e6a21f354a9355689f68a344c92d4a846e6b311a256c953ed3043e6a959889f12a9b9289b2bca5a7da2b5)
(br 86
(k 7 12 0xef48c1319a9952e0e7354697f3712e2fd238a858a269714145afe6ab90bf4865a1a27754c68a7e462fd0f3bd139aaac9b972242972ee8a2ad8a156ef4c62a25cd30d10b1989cd1b3711a77898a92975be26ab1135588b5f8852272d1952e2c51ab99acbc1565793ed310abf21e4f95e5fa34ef9a877aacd32fe2b1b0c268855a6f47055b469b233c89734cb92ae5b25)
(k 7 10 0xd15aa6c16387cd662929deab12524ad169a469f04588b9b8b95361f359884fcd5a2205354844fb464abf23611a9512334cbfa299443d2b1b9898a25a3298a9704aa7e9e2bc9f3b8cad3262b526a4d5238d93a4c521328b0da4b540afe4a99)))
(k 6 10 0x26227da2b512a5aa4aab34cbf02c6828d1729701e4c34192843a447968aaddead1a65f892a8268afe3629268afc629a2d340868a821ed02bf08b5f95e1ed2e254974094a49b4d7307))))
(br 132
(k 7 11 0x6892a8d0733456aef0856895a434b34ab4c4996662859bbd6a31450627351de93558732629531425566c10489755649ab5a72f0af27e1a34442bbd6a03da150639a9c77ace1e20cb92b443d0ac503cd049ec3d0aef55899132af10aab03fa167a98a5621caca552386a7da71b13e5d96622a429326f0f6254b949abda707)
(br 134
(br 131
(k 5 7 0x5daa4162a931526fb058a54de2b2952c429759489ed5e2967911a950ac9c69696ac526d3)
(br 125
(k 6 9 0x779ee9614eef2be27612261ec9f3c893488d398ab4698538f627caf49d2c1ed6ab109329cf695a6b043bce64186f2a70f098cf4b142bbd5634d5e2de939de7320c588adacb4d3f1b)
(k 7 10 0x1e45d966b5092a44795583dc4c898f3512c5a6ad07b918838795e07939907234f84c9bc56d32b55982c55a9f69887cf4ad21e56d6d571b11b4f8a714e832ec2c4deb38789f14e2471b4fa0c4facd6a21c3c8f615c7fb5a7da6c1)))
(k 6 10 0x91926ef53858bbd565787d22498a54b908324dde24da6d14fbec2acd30a3a7da71b7dab4548a9315f62544f52a5c8f6af12a928795ca4da707)))))))
(br 124
(br 85
(br 86
(br 98
(br 145
(k 7 11 0x544345473f10f53bdc8a87925c774c821e3e21e1f1d455a219a9d23a8a9e54e4d515476134309bcd51d456121e4970f2774c84ecd44b93a44d093cc751568cbc27ea3498f74b83886968a8c97274789b50e4c54114ef10eea14281dc4f2994e4bcef4fda2872644cd0b3de5e1de3e77a5cf325)
(br 73
(k 6 10 0x19b274544593b7d93f66c3d0b1de19c8f9fc4c44ccd4590a23cef51c5c22e7e3bd0e27f271df1345d47250bb22e2e45df610a8a9e2a09f7175185f10f98a6e7d9c59a2123c420c3d173145e272f)
(br 82
(k 6 10 0x1178fccca313f47cf622c8f36c4c19ad18e8a790a161128b1e62a4753589d0c458f1a48a39b845c55de1b48989cbc788d2116f1368773dcf325)
(k 7 12 0x11f49c789f63c9171523e99937504fb97c24998d122d47172a611738a2e7210e5f91f539287927499a2a8b1130997c4c4c822d326508b4cc8442d04820774c94f312268aa1e4ea4a97d04a24550f22697d4485a12879431172f89cc40f68ba1a5e51c84e24bc9d0424e75f4bd2e235164ec4c3a88b38b3438a8da335))))
(br 95
(br 136
(k 6 9 0x4551a2545d9c5139abec3350d3c922992aa8a95b44c4cc7c8fa26719a91f0a19c6bf154692d456168b11e3c52a488f142d161e28b2ed3325)
(k 7 14 0x12524b091171549c8988acbe12455168d031aee8686a16898a0c54a9a870f03891b5d506865754197c4c4b54166c2d1626f0b4be1212abb56ca1a5f137d85121691226556167192cd48a815cbb46bd515a18899154352abb7d8911ea86a26bb27c774c9150e248cd433c2e4b23))
(br 93
(br 119
(k 7 11 0x45c9790992d4d4322a92c4c89909244d14a88f588fb23ad151cd414f43494f6494eea527a928589153ccbc3b8d14252f4b98e8611549686791094b52fa1a54e62129fc96263ed1712ad151c44a9892d4e4e858476a739109a9c962628c5052da9a3e2e22af12a64acb65e93)
(br 133
(k 5 8 0x4ccd43bc7c48c2564709a1bd50d22a86c4c1de5e45c4a9de3e4b51f25)
(k 7 11 0x3ec9291f8e8f18ac8c8e8fb8a891c7c4feaa968ea4ccbe4b1110d68a220ef1f21a89cfc89cbe4648c4fd2d88a132f7d953444fb12677878425f72f091255a31f19a50e92344fb4ac3cc73511e3b8c6444e2227354750d3d6a207189cd51d434a0c967e4451743447858bd61f5396c9c0ef1f2225890f0f22a7a8989f72f9a93ce2538a1c3d152230d4a82ab444bcef1513f88c36268d)))
(k 7 11 0xb1111388714592287115889e424ca6889279785f23e7145893444a50ea38cd5a210a1b47197a4c42a2a554f54565e42c8aa9e87230a7428fb368d121efb38868c3c31c4ed21d47129cd121efbaa8155a2154f6711f67596cd444cea3ee2a9ac4562cd))))
(br 136
(k 7 11 0x43a2efb2643bc82b124a7d88d4cafc23a1de7b28e7a8925576a50f128e3e23451afdf60fba29e43ed7e8d1372d98875214548a74b4fb5899442e9e598993ed7e9586853a947da54b30ea549154684dbed2abf8093526a8d1e52d12344c96c2cf64d51f51afca528a8aa1e455357d8552365ab1096a566a2a895468734d88fa54e24352d85a65a2cd)
(br 81
(br 102
(k 7 11 0x1f6bf0fb2657ef513d7da2e950779391a454476028ac8ce2d120a8aa2e398fb11538b4646c5038a833f4bd8a14aa0b163e23ef5089a3f6b38b153219497aec4f64697b149189540afdf64351527e4d4811dc48e6a7197c4c3b89aa04e211671afc7da2254d10ee3884c91a7168b162f39)
(br 98
(br 151
(k 7 13 0x3d4bf07184a2407a7144b4450a12225a24cc8c265a2931a2a51f64c61241447d0114d1647e1315b08fb23e42c5c42c267a48cfb11f2ecc70922a8b5f89311f848938b9c5017a91d0719a935a2c4ca2c5c474e30968a342f8bf4a91624693059809e2a53b9170ef273c5a29d)
(k 7 10 0xf4a1b5a0a990a189b442152652c5c7d8938b8934cc3489a3e47cf7918afc7d1615f237d834e4f0d28b1347da21de5791e42a4c33aed1f8ba34246992857e68882a469913220230c8d2abf3461a22c17d433d0a13c64677116bf078c8cf245d2338b453b25))
(k 6 6 0x21a950ef92a3aa51f64362e6893d224d197a34247258687bc142b8d18fbd51a49d0926a93c140e29f93c953abf)))
(br 146
(br 98
(k 7 12 0x8b91726e49d09828951e50569c2e9e2168bcdcf113d40885abd3d52c167214ad344dee6d10a44d059c9137bc7469a0a788d33b97e34cf154c34829136887bc4d235f9133dc7d8d1a591307726ec268d2e46790bb48cf2bf14f4fe0305868791ee82d3c204269c60a48c47e034134cf27728ad11233bafd3a99)
(k 6 8 0x2944150d12d7a94f86a652a15277bd54abb21aa1a262472d0db0520278a470d4c841c9c939c432aa53abf))
(br 98
(k 7 11 0x68c4c98a12829ea44e8b231013b9ea204809de0a0ef235fa7417e829b8954de4624731246f587a2e4d448e6ad1898554e3211021c642f544e0acd266a1a263dd331123893b13379014dd3320b4317e4dda31340937113434cd13528cd44d263d489b45a613c9b3d431afc4e838d44f2d123e77951809de471d)
(k 6 8 0x8992a2557e234bf80c141234ec9c4689d91aa57ef51135f93548d1742c9ac4da224d2309a9b1c487a162551f91afdeacd))))))
(br 79
(br 96
(br 134
(k 7 11 0x2129524a5690a147277a9232469b0a38b94591bbc589063cc9c659468d4abec91a164695a47c28d327dc9c93c8d0b4aafc918344bf28c9485246f54e92b24a53c9c7abed0b21253c8c4e54b65947174ab4c8ba4620c38a9e4e42cd311e5396423cde48da6714e81de2e71469471463ed259dc9c93a4b0b069a9eae92c8c14727a6a4a2cc83234d39cc5d2b05)
(k 7 12 0xa134c24e85c953aad0fb9184bc8f37c9c8d34e2e3ec7da3d42252952166988eb4c7724ebf38a764a2168f2464bc52c8cee49d7e9d80c147d869a960a2fd5a414918611ce0a5d11742ce72d20a1059e9ccba85a290b1231ceae97c9c81925858a750d6193a0c3f90593bec81903282928e3059392549e16bf0585f64c94f278284a97f2785b4d3af5))
(br 101
(k 7 11 0x254919a6f520a284779a72520a8bbd652a520a94a1a335e2b30d3455420fe4f55e69a549ebee0a6687da2f052564dbc4586464162ed320acd86840a1b2345c2067f2a65286bedeab123e08a9e4e28d91849c5c3c8ef57e7a25ea21e68e9fc8df610a91c75250ef92c4424b3b8f87d29c4c52a99496470d152256999f4fb4bc2bcc72377c55e2ad)
(k 7 11 0x274ad14a22ea34eb4c34ca551814aa393c955af1078c461a7a9a20d178a8d6622291c344bd364450d939def156b341a6952169d4451e4041c53b251670d0a934d3a1a68f1a6811a69d97bd4cd4c88d2468fa54458f5435320ab27235a2cd1ea12b3d0e2f54060a20b351a238c9c82a1ad392a7546207252123d459c96169d22242d232471192c3440e4a454445473e9332593bc55abf)))
(br 88
(br 101
(br 122
(k 7 9 0x12977c5417e7e57887265df0d0be578a32bddf1721ab0a5e91886a6e3cbbc81a463bd5149a362f0f21e97853a35350ff43919454b497d462f0513f43d2618d0543e5e4349faae97cd4204ff439182bcbb94a633f10257d4446aa62efb)
(br 86
(k 6 9 0x851cc84c5542455f68711a22b3b45cca9303f9df234682bf3f919fcef7dc344d94e4445461a8a9df230fe77bed0e12b5121a2163a8abbd26f1)
(k 7 11 0x469f669cf45788f4288f8aa8418c7da5a57cf51a25622f2ba688bcae5b49276424fb978a73ee46304af037abd02d38bcf52b053349587f0c6af43e460a3544d39c9962e3ec82a1e3bdf6930719a952195114d86577c8d1766869cccfb2661df3d7d877bee8e930ef439f6539099583fa1c7da129321248a9cca28a9910f331e3114dc8c257056991a3bc8d0de53926d332c5d2b0d)))
(br 96
(br 122
(k 6 10 0x8f2470d13a45e6e29d2345e1a8313626e1ccde95968858e845cde958689b2cd3b0521e1372f908a1c244ec164649e2e0c72786bec212732ce5e26c9d109434f695919354340ca634ccb616bf)
(k 7 12 0xa7424469a7172268ba46fb17ead11a17e87274ca3ecd34284d97e59a760a08d17e2ed1a69d5e4629ebf34ca2c1616194514df0523453926d38b99c49831afe164148d8ba3c4249b468a7829f669885a4699424fb5f9ed2b0d))
(br 86
(k 7 11 0x1fc3f8e7159ba844350f0f0993461e45df612b2343c77a468bbee1a22afb086a551a455df1778aec26da21ed4e25b0d126a7166979374365a2750d3be46d14b89d1264387f23cc64550d779945389b3bd0e319e5f61514b9267f26c8bacc7da2e6321aef78b3412afb12386a64f64d4f521b0925e91bed0ebf)
(k 7 11 0x9509b68b341cd9a2cd7ef522e869ea294f56884edf6071479defb8bc3447c32bbe46435177db442461962efb7a896a5c89beda32f66a8c22ef13ec42c53e8b234c88f1edf6bf8689692d7d88f0a7329fc9b78c3426c8d9188f8790d22e8f7db459b11))))
(br 96
(br 130
(br 78
(k 5 6 0x216496469b206919a6a71273289b2cc041bca329e4e1be06c5)
(k 7 12 0x12524a0ee36beec2c52c23ed3d6290b29c92a6d4209eaba6d37c8c3f8de97c2ca3065cf50ea79b99429cfb11a939a7179e87d89b1f68329cdb61628a725e9b16129e463162f3d475ea810c53d46991a9524a9e86f284c5958cb7a9b52621e7daa6cb28d1306d3791a9327a49513628cb7ab4e5e2a293cf4f506f92a7246a3a4e45be721bc93a5b2e7ac58b8f506f92a6e168f))
(k 7 12 0x28d1eef8bbec85a2606168a361e4ad0b25668c4da648c91853c8e5234d0f132524e897ca5262ecd143c3c908fb43cd397847a8432902d39cc5e7a42c56a071748c8989d8bbec4ea162762ed392b1428da28783149f17136875084be2629e2ec528489b45a71d23a43d177d91d29d0b6990b12641c3cfb25e85b4d1e057d366f91c0c24e5f0f14269c2c28e5e92c5e6e21e8bbec85b4d3af5))
(br 101
(br 71
(k 4 5 0x8d1123edead311b1721e34e5e41457a862ec5)
(br 64
(k 7 11 0xc5898f569abc8f8d397a1c4f4cd34d2e21f3d23446a0250c741be7a80b345393f2650e544669e4dec55d887cf4f51431d11a29c7b629a70557c8c1a6a18e806f9c90ab39eb4e0a9285851aaf7a89cb4c379064150ebb2c226f059c8a192abd8b17)
(k 6 9 0x913d448c943be4aa1097a653920a5753d8bd864222d42c50509230f9d877bec8aa448aa850e31458526ef8bab448a4a34c91bbd0317657c1446c5dea06520a649e9e58a4753d1df251debb3154329)))
(br 98
(k 7 10 0x11709d8b9132269720d5f0509d0b641abe2ef1161284d185b4c69882a0443d2340c757625cd3105809a31d1053454e9d92a6482868ca49d7d877c84d1699354144dcef2ec55e21a29b9948ba3c829058bbc6721a68f2745793af192a8c28c939788ba8da24554226ea14793b45c4591245c87554f32f2768b90e45c91a2628e2e873cc95e2ad)
(k 7 10 0x3fa1d5aa104ea3b2f4c91324b1751b4c45e3a2271d56828da71792bc45183be2ef156b3450a7a26e023ed462547dc0622284fb0fe1be4e4da1626d0b91c164a21697a84929f6494fb45deaa3948a1077936a14c8ef51c943bca78e92f0a743d0e2a26c4994752e2eef92ab5e2bb)))))))
(br 130
(br 85
(br 136
(br 134
(k 7 11 0xbf04890afb5fa548ba4e46d1929c8b0e31746ae42c444a367e27f1b11b1722e7bc644286fa788d54d1e4fc9d720a756d3f2714649d1e1b480a7a5742cfda6b50855c953489320b3938b98ccfc5c9674f132bf3485a9733f1195cd3c459224cafcf6166584e28c9373f08f389674f58859c9d192362149991a6d3ecd)
(k 7 10 0x8d8c89ec5d2abb09aa567a8c838c6459c05a6b5069a328b8b9661a62053d8cc5c4f89f2ecd56a16b133ec4f9014f65e5d12d9296b274a81c6262bc718cc5d1ab916a599130b31068193859a1427caa819ac95724960208b5cc5c29f2f7bace32cd))
(br 81
(br 139
(k 7 10 0x891ea8c942cd1f62be26ad8cd3887717c38a3c92a7a9f93893336321134aabda6b92324665e2351ebb1397895b0611c4eb3f0669e2939797cb08f11866a4e525a3926af23d164bc389062fabc97a1a5b4d3929dd2ac5)
(k 7 13 0x8c87192afc4ca4acd24a7d8815a99ab9093a757e24e69a557228e5fc6c9aa8e5ccbc265ea5ca7d9a24e9797f250ee5f8bf97bec19b3f14b4f3dc4ea3a2fd9b478d84e8cd4ccd4ad9f67ba965e8b62c84315478985fa649f9a6b516a9f938a3b146698a990cd3168efb0cd584e2809623c55e478b94f9a6b58d93f11ecd0789de4eb916ad314749d233bb144082ed9a4ea064e1849962afe4b0d))
(br 76
(br 146
(k 7 10 0x101166712029508ba1b0b0af8bbd52abb0b34a90b166714eafc20a2e9085fc2d175083b9370d216bf38b345d839a74cd0ba4e99b4f0a1c2d9abf4583b9165d2744091622c9d334d33bd3e2e42d172a70f15348d9b3f26c13647b350211e5345869242cd3bd3c3093a21661226cd45afe1ac5)
(k 7 10 0x24689afcd3a4a542062622d2d2742fd6145b3642c50bf09d52a3ac59096701123668852744d8e2cd19a3db16420cd49b162e49cd359bd443d3f8084ec8442893bd53ab31362c51a4e6170d5f88bbd493a16525360f7610571ed1f512c4e30d6688e8c2274e625efb66a2c2f8cd7ac5c80821a2e724e4474269ed03511372166c358b1b))
(br 71
(br 146
(k 7 11 0xb53345d94a06342cd34a975720daa5085b4e9e5fa5481628a1204a566c842056a07193a3246caf4b6165d5c8932331366866d4c9ec4c44e7a951763699a4e493336a64f6268162c5c4061642da608193ae59a1a642cee2168344d7e95628d32a685a056b0d)
(k 6 11 0x19ab92d421669a55720c278a2d8a0a562a2d9b2108362c5c49d0b34c53a357229c44917409e28b62881244b166849d0b42c04f1234b12b641a2685a0480853ce420a9f0b40b4d6b0d))
(k 7 14 0xe280acc0b153ab73987c34434f24650d4067e9f01a61a58a0ca14f86f1ee495018590e5393e1ea92a030b464df53135a39357b90d4950120341859dc3790128437a9d3f2759b34a3846a2d4e3dc599de5e3dca7216778789526a8bcf442ca759b3429d191230b34e9f0d37ae4254e62c5063349d2564242c20e164dc942c68efb86850c2c42d422329d292a137d0424f4742d43251434d68e85c2566bf)))))
(br 79
(br 122
(br 101
(k 6 10 0xe245cfb29d0224e7d335261f54a4643e88153c9e4679141939f646ca0c9cfb9d9093ec3fd3e46294850e29d8ba0c0faf1578a3c3446ea27d3f9194287f2159a6f)
(k 7 10 0x732cc5a891275322cc831c50b1b0851c502a3c1c2366f20d1e2d54624307246379071b4288329246e1a909bc46cde41cd453a93234cb349388f12a739685a9c4aba9d1b8e853c64939238cad407f7d96a591c6a29586837acc938fe8316a154de952124852d545f6465515a9c53ac1))
(br 134
(br 90
(k 7 10 0x9923c7b41d1b07d3188f26536cd049ea3474d5234186326d2a41d272568ca52810e681927419473513620e83a890794d1c8cc8ce2c104fe929c8adcfec2858d84a8e28112b3514f236084dd148d8f6519f622d3)
(k 7 10 0x38ae45cc1c38b044662e49df61271769b2c3f90b8391e13669bec995f820e8334e2f450590c6699b4de916087f0ff270df2b22f0718257a6c8bb4d969510a2366f9c879276918f6838887f42c46d2737a469b4c865c643c9321e5969b538464df3941c464de545193cc462ecd))
(br 140
(k 6 8 0xdacb07d51ae42471d388d33ead45c883afc8ea12c123683ae47db2ce29d10a6591e11b37a46850833988347c44fa07988a3ca332d72cd)
(k 7 12 0x12b0399a71b7dafc3f9a61bc3f8fa3c4da4eb4e56cb12146df68b8fb45c8365c1c18e5644469a1431a3d7e44488a46b545c378124db1b69c250725234e3634d3afb6084d5f68ba0c2bd364ecfe6f23646e2e1031795b4d973d2368392b41d6a07fa4c1d9a12795a0e7f2943f87f83b3596a113a5f8cd0cd31a3c4464e4ba8c3187d3fb2c9a8de719581ec7185c844ed0449cfa4ebec5291e38c5e0eb9))))
(br 89
(br 139
(k 7 10 0x304cb28cbe284c128cfe6327a2561a3050b21b357a8a58c89ac35a6870b94650d8887f8389d60886c3d969319a4644ac344e8a78699b1b216669a707429321ea9d25eafa0e8689d4353d7aa55823d460a545288724d9b190854ab4d966f)
(k 7 9 0x444c126e5f9199fc6c8d91b7ac3d0719a214fa3d53218265bd6132f172435196688ca75821fc609bc998389ac3c28f273ea127f658cd274429967d19660c247aa665e9310e254de1267f2fc4e89d668cd42a826f8387ac258220e951494ebd40654ab04de21c3051b4293a6f5fc35330b))
(br 74
(br 139
(k 7 9 0xa712669ae48590d4ad2627a869ec86a4c1be3621c9386b4d4ec102351f3d888fb434f56087f2171325a25a83858c12bc8f46a4e0ebb13a13afb7a88f2bc87a4e1a24c4296a8f2bcc629c2a93a498f54f4c68f9386f1515d93d608bb7aa3c31abd1a1bc0e73d434dea72bda6cb)
(br 134
(k 7 10 0xb53ec7d8bf2ed1a831830334c20e835d8f56083fbed2b6585dc1c7ab043ecfecba3a4c2fcce27e1fea2bf3d84c90abf8d9110a7939775103dd45f6913d5822d48519c7a9f6539fc4987d3d54f0f256af65c8c5788334d7e53c69ad60e06f18d7f453d424f514e57e57ad5830b)
(k 7 9 0x9b0a49ee46bf0b94986324c49972d37dc1c918f65d92354c429f47da759607337d4cfb0937da7582f51355a97e5d89728e734d8c114e34d36cb2222eca76083f8f187a9d967b9184caec4793a4251a425a6c114e2351e34c99424fe0da1b61f3534cdecb49cac3d91e5f97214e7dc8c90bd58227a7a9fd9703)))
(br 64
(br 139
(br 101
(k 7 10 0x23c4e9c4b913a51bd43d52643431926b0bd51f270579c428e1a8f2856a14e6f1828f2bd4a2bd3b1905f4990f28d4e0cb0d1425ccf42f8bba8c64214a3b0bd51e15ca70a78c98441aed5e8d14653926d3)
(k 7 9 0x7b24e0e47ae407b46ae622a711e23e1a2348f5c88f28446ae44791a8383aec21cfa464e24347d11e3fa857607147c34524e2f5668cd5ca8c5188d1c55e2345a9c51e538912d49d23a5aa3ca78685aa8c57a0c268b538a9deac1))
(k 7 10 0x3d4b917e234cd21e4799a935cc44479464d94e26cbf29ce214f1d17e9d7ab044da7a5c8a721c8f08d509be3229c8f7ab2c08f38ad54640d4e6988890f65982a70669c4b93f907334cb0e2c19dbed2608769a9ca307b5c99a29d6b1113641857a8d6a53b045a87f2bc46c3d4ecb9188f2d6170d))
(k 6 10 0x3dc3429e879ec49cfe1aa707d86942bb2fc4d94e5f8878de9b2fca786b049ea3221e9b868a72762ecb))))))
(br 122
(br 96
(k 7 9 0x1171364ebbcb309dc350a2766f4ea7c81847d35de46c9d59c3c4e8950c24ca7e1a26c9511e4ea7e0626b1b10325aa0c9cde9d25a8cc3566bf12a12b4d818955789398d0313a86bbd364752d20639a7491c353eb5)
(br 131
(k 6 8 0x99c345dc5c23d06d121a106af10d41a7da2b525a455294b666a0859cb4b52921beaa94cce1a1ec47a1a6311e4f93a18c9f86a0c4eacda2bf)
(k 7 11 0x12913e59cd5173bc549decd067668b34ea523365ad11664f956156ef5d855a7c55a5eb35fab426c41a7c40ab2ab4796643454cded10a6cc5354cbbc26c7120da2ab2cc4c837bbe329189ac6496a65069f6688ea6424e8541a7c9996a4288348d2a0de41a3c27a65524cca786149d0a5552d4ca0d3f0d1563d8851524e90a834fb44849a221d5a4d45d08586a5a6f4cacd7f1b)))
(br 134
(br 90
(k 7 12 0x699a29f13ebf10655a5a9b8835fa3c1069f26da213218c9f47a0c899ed7e0fa38a7da627e0623ddf11043a748f063419294c4f6955f8630de3d91f0326a37a4688bbd362a29d859e6a8ea0d1f191061ed2abf0e21ed2a9b4fb04136214fa4a8e29f398bf13243a664f15f17096939314e5278e88194899c6466cb6229f418872bda707)
(k 7 10 0x2ec972ac3e932bf13e68b4c468ad334d1559a613268a0cb35fc6c66945918478f6955f8ad256664b496b34bf4c826c9fa7956cd68c445691a13b353284cafd0a26cd30de234fa10398863a2a352d4cafd2ac116699894a0c516233345c21506d18c92d514a28bb96a545995a155599bc37a5a634accc59b457e2668b88568a74998af8ba55a707))
(br 138
(k 7 10 0xb547b440ab47ad5a266bbc2d5a225ab512a3bd1e66b4663110cd908cd2d45cb4e2e11e2368305d1be36734fad420d3ecd68c1c8b8b92fe064dd1b2ad6623cab3344bae53e46c47888c2556bb12e26b0955ae5de23c24c7323e6e8da84d32ada2ad)
(k 7 12 0x11709526c9f2ac2566283a3e22d11a20ef8884dc0c9f60c642ac07955d0dde8f88b456a10955bbc558a125cd32fcab84acc2ad095fa7c699561deab5db455b1d0ab5689f40e3240d355c93513eb52ada2cd))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [107] [91, 103] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
