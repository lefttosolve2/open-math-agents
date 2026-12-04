import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H2`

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

def rootR123 : Nat := 0x8001000000000000000000000000000
def rootB123 : Nat := 0x2000000000000000000000007ffe000000000000000000000000000

lemma r_bits123 : ∀ x : Fin 218, Bit rootR123 x.val → x.val = 108 ∨ x.val = 123 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits123 : ∀ x : Fin 218, Bit rootB123 x.val → (108 < x.val ∧ x.val < 123) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed123 : ClosedState 218 (rootR123, rootB123) :=
(br 101
(br 130
(br 103
(br 149
(br 107
(k 7 11 0xa3304b12e451893458b181a7416c609bca322c9781a948192628c49ae481ac4fa0c6a52e51628c9325c6f2ae4a9510f508a14588cc24204fe4591926b0f3d88ec9d26a11421c52584aad3a23a8b52acc0de955791625556a187d22c4b9569551881284a51193dd2c859bca32c29488d5c94786a5e062e452c841ed354e92a712060f69d254a39389542a044e89d3a83ed7493cf50252a8566b5)
(br 127
(k 8 13 0x2749516252a2c0c2a52751622d2a4749d1b55213a8b424b581a3c5c94a304a94693a11e51c0ca6aa4950b98192a835a8b113a83172bf45d0c458b91728b4253a8ea84508b5285465354a2d46a8b946a848c9364696ea545845ae4458dea514aa1ad4879467d54c045b95e26d723555228f0354d43589450af28d1a54c0424cbf20e862fea7398b89e8690fab1a2d845ca434d21e4a57e2e5014a507435ac34458a1a0c7d509260a934cf45c95f4d2ba7d4a83e85a983413698c81a2c9b0379b4d293127b0858c9cb750d0a4869a835285f9374305098c5096d1e292bf45c0c3f8ea338b9a48a536a4c2950a10aa5a6a0d1ad1)
(br 92
(br 147
(k 7 11 0x970ea9b075478a933aac17468adc868b2814b94c478532828e9652e1646755c0c5b91d479366305b2dcb14e92a5585aaad1eb312a2548d688d116a68d64ba4e54d3044bc948d07db086342e4a2ac97a6ad5025b88125413d1759ad45a93d4292ed152a0c2ce3a17c54cff070fe404711fd531d2c85497c8e93c468a98e9fcea16ab325425cd246b45062ccd1254235a2970d2469252ce3a99aacce93)
(k 8 12 0x9d2acb32668f2dc479a2232834584e90b52a0d665f16a688d15b90d85d8c3a8835096615986a0cb38588325e8620c8b3456eaf024e73338684bc35a29b2062bc99a6d1642c42add661aa23c7d30842adc6f24d434116a434df2111e24cb352c05531d2324d841b4458d3ab35bc24689528c8a985895142a9298a9a2c85a329508d2c8fad14182cb4468adc255431916a37921404d12c88d2743ac7542a94984e91d50c648ec2e0642d030be164d15f92e9310248516097472952a2347d68a0e8623a29693294b14ec642950655c2c20cab42adc2c8ea50893a58b555aa5674f))
(br 87
(k 8 13 0x24aa2a54d10635486320d2a20da222c45a5425c835a94ad1a2d0c102589d42556283928a52a4d5808a29d425ca524e85a550283689f4205452acd512a5494ca286fa998c4092aa33a8631529d64868d4d09097ba8a51747db087d9cd144aaac4d52a9d22e8eb5506a111a4a8950814692a61ae83eac49d26a959c9332161030b4a96a830e2d14b89d0c950a2c28666972a63a20c469847d07941ad4468faa91474d5069512ed193c34106815085aa052a20c38884cd542750fa24b275a893c9612814e88b127348d185a0d4ab3)
(k 8 14 0x40966a12c4d10815096268c9c58942284b14eadc308c12c52a548b72c4a93e8589828d688a130445ac46aaa63a276129b26a85840d42599b63226e6d26aa9a172d4f5a22dd0308b5b86d8cacc40cab2c64a8c8b354e02a98e840502225523052a6108f598a1a0c8f2a480a4ab3448812cd42b509516a25c5a96e83a096185a04a110325506b1928b3166a9aa6027d1364993726f332969b8b0a9ab52d9b51e28d5324d2e29a60a16a9a049293754e9a1465a983532c41f50a60c2ec28f41b464ea5)))))
(br 134
(br 127
(k 6 9 0x4a9732d25a948bf20e4eb51372fc8393a1ec325240454d6a8393b44809923257e28c9d1929ca54d14185fce66b171068e8a32559217f39619a303)
(br 107
(k 6 12 0x2c407d5897259c2d039281f4feb161896a0eb17da5440c819670b928b346d03619351923898240d15f69d09761a6e49e3620c951dc4aace161599ac6c9ec9e06b5)
(k 8 15 0x13322e45d6245d4339216a1a664e62e83236a184bd0d6b010774eb24349624690346455942abce4ea1f7371478cccd174184dcbe02b90bf1dc8d26e99a2e8325e5886f24d4275135389822556224c3acd5427b9c88da36024e53545c42d0687cdc2e4a10a15fa748d9c84e95250a1450cd49b3461f43acb0c4a9422e49b172bf06546b442855e3e8a92c4a161ce4ea172952529ca227d0fa1a451d627d2aaa3ae52b252864e573170f6b51110b14e942b3aab0c1951ad141868a34a2ad45a8a93293613632a35a3438087d2d593270a92be2e49d6a1533726f5924d8616661a2f392722ceb264cde164944f50eb508593a5ec38185095351093468b1549dc1933950871126a1a8cf45b95224d86bf09cac53a0eec124c45add1b1906f24d5224cee1bcb745a6e671d)))
(br 128
(k 8 14 0x54c44548d72e46ab0d2f2116754c4b6a68314154d4a18c835c9feb50da54d068d68c9c90846c85727fc3c2051a285aa61845a8446aa5fe1527d08390a35724f41a3273489797d142b8d11f506b926aff10625c90a0d72535fec30ffa6a354b171a2152a51722acb961a364223446ae44d54a5493546b0e2efb1862a63a1396195e215728d2d449a86a993961a946196ab30c34754a29eb92bcc3272ff46aa6422841268193ad4598b35ba9450939528b92bd028d23a2e67a1439ebfd1a2348eae51e1dc8ea24a6d3c49d673d52aa62e234609525ac74c37c8b92bc49e8224cb39798649ea6a50c33fd5228c96d3521528c14da35a31b)
(br 125
(k 8 12 0x11723250e42688a58ba0c458a159b24819668b88bd069e25aa928b1911981885a334f8bce4ea207194849cc5c888d140e322744595381a350b908469fb398bd3d06b912548566243376888928434a548b9f425aa9a0ae45c8b325632a509ac5c754a89d294a159d14284da285661aa6d1f48d1d553599cb0c29492a7566689210fd4ec64d19984bd6681c65930916a4d4a7d0c22477a1c2d2a274a51722356a50d3512a9adb51958a3e06d7)
(br 140
(br 107
(k 7 9 0x236a50c38da7409e5d50850ad43f6368b5289ad049c88129e9bcd4e70b24293865a2d0d3ab31434b82ecf543508a32c445a851a1033d4742d51e4b9166d16a619168d52828c5b5a852ad4b9458a5a2d871b0b53687b59c9d3b03)
(k 8 14 0x3fc4e89d3f57218257dfad1a2881a7613330a5235a22129d11aa581c9c8d8d12ce6681899b45170e6b326703a28b309d2f8b15288f20d73170fda995341b445850611a592c54b03938a9b440b941c9e2e49c93a0da34314a938b9142a1ad507037fd1c4695340ca10d2b34e8fd2754a40c2cd3b415c8418ea8b166c30a130cb98b8b981a348b88390a9490a0628441d0e2e45d5e484459431720650e2e7561a568a54cb30c32e4a5a1c5c2757252c0e4e11a4ab0c236368b045a757e254a5275071706d5282ca9437a3c45d0ca1468a123c1657e41a2cc34ec0dff3913a16b27528b511e41c5c5296a2853b037f81954ab30a14ec0e12c90a99fe5caa51e1865c9fea9508a11629d16250a956623ca11722e56e2a48ba85fe8d0b91628b479661d48730d429d2664e62e1567fa84da0d65986f47d04b154a96071d))
(br 131
(k 7 13 0x23687ae48db0c7ea16d70e25889bc2d431d18642dae30cd716654a171d057916a54693a1528b8ed554242d27030cde958db5e4a10733126418635493345a8485b5c93a165290b4e91d49c41c2d6ab35cc845092141a3a2423f64a87ccc589524a9431b619aef90b98d8fd42c2227d4a91a10b5352c9d064ce1ed1)
(k 8 13 0x6189d1a2fd84ccc818b3345862949d1673784c2c3184abf5a222521345662e45594a5ca76072705bc866645e36242b3083a1c5e4f4710b81903a089aa747d3f490a0625cab8ba94485723e87c9f46d50d658614a6d1429d0634ec8490acc127738da87170bf2ac835847b4ec0e4f3914390844c84a154890ae489285662e4a1295a209b09bb3a94a199b4428499a7616b384c3c50962504285662b65991f412c447a85531b8b88da85f2274b92a4c1152a1162509526f05fa75622e48750adc1648d9b6162256e06f2ae37412c552a581c744dcb90c661c6cb697230d4b0b4a895216216a527642b912127b358da16a15980fab12cd2b0b7c90b142609621dd6a42d73431464785290258a822c481b0a74b9418b94bc9e06d7)))))))
(br 82
(br 104
(br 128
(k 8 12 0x5791743ceccd0e6418469cc46a1445d2fa1a6697a288dcf459cb52f1068d93873514a29ec4b8c72f0973588b21506514e68d9d92b50c102971ce8a63ccc95a0cb366adc9aa32908af8ba4e25c8d8f81bd521bd2f45adc4491622506af8d88b11a535213ea5d72c328208947d044be87456682e90b439e926334a907d57aa67313d95a4cc33793b50c4995c9e94d609866d4685368646c5c2367721222505450b73d8d8a2a7b1754e872719a50caf2c68f9e8a92dcafa6cad06ff)
(br 135
(k 7 12 0x34c66acc59a4b17046d74b0cb51e1cccd5792d3364b0b2568b9624ad1a85897c9497a5b2b12b97cf6120d397961adcad079d90710626aa0d8d1f2b2669da831f11b95d0cb366adc5b8b74193d0e62dd0686ff15e5b92e335370732cd179e99b1b12eb99284a4b95b91b334ee0ec3)
(br 149
(k 8 13 0x29caf1530323254acc534f93794f49d3b4786d1d65e9313519b4542a4a34c57c9ec215f2728b19a694534df317096ced274251e11e3d8de8357c2c8f95e13657d2c5b9789742cc711e579094ec57d14de3e52f633996349d1f03e96c6f25e8a84cbe065989da2c2352f5ca5c2368a42e9e42e4e18c731b6762772f0e70b3aa3da62e494a362347d2cd725f12d3356258d27bf88d87d4b4cdb0d6c66a9b195169e8f0baa6a323e54da2abd06b7119ae99a1bc37c669a1f45391ecd2349b8a93795c4988da08939086f18e8d0e6b7a69b4b216d371bca6a4cce10ab90da468fa2367ab52a4549195cd344f519b18baa6abc9e8a1d053d2e83dcf6c25845da6add06ff)
(k 7 11 0x23da72f4ddff1911b4a60e7d15134e4a06f34e5eff8cd3450c40d6e58a3cb38c88ca3df6cd10e2cd6e33483a32b73792944445e9e9399b250b74688d29ab193881add9b194790b24e5b927336172510b66c655e08b3351f11535fe42cc32dc6f19a93a7606393a07195b925466168f24292a322dcc39391118685c9cfb3e91b1f7274652566abc4299a2bc8593bfeaa83))))
(br 128
(br 124
(k 8 12 0x12b16f1d1434ad6f172a65156618b3b43866b15458b88bccc57cad6e81060a6e669592b908a1ade2e4ed3d336c225b3b0c597c744be771f182548cd62c5ea68f1861365b98a195532f8e9396689b3149ca4aa927a97a1e5863e639d84695262ced1d272cd95aac26cb716e1274f549bc62936ab8e85b9bc42aad9ac712121e76a291a054d7d53a7b0c2ad533b9684dcbc839375f13621cab30d8b4b0ab4d96e8512f11e3e98b4fa8aaaa98e82dcc32d89330d66282c5439745ba14468873794e1668961ce59b1b)
(br 99
(k 6 13 0xa722c9b152a31529318a4d86f5187d285272b07d264b395866cbc4acdf1d0de7b99adc494d73ecb329c8ea842cb363223b332cd6e24c655483fcee99266876292b21e8fccd36ab)
(br 89
(k 7 13 0x979cc27b2f93a3a8f04ad3d5aa3e4e33435ccd5a88549cd73354f2f14f1f8c8cd6291d0d22e99a12b929644136c9d52ab25e8e93d9a816e4f2f2371d8b91d1336349e56b713a5b9273695214e5b8ef2f2364eabc54a4f1f9081a67a152af44a766ac3)
(br 84
(k 8 12 0x8dabc49c97ceea654c9ec762e8f097a191d4ac46907178d91d4bc4b9072b14d469338ec5d72b7046c7e7649ca68adcbe371d125a6cee425cc5348fad8a6a3e7b338b8a319a9ed8ca6a8e0df4f97c6e561641ae9e6f47c8e8c9939394452127ac91323162f4d9d99a8fa9aac87a3e2255e26cb70ca44abd3a07d26d2e9d1364bcee44aac9ca9ab99085ca0c1647d4e9394f43ed3572970891dc838d88322556af8bb0c26441b0cb5a18979874d1873916e2a65bd3e9b3b9083e91f3d29eada7b3b09d296a8d351a6489d53507438b8ab1bc648de55dd4b72ea9a87d9ea1423b63276829ea643ea7b3915e3e99254c991f506265562bcc537d3656ff)
(k 7 11 0x25ec5099ae65e5151a4ce3ab70af51aa6ff2761dd1941c83adce62349d9c89d29a9da86b94bb0c8e89ca871915e8d7f897d0c9785c9663b335b91b3fc3988d9c99ab7119908c54e88d4857297618a714d5dd5f4311a7316a1ed1d29a8d57a0c9ea3a46a8c2be4e0c71d8c9115351a20c66ccd8aab11a29aff24e66cbc41a36865149ea8a56e4f2f07355a9a1cd0b1d99add0317)))))
(br 140
(br 139
(br 100
(k 6 11 0x6f25490abc4f4939b51d978878f95eab23e548b145a744cd2b1a462cbcb112baec2e1254c599532f2c64e1b4a98ea3c2a495a19112867a40d439c841ac656ff)
(br 142
(k 7 11 0x8f3fc5893a479034adfe8b15647acc18a8d309626088b234559668550b1c5884692633b1c2ae72ff509b414d8f91e23d8affa092558aa431c42d4d422cc28cde8f5c95b2b7032ccd30de69b1c42cde30ae56e314a1266938a3438bec0e9e8f13a439faa6c7c1d4a892e661bda72f11f53cd6af55828673030c5a6cadfe81)
(k 8 13 0x3ec99a3caf26a90d3c5782ce82751252d506b147c9c164b14391e9a9431115351f0341bfc47841d0d5e1f63ed06af206a994e2c5f68f93832a74fd162cd2162e58614659a0685aad1e42d033799c4795e458b9378af61a0e9e08f11aa1a7c0c238672d9a630d07437fce4b68b3ae939a68ab668b11fa8119aa11024a942afa2860a7423c40abe82fd336121825090216c8358a3c59906af93837956730e60b2fd5196c478ab2c98a9d0a216d530de55a8d0260d3458939468b14e9fa16e81a6a0dff2b)))
(br 129
(k 8 12 0x3096a8f1ae649bc668a119ac53395224f3929f1d14d84a3b0b1523796a49df7474783690254c745469ac98faac5345ad1d0b127a3a576f4792b06d2054d33941535531d8fadc8d8d79b82faa69e6144bb2414516d72a63ec31622548ea85825483365664d0d4d8491d35c47ac48f91eb7458c92dd4310695a3a8f081a1972d727aa15a86294136d74cd18b4d10a60a9a4dc379566d9c99c5094b1bd373688129a9ba358ad71166294d36b249cc754e11a592851d3240dea5c6d3745b5d86ff)
(br 99
(k 7 10 0x4ccdf452361bea74f0deff0b7a28b115649a859a3f4a9926cd8491f126a1146c52a61bd4649965ff2b049cbc698deb725eab998611be160a155ccc848af37c2ea611e37aa42dcff33a045592f379fe590ab3fcce49a86571d0de2ce1611b5348453a044954669984a1558a334dfe066d04df0b0de1426f7fcad26d7)
(k 8 13 0xcd2365a9169cbfc8489d619112c42bd06a1668a58a78dcbd0b1424eb0daeb31565b8ab2de4e1168d619fe06f536a6ab116b716a3789d536130b23e1528d2755ec3272ff41859cbc55c9cff07da132f479568d95330dff4d0ff45a7592236c33fc30d3ab36bc84426865494b5983796a8f0b38e9af2f498549844795eb51526f8588123e534fd6295e612844bd4eb311d3788f95e75494cd30aa55623a4191b4488f2831f5caa4538a7ae516b35b94d08b306ba22e9a4248b29dfa9511e628c910258a0d165aaa5ff2b))))
(br 146
(br 124
(k 8 12 0x1f4236859be9e2848d9568357ce43e86f27a8f2be8e0d3639f485cb45788bc2d1e2bca1558ab2858efd9c897956970fd4b6164b6428f1464dcab41abe573b10b2acb716e169a7bf6168f12d8596eaf4be57092721a7398184dd74d39791721d8216f3324c5bc0c253034e4cf3d50c7428cd324e7626cc512152d8ed39791f0c137cdd864ed2b55826e064994362984639dc23c69b1cafae9f44b8de60942304c2fd15e63cb616d7)
(br 97
(k 7 11 0x43c4ea1f1126e5893d35d42b311b2e49daf95e15e9d9c8b91730b1731b8785ca5cb31728da2c5ca36776bc8418250aad5e15f1b8e8558975cd3c9e8a92569f1b12aac85492aaca5d734387c5c1be9e53c5ca531f4be3a2374f13d6286f4dc7daf03)
(br 91
(k 7 12 0x4755b1734311d13b5cc865e8b14334e2e34d5b4be56083a0a431b22290aad124751115697cac55a1697c8572a911e87869c2c95ac4cd4744ad62859418eae6b643d1d13d8488b5ccae5e14e8127a95a8556b320e06f9d9950785858a3c97956a19590f4bcada5e6f0e6a1142ab9990f4aca12ad662775b23aaea5690cbc2434f4392b47ae5a6c712715d4f6132f9582067b1f252a8cbe3b03)
(br 85
(k 8 13 0x11121650acc9d93b8e8c534e5e204c12861606f85a04c11f6a19ab1c13b3935e761a67db5e5e15e8329f0f1a663966d785c8431da64b4c7629525dd411a6969417ec2c629a659836c85522a6174f4790933469966d787896c2c5098ac7242a95785098290a4c53642a997cac629425654d0c1504c31d47890aa51d97c0c8587dc9ca7c2d1e42d5e49d3b0b340d8a69a174f10b41abe7229f0b0de18aa32cd1e57d065687844aa41dcb2c118a314c7a0aa2810c5818a759a863b17)
(k 8 11 0x12112193cacc718ed708b13b3935e4211e9535e562a41bd2ad363cec53da61264d8c769b5e4243c63b5e6a2a6062a4474b234dae9395cbc0df2b57813a59908b523a6f95a3d5223cd75986b9bc8ea5e37a3e060953ba5709272838d3059499466f95cec95c745986f49b5d8f0b1274795e1fa54a0cd3a78c12bc4195f270a340cde31cb96989d0d37eae5074f9c849ae61e06f54c6e3a095285fa548b969d3caf0834788357c9c1bc5ca0cd39d88393ce65717)))))
(br 98
(br 131
(k 6 9 0xd727490b1c1539dc751b7ca1c7c87d98eaf18e6f90c2c1f49921f336390f59adc8d8599169d21e6bae4ad92a6bc6e42c3)
(br 125
(k 6 9 0x8f9111872157a0c2428bd3cde22e835792f2426f0838ba42af61ce44bc4a8eec390b5c9e8a5a731740e225749d13b9789d61d3642c9)
(k 8 15 0x37c2c31c37a044c86d37c85a6ab14640e42ff2223064222cb331e82485720e6c71868b508ab116c30a6aacff90a22c91f254c74825448b8d77cd049ac44618459f59222daf2144822daf2113b30e6e30e36f91fe8ec0c3e63a40daec74d89da5e7fc8453453c6d5631d6e28ca931dff41959533fc99b0d2f0ff958ff30e434d083a9a0663881bfd361f263aac84909484deff95b044488da6c61a264263c46aa0d77e943511666391d1870f35d3216e20dff2ba6d048189b2858ec1152638ff8bc4430d4254532285fa2a663a1d1726681906ab60be67a13b3dd4d2f12ec30c912ed761a2c29d565b92161acc348d31473b97987170a3296d36bb1c25f5da18649af5d9d86bb368230ccd9a8c335c184c36b9933b9ebe49693b54d2f908811fe952cc5196669b1e820ab84cf4cd7ccaec31f)))
(br 92
(k 7 12 0x8b69bfc6991199adc2a67b172826ba3a9ec0c7f986276b72865bb0e1e34daf210c725b17a79171fa47accc79c90331c89aa86986f31e17216bbec1bd2623a8b5b8b70c36bc2c9b87d2ce9e97a1e25f0b6bdb6430702da3c6f2064a952837f8952cca0a42a912a1cc409bd529755858869b1cb3a0964a69fa3f6c28112f1574da0aa426661a6c856e24c549664bd3b45ade0e21e69a4c6f2ac7ebfdaf2b)
(k 8 15 0x2167d1825792681a34cd21693c7430cb78189b63ac21860ff36cad6f031034cd36c724e5bacc46be50a0c736a6c4ad2a639868d60c7c8596e2dc5995e61c2c8d0b3429831d9088db0c8d2dc2355f0b7c849c2cb763c1c30e1e2acc36b8d725687a4e6bacc559fe3e5066babd021aec745c30d06649aefb41e220e6319a6f92872f24d171178791f40daec360830cb7819661feb754887a542ad3787be487aa4c240cf96bd04578af20654c750f55917282b0cad035b8fd0af2dd07617c8549faaf08395ade0e7d90315ef96ba046b8c31870f3ed5210634d92fb8ba07114484ad6eb323a7dc5d03061a548bb05031faab8fbe4598c76084edfaab13355a06b77c861ce5f630e0e6722e9a9f20afa9986b30c32ae3ef97eb2449855cad6620e932cd8e0c18fb0e0643c978fd5589b3f5871f7cb5d433d)))))))
(br 97
(br 124
(br 134
(k 7 11 0x688c92dc62a9e7252c336c25fd4cd19a89b2fc9ca3a773466f1b2529a88fa86b22d4d12fe8b4312e57a8a2dc4c942c50c12debe9b8eccc508a3b5854a5c851ae95162509528b1435937880afcd11aea34f66a27b0f162509394aafd2608725c8b62a843554280aa44f4a3508bf1fd6260a55933b)
(k 8 15 0x2123eac496b24254c935e5a35cfa8e9351ae95355fa3f6aaa11ae50d3b14260a0cd7156c94a88310a5492ac96acf43266635c559aac99d83eb54559aa5bc3cd7a08d7044d4c71286c26d3366a4de3a4748335cb0932650584e250b24da285faab0a9418a925592d59eb141bd353f52a66b4411643d27291931f0fd5098b1d9d8d10d562c8425d931f03ea84d19493d315ab0f998b13248e87d5151d7ea8466b4421d92c58dc1c8d9566a8a12adfa2c4fa0a1ac9b450bf49088319d4216efd589f6724a51b2ac4a5373eac4c18e87d2aea5942fd1425198b3723eab6bc942668eb14cd5584dd2ca9132264fa4ee3ac516a2dc9354b363617426d6a4c9b42dd422dc8fa6d6a7d335ab01))
(br 89
(br 100
(k 7 10 0x878ab8fa848ca020ab4c9c41c52e7d86ad44dd0d25d5244853c6cab07780a42aca3b0d4cb1424e62c35192788522e3e4f50d1cca9538710e2ab41d190ea20e7547d0f388d30d4b93d26ea4a7afb4641f4759387523249a2c34fe95)
(br 135
(k 7 12 0x13a7f15933512688991a67b354443fa4c1fd2145e9eb72224366a1ec86a4cab5389a907949a2a91075c956fd3152e33492ca49d29268ae450c356f332429aa4a808cd68880d653a2435924268add721a3598690d5b468c265e5645bae44ec0468c362f4313a12a65224d1b4834a5c485267f2dd730b)
(br 107
(k 7 11 0x13524d3a254609629d13a4aae64a12a242a09753a1766f0313a4650d49c2ebe7f13a4642e6d7433f4ba2562220625e869512a1b53d5092e55ad41968a8d89781a766b1f0738589749a224f4ab25c86956b50be4ba766b2f)
(k 8 12 0x2429ac2c8d8b70d18da4e4e19a9348485cd69e7f13a888cd2744a9a66aaf0cd9a85496295276222a4a15bc7c508fd5ca327d8a124c8ca1a9723286ade5e2ac5b91949892ac469a7a0c53e4a53d273f454962cd8c9614bcb1869d4fe4d409db0c3519304a19a9d55f3915e8f8892e4a1435072067ec7c47d2f5590d504c121b214b82ccbc3f50e3f52f1f2bd436b2e92f232869fd2612e7107f49932b111920f2f12f1f4ea856f1d15212eab4c85593d1f1fc4cabc55972975a83461a55aa421d2f2ea859a0f2b726a1d6aa3ca5c315110d3354b96f1f236565112dc7dcd63e524514bb214d65e7f28627a44a64699a83e9129988abd3b01))))
(br 131
(k 8 16 0x2153954c1aa5c8b74ed66033315e5f85fac4afaaa1e0c55c9bdae12f4f4643554ec523e2794e5fc9d92950c53788d274469aa4ed55068791b808c5137b6a5434834d554d93ab29d2aa62a027d648508fa4deaa62c6e3aa90133aa93d62bf13b88abd0618e1e13c88a5c4ed6a215626f6b93b0972788725e3e29c9728d7f276493304ab26233b25e29ac9999294e55912ac90fba4ac55110620c7d64c46764f1213793b888234ce629be722366f8e88f84aca4de9706f41abcbf64d4c878838885791d53a348337841ced6e4ec7d2544a8af4ea0d92635488e9933723a222b56b8a32c4b52a5932f22220d1d3789726592af3b9534cc9c8b15463a2849312a6f2de1e444b96bced170d16e1bc4aac57e1bc58b355e2dc54c6ca6ae4cd8081164b94e8dac846a2d6f3312a2e52e33488a548d3184ba349545cee1ed1)
(br 96
(k 7 11 0x589565c95e7fa348e9ae8691925e7fc351a2844ec944391b0d36c0c2764a13ac98c972232c913d26e3ed7818d710ec90ff87843cc67f1dd934321e105196489b6b8c93ba4e1a2bcff43c3fe3286b262e9510f4a887ae51ad1)
(br 75
(br 104
(k 4 5 0x2229510d54b3486c3c8694d5c99b01)
(k 8 14 0x8c99b112844ec048e99235480a345f93327a76aa23f1135c316a68cb252a2a48c91a88a74d511ab94588fc3c34b5c1f58a8cb2492a32234b91434cc9ea9a74d5aaaa423464a4b114e9aa1368c9a48d5ca2e9b2124a8c85cc4499add358092a0b76a973013c850b24fb4948e993197ec5c279365f86f325114a9192fc1c556a9a9888ab2a913d5497271192a1458950c21d4e2a912a4291ab93b86ba9b213246bc442a30f35ed6285019a943ac90135e22444a195b9d9435355b97c056e8b1011af1116ac9978952228d222992e6d22d4c92e69a77268256c2710c9a1a671194c34938a11f49d928b9276324be1a0d550c945497e2fe4e97c34628b72c8a13686ad45414a5531f8e8a11aa44935b0b148e8a14ec64978b54bcee8c97f0d6485cd7c888da37cdc2358a4a8648712ea756a5cc7daf03))
(br 68
(k 8 12 0x15513b2e63f0f3247db5c399fe2fcb74e9728b0c68c89d5b95e3252b172428888b2426347490d563e2aab93351d8c8ab3348d88bd0dfe5ca3602a90ff494354ab5486a89edadfea9a0c7e3a16ec53ec2228b4ec65921fe4ead5af030b91fecd80b4413b555f8fb6b87d9dc6364873274b9458b71f613a638cb245bc062e1d466a4a237351bdf6632328fa431d2222e559476435511a4d446c457e2e51b5b8637fc05524642fca78da4efb16e143277f86aa864a16ea8ccd418fc742dd8a315f64742851145a7632c924e2e63ed7818cd1525c8ff66c05a35b)
(k 8 12 0xd58098a990e29d2328784126cbf21e2adaf25464464bf55bee42950ff5f89eb258a18aab3564a8c88319a62aacff80aa46b84eb24d7628957d8d7928ab2a435ce29d192958cc0c4d823532af1264d838c7532b53b83b97e990d738a75161a4991ae47cbf22d93110d75a9c4388fe2747f4da3221e64ced7eb14a8234938e864c7e221f6033d464979fe878de9b1164cd1d469433e890d0c908c988ced2abf54c3423602d1)))))))
(br 91
(br 89
(k 8 12 0xc50514e655cad421921f65655839cad8e9962850a1f25242589614b87550cac55a1e43e4a8c9251036131497112264e2ab27aa1959cd3b0912b409a208395a4d62090a025d3e92b5047d216a08969fb6195d3c9c9faa0a571d40a5d8a44449d4f95a1f41404404fe43c93c042152e478e71d8b97423b25424c64791649ac40a725424935087d23c8b699d53ab9044c95191c486a4a95895a832593a04a1a66b1844ccc1f6c72b2594125cab93c048c8a39d61a20603114e83ab4480a521f61a1d5a29724aab5491d42c3ad0480845a0a7497a56a791eab10150666859410531f4bb0123a4968217e5e1ce16819587d12b9790110b2ba0a05a2975c8938b94953a49cac53d3a53d270f116495192329288cd3e1653e56d149a0d62cd)
(br 124
(k 8 13 0x234649f6670d0155428d2d5072b08d958b5236670114220683a844acd34cd624ac4d95f3350c3454c051a41c94a3657cac8dc042865240e37251a699c356a4ac1cc8babd56458992858f330c78fc0d8b1d1aa354c79991d326063151d928d10e6a1081928969f5a2b5354a1a06112509b5566ab16570923ab090f4ae824e60e4a51f0938d90216d6d478514f25151a9b24c83588a0a6a949cc834ccada21527134420d62265a235063ccca2cad622c4996892e1a20c97a4c49a3449ac72b0a2cbd2d5a94f54d0c10d1168fa2a14d55a91b434c754cce02cd)
(br 131
(k 8 12 0x18b1d266b92560e72b4e820e56a16a8834059a18d0b4cc504fa22e3e1cc494b29311a8350cad72a913224e57cac6695f3b54895916b94990f4ac9d92b5c92b66aa4978a3c44b915e8343e768b99854916b969c344b822d2b54a35724a52b10f4b90145897252859ce5733116252a925286a66568366b445089914262a34142629ce1e4068b3314550a0d5e26ca1099a0536c50e64ed06498832a4de458a968a34499a69d5c89b256990fa468f64583d91b0f4dccc345524ca0d9ac7)
(br 75
(br 104
(k 7 11 0x21ab510d99906af0206c32b5ac2443469a8699c0442aea7ea9b2b46ae4b192508123573014366659ca391f4be028b10d8794580c5e861cc9487506d92a056a2057246929435336923e8cac25cd3656cd)
(k 8 14 0xb523a5799b3334c4c96a514a6c766669cac18b1d2e447c048495e5cc6495c366656480a1a3ea9b45233092022fe1acd07d398d541ae6862e5a717119849194059a20240687453555e287254652b2861e48f99c0572145356028d56c1651a26669a36b6b9908b54ec69c7450e22cd2da20c939596d4ae6669ae61a8b07d50e1a099a56c9299f443486cae671d4e9aa1744590d4062e47d414850195a342ea3e8683797656d55c850e2f2511d8bc6499c04a1c342251923eb9a0a032b66aa43149d928c53e96a232449431f0e25089d315029b8e88ec944ec641f56a62cae121aa46aa46a91a23e86b548d24b1dada057303))
(br 68
(k 8 13 0x10e465fe66ad4998fd399a69d10199906af1fe5799a5c8b990a2c4ad1a4643ec05fe23e11e8d80c5c4e9214051a6acad722832508fcae83190de20e570166aa4204d58e83ebfd1d3358a09da2bfc205ff1d424274a2cd8c9090bf95b351d92c0c2bc5a84cafcfaff028d057e41b34335360ce8d54ae65611754ae44bd7245d1acd80b44398737f97266869bfcb93351640434e027d11f4062e1a68f0d320d1aa09ab1f95ae42366ad064a2367fd063211f331072b80b35522328d91f6ac744e88323f1d54ae454454a563563b41928a98cb349aa3a2e6823344e99a7b2728d081a6a731d8cbfe06202265031428395bfc1072b46936b9097a170f9288d26641d06560c68f2e458e82a980b35a35b)
(k 7 11 0x8131c9d20663ac44684d91d47c0d6a4ec641f48b11d0e2cd99b1d3b0109b588af23a9b5a84d9c4819a6649f53b0d13622c4db1c335370346867267013248e993034eb143895e202ff3e847c6495c059aa912b4683ebfd6a4950118e296a97fcad9ad1))))))
(br 85
(br 124
(br 102
(k 6 9 0x810de584e25844cd05031f06f06bc7ea2993889cc5cb518a994093526a9903f9ce56276a942cca9311f38a161ae9397a6d630d0594d845e724e5028d62847c5c932724e4ca389bd5301)
(k 8 15 0x2d43799223c8fbf502c521e8f8c53794f43d26404c50994950162a044356a9397a6c5661a0df1f4947e91786ce5064361e092cd52a4958a73272a310d8b9522a4b59a8c54e46a91aa9aca0e561a4d5112b5152408da102611a51ac5808a10898f8a12252b8bb1462912b56491722e952d44356a45d1b01a291720480ad44ae2e0eaa1224de4043f6666f2a699a5717256b5408892d592c58eabc4d864a842932b55502957e86d060cf4da255fa6f036abd42c96285fc2c8fbf4368c57ecac62c764b0923e34c50a029946810a9354e6a7e8c969cac589933b21286a4b0b4a8928a38fcec34e4b0b0675647e95f53399414844ca04b7a5e976990951cad8ad7))
(br 89
(br 102
(k 7 12 0x232b10fe86952710a7bed2b3fae42a6fd14f7db150b18b2b4084094cfb54894a056a971111f6539c61a0d71fccab11f6539c63215597c64978ff278090120c2ea227f29e2569729a058a9d053c34388a93289328e4b428eb19588314f254c0480a327118a5c8e27521a5c94f0208974193cad8a815aa3c41840c25ae24d4e202851f67324e7e8d7475414d6331f43833cd493204fea1)
(k 8 12 0xc5012d0a8f389011032547d12b512b43cc94a89511196a658a12b969fc85c3d3a1194956a62c743f5426281a68f979b48fbf632c943c244096225642e1e971197da3d2a21e29f0f299f60bb2524a45d0ba7c3d029723d8a53d2721c92a0224a7f95a1e9721a8e82cc7495a0288c34ea34d0b18a8c9a685d3c8c9215065680c9c24f25a0a42103251d6031d2ea3d6ab911f5090b1fb2b264508d397a9d2a3f4d31a69929d0f24e29d098c92542616495a72f4e8d343c3892725e5a80cbd6ad7))
(br 96
(k 8 13 0x3f4d33ec8ec947f88ea3d0e2355f1923e7f88357b142331d5a91a2a69993330a3c9762ae42d4c55785a9398bcec62cadfe45c57ad4464d35396a592568c936c58e849d2995a32b508f3388f8bb157209ac051aaf064a02b53155e23497ad5732718a4290f4692f439363155f1d22e24d0f95bfcef0d11e5f88cd3c8cc7c97a8e9b8e84dc652517e9d11ec58488eb14369094e91a505398ec645354b3154e5ac35fe12f4963a811028f097125465028f8ead47da357303101202869093fd42870ff53a129b4e841a8a8e9ff0d083579fea14684ae2e7da344694f50846a855e234814dc744393a4cc2440e6a9d839a648d95bfd8ac7)
(br 75
(k 8 14 0x69b150911f9998aaf18acd21647d2b7e98a315a6b9049a032b978d71f64cabea628a8e88ec069aaf11ab909b80b36666989d2d4137338eb144d8992d656cd0a66684069b336294d5aae435d8a1bd175cb4d030d03accd5e14e7dd4ca30c595a1a92b4dae2a6d7232c945c7e8710e65d242a0b558a355a69a8d7274fd409932b8491121e1a6d743e9b2121f170c534cba34c6ad1c698d3a389b314d337d364225b0b1aefd3149db4d032b5ca5407ea058b1d999a624b2b1923163b53192435010e280d34d2192c5ac8891c4195024490138b163b335785d0959769b214441a637a3cfd2eb1490a22474fd3290f2432b2eb54405215063a1032505d47d3656b50a690a2280a357206599b1495ae453573111f6868758ca567106f47c059aa914e1d56a47c4848162a6e3a4744db14c98484696a314b592a057303)
(br 68
(k 8 12 0x1cc23d6a4758a872e445d0e3fc3f63e7dc24b95f837cadae950ff08f1aa6f95c75362345052a46afc6a8d52e91a8f5caa429c69a1caf4e8d318c0c2a35788d5ca3d6a13a69a1caf629251931f3ec43d720fb9ca0d0f57c5c47cc57f95e2bc6f282c55ccac24e56d74a8ac847cae3a9b125ac82eb163aaf23e28288c951f8b8b53148f98b211023146f2e85d30d065680ae5521fcbf23c929415463e4dc748ec249e98a3146296a758cbfe074d)
(k 8 13 0x13a5559b031ae4c93ac719aa911a10358ad5362346b877578a94dad47f8fb43c7557869d65ae9d38c34355322bcd74649b2662bcd73358e7109b35d8ed34e8ff47499b3553011fe578ff09e399a6d71f699abc57c5d02474d723a8d09d1cdae9963840a3a7fa6e062648f2bc95a0631d2b406768e9fe9b54933256a9099959014652ba994f99b1c8ca570366b144cd7e0e72b09dc5e1ad340dfe3fd0f326121cc318e75321a0deb192b4dae95))))))
(br 100
(br 127
(k 7 11 0x736291924e314bfaec368631606a70a1a64a9a86b586abc6284aa2e324ac8c8ee5fc461a256c580aa48c8b5ad853a565614225546bf18a808a723e32b518aaf8b88ec64bf0b58ca9e068913a14e204870f6a74ec66060811a68621e06a714e49d4334d1eb5868425465390345d0f1917e265461cc81a865553c352ac1)
(br 107
(k 7 11 0x18b5312b4a9f34334c435324aacc12ab1398b5315463ec4ac34f922da650d1934d6631420eb56288b69c3453be6768710d4a83ee0e5265686a556225566931f210d7d8de9530484be52643486a5d6a1f69d264f95787b14f3ea129509786ad5670b)
(k 8 12 0x69c1c39be440d0d4eb043561ab10f98091711ef96290734c459c4c586ad44648dc050d5a8812249962acc21d17598876083f566873ed4245c8710e5abe44a88723d32b3628bf2c442c47c5d2ac108f97acc11e5093a23d2b176084a90a8f09547cbd66878cc24286711f61a26489598771423eaa53a2a4f91f62048b9d89ecce3b0d2cd8a20e304ee458c141e770d2325253580927868812258ab310d5a8a99f501424458c73b62be50e12f0d46454b546a89dc35f2c5101434d538889304b3276327e899a0286be45392eb362a1c80a326282a4a195b15f211f1943582638b90712183b144ec6450831c1d326283ed63074e8990ee41966975ac3616af)))
(br 106
(br 124
(k 6 10 0x2d40894688d4b92624d37015ab344a9424c90d314a19985a92b251021c59b0d11ac514642e8aa13a886862a06571712a6294550c2d0618b170c540cee02af)
(br 131
(k 7 10 0x1073b4761a8717231c9918e7f18f33172549bd3626c9531d7e06f4a98e1cd33869d4516421bd522d46f86a0d5f0b029749545630d31c1fd2f86942a98e84a8fa50c848ea56a921617f119d92b93c357293)
(k 8 12 0xb10ff538c72a55ec515e45d035a8c740d622bd8a4ac942fc5896a5fc75360992c441aa63b471069dd655e2bc4ae42a9054cae42b57fc344cd4327446b155f01051bfd7e5c8cd2e4ff5488fae4849017f8a16697211ab954a3c8ea1e80a9c284f63fcb9335022e52abf8b8ff27a92ad423dfe43ae41726693681858a1535febf81a2440426cd35c95357c345cc0d0e172a9080da5730d498af42496ae45ca3b0308f31572509092bc96ae6432b12b5a8bf8e99a07749902835c8959cc5aa0d5f0d85909101284815fb3462a4a4eccd0e250c761a234c522240d0e02af10f4ac84a0d0223aa925680ccc7ea8cd3379390c534cfd40c74699030143ae62e97)))
(br 127
(k 6 11 0x8d2746511a4ec0c46b1c2fce649a066993a4692b7e9ae950d38b88ec5d1a1af454a88e8a36ba04770774d9646ba556b0d)
(br 73
(k 8 13 0x10d0bf958b525e5fa561ac121a95c1c0fd7c9f64a2ce321a65ac1c1f53a0ef0730411a5997be56a9b86c744ada231cb31f31d13a43d2a671f26387d27616839288318e59c7633090fa3f48319d427d820d0fa7a4e9590845a344ad7e87a561a25f1d53c1fcbf1be167eced8e21493cada20ce329fc52c1c50632ce69e20c8f93a74878ca31ca39fd068559ae431e326884b14f8799c3f9f610a8f125939fda229e7f85a0d6623c8306f3393b879070d7cb344658e1cc9d254858690d13a86a55821bcfb10b5b4df2b0d310b3792f69a564a4bd270ff3b7dc3452cd311a6f978af9fc49616469be76c78390f12b3e9fc85a744950d8587f1e656cd59890a5229e429f50995a544ad9a1a72b53c349786f8590d69c95f2d7)
(br 133
(br 55
(k 7 10 0x204c71ae8f15e26daf0d0fd8481cd5e956b87d2570908f3eb5e4a1f41f657450af26cfad70774db361af90fd84a3a1b5ae35e325151d12ad786b041ccfa0e67d4368a2a43e8b586d1506234106af9c90a955c8c721aa98e839a344192d39a549b6b899106a12667ca6d9b07)
(k 8 13 0x49d66b9086c5cb534506af136cd12a4c936264a0a54b55791ed711e63a3a0b5869a283578b32bd9a132b321aaf1f68f6b9ec609f259859a1b1d334ce23c869f268abd063e5031f6c712a4cacdae872066892b40e1a2bcd32fd8e33457a5466b460e1aec715e6ba55824950d1f54521a92b5c4d9a2cd7c8d712a8723d664b0bf8685ac34d121ac114586be55e344b50fd958734961e950a1928b318259a0e329d8485ac342d51e952328689d4352ac121af921a34d3ab36b8d1086a6da2f910d4950621d42b366cd420d5e5f857a0ca3929f6335a2514d733452555688d792c25f22bc9b609093352735d6633410669a74fa47b5c3f97e9b21e21a7d6b8b50d7869f4d141abcf610da2a12669aef911d8c8d74761ac107f668d32127f4aacd0e81))
(br 139
(k 7 12 0xd1464b908f59b348692b408a1c650d60abc6889d8c886a1e88a9c92a1a8c9f64950d87a3d9a11b0d10d4c91a4e942434d1889d44351a4953a83579ec3351e4650d24a86a0d5e2e45c99b2507ca0d5e66c345c99b199c8b32bc8f11f194343f64a868b38ca063a870953995e4659a2bd1f23b251452571d2a55e66c35f22128ec6457c35826f)
(k 8 11 0x46492a56689f499a869592523a3a9830d8190369a6c4ad0d50e1e344389370d21a8d21a9d3aabc6893321a68d4e0e14e478791bd370d7c89d28566cd11e4d9424a8fa1cea64ac50a4af9a19a62844ab4d66d717240cb39399a3ed190fa6999a166fb93c367240cd320f2d0f99289b86a0e7d8e9071ccd309569c34c724a69be4669a6b36b89531d0d106d11ae6386bd8419cd74aa6e1ac1266206a61066ba54c6475160fd57a0da3071fa698d14948e86551c368e1fb251a26b99b0d9abe67687))))))))))))
(br 124
(br 102
(br 85
(br 128
(k 7 13 0x11f0caa730c538de29c6faf87523ed561a6c21446d339cd54d532adc4290f6aab45398610259ccc3292b4ce7b4114e194ad99cb56ea516e5145296ed58b94e8d1391c4de27281618969941c4de0e26f61d54ea06f30ec659cf52d52aa48da224acb72a488a6e1a152652b63a040a1ccb112b65ab5081868ff2b63a28a8d8885490a40ce5498792b063469031b2731312f40c4682c5)
(br 134
(br 90
(k 6 9 0x3542658a445371d11b2c5362629498494a6a77b0c3c42d510774096335428954c9ab2b0f209336a644d9e622ad)
(k 8 15 0x25695132ad0952dca98b87e8fe6561a444086ade4165aac348d5435cad898c5be8c57f92b1353885162c4ed62b49593535626599fc488930d25ad271356bf4379262235f89a6c95aa61a45189966c5538931526aa16476a66f0992a58a0dead6aa8b11998fd1c4d50d53898a9926a4d53138ab42b66ab18486f46c3163b111554a86aa546aaa4ca62ce5873704a92d3d9d9339782554e61d544c9e66a2a50912ac3265022142dc6f4d9174a8c54d53279988958714995f89966a745c4d86f7e865355555bccc5f8a226c9ebf4cac34881c4ca30d527ed544d95a554793bcd5630f1864c83fd524ccc34d93524e56713a93944499986d503ba6ce235e22b10c338a226aaa4ca24481093989029909398b54b59fe9a9c44fd866bc452a0e293073388714ad4c1dcde888638ee6baaa6f85a6a5bccc84acd5b2d))
(br 98
(k 7 11 0x11d0ff2053387cac8884ce2281a6c8193388cf454e6226622ad9b93b16a267691e4e3352be296773115f9986331e77118789b4cc59cac61a5643c88b5e673da0c7c4dea206f1fd5b372764f6bf0f9884689923c9ea048d8e93d6b95b378889e9fb0f0a5205fb2b08fd4cc79e93995b5e8313)
(br 86
(k 7 11 0x25b110fd99c3c1be5b0b2162673d1327787cac2650920e5629c39a658e1fcb722efd0b784a0ea643c848de356229b18eb709e4aa2efd998aa94a9b2dc1fea72d66f35819172d5671f091a4879989312d63a0999c6c3691625991f2cec2426627903ba6662b59a9514449103bd7e1f3135c8bace7a3549324448842c744a9ab3538a9c9a963092d6ab13)
(k 8 12 0x9b3fe5a1868ba12817e8c33fc489669993b61c3c5fc0e6b1f13622f39103417e90f19ca0b5cbf1ae5f8264f30fb09c4a0a466b130b31670f2aa47966912c2888a93f682d7898d712d61a4453922710e21af0930c672fd03611223fe564ee1e21333153136bd04505ae4ee1f118fcf49e9367e90f4b4fd528aac0c5a96661c3e6a186b18b3afc3e2211e5f94a504aa9c66b2b11129c8f1be8245c7ed057e9113b7ea6a14f3d0e277afc3e262da296be7ea6b0f1417e9095866b131264c8a5309531dcdf0b08d878a29fa61a090b96c45af31)))))
(br 95
(k 8 14 0x435010de235fe4c46320e16951014689922680a35fe3fc9140526a71263e88126443cfe85a4e1a26e02b51354b5fe44cf6263131c52644c96a649385ab43f4ca46d132629a9b5aa122d54c89da2ed51a47fa2f0f4a886cd4d5135689354b61a7525296a268f935988818682061b0b418633f50b87a555e4050d23a5861a1033b80840a030d3ad55351113fe3e26a75989112461a955480ea4ca6ca98d89b1f5ab31136549114a86aa22972550243d330d15235537015ab0c2650d12b25623c7f8795532d10514588995d32ad9a91755423f5380a1a94aa4ad32895a868988bc34daa72729aa624a51744d16ad6a8512648f11331b546a9f435662ad0fa2662240c345854d95b4446a5696c056ab7)
(br 90
(k 8 15 0x20421d0b2c457b0c5563a41917878fab78d91d43cb10536a71d0c70f44add1e22e859175bcac6192645d6e85c3c309f5ab3104d98e1e4c4818e88790f8fcd43fe3e839119ba631d61b148da2224c449331325b116aab498a2242d119691343c859ff2b9a88309352e6a45e5b2b11e4dc3d6211394a2f2b2562b627350838388dd36572d5bb445387f9fca94786507f41b4526216439d443d84990ea8ec453610a4c9dc9b25a94881aaa0c839114dc74264fe4b8b09fd370f6192b132ad136214994450654c24ea6d10f24cc455b4b0c64c8852049922c3d6e1dc499fca926c2065a94aaa832632b43c0f32d88ab5ab0d0658d9fe11e9ba28b324c873fe5a2231d0a926e1b3313686cc4549372d6191b11b43c443790b1747422c34318a9a1b3346d0f2d5b89798cb72bf1316f170f240c449896e4dc35ab01)
(br 135
(br 70
(k 6 10 0x29dab3144aa445d1262a02444714c5016aabc14f3568ac4a08538fa8bb54c7988d580820d32c762831d333525a8ba95a2b7)
(k 8 12 0xb1404569633b42c0a19fb0949c35622955eff1aa26c6aa44a2434ad12252b46524050912b52b44c62046310d315ff2b10a62b1d32b7143868a1c35625988d98c4894ab35b83548131a555ec30955787b26c7ea16af2168bacc3fe6ac55284dab43fc93aa83b95a4dcbe6b0d25a1fc319672f9ab45620959495f45e367fa9c4c8d11297ec1d2aaf618499354dac44dab49a9aa9114e569294d8b345d12a514a22695d84ad25a23d2f1fe86d19a90d08f20e62c72058a995b9e4809a222efd42d5a628568a568ca499a26599a294a2e214c54cc356e2a43aa54d1222c52cc44d3d4a9352dda32927e1a4489029599917a18489948531434902959ec35862a50b0f60ef2f1fc9daa52685ab495a2eb715e5b94a0e30d54857d3b9ec7c1c5530d4ab0daa97))
(k 7 9 0xd1216ad0419c61a2770d45c54c7786c2c8593b1e61b1156b54256d18690134483a23453284a66647ea6d15290d22e4351145ab5aab71119da164c4953463e1aa4a8eaa906aaa432ade7e8fa461a4351f29602c3)))))
(br 106
(br 137
(br 100
(k 8 14 0x2fcaf39cc4314b7439318b839cc6da16b3b16e879aa3424e765588b29cb52630943ab4539564c68a316428b84595e8d34c22e42c53087d11a9129443ab4b72ac284ad5b86345d1a234812628b62abe9616e61a1cab1a7179c830d1731956b742853bfc4a91642b0c18d4e22d6e2149561d7c7f91e30d5f3b2be69a96428b723c46922af37c5cab54cf447c915587d10ea29575505f9574b8bcf429a8a214a730ca955cd54215244c444491f4ad433962bf421335213312bf3339917116bf16ead117509352dd22af069a3d6a5092a0e26d25522aba58a322eaf11a45ab49518645c81578c345d16a122e5187eb0d4e117328faa75b88b9f55e1b49555a467213b45cab444d33d0af12ac350ce49ca7a910de5396a8b87761cc5530d)
(br 135
(k 8 14 0x101314224bf576622ad8a2949cabc39a72ab80a342ba5a94e8d9d86f1ed3211b3b1429949846ca56e1ccb491a915590912aaf13284a459ead26a4e58a14a62830923414aaac8d031a9dfe5b95624c8b61a8662fd2762842843b984fe34ad46796a3fc56d651b3b16b47988b730c5acec7f98699122508a1246aa30cb491a91a5aac254a157b3e6a0712855e48aaccf1269ab0c5696a30d534708da5ade530d0a94c8bf9d845aa44ed16ad0378f491a0abc288c557cc6a7141576622a4c52b642997f8a922c122a129ebe63117295b82454254adc4892a508469dd32af6783f94e57a5424542538915798c19cf633d26a91428b6184a877529235f12231d4b3b15231b0d573d)
(br 105
(k 7 12 0x25680c5c4788f45c86936ff63aa495848536ff24298a764688d9aa1a8780ad45190d4056a242ff50afc06f8ba1d8a52a561313f8df5f13126a989b56a8780922ab14a27a45d1a3ed3d42294a1958a29f4ab031cf50e10ec73ea86020719ea1aa91561179e9ed521847f92552ebf3d31a8522b7)
(br 95
(k 8 14 0x1254344953d3e94b86a442635f207354688d86c042972b10b3ac94fa4c4a5cae1a26a4da3426e970d80ad457a1a45dfa2ad032824d9863ece4ce0ff3198eae91b3113685c94a589bd0c30eab0b9cc3445e7251cc398bf4ea0a2bfd174d55e8d09345cc32aa630d808379265bd1445a6a8d1265b8b72e8ff28b171568bb1d1b3d0ab30cb742d379c917a5c341bd564e62efd48a842350b86855c0e6a093aecd4245561f491679fc18e7d22eba5aa344889131c499b4fb0b1221f49145adeaa26250cd45587d679fc5794f45d2239a340e29145ade96ad)
(k 8 11 0xde91314244318df2b859397f87527a9167abc48a7a15e67ce61ac329e33e6624ccfaeab47e90d858af958fd0c3508c354c352221c6f212a314e42cde67a44849fd5a4f4628af9589aabc4f4c2a58089ea85228d2562542a67eaf95ea148bf682ab14b2a64a2bf4b86852cfb312850d958b752ca5a3421d12224c64d90352d1b3508d4391e235563f83b9fcafaad370d8092126c21d57030de4999ea90ab3f83faac98bfd3622d354c4a15b89b54d2d5ab5)))))
(br 97
(br 128
(k 6 9 0x6d0658682063e8dc3542bf11f4d8a5c94fa0993f9374b86ad412e7d4356a22f3d2370d5094ac90538fa99a689a994bf8691714a8b0a7a198e7b0f)
(br 134
(k 8 12 0x8597e3fe6ea11564c57e4c56a33caf0fd4aafc0c6cf3fe6e12f0b5fce5427501c6632d54840d556a12e4c56f3f47c83a7aaf24a26e5acf3fd42830a93292a4b48f8fe379955611fa1cf49b41c37907579ff37508650e63d8de45a857e9104097ea70e248aad3212f3110748a544c67a839c4253613889dde471489955209925d02651f56a2c251d3b8397e611074cd1b54a86cf13515e53bf67645e873d50c3c3e88fd8424ce331548970e2ab102a307198aa52a1845797e5527a7d3fc2a4978f8a922e375913d2fe2e2fe37315084ee0e7117e9509dbf67a5fc5c4c552554fd5fc6c1f4657e8a98387f5fc7d22c9)
(k 8 16 0x7eaacbf2845fa8296942254a9294b51faa1aaa0c4b4fd5597e22f2d2aa96bf5429114d4b42fd2a4ed42fd988a79134d222fd62850552ab0fd4a9535f50d3b9ec3c8187d0975394654a5481825d4e4c55695a793128d12c5a68952fe5a25a9aa85fa157334ec489524ac4425e8618ca99d88729e97a5c5e7ac91555a87ea857e25ca911f4ba549d8a98d82a46348d5616a19680679bef65452a1be369dcb6621433b9eaa406f98aa52a46c98a7b3b50bf44593b4bb161e4845b953313f49d8a990cf40ea9daa42a67663508b691f1be62a94acb5930714240d7e156a509740ad44b622a910b3ea843e8a196a46aa1529519ea110745d0b4b952b521610b4b9f56a42d42bfa3857cb781a16bf1b485cb67325)))
(br 127
(k 8 13 0x12b2b6a6a1cb41f6562572d509032a55ab51461f56a4a851ce49127b035087b2064aa3448add5abf0b52dc54a9c52e7aaf2fc5b94e5fd0cc6294ad15a50abc3f53d4b49ed2e2ea9418950a12557e2158a6318a56aa54681b2442aba23535a58a6c7ca5cac2b69b1b5f831a222575350e2e8d14e56d349d85bd0e2f3d6485bcac8d85bcf53595a0c16b2b9a96e9309ea84a55b96a11663cf53556d0e1e13d509471769c0469856d2d6a2a4ad192a715ab51a642491a1c3e5a14ec909946afcb50a764848a9c48a657e18d6b438f8bf11b0f4b49ca964fc6315a548a72a45a9dcbf318bf2b4e70f98d0c5b97e2fd4654b4e2e1062dce6ad106a909cd2c2dea6a5cb62ea116e52ca9ce509578969cd3912d98aa54ec9132424e6143172669614699147179cafc428af15e8d142b726e9654ad6570d)
(br 132
(k 8 12 0x12d5284bcb4a69f56a1f59331042d02b5aa92d95c9469a1e64888a1e64c7d2b7eb144d556256ab2fc256735595f0f4c87d2056a0fe972040e67155a542acaf388ab2de629164c34498bfa184ab2445883579c42fc3faae4b110fe5b84ed26bf2568f8b786aac9e91a590b4351f23f2b23e16e499c49186c3c24e76a188bd0d6ebf07186b24e64b44d67ec924aaa87f31532494f3210a1cfc7710baaa24559e64b110ee21eb73689b42c498a6b796a444b63e45c3995f5315677256cf869c52e16f1f05f96e5599f558895548c9606ad)
(br 87
(br 157
(k 8 11 0x64d9c21a9987b1c505572b0ab2fe4a5a85291764aac8b98e8722e22eb22d502cfb9a0c8b818d8ac92b6224a5113260e1354455b2d22ebf2229a92b31ad421d6a2ae2e45ce62d51731b261b5324a8690d41c83d1d424d54729486a5d5a558a109ba3c3486c04a5ab56a43467a2c3d956c787821a8b468afc35fa45c8b62a1c80a1a9eaad933321a8584ad1ac96288089595aacbf0ad8bb24e6256ab1564ae16bf08186b2672a3)
(k 8 14 0x774ac95ad4bf3ea5b0b16a4a98a2dccf25b0b50c1c2362e2728d8d91127b1799c045055618c9296aab27254c5d0617e649cd39518ab2d455afc86a0ec9a98878c52847da096ab72825aaac5ab3c2de1e2a4b796c5e562d4c9192731379292d54e2e13c975aa0c649479689cc966e95a8e1621ec52a4879922955b5f2be4d88d0f637a85527eb3c5087322e63a0c8f22c3e9522355a509ee1e15a6d5a843d4d5f45d92b70da2831762895c5d5254c96c5ea20954054b3d21a88a6ebe7eaac4d95a4b437b260e4b50f95c2e6731))
(k 8 12 0x5b99e85ab442ccf2172d5696ea10a788a564947ed063625b258590d25b0b15a4898e54c4666ab21a8589e23486a167d50afc5f95f4bd1155b4c5b92b85a22508b74450b3e8a925b2b8691142ca12224f12f49a16a95693b2344bd0e4996e7d2b50d80ad434e0e878808fab52b45a9a68797883a8480ad4b18c70f12b4a48783b4d6e09e9fb338fc448dc0469a664f65f0f5587d252439bc992d46996a4e5472b65b25858ab27ac916f0f34c4ad422dd0b34d120e6b742d5b2d8b8d31176999287b1445c99c3e7a45ca77ea4a80aac9884f23c974ae4a25e02b504bc1d0b9688ba5ca764846a5c3d956c787ab676a5))))))
(br 98
(br 100
(br 134
(k 8 15 0x559c49516ea114e5188f12aa7548951524aa9ce6ff26603b468b542656459bc459ee764cd0b212ff3a8a7424b531847aa5092d55615a54a2c89a5c3ba342ae670f0792052e156a94788310647d4d3d508832229cc4c6346d2e2eaf03da5c8b5688b54854bfd4e1e44746f47aa41c5529555b5c978af0c2a714e9508ea27170ca4ac267a83a84538899cd16ad12eb5af837cccaea9c56ad441cad50c266e25457a128b85d23516a10279c4a18484f0ca46a8516ad22256ad696871590e31d0da3acc41967a8b5489eabc47cf640a5c4b95e870ca8b50816138c263e8bcf47741d2ac3)
(br 142
(k 8 12 0x514284c6b70a7409132274508589cdc83c6ebe4dd1b0af5092e53a0676c316a5094e40513479114bc57a7eafa9f13a2820626c311f15f07318652b5173b9b89dd3c42a9701187078da1c4b91f6190e4ad5e478a5c068a2145791f4b8dc5c30d42528528c327b1750d2d5e1cd035385092b469124298d46214214b595a2e8f54bfc2b4e2448c342a561528f2727ea044b9115aa243796a21e2e21c9761a1626284619115aa2e8918635cb330e6230d428509cabc8550a043892e2d51e2bcc350aa63e11ea9294a12b46b87743a1602ab)
(k 8 14 0x2acc380822556c381c7c25653aadae1024c5111130355c7d0161d345b94a4adae47d2b11295c4d0157a3444d0e0a789a1e364240df532cd0f130899b52e4250ad755ab429cc30d395aae1e888849873783821f61446764eca5c5d5e10aa5c5c5794b3b84a3c848654ed87371174cd5e445ae12a5494b1145d8615ea1294ad84aac426c610a632a54642656a183fabc84a0d4330e96ff8f873222af2b44388712f5fa2adc4590e40b0c2a42bca52a6234b47c5c428858b842c5c5490b439894b11a4aa8c47aa622ff01cd43094c50a254a922e8988861d4d179c853a128ba5cb356aae273d28a8d8505571345c45e7a22ea1a0c26562ad511fe55a849da2f391164b822cc33d5283e88f52cf5522dd172acff44c463efd)))
(br 85
(br 135
(k 8 13 0x1332d41e66280b0c8fa275d0d39891f4adae4e6268d1334d899c054a4ad336b96923626ad07918d3652a1261888c253330e7618f3b26a4be23331fe99935295a72b6b93b4e6273d05293330e233b8f84094ad72763fcb72968309958a51a66f277092be0f2a59da9c3fd3d89d049e911294ff4db0e62fd111998c730c1cc6f5389b30c9f338f8204c7b59fe5111e2dc9ebfd0a4f50229cb54699c52844b1ed64fd314f5fea989c744a9321bcb75092b42495ad5175793147495a6b092122dc818eccc2063ad32964d6be11b6b9dc4d362036b10a2153246cd42367697a3a816b839cacd344dfe4ec3f90a475029b26a7f90250cf5870d)
(br 105
(k 7 12 0x43486a2e53ccf1321a7e87ec4d09435363f54b2b1322850a0cf3345c60943252be8bc4d0e31c54cfc88a1a1531189d7c8890254cbd36139a79bc8f143255284dad5171525aa2f137fc74a7a2e8991121b131332233fafc753644d3b7fc04475114ac89a1a88cec4ca130b4788ec2492a7b112b254c365e4952b12585d3c4050d0a9264793bc966689d7c88a3a2a61b2f37844e3a99425fed7)
(br 160
(k 6 8 0x44c404835790161c94445ae44602273012732b89a342bcff44d0995899c45af3d13985a364962644d091025babc8991e57a94ff95895c9454cc79e8512a5124fcff95c4daefd)
(br 155
(br 107
(k 7 11 0x929870d12e1952530d531123a2061a13faf8fda9a5c1cebec709e474caa988ccc26cad92c2c2163a1871d212fd448812727ea849cc8443865408a7468c33fd13119e8438dec756c4c3791d435324750d53a4a2a66f3fc50cd6132b)
(k 8 12 0x2d4c32b2889fb0921661a127ec9497a168894a4955e8981bd4232c35873907ec2cacc355e15f0d3f6262942866b0d14afd848538c15aa130d7fcac9992f818a74ec85a7725528b514aa71be261fa4ad2f86863a5759929bc9e87592c4440cc12864a89cd40ca509133d8f8c12864aa58491321229e6b037fab43042854b1f0af50cae1209b29ebf3306f30ca9a58512d4a7196671f88831a844ccde888b540a1caf92b978de4186f99a6c5091a5aabc2854e1331132b0e1a06f63d3c2048753820622875ad4c4393f378b32ae43a04a93f95ec310a1fa4f14e7310e4da1488a5d021fd661fd535f898b54243090a3995d16b4b214c611eb554c4dff1d))
(k 6 10 0x43ab50125626e020ee9b56c94899fe3fcaf30c888ee9b808af3fe570d0de40a227f8818b8613048911e8106141a3459ab6b230c9b548c3102af0c240a1e031d)))))
(br 97
(k 7 10 0x6bc94419132b28494b1f6bcf42be730d0971aea910aa73788941d5e7fc748f841a064a0a98dc96023fc184773ad2c4087f3fd33018684cc05531114dc349d8fe57c6c26e62ff15e2861a55d0211f4bc44ca7fcde3ab529a9e84b8f47f14e194a154b5e3a0fe83c741e4a198bf636404264fe474fd4dc4dfe16e9913632aa42cca9288b89ae9932a5c4a93209b989fcc225502b506f308a79ea861b0f)
(k 8 12 0x4250344c8391d8489923ac1262fd0dead89cec2066f2bc6192c2c40d1e5395eff2161cc5791e13dae98d4f1315e837fc3c41e3a6b82734f0aa474c28f63c4c35e221031d83cbd0e4ac638449f51f252562568f92bf61623a113394764ac78b8878a907d54a8dae8ec4dfed314557a12899fe5342862f1d081928ff26d2b86a0c898af10f13869feada5846c6cc71164362e638a131abc237630b586d0cc69b2371d143638791c450ce69913639a861b0921a2d486a84c64741ce6a8eb1c1e473215370d4cc4c06342cad061324d8e70da185a98c4d4a1cf4c69989bfe1eb7))))
(br 126
(br 82
(br 146
(k 7 10 0x51483a16959ae8d93935d8e08f49cec9586f6b860a3cc30b9ba8423e79194a19d86babe164ed31968af0af89ce457cac9ba562be26d7a0aac559174a48e9aec72f8c11af292ac60912c737806bda6268760cec6ba8e27661958b3a7c2d1ed3)
(k 8 13 0x11f15689cd489c3c0ab89a9e6a2865337129838285562851ec90d38b8ad0a7505ae890e64285b5388f19cc2a155cae261099ba9613353b5d2d44909266a74b55aab18612a32913094ccc39dc3c55853aad12c91132a709559296194b7f8458c6c99d96b54d711717f956c98ba863f3d15a30ca91123ed049ba52970b712ac32b8ad18695398d77f88b2247d639e47f8ff49a16116ad15ac79d87d31a361e18c89a1c58a542de269d90e7d6992d23e6150425e5630c243ca9c2172d6bb0c8fa1e6b94137896cad0f848d72454e8925a4b61244c278b70f4b54ead5591f0939d86115a6f859ff372163fe26d325220ec32dce642d1e7f90b24d8f0f06f859fe22685bfd86d7113226998da2ad4cde1b54e35c6d26d8624c6718654d6663c7c5998ed730aad4331))
(br 74
(br 85
(k 8 14 0x3fc99a4b31125aaa8215599a826f9892526b41899fe9110d495222fc5fa0c750de9e83aa5d3652d7f0f98b0c6195e468141b79526f45d0995abc579177f86f61afceaa12122266f122a715395c2444d7e87b0e6245c8726c5162eaf25aaaa1ec34244aca9986bf96a461a27650ce457cac9d931424919ad564ab127653a4a14e8b9c4b144453a4a8ba4626244b124c378918797f354461214955656732968fc2448c5dfead27a1bcff14f35958912223892333037ccd224ce1e1c491899134ce22a7098a23353884548c255a44c554ea37ccd2506f988ea34b0d52d7)
(k 8 13 0xe709226871373990eff2723fe6eaf0a184a164362e5553522f0d0eb137fc3c12489a3e1642448c4e2e2130d1a27525b177fafc21d0f9d886a048b90d879ce1221b178991744dfed310b6b840c355e34446ac443676af3fc2b4b399b5c57966a08af68c4e1e42d1b3fc929a24c492aaa7d2aa91549624955b135fb3c08183abcea6b88110291129838a1869d4d74b888a62a925a46eaab108daa4cf378cf2e892a634111b67d54d24c50d555629129642d1343489bfe7226a98c4c50c345894325a391f1ff13262a38739ac6eaa755f93b47c1d54331276838631d4cf89879284bf24c6f444cf98c6c33c2fcea67cc626ff1174b8914c55219f07135aaafd6213531a2e5d12e7550c361ec3))
(br 86
(br 100
(k 6 13 0x87022651ce63e8745bfc8fb5d09137888ab1168750c749686b9fe8b2266bccd09aa9d46b9fe2861214221ccf3fcab58d563a8510d578ab22c43956a7898a714f0d12e53aadae0d795aac60c361335)
(k 8 13 0x1bc930b39ba1c43b1c3a842a2cd19bbfc3789b0dea77f8a7215270f0e61cd222448b7f8911cd26bf1a2928ca244654b90908bd4d16ff24a45a2f135f81a50b291ff1787adc928d186898c345b926434df1309726cde49b5d170e64d926133389830d4bc2444d362270d4bb461e5551726b090499f62646c6548c957ecf0932849ba46260ca43e6a916b849b5cee3fd138b91b4ac934cc25eaa4491a48c4c1cdfe6b8869ae7130491069474e26092355899948e83bd7e260ef137f8ff266d70ef1387a154e23a2a6932dd2b276a99671f4750a474a996663c7d2b12e284e72d3ad548681de96ff35e562fc24ce24886721f6f2fcf250cc62735848b12848fa3a89a1c9fa3e67a6c8f97e9e99e06522b3d669106f3c94248b5e4aab))
(br 66
(k 8 13 0x262b721ac326245e1a244d792986ab084986554fb0d878ff0c7434ffaa9f5a621e899fed368ac451c6f3e9474748eb4d0e28b0d58495d543a90623f559ca6aa290ed17f91d0ff0910658cc6ff1662ccc71310f45d2b848488fa631452fc5c8ea1e2622f137fb4d6e102a7129475314f6e2b735d86424a721ec323a848a76b90f61a044392243d862bf1347d0f6b9bc878a98c29e91b13489134750e44d094dadc44e828489127a878b8a761bfd56a11665591716e558ab6b9873516e619571d25630cb7256ab89935424619fe55c763f551134255630c7d4263e8bcf542c9)
(k 8 12 0x11335c35cff5395ec90ab6b8fa29ebf51563312260cb1348a3a44e7a9890717e2fe2e45d565bc4c89cf48da2731a2843cec1d6270b10e538eaff27644e16273132731f7fb2444d0eb70a95b94eabaaa84589422dcab32864bfd3b538c9194d70b732c4e66244348af2c4b72ad231335c4892e54a9e6a0cf5888b5b9560fac94b55f330ff64a9c6497e958a5cadfe4b55f17a2c342364392b8bbfc21e8b135b91b4ad0f34c3a9cc256bf2724ace6d3a2c4c0aa739a89cc4d2ba2bfd62d1)))))
(br 90
(br 134
(br 97
(k 8 12 0x4f254a106520532bf21489a36202a1d2c4a8cb0fb085886540a4c43d6240a5425481a5a644c9112554324b1340a5d7e7f0ee24c975f84452f554189764c2c21c85328fa1f4444ca814b84588ed2d06654c89710b5350adc18c773084ba973f06330afc42bfc309821f56250d550610a2852f370fa3a8611dcb34b8e87d0773083198477a5a6602182970959f8455349e319861e9b2c29887f0cb3f262bf3fc222bf566c35541951444a5845ac66e7d8e95917e67d442fc7f4ca9b31262309294c59f6187883cc4106636164898a6475132b194b8e992650754b9367d8083aa8c3ab3c1170f67a1542a9)
(br 87
(k 7 10 0x324b72669b089bfc89a66ab4d95d25a830b328e5b2b11ec98598425e639a8831651a226ff4d9924d499254306568d1114a889bfcb29b55841d4c5351d5162e324ad1f49f3315a64c4d6f4b1562aca6899361572b07d88b26160d1284813d87d20e573307ba386895a7baf911a9c4d6e97)
(br 77
(k 8 12 0x4ac7fc3c3fd113ec74958938788790f472570b89821da72f2964bda6938e895cb50f12da3a1e8ed7421e8669d2dfe6109549895cc6164ad0f474757faa44aca93f9fe0da4f42c851319baa40ee592b65e1647f21dff4b4995f10a4bc24499531d9985691147e0222301af92915b117fd2c57cc23b95f8dc3e261dc8093c474b280d2c3fcc23ba14a969aac8990fa1a664c4d1428508d24c51b3350c87c4d2e15a58841a14ad68a342264f56c4696b7)
(k 8 14 0x52c4ed26d31a6c933c8e897a68ad25d92b708e9fd2623e161528f21697648c95b88591a6116e8503f8df375191ea923a8788ec466e584a2c45929767c4c4d442956d38095d11b42abacf2224687f5bd2d5a1dc4c5a69ad845bab5922acb725c44d9ea596ead1823b840add2ec984844696b706f52cb115624d628532942d30a169c1c2cc93a591a22250d2d6ead8ea1c29d0a22c88a4c99328c910a54b3d2a6885ba149ba1e88aa4558830d1a6a4d6f4b56887abe8552ca8a228d26ea923ad310695c2c28eba428a354b3c535522a54ec910a50c69d355215b4d32696b73e8d3058b4cee25e96c44c126561328a76895b5d15d569a6850c1445a62dcd3b0822f0155b4cee688b756d2d0eff))))
(br 142
(br 128
(k 8 14 0x9796ea50fe5556e41da687276445559ab0c52d4a43a3c618c33f91a25d035b883a1da64d49b26689a06b734d1f4511a1114951e655496e2268196689234b711ed34392b1133f96e895789d9fc47d2544aa5860b35f2071f2661bc8781cbd36ab20615e43a345548f5586161a6e961561575552d1ea50cf53cbfaa87f2fe96c31569b54c6c9a9a634d0a2572d34d5215a7f0b224cfa56a342ae2661a6c23d92a934e96ff)
(k 8 14 0x223531865b94a40e271b2068888190a54c6d1189aac52e0617f572bb1189bfca688540c89aa6362a49b2dcd316f4d4451e40ca9052926415b9524d9a68513654abf117f9f426d4a619535b8b6d2d557f8439fed3252aaa62b716e26cb7a5a062dd531b89832b0c61aa43295540adc499295bb4e0ea125233c81adc2a59e40d6f138d8b719e5bc4c8189fa96b721e9ba96a989cc5fe14b89a07311662ce3e871119893344d038fa6d56ad12946d8640d1b5b82b4b130431a859f1b1114392661888ab5569b0ab33e6288aa446c2dca54222e83252a14c4c22c443a859e2ae22b7a58a5c24c30a39d85fceca5cbd264455618250a5d869b1316193388aa66e2764bd0eb11825ba3c43843a94b7948b747a85a725))
(br 146
(k 8 14 0x1d4a50870af52c2cc3212cf9ba36297091530b40d566d22221d4a2fcaf11e57a961642d6e1630b4458611e40d030b679f41bc2a4d188a3d4a45d0b5790742ccf26f1161844d1e8d9b488a8a8dcb444d114d9a615ea518697858cf19e3fb0d527d3ad1c23e265792f20f3b45c5151f0b529295b88d91f132bd9e10659c2e9a41d0b09785abc4bc265b2b03b95f889b55606d4daacb75793b2771b023d0f3b2de8a4ecb72a5572d52819e9d8ff2d54c6c2a65aab61c0443a360879bc2e12578d146d6e2230b2dc2ca3e40c4f25e7798a6d56ad)
(k 7 11 0x10f12f093fc264649535bd3556186a98d8a6cadff310ab849fead21261909555424255a29452aa663072964b86125e1e2bc8bd2c97958b756b44445562dc88aac25c874c82792e8788ced4a23688aad5e2ac4d955295531b61826cfb1150c1fc9b34d4388d2c2947d2e94314b26cc71b2a6a1c7d3220cb734c09a3e98c774dd0e226128630ca51f636133438f8ad64814a9330e9f1b90aa5ff01))))
(br 86
(br 146
(k 8 12 0x42c4cd436ba1285b3c849a24256f0d0af4259e15ecf8d8b76393b25e9310f0b06b99526a18751266d4d8d724d520d737cacb385b3e6ea10b343a064ad0384857e6277262cf29699c444bc42906cf9588599c24556be14663034d877262a507737903574ff0935c0e6b3849aecf858932033319e99a12b703fd56124ed4a6b8d767c2e5aab089a45564243e942aac4d9e123135491312d67956912be160e71b15703041c0d564ace7090cf86898a455626486a455245c4d6ebf)
(br 134
(br 100
(k 6 11 0x42daf331ae7fa3a0d2304fb1315225e16d7476661ff432dca953a135511a45dfe2a50b29dae0fe7321e12950aa116558e88b0d3132031d5789719e9322dae2bc43956d7538a10e2c14c61335)
(br 85
(k 7 11 0x42d231312e9b12e4d8854993548b5c89889cd58e7f92d12d9aa5dae44d2d16e5f96663d2c9748a644aea246d2b9a8b735ea643d2d1ae8ecac42c6d2610b5f26a16f0f42c7487abe1c52d9ab5e664dc5ad6f0f073329531dd0a4ad7e26a716e899ff172aa2275f4d96e2847922644d2b1367787a14972263fd2f49a5a5fd2e6b09)
(k 8 14 0x1267326c84bfc426aa3fd0a0b342c266a872ba4c51d9993144cff68a12cf26210f3533cb7848a5c25fe2626ba12cf4bcb43f8ff4d87345cae90639bfc4590a8ba4d1a35c4c92a1cd1a54abc424e64cd1326b2b579336ba5c3da120f735688278a91ccf7331353d92b131a244ed6424834ce6b2b3784d5a31350dfe9b1367f84b95260ccdae1433584a4d9e4cc53c4c68bfc8e92b50e121a3437f88d1324699e71122b389cd442434a6c45e86ff44e7a1a29b0d18bbfd1346849bfc849a29b67a156f0f2120e6ff46a163fd09678732870915245bfc85c4d6ebf)))
(k 8 13 0x968a99b9fecf2ac1268d11aab33c8f8cf2ae26b7878afa1d370875baac22d6eff64a147f889bfc938797e10f1b206ff64889a375126c88aa42a627330ff4dc259e29c42a348489740c499fe8553a6d5640c9490f07252458a9538ab99c4c2ae2621cab3fd92855bd548991349913678b733e3621c80a1eb76392d4250f0ea5b99e40d134cafdfe0c754d4e99a071f29696c04aa8550d7329426d4c891574aa891329926d2154f1355cd424e527f844e6e7fa2c89a06c743881bfcc78b95618ea143c31d42ff12e60880ccd0344d8eab4d8b354c972270f0a9cb63e80aad6ea5)))
(br 134
(br 100
(k 8 12 0x152ab156870a93eb3c55a9c988af9bcbf4882acde5fd7e8b170a32c68669852e7296afd521cc4b6bea953bfc24d6233d6642c4bb4d5619e7d131123111c5566f54854c4c651572b53b5c5987fa2e8f21c959fcbf3992e3066a2cc48aac8b9531dd62599567312f55a5da70912e2fd1b06d4bc7cfe07f8d86d25e3e2867f25e1f610ea28cc6bf9a81fca35fce49f97e978593311b43ec3352233d26a9da368bce52d17e15f3b8ff7526cc552c3)
(br 97
(k 7 10 0x9113d37b5cff27a514a983a84558914e53d0cf85c1d432d040ca5174b89ca6c3f99562131b09fcaf13d57838d849ed34deab0e22ea5d5225ccf19e50e7b351612eaa5430f2722469687845a6c7f07f246730b9690b22c9ca2628e75a2a127f03d3f89fce61691aa90f09328e724bc2d4228442dfe4c68e3fec6aaa0c55562989430f05d42c2ecc6fa2373917525b1a4552bf)
(k 8 13 0x12f2b20c92cdd5ea10a945d5f0f085ce54243d522a5362a5febf10e29cbf489171259aa16bf578488918886f98abc879110ea6f48c4c4b50f34e2eff0de4c5324464ad754aac7f81272b3fc2453bfce641d0e4d483a6f0b578852127f9ae9313199a4aa92164d89b26b2b579313fc92b5d532d5591722e23537310915599f1314e2ae66d709cc4d4e11b438bbfca19559a8ab4dc261e234858a92362eaf11a45d5e235553e91748c4c4e4732a54e2a62eff0fe2acff4dc257e09ca1e762fe168bc4caa8fe4ae5e24c6f1fc77879175fc243f87d14e84aae1e49496c2495a9e5e0a94b5575f0ca4688499507a9cbcded7077948878bbfda6b1)))
(k 8 13 0x12d5b91b0f152c918e31e0ed311105943b04b1aa8b730c9b88763ac4cb251ae5b917468a92270f0a988d5430a228d10a30e222dc45e7288aa65a15f9c8a7889851b3115325558c3235928924a4252595898d2d039e887cecab08babcab9ea0f5f4684ca4aab10a10b294bb0c27a56b69fe2266331e1ec14d861c1c4a4990ceab89c3d6e4ac2dc53aacff28a5593f638a5addff179ec4c24caaa7aa9a1cc7979534a4c75bc1c6388bb1cab9f843cdc4ae2f2922eab27a83b1e5e2acb747c95a6a104d96e9905993532a9558b730c88aad2e1fe2bf1760a348b88555aa59301))))))))
(br 106
(br 134
(br 103
(br 125
(k 6 8 0xad21c5895b091524450b5f844c30cc4fe952a55ab90809dd324a88325d422069926aa110220d013ba5d6a1724a943392c21c526284714bc3d52c3)
(br 135
(k 8 11 0xb515ea1156226a19dd5e99046c4d5a44c612056a931fe5c8ab619432528ba6a485fe730ee408de9a91730dff3957a542767fac52a30caf4c8b9272af2669d8652fe86c350a2c5a95a2da2de573b5c92b12a40ccc3ba2e9ad0d5e234fd1fa9bcec8ba6b4361a5c0ad90ad52624a4c62f431331304b9c4a13d8a145ccd5e22699aac37a5c4ee668b06f928a12526f999311ff5112b41c5942c856a935c90710798a429513220e8b5a88e9952e7107b559261ed2e45a8586a9)
(br 150
(k 7 11 0x159859437fae44464e2fdfe4ecc3152a1ac83992e93a54a998854cdc99a2e45e767fa0d734715230c972fc30d562c57f314a89b22e3aabc458ce2044daa4eac35084192f1722e9d9fe8b1565097e1d536c35cce45895216283262952622b30b3a93141a855e2a4b71364abfc548ab5a92f0b5ccac22325217175c82d626b91362d62731424ee284b509b2d6273106f4bae552ad)
(k 8 13 0x40b0c889f42058697212ad07fa3a8b4dac43fcfa0ce7d47586a1226998b7958b12863a30c8b2d62249c4db0c61a14b518640a5e162d440e568b7fae4579623e8ff4a493c85728489908599a4a61aa4bf12e458b909722cee38b0d52b5186574c34cd16a18e84452aaf1334253695ae43b8cac32a298845a6d7226d62bf0c3aca56978c37f8c38ea847f8a98ea56b53a8ff186ab10221556b90ff26d7eb109b5c895c9533579fe1358e9fe8b61a845c90e216975789761890d75feb541884a4c9b2bcb5256972625ca541bd36126b95aaa55b37))))
(br 131
(br 133
(k 8 13 0x1a664a3ab10fb3fab4b50d3152b50a956becfeb918e5aa6c4d83ba4ccd26c669bd5a106cd5a842a4c8713348897a669fb4d5a6f5ca5c3796a6491d49da6b70b79384292a9325d7225c836685ad8c3365aaaccd36bf12d2fe4a5a86f4dd2d27654b2666af16e11d27813c6faacb5229754827a5cb75086f13d6a20c91094a5c913bcdd5e26caf25c911061d4831bd22955f82fc949bd224bd3b12b3f27a5c319473babd92c3)
(br 151
(k 8 10 0x649f673056b15f64252764ccc5c95a2d537031625c850ae44d8a145ac4b58e8a9a9d92d312d2130f24e84b266626c48a12c98194b116b91224bc244bc9c8e884a05928769adc508ad5a9092e61e649f62dcb1136b50f22a51a4b96ab9b68a5ad484a66c90ca568489dd92fb93848c9c92843d2d4e5ac74a596e2b52e4acbeb9032a44c95896a22d5b0969a4c4ed22245375096a1555494e917d84bb14398de5788b1bd2ea907325c549228b9dade1e49c4698a9712eb518aaf09724502b70771cd4e2dc7749848c0d3b4baa592c3)
(k 8 13 0x2be8e9512ec90a97d85a8a94fdf6649fc5cc3c9388b9b992bf9da4c69820ce32d43cc99d8bf1730f31c87aa66642606b716e4b4bf13f37bed22152fb0a97d9bcaf27626d2abfa38a12dd3b266a91334eed605337aa4afa3a561e206a9091539529564b0c5a9922a41229b5f8bf28454916b5324ff3b49849cac5096a64cec439262c4a12457e21ca964d4c284a5a457e64c0c244879f843cfc43d2ebe47d2710f3fa9b4d6e2bc57b2445afd0f0b75f8b7878106499969298aa5933b09b5fc0d871d1528e8c92d44babc3ec2e6beb53f84bcdcc95fa4e7649c21e3a2d64f0308ba3ccc2b49315245a0d6a25c3e94e9123a568cd48a2d7e64ced6e4ec41ad42048d244959dafc51d3b54bec469224ed2a23e2355f3b54b258711)))
(br 75
(br 97
(br 95
(k 6 10 0x2444cc746492945c6495f0b4c87f2356a5c9dc4c9422d48ba76b93491d81a2c3a9328ba9a1230b0b93f95f81c75179fa044189fced2945d22216a13a8a72859295)
(br 59
(k 7 10 0x216949d51d22220d01a5ad4978cd2e41d6b69fd6531262ac9725555e9185cb44449c8a92d68f2945e7e585311394a55554a445ac065efb09109a94a9c5ac265e8b89bca494cfc2a4b5b69232f81898a5e9f93c3692a4c4ea57a4616c9)
(k 8 13 0x53a04135925089692d2ea444a5f70f06d0d24d17676c938aa420e768793b64a548191d45a2e252af0a19490120691aacbc4ca3a1fa5ba86528bc3ed25252923a476722a4b794a848794712a54c3e528ed448e8ab48c467e4452913f9d893a5e4467e91aacb440885841a46528bcfc5552948cbd52fb12930894aa5f6b4c3ec2650c9539fa43cc94451d9f887a4efd4fe2e15e1356a7110f3da842655e508b75a9951613b45cbaa10f62689113b88a62c92e9c494a2e4a5174193b277598793f4451721e49d3b9b90fb1ca52243d378e995521422ad9a4b676911174a6629dc3c9885d1a676c94acf43a88b8092942c8b1293a92948c0c9ca228ea173f9b84a6be8fd9c8b2221fc5fa381bd22651226d204759ccfe5a9b)))
(br 139
(k 8 14 0xa90ca815bced0b16e8497243864c255e2dc84a632d172fb14b578de2de12c939d4c579065f9114c50996856c247e952cd2bc4891a628e254aac409522f95e23498aa4e66f15e56e76b7878bf10f1d15b9da3a98abc2dd020e2ab4ac25933321e6490f4c45a96e2dd93094185fbec849314256f0f13157a12c939d0c2e4c94a8b9408b954a8c17e7e5f8b7324774fc878e82ad2ac90e24885b8df4d3cab612444811029595a5fadc5de5642531569bd72d3)
(br 133
(k 7 13 0x2e498ab52f037936a98e8ad5c92d66cfc6493795abc284b94087b4aafc4389b2e456936915595e2724f156774ae5a244b96985697277254815fc946695e2b4af0989dd5acd968ab266af64a64256cd0f69b5492b408cd26caf3bad41dd3f568d324d7e17e2ac879f8dead5c84ec8749e7ead0ad15a7549afd9afb)
(br 151
(k 8 12 0x324698d34dae43a89b2044da2e020a67164ad4213034a916ad0a966838b341c5f727212669a68b23a4c49d9c59aa95689134c770b5549a72b1a634ce250d273b93b0c3291c552ad5ca4c8496a4585f958c915b092d6a62d44ed314255a64a2e860dea909b3a838c75095690964a2e664749b212c981856c742a48b56ae50969adc2b63a2b6125c90917238ad536324424cd99cfc9d99b534ac84c0c2464a0de27c24ea42592d34a869ae43a8e2cd0719e8ca9116a9b24298cad520e6579372b1365cc0ceeab)
(k 8 14 0x56942bf1531d03fcfd295696acd23a1dc3ed5a95aa652b912b1a6ad4d438b2612668c99889115e4dcc495ae4cd548b9334afc241ccafa9cc4ee15a29c94a72d499933a38afa9cc41c4a999b362227ead26c818af959dc40d2b928c526cb9121b5a22710e2c99989b5aaa63aab04d90e8b988409f481ad64e1bcb507184857c3e628b9489316b531925a86f2d5522fc38ad4c945ccc22e665ad7795b4c438b52857e49d1f24b3f6989121d93038eadc5c93f5f8af16b3f439091a6649f43367eb55b8cd16ab90695aadc3eccd266af3892b5c936ab5489b27ead25aaf14669992988518a73f88aad2a2e457a1c4b4c9578ad2e57e87add173b)))))
(br 61
(br 152
(br 95
(k 7 10 0x2c48d06d58a4426d6a26d6242cc74c9f449d2225a28a443fa1699668d331c8b94885a44d31228d099909928b89ab42e8ff298fea10cd245561cccd2455a1fe7321689b25623fc75069c5d292ea447f99d422c53695)
(br 135
(k 7 11 0x990e28baa41c49554b24b50c27da844c96a2bd422658e19aab4a88d11757974852544a8cd5a855b0c50abc37b24ba7154cf46496e8b8992d42d4d24ad0dff2b1132be8e2be2e2c4af0e2b516b1334dfe771174ec8b9a6ff9f9634cd3b2dc9db4e521fcab14eff2de26ad)
(k 8 13 0x4cd134051d0b72ae26ad0de5796f2b2561d5012b626ff0a94795e44caf3796e0af4184795f1737aa6161531330dfe1717fcac438fe89ab56a44d472dc9595b0b1364cd1356c45572d2269da162575350d137f893a269da3c93a269d87761cfc2a56e24e77619139dabc5368630cb52a626ffa59274cc54c4c84a662a67e22e26ad21613248abc4f2a62677afb242dd22648b522e7faa67a1fea92acee4ecff4d82de275f13345d224dcfc45e7e2d51789bfd5ad318e284fe2d438992a99e8539573f15210ec95aa3cee2267f1222767f6687f43cfd5afb)))
(br 166
(k 8 14 0x4696b4b2870f1a6102bf3255e24a0b185a5666204b78bafc2fe4a8bb4c5f8bf568c955bed23271f68790f5a899255210ee3e92a91648fb2d45aafe2ec32aa30e1e25592325552dd5a43c80afc8789169ab62f090b7568ad0b256d557e2c4a908b24eaaad6989b0a5ac536591323ea562dcd34d9c4549a643e42ad5a85bafd2b0b74ed16ad64c74a8848ab4408ad48a034b5f85fa9727296a1a071f101a5cad9214e5a9532b257438785aaa44ed272e317489178093b90ab5a6ff)
(br 85
(k 7 10 0x77255094745f8c7569038490334e4e142a92562691113a59139680e3118ead46f69a6c8590b3eea61552196ea910e4db1e6626cfb8183fd1c28672b0cd4b711e4892b1189b344a8911529b3f94e3b8a11114da457ec3)
(k 8 15 0x10f10f61bec7f8651dd86c91fe4d8cd3fcfb34d8e43c43d4efb11d444ca4754ec961aa4195f6699920c948c4c649a6ff21ecdb084594ec91ff0f95936b1032ac4a9186a1878a111648986a96481c522a9285a6b710e84869c852d7f92966986142b729ca610f1d14e8b90e4cbfc54942c30a11067154916cd9e85bb34ff958669869924c7fa9cee11e47501279013fd2c475fed34dad422d2266888b340c2808e2ff538715b8a71fd0f4b5a8ff10681a1d9227717117a1bfc45dfe2a626b787849a44872168bb35f624c4a53b45d22b726da6ad226939362dc4c9431742d9a285860c79dab4a126c5096e85b345396a4cb0cfe26c91142c310b50b352abf))))
(br 54
(br 159
(br 85
(k 8 15 0x404c94251d20632626475a6772b45b94e1bc88a3c21ca723e2614e8706364a3e4f6132864c76564e50309343c9d5a4753b44d0349d7e91069cbd1e5690322292a2ed33b88d11742d3b41a457eb912a53858c74a8c4458e23613282549993c0c4a93247527133b91d958899dc8710f270df0b2dc12c714c9fd5a2451708348c2d7ecd0871fcca1fcee2548d106915fb0c19a6f999214c56a2fc6f6192b40499cb498b4e5e264b12e4858931526fafcdc538a937b4c9887f23c6f69897cc43f8deb113301a5ad63a2068995d999bcc319a1fcca14b38c750127875404ad69ad42799a48a9e229b)
(k 8 15 0x20666a3c16e0bf3b21cfe3fc87b36c2654ac4c8c934d0e7749ac424a8b9869141917276b73fc4c9f62d4fb668ff9598d1e3fc5ab341927f32890a62c93bb0d26a905ac4dfe498c96188990e498990cd97a45866504996f2748b4c34d0e126ff87ad44265e44d098b89398dfe244956189330ceec9b08499a72f18a489925abfe56a724e20d5223b0b25644e3aff9b8ff20d2b125988499dd6288c744ec89bfd0e49c06960b12e4b543cec10f1d4056aff69a6c29c9b3790329cfb3250e43cc913b45d0645b4d6e3fc0cacd3f87f43bec334ea4c89943ad44752743b24d349ab44c8b19d8205729b29d8617226d62631d56e24cad048ae5865aa6c5a87f56a661629c58a562ebf))
(k 8 13 0x9326d2d14453936136b1438a92b56ed30a2968ad0a296a6cfe244959232d5787787aac578af43d5621eaf959368d08b95861a6443d1aab24cee22c548ff3fa4d5a20252e3a404a5c74ff5f2bcab83bd1d01a5bfd36b51565496e53a1e07754a722b477a5a9dfe0ee9122d5ec91364991a23499132930b946aacee2dc5a8fa26d722dd5a4cbfc4696e64c5d162167fcb430a34c94aafc548a929df6256b1698952442a488a465aaf43d561629525a91162ff5f83ee167fae51afd0af469a62dca92bd925a8934bd5624cc92bc49ad4499a6ab3b8994b455b4c4766e4bc49bfe963fda6b54d83fd2a990af245174aaad7e8f))
(k 8 15 0x234c94ec4c8bf468b5256a1abcbf6498c95a26324d32fe76286bf31bfc648537d89dcf4405399da6da6871725a84695d3fc3c1fe76d3569213253b3fd7e930cd5a9361f48d264a15fb0c2352611aff1861d48d265fe8b8912269985cb57e29c96ac5f6136b922e49ab496ac5a613243c5c234991a68718e8689bfcc312ba39137fa5e935a84255a1f56a9314e8d14642d5e49d6a9914e5895e91649dc0de46c3cfb2fc5890ed38b86f3ec4c89151936bf16256b4e1614f0f089ab4a146afc5683ea8ca158b4dfe45c1f542d35bb1c186831be1651d6a1bc4c96a458631331353bfc9d9fe468ad508a6bfd6a930a79eb0e1e0e26f42c1de169310f53b0df61727fa342b4b597a4c0d2835692f95adda612d57d6f171164c96a50d4eff0832266f8babc4990629e7a57c29e7efb3bb0d92a9))))))
(br 128
(br 99
(k 8 12 0xa54c55f17262274a1294ad9a98aff0853353a0e642a2d4a45cff50adc3355a52bec244af3f62e036c4d329b7fafc8e84089937a9c424f6ad8b883c748b8839f63a9d11748ab56e28447d174487b22e894eadc4488b1b5324d51f52cf6ad7fb4c26e3a66827a7469a44999886693657a745063a99135988d38ba3a913d8ad16e16f1d508fd7d9a687088b4c9fcd626206899fcb78ea442863a4c6229b448fd3140d6b73153a26e3a59113629b4474ca4c51f448fd2273d50cd4334733166689c3c21d8a9abed4aab)
(br 129
(br 139
(k 8 12 0x8f234b719a4391a11e8730e6a0b68f047a250f350cf9e8a59aa343351d3289d21d12b7a0ad49ea9a44c50b0e6a2742849d61cd43353a8d08f4e942b7a0afc4d45bc745b97ec3448ad2dc5598a5bc243cb0d2e07762a5d4ac91391132951640cf51a30d8a2b456a44cf11ea50a54b89767b0e6a4fca5156bf16a2d5022acda1b54a8f0919a94a4d4da2e4a540a5e4efb02fcfd6e172895f821e7f1d1564d55b090408da879fae52ed3)
(k 8 14 0xcd324d32fc2d64e92d7c3ed0e5fb0c9f849e4b3f36aac50cc392a4ecf20e3f91f4b87f25ebe25ca56495f5344dc1c10275aaa5d7e18c44a3e870aaa5ca147d0ec9282274a1319413269abf13a5092ed310e4e92e21d4a26ca125d7e274a169844a1c839129d25d92554d30fa2cad44bb25175f5b94d135478a52c98b3f09b528d3a688f1c44495a668875c9fc9b23e47b4e7e6d5587f2dc4b91e294c39a96eb524e30e6a5bafd9f1d11f2e4da2aca52e49ac24b499e2de0ec314acd08188a4a2963a23aa530c0ee35d3d86cf9ad2d6a0daad2ac45adc1b55a558204fa56a5d6f09156a523a528892dc1dd8aa5a689d28490a3a9783b0d923349aa9436ab43f91ab924a6694a534daab14a24b4d4bb0c4458684b3df72f))
(br 139
(br 64
(k 8 14 0x14344c21caf2868f2dc9c4ea34294978e89fa5c4b96cfa27f2725d3a16c8925d9ab70b629c294b68f19eaf15e2250e2bd3b353193527f1d27e4b99f3d3885285b3ecf51b4b24e2e44eb351a17239a844ba756e2d467a84478cd5093b270afa68c34ea3696bf0539f4bf13ab717e89b0d123f47eabc7e96f09099abd1f7eb0d2ec90b7314fd9d83f67b5b1fb09998cd12e1cd9e33c975c93d1214d52f4d5289ea9aaf66cec1c4635796f0927a9abfe862bca7142629fa9715e50b3c928a1cee7aa7a95870f22624e7d26a49e7aa53356a3357e1faa51fa9728d722fc7ea9ca5046cd54a4d49ac7dfa970fd4bb3d86fb17e3fd6e53843922a72fc1f53a0a68750adcb99f8b714d7e86f9fae52ed3)
(k 8 15 0x214973345c92e66a341f4cd44adc9f94a6791a33c8711331a94c39ad2c3d8c6678b528586186a17e8cf53428587354691307b50bf4508c34ea344eade82bf18a29cda2dd1218b6f529092942358a3eabc7eb0d2e15f330b78495e7fd0c15a6f2dce75318c9fa631314a17f334bb0ebe186891869711d6291318cc39aa9696c9212988c614ab79d8399721425695d469cd5f310979e8ada694d33e6a2dd721134d484a699f3552cec529929a94d5bc242dc98d767a1a66affa187b29a9ac24a6abaadcee664f433e873526b31071235324e935529a42dd129ecbd870f0c59d8469bc7ea94875c8fd50d9a17e8d27e52cd626fb1fe10e5bc4cff2e67e1353250ea70de2b4f6bf15a2153ab798856c2437ae52ed3))
(k 6 12 0x99b0c4eadccf29a2859e89bfc6196e979fe46d13046ab4b7398ad499872f27623626ffafb24838c2399074b9137fb4c2b54d2125c95a9333e86618c344c5353d9db4dff0f))))
(br 126
(br 99
(k 8 11 0x7da947daa4830fb3d8ab448fb22e55c3d4a83a548b917899fe524439562dcbf2ae93138e9130ff3192644d570f5288eadd0b83a847fa2e0b7a0a84ab1a61134155855a168bce542a58990b8388f8ab87a95f6c50a92bc7fa9d1a216255feb15f8a70fab70592828e9f56ea516e859fe42cff21d2ab16989303ac4e82b707521e82ff42d42224474508a1529130f9da9c26b2b4a90f44c2556087d1c418e7532fc8988aac529133a8ab87c2df731)
(br 139
(k 8 14 0xff4744493354b247f98614a7fa55a625c7f89761aa5934b05ca5e569e8ff424b9b08849ff2b4a8ff475532d27224462d05562e49cb15a631592087328819e92b3914a5c8a748952a0aac3ba3a2e453b1672d311d508914aafc2728b2a58ac99f8b9254bf67c4c0f644d56954888103da457e2a59e956199219a226ab4aa4443d02222a3a5ca515255b3c67a0d0f4ab0cc99e853c4c53854c4453a052ec3053e1f2d88837c4d4f49c4392f1f9ca958a222a489787cb4438cfa494f4595287ca45591228c8f5281234f37a22950dea917d53571a7ac2814b94908b2565b6d1569167ce572fb)
(k 8 15 0x84aac1d5292ae6634cbf84c2c2774152857d061e141989d54d5fbfc10f9fc45567f84ee630f2842767f1619da5e1f3f61843d4230d57310c355b3c988c32165c986b750862c74478316831d43cdf330fe3bb0d5615653b15933f89850adc25d8a5253150b0c30cb9879922e6672904c52ec3968c3315930b8382e42be831d50adc0df31968c564a1f0b13b53a82878c564bfc2631d42e66ab958c9098a9e935c838ae4508e33161c3c62972488c32c2b996848ae6521870f1ec226aa9198c2c4c54a66841cc5861224f63ec36289686daaa4447eaa655cc444c54a6689da4425e630f33c43d2ea161cd5f6a9)))
(br 132
(br 99
(k 8 13 0x3ec559a72b41c20d3a2aa87d7487a744d9a63fd0b39cb52a1267fafcaab4c8596f0f3e92b0899aa165bc3d9b3111d5f8b16983eb4e5e095a4cfad30c6af1624887b4a912bf858b1274a522426a88a254ad35b87b29448a6c52b4c4889d88a2557250a55b9f6698256a539cb481a745291144c7556c526240d123154a23e44662733365a1cc7b22c45adc5ba0c47d3139a26ab878ff26aab1563dc2d7e18a4c66aab089b34879cd5651c2df6264a50f64c5569b29a1463d916a5ae984308aacee3e7d9254d52d445121f64ae8a96d849491f9d9575516e2455725528b783848aac8b911559332d989cc2d2aaa456e23ea555c0da6ad)
(br 129
(k 8 11 0x9aaac2ae56b12aa33e562d45596e40afcd30b75f9a7078eae47d8ab2dd928eb141f69a2acbf4e82fd6e5599f1116a698812457f0baa825da65f89d67c2c5a9a72f958cf26b111022ad2233c5cb0c48ade96bf1565b85c9b65ed38ec94449114b8c55292108b2966d9291341eab115a8ff33c4495567aac15755488aa9a52e45add7e132bf22e3da5c57d2f47d2eab13523f4d4894347d2e41d1345adda62434d10e9544c5356f076484aca429a6d3f90f2f1259ab3df6ad)
(k 8 11 0x4944b6564b54d87a3ab91a62de1e64b1498a0e16ebf3247fa5e9d932d33987fb4c8394ab73092f20e95add2ead16e69869cc4c5098add7e0df3169ab42958a98b26271721612d8faac9d9fe1ec9785afc859fed3568971ecc34ed1329a4bc2e1e34cc544d0721731648d30976984bcb58ac91315f9a615b3129593138b8d320ebf26a69aac2b5a61a662c95572f19229464a5da69a927262d315e52b165b1714a26b555f8972fcad69866a9455a5e1e648b929466afc52abc9796c2c5fbfe5695)))
(br 99
(k 8 14 0xc518a56b4d1f062ab51d2670f55897ab5a72521e9e8ab4489143d8a1570f1bd5afb23a66855a244cd176991f55556ad1173790e0de890dea555b162618b172ac56a1c4f49dcb58a0f643ced5aa512d4f55acd7d89695aab25a56b4c21da6294369529155c4c15a612a5a60da6109144aa5571d1563ee8e8787d9ec89aad5acd92cfc5b91a1134115a8d45c2366639a9c96a1615a4a9130f27f2d99c946295a21695314ad368a91d4ad28296a45131355855a24951258591346ab57e09d234ab5289298c92945172ad52891562ad52c503fced4e2dcab9987b07344aae4a44ca58bab5a6152225569110ead11a2ad12116518e68d14645b4d5aa50548bf85aad2a21c4b616ab56b35f73113b2fcd34988eb4cfb85845cec14bafa45332268b56b4d6f07)
(br 129
(k 8 12 0x5ad54b94f464b15771335698a3166a9e9553163b3f11d2b56a2e4952b57ecf07d4757224e9796ab733eaa2b444d1daf98667afc25e7d5bb4e7a62c1c6799a156c36282ca1cc32ac56b3d722ac56b3ccd0c548b0e7afb1865b8b76984799e951b5561725296a7d1229daa857da6b706d256be978c59faac7db3c858afb4cbf5b81b49589a5f3f5589553c5496f1349d9f55568cf0b33f0894fd5616e7daf93526aa09b4a967ad4558894d59e40afc0da7d15a590ee47aae7e21c43cfc2e50f0797b4e3b25)
(br 139
(k 8 13 0x262bf18a4f572d31a6ad0a352862b0d2e0835293398cf552c9067ae5315f86f2fda64c4b925a54b145ca62bf2625c98ad39c8b505fadc8d2a66262cb44c56e314a52ba9687ba2cc516d356896b149a92b3d0ad51444cb58a31462a54a99ea94a28fa56a7218a36d4d5f4a92d4f5533164c4c89825d5269cb5722b49fc4c4ed2ec308d2b52f450a92958689cb58a34ca592ec518aa90fa2b4ab2a522324ad5299f130976290f14e52b252a31552c30a956b367a193451935d059568518e666d7d2a8d04babac34a95d568ad66cd45897e2fd7256b4ca7a7a619925c92d4f5121eccf56aa662fb22620d6a44e822dca93165a1bc8f2fccf11e67aa5f6226bf698225869d1a613a66da42896b5da1cc61f25)
(br 144
(k 6 8 0x952b4632764f5873f0a98e854b15922a533568b5254ad67c4c56a1e43c55a76ad9f89543c9697e878b954ab59f2512d569924b430d2b55858c515216e8b5f9a6ad3262707)
(br 159
(k 8 12 0x8f8cd7dab430d8a19ead3162621667ae45c99aad7dcb51d0fb0917db0e5a1231356825cc92ad86c58e8cf10b559a71d1871f21667bed73550c34e90f192952e6ba266d3324b53ed5a10f61a547d96aad669390c34ab2467ab42dc7f9d8c385c1c5597b6199e2250719ead85bee5a324d304f3153644aac56889559871f0b5af9a685c1e3b3126661899aacc38f864d7ccf2beab8991333441883448ab62b0df73d0cf568fba38c3878d38e8b94f434d265b8fb67ab42e56a303555a541558b969c745a9f62e556cdb1887a3ac30b926d5a8eb3e6e3ec6688961a5c2987f22586ab0ab4db4d3b25)
(k 7 9 0x186892b4528c9618c355b1462c4c2244b676c56199afb0932dd5a2c8955286996b3b122ab44c945a95a474b52870f928a5122c37db3c92848a2682113a5ab56a24a26ebaad69861b148994c772b5925749db0c53e16a1c961e192879dc649c443d86892b5f731))))))))))
(br 136
(br 100
(br 134
(br 74
(k 8 14 0x10ea7277170ab25cb31ed0e1ec56a5c1f4913692f3f378ab25c2acda609662ccb52b52e878f8973049dcf43d92e2ad1742d67614789125cc15f8b12d4599625f9f59f131161cc62c0d4e1f4695a8b516aab13139a06a7368a329cbf15a1cd7f3b6090b45c2a676b52068b67bfc858b53ecf63ed26216fb3190b24d32438fb27aa2a6ab5679455742aca93783eaa59f3315a33d52fb3a8c52a42a59e28d8265097898cf5184fdf67f0fe54b3d26ad12651c1e7621ca90f6b51033dab497acc4f552cf45b5c1831941d4e4fcb54388722e43cbc8cc7d2e4c46d25c8cb04b0a32b33f90725d7e2d4a91b4238653facc4a51754a5cbf4583fb0452cf64bd844c4c1978a925cc18fcf41bea6aa84b93caaa5a6f9fa3f070e61fca93d8694bafe76c3)
(br 98
(k 8 11 0x2cc4386f45cb53aa5c5b8f66b83992e7143a2c5398621cee4749730d169d0ff53861a9c31a2eaf3b853cc421d4e579ec899ae2768bab55e61a5d168d1fe12eb52adae12ea728c3d8ca7fad5862269735c3d92e5bb0d1612e4fd16c359a641bcab276fb2631757885a644baadae1ec9fa627f0f69712e3d9313fa641ee7a32a2d86a907da2e61d0c8b5785b90e8b2868b9fe12f67619dd4e2168b98c4be2e3ec98ac333859bc4ec732bc8f999f67b14db391641d3109a41ccb619db0d523ed17099979eca18af54d2f8ba1c1953223b4b53adc52d0e10e65458655bb0d6691)
(br 90
(k 8 13 0xf24688d11a8730cef3113a1fe93a7461a4c8b2a4d23044e93249b3c8b132b3a2881a1d0733c24ed2aea64a98e99425c8d348cf25c8b2ce8a0df532c443bfc9388f2792eaf24e6988b116a98c84b9ecff11ad33b88d25e0ed70f6235fec3989010ee8d09723c8b6b89761aa63a710712dc8d116ff0ee5989745c750e264971fe8d42c4ba2c42d32b357859a648d19e859569710e7fa2daead14d33d2e2c446a9c8f1861fcd393a4c46a5cee1ec9325d660ad3d966d32bf030af30d135ba5d1620ea709ebfcf65999e8b1623ba3c3d99e33dae2767b61a5d527d)
(k 8 12 0x1ec970ff538c125d5e770bf3e8caa90af3b8c12c829d5e619666a0a941ccf7dabc5fa2eff09733c67ac4ee0c6af83867c4cff5f9f4ea22ca930c16e878e8b7489866d11726a55c4c53bfceec123a5555e4ed870702668699abcee1f55245b3cca9d22625b3f535ae7f86b95e3dccc4fcf6fb988ff2771d1828389d95643cfe3aa719e458872bccf8989322daefbaa931166651165513a2ac74678a745cd2296fb10e8ba9e62227338eabc4992e234937d94e4c82aa1c7da669345b5e6a156c125c2bd324b926cf0654c846c4cd38b97c8b8f62744eabd9e266d72bd2e751262bc6b95e750e681a1c993d8439ae579d52e8b04c89943a2cca25c45a1c24e664cb5c3da16af3aace8aad))))
(br 98
(br 129
(k 6 8 0xaba7b0c5396e8d0b739956ad0b7488a75283da9c892027f61a748ca0242cc32dd3a30cb78d898aa5fe113194044baa5571d)
(br 139
(k 7 12 0x11e4e9b457986890af8d91e61a94087a9c4c3eb0d3a9712744cff30d4e1a43bb0d564489128d4a2ac1dd56c34ba543ed5e12f31297092332709ed2ea7134789755acc4c5131539da266f4788f2bd565352d0af23e6223d4b3d7f88b29c55a5c7f9dd86a9)
(k 8 12 0xa54c45791947c2c6b9330ca993ed4aab2363284aa94975589ecec8dd34ab3683f9a4654eb0c23e164743d94e464fe9d618465a67b232a098ca30c63da9c89a32c37f8b506f9993d4c9f6a511e47506d712e3fb0d573f08761889c2cb74785aa1c2552e54b0d5634c7325a80a1c3a9330b0734c927464af92f1348adc7d919132659b84aa1c998db0c12eb54394a25c7f61aae6ab31ae4bc56aad4a224106da6d6185b89d61a2c7f986a9186b39e8a3d153757c4391e44aac8e8ab568c32ad123fc44aae7b3f89845966732a42a556224b32a5873d7d8c32760f21)))
(k 8 13 0x2429709e30d2e95262186711fc84a26d3a588f10b6b986ab4b89894a892b4479575d2628ca553593acc558952b5fe1c5860ee8f5293d1fe8bcc5013eaa411ea940c81a266211f3f0cf2accab31866786f5588b1b4a97fc0e324d4679570308f55a367faa6020e24844786d558cb354488f484fab30651f51b26a2aa8736aae030308f808ab156c327aff388ff23c7fc04faa95a8264cf19ed79a89fbfd6aa90930ca870cacf9b8658d8b555acc80931406362dc3eb3c459555ba1d3a15245c642a56b317f8b710e598db190b39a8db0155c0d5b1d2020454bd155a0cb1909761c044688d2c4e644c69d14ae44d197fab54a1169322e751f680a3a3ee133502c50f172ac7db3d5a116cf30c2c8db178c861d2d2780a95662831d2aa8c8af35e027513a35d5b3518633cff30eea8b8479dc8b9f49e8ab23e6a6580a9552fd)))
(br 103
(br 90
(br 134
(k 8 13 0x23c931868e9af030755c9868e88b6baa49d8871335ca4c599555ccbd5a0714cb0e0202a666933aae42a66e7126e7d8e82a5f69ba643489fa5e7758a541c66a30c38ccd5285881a66758ca5dae4f15a21e16589134ec4c98420e7689a169721658c9d5e49d3524e0b6869a92d4cc05860eaa94d45152e25cea4dc96d15330b2325166a56532c321693a3225c9da2d526912a40c3eaa51eb16b885a4e54cdc4988b30d53198e9943aa3a206fb1a2974750e1c5270e256a645b93326b1338a5d5e46493d551d0fa4b5330161849e5a992543f8e28ca5dae7b08324e76a189d91d2b67f0b26e96d0cc2106b11470b0bf20eee20d8620d63439390b2172d08f22dae8ecdd5215d418832b51d11ed79f883474b111e7593c6606ff)
(br 142
(k 7 11 0x9390b14b5cc66ba90827a24719aacc44871225861c4ad225ae1fead2e642112568fa1af1932cdc2248f89bfc1869722c44d333aa4c9e0ea9da66a5a4c8b34ae67ea920e4d4a99e9351fea9988b91b53514b5caa64a044b0d57351728daa6021febf08f7faa63303)
(br 150
(k 7 11 0x9510b4bae42e52ad7172ad131939135b82968361bee33171594c489a86b9278834043fab6962026b98c1f4b93a9fd172033593acc8095a0ad4eabc87a94b9ae82c52aaf202a530844d03192dd2e42c49ab5010a580d064ed11017f87fc3d015288912e459f501618499662947fa046f61c3c89c04ad5c9012242658658cfc5cc85aea9)
(k 8 12 0x1033528685c845c90b4eb443e97252c0c34517579415c9194d58628717344b39387d2e49a8b9aeacca90a0c9d3ad13ad1c579722ccd18488b254a5acc448fa8ba62a961c3c52836aad863442052e52c0c81966a95cc04175452e52a2335d5989e99495047ccc6d9fae44cec2589f5521947da54859527d12a548b09b52eb981b5c50da2548d74c8575213facc93a5424d72d1172a93482e5a22e5533f45c3f952b30ab5cc0e5e172a934493952b340e16254a91a25995e9d2acf6ad))))
(br 86
(br 134
(k 8 11 0x4dd434cc516672f0fa4cc2c4c66612b31133451a2549f6267b12a2553235c9b928d71629b2e46ba665aab1274aa6a2cc3aa568a50c24c97a292ab93fe2e51449936750ea9768c6413a930ea97266267f8494753ea5c99548990a91fcea588a937ae52abf07f49885953251d52e0713da169743854a4c8183f95275126439a4b127a557225c5492e7b12e4a9a44186f1e4654a93b42c3b9ed2e7522644cd1968952ccf242d3b2174532a655e1dca90e655a54194d28583bc4d033da5c4cd2f3b8484ca6954a4daefb)
(k 8 14 0x1d53521e558a515e5887352cd5f6b325a43e0228b4314ab38c858a54338ae57acdf717145254b12aa177a1a5cb3a28b32c662758c84d545579d4950733aa5c194d2937db441d5339b9335f84253548aad66554a2c66071d098a6da22756640c1634549e86d10af309a2b38c852cb51713a9ba424dc44cfa9d2e67e44e2ea9262a181de5ea59682e67e8bd0e32d123a555721b4a96bc0d2e25c5c9fd1712f3fc0c1ce161625793f51e26653facc579374b8af0694b926d73283dabd3a24d72a97d845d035ca541cd225caa57e42c9b24e89c5c5c94a36893a5e85d552b030fe42c9aadc7f48acd5725))
(br 82
(k 7 12 0x8c83ba4cc34857240449986b90733786f1dd868955aa48c9191199aa445c912a955acc5ca4a80831a2c9718637aae33031412266280889202657d8b940499986ab11d35e6661c6432bee7e40461aac20d161dd87190899ea024649c95291232659fbed662ac24586a091225a655cbec4ee1e28261cd5f7011662ce2617261a5c229622e28b2045928a7fa558683a18b130c48987297dc662efd)
(br 78
(k 8 13 0x1869cbec5f9868c8c32e5f6a9098a55f73517224448906af30cb97d89512b458cc5c5f88343ca2a62aa9d6320975789761c3c618a2a055e5c8278e69558a0c3ea124e55e757db443ecbf9a8af1364caac0e6b1a385cb46aabf1665895e162bf5cbecea0cac318649d624d6732d16226a58cb46561972fb0b16883d96250cead15782bb4358a2c58b45fe0eab15c89aa8b4761c642e64a50c7b17f0b0b93fe868cac5a27d82fa4b0b4ec8c9374fe169d9f6b161d55064942a4ca2768baaafc40d861724197e8b99c663b0d)
(k 8 13 0x972ac34afcb108babc4b5361be32b9558af037d1632b97d854bfc4ce729b162858a9a388baaae57e75050e32c35783f9434cd367d885cc6732d266619f64588b9cc644ed867dd55620c3a3c649290b619f7555ca0c5c85c9624c898aa5872d55825a83838cab1162838389a4caa97db5c558c3106b15c8c31f45f9f63ed5691262aa8c38c9a4618d2b95482c68261cc418657cc552fb9a8bf172fb0af2a5864e4831f69143d621f6b1162b35cc662e2c458afc3e8d22acbf589d42aab9619191f75558a0c558a97db5e1a037abdf61fe89ac57e751725788b5888babdf6830b16195e2c4c35cc3da2fd)))))
(br 97
(br 90
(br 107
(k 8 13 0x11d628c55ca5c41c979e92705d5c8811a556979289796a544c91942d56254999387115642d732107155903354bacc102b9a09fe2e4ab4dcff156112a5235721328b44dff2d077558219748b255732526e559727fc767e0ca44a9420c8d225567fcc4464e22ad131d9aaa4494439be9e12ec524a62a326524a8e90eb99f9194ddff0315225c3ea6c4fc3bcbdf69527e9793f7da649e102a320e60a6c544fa2ac99ca49fced02970d29509710643cfdf69ba64ca0e24b9173b464254990fe979fa5efb3d8a90c14dc2c9bc0dff0d)
(br 128
(k 7 9 0xa5132ff14a98aac2653a12f1f43d56b31662fd0220455d2e7a24e6d2a43349d52a064a2b6409669d9ac5c45c3ee6a872627fa78cd2631d103250ab989f735979172657f0322ead8f65982bd66608ff98d2c3b9662872faca62fb4c83e8af3b9365f9eca5bfd1b0d)
(br 135
(k 7 12 0x5f93c94a763ed1f55a5c4ba2c8388924a1ad633fe3262d343fcab38cc66a13265066c951932ca44491f19afb3152eab04f2328b96a4a2633b12eab8eae4a198aff9faa42052a5753a558cd5786920434ae49ba64ab12a388fa42d194d4cb294bacc628979e9359892d2861735d99cc4ff8c8acd0e4b17)
(k 8 11 0x4b49a9524d4fefb18a7da6a19b355994f2bcbf3fe2f190fb5486d33457ace6a1532d21741908af2fe2f250b33043e92a32ca55e1ec6518d7e266a5a327d9ec938cd8c9459a9967e1b5ff0d20e12f0b9291618a812e4ab1025c9573f14a98cd55210f3f47c1b4d252cd566184a91074093c10e973499454e3e2a71f2bca6afe4e47c5492abf9d9ec3dbfe1b550c54b88fa0f3d173251567fa161c66b3113f55c65522ac85c1d1f032a266b250872ad03195989fc94448fb311725597f551fe5fc66062e441cb313f4ca5cca305ff3727e7f8995fd2c388634087146c661b1d))))
(br 98
(br 85
(k 8 12 0x2bca0b5c4bc3c6bcb425d1f0fb52abe722bc53d19a6a5e022bc53d029787c5c469194e92a27457a34da2544663e1af5b9791919c8cb5e7e814bc344e91a13a818e89714d408da7f80c0c4d89d26c41abcf626c33a0c9aa7e77119195064aabd4a1034fd3a4fe1e5d1414b53545d4aaf0ff3bb5d120ee3891232844d0519294b31d14a4c9030111225a90a1b2f3b8779fb5c908194ce811fe7e8bc3d2ea913a4390126481066d8d030f4b88121e8923a80a1e26b0f404d24f48913f92a1f1940a74feb3)
(br 125
(k 8 14 0xaf12f0f0b92952ed715e4b82c2a297d0f52a5c4892ea70fd4b939334a2a5d4aaf40c5c20f2f11920e8cce5226bcfd4e0814ba455f0d12f5289551846517489af3f0a525c46c1d232f53c0c12307539175784fd2244cecde2950647c2e94b5325a4e9354952d4088186cfc1069d5295b1225851941cfd031725a1966e20d014e848cbc48cfe1a994baa48783365e579dc7f14b9c839cd6a266a1d221fc4395352e2eaf4189f9010a691439394050f8ba0448a0287a652eb3)
(k 8 13 0x40a645c93b408d74caa4439322ce03351078e9af210af4bc206726bcfe764bc489af3f4cc342733f86832c34b929e6789c5c9ba1a4189d3353f23e2e49d9facc4893a54c341724eaa503434a2970f64fd2e2754f14e5bbfe068da680cefd175029aa5c4e95e1ed1a244814bc350e122a72bc23e57a4447dfb0140a5c2e4fd12e9da7a3e7f87e94a813fc295029d57a0e2f190812652e264d71024c89da05729ba5d52204464c61b5aea5264294819d8654ca5c4893a4b89d31932b39a8a52164cacc4b53285a769720e8d90857a2c528ff57a0c466c208352903615ca5e2f0f)))
(br 102
(k 8 13 0x40503097489630d08358b44163193453a0fefb11d58e7e45e3f1948acc4587b25d52598bf4b448c661a0f62aa0c29d3a236622752e59c3da3350fb48840accab434408bf8189b2fe1a9d21a55aa60240d3f1522a5f65fd1c2a5f70115250e2f0f3e8b321a27566b105ba5e1a45d0d59a444b8bf3ee7e4650f9490f8b89712eb355aa4ca13b192fc4ec042c4814e90b50c3d0fe834cc3da32520616e9120d6616325d07292ad0345d5229c558af7d9dc7dc0e0220d01101468af286ff41c6480906fb097408a74686906596dc51941c3da2a52622ac599a6322648186899205a24648c9f73f2325f9f6d11570d2ce8e25d4120efb086aa52e21c9759c6483afc4352e59a045584fe6e1951955aa52ea54892546446cc431a5255acc3f92e1fd673f0bf98a4a3fe331712e41d5e4fd435389752b461e95)
(br 82
(k 7 10 0x13f54ae41ff3f15e4c5ae89549662cc35e7ea95cc3c41a9a598973fe071920229e6f3fe322456635cb3207011212635357a241dd2eb954aac9e855996023fcab4c47dae45b8b1995af199f88cc3c9f95efb2ad663ec57c3c195f687ae447ca2a729dabdf62773d53e1f0113a28b3349d0220ca923e7da0487accca23e9723e7fa0d7220c949ff0f4ac662efd)
(br 126
(k 8 12 0x2e4194fb60c34276b92ae7e4066aa90aa25cc132b443061a688b31f68caa459aab0d08fa1d3b5151ad132832becbf0bf45865549670121a8097e40421e7e57a0df611b3187b466a9d23247c59c65561ed7e22f5122e25c871bcda57cedf655425d7f0d0b92a52e2bd8253d1f59a2f1913a369664b82eaccfe2cd1f42c869a33b45d5efb4184ecbab914154aac54bedae18d292ac949fe5c89755aa42a42349b2fd52630d726cbf54aae63350c6d10af25e9e8cc5e1e95)
(k 8 14 0xfb2ac4ec995fc1cc10554f44fd0646b45f625c2aa0e3225d7f352025588315e54c1df609740d548392f2d202aa9457f2512f8090725c59916838c8a92cd5625c874bc4ee7e7f166af7d88eaa4d128a11a34ceeab075f9948c897a5c7f09daa60e6f102438c13792eaf7d896a1c17552972bd561a47b03dd5677075f84bcb457a0efb15257945162599528bc7c60abcffa889745c64859559d8a93d8a94bafd0626c2a67e2e52f2d0c1328ee2c4278dea983bedae95))))))
(br 91
(br 90
(br 104
(k 7 11 0x3aa1e6d0aead15e515191a641ccb55528af2961e10ea58095b2d0ca3e91e194196328f4191b126ff56823d1b450a2aa6814b89ea054b410a5408a547cb60226c970839fa2e294c68f87b345793f7f8af0f6cd19a25cca2bc25e71a5b34f675a389b334668ea46a5e0224c9b038b34f69703ba58ff1fca593d2614b66a26654b9a425d3617c2fb4d4b7fa355b0d)
(k 8 13 0x1434ee4a2b6269724a8095a29447abc56a03134b8ad14a38c059a0af62c650f14a226972959b0140c5c4663a2027d2bcf62be0e2650766841abc80a96cd23a80c4d2e1f4ad23b071264d88f50d535787b0fb531331d1a6269707b3a8718e87b8089f897899c49956b35170d2323358a26e1a19b1914b251ff0d419251370d12e38912bf27a988819294d1364bd7e1a7d8e89b13a20f531eccb130caff21a27f13475094e8cd27f1307b34ca79fa5f3155850cd3190a5a6cd24bd1d4cc35fe6d5691d43431a6c2966a86c4c2263a3e847c754a66a06030320211b0d5688f46d0d8e856cc424d5b0d11d98a7a808ad869f5fe4742436192a7a7d106878ab9293d23d1b3fcab8ea243291db1c054a11787c944788b23ce3190e210383a32718ec344953d40ec641c971d4e30107144e1a434ff458869d5264cab59aa9))
(br 98
(k 8 13 0x1132271713244e2e19a5cccc56c4d170d12541e9a44d0b54d0e8b885d142b62753434ea4fc8f10ba2aa7134cacc2253640c2b50e334a2c72cc0db4357c5d2247d3f40c3fd2245c5d4a1d5351225c8eb531030d0ea92c0c2066d528af2a7130451bea6b940c5d2e29c99a2d0309aa1e8213552a7e8799b1c5794a4c527998c722e2644ca52e4cd3fe071746c64a1a76172af4ec9d9fe818b89b334909cc1a52226d1a26c9944a0d8e122a512242ce699334669729759c3c8c89399a4051957ccc4bc4e2e0db2545c27e814ea9e0627498a349929e54d338f9634cd039283fe973f89a24233334686f409320ea2c859569cd12a56388908166a7421d8e1cc894ea942430f39a6566ab)
(br 82
(br 105
(k 7 10 0x25255acc3db4487a3e97947898b14be768b11217c9da24f644d3b45b1c9e9251033d10e54d17075c87d1035c9fe8b2cc1cd22468a9abf1f45b1d5a11653d4c479ff0329a5590ec708b5c88f55aa6331d1175c8c7448b311a45b1d5a2b44f4ad9facc2768b56b1e2615345b1c89c5e32fd)
(k 8 13 0xad04c6a71356c5c54e025caa42059ad10c72a63a1531d9e9722071d92847c0c7e99ac71029a9fa9eacc8184d184659eaa6022e4ad49415b3f4bd6619b3363c065aab286116894842e4ff41cfd52335258b9014942ae620c2668e6ab8fccc80a4b43638830e6469434fd06cd688a93347e99a7920258c8e92185d3e4aab59c3c33516495332268b9f8cd07e99b4fa9a0c3350e2a51e4742cb3466cd54eab598cd0a9c4d1657ccd99a341ac43912b38e899a275d928a7a24deab6382cc9d2e4274b2ab9f89fd4c48952ab47855a9dff1d106558de7f8a91530147b360618f432cc409669388f2ce26fd02cea745494b2091369528f21eb332843b1c8b2cd5acd8b8a1a5c9491e1a48fa981668b0143d1a23657206a99cca29948da064b6a68f103479454d686ff41b35a319))
(br 102
(k 8 12 0x12ea931cb356cb4969a30721e31cb396c048e88b45c2ae26a3cce5b0d0815984895a7515b17869a24050d31c868eab35590120483c0c4c89740c344cb457e5745689d2b52f170a993a973ac3483b1c8b9622b49121a8b08a55c5ceab31621261ed534bab4ea26c9746b4633451664c57e8f89b0754bab44e88b56afe1a0ea2827554afd0f6889727425cd2ad1a28d056c5d522b5661fe4e91e7109e7f8f6ad4581cc8b2cd064baa44190d54d2ead689d6333522e2b465869a2345331a33b808a911e19566b116668a2e978c85ca3232aa432a04474cab3558814343e95a4fccaa934440a6681c04549031d5f8b1cfd170814b91e4cb441b4479ee6629a7ba1b1c63a2e21665949632174f55ace1f25)
(br 86
(br 146
(k 7 10 0x1528ba1a7507559aac2e5522e5a26393f50e062ad1d117329569159c642bc8bae5521364bae5a20753d957331323dd0d8e2ac39c25670f1138683dac4e65c89108b3aae552bf11740d3a25e1a1a2599ccab31e120ab36c0c55acca90f64cb1c166792c64e8ec35222a4d1126b10d1499d572d3)
(k 8 12 0x98a3303262c72cc4fd52639a259bf47f9332631704bd0d4798b463245c9fa2733969130d122e7eff69c345988ed748ea1a9741d1640ca941d4e435a244c5cc3481869c36771d15263d3c63a07091fe699fad13ad544b8d3466062ab139091934c5f87f9d5a67b024d538ca1cea978691910d48932d36389925c45a2f1913248a12d3599132644342be1a973ac6425cd23fd1a25cea25dfad368d1443c459a2d38f84c552bf18e68966d3899192068b1314caa498b1c4cace3a12e910af9893f29e3a10717345ff1912245afc45893235a227e2ce2693ccc469631748b4e1b35))
(k 8 11 0x2649b29cb308994c9b196022bd0726cea971fe4752e2447f9d62e08d32a451d53c643e854d3b45a4432aa654e071d838aa9d44ed169b2e52ebf2265ca668b91726b3324b55489531ec45a36022269d9d45f87d32a333308d48a9c4ec439235f32c963ad30b9868b963889cfc266bf869d498a1a80cd55244c3acc44650f7faa42173f32ae5a20fa5caa4c70758c88180c5c8985fc4ca72271780cd42fd1934e2e202972fcd30eb1999c353afd))))))
(br 88
(br 127
(k 8 12 0x69ab4d11a6528c7aa8a55c9a3130859a6ad16b032a63a1352955a4ab1c5f88769b45fb311ae8b852b1c4596a21d4b038e854cc14fd2a15a8752b1c4a9532aa47cfcead10ea50cc14a90f20cd352c5dfa2d53522cc72a44191ed10c714ed79a9b44798e24c8f5495a20c46d15a2a566c644899a474ab1a2838c9132aa832331d35d6a1a29d09b689d48e9aeb56991722e83066c4c8cc0d4e8baac328d13ab4c4652d55506104439c449c663a26c89aadaeb5368689ae8d1178cab45f9134662e13a56a0cbf689d49697e22e32950ab3681ee96d13a93f52e3a0ab9f9b489a06956bad66222ead069c5d5a650915557e950a334d036bad5830d)
(br 134
(k 8 12 0x48a347d97e35da6ad0b37db343ed228e8d13ec2658e59d146b9a259d555a166ab669941bc59aac2a4f6bf10ed3998cd2aabf13ad3688af4c4989671335c57966cd7d9d46997e20e750ab2fceb479682fe4e911ed1d2bcca1846f4bc3795d3fbec2ad2249b4c63afd5a0b3968cafb66c943a9191af2d1522be5a99495564cc2a536555227b3057e41c36ae49c95f310b3aac4c3d9821fcaf83b5df69510757907304578af6684d9fc8f2fc3babcea7ba38126d3838938ccfc3e9367f23caf0f632afe3a2324d9ec47936c126612a8357c1daeb5)
(k 8 12 0xa9276aa8a54c61ed11a65598e295724d4a52d66231cb30c737a94b58cc745052a5c95a5f8b36982ac3ab1cee5fa54b910e0e6952948763ab5f634c568871ed2a3abeda2fd07dacc4c556c7569724d45a8de2d5570307119526559357db1c7dace3221c1067b0871cd07312ce322bcc77dcd487ad5a2cd0558cd87ab56606baad66ad908ae89126487132489312cd2aab39ab47d956cd6389893193a7443d4a8f09b2ce1ecd0b3879a6ad68856aacb534ca797f1d1a626e8f5ab5e0725)))
(br 82
(k 8 13 0x85b1d1746a4c315528b9a28308bd0e6a66c0428d8e58e3e4d4c745e0218a90a7e4caa419b3f8e90b4c9312250129690a7ec5a0b1c468c5a0c5e26474c581aac8ba0635d520fb031ae3eaa662152d713154a071d5c88ea5aa98091f23da2b51522e4c522e26d3257d4b54d1d45ab58e2248eae4c505cc755213d9fc76068f17226d8a2648ea2d5ac7898061aea2d5a62b1c4757207d9ed058aa91318ec0dae68b4c628c59f91d4d4af4591d11d32913350ca448ab9fb5d6a3f4a9b1462b34254aeae4ad469a68b06298462b351a29e5051d11acd9fc4d56a763855cf435d6a2d49faad4e10eb910ead45c742b455b154e35d6acd81823cad8989c95a87a34d315e83a1bf40b34357891404469654e47881aad2a56b3443cc6819462b5035590669b162e14e43d1eb501a66b43578af47a0da319)
(k 8 13 0x89b1462c5c264951d55a2a54b2358ac714e8b83a90146a3b4b5ac341d55a2b4a5c756a2b48d62c0c1330d4e99a103349333518e819d55a46446c4c23e32cd14e8bc352a2b49887547c6454c0454b5c575ae3a8752971314e47c0e3a2b4569375d8594b2069b254b946c356a1031340c81cbc5c99a8496b0b21645da64c6262b6066924e2e69681881c653d66a358b3f2028c8b58682658ead08726e1ab50a58d740ad61a23498a658e23c9b54b15a6056ad6970d45c29666ad61a13ccd4a8c554cfe2631423d9a13fa7cd53162c6415acd10e755ac36067b0ea465351d58e15ac723f177e8a935c28d136b93181c756a26a9f91d5aaa48ca3e89b1c89c5c8cc0d8a892321d58e2b56a03acc55ac77e844d3b399170ad89cd696c71198ec0d8a13253a74489266991a44d0353ab48b932c50ee8087756ad61ac1)))))))
(br 127
(br 134
(br 103
(br 90
(k 8 12 0xb74d46892942a344dd46a91469d82a632a39bc2c4c454c667f0310361889c3cc34c91340d5310f4c90242a06c39a8a949c8192b9f8a320e77292562a62681cd5622a654d4727146a911949e8e4a67f0364d849883451aad0d24096215ad146a0e5210f54b0e6a15e63206832068b26e49d0341a8d9343242a988558c348831b51a2a63a932a290a322a63aa30a98ca6f5395894cdd1915293b2461c3e8612ba8cdcae8a354c661649c156ad93a56c905f35c689a51a4088722c5197d924c4d13ac66074d)
(k 8 14 0x87ac49488ca1eb16191943cc98b887aa5a28d020e6e4ed1387a165243c548eeab10a2664260afc8ba12a18e90350c4c61e2665a344a19c632465fa4b51d9c9d4689161dc8b3466e30c7320c8b87a1562287192870f0bf4096287a5681c244d8b14191340d564e542116b1085136499d672a15fb0c107398c8b130caf8787510645b0c4e562735fb466a45c8bac481c25929d26a4c88d11a4e8e6934241fcea9aa64ee1cca324c995488324c2869b58839cd51b191362768344e522bc468b1236869b9ac3da2ad15e4650f182734682fe72a130428caf509038ca05862328792d43d1b1721e50887b5c8346b0e5225694a6abf2842866b2d08d30e5230e6b0f4c8bf17e9693587a648987387a33170d79688b20d7e4e4838c93f07398a6b4387b0d6228681ac45597e54a642a4d2204ad2acc1286b139c5d9295))
(br 96
(k 8 13 0x43c9a909aaab4c50eeb5038c2489a068ca9d3a2331d45d8a15e7121eb921f3525624e331d5aa04b9935899a61722bce2810d3a5935819dd6a8d0ca5a90f62a640fe9d558a32acaf4683fc3d1d35d6ac30bf0775590f091224391b1756861d9461a13352328ba522448710e46c5c34cab4890f099aab4ca156770ab3b8a763ab50a1870f039c5e324a4994d91746afc5567643a2ed34a8a5cd4619a69ac3c2069b4a869d2cee52d039ab5c40898c4d034bcef1d5aac41f53a1569d234ee10e51529094d0e13653ba7461a34ca21c11e711f656328519a68f8ca04474a5d353a49cd3479274c8a5abd1a775a81cd6234d6a8f08d8b9321ccde1fc6f61a8c4394b43d864acc64dc21ce6618c74b07b31afe4e21c8b8c6c3286509cc94a9b038ca9d2ac9)
(br 61
(br 166
(k 8 12 0xad1162b4c553841ab5a28d43c2868b56afc408818e87108346b4441a1e81a192b474289a2ad81ad42d5194e8809a2750b5549a28d56b4c6290f4ca1219ca95a9091024ad1d988a98cad60642412a6956871205aeb569aac29caf1a24aaa51a2bc8ca361e5597e20c40afc2557e8cc3c26daf035ab0c4e8a19a68b5689d212ad3a861aa461aac50d0338902a74a81cea6a191981a9c8c89fc660615319a5b0d8a54cc312a54d0c47b4c4cc0c12a3db087125632812a6619a649d2f4ad1981c842a68646477618559c4a969828cad1981cc56ac9)
(br 152
(k 8 12 0xbf21eb518a509531a56b1d0a95a828c3da210a54d0e2e8e8b5346528d14b5a88d15b1d466062d49d8ad5aa35a6ab13a5aa3a117a1c3d1d2872946b0c11b43878af35c6bd84879ae9b089b5e96775a9435f83984e90a5a9de971340d56991861363b9a30f15340da3194e881b1cd122d5a15a68b4c5688d688ef0f0c714e7722d5a4a4819a68768c650a226a1cb42368615239aca8d89c3c2b62ed308f9a8a1c5cc394c652a50d031aed32324ad0fa183ac0d0f1a719979c48c97e43da2850d74d8a1d2e565f94387a6481875a592d0eb4b9582166b13276d38787713669a55af615aac442484ab4ea1570928681a9c81b0d2a2acad087b0a2652e862ae06a72c2c311d1d5529962847aa44a88f549c438d844a8a1cf457cace214417c9e439c4ee9922612aab698ab81ab56ac9)
(k 8 12 0x10f34cb516a4062e20da28d20669ca450a1e5a9172b48c95ab569c7447552418a711aa9879294750f23a2661ea75088ba051d4a4879ae995ab0c619a6819012c317898c334d032072b9491340c2b56ad38eaac4a9135589510330cea40cc342c7481868a0e87358c84ccac9aa327ea0c4ca2f4311ac312a476ba26d8668c4e1e4852d10f848d720c858ccd46ba56a1ca4216331d5a88c95b171293a92942b441f61e0e29b8e83ba6daeb569ac4588ab4c88316f430ad5bc0e12153130b1569294a98b03538a912a5493aa709162adcab619294652124e8ec044a91e30c874cd856ac9)))
(br 54
(br 152
(k 8 12 0x16b4b16a8bc3c8b8591c56aab113a597e0a97ec4e1ec315a5091a22717559861d4899a44994b698712b6260b2568e34b81aaca6b0d6b1d089a06ad11356afca1a2644d870f9a881a26ad22681aac35d363b87f35d2a5fb0d6a990a15689d10e21e8cb45362fd16ad3a89a9a319284fd4292d2870f34c61a2e5694243d1b131fa21ebf4ad428ccd52a344aba86832972b055d862669917a1c3c46b5c93a064650f35e7e58627350d397a271d5aac4849865692f2350b2c489b0c8494340d4e44d87654a897aacad15e54c5c39873a1a2618cab81a9ca6ac23bb0d8a2548f12a4789925469a3c9f4b2a661a8623da727156418d717d1ea911653932558ad438aba6c0d6ac9)
(k 7 12 0x90ad41c56a1a50b4c91a2d49921f515b8b51565ad8443d4ea161cd4618ad558938d354c85015ac744e484ab487956cd214689d6aa106879af215a869c84153214acb6ca2b49c95a751568c94234d5a852a2b58e889c3cb5156a8ac2c32a2b0c5ca1c2453a1250e2f199aac42c53a21d5a28443916ad3a848aac1fd4ec3187211035396161ac52a1570908d31a06a712290b0d8a233614045864e54c856ac9))
(k 8 13 0x81b451b19132469a2bf04d55ad146b4c4c8a6caca94694b34e3ab50a110a3aafd3a628549d44763250e1e853151a09b3b9d4a1a9a8d106388bf35d162274b3ba656ac31a650a324653a157689cd1a1465498668c643453661c3c26d3abf3a8499868ea7442517519263461610620c9356c5e871904ba188b346264988b345870f15a84856d0d3b8b89dc3cad68b4d0a11a8513513695c74e2a9093958af933618992b43e86771265862669b456ab109d28ca93a84692281a9c4c94e50c8361aa58a28c50d0346a9c11b1981a2c2c51a30d1647aa56ac9)))))
(br 126
(br 104
(k 7 12 0x67c3cd32264fe324ad0f988a6cad0b45d1313189c3c28626d39a80a7afcc4c19ac3c10b5f98c658616e5fcd454c659e8d0a0c3e568c8879a73b21c8592b8ca261ed1330e1eac9d41d57e44da62548d0734690a512267587cd662262bf15523cea0cebf43c834ac659eb1)
(br 99
(k 8 13 0x8e8a1316831323b19232699ec8ba121af131ae62cae821095054262cac1aea131683138ea243145698aa78e91346cc41d48d5692b62b046991d506262828d3163211a89cfd4234c751168d98adc4753550542608d38f895306321427508ca8eba54941156a736a143a8469ccda56cd434d0f9a92b43d13a0a5662b10ad28298d2c399162bc8b29cb7398991f14e35c19d2b3126219c6f95b168313558506629326a8e8b1476620a5b5d573d15d9d95731a0c4e1e43d1d2829aa3a1af4198c4c2728b2c729569ae4c63b1f6994344c15d55a9c439574189cfc8e9ae4742c4a143ab4d745a135311a144d7314de15a4aa346f286520c5284e649a9ca0c25572b021c8150c4e3a8787328c2c516d356849a34ab0ab39926a195c5e32a5)
(br 139
(k 8 12 0x12d1825298ac9056a956ed31492de3a5885b528b133ca50c1295424758b41558588ad9aa3acf5f84e542b72c49ca3a4e56ea56986099f45056dc4a99ea94c564c4c33d1a64962194a1275023249d2b467ac4810ca5095b653a87b2250a30c94b3ca18da287296099eb14a830556811222bd12c962840adc2a592284c910283938ad0612c952c994d0c142409531d3265b130da43c83578a329a5ba0e3e2e45b9524099460a551e2ac3c98ca310283628af1926d2049550cad4b19)
(k 8 12 0x4091b41262107298c875131a0aacda2fd82b1113a095d29d095352915e1cc8318d8b418785798c1bd5e53d34578af53ca63211328d8b4155a94529560a19ac3d86326562acc33263e0d71af1d61a8414262c7586ab25a8e95a62b2413b4792d4ad56c5a0a94a0a3a254c39ab3c5391d07550cd586224a112abf12a14b2b62aae8331898a729a94b0c294c58e9750a355b16831312a1ecab62887b154a32454d06a5458c953cae32a9))))
(br 128
(k 8 12 0x9f890b3e6a4ac8f89989cd489c854a11a368fb3f11e3eb3c3e906276559749947a9592a901ecfb3f11e1ed3331648c3030a3d9255a654a29654a958e2ac61d34a6a944ad135590f2274b52b1c3d9861871912d4c986ab52aa66ac529a548c36893d0c55093d2dcc555b1c55a7aa923243cb59eb444ae1e156c72a4d18cd354acd1564fd6a6294d0a342ad452e9b19528c910ab534c26b4b5a8a516ab764852d4b2b8c9a717458bf34cc933445c9964834e9aab29ac93db142ac52ce2992268ba56c99881b5aec99fad45f9922420c6519f6571b5ab3c46c4669b1730c8d92b96a65561dc7d282a59568f2a2a5963a0a14995a8679574f44d3f13d8dc5ca699e1bc834c88f55cad92a5548a134ca5a266987b668c162aac52e2646454a4ca31471b29e316831355a958f1d)
(k 8 12 0x23295c5c256572714a6383054d40a94c78ca561925553d5a93d52c7c1aeb19a88f28467afd6a11e10f1750cd493d354b1981c742ad8e26a951354b495c7556c74c90331d1d27a9694328c43b4c244ad9aa3a73638c12b51d81c654a4fc9d8a72ae567b1174ae7aa540d92c50b12ac559420a136c7481a5e28463a0e873558c667e20668ad4ab20719a693514256941629a31f12a256612c419cad9aa858e16220cad50cd54d818a10af23c871de86831074d68c654acd))))
(br 133
(br 134
(br 100
(br 97
(k 7 12 0x5f87783a444e52983982652320c6af8380b26d988598392e755f87f41cc132a741dc7d9889738931195324646560ad4123072cd5e1dc9f93c1de5e5787737a452ec50770d23aa441d4ee156779f93d2e20e3b8754ec60a62aaca65e2ae7e9737854a5cc11613aaccfe284914853110651c1c508751a45d48a5d7e95)
(br 107
(k 7 11 0xb325c60a3caf0afa5d5a23c9754897558910ea1dd8a97579bc2a51a2c53a2a4599f52acf0b34a848a5c4baad8a2cd5f1332cebf210ee1d5673156a640fe95588609bc7f568b1478ad25409e830ea979dd3acf5584e98a41ccf54d4c9889d2359e7757bec0ee996781dd9e995989d0ee59a655e4bc4cc31d4d52cf2568cb051e1bc59cbd2eb5)
(k 8 12 0xcf0c149afc2c53a5a8bf4a8952d5828f262508b3a28bf2cd2a2b56a9716e44d7e4d53a1628f2fc4e52e5f9bc4b8c15fc5c4651e26283ce4c15fbed2a2648b9328f04dcea9947acc8b932b762a4483a563ba2e45c777d9290ee75162cf14540a6a990ee3692e1dd9f1703d9d4ee83890a7298a8a7767bed3a26267bec991332b45c67875989dc4b9350f3451ed32b3568b09d4ab0ee245526f0234de779896717166fb628992762659e989456089959d742660f2720e20e564bd433b87559a5d6aaf)))
(br 88
(br 90
(k 8 12 0x41c2fd3626d9a19a77579ec27e60aacfe5f947564a6d7492982a6c9d5e4fd07304a6a6aacb3d864fc7b41d9a830a6c9c96cc5361075928e33eb261137a6c9d5e20e7f1364cabd9b2b0549669a8399e21da64c4438a33788749c1cc12b2428c354b3e6e09b36d34a6b3c2a4cd9fc1cc18cc744ad2f8c85791e4b0ee4d91e4a9be6208141abe0e26caf23d8209e9513220d2aaf1064a86f204eeab0fb3ba568ca3d9ed7)
(br 74
(k 7 10 0x6ba35194944cc6b95efb8387d67d54544de2fcd33ed837d1a63057e33e2641c59b4daf6b1864ed277d883c9c37b5da61873b5f857986aaafc579aefb34d1a3ec489453ab0e334d06f489ae30d7e24e98c945fb0e6e2669b1618ba44c324e6b87f61acca2b3e5a4c4c38c8690bfa8a322fcf659a4449d7e8ccc5f735)
(br 102
(k 7 9 0x1350929fd666526a9888730e0e1fc474fe8759cdc4d5259892f1867f5987525e3face5aab13f8e907a28619a24ea0cea58c4996e8355430e7f1d428c3106d19ac64aa90713951cfeb39283f88c9b50f3f25e1d4733face6afb)
(br 86
(k 7 10 0x5ca3b191173456ed30ab166fb438689af191aed32fcbc4dc96aac97b4e4a4d537464d368844cd73ba4c308ca2e85d89acdf67f1ae1a6d73b9130d342ae5a234c226fb48aac69a0e60a8d8e6f0b34395626cab9691d516322cdf6cf0831279fa627731d2231c2759e7724d72bf)
(k 8 13 0x1f7310d1aca6a12269ce4c7a28fb989d4508b930d7e24492aaab9698c318683245f6851f61871d35e3245c2fd322cd87374b48e98719a282de9ad32fc5f8a1106bf838aca059e33ca12ad66c30acb3d7e698cf1d572d120e67867ae43bb5e9a204eafbaa883166679d53719eab25a24e5ca0e0e2567567afc41cea1fcbf489aed305999f599b9f61866bc1ccfaaca435da67d8bf24e6bc86ab4d0cf50867d557e15f49afda71d928d10c367afc14331928bf619a3370d130e7235d66264c33459f2d1a2304b32628eb3d87190af30e7234a62227390b39697f27488cf6bbee6a9d)))))
(br 103
(k 8 13 0x4dab4d715a6bbec15eb556837ad5ae21441a5644d5a182b56b9bc5a8b568add1a0b94a8b95aa0c89cac4a919257375ab5d03290fb56812abf40c949903acdd19568549d57ed14d8fb2647d9591d506d112d3ed329522e7da341069795ad445cb53ed1a44c68cb498942285a3374cab55e2042fc96a32834e92a4c88c9c4d128aac92aa13a8bf46454b44609a36d46ce5864b51915e4c55211a7156bec4dd193898246502b56bcd49a95a4d4ad50861cd454972ad5f9171869d0af8b9868d8c9370ee46537549bc9ba33352dd6b1d)
(br 97
(k 8 12 0x2449c9066b922fb097305366889fa6c598d72052f613465a0ca3b832a5d024bd3f59d8428566d17d848a5cc128a48a0632142244a1989b44089948a5d7f350a95f95e1dc814b9275989d0af2fd3a8326a9910aaa92a304ca8d0a14b84a93afb12e57a8566759c87726ab341d3712afb12a83afc9da4e4d67e4d4cd8cd8c4099a1024aafe0e25caf9fcaf59d55222747d95695040c774b9835f37a5eb56bca45a8631dc3056a50cfcde166651dd5e122409526f152244a946902af13a25d5248942122a9468b52747f16a650b762a45033f8c890aa4214973a91aa12444b89183a057f1d)
(k 7 12 0xa12442e54211a3accd22a91293e8b91bc7d668cd5aa0466b442fc48b14cd1228d8b96a19a48a5c49d22b34c9a215a669942052e838cd599d456ad6532d252569a21233f4a626494d15c83eafc9fab443ad63ad306891708356b44ea54c8d5aca6620d32f91e5f95f170af40ad63b19)))))
(br 126
(br 104
(k 7 10 0x28498a6a8d1f62fd1b23660cd51ac30af7d8a92dc7dcd51acf12b9c8b746d2b9887da83274ac95cc50a4e53118693a264ad4743e63414a86999ab31a71310930ccd5999efb12b5f9277d9a613a63cae1f319a859a0c9b23c4eafc429264eb4c87887698d3598bf67cd4b39662fd9e0e70f988c34285fb3d2a66d064ab1)
(br 99
(k 7 10 0x6f03a94aa127ec5a08af92aac59c3c1f542569255c93121f2552b4c4fe565f9724255a2fc951a65f9f456c2662037abeaaa183812a7798c3c968a5948a510ecd9aab5f615f3715e56bec4a95aab15dafb4c4a95656a570f17257afe4ab1)
(br 89
(k 8 12 0xab0fb49ca44a8fb53d43350ad55b3c0c383cfd2e5587353cc3878a1212ad69adc4fd2e559a61734f87883cb42e4ca4a4b9a7c3c928a7a1ea19abed863ec7d957250fb4aae59e8114123d564952b4fc8f6995b22f4f878ab22efb24a6bc3d8649498a4aab24a505294d662fb67a94958735687f3c8b72124a64a9a9fd422b4958cf56c95560ff130b9a79353f90f25698a54c5251265ca6b551313bc3c1cd9e0e7353fab5f6b116e6b8fb3f94a0ea67a527d45c33cab89c242be6a94bed5a25c5b8e625ca4abd0291102426e255a3d8ac9)
(k 8 13 0x9323c37abd0f34ca694d4253a949295cafc42437cc4da57aac6187d649723258a0cfa4cb45899f414a819e859493952ae4c525a9a858a954994a55f621e53e522bc87b3e82a50bf11ea521ecfa0ac45791e67850656a533e5a2c458972cf7d849c743c9425bd3c50d2ea7b0e1e8192c5c5f82e4a59fa5cbf0b92965a28682ab89887c752917e55d0420e1e23d56a59284b5558ea83130bfa0a6b311565f847682ab2fd0f8bc949489888d56abc4695ad79a898ae54afb678fb4b42ad4b31282838a52ae631d17e25498a95f72912d4a5f633c488ada0c972ae82a592c5c5064a17e2948d87a566217e26c55afceb3150cd58616ebf14a8f4ac5f95612252a3cab07543cee5fcd5f6951174189d5f852a0c98afc67aad2b255887d4753520f550a157895a5ccf6bab489907a0895a0f418e837cad179cb1592a9))))
(br 102
(k 7 10 0x1199a8a587a3ab3043d02b34e9355088352b445589707556aac55a956613156aad8e21f2540841a95a2b701729b142ab36c660615a15b3150cd44d6632515a50a958e24c56bec5c94a46440a6b254ea0c2b66a2e4554fead2569ac9526ab2aa47529928c70ad495567f0858c8fb56a1e6aa15982bc874ecd452929928ad9aa8495ad49a93556bec15e41a749b9a92992c3da2b1)
(k 8 14 0x3263243cc94a89932566971355884bc3c52a6acf59825b2b52b3c4ae4eb168833d3b2b08f5889aa759ed781887b445989aacd9e9916668830c3d8e10650956b33459ea50ab9aa564dc6bc660616f0f262d32841369d50b3da220cd31354386567cdc5b8a120d9e9d19e699f61845b9ce1f290fe29e7f122cf9aaad661bcb71664386f4d55643d6e7312f6997f0363ac55b250b3678cf0ab9a9b458b1c122695b8ab648cf4fd62b312e24c8133cc959a06b508328d1e0d650b3c1826d67a9a8ba3e062ad4d6385f23d0f21e5789167ab54d59a96324ac23d4ad343c678cf9acdc6795f14acf999a61b45b986812b57f0317e5b9372acd326f0f52b1e4b1d09112f0f528b34963a1573514a878994b91d55acc1cd19529322b51d558b31ce1ec75b89711e2746bcb556950969d499398975588ccb51d47acd92c5))))
(br 103
(br 142
(br 134
(br 90
(k 7 12 0x10f2341a5264cd93192dc24d1a30cd79a96e850bf5b838add199988c8979c4a1aaabcd79587109ad555e6bcad133ba5c3493264c9c9a96e202ad0e22b6bed71f5928cc0c478b19288d266899bc535373aa4d72264b108ca3d63471164693258cd44b919479bc1f52e0e2a344d334787d1c516c96b838a5c8b26e8ca4c8d13538a644654645ac586a9)
(k 8 15 0x2a43298684a4b5924c84cd4588a93aa844da4e0cac314325548c39a869284c126a5bac6aabf1166188b2275924d3630d1324a9086558d1c5591a90942935493324b135b88d2c4c1136a19ac3c8ba1226b0930e060baa12c44d6ae713053999c640daa19a8cac90978c9356488989399a6a9b04b90a8d0de9b182939984693649ccc195372589c3c46afc4e5039ab244b858a749b25c4d582939989781c64ee1624c88510a936baac9b90e4d55ea1087509264c8a12646d9ab25664944cc934689b50c3c24c8d99c6450972bf2429ab2552ad))
(br 126
(k 7 11 0x52c645c94b010aac943289d35cea35c504de8f52c6666112a51f4c3262a0cdc6192524aa598a02b98988995b3117e0a33124557254066a49412258a951f1917e8c8a564c062ea924a06d2891748962a58c88ca7424daead09156ac49886115a915064a808418da9108923e96a98ca955616222c44c5d4b1940592b3)
(k 8 12 0x479431914290ad45b81ce6aad8c84c89d4996ea103fa4ccac916e215aeab1726495614255c9632a5232284719a86bcd50a93ad656b305bad60e2d64a166b732455cd4b515629b174788f285162ad6623c50ae45091f5336a96330326a8c8ab648ab3685fae552236c92ad6614d5caa440ca92cd1e2066d2a57319166548b3a28a98db244688f234da464b728246d2b5ba156630c96a642331729f2ba9d3481895d053261a2f1b2368cc9552ab52881a2ca5acc296a595a06206972574b97d4c959ae619662dc46912c3818b32a64aab049cac93a956623c2ea3422c909b51aa58188b256930ad1768e485268d296545414290392a9552b9085282a488f29657275985588f36c9cb7818a31866ba2c61a4c2e50a56a342068f6ba6428cab22c8f6bb24af867559555050a324de4ac59a2e96a554c6d6b01)))
(br 126
(br 139
(k 8 13 0x17221ea0abc53df687ae52a21aab0acb0d0986c3c4d4d16189ace55efb187194ea042e4918c8912bc4a8ca48b0df62bc4ac4c89b44488afa2c6501a090115a80bec3061a68a02c31f6688fb2ae02919aa349aa82968750c344d7e9527684c3e1a282952b42552d4895abf2870f9284ab4492ae434506469224ab0c244ad928919ac4df6494a38a2a0d025b9d428739a2a3448ab453d275c95e1f7476194589a5632b10b92b65a282ab2870f9288f2cca1a129dc3e0249c9ca1eb308f2ce831314b43d1a2b4b90eec34b94516658832a049561c9d07438c848ca541224588812a459a544e55e89a0c942c672b927212ac34e68a89c642c566ad0acb0e4a16745226ab156c39ac05f6a502068a7d899010c14e87d58c36124341961a8d2b44351a56cd55e15afb0448b3412c56654c6454847957419ac054ac9)
(k 7 11 0xad15b319abec0cb3392846ae449b5c98cd458c719fb0df70f41c928fb1af3352c640c352b5e3224a8c8c35291958cce1e25430d22b921e8ca6ab10b156861cfe1ea57d8fb1c47d962ad64acc4b44588d61c3cc99d92d4650f26a2cd5a43d0a4aac41f5313d92715260b5cca8d212c99982355b3511a6515a2c5865ca142c6765c90f618816ba55f70d))
(br 134
(br 148
(br 90
(k 8 11 0x2872711ab91193d8ca93b0c8487b938a6c9d8642499a87275893b1a23dc9d1b552262a5374649da35724655f2b04ae768d5c82768d99a5d5e1f499152692c48d8986529abf4645889740cd41f49522cf68d097b1a2622e761bc8b19ca693e66a961c3c3ba1224eb3578378eeaf06f24e56b946ab4938ac9c66a4c47154838cd440ce21dd826f4688cc0c37a6a951461c47d1bd1ea95887b08d4bd4481cd44d4e25caa52746502d7081d364e23626234b0ac4328e309438610fa38a5c3296727579031272288ba68714c4c19ad4c2648154cbc9887d60a343e89d3b92a23ca354ac5aec9)
(br 74
(k 8 14 0x5fccc95a4a1530f234b199cc499899c650f3ee624952d2670f1029abee76af17e4de562fc34bed5a1f42b47d3da64692343eac61f131368ca563ed0f2b444e668bcad1a1bc8cd1c1fc8d9dd5c87a332b58ae4183199988d7d8aa88b96a6c7f2728d25a5fcd6764d51923446ccc027d9d365f9ec549be6625c549bc7f2ce8f1306f19536265522728b46a6b3b87b0c2c65a2cd131873b1025896d469529acce1e2b4b1172569628d0ca4686558aa5357db5c7d8a92cc39ac4fa152458fb5d26a938710deb154ccc9a8b154bedaec9)
(k 8 11 0x192c118684884986839b82e51a837d8b2b0c84a6c5ca34426664ce26b787a145f8814d85119461a85522270f5bc944d8452c4d1579ae194388cab1205861aefb3243eec689885235870f9889b0838b8a94e5f668abc92838abdf6d70d146902c32a8a9a06344a13da56811f6959ae2ae7387ac4c984cd49988d89a122350a1629b928552b2d707b54df731064d4ce258c266a26ac926a42a35521f61e6621ed433516e0fb43cd4b7849aeb121207b38887509566ac95982a8cb3507d4e942465465b936b126a215365ca35a2ad)))
(k 8 14 0x9da122d5870f1338795a3449ca02fb0e654c3c21e8cb453a25d6a811397d9594c61e8ca355e4e5014b4389a30f10f508bf272d1969098c92d4650f4a8a2c050f5aa047da32464d19ca024c41074368d661e8d61cd43455e618b9049507272a53aaf959359c95a2e441b0c46a6b392b5f612ab909d0de953a8954d506af1274d5452d495a3b0e322e441865344e65a92aaf068cc68e0e7434266a4ec3296b43acb0e1eb10b5ac858cd49aab4b58489d2345895a4ec6346cd4aea4e4bad55ec9))
(k 6 10 0x8ca94142b759858c3da3291276882b66b030b19a8ad5bb464a226b749c528a123d6264c662e26ac302ae6aa0cf45054b93accae2a42266b3d61a9602b5))))
(br 100
(br 142
(br 134
(br 98
(k 8 11 0x772dc9c8ee1bd531711a38b0c5590330c56b4e5e29c5395654b0e7222c99232afce43b8c354cbe620ad45a075f07711ea9988ad80d2d19a69ec508774ace24c4774ad32568a91dc3b9c48b93f4e89a819c855b5c8730c388ab1bdae48a3c958ab30d5215eab1bcc33b9369a9714e5793b4396e0a19ca42811020c7394c522a961c1c21d5a30cb54081174b80a1c98a02c34c899116872bea6932b70879ca9a4cb0c2dc6321e724cc5d22b3)
(k 8 12 0x4645f8fa3bb048091730c99988ab10ea710f1730ca160cd42dcc3818c3549214ca72839941a7014589321cab45d8215643a8499598d322ca910e6d41c2bc5564e8750accca132b322e97b045ba2eaf09db05314993155b5c458da59852d67014c48494ec12aa1e6aad02dd0f3f8088d0c357d52699f66235c2048d3bb0c698b15b9f69a1af014c93f41c43843a2d662773d4ad2f01186af9a6186a910e61d2e7a0af5b9574b95a32132c321e0f31388b7156d712e16e4fa5a06871134babc1664e6996e35d532122eaf92722659d7d0e57c055a12b939a645e32810d322f1910e558af8bc9d1e2bcc321d2e10e97469c45788d2cc819b50ead07b12e53a1c4bb0c3fa4e4e23c93699f582b5))
(br 128
(br 141
(k 6 10 0xc516e850fd3154a40c5c49d4a08f8ba57275a8a52b4996292f57d0ab3156af97e18b4f16a872965f0308f5a8b5368852d4930dec383855b1461ad566132af15629e6f8ba3d4aa9)
(k 8 13 0x7f2fd2f0a54b843b14a52797f170bf8b91f26b2f43836a5c45cbc7f2fd862256f0304bb15861329752aa430d52598b712e6f20ec309961b5c265124b8b783966875a8a6a9c53c1c839ae41c5494f4d3f58645d0e9712e3facd8a810b342859a1cd75a9172a443acd8a12fa5acc4c8c58baa54a8f25e2b4fd0857ea5c0c32cbf52e3f535a5a9452d6a10a62bf52e818b861d34b70619ae994492eb516e1dd0ead18a568c59794d61a96061862be2e97ad44cb142b55e2965e730875a94b52a3d674516611ea952842acc818ad29485598c32955353628c33140e26b987515a94a25c8562acc438b75a840b0d8a52c0c4b8972cdae1ecb3628771328f11e8552aa65e15ec50ca42897628479954aa90a962887428a952acdfaab))
(k 8 11 0x25f2b41c11e8115340ace2e8188f19432acc55c0d4b190a58ca4214543c5cb710e8caae0621d2945cb721e97a562963eab59ab42962e274ab818ad45c83a644c90aab59b145060e4295a214a58c84652ba0aad8a4a443c64ad10257d5348b142a7098c854994a15288fa5709568a562aac5260e2ac32943530caa58c8ab62b0d6619459a14ad0ada2c4ca49665492b40855acc47aa48189b143295a1029710e142812f91eb342858c7cae86d39a848f07323cb236acc0de8fa0aa54a244a527448acc1bd1e55aa430cab18657d4d2e2eeb5aa6912bd668162c662efd)))
(br 134
(br 97
(k 7 12 0x25c32b041315f9b450a5cc19aa745991f6083bcfc54acc19477afa1e8cb054e14f3d1dd194b89da5d7e950972ccc10b34392e718c81d4694b9c4a93b824eafb0acc4d50ec132ad43b855a1c77122a7b084394e6d1de622544a93154a2c21e3e8788b20c52ca6872867757a45663f440913122fd3689138cf43ac64a1a967e8814c4919f9dd2ec5)
(br 87
(k 7 10 0x569fa46a5c2051ac111f2aacc389822a46d0a740942974e86d226970aab311ac156cd43689891b134b89912e20546712340fab1479324698d8249c711326359ad44693949ca93688f1dd432868d0a75344d2e2443895a3ed530d6258a72f48a1d66c5)
(k 8 13 0x60a745891b350d22ae5e2cc31b05629525e549662cd6ec51624a939348691529c9bc8f2fc2a51a2d5625f9887d244569394a96a690ad3f60248a352e23c5a8b0a3d2a569a44aac56617e8d2542351e17e952d5267d05891b353288d4a88d5aa1d831313a08b47a1eb34a8872555a21c38a5d6a2448716e608b54b9a42ccc14384a96a62a1d2f1f182254b53152e6f1274652a5a8b31a58a8fa981cd83352dc2cd6e698879aab421e9daad2e1cd2721d664d58221c2b4de9769a545b8936989712ea3127a5acc60b4d0eb5097296b343b165e18236966ad1662447321d829518293ad56309)))
(k 8 13 0xad24f3124e10e619c52f19046a8689a5cb357831a74a695aab528528791b52e9d6184b6a66d294950be94b539e92f96acc819033684aa1c36b0d2e52a7440e6230d2e53c9552847cf44bcb4ad59aae12c50568ad8995e61a5c142854b9828116227a5f0bf1961844d0eb12bd5ab3a2846abc55c4c44cfb6191323410eb342b0d099ea8457a12ad15656982598a0a761250430497a2a355e27587019a894d4c94ac4505122bcc3186b350cf410ea1a995e589862bc5788b412c457b0d6644d53192a65789761857a4f4130d662ccc39a94d11b5791f3d0cb3554c054a1568f156872bc89152a5047ace262ce1216654a3d4a2272d3ec40c655f5316e598b384853a04a92ac5151e55ace2620440a0289a5c2450e40acd5e46c47956b306f47956a952d0452897548ab598b7156a70af48acc9ea268089fd16329740b0d8afd)))
(br 142
(br 134
(br 90
(k 8 13 0x25f4b162a884ccbd5b21294aa33f4b892a04a8a65666507119532204a6c3cf73d125304999734d3794d2de3e2c54d9f89fac5014c43bb065e4fc9891a973066e0f74d09e3dcc4a6a5c8b87a6c5991a0cab31427b4088558a6224d82a6c6444d02194b90eaa12a23dac67e07f40ceb25988991442886d1267b2cac412e593da069abf27e27a6e12f3f8790f27eb14a531545524dc979af0f45845c3ca9916bf8d84087537cfc40afe0707)
(k 8 13 0x3fa6c6523e0eab357a845496e2866a1168d11b1b83840aac3aa5c5ba844288b4ba353628459ac4cb0f26a5b902172509d465549352072555454939485313f95f81cfcda264a92844febe8ba052e514a2c6c48c0e0ebf10298853a052e0b750a143a96271599829c82be5f508754b8a755cfc204a254c7c2d67583afe07190914b877989661529b26aaa9c42a44ba0e57d66b748907589961e2a4910ca2ad0ab18c81254b99502a90659fa0e194ea912657e1526f2bc54c3c0f73f24f0740afc42c6542cd1025988141d421322655214e50cfc9f88da6a6c9c99502970a8a0446a2e7707089a5ca215f9ca044ba64cab3878a92844ba44245168d10a9c854c7c5092ea6897285573f81a0632c5))
(br 126
(k 8 12 0xaf43cb931462c7c87c950124a80afc4b859314b92854a27432a942152e2bd4aa109d2bd4a0bf1354c9f95e2fd6d2ec540c6417f1b98852aae024c44b897284c540c64928a18cca44290f628d73154a0d787a32a598ae4929538983aa84c518a9717262a9632ab9f8bf47c5597f254044b84ba058a52c662ea917224c9d22ea58c929038d4e329d18a22eb98795345ca9a7457e7e4cca2d2d5b8b91fa9b1632814b90720ea52528dc3c2e5299f840a747510f17d028514e4a48157a962e24cb7294529031f2bea719508770859fa3e4fd0f47d0214f3f52c6556b3)
(k 8 12 0x50972628a50c152a06331716a5097262935928a5205352b6ab95b55d4b178cacc3149b4f4609425cc95075a9074957e204a512e295722d5024d4a5205573f059529031f2fe33030e65296a4bd2e1cc975f8b95151b52c66afc52c643169a89862a3eab18a2ae4aa6d2d1952a062e18a5297452a64528bf8bc945a892a962eb90a6a5d8a1c49941d6a2ac55d348fa654b5316a52c6d5229441d1952a844658a970ea274996291f52aacaa94a4663e5794b41e2652e36b55991f29e26e3ea5145469560ab40c954d628a2a5c6f26b1f52c6455a3649d1b3f91b24a972627f20e92a36559be9e1bc4c572a0c9454e83078f852ae452aac4ba044e97255cc65eb50a93a8a141d0212e83a627512e8123683a62995aafe0701)))
(br 128
(k 8 12 0x10268d14c528afd0a95a88103ca05f625e1f4d62a644b98217e8d09721eb33c94225cc146bf53a116599029d15149d5e5fa1e1dcbfa5c356a1669d4348c8b513b19599134ba04988914ba358b351414d67a25cb74e8a0a329d0359e487995194ecd415efb3b847caf25d03458cd358a0d120673451f62a556a28af8d85ba04d1acc9446e1e51457a34c57d87755d359a19412f358f8a90865164a9c9459aa055efb0a91f6ada9a8157c6403495681accf51999959928659ac3dfaa5)
(br 135
(k 8 15 0xc53343069e2c5592e6864a5438c84a5029a8b0a533d4654aaf13d9da9c4951952a6a204a92e45292b4f94a5df6fd0a74a98a1ed6a5f85fd1c2a56b590a92345aade63339487d825d22609945398a66a843dad67a2857e0e297335a2992ce25ca12d44a99b69a185ad0eb29da041c4a1346b21a31b14e8c97e68d0e628d9a868cc4c113146adc8c9a2a7276584aec247da87599f8832329a97c7d91a950f6b598afd630d)
(br 156
(k 8 14 0xd13348d254c54a44eec23348d68cd412e57d0e6b19252316b217e6a18a812973597894a04a69673557bec276520b666834a5d3b3f9a8a724446a3295a6afc92857a3eab4644d52e25d4e2b2584a13466a978f82866a972f93526ab35355efb40857bec345f64a8d19acfc86a3221b3568a5d1a435191f65f956204ab2750624a86afc2d94e5fbecdb3f03aade327dacd6217250c4c578af92a3eab12e1454ba04be27a95102c5102a157bec204be8f89d2aca0a9a8157c654afd)
(k 7 12 0x835b862972a54a52ea7c641a3351532911952a6a2a6533f4bbec4b64a0be2c69ea5252438ae1b8ee274be750814b8ee918cabc25d221a2fb0ab588fb94c65253aafc948b1968b09a2752443466a94a5df64d4a18b55bac6324d5314a47e9a32d2862fc655e4d4368be2c275119b0cd52f3f10a216c24b64b310973a858a5458902b53d88d2871948d357f0d)))))))))))))
(br 97
(br 134
(br 125
(br 136
(br 107
(br 151
(k 8 11 0x652e49908529d32136a72e4da6093f17307172c182a3428ac13987d41c9aa8a994b9070ca995493f1364ca0f4542af42f52e6088525e6a2642f6aa8513ec18589b1942e4a74b9245f7e8cf2246d0651bc5d389470719e4e53f98a6552950952644caa50e2a5462147d183012aaaea553656545242a298c3e8f7532333f4b896ab298a8a491525f494ee1c4851f44a90a41ce23eaf43eb4d3eb50775193e2f56d53c3dced210d19dce4a2da52e51d4f4ed210be4ca765cce45a947458381c4a7b0d149e8b5196c210f7d42d667ec5)
(k 8 14 0x13160a7c33e5a0cf306a2953167298d3c2d59e3d8bf519254c6161332d4960e4d418cbfa69826787b62ce637470a3b79315fa9e0f69506754af4b567846c14b52a2950cfa2c9427d6a27d2e27d461c5532d83cec1826fa78518bd315a29717a429468911268936c14f89b1944b93e54ad427d0a548852652ebd67cdc24b034c925609194285aa5c1c57a9f10e38aa481d1c25c93530d39b84292e4d932b53164b6b2982a54e8d14e2648754b14234c54b93626552b5092aa606bd338fd3145b34c255254656223262a5c9b5ac0cf612f3534c92b1492c0c49627470345fa9aa651a5a87f0ca5f4a8accb52562ced4616a4957aa904f9c4b95a8b95ec6494a4a214b52a6a6d30a9aca76908a928a9751d3b92b160f3f))
(br 100
(k 8 14 0x1541b67e839943e93125e9fd84ca27e7b30632146d346481cd5121533b83a74368f66086da1839d0d124bc2fcfe324ee0e950da6084a952651dc488ee6d9893125ed327f3544a0ed506ad0cca1332f3ba323f41b4ef35032a74953dc667e2a51983b3442d32265521528727c8c87ba79fc2a67a4fe320f67fa797d2a0650e2a7978653fa441fcf69566acc4487b41d1a2659a6a87f2640e73544a8c559224fd3b518fe4fd07549ed2abf0a69ed2a535122960f6a99fcd44e95228d2a89a7739348a6c86da4bd4d1123d9673515257966224b389ce420f3997ced224bc5fa544a93e892ce8ac5)
(br 128
(k 8 12 0x2fc629376f0d32cca7448cf4d86334453d2e98a8e5b3715e2bcbf17f535dd2e5985a92a7b16a99678cf2a628e8ebf98c4ca188d29ca917ed39885493b53d2e91062a34b54bd1450d4f8296d58d1b39068abcbf3dd2e6b1716654582334a9678b314f5499acf9686533446c14ada9aa1a5433d7246936d5166c59c8236867ea543f52a5c86d46b54b598c6ca9a860da4c98c564cafd988aaa6c52ccafd6081b52efd22425d9e2548d608a596d9cb54da9b5c93526abd09a97d2e60a34cd689052f482b3426e8a951459aad5664b468ce42059aa2da4a2acd8b2f)
(br 79
(br 157
(k 6 9 0x1b5aa9b0834b912c50a94298ad113626d8225497b5512a710a6a939a18c52fcce17e971a68951cd4449394952d8388298b6d12ebd689252557e1829b2fc26a7f318b633a2462885274c746c1d4e99)
(k 8 13 0x344b90d154a14a1a7e2349b9b8719289b166712aa82a243892f2fb450abd1128397e1fc97224cf27ea8a5b075cb5442d665cad44d83ba64b924a38a452e12548a656613f96a4490a5a8d838bd34d124bc83a3469ad50ac527e234d39b93f4de1626b638b833d0a4b53246db496af68e41442af4319fa62a5c62b4c5ae0e8d9793f4b4aa89733e6a52e5b0b19e2e4d14ba433708933e6b171225e846ce5831bb391b4fcada37351434bcb485cdea216651d7f0b34c2fe164da544e8bac52d442d2faa8bf26cc5a3af64b4505cc5daa2148c91a9507d4b48ba3572d528e69ad4920a746a144ca5a8c91a9528669ad49f8b9a1a8ed52f896a5415251a5a5ad52d64b31))
(br 72
(k 8 15 0x107334354ce388da4960eb931453c38c1d7233485254c51950759a1c43a2e4ee0e19c9dc1eaaa70da8398a19a655986a9b507555250bdaa89ca150766acc4ee72c54b86aab73b1368c95b2335383b344fe764ee0f5553cbc36836a6d199f86d0e246952369369731e9e27296ca49ca8b2f20a8ccfe0e25c1b67e2c73f8387b354714baa44fc774ba8d8a0fd3689b4658a6728c5ae330709762a0e4ed07aacbd4e6f0c13562e4c8851829513644b557225ea727e354994baa58a22e83274950f64148342b34c5599fc4e8c11530725d2a19566112a30839da4a899ed8aaf0c52262e8393107b8bcfc62ace265c8cd0de28d2e8385b3dced2a46c7b27697095277252bcfc1ee269facc2567707aa894a5d312cc41d0a41daab928625d4644cf6838518f683cb6761667b66a549fa0e17b0796c968ebf)
(br 65
(k 8 13 0x7b19a9da5d0719a46cd5548b54652d4b8b363865173071527b9f97c41d526f0c12cea266a868da7e7f083b356650d075cb3c08558b44429aa4b8d52048d60a0eb92163face9e314b3085588c535552d32a24659a41e7650e2ea79f88d4d4839830513ab30654eb44950a6c5cf6c55784282ab466a82a74d523283907b68f69567ce420eb104f31d82b911b3face9e07f5cb4c41e76a79f8d12cc4e93b469ec46b055e07b215629d07b4eacc4289d0d295136d5b689b69ae59f55)
(k 7 11 0x3366a42aa42a49d89afc41465042a64ca5f4e84150a9d66acc5487ea15325bc3f53a0aa40ccb3b54cfcde08d19446a24da224654ccfe2e234a2a769d152d50d554932cd97a9c8282ec65052623689d26ca783a350a1366d6aae48987b25d562ac652fc69a1c975489fa1c975c89d21417d1342a65662fc54d3b37a2f3f13246aa6adcbd4ec5)))))))
(br 106
(br 95
(k 8 13 0x4fc4e52280cec24450b3e731b2b214d37a55224fc24c6f48d367280895405932709b2ac2547751a242e522970c9a4c1e4e19f3912e83a464a09728c77a39d4378ee91146c998c2c10a770ea9727d421463dcfd22808a344e620e6a104ba86629f0b53d94d51c0436850bf52e2ac4aa84f6919a9012d448a9c9fa7ca68919fa8d0209151a24488fe235473164c5c2550f1722e56a9f9883bd1c3f4d33d8754bc3c26acf41d0a3f53534d2e9f508258deb9156255427b1425c8b92594d42d269714253842a069b2c681a353f07488a3262a10da4aa459329)
(br 83
(br 151
(k 8 12 0x304972842a49136982c904c9233f368425030f40462929549174ec6340a452e3249ca0582651522a59243d014e4c94c819d43392630f24f014b864cc49c8e22549964c9d833d27e6089fa44368a331306724c414502c14f86d1fa31a5c37b06029b26a4c55229b3b4085119a6d0379b64e0de6dacd552207f1b64f7105096e4e4ed594c5a7394f9615644b6c30908d4f831d655331878309fc73334ac959a5d0d352b2b0aab278083999b31131ae89f1dcaa4e4da66c9d92890819d86f6685b142734f848943591824892540c25318789524448a62a90433b95b378b609250a769f39c9d9307)
(k 8 12 0x4ec4489f83c6c2bf3f1be722be6f8083f8df396484c8c936a2437992c1183074fc9c127609bebe06d4894260ce67e58419c339dcdb312d6c14f83d9961e152509233f09fa1ea93286d3bcc4328afc9ceec16485452293a7e6f048dc4a1ac93f12a60c9ed69f2b2b596b9f95f9dc3c469524ed222a49da452a43d3f0df2760b260f290a19380ff6148cfcca13f273b87f27d0f4490f13e4e67e7721e4e454cc4408da919f9949f9314f93b069a1cc61e899a83f93f1b4ca3bcc43e87f32851c9ca1cc4eec1048ce4cd9a857e72669fe4e143879cccd98a259317))
(br 92
(k 8 12 0x2455331262609fc4c55219c49906d350b3c5ac2146f9cc164e2865e4b49694b21448cfe72818b836c3c8306f36a44bd94a5c45d3154946202975e8ac8a987a5c7f0a997a0a6f48837945174145465abd4fa24678cf4fca65186089f12e9f9bd233923693c060a28e9712e4e4919f9bc2467e7f33c1fc91122c1a18c133a7e521821bd2e912da699233904ba04c64e607011126787f2d491988810ce9160a7e5e9b1524d894aa4151284df2954c3c2a26f948299bc83ac942914389794d4152f1424dca4de91048aa6530f4b848c9c48c255924f3113f48c14938244e25b1cd262e24b4a12365e6fac891284aea068d206712a49ba3ca53f07)
(br 98
(k 7 10 0x9140410537a451212548927809dc894ba7ca88f61fd1221e4f9c44cc052eab142a399225ca39933f488c90829bcc99f875414654ba440aa9f93f5944891205594ba867213e5d139939bc4d4819fc5ea2a9)
(k 8 13 0x40ad446c9e2b30f6989fb4d92a908baa61e43c549740eaa994b267e7b0ee12f69ce4174de91069d665f0f54a24409292534704acfe52c912f256530f54c1c20e6a3789fa52876493f1571744a0e156c90a3949bd82c70fd8b82a483a55226f9485ad2b2909504a9bd22a994d1c2441bd22650de41a5451c6f4aa067554ce67e4a42a652910288ba910be4d9d553394065e0de40a0e4d62e20d0794aa61e972368ba5e46c64c5c3249e4e5a72f548acaa4d34496d18c45cbaa94b92734c978a39925594db41ae4e9113264a2e94cc5821532924a93ab24be624f1593260a9183a7c8199a253471519ac3c419313ba6a4d87785ce50a2028126a07742cd5a69f5a82065f439313ace49aa524bc428e32909f1bac897b4d1b98a7c378f64bebe1272983c3d52cf)))))
(br 130
(br 96
(k 8 11 0x2cc93a9cb925e3fa44978469fe4f01095519274654ed71365390a44883c2c94b4c8da5e4ecaacbe4f014a8948a7aa8a7256729115f53b5c26c8d8d8bd2365e2449d23453a564f01b59bc344a5ca64e2f45ca342e53a46a0c389664e91a91aa8b9142b31728d172959c92545d1b11a4dcbc4f89d236ab273460227c27d728d0e283894d2d214fd4597af45567228d07a8a4a1a73f908b994a55ae930225a73b033a253f275389f2cd6a4a53910706d49cbd439080ee6d49cbd4394db49792f93853ceca19c8770e68990850ce5278cd1420ea79c93950a452ac9)
(br 131
(k 8 14 0x24ebf48acc266722fd22a713231522af0c74690a9f10e6b825d424889148448acc8627e31a850a63ce46390a9f146d7ac974aca4e928549c44aa15599485147153ab291aa8952145c8a92e3275e97162d653e334908755096295041a44a72bc7b508a16687119c9f0a31ee7e92a458b599c84fae44a93a3893b0c73942ac5ae6f0e215193a8a8d688a9344b117a2f5a29f0bd3892f4650a92a46aa2c44fa84b911b59a7429cd3908a928d4258a56722f44f9a2b927613a518e242b4e7eb16ba4c28561264711424ace6521526285994ecd254c5afce6364f54d13238ca45845f92a539bd223349556c2754f610cd389065392a6f5089558ce64e27497a7e9ca544e9424492aa30a9218a963a6642c9)
(br 81
(k 7 12 0x9b2fc2fe2e979dcc73445f848b142fd22a19c9251a32f6b8c52544a848b14ef2f64cfc40532236b234501348809233517e818ef6b34454521284919c92f6bcfcba3446bcfd26122c518a9f20248a5592890c53b8c612a9da453e14ea9122c52567e58d4326b3f8b83b9129f24ebf0714f86f4896b6bcfe4a1a4ad89135ed65d1426b97268a4c2e692629be5e97)
(k 8 12 0x1aeaca9c5e9a29f06bac4d13dd3428450906a79c85d24d222f4d11a25d1a2934facc1a2bdac84fa84bf26c509ee7226daecf04ba44d724f019a82253e5357f2713f4331a522765364ebfb5814e545236b0f75f938499ee773913b4983eac45fa46d6d79f94f2bc4aafcd1053afc539fed627cc668a249ca02122c564ace362cc4b8ce4fa84335424fa9c6289b1954e91142a68b0d2c2766b455986568c0429cca405565a87d2249f1dcd14bb5c29ca14867e514cd449014847d5149159b265e99))))
(br 133
(br 96
(k 6 9 0x4948d2546bad4255aeb112a1029548841d2a8d16a4aa053e162952d5af290d14f86786397a5c930711cd269f6baf42349f509662cd6a1bc7f09183a7d2ac9)
(br 131
(k 7 13 0x51c9eb513a51921928b920c9135d0a4848d10b194a96a49492b36b2b10b8a7c4fb5c26cbf6ba064e8c89317149c9c24e5ed790af410a49a56720855997f554889d254509724292a48a34428952d64e48a04254e25190a5ea4d594f85a9329f0b52653f2f093389333b6bca415e759c875254b51664a86f62ce44a96b31938752d43893295948c5254629654aa6642c9)
(k 8 14 0xb526aa12f40ca975fa4419aa19aa533913e53450c6789cc57f470974f82f4fa32a5d7e67b5c5a98a24ea5cd542688c52847f18a9124e98a7cd1a3894994a126ad12542452ec59c84392e631625596a771a21dc894b8e69f6b8890e6b364cbc2c6724f8956489c939699233504fb1672c9448c52fd3913e62b4c62a444f8915faf52ea3068a364e0cab3344a10d13293133542990915f8b1cc54233da28d9a827cc414271255252789769ce467892a5a974c4cfa1a0c0ee855f95559a45621ae810c5254ee4d95559a4425e5a17ea3cd64b515e8bf04d662a13b85ed8d3611b3124a4aa44a15fa7c2552e6794f59ce44a94f4bd2e67b5e520cebf12225e9162acd92fd)))
(br 139
(br 100
(k 7 11 0x3366a4a84e99b3544a9c2a56ab3314988894c4c71b14e5a91b4e52a29c9fb14398c52fca793c6c9a92a27e9162ce512a30a12458a2b297a4535033cbd22c559bf45354e4696a0feb30939fd123b9458ca9d2ac1)
(br 154
(k 8 12 0x2d433d315fa34679620ee4fb3d02a10cf4689f20d42d11664a97e2cc4a93abf328c513e5653187a02bf5a8b5314cd5090f4e4a58a12d4c701202d19790f1125094e598b34f98c4f89f2f8e241b46369913e236022fc143255fa445f9a217ea19fce49cc04f616b0127c34ca74e96a810d14fe728d448508914057f2518b394ba8c43d014688d3b95124480922973284ba4446c057e12b2d09948995662f52d0914e97a651068d688912a2cd1b42059a9710a09f42a068a4888166acd42fd)
(k 8 12 0xa72fcd13f4950aa42b14629a28d17e62ad42fca117225d42fd1425a92a2551ac128e8e254b51a25a92a25546285fa7512a688a1255fa255828d49842bf42853b2504fa5d4660a5427cb960ad503290b5a684ad34465827ec3d26214b5ac8a12fc8cb043a922234a1a1842afca1254f6fd1a31b17268a8e8eb115992881949514a494a4c8d8857e94392d661e0bf5498b2512e25d8a2444aac57e68bf427d66c1a393d29a316b32f2b204bd2cee5f8cb597ec9602bd)))
(k 7 11 0x2d46ba545a854c3cca27f0f5f8bd152b56b94325147929255e858a74a913e6b9c454a652a57438c0ca90a9388d73da044ca4d6a11a4aa0c439262f53659c3c5096a4697a9f42c1c2f64a1525e9630f040cfccab32e50a13f4ed4798c3c2a4e2d74abf42f5a212a3934c25536815c8bd1721f562951194bad5aec1))))))
(br 95
(br 106
(br 80
(br 74
(k 7 11 0xc91a6910a39d8c985a363fd354a4f73111613f3dc5c1ee6a64ca6961ed319d8519d6169711682a7622e17070d342d2e2768dc0516cf0ea13e77308a30f6971cc2c9928b9884b9470b34cfd3e9630ee37c2c3db4d22f9)
(br 129
(k 6 10 0x49d2542c33946a8c74496168e9379489b42ca59164da171d1266496f299fa5c22d1a08e99d17558593b22da6cf09b2dd3e6491b4fc64cee3b07)
(k 8 14 0x1f2678732864d98d2e8102da4264c4cf626244df2a3858f933e36771360d74313635c1e761ce369f07b89889cc497a590545c27d0acf8d86792e811f2678914b9de160739d9f26789db252e810f9a58f933e36859dc3e469b3c2d85b324e7079d9070fd26d22f933e369fc394c8ba6e1ec8b26e66286812729ba8677859132c2226a39c84bb2491a1c2c8bc6c99a962dd439d8fd8da7c4293b42cce2c33b52cf61dc7ba1a2e621519dc740c939ca6768da7c85a768b8390b45c7709b9da3669a7c34e7685a2d9e21677063989ec4b8a32aa24176628b11b9b94e2967789a45f3712264c51345889a62851cc9f18a85a2d1211b19e164fa1485a2d9e192890c932889b24aa8b245f2ab)))
(br 72
(br 131
(k 6 10 0x2bc54e369da9c4ed4e2e4ea29d32810de3a95ebd22c33511415361cc6b26e1ac7353973719d9553f6369f1478d89dc458a69a162166f51caac4536950aacec6b4f888cdc94a224ad553703)
(k 8 12 0x5397264d0cb729643e528d94b4b616fd14e4593655c4c26d3b5395640c6689b81aacce4a5035bcfc4a99246dfa15e7725462b26263146495695a68192c54aa8c2229b4aaae7e7b0cd2899222c95324ab8987fdad5508b0da9540ed7051372558a27d6ec9a690b1fc3d94695082a6d6e3250551c0c51aae7e891432dc7ba58c52dc4a9ee762533312999d9c222959d8518f69599cfc1d4815186d5bc0d360ee1d43a9dd2aa3102b785a5c3f88b29cab3288949455aab131279d92726e3689c04166aa104af0bb4996a0a955e89b04fa6e7613e9b8da9c2172d4a88d9bd1132aac4d9174163620e16b766845c4c9aa76a7116ab1135794e7d13e53956891463fa5592f9))
(br 64
(k 8 14 0x18dfe8eccc202a367c4c96a423fd1d0cf519a6663e6264cd3f81a2c4f8cf0ea9719f111553dc766633c51be6263fd1d81a6c8b84fc5c4dadd1214d7f8c98bd0c2d50692972b74b91d45c8bcfc8f9018b8a74063b4d3d889ad5f34b1726296a648d3202879ee2e25c672dc8199226d2ea3062a9cb58e9924a9ee7e13eb51015aa2ea3679273145cd444fa3b118389912e579469524e6990f404feb57ccec45d4e1331d3d8c526e0e28c9f26d9e19a9513eb5265f31b15933451ae425d5e2f5464a8a35cce4ea2bc4bad5061468924a2d6929b9729715f078e87ca8d930b)
(br 128
(k 7 12 0x26cd226d729709f1a58a46d924ec971b5733116a4ed1b5cb3c7c87f9893111b3f662cd30826cf69707b45aac8dabc7c91a828c564a8cd246ca325c8db3d729521e82a964b93b3f44a8b51851622c9536c4e6267849c6c2d697137ca6422c66a6c6909b51a54ab9987f1365393f6b08b5596a7b26e64a8cb79d826cb7aa9931d8187f0a73f96a5196c338d351cdcc9898539fc5aa34b719a81a6e3689)
(br 136
(k 7 11 0x1573162a3426e63415465ea243e9054291ab91122256a2ac970852353655a2d7221430abc3990a33cc2ab4aa0c1452e428c519e3b89b25cc6b514e5596abd44c7462862cc51a0d39bad4fa1f5313352a12e459f44ba0e8d5c8ff34c4bae430a064b90abd44a7c0aba9cdd464f89741c4593f314687f116ab093a773f3e4d298a8d2ac9)
(k 8 14 0x4a8af0c6a31473b8a34a93f2d4c8879a49927d6a4a4fd0ab1ee9713041aad1a4a9171270b216ff4c83acb573390499fcd35a8ab458ff116af2ad2b0f07fd0e96234c534e768da7cc20ee4fa241dd564f8a37fa643a89f3e8ab27cb73fd1ab91362649726e3a25e1e2e47d4fad4a22ac32a264fa641fd469513e14e6d4c945933118a28e878899069327cc27d5a8611464d93e5920ebd1fec51fe53b251a28c9f27685a5c5a830a5ccf82a1425c6d87a35722167fa34499ff05324a38a7649fec54c84d94341c7b46d1c424b9968612e51b6b25a2e6ab0b17220eb949c143d933172cfb58a385bfc1fd4e4fd3151b252b21))))))
(br 91
(br 133
(br 92
(k 5 7 0x4749f92a7450a32aaa141fcda22e0e7513e0df071a248d3448ce51b05)
(br 65
(k 6 8 0x2c458d5458898994689230554a34828ea3fd320cb29264459664ce7f0548b344f832a2d322647fa052e2cc1b5029748b149089f2a44593e32a66223e49723aaa9b5620da9f2647fa5d02b5)
(k 8 15 0x9d264b111aa10a14e8973e89d3f91142acc11a859cb444491a0ea514e8a32344693311344a142a7c0aa594084ba84ea22cca4d5054496a6290a27f393f4629134d11222ccb07468c912ec51078e897648852353ea112e45ac449d0a4594d1f2aabf48533859a74fe912686491d4c4ea0eb212c49651a7442902c50971fd5218b1d32502204a14fa34bf491313a87c994a148848a64759693518af90fa206755083ad2ccb2914f48c1672122409121b4895a894acd313292950d2c9da6641d4258c163a4749f082acd3a66a444e8b5b4a9a839d6ab25062cfe5a4a6aa4c432ac44c5164d67e19b2959ce4ea0893e4b33f9174b08913a659a95962cb40cb2959a7e7cd552245d312d288cfc44696b38e86284b3aa5ca30cd448fa32a2d9313)))
(br 141
(k 7 12 0x2445a9ec3aa27312be2aa509d499a7acc2db53878a2aa33baac1c6296a14f4b554c52d512144991a289a5b3b9889d3149959c44488b5269a23d95f3466218ac957c41925238be274fe315934f59c5c5389f174c54890168880b44f6464488a124a91afa7c9da2ca2a76d1838a7dac93d7d67050a11969696a6a52e4a50c80c9e0a515172643464f05668a30fe40a743fa64a16284fc9c4cb34a6aa56af9)
(br 157
(k 8 11 0x9d32503206c50c962c5c5397281c144e60a2844eac63b2516a469679689d315059c95d8e8b523a9daa99311162315922344fb15258e8629949a98a8d13eb511362b24344696296b2d88cc44696a64848b1420506b587880d54c9192c51020f65958ad63a1acc90a746992c5106b523e9396b558883edb4d324468a2429c7f54901689ec2887d58922689b60b4d0629cc8b116a9dc61e2152524a48b36aa24434a7cc916b558884a61ed11a216c7348a7c8b2728ed160b07)
(br 165
(k 8 14 0x3244966a2d93a64cfc32902214899d5259496264accb69725393969d3494939315924d45a8fd4eca4c9988b912268a345397281089538c52d506993269aff065488a72e419517134e93f1323acc448acd8a3144ca8444ebe8ba044c894c0d3b3f0654896240d42b34c64a166234c962a446296a8124a5aac69b1d0b5418c989a4a32481a649c993179f8b50fe44d129d2144e993290b5314654188b44a4a818348ca8b89a66620971ed06850b923b254b8b929d2544a74214894f9223451a64a06c508141ad69a44c19522cd24a474ca9d032c5d221ac48906654cb15671116a2445088b4cb1447622b525231888c74910cac945a7626f9)
(k 7 12 0x23a344b382ccc64966112634a5f31309d2a61e4048099311414a69555ca02ff998649317ebfcaa9fa92be4aac46263e487c144963a1134d7fccc10544d350723ab399826505489631d9fc0c2ce3a4d5294944e993397cc4ed68b202514c59a68e8c94d0b5a6dae3a4453109d2d6ab4d7f9113448ecfd070d111668a46e2244d14068b4d24a80ace0a474aac443353294aaaf98993f23a82d7e069b)))))
(br 81
(br 133
(br 100
(k 6 10 0x20e194a17c9612229ccd5129d0ca285f24681967288db488cdd134486b0ee4d44d22c527e226b8ce453e6f119885090248ce4aac45f22460e95)
(k 8 14 0x414319024dd169d0694491ac513a469021a25f103253eaf425d319a84aa05311fa12a6592a85f241cf95e8255a67f9075ec847ccc42e52a0fa970facf5ea0467a52828c51551e8d321a55f2a19c9d418a774c9722d48d549079085aa648d889294fcb920a62cdd1319f1b0eb2511a45c1d4241d0241c4fd4d9baab1109b44d2e815ec744a9fa2e60e2144aa6268ce4448fa4e52a1dd0b119b83e97c204fb252e455622444c240a542147d5ec1c2f4ee222ff34cbd3e8b5c4469cc52b372983451144b143166eff1613eaf4d631482a1424d113e83e90b11a2af4464b7ca52e7c92998bfe869f062aa268cdd431724acfe0a13f2334d629a6220951f4755e98a5b17a4099c172bd31686899dd2e1024d10537ae4950fa1bd2a1352535a7c5c92a379528b8384d4ee284a937a55f291))
(br 141
(k 8 12 0x3152253c444dc746ba02474c9404d1538552a4c526d23050bd2d42ba56aa13654d563a8b848b148b20248a5444501a7a86a93460a7b18a5a88b27cbe3da5a1eea657d138ea2f310c94a95254c9cd7d162be914f85ea7da226cbd31446885549034dd563b0704593e54ad422dae4fa5622226a98e84d91aa127c80933889429520225485446aaa93460a13e80c141f53e25603112031d5eb3c4a9fa193354c58a12afd12ac539820592952745ea6c1860a6483b9163d97542c59c89111232a0a9d136b5099809923f49b48a5427d3a5a90127cc925a82992914a94c3d9028b895314eea1938650a19b992c52aa2a33789ad450913556021d45d1bd2244d5564a5552f9)
(br 157
(br 136
(k 8 12 0x6b9934d16b2116a64883a36b34511a35c9f5ad443143da55ae27ec56484f9925f09580922649eccf3784aa4431c04152695a92a3449546b5d3659d6116a4e8d74ab3cf99acb4838816787ca0e679544893e850ce809957a49c7cc04468cf34c80a26448fa7b40b5c9f5a93f04f9857a2a4d2cf05ed45398fbe42048d1edae48993074ad54539a64889b4b88f98c8b45cf6554c935e7e2449f12ac91724ab5e0f05)
(k 7 11 0x2631d113699294a87d2557acf047d42c523e9564a5a0c98fa56aaf91014869e2867e50cb9c5df3050816b93e8b867c05311161ed02a18e83a922a12434d8289120425602688bd0de95488b54094c48c244d9a65a875628c55589398a549a6752452aa17cc945486546848c948f8a992d541d491205372d12a62b25f25144992249d5140d5462b263a2453935c46a4c509a217292d65226f0914ab260b07))
(k 8 14 0x23a4151127288a028cc763e1fe7529a9fa444ab2687332228e895649294459e24a152957ea73557cc4c41495314628f63fd9f391713a93e47467c45ae852aa809ae648264c94a99eff476d6a999854e23311550991d4bd62cde720959ccdc4ab2552f9898af9ff3319288a0b3f24a99b3e068b1fe0de40a4b1d0cf4c516555faff08b7f94d33d0127e18b37a6c744a92e2559ed7b588b18c204bd4b9532d091948956785f5ec668f1199901088c059e1379ca2df36b8991d0d79ba72ff81a6c5e98a4c54d4a88d2f4c540462c94d64750520b25046dcd2a0777fcdd2562c45122559e4fd2524b053fc9ba7f111254e8ff4452acf8193f23a9288b254c588a244ab3c0c5b5ce66e192fdaf864bf539a9be626ab))))
(br 76
(br 141
(br 104
(k 7 12 0x32d654d16633e5a4c66f350b1aca9a494a7166839ac5c1a53e8084e89d1fc8b62da48d2b29899e659b867cd459b165b110ca065a5d1432cd53a20c8b1fd8a66be4a6a8a0f641aa485334ae4b55954535514cb05)
(k 8 12 0x1173e4bec7448891475666791722e8eacea243df33526e2a6b319e9b808b36bc44254b33db2420e7cb144aaa51657d4e4450510b4993f0704fcde22cf13e6287b1dd523fbe4a64145463b0733c48be4839f243d9e8b1078ea22144a12d5f29f4d87b18a770c94595222c809dc649ed8a3f59dac62822d8b530ee2ac654596664d7e62679590c5b788b44d4c2555251d8ab32026b8779bb3e2228e224654ea2cb8942b31063385ead4a1195162a4ef3712a5a850ce531628652d4a19ac3df3132a214235ccb35988598b333d0a66d45018b9250b12868f2d4c4988ca50cd5f218a4ac9c6292aa9202599f298d2e22fd))
(br 131
(k 8 12 0x54a2c4de4a9b1374594735ca3cdd3711192459370540c548954d92549c62c3c205372d7c866a6ca8ad453b144f881318a1ae88ba2cdc98b263a0d7229927b0ce48a6c2f441ad5365b24a4aa2ca2aa337889513441224f4da4cc912a6488b6bc460b3b12a3154913b6b85892c3ec468f251361d465588b15aa0c499061d488b5c889951695968509a225d649c9278e9ae932924192ac98284b8d6418a3a229b33acc4752e214b141992631365b42547285244861229b142852da7c0cb314a911a29118ea2e6f0b)
(br 126
(k 8 13 0x9149992192b3359164d4933dc5c6792998bfc22c27c91428fab34c4809927ba5c440d1aca6b4b9ca0222cab648cf14b9acc5fe27ea9aac195664ba2c25ed67b28e48931808771f47b64d2e221a2508cb3516655841b14a2274a9244ca50d2df313129508f924ab30a2a6af95264e065489434925652344a1928771fc28a0c50a7e62530ca4694226af925c32acd06235224c498a347fa853e0ea45a859343a584bccc1171359d2c1b4f924a97a386d152488fef90fa3bacc62a5e96530c5a4a669f88b2368e671f24c52e3149a8b341a5672223313fd3e64d0e5b0b)
(br 136
(br 61
(k 7 11 0x324326f6b5a431318a2d50648913808952ac93ad5ae255933b09564a021ae236034d9dc142a4852344b89eb58988512ec59c9222ce634ec314b63148559c4e3a24a4aaf47ca9a59b1428af94c626b580854a542a48b8989126b15934b)
(k 8 13 0xd709f25e167d2960ca979b885558913251677266266b3828b33e6961f4892145158a8b9b9ac23b3f0fe6287755c4e9613a3fb453f0ee27cb633cff3709113a4896a9f7c87759d2e1625a254fa3fbe44fb3c18c7d1fc777c99f131252ce970324a9f8913244aa4a9fa587712eb30b69f9bc2ed6531f2679122d44bb166651c9fa0c18c5eb468f25858b113b22e9f35334b511259b1626157334ee0a2c4ab2d69b1fe4d6d65593713157032627ccec2a8ca26a7720d8a2256a4c4b342885194b59489f0ca9716a8946c2e6e670a72cd8a136c59b8b38289b22d3348442ccd315a32d08d858c596935166858b38bb169682ce50642cf918ab34889cae29b151234b5b8a5a82cec9a91a5a89b4d5651316292b7196c2c2d4c512e45a241ac9722d8a42b46e34b4f895152c519462a5c8908b62acd9343))
(k 8 13 0x207053e43147b8e9514060a4160619a7b89aac879015451340e3a7c8952a22469aab23a4749155c0e0b6b0832450f404f649ca9151406d65313f2cc5a98b31899ee3a4d4938ee3dd1c98c743db5df34b14d829492844094282d843186327ed70113a9cb45f2101345f32d67cec4aa3a1a3374f89bacd2225dae53c7cd1c54559589429894768cdca39264f893368931dd664d43f923477cd2ca78f9a38b1244a12cc345ae4f922f9a5877284d19bdaca62775929f352669d8f9a3cb4588f9508b3688b11625d51d3598cdcce2f432a0a9125b470b333e522c4c5254bd7c8a19a89182ce6870b)))))
(br 66
(br 131
(k 8 14 0x1474266681a2c9b15246cec4667e4d86317a194a12e5029b162a8a62a913732a34c59d89b23551102c50814d9524698b3709193a42a8d56371d02f6333313f434595528e28f292f6333340d365444da4e3d85ea6ca94ad567711054c45364582cc9b48dae6615468a34a908d2a522255426897446a4c4f922256726bc46760a93d9176b2a2acb445393e29c9f284d1468489064ad54d1549bc4a8c25892227da2938dc144767e5645c672bd273292b2a38bd4fc4459559574a627d1b4e55db8911a2c766e12a489166f24d59102245269c8b88d69393a4a4949590af4ac99a488814aca448a8f1d0655a85f4957a244654ac46aa22c6f24c46972bd2c729081244a14697228b6b9ba8f1d2864767e2da632f68e545659bc463222c50a5c509a29f05cac52a2a49d285162353e6f12a5e9722e4c2488d72456268a4e0b0b)
(br 141
(k 8 14 0x9ba2ebd122909431d0c55584fcdd7b112965aa325c521aa9a213a35d2a48ac43baf56611b0f8b8b5243558e83d8b5254a72e527212440fe9537926b13460a2ac9113ea709f35cb59ba3229c95aaaf41a2a941955244aab5d2a539eca794347c82d3d062872753cd74a8911224f8cebd9bace234d048a4c7ed64345af35588565a28d8b8a13148d2a2a98a12c48dafc4e3a0c5235a35953c6291a8e8689fa512ad3f4b14f9c9531734f6b95353d571988cc44593e22dae27e2214521444b11164fa863a0ee45d64bd1519bcd4449722354222d631d0b18e8599169526dae4fc46aa24c7b1fa8b11a55513549371d8785492721033a2c9f2e8dea11ae9aac426daf111ae4fb460acf)
(br 136
(br 61
(k 6 8 0x5395625567330a799a762adaf0509520d3f107279d88eaf4ab16254b3c4a96a4757ab389d5427ea75e95212aab226b348858a54ab0635a9573116a5895255d344a89e55acd074b)
(k 8 14 0x2aca7244d727c971564fb3c8f885a7c919bacc2f45ec4c6b2ae961528327ca5841476aab309f9bb3e1647440b14489ae9b26e2e46b93f37a6c2c27d1d555194de16b305654585cdd3ecfb594c2cd8a588ba46a0a23519a382d4d20c70b58a5c1a616b30b534962cfaa84d8a72c4c52da5c51d3685acd222eeb34c53b10644a2c318d29b24a234b59baaa3fd318cc2d3f4310b5e9563144da344bad69a16a46a6c1524f97d1a5ac2d3b2ae62156c517a1523f51d566517a4fad56627e9bc0c27e522cd7a2c2a8af53655ccc50d3f4185ae734d5466f0b8c89fc0d331af3b8286924e40d0b9faf49d8bd85a5c9fa6e162ab898318a29d2ac928bebd85acc89845d0e169db3eaa67))
(k 6 9 0x58c3c1629ad0e1e55859962931433511a166915e94724d35589ee97171222f5a24a443d1345956b1988a92ac55ac59eff16250859af4b126258a845c8b94b85f50e628da58cf0b358c9eab0b))))
(br 61
(br 126
(k 7 10 0xca1928b26cea3258aa90ea648b30b392be480c457a3251162a441f2c564a8416345143358b8a12c5fe5362229b1164a342457a53535588b17f9070ff58b4e5221e4b6aab123e8d95355a5a910ba3a85d48a85f21530135c91122548a98dd562295)
(br 136
(k 8 15 0x83244d713b2775541a02a9057a4c1963a9b07f26cd332a5d0211d3fa9d1244c1fc978ea9d01469525551309b22c9522bd0c9549251670548b344fcb34d88ea9d2e4055223aa944849101326969da5c89abc45aad1a192a914b26acd22c52761a67d226262c43152e81224225528d4182064a89a5dae1264b98a810b34d9528980ad458aaa2c55214b9c93baaac52e0c5458fe5a9531b1525a854d9e5a82cec2056a224692a4b396c4c2056a54d56021565a963551664596b1b18a554975882dc9c328d2975acedae0b65988b2d0549634d9dc1454d552225c7f156910fe12e4598d621fd6653d3318d2929e99c1482aab3b5488c98a8b2444899aa955dad9295)
(k 7 11 0x54ad499a76952aa16b0f16250923559dc74256522544957a669275aa6c4aaa4c58d92d17a6696a9b16a1bc5d3252aa931676f915224c1752548dacc99989cd7c12b4593868975591224ab25522b2a9234959cd4e361a2a912aa10d724536254916293946891255526f136284b13451a9318a4ab267705)))
(k 7 11 0x9b131156cf7f89d1f44ba362333135988cf2ae222adf31319e262a9284878b12865a9d21eaa9272f65a917cc6c14593a52c9af9471494e94551d4948c9ca18bd9289162ce42f522589429716132686a387531692a9969351623a97a344a146cb4468a1a488d41c9c5ec96ab0b)))))))
(br 107
(br 141
(br 130
(k 8 13 0x9d254c734468a1e445066489b37ac44e92a62aac28cfa419364454f1bd2f3b87d4aad42656a0ee80aacf62ad2227c953454e10a6f4bc9a8de88993550a722e6e29cde1dc6f55dac53946d1ada244bd2a49c5a98c47d576b345322f4911068cac4d1122689745655641c450ab30ba28c9f64845a749b17a42a7cdf070b5274f62d495518952346f0b52e6b2ab42b3c5c906324bd48848a6c4fae51a27c831bc1bd0e3253f0b0914a89f29cde5b56a2d49d345073513ea889f88a36de136b523220d929d08388a34a212a5a89f28d1b5111a4189f648a9ab69f13e9d37c9e02c1)
(k 8 12 0x41d0a27d828d099448992f45ea7d662648567aac4658241ccf136c15893752d322a24cacd0726ecf0fec15ead47e9072cd3260b24314bd4f99e1523066a9d3144d4c59899e2a60e60a361e26c9f20260c9c90a628524298aa4989134c82f4de9b27d834b29618a9926d0a2642768b4288326d335154c3d6a182a713553a249899449cf632ad43d91283b15931d18229d8a21454b15060de2f53e892cc22d52cf0895e94f4a98a22d9f2d17a4298b195582a67a13460d569e40439a4f2d44a544a9225488955b15921947b19e0de2559e7b939532d1065cc644c44cacccf304ca2cccf0fec15ecdd6b11))
(br 131
(br 133
(k 7 11 0x94a22a92e42ab114a52ab124258a224faf427cbd25e9988ad416b29a788d2d59e1625a9bc5a97a9fa38850855e98a970a925ce2b597c644d8b1a4d3e16249a54ada7d39378971622ccb94ba4c4e96a12a9724c9b589be5e13e930c7589594e5726f9dc144a952314952c40e34f27ad52e2556612e95132306929dad53ec90b50ee4aac4a9a789d2a42c4de931fa12ab131a5c4296a2f51154a2e5ed3)
(k 8 12 0x87a6cb506f4d89b879531536b69992f912e2d552628974d8bd0b94399e5ead49b8c8315525aa2c8fa5e9b69c445ac4da34b5ad4c912e4981c67ea9458c11c536d38e84d92e6296b19136d388c0c5e8389bd2a1942c4e29513e37b162209f3152e27e4e54c456a2a4548a95aa2c3149554be45498a0e2a922c45a056b1d8789d24e445529524e54ad423a8754b15921a21ed2a278c69705a9c52e6f0e29f0959c893588832e5a2304b124ea212eb52c44b9464fc9e228d0970e2b527e2222238ad4bd89738ac44e57a4ab04de9b1724456a5181c622b94bb160b3b))
(br 81
(br 157
(k 7 11 0x12a2358b11032b16223e427d8b1196aac8e8cf11625cf72d88ad4234ba4990212b5512b2d7c8409524fad43e50a448899689f46b1622d30654e8d349c9ccd4b544832ce417ce23d8653fc452a1c5391125848996c449bbe58ac9111329366889f1a2499932f23e2ac93a06c5ad85cb4e7f11448c94449e888aad129f18ad14b9257c844b24b51a28d0e225cf63fa558305)
(k 8 15 0x4be22d32227cb2433cff18a8c87f99f3754c456a6482d622891fef969a2c888254ca97679110c5288ead312eb57fa6c4bd122d4c525418a4ada53f1a75b8f93e898884a8c9629944488912a7769a7df267895224254c57c9ac32498cb4f94a9115a8893e58a777faac4e5114691d3fc3fe6f115a84492a62ce44592a62c459215f27eb667c9c2bf5b16a6291146dacb64bcfc4d911ad9833782c0c0f67f99f115a888c7c629faff6481dcd13f5f35f3fda6097a9c4431592f90953b92e9c8f97ebfc4a4f925b114ab3d5713))
(br 96
(br 90
(k 7 12 0x64c14ff10e4fc2c254699ad0b439191dd3e4ec1d8fb0b4b840a1687264235729f27649c5ccdc9b9f616972764de169b29dac4e85e9670b4b837ced0b13ba7a7f1107d2147799bfd366723e7fa262542567ed30b6b3119234fa9724a9b8189d25432a5c2f4de1be0a17ad388a6e767b05b34e9612ad325c9f9d8224c69706718d2eb327e1627c80a2234d0f7fccc4060a34e233b0b3338bd3ec2d372f)
(k 8 14 0x1371d12af90ca4a832ac432af44bc7ba5a769d9a8650cabd1f2957e8650ff5e8bd97ccd369704aa6d628d12f08597af63a8884daf45893e4da360626ab10651f52ebd85c644440a36b4e92af95388c90e7d1f29b11349cff3d89b97a55620ee32a543d895b5a5e9b09bb589b97a7d7ad309d8ca224659aa9d3a4a488ced0b13ba7927539667b0b385cbd2ac90de4f87b8f9291ec4da4e5e11a6709f24d1a14e6b11b1fb5d2c9fa6c6785aea3358f88d25cd39f9ee0626c24d2a06f328e2bd25536b1026e22654291224c2a9ec4d9a72f4a823a36dacde64c9d3aa70d34a91ab99d82353e648d149cdc3f8de2334d51432567399bdac4d966671724b9364f96612a5cca4d149cbe1705))
(br 126
(k 8 14 0x88cbc599113fd52444ff4d99c27e7b88c4c2a4b92f4950655eb16227ccec254c58889d5997219d7b0b12f33e1644dfe1c4988e29d255f20ca8d25e3da544cb1622ab1369d8bd1172944dfe0959685e984cb3b266a5acc196c298aa44ed3626248a74bd3292a4c58aab7cc3c12ebd3142e4bd4b897acd568588c643fcc5558232ab42c45720775593626cb988a16975e93325b3b0e262aac3464a2565abd7cb4c1ed4e2a47d29d3a10b3ba5c20d029d1024c922a710b4b8677caa58ac9)
(br 136
(br 61
(k 7 10 0x1925895b26d6a6f16acf1623151912582d6d6a2d5a73f27e9396a4684b9573f969a71313f4d99225c4fd7a9b5a84aa5c29e4da5d2ab113f2b72f33d2a62aac9383898a6525e9b4bad65a2144aa5cc712e1229b3451a1944ba6d2ab108b8f8d33148b2c33f97aac47d2f0e33f4d8ab44ad60b3b)
(k 8 13 0x2252ec5116548a962b2420ca63167a0ce8322cca40c2f52e818fd1219d36b52762b665858a913b22e5eab4a8a72ac9d89f858731dd5697628cf24f2f15333276458ff55c4c7f99e97c2d6b2d08b4492e4dc9781c149787ca7e6522685d557a26c97a247c844e7eff33a5e656286293697468a8c2c27c85a5c7f6b0ca2257a26c8b7f99d2f5a8ab156651124d89b25ccabd27a4d9a28d13e4dad44489b1f4b925e893e57b556984da1c4b966bd1129892f59aac4dc0c9ca629994d9ba5f0b8c8adcdc34ed73f12e4fe4e15645a2418c5326e7e45a5e3e24f3f33856cdb270dad397cee0a85))
(k 7 10 0x8e93b42e5a9721642e5a328a94b52a42cf962aac5587b8189785c1499a069d931404a5a1e9b8e8acc0e0a27ccf85ad44d4c52361e1ff2d5591d0894dbfd6a22c6b6482063aab23ab51270524e5493f27c9fa2d8ac99d85eb1496aac484b14bc1494a423fe62b50ee449299888b262b559b26172f)))))))
(br 89
(br 100
(br 98
(k 7 11 0x4594e3fa549110e2453e12297858f70711642eb219d4b2c2a7c6c45c443a95e4fc2d22fd047d0738a7c20c5b8da9d22b71524592f5589722d2f122b7a58918d899cbd0709f9b901a5a1f1b8e881a37214048da460a27c98aa4970ca296655ba443f63e254a19745b9967e8b8885f29e97a0e4f24413c914badc48a7e1699)
(k 8 17 0x3e8caa920a911222451d09138c163625e1707111388ca11742d2e75588655090f10b389d44450e3f87f43cce6548bf40da7d195264b849d01444e30511182961aa91f45995521612e849c2694f2f2ed8446d2fada0ea7a4f392b7113e9432371f24e88d3c85c1ce30529289912389d44591f43e361fc838599522b70a952e5e22e7e2a48b8f94e464a963853e074b3f81c5225484f9c60b1b13f0b839351cd0b10b63a2c9890f53885cc58ea94c87f232a1a5e31c7f3dd6c4b93e053c4cda38cf48bd3e6a9391721e4fd0e323fd2c9aa4e1f213e1e8727d2229c49e7a83a329f399394c47cd15273fc6c20d3e1c44098d2e4a47cc9cff0b60a5422c7f4a8859c60e1ec40666a19c4a941c38a86939531115e135a5a4eaf32c6c1166557c2d32264578fe0cb432dd2c4c92a7b10f44aac1f3273fc6c4b93e3fc2d82b5))
(br 90
(br 136
(k 7 11 0x34a1441e7e67a646789d579ec40865348693dd54214ca3e87b448429947b408c11ec1fe6e671c57a0a6a7a3e97a5caf17a152858fccb374cc745e88710e632964bc7c46cc6af33d3247c51d9e8faac8f88fa24fe2648957d2cf7011324650a81919858851c4aca3a99a5842e6e7d0859ba96559c57a9f)
(k 8 13 0x3e4830be3f99f1d20a7c8615e8632a59e17a9524c813fc3c1519a9c57a9f21e8b850a2747405f240559828ab26c7b2036b13713203038e91d8584da7d0f25290c7452e6a82a3b0123a80c0c4fc2e5e296af33c57c7449d5e4dd9f0123a1c57a9f0af15e61a58c518d0a33d530f8da644589f51c51d370f7ca0a10a38c760621e8110b474151d8d8bd204a39378ea648e9471271d4b99e2f4932053e8585c1c8e838c2c2ac9d38c757a2543f9374fa1e9b42c5793f277c8651126913e8e91b0ce9b8783da260299137514e280a1e8eaf66a2323fd2c49d5e4f8ff1b042a7d0f7c90f27e0a9b0f92f53e264bd8ec2d2627d0f13f0b10f32be43d8715ec7502c1))
(br 130
(br 91
(k 7 12 0x564b949c3dc741ee3a5c9d5010a5c744da97270f73f1363dd3c9e8fa448e8acae6370f11d428da3a8fa15b42d631d32a5c25d121214063a974c89913685a5d22c511226d220e253e4a918583aaa4ad916b1244afc6c1956248c2d06cd)
(br 136
(k 7 10 0x4da449f1164dc044fc4dcbd224bd3f03069628e25c99a1fc3d8a98dc7c459335564a66cbd2256ccf0f68dc7e020c14492238974669a462a653eab1073187b549352a51924b274e88527e679ed9a122669ed8a2bcbf9454cd354f6ef1f177aad3e3683)
(k 8 14 0x2b30f27c8321e2551941ac49b843dad532a63e335069123e8786767a84d1106564834888799e4fab26326e3a88748dad421429f6897468a4c489a22bc9f9396b8e89f99c914749f818b5d3d59476164750127280cd485a4e5e20d5121eb1244a1344404abb59a25d24e36992d649cd15ac68a0c27485419a2938d91d2449f24c27f1d2e8852e47149a5ca1a7e588cf1269f42a0e170707f0ff394888f95727808c71fc978e88321e41db485a368ba0250d0b2c47ba7a447c8974f94341a03450d231c7f4887f27e4e4051b0baa1a2a741a5368590f27c19ce29140556bd9a84651b42d0625d429d10b41a5526c1)))
(br 85
(k 8 14 0x4faf4194fe314bd2853e67c742853e67be451d1318a21ca740d3e3a4e5370ca54d43357cc3cada9f1919e8791226b0f328f942c586373596863cb467aa52a4bc8e9f29f2370f4b58a9921628440c963a7c8f9226aa8cb0f237192866a19d0126a9f1362aa711966b0f22e8e92f46e1f195eb044653546ca9c4e2e1358d89ea6b5389c3df20bd2e9026517a7785bf45e82264a1fc611446714b388f930a7d7b55428cf4052a5ad2f1fc1128528a7d8a2a4c512242cc533cbc46d0b304b1339fccf32819cfe2465e6797a669941ed019787b20d9e4fa5427299338673f901978994fb165a2f4cd25e4bc2f4e25cd3cce5440febd38b352229f1b418bd3353e8505c94e853388541853a153ec5133979338f9064fa563311)
(br 80
(k 7 12 0x2370f1062dceb0b0adcbc7b13ab7a58d119b0f8d8994644ccde173503da0499679371fa60a0e5ba0c9108540a7c2560e7e9195b9d6172914e678a733e1e29ccf10f67c6c8cc2e0e608b11742e65e839d44d8c1898758dc3d6e43c43e364de170766c749a8fd23eb70cf839833720e7e83dcd58210acf8dc3d3a21e85b044f93587bf4988a72bccf1530fa7c6c51e3627ccf85c1d2af9)
(br 75
(k 8 12 0x978a1c3df2fd26a0caf97e8bd17b1d8cb043153212a5eb0497a16331108898a9196862c4462c7632b71f225efd2897a41c7cbf4297314e91d62adcca41c2658b1116243df244d174be2219d7afd0ea2791132ade5a3f42c56f1d171418872f63b118ca2c07d8caf58205f3ac656e50cfd41c628cab716f2d7c894a44bd17a2f63a4a4bd48c66229b12f328655e84fc458a2647527265244bd7e8c51d491139163552f9956e254589d420e2220c952aacd589943892a62a4451d11a2af60e2d69b91dadcfd2f25219d7b4f1114a911668bd4a4978bd4a69f114748897a9f42c1c4f96b8e9114a52a4757ac113f53e3a1c4ea4a5116691162ade330b)
(k 7 10 0xfd41c54adc3e5fa3f54360832be47cb348e9f2c55bd2c58a9e334c58e885254aaa244e90a4ac1c4298a2666ad1135afa2e31495b4862c5c871fa99308cd4744a98b394b44394f35a9995f31b095608fd58a522de3a2449aa748f93e850f69513e338af3d96ec58893753c31895aa971a9c7e3629e4fc4442c1c5893e2042fac52ac112262ade1719)))))))
(br 104
(br 130
(k 8 13 0x46cc1069af5824f899304a38086f4043786f5ea7e3613ebd146404b95b8a31fe488919da7d828d35c7c3f8c1378f928c5c97ac10b946adc6082fd3cff5ba0eaa2f4991f2b717250d371251fe71a1b4c8d9bd7ac14f91b0f9a1adc5c97ac1878a90915bb34609a64baf4518975b8b712eb960a36029b16e1f2858d98229ab746c4ed07111f260af47c858a0d6ecdaa891132bd33416f3316f3b1525cc6e9a8d8092f18a4299a7cadc6690b1b11242b061ea714e5486f2dd9a2bc2795e9321628c46a9c94aa6766f0a746adc4392e0f6a9276a3378c557d8d225c497adc10b5f2dd1a2dd062a74537937acc6c2a2a6a34b79382346f48cdeb30b0b76685c9bc94a4c6b0debdb1ced3e4cc50eb31b060a3410a4b9c51ab794cee1f07)
(br 105
(k 7 11 0x22653be4b920e284ee538a15550629e1eb122e1ec97106c19a89f14e8388a344e48ca05820a740b044298f079489b1fe8328c43c1d6221687c1c4fa8c48936304a39da9df22ab3f10a3dbfc2363f0113b53a7e229d09da85f24049f29628e768d13e34aa622c509712f07588f9444c14d90b26c9122e7cc054608d15b2d6ada97377fa228560a6d3ebd)
(k 8 13 0x6290a3153260c2cff139519356091b2369928d8af908fa7c89ce62e495353161626b397c89d0f94e8449149b5ec944893b29c53be6022c4f926a4ed6311222cd419949c97a0a74ca0c668839dc0483a7e22c54bcb4608b71ec488bd4fb04cf4d8c527caf9ed4e0bd4fc442e50a62c2e0e0f667983354a5424444fc1ca71fe17a85316229b4b9173fc5b8b719ab12160e60c2c6683d9549a907aa9953a14e85a528bd3c3054e9f3fd0a2a4971ed8b1141c648988d20c54cee0e0c52356e306873b050a648d3066b1b8b894a9c60a6c14246cd58210a29c8322c9b46cd5fb137f831677070fd429351fa8531676a70c55ba6c8994e588b716eaa8a79ac6d9a237354e8b716f1b62a0c6093514e857e90714f1b236b762a85f30f)))
(br 98
(br 131
(br 100
(k 7 12 0x2644c8e2951a612a2fb4cf62226b9d85f8daa44bcb5388f912311123054a87b9d96d34c9185a5c858812169da44d60d699262715aa7c358a327685a5c858d69f3883da74a325cbeb72228d887a5a7156c244d7379d89f18c51905389de16af20a88a3a415033d849d0eac9230527298a6f1d8d888a543993e4c93a4a96144436cc552872228d15f3989f254b6474d69111d7ca0676a7)
(k 8 14 0x4ed2f2d2770f21ed301d491206329734d7a12f2d34dab0b053ce426eb253a7d421bda61033b46e1ef910b0c62eab9acf399fced221325ec2c2fced3e15e53a445ea7c27c134f691adad627c668815ba4616978c96a17a1bd0e26d4e9169c445791b2725f4f9362bcca1bd2227c6b46d4e42d1b5a82f67e5f0754dae45acde5ad2ea70859b9371724f9465b9bc9894d88902979fc2e3213f4f88d3185bd7517310a7469433914f5108129c6e1e2a48b13fafa6c26d02a70b91c45193a5497c17eb629a5e7f0b69c7434d522a52e5389729e1e2433f2bc4fe171d244246a29094242d2e9fac96b23a0915ccfe730b11da883da85599ccecde0e248a2c44853a34e2508971bd229f5b837cec9785793763998b9ace6f12e3795f639da44379360df399da7e2305))
(br 137
(br 124
(k 8 13 0x11d40446e3a8523a0ff1b80a648eadc1444c9466513301889aa0813f8d528cde659c8872148ec456a14e57c6c5794ed550cdc29ca33284394e5197d424e41eca39fc463a142d580b4c2d50e5388729d0a2729ea85317e89aaac9ea9c2a4a72bc8b98a85aa09941c6c2029932a2c28a6c35936a15bc3c4590e21caf1024450e9d1fa88a5c6aa547e9aa5ba2e9e142b710950bf44c5424ab5452d3a4ac467a28cd51394e9464badd12c9)
(k 8 13 0x11109188cb46aa22142d513643c463ad31fe2dca788b246489b6a819e72ab1525596e53b26226d16e7e8a96a8b71525f8885a9a71122e69b54355a71d1ab0f0b73694e22c45d0e2bd16a92fb267a46d250992de7292c74559a67fb544743daacd39f8ab7fc45373119217a64c2c6999243d6f1d9c85ec2cb49371d928a79fe85b25fa3246491d324be52d073d080ad4c9a593f3244087b2ace264a034f9694c22e024dc9bc75012454e16e5aa048ea5a9941994809221ecb740880cb57a9b88a5c9ba728797a46c859feb764887adc87c943f95e87c6e3a32571069ce50f5496ea11522acfe5bcc5aa0ffa583dd2e3ab517a55cb43fb4c5a92e5b8ab57b262289))
(br 83
(br 124
(k 7 11 0x9b1921471d23b0523ad3102414f6c9ad8fd13a99354222679ba1e85558d343c2de03054dccc27d422866e3561e11f80a8cd582893a1efd08794d2ad513a5492aa364cec26d3e53d421067147441c04a182840d3c43902429945b9029b8781a48321d3a6513a4ad3d931b)
(k 8 12 0x10f42b549b84451b42a7e32276d587a3426c2166b3b6a842a7e22d30952068d9d84a9fc54a1e36c922243c88b4daa355921030f4145589169c4425ed34d887a1556d514248a226a96ec99f9b480855907110a988c763253d5910681cfc1851a4853250c744d8ef018284a88fa5f61a594c819dc4692b19152818ee444ff31cc41bd522a6764651181cfd927b08e8eeab97848a03052b68c9360df059dc7497a869db2546235191a625f5b2b6a6dae331d2968c8ab3bb241ee9611aa34d86526e76631194ec832467234c2aeb619c91b5c663a17c9164cfe2220464aac2acca244814dccc205921949b31841923394750f3267f3b6a8bd13b87b5406f26481a7a033b9695b8cc441fe889de6622e819db25fa97))
(br 77
(br 91
(k 6 9 0x3e51151d1d040a5daa1029788cb44890227cb910e8388a3b1905cc44a19c8a18e86d27d223e6030508147e3a829f30f)
(k 8 14 0x4148ca5cd31068091d4063eab08d8ea02b513743e3a21eab2d44fa1ea17c8a1a7c4f8ca4689f5acdc7fa5e21cbd4fa3e27c671fe2d48d4fdac98cbe6ed317a19d0e2e4ab2f52e2253f1988a1419d0f7f84b57a972ac5c97ad38888dc3df2fd0f9415522a481a367f5583d90f8d90197c74809018dbe4ff23a80850df2ff4fc456a991423e4889f3010f99bc756a444809fcff1397c9be0a27f1d3fc4fd0f113e5a615246c751103aaa63a48c143abe41d642476222548d8083b8eaff20a236226f48af52ea30653f898a149797865234ce13e8925e97156f912eff5084454754aac7ea7e9ca5e5a47c9f23a488a38085091248c76d614697a4606246166f12e4e67f110918e831a5e02ff8287f1227c91f8889717e5f39093be69e8f8a19ddff0103acfd2f1d033cde5e0ea414daa9a1a7da6d5))
(k 8 15 0x1dc27d0a2accf1126a4449f3e50b1b054a268653c8294232be45593e898db54192fd16a64a647ca8d1623a88c6425d5257848a5c37d6d47052d41aa7ea5d521229712f5b5195ec90adb551154b4cf6354889ec23285889113e5fa5344953244d6e5e2231d2227ec0422e22265fac93d880c74c94445a9018287b25d934d23b3f1fe88a02444fd64be43791d4e5019a90127e223e49727288a25935b51ccc97905272c9518c920b3f6ac0d5616b111222ae030513e809424056af98d82d53e4c93b6a8d5152c93fc69a33113e5fb430a5c456a475521aa6d1111ea331d222b54b88c98c41676d5276fd579ec195f2284973d88ea0a88a24f945844696c941676b7232464c94490124489828888579ed925be043253a4f943591324f952a79a4278cacd7cc6d071f)))))
(br 92
(br 131
(br 130
(k 8 14 0x43c87ccc87808d4b9bd236319e97ce45bc3e669b1458ea1e4749f0e30f08ea1f6b564e26f21eb7136255265bb06520c194a4c26e4e6f122b79c84ace6233b2be33e4e0df1d09ba4c3ed61374e5526f2342be939bf02911162a58e4686f18d0a6aa86b21bd391714e6be9f43d6f1b0a32c458a0da65e83066e9d89cca69e6f2b2cf1065b8714b858a5cee1a6870ba972dcbe13a4b9528d354a12c4c137cfe3a0ee27a4d592dca494994ab224f451833f8e88d256726f48860a529312246d64378609bc379369146add3f0b)
(k 8 12 0x4aa34b52f421536d32069093b969a6425594ee1e1072d34c509065bc3ca389f81a5a69a6ca384bd1e5a0974695293116b787cee52d524e33e3615242c6daa354429ab1b8788d136508bd4ba1632204752522a43aa6e1f3b21f1b5a817e7e2065e9b69c74276d513eb59684d8bd4b90685106950e221c9f4dad6320919799e9b69c441d51d488916a85b67e67c748ea229f5a8589aa8306f6aa44254b58897a9f9685e9d42f52e4e52960a543b8a2af4be508de17a914b9068509f8881d5533f8ead63211a8c9bc2548d3789511a85418bd4a5592dceb390ee116cf9b8af9428ca1437ad44b942d59fc75a70b))
(br 77
(br 106
(k 8 12 0x444679828e8cf88dac3f9114f86f2229f6099f1b0cf25cc64fa072f12e21442db59e33dfea10c113f31b6875216a1a27317f84b9bc2032fb69fc1c46d8ea024f222235829f10127e861d43ad365effa5ad48892104f9226d55c467e13eab42cb8bfe622a59e07fd0cb736a0c388b74bcda914bcb40de9120c9f4fe2249e0220d1d2444689534c052e10b1b09cbfd1a9f10637a558211a215064bd0c4455242c6d9f050ce2866d33eb2b58a1b3cc10de9123f01828a327f6b8e848a3b3f083a1b3e220eb1340c8fd0c518ce4068697101a1b3dfe40c6092e1bcdb550ce33ceb39067a4d0a305023a843aa49127e8136c765ed3)
(k 8 14 0xb712ebd12a11942bf57aff04a96a0857f8de915ea5d4621e855b88c9a69513e2d5554e499a270f7fa35820d34a88546b059f2917a3a8cf23660a348caf50a28c296514fb056b1d17a4689717a47c8eaaaff4bd1ad31822f5a6558246663497a674b860a3507194292d12e4f8c141c652a3049f12e34c971dc7fa7d828d5ac4467848a5ccf888d32024a8855ea5d460671bd1a975b8488d29d25409ec71233749833a374f47c80cbc9f88853e664753981cbdfe1ac6727d6e1229f2224e5fe77a1a358305))
(br 83
(k 7 10 0x444146975ec9452c3b883aac451d699173fc8e97b3d2261e4a5114744baf632851462024fadc4f90127e6641c4512464449069f60c14879a64b8d325d025e8d325c9d9568d3690f34c9d9569712e6993ec19e8415831b29625d56d33b9054ec8b8a9468c14051182c6c47480cbed641469cbeb24b425a6d4fc9cd388aad12d5)
(br 137
(k 8 13 0x1aac133c7f96e8ea22444b74b99e608cf6aa0c8896e1a711608ab6788dc744292a3056b1119ed541cf46097a8e842b4c69ad6221fc50956cf6a888a5c46a222d63a2adaac10d5968d569b3e9e5305197aab2d42d60227506d388834eb3311a71109c9fda6a31a6678feab6aa243f5422f556216bd30498a2e2f616fd067af48d42c45a6055b04a37f8a369c456a2ac34d5689088b4d56c11a634d4223a21672d355b3daa77)
(k 8 12 0x8590b7fa5ccf23a889131b069a056a2ac4fc2e522d62209f85a36932771182b04698cf8590b22686244a91527f27e36d52225b8156d54152269cf45195650d3f1960855846c153ec103f9a72f558ab2353ed50d54f96a69a8c414d569add123fc11958a5d0b1104491b054653ec113e2a49f44b541194fb06231b097428898293d13e896aadd0611255855c452e8da1441636d50ff559a617a9f4052ea30ff5089511b05354b54f9055185ac45058d834d02b525e8da34d555b04ef1f)))))
(br 106
(k 8 14 0x34c69b069612b050a325d2ac90c97c99677610d3a5a3613f6b1927c98c48906648649b53f559da242bf3313f3b82a6c1124ab060a6490f9d9a62ac9b1368896e52d9287cec5b85bbe4244dac18289531d931b2669db4eaa46c60b24d37ed3cb58b5aac9b9992f136938ec4d91297819e4ec13e6d69f12f609f225d2744936639d89d99b510c18289166a6c0de630da9f6089f18c9b7cc9e37370a1235610f99da373d26225d824ed1b7c9943da768da261e2375318216d129f1dc3b93e9b11b6b0c125e7a3fd1b2225bced1225d36638283d9943da2490a4e2348792e95298f9329133b29a989313067a28c7f1cccd44c6d9245c255820da9f44cec4393e9b69d0c879a6225421b59210f44aaca11224492ad30ee4c927449274ab25822367f24ea10915b9399ac3cd30af93b25f313)
(k 8 15 0x19226cc73da746988964b042aa96a965326ca11320c68eb258234d6e8911a698896484ec89d2d12c9609553a5ecd48e8d34b6222852d276d37c91166844aad7b252221fa8d47431ccd559a71123633622c99889ab24324d363c443fe1ebd6093b50c69c44879931b13b69c949ba1e18e5b3527655af43256ecd7c9945ea6a6999228c49d92c17f83f662ab29a4de624d52760b26222648799269b044ed9269a8c5087f334a7a8b272a5931b7ca5416e3b2ac5494f05322676c951932950f612a7b298c74d89f0a32de3e5153ba198d129da68a1a8cb726e47cde4c8912869d5bc6df25544d93b3fe86630833883f906719e88d9572744a7c8d88fb4e96c71271fe137339a9a51d4e9270c73b3fd1d44af449e36324af9d89b99834c97a1a3f3b127379931b26e8a1a650cc65d48a558305)))))))))
(br 128
(br 106
(br 95
(br 129
(br 145
(br 170
(k 7 13 0xd64593d4d944628275128b0289653a62a6d6f4d0509d4c52d63a57435ad51a2844dadd9a28cbdaee9b06951a547d848a34c535a7c31507ab8b7b3abe8b4e81ad3e4dad4db3b07125d6a51869c74cd1168d50b3c49c3fa6e360da912742c935678da8d3388d51aac4d9079d84dc1d359393926d2713e41d36d3122c54d6b227462a8c38a7c44aac20489ae9414d55f2ca6e3abd)
(k 8 13 0x558bd519ad1f17a2f5223252a4f51afb0915667a668175a68b8ea840a24696afb4f93d474cd08d9d99a2663a8b5089396e2658b1d0c5a6a349aa4e5358abd5186b3ec9ea34c5558cd2829d0fb47d1a6998b4d0893153a4c94950c7423e8d4c99e3ed1f5ecd40a29d2acb21c49d116d3509277dcf4436b2b2a090913662d657a26cb7668695645196f09a68ac8fb84a7446d344088d62851d6df68faf66a1465917266ab2a109993bee7a26cbd23e89156315469908fa2682225929d09d9cd0234d16a18e934316760d39dd753a26cb76688d26cb734cc5a6836d741466b4ca2e55a74629a6275234d9a85bac62ae4e5926a4d91b93ab266a8466a6aafa4efb9e869a6a15727b39ac3796e22da65753633e6aa12662ae6b1f14228d324eb163a79))
(k 8 12 0xc90fb51cd445adc3ed465ba5c938fb9ab3c9985eb148bbed2e24ebd1362dcaaa6cc592cee0e4d52767c4418d3e2ab35519362775508b8b88b64d056e26cb7a694b0a1338c55193547d6f5b0b7afa6d2e0aaa7e3624cb720537270d66285ba2c9f2c85bd545b8975a57d5e5035f4dcee0e1359d9ac4d5122aca348d5424da655e6aa167c744d426e0f3b18a5bc5e4a45c509933b0c54f676275a65ecde422ac519ac2e95f137074ea844d5374e97ac593857d375509b92a8428aa6cdd3ac58d86296f3904ec9e83251362a6a355cd63ef9))
(br 124
(k 8 13 0x92c5c62850cd4d3316424d45920ea10792053a5e93ec5938c50a1314f3471a662c4428d8a93b262e27ca892593c1c3697a7b04fc9d3a5ea8e3f3b1315a932091155425d9e822d8b391a6628c5a5c94519321e557351561169150a633d4e89113da89a64f64e6b2a31f095266725664ac511226cd348d557a2449d24e45d6f3d66c8c4d98a13c9cadc1b469206722549f22c811e4e6c5142988811e58a315418296718a9f45e4b274e84a93248925939371f137551164a88b1fd32c55e94509f489314eadc8f85ad56629b66c6c0d240ce58a54c9b52e6222426cc6a1102c59384889b4492b316684ab3448af44a83351649d4b31a24714ecc42968b6989d4d86393a867a2845a9326d03f906ab2793945939157272d74b31a766b13)
(br 94
(br 125
(k 6 8 0x22f2724f2504c922fda0866d448dc9e7b2312e678cf25e2e2b22829d84d7434a12970e24ec9e4735)
(br 98
(k 6 12 0x12a1ed1a46d325583baac95578950ee99518730e64da04a9a2e7f4e834d644c93530c251d4586b22c7ea267b07329a7c2a8c228a8d23231225791707032d6c9b9988e92355122fd918812467697)
(k 8 12 0xf73519e1ee0f272771d146255fa27a8ec9c8ecd5572308394991cf64e7ec6c49c9ac767633d078993948493d4e3650539036ae673211463d9163f4a0c9d575307b28e26244892063b359193926cfd14182a23271271467b2aea7232764ee4e1224e95727a9c746789191840c8e3b352cd5433c1ee6b1715593c1e7613eaaa245664288c1e6652483d7c9bd45350ab44d9c1a4fe1a47b1fd325351a4d2421a6734e6925bd379a846d448ea7b27146d30d21fc8d4ea3b35b3dac50428d1a4ecd6b6fd1278e8d32669cbf4338f64754683c9ea60d28d1368123a41e4e712e642244892066b55919ac698e646cfe1faaa9ed2e54d17236ff11a9dcd69a06b2ac269ecfe4dd440693d9369751b4c9cbf4468eeab94654c7712f1d06d186aa913dcd6461a693d04aecee0f1f)))
(br 139
(k 8 15 0x2ac9ca8c13d349ff813350991a742d5324e8895b939519ac1722ca369a48d139acc4558a34888d2623f646a34c93a2dd2ec519e91a363d891a8c7ea261748d3f6b67b9aa8446c98bed1a4894b12e67cec98c6c4499e4bbee8a0da449f71b12723512a35584492e6312327146ab83bc9e368d0a34bb1491861335124badeb69f296286b628df628c9d314a13ec508f74b142cd268a30f62e509aea4e2859b2313e518cd50b3c509357da5cf224ea31f69ac8ccf89a04ab8f61fe6318a9a9e4c9a68d34c41eda6a124e69bee7a263452268893519f21326af5d142325f6326633d18a18e621ee3e28df74d469312626d0fb519a64c4fb93a24974e850a3e2adf7510fb3dc9d9a1357da5c7db3c426829c9571eca39a9279ec8dfa95)
(k 8 14 0x13b3ecd393d6cad91d47e767da5c9dcc4cf08dac99234d570e62d146959d8fb0c28ead63cd6c954c95b2559e12253109468714e99ca355c8c3c8972684da768ead4da2b655c8c34d073125d3a46c9dc1409782bfcd3ad93128d5723468751cc4b9345c9b44c5093092e173393f95534cd2262849ed5626f2315dacccc91cee0a4cc33d31a2c6c2375f98c4c284c24bd6dfe8d028c8d07278ff34ce63fcd34ba751615b536aa7b19f1315f26cc5a699f1b1094693a4c67a2e44eecf0911a1659331a6c8c25d72a28da4ec152b21)))))
(br 83
(br 124
(k 8 13 0x113afb249ac3c2252782c8c49d331332344da607d90a3f3319a93c8e0a9b29e17a4e9ee3e27d1f918448f6334ff6b89aac8784eb14aeaa27f8f90f12e41d3a4dc7c76284c916cab156649fc3693ad326c9e34c8799262a962e10764abc50a0a53493a74cd64c7c4f6421fd358fa2f0f3192707f6493d224b64dd0c66912415371f0c549d4213b2764c1d3f3b026d56649b69a2ad7a145416a7070b74493739156648a1929395054582c9d3a2ac44b241bd224ec159b1b)
(br 99
(k 8 12 0x3fd174d448d32fd18291860ccc8f99b234dc1448cb63f636a104cd0e4614d91a2f4311789cd46089991bf69650c9ebf47eb3636c9044c7e4623f232d7139a91f46c9ac4c8fc8ccd4d84d63f237eaac9891b47e0a4c66a0e257cff311351fe6265066c95313f94b9aa262e4d49b0264cb394f6befd23e12a4ed7428ab339051988899ca7acdaf9fe46fb09d474192897dc5e622670526689c747dc5d8283847d329b2ae46d3)
(br 94
(k 7 12 0x10726c49e0f1b1362758a93c8c22ecd449212429399b05838af26d0727a2865b5789b4e93c44a7a45c7b578a1cf5466114344a0e44e2ea49432bf139eb36468d0fd9183ed0c329ec9b28647dfb23a596721f531238bbf4639da5c25e6f4d69a1c44d6aa896087f2544f8cd3fa2626e3e8d2aa545358fa2646ab22e4bc1be4e9d12f44b364647c4d4c67ecbd2e11793cf582fb)
(k 8 14 0x4dccc92937431279b816cc28926e3f3b13227aa127ac90893fa367642426dfb1f55c8c296939b6624450f47d275293949c7391bec304a541d422849e94f50e9a4ba0e8d879a61dd075348dbfd9213d1dc9b46a64ab9184e9a418e0e7d828554db23192a512a254dac12469ea0e9d4fc844ed4326afb4489d13a13a36cc592fb608a194d3d142c17e88d2849e912c90e63f8a1234cefb5289714da1a94234fe1924f51a329fc196771f7e8a5cd4a5cf6272307f4487f898194ff2327a93a8a977e8fd5343f69a2353b3d52bed020c944cec828893049764d0ca19424685b1eca127a8d9191f55846e9ea1d343fcf592a509acec8dd3e1e6993b2771f91bf457946509924eda655c4c669fa29627e6a2447b28e3f853b84d662899b449d929d26252a342354a64b35123252f26a4d6630f1126094a9f9ebed2b17))))
(br 98
(k 8 13 0x1172ad2a48cab4f8b72adf2294ab3e4ca831314e516818a35e9f240c5589d9abe69f1304aa94fe4453529aa506552a052e29445d11a7a5e064f825497a4a7d298ca975ebec91a3614c246a54b9462f55e7b20b1b0f98d8f9818992548d2128e8f952a5e46ab8f84d6129704d6474d81935494fd13981892d152f4d8ba942894621323494a7a3f3529ea5a4e84cbd2ebd7d9dc528da0914d53f2323a9aa5d7a12e7fb4c3fd2f05097458518bda1a5cee1fd3f2390813d562de0a9d15644d276992ebd7c89711f4b8bd7cb4c4d52552a22fb17a4c94629aae9fc9f7d92517b3517b0926a3cc763f2381a6c1373191891a84c934e3a27c8eab28b8285751a9f11aaf0aac8e42975e89f0c9283054eadc8299250abc48d3617a4313e5e94b1f26e76977c88b3249d89d97aa6c8d36972764694264a7e0707)
(k 8 12 0x11f19e33c974091f33cee14afd192a58a52c8a59acf53f170cf24e4094b1724e4dc8e7a34c9b9292311acf9ac0c3f452cd62e1358f93efd2ba8199a9b91b1c27d122aca6a5cee246ab89a0e27c977d88d34d1f08b918d38ec4c8ea0a19f13918ab699dc414b734d170723a0ea40c75a612e8b27c25d1abd9185a98241ccf4585bc7c3bd0d2e8d82a6e4216a28cb7919a66b077469fa51aac28cd648d16272519fccf55c4c146894394d29efd1397ea04bd4b82369a894fbee2e2942ada6cf0ab34e2e34e3a2f51d91c7c27d1a2356a48c5bc754269c1c8e8bd1b45aa6f2f16a69c744697b23aa92141c1023ccf53f2325e4fc754217b2316e97933506471d8fa6c468d30534f9366d097a5d36bd92bee06b9))))
(br 126
(br 139
(br 125
(k 8 14 0x10268967113253a33c813451b45099a097a4e53d27a97dd44ee3e53e5f4588a54888af408a6a049c95197c452e4bc46623395982f4815797e5193341119195024cce646c50be669459d9459792f28b278c8509ec518f6590ab59972a9185338ac994c52cca13d9468114f4669a959c89d31c950be338654ca043b92f46cbe15e8315e3f8be793d8a924e5933acc27caf31d92a19ea945492a24e6712e16d420b29d538cd59a0455966a928a5158e9518e5c82649732a9cb92cd0359529430815ccec3b97e204b92fccb5912e13240a952353966122ab0f71b5fd057b2506553966294ad877b1acca10bd3dafd562fcd112e155669d12e679669512a508a132a968a2cca10d2a2a5450a958f35)
(k 8 13 0x34d232324e6469d08ca9b33273233baac2ad4a6992591ae4919a6d12225e84ecd6466989733c95232a55c9191928ca942e4ab9cc8d8b13095879561353161e64cec4ed4b8faad2e18e7b17264cec418ca64c6cab5289da37430a19a92ad317a52c649793e52e6a4ecab46d4ac9608b92b30f4ec2967a92c6c9ea6a57c4c929563149526a6511ad19dc7e46a70af52881444a5418b74b89d24ea525ca191862a0452b1d92173430c568911296328328a5ca5e9723a9a94aa10c54098ec9a590f27ca09279e91f3dc8c3f99f13558669e42967aab23aa127ac98dacc4692a16e4b8a922e475b212ac89959d2d3a2548d2f57211a3b8e7230c55e99ea318a598b3898c525424a6b25522bd919ed5628491b1499a822567a1334192ace36bf))
(br 136
(k 8 13 0x51a5c4693a4bafc6b9f659a942adae27c975987b19ab35fa5434cee6b88727df61944ab5c7d9dd2e27c204ee975989d0fe3da64950b34ea457ec5040af47da74ca3ec2cacd4a1070f1666b8cf89aac4c6464c4b923eb3a9bed2ac70d34688d12e468a72fd3abd13a3ec51a358267d14ca1458dafc4387b28e761f71fa68b95ea5c669724ec5caf6ab230fa535723ee8ac111349d23b3b3d2a24e8fa64535525352a48d331b0bf5993b4b837d66469d23e2557e9185ea74814b8a697a9d0811f52e5fa65675362b44549456895623a655e89f31c3058e6534452c68d6cfb2f52ebf0f2b34e85598e6514b3ed8ea7192b3528a72ccd712f59889cb5aeab1662f4ab89afc295561a31f156d79dc3c2fd6652859cbc59c7e8a1471f4bd5643d1f63bed2b35)
(k 8 12 0x96becb32fc5e855a956603ea6566a564b1c46cb94691b12eb95eb442f56629cbf4e8469925eafcb355852acc2954e59b258f352464f826d3a55aa5ae06799552ab12e2ac9f91a757e119132bfa5a7447d8aab04eafcea136ab132bf62c6c5582ae464cafd3b355992334c15b46c8e6abf12353966102c54d5360e3235faacb916618b2d5fc6c19d4a14b1f35c6ba0ed3097a04ee97628408718caad66116a912345a7496855c8c4eace66750972ce5a9984ea4432a6646c508b59957355fd4d7a15235d5641d931b26226d4b9ac4c5294e1423ea9535599354dc8d8f1d)))
(br 130
(br 96
(br 94
(k 8 13 0x236565f62375525dfe1f7593291f0ca1e8db552b2fb55a24aaace7da54b583fd9d433189d9fe939a49a8e211513590e244c76aa49df69d0614a849d3a6525463a6cf63fa940cb3b5393614b217d87d94e4d9bc8d8d82353e6b29c9093348d1f12f439aa6dfed114a3988e9199c9199ad2c484a1aaea5cd53991a6dfe1364f14f53089a5895226767da7d3a254fb34d8e06f16d122352a9f095224dea726e36d707f9384f51d46e4e7f4e8fb0693fa752e23a7f11b4fa3a43c9f1feb28923225e8da7e4e1b5339aa4556b3)
(br 78
(k 8 13 0x324b91f653c5c20df62771f3ee4247ca28a593bec47e369da4e7dc844f68627b4347e7655cd54e52c8fcec3ed1b3f8e269c85ae9f13e0ca7f256d65289b46d0710f9da364dd0cc6136a52549d9a69f6bbe410669ae44a9a61074f9aa9c699239ab5c1a452b5e6a9ba589b26a46e3269a9c48e3269bec9aa320f72369b5e72c71261129e9fc4ba6e8624d118c8975b93d2729111f4488fa26a69ed648fd166a12e5bc7c41d1b4189a98d229f09aaa8f99e92f7d8f98d9fe4eb3)
(k 8 13 0x9ab5c2425d063509b4e6a726c90ae4329235591b26cab8e9aef91191fd4e1b536c70da1366d25c3987d9ccba36a0e7ad11ae5c9f21278dc7455a6b3d59ad42cc418a54bd0c47c97539673511f5c94e599457dc6431d4e5cb4c3449b529b69a49d230f9346767d919166175f717a29cc59945296863ecb39394313252becd768c6c34e468d853974912367d8fe4da969e2671945c8cc6e8ac710712734da2d70fe93accbab99ea546b84ba6d175c826d0709e7fc7cfb90ae426dfed74f83ecee418d73ed465b9cc4d89b5bbfc3ecd7a596e35cfb4b835c7c9da36d73ed3e50c6725d5d4dae5a28d)))
(br 91
(br 141
(k 8 12 0xa513e27cb2bf1724d84da349d5f89b08d276b6bf273074fc848389d45d4e2748d5557ea931c4f9064d8448a932b345194393a754e2a4c5122cd14693a757ef91361647d4187d14b2d6285f9cc41a2f2717e838bf20e7a968a72fc83a6aa51a17e41aa429e0e7ca444d906a509f5f9061c54d539368d66b441124dbe64e5093949c5947d0629499292916292f43d1f22f2727a93a841cd2293afd3a0a19e4834fa3e5fc9d9ab3)
(k 8 14 0x7f972d101ceb6bf26d3e7c8cd11f4d9424b88b5fa756623ea5688a693645a942cd3a5494545c5c22c9b46b457256c4da7c8f91f12e274cd44d6d7e8b0a54d8a50f66299abf12e9badb45fe1730719a9b13a20d9ab363ccc139ada3abf4588b26c669619393d509ed662cc8b1171714d46b45722fc2757e4da7c26a9cd6d7e8b14a50c2e57e8f9374d4699ad17f82459a5cc1c2749166acc292912959a9b63c8c5f8cd20ea568818d1290afc41d4e41c970d6895fa7ca94e82757e8b2a44e91a29c9b52c8425d078891747d07a691f45d2152b45733b))
(br 81
(br 125
(k 7 12 0x11f14b2f2fc4dcb94b92152aa45c94abd236d10a2cbe9a919232955246c8db14a568893c8d7a771724693a18abd2ac90ae52e1129d17b215285593b350d12e48db16b22664ebd91a7c6884895ba2972952a446b45122ac5358ab94b893a7493c6c62ae4d19187f1724e8ca3bb145ca36d152c5c4a91752a46c7)
(br 141
(k 8 12 0x95344bd1a28d1072fd7a6885fc8c3ba949bc1e425051d7cb14688bd3e4d1a182fea6d120e5f923294ee4fc844f97ef962846b44bd08d688bf5ec6468907909377cb17027317a294a9af429cff4e97b218c9213e4bd2968620e9194b210bf8394abd17ef962ce45390747cc55f8316b6bf8b8bf45da218a7726c57a3ea712a27e3e4749d62afdf3271f22ad4a13ec53460e24652ad46f4d8f91f26f25e7fc8d4e1f31f1f2c511a2357b5512d8f98a46b457ea9)
(k 8 14 0x12723e8bae44dbfc7c825ca555b144b94ab9ad87746489344d62a417c9f6886f5c98f5b8394e1564e83dc7d2a62d344d64a13b1f316235b11f1bc8ba9c1d7e14e5fa7412e6f29642b917a90bfc52a3e7fb1d373317a4f8bd32845d7ebd24e9f4e8d72fc9395262a7d72254ff1aec73d8b92a45c98a152b98ec1c8e9febf4585ed651d2e449e221428d1f29d3145658abd9cafc2fdf2077adb4d3e63b5d5614d90ae44de424e5435ebfc33e72172a98e8b5ce51f50dfe8b19e35dfec74dc8c688f927429642b94d92f47c97a6e8f98c68c5d4e22cf9172d113a9e8b90d34e91aab449a29f6b84fc8d171722766a27642122bd0c69d09f9398b377c8a107b55b151f8bc94224979a8629ccb96883d92f1f3162f115f862a4e9d2e45f8a937846a7ce62a572d104a98a9f398c517e318d73153f274ebe60f3b)))
(br 76
(br 141
(k 8 14 0x52b445e9a234646a709f9194a295a2d724e62857c9d122be7a68acc2f5ae7d868bed1a0eea541cf92cc29da27c9674b242599f22fd7b39628bd14ed13e45597eb3938a72fc6897eb35490c598b32965a152b3a4829516c520e5994a7317e8396652aa6422cc6291a730a596c9c46aa5a20fea7053cb6a229cb3a0a95f31f032c8d7a4e5662ccbd5485ea2c346467f94aa990832af51d166930fea57ca6c6b94e294bd4d8b334552c7)
(br 131
(k 6 9 0xbd344a918a8b1529b0c535cb345ab628ad19d9cc698a7246b31ae5f93f5b1f33b1ae5987162a2e3e9d106698a514a54c8d36c7)
(br 151
(k 7 10 0xab0977f98ed126c908ab8b98e2ac4e9573ba6a9c49cab909a2d71274f53a13f5b5598eb30bd4b8a92f4a9a94b3398b314d90a955635c25cbd52b1493acd3afb0fb539663edae13626d671da4839accb0c9c539aeff9a8890ab6bd84294a955a6e422cc4db5d8e31da323)
(k 8 13 0x14e599436b1a2474bd45c8c53cec2f642fb17a295a212d52c7cbf7c9948f88fcec8bd2d4e48c8fd6d7e52d271235fd6d660f6bd27c8b2cdae2c2a6c842a4c552927b0c5df69d29a99a76166c58b9f21665d1b427d4e5f9ae27df63ed669d9a88797e48acc3149ea76b29f45c35e96f9918b313352e3ef92767dc84539277dc5d4aab09b1a21e4954dace6623e8ea9c47d36b31a634cf623e7721f3d4db5e462cc8fa95237db1c598ff528b393a3e47c9d918bd17ad70692253abf095315534d1aea526e87a3e2764eb39a8ab156fb1fe47d4b28afb4e956a70ab918f6bf1352a4c549d3a47c62a7cbf55ace2e48cfb246d713a5152ab363923296a992d938a59a8b314a599f48da29cc1171f29420cbf4bd6e66ff24652b1da311))))
(br 131
(br 56
(k 8 13 0x45b1454b442a5164daf42bca12a5160d6a9ad8a7192953142548d4fa8ad19d9cc1464648d5913b4f9263d8bf272d745d4d7a29cacccc4d9164687b26e4f239084dccc13e319be4f3b24c29cba2fd2614f3315f2737dac9e94325b271275f95f3db58f3237ca743d916565114d88b19a9b91b1c508bf5489d1ccc7538cf0573dafd66053a75f268c9c639f268b34458c7538cd68aa4de16631d42cd142c518e2364217e4f8df277ca7422c9b5f8a726cdebdac849d669d166bd2a45e952d1498a93342a437a76722fcb335e92bd15266b1c2f6b2153378ec844e854a4ebf5e855552bf2cca766be429d2a5e95211246a9d9ad1918cd19af931d931b)
(k 7 12 0x14ad12cc539535491635c29ea6c55e8a9aa4d726647ca9c9e764e646c57c8a724eaf59a749c99a548a0c9ccd2a45fce426d9a26e7254d257a116599cc5e89b3148d4ece45359252a3aa990891945afacc9289d9c8b366a6c37966277555faa4439414e52a918955fb15f23148d0af52b345f93b37aa5a31b0b34e92a4cd234d9a632441ccc4e92b2315f41acc66b4552c7))
(k 8 13 0xc51f6a50d253a746294aff0b52955609b454eacc2762ccd797d6d5612efb19a558894ea9c2949155b5c3349155afc2b293c7d565facea6bd13a558a514a4a91aab29e9d7d895274790ab2757aa5538c516a951fea909155af57e07f5e99a2f4cd2fe4e629531b18a6683fa457a52aac50d5b3ed1f3f844ad55e9d59c5c528654e87d9cc3794f64aa52a2f4a56b8a9136a509a9d28a9559b1c4692a1a4c51fe7d234639fecd548fb2cc308b33999a534b354c6c25e66ff1f64db1d4ad1))))))
(br 102
(br 91
(k 7 12 0x2748d3242362ea5192a90a96489e98d4af92265389b464b5819f2c504ea249b14d495133b14d46902505313ac6e3a4c4c5888ff0894e8894f84bc7d034508b1ecb31b8b91f49c4d93945c4d2309da296a2758b1b7cafc7c9113e63641881444f94b84093a8d9d4102c54ec445058af95f992b323e535fe04f92e4dcb48d9ff4d62a36227c8f923291bfc8b92d516223fe9a8d1027c9fe4da5d4ad1)
(k 8 13 0x9d2f4a90c754c946389b7c97a234b2a506b8c9036489d2acff898f945cc7a19197da544189d7d89d2a5561dd1926d4a09ba1a330f156cf4a8a92548112aab26d6ab308112e5e9c56a2627dc5c49e62f92cd2abf020e8659a764a11aa94a84961f4310659c648ca8a50c3fd4e5afb52b4412b458c9f6254814957e2ac16b2597bee0606920682ab2d44092abf7c8fb4949d87f1bc46afea72d68b14818a763854d7ebd0a791c0cc78e8bf2470306f96a8ad1136c7888bf16646d7ea921e46d7e9b1455fb15f204ac6d6614e9563b248d88daa6bf5e864a9c276812a49da751648c814dafe071d064a9c2a49d458814dafe0614e952a44689691ac5a697a9d6889526d8f1118a13b96a46953152e040995535513b4524ea28379373b24f1b96a544e92ac55f85994e9564be4e307))
(br 98
(br 142
(br 131
(k 7 12 0x7b22d1b4ec22e6e2d456c97a2c9ba6a744dae42ba8b26d33379182a5372d1454ccde372128a46d459d83ea7c3255e22d7e25d3e2749722cde71136999bbe420471af89b4c89b46e623265e2369f13ec909b8d846d553a071459bc9b40afe7703)
(br 91
(k 6 9 0x5fa5c899365fa2c4d87311149676975fa7c53925535234d8a6a5d7f032464d89d204995fbe412e812e49d8c84ba36991174088b4ca757eb3)
(k 8 13 0x2ac9d0bf55acc4e84bd3cbfa9af425c5388d27536aba7c0c26c715494a2d50226d3af90975e8ab325528194e14aa96b9361eca525cbf13e5ea622f53b2ad4b3513a4d632919235fc0c5f8ff26cfa2fd3af98889bcec4e9572345c4d97ef91368c89d2ad7f03928ab53c5e923116f92cafc7ca065fa6e36a326e47d563e43b8ab69c0e9e07f48df281aad363e5371063894b246b5408f92ccf29d1f28193540c7ca067991aad7e25a971aed328291a5a1ee96bf0ee18d7e898c952a6259cd4a79315fa47030ab2fe962acd3296bf329455456af988852e6291a9c90b5cb3116558bd1565a992a99da9629e074f26e13f237f9032cd569b978d72cc3e69f4b1f259a06263030f6a92f4418eeb30b5419163f8b33cbe696bf16648ca9908328f2bf0ca7fad5f213d2381a6e3699)))
(br 150
(k 8 12 0x424b717f1b41c5354a6491b4f84ba9a55a95525b84fc8c48e5e0a54197ea98dc853248cab46c995ebfc898a34b8d744c25df74f2fcf644d66194d71dc51aacfb5281f74d4ec89af52297226b31fea697a22d569d87f956d712ebd4c855b5d1313efb5196ea59a9274ec549ae59d4c2f48387d59a653b6d13a838995988d0e2268ca2ccfa994bd144bcc625d7a25e7625c46d37276ce0fa9f9dbed46234975b93b3ec43d2f3293b3ed02974ca95a311)
(br 146
(k 8 12 0x49c1f65fd3636505561e54f0f2bf16691b453a990973ecaba68a7106d14653aa523625ca509f47d5646d7f2351af422d7a4ec9d9ac8b12e699ed3a17aab1a25996a8ca766a1f6b90da2957aab1a206b1ee96d1288bf5a9458ca762e1021b5574d156344a21574f8c85d4d56a4d48ca468b1327f2b241e8a815fa744dd2e6994f26d561c4815faf6071113b5f8e62854d2f434cfa5ea645ea8e6e2d451952254da2657abf8d82fd46bd55891accd716b1f1a74f0a25b9469b1a6d108dd056a2842f5369da5e461bda7070408f34b4de0614ca5aaf111170726e1bca1458f2a39d85b947594c6460fe3c906990fe3ca8cb78dafd3af9)
(k 8 12 0x11f43cfb0b34e956274ab7dc5c4693a2357b230a5558688bf231f6a54e8296469d7c8296b64ebed2397a8c91a3245c4f9a2ff468a0a1e8c97e59c5c87be4539661139ca2d7e4dc8d3ab7132548ab52852b24da40c9113e970bf399fe55cc47f8515f65ba04ffa6956a54684b966bf14e5991943d362ab5b4ed7eb71a644d564e49dc9eaa34455a6e96156b3536321fca9ce54b1a259d15f67b095344f626cfb5286924f377ca8d3a07726d2e2fd66911560f755195f68ca957b11))))
(br 94
(br 146
(k 8 13 0x4d98f5d1528c9a7030738498f350d7698d72cc28e6ebf9a835e36b512f59aac136c72e5aed308b4c94635cb38dafe071d24e49d194b89d2e5a610225d2ab91ae132d7699f6c7ae85f9ae59c644dd555fcec245ae5fb4c35d2252bee6a26c0db5530556a71375a956b31a6d7276678546b29b97bec4a9224087f26e814c92341cfb24eb35bcab4dce2bf81c44464fb182ab538b5182ab598359667da6491a3e584b97da8c49df71b5f94347cb3236bf34da317060c8d362a49b9b89b24f1b5a9270ca52b043063e3064eb335d561274c9473b13723132475520ce51cee4f3712751aac28c9daa5278f9671b5f826d4b9bafc6393a55b5da6f9)
(br 154
(k 8 11 0x8fc8c7fb4426e46d714e6b9669713a13a3d937236bad449e2efb04e9fe7dc8c329fe9753889a3f235fa8c25c559edae102a323a891567b5f89710f5597e7b1ae5f9569a35c1aca39bafd9e0c22ca6ca58811dc9b4bbec7d9563ed32a712e5a8fb43cc72acf6d75284753ab517e5a90f52aad67112326991a06b4fa34d38f86991aff4d919296465234e89b9b9948f9111a53a1fd4aab53826e46650ea32937190d17fa328d0954db4c4e83791a528c69b7fad5ae4649b12e3fad45aaad66c1)
(k 8 13 0x11b2264d91b5fa8c5a94a34ca525c4ba9cbf51bfc24e599a2aaafe3624e5a89b52a745fc6cc783be429cbf5488228cfa25d7217e23293afcb3a9a44838fb4bae52a35d6a0a1a5d4e6b8ab599f7530ab539666bbe54b110b91375f9c60e6087caacd30c755b5c548a9a9afc4b9a65f84eea69b9278dafce30712e40c88a5d4e4ed372069d46c8d89da4f03889957ea308caad66c1aa84c982a713260b5c60a6c2c91f5989726dae51982ab5288f927518f6652a6712064f488ceea69bc1c3885913a518b271aac6c54d124d84ec1ce226d1b4c8ab12346cfe9d60acc2ac97a984e9c60e29626e472f0d3a9c1c1c465a59371b4c89b3fc25d124ed369d60b5d6b1d)))
(br 90
(br 142
(br 89
(k 6 9 0x2748f99eab13a8d85793e810ea9d38c1c9790348e4a8392f0bf38c94ada97274e8cf4952f558b69534b26e36991361d49b5c84da5c46d069f2367f4e92f0e24da7c1d65e8d9fd56c1)
(k 8 12 0x41d171274663e4dc0c41c9b9088fa34d323e3b88fa353e9b81b044c9024e82068b3b8b881102b713a998192713b818d3a2a7428a6534d33377c8652253133c4d4b79d93267c0c9d93a7f88914681274a59373589dd463e9932be6222049926e27c9b0459966ea99dbe448d164d94508b5b9369d2e67703838f90929324da85f3272260a13abe6aaa909b2ab27519321426f26c48d313a9656f038dafc48e4a9794626d824941073792a5e650659b9fe44556a3548991531b09b9184caa637072764da36c19083dc449e927a2a770713e28c99928d31ec69a2d3b26e0e9d1169d88725c1ad1a9f60ae427c6f9387f1824ca7cbf4dc6e06d7))
(k 8 12 0x2648d82664f1b59b248d8b79abfc6794a295ae49c2fd2726d15671124e4d89b1ee2204da664e54c6e0e1329188127677111111368f96699938994c5531b5fbe4a084f566ab9a84f49d5982ccfb9aa751b5fa648d97227566a58b859aac295669d0919f69d5f854bed671717e409565c88c974ab2e6ba13eb3071204992eafd3b0388860c6ca29278d9572d083a7e4e304fe4da742772d9b9672cc98aa6364ed03236b724e1a74b2ce8a19662994eafdf325))
(k 8 13 0x48492c5c8fa0e4dc0c207118990383936b72428189b63b049d86d165563244d93aab7c84daad8e12f0331e0e3e4c71f492863c8e5f352062a31f7cc9c63a6d321924dd433513b649564de3646e0f2726c819172ae6b196088dbe491c0d6ea71f225e066390331cab8882764703276c90ff4da5c7c98e54aad4615664aa45093749556f940c2a5922369b55b1d3226c4ecd44d93af9173031361fd92c760b5c57942535921535351c4651692cbd562372718e9b08dabce663b245493626e5e67aad3223663a856eb3))))))))
(br 126
(br 104
(br 130
(br 107
(k 6 11 0x49d1f14e13b53c7d252850a47c8fa9d2ac73fc4284966a71678956094219ebf5185eb054e2642649ea6aa12ea228559c6c5993d28d2a25c4652707276c129d1a4eca32cd0ab9)
(br 135
(k 7 10 0xc133c66885acacc60966c71224a949564b342ae408d539ec3da969b918959d94b095216469b4ed722b2214cd9abe49a8b95dc3f8b94fd4eb2b38dc7c5ca76292565532d1165388329c7d2ceb25bd063707)
(br 79
(k 8 14 0xc702fd225cd65662cc91a8460966830d23a92a42afe871b1fe4cc4a98e183437fc8d36182ff172b3a593d1066099f43048c8eceb38dc642e64648c25442a9e4625582ff31c235820d66089b5ba3646b9a58a714ec70c12dd1ab99d8952342dd4205d39a457eb302164a91aca760de5fa566af98dc7c24ac72e676246c7858b319a4286690ab3af96c1c522468fa4296e21526bf18e2c8b742a0c49e829d9bc10b3b929458cc8e370722e28d078fa4e1434aaf64657d5317b4b10a50438a4438af4e75920e20d6660c9e362a48524695639114b5491a42fa762774948a344695948af572fb)
(k 8 14 0xdf1b24e2a44aabca2ae646fb2a65b95346cff93909237272be9f87ba9d145397eff91c642cd0a2c59a48d3b63973250fb939073ee4628ca72ccb78f85bc7cfb2327dc8c29e3e7db042bdf6cf0cf2be4614f3b379534996f07042c960e4d63ef917a494eab38d8b34648f9232de328d5c92717e53c8c2e4b726d2e3d9534d5831f7f9354645fc8c5196e59c7c3f99e41c60bec832a55e1428524667a0ea933483a4a6512654917519cd7e2a45fb344c9266519e2dc5d5f9cd671b23eff2326099e59ae6c691))))
(br 124
(br 105
(k 7 11 0x4c4adce4bf43e47070b77f8265ff3909d254c59c89d9aa7b0f918b10a74c962c714629c4ed4f0f35d0a9d98c4c83a2e2fc5f8a72fe72832449f27e5f8de83a16d74e81fd4f390589433989a0e6ba158f25)
(br 95
(k 7 11 0xadc5c3ac1c12b390f625d8b3111f4c8531ed2b3589bfc9a8a2a2e0e42422e0e8b9073ad164a4e5254d420e72990ea339469b0a2123a2946721452e8b8985bc996bc941323ac8e26988a15be4b392629284acc43ac96de7fc9e169d049d2b1f9684a99b0f04ad54eb1f9a82653a6513a50aaa7510f4cb1448845a661e4fa566212a8327c91274a0943a3c9c274954f8cf19e95166bd489ce4b1b)
(k 8 12 0x22e8fa0e6ba54839ae9d20e15e9cc4c27e770747d020af89a3e83ce483a7d3a17a1953a4ac4dff232726b88dc1cd74a8a713ab30ff4893f1f25a988911d68a18f5b9ca3e2444e98e755787309598a4b1b31d3f070be21c753789d5785395e9d10ac72164ebfe731391a84524950baced2a2473162850cee6a9d13b9a942c7053a14cd10a4aa866b1b8f953117232a62158f3b0a74298a48d2a2565b1b838c70c7275424a89d62ce44a91b136ff62cc4599622449ea659a286ff46d2a29c3ca1498a12974e85318ed72369510a46cce9d50cd6270f)))
(br 136
(br 125
(k 8 13 0x31d0a45ccf2653ab318ea911ab90c52153a33c970c54c9094eacce20c1a998eaf19e6389d4b9535792d2a17a970bd33d364ba14aaa6260a55730f0af4084ca148d0875495e9563867a1e9519e8507f43e2e19491a159eb3028d553598aa48b935678cf43cf6af4e8598694b99e8512e6088567a557216698c3c599fcaf8da0c4e97a2f499028cc5528342854a0c42906b313a40a5d8a17cc10992058220d9e1a52eaf19e11f39d158284af52a0f24b93155582955ca7c2163612f4ab05462149533c2149598b1d5221451a5572d7)
(k 8 13 0xa732a64556365c9a62a446d32a72e61e850a92e61e42c67c6d7e9508dafc3290a832555246d4e4b4d343d728d0a755495468a2c8d555f84ea9da60b9ad8b99db4dae14e8d2f40bd4dae49da9cda8514ec52762ab3b9c93b98a5429e764c6373587c7c33e6233e820c74c93b316989531445d164619e96a5c1fe85116654c98abf18ad317225c4ccc4a9a2eb31354eb3d7e18e9933c46d14678f695316461ec4e98a9769a0e7214654972bf0c551b4daf1307b1464fb051a0cf5fa7c67a0d3a0d7a2af443d4e6b9068d21e555069d3290f35c17f133da464b95c5c8bf27c2cd7ad7a2ccc2e451918518d87b162972ccc61ecb38ba0d0a136b946c21ec125e3e26d1b5fa7c9192e26d822c4f6834a8ff14d7f85193e5392f455ea144f92e41a545157a9d029cf659a75061064f9af454ba058b19))
(br 127
(k 8 14 0x26426d9e2a69a106a94cafc9a84ace5359189caf53569c7c8f8a2ac4990cabd9183a8b1152994a8d7428a717ea925d8b41988275173134c25da60d4a1a5447c6b4c97a650654ca344ca8647391161ec97509a6d70d63d84aa7a9933d0650d36264bd4594326c2c4b73a8359144296c53a75334b9889913a57d1a57c99429ec4db04cf8dc3e6b131175f8835263616ca290a9d89841a14419393dc5c4ab3c48ccf25d7e4d923b29d56213660cbc3153e9cc8d7b19)
(br 133
(k 8 13 0x11b0bf8da6404199532bf8dcd418e9933cbd8784e94231d321067f588b95ec3d6602866ab34c97b0f34dae35c6795b35d6735075a0a2e2cccf9aac449d2284af4679668b86bb3c275aeb39a8b326b315889aacd7b1b2e57f2503a933315f857a84d317a33c33ace6abf9c84d57eb36b86baf5720eaa134cd763c4c6391a588b1272556628d919254b44b67f392929f8832f6c3272e45665a2c66249c85a0c6d7e4c52317b2569c1c24ebd18b414265a2c672264b1988cf245319a8852f5722aa4ace491cc44acb49f93e988956790f59cd58efb)
(br 139
(k 8 11 0x12318e58b4c17ac18dc3cad81fc83acc3e36b30b92b745918a0d8d5926a58e82cf26aa0a1eb38dafc2fe4616e1ecb753d14918c75b8c73dac44e9725392359af6971928a9d848e324ee72bd2773548891af4234d669ced3f1f02bd069d3d9232cccf13a6396c33d3a7b0cf4188d1424b9d467a0e461eda73b9cc4c6288d2f4b1a3825d02c58794531c87ac49697214747a2af6320a6b153a53523a298e99123204ea1ed2ab19c8679669114627d7a2556312a32ce55e334b1a729d2720cb6342a64bd59d143d90f10a525225ea7d660851c46548d2457a559f1b05495e833d99e106a110a9959b1e6afb)
(k 7 11 0x41c83a26a91394c60e8996792a6446d7e1531b7d88112287a748d89cd425632236bf262a2c642345917e7512a42a0d170726213a752548541beeae09583833a74c7899d426e270f22683875928ce41cfb42a0e82b110946d7e212a2afe322cc59a751b166b98389d172911370f8984aaaa9aa444652a5ca7df6bd)))))))
(br 107
(br 124
(br 98
(k 7 11 0x2fd1d1461bd564fd0f45a0e5f855afe4f1302fe26d343d3a4cc1ed7f137f87fc750f0857f90f3fe7a13a830de950de8b5fc4d57311166494a5088ea85314e8c97f83d9464e516bf083194a1326a73d10f1f87751ccc4b916414f61c50551ced571f050c2c50b4c4ece21bd43054e90b4154128285afd5725)
(br 80
(k 8 12 0x14b1d14a93c2c42d439a842c2dfe19c7b15c85bfc4d8ceab13b53b1d4b0f10f9995543e76254a52932785c1c13a63cee0e0ee83a9e6f24e3b93631e0e9f05d1d433c9d3abf85c94a99fe26487a14a35584a96150e6a52c3c26d56296523247d0ab3da96c3059dc7c22e1e34c5866b0f4e88722c9ac7c45c3d8e11685cc53d7f86f07798bfc2770f42946548879fe85294cf6121e5acde649312a44e99e6a4d5fe2828799d4b3d5589aaac3a88b55a757f13)
(k 7 12 0x6997e4086986f82a752218ea56086997e55af4b0832d861617e83d7d696981d57f0b9695909f28e776182a74e32509daae2209aca552bf8593b50c9d9ee1e071286c1829a60eecf558a19c57f0b92896aac0f6a54093a3287b5586f0a32da9448a743d8e251aae0b3b8f8ff262650654e8a37fb4c4c61eb78a354aac1c53a1c47b26aa355afe2642c4ee530f1465292785c1424e9d85afc42c8152b4e0e95)))
(br 99
(br 80
(k 8 11 0x4c50729496b242560e988ae9d64a2972552ca41363ba964a2643390aa598cd41323aca4368ea4ccd6620ea4aca5356091b47c4f66b131031952bfc9c9520cb313043a8cb07468264da3fca331135879928cacc22cde34d0264c1d0a08b53c97a6e1e41c9b69c940da8b4c885d74ce1dc9b42cc489c654b1d0c125ea585a368c82156652d4d3518252cee3e46df61bc85a4cc913642d26185162e52542a960f05)
(k 8 12 0x47460a348ea0a9d2f492a2611b5d2054ea517a2f62220e60a349d8289d2f4525354e88da969dd657b05929c4528c1182d38ea0a274a930453a268ea0aa58c9f414a54957318d8698a555cd44c957418985298325055aa5322654b311a7078592d0a996cc49d83dced1b14b4398c3c0f70f528a90a33087f54a9662fb8891b2224ed831f17a6088d9854b070bd838a510785a4d832582a547f8a544636254bd08e9966260a0e8d08eced0b4988545a961e4c4c118221622a7222a314b8c88cb049dcc63a0cb3b88a16a569883a7c15265469314292a2154b117d89d2cc9d9f71115d4691f4949fa7641d27294ab060ab9))
(br 94
(k 8 12 0x1a619e855fc744a57e2fe6b0b0ca3987348839a448517f358d9614e848acd5705102609135987dc44ff5385fc9499a262aea71d14e558fb49c146788559c4467bfce3190c185a360b3388b348c163e3fe26236206530b23705838bf2822cccf294c19ac2c5290a2acba1562ce6a9138832cd5830592a54184911134663a812268cbfd2e14d464fb3b92a971114aa949ca3b07a9855a944655669a0455c147d897bec38c4d57113fe7ec511b8288e8ab88ccc59c6e322460e25d050972a67f117d847dfe4950734e3a29497acd713fe328120a912aa5567e899f629419d2e55acc25d66559f73f8cc450a44d2525aff1a6215f71117e2328b4e90546492bed3ecf1118289155acc37882d8526548bf24afb05b48917054fc1ce2b9)
(br 89
(k 8 11 0x43c52c6443e4a988a92945c88155a16331d0a515695988b9156a58cc4454e32142bf14ba999f194e852c64a155821632a55c8ab88c4c4a89524a4a9d42fcfa509414aa6616093509d42fe3646450afe272517e55a325c88ca1e8150a163a42d92048974934e8855cc948c92a2845fa54e62850a64c6e0b490b0932654e89d5f848a4e8da760a236858814bc3c283254c6162a53d88aac6088349637052221c5313a91b4cafd2a13b1324a2fe631b1325dd0a938912952792c140ee93c14294ceb4c3c46d293a932bf928bf0ab46d0a9921ea598c2d4335)
(k 8 14 0x2fd3b0509da37053ee7a1a6c14d97e9523a4b8ab14385845a645f8dafe626088dcf4416372552a842964a29632226a10c54094b192322860e464c589d041c4c52853a2957219475214c517262a9557318e825ca1325194583ba8c6755c4dfe1fe8797e953141c51607132a2e1e22d7eb917221e264dc641c44a87162cce62294c58c89510a3890ec589aac21441a96324a8ab6292914a42cc45290a62c6572fb8885fcc49721e5fb3c7da1e046a82bf1063990b0f98c6c4c637137f887a5e1370f132bf8dcc61643cfb17e2ad0b17e265371b87887aad1b7dcc6229503ac752e2530b14b85bfc9485fc6c85bfcbe8d98a866aa9)))))
(br 125
(br 139
(br 92
(k 8 14 0x5f162315026a9fc41b3d0f09d8297a4b44b982a16aa7c94a5a12a6aca42ccfe20d9e4bc452214c1fccea514ad514a2c2976acb61e294d512ec50a34b90695095085585aa62a052e14282a456634d9e539cd3c586528884a91a6aca4206c311488304a53569f290888d5b0a5e9f2d17a52c961e20453b54355114a8a7b5502970d5b0c8c9294f8892f0ba6782acc5188133a9672651aa928cf12a970b1929aa6d4884bc145ec9425d7aa30734892ed54fafc5094a31ca9888a54085f12a7f12acf0b14450a44440a94cf39418b120aa91518896295111a298a92a0467af52219cc5878c750c6399c5298e8fa8c414953152e5998252c9d3f19)
(br 98
(k 8 12 0x12309120ccaa5324a78c99ec445057a17b41272919184f97a20d5341528912a5921065992b39214970671c67a8c92db0aa6229d123a084fc8e0a0e21c51942a7d0f5e90f2854a20c8f91942a7d0f8884e942429b4a515242acd92ab091cb6a2152a548e8207b50cfc48b2448942a515227aa14ac8e72041d8522a91525153f230e2548a929d22971064a93e17ceea588b54122b3648ac9dca3a1f4f96a4a1412853f471aa329433914aa7c3c918a759b267a27c32a9c4893f2314e509227b13eb31396a92d88a5c3d853cb44bc94cea516629e46c9b087f29c9f122970fe97acc28b114b87f21e9727d4a670af418af489ee3281)
(br 80
(k 8 12 0x752552640ca409f5fa5cc1a3b5459c146a840a144093f450ea91102cd59cd48293520a21c7727cbf9aa156635582c926a4d52a6a94a1aabf27e8e25240b54a54d61e28a4ac8c12b4591c142052e44c9529e46d50814bc7b19cb659a9672214598ab66cd448cb342c1460b54578539cd8e20cc12153e31c9f33a95933d1261669148c6392355ce60a3342fcea418b33045068b234fa55322556227cb31f494d1487b350215663cd49513e8128a55ce458cef2952c946089f2be4624d231822a49591a343ea8a81948c720495588b327c938b1a568b23829414a4c7282948f69521e4f8972bcf625d0f27cce815282c902609674524ea296660c1442a959319)
(br 74
(k 7 11 0x505290a5b193e772524a562236a2d0491ca522bf0913b88108248cd453e1e48995664a5352523366a712524b5aa2f4d512e519d459952559aa7b9aa457f4904188982444a51ab47488c12cc8885f6aafd3e4d420b5459d3e1f3d2221c4912a4b194858a5d3a163489ed560af40b04a51829f43d4e4947b0818894a58ce49f43d6719)
(k 8 11 0x30452a049c9dc828794e4ee71091204a59c8c187994648c9a289d43cf65150f4b8812f58231c4fa044697a58d026552c64304912c4a63b84e97b6113548a727738838a74992950f1328294a91328912f48292992a7440a2264a14549114e90f10a83588589028352863a14a5649f420acd4892312305123114e8855e86721e91528a2a4448a14a56499632b3094a0a9d2a52258894a6a9d2a4b113e28a2cc7b55d652948af4e22a44f9469d17a1528510a92af65217a8d2155627c82a22a910a48926bd4e9c632bf)))))
(br 99
(k 8 12 0x123091ce49f38c9447d3f828c92869f0a93359241cfe47190de8891b46482c1d3e9520a2766a24682a229d102a58c9230a532c2d05324fa20a652468281ee7f3d19e3367f1988a0c8587b88c3d2ab30c95289acc61e12aa53260e27d391074fcc48988529632c991883a1e64ca49492910a33d754a4fd0f6a8bfa7d0f9acc42535d4d67221c9b8789b41d3f2585819d4b070a720c9b9da8b2320e9188552a7c8d8b341c3e90742cf63e516462a694c7c42cfd238cb260aa11625e81c4854dc3c4aa0c9f9484094a9b11a5297a9f8588d214439944284aa048d21536136852550f0f119529194aa7c182654686333d0a3048710acf4aa0e221529dc8c4fe324fe0e9f09dc960e20c4fa7ea791ce60ab9)
(br 94
(k 8 13 0x1573f829619a90f94acc28f3585849c1cea31b9aa7e918294751652bf13e13f48c151127ea2c8d7e4442153e27f054a511489c567190ab82a5226c3a8e246d2948afe6a11148d7eab0c14fa1e48ca44461e4f8974a41cd23235fd4e322170f0e260a7c9a8ab25e5a24b050ee2cce63a8f633cdf295fa46929520e246124264650425e8e25d2212e9140d261621c505494e9aa918292d4bd3b23238a7c4b8e30f04ba1c854f89d0e2d548cfe22c51254390b4152e2a49325c42a6d9e4bccf5984bd453ba9855acc19d662046f4da5c4db3c4a6a292afe7e10a929ab291660a996d55199fc461e1c49193612e46d9f2924b235f8b0ca46aa0b494960e415238ca445fa3e26c96afeaa8cc453eb9)
(br 89
(br 154
(k 7 10 0x2c458b34b089733d360eb312457e9d20a85a1e98aaa2441ee528dc3c9f4d854a449f15388c3e7a44433692989d4991225548dc3e62b15fa5489963091b19931f13e215933d09fb1c960a0bf93a528521f3149616a1)
(k 8 13 0x42519054aae32c90813258a5c8a598c2c21414eab33ccaa58c88119b451458c95398aad2a43c9f514a2945a69329d12e66847d075954aad8a4b44a897a050b5508342843a14cf1910e12a5d2955643d9e655cc44528a910a549c63224a6d2a54262888a7c92a32388f6914a9234442c67f93a444aa4a49e329f0a50b69193ce53a24a912228ca7c33ab248ce5730513d2c719828932064a4951924a8c902a109140ae48cb250a43d251273395242c64a103f994a733ae54a1527f0a19ea4b3924a98a7a58e3283a7c408aecc62252c3d2b290958790f409592754512a12a932b2752061f2928a6294594b26160cd48c7c47ec69c97494884a74b9979558da4c334c5488cd50b260b49))
(k 8 14 0x20abf14a44498b557e9528a848d598892aac84c8d3136882afcd54b93d4949eb554aa1027ce24b51f4650711628c9464628a198c2c50c1429e324a8829559d9f446506a562c453a20a7121682a22950cd292c982a8485a0a564a50ce41b3622c555842c652520a324caa703a956915fa542460a41592a19491110737a4420f2921689d25226692912f0b98a8442d05488a121648e0a919c923a09590ab9ea9443a0a0cb559da4622c56a84694b292161230b9c8489070b989631230b0659886f21c3fd8edb0f94b549c97148c14968a717cbf1949dc7c4dcbc3294f6acb6aa0514d867329b42769b6a8ce83988c516333a0e33115c89491b82afc6a84dcc4d58787533452652292aa9ed569110b3a88db3e1f315fa541b5564b8c9919aa24b0512ed5668ae89f3aca442d064f819d3f5393e5f25e1ed598a866aa9)))))
(br 98
(br 131
(k 7 11 0x2050512e6497f0b13a5c8c92e6762e60a32482ae6162771d10b3790b4ba1f316aaa49d8b982825d034185825e7689d05aa0712e672a0c144652208b5fc4e831da9af44f89f509a62557e0ca64943234744bc9502139829c4495034117e69a1f3123a43cce2729ea3b5b64a853a193270c927e7a4ec99a0c8c4f8970e23292350a2e1f316a898c3c8e8a0a629f9193187a84a0845a7e62bf32636f9)
(br 137
(br 124
(k 8 13 0x64a2c42dfea28b741a5c648a39d8831026755a9c2863a294a76989d2771d045a85aa11729a853b3964d3c15f53274d53fcd3045aaaad06274ff2760b732cc516d51fe54ca64ecceab878ff35429659889429d0a14392e2749753aad933d1fe11d289429d35425c7f3a87f41aac8ebfe460818ea74ab3548ebfda619cb58ceab2631b085264b798bfe1e9b27210725a08710b24e4e29d2549ca3a99888753fc45aac43d5628e7fd55413aa54388f21f47f20ca21c47955a7452c9b22e8e16688aa74b8e92351e1e99988356728e9927b0ab3381b672ab64a2d42bf)
(br 139
(k 7 13 0x6aa2224b3fa0afc4b97a52c649ea32354be2acd55fc8c6a94a2745eae52e4449ea949fd05562229714e12a4120440994fea5698559ab3d9185395eab8c8ab12291b557f390b93fc814b9562f481698972cd7e17a972cca5a942dd4a29c5f56d2e1fcaf59a06331d15e5292e25d7e284ff14e43b545faad5216e17e33230ab8ca5d024f5192ad66c9)
(k 8 12 0x17eab46464c2c54d3a4649b2fd56262a55cc7423297132bf232c94e8975c81ed7ec955c445089b558a764b542654e0ea9b4b87b28c9719d560f6a764bfc326164645f9538ca744d8b78cae426d4a64902ab1360672dd7253ea6818c89d156991394c533535fd263a11940932972fcc92325f99233aae22b314e4b8ff1ff0f23a7fb4e9e07b9f9fc474ff123119fb4c1eca38e8a31ec91889114b5fe974d8b91675309748bfc0de3da5d23118c8ff0d554e474144448cb3a98d59fa457ebd)))
(br 143
(br 124
(k 7 11 0x54c9faacc4354ab1566ace5063fcbf24a3895728e62ab1fea14f89d14b1329b98bfc2fce250a4a17f571eca398aae3b231421c49ea853e14955a863b05053cec3297e8b16e9b4e8bf4edaa2722fe635727a55e629d94d564ec4ee23318dc3c3891d409610fa8e9c42ae7aa50a79ea7622276ab5246a93b55ce49dae214e41c24a555cf542c9)
(k 8 13 0x292173238c93b98c74465430512e5f90682a1e1728b1729b91828d369720cc99d8c90ee23a4f41ccd5711040aac16f195c95155c8e3a5851b1724bccd32636918288321e5fa3222c7b82a7487897918b782ae43d9521ee46ab88acc0a9d24a71d87859d4cff8c905b090f156698b34bc747f8d32acbf8e89f13e99829c6a234c9192eb30b9354ff4ba6c828d5919febf488972acd309f55acc43d1d99afc354a6245462fd1634c4aa44f612a38a7d573f88af41721ed03198e89d64864a74ff354355065988340adc28ac959939474c92dd114e91d102712dd728b0a6c64a11069d3567234e3a7ba58a70f61ed7e1d49f14ec94fca8a3264d6cee27cc95987b41ccc4b53d2994614ca36482f4e2329935951673235589127c55b246484f646d5204ab2985c67b2332a0e7717))
(k 7 12 0x2fc5c9570509720d7255c44ff0ff538ab5fc8c7f840c7440b26b65592312e9d0c991aad7f170815291d444ff4b8979184ba144752e815389710a4ec8d1107327646915faf4419565e8ab648a9a7464aac2ad4eada04338ba2056eb98e85ca460a0ceb91025c8a28818ea15573f17255ab717888b907b48945474833250222248902b75c8a92fd573f09f40972ad9571791888d550f2e448d2636b3))))
(br 95
(br 140
(br 94
(k 7 12 0x88a340aaa33b92533cd6910ce589228513e2c92343d6241cb30736792ea325222291acce645d23445567b48a544a4ab8ea0a4148da562215399a37058384dccc82a227fd5424b4794891514958888b7fd0c6b678949058da4c24c9f4289f43d2b115987f93a2cd55559d4349fe5c907a2a7c1ad432ceca5e4b3a290526771446aa59525167458b859aae7e9113982979a2933aa8b923e49566ab9fc764671)
(k 8 13 0x4da1491a5494a22215258ea0a9d22248e0ab920a88a3a898b947c8e992a191aac3e8713a846cab2ec144151d389d52211b2ec15420b7509931b1923252350aad0a222829648885d2de3aa916b2de3a2dc48c6e0b494e82acba8d87b91c1417557114aacc1d56e4285c9432355846b24428fa215fe55ac41650a46992a116e25d0ab90852c8a3214be28d43678b74ba7516252a12ac888a12c5114288ed6d6e9d598a31fe22d7248d5705494599054964685548ff19e598599cc8888558a74b9a19468b166ab16351d621d491ac65220aa1246b17f858a2291559ed2b17))
(br 131
(k 8 11 0x2e50514298a525cc2ca291b13258d164a23628b1b8294532617495092912691c152ab311d416369488d8e242d23494a89f116b109f24e92859360e33945a4572bd23604bace47454e8712829128e9f88ba2ac428e1d647454e9ab313e90524a7512245d6c17463339394589322d222cceb4511b4f91b44c8da273145b55422626ac4c399666a81d4e29d35536262711cc98a7450b5517231479294d1d4cf98898cfca4c9c546632394848a85316ac2c49e9209f50d0547928a9a4c229aa3a9332398c6d2af9)
(br 124
(k 8 11 0x1d49111d8f93959846e3a6598a74282a391b8ec953a274a0a65aa7d1453e89c92f454585185133a2d5612e6728cea0ea911313e98c64922988651f6728b6aa8492925a1851b3c75988929d542354989226550424a5b1aa7b2aceaa19c8bd2629a9d4509627b0ea9ca8c988b19a97a0e3353ac6c458ea244f654d3f1d546ab296156910ab48cc59a9cb56aa27b231326788b2a654eaa7b55cd43a9321ed1b6792355cc61e95)
(k 8 13 0x42c1327d2de6250c751112a4748eb2542ab24a33cb7988cf88ae4558912ab11051aad1baa8ff87cc52a2ac2ae3a75156c950cd42a53a11711474d55c8d51d43d92f1d13535516c95091150c3aa849aa22122509ecb0c8ccf6ace52b1723a6788b1465551648aae46244a0a3f251fe91a23554a828c216a2599fd5419e718e87f91c3ca49179283890acf54c47525299473faaa4572bd0a1256be1424ad7e6a28495a9a2217a2845ed566b0b14285c5d1114928a71928a49d5431d4e845eb291c742c6ab352468e84299c33a64339d66a01fd566aa4a1592a12461ee6a1ed5588a5556b3))))
(br 92
(br 131
(k 8 11 0x13b98a94116a18e841ca61ed509720dab0b08d45a161aa9b42d430512385887a32852963a2730b16e1cc832548523b0b2ed260ab31a609b69c3c469a7399192385850a344c49da864622c40a6e1e22c9b69a949191b4ee1e8ca163a236575499dc3c27685a3692589831d0a1ad93f858b124aa19dce60ac70698a58cc74a4c3d0224705139828b342c750f5889f25c8591f929167720a4161e47e3243d1912637c16929b2cd22bd)
(k 8 12 0xff22ea512e2cd5631da71122ed522e2cca292b178884e647176a826d2e26d9ed31253bc8c67967195ea448b90b31c96869a5b5992a33175884292aab464918a58caa44c4c1698879199ec703f99f3d91a5a21459a9445a5633178881a6a548ccf9cc5daa8318e26d7a232bd7f8bd6ac3c2de766786b558a525ccf8b84b946a75e85ea5ca53543058e5e885294bd59c3c608a54597a33ca53058ed3a78bd146a5354444ab5498e4fd514e57b2310a6a98e28d7ad33b8a535443d0a2dd4ab31a62151a52b1c0a651cfc42d46aa25ccf0b342c3d2da4af53614a810b74690a0a33152aa45299ec70b12050a45c429025499cb752acc3587159af6331d))
(k 8 12 0x43cc921ef9020e33534e860c9464c66530510f324a9a8422ea7198ec4c082d75424aa2c8ea1e67a6d8e12f2514545936a108725e1e5793e957cc8c91a3a20c41a848793e958284aa0457d0f50c74106195931948893324e24a95f1935350c16922832514a0794f99f314ac3cc91530814ad7e922aaa292b239884fd7c4fc8e4aa17cc6c3e4bd48e4a48d2a14f7c895a4c960a475292aa92905a4cbc555f220692af05b94b2946e0a2bf3191a7d4231c89a4e8ed25930b)))))))
(br 130
(br 125
(br 107
(br 104
(k 8 11 0x252a307d2154ab9038a5c52a8e5210aa527d8e25a9717a9f05f52a8c0c6a59089328ca58ca15730709390a46246c7246b94681075d85ca44188d5cc6436c854a27d7ac10a34a90352838a5c9fa94a3096b154737328a1c8c18abd4fcdce62549ba958e25c25e9f46b044988d4b93748d2f52a14428fe4aa8d7311067a953614a468735eb0427b4152844d4497a6a919257a854f8214bf2f12abf27c5fc0d471b)
(br 94
(k 8 11 0x4f44853ac512e398911c652584bf1c53a63c94399492fc39a7e4652871172a51254653e49c9b27d7f230714f936cf42c6c4a8a1a7e71928578c98a1cc950e663c94c54c89b34c4da54b90e24fda631d372527e91c650b1124a2652a27ce226c49d2542a7e36224c510a951272153e499c53a27d8e13a9327c4e9534fd260c72124a8ccfd2e855cc1c9b88dc9d4e49ca1c8d1b4a8d31dd0710a9b093123594d9c64a12671224448c742a9e32c1)
(k 8 13 0x7b62c451b304a693a96a24398a35594f8d9dc8d9564ea6c48d4648e36bf0e631636146428e3494953a21631a144fcbea35cc1c2848933c50a963617e4ec954313b2f1131b4c852b1491a365fa544e862c9e3689518a49122e60e9512f41d1b4a98a6d13226a69a545c94ac551cb44c90a314a534d467d084b1532224a1c6582294d351a0e9d90a7c8c82f97e951729f91852ca44fa74246952965248ca55c89f4ea8e4a0a12567b234842529b3689f34c9b4ec945c93b196089d87d4f43e91b199fca41367d9287328d2a62cdc46ae62212b4f146bf142cf062a7b5b93a7e37032369f851d7c2644e91946a8e722e53d465252331142cfe461358da142424a9fe4a9913ea352820d3a46c644e91aa1091c653a46ae49ea5582214952349b04da554a2548d5ca7e0ec7)))
(br 100
(k 8 12 0x4e9276aa9c9aa4eb3044b053a66844a757e2948888329c71839f44fd2f216224fe0ecd59c6446c63c1d661aa7d2c48d9aa91147215f846e4ea2a9c4287151922bf166888c7839f4518f68394560a763246cd518f072366aafc31e0eb31aa41e769122e1fd8e45d7e0e642c6420d0a7f598bf4ed53111a68c8a8933452a3278b89f31c7f59b067a9523631e0e6a90b07d83aa53a0b38dcd4a9669070c7518c7838c760a7431e0ecd8c91b18f0718ec135446d6647c8fc6d8e3551b8b98c8d89d8383dc8d07275aaa99ea842a4734c93d5193d27a25672a312a3686d9ec45562949924448a7c5a922951b41f452a8e2f3d8d84aa8c992845189f4cc844a8539ee0654c453a4f53909f9cc0c13b3f9eaa5aac5)
(br 156
(br 92
(k 7 11 0x31413e41b0632950a527cc7255462549faa5ab2d1072950a29448a54244de52b1c289229f5189f6a9f44993f3793e27ccf5998e33d2329459852a6c6f63c1d11428a790734d1937b1c48a7d4625c499fc90a161be4e8ca7c26d0a34d0619ca7c5cfec70ea9560a746388cb1e0e27ca4aa5aa2428ca7c8cb1d828d)
(br 98
(k 7 11 0x1535953c66aac9d8a9254b3a7a744453a14a9d90c1c4a9235489d5993b26a90d64c626a9d05d3f92e4e99aab9f84b97c5492a7f52a644494a3e92213a914a86f2466525b1b14aab54959294d32362953a914fa8c2464628436a460624688cfd52d5)
(br 80
(k 8 13 0x1074514546ed624eb8d164696a444f4ba6d25218e361d50b4658e7d12554893923acaa67a12b0331cfad525a516468c88399e304cf81c6d170858b89f2460629cafd158f239ea34679662cd0609348e0e6aa0c673e831c648319e60a0eb32329aa46c7a28cf19f03182b30de91a6ac748a746a891c1d660df1b20e4dc8c0dacfaca462666b2520f1963b344da5a31d9a45cc726c27e0646e2f279e85991b4f89f63a1446b0632a5)
(k 8 12 0x1172074506d818d5304a58bc9c4e81be4e9d1419fb555219a715658e49cd52953f251568d86698252b1c8387d529829fa2c643553a28a28d2234c91132a73e891a4f1926b2538a753e464388718db342250a444e29d54afc3064e0e2934d64a1f4910fa48c9c88891d260e60d16321214489f2be4f251624884fa0ca72367d42c654a2fd07085106489c6222c491444a583c659ab311792a8a41e7641cd50dec1085274c12fd144da0f3b4f949182838a58dc644893e4860e27d3224583270e24885d60d15662c5451111c53a9f236558855893a6aa457e95))))
(br 79
(br 170
(br 106
(k 6 10 0x2e4c549412325848628c583c7d271731bac9bc2f4b98d838af64a930c1538b9314a94892912a62d457b230c5818bf13695152b92469db157b11)
(k 8 13 0xc5145246229d23649d3a2a58ebd0a0a22b324648e0e41ca5a2622a74e89122290a9d4a2cc49a230720e41d235f9672520e29c92a46bf8d9f45594148511838bf8da257a485110909a6464860e41e22bd4a883a3669a9420d4a8d1372b9278383b966448ec8399e919c467a5636bd68a148d888a253a24b072367d0914460e955e8839bc1c4915ec8c2453a8da945e9568d93b1162919224bf08948a744ba32123235faf57225cc51444b9a6a506b63a341c60e4dce6445728daf5a2a30d2564935e919126bd598819669d2b253af5120debd126b34a881a432712a90c644a91b4bc449374390a357241c7720cc70a624d1127922b90951c50a26f433989b0de952b2718daf5a2c1))
(br 177
(br 94
(k 8 13 0x1290b931646d51669498e212890e2b39a83893662a45519195918aa8c8daa48d82245232948cae44889191afd472513768a324fe4a2332345c5c9a24ed8b373386897317a183ea5ca5232b923e9493548e6e5cb4547110e25f8b38c911545494652a629721cca31124a91ac10764a53548d3d3892a856889aacc5fb3c26d2323294c192c6c948c5928a98d9234648ca5e8a25442b44c50e2b949642274d5282b915d94b444953a5cc864f07)
(k 8 13 0x8dcf413ab333e373513d5093d68850b460e46cb9345464f44863283ae446a7ad160a944858a20f215c89bc851b68a3213a6ab14b992c449ea3214ad1a191f45d236a91914b290c534646174a512a429496ac8d433d14a315323449542cd63614262cf468a949ec8e0e4d4954648d93a6ab149dae622142a512a5d12a629b428c99629aa7d12a9a9174d4e62ccbf81a764a910a5518a5608a314ad18888fa4a88b15aad3))
(k 8 12 0x315225ec8c4a98a5ec445ca47271722e57a62d64449114a844a942469a88a549d17e8ca0ebd5c844cd45ca1248c8c5ca944857307286a8937acc458a2222ea542fa948d0e61c5728daf5a2a314549d3a1439084ba4f2183a36da24e9d24ebd22245e4e95046e4e952e94a4bd0746d1aa19e83f9073d05d9ea54a0a8a20e7a9b9374f58e4a4b6d15415ca3414591a4f433992712b458daf5a2c1212254898d844cf64e27b1b4983154683c7c4f5425cc6eb222ea725441edab913f96b1622d5)))
(br 72
(br 170
(k 8 12 0x8d222559726acfc6ab34668cd9a94b2a49aa16222744659b498383fa7582b313a5299a8c92513592b35665bc7d222a90ded54a8c15cb1c5494a33d7213abf13a8da4ac55182fd2a5712a6d0de3db162213a591b49560895152c52e5ab031191c622465822bc972ae4a1aa89057c45078c9c44ee224edaa95071aca76236719a9354ee060e2d59fc957e13b251c4525038d9034ea8c3786d4b92351b558a33c9fc444952ea31235f9114952e26d9ed55caf45489359883528b946d4614a8d276bd14acd83851a3439af582d1)
(br 146
(k 7 11 0x2cc951662ccbf1734d4a974599521bd114a9f42e94a2a4af3558a25caf33d661355052b1b2acd55f9b44d49ac9d666386f33c599fcbf81a741566d5f85fc6cab1419fb555233ca56382fe6a8541d66cd0d54b8d53789d5789712eaf33d6625c83a1c26e7e6f33d721575948c9186725e76a0c0c91c5c55889254a89c4858da533513a5c9aa55cfd7ebd)
(k 8 13 0x15ed131c5fc5c528bf598a5335a29902866ab3438d1378fe1a34d2cc4a692524959ec8d7e3445f85ecd5664d5294dd24689433d67a14949724642e8cd91d25662749dae57a0a99ea841be52b94658e4644ed7b2968c1c4aa3218e33e073d508c70fe37a5572254b6a346795ebd0cf3991f48d8e33caf8dcf5a2c1172282b90bf8fcf4ba083aa67b1f49c1533d50973293794918e4a5514a97a0dea154cf646d52a241d2a1c42f63e95336322cca91466aa5c4dd7a819bc599fc8babd8a16d8fced7311)))
(k 7 11 0x49d26c11235385593ac52e6222760e445aaa911b9184ec44f62a5aa8389d608c15cb1c14a48d3b5f3f8cf46c4653a6289d549ee22334a909d8c92a67a145153a7183848e7e93a7582b30fe162952941fccf429f442a36222c458a148d3344b90aa58388da4ea509ba46cf52a3582d1))))))
(br 131
(br 104
(br 107
(k 6 9 0x88ac4a52e4514c73dc8c468719398e12e42a3451c9d733b099459823989f30429642855c823437c850b2f4ed8f0b0c5234e64ec8d42848c6f3898242a7c5fa8e4f1b)
(br 135
(k 7 11 0xcd35ccc53b1c54e66284bd2942a666a19a6b28b08d52896aa4de2356e106a92f4378a14292d54a36b20a74966c6c5c854a34bd8d96d18f5d888c1524aed5452db4528a50de52db4fa2144c90b6d4699aa903ea5f5d4699ab79485496e7d11aa1173433165b3b)
(k 8 12 0x94a36a50b142888adc5b99e85529f454982428b1214e646c88ced8e8d0af918a1379292154a46c296169dca56ecd0a9638c52dca58d885534fa3042fe36a29ccb794d54b1d1a17ea32957a1522354e10a38d257f230715493b46d4e6f10a63a9442e525263620d8eb7668296528c8cf2fe368d12547d236388d5c8af2826f15e0ed5259afe374d14a59a362cd72bd12e2a441adcde2dcb35fb36c69116e9198e234bd33431623712664b6e22342dd9a5ed568b234588d334bd0cd9498e6b22231d1a5e894add9b559d95949c3e97a24499142856687d0de42a34cd39ca45487d2ce4eb90a11bcfa565232766b468a166b1e16314a09f45b8b73e91942d7a46a149686f20cfa5b51aa918a4a90a17e2150637db4fa5056d2e51a0e295968a1967712ab235ec9c8ca4a106a5318a129d1a4c9675256314e41967715bb36369f)))
(br 92
(br 144
(k 8 13 0xa94e4d72733317a9c943878d33163b2321e49d630c54697b39998bd0c54697b3943c2ce931d91a6c474d74584693a6a96e8b09d5bacc3e93a9f398bd2544d96f1d35d0a2f47d06fb59295b94aacc3c3e8c5a08a59bc75524742963262d04628c2a70debd9cc6c31463294fa46863a84b312a45966834e97a0fb390fa25d8a2cc37b153a46d64a28bdb0a4b274f8a7ce42b67d314b39fdb4af97e918d51f4a105d4bace7f498e8bd2b249a7431c954eb0448d2a48cbd4b9261166152a15af0b)
(k 8 15 0x1594745261e8ececa0a228e93a9b0a18e84e5431d8cc2c4e44ba331d858712dc2dd3a246469b14e4f96a24c5d4296f1b09f4e96e272d74750b0ba4acc879ae1370f9989f26c5f8b67d1371f222c50e2d79d89f2828cc76164743ea8662c4427cb627e4624d7e13f6735cde5053d4e61f1b0bf2145f9c672273198e91122244672716ba2ea643d1d1c48d939096858e88b1a68587ac40dea94f92e2d916215364e50fa1838a2c38a6e3e25d669109724d6227445a7ce2d7a4af42de1e466724e49cd146996e8cc764627c8cce4306b30f09f9e89fa2a3a23e910ea46a8693234d8a0a92854e4a9106b723a11b491239ca3a87d74a95095d2a63e9b9d9192325bd241bc63296325bce44188d4892d47542a98d842c742a63b190de9c8858e87d2853e0de9327c1bd26856bd2616c7))
(br 98
(k 8 12 0x27caca3a8b13e45925476764e616f908cc2d524750f5e923475f2652c2a09272450f2773988892c6464ab2a117b611619d91d85d04192a9998a99dc467e35c92a72710c9aca3aa17c8d73244f95b4dd933314e474d72c29fad84fd64459371d9bc8c4a8e2116d79284fa8c9ca7f27b0c2e429d0919c6722968247419b6138943390a52dd3e294b787d05f2505370b7879926b838933378e9cc87838933378e93764aa4324fa2f44da748dac88d528a58ece6431b23aa08de648aca2c9b4ee2213e5d1bc4fa1e27c4593b4da467f115e8bd13e649f42475b1531b4fd644feb622d1b9bc764222c91cec8da76556469f13b8f87b9189590b25f2d5)
(br 107
(k 8 13 0x5ae462ce16950a52f4b324225a957c97a9b9184aa4aa50e226443b04714aaf67612d574e2952921c4c14ac844c98252be44a8e2bd85ca44a8952f4b317a34df35b0279c5215e84f7c8216f74959a6e4649493a5428d3627c3797e4fc964ef99d827e467125e1ce46b324a49491a559e1664fc964f2124609e5993f2792be6169d1221ed3a42c85a74e6324a1c8d0a038a746f9c89b224710de9542d257a1669d123a4a552510a27438af6731990c6c8da4627c6f8589ca16b1295a60710e27d97c2c9cc6e324ed1b0858dc644954a8d89f91a6c4953e4854997c2d424e51b27aa4c8c52a3627e469b136d309f918429be764944f8df4997c2d2ac7)
(br 89
(k 8 13 0x9d32439992bf222275525b9398ca2c2159e17a66c643e97a66c965243c87adcbf33d3a1430f63a6c508735f8a4a329d31e3a31d921a417e67a76aa5ba3345090a765e5b93731e331d45833afc4f9226690f19abf524cb2912e0ce850f9489c57e67a7442852c959a50b1d37230f920c954289d334e22751d02c64739a2a569213f574cd64ca467cdc428e252673450831c67e9bc7632485271f290857e429d9389d4a69f394764b0b0a99e8c93344a85fa4d2338af632162508cf2829cc9d2a47583257c89d0bd9cc6467c96420c9448c938867a7464b35425310b2dd39335434513927b634e9395e9232dca7b259b1912613a5ece64605754b1c4a5528764a56931b)
(k 8 12 0x13b42c566669d89546617291195893b8889742c9b22d429d15b4e90f50a324e68a56d5546d0b8e92923292a748ec6d52274276372508d9cd1a26c4b6b291d6c42c6daaa14f8d52744ea6d0b08d9f49d9c891c6c5093b0b4fd152b2113e46d1da08d54889cd162244469a7e910714f923494a90b2431b2242448f89f35a253a23e71486360e29f245ab5b07d23e714f93b525229592885a147109f4750a2169f2451d38a7438866d4d222426f24e499c53f1b8caf448d414e91f49ca8923236a8163373ec2c244b13ec6c2a4912d63647c1c4de9191d5b9f53a245ab5b9290b2731b2ab2321e4993d0712452e9b2a64664cec6489f9191f92c9d2a1279ea543891b42e721c445c8e7a19c93a4445c764a9d11f4b9365ba163249f93b5542f9))))))
(br 107
(br 146
(br 96
(k 8 12 0x1f210b1b688699428563a94287292071b31d4a9507146c52ae606639f31d1423e446d370331c9b837a4281a6e36216931a69b63b454a50c73276a19a61a30bae93b1a69381ca4529232233b42d26c7135a1c6d2a6d2160851fe12952949b3290b0dad11325293b42d2a6512a489c6521c40b29369a558e29c91a7c4aad42554e1b5366f8daf44ece24ed1b939a62e4a1859031670b1396393b81a7ed30ceaccd4ca4d48dc9c2452a276c75cb4c1bc934a897a5c7f24d670ba79353e47f34e7a1c49a90b49acc4dd2f8594f8db1cbd8c84f40c1bce2bd0a13d926b309338942c70713da863786f49a55369d)
(br 81
(k 7 10 0xb90b92953e2958e3144ba95a21569f05fa74ba26cd152c7df33b04ac84d16794b1b0c5488a11dc9f7c842b4c3d94b1926d8e18a4ba54a517263a368568c8c5a94a25c8dafc5cad468972a50a58d972c52e8712c47c99e91a863a2d43fa324da942963625d72c53e81c4ca8c8f9295375f18a8c9372312a122712549aa2df226b1b67afd3b03)
(br 76
(k 8 14 0x2f4b322c5ec2c4a89722d7a650a1818a17c891acd035a8698a1a1881c257e6d14a7d4a84da167d19417e699b4b52b8e6715eca44f84a57eb0c2d661f34158452c858a21681afc27e4681832c2d676117e9b85fc0cbd27c2fe16b3b0c9ce29d0a136949254274e335123a4c2d66444a542e421233b42ca50915fc8df2ab053cbf1de9290c2c274e25096b5fcd5661369aacc27c855faf426d7f0391850c0d2152c6c36891c265a3e8d329e714e90b13e4a936d35e8d315669a5445a161f46d4da854ac71161670b398529b41cda64b8cabd948bf2cd2305350a832b8caa58d8428da0da9b69a958ed1)
(k 8 13 0xdab12d44ee06a5246819039daf44b4bf48d2a1c438a45235eaac48c91c0d2a40d4ac704a93f5eaac1a73f5e9a2b91a6c79d855af45eb1c69b464617a650a59db1c93a6e34e7e34e76b981858a54d1122509a249c55a9a5fdac3467b779aacc2fd0f598a12c66a8189b2c41dd3e2e4775f9c57a2a2bf13ebd68c8cb7a9e17f0b26c715e9a242d278183897250d664217a71162d113aa19ab3c1b66a4647726e420daa10b395e7a8368a963685))))
(br 140
(k 8 12 0x1353248314e2f4d15c93534506a504eafd663fd8e17150cf49d4f87fa0c8d6895117e7fd257b230911c60631cb3a4a6a27453a94b990841a95a34d0b95e92714a5e91737818ab9193508352b4452a46bd8d8a51f462c0c52b1c468a712e8352b4426cab3894ebd3dc44688bf3444db1e465ac2966e2b93762c460613a52a6a9f31c4694ad1067afeae19ebfa7a6f038da8c389720a685936930834693b351724ec853e46cb909316323aea4229e6a9d5993d4740e293a58b9858711bc838da745c84da3641a866a8d6389123683236418b946d0b3d0e24dd425c82e53f1b41a35a252c328b327d121bc890de3f90a654dcdc236514f89ba36a1d9c49a4646d037fd45367109350e968da9d7ac1)
(br 96
(k 7 11 0x1371d1369d18e8d2065984dcdc25d36a75e84f98e8d2067c98e9b5096b1f263cec2a92252aa61be071b2369f91b9a89d7cd0d2b3d051b4d8e8193b46e42b90d32e8da5353da1890a6c31cb969d348d8d36387f5ccf54a4dc17d8ea32e51a1fe699ac5994e7b0d340dfe9b13e4689b37c6d7ad1)
(k 8 12 0x1230a59dc8491b1c4ed4a31e46d117aaea6a224b3112d31421f52b23a4845af49dc858a18a97129aea6a65246295a6c768a645597e629a2484468bad12b69b97f03448c549c9bc0d4a0b5295433512a50c0c4493559d2427b034492152b145f88d2fe9a5994ad14c90352450ca6afd2a56d433509d509732126a4d5661bc8d5286f2fc52a369ad142c6c5985f29c7b0e6995e863cec9ac6c5e967434a8951a6bd18ea35c93b46c5192e5293b46e9b2112e07145aacf6bd6283d8a52e5175b0c74dc8c29ca3294ca10ad363845d0c69a4ea35ccec51935314e616f5fc844697f354294d93c6da311))))
(br 104
(br 143
(br 135
(k 6 8 0x6698f2326aa185cd0d0a31cf7112766393d2868d06b9d9fd72b71362dc469ed8e50d725eb04264854d8bd08553936cd7c89b6081fc9f2feb2bd335671b)
(br 79
(k 8 12 0x5bccc4c98208d2fa14cd5bc8c7f8c71460b64ba356eb9035a34cd5bbfe660b74db1c5bae46086684c9ad1b355bbfe475b0e66393214b3d1435ca344689b7faf58214f230915994f45136c705f46891a928d3588d53bfc182919ac9b46ae56f4b16e28c9e91ac135936698732e57a17ac10bd35a8c2e4c746863c94a766adeab3b0f9304a713242acd7a16ef92cd9a2943bb051a26ea5264b70e6c15086294b3d4b41dd828d0a52cd0a5bb34b621453936a517a66be49e91a29c9b5eb04de2a48533437885334b75b2cc5e92a66be57f1b)
(k 7 11 0x3e4a514a46a9cb311b4692546d7aa314a14f4d468a5a36b318e9b11aa766adc14ea59e84dcdcb94686b26cb35eb040bf5e99b2931e4a31c2e8b95ec95463fc46b1cb914a2cce62358e5ccf49d8b3399febd6085b11a7b0f6b31729b5b8a69f22f582af0fe5b8de9b2cc5b94d3d8cd7c8b759afe3763)))
(br 146
(k 8 12 0x59a945f9665d1365997e6d0cf1bd7210a3998aa3146b95f91b59af414259c6d7ecd18e8d8a1237432cd4a18abf0858daccba12e3990abf1722fc858dacd7a48c2fcb342ca4c70794d97e0ee8559c6d9a9f0a56096e1833731c4854b1b418678deb92cc1c546bf11b608bf0b339cdc2cd7f1b42a7d7a2fc2f64629c9b528511a5669f12249e3663add9b551824fcc1a790b137a5a36a718e25ca9968c736a6c978feb35291b629372e51b23650d729b042c6cb9a198abf10b9497221636b35e885afc5bacd3710b59b1c59c6d9b0f)
(k 8 12 0x7fb354d30491c44429822dc9194a853051a294b3142529668566c6c2fc2a4a15357e528bf59a1636234cd29c949fe8d8715352ebf12931d1b66acd6e166bd13659d8d82910bf22c7fa469b2cca3888a50736687fd6d4aa707f9728d1fecd91afc336525cacd6e52c1ff434697a9b42d823042f441a6ea54288d2f5829b028a850a1428552982a719a3345e9450a67afc0fa834285397e855e849eaa284912f6c68566ace369f)))
(br 140
(br 95
(br 91
(k 7 12 0x28a66c6c8d866d245a88d58d6e46ff2e4488714b848974c944a7412e1ad129d1034483ea2c6693a6b91bfc4b84492f1f4eae6b611238a744893ab98589d26acd2aeaf921b3c8e369f1438584e6b7237f93313f2322c8ec2d720cdaaa247fa4f238daa44a51b6687527d1d0751764a38a453ab3)
(k 8 14 0x2f49f15213f555e9bd350a19c866a7cbdaabfcc90144df55548ff4f895648a93dd342c9422549f0faff908cd1924f9f44e91a66a86061569107d28a7d7b232be1ecbd9c89aa46bd3352224c58d275ec8d3e33592b3136b59034ceb62f49f4cc4f9930317b1b4488da54bd49e462549f13e9d091326d6ab0bd4aaaa6493f1b598a92468daf419a3ebfd5246d2a5ece44ab24f71107fa247fa369162864a14469174ece4469254e89b9fea7a76724963a1129d64c0d16284b91429d033d3b5581a442ad032e93ac94a83fcea7d1567fa343e91a9123662b245098a92c755250c505110fa1ad1267a453a445735b26691ab62759eab05c93b39ada870b1223fd274499f1b4f86924a9c9442e53f1113a4699e1ac92a365133d3e8e9c4314ee3e84a8e33926e38c46a224667ce5163145c93b4392a457aa3))
(k 7 11 0xb347c4a91b274cd548cd5997b2720645d0355a374f09fb2552ff1162a556152c988a3640c8d9721854b4f2445ea071d23aff4d82f5727fa6c7f9ec2a5931b53a8c4d8ff1722e53620e371f122245724ea36a74f86693a525231b2229084548ae566b7))
(br 106
(k 8 13 0x54d45115042451d54d25171518ea6f0313e64a3a3249f9084da457a81a5c8e96e1569dd45920fa26d7297908911922ad3e26c6d48d452181d34476a217e4da46923262e26e4fa7b612aa26d22648225567726e3b5181c8c9d851ced3e819032f429e3a2d6776493b47506a93d89f20691851c8d3e48d03649dc51afc1fd52835585e8a154c7448c518f66f548a8c8cb781a4488a465ba7d373f0da3e830899aad3b46ce250d6444adc849429ec8d3e07d5396f414f61e2745087da8cf592f9)
(k 8 13 0xfa4eaa4bd1fe2cd3a910bf5593a4583b97f4d1fe9fcf49d54854aad66c921e5052117a59a453a28491c3caba7d560b3559369f0a1a49172cca91525ebfea31d13a13e4bacca8a427755b265e2cc2ccb64d8972cd569f08b4e9212a5570f1fe4f55626b614eb26222cc9f0a752966295357cc3c5f9125292d4f566c98da641f55246c3da36bf26d7a46c4ec9606495111571b088a25568dafd3e45ca4aa3031565ea2e7c8b5a4650aae07258e848d03559dc2a4bf558a99e93b1107b3e57f1b64a8c4f96645a760bfa4a4521818c93e448acc4891629e769f19303b08c91369f7f89f1370312e48916242794dacd722fc6694a296429f0bf3264e668cda4a42b31665f93d2fd3e64c0c9289d3366aa0be636b7)))))))
(br 124
(br 98
(br 131
(br 106
(k 6 8 0x92b4ca12fc4b942af0539d97a2772350969504972aa50a2d7e9f098c4c22e633b9ec3c5392a14e4ac6e620a590d6c1d91f319274fcee7ac9)
(br 142
(k 8 11 0x25ca11171329c9186f21da62154f5b21e25d7e3254f3b111222819d8a114e5a9424ec995fa064614a5a89b53a05a7452421214c6bed343e2643e760c98895f29d5b90cf53b4c6469d085b581bcaf2fed745458bf2bc9f13e3a9325ea2c5f93e9b918811026b15e0f61e5f98c8795e223455fa2c5f96a64a624088150a7e773709b4fa462bc9f5a8af1023893742a7d92262538789f2648b0a1459641e5323d8a13a89940a6d7f1b)
(k 7 12 0x2d49184ca7c7598afc27e4648c5284fc8e8b2140864c8c4f992b5903219b848d7e9f0a0c85a628646d7091a1536446770f0afc8523ad93126f119db253b3d1a642ca3a648daf53b5f8d3276bf29a811475fc6cea504bd022c6b2e94b379ea84504fa5147d4089fa053ab5039cec25c8b4e93b39c8e8a48c4588b399033b42e6e1026722c4a9ce36bf4f850902bf09f28451afe4617c6f116bf69a75af25)))
(br 146
(k 8 13 0x2acd30bd8584ea8c992ae26bf2ba1c4d15e86ac4c46c51b5626bfa39d446e6e69852a751b356262dc46d3a9915ed55f84cb4417e9968d043682be26d54ea867246c89a1288b5485a227daaa0c4c9462d49dafd3a4ec9da06bf285aa2d4bf8d8bd46c2fd3a9908921271446aaa0942d52465fa8d562f41a65d2f62285cdc146bd5fc6c69931514a35fa75a29f2069ba36246991232757ea355903146ab13a2fe362fd57135093727f4528a1c4514eafcd3102b502cd2e2647cbf9d8aaab31f13238afe46ab88c741cd2e519a6284a35f84fb4c69942142675fa64a39b8d109f2990b68b4c20e1635916bf03dc8da2699035fa8d3a47c9f0a0a2e2627646bf2462fe26a3276858994fda6a08a9918a95fc4556d7)
(br 137
(br 106
(k 7 11 0x17aab1393f94ed309d2f68e264bd274a19cafc08b5ba2418cab379064853145afd3ac914a539a65f9564e44c57f0f15644840cec44aad7ec94ecd42ad7e2a488a634b5544c9176995650ce50606398a0c2964231cec16e832fc65286628b246abaae1e2bc4aa8c1ad0ea90a35ba145b95e5fa2c539f4349561ac8b5b8832055e1a47d2054e2ac1a6728b5fa75933d)
(br 141
(k 6 8 0x272bf17e9c8992161e2bcbf64857ad4345070f132bf66cd45794226f4f0fe9b5a89cabc5b88742d3d9229e2ac7f4da644d96e5449b5388926cfe85878b708b54a8c4d96d444a111731a5a657f1d)
(k 8 14 0x47468871345415f87b2bcbf5084ed7ea164a74192898e8af35e7a1943f9129d2f57eab1fe13b353fe1e1fe2153b3d6490f2fca127ac90995f993450815f90f508a1205929d9cadc5f9234c5064e42c97910f6d4497ec91322656a52d56cd9a82a49d2657e3fda6204ffaa95555a0c204ff6983fcfaa35f8144de47cff32a149183f9b9fe3d9b556d714b297177f87b22c54cec5bd2d3a14a7b0f651a7556c99e89b2a4a708322d7e990fe2657ea30a2a653b3282dca925cca995f8a72fda65556a810a24fd4532851132655f8bf6996a1ec2c9128764a74448856981ee96bf17e4db4d3234d7aff0fe0b34b3d838a74b4aaa5aa048928c52dfe9915353e72a596a35d92aaa14560a28508b378fe5187f2ccc93da243da04538ce3f97e52dfe99beaae3b11)))
(k 8 16 0x7f95689264549337f8513253b48d56858ec444dc4757eab8191d17e2fd238e99222c9b87a740b5a6a6d3e64931193338ebfd6e27cd7153419369dc3c43c9f35e76bf16b6b93251a82878d71eca39d96b1eca32d6cd2f43d946a591aac7f94b0f73b4e96b1ec51a74a555b248786bcdc4e99a2d6870f0a74f4a35593ac99dcd42d69f26e144c9b5a147b0eea35585f947532ac49d47379d85667a9d17a4c947371595467a20438a8ca8a16aaab91c76220853c96b0f17ec913e16ebf64814f6f429533187a742168227d6a4e5555f8b513644a0c4cafe1ecd8d844509aaa0c9d9412135555941147555f9429f17e2fc438c64f53ea79d8a6a0cbf8d8530febf09d8da0d570f0ab81887cecab22455afd3a2fd0f4849da3731a694b2ac2a49f10a6388a2f3b9eb25ab1f))))
(br 104
(k 7 11 0x11b13b5157e1af3b46e4e09d6ba56161ae651ae9d69c1c6b8fe275361d449ce24d8a3276169f09d4c94342c9b51a4483885a7532d75f90713a9b146bf27c52897294ca2169f399074eb5da72509920e6a23f355f84dd151f2fc46d3b9ac3e2243c2457e29494a373587c4d6e16ebf14521e9538a16244a55bcb60ecd)
(br 107
(k 7 10 0xc94c4c10a9558c92ae6311031e7691a6c4098ed350c1c136b109b63b05a622683b4d43250d325d624c8e234c559ec8541c83a567a4b4951624de222be9b42d826521626cf648ce2ab095195321949d1234ec1c9b9571138afc4f90b17f119b84fc2c4db044dc1d8e13b07145294ca4eb052a136c144c4f89d5fc2c5498e22c9b4ec1c549364f9571138b4e4abd)
(br 131
(br 95
(k 8 13 0x14549d552768593b42d3a2a637312aa13754cec2dd531b98c744ba1669952216972a46991b5496f554189b2a48dadc859369516ea14f854cc4b12244d96e939a6a18ec94a289124f494a87d1c43887d13685ace6e650919d485acd1f38a7428f212c481a4536162489f55206f54d551f24eb338c6e4abd28a5147d1524e9c45b8b74e871549945b9323ead6622053144448e6288902992621119dc3c879325ec8cc99e93746e5a714ab345ea3e09f5ec8c4dcee5a334a2a7445ad44c885b253a5a941554b5a29f66234c9b0975aa0c4e97a911558185a53149e36b715581a6cfa2dd272ab0338a7e4a24e7126c34c9b48849e766364a9c55616af4a89f027a6d3f2514792a744b90f458914d9295b9a627691a7cc993cf485ab29889da1731ae93b42d2e46cc993cb542d5)
(k 6 11 0x9f4d91b5ba8426c92c2d2ebd04c61699509272a52a11b98aa48793e9b8e846d9ea911b4fa6c6099e25c8549d3f0b92ad46490b0852dca533e370f324b59888721ecf21e64a1443d2e649c52acd))
(k 8 12 0x813a9f43aa74102753ed544c942132a896e651f6221432916e9d20654c6e4b1d12946ca328b11155389d41c49d4c9551f47151a464abd10f9a91d4d66226a2467b9ea5622045939116c94ed14ca1f56b315bb3432448992cd9a84c95741193110cd878a5a4f41488a32ad92959e84f5929d06498d3a18c6d5396acd0c94e94126a85d542447155b259a951412d68eaa8af16e9d648a72bc48a64a0a7422d6ec99e9f662254a5cc4282919387524531a59f44e89d48841a744ea463e0fa9d98ce426cfa1123e8e2915ed564a1463392913731489934509b5193933a1f5d08b989390c6c94c66a1267519c26cea339174792a740ce8b8788b1169d1167d489352dc3d9572764cf542d5)))))
(br 136
(br 98
(br 104
(br 107
(k 7 11 0x27a5d0d2950e68d03dcb636990d325d3213ba2a051b3fd1aa70879e87fb4e9a11b3fd7e69d342fd472d34828cf44ba372d4caa4459453fd2e46d4612f3d0fb8dcb532a50974c91b428850f69753845b4c408ca3da5d4abd)
(br 135
(k 6 9 0x12ea7294988a54c5329d16652af4468b34293b8f9f6cd2a64da768d9373fd1b8c85eacc4ba7e997dcf446d6e53d3b1534b9074f84ba94b3a7bed332d1325e85ea1485a653b25)
(br 79
(k 8 13 0x7f99ab70e626e7f97c8b946a58c9234b60e8d05eace865b92320d1605f96c1e769708d2f68a4dd4b23535b8846d353b0e2bdaa846e62a29ff4d45c0bf4542af6322f4812828caaa9d9293710b4ee6f2d116204739dd160ebf0a72f50a26d3b071a58a79dcf63e2645f94e2f4e29d92b4c2367259c5f8d846af61213b219d8a513b099a82f66e732044e97b090734c9390e73751cee5a14a4d0734c94a7d0e68d10a112a5519329d019cbe38a153a0a38fa5d2339af68afb)
(k 7 11 0xa74dca9a329ba5c53a6ed311a1031311b373192d15396c4d374c89d205075eafc4c84ba65522044fd2f4b97e995987f17d4afb052a3425c7b4cb366a2367a19a69cd53d10246cb75285f1fc4da6abf4ccb67214a4d3344ccdc3d9321ee5aaaa764a2cc2bd3a8d8a6a2f35335fe7b13622f4546cff52ade3213f1fd32a927e3facc25d024eabdf683))))
(br 129
(br 125
(k 8 12 0x1568ba7e5f85f11aa797cf45542f91753c653a232a546cd4538aa994aaa34a293b9ea4a97978495aabd13a4f55597a9cde2a440932a70811ee2eb33f81be4692af492cec2653a469ab395fa442acb313aa72fe6ac92469b8bf8d93f12ebf9a84b96a5ccfe4ad713a41eda08941eab2f113375e92f0674d846af513372368bc666a16683a9c55855a34e22ad4e2352b5106aaf6468b8991aa4eaf65e5f24217a71254a791a5f3b9e89d85ea74d59f94c4667e6727e144b59dc1c2e67e9ba76d704aa76764de9a06d6a9f489156855ed564a9f)
(br 107
(k 7 11 0x9fb4c8ec642b6a39ecdc4689ecdd6a4759226c9f1eda625c8d902a927c9ba8d7f3b14e16b074650248d192aa8cafe360a2bf324b529c39a8e6e46d37465ff4d24a4f52591892d353d9ba6429c9f17229cf6978c89726c9f6988b25c39a7d7ebd)
(br 131
(k 7 11 0xce4896f190929ed7a0de9fd3419cbe26c4dcfcdebd8ca5cb525e1329b53b4c6ab2406b9d944992aabd468bd8c89d933575a9929f13a339226494617a9d204d54f8910c64c8d55ea7c2f49991c75164cc8e84093e37af6ab234d939474c911a5e91d4089f6ad5676bf)
(k 8 13 0x335565ea7ca315208533a5d7a19d574f0c926e5caac7b3f8970ceab1567b2de7e4facc4e95649dfe05caf51a55d3ca99567fc74ce2dd4f12eff4889d1571d6484da34ab11ab74fa9c2cd225c414463a6a2e5157b5b4f992274a9a04ff2ae3a2e25e89d2f6b69f0a20e6975ea4426eada253ac913a7f9571d5188ea047f9350d31718d3a27d1d40d6d6ebf04693b19559a61f48ca748d5f85ea5cd317a59840a5c37af6aabf4883fa641463da5d7a2cca314e599ec29d025999d57190ff4b94ed304e9328b16e9b0c64ca8cab4485ba04ff4b966bf8e8538adc654f4e844a757f3514e13a4c9568b5fc759313))))
(br 139
(br 125
(k 8 14 0x2329116a5351a5e99a0913d947191662952e29553614e826a76692724bd151319287a9487b3556296373510f5294f28a7b8c8b920c6789cb42ccc614e655288312e5495e2654a5154f391459f94a9f29f0f408b329427cbf17e8e2a5935b16a9507b528c9a2a9c91a7264c4d3a07f33ce497a3651a7c449663694ac92770f55cf43353a5ca322a455a5c2e52ea306997a894653a5154d2f556854f85f0b27f04097b4542a8651a7cbfa3a1f2509ea6a9f4289f548ab122a717aa30da9f1619294f9eaa67e324bf13d549fc96a8a9f9184898c9288790648cb69e244b0a7e8b3f4b8549fc41895495224f61e97096a973b9ea7d4ad5)
(k 8 12 0x14a40adc7b08520d3e64d6c3daaca293a2dd72326b63347b55acc50ca328a5bd2c348c6324d75b4e9fe0c9ada8c7b55afc4e97252daa4ed235587b2948d2fca5b4d19488102b72dd2c4696a6997f3b2461259fc8ca64c65e1dd46ab4f82567645a7428d2a4f696d526a28d4b4ed239eaad931f23224abf4645048d5fdb42164613a55a163216ebf1fe5fa5cf5061065fcb42e52e69a325f88ccb5451193da7496ae49197ed541d2c9a83dc667a4d65a0a79f9667f33aae72254a5854a968cd6d3b3514b7f843aa5aa17cbf0be17d5e5fb551655c6717ea355cf417cbf459fe2a45fa2daa2fca755cb59313))
(br 144
(br 125
(k 8 13 0x409567b2aa9e91b390b9438a92cca7aacb52048d1560f52abd42831c1c4e9573f12ea510e9689d1ce12b34cc3c2350ea697a16b4d29a4f5565a97427aab84a341848db1861aaaf50a29a9ed044b89d2f97e839128d28269a9425485236c625461aaaf54641c84a6a30a5c515094b91b4bd668398c9692d2133d559452cb094ecfd329f15527c2e43da052eb5a68a51cc2e837aa54aab14a2887d5aa067a25c4fa641c532a9968225562469faac9faaa1410b554087b55972975eb5c468bf2253a25427c4cacca58d8999b89f9d9cc2653b4f9529d0b3224ba368a952aae7ac9)
(br 131
(k 7 12 0x6b93e4ead42653e35c9f5eafc8e9aed314d4e9aac9025e271d35d023253a12ac96a9ec4750f56e8243cada7cd79684ea644b53a6aaf57e27289afc389722c8712e53f2343d1a09f474d740a1c995a85fa5f1d43c40972d769a2c9694546891c750f4e831a3446af5726aa6c4b52e2657e5a9a62bd7a25a9734ce624a9f2ab1d3253a2d4d313e6bcb57217f55325ab0b)
(k 8 13 0xbd5f96a810bd4b94ab912d9790f1ee9a9f8a952aac17e55c6eaa2d541059aac59afe37554f8a6855974a59e8d30f6ab5ed042fe37556b89d8bf55db48dd34083a6957554de361166a9463da96773d64859822d0ad7a6c6c9a84b98c649aa5ba967b3b87c7c2357e13255a6e1ee473d2da9ece45f8d54387b3555755418ab14f4bcb4d30895489745afc418974d8b52f93b264ab5f97a0f655d55533f059548830fe9b15e5f09d354bebf45c8c3396e5a94f558bd0be995face3a16a4ed727fa5cab0b93fda65a9568915228ca922d32558ab5eafdae22cb315245966bf0b215659548295aa4e956591051659cf42fd464b85fa74ab458ab59a259313)))
(br 154
(br 89
(k 8 13 0x2fc8e9924faad0f09f5aa1e5ad7e1b5931b11b2e853c6cd228a4766f0b05d4fc6cc620440a5cc943819c9f34a74408a72af0b2ec7434b3556514ab2fd7a2f49299a5397eab0832fe9a5597b1b3d885204a514acd17e9d5bc64438812f4994b825e3a995a857c6d920ca408339228b20d3a99132388f6bd5f864c7c7f14e2a73f3f99c338cd3d864a147ebf55c4c4493a10eaf419221566d648cd0d22d50264d34669021364f99c4fafcd264aac1570f27cce1029128a9f5faf50a19cbf12f3390f3257e8512584a7d32fb)
(br 94
(k 7 11 0x35e66474d79b89daad1b10a9b8781c6ab1b1369da5c7b5f83dafc559dc1ee764ee7e1ed4a9b69c7c35cbf4f956514914b84da44a5518d747c8e9233346cf7191124b8b7a74d53fcbe119555567b0bf2fa8e7e2fc97488a72949f93f2fcf6ab6bc4c35522152bf2bc55b5cf635ca92bc549454250a9f4490f1af4513d4695b429324bd2544c2451546408951366d6aa452e25c3ba8c6b9ed4afb)
(br 84
(k 8 14 0x42c5fc6c538ff5f8a39b98c9b864cc6368708e9747b5faac17ed34642fd3a8b1aa7fa6cad93e6497e43d3641aae66464b526241b24bf112ab8d88eaaabf2d22fca3aab4c22e862982ea24a58dc3c3689d2aca629cca5fb26771f0718e9123690b3fcab0c92fcbe36c6e623252d1a61dd56a352b5c9b9aa2fd2d297197f86bad49b9aad326e3490246cf6bf0af318f63797ec99d89b9fe9711d33464a757f314c881192d512e14c7b699929d4391922425e3a28c7b5299a5955c4c3686acb44edaa6d4884ca744c8d729f0f558a327c878a36b93f619dcb54a46c4b8632941c48329e773fb0a659afb)
(k 7 12 0xbf26e538972257e14f1ba698c53a1c1fe4e546bf44aac3fc815a97e26e5fc6d3b5193734c97102bf4c86d24a9ba3296a5d56d710613a895f93625c3197e107416aa2556324bf11a334838c96a29d925fd342b7410c6ff44aae365548792e3254b3d21e649a6891566aa6c51922698734bafe771f1566a842aac9134d12264a28969de12ab03b9c48955b552e5353b12d9db554afb))))
(br 159
(br 94
(br 107
(k 6 9 0x8b14e850a99ed2e3ec3d9f697538bf34c92bed52813fc359167dae44a8a28db254091345923173190b929e321ee271d17ea7c950aab)
(k 8 14 0x46a1e5f9a68506f18d7e24a5369b5469a460b94b9bd22a322c4b9aa23522244d55f892a45a67b2a292aaa6a9253d94614c29b561e246b307e29b543ba8d3eab1a65f92e17f575589b2adaa11246aac55a14a925cf634c8d0be972fd4634c1eca34da5c354f6bf48c4c17c9f9d955586164249b2ab3b8791d0a73392281127a292d476b61bd2a9d13ed55f89b28c9743c8789b4b97e9169c1c3393e1fe9b488b92ae4a216670b94dd362749b27e1629c9f19d577f25f4b8e89712e48a554624e4b840a9ea71d1664ea44f71906a9bd52274d55f892ae41b64ad54b842a9c53525429528725a92884a9f2d495aa9787896c2545146b90ce51aac428891f4774b91f48e7a1b477152a59c65a1123b8fa9792b553efb))
(br 84
(br 142
(k 7 10 0x4c44c94614ca34d864a7464b54f71f0a625cbf5189b1ed4e4ec64a1cb3130c934d0e2e41ec9b4bb56761ab5585c1c21c9b288512cd023fcb95181254e9d3fcf71907b5996b28c7b5f919495ae48c3ba461ded63f07192a766994c0ed233b8e2a302e9664a7b8f85328c25ca6339461c4873d96626ab)
(k 8 13 0x6d175721236b9755614a7b3547d97e8cd1c14df64c5569f43d3a21e8ca744fa1eab66c9434d193262626e1eea719998b54645a9a6b91a664a7441d1364b550e2d4649a71f48c7fc669a1171f44d370ca64a74ff4c891a6443866ad5328110e4ca7443b55f60670fcff6ba1e1ae5d8cccc172d36bab3230a8d55194199214c6728daf130f61ec6d34ab243d4a1ed9afb55cf442e9a2ac912267da0c55b24f61f6b92ac5c9fe911f69f276a68970fad3528a555b5c55b25462ac649af13116858c94ec1c26e8129e9d2ace243cd7b0bed3221cab3244da169d891699930710e8995953d5621c7f0ce831c50b9dbedab2d))
(k 8 12 0x19a96c1c1ee3b1912e2757e64c4c96a3b0b07b9ea5afb0859f6970fb4fad50210ab50ba11685a063a09ab796a5cfb5ca1c668a2afcc9838812dc7b1025b8f719918972fc2066e5cc66162749733428a512d51940a144899a4e9edf74d25a20eb58e8fb4e845a16972269295b5163a44e5abf10f8ead4488ca5a897928aca8a9796bed02990564d29f19cc9a68339b48110f5a89f19e325d0da4ab267a12a6913e81668c922619d2f8ca063a4b44fa05322548ec7c4a8fe5397f1316366becf6ab)))
(k 8 14 0x2fe8b550715f8aaafc91aad3e22c91a147b6b8851c45998ca587cf428c71459232cc635544b912d528c9196671559232fc38b4cf71d2b628b5591855b5cbf29d2e12abf17e55c756625ca551895097a063a6ba9cf7191335f9a63d869a468ccf491a334528a516f68cc751622c938458eafe7707037a2d7e48d0724659aac539669724641e7646516bf8e8ab25c5fa2daf1310748d3e1aa972bc91a362548da5e63a892f9da7c546468d842a9e5ed70a72550a41ce22cc2a54f073194b0f9e8972bcbf12e2c2aaa25aa9f07b4bb5c3552e52c3e5afb)))))))
(br 104
(br 102
(k 8 12 0xa741d2315b89a5c2f50a21532bf0b31329b52bec1f465898af9187b144992cd075f852bfc4292a1654b4d12a878c863cfc7f2bdf641c898b757c8c235525984ecc532bf13a4d55221d6246cff18c7f8b35b8af3dca54b1925a5363610e9d31e7e25a993fbee8e8320e12a14eb7a2c1d259188320e4daf44d8838da9cb308da527fa0d4ab78c88d026cb3458ca4a83af492adc929454960e995fa7c5396646457bed2a1664d907191669b92a41bed4a3ec9d9f7071061073b8384ca544ca0df6a5968a1a5c4d92950d06a5237310bf25c8342acc8da771f0953d8854b863a6c4ca0d4a12e41a1566fb9a9430274b279539061ac7b5f9192dc20d3a7b59d2c1ee525e9290f2c791a6c295064c57e1068559c2e4b0f)
(k 8 12 0xa72cc9aafc69a170712742e0e29451a55f612e29d82ff1a71f07325d3256c2aa544ad150942bee6a085aaafc5f89b8fb4e4a9f0d350d3b838a512e957d89514a9b236a714ab32871f04fb3cb3b69378489f2bc9752bee6a0b95997f4317ed313a465234283dccd2e1728569a6c5f9670b92c3c133270d34ca5e8a25d2a25d4a166bf34c5f9a69922cc1032acd7e27da67da1422d3b3ecca970651f6814b93726da6a59a90b0fe8c86d4da5c4092a4c9434649b21618c5b4dcdcb942afc0f69726d62528458d6a55cb4e4ad7))
(br 107
(br 94
(br 146
(k 8 13 0x9726c4094a7b12e5594e1fca293d368516a42c9b4b8919323dc0ce62a47da164fe33039496b0ca33c8c54bed2103f1cd0a6093b42ca61bc59afccf039b9f42cd5625c59aac31afe163f8814d8c7838fb2fc9da4e5faac328575f9fc1fc9740855a5cb22ad229b3d8fb2d43fafd3213685c3c26e6eb506f19536fb60a545a8fb398fb1533f26620ebf17ecf9d8bf34c48bee7f03948fb09f2b2bf81c8c5f89f22d6acf16a2168540d7eb39b8539074fbecd36381467f232329197eb307348d2a49d227b559c454848952fb4f80d73f69a94a70672fe7eab04b97e0bea569a2c2a646ab12634d2efb9f8d32fc7da5e077f0bf858bf3fa550ab9)
(k 8 13 0x3044d9a745152851f62a55669a9425ca92ae26b50d32ad0a18e55a16824685557e69c4c818e64b9824250b3714afb32833a3f370a532957135acd43992e3c9224e4734c846d7e44d57414dc9dc3c4889b42932fb9aa5421f0711a235520979faaca569cf422e275542ae45c98e16a7129d133d9452d44db04a285ca950320f1318e91a069b14e38a2659e46ab2669bc2efe852268198e44ca7a99ee3a14e2ad668514ec122653a6e4dcab9f841a689b29d8229cf6891661fc8b244b53d9c66b19))
(br 90
(k 8 13 0x4a973212329893155972156994b8991ee4eb307d0fa718c84dbfcab988439742e94a11999a0e699fa8d72a913559a06549351ff031fea99881947155acc1966e7f87155aa47fc0e3249c8f93b11a8b0a5236aa9eaad0aa917e9ec8469a0e10b0b34e624cc42a2e33035cc74558812e4ab428ab4ba4e2676b48cfb0e23eca40bb31474e24aaac22d0a1751f51ae5522a40daaba68ab8e9c41b6525bca955a566a137a1a547d13233d4626cf61f74d12f2d38aaca6829a7c973684ecfb20f0ba69f4609b4d2304a3528a90cf85c1ca32eae64205d4dce24a8c11eca33ea044a82069a71368a92050b3eca41752a5286d0da5341d2e3053e24e8c9f51d51ae60725)
(k 6 9 0x10f32426b13638a354aac819038590318f0f2ae6a2ad533126e81c944fd037f88ba98a98a77fc0c85b1e9a67842b1c51aa557190d331a766788caa5561a703093469a6c7608ab15263b4d46b9)))
(br 92
(br 106
(k 8 13 0xab2fc8ba06d30ab8ba06112bf33d7a9105fd0d2a2dc52b4e2e16f3d4b552830ab13651b4d7a09dd5536d3818b50a79f99ed354c7427685cc65a4ed438791d11d43a6c8ec2da626e96a469f4741f5a621f2d21f3da1a2d0b9085fa3a9b12e54a7d7a2fc25cd38e88b4f9f6070727609f246c227c914da9e6d1224fc1c4392a50e9641c8769a0e5a27c8d13e21e4fd74db2529e6996153c8354cb62e5b44fc96064b49f84db3ec7250cf81836a5c3699e9b0e2378cebf9fd54548a94ba4b0f0bf41d1a4d89b2250754a7d7afb)
(k 8 13 0x4648198e4db4c639034b89b69cec5487f34d1981966ab0d333b3c31c9fc2e9a21ec79d92140c4d916d367c1c599522a5214f9073ed461c44094aa920e19efbaac8414a2ea15f71705599ea6bee421024a952fb8bc3c7d8fb2a467c850383a7e4a33d030cf5982accf3f33c9fa8d5233e0713085a3e98cfd5242d6613e9b81c1e3ab510f9283392e91a163a13faa9472511f4692342d5642d7e33c7d47c097bf94e7f556987d07eb38c8549942aa5924669c7cca971a64ba95471d89852a7c8c825d365997f3faa95987826e7e970954b94a9f51c95f613ea52548c83eb4d4a2fd0f42c8fb4c85a3e59c650b1d1a6465f6818bf10338bed3e24e85afca0b4d198e84650a91a6cfb87c960ebd))
(br 95
(br 140
(k 8 14 0x12d4d43e8ba4eacc598fb171668ba622a5ff0f051c5cfa41c972cd173889d0ba40d164a9f07faa4b30e244c0cc63fd9f1d09f193030a29653ab3429032cc9f5a90316a2153ab39a92526e9a96a715488391718c4faad662ad928516646844c9fbee6aab649ed2acd0cd4287121438cd42acf61cc97518a322e6a11b4cd072b9567b66a5441c811ccfa2ac85126559c5667d89fc1eab25488a2a4e48a54928ff495122cd0722439a452a8510a99a4e7f90321492a760e714f899ca4255f6ab46c574136fb4a8e2574ce6a4ce4a853fe1e10bb38a5cd66e1fc63a9831d6dfe850a339a6e2d485a98857f9f4a7ab651d0342ece1339f907819ac7d10a22aced65c45aa8b6b0b385cd66e7f8489ed351128389327c4faad668520e598f6b5a99c63abd)
(br 146
(k 8 14 0x2748b9f44ca0eb35543e8949f50220455cd3ae95590a6a71146954ea7c2a6661f49d7dc3c9a90b2dc89a76071d0fb54a2e45e1e1570313a48acc8ea1e81103b78fb55a6ea93884fa647b41d0f4ab342ce8283885a548925a559c5f606f21657518f6951032b95671aa8891f4a313a55857a29c44ea64254714ec1d3e0428e63da54719493f1ed56fb879370f640e0e8915640e8a9b9c63abd11740c55cd338a7d6a45c8ec0c7da2e90869a6afb3893544a7d3a2ad55206911f69f43d2a1f4fb1073c8fa448e3550e283a7c41df70f1034491f27f552070738c757ad5)
(k 8 11 0x45c3d90f4cacca9067aa44c96f0389c745a8f62ac2ad0a7b2c9227d88523ab583af4324fb8b88ed54fb41e064d4910aefb13669a07075eb542cd9a6a8a31567b0f6cd0f667b552207b54966cd64825a7148891264489ee1ebd0e22a67b46e1e1ec3dacd92cd038a444d8e29f246c92bb55f643c25ce29f2a413a9f24686bd0fb9fa06cd09f5e8bd3351a4db560e951664f90f27d2a54889c0c89aa5358e8c9192852d4a90f615cab4c8991ec3dbed0764a559a13a891222dd35648c94a8699f443c9f3266a957dc5dab31)))
(br 125
(br 89
(k 8 13 0x1190a93dd544c4e22652e4c5530f1329f26a8ca0e13c7f0a59ab3e8e26b3704aa5e128107f19c97b1aaca59094ba761e0e2994fc942d4ce244e244c4893e954d8671c421c97878ab4fa6c87c2e4a33c33e4b072bc2067183a7c4a9072bce30f8caf44d9523f89b1fd0a26b0f10e3fb24e242c1ed0764a566241c9ab3c3f93567832a0ecfb1a443d86515663a6d0738c3e4a17b4531c1569121e9d9296a3e88b9565ea945ecb49f97b4521f253284f33c6499e878dc63c1d2a7b12213b3f27e9a92aab41893107438fe956495d22e952f52508729d5663a3619c9320ce33587a1632cd)
(k 8 15 0x29452cd4214b295042aac9aa06654d9532546441cc14a855a6c839c4a9928c1216329f0a931c9fa2e5e98f0f928a9a2e2ccf50710a910ee8389913f639ee7ac94a84ab1c638bd31e1e11ac727e83a55927b12a22f3943d8e5ea1632cd054cb4956394312d44b4e2e3344fa6c2baa94688d3253a899a8d310a20c8388343cfd525dcbba0ca1aa7070634fa1f3b2ad8e097b4c8d9ca7c98c3ca19712635d6994b9ab245493e27d3564a1e838b85b19d0743d7a89052cd4b24f871304896493f45c9f0b1aaf319ac3c2743fb366ac920854e1ec70b6a8cfe0e959e89d2a4638cd8ba444d4e6225529f0a99fa6a2ae22687318bc3e4ad5))
(k 6 9 0xc9206858c667c6426d0b4baf4968958785e8954d89585a5c85a0e3264b343244ea868b3888ea2d522469f4d8a91c441a6f1949616b5)))))))
(br 106
(k 8 12 0x2349d3344493683a9295136838e2448cb2510f3252a554cd0cd64a5646071aac8c733364ac724a87af44f85ea44a392287993310bd91c1c2f52298bed2a09d7da7c3ed3e1b4aaa7523030915e891476068912187840bed3e40c7daf5229592afc8194743eba43d179692543d7a43c91a7d1d14334e8e4bc9587a3a8b1166988ea149717e4ba4536bd0a2c8e3e23e9b8ec0e0e16d4fa3467a1e2353e48c9fca441e5291d1426edb2d1a64dc9522bd7dae44ed3e17e9f3241576164cb51d8b8559dc97a6d25091aaca517252a44ef1d8185ae831d4fc92a1e5463b235e864afc2144a86dae9857e8b048a2d7e2fd931740c87af6262952324692a6b0312e48d3e87843d2e9fcb44ba7f2512f3509fa8d2e1452d4d5254fc8d22bd7d827d332347424a9f918c934cbf8ec0c69892a45f622e1e5044fc8646283238eaf60ec5)
(br 131
(k 7 12 0x3343457a6290323269af64a2ccc966c8c5c88b628b719a52c64484cf4e9729b132c5598408cb1931431490a829b42ae57a23218292a6d72a53358e10a4948593ae4a0b14c79d8bf17e69c944d8c75997f191295f94a26cd324cbf5aa8434c8f97f1942847d3719136d35291934c3894a3aa6d6ab90d34ca7625f214e89dc8cd35cb16071d)
(k 8 14 0xd15ebec639a28eb5c8f868a7df63ed4a47c4fbed7a6b82953f8ccb48bcf5922071f8eb140859dd9361968598b34dd263a4750f3267a12abd2425eb15ae12abd33417a90cb53585b15f6991354e91d1618ba0440a86ff5a8cd8990f20c89906a56880ea68bfe6a64d0c5c9fe29cff648b38ec7c599731362adc3fc89c2c50d3653996320d61fe9b29e865989b29daf196882e606b51668198e2d57b198eb04819a235cd19a99a2e44db44d75e89aa065ebec13a719a97ad73465213e26566fb2525892920690a7532bf13540d3a1664a93b35485034cb5c0bf9aa7532c50a568b347d8915f8d1314b310e3b93efb048a5d46bfa38891a2c1879613144d89a9952ac16baf61604c8a155c7cbf81881a4699598bf5eb146092328440b05662c45cb060640d8a5eb5e3b25)))))))))
(br 105
(br 106
(br 92
(br 134
(br 103
(k 8 14 0x10b0b3ec21e9ccb5fe8b10b3fc5ec44859bd1ead10b40842a347fa2e8145a84398da0de8f22d5245ca950adc5f845afe761165aa3a17d4f97a84284c23796a0ef4f82a3a2d65ea99593913b87a73291514c656a9152ad7da4c2b51e1624750145cec2dcb156c2d7e17e35c9c5f9073b092d65621b56e254b15f884dacee4b9589dcac45e9e03692eb2b195a0d011170935aea329a788d0f2b1444939dab5f69729e93a762a4819534f20a8ec9c1e51636cec4e4a937a1225909272549bc4b90a4aa0a8b92e9e779583ba3437a54ac94f4e498ab6528e86f2d6228f89aac8896b4ac49cf24b9114a51d54cccde2047725f2b849434ed2f2524ee22262ad97cfc1e5263796b8288197cadf612f7da67394043ac742132fb5cac2548d8085323cea4ad1dbd8832227596ced169b)
(br 91
(k 8 12 0x23c9da5cab12b4b957090bf14d4b616834b8bf2565fc5d075086b0df2b07d1bd276092ebf51917090c15833b25e829ad4e811260de84a3d5624e8f24e0e2034d29e1f46f56a3c4ed0b298fabf41d2ebd27e41cb205136a3e968b8445131341c42e4e42e9e90a632b37887cc4891ac4ed171432f9886d90cad4ea90bf53823e965140d5a15a8f0a28892d8ba0aa71052024092317a6a16bf0718b8794b6224453185c4d1215a8f0ad58afd2e2572929695cbd0b14d3990e4ae5309474879058ed3e0e8b)
(br 127
(k 7 10 0x4090e891023bb043ea12459091bd0b22d1e2b66b8fa5c51851a542252658a2e622633b2670b15a8b4b897276a32169da4d82bf0979f898c0481c76124ec6d2249b8de5ad2f4dd4325a5c8089726e6d44e3a8745893023cda89cc43bb063a2627780a1d6a9b)
(br 85
(k 7 11 0x12f0ee4d91f591362b51f1113613695a14912b54e29c97a166f0b54d90356c451f3f22e25e6f14e47dc423e4a53d652225e9325f599892747d3b0df178091347c9f86f2d48bada3c1b55aa788a242d74f37837d34778f897c950910b9290ba79bd114784ae5e6f4d92b23a8092f958711b55a8b53a5c43d05085b5c74538b5afc444f51d4e62695c5ceec1)
(br 73
(k 7 11 0x2fc7f2a49512b2b5f650ca35fa5ca6a22891464ad4e20aa75f93609b82afd2ac127616b3b4d9f69583a95a8f26288a9d1207145ab48ecac44a560fa38a2cbd56bed2e256fb256a712a9b608a197d4b2b2a6a1252d2916b4d4154f2b084d75598792753d5afb20695a6e0f2f11e224c125e563044bd2f2b11e890bd4bab5f612b4fc9fd3cbe9129e832b60e2243ed469708151b048e875244ad93c1d7f0b)
(k 8 14 0x15987c1d16a712e43d1283bec7d89f86d45d2c0974b83c0e3a9b080d3df623c44c4c44bed461833d22240a254e25f312273f20645836a9cfb9fa045aa0627280cc51614647c4c20eaa80bee7f114dcec9d9f6438226228d18240441cad12810c1959f66f14f50d123591620ca37da1d4e14d40a9c60a8c22d5a5ad4e519bd7e2c422d7e536562fca4c9df681020e7280a069e8723e12d6b958ad27f312fa2b440ce6d74f7d9bd2f1714f4391212b478de81608958ac92f259024c55137cac4086d2a4a337d3df64ac378368bab11be4a49df66383a444388f40a0c5e8959170711e93a9efb37ab52e10697284a317a28d025710723d5a519bd7f0b))))))
(br 128
(br 94
(k 7 10 0x8f1161acfb6788f37a5c4788f45adc88a3a9312b1ac42a2d7e4ec1be468bcac8bbed2ea32063ee7e41d260a0c7e5647e7e6f91823d169708f45cfdfe22c36c94fb12323d17212868e8971f68582cad9e9b08989936246970774ba8c4291a53512b78f8ad5a54128292c444967e82a248886f8ea5d1eab)
(k 8 12 0x2accf0de424a69bd7e44d9f23081848a6cec9b7f89b2ae0a29b2341415a6f9181857f237f97c559b4137391cd1a36a3acf20e2347d8286f426460da46a6dfe9745c84143259f6895387ecacfb4b8a72fc47cbfa6cac21dfaa6bed462561fa872b5f69729a4ba8c89a3eab4a8a72fc2357e5390e5f0aba6a2421d4e559b455b3c7d8fb33887a196e9745c5c26d6a21cb72ac56b3c4d99e559b64a26cad4f6461f6972dc9ea3eab8b8930bf41d265ba8421d1697047ced0e9b0ee4da3e33c67a2c2b4ba6d47aae3b03))
(br 125
(k 8 12 0x25a5f8ad4b52f0b056a5e5e25656a5e16126ad2569b67af425f254982b65f2567c0c0debf25e164b448a1f295e8a7a5c2052f490a5958a3a5c43a8e9f29043a84b14b946162a5458a733c47d619d883a7a5d03398bbf4588c14999e42c85a34cf548cf818bf25ccf10743894a5e1667a457a25628e8f410ba22ca93782f8ce41a5c9da4e43a9c4b982a340ce62f0512e4ed2610b98836a249b9dcb50e2b59e5151311256a9452b3c5397e56cc4969454b6c2811254c54e4fd314b99ea98b897a4a9325e4da1c9295acf8185fcfc49937072768181b6ab3b9fa2e1bd5a9709725a93568754db3d7b11)
(br 131
(k 8 13 0x8744c4750e9b23b0b11d4d91d85c14548a9978a907756a3a6f9188e95aa9678a98589744d090a925e9f0505b94f09ae9530f25288ab44b9520df5b3993689a171d45c844961624c9720a8eaa450d265b85f44e22ad4591d04f2152f84a4c51cad474df23091b3916cf4daf423a43ad53612e4dd14ad19e4798b1d45891a528b12691a6c22d6e67ab456c9418b2f459371d84c0c5e823e064aca40be37c8d7e47af52611f1d117292f56e22c5e94a8f15a9326d9e18c26cde42527290934daf5fa25c9392e24c42b3d36bd1369524293aa60b2b)
(k 8 14 0x838bcaca30204c652cae2ea717a7fa6c4bcde3b88ea5e6f4794eab0bf8595642c8797f2333e4233e061365f96f2311e23d36cf5e85f99f2b05fa2e628d19ebd19ead19e19f612af3156cb62e11e7f93d2b672a508f5289b23a56a3d9e29c8588f9da1c8591d2b516b7136cf07723e3aab9faa41fc15a8f5586f4da2424a8f5588b10f254d9b67e23c569529fa6d9ebd17e538d62fc52ce4918a752a62ad4593924445ab5571711e7f97e08f52a2d6e0b547cfd5611eab67c0e2213644512445099189b67af495a2296a7a474c133e9214655a245b87f5392a16e8329d16a5156cf9cc5dfb13)))))
(br 98
(br 127
(k 8 12 0x39a7c7ea12a314698a0c5b08323ca0a2f115484ca769f31c63a2f11568a1222ad0fa9f5f9ec5ea2227e0a0e6c740cbd84a6c848244f6972129f8f86f28c9f1461ed5b094783da44a11064b8f6ad296426769f5f91d15a8ec25370d08f5e8972f4c70f69f5689531c2658ead1334252e7c8c71bc0e6514ca7e46bd4d8bd11f4b0952f5461cd3f3b14231d5a7b18e10a994fa6d7f010bd0839db1c8509dcf447ab4898893d7caa5462f4569115e9f42f4c780a653623c9b18e18f3142a8d7f13)
(br 82
(k 8 13 0x27c49456936a74fcec63aac27ca79dc5c1373f27655a3d5281847a7e8708d53aad8e2a4ab31c9e88b56a9e2f131528190b63c1c152a3272a78b89fa1c2b52e2054f1740c4d94e56b1c4d95a45d034d67a26cad96a7e76fb14d53a165593e42d1147491a1629d57136389da9c4ad114e54efb28213f4592a40a9e73138bbf423d56838a78b891c1c264de185572b45d2a0ad476f2972ae063f51d0f623e1643913559cc26d5614eab1570f4748b956ad308929bc83c75835d157036381f4735393b41cac9b1614965615b3588bed3f09085a3d0f6393622d2308b64a57175386f1fc9b2ae1179c9fccea721e64a3d5629c87a644593685a1e0ef9)
(br 132
(br 85
(k 6 9 0x22291c7d13132428c94aa9c808f93054e53c8989a1c95a3a3065e4448898212b2b7e8f3238f8c78982153e3dc8e029b)
(k 8 14 0x1224d5475acf948ce72b1128f1113b817e235b44bec3d9f6246953992348afc7c8b59fb0191a6c406464051742d1a22e913d92718488bec9d9239387e9852e914f82fe262fe0285227273e48ea564f9238089f21d0b27697a176909b8fc8d22975e889a1c4a93f270ee2352a2453e9760a8c324fa1232b469051f263a6432464a465717378649173b1169dc3422d929dbe4a1a023e627174388bb25354440e6bf9d9160c242a44829327395937233e44a87da56734293b3ec1fb3b39cad2224486a1536c14fa9c44ca36392e1214598e99226bd2269892f17378c744c8189b23e975e89b6384cb1c1e64a80a26bd5fc8c1e57e09145afe27173d8c9123325119dd54554c22233b3893b98a467326d3ead))
(br 137
(k 8 12 0xdebd28c51b1c22c5ea6d463e4bd1225095a8b3dafc12b01136f94ca9c568a79bc7f518889f2a31462728b2844052aa33da457e182813243fa44919f26f53c5c2b5162a4ad17aa3478485317c8bd88a8c5e83da84258dea38688b31cbd88a457f0b053c8f9da16c71367caf5461130b45c31d1e0be9b9fc4463936f95488b304548a988cfc22253d5f9aa2e0287887a2d92f90809928b989827cc5d4e870a94788f3698223c88c050f22ec97c9174488723c13c7f63a64639f2a70a988a467c9bd36ab)
(br 77
(k 8 11 0x43a4655840cecfb4fc142ac235829f8286f27e4701040a6a9f9d850d4e7da7e5f0d2021bc9f998ab2022461a9f53854a1c56912ab10d2f5229f92c440de5593e4adfb2380814e9f438a75589f4acdf2f868548a99da7c539528724a10a46b1c9f53aae23311524450727e51c057a2070715240454c958e496071f3d8999162154f0d040a9e1b3b43888cec283118f9ec549fa888244852894c8f9ee032310221aa742b053e41454c443c8de53c344f94e17a9d3789f246c74cc05571d)
(k 8 13 0x2168bbecbf15248d7aa32829283267f177da7c9593f8ba9c4d53f9d84952ebd83c4429cbf918a329c2b4f6bf8b895a9c4eafc4ac4fe0a9abecee48d7ebd4fc0411e379f70b45d5222e6f5688ba857e17e12a254ee6f7dc2c1bdf61bd7f175183ee2e875387b2fc222bf9dc941ed7f1727695a9c409923049a90264cfe2e97bed3f0d097838a35f854cad4e0a79dc7c29cc660cae2e2fd07858919522f4a94bc1c56880a8d7a1174f868a14051f8bafcf61313067648d173bc7c2b6306770d9ea9c22e92ad697304ee404435053996b93b054f2b276223253d89396b39cac388bd39cec9d8bdad9ee025ac53cee1abf4f8973048b40427ca99d8408ef0d60a9c42d5253c1d0f1d))))))
(br 95
(br 77
(br 103
(k 6 9 0x44495943071255e927285f31312a44c8b06f47cac7da7d7a2344fc754301102277012128127d7a22c6526a9d9fe98a548e939474a63d9f56222c8ea7d430d)
(k 8 13 0x1111f30717a50c0481a2211f033e4bd8087b5353116af90a12d45a82b061b3b0488915ec96121f20de957ecae6217b252863a1425abe492af4133094a9f20f94aa4b5547d7a6f8985abe41651f5aaf4c71032f56a50a4c4c52a4c5f28195547d7a6f80c8c15d4a583254c6124c62223d094442d4b298942132a160c748f8bd88888ab67b4c4428dac18ecec3f66244484a363e0a21c5323ac7543238081ed2b3f26a88cc428450ad64ef90e63c8da4750229cb59a8b588b061a9f0bd7e81d543211425a933317c909142b50b57c983551214ccc120c9544cfa44d173913799937a5a271d868bd22c8f927286427c84c442b056b3b868f948d7a9f0931ee668988fa8ca191b1e02ff))
(br 127
(br 128
(k 7 11 0xbd0b78b8b745a742567652c4fcee122433b44d5b08d89cc52345ab414cf6484297453dc5d1d45a841bcbd07b86a7cc79989dc3447af6122b5321073b1ac4ece623e7b1ad2e7916e518a12b4953dc4e2e1328b8ad2f66a86c4ca5a3a0da532135b9188ba6a9d899cd1691035c5d315551622691a2c4592a22d7b3b5182361a26a793da54bd0793db1d5a69)
(k 8 14 0xa34c49899e3d93145ab42628b63851a54a18bbf4518aace52a2dc3ea643ead6621179ca8c3e917489ec26539339354e5228b50be427d4922e95a192d12b338985ecdc8322ea11625095a6092a0ea91424b5b88a13e4488954fb062ea69ee96142608a12c52a98841a8cad3483da548344d23170c1122954f8955887319e832924a9ed5b090c151949263372553e2c50613960a8ca12d88330451a546092b133d9f4568ad419314fad676254c72c4ad0de28d8e9123a1426331e667d08f24e6e1dd5a1466941ad6164dd132962b4a19d93752ca592f332633b3e850963313e5225340c5a96269091568915091345c90a62cf58a55170d))
(br 72
(br 137
(k 8 11 0x28c568b198a2c568951f5462549c9f4a17c9ec48cf9518951123e92aa312a4e47345ab47ca3a0bf6b4a87345a84f71707b3f52a1ee1a4c47b1615557b1114b3d87b9fc355a07722e1a1f5f27b508771f26f22e7b13117b257ca1b270bd889fa86925555f2611424fe1a8551c2c4a83d8e6bd21288c0d5a508495177ca5423d5a1bd2a444fabd51b3c2b6064084943fc5cf6ad28d7a2b41c55a263173e53a73112839010faf94ec0d16b7)
(br 147
(k 8 12 0x103111568ad5baf49294253be42f61640c51e4a9f12a2a26d92c5e0afb0cf2de0616e9d7c8509ec2d93aa32de2e0e28d1431d11f258b67da753e27ca31ad1f0df550b63d9096787b16d6e8f22efb5ec0417d820f7330f62984b22495a68a4c95097c87d9cc7d9ed833b4f82d6fb2992b3ed469f1424fa764950128695b58b1a9a5352b3520436dadf67b8b92b4ec3693b2f85f959121b55a15a44cad4f4d5b84a9ec1f97a9312a1825f49ac48b9354a926a1126379025353f3e57a1bd2aa31172f8bd92ade170d)
(k 8 14 0x143030cf4ed4228656214959cd8e246959cc975e88523e95a5c1167b50d2e2e22e33d16b723e47ab48b916a181c044cca6d2c53901546d72b5b92b16e0e6ad284f74b8b8a70967d26aa10c151a4c4c4da22e3e92d2e0e6a11f582b715a50a4a3e8ad2869e7b9d840cfab10ee36a06ad116a185c341ec8b91a16404b1254bd26aaaa5aad959f212a9f868b712a86ac48698e24cb795ab44ed2b8084b52b3b86a7ce62544f97a8bc0427e770d4284aac48ba9c1dd2b5ea2ead27c6790d9da149295a80917869844057a5388bc35624352b45d5a73a584a55abd246859dc2b57a8599e204bd5bcac4a85f5ba031723e22f2b04b4acee1a12a38a1b3b7da7d2e1174760286a7c9d92a4ee1ab124641d2640494c1d6e404fb67ab60709)))
(br 132
(k 8 13 0x147146415632b27c7ca2e31cf945e1e45cfd9593f310a34c863a4c8b2556243cb14757a4ed114fc944ac95a4c5a92a9f9d8679833b8e8589831d16f318bc348384fac59e31c8b44e464ac63c4e1619f0314589af6222c44c48ba2c4e2ead08d808404c2955e90d276932dc4ecfb4aa7d4e1264f9f445cfb0d083a4e1e4189493141676fb4fa55624acbd0988da4bca5f69f03c90338a2e525eadc0c29725a2224afb405262034d4c56f3b27644c83a56959497b2326227cda2dd12202b74b847cf30144cf71712624cee44c9dc04fb5e8fb4fb3d5a73)
(k 7 10 0x10b216c745c6099e474204b760ce5318b89888160a8c4096ea185c348b90d22ec12f54645d034e890a2e4350345d6e8b19e33d46bd56c4428cf614e51cac519ee2e12b939172f448e62999ca8c9c8555239c9eceaa18589386345e7249c408973995a8d9e22c5a97aa321e9d2856ef9)))))
(br 125
(br 86
(k 8 13 0x6f1314f931978c767a6c988c78589ca6d9f130389453e638494713db1d9e039c5c1cc791b66b3b4fb24a988b23e1629e2e6784d9fc3d8da8f4dc36a9e76c7528a718f0b040e4a6d5284fd22bd1333ab1d36cf89c446793133c6399e918bc0440c86b244baf526088a3d2ebd1464784d64a51e6237a3ce6c78584cad454d3b4bce6c90e22d4c998a227b22488a023ea5c9a8b10b2494a79dc458ea54f84bcdb0307b26b114bd629f095a6d0348911435011224bd364bce7254baf444d3b2770309ad1e2617492907119d9cd1e1c5114db1d9f09)
(k 7 13 0x14ac713e63a2ec116b0113e4c4c7304cf09f5a9832f4d8c902fcfc9fa1d8f1718224447b258f0b33e270d21a5a90d60843e1ab5439092a44390960895a0f0964c365e0c197c342d65f11097ad4978338e636cbd22c186c9ca514a9789b2227d2956a1fb2b038a459226e5f0d60c253e0db0d0639ea021bc9f86b0421d6a4347ea1b3f6489160c4c9e9127ea962ea7))
(br 128
(br 86
(k 8 11 0x45c51b3c5e8c745adc4ed6e0f32b678c727d13918959e5138b8479e49f23e8991ebd26a1326526a7991b1c838a2a6a978b889cd646c939c2444e0622e7b11da6a2eb7146358f6cf14e19e6b89aad8e47d074fc9286f33e3a8f19e0beb733d1b135ea44558ab8187b40d314f9372ad8e0a3695e90307993a629f31c38af62240c4dd432791d4d63e9f034994fe4f9138faf447cf623f094c53ec791884c8c264cb1d0e68888ea62992ba7d42646c767a6c9085a9170d4849b916bd4785e98e6b13e52d8e7b8f8bd13545adc1322fc8d16c78990d27e23f3591a7c9193f27e694b90967af41ee3e8984cc4c1e6bb1f91b1d36ff)
(k 8 11 0x8e96b89a449b12a2750ec91132046f8b93e297171f2ab2269890d7cced0e24cab088cc6762ae469f4dad49592b137233789b09b4aced261353262e7cced0e4251d21a4788f89be40e71d44d2257d36c7558ab4ec398509ce5622e82cac2e93a36aae4e910899d87395c2412a38c34fd14393889889b676105a1a3e6d91a6d3ec105ac249195827a9d55c4df202e9cd829107323a8ba0b4510539b05232b4f88395f2448b885af9f5f222e9d44c4d16b7))
(k 8 12 0x2d48b5bc2c33e5e9b10b16a5394f45ca4752f56e6785ea4ccf4dc74678cf6389728a516ab030b792c9d7a11703092b3d1e1cd1653b1d4a31c5498e2457a2435f2173f45adc4960623d8ecf899032a4c712544cdebd1331f57a63b3d37111030de26d491ed2ebd0379cd162931f4db1e4643503206c90be24536bd4992b29e8996b3984a4e72f86889a3e068b25295852d747345b1c8888b292899ec5f48af56e0479072b5bc0c2dd2224536bd07b478919c4734db1d9f09))))))
(br 130
(br 107
(br 85
(k 8 14 0x48c3153f2b0956484494a61628a55c8c58490d4ad6a10936cac31cb30a5426832b4acf42958e9094112e2554a6795b15332f18a5c862a9c56d12b58684fd6b0d0b54791f3daf602314b94645ec06471108788184af52a23a810955286740d058a29c59c25722549eb14b9276a70c995c263e14ac7172bd14f1f0bd388b329459c257253cae32fd05e972911f2499c4b19787118a9928c2f52e52a3c11ebd4b9667c94a17af91633512290a94ce12a90a94bd14ab949cbe5626488a142457a8f0299c58a4f52a254c52f4c74d9ec4a84fa658a26cfd2428f5ea5c4458e18e9528c7b0b95ea3e42a504894a8f5e921159b09c50162be676184710e2c52e4a38b32952a13e973e419d2aa562a6424f2162895314bd4b9f2484f92f54a8f85852b1c428859faf47c98e3153ea312a2558e4b4639f30162a664725)
(br 94
(br 79
(k 8 13 0x2567da7a951164d8951c6567db147fb4415ce2314919c53a0fa4dbe414c7b3e84b1ece240471202614dc8d8e0f7470db3b0fa68a4c95868d2d2b978389a2939d868a4e16f91221a48568a951f2501324289138c958f234d88fa5eff2028f436b60d1adc348691f0107b8684d9c58e20642a44a547c967623d2524b3f08986842cfd5b47cbdf71111f628891f6718c897c651f6889d24423d22951667c9c4d192bf484884cbdf612f7d9c6321c4fb86888c344493b42d2b4797c8c88990943949c5a22871f11e7d8a19ce3ed11f70d4a93b26ca1a4626d2626ca3a472bac9c421437926918689da168547b4485a461be764d4a548c84a4c94d0ebe4ca564a52c494c73d8d131d372316a26c9d929a21325a9a32747cec86bee02c1)
(br 89
(k 7 10 0x21a929734b1029493aa59ec2e65e4a53621295264838999ea322650768d144a8991327392ca42a7014ca4a9d3dc8c43582345fa25e994341dcf69d2e64a25d272e492a46a79fc12b4591a4ea3afe0f0b)
(k 8 15 0x4ae4a6090b83ac41fa839852a22283a15722149920e952e52631442e0eb910b5cc6421c7b9d92b9793b10b2f0f6464c74785c951ea51074787fa3c1f67183a4d3a31c3dc447d9321a32b3ece242cfb2732b42c1d62bf11e13a7f8ff2330b47b147f91ed113a4fc9d48431c2d1f251257e84bcdf253ec47cf6d1608909a27b48d0b83a5421741444d14291eb95283dc943da0e929233fceed10f6129274df2560a547d8fb2729292b4fcbe9383ae5629720611f25959254ae0e27e1bd8223d4b250c186a021bd4f4fc9fa3e4a879d9251c4a49f68ca4a3061a63dac88a1a4441858e94a964b3b1254ea1a04ed293693b2552a3e7e639ec478609bc8f95830c958e9397849582b512a8c9a34512a0feb11624c8e26f21c38813d03379c53a7b92ca44a8871ee4ac79186f0e280c44fd25e27697ad61a8c91d80b05fe9b)))
(br 88
(k 8 14 0x63c944bc3427e3e86b443465efb07d8c83e8a69c43ed6d36b58687d2763ec347f95b86a6c599063ea948689b8fa35a27b049cad8e2066d2540da9327d7e59a742cca79ecfa2126d4ab1e4a4452568a641213e6762776191a567d6387d2cc24cfa7db1e321fe7d3ec3bad61a0a592b1d2b3ed7248c2e45cc44faa523e1f30d17e5e8d68a8c929f22db2b6889524ab90bed10d125526fb1256392a132929a34b599ec9b978499667c84e53a4a9ed8f2525a4984bd14f6d1918b90de1726f97b1c274f6438feb30929a347418954b8953444e98e689c49918e869a28549afe170706f29cbf2cc734a8126a5aeaa284a558e42c5fa7d231f26f05537a4c41cde48a553a14a6d0e225681c764a9d8c8938ee6f3ec8d14e0e2ff4d89da5697a047f9c53eb509b27695afc4da9e8a29c2fe721bea2fb48a561ac1)
(k 8 13 0x3f40de7d4c9222476138c953abf276436569193b13a993f54ec504ea9d8a4a5a2314950d24a923246a71bce29d9289d0a74ecec63c8e021a32b1a22554f3b42e1ac1063c9507689231fa216fd47c949e92983828e9dc2d8e6d92b458213ea72170727685829cdac14e923030ced0b478794db058f256284db14214a345ae412a9b60b44608909a28b5cc65fea509f7d8554244fbed2a1f6955287ca1c4ad1e9f00b281cee1a8712f2261a80a7d3a3e424e1b2f21a23f3b9e9f64250d95a7d2ac153829e32a5086cbc9f518994250113f0d608639ed0b0c73da169983a556610d43b04274ff4a843cbcff86a8c41d0b12b2f40a1ab327a86a323ed3d4650109d9ecfb0d889094644ec04809453892b0d60a7d6ac9))))
(br 92
(br 91
(br 131
(k 8 15 0x3ec65a2909214367280890dad3321b4ba79212928691f232a4acd0db8a834b8ea2ca09a23443f91f33c532fd164188553ddc962d6c7282bd0bd3f47d8fa1a436d612f1f91b44be2cca710db59fa8b14ad13985364223e7d23cb3a095d2a54b53ddc1756692d8e3a2742cd3a11ad153dae4f2b24ea78c70c24ad2192aa4484bda7a2d1e0b248af45063ac708ed3d1663c84fa24f331525e848ce5174f868a7a4e9d10e39a3a10d3a8cb390cb1da7a2c9ca564ae4e8e886a43392431da79f5664849114195c9da30b)
(k 8 14 0x3987f91ecf3aa3a54a7448a3a12341476560fa9185af48e8a23aa221828f638970b15fb3d1621e1cd225d14549e56a7ac48e91747527959210fe45ac69e7559887a3a42c9748a3c8ea16bf07d90a2249d2545c5c65e0bf3985d3d22b35e844c7c24260ccd1e41cac1ae661072b1591074f9cc2e2e162cf45afc54a9d1b0d0859754a2fcb35e8832450b8c88d43e1a2341cc4494a8b9dc3e3e16681041d1566b1152538a6aa51260809667a69fabf1ad2e8d0a0afd2e25d66bd0579792f2354e24ea7dad3b23418ec6a785b9dcbc96a9b0b478b11132507d58a174d2c6a7cbd662c48d42d06a595b444b98e25d5224f2b59897256c10750fe3ac9656b38e8679672b13b8fa5618cab59d040b32b4797e59c757a13b868ab9faa4bd1571727653b4448d7e25e3e8b1a24298245e7212e8b0cf8e8cf17e1aa9152d1a6cad1b01))
(br 103
(k 8 13 0xbd10b4ab0422d3a4a9520de85a457a8f12b34a5e858adccc4dd0e2203ba4e569d2ac2349599a6d830d0b5494a08bd8ecad1e11a9560c045e93317a86a132f26658445a6d0997a3e224cc48cbc8ca165265ebd31d177e863a9453d8e9d12f2352a2358e9b60bec429272f4436729590d8ea2d3a4ac8b5491d4aca9256a50710b195a3aa7a153a256852568ea3d4a8b638a1a1a8b23a0fa5a92ec62f4952a64f2b25613b21a7bed2624f2b14f4e92a524a0c752b3e91d5ac2c4a8a5419220e68f214ea2731913b21a7bec33871438a53992b4050a2a490a963a48419d4b394769e8b59821517430ea22d7a23a8b42acc92a3a63a42093a0c7452c96568f2665656b95c34484c711a97c367210b0d95bed3707)
(br 85
(k 7 10 0x304479d44084bd1f2b528fd598b308f4bd6695a0582670b333946494fd4451e22e8111eb360c7c51a22095909632518a8fc452e15b97c456609ca5e2e33a044ad0f40ad443cee8ba35830d23e5981bd475ea5c2ea3ab317a2f52e24f5359c451e23c4952f1f5188d2cd8301)
(br 94
(k 8 13 0x25cfb1124992ebf11a4989fc04fb43a6c26cfb43acc598a5498971a253cbab31a2a5858b31f6931364b94aff88a3c5993614a599234d99c499234d89b4b966918c89723e9592e47d194ae469b2cda20ce9712e21d66917dbf417e5618c6f8f885a451d3448ec057e11f408fb3b21a92c2c48cde43a6c12f4dc8cde10a3eafd261f52f3f52585cac2773f4985f0bea79bc80a1e2e1fa92a4616fb4b91f4ac92b44a08cefb5284e4be4ad2593a9f0b116434a7c96164bd017da1d66a314618b1d4594528c714d85189159a2cfb21e33a6c18b1d23a9723ab3458b34dc8d0e4354352c978be93caca38679787123cde9b256fb4983e97c47c9c2168253d162574192c744792653c49c9e4a53d1625d230a4a9ea32a4e2434fb1f50a932fa461707)
(k 7 12 0x68a6c8ec7c7d9a2868c72542c2a7a5e2e63966fb2564b895a5d2a0ff41a5cb342b45fa1272b3445398e51449d3d16434d14b8639670b21a63a4d3a711160a745c3487a3a7dacd0e0d13ea1b2b3ed263441bd2e5f88349c349387d43ace16858390734443448cbec7839669d18e08141c5c43acc3790ec77d88368a9546b1)))))
(br 104
(br 127
(k 7 11 0x22d3ebd03d9c53e27e3280adc609621829f5e81c53ec1869430c14fc46029b0915b8c1868304bd9d922b780afc3054a23d6e14d2f56e7ed24950a51ee222943eafd6e14a5fd750d1ed835b0528f75b888bd7e822a425fce219d2abd60a6d3e09aa769b4fb040c29f2347bad88d0fa9f9dade031f)
(br 132
(k 8 12 0xfd0a723d82a50c52d45d4798e12b53b04b313b4f90e859668f166c752c946389f8f88314a3ea7df62347d31d46059cae8a731f647c8f9f67b4ab1dfab11664d859a5d824a546182b309740a8d2226e1e10b251f69284d255fa23e9b2cc7da5582734f8c13e44954b0b14b0f0b3978a585a444ad0b23e7da572f2f8c14a92b2b695d1c52c2c296c63e4c1296573b92a7d1ebd17e1b448af56613ebd0b397943b5a7685a951e6394b1fb3348cc78c823d3f4b09f4794f3b8f8a325c8f31c23d7a9111a1669f5e9cca190bb089ecbd4e20c39acc97a164f52d7ca3cc792a9656b7)
(k 8 12 0x9343602bd24a12342af6220851ce8a4bd43949434be1abd60a7c6088723c4d91e2ccfb1f68f979590ba8f92a7c4f91e1670d1662fbee5e48c85be60e42c23d0f0d92a8d7a47d294341cd7e42d662765b24b0b47af56e9118e2f51e2dca713d4794e9f16f0f8f82f64a8f0bd3152547906a31365390b2f51ec1121b6830c2e4a51423ca50651490ca54eb79584792b2b0aa97d3e41c444f89f47b05f627ca723e4c946838bd6090747c2cc7da6cad6f450b7598c14a855617074188fa7d4f2924a83892c2c496169122292a7d7a4ec504f9b0cac4ac83838b31672f3064b0b5ba3e4ea5)))
(br 98
(br 127
(k 7 9 0x324bd0f69f182559113f57a9b1fabf1363262260c345f9830127611147aa44649ab053e45d06a53d84fbf440e3a26a4d4c2c14fa953627a99bf43886980b045491240d8252a3c7e9823063a18ec180a6d571f)
(br 132
(k 6 9 0xc91922f67644452b26a69f052c2d222453e3f593190993f48f28c7d88f26e4aa55eb1c7e8a5609234bd11166fd11246b047ea5e60a22306469b2424a89923cc153a963eab)
(k 8 15 0x9d09b2247ea2260cf5252ba92d853e8f13ec70bd25525478c953aac28c449069f29d3a2229f63bec3061a4349f1365f9661253dace0e09f59a753222f39495111bc9d93922f112f8b341e4a9d5190b27c80a644f9bd1e915e87da7c45c9cbee1a41cfb2748f5ea8c3ed0e4353e42d1eb30fb4393ea76483052e538a33053e9d20e166a9c1d0e54c56e5ea9c653e49459d846f85a3d4a2a4614049923e80c443390d4f89d23602c1182599254794e14f114963ea555c9c26e1a434389332f048d369963859a4423cde91c053b25122408a9acc9b8fbf49185f859234d859d4d0d43c1d7a21a8089cc3522a329224632fd0a8a034b43c1d9211e51983190c14b91e5994f0708f29e0f531258f89294f2342e0ec75284e91940b0460acc8fa4a2049923c8cb054ea51525287cc05327e9191f3254344e8c74c91b0160a6d571d)))
(br 95
(br 127
(k 7 9 0xc108b4e96a1ec7eac52a4e44fd6c48b3d7b4317a2d4956084aac4bd7e88b23a3e96b5b5bc8c11743678cf88820d174316248ccc2d51248ced6e2d44ec9b58a55830d19e25ccf8898209145c8c4e8adaf52260ced6f01)
(k 8 13 0xbd31c31c3eacc7312b56d6f034e8adce52511e40d3a256b7399c57b19059add3a41d7b0116241c85a77255e80b2a7404a28b65fb5cac0fa2cce69f0b272a69833b5bc34182b1216b786860a0ecf0f610b378f70d60ac52a10b929f64cac40dea38c837ac2a342e4acf1f22cc6d8c895a7cf92ce02494a70e637c5d3b42e1ab74e91921a4cc0495ab68690d80adcada1a56e03110b7999f70716e4fa161bc2dce7614e93b2a30b86c957b2723231c80a3a6f5e9014744a64a1c4c123b238c8c186ac5263048cca44957a8f0953e5830d25691a0286c753e1821f5255e93f2cd2b4ec650126624a60dae570d1234ae3280a1b1d67a6c63848c957a07b638c7254895ec953e12223d3f256785aadc7e895a46fd63ac431e4a0e6917eaf63309))
(br 89
(br 132
(k 6 8 0x9290ebd08f2a6878cb246391914747c957a64c2c929258588cbf6a614a4a912bd3265e9f14a24b2f888854bdfacf)
(k 8 13 0xc921c2951f0b12b42d1e12b42d1f2552adc4a92b2569d92b3c22ec14bd3e3045e94a64cbc245822965e9f8c92f42c4f89f52a764afb0b54f89d102889f59e0f643a549f22eab10b8391722ef960b244f85f8b85f41df623c88a7e4abd08f24a9f3e9111c5170be4ac894f90b47c947c93ea74eadd230d0ab11e4f9562d68f47cf6b74e87b2ac2dd1e7d11e9909d4353efb5e85ea7c222b54f8b547aac5eb3d37010b133ca7a16b73e8cf0fb0b4182457a8b19267ad4e209da5add4e0959cd22b7149a5a56cf2172916e5887d52b1e4a33c0e6a7a4e3ad2ce2b71072dce20c125eb7489c62e1c448ade4abd15664936b519e20e815e962648928ada9f394957a912c56e7d868ab256b70b74e93f47d2727e8755863c8d3624eb715623e96bd26e57250a2cad6e67c1e031d))
(k 6 10 0x48b061b2718263c2445d0d13e9d6089f4654a04be7a9f4ab0612c90122f927d3aab60992040d64ab7c93e9d5b90715627c29f0db5aad3ac1049d3b2b7c98283ade3b01)))))))
(br 126
(br 127
(br 107
(k 8 12 0x1d4a31114ba2c9f089a2e7e60b1d5ac91f222c87a3e9511923e8cd7516b90446baad45c4d8ea501d51145ab61a22c955c884b24266260713bccd138ebe58a13138ab495276256168fa644aa334128f090952254a0cf314c89525a89a0c4d8eab149559494d93213388ab452ae516182ad2e455b161225c9faac9917227f1156a2e2609fa884fa16222149f7c89f608c1156912e42097240a2c48972614bccc979f247c40923334b89b60c261a14b2169a8925c89972a514354d2e60c26322b69b0ad4b93626c45a5c25536c14fc7c18b2f4bc65a2bd)
(br 104
(k 7 12 0x2349927c35ab63e2161ad0ef922e8590e8d13935885a1e6b20d0a9902451a7b42e6aad89adc25c9f8f89cc8c4a8871069942cc407d21d0a7b50adc4195a978993609598a6a8fa64254f7171f247d19919d57eb126e4da2e15a9726a9b2de2616e4e49d4b9ac5c922172975693e8b1114d55a48e724ec9a92ac148d3e9b8f86b09f2b52e8b1659b85552f433165e15ac591a6e32bd)
(k 8 12 0x33c4aac457516a512da49394652d13f428ad4b94b1d45af49199e4a91d1168352c5c558975897a6784b99eb111f99af6aa10225d22bd09b9892e67ac52b0d162222ad2c5162628b63822d3ab72c45b932a1255f222eb90aac8d16ad5e87512acf0569d485458679ed2ab110a4a52ac722e12e751121c6468525516bd8c9172167c87cc4c88ab4b945adc4e9721113bc2d5acf1164695a116cf3a894a2d0b116cf42894b04426521ee2ef91364cd0b45b3d2ab11623e522252f91234b8485352e7cd2e2e07545936cf99af61abf17e55a2e45d7a2ac8e94ac713323d5647536bd8f8475320aea1e82475329b52b1c19c8f324479371d55be422e4cd463a8c8f988af6262fc4f9f2ab15a4253e2669f7c92ebd09f25d5a47d1355b261ac5)))
(br 124
(br 107
(k 8 12 0x62cbc6084cd1d8b2b4440da62cad8211ac19dc3492a563040a2532664a9d098ab3254eb45670b14e50885a856613f3b62b24978a126450c961644c5bd1e1f58e4be0e27c41cfac785c958244c63c9487a232f27c27cc792c2d8aa52164458a111459370d21a7b1a292a226494b0b5984bda216130a54b09c49bb4617251334d9a2494d19d89694d253461634468cec8489368cbe570d4faf486a4a44d4a2952544d4209137c3d0944c28a71244de88a130d06f4890b38c957a44c8ea1289a844493b0d6484d91252cc53d2671d2b222622276652254a8ec4c38842c268243d0d4750243d4a29d41425932b141378610cea152c958aab)
(br 104
(k 7 11 0x246bf246b321ab10955f92320566142859cc9dc3439cad8a41d2b20e95a156e08bd16562564a730ea0e72b42c34c75881ce8b2b09ba7c2cd3e5bcace61474747c9424cb79592b96895a6d3b92c357b0911a4a9362549583dafe47453e85091b3943d0e0de9b21e8713a0dea386a457a10f0d1229c839c5e574521abd106489179590f8689963a156f13)
(k 8 13 0x1250a525525a5a1c494fe4f531494649fd0f43c8c1928f89c2c10ea14289892b92c746395fa2c4cfa44c42d0689cc43f91d97c954ab709d98848af4246268ea764a4ab3c125af8fab717a245162dcc93ec2c4a8facf1929592b3f99f1789883a565bac49516e64af6130d19e28448ccf4dc963a2c4a12f49584809f4ac5e962f42f4b124d2b1795c261a0c6952629d42c2464b17042e1a9192af45e84b17a23446d1516914eadc2c61a0599cd23255e8b311739ac52a1230b0de92a6d3acf89afc4bd562ac50a7cc984884b24928c74c64621c1fca798c8e3aa58392344426d0ea316609d9da1d4ec91820be9729c91a2e7f222409be8a216879b892a630b4785197c4da3c9fa1f230a19cc5d0b63a9448e1e1933d43887830a8cde6b087cf52b33a9c64a569da3d4a23c47a470f4daae26c5)))
(br 103
(br 92
(k 8 14 0x232fb4aa04215f6b123a7da944593694a161628504593731306baa58e90b4449d84d91f5d2c64b1d89842c76020950cea58788d11a8f56ca4428ad52c45f6c712a2ce0212e20d6f0b0b7529ac5894ab3166ab8988123492ac44e4ce4a5254650656a95f7170ad43c812551a24a56a2e94a1443c9da9ead94a55622b4aaa16230d13658a3a4251121292c2c2dc8f92c7425cd6475671789892c2c91a3a9b21e48a3a8b8390f16288ab61a2a7231671724a1375542c760249422c9392c5c42a4a2161e1cc37a6c8f122234e29356ca4569625144ee7f5597c45f6bd)
(br 95
(k 7 9 0x10d4452316645cbd8ca0213ab31338ca02bd4dc74297352c5668ba1a4951926f014357b091112c61a1114e9d423d22524914ea6445d354e89b86ac56607b5993a4749aa4b0b47a444dd194362291a6d7b13)
(br 89
(k 8 13 0x4449aa1ab1095919398590f2bb0b44487cd5f6a512552aa616e64d2e922f491a2ead80c7410a9f0494e7357d89b86ac47d91726b2380a64888b144448e033539935445234d9d55a15afb4340e73791c057a49441d4c9888356a324d64afb52c244c88087b56cd53f7d8fb1627d869412c6461f4911323dd2cab0ce0e64d53a913dbee2e13a4aac496af44a92244486ac4fa2254b3932443486c44c93e9352c4bd48847d853152ab6160c2a52629917a6485bd15334914515aab4cc063b13)
(k 7 10 0x84af48eb1e469b1924a8919ad0d23d7a1a44dc758f1308f29486a6d7a2bb0b42451898c2d1ea50a58e90923a7d2629991a6d8f072124d894a952a445352228ba942c4e62c4c986c253e080cd4e70906b4b93e4651147a94869371c68a94a6d7a08883ac466a7347c242524d6630b1379dc451ea51254dd4a264692769f2627b88a6d8efb))))
(br 100
(br 107
(k 8 12 0x2ac21cab42d2455885a4859aac9f5089327d82ad18214ac16388727d662b4a50e29f5e8ad1422856685142a555c645289f12ba0aad7ac513e9d8c711ebd0a142acd570115a2025295aab5988ca02405377da7c44d8a44e3221602ab5e8852942268b29cfb52c650113b3ed3e55ab58e04fab666ab116ad9f72f044a7d7a12eab24c9f56cee1b1118e13e55caca5598ada0e60af427e56b32ba264c1849f6c756811f2b5593ebd62888982ad15a99aac3eace1b0b)
(k 8 13 0x2945048d4241cc974ec760252a9c42c4bc5e1a42d17638c743460860cae3a13f35919f6839ce12023ec33b4f90b09cced4f1763bed4aad0874284666e83a16024350110d3a880d147d84fc8e033539ab415b0b7d81ce56b72ac27ce627c8755c8c399571780a161212e4c91f3524685a2e7d11e2170d4892345d0ebd23a31e468585b90f458b95685899174f51952acc889f61415eaad0d14f2317a86941222bd1670d47c2c53886c2d2e55c5e260fea542c2ae469f14a59c5c0ee9f09f91a5eb3398216470144d5642d1ebd09f48c361225ca51025594b1710b4ace642d1e40444e9221d5345e32914088729556b312b4789ba44815985987b47a463e83855acc359172fa5c859568f89847cac59a0e8780af63ac5))
(br 94
(br 133
(br 107
(k 7 15 0x4c9f745135459f69122709055cd493a4a5244cfba884797f354a6c24752960823e6b1388ab48384b94a42cad074582052f2b84888a5df6b90a596a3a256a5a0a22c5156244975993e25cb341c2ce534f45830526ad29a22622255829f7dc343053e25e8144489cd566d1282b48d11a293126ad839410ad344bf48cd56612a48acc288959aa7c56a4d8215b35182a0cad4b25)
(k 8 11 0x17d110c147a22ad0a55685290f4162c7423ce62cc59a3e4a08740acc94ab4a0a22c525696b4458983257dc249282266a88a461a21a7f1565b8fb528fb88a3d5a28288a1c638a32b52e5f0812968288a3d8a1fc244feb3122b76885196f3f2749aa223d9115ba3d7f130a7a5e56245110c25bd3d7e4ad4f59892a122cd1d8b9fc294914592d84a3c47afe26129a7a2c4a5632583883adc8f0852273951afc47a1e48acda228c59a1e87126bf0a5878854895a8f10255417cf235a8c8f4891156a5df6b9))
(br 139
(k 8 11 0x47c95acc59a02bf314494ad7da949a91f6898a2970d15a8089f21a8fa867b4a9cd7e256d112252d2b2f8b10f6814ac344a935868a09cd1f55c05670912e639567d843a8cb768856a94970c752a8c28d4aab628b710d4384e9ed6e5f16e202569230d3d8b7559fd662b45993a0794b5667b86a457f1314f4b8a3097a294ab712e5b86728ceeab8f8ab0b7558ad4754a16e8d919ae262b4b7035a5d6e51468d0d0d49cac2153a56946163434352653d135ba2d7e2fca324c8702fa4d3b0be314df4f9586f5691949602977d91d40453e3289a028b21efb29629656b712b878673faad66b9)
(k 8 13 0x18afb09bb163231421e6eb30e6bf0c54d66e9b80c7413efb628a2c7c26a734fcdda30905b9acab2469b8f83155d8ec6427e8523f5d8ec04a2c35168489791e8fd544592f48d3648d5b456885167e93059c3d0f2f7dae423a3eeab3f629a22e43db14d1919012b405991f1daea2e7eb927e8e901a0b15565850d2b41175d8eae4435225cafc5cb456f131364649bbec56ced2613f49ab43ee32a50f6b39792f085479373303066ed18688f80cec86885478429c65e18a9b3444b8c139ab4899bbed3e4054113b8f91e5767f130b32951644d0114b19ae9134350127f194289f23c86a332f4bccd56d7)))
(k 8 13 0xa513e0738494afb63ab40ff1d8387f8987f86acc2cd1789837c4d8e12a7b1f61abf22e6396645d7e24b172563f852d3d0eb315ac77d843accc7838ad2544bd2b16717a2a4a56511aaa161ab904f9cc2cd0e3ecb339b1e122b42fcb3aaa14955cb445c8b318e8bae6024cc16745998aac7e768586839a142fc2b68b1f4683190f5b23f3b42ae5a22fc2249721458a9516b9044a15722c49d5f95b0d11713a4294a8b5cb1c21523a2ab622ead22eb922f0da58a52b556b312e398878698e5c85891ab92650a1150d31cb9132b356b462603a9f53ab30852967e6382069e5f9671d8bae45297220ca7a9292c741f56221d4a4cc4c58a3a4ad4ab959c1c8b95a1f562889175f92515a446aa855cc3431e6a9289aa84ad31e2610ab15cb4616b7))))))
(br 134
(br 91
(br 92
(k 8 12 0x43c29eb341e1675092c2e0e13967a2d7e09287da79fc8b3ac2d66b120229c8b468b3589010f250ac64a41c24d422fd6245b3c22e53cfa7f23e1645acceb1d13329c46c050a0bf3cc764a2ccbf41ceb111a241cea202852028d0e2809d63a22c369a28997e3460f0b33d6222cd12aa2334512f55688c734436a2d62344971170746a1455a7642d5224c976889322d632512522cd1478c708f978bf85a2d1218e8f67868c2c8b839d622ad121858cf889171571111e5fc2c479521bd114eb3c88845d3cd185c1c849165188fa2d3ab33a951404809f45990248844d56022fd4b46623330bf33dff091130d6bf9f99e59c5c1acff14b44cd7114b88ca529cc2e0e4ac97c450b59b450a45c556232f095b3eaa3cc749484ba3ccf122b32fea29091d17f55888ad68c2e4abd)
(br 86
(k 8 12 0x3245999e5e9930b03fc5d6628450ac53967c740d2b3af99e57d16166cf12e0a2b34ed7cf611a58a2c548be5f91e7b9d8b317a68cfc59b3e17112022d459c5c599019a8b33a9cd920a12c50195c74898bf9d9cd9f090474e74d5f913226ab5983485f58d3c2369e53e9a92afca7c1c5e8d12f60e24abd17a5f59899a2e831625ec957f2724e4fcbf46a4b13858b32772527655a9c1ed0b54892a3cbf5e8859572559c9c459661ecab4ec5fc2e4a234b18bc4e22910ea3492d8095b0afa2cd1ad88b2ad3ba6c063e2d4c72f4324f646a3a8b106458a1234913d9294852ed1899134049313e8317a6b09dcc488a034d4f9ec20d6b0b0b1988444a248a0d01a6a2d7eff)
(br 104
(k 6 9 0x11122ea6a26f90f943e268721e8091f1069898252df2bf4fbfc24b2b7c83992d253552face16202b325692be6123e442d22a389809e2d9c6865fa7dfebd)
(br 95
(k 8 11 0x67c744e413a4ba5c963af92720b53d9173b8ec4445ccf8e9113a9115a9115ec2c535f24057b092764ed134591308bc94e693cac24b1345d2df20eb3917c37c9c2ce7245c4c475668186f93c961644c8ea772512e535122572744c3ec75671712b2572744e4af90fa1f63a0fb27928889f6270b5ea442d8d613e8e97d133e8b1244989f3130d2449f3014587d0cf408f948d251319e19434a2517015e845c4c28ca927e22a6a0c8e911534f94191d899f56aff)
(k 7 12 0x1831d0c108d89a26771111d9595f25643ad626f91f2888a5abf1733c889d63a42c2fa9f4b40c45e1645d25a59cc53ce69c832a4a737c88922e6588c4c5366a11e4fd2cab92892d2cab88895a9e5f0fa8f85c9d2217c215f28888f17e167d11642814e4a2972b4662e714889290a913ec742245f48823ce691458afa1488a2e4454f85a5cfb1309f3e51210b17182f93ec257ab3)))))
(br 103
(br 92
(k 8 12 0x17b1d09b10afb87849ad656254bd0b3428bd47cae160a8a6f2b499d450a1449ad63b071061f63ed368d4a81dd1a47aad6a24c5592b49ad63ac10ab24cc7388776087d9bd2a24d6a18e8f0de9b0b54792e4da3410a3abfceeab2562d552938e86f4041bd25908ff80a5c474de7fa6c15542c76564bd367da4d7a216772549592f858298de957da5c45d2aab095474de50dfe9b58ab4589258e822cfbaaa1499936555164e5f68f3a823a9b3aa3c44cb32fc9b3eeaa855e8559264d9d43b98f4545cacaba1a44991e4d9d65a0ea8f16237a5c932aca1a269baac9410b639d51e4b85958e754d89daa526fb56847516a92747da4c47aad6b11)
(br 86
(k 8 11 0xb1324495665e9930b085d64c99cc741627b5987517a475333b9ed2e2f43da16b35182cceb0b0bd304b39296a7b47c44096649551828f49cac5fcee3a56cab1532a6939ba5efb1f627d7f3b39c2423e861ecab8984ad0c88c4c58858a54f73b16a1dcfb0b5fbfc37a4a12a9aac450d1a4e54358c4df631c42af41964a9aac6127f9134cc97a0f090859a8de49931404b1328b124d43258e8b32268e9d5350428eab33ed140dab3939314766627e764fc3bd7e27250b1928479a41dd7a599ec1eceeb189bee229b)
(k 7 12 0xb52c4c10bd2e84acacce626f947445a163e51d23b0b5aa1c0c313405f22f5358ea6d4609b5ec245ec745a92ac9839332b628ca985ad410ea35a91d1d53b1311d3a93344c2748599c757a9b88acc3e51d518f9608a32d48ea76222f5071f2c18489512a3eaf41070b1068b4e89bc75015ac444a96ac17f8bd10a7ca3b070f91171d4e91d4057aa32728e84fa3b333ed7b1107d4087fac4f94ab0536bf)))
(br 100
(br 86
(k 8 12 0x754445eb051f0b2765584f956b397a0e30412b2b4face2f092264786393e1cd17452d62215c8d12e479a4212754b98e7b12a5aa7e8623c4fd061a51e9f25d8aff08b256931162cc8b2f9ee5e18f5b0b5908b5988b560a7c9b8c153a4e761c429cf222ce32f55829e769308bad8a2cbdf64dc9ab1c8f9da7c2243aa5c4ba2e6613e8b5388b5aaae220979bd2e6b12f8496a7b13e1d4f65344fd6e424ec5a94662097a29d4b588a2c2267b459311b52a13f112665acbd124ec754244bd2a8b4baadfe4e44bc449793eb32264787123d458884a98b5d3ecb597cc44fa6a3ed2a2769f5ab042552e59c1e16d7)
(br 96
(k 7 11 0x4f9564750e0917dc5d2a1f28ea1d6aa71220fb0b0fe3eca5c253e43c5d2a0f643cf955a1d6ab314e5e849d4f3b08494e931be572f1094f946ff0fa7dc2d2a29c979fea30712888325e9d9c485a56de80a7d6ad7)
(k 8 15 0x5e8fb1f6b543acc116a72ccfb438b329c939fe8e9c45994e7dd3522c5049aa4ab4a859aa56a22c38a7c558ea1c50ea962b5c42c9f11748af5660e250c749d8970fb4393eb38b8972f44f88b47ace1691628539fe9504fccca77cb15af390875a844cea9103ecbd1343ad56625ca93ec29a1d9f53e011731a9d751254aac3894d3ea7d1e13e7b13eb324e8951ad5ae2d4b309d2a6b6a713b1172fd7d4647c4c5183ba1d528b84eca9418eea31528f5abfc5385aaad1222c87276558ee16aab36a3d52d711e44cfb23d5225c3daa5173ed4642c9f3ed1759847a1c9f53a458b11084a544a96a875983d9f68762859af495314b56b8b331447962255665ab5e1707)))
(br 94
(br 127
(br 96
(k 7 14 0x55c4c55a3c4d6664d6129b085a3d3e4bc289a49a939a2a34296a2aaa8d2a85113b24c619ba024a4e28d4650a9f135808610d2308e2854fad536d121209649ab52e4ec5a8b54d5a30b4f93b4bc11d4a6d73706f4fcbe970923e97a0625e8d9db44256723092e0ee9f42ccc52e66446760712b8df4b97ad536d7)
(k 8 14 0x5c9aeab26c4d97e4cdae9f17e44c308fb376b8795ca2e1169f26da29713616a27e5e9b6889b345aef90a925dae25c4fd2d8a35d6a1f29b14b2d3277ca7da28f2aa232914069a4a826cc28bc458a42c1f6174d5f90944c9b272bf7ca8c4ed0b49856dae9f4592f44c48a3c4851199a12d75590128a97a0210a3cae5628b0d689921445ae4854d4d8771a442ae427e6b97b5c9f8ee9b30901444fa14588b5c889f44450142ae5173317e2ae27172b6a1a9b0912f56cd62e5210c22b857328d73acdd162328525e8c9d4978b944ed61be768d4db452ead))
(br 136
(br 107
(k 8 12 0x8f1ec9b8633051e4a4f6fb16a23cb515a610614f8de27c6f56d7e66ab2a627c97a29254d8972ccf95589b1369f1522a86f4296a96aaeb61eca993fac83dab68a972b23068a9f7dcbc558ada153e2ac9f4bc2e429c9556ad15b97a3d2e2acaaa7c1a35597a6c2a65a8f7c89b12556a4c3c85326c8930a7d822b4214ca9b17e1c5362154556d54568fa48cb44d92e5683b1398fd552d4fb441f53e49430913012b6714dad42153618e47c0d3e2c4c54bbecf73b12e056a2d2e59d545982ce0e56c94fb4bd165e1729713383a4c41d26ad1ed7e097c94f6ad25e2b8fa7da4a5aaa49296aab4789bab67c84bcfa1e4718ea156615a68a14689e48960dfc554aace50a60984ad9454b64a2d64e55545979ed3f0b)
(k 8 13 0x41c37a4a8f15a45d464fb142ab0b9289f8bacc4f93785a4a28c92a027b8bafc2453e998de5a843b44bf1554b64a5a88f305a29f9d8d1087598b53453f5b28683aab2597a6c42e0e1253dc7d0721c3da6e92a6d8a24aada6cadab226cfa8710e25e870c29b9296aab0fa26e4a26d6a9f0719290e23c5aa7cfb0b5987c8f73b26e92c2d7f1d0f951925479016889291621d6ab306f49536c5558598fb010fe6287b5fa444b8b112ebea3522ad8b81f5665fc741825747ab41fc8f5988f628a32c24feaa7b5fa4617131365588d4bd0b24aab4788f10a932ad5a4043cc74ad13345cfb488ab24c899f66f5683cc963a2ac8d80a14379168b9f6c54b8fb26c51c5c518851d51f0b25e8b916ab598fb26c4d9f6870ad494fba2c2e0eb9))
(br 133
(k 8 12 0x15afb12f0710e1a2c14facc20566205350aead7d88112d59cd5a28f0fa3e5a211f4d3e64a24e0ebf08f41d8a16ac116b072329295a60cd5664dc9ba8d0707b41d27255fc74488fa628915f89168843922b3122bf1662ccf948a3e4a08f56c8b9a33f9ccd55a244d10fe47ab5831312e599264ac3e9138bce458c9453cd1214b19c94f29e68ce502b35184952f4ba4d5a244ad07d916854b87da9e752154681171344ea2152253cb8d155a8ea4e0eb91354b849b45f213e68cd422c4fbecd19a8a7a2d253ecd149d3492815d23251228b3466ab356858d14a2cb5194a41c495598fb22d2e81091569522fca5aaa96c94429f45fbed62215a2938382d50e3facc3e87d408979866a9715a9328a12ab50b52347628b466a4949296ba2becd149a7d82d7)
(k 8 13 0x4ed2541c6b93b438bf24ad142468a7625582d74f97451a0e4bc9f6897e0ee91404d14ed070954bd3ec16b9bc25e9b04fb066e4ae4b096890134426d630702553f2b09546a6e5e2547d07d46a6c42b4676c16ba4c44c80bec959f74d4891368844e72a692523a84d352e495f2915f8068d14df2bb4c94466567dd357224f430fe5fc4d2b13efb59823a93d3522bf3ed132125ca268907b5f892afe3a344808955fd3612125acc7cbf24aa28defb5c8489ecab89a5c4d61244c2ed2c9385d89afc475133faad22b35689ac4c89bec28e26d1122245561124ac253e1134acd4ab43acd8317))))
(br 88
(br 127
(k 7 10 0x25cf91ec9b0f6d11172f9f2bf0831ed3e3e57e13156d3e2075b4d9edaeb5089a62b56ba8c22d5611612a97898954dae4999a2d79f84588b2ae2608ba1d952ab9222849a2d7113254f62268508d89a529545afe62ad0fa24c899ed5a27d6a22e39a7c932522462e7b4a84fad41bc7b94a55362ca7d0a327c9b99a12ad09326e662972984a545184fcdc97877949c44be52954dad5aec1)
(k 8 13 0x1564fa543e93621c51a6d6ad122204fc252a1f56b3b0fa48c5d82bf24a14697c94fa25ea368810e46a6c46cae5e1f46523676c14ab5c31c6092a1745f49d5ab30956088b8de854945992b2756afd2222260accd10dead18215a60a762211112b25569ed22bf898b30ea0bf318de8317e752550b070aca160e59a8c5590728d8e127075f87710724cbe8b1561dcdf2516b41cde954bab5720711f4f69f063c952605fa6a4c87428f631cbf4a8951ed6b0724a4d4ca3e86f0debf07d5fa352a29a950955fa7d6ac11253d892a4495598770f64a60ebf3452612f639bd562ccc126260bec26a88a1566d10d142aaa16698d665a2b288a14f3254fab5af0b))
(br 85
(k 8 13 0x3145c98a5ab5c5c86bcbc6bd351a35cb9173398eab44fe2627f136b91722d7211d2b53642c8d0eb1d47ae45683a91a54cfd1e26cad136713d84bcea34d748d44b5d6a1d44fc7c224d247446c0536611521852ed745c4688944cb94788d4d93f2a5aeb562c448e9172d622081478a6a3a8d3bad5722b489c3d0120447cee16a5118e614d863a6ca69dcd223c9b9dc9b40c74569374fa028b85ca048f9dc2353e9b5ac458ac104dc4425e9b88acd6a2d429d2226d6ab3608d72026f1fe0714f92cff6ba8c5994e14f5f23e26202b522e2d51f137f85123447c9497a9c9b8a98ea02b54d89ba3c329c5252244f4c226d4e8d6bc444291a43c205661034f53c744088f88c4d0e2d5137f84bcb295a1e4dd2b4f9441e5132be97c44ff4294227cb54251a6724e8989f9d91d2d5ff014db058af9)
(k 8 12 0x51a22b305a62f394954624aa34aafc28942859279d8ff276d75186ba244eda404dd0ad19db5c9b53a3622c510e534309d4688439d6033b4d840accbf13b4ad0ad151810b1f66e8f688831f57eff101a18344413adae6e0eac510e17d373ab465e26ec5127a1a5ed11a25f9ec5bd5b2deb5cde028f9da6e22b51a229c234aad16b85391a9b296ff12b11b3b5fc2492a1253b5d2a1ae424a7429443452b6ba344ac8726e6a7fa858a3440b7376897eff11a11ac58ea4e3449ba1c4dda3297f8689e484a3a8510a6912a1a461628479e4979a5a28d9da6d6ac1)))))))
(br 98
(br 124
(br 146
(br 85
(k 6 9 0x9d89d8889f2663dd7d2323e3a9b06f1fc8f958c12852b135295834f27e16467afa6c8f8ec4c47a564cc6f17a50cbd238483794a5ea3e164ed2380838af44c8bd42a6c4ccf622d7)
(k 8 13 0x479f622246c72569da3e3a9b0732ec241d5824c8c12666e2fd09444266232f2062a6233b01768228d35530b4789ea841d5362fe16a90ba3e8bf8ea169963828c2d3ad71078088f31e262228f28c47a7e1208e9ee2237cbc4753a6390e1469d37c8c8ea121b4688a28588a7d3631c85a3c31d0a444d11c43894468937372744db1d3240d091412ec2c54c451e9f6baf412f53a649593653b068a4f8d70f2a34445191735d32d110b45d066b93ec14e9090a18e93e50ca5c1daf2f11318d0e0612a5af1117b094fcec256c13e89f1a2d74e9110ced15ec2d1e23c10f139da2e2763aa3e1739142a7847ced3648e0f1d27c26d524ecd189923819238388f85b5d8ea5))
(br 131
(k 6 9 0x6bc442270f52992294bd265af2326e2cce23d88721221d4e44d37284a74ca94389322653a63af6471d)
(k 8 13 0x1175190b60a944f97b0921643e7a29cff8e909518a71324ed1a4cd5248c1a28d63ced4e9f27a8ea9410a611b67a0e24695b57d0b338eaae2227aab14e475570942c0e31d55a8c53a162131d4fb0656d70ab6089d93a9f2ae224cc2148d4dcdd2b17e95d5c3783bcddfeab1fe247556b84f93355b5c7f93355a6c3fd32bfad8ff2ac559fe772fc2768f4f93316a8f55a6e6f118ec0491a168b9a26497a14a8f35d5613ad12468bcf45386b63a731d21e1fc8729c8f8e89d4f44c94e8bc7672ab60864a744daac478a37f89fbfc7fa3d5621c5ebfc19ebe9f9337f93f26446ad51eab4d97f1d116638a735e468b8d77f87f0fabf3fc5911e54b5d7a14e9d23c51bfd921fe4d91e57cff9995f53c744394e47b24224997f91ed755cf62313)))
(br 100
(k 8 13 0x9f45cff056a7c56af5ae052a2d5aab5389524295a7c56e32bd478871327315aab25685a3d672f247070899ecbd7f89721e0f0107daf4b3438bd2a4a707b1f68797acc1ed0b6b90935c52d15f69f398bd0a9899131330752a5c8f9f69f0a2c4e2e4fa9d3a10756d667b4ec93a6e809ae11f5e9ee5e4750911f3dc9c2f516d7a984d5224d54b1f1af019da7c4f84c5ae89cb489a0e8cc755226aa2c4d664dcd723b0725a9aaaa4fe8b135ec2d1e0d6117899ad5abd2328990b6b8d747cad4663a2d73f45e7aa91339ba266ba3a9e9135ea8c809178f93b6ba7dfe11621d6b3729c215667fc041528f29d4b1f14a2cd0e53859a1c52d665e952a547c4c89856913354f82951f2d0ee8cc7489cf5522242b52e4d53f42ccc44d1238a2d095eb5d5711)
(br 94
(br 136
(br 146
(k 8 13 0x809af3f113136c72e67f2318e25cb328d731709d136899bc4dc0e471d0de11707116b323a87a6c43d72fb136d743cbc59840cb34895a6bcbd1e47493a06914e856c244be0f1d14ad7639ec4b98e598976b8b38791d34493acd1312790c1c5287b4bb5d1e2263da442a51ed75fc2c1ed36478b31669d2168f07b39a6e4e31c5997e9d4d426d7f038e8a29452d3448f31e123ed0b2067b48c528913da3c2b49b9194a1cc9fa14a1c0cf6c76ba7c11eb92963e29449d1eb95986d224850a58f95a42985360712a67f1d14a4b536ad8988f12d4fd2ead2a471038c74b99fa15aeab)
(br 142
(k 8 12 0x9fccc5c82f8e67b26cff5fd6c216a628c8f1472327f3345cdca989b3fd7e2644c91e971567b6b85f08b26e669713e55ace6f0113f9d837a6c1667b399af539182953e8b26c4d97223d4aab18e56ca5a99ee661565cace131f0bf8584dafe46206977f84d91e5fc8428e463da1655cfe821463d87fddd1ea508f55acc3d8ff2ac9d4b9533f99c4c84838cf5372b65c97990d05099184b8a32f8d75f88b47d061707)
(k 8 13 0x27cbefb15647d3e45c8fa7cbf090d14d95615a4fb4632ff08ba768b26cab8f88783ae47f90955859224399f48f4f89da5e7fa5c7d8f69f2f847aad72d71fe8184e9ee2e22e4fdfe55a355a1ec9faadaf132669d8d77d8a535cff5042767b529fed1464849aefbad8295aed12126bbee6e3fcad847a7dae45dfe91808a311eab1fe519568d28a404ad212d7559ec465227f8aaab5194783da457f0b89cd4939fe45d7222c5ca6c7b173230d1938b931daf0b83831d3e5197c25c870e69f9bc24b91372e52e31d3ed77d84fa8268c9c31c8f4f956d7266ff80843c04d72ac2b4a391a2e7f884ab48f55a34488ad35e8a4044b91ead35d567b0bf23d222aa972aa8f568aaab68f6bc2e272d)))
(k 6 12 0x68bfc938b9184d12452e2cd23428ff3ecd74c8ada4721135859fe9111e0859aa6dfed156cbc919472953590852a3da32541c4895a8e91d1419fae64a068a7e469b13f4dcb5ff01))
(k 8 12 0x136ad30431e3b1f09ba3c9ba6da227c909526888eaa48ba7d067b1336389bab5a29b8f93331c859334daa50315226d3b9eb45ae40c3d88cc753d518439331d4daa423a994db1c27ad73d93d2b536d189c446088198e97c763e26a9f132c76b91d08d4da644db1e0240c136b59ac044cd3e27e4263a2f1f047ab51d81847c75524fc23460c75329b63c4c80a4215ba090199cd498a028ea7a5a9333f548449331363b5e22ab))))
(br 94
(br 128
(br 142
(br 146
(k 7 12 0x919fc7c8f1225691eb313f4291ed70735b93640c7349c9b598b4cedae9d27e1ac8f67847a7c4ed1ecf5f9230fe244876095a47aac47b3d6610a47be5af3723e4791f25691b3d3615a912469b5f89b2ac0c28526537236bb1c2acb748ca58b32fc9b35e47752765ad238cd767e16f3f4ee062cc4dd544d926ad27695adc9592b9da3d9e2ce2eb9)
(k 8 15 0x10ab915a8f2a67f84792b35a1572bf1234cc5ccad0ab323e2569bc24c910a9abfd1e13a47a6e8513a47d5d661369f1feb56bb046b84f66ed76491f23ebf2cc4fa4655b5e8244c3dafcd71ae599367d05ca167e26e062fc9b4b447a3e0eab92ad6619e9b5f9af3f13612e67ae57f3baea2eaa23d1f12e67afcb312e1166089922eb68f4f88f55966d79a89b09f9b9f4bf11e26dfe1367b23d56d75ac446b8d7283232dc4798e5cb3cea13a35d8e5cc8c59972b7045cdd1e5cb3d0a2469b35d6b07))
(k 8 15 0x35c89a12424ad5cb3cf911f44cbf5b91353c25ccfa1a555aff1ae5c9a244cd77d96b110cf898bf182b315b4384863a7dae2cc156b318ead48c4c63c262e2ccadafc23d3e8fa6e9b156678f62a82651ecf2dcab1567b16e468f6bf2b5231312631c9387b9da3d3e0f647a4556d78889fd0d1f16e2228d8f86926e8da1c4c4d9324594384a3c3593e15a6b5b8973051e06911e8d4bab4348348ad2aa3d1a10a8f2334312b1f4fb0536d111e2473b51847e9b3b11f459194f86b22cd35b5b95b1229733e22bf11a2648f4f88d11f48d194da7d82d77fcd463972156b32fc5589d2acf62068f2ad3e9b276b909991956122ab3d86389b558fb4ed1e9109fced1e7d4fb5e2213eb32ac368ae28e82b98b93b17e9d2ac6793a33d1e55a6c99a0e05490b114fa3c9d9d8c79188f55b5df325))
(br 124
(br 104
(k 8 12 0x42d09212b70a59592b2568f8490b23c52a75af0709f2570b478bf26c5b9114f88727c9185acc888a39399b92bb0a96168f9384d966750e6166bf4ea462651c5bcac4da7c4d96e2dd7e26d3f4308716e859fcbfa38b7958429cd3eb313e21cf61d53610e39cde1626c9ba944de769f14ab712d52c2e568f848992941ed2e52821c7b97a65666522289888a7e4608525a959ba7e167314b296162fc3dace0e9d09521442c453e05d1ea448512a42c242147aa585a3daf25)
(k 8 13 0x23e129516e47485ca50e21c5292233ca44894a9d3f88711349d22b71274894b0b4788f2168709d889112c929274969b0852551e4ea459f25048a129583824d631d24e912464ad9e9b047b3c4798e7d3a8b74a42dd669d16e85a3c85b1d231392afc41c83a567a3049912f4dac442a7c4d93e13f091371142d3226c9360cdc88843cec52e0f2f609522669787b9dc453e2445fc44a9054d845988982a585a3c305211372381a2648e0e11ea911e23e0ea527e16c708f2664242d074886513b075891325e91c1d09107195664fc2d829512149a4648cab898b3256b0a7c24cca4e8931ed8ebf0ba17e7d49a3c4fb06162c44a922b312332a6c49a3c2fe169192349a749789b91b1e0e12f3da6c9f17e4dcdc24d360da3d8a29b4fa3c122bf4f936c70531bd36ab889c64ad7))
(br 136
(br 146
(br 107
(br 85
(k 6 10 0x23c978a64fd1eb909b24cb14bc59a7c8f1227b9f9c44594a15b4294a610b342a466a2cc30a94309374bd5f3ca5e4248c14d0a2b72f4593e7ead)
(k 8 13 0x32ac537333ec4793f4d86098f5f23cbf0fb47cfd2640d3f15a8f31cf73b18e5c89724c63a6e3a25c930ca13d0e37a6d62206730ad4db1cf7230d14781cd16930e6479ed5a48449cfd721823da3c52a2c2b8852a49306d1c49e7b47cfd3622c94a6c7b598b90f6ad0714982149ead3da6d8f2f0e214aad1c4c22b72f03d90b45ae89b81c8ce614a60ccc58e7efb04d8f7433ee7e2b4d1adcbc6087d528711e41c4db27079568e3033dced1e1ec1227b4dc8c978a5b58c10c2a520617d0a7b9d89b1321850a7b91ab58e9f17e5984cacc83a4c3da5e5fa5cca2b44b92f4cacc3e9375155a425a29f398932cc975c84f9c4b920e528c1116a54fab58e29434432b1d4b7f0b09f4d14f883982653455a31cd1529ed1f0b))
(br 92
(k 7 14 0x47c4cfb1361669b839f72f17e4990790c2c51ac47da4e9d843a8cb719e5595e262dd073eec6978559f685588fb0cfa0a5f070cf8992f33df7558182aec658c4cb1bee2e91136136cf7d849a6e0e26cab20e9312655a5ccf58889a0e23c977dc850385ab44bebb0f2268390719e22c9b91a765bcaaaa5562a467afd19aec4e7e11e5593b5b93b67c4ca2a7e56696a0c1e071d)
(k 8 14 0xf685a5c932268b5292323f2f33d366523a2ab0307b81a6e5e85a3c81a128987b42c85c4d4a4bc97b3d36c70de6399e31d3e18f0b27c9793f03478678cf4d9949d89f4da3c4bd2e678794f9cc1ce161cc9b4fb1e1227e9742c42ce64d91ecf89bec4785b89d67c0d2244cb733c4bcf685a3d4a23a652168f4388f10397a1ccf4d84e91e0894e9ec8f4895acf10f43856a3d0f8590f244ad6784d87939ab4894fc25f6b309f3c91215a4fa3c2168f56c4cfa40d3b49c3da161293dc5d3fa393faa8c78ec4d2233c5152931cf658d1d0f0479f6129f08f40cfa23c49a750338c7536bf02153e8f08fa5c85a3d5a1828f2cd3e738483d88f97ab50f10a16a75216129f4d897acc3da5e2ce168f0e65546b26cb39787f85824e4e556772f1670b47ab4599370f14347ce60e7275994b26f0b2964de172702cd54eb3b47a7d4ad1)))
(br 92
(k 8 11 0x20e52df67509733e2616ed1838cf11a977dab4938fb3452ed70ad1d626688931672f11e519664bc2c56b3df75504591ead8993943c1d4ad4586f4dcbc4595b0b8381b6aa39a3c54c3c33ce622d2ead7d885a5c459f6558fb346168f6ba9456cfa8f90b22eaa22c2b53f45aac11ea5558972cc19d2f4291ea545c65ae4fc4b90b478a52cd6e519f427e853686ba14aaab52e23cb75989b1aead28c5691f59adc8c95a8f52a2e2642c6f42446a822bb19a291f10a5b8ceb32168f216d752a2e0f1d)
(br 104
(k 7 12 0x5696b09044a7df6838fb4bd0b1193ea7e6ea507f52c4c5692e1623da5e8a44c9793e4b8ff3726e8f52893a3d6ad71336b8a535df60b72769f8f847a7df6a542413ea58fbfc7f9f6d7ad84f96627d2f090b127d36ff1f6a08ff97893ace162968f2cc3a8e6fb4fa944da7613e977d847a94b385b5e6e26c85acc59b04529367b0b352adc5992e858a55b852a5c9b7fab4162ff4bb5e2735)
(br 86
(k 8 11 0x3fc8b96b08faec663a232b0a466a23cffaac4c44c84a4448cde23d26264c767a6e8a2173710b89a3cc70994791363c754b070c74dc55c4e5a0ff1ecab89cf44fd5399c668a41c52c4c8393b89c76aa0ff4ed165f267194dc1ec22cf68f85825e5b3342557139ab5c1532ba3ccf11e96a7e6e14a19e939acde1224c9f06513ec7aa9c44793e11e93054a3cda39a7e6f356b8bf31c4fc5713f2bcd51f0b0913d842e6a734b8a29ed364d4aaa6b0b47b3e26fb)
(k 7 12 0x26efb1353d99313226bf1f627cbe3ee6e1ec3daae26d71378e89b25a23d92a51f423df69147423df6cf8983e93548c4c8b8679f56aff1165a8ff2b6b5aa68187f8eb5b0eb13aed147fad4fb1d5f9332670b3ec5290a4b481d14fa136c113e859568f5acdc2fc22c5a9173552a3e1622dfe282574b58ea3d57131f613e55cccfba2855c9ca928b5308f559371d5a9c5af19)))))
(br 146
(k 8 11 0x95cdc8eb1d2923a8f3ec91a52b323a94afc3ee5e8e962b919e478b905bd3d1e2ce26915f90f13e47d1c26a8f48afc4ad46b9031c8f52c869a4a439b1e6aad7d8b727cbf29a27ca360893a7c27eb61ced32b52a3c56946244b4a5ab72d251a4ea5478659490f21e8f28d72b36892931cab0d14fc8c2ad22156949e53eb32424896b1567b1563d9272f58a5c6383ea7cbf918589952e12a569cc6559a6468926244ab4ba3c4c8949952a2b4949952e478ad2553e344ad49b05af0b)
(k 7 13 0x58c666a7f87fc64b95bafc5c9192e4ad30616fb13d4a8ff23aa2848963199acbd5a1fe9ea5489ab42b61626dff1913614524d24c908f3ac655b1d60b5c4f889c2d6e14d52c2d5a2cd131672b0d79784facc0be438e7378ca3c465374fb5d830b02c46915e8697568d70954fa6d82ff9ab449189baccd7182137371464db1c488c960a3d9ead15a528b142ae63b07)))))
(br 90
(br 142
(k 8 13 0x54a069b206ab1032a51ecf0fa2c4cf3e5820cf2dcfaf99287d0f93eadc2ccf92a4fa5cb3c1f56e1527d2e59f1988afc0a988ab56e10b4794b43acd922fc45952b913a4788f2850e1f4a15287512b42d1ea55cacd9e33cb308f4399e5fcc4439265b84e9f59ea17cc1c464c14953e40c4f89fc645c95b3154a07117f82cc9f2a622445571909f6084fbfc4fa3c59aae22ad64b5c2e59e13ed72cd927c88710347ae4166ab4dbe64a0539aec92de7e2fd9ea90d7558b967acc11eb967c0c4ecfa5997e4dbe62221cb70874788b2a423ceab35cb3e0f01)
(k 8 15 0x192ad1a2b741c5ba5e839a3271924d5ff0109926d092032783be43448f2ac9b2e66228680afdfe19ead4062627cb3345ae2267dc5c2b62644d92b33e44f9625bb4696166688ab4dcc411e5588f2b696cf599a313098a029f3e57eff16668b5cc245c21d56478b91730167acc1569b80be427cd75884fa9452a3d6ed193823e6220eb768a9467856b3d1e55c4c26267c657eff0ad67ae42168f2ad922ac89089a8e32a50a323c9b9d846a3d57317fb5d531104eb44d71135697e09d9b51ea568ade2211e274fab316640d1ead2525697e444a4a429aa029959c2423d3e2428f0ca44c4488c1d66a512140d4a15b0313a52acc4991e56aa622b967885a3c50906870ea51d0ecf03a91ecf2de2627d36bf16e4f89f4d8a3a3c47cb44d96642d1e2168f95847c9d3e9d52b443e89d55c05f325))
(br 86
(br 142
(br 128
(k 7 11 0x3044463ec72264f8b95498e5987b27cc72264ba2dfeb713e4ad8e10347966752169a1675b16663c4e22212b32120f64dd1532c7838ab1b49f172a92564ad234db1c1d44ad234da658e26c9155acc59a764ee060da54c6454cee568f92b3c59a0e31ca4a43453e88ba15fec9)
(k 8 13 0x11718e7fa2eb133c8c89f2ccc7928c17f935252c164b5c2958e2dc930931ecda8f0e647a421624cd269612520d4a6523e56b32aa9295d9b861a4a0640ca9a92610a4986469b95b1d9f0716e40d9e0ff45966b707b23d5226566cf11631d621314967703276c75b853c0d5631c4ee072567ae6261662658ec90e68985cc955242525213535987b12f39a268b8189fc94aaa4a751069963adc098a66975d6389ec24a5c9606cf83855a7c26a14c99aec953ec70c71728b528c74c80ce8b52b1d56ff1314588ba684fa3cc79d93526b314c89aa7c4c88f95d16b30a745889a2d0ac755b25af11))
(br 103
(k 8 12 0x2ccc7023df6c72ce16a5123598fb63ac44f87d956b15984c9cd8f350a19a8b110aa516335599350284c27f52d758e2c5070b19da5efb81ca484a2f0103da3cab898b15c884c1cfb44c3ed2e47956b9368485353988f5287323d36fb4f85fc4c9b09dbed264fd36b954839bec9aa6c1948f26c4d66e85a5e737dc2423cab80c9c9090b478751ec9942c8c9214d4cab14e94714b191f61eca5a5c5c5894b3dc0e5255c4d6626c8592f4dc1c11e9f399720730da2dcee168f5289888f9da7d36fb13655847a6b4b8589da0c851f655a6a9158c4d8f11)
(k 8 12 0x59a0ed12e49914d4a5a2a501ecc2c72e57e2e4c70a32849f94acda2242b905768e9ba769f39b1df613f3716668ca44bae44c87b4fb1c0f66163aadaeb11ae5f89a956d74f8ab4d56617e4fb5e0609f39a76fb44c1ec3dacd322ba9aa153ed7638c718e4facc31d3ed768855acc4ec85a76b109741cb33c9d5a30916642d8e2469f4eca5a169dca43da5e859695552d9da3c5991e9db1da2a51071b60620f0b54885c1d8e52c58a2d3b42da2b9123a59165588b2a44ea5255acc4a54ad13d8599ec9fa3e274b95fa2d62166bf85c4d6f11)))
(k 8 12 0x88adc95b3c58be4a9863a65f33119214e3ed2d0b5b83ed750367c6413253a4af95b86531d9ea110311655b2485956c78c84e90326d0763b0498a4a839070a72651e63cf427c9b9b51e63c9582a17cb5c11e45c0c47b1c9291e2c50ab3678459565c632b714626d194793d495195baa422e7b210d6479362dc8ca3d1653b1c6796e2dd1622d1e53c0c40cc72328b7fb5c6383990e89a2c9fc2d6e14b45b1d0367c1e22b9)))))))))
(br 107
(br 85
(br 126
(br 133
(br 146
(k 7 10 0x5ea5c24c47c4d7aa514226aa1669495c85c8934d4e30f27d7a1c4a107148af57eb3038aa57e09ad457e992061a13a7124450692812942fd2a27555414e22455b3559b3c3895e4794a06f4286752a84ad63889d043086750a9495ac22567344e828162838a7495204ad678a0c9c1ed6689d2c49c47d2e266f0ad2f48fa5a4d7ef9)
(br 125
(k 6 10 0x18a295732b31c4be1a52b242fc734a98a42489d454125f1144856a273524c8698a5ca04629724be1a89c452e314b952af44a95a26b293242e50a66c461acf)
(br 134
(k 6 9 0x4a51119a628ff988898ff9bcc5115fa641c55a62b242cd7a33e520c262bfdf233c42a24a2ab467a6e223147caf4cf969312cc7fa6a57e22cf5f86291e314cd389371c55af913a56b3d9333)
(k 8 11 0x84b1c458611668184af46494a24cc97c9094bc215929f08b3dafd66a11663e6660aa9c592b326af984ab49c8f9998f98490f1f3330953d9ce82c5045bfd0f2951e2ce12b918a4d51d458b333c2b5924458af9998215662fdf2a10896388f25ca5959f2c5a0895a6a96af464acc2ab3556b3ca498a14262abc9aafe56f984c4c54d135f84c91a9514a4cb14b9958849333529566254a0c4d8e44422d095995acd067509374255a1119bc24e289b1c22649a354222c297139ac255a1528f1fe3799c93a97094aafc107419388f8982653330c4dfe0cf3320c4788f19e8313529530ca87ccc4a88f54889a3d1211e329a44d9450a1cc9b2a4512fd334188b15f331))))
(br 125
(k 8 13 0x8da32a912b0d112568c520262a955215a44a958e3347b26a3a98a898685290ac910ab90952b53f350b942864cbd9b0d67823d1a3d93f47089468f64fcec46480a328d13b29a7e6609e25d1e8d1ee273f10dad886a33339fcbc336025c95a6284b517130e26292b4d3d8a921442d3421e3697d6d12405192028912f42ae443a6ead254232874de5ec54b8c52e4a6a6a1865b012271952d4d7b1118a5f821512c912eb9097398c951b14cf4f89fa4c4bd8a214a58d92f4fe33535e87b2958f05)
(br 137
(br 124
(br 160
(k 7 12 0x2941469d5fcc423cb36697a3fc4889e99c8f28cc33524f09127338f66f5fa545290a4ec9da96ff4958e1bc7506f3aa544debe49a3426656ff5fa8423c23c855498eff9888b18e512a423ea7274495318eff9e86f54cff959371928892737d4c95bfd7ec5)
(k 8 13 0x12b2cd2a56b3421e3e578dec70a8a228914e7123e1a474914455abd2a629c8f276a99bca98659da96622765ae3a6f0c733a95424745191256cc5fe1324599ca323d3d0de1453254e128914e84932224379c516ad88b142449ca7a5866a98a54ad668a8c351d5e8892b49aa3aa14c58e2a7394f452cc44c8c722d5b1d62c3c4697a4443366a715698a5087506598cd47fb14284c58e945889110aaa19adad3212a22d8b3713f52d27afcd6121234b09d2aa38a549fa441ee96a19ad7e4abf11e2f4e22950d449554f5421dc57e6a474afcd4e257e228b568a8c7428a9ea2ebf11628ad0bd2761a50871569945095aa50814b91f45b154e18b3d4d612c9))
(k 8 12 0x4cd665eab49fb14548a759a844494a0bf42acca5508a962d041173554d7a2958e22442afd6629e7f011125c8ca80a822142160256a6566cf052c04ad9a90127ead28253a958e19a52c04a0b155229d3312e598f6cd3161a213530f6aa91d54e5aa0d6c8494e2fca393d16465534eca6584bf574a7424f6141574ae8b4251f3f5e88523a22495a0cd4848854cacc428cd215330d67c448c992ac8bf9a8c52e45ea5c5ca32a533eca132628a764c34f6038a9ea2bd044af6a222cc798cd48697e5e89963c451a2fc52ae498a7ec51114494a10a8b1168f9faf44c542568a13148ca62ad5289929d12c78e852b1428ccf5f8852251911e4c8df2b62aa414254c750a4c53d4c839a658a26aa11328915222c674c53295146c552b1e82ff))
(k 8 13 0xbf10a9f1432f0c984864c261e26a995f941294a0840a5612cd212c997be414942a8532254712e50f27e12224952448ca4a711254252642502b926a0e6674092629d4a2159266845a04a55ca865f05101a090d087a9d6c8ca96664348ca8353598c50bd80935101a9af50d88a245384cd1e44af602a51324f9018e838a028b26452a9e5eb3648c505fd06565ea246297a63a941424acf5322649a8b9a4a9e5eb38288ca24a0cc498cd45385fa5489a085098a3152a99518475414294154a244a972a599cadfe24b050bf2cd2a12a56a7c38ace4b3516613e8509b4fa32cd99c359f1b))))
(br 136
(br 133
(br 134
(br 90
(k 7 10 0x23c23d926515d99bfc25b31418ad899ecae90a2265ea3d52890ff4bc7fa9a989728f998ff89a5c0c6fb4289f5694d154b94789bd6423ee72d099208d2674193712e47d9c7789b3c3249e4f8abab7352159eb3)
(br 125
(k 6 8 0x15ac925ecd262a9a267b0855ea246688f4bd7a971312e65a4c4b95486344d7e1cd5a15a9b0ee9922c4b4f24bcc689a559acf)
(k 8 14 0xb933d2d1f26792ec91f267a32cd0517ca321f2a925d1ec50c725a95988c94b5f22547767ab4648973e58a1e47ca35194283aacc4f92acf569845c95355d922ce975e98a33c5ea246791abf4650a25c57dff3125a9ba26f92cd5a4e462847a5c7cb34b35691b23c33d675515a5c97a7917e8d42cdc534b35e98b19139514715698a2cc934ab269e1922fe26ad17e2cccf64a56ba8b16618a5ea2c67acc4f99e9b166bf09733e668f031c9fa6be4cf999515144fd5d66ad9b89512b1317e6297a8f0cf8991359ab65b252266685999c54b3d2a25d8a31ca7b245999ebf1161e56663ab44d88b568f933d2acd08f44df24bb166e1672518f130638ee67c4d5acd07b989f227cbf598335073344cb367a541cd134bb165a99)))
(k 8 13 0x26a1cd2d48eaabd04b91f2d5eae4554a596a429ab148e97a0fb9a847af65b611f62d65a2d63b5556921246c7047a26b73526af962c4c5755a62945574c50f6a2a559a2d4ad03d8e2776487b5f87db24b556b34a9a26c59a856c255315b1313243d454b4bf3d8a28e28d1ec51682996282652a52cb55acd7ccc44292d7d8715a87b2baad089a2d4abd15da294acd226c563845af4999f64cca9a2c9acd19eb50cf5a9310daa96299a830b323e8215ab35acdc3d8b5314bd47c4e6b19038884a8a5f9ed2b235e9312943352a52933232cd5a07b2cd8ead15acd0599c4955a85aa8295669330e6b356b3c2268f4b91924d135295b0e256a7c99aaea7c3c48916bf59af66a0bf59ab4a688f43d4a27d0f2fd66bd29e27cb356b3e421166282ceaa2ce824f27d0a47842d145fa44e2bd0abacc18e79a6cce6e918b396ab5f325))
(br 125
(br 94
(k 8 12 0x89a345cac429a7c62a02564e25ccbcae8b127d2f42ab44d51942889c659a404b9495528f11a22c469ce6a1cd8a26b3344ca94782e632a6d4c8d91b2025399a7c4993d998631ceb72f42a248c933469334f83161e8d27d5a12599a326326e8ca2629b4799a351e24c21e7a928a7404b9b0ccc399332668531d6c3155b6997a5c47880a3ca910a0ae6347c64c5a98a9314568a99fa4c5490a6397a941233d12a3361a80cd458e0238c644292ec514d8d8c508962d6e5e73a993512d5fb144642788f2fea73545cfe267b18a5f96224b595165e12a38c94a2b153e1624fc944bd2ec55693d49414e8919a959ea0292d449299a54e8b19226929212033f4bb14f723)
(k 8 11 0x4b452b143267a23c7192b346495a0ad99b3d6a4e497628cf31467b35533517e5c838c94b95a89b56825d3252cb45688948c54a967ac962c842963225489ab66a4fca50cd8c8a53358b2382b1c5c897a5d9a1ec51a24a994697628ad4e44be7e27f133db345a8914fd9b19066a3d6a4aaa44e4f644b159226c3299297839cc562a923242ab45892e8c8b1154692e51354ad426cae44cf63245c9920c63ba4ca938cce5e11f1926ca958b359f0d))
(br 137
(br 98
(k 8 13 0x4f48e825ea70957d5a8b17e0ad3da5d170d13f9ea1a132a525e3aa9085334978689fc749aa7f41548a726428d4b4163bfc9fa4625c399164ba355a4b54111684cfd1e48d3f11aaf2a64267e9728296844d04afa5b099fa2cf6bd11e0de99116858e95f28a9986857e671d1930d44833a9cb5c2445a12a314e84a3c4743d3291a9909f9ed4e2a5332314e4591228c8b4a9522bf0942b2423e90ac7534b88f5487b23d9b419e88b0e2a7264af95f9ac249ea4b2314e4f6124ed5f45b255a4242a46331d469914111a612a4a0b36761cccd19aadafa2d7ef9)
(br 94
(k 7 12 0x46d6d2310d4964ef9172868bf928b94682bf1d45cfe335726a22632919f2531671b246529f21669f94e119aecfcb345c74f9388f92bea71f3334251aad0bf0ad969c6b65052d2fe7e0ee37a54892b4bf938ad11d80a471f16aaf212bf469231173f8c9eca0a5a113415485faa656cb418c89a3d066a939250e2548b523aa0a2cc73549c5aaa67fc667e49df28f)
(k 8 14 0x8d45ae44b562cf058aa59e7cafc2fe724b89929e4e26552c90b322c8910b1908b2c8ca22e32a9648a95c83250a5191a54a2451c658ea50cf869f2155648c92cd9f0d048a1245d552d5f8b33e4cf045c36bf334259335388c78c845be47cb1d1aad08d8688ca3eb323aa91121ed1d1a4e21ec4aac64e475530d648b323a5884aac64f0d2825888f2263aa967ad44a9254789b9928f24a8c9c66a464a917e2d55b350ce424b59ab3d6608522d5b3511952bfd8e152971ec5a8b12a65acf07b4a8af99e3dab4e2264584f6b5938992d552c9868713245f94a5491b01133938bf9aa1a23f412a45fa367a9526a045d7d933538ab5f2cd)))
(br 145
(k 8 16 0x2b4b53345a99b2706d4756a4955a21458cdb2529c8087126cceb566c64315320658ec051908e995933d5a842ad4cd92aa456853c659a4950109f6694f192b24c99ac582b1d211515392a5c95a4cc3dd05092a53f6288d24f0515593aa247d5531eba11a62a9cb59fc7423442d452725a8eb154e224712349b5a9ee020f7411735d07b4b82daa71d4284fe8a8566a9c5384d87b44c76021531d334e2b58c856a5e4f8713da6c2cf1615f576029b2a44bd367112ec58e8bf2a5622cc2cc513894d3e0a742923193155a1222897e808e35106d4d96a538e31912ec53dcfe4abd09929d8e31e0208d63a9d5a2b412753a163b015e84acf4a292756cc4378952154f01668ad0f642952bd9284ce6210aa7266031d0de2995a518851be82283374c88d0f6970f6cd2d69fa154f3d2129f842af4ad4b89fc74bd54c958af9)
(k 8 13 0xa58cb34c50a5628b329459b36330518a1164296b5b18a7b047b24c6a52ce0214553d165396b4d16ab38caf40f74d152a562c843d8a959842af512266bd2cd5a2d49996a556b6890a94c91653a958a2f416a6297a66d4d4f4d16a2f4cd53acc5aa66cf8c8ad1fea994ec5095a0b345495333d66b598cd4a7a5e31519a98324bf3160a9908b6499aa70c99399ab53d8b516ac511d5396a99af49ca321cd8a2d64ec94488c9528b08ca157a2332f66a9c2a5929919a9784db353eb5598152b34a99a990459528f2159a162a91361332f54cb52b3319a27cb39388b18c66a3a5ca3c34a8cb354ad59f0d)))))
(br 141
(br 130
(br 89
(k 7 10 0x51c9aa925253acf1599ac8c25e67404bf8c90f24acf2fe168b24e27c11d4b2f48e32a70954095925e6799ce213f1926e02b52165292a80895202a59c95910d97c050a4f493c35016488b10d859254050d93a757e99)
(k 8 14 0x66c945fc346499b0112b3ed27648929328328d7e9513e638e631d9a4d490a02c923a3999a81a987151b145e93210b21435062647310ab9102c516a4a98a80b24315165a839b240c739458e6c54c8bf27a80b24404c6bd42d6ea624e9d234b92322549f93b2427e6a8693990b15468918a4644851ec55389cb152a464b517a855c842af4c780862a2c64a15063148c88e9858b2106162b1d46a505c962778693e05cce54a66a2c0e30d66ad45c96a4d5f68089abec2e6b280ad61a85a9842a2c27c9593ad546cf0bf315f63142859abf9284da3262bee422a7011194f602b50226a3014f9355fbec405364053e5fc957a3148ca9c42cc5878850e27b5f84299abf9ac945788518a4299a7b5fbed8f23))
(k 8 12 0x2a4c518a93cb4112855e8bd38859ad44851e32a9552264852f58b1d01956b218eb3c2658a48d7a2a42d552bd0a5246b554c744c9238eb1642ff05a9c662166b55482cd6b0193817e8b98a258a22c58c94215529acdc9a88b92c3c23c6f43d52b515249ca95ab259e4d42d51ec924a20d6a649ec9996a296938e6992d55b64a242b44795a4aac466cd6662b4b50e69564b3c2159a33d162b4cf095aa95abf928bd5a8bf33d322544a96a9964ace170d))
(br 146
(br 124
(k 7 12 0x2448556b3c4054a56851a74ad5f97a2fc5084ea657f0923a51c058b23054a557e27e22eaa2448ba5afd27568a95e9414acad04591e184f6a1a58185428baf89da0820d8e9912aa391afd8b1321a4e98e0e29d5f8812950d44c4089194c772fd3a996297a13e31e5f2315fa586791afc1bd8a12659a457f2726e4cd1337b3d5b0b)
(k 8 13 0x123959234f9661dc3d9666163ab42b66a21e4fcd56610ead63b3424d2e0a6b1126615985fa444fac6460b19a96340a269747af45f8c72fc9f5686697afb2fc5fc4cf62b4cd090d1c29a051347af52e17aad0bd56a7c24433ac55abf59c3442d1d48cb94f8a5cd56648cb366825239aaf339ac2d2313548d0b4c891867194a185a149158acd5a23a1324fa3ab59ac8e02162204b154c4c5893a11ea95a89b56bec11ea989c741be3a9a9132cc9bcd5321528f22659d649b91d13ecd1525aa3eab35588cd11eb540c2e1acf24e5f84fcf64b94a67d8c49c9acfd8a13ec54b890b14c752a8df627c67c346297e6392e52a6431d4a9325e12738a757eb3858b310a953344bd4a6683da943da7438b366a1c49585b1c25a80a5d3e25a5f91d276027b63b1462935096ab36138a02c54f91914ac563a8e4705))
(br 151
(k 8 14 0x4f66a3fd0b4ab3450896c250b66be46399a48cb3216c94a811aa191b1e7b0509b63891b3d6a04f6d6a54db1cfb82c04414f918e6a16acf12ac954927334162a94ab3df62cc4c4b34ab1c07598acd6a2cd2116649cc52ac91314ab36170d0a59093141441656f90e23e6670d85949292c74b50527a8ebe412142a6cc72a63a4759231e0a414a4aa31d7cc0646c52020679ff1d54c056a13e54c041c4c78ea5a26a9f31ca980bfc07195c761247602f9628c74041de02c51728c98b09202b582827e328690d465722469f2466488b52c8480c358b057da8c9a935649f625a63b142331d4d566cf26a62b249aaf6464b44cd1f358588cb3cfb064b3e662f464cc5262f4cf1324596ac959c2e1a26b0918e629354c4c5878c584c8c64aaa62a5a2cc990e33386c2df2ad)
(k 8 12 0x18f13464b90a088b5057e4ea7a48e3b137cb14678c57c9f70d18a18e4fb16028c92714ac50c99398b0d4644ad7e2fd8e23464a54b91593db153f237dc14234b17d862b263a0cf58cd5197f8589bc47b2419a95948bf3fccf89a64166bf23cff5e890acc8991f3164a2c6698e4c5924d4c967bee1626a26431d3646a9c9897ec587c8c24e1a31cbf0c73261a584c95559a719a90d17f239389932464c8491992869554866a71266a162c4c316269692957513264379fe254b11c5933386c2df2ad))))))
(br 103
(br 89
(br 90
(k 8 13 0x2a61b2b262808a90c9afa6f0b86a648e90d4651d2b693a870581a464a48ec34869274e92740c16562969d49d0111d8993595c344e94286c2d33250ea0f72724b0b4c9922571d3244c8999a9930b86ab48e91d818274e25b9191d49c94c34484e293c16562744aa4a8119a9388649696711415ca14429930d85c1c5e84ccde6a649353263a1332d132bd099938c92949954c760212b27334939c468a1a4acb29a96b1ed2381a8c509a23461621c9f38852b4466a8471063a2a550242c9524e85a95728582c6c93a262e6464a49a89593c3486c0cf62d7354645cd0d160f61ee4e54a330309f17e7b938bf4dd530d0cd5fa6e2a44a9a2853191d334f7358d88ca62287352870392ca49aa331b0d1264ad9acdc29466a550ab910a26e854f8832fc0c6bf42cdd2a153374cc361711)
(br 130
(k 8 14 0xa304fc6ce2852c446c5250b0b38a742167542959409263d92b14913e438c63dcd6368566a844bc5cc9d293f6162162fcf7490bf4a9370d8d87b28e5608583c2c4a972465472b0a32165646606206931ba090320f0b03da4446ce2855e891075b09c451a053a4ac7b12a4ea1562bf020536cd8da16958176931b4291b10b2b40d46a1929f450e0e334429fa2d8811a57f6b0853f57f5313a2fd2a1c5427b8d81033f4e94b2523292c4452cf71b8184085d204a550c944e89d254a12e8cd20d0252c1c294bf92bf6168b12748c9fc0e4a889fb09093095c1d1b3890d46d0a9f126459223f5071253d8734fc6d0abf5e91b28d4ad1)
(br 100
(k 7 11 0x652664c9294de12ad12a23685c4509569112b6322644cc6e02bd109838954dd290959ac6e221270956b3402aa2e6a995e849ccc1c5270926a5493785a655a15285a64889119aa168b4ac343da3a2b5f20ad4ccd43e9164cc348ca3a80d4e3613e28b114cc3616fd)
(br 95
(k 8 14 0x45a644cac426aa312b07959538d84193545a66169d2224c81c657078492b09988c6c27e661ed374cc2e1a1632903fa7499589431d21aadc440f74b8983e9269d26e94a44949fc4caa656f90994893e3d8911d44a9224eac4ff0b92ab448d364361610b0b4063640480c748da464764e8ca172523a7c8a2a06170d8382464b094355a26c9526a1cd0342e4a9109524a86a66168b0344e75b26d0b9291326b0b9b9018d89b42e1a8588af480901274a18e884ca484c74f9838f95688693e8526a92a44a9040c2c408d31b4288b3da544a93e49ab622cd0f9498912550d3d953475350f64f93244e6b118d845a229513a9f12a46c88c355256852e4af911668cd53a7515a22e1a1c4919289aa75a2bd1256889d24ad143465216b221a989a26506741925435169d9a89bb442166f0d88a6616fd)
(k 7 10 0x1111322655a52c742560e8dc344466684b342663a54e3629616fd10b8687b0f9a5a17076684ebe42e52a4e8d14c8655286509d4cb464b0b7ea0c8d89d10b9bcd458ca45893249a5249491ac53b1d26e12685cde4af95689289d9a92940c259aa1)))))
(br 81
(br 129
(k 8 12 0x5fcae1225250c8c3e5194fafe4aad1199185d1624a95228327465027d2b6222b5192768dc044966a8ca2c44c5fa47018daa63ab51528491a8e8b5254a9889112028d1535aa066a2c422e6abf1a2ad23a9a9fe88ad632116bf13e4d612ad13545a549da0e152ad8e9fe07b41cd4b188ad5930d0d18d91b4ad2a46d090fa8dc949aa1a50e4a4ad1b496328b4e82734920cfb1943420d3b2514946b45620714e92b2511ad16085ad7f493449582c4fb498dc648c87b93a56888a2c9c5fcd6370d0f62750dad9294349a902bf135abc8e5613e8eafd238dc956b05)
(k 8 12 0x3244461ab5026b0d88ad52a2b456afdf2464bf222b5689ec07b88ad61a2d4f91925ac34fd4a85f96b0d3f5a2324bf058cb51d8891d4461ab554cec4a64a495f21f2bf26ac912d5fc961b2b16a045a4b2b5f9275ac152a414829fa4a95ac908d13b2582953495fabf1014ad1911a42afe0a20b3593ad53e04fc957efd091c7602b554849ca988ad4fd0c1469fa2fc4d58258a34e62d454d235a963070815aabe4e2933d1f48d1493eac44f88b46afd0b05688688d160c140c7379a8474c7372350a12a40c144fc464e404b14d41166927c68ac66f1154ad44584dd2b2723aa95ab244f85556aa98e88b2d4d182afe1b1b))
(br 125
(br 130
(br 73
(k 7 10 0x10720e7eabc214e22bc214e647a7e2249461286858381c65f19495fabd22213f1911a52d7a712160e25f194448cb45fab909d8c92a12a9d9085ca54a51722e47391a35a2256952e61a1848525ca189597a467329454ce6af5e82e53a52c64464b991a3606c1)
(k 8 14 0x1cc850a15f95e42c38c657307038c657a0e32934572fd08923c9aa2246992714f846cc68525d6a23692a43590fd4fa04a50bd4fc4572274688e22b2889c5729f07b8d95983a857e344a1172254bd399c55f43051d1e7128451d3538af48cae45093e2350abf8d81c56a5ca7ca588c0c3f50b5c885b05115a8a1a471130562444a1a9642c1c34519888d14360eb10b69c60e7eae458cd140c68d0e5240e4a16d3693b439095991b053e30409d38c1c4ab0642242c13f5a34309eb45832357a0c4951b10b235f89d3350d21a46ccd889ec869a28f588468c64fc6c46e2225c734784d5fa889cc8ca4acd3891b42d0c4e99a42c8d7a23418e869548441c344a91a12f2320d4ad124a80959406462147307391a341cd5e97a1af5829b))
(br 126
(k 8 11 0xbd44c9a881504a1917355ec9424d1923685cd5522a4b92b458d3354e625c82e4de8d60a561a494929c49511e38ae42b4a19964a4d450ccb253889718c734aa6c928a527f258c9252561a935eca45f86524d720cd5faa4ad9a823e5b012271909f49ae44984fcde03355e87712624c9966a544a97ea90892fd2a42ae41cd2a194951dc9f49ab44f83892b334d82beab2f2669f49af61a2bcad09521526b912e2153e10a4bccc969cd3612e579732f095216669f49af5a311)
(br 134
(k 8 12 0x1352a502b513619552bd0935496a2c4bd106b592a642c64a24aa95e8b91334dac446962a94a90310346a0d6b071514aa4a9a82f6672525536ad12a5a8af4681bd1a95498bd17b25107b18a3db52f99a5536c117a324734c9598386092f2b492a3e6b334d8b11725a93358c1c254b54089f64b05070b10a12b0b1c55e18c4b95d42c2d6a32447b342153e53e16bd151858714fad5524d44fa6ab50852d53ea981842d2aaf03fc1d2ab109aa32b12327b42d2e41c7b4fad5060859aaf45e99aaf0d24f8648c9669c66a334b98cab41bd2f1959a27e6527d7a26e89ab49564aa52613249b0432a5ab107b0734aa655e1c48349562cd1339287324d2aad26e498329c428a5a28b0b2c4cb2525a5b4ca9599af53711)
(k 8 14 0x11f3540e4a2649aa072545ad4cd21626ead9a91942c2c4ca26b338589930439ab6469b92af426d7b010e62fc65498934d53e5483f9528f1944fae6062e44bb45030714097211f033da7c49686214979a9a24cc4ccb55213f334ec4f8f74381a2d6a4649a9355764b0b0719aa7a1c64a5caa4172d1859524842e57e8592838abc1cce29f0c69711238aa66b430e22e5520e244a7e6b0317e13f038c81cd5b2f0e27b0e23251e9f9a85049f9aa4a8f14127e4ab954a4c8089715a734a8498e6ad34413cca68a327104298e8649832d0ce69526f019a94314310b3327a042bc8b25ca9948972a4859b994194a1a2d5221658ccd2e8f266254329c6427392a6d7a08b24e4a8f2e44a91e56cd44d896c04a1c9489c651e5c82c51f192566abd1254d5522b4b949c0d9b11))))
(br 129
(br 73
(k 7 10 0x13a66a3d0723a83a220852757f2b4460ab909f5f91d1925fa329f192a9889190714fafcc983af48c852c657a32519868529731901bd3b19a5c9427542254d15290d2129d4748d5ccae0ac120e92a22157495078ed2c4963b2b8c91d3e45564a08f92d56224461b3b2524955741e3a26b2511e7fd55f32b5f9093344ad134ec749a92a8e93b88c3592ad)
(k 8 13 0x11d29511286858cd2948d8da23051114960a648a9153192168c953114baf48ea1626a8cc749aa870521a50e0b0b479012168c96e361528cc760e1f442cfa2048f38a0c4651eb91528c88523ca91c6864950d466169788ad43490d4653e828a94d53b8e854af5f2102b50919a8a940af61647450d353a8de5093f0510b2360a858d88f18c7108524a715e885a3c715aa7c20292a157a2f50d1fe5ca3647c756a66aa622434ac8bb1d15266be424a8ea1b3b54c460e13d88b3450a031d0655057a2871142d6b2543532bf))
(k 8 12 0x4c8ad4f8ad266561ecad7c9058687cb3419b25388d147c148c8389bc8f82c3426625d43257c8774661aad5891d3f4294f92869592850d2b36a95a3054358212392a547ca46a13449289968bf42655241e567cb342228519a4aa64b199c357e2b44255b1912d99c3414c8f9988f1cc6314e860fac10a6ad91c946892d86860d0e3246502465fe466468d1a223c718c9354464a4342648f92cd4ff21a2148f92c46662149991afd7b0b)))))
(br 100
(br 89
(br 133
(k 8 13 0x8cc4426b1112b095683895b2d8caf45692984822cb53d887cd4ae96b4556cc4065428e2bda28ad9ac6622cd13711b15ac74ccc45ec66231d1821325ad260e16b0709f5ab0633052128ea6a4260a2267b27d0a18e991ec205329fa484cd244b98e94845af4992c3299bcac15e6e31d7f1356bf425d7a0ea93568b10e288982bd0af2527f4992ead14f60a54fa2543a97afd17e948f60712569e935e95f226af222bf3aab51617c4d45fd14ca8b032abcbf4589bc45319a84de8b110e23ca27313aab41cca93a9162f93e03cd1d4b2fb04a922d7e954c83fa54970f60e32d57a6460a22988ad66a7d6b0d)
(br 145
(k 7 14 0x2d60a5eb0484ab46095a838a3304ad4f90128c4753d4056a4057ac12b66a334ad54827d7ac12b6326b0cd2524a526ad848c1292711464f583354660b2b17a669091f440532bd0a38cad4cd829114244d6561fe7b051115e99a56c668a2f45691988b344ad074a888a9e3305949012b429d094aa330509aa5612cd639ec1529924e2663ab510e4faf42d4f627d0acd8088ca9c49e024bc9f8cad60b1b)
(k 8 12 0x22c3d9168890d569fc4459a869071325697f6b8ec4c4350560a0f2b2328690d3d9073e48496a83c144a96a83c34838509cc817e853a125ab05073f60b539582664f0123224eb586c44318714647f3dc1417b27808a590aa0d25017e889464bf88880a32b582d4e369f17a233098e87b24c5ac6422d5aa98683d9270d25343147198283f23286a12af23a84a328697c86a9c84a3286a7c8e95a20a7129e3286909879edfa15b0d2022d49aab61aa921a29e0b1929286842c3ea6fd20a939058c842dad537ea7c93a02203274660a52519435017e9193f541879ee372f)))
(br 81
(br 125
(k 7 11 0x2369f1524ed8efd12a135629354a9ec4aa453e25458a1c3d9229f9d8a912a930ee459ec5a92a62a7e5f0d1454a95246c9d4fc8c6096212b0d21a90a1e7631c63cf41ed2a63a76463143892662a541dc8b21d6a4d52a12a459227b62c365e2744e94b01083c356a7114a12260c65014ea243da0e4f50d6088698c715fa543f63640481a6a914e84a93a7b2249186b153f05)
(k 8 12 0x2230d1f2212f9958bf45bf4568a9868c747457be5fa13ac52a4c712e9c8ad54c34629fa45854b154ef943cec628c78ec8c548f92a63a15229df3116284a9171116aa90972a676c58688b30452b1c6294aa90c5538852a516f97ebfc2753e23280ad44a52622d0e4253e2a5197fab42029d4f9fec58e84ea84c518a3063a0ff53b053b1982845ab4af88d5f82a62283ad42d6bead43cec1115ad6cf6958c5445162b49522282b1456a0eb59da7c5692a22c5498b3b8885ac6582ff86c0c434829fac740c5aa0e52aa45498f2f438c718a5ac048198f05918c1294ad276c514a569011379dc458a82a2c8289d8690d4a9230fd358f6bf62a641ed8a5691d8083dc9e1a404869c493a54c582ad53e2a45a8b5295531d1014aa0640ca548d52c5103a184194d81ad63212b4ac0d8b0518e54bf5ff1b))
(br 125
(br 73
(k 8 11 0xad0e615b0313e852a67e19454a3d4b1112356a024d50320214a8f8caf622cd15214a5167f195e81c6560e3295eab616fd15213f3744c4f91654a9d5a3f4609cc4fc0ca95e85489a9b55b31669031cc66cd4a94a9112563dab42bcea2a52b0717a0ad2f4e69f4ab06170d0bd4355e254cd4344f8e229d238caf6220e253af5fa4344aa1a730b12149d4352abf1321c53eaf0714f9491c55ebd8389d40c9e92742d3a95121808712bc40a9e32bd0af232a75e8a72c50b4ac358305)
(k 8 13 0x91a9c6381be0e60c3616af13d8884a56b0708f3050726a7b5a98b118693d4648929444d4d2327a868a58c84c9130d62c4424f2180a7a86829caa9d0daa58cb041b4254aa9d2327d9083ea4eb586c1e0a14b534ed0520f0b7ea7c40d0d3d8ad638bd4342f4f6a797852ab442a068914afd07b56899a06ad9a9355ac3440e361ee1ac54f83154357cbc50d2f888892963614b1b25697c65fa9f82905434227211139ccc61aad0cd14abd11352a62ad9a89f0899ed5a5acc61b110c552bf6168b))
(k 8 12 0x11988b342950730632bd20f05082be57efd2224edf22529f8e92b0eaf97e847a949bc75353e460a0e4ce26fd2267c93560c257aad18256860a0488a0e60af55e1f2fd15d98ab516033ac4a94ac1c17a839c55efd0bd7c89583ab42b4bd9a87d4ab066625483ab4414be4c50738a26af4cc34232b520ac54f8ff1329f5f88cbfcbf11b808ff14a98c6ca19ee322247b86a7e224347ca1b0b04c4debf8e88c93146a16bf86bfc4466a4451b8e9353151b26a62c461a9f569050a78c97ecd0714f94e80af42c4f70d20231d4a2561b07091a7e021194058ea58e9198290509f29e762fe169586b0488839c459a44d292763a276c141c4dd559dc44255830b86ab52703))))
(br 94
(br 89
(br 133
(br 95
(k 8 13 0x14582c1c30a12fd084984ae4b4fd07ca229345d54caad099889114160e46c49a6a9d7eb44838b52162256c644295a4c84c90b110feb11f233485889c4d14989a9267134440d265a66a912071116130897589a226c8b08b1868a9338996521f43da5471345070e268868a451d8296184a65021fad109f24e0e4d442a4dfa714e893d1c5727c9abf6372514f4dca61f4720ee3d8f242a45a22ab4f1236b1372987325568990d69f04ace69e7b8d81eeee2e9334952691125499779ab45fa2d53316a19caa98e669504b1868e103490cb61346972583819e675f12b5310a4aa2692d1c1ed2b4f0811f4794c95a18c498c63f42cde230d)
(br 90
(k 7 12 0x87b0483c1441e0ad10a8a931b27481ca4e227c42a95a20cac113ad184c944944e9c60e4a43fa7438a7c329029760c6420737329373886510b3744c718c88da6e8526e9b27da31113e25cd112a81839514c94912f5115e3f92e8114ba4a324dd4ba8cd58225b5f25c2152e4c93607d318c2854fcde230d)
(k 8 13 0x24e909a30d0d14f9331b121505a2c11a2fd13268891d2c85a488b4a8d1215730728e2e6861822bd32650714c9dc2f8fe531f22e692a0c1c4f926d1a58d10609fc93329a3272e66e426472520a2e5fa8c8992524e9ec4c94a872524e9729392c3c425fa2264466e655689bc443eb0484ab632204205fa18c9b60a0e9506110f9bc450a2123ea1d824c994466222aa1fc9f39c466e44652ad92825b253f9194fdac4169e9992a52ca3a232d92c1c3e83199426c153299890a232d92cbe1a43d2f20afd23282c1d7297)))
(k 8 12 0x12f2560a0e0ff1181c144364a8387b41e0a4942b471465171189afc41c93c957e26e1a2730e3535fc6e2214392a0e50d073f6a72b04a8e25b5a9253457e294d12d438afea71b82a7c3f4f212f352949aa1e7b0b97e9191a2244d15cbf52e938289387b66ad48c8f63453e214cd1ec809a29f5ac16372f24e09539afc19a7140ad4f649cb54663625e8ecdc42a048c89f26602688651ce4abf24a3da36b54d8304ad3f8afc95369720e4c95a1324e8a29ece74392afdf214b8c89f5a84f9c5a30712f49cd64da644d8d1275261e45aa753ec123213271578b53f879398a8cf483b45191a229e3273a28b534453c643f99a40ccd328e7259488391960a4ab54e9ec52493c045fa5e4fc656a29666abcbf24e6690a39a7da24d4af1324da6abf21c2d4bfa88b52fe322fe6a9f92c6e0b23))
(br 77
(br 133
(br 146
(k 8 11 0x43c498a95286360a3c256639ee46af2564acb394e8615f4515f299188f81903438214cb0f182af08b14cca0a68162a3cc69712e46c84d1d8246d4a4a4429524ba3e2241c18e8ec12941c65225cc1868d13050725d1f119991123e061949d91ad48884098d2e23cc718f117c851e230799a061b49390d3087121667070639c47b3088f81be52618ea298c9313e8518e31c813193e9904b9f630d8e528d8911c48498511639ee46bf)
(k 8 11 0x414415a2c1212304f946ab484982569a24249512d7fccd2e1267fb457efd1230635fa558a17efd17e49a4705a4c1c6289bc8d5a60839c8c48e9307252c1828954d49bb144d6524d66ed1888c5182d126a4089549d25fafb045ce48583897569234d58212e40d3542c444452ead12e5a8b59a868a360ac19b8d151535206b512324e0e206b560c14e3191a2839823e5073060a445031fa256228cccd2e1fa1d48583ccc3f52e7ccdc3d849cce0e955f82562297232255022562210a9549c1c27e8a3889f4ab05f625ca4a4288c1c958c62153ec107b8888f11f4d60c0d6b0d))
(br 129
(k 8 15 0x66a7c9720286ad43351a379350e24aca43dc6d3efb3e4608a511b7dc44448e24ab053f050a08ca63a3c4c86d47a4e4a18247cdc9ba7c434f90e3074fafc86847ab42560e2d4f70d948b11ec1291c6bf072b98e47a7e4afb8884f8de9cc351b0d1948971ec3793ec186c4437821a4e99d826fafa7e1f20f75f609bc23df2bf49838b04a5182479bc7cafd3f2582cec8e8404de9d31e0e0673789d3dd7c31d32bf928651f24fcdcc704fa3b578c831cf71f27c4d63e0e67b19ebe6f92b047da4a24a9f5fc6e0a4647b16a7f12933a0e4a4f66f1f62028d3993d4658e9f080a4a99378c71cd3ebf88c8c246d144446a42c182826e8f4bc44539a21c421d5d6ac1868344859b8e3112b46894e16a8d24b0632ff)
(k 8 13 0x734094a26a25d0252cbd0e51d352953f4324a465fa21a9f2bc3092f19e4e4bce66f60886a54436972583a4c18cc71cd3e49485232929c60e2041bd5e2153f1b31c1ed5e494de1bd3e734c84665663926af2be5165e6f09512a80a34e69f60c8c43d3f31d0724a63a3e6641d3f27f3b1524492e52a0e63095839299f96941c6690a54cfd1f431ee5e4bd3b2360da83a14a94798e6320e6088f31c6094a83a145284f4798ea931ccc4bd82734f8a92346f2fc5f892a3e7f3b0c13b854a3e7f2f0852d8c139a7d26484aa98a9e84f9f994578c590a7e810c6484de57462c853e7315f5797e1ec734fb1e4711)))
(br 73
(br 125
(br 130
(k 7 12 0x12f3f1024e8e72321618c9793e5f9c67e42e4725012e5f23e5ea7103214e29f9f8b114539a7caf23457c6647110d12e52e4945cc44538714fc667efd11e104890db199789d25f0d20642a3c970e24f4774a9a2734f8959a2952a65150946a24909438c8accae4aa29c55ec10e2588689124a97215948c9d4b3890a5b0e28b4f80e32968a4a869730b1125ca5c8cd2c4fc9d5f07)
(k 8 12 0x26a2e69aad0ad4ba472530415a97a6894a44611729723290a1452c852d8854ba7ca592e54a564f91948529a9abe0e2552512a9284a9e48da2a7d830d1123052a3055a41d72224ad41d162e50d12f2d15a5cca6a66885cd344887194a830709586a4ac10c141e4ed14f817e1a689734d24a24653075fbf437a1e40d1e0852a4ca8ccfe4621b69092aaa7132cfc54856da66a8cd4e5e1c43992e8d0fd5c87338d4c22d0a494b94bc2c20e4667f254d50a4d442ccb254bac57e234a90f6838d11a36941e5e1a3432867b286496ba86c1e168b08f5289560a0e12f4d0caa541d1753578c11c5030ad1f52e5490716c97a0f3342838c1c428e25781c340db354950a8f1524bae44b94525485c9582919cd3f11))
(br 133
(br 95
(k 8 12 0x1722461b4d3e47c92d1133da47451a3358c84790a4b8f74d25af986c442e4d11a30da68ad1330d08f93b45f2fd0b92b4426867ba68d10659b8714e9431ed8e992b64615e589ec3d98e0e29d19451d1350ce2c758a64848b12bcfa8f2223883e8da329fd6248ab5f325085868b908586cccfa232712e4ad15a5ca1516414ad12b0d4c823cfa7ca54fd15542c3442a4f0521a7e9272160ab96888698e4368e41541959844e87d86c9c163555065652d8f1307d1c9fa576233328a194889c58f2329a4b69252696918a59c452d628529ae64b07)
(k 7 12 0x1192564ad8f250f915f23928688d192be5fa12b25345820c27f23c48e4a68a7c344b94964e255252e4c2af83c143f50960822e0b075c8f94255a86845a1291ab421517071355681d55f453eb063241c83c144158283c8da28d20e9289924a86b055e30457c351221e96a0e8c91986d24849fa4263286cdc86c4caaa5a8c8ca86c955a2668488592ab57297))
(k 7 10 0x10149480a0e8d09f45911305ff19091c95f2286478a1c94e24d50d494975888e8329c64b5556cee22bf27e0bf47c9df2919251259dcfd2388895137256121c64a9f12a449a243449cde91c94e21fe3fe471d8ca9d8305)))
(br 129
(k 7 11 0xfe47c448291d8cbfc25e227c8465531111d23289888de7cab5febf21a46cad8c9fe18a85c95f21c4628e285a3c7d94b1b8287d1c441ea685a6e4947330afc3147192c142d9075f92e50cf71910726b1946cc646d293d844919838f70d232c515a448e335a990715c9aa3cb99dbee229f)
(k 8 13 0x57cbc4d61a8ca4a7e8a58d8fd3144b90b1983a7c4094a5790e2128da0f471133510aa54fd0c4a61e25471194ad6386314b5308c98d4e1cc1c51e6d31439abe867b978389128d8a5478b94360e26454a3c448fa38a02859798c8391e4d48529cec424c6ae93346d099a84797263978b931c539dd0c5490a21a715a9074692e224839c45710ac710a295528f0e2b931871314568fa9739d4d3f1120a86828e6347a5ca592868cd50d568af226891029718a94a95fa4847ed0c90a52409297ecce0e29423cb94b8b941d520e289ab4f6bf092d0d133dabc31c8583868a3cb9a188923c839c4b9a986390b0711e639734312e83d4ca615a9739a7e230b)))))
(br 88
(br 130
(br 89
(k 8 13 0x4645f89560a0e1422d8cd2552e5fc9460a0f534f8a54d4879ec4b90a66a4e5f2b0cd8c8f617e7d1726697f254bc668b928519a097f5310a2159ad14fc6c2fccd5097230446d9aa78c8639720f67d4257e9517e5c89aa325ccac9b498c73da7446d0a18f113db364a08cc44f613f1b42b35a3230bf48ca53e8cd2da9f6884fae4bf3344298e21b2566849a157e7d10a2849f66b460e27cbf020ed2714ea3309608c103690a7b5fb1c388bf86a75330b)
(br 81
(k 7 10 0x4fa7427607191033ed3a3ec7fc0d6b0d0929f6a581840e4b23246fb12b92893cad197da953eb921a5083fd23294fb1b05793e9d91bee321f70d09c9f6362bdf71946b1c25d277d8833e886bec86a068724e4347d7da7d235a82ba96c467691a5efb46d1ad1)
(br 125
(k 7 11 0x11904692ac186abcd103dabe46c7172434ee2e450e1252b0632232c72e60e2945291b1c4f711127214fa96c1da29f20623d3e23686a648da1a7b4a81ee4b2320f0d669232471b11b48d0325a41b34f7116881bd3a950de4f97f0d60a6c4348191e9d92849ce6958388f0955793a234e6274e242c1d7244436c3427f2f48e22d16684850392a7417f094ea544891e3891a4ac358293)
(k 8 12 0x1f291c9413b257ca1b071327c8712661acd1f252839b3532d111b1cc9d4aa32254378b53193e8386b0468863be61a2944ebe44e8d16694d23b2363a664a10a9512a990858693b2524a2154f13b259092586ae41bd2a1bc855c932172852744ea3b2392b1c2e4c7968c7368c752852ce2c7468bf25e9db1d0ad18384ad3e63c950d0bf6393a86a55829318e2757e0bf4ebe463a951e2fe461bcbf05fa75f252a3e164344959a7b88820c2a9bd3e42d7f250e246c345f93a86a558208d9b64a86a648d8868ff47ad622d109a9eca50509b4d194a37239283dc8d192761be46d143622cd01bcf72946d2a48d0b4e84ec963216137c2c8d2548593e7f97eb586b053703))))
(br 124
(k 7 11 0x2aa46a1e6384cacd7e1372310b9b89b42e52c12468598ea1246077949942887732a761624f2b0f7232524e98f0b59afe4aad21e27d131251321964aad24a95499253044ca544b43dd2e4aad59c2d7f0d0ad85868a1a43d5b0b4d90d34468c1c246d14bab566cd)
(br 133
(k 8 13 0x40cd14dc9424b034db04253258180f725a6afcc14f9a227d3612950b44c7024d3a63a643293e3dca64abf59ab431e4a2844f92568a6c24b29509354bacd5acd18e2cd7227c4957f0334481a6c31e4a4b894c944cb1d7eb356847b442566a11f2581892a3da29b5a80b520cf7194dc0cc724a418ad4bacc464fb4983dcd5254d84993e8359b459b1104eb34f62558216ac14f86399a609a31912e8399a2149560bec888ad23c7b9289512e36ab44a9ee9a13ead0c295608958ca56c94999f66895592a144b55599a4a1fdf69583afd262067b03dbec4cad6622671915992bec99ad60ecd0f62d424c654ca560ebf2327d88d11afb4a88318c4d6c61e6669f13e464f627cbf8d91f035ab05361113eb344eb44971a224c96b440ad32659289909499526244993dc955a18d251f4994aafd670d)
(k 5 8 0x14609b88c66071d3340b54d89b8cc444da321354eeae9b5ab06070d))))
(br 124
(br 82
(k 7 13 0x1392a50e7f8ff4bb14569a2137050fd2760a04fbf66ea11a224dfa4ec15372560850c94344a192a4d8e0da56c944c5fb0f0ad92c8c31c9d92c158b0b12550863c8c50a0292c75822172524a8389f3fd47236285098a126633150b23a0cf3731cda4ea6e4a0c591837a6e172568b060b030a76690b68880b1c42e0ed18290712342e52ad056c8d367e9072b42666215b3752e4afd85b1d42b3)
(k 8 13 0x48d050d1828fd5095256b1c92850873235a292ab64682b14929fa496461269511ac53460ac118a568a0a0a50b14ad928c5494a64190515b259184a8eafd414cd0511d64aad49afc127239298e22c13b3b13b0b4984eaa50b45c957e0919c53b251424244ec952ac182822d5abf66892916ad15a4685650160a3547231326084252591cac639fe0fb5592ced464948ea2213d40a864b3b45afc2752353890c9523518a721292a8d830562c0c49485bf54214e3f612952569190d85a760a216fd10b4a542ad21705688ad1fb05668c11330d0e29d334ad13a25325568ad66c8c8699a25d5a1fb0921a993444c905388299c52f254ec2d7eb3))
(k 7 10 0x17266b1c2e58efd0d14652b628c7256c57ea6c19a8b0a762a6e3234442ae4c526c45936314f71108e8daa734632242c516a53c643d9194dd1ad14db060b030fd20640d17055c9193f5056090525c4baa503628416064451d54ae56aa3)))))))
(br 103
(br 125
(br 126
(br 89
(br 102
(k 8 13 0x419493ca54a0844d064a0cf0b98a320a33526a91568a0cfc2b9599788523e831780a9425682495194892380af48792241848c8c91848c8eb28bcd55ab12625c93112b0d2e452c667207598a54b9878851063a97a9508f9fa960209b254f221a9b28d1498cd43290b4bcf24d522a51179aac55b110b99c91b4dcab2b63f95763273192929cae52305088aa423e6ab1868216832314b2f8082c60aa928a82a44a0a5e4bd1ea58c9230a59ea7317126528930f697a3e8b110978f6714991147cd55ac9)
(br 137
(k 8 12 0x1225ed4c4f4d13990b4108148848d4d4a123536489929468d9e826714a5e99258880a94c9042a65a341338c917a648615295c92a6ab147858c942836352c7348cd4f7170a0a6a8f1ed622fd7a2829911e55906b108933a9672345310910f6739aac4478e6bd0919ca62a5569930b1324e53a5291b0c98da144e53a1d52a4e54a67272549014c50a2945ea54ae8fa08569cc95244294438e6755687d869a267296061569d6628f8589126b1b2628c931aea1a8b83aab66a8f58864ab452c73263355555a6509ca74a213b3faa9d43993f988bf3e91b48a54123358da14f711)
(br 132
(k 8 11 0x57936ad13592a0a2e62242d3554c64a22ad3f894ab422c7b24a5ca4eee2b5369d27d2c2c52226c915e9190cb252e501202ad5298482a4688891d549f43e6a48d251a29f1259ac3cc94057a17b230eb11075a2b244053255c9115562265923acd55a2035306787841ac55a80cd54a7310f689351624bd23059290d244ad15a5c855cfd2f54e1b0f32652494ad324569735509fb184e9d4812c6aad10ab4fa5e1ccaba0c064685)
(k 8 12 0x25288ab45694a0e2ad64ce41c4d14fa02133351a2bd2943ac455a2024d53ead202a5649cc428489760a414338e711215024e5015294b214a5a7d7a16283145949392160a42d1788a469eb90868952161e9342d2314b858a957cd5321a323051568bf4acd5620919a95a650b92e88d8f6bf58a549a8b15ca144dd454d55a4d4d14350a0ca5691b3dd549f4a828a7331d5b5d2aaa9579d62221f0b2035312f87a164e4852a6233f2162549f2b636106ad25e859961e80cd54b31))))
(br 104
(k 8 11 0xbf246106c788ab450c8348e6a2751b4aac41d6229a98e18f1114512f354daf55a12b3512a2367b9aa6d63132228ca461cc31ceb110918e7379a9454d526bd5684b9d4388fa9f13348d133a93556a6c2ab233aa0a42a0d63091060ea83588971bc1d622516468b24c63a16834a84c87313941b1ceb115684a8958093e22e93569cc9189bab5264cd1348d36975eabc45d234190a45c5687315a4aa5e5a8cc8d7a0794faf415597acaad499941e55a458690bd3ca7d261749cc2c5551eb141a542f68a514ca065349625ec8d2faaa162208d4dc644651a24c9b5e88d84a7c91846cce3296a0e0ab9)
(br 92
(br 94
(k 7 11 0x13b16227723388891c6229f091afcce28abf3887347a444962e35465889094ee4701087a06160718ca460a27c37a44528dead94836a664b6273f1aa42c362227c21522214871bd5a35434a16033f91a6c233554685f26c88a33559794926d556a89291a1c6a729444d58788cca41c6a2556232f0e28d568489cc479e40e69b22292d2e8a714f8428cb2f35454e464665f5f2be0293)
(k 8 14 0x24e1f2909894e1e89b548cc14204a5354da1bc63998bf195164ed6344d561ab31465271124a2165227cad1064f89f3389dd555a27c41a6d022e88ca0cad58a548088b4beaa8588849aa497a2222d7eab04acb62294a029b1364b47994827a6e229f6ac340914a903454ec4164a4965363399454ee4625a65246261bc42a0a6aa04a511a5889db545fac62211a9f2bd024646552d0c244afa29254067723458228d2952a480a042451a2449f82d245688d2fabd26234a7ac480a76a7a945291a6a92d2b489c656295019cca975294f4656257a04a1a962b48f9da7d07170854e93e23c855286541432a042b4caa525291a353625492c5d2915a4e8954f856a329558c4492a2ea984e881235375791c1506c7))
(br 86
(k 8 14 0x202af10648eaa2c66e92a03090cd64864b366aa924a44c58b366a64858a54af26a92c265204fd1592af0b14a83992e4a8ea6910aa88b1324ea7b3bc4c9a885a5f450939b9061ee27353b8754d52acd88c344192a27237a6a835782c622952a62644c951519a9198890164a4d9b171354c91a44c2229532888a56ae73528531dc88a559a13189cd5290f61a50b0754a9ec3da1665a18691653492d85996271109a9e6ae202a5029d0e271126b0b3293546c8d36192af1573999a468cd588cd4248499b3564c8c4d61226a9f26a4aa355f292120d3651ed361ec13e869f5792366c4506c720245d0d0ea328e638d155e4950184839d4d110e647c5e2625c24ce273125436522553788a033b1591cc63c8c9392a030926a4d47311ac7918555455667f2d09e859633588c4d36bd)
(k 7 10 0x88a46b121691a2c6aa6a9f216918958891b42d239aaa480a1a435254057b090b14a848a557a45d110e64692b352464fc7588a6d531321a22ed51aa86c44878ea35523354a91729e809931b1930d07b23d7a4ca6c64931494ca45d2344492c1535389114aaad52cd)))))
(br 130
(br 102
(br 106
(k 6 8 0x48aac4e4ce136ab2fd222570d4188724cbf31e02a108b4b886a8526559014ac20eb28b2021c522bd4d895911a7a4ca4a564e5414469eab12b3aa6d52b9)
(br 131
(k 7 10 0x20c41b1c0a124672c723d16b914254afc0715ca457a0ea42d0246ae58e1394ad72751721ed628386a6c2c48791885ce5115c9394bc26e8f2d04da86b32b8695f12351123599283dd1cc90c9a49732f091071649067ba7ce632b3)
(k 8 15 0xab12655ae4509264d556bf1422c4e2b30b9958b92ccbda4875868bd167490b33da5f0d80a6c2a4649c5662c536152710652f96212258d1c5d24ca2b24e2b38c9394644999c5494a9126a54a32c95089b234b150418d3650527432669c89395c6572284ab126a917a6394386a6c435368cace02143430b33894335032acd22a928e2c53595c245594105d204b154d4458cd567630b1488bd2ce029b92a3c26c714884993a71064d3ce2a90e29b8687d494832b6929068f1356487b24672272999ee8a718c8a94641ee7e9b8082a4f6714950d247015f88321a9b10d4d89b20e864bd338ca3d7311)))
(br 132
(k 7 11 0x17226d0bb1a7cc740c4650b5288926a7124417e659aac53ab3059d1e3285859a4536bd1352fc4e97a9b9297227ca52f49b68c4492a064944e91b03136c750820d3a4bd1a9f13a46b1d72464536161cd1a830da20d1a4dd7a9b68b045e93e0914daf572d5)
(br 92
(br 167
(k 8 12 0xba404d246aa454d1749d0c998e60c254cad260e675245665d54728248ce6071909d4995324cab46849a3440516bd2929cc355224c68a3480af424e569c94324e030d4da14548246668b22e83a1859cbcaea73338c84aa0ca3a728b08d9a52f8697a9b2529ca82194ab9789cc3666a942c446897a549364591928296aa56654c5e9c4854890b5044658e919cc1c24d2a12695868c74e840d065f0674989b41a54498834db4441b1d1ac1216435264d855a350b09795a6d2a40c85c5c94a229ca022c50195c351612b22d0a4b8e69b5e85e91186a6c96a1a21b3388aac8891186a4d52d5)
(k 8 12 0x459cd3940c499374313340e8f190bf1a2932ad1a2f50d245014da144190a15da3cce3225f0d17a8f4dc444cd398c89c8e6b38588d2f5362cca5a7ca4a4227c9386a744851652d3e20c91a6d8e68a3448888d2d3ebd3884e9d48311a932cc31d1a5e8ac926834461a9b42c1c12b8ca0d2a20c3aa54c74e8831174984f0e7214da7c578af4188340536952324db1c1cd2659d36d14689b0ce0e68d4fa4c4a89f4e88cd1d1a8386b045087d2351642cab4a8712353e5e9232029507148af536d5))
(k 6 9 0x2f44be02266715eb442cc83509a22f420d8e4f49d59a1aa109f5a849a7d7ad138c1c4a921254c746a1a2950d2f5a2c1))))
(br 134
(br 102
(br 136
(br 86
(br 61
(k 7 11 0x7326c932cc0f24cc9ba3d143ccd632830c7a193654c0499854ccd639f88314686137433293342d4396854b556b250ea2c86d4c85de8b1912d9fc2cd20e641c2c3fa16b326cf24ec730f29b0e69326214c57a7a4a3266ab338a545792e2545a9dcb39a895162b33f93f12e7727ea792ab3858b34d8d51442bf3f9299459cb4b516598a729ab255313)
(k 8 10 0x1fc25626772328f0fe4a90e545354651eb30d5638979d5669b28a96a4a24b5d978716aa4c4ec6ac4d56226752c43a8d2955984b5aa979fc2d4d26aaa5262c43e8da388873cb55364f23222639a56161627f4644ac2d06464a90874ac2d662a48c95269152d549841c2c59cbc43b546aa4ab14d99423c9581838a16953989512b3f23d060ea589fc8310e3a88734a54589528f598a90e223d5377232495371c66b2f0da38952d5498858b3979d441966b1079418c739b553757))
(k 7 12 0x2267b4ac2d53391530109dc2d2a1ed52c917e49919558d54d86aa6d194188517e0eb2d4db56723545faa46aa6e02b90812fd2a4dc852324d8d258a3c54a323e89ac64b53889b0f31941d2a7b1368c89b4652a5c8955fce4ea0953d9631942d0617e5aaa49783ca54f69b8089312647aa42a67a42e621ed0b63853cbf3c9ec57d5b8c89319c5315e9e719aa5592b3))
(k 8 11 0x50cd44057a5893564a3c54824e1f353254299226263434645992735649132321fc8f9aacd62ad1365e8830a19ace5320a1a1a6c7320ca8a73130b3928ab2269b0e6c70e6b39aac55a09559c1c4a83da55662bc952cd06ad64c2c2a57219d0113154ae454ab52607156cd5561d450d73012b5360e62855244e6aab8b84d55992ab4559354d9594d5072b1069a93f44d5b310256534dae50212ead26d6218c429371312e4597222d568350ce616d5))
(br 92
(br 106
(k 8 13 0x40d0c40c2c1fd5983a568b841e767f88a7c85a2e25ca1a72819fc2873b4f9428d13ba8a62a9a3895d0c548b14fca441c2eb22a44b4b5a18a91fe769f88a2c9487329e95ca49dc46a25454f13ba8a632b445521bc4590656c4616ab131a182850e38cc55228438a7c50ce32b2f4508e2a99487913e569fc2b56a83aa622930c14a91651c934f97a04b9994341d1c6f10a939588109640d0c3992b4050a54a4e5e103432b4379033913b10b3940ab32b8583acc494a5e8dd547927212e9510ba1a2d064c53e27c5ea5ca956cb6229b)
(k 8 14 0x42d2a8f216851065ac9290b5985ab49295a85af442826d06851065a88326d2ac14684288d4a88108d42a4d6b071365a89b05f3393e930af26d2a5aa0d1ac12168c9564d89b20c2a69e9346ab65610b0711a378850a8a350a7149ab57b2905550ab1419555153e4b4a2c6450d062168340d1f553a92f27c555068397eb12a44f90741c2c8089f60a6c4193e27d83194a849aa50313e558a2c64a9498950f28513b4aac5364f0b11d46f0ea58a0d362169555919344a949d5d5a15293054a4d5a8590c15d55552759787585a156a136b1404ad0e249936a2a7d7b11))
(br 87
(k 8 14 0x15924cc92b264c2c419264bc9f42d671117a649251425992664ad6521133aa74b50554184ba728344cea515015e8419351073b38a7c9ac056ad1889ec2d4c9948c989864c2c64aa5662ccbd68a6409740926b568b046897a0652f64a5ad6426295468954957a939482a566990933894280a342a4e2809a2bd9a8498988e2939ba264643dcd49cd0d07291420ea2866b3941c2d92194790953284a9a4753cd0c928794accca1a762749b3d84dccc4cd174c4f74326b3b4f93350c9f85a0c99a6e9793314334ceece202d18b850d5f98a8b334fa4c344ea92899a4b5d4e68ab313626f060b38d9952612f351fc64aa43b9669b3d87b85c4e22ad)
(br 132
(k 6 9 0x26c06592ac55a0e2ad6a92f10a5ac1c1c55ad54682c4e6ad1030e27356b566a106c120e60a4abd0bd42a6a2f64aad07156b553729)
(k 8 16 0x15916356cd4163073052a194a1a0c24e0e1953b5468695152195632556ca42c49caccea1ed010e69f13eb34a93b12a40483638954056675055b1ca29687731cb332c955b11152608975884ad62950e642a7d7e2549fa563ba5c4cd522671139b1d5ad516a6a9a250d112350b0a98885eaa5aa935681fe6a7b14756c944e55b0b0fe272ad858858d2b554c45662c463ab43556a2226a9fc50e528d56a4c92856c965216a32962194b5324f6a988894ce4c927219c3297a8f1ed5a64c4616b33e8bd0bd3d906c1058d0cca2ccf610a8d0e227994544cb255eab417ac756b5460850ce5aa3546f262929aa1ee733556c2c23c1cd667b3a880875599ed2a6a87b355015e8b30d26ab1c1518da8765349aa4f0b312d4cea259d94d214c639668f858a96a83992e772cd626509e304ee13c79195667b1524292ebd56c453713)))))
(br 136
(br 102
(br 86
(br 99
(k 7 11 0x1fc4ac643551f350b1929252943da563212d45cfeb10e27b9a896a6a929ed522749128a1ecf264a5616b32325748c93b92a56160e27b25a4c922b11633989f99e270b083388791c52a1fcb49c522d59aaac329454d4a29683a899cfd2b2d494968a3353d9314643a94a4acb52511396a333585832c9441cb4194e23cd742ace23ccd5aa9b)
(k 8 14 0x7346438a329300d2b94de672d1724ec941bc4f99b55264b452d3b258b86491e9ba366aa4e6aa91563494a4dd192a65a16b5113aa9464afcde4a1148ca16464d295a29450a5a568b192a62e1e46126c559c43a94a4987355cbc4d9334bc5a847cfcea64c4ec22273122719a286496a71071bbc4e367b26e19c732449b558754ec2c8b8b0a0e5ab19aacc0e3334bd253546acd438919348716aa546a9b52624a6d163190f65884a9c5ab355592f4941ec5dcd295a2c645892f2c4fe162ab274e3355984ec953509d2e4d5928c946cd59aa4d5303))
(k 8 16 0x10126a8c90181913465034aaac9c992809354d89ea552512b3555aa4978d21fca947843e6a812f4c93d8b50f69788d9ee6ac93890b2a43a83da9e5fcd50b64a566208fa099432a2e9a93541d1c4dcc74fce30f9281564e9d66a5a88343e4a274fa17a64d1487c94ca4d419d073a8d244c699c81cce33564d14ad97a81c6ca2992c74a9ec2c4ca52841e8a694a89541cea1a4b14183a8d2959c8c72d4a513f45d2b450ada9f330f7134acd5928f8c86497e951454a896c4d1f1916a96a4a4b5253daa44bc8f10a63a8a7b9fa6e02b3206254812f440a164d94342d6b254282b8d2952d4464599a52a26d024657b45119488bf26d1980c951e2029b1619985326e4aa945c2aca992c0daab9))
(br 106
(k 8 12 0x40cbd1571326c8193e0e70b6388707b389ccbd2ba3993541b1c9282c91231c872aa7338c966b03848499353fc0cbd0a50fe911230b55b1ca9898898e61bd524baf49c9522a41cd0944eaa711e66a20220e26691094c4ca1146d419c48484f899e6bac74dab44d95a1434d9b49da9e55887498ad4dcce5a42ca912554a4caa8972a54525e6d928a19b65a9b5e86d20c1c4ad41d0ca98b8ae97a9f2b427c6dae8954955a7f2a606b9)
(br 94
(k 8 11 0xa29c55e84b4454854a168f1c64ab911309f579c489aa55a2125289793e7157cd5a22a427d138c95544d53255ca4c192aaa44b189858895244f71331857d142c51e1f424a73238c6913dc4e321734510f92c244793f3d88f1cd5a64c4e16b312a68a02464d10eab94051e254f60fa3ac4cb912ea512f4506f399452e52e95568a1a770b10a9d92f1ec87d461211e3da44ad89cfc1729728a5893b50e164fcb3979955b2192827e6e63a5468a33451a292c2446cf60973dc64954887b80873194a2a5c5490a4bc2cb156c4e6a9b)
(br 90
(k 7 11 0x4d50b8490b0fa7b8984f93a7157acc42d66548b343859a74ab3492140d3584824d3a9f14b4eacd5ead2424662e8593e1174346443cd2a927eba22cb327d3a0d29527c3a8d2a956ae412659956ad8984fa02d11a2ad5781a526d127d72404ad2940fa9f6895aaf30857ab48bae49a8b944e32d14b856c4c1d50756ae5532d)
(k 8 13 0x8593f4dae44d89b96aab1315624cab529514657257c5c1fd195c95e1070b0af41ac67f1569b909099aa7c13f3f0659fa2e935caa4465624f8bf49891295560ab3693e7f13e89c6441ccaa95cc0c196421956d2a50b089184fe2c6a59953612f32d2d5f35988196429b1565f85fac4cb350bf9ac2e120f61ec93264955f87724c7f19c4294b549eccb290af15cca42cce9d073858a53f936ab14758842cfd368586554a3e26b314a3d9192267f589372274b8589f09f38a1c58a444653eb913b4cd433887b2ab434fabd062169115785a955648d1311e2a4ea4c9570b2da9f2664cd564cd43419ed36c7)))))
(br 132
(k 8 14 0x68a5c4650b5690126e1ce02ad9aaf42cd5a83b344654a0b383b3426ebaad588598994f89f0bf39acc39b1d62ad9a9191822c55a9b5e840d4335162142b331d3640c388af26ca550a7cac8389cd7eb19aab421e5699536bd9485fa7c42acccd2664a656232739a8a2a9452ca452c842854a4c850d64bf58cd56633439c841ccb3529635d119194e62c4a166cd58ead12b2fd364ad6619432acd5abd85c942164daf41cce21f4bd4da7e4a19aab1369f2f60224a46c0c91a164bc215232909f3992e42c8d36bd5c84393624ab139cd49286d23652163254066b030733366a19a39c2c44d258187144c4c91248c95013999b355590b101aec8c4c5013999b354db1c8089722625e4a914daf55ad5)
(k 7 11 0xaf1198b8c79aa9464856abca59aad44957209b9aab51b89af46497a3255a14a6497e59cf42cd1e1528f5ec9431e320712a6a68da4c4aa5f4564ab62ecd15a4d97226cbd40e363349b0ad2f66b13918ab1421cc7f55afc1ccfe41ab4b914a668c75682948da6a0d73430ad52cd62ed5))))))
(br 89
(br 137
(br 90
(k 8 12 0x2524d466b26170d07b42e1af90bdb2a8249e52859f223cb9172a94650b8ec1c12664aa4a8cd4428991334154c063a137939530d10a2b499215531d26e8795e2b59b357cc6c12b878a5cd6128c9ee52a089aa5286cacad858559518dc3e3a23c8123647895c9d3a5ed044c97a2a48521654a3cfa0f6a18e8a913aa13455b4b7cc941fe0e324d64363655880a3c80a6e5c9ac23d7223d9aab26b1ba084e95a55c9480a6acd0ad324bd8d9570d7c91b23c1f2c9afc342b50d9384193556a7696af17e8c90d3888dcb50d549f4568ad478ad17b010cec94ab34f62752d075478f651c34928cd5655d868af21c4e95621e1a69aaab43361ac98591b4342154ab9246a5aac1855a44889318bf38cd42f5354dd1e52d3a23d7255c644788ca4b4b4e9565c93786c2c8d9378695619c8f5caa63b11)
(br 126
(br 100
(k 7 11 0x52ab466c342ac8f668ab4886391f4b2ad4b1717a4890a4054a156931f2214a52ae2e2c5019aa168f56c243a90a5488549919489012a54a7d15a075a28fb11868af117a29548b9d4a5a3655a94448c746d453ea160299)
(k 8 14 0x838954c831e969968d0468ac51d2129983fcd5a2f91f24451d8c8a085054b1734622274a58ec669685a0c122a93e84a9ec488952b4c2152ad45d0d3e84da75a275888a90d11f49149898893929f4d13aa743e87d0ca9149849a227d3aab4444fa1f52645caa9f4ea957c84ea44809230907540536444494f67348984282854d87c9cc9d48b457a15a7d04b3ea7455622951f226b1b10a3e64a5566a7b5687b4aa44688fa1ed2a9b588f94442232d858f6a0ce50f13aa2c742b6161374b55b0b47820c9f0b4e898d4d113e5358da448d90f8691e9b4cafc19d2a5c94a2041948eb7232674882453a1c49156be45c89156ac432a82a5848245f21194899d629504966a9158ab4117a2a6aad256222456222e957ca82cd1412831780a94c212a56a6c29298a03350e32556a4415ea688a2e8e895a0a9532ab))
(br 134
(k 8 13 0x10b2724a99a56cd52925613585d0d5a1a24c90a56be63737132266222b4998d90b4d5290ad4cc465aab03f953252dc5b888a55527b0ea568ad88a3b1b13a204aac452a07f58d64b74455b0b3e8750a3405329507588aaa96af53646c7cab41f6aab70ad308ad3ec459abf0f654d6e0b71ee8eab4ae4a264a8c6c5f8995585882e9ecb7ad956ad50c963a34468d0c34672b728e9a93568c6df30f1357c88bd15550ca3dd0c4389321e7b57cd4e211e7d266161cd6e265520e2ad07b9aa169909b9c4654ca8d7a0712a55a2a56e9315a54a3d9a264889f52ac9)
(k 8 15 0x819f499324ab152152ab1530746d328bc042dd622fe1613a508735fac66a2dc58a84ab2169aafe522c4689ed0b145297293da16bf09925522ab888858fe285527d07d1ccab2890b0fe932acca1ecab50a44228e646cfb557c82157f114cc80854afcab88a65170991193da36859f57f258eab411124d5a4750a4951d519f422e958887d2663a4244cc466a42c389612dc713da171116eaaa82f90f6aaa3a84c664a911018888ca0268c466a10b112663a4a50f1228ec445148f274a33a88950522f992a6d7e25484ab484c643988547a370164af45b82b442a52953dafe2215219522529194a82dd0ba290b9aafc55c5d5a2fe0311055ab57f25309172622dd9220ebf20ec99ebe417a950bd9ea4b4728a92ab57e5140f6bfa287b9ea5593113e89b13a5287b508ad4dca464be45c93556c449aa222fca194c9612cd))))
(br 134
(br 133
(k 8 12 0x1359ba85050429533788ad45089f2b5561fca31472b27d7e2644aafca14ac9f12555ab66216ea115aab1162864a2dd115eafe3a9b0d14e83e9a311568d113a83828811024d4eaa32649b9379aab5422648124f110992b66e93cd56a137a2a649b830a85064dd32ad15a519374cad592af11e4296e25505418b7508955584087588a3c88a156ab913a4f84ac45054184193e5d1379285464b379aac49b906815091720b254ac285594292556cdc888b90e29d5b91956d3d561424452a7b12527d424950227e22851254eadc3094224a9d25622ad5f840a149aab41a55a26aad2153f115a853d569b9c45aa7c56a84389072fd4f1c622262b556a5592cd)
(br 149
(br 102
(k 8 12 0x4dc7ca6b0f09327e4e284719a9014dc1445a2e136f94757e156b14060a254a9648f9415352f45153582a04b0b256a23abf2d428f2750e0258c164a8f09b5fa1e5aa3a2d5f2284b124e818288f24e9512a7164c1c0b580cdd198e93512a80afcab14750e02b57c8a14b50f2529ac65622d45aa528bd0c8ec9c8ec641c52a9bcd592ad1925f95632492a13771565fc9c5f8ad2e5574f4990f24abf0e2ab4e9312c455d3d1643c56972ab2fd36b7)
(k 8 12 0x11923a3e64b2710f252bf9290f42adc87887a161215b3715a96aac2652abf43df21351254ea4d5b3715aab20292afe3a2ac50a027d3442a4e242a4b1d82a6c878811f29a9d449df22666a951198e9f24de6aad50893952713441029ac9d3a5ea8e0a11d56c65350938e8a382892cb5377ca6b275a89914649d32b50e280a1e4d66e49d3541ab592af16a24e9d2d60a2ac419570529e8e8939d493a060ab54782b234aa56b1d43c2c50616327558a110249ad4ab8d841c9e0f054290f2f40ea49936a14ec156eb9))
(br 141
(br 102
(k 8 12 0x232ab2fc9cc144757e1947b829d454962508a9284b13892ac90ad888758290511eb1649f49aa6243cad5589f25aad15a4fafe222ac98c3cbf8e832972388fa7507b4da7e0a0b12860b4911f3714f4dd261574f4dd162a51e712229564ccc5f94208724c7b5094f5599c50a7c9ba870182c941d49f2b5565f895648a92dc9ebf458879284f7358789a9dc51602a8a2487d0c9c949648b92727155d3c2850abf82c5c389f28e8bd1275460a810e2416c2c9478f9202b0b255a152388a917b1957d2a7b0e2548c927e328f8892742888a3c8521e26e8f649c43dab66ab5)
(k 7 11 0x43ca12665eb24326be9ba1eb50d15f8ad24aab28e4f89580afdf21ec3e93e80c94d1829372acbf43c4c9015fc466212556aacbf16e4985593aa192c3c3d97b058ea6c3457a8783d9d449df29aa54879277ca6aad5093512653ebe9b9379ac9d6a2643d9273345c24e9e8b93245e6abd0bd1ee4eb564abc1265bc7542255565b48793ebd8281d454a15271d11d54c456ab9))
(k 7 10 0x4745e9165aa1216e56ca42529a9ed2a45c459ac924e2acb515a4a8fa20cc9458ad9ec9f5ab36222ac6496e22c83152b588d6e3b1913914325ad845957112dd7222c5891d5bc945587b418a7a2d924fc459b05))))
(br 128
(br 141
(br 142
(k 7 9 0x16e1d5fa42b34478995faf483864c1e06132a11322a51ec92ae56a512b49d4a15685256a5648a0a14cd5f8a92b695adc3892b4f50b2782c5c40d4a132ad0e693af454b349b5f8ad3345062e2dc4d9b4a995a9557250908b2b9428bd15a4c8a52ee5b47d2c558455ca142951e2e50a599385592647ae4870a0c0e0e95a9552b5)
(k 8 12 0x1173e424f17529f22bc7ccc4a90ad7cc9e5ab5117928a56489922f252956abd24e8885f993278bbf48b9173454a214af5a8ab3e408550d06562f5f27d0a53e97b1704f926915eb44204bd5194b3d8855c82ca04a9855c96568f27a5ea154ab593c14508ab12abf3995e4d8a11112a51e5b9fa2850ac93e8ac97e55c164a3f43c8a5a0aaca11415b82557b417e89ea4b4b5064ebf093a54a59e9273f541a2b24548bf5b82ae72a2cac42afe4f058b87b4647ca224f482c9467b1aa442841656ab12b6494a408811c57a18df25b478f925b11282a892b968813e68b053dc9d6acd))
(br 129
(k 7 10 0x284bf14aab0ab52842c4572b5172bd1358c8e6464c963892a45565e863a8452d2b63b2456925549255048c94da0cad6eab5292710e52c64ab0a947ae56b1d22e2dd0791852aac98ac6b525e2ae4f458888b2e4c724695a5e88aac8c97255ad63a29463a3aa111112a81a2afc5e94a5c902b50a9294b78e9632332788aae4acd)
(br 149
(k 8 13 0x2bc55a94f9093a94f992ad412547afe2e496125caf45787d2dd071462d43447d41a951e558ab0b6b520e85156b75cc964f0524a4d992494bf3255a20ec9528c90a98385992a956a07f2dc85233279283f90b254dab416e54c5e5e18c7f26c1651f270b2b70591351e5baa64aa55589914d55adc5b95284c1c5b8b755c94135919928c986128b82bc9b91a84232614daae4aad638ab23293952b516b07106495565eadd731d1562fc93ad452c663a296aec65430815a957278288ead4172858ec2414b278ea0b2583909157173245a8a9649193258e26c34c95571d16af956847592476828522f450ab8ec9424b1d55a942acc78b8fa45c156ecd)
(k 8 11 0x4cc74cd17a668c97ec24429327ea2c2f57e9b0c92d57a325fa26a92af452d062f592fd8484da14fd2122956e424c97ed4d9a811fa848324a145936a515d4dab63a50483844b25fa5ba2c50a6d9ac719a5e9278284dc1e3a14a837e8a108352a2c50a6d6eb9045c744da644944da4f418eadd4a264b95a84dc74848a8a969fc963a91568505329b07356a44b91179382b66b2f11256d4e1215b354dd258e8992dc93a5682a57e89b16a26e4aad2128b8852c693a5682fd1725691645d224dadd9aab))))
(br 131
(br 130
(k 8 15 0x15950c6c57cac46ce20f6498ea9b50c7424f2b0eb0b4eae446e9295b3492a920b166a3b494d895122a0942b91422dca15c850c944996f418e88129e91081324f6a124a3269eb166d242554224ea192be6361c52724acd19a5250629f493e55d3354339324a994b53d41a4c761642c42d42cd49c142858ea4e42d275cd046684192240d84b10fe4aa840b69d5f840a74b9418b34193c96567d14248441ce42f4e25b89b42cac85d3d7214aa1292a9ae4a4c945b9532b16e20ca152c2c508b12864b238e87120ca4a572512226e5641ae4204a5959253da859a8b0a124a49657275284494238d2c8c9424a92b9292b38c9d5e49420692a166890c6d0b0e2859524864f2b5cad45a8489c57a7e88b46c5bcad4f5c82f6ab0b17a5c94a3e5231b17a4883fcdc90a0d4a126b520c2de825b5ccae4ed1)
(k 8 14 0x325f3272e491c2449e160c98da57277c92784ad4545195296217e16252d45432b9490b216bf88893c2c8d92b84afdf20d14ea45111228c92b939234dc257a40c56c2c5ae564448185be491a324ad1193c256b250a8c9656172b7015a9b50a94b1a8a3325918c917e11ead27d6a64c0e2216e7942484afc53d2ac915223d5a4c5114aad5f2cd11b42e9e17ebd2951628aad2953240d2b42c4d88dbe5195699abf23681a864a4654b172928265437ba4a6d0316e668c72e54a494cd08f2756e4de4ead5f89bab5932b8485cd2d03172548a526ec993cac9b8a192c6d0b5ac747ca3a2e498a564642d063341a292a464e66be45264b1d07c9a3591a292ade4e0754764ab74d99b0b1a3235f8c70cd476931b42d92fd))
(br 104
(k 8 12 0x15ef944493a1242632bd04ec2e1229442e6b098c885d646389b91ac48588726d63290c7859278d90b9bbe54223685a4443d3648c94a6e87c2d23095e893c2c85abc81a16b90ad8da16f90ad8189aca4f99592d21e4faf428d4a57a7434ab617095ac942e562858838c90b09d859238ca629b09d5897b095fbf41731ba388328c41add4a24f2f0e31b4457a0aac9d7e917e823cfd2f61616a5ea7c0dabd5fa46372717a7e85cbf50f85a0709928af11eb924e2a4a6c652712736885c242e90b36c9d07254792524e835189b252215724954d93a0d6ea502fa1442cb726d0b258497216e7cc6c0da8f5297f2593af65705)
(k 8 11 0x12511791bf446d3a2071b13a47cacfb052222de4a7e84d66f1116e444e23ec957a4955b1d1465052b11e914e8b716f258e88ec8dfa4445b9fa88827616959c64b1d5ea6c82891081518b0a456f2b2d4ad2168e96e2dc8f3e95abd9281cd629d2f5fb0920a494718d95a05d20d252c24d9f52204555a44a9274e3055b8a9c1482a3a6497b237e83aaa492a74b510b4e9255497a7d13a478911d66a2764a23d6aad1358d88329e7b85a5622cd))))))
(br 104
(br 129
(k 7 10 0x25220e225888f5ec641f284a8d222c4935cafc13b07849113e55a8090b10b94cad015284ad3a0d31156a4d72b504ec4572116b916e837f89488b20e22b92564ad7e222b52b506ff8cc342e4ff4185196e60a4a915f8ff0b75c8b77fafc5c85b528ff2e57e9318229aff2956e8317a5288d12547af47d84a8e5705)
(br 133
(k 8 13 0x4650505a9255ecac7ea4aad84cdc7e88d2dcbd828b50bd48c155e2570552c1c8284ec34fd11126f259388114d95c9e1ab510da6a4a4ac155e2d492c154a49414aad92cae12831fa8c856a6f0d50886c9496a1aad5ac4c7e8fd84909226fd05ec9440c1e4f0548afc84a3218ea52c442be5424d444d099a8f94264abf5e856cd50f2721629d26a91af64abf7e892a26ad14642982257353fd5b37131469062f4989fead3ac645e8834ea4a2f49d2a4ea24a4183aaf5735542afe1a1832b1cc4356e830a52f64a28cc11825c8bf5ea16570913e17a9f868c1106b721aa395c9e0a9b)
(br 137
(k 8 13 0x1191118087ccacad92ad4405113e888cb441d0946c8c399294bc64d65faf45897a2c4bd446320c79ca344091a2357a6b918f946d7efd1113297a8d89cbe6564e49cca51196c34466227c8b13e5424954107588a8692c642b6232d2360b77fcd4f9a1a34bf5e8a330446a14519821fe8d26ab13e55aa104d48aad88cb4429439a88d4d4a3a572594813a2a9ed5b3517a5ba15f30f868911228d2c42c66e2c4b7408a34e85196e8316e8d63d041d6324dc9da09625f89946af45950d4683ad963225491d15622341ed624e56e75162952168216e56a34bf07b4c97a15a4acc5624c429983592c498add1b0f9abfc4a87b2dcea2145897a9517a3d96e754b8852550121a9f9d57f110ea4883d96e14e373587be5fa9b)
(k 6 9 0x25645af66f0516a2573782a943f6464344b64eb57c84a93e4ad4a3043e51ebd48c9e0b071420af80846af45eabe572782a6c24b173e5fa14d10b4195aa70782882cad36bf))))
(br 95
(br 137
(br 77
(br 94
(k 7 13 0x1114944ae4a8eb543546ac25721943a8754767e95d052d929251d6324d4d54249980a3c4467f431fe122574a98ec44474c62e67efd22223dfa11e3f9473f6ac04de27f113e88f4442e4a69186aa4414d726ac76221d491355f33f1462456e479ab2b92d544c8998088e92d889d50f4252531880c450b24b1d9f89accc96a648ec6c214b728eaa96c949c95542b56570d)
(k 8 14 0x125aa8fa80b54fd098cd6222c49904e9f48f8e8cd1d6233f7eaa42747d988910fb41928122a998d0424682aac952a2543e932a9202b76682464a7d146992124c4fa1123ed064a9d2025bb343189ea16abe44d425532f98786aa66020c140963354a51d23b112aa8eb550928f253189ace49cb5424b554a8d52aa652aa549ecea80c4492be42a64b1d9f84aca4f912d4ccd44d5328ec6c9aa528e9f266851ca4f94ac941f6aa2028dac2cd3c955428a13049551b56570d))
(br 85
(k 8 13 0xf90da23d2a10b25523557cc945687ca8d2a2a6224245b8eead2229539877234948a942e22955cc340954cd259fa2e9111ab954892a5448a3c122894e95a0aa9bd23414acc5f20ef3345c84a2e7309588ae61afd0ad869013e44461645dfa95488fd42c5bc0c859fa955cb54929018881ec8f889fb174a8d51354654147c46061321ed2a47c444441d52b359891efd548952b4a095a80a3c5691135437bf5174acc5f20daad0fd1b55a54a3c408852b6229d1f246d9242c348eb3715f53cdec988830cd4fd2230b6aa548d9922168526a7f6aa843b89abf50b214a923688b246499d2a42cd550a661acd)
(br 81
(k 8 11 0x236b55497b1d1f280b54133317ca2efd12a548a99d8b7356561324e5ab2b18e170d12a6aa1a434d59da3615abd849cc45c94c955224a8bbe48baa5fa1fa956a83f52a6f0e3251173988cc5cf74310a3987cce4d50e28cc947cc6c54cecde8f5ea441832b6a92b4756a3e44ac95be5115ac345ba162172588a121ed2b86b55020f64e616555f21ecaac2e230d10b1edf2fd20611a7b42df242e1a45ca0be5fad54a87cad4889115ac744ddf28e8953d8ad3e51d446170d1113e4f623a6523e16fd5484ae17253541234192be41d5030d272aa88cc946a90b1ecd59fd55224947b42c85b555a0f685cfc57e77038ec457a7d)
(k 7 10 0x8ea02b519a6aa846a9f223e3aad0b5061246aa554e2ad21a354af925aac757ab725cec8691d3e64a23a2b49d7cc956e17a56be44e9731d839352ddab2b07d2228eae53a20248b55420d5889f28ed3c555f325568f90d5889f2ad4045bc756b1b))))
(br 129
(br 134
(k 8 13 0x2de5616f259dd54929aa95907157559dc744e88d1f45aaa54619246a8cd54593b0d5459f69203ea57190fb5585a8c34932ab20a8c91164869356568b4a88d13a42d6b1112a8c91a4655585ab485b545693b2862069b2b5aadd06ff222929aa5b88ec94d5aa88ea0b252dc82b565624b05223198d882c95110a185a149923a64a02b710b50b551612a255164cc444084fa860b2503fc9d0b50b5556cd1aa16f2b9492b46e3a2367d24eb58885aca51d4463223b4f10b2b82905216d51ab09558b1204ff23253d5585c4442e224460a85092c7511aa921444b182adc3fd1a276ab5b8559435585b5516b9)
(br 128
(k 8 10 0x1571d2f4276a35e93b56b542ae3a46c8491d45a3d7a284a315a36aac23d419a8bd2b647090a12ace22acfe5bc75aa9115a22d7a11e9315a4288896e8f45af420e8da3526b58e92524b232125ac74234b784aac5091a4756e8b6aae48896e8d92349d1b23a91cadaa1422860e8523a2a6228f26216b1d49676b7142d5459234ac1bca7a2e3b1b1024c4ea4292b110a9256232524a91923468a155416e828f9388b5bb5556cd)
(k 8 14 0x47445b548e9aa5a8d51522a6771d45ae44ee3acd23a2dc6ac9e4a4c59af913e5697a4945ba4eb515552c94cad26ad116b98e89f1431d6685acac95a924ed2baaab4b913b5b9728b6ac24156ad5ca122e485bfc1470b92c257a1fe95a4c06d34c9612ab0ad35a562dc88a3d1624546bd1fe117115cad63a2dc4a9335e84a93e7d1bd3aa313a23d2aab07d495460de9d6084953a8b13aab5bc744e848dad1e13a274fb2b5b839a743991aab60c245588b2d63628611e9d488fa8b2ad6e6081f6731b16a2453545d0c504fa0d2951f69f2b51bfc5589d498930b145bfe361169d888ab22cbd058a3a7d45a756e2d48da3495a7484aad82b98291d46d112dc88ab41a42a6231d27d1e1cc9abfc95838c74e6444717fa756e8b24a56892cad6e2e4ad1929588aad9b19)))
(br 133
(br 134
(k 8 12 0x56906193114accc2c7251aa42a2d061828144445adc4a8b2a3d5542bfe66b904fa1427d423ba6410cf69509564a76445fe8b9992522c208952a96e9941b343551616a8b418812a46310a215396aa2e6e16a63088d0e728b12d465559c9ab2b4a8d5474284d59ca3a8b23a630b58c92a25542609376acacfaa31329289511eb945925958991825490a2051166c953e214c12dc2e53133516d50855cc749f907474c641cd52de5623c6f459d44a99a24b679a82a4f6cd15242af6229f9981bd314acfc8b0a1304d59ba4a1bd350f9609aaff4c52b2b1520b3115ec75461821953212d98a2daa3042ab1120516d55cd0c496c62051199c1c4b88533516b71161824c5ab2b4aa8d069b)
(k 7 10 0x2f64b053f4293255ec7424b238e91d24e8ec164219aa11aa8e99b2506f33666b99586acc451c95f29b0a92b5727f8ff668a917b093fd462744ec251d054c44f65bb342dd9a7f8b79188ec447107166972b723a84a3e660e31d51af53719))
(k 8 14 0x12b92a2f0524af90829f5255ec645e8d5495f28b8d54cc042b57a414fd54823e4ebd17a7eaa6031d21a3e602434a98e84961af94145e90d54c76569b030cad2a3f495ad5522d57a354b51aa8b20a26daa9508f82aa4aaaf602ff046ae445bfe0a26cff4ad9a4945b9821177fa12592853a3fd2b0522efd1524a838aa56e27d5acd919250ff1731746c14fd0ad1b5f223b2145d723e536d50469528b7c82056e2151a7ea4e2ecd11a0912e62e8d7fa3a568aaa4b1d0a926e3a84cd5177e849d3e4aa448486b4c92a9b0fd49e2e22e42b96a955116b71aa5bcac8d95a7e88d5b8956ac5d9b238084fc948eccc4764a474738b8854ec299cc8ea6e66b91364a94f459171aa8ec95262e73b2e67309f88a3a9b99b361aab))))
(br 92
(br 85
(k 8 14 0x26d1748d030b76694a2a49b1522a54a2a56a2a64a8f08f5ab042a54ab70ee26d3ead8e8c1106b723a8f82891a4e8d2469b2ddab2b0ad35666304d52de0a8d83556a2b35723e4a8309b3fca649c40a229b23a56bfd1f331054451d998334d582a224463b334dc6e6e494952d4206c15aa348d982568b58cc7449496a32954789b20d0356ac44d8b523333136566162d480a429593c951e10b40b356e27c7720c46502b560c1406f82ccd362de16565272734f81b56570d22228285c442169588ab64a232b51255b91e11f115aaa63a46d250b54784a94cb72828f8b84751eb581c459a22e2432742e229512d50447cfcde8b96aa96a8aa91f1d49488a3a6a91947c5dfa45c255faff11a4aa4b2910a8da4a5ac741d447a5442d2aad9681d51f0b5ac444b4b5888951dc9b2790b95b561b13)
(k 8 13 0x88925a0a1a82a3224a2ddab23047c9632464a5aa56b1d0b594a3a1aa8382c36562822b51d54c4452d52d52229285ac463b198985263b091aaa123b1922286849e47014450d21aa96a92746491a56a5aa63ab583888a3a8f35420e221fe8312e354b741cae0b0d0d5808d550929153111531d21a43511a191d54b556a4a5111431d8cc1d1703099b1c37a464193e8ec849988f13a66a864b2b8288c89cb54b782a0c9583ab554250c838cd3068622d6e8382c946a8d52b46acae5a06f56a545696e889d63210a609aa9694c25d0a60984479826a9bc3a89720d1637ade0b3386894d0cc146c4757afd1aa14b1d3f4d5549112228ebf4d55e8b746cfd444d5869bc869114852b088d0d5a25a8cd9d6e4651ebd23a4465b0d4b9294743ab5543251294458e2228f12d85adc7e9aa8d5ec26269b))
(br 131
(k 8 12 0x17b1911984a3423325424b78e9aaa113b84a36107094ea1ac91aa8dad61949d356aa94860a222a6034b47854a331d222d5898f94a49491f1d434d58495eb512d7c84c4cd86cce3291884af43f51d87be48e9f21d4994191d23b190d584c8d1a2646aadca550b1e269b081b1e122a49f23b030de84af485a468891d52b1e321521528cc750b3791d91b1d423f429463d550d81c25923e449d5e84a7c3e48d91f1d89aa56aa3)
(k 8 12 0x31c5299a7fcac4f9094948e935929aaa163a6c3351e2d51923b375184ae3a2adf3254dc6c88a2e8c9091571d18e495571911d425ab2395c0c9a91b8ea1a6a853e3b1b43592476322d48c90964b1c1fe6b356464dc84a328f4b89ac2592bd23a8b9921378dc756aa9518a10e666c348f084c34e65299a772542466a4243ba64fe265fa2226aa44509ad6ec7558f947431e3a88cb519096aac8e850ebb236aa858e994253713)))))))
(br 95
(br 85
(br 125
(br 106
(br 102
(k 8 12 0x4f525425013f53524a26e02c724a1369123602bd037a562e4351126273a98fd42c10b3186a229509b88af42349b8892585b1e6640445895888458a9a2d230b216c998c344889145af6262b50115a26e02c712b9881cd5a4c5927184a222569b49c63a56fd80a544452a0e2910e28d80af6467b24a2629aab64625619c9185cc4b97e891828318b9246162270b64cc61a2448d24a18c7123662a6993170c72f4954d8256a34d468bd29a53682957ec8e026d)
(br 92
(k 7 11 0x11a7ea2c424fd4592548af47e8a34f9094151142cfd4a87e9bd0542c85a63118691142c39a164d91138a4486a0288a157a8913114793d361a4350f28f317e893c3489bf62e05344d22fd0a6a451f0d8592b2a30313626e9b0126245e72fd919b48684dc341cd2244bf486a064250d39a353ec1)
(br 77
(k 7 10 0x2630113f3da4485a1242e62216fd10b0991cac4266a88888cc44461ac139880a23310953150a4d4e70991a7c226912167e0e6912228544888a14445494aa4a91212224694250a49d230191af44d498c466622486a16574a3c3622c18983abf501075284957e94d274fd80cc4808892345ea54e70991b1c44512445820679284ad341fcdb2580c264703)
(k 8 13 0x2b42c66a9508d5692b3113540e228918e81a1ac11124a91aa482c471aab1cc90a89c495aaa6292a7c3389f3da4f019a9350b7ced5131b14fd958446aaa4a541b55b2516b9ac06072324625480af50d429353f4e622438b044d6021fe4b2381880af50d0bd27f0d42846c0436c367281cd44fc4fcf6bd8893f28ea998222e7f3986c2c2267219285a261a273174a8458e6895ebf626415014340e31b378fd0868f1fa733693f2172b1fa9dc5cf69511a848a1255fa8092529c9512b4d3261a26a7306d33c0ce29f0e236838c064642c4960a7144af64e91))))
(br 130
(k 8 14 0x2153e80c8c40e7e51d67251525e96648d3efd0a3accce51e022344490246b153ec10869ed2a24685202998d88910da3932b30714c859af51e6d92899a54892568ba7e919b44f8738bacdfa13ab304291b3d494db1724b0324a46c3582911016289d3149544880c44a30914aa03272921fa895e92b45918c560abc8c98a254234e664b162213e891224f88564a844fb1450885155919cd3e22ca148a55fa2844eb04254f651d66608bd17a854da7c16727147034e83dac52a2cc40d1e895ea464b0917a8d88da22bd4789f42d462f5117e812799a066724e4adfa734fa3582b911e4d426d0b6349e3623271314a17e89284cb169b331420a9389d58a17a50a464a2771180c8cf62a449e8e9124e51d361c4939370147c6c4da9f110c92a4e24952229291292c950bf566cd)
(br 100
(k 7 11 0x44c4d2257c4457b14304bd22295488bd3155f0d1428ca1a5e90d06726a8b9cd66850854d512bd898850a0a8b2b4d6467384851a24515019189ac9d12bd07144d12c557bf4435238d842a82b321b0b0389712c33589a2d5a5088580c8dfa5148508f569220ad9ac4d0a08fa2c64a7cd45742d2ab318e5497a5143acc61a1227108b89ab66a23651d5399a467327e86a6b132473b4a9ee22cd)
(k 8 13 0xb9166113489ee22494aa87f92c4cb9569830d24e898899ed2a0f6954d95e5cbf459a02314b30da49c8f578a95c88f66c064a0854ad045491a2836339cd480889a4a8a505494a86d2ce4b2721e4892780abc92a5a4964e22491a2ae4a0925525195052224b3f2474180b35fa0f7272cc8793ea39225189156c2493a2619a752b4914981ec6748c9c5454792c24568aacfd5b48c4c38b366a31494ae4a2aa2a0c9646fd858c527c92c2c5352a6284fce31348832c949fc4d3643d0157838a448ca4b0f12a92c059a7b0571361cce27b42d222455e31451e1725848ad1032a50b92a3c534ae85a15728910a1622b9cd222b495494c5848489367b0cf0b24b0f10b0166ace22bd))))
(br 137
(br 124
(br 102
(k 8 13 0x22d3a4891a22eaa6508b46932c512aaa8919a89962ab418b35a0853c34c55b89a98aa75688fcd4ad0a0cd52b3112b0d282c54cc6c244ca234479d6024c44c8993acd55a23d31057e1253b266335282468a964cf44ca025691729d930d4a9412644ca2e8d26226e8da2c045383f94445a35331d07f22d32ad62c4445d22028cc53238923351235556888c34afa46a72462a2a49e48d9ac2488923171495990f98d049aa1208d339849a93137a4683554a845aa4504ea9507f2891d4c4f23fd3943c28a0c75a0a658afd06124488c7e7a0c341aa84dd5f38b249a992126649c49a986ab09122234aabf4c34128a64c5e62262b723eaaa6335568950b72ca34af9179892747cf6020d224f013c93d21f35554c295264a9abeb5a9e324b78ba461ad5)
(br 106
(k 8 13 0x7120d8a8d1065053587a24a0aaa3f5358799295088b1676556622ab119aab426a9d0b28d8089d26a8d38845cc637a0c389118b88384a358a485315044c51a314fda090b3f6aa751351bcc28326b0f18a93846a64a2d066b014a8991645055d28b174693a1d5fb2312b4e8fd3a9bcc950abc4692a254a11426f13aa715e4a867638da999c8992845058a50a744694e4cb06562744a91a255313153aa704f46a1a4c50d36a66029b22ea290945e6207ea3cb7a5c5e7a46cfd426aa2f64a136469faa72630913685c947e8652361a2dc7356886cd50b6389b42cfd4ad2c4ca822dc8692afd8b89b2dd0b92ce445e7a9a8bd2b64b03179311428d2f4508a12553a524aad3d5b350950953ace5425557a49cb742d5b2506550832d05174abf42dcfd13b39a4f491175f5388b5564a4c42de734b8bc370291)
(br 98
(k 8 12 0x4751b1464e91d54c449ba7a29e6204ca0d8e95cc682fd040a74955389d2344ed2356c94193450954195b3150646fd09d6489d2248d56c46127313214e9d5b8c1266361394cc34bd2342a5331d0815ba76225ac3c8ff231324c4f2a72470905ba0e4648d374adff417e8fd28218e7550ce4a094260cac9189d888671e49d609431d92a6c11aa0a2ea39c88ea8e4a23c8ea24bd2549d2124062e8d888388a0aa4a28308b98a225088fa09d44e54647a8284b25fa23a84a3582af)
(br 126
(k 8 15 0x24448aaac132c344249b3390d26cff45cea29c53d54a92bea28ffaaa2d22a12224d5824952709ab26be7309959839add174b4891d2972313991c7cb33890d123310a3264a2424e228d066485050939adca348cd4a08a3051458b339add2325448928ca512349b11644b24458a72630922e6a92a44518538b89124e4a7550a74328b1504aa830acc8fa08e29192af452e6aaa85553145d751705beab231175f9ac24aaa472539846c241cd162cc194734586559d2d2784cd49c88b0e2b328445098a644559996964e53f28eab2548ab45490f5ad172aa50d0441a1e1c5112c55b0939871282a94d88ba827513284c3d5e14b84a4a7924aa11350c251c8e4a84d545991e2926f508bd0dea9aad052295)
(k 8 12 0x4d6722973588adc4451216e9ca4e9132a64328a74266ac10a16080e688a2cca50a456f2509a936998d885a4499147559288bda48d11b01554c988a54574a7468a75b94f0b7539cc40c8f2cd32a7a466a52d3912a46e6a9c89593a443f9174251a213355b9ce1a2dc284b3af845194fe0a2aaa2c819239c8399143999696b35ba164c5111b4b393a464aad04da9e22446025685bce4ad11d24ec9a285529eab11868479d4ad0b73c90b2dd11aa88f08a36adc95a0a464abd)))))
(br 106
(br 96
(k 6 10 0x5093246abc7e91746ae45c9254042de524266b0d36c0c8ea222128921f0107f48891325130d12226c3fa461aa19a8a1436162344350946abc85a6a91889236229b62818a99a59429b2128b9cdfac7)
(br 68
(k 7 11 0x16f3122e6397b231034d55b1121a8194107f9fc442de7e47e47015e91b63a6c8590b2167ea3c51a562e446060ea47d5b1111e47523aac057a2173110b4594e22e631186ae4a08c740e3a14247cd4712de2e42d1731d0321648e3ebd849352544c66ac705b9863e49428a2c61aaaf62225445e3e4ceaabd7e84e592b70b764c5cb09179cc2c2670b4594f110a1192b73f4a9ab2496970b4590b63cc61a91)
(br 54
(k 7 10 0x315174d52511d45d7262bf49a88f8ec042e60258819e16b148c3408b90a56aa9288bce5fa14ebd31c7ea6a8b08bce5fa9ac7e020e6a0c244588d3f6130162c8c42d354a8569932d8b8abd749ab358e809352832310b4a92362b1dfa49c9b2dc8d16ec926a16e8b326bf1d136668cd458cd31c6694730a2e660b93a95a48d2e4b0b16e2dc58922c996c5e1b31)
(k 8 12 0x202b74d4fd48492824543019a88d26c469cd8a06598a64137015566aa1315fac70b9888a722e023f49ac063e2148d26d8abd02355e66c0466ab425a28cc55a50a44284c518a8d57c842b4a148850abc50b3425b0b569429198c351611a7e98b2320288a6c4465a56a1a4248b143177ea4480828683237e8a14c62e21664c444d90b3186b352a1fc8888b80b34848ad2561a808952b47188a445692225484a3491808fd11653c06aa444579364e4d30162c8d7a7b))))
(br 136
(br 89
(k 7 10 0x2b406742a658a10a615ea6c4a885255fa19c25b354cadd5a0952e91d38a2c494f615b255b9857a9101d66aad2f44893542b24c2194c5059428ca1958a692028698a569d4808929963abd0ea4295a4ab2516cd)
(k 8 13 0x2a4ad1924095263b348ea4a50417256d751653c7525aaaf426c8d5eb14195524a8912555a0c954cc59a484812548b992a9628910a7264afa2d92cd0b612a2b4c545d2e162b4c52ae9564cc61a404a91fc57cc986b343890d21495554b29120292892a46aa2bc9b62c8d7a7b026aff98c0cc78e89ab1c952a5fa0b74ec744e9614955d56c2c4c94e8d15a4ab244e89564cfe1a4041ecb72154f1d085a2d6e22d1eb911e3da44a28af2466a929394d51d4963e4945c92254d4126b1d39a2c2163aa7aad6c2a6913d92516e8b29e3a1227b14e3f4b745c763f235e91740cc70ad1ecde849cc9f91d8198e9b17a2fa8b64abd8a891256384495b357e86396e92a749289163ab61a474204ce39b1d8ac1))
(br 126
(k 8 12 0x2828f314809015c90d0a0d866a8f48cfc488b19ca0262c8c668851c4951168f16e7348acc5e82160222c7b50b367e60880942cd2656624421abd48a24215222148f66accc18b844d05092031f12215a8b2459ab30c7aa9522bc91057428f6cd9aa8457b1646c908b0ad48a6566234cd2e55215ea106759ab4339662aa913da54b95892326ccd2b426b23928aacfd1e869090f661071668c28b59a457a434c51522f61a910851ed42cd64c2c648629432b8e863d542a656c5a09410eaa19a8c504ad05421534162cac122a5ab74150cd4649629e88d2c4c95094162c5e4629c99132588b142d043168252d5d9aaa44d5630d2164689a9b56215a62d763a03ad2d57428ce6d14b575574ca2682c7988284c58ea6231682234ad9ab1d82ff)
(k 7 11 0x19a2cc59ac55a2ccad5ec94166919a859adcc564891af498c6c8eb05ff010b74b5253262e122ad2dd5d26411a96cd5231785852d16254ad58c94ff051a561662a36c9988ad3149924a334649cd6f1719a2656e29eaf85697ab7a5a445bb364b0b5989918a56c94428858e8aaa766a62bfc93a161ce6a56b25830d)))))
(br 128
(br 145
(br 106
(br 102
(k 7 10 0x16f312844c53b5b964509272ca7c7eb1c49e7a234d62448d8f88d24a912828522eaabd1424f98e26cfd49d2a24495234494e3555e9ec23e98abf4d4689123481ae5364764e17a6b08d9cc7d317e9b44893a5ac1ee4e98c5e7af9)
(k 8 13 0x46d452713a2257ab7262276ab3510a4e9412355156e6a0a23ca749592b14a0a2e18b419584acc5559abf4818bd40ed62f48dc0cfe0b2bd5b8a0af5fa1fc3589f2f4aac0e9a8d1034e97ab713e5e92afd8482c9fa40c671427338a7c9e9fa9516b9ebe4a0a2e0b333aaaf64e91034af54e508bd27c9a9a58a0da7ea7c4ebe44e9412235d7eb1e620819b5222650a9f26a2754e1433d4cb1c1129d10399a4a9137828a145ba3e8953af63a12afd2d227d03939b48198e9d08562af43598a7e895a6a36129b18a1fb314754227a4c6ba8d26245e4e9d7c91d4c436a44194758ea8420c6d8ea129d63893a7446cfd988aea9a7e94e126d4a87125445cd2316128d2aa7ea457aaf2062257a2134d27653a135f4692140caaa3ebd4d84687f1ac8f8d74d44af56e27b0323a9e8a7aaaf521939170892aa858eaf5fab9))
(br 102
(k 7 13 0x11a59aaabd3249286154eaa63a2e49d670511f5e89b49d660e2910caa920a8d24e954c44d92ab31f2c53dc4423295648c57cab442a3eaa885255661d45097a8564bf49d9fe47cc5408c981832c1525555521651f0c93dd557a4e42748d9cc144eb15f224c22285315050715ec94e693a748296392a447c9255ea6d66b7)
(k 8 15 0x3fc27cc77fa15350b77cc945c8b77f91193a122bcff0915344ceaaa69a5fe84ade6a1fe851662dc99a8285aac6c15e8b29cca2e4146aa9b42c463a28cb94245ba364dd67554d61367b28cb78f9671d92af4274952f5462748d4c9824444296e4e982a72644ca2eaf0b34c8bd44666166bd2742ce373d8ba464e2f48d8bd5b9828d11a4d6661428d14d469362e911558d88d609a5fe1224dadcb38bd216a293c6c27f515ec963a46ca32dcc15cc1426227e3b1b046cd5828d9a5fe2228511a1f31b8ea64829f22649d23463a163ac11f2598812157ab74d84692a2349d7c88d2557aa33055ec514145ca0c2422c32a9eaa62c757a142652565e9379aa14a88a1a0b142257a62abd92fd)))
(br 129
(k 7 11 0xcd11b6692511f5b9252e51e8908eadd2266acd7b1715a10a59c757a23abd4d97224b5f2be8b24f1766c446486f47a2e08ba3cfe2aabd5ba445ba229b2225bae51222e912e509112429721335f4d89b2dd231d60b5449436d05aa24ab723a30436a3cb792b1450532d54d82b63b1b0ea4a93762c4449e228bb559af9)
(br 141
(br 124
(k 7 12 0xe71d0e6c504cd2d1a5b952475fe12b0d0b35686d5ec945ba2e379330520a92a1a434f2d593a444a893a748d82893a8d7a22e8d22f276a892a2e8322ea362abc8e89d3540da4ec951daf9fec5418ff4995f59a6c5496e11ea92dcc516e2dcc5a9d3d160b74893a46a0c5ba4c4698a29e8b5bd4d4e2349ca62b716e930a2a0a5993ace2ecd)
(k 8 13 0xbd16ed52569b08d6282358b1d5e88d6aabc53ea611f05958af1ce2ecd20a4cd9a28c5499b3362bfc2748d8285ec445491b0521a8bb557210a92af4c94145b9fa3f5722f45bc34e61330d4db563a2ab1d09b4a91a54c15fe3f45ec448b972d522e51d5345d730520a2aa735e839af5aa2e4af8bc742a48326645a2e7382bfeb689088a2ecd648b7116868c526d8f5f15363bf43f61b1145daa315ff3108d11ab96a8d508d6aae40e642ccdaa9b0486668d8298aff4f8af15e24c88a15371d18aff63b04428b7399695048bc44274858bc164e11da3c1536117110b745c14192fd20ab7398c910b0593c5d9ab3))
(k 5 10 0x49d1e7e85050b1d49d6e495f216e4cc9e0a9126c7e96e3f592192fd4963a7c845ade0acd))))
(br 134
(br 129
(k 8 16 0x913348f2b4334b9858913360ab71620df0b1354d8a8d3e166724a41972b748b54494a7c6cb78584d4c5a5addff3116e14d5b992916a8b74940c941a2e9e9292593b545ba6cb985892a3cb71465b9276aa44b9828d51ab2516ea749c539324951e5ba6c8ca169894eb98884c88d1a4915684ca0c474e6a75bd344de164cca78e91d98c45fe8920a4952726c125afc7516cd88925444928ad4cc9c0f325255329b08b88a4acd85acc5b9424944c94e92c9e2226525859192344c94e9296e46c9e0a494b713292c9daa47462c2c9286f27e765b89918b2529e3b050489b64a1b49aa663ad54d8112b78ea76d58482dc5bca612d55c82666e2aa9aa324d99c39add4e9d0de4266e5c82ac654ead15a13284cdca74f819d02a78eb15fec1)
(br 133
(br 146
(k 7 13 0x30451cec609662ce7254d3c4452a355121629527e6208f4a86d56a0ca4ac6afa8df220c8127d820da3a8ba8f0f64796e4f0ad309fc2b4bd20a85222acac6e66759c9c4468e9c9313046a97a4f2a429c463a554315831d4ac4c9829f0f63388f2dc5b99e9eb393a6c24d1e3d8a15187b24c3e656a34887cb14c11314ab5506af1aa25458ab420c94a44dad598982b90951b5aa26c445315bd3d66cd)
(br 139
(k 6 12 0x26ce415305a68ad416726aa0c2cdfa4d49a6a88d9469d2b48513b05418532cc7ea0c449f2a34ac9c7c8838d9fa4c4f96a862a0d82af0f67ea36cd16e237312ddaa2f505122d544982b9)
(k 8 15 0x1aa889fecd1fa519316aabc334b98d96e3551b1225cce48db342e56e8905bc6d9af94184c672af2e5461531123625622cd59d3c6292a315064749520d3614675354955789520d9a1226694626d67370d52b5224d8f966a0c4d95e3551146d9a95a7a645552a55512314568852a58a831fa88a566260885234a91aa4696e54a0c7ea224452a6a87b16e89a689f6087b0ea8f222672dd67271fa9b9064452a2b4aaa24aaa569a4dc8560bfd223f41527b4ac44d530493860bfe6e4192b19d1b4aa642f495888ff7e84f90533906c5609853623ca3030b15067b13a3258a4a88f1edab311aa62b055e1ecfd4442363da559220c8d9923da55ab3107b889fa8d96eb366858bf51b0fd94a9ab71163796ed520a8883796e91445aa893057333)))
(br 141
(br 124
(k 7 14 0x45d1a834945b91b3911746856a0ca74956e732a458c829aa4ad4d4e4ec59d7e4a1460de7324ec61824ca74ad59c94829aaa720a8315251883be90288992958bc9c4a93b0e75f53831d273b0d5419675f92a6c266a624c6aa0ca30d541d7e4a3545192725081444c962a0c408fd49a22958babc6296e0c52dea6834c83f5236313220d222549962d4d4e122a712759a562ecd)
(k 8 12 0x8324a45d2b270c58ea6c4958aaf1922bcb988846aa6af11ab9828916a8b720b511aa3559224ed5416a291484459322154f118ea24538c56495319a578d55c9373309b4ee661927953ea6a7888d515e66b262f3113549cad649271064f883494a78ea6c8b846a0d8aaf2e60a14f2708d26a4a23506af09c9b4858e8216671d4fa6c4291a49c9b2353eb96ab04414bd2546497a8292b5327c3fac62e22cafa9eb72a45e9064ca4b278e84cc153614f45c450514298c5d9ab3))
(k 5 9 0x2dc3f5f22dc5496f258e84cbe44796e4a90592c5e4e911f29b16e7e8b74164acd))))
(br 140
(br 130
(br 96
(k 6 9 0x8192b40e122c481bfc92907092071d4d8599cc22f2559c9c494de49c40c754f0348a74578af142918b82056e712861208a909030313e40c5d728d1021d48d12b40d3657a063a23612c5)
(k 8 13 0x10949d6f0326c7e838c0d6ecd122579fe15283152716689b2bccd859ec54e4e3f48d2f572505fe17ab916e92c7492c261623c4e972a317a4d972b708d236478c5519a5fe2dd36275234d81a2417b552859a42491314a1045af63a23eb1324a184845d4c8d669c5fa18a50c2484a6c49d7a50a443895548b356e2a422e8a8eaf45eaa248942889273fe368509d3f61245d097f89527522a31032f63a2f5362f5221528d2f572b744845d232716e29dfa2f64b1d0c55ba3629ca2923177ebfc2f64a314bd14248a55fb091174955548925555526288550b34f72304adfb174889ca44fd0348e2bd48c963a0a12456f250389cc9191bf612192549114e87ea231708a34a2325489c41c45d7ea859ab3))
(k 8 15 0x6697b0b17a66c0c245622159240d8ac10b9588ad10344a3cc512223d36b35ec945c9fe21614e92c7606890ae90ab915e8b136a707521537258ec8c26e3ab35e9330a78ec8c8ec0c48d7aaf206ff6282b4b25ed15253142bcc72f6a685898a54c5919ec324bd42842e9f354955a2758a14f45b252ab366c440c993a4464b362e49c9584498a4acae82ff8d81c5620f6b14a98a22c9514e256828d0c58494e29d8e459531d12a2b4712a4953dac6562824aa34a0a8ab18bbfc15acd3a88b87359c245498e8bbfc50b350a3fcaf62b248ea824fd2b53a4a2e47115b4514f55494d64cca725466ac24887b5891726c8babe23458f892c750912acd5991162af646fd))
(k 8 13 0x20b03103929fa8888e87956c949bbf5f22549d2767152498a82f940c319fb2b6ac8c2dcc13f5119985ebf51111d4092af9538297317cbf612282c142410b519198247662fd444262fd9193d4d606f934bfc2f511060cadff0513b3fcfd41966f98d8f91f24151d60bfe0623a84a22d522211af9609aa530609531d8285e9f2fd1f2c1356123e6227b12b213032cce6b791a6c88a0a7c91d272f90a650909469094ab542128d7cb04829f22128d6aa22324837e883929ec3e64a41492c244abf6ba3f5119ca8e46af0b3888b72ce0a2dc47622254997e8469cd6f23263031324d5314454e23c99a0c6df2cd))))))
(br 133
(br 106
(br 125
(k 8 12 0x4c4fab1122ad13212264c35424450d56b34838c6b90cd56856af622192a17e848cb424466b25421225bc51669ed5b3186c4c5890a2c5fa668b12b61209184ab44b91125d5ab95e83297ca12b46093f27ead284c148c4c262c950898c4c9556b34608ea0fe5f2852222c4baf55ab986a4c45dfa0ca3dcc4c18693130498964ad8481ed2a9706f92902315255e87e90d3f48e525395c58a7b4ac9c27ebd889fa1ec6392b3110263b061b1348860c1460bf445c344b60a8b84ba461a810912f849a452ebd5ca8c519312e41ee62b17e8c12729392eb182892a44126915cbf42e49aa572548c244fd23115e87b2233126285094cc4991d5faa163850cc42f46393d2431850b1e6266c944b6621826f4c5469526222cbd10a51cacea204519bc9348ae4508ac88b31e8f313a84c97a4c6bf3f48c4e1a9b)
(br 134
(br 77
(k 8 14 0x509031d1022e52a8318e819d44b8811ec9327a4e24cb76698e2dc415022dcdac181a4418291334579466690560ae50210793a44af09129ae460a8ccd4a841946182a395a046098c5886d305724ad4666a542451d60c0e4a6f146306063066618ea12c4bd3044b98303928f92f46394b31b062630430606b141883cac63182a3083c9e0ab14a9f481935172812ab112b289a3a4e483c76235f15f5c942ff3185899ccd40cde4749ca34752662c4cd41a2611a378cd3accd737126241a2625d72692ce4491d9fc0d6e8b083a04ea0f713488aecb4279174b40c1d52b2758893a047fb1c4586f3fcc667508950c19fa049b98c3db1c378811312593137a56561bcff31c9c82a150351a642273f5e8a344d160f99399b2518313126b9959371464457a81c94b90b798983138e9310c711222b130506b5)
(br 81
(k 8 13 0x498df3124e55672f93044869a24eb57c840cdd8209945a0cafc4c215173711a64a56620b590d34f91277c8959888e98d83373ebfc20cc24088b0c28d2849914219532c906498d13969ee6244c409432545c12aa1206572725a9ca262d47fd766e617c840a0c31d1a40932c960abc2f64e24c973066e1848540c3d932c529a4767e7caf44c672215038e9fec72068b2f84fd8a6f26460a0481a2d0612b3dc9c3a8de3db152a0f72d55460a66928811dd328bc9c4de62555f261216269112a429122f448a152e2668b96a4ac9137a0582b9)
(k 8 16 0x4fcb72765bae4cd0ada6bfc4c5622c4569422c56b31142f93f8831ed2b132c96088989741ad44bab42d4ada692a609f5fe10740c64b04fa41ccab111346d03475161718998503226c79987749c7c9831392a8449496a64ee0ef7124a7f5e9134594d81ab52212520ea220e2298ad422c95889f22e23f9dc9295d89a2c3fa5662ad1432264a9ee7e0bf711fc9598a859a2d4988b52660e652b4a488b2d4999885e96248ccc992d60e122989848b11d83a627cad4b21228b56dc4334c79894f11f137c84c95b5d839fc23a815a831a0c63a444a55f4ee66a7b24fac124e0d23ed3df22567d608991834b0759c95b37988f966a555e0fe42a548b06145a2442891938474ad45d2e4a214815ac1c5a8b516a814185ec9522252770c2bd56a5c4ad6a256af4ab057293)))
(br 131
(k 7 13 0x8b56af4fd142568509d4ad92be45e893c95f2911f22563eb1c888fabd13a5e8909832b20c95a44faf9928bd1f28324e5564a2475d98cad2a2aa8b2a6bd13196aaa92be55aaf20a908913f5114957ab912398a528288ea2c8e972127274ac164223a7ed242e63b2124b115e84299b054458e09e66a644ac8398ad44c6468992e1272b93c95f29b)
(k 8 13 0x2e4aaa6266ab4aaa566493156a543055e66b1c4886148d5abd116214959598e12b91a7e915ea6c3043dc852a8b8893058e5e892a54bd9384aa0cc924448af50aa30f66080fa7baa97262c8d16091448576628d5698aa363828d8a28c8eaba8b2d6ab3f0af2d6aa62a4b235ec445c4ea4c5328b81d662990a14ca6c609314ca2ea36384d94624516b9222c55ebf42128f5796a2bc992d66232491508cd1173b2655a2742d4a19d9222845aabcea4c9f448af4a587750aaaad928914ac3f5422d450d7662133396287d16e9d2f64a0673e88b46a84b52f6aa4f16acd4d9375544c6ba9ba651717aaac945694950856d74fd988bd62a4b270aeabd8a245fa5e8b5262c5494ae98a5a97b553e98546f9))))
(br 94
(br 89
(br 137
(k 8 14 0x9aab4465299592956c941a4479f494ab44793a9192be44e919344c92b49b1a2cd18a22e32919a862a4462b242447d2b9092aa7d32ab65a1f291057b0a52ad9289fd54afaab3702b9f63222d8b538ec446295a688c918b1126c64862a64ae3156e91478d1474689d42dc9e914ebf48888926c2549b889ec4455e3ea3c309363ea8c458fa68adcea4443f96e889f55a2732119a3ec45921dc7da3ca32721fa92a234b3c94b64a5a4448b1f4b8986aa7b07d2e8993447d5c4be34a5aaaadd230d)
(br 102
(k 6 9 0x41c5b82fadd22274e211b3da54a79254e9c62319095214b0a060e12a917e848c956e4dd2514349c339934f3da56230d0853f4494f62bc6c2064a86add3616e4350b274f8499274fa153ad1)
(k 8 15 0xc5222ad14b51df288c9425dfa49622fb2723885acd6231928e6483cab49bb2622408494f64f25d221463daaa91146c9222ad30c342bc917e868c446295e4889168bf4a09a3058383455e19c8f4a522fd7d84ea36a2d1c7b2dc7ca227527c4455aaf22216e9d23eee91929472227b0fab70f6338d1af8a4a3c7b28e8e5b9d4288675aa7c319463d9115688126592af111338951f749494f62c3255b82fadca4a4a7bbb9554149594a461b2715e4dd8a123494464a2dc2a68b9c8e3072529bc944789b92aa653c42a6caf9bc463229f390b4ce69f1b16b071620ca8b88cdc4885196f4f4de720fb4f4de225f14b4a417e974915a44d452226d620afa2cdd4b88c961b1d1357e8a4bf5f64d4b78c90f4ac2748f48848a3e4e23d37471222c42596e914789b2dc479f49540c642153a26e1e2153e274368d28f48b464b09)))
(br 81
(br 131
(k 8 10 0x8f31c56c451d0fd24a48511629d6264450d28288b1488c963a9b1fa82a4a5c61a0bec529214e1b258e91915388b14d10aabe65615d8f2589a44b18f63188b4cd2534441511a2984344c6a9c9eee18c56a2ca2a4a82a1a61a3abc4b5fa10288d161a0e2918287d0fb1d11624c9f2dcfb05a090d4445261a82c9c4087531882cad261f5274fd15f62142449f93c15a20ae4f905a3a228f2564fbec8894994c364ab9)
(br 124
(k 6 8 0x82c9d09213250344b29116e9b938c5254b57fc34569a25058a1a3375561a22291a6c8691e639f4aaab4a2a8218f45aaa464b13)
(k 8 15 0xc7063d34bf0d07dd361b2712b204a48814452b3f86892c363a9b232244811559c97d2586abc1f632688d13ec889f61b130d14965263c241232584892ae43ea2226c26c8562a743eb1e4a445255cc7426e4a2e50b093fe3210ab9102255256385c97d0b0949df649468955204f61f4c58ea4b111f69287b629a249572fd89c8c2b456894cad23258485f24a88a6c40c2426b4384bfe322b52513f489533ec4448bf6260b54ad342dd11899f42dc7f96f4d90a2222692c75029b1118e8fd4e5118983166e2f92b390c59b92b1109b8ec96d22548f4742666e4abfe9a9186810a7d9cc142163a2169e206124dc9488a3a12351555fa92c4c21672a6a225b8950c2859990520a858b89b5a64b0d0934895a2227d4fbed7297)))
(br 73
(br 131
(k 8 12 0x11d2b42de562d53e11e3ec962626488a1ab516288c963a9b0fb1a3371a2408fe4ce8a5f8689d4364a1f4ad434958ad14e1b258e87d5543ec96269124a829255c4958690d54e4e1a292bf62618e47925389d4a9871928fb4949986a444355388ab68a1164456b19127a4aba88c950d8eabc4f95aa2a3a9292512938a4efb345fa444fb2543f92d3e8f3250c2111a594e4a7d9a2751f6688f251632858687d1228509142953939c60ab9)
(br 134
(k 8 12 0x913344459a9515a9c8cd245fa584245f65ad56231324a1f7494964e475362b4345fa5697d2557d345c9fa568b917d6e16a9b0ad42ae43a95aaf10a5696e2163291a685696e9110ab9b8a24589221f465244c91225ca147b88945334912e5fa223132bc44d0a92a441850ab9569130649f622cd2265a64a91085358fab95ba5c308309543d91f45579131623253988a5427cc988d14fa45cd10b7a2a0a5f0b7a2aab1315589c9522226b72659af9)
(k 8 12 0x414848957f8ff66972fd172246cd4f9233e5232515a0b996ab4d111d5cd5622344aaae5fa15b251a2aaa4b1124a245a218e5cc96aafd91868bf43e95a1f55548c95f31304795b099291334425e5ab92123d8ad2e52e91c96222444babccd15a2b50a3c91124ea2c8ce2b97ebec57a3616a389a29b0e2cd24a899f41ae4a0d6970bf2382ae56e535255691d12a38b3447c4c4583ec750a54d5e1d447c74af5aa246695e7fa2607d8ea1572971433ed9a1f52589889d547d2d5258ec8e2319)))
(br 77
(br 91
(k 7 12 0x5cc34669731912e7cc944264a11db4c942997c3aae61a495112e45c8b988cfe3212586b343a9161d4a6b983ccc8390951435ae64a494b98cc8c2127ca464a11236b34ff24b0924a17e231d8c8b923a93a9b2586c0c24519a29728686195871155314c2911d51713)
(k 8 14 0x671027b3e43d8ce40884bed8f23081848631ec18e8e4fc2503a687d95c173212c4c7470b92990f1d4c6814b825c4df28f1237c9238c87b3e61b1b20689823b1923b0d9fccc479f3130b911f5511f1d86a33032b8669d425d0a5324a8c84aa161a670ea3ed1356d1940d12495f28f318a92145c49586a333321b0321af948d3e19ad125466a3b1913e6392931e6631e472512a92925256670d0ea514b0aab0d9fc4cf71124a4950d3466a4a50d88868c35fe1721d47b86c4486bfe663fd2512a28f095164a5cbee460ea530629d6227fa3c3e511869ee26fd2663f6263351d0ea8e98d13408254c72d0b94fd143343361a7b28a63a3896dc52717217371b3d153f3325a5564a5763b138882068b2b125bb925669258eb1c92a4e668494e24cabe8a21572314b9223258e98c5263a12562c758e5ca7e4707))
(k 7 12 0x57e474511983a4a7e90213e6388a46b921a8390d2e5fa18d2332622cd1fa5364a51c3466a64bf45ca4b1112257972ada18ad2be470907b889fa3f4aa90286c4522434fd648195528f4355b13109334b953c8ebfe3216eb909b9f489a6bfe1b03)))))
(br 100
(br 102
(k 7 10 0x15a5b9fe262ad2de1a03dcc6270d0ad6384a9ee1b113f5f68b16e50888a54f9569f613ab72b63211250a6412a7b889f24dc3d865a1c4c9598ab44c89941832a2e26b786a4c18ead888c77e9113f5f63f50512a98bee0e4451b12a49b1e321d41f5225092a7b11645d22b70933288344c4b91345c44ea1d422ceb114aab61ab3)
(k 8 14 0x59c4d0711d2be0e424af8cc148e93541493abdf60a92ccea16645d162e9123a3e68a7d0fa1f4eb5589845d464587b1d463a644c9174798e7d59c4c4e463967451673557bed5afd088c74af3fd46445091114795aaf598549f3111f222e9154bf496a720ad1f4ea4ca3e222643e87548a3dfab3898af11e4895eb383824e9151a75f6c516660825cf93053a9313156a2c22caa5bace8a1ecb3166c14a83aab4b71821f29d25516a37f851994ff14645c4c458265172f88b89adcc1499054d44f8df2726260c0d469d0994fc0be89ce62e44d333141d4645d112645bc9c1edfa8894526a1ee97714cc4d66c5049e227b30566276c122c9cc5c4e64efb51a552241cc104ba0e994993931d073e5469d041cc2c71f28b51898a2d261947b0651ee8a991069b87b899d566ad0459227b5987711248acc508c28b51b155f0d))
(br 91
(br 134
(br 92
(k 6 10 0x8b23a27d624a59a22d5b25056a2cd14990611668ca42fc5e320b1459a34daaa1492946549a24fc9b3691219a9b22c49947253460e752426886b4b87d1466f0de8b3460e1bd8305)
(br 102
(k 7 12 0x34499132265a2932221f4d148acc2865340d36245314991d2aa4d8b4a44ada7ca450cb4d3d22245a30559c9444481344ea265220da32a2d5a12281116752653623a7c86594a4468911459d488cb494d5567130514b6222a4494d1348ba9115281102b594845ab4a907b25e22b5152d13a8b513654b444e6662ce4a68a460a18a813fc25c894087c914c568cb427e81a048b4890368c153283)
(br 77
(k 8 12 0xb3628b34150a991474e58a183112648d4150ad12724e52d9893318a991074fad64e28c4cacc3169a5356b038ed24415824148568882a2c40a64959227fa62d1628b13040ea978884452e752069998a2c8896260a7c1d4f9a6a4e53662d15aa0c5cc3cc46969c827e2258cec5562240d6275264244a64ac9160a07059383294275206b5088a633340cb33a8b3c0cb34cb1431522589428186d20583058ec948e8755983151b392231d458459d4c54ae5a11659a747cad6ab13)
(k 8 15 0xb159ab43aa721ec8b8e95a0f6ad59d2c444759f9f20ea56ca567550b5344a3296aaa2e263444a6627c9313e622554813469ab54184b9295553a42a26930be89a8c568f91f3115356a833ebfc4c9a2518a589993a748eb15661278b92953d0525a828ca56a6493c5cbe930ce3d916274a92fa8c2fa2e4169e2651793ace92065286968195a93266a58989e4a155505a7acc82a8c206652853a568535195518a7511da5c5c96a64a798b0559c9e4a55441552415a28d24a8b91653d195544cc9d66ad2228ea0a14b414ca348ce52e3ab34cb150645c813448b0f94762e94862a0c8b4cacc4e95a5184cab4c559cb4598a945d562691))))
(br 137
(k 7 11 0x94916f9132a29114e911466528eacc0f994c9454c74fa3e4d14dad4599a27c8889f28b0fa8b8ad29688cb51d4cace8a7fb149484db4422d3a68a52b38892913a4c98b457cb341f49d599a23148b0910f99ca3a7d59d145489320da245bfd3218a12cfab31669d2e62efd)
(k 8 12 0x3149a8997cb341f6526694d29acd5cc148493618a8324dfe5cbf493893c158a0da8db1449c858dbf5365c859c144c8814d967291054dae59b2518a3e451b443a93294acdfa49459b460a28ca9105a4893d264ab38e8c50949332559bf4494c54f92559c145aa4a27d8a49427e4ab531662f94d84e94648516549a3055c85a98af91f2828a968a4ab366c1c22d721727fa7c7fa2cb38e88b9a281d3425a8334bfc819a2346529b5a8d14750920668bfd8a0b93469a8d05ca6c8b819524a49493aa79d56627c5ca6da311668c515b59a069d16659e069b09111a9b478b328c95c9459a0692a6c92a453b091a21674da9ed18d8b3244714eb34424914f9a24588b10ad14d8a32064da9e8b2a53a22ca9136d166ae60b19)))
(br 88
(br 126
(k 8 12 0x8f31d0915ea7ae4434a948c4c50972869a2284b926a285f3250b992c34d14e88691789cd486a2e7cc955a18e7d2b4b91730d1fe5c8ff4fb450a274c744c4cbfc9493949e9a8ba1e41abc4ac95ca50583ae52a9318e6891124c3aa2e8f23a49b1e261f689a54ad15a4a87b89c3522b3262869a22852512b92aa424c6f92be4928fb1526f3fceb0d0c63ab453a0f629b4728eaa8fb554f71124c344c8989d5a21d49986bfc378299bcea31a0a9d2e52a9b)
(br 130
(k 7 13 0x26c953d8af7cc34194c705aa6c7d2464e8ec34425f69d4c87d2542753697212f912224e3a84acd1f2513a13a8ea6c4aabe322cc9312aaf01bcce244f68dc9d2a9b86b044a9f20ca9386824d3b250de16a9f245270d4d81f345434c69b0631ecfa3061a830950f67d869a248a4d5e12e4098c6f13a9311622d3a710d124526855c90d48c2d53e639252d61a932ce3b07)
(br 134
(k 8 14 0x1d44ecc695214ad5c83da4448ab62610a56ae42e68688bfe068b0ca7c848c948390648995326087d2e50a222227114951e429827d107304b2234838637ca3c3eb0506af5a8f93047c982ff03ea3df23ec998385a98d172332b60abc83ae52a22cf93044b9167c982ff10a3286592a449292e83ae55a9312625982889114a95a194428ca93a26ad1553da269548acc3188b18cb33a8631bc759292560893c9448a62fb1f63ee722a4971f691aac444688d46652515253ec7d31b043fc934ac88d1c9f1683dd1c60bfd1a20cca994a84acc51d1064ad3449c94aaa4a346264ac447c849d360e44e22474319d4a2a069f92a3c0ca3dc951b9892746d117c92b20c299069f4760e9909e3194d464fb95a3a474954fb056a9b)
(k 7 11 0x12659c650708b2cd3a4798e11e8b13a4a517296f947accc789881a2c9326a4a49984acc89be52222c5364241d2a935cc948c9a241c7c8ff44cf711047a7df624e2725081a26c141d271d3e88c86592899107254a9a29357826663070a98c9a311054c46331d13a3449f47903346221943ea3c9d7cc9536b5))))
(k 7 11 0xc54142449d939fefd04abf537253344a9a292a0a2624abf49284a8fb2598ad4246fd98b15362d4c51a2b366c1c22e929a29d255462556611ac52548da4a88ad42358241c68c95113056b274d825532688c15ad0c3056a93062cdd320fb115aa8dfe2d49b92a41a6456a4c5a8917e8b556acd9b0d))))))
(br 125
(br 106
(br 139
(k 8 13 0xc54349cbf462a1a8088948dfa22280ab4809faa13da448994d1234c622714f888a7c36c04c648d4f273137eae4404c95093556848a8444d4e48d4301222ad3d87ecac4c4fd89c04434fd50b24c6cd03dce61a247397e95a48c44501628a2a15397e9ec4145253b01918c9608569515058a80af41645b62a54813d8c50c12a98b0d0c54a8a6ac67ba4bf43153b014fc9d221825ec9cfd22286a0263105a689cd8d277ea7d72a3)
(br 145
(br 132
(k 8 13 0x22639ab4818914057a9b073638912b426e9b018189292740d8a5ca44ad09da091a29b0328c057aa30e65887356856a528299273215460e6668cd80992a7101324e6a319a5753539ab58e3149298a9109162ab47e8c5928a31467326e6b015e9ec3089b3f50a2b535544fd399352659a4acc924a254b920e71aaab427547018192513b2b2b44ec057a930fd808e24a881a4ea362818b2b5247e98b5da2a2c7e95d62a4ea30a362c0cfa22c2f5faa35c862a3462a54628c54057b490950c12560a71a18953058a2e4c120a957ecac80a4e5254562c0c5692a245011623898c80af440e02629453b353994511a7e885236bac12544287ecace71f0495835d95c1492972808b94968a1cc854aaf45e92519efe83c0d369f)
(k 7 12 0x15acd2aa66c0c51e8a1c49baa8912b456b162666af42549326e0640c4693693a7c222b0d153e51438a7e865564ebd5c8a117ab966c145e89a89f6393513258cad2b314d848af626264bd25463a859a20b4529a82a5449a564faf572fd0a35ea0613551af6262f503042a4f355ec4c4f84cbf49f63cc53640c92af5724c51326c6397a7b14d1c49d5ea4d9b01))
(br 79
(k 8 12 0xc928d1b0d1012a98a4348d1c5270510720ea114e41d2a91095a3b061a4e50120660d640e6c186d1e0a05b49a6a0ea42a85252568f0d2664d6771198a6c18293468930739887960d1d361cc1ce0e9308b142469cc9b1432786d1dfa47c41c2061ac14dcec8f90241d260c14dc368f278295340c11a73a9cc440ce224b034dcee22b91270853dccd3609b3dccc41cc14dd0ce607d5c895182b946892cd4e20e2b949537294152612e609313065673098a361a5c8b94960b2751888b1439cd45c8a639d0c4d4c592c0c928b91f4c653486c1c4a97343469431233540c48a7449d0392c14e2930b91f45593949435314051a25a1f64b1162a8c2dac62f53514783c366621b27a188906d92a22c12230781a6e7709)
(k 7 12 0x17284c14898536924ac9c64a4a3044d992b14ac2460c4ca6a0e608971fa3fc1d16b9948cd29a64c9e0b0d1132e61a1370d49426e0eb98493f41e0a19a4da273f1370788af40daad8197a4ac5ea07258284d64b3f173071555c8ad4064b0388825612669227f04f40d221ce5680a6c2bf3130456c1cfe23d3111ec10ea2e523074d96c2e49193d3453860a3626668c13349193b261b3b))))
(br 100
(k 8 13 0x424848931ed5f1107b247092268babe22c514e808989828d8983153ea315a5188d60c4c3054615460a352662abe2f0d2260a756b1c3daf49ac9c4a4e69a929599015e87b11a7363c244d49d5e98f1391862a7c62acc8697a4366a931266285e96693a2abc18d160bd91d153549c4e2efd0b33d8b14984ec6451c34a91195e9c42729d51b153e25423295609fa62a7c27463bf63262c8e1204891319315015e9ec3f4a99c57a9357c14889021fb358d87ea234526b1b599113f4405faaf21288a02ad1114aacd8e3f48f46c11aa17e98cb38b9454344351259bf42b480c6cb30a29c632bd7ec8c7ec1498899214ad40c952f64610a9aab43c90a434fe9559c4526cd)
(br 94
(br 139
(k 8 14 0x12538962fd24a80ab4389fa10d404932da7e361ccf6b324a868a0c6e02203237ea8c153258889298b115692508b153253d886a34a29452c33f9a98b19a38464f646cd6031114623c4453559c34f651526fd48c4c0a986c94498b30e64ba4c344e723a2bf65622691122a2aa2fd4455a4461e28c46a4c929fa63a1a8d9ee02af08f4888f808a2c8d5a1fa88a47454f854c94fd0fd2f8fd4ba7d4646488927a6c3448e2305226414e325119938ad4ae8a1c54d448854bbf526b9054a3e02244505fb2b222505fb0f0b3479417ec0526075a09a22cd22fd1521c56687c44a0a7a2373d888a992895167257ec04f6cd)
(br 136
(k 8 12 0x2a4cd08d38a444ed13a08b946c04579535cab4255132e5228090944d1aa310348844a36029b0a9ab68a2b48112d0c556d16a67389862ab6122cca998f01669ec89a4a5c903388b910d5c883cb6aa8d5689e99a952e61e1ed2580842a06b915e2a7454241c6a713399552c4a2d4d72ad2265048d5c8a9a147b66c064610ab31f44d5662049d9fa446895a1629b92c2415b5308d2c4be85918fd464ad28d2e26c4dc660eb912e2764623c4d9ed66cda3a4c17e0e4b85f25ca1a32575fa73919234d84d9532541492d2c4da56762c3330736293341cb34dc949e8a1a55a25c8a1a6e4a31c9d62cec5c84a9cc7eae5a21cd8a0e69b92c8e129f)
(k 8 11 0x1fab9404838b97ea44245fa405329b2024952220e914051aa30d1668c719b1b3f46689b63c943358e7124a28afd39acd22809ec346123f493c1d7241cfd17c40cb322537252327e82dc1d0ab910746907a99c5224ec434f72712791c6e029310d8391ba38739184947149c1c2ce4b470957e880a8d3b2348863b1451d1e9b063c94d191bf612054c9646a30a328a7191bf454a4e24ea33e8a91272738c1d729f)))
(k 6 10 0x3f44ab04499fa47ae45784dc8d727513643445d6684a54f64942764f0d2e5269112a21ac12d53623d72274950da1668f3e94323d3b250b31ece21f537110c78c9a24aa4a5c89d31cb991bf6129f))))
(br 89
(br 91
(br 102
(br 130
(k 7 12 0x1ec8b1a28c8d1a29254053a9b1258e9194344fa3b254dc0c27427d413ea44718c89124a1c6c29d6288ba4a918688b8090d11240886a24814d93ebd0f627c38a9a92a6ed240c94d8c5e8eb45258814364e912a5a32b20245d25504fa3e448a7da24650d15b8bc0454b46231b)
(k 8 12 0x3f5194953ed11134889f68c344351b4291b92c04899138c88b80a1217b014263a3f444d1f192270d2362168b018bb243995b405254e8489ccf645cd14585ec94d14d845c4ec8ce68b12780a3a24b1d406469b8182b4c23ea44194755487b08f3da3a75568655051d0ca43501289a53a8b1224d49d3150d344ea26a735051d5ea6e260752f61a7d1538ca1a8085ed7d5389a2c14139a4e8580c5c4293e54b4637110ad434d19a822e89988ad1f6ab130afaab1345a2f0d17ad13291322f2b26c9f08f8bab445a120a313406821e5418ba758af9))
(br 77
(k 8 15 0x45c4ca3a028ec961a9d1459187d2744050b0daf89d4348131823b5f89925919a34546c929a30d3a91346d234cb148d90191891c96120d180a1491236184d12468b418991924b232b7132270d2031b8eaf42bf13868af86594a45010c691c764a10944da286d148e92e4c8891c53a5052d011d5f1c62673a2a1a8d91523255e88998c1f495c24c69d0894eaf4458479031d21b013ca658af911b62a32869193890d4c891237194342f8e32b6889d40c51e570d07c9a291b5c6e4a24426636bd2760207192c6480d1492c3486a4b030bd8cc8ca4a4a1836b86a031b8e862a8e275297e92992cac8c92992c8e1305)
(br 132
(k 7 11 0x15a4ea2ce61014e95a738184895a7b07b5e98ac915a3258af989dac44d924e91328a9aa2644e1ac92262652992be55a13a86c5c4ea1a9962949247250c93487ca44f7135ed2c284e628a86c5d295689921b1762889d144d6270d24694c9492ab445d3a2d29d50532c57c8d12b4809a3351134062e850f94362680b1448c957a2f4d113ac507d276322f48f68bf42c47125922276c294c960b2b)
(br 72
(br 137
(k 7 11 0xa232a2c22e96f907b88832a2c1ce2e4cbe53afd24a0e67b8b832a2d321f49945c293172669694a37257cab48b917868afa2e5694ba98a59961a8b21a4cc6e22c50349cc1a4e68b02fab48f7ea1a7b8b8458733e839d151b309ee2228212c28a2c7ba5c95f2bd)
(k 8 13 0x506561925891e4ecae324ad1b808399924b1925896c315931b86c5c4650d21a4cc063711080a651b8688691726637255685150d95a37255ebe427cb112c7b1193457b4508cd864a808b0c951725a742c4f98b8b1b5926494d145c961f4f70d958a2a7b01162869f2a0a2e2327b929f486a029912648d3e24df2d18dc14525253989d23292d15164344fd4b4e85164699911a5a74e68b8185ec9454d7b01132466524044ec662efd08b2c64a0259f64b19949194068b050fa41a02285554164b0d958a4c1493a647c8e693c948b8b6a9317494e62e7172e7259388290b4924f25a7c3422ec52f4b24149942c06371d))
(k 7 12 0x1fb1711b7e98a5ec7454946274588869ecb1474eaad117a9b1456a3abd458316421ec3a90a9386d7c8ea524c97b538dc445e91d0b264af68a474bd13a0f74b86a524a54757e36ad9287b17a8b12e4e8144969d266974517a4cc6d8af9)))))
(br 100
(k 8 14 0x3e55e4652b26a93c6e3aad20e464f90911f69645c462624443519a29f28ea6aaf8daf48dc147c88f1ec8b8890120b198db3449d7a475fa11b4ca671d628bd414c58487eccd0966a7c5e9fa23646cf71d628fd17a1f5fb418983298e8b266931fa9922644d5a4148ea268b8c88126602bd0a945922c5579110a98cbf48d8638e719404f7331fa3f44ab1c31dfb0144cf68b668ad232bd12956b34126c78ca02fd1135ea6ec584c8c3f4cd8ca02414304ad8ca031d13e56b360646511122fd0997e90d3f527430c67e98a8f066d14857ea2e264344793550e1a3353ead03193e958690982b046299a4049115ead122850e22b48523e2680b35262023161b09202cd4fbf6563347ea4e66a4c66c063717)
(br 94
(br 139
(k 8 13 0x4047e95b1321a2bccd8091d2724353580c441fe1a47ab44e99afd89d2c5155e488474e2af1a280b351e0ff0d4048691f195689d24e47abc3451ecd7ecac92a4e3f6126680c59292d1f2708f12a737ec2443468a3dfacd95a7c4048ca4b45579018484fc6501668af21a80ab4a290d9392918b0d21b455799b2507347527488911127349d5e27c912559afd9591943486a33390919398a3161b2507322d2215aaf3348095a4a90a913f8ad1f439a4448895a9b34e208fa2a1a9162c442b49548857a651e07f28a452d86bf6267b0e6628738089f0953d9270d282829692c741414f649c064e414fd0917cc9440891928ad4949549c3424e4f01579053f47ec9427c957ec34254f612b417ec059b1b)
(br 145
(k 8 12 0x226fd2272541422d093462622cd18c8346bef992c449291d49ccd8389115e226c54899b5388a04688cd1a309928cd8c8569232523268a4b1189ca492925137018e85ac6501938809a29b66c6c15b11898af0fe9b83893c1c4651615f193d87f4dc450212780a3311232809a2fd11d3887148937074e8f9203270fd92a031d2323f602cd8da4c1a3058c834636918091923621537251329d8e8464d1405fa888309a2c526e4a738484dc1c1cd371124a8087368bf59a9f)
(k 8 11 0x26e1a8cc9507091669011649193880923274ca0f0515a49c48a6e4a464669228c866c64e27b23a9287b9388f0e27b9a8cd27e7d8cd2c25545a088ed76aa8c886ddc92be6969b88c4c0e2cd8c91d8084d923354748cb36261371d203271a2cd82848c4c68abccd111668c29b21a80a4b277cc6c24a5a9a31b8691b049b46374782826636918881cd8a4dc9426e4af98491b20e7e9538dc1421a68a6e37116689b18a8c8c51c4e6938734dc955340c398b54964e16b0d16b014dc6e3a9f)))
(k 8 11 0x1325524a38c153b2725625646fd10521b2710539b147ec5e562b4344a5c953a4abf49590539b16470921a629274740eb2795c344951b479f56a9b0d14249b8384abf62e8184064e1ed36b50b54d87362b4412b0d7e88f2758b178d826d6b0712afd18aad91b3449cfa4d93e1f4911832b46e2e27c89c5d2a12589c5c09b95d15a21f49126e4b23089c964644e2e957e91722e91c2426526091a58733dc962f1356848c86c5d2a7b1a286a469b21a8c919495371d09f929198b84a84e8ce42cac639edfb1991c260ab1))))
(br 129
(br 77
(br 127
(k 8 12 0x88c6427e2214d5bcac60a7df2c50989555e899af58b118984456ab705b91f3549e22bd8cc7428218b2146d356e13e8e8a6cada2b71624fa3ac18f891a3625e22bd0c1a182f4c777183679585a9a24b13e8e98eb657d5713a55463ae96a535a35b91ade330511d23a972c62211d5ac442765288a3a50e33311315a8b5418c5a49190c6895382f6aa691069caaa8d68d356e272aa9a495a728d18a1e56a9f20a4c9134acc71d20a5a882ce52ab160c348ea427c92347612474c1050a2c7d2d6aaf98989598c4a897409234d2124dc5ad553e1f448a6672213350fa4c96b4d9585cccd2b11331a9b4b8eb061ad5)
(br 91
(br 145
(k 8 11 0x11d0b94044e973198eaf4465318ea02cd232204d192a428d8bd0c65ec745363b014eb142370109d8ec957a4c4d14059a4945ec6c2f63a4752580a758af90cdaa9292e65624b09474b98f91b1a2910d18d955a2d6c6893a5eae4535a24fb3451657091255cc7633051258485c98a2f64b1d3e45e8e227c5ea44fa4951d5c98b09838cd4249e8cd476b6631d44e8b250845c758b3b09fa748d8485966a3e62d349d86f8e8b52c91d4263e12240c744291b0962af602d5)
(br 157
(k 8 12 0x113036b06ab251075363a24a84a44a107d94b06ab0d29a9296a55cb530626424afa2cb583844a0e4712e8f28683010d524b1d8691d898b6a7a9896792c760e22611344af64a98c7498c068223b2522c27e4a476026891d27e1ab523a84a4a68b14459821128b808c12d61a09d4596b1d10286c960ed50adc76264755b1164e96ad5928309ab2517789c752e18a1f4716aa1b1d0891c63a4f92948c960ebdaac44aa9219591d24b2b2ce8ed34b692223572485678eb061b05)
(k 8 15 0xaac9484a26aac34106899f4b586a022f54120e4f422ae61b4b31c748e9012024fc940fb250fb19a29728dc757a4959a183551730717a20ebdaac948ea3693c05aa234d52364b1011a49fa29458e9aa63628cd2ab2723617b25a5a671d12e345831386c448d8172d148a5c68a12c14763e19a4d613431413468a4cd25345735b0cda09831b8c8cd0d1aaa73274761b0518a236c58e86ac244f6aacd2531d8f86ad551d8988db144f86d13e7d31b549d13e48af45a98a4457b1d928c52748fa4ed546e02f9)))
(br 145
(k 8 12 0x23a46cc10996287d254c566c1d3ef92228d857e7a92a32aac760e47492be49298a6891b80a64849f228b1928a8dc95018ea8cde0c580c451b0c563973074faf428e1204e8e2812f64a62c74f905897a6f0fa8fa7e4a5c98b09838b916b55132a10b5938b553525668a114262a2c8f93d50a64214b2508e2b58e86b47cc523ebd84a7c5e91f2d492a859a244b505f5ea8ca120e51b163a23e62af44c91f3157aa3849be02d5)
(k 8 11 0x4ab044042d51f1d888aa871afc760ebd23a82848a6468a4a80a3d7af92225551d095aac45827c85aa245ca562aaafc4e3a28522c18690d24af94442e6122bf252e6231d838c1284448da2f4cd7cad602d511e868aac94aac760e3060a0b5928b588a3c66c6c5564a4456a4459a23a811552d64b1162c1df22249b84cc15029aa22c108b2d6230105894359869257c9090b6b50e62d92262a063a555292ab2508a554e31d88c1daa9f))))
(br 73
(br 106
(br 128
(k 7 11 0x227418da56b724a4588b2d57266848cd45ae562e4a1123553260f2708f28682116911230744eaab78e893b35f33b133264d61646b2863a2741471d9d8b7a697a591462b4bd399ae1206b164a12de773d24e22d6f1d0d6bd5c86b11b9da859b23)
(k 8 15 0x277111722dcfa15592cee12c1142568a1142aaab66a15a5a933357f856ca456af56ef90bd9285b9f43e87daaab6261165aab43e96a2a33b45c75724f5250a12b56f137c9294754b0ad2e6532b0d695c8c08b48d555a234bd2b51d5c95549e4b3b84c1c8ea4e15a44a442e546235122c4db3f127588509fc8d48848a23375cc1c4f9922e4c62445aae50946b067622c244c184a268ea36424cd2e51345891123073044446d48850a460e6096d4d09144e12c99dd54848959ce3a3042e63b079d864b06274b12b8e895c94b99394d30677055b8143775bcac16a89408ad2dd2290d349d91d2649bced0512a5a96f4d95b05ff0d))
(br 130
(k 7 12 0x50ccd5ba441223ec245eae4919f2cd08da6bfd6f2b16e0598e8c18499a23b3f3057213b09334b991adc16ab39a34d5b9432c582ff958d10bd91ae45ba46cd24624582ff8dc644951153676535fe1ff4d11d49e561732b9dcfd6e2e40dab795bfd830d)
(br 94
(k 8 13 0x47419a8f8091b226b78e829d6f0d7f90111a173435bc3429e8ea2d72475ff19172489171388a2480a3a090a355a2e5135bc35fe23a475ff191730116e496762157208da196f4b7fc348e93b4883256f3b3ec4e2297109474ff46c424ff2e55a51a366b4ae322371d1644899a4748ec95726b80c8c15592a4493a7692ae622277130e289a024ee4a9112544e96515259dae63b070aac4d018e89142448c9c44cfa46c9d48ade4af9)
(k 8 13 0x5567644d16ad16e21255626b756be44ee0e1644b996262dc8996e95c65fe26a143255bd2d557c90141c8c96f13648f91191f3133eadd6b1d24a4e83aa2c4655545a75721169d899131326082fa44aaabf135b89acec89add5b1d6491911ac114d9d84eca51d08b4ec4e9609d94a6a8ea333116ac10409a2b5418b553d3656b77fc341a3238891111d8c91d80a1aad23280a1ab7648ad026697313449aab5558995580addf2cd))))
(br 69
(br 127
(k 8 11 0x2f6ab1d0aaaf63a2dcad6aa25310c92aab7569555e85bab59a1428d2dc5089956cd5aaf91f288850d4d5bcae0ad107d5b9115699a06d56cd411f3588c757a27cb13249b913111379c88964a8ca18b99595b0634fd0ca0a3a1f4cd2469b2b4488d33427512234e2912e49ea562ae9f234b19c9f646b782c643262234489c456e16f2b6a8ad23a56a2450d1956b24d50ad2d5062971f06953cad12b7a691944428c46ab686252ad8cb2414e89ab66a14d41a26695a94d8cade630d)
(br 91
(br 137
(k 8 14 0x10d64c7411b3b54c0e75f9dc74fa2f5722630d0c95ed042a69d628c9869a45e81c49d2a245326ab579d8b52b43a8c67d13a5a9930d316bf1d4489d19a8ed4c928c5155316bf450c55e6be9d2e63b3b83c44868a0992a3155808648a2914fe229d4491103e9235588a760ed513a3555a5552524abd0894e95556b552222e4f6bf1d0915e94b8b84ec74adafc9457eaa3253a56b54fa09962c749aab4514d580d049ab2456d559af9)
(k 8 13 0x368e24ae4a9d3541123ec94714e895c95ab091054448fbe53a6ab34243298690d495078889f8d595a260ab90f9a2834a253a20b0d36848d3156a1b11092a5c8cc8d7b1d20286b544351f4ad1d4b84ec651d91c1572263194046d1923263a4760a0aac8d3b016aa244760223b4b18a98c8e230711d4a531839a251602f9668435194069a8385260b2b7cdac6697a62a0a405ab2311d326663e505a191d20f23a5894a1ad50b92289da4c165777849cc82889064a25225cb542e5131119a5cc161a334d50d55ca5c434bd8882f523113263a0912cd9d0d123556aa26022445c84e9663b01091aaa02494b92b6522beb3c04b4a4448ae63b0924a355721ab016690d112d51674368a2f49daa941555aa9116a92a12c58ec460f3b))
(k 8 13 0x4743895a146910c539ab6122331d13b0166af4808c50e7018490166b548295a2331d08f89ab428d1b23d2266c057a2371d41456b35922228915a64be4425134899a18b1331c05ab171194e9010e6479c57a17cc962883b15aa1058c89162a750d083a22c54ea1a5f18a86891b1522d518a3244698abd5690d22e9ac04c56a9ce1224611d8cc8d0788af444491c050d46b55724350141d1110a888a956b248084cc1c80c458af9050c051ad5669052228298ac9354888cd64888b35f243448cd448b15ab0119a5c854c74234e6c518acd7c85550d84a34c56ac1e769f)))
(br 127
(k 7 10 0x12148daa60c146abe51b1553258a6a8c18d8c511d62af45b98a2666ad57cc4c16a3ec1656415924e51b25d7b19256649372a32b6a9390c6d50c99b8b718a31b56574d4b8a6a76c99884893ed511ac914d123552b48d255924ec9bcd44aa6f4d6acad830d)
(k 8 13 0x35c649ac040d7191c463b164a274c746e031d1194963a8081cd8b2595c248085e9ae4e0d70184b5456a3a244f98091310991c05aa2329164c5c3149dc3592035c8e0b1913b012230d5e8496770d13a4692362c05aa32417c839c63292a02bd22e45d92c510162b563a18ac9246bd048c8e02d5039b15f24960a4957a15739b15ab2b16a6497a356022be9bb561a20292c8d0511a475553ebe4d51aa86b258b3b84905444464fa4152535c8c8ba468e85586b55729f1552371d88812d7b2b7c8f96a8c5325052f486a02d51f217ad13144e9f60a224504c1259f5ab2b8488d91b68a1a49d1d4353b051054e91d8da1a68b14515233e4e64151d3e4b613a5f14592be4e2bd05364b3b4261a2f6022f626d54890520e0fb1d21a1f657054baf460a02445294153b86880a56975eb5572b7)))))
(br 137
(br 77
(br 127
(k 8 13 0x319331d6089d11d2353a5acc5170d2528890d26b11628459416290a997eb4418c8b3f53a2234b4756a18c1e49e9962be48e8265f3113061a3449501f6aa671ed2a59486cd5a23e4d143516757eac41633506344c76224e53518b1d43c9aa564451355465fa4d48e98a4ae32465a2fd91828e7288c342973d4de231d23a11ad19cbf5f2bd18e262991d43a8c110a474a3aecc532c7246bd7e85393208d9893250c8d172111d1433d4cb1c2d6aa23b5d484476bb3547cc591af60218c751469913b52d32c705bd2cc652c8098cb79da2c28840a9cb53186323b4b4cb061a16a8317a4ca444c9355156b0109928ab580d7418f554acfa4ad4e2dd1673155434c753916274c6284ea404915e86d31c8b1424f4cce5f2d5)
(br 91
(k 8 13 0xc509d9f891275824749da5d170d0b586846c358a3150d3a8cd21ac59c8c580b449f916092d56c25561b3f2828ba390d0754e8e33f48896cfd3543602484276ba6692f3f46d0d8eaf457e0e315019181a677310c6c1869014448084498a5f1c52212628cf74111651cec88d7e3b3f0a0c063a21496aaa9122e2307092c44ea445094888b27e5927f1f12245b1603235eb542234566a1a13c8099a8b6a8afa1ac52d48e9456291dafa748f824f414e99b01afb54c6123253348689d9290d2846334582b516a4e88b48942d59484d6d70d04f86ad486a36c528a5a88d9e48b62b35324342262238c744b86125d1a21ad15a8c5444714e9648688d225ab0121a1149d28a7d0fb41929251f48d24b55112494fb416aa457af9)
(br 106
(k 8 14 0x43652950a12d4ea19b2b1224f4cbe4555119f8b57caf4265820ea7e9f5f2132f950b1c80a2215588cfd7a2bb310c153c458e444122892858f3104796e964c66ec18689d09941899808bd4893c3e94e73286434ea48a02cd7ccec5098a1f4318eb5531509212315330120214128e62997ecad2a4252530480a644a463609434ca9ca1638a2a649292549a744e84cc94fa628733a87d3143aa8672236035d0f609e7d24e762543ea8652304a127280a74c64e4afaba4f23e50934489f5333d1422bb314cbf45552a0f6a72d6622bea780b35f20a7550388a72548d0c2147f28c84a452a1d49192911484916281fe7e592d49ac7c4ad4ec5809ec3e4fd28213c7328cb301aa91d2449ac063e24429c0480922a3629bd7b23)
(k 7 10 0x10a8f1ec478f74727663c1c42848a668258a3a4744de3a62a644693f8ea8cde4a4f72323a275fa2642c8ea1fb2b398c54ea8c3f656496527b5e84c8b5255820c6c112a99a3c344cbf4a5a36073aac7622474915043a92355929252aafd9190d1a2fd0ea5055548c9443532b5a3af526f9))))
(br 106
(br 124
(k 8 13 0x486d73d4698a1edfb2304d6ab2112150a0298d151a28a8d2658a4ad1b7ebfc284c55788b1ec629d4628b741d54fa08d62abe035d0fd8b898a1a8d3f53248c992ab3b12a1d51750bf42b4bd3d86f1427b8bb155e5043dc5c8bbf45eadd2224c909ec4c98c1ed418bb1423e7b91a2efd12b8b97ab73ece45b8bd2dc258c717958484fb4118a285224f5213ec8cf7270c68d86331e76314fd17ab71099a9fb230b793d065618c7ea4f2b091254fa4697a569fa1f48d2f4fda09ee2e73)
(k 8 12 0x2dc6386345bfc25464a2cc71708d7f9354996e11aff0739aa4d2a11a86bfd8f3b2761928b5b8fd08d4a8fd2dd170d0c543676c77f8a098c6296e1cc86ce65b3b0c93189d3256e8b8ba2408e9f57ab70c5889233b0c59d91dad8508bd0fa7ea558b4148c5e7e21a90a7242a2c236760e68d21ac53f5fe2152d8ba56627b09ac044cbf5fe26a469923252b3b2beb7272266562349aa0676ff8693b276ff638244f64d495d76120631ed2b2b7ed062ec104a97b019a98a424b712a5eb144c8994a8c55ebf6564043162e8088b9cc85848508a142c5dfa950914a9115690912a914845e523116289126a4fd397ec7c48b1602bd3d87d1fcb7315354048bbf4568fa17b396284698aad8489cabb35809172f45cd75fa611723ea151723))
(br 94
(k 8 13 0x45c22f5348c448b84aa46230d07d07d5cab6b7889094345b2732d4ac4890d3e9ee2e7fa5c0949ed533e88b5cade230706898a8d888c58085ccfcc78e9411f42dce63fcc6144dec595864aa711232a0bf462901316721c5221529cc44fa8d12280919404c5649a41f50a2aab93fd531d458fd2a68bc44889928115549623293dc8c8698a8092b46d17095648c54955b093981fe8bc049babf1186a34569a29292a2b4d125672fd21b2722e7f88d3db155e054ad64a75139908208e24b166231d1371ff3d6284463b5daaa4aad3e875155505fa9509d91955389525bc9522f9)
(k 7 11 0x8e93554bf460c348691b11d3ead552234b5315a22e486a74b513a86b15171124a142ff26345a08a9aa90d4951b0fa8b4e88e9f56a0fa1cc7d9598c8b62be44598e549398b8ff2dc5ba244696e9ab04f911a54ab43e4918b95f3e4c10f67caa5fe95868f91f2b718f2318e3061a504757cbfc7c8f950a1a48cf92a48545c5dfa424b707ecad52046c44fd31a9df2ff12a2455245c5d8ac9))))
(br 127
(k 7 10 0xfd13f05095829ec9a895b55fb310956a93ec10b5aa935a0be4314a97e85aa7e0a152fd0c5246a6a554f056497b191164f9525a9494858a24e5b92729aa94ac1454b159225463a6c215162d4c14fadc5352ac51234c62f276a89996b553157a2dd272a4b50b593c744d98a4688fa369aaab55f301)
(br 91
(k 7 13 0x434bd09d7c97a808bd86e045e84f9cc1831757ee70586ce43153e5ea14868a1405fa5eaa46a89d3561a12582a1a9d35486a2ec54f89aa0a3290afd54892be486a46839f27d5e89297af91828b917a087d3153e47d432f5f30568c9c82882b05aa474d545846c15a24451d41d235e868c8d1d17a1415ea0b6b95c9df29b0857e821a913990d93a7e0a4048e93f075e85350317484bd10182a6260c35aab9)
(k 8 13 0x1cca908bc353a11b0d4a95a0994abf5056896a62c9c20291202af88a3a13957a4f1918a18b1793890d55673f5278ec064623a6f202475724ed2748a4c5ca4e9f8383160286a4b390c59cd14868a926e4a2a6031d28e1a30191891435018b84ac052512a92a0ad14fc9df2bd04fb161a27c254de2553f17938ad20e7caf44597a63c8c14e8d4488d608fd23505315f217b2780c5d5ec911d4c4414c993a3a164c79db0493be44964e5ca7c4e55e5c9313e44acdf4d13ec993c5e1a1bc732149c9727f15ec523a91a2efd26c7ca46494992e53e16c2629137a74c98bc9e02d5)))))))))
(br 125
(br 106
(br 132
(br 98
(k 7 11 0x156c10c14dc8c515225287b538834f8404be3793f23518a2a4aaea95566113e305561570f858c14044d8c154541405571f14e20295c7d576f06d25492a02bd9584a91ac115a71aea7e467315a1bd460ad41c8d3e3042aa471dce62027b4dc8d5703)
(k 8 13 0x529375d19273334399bc4193648d0726ce69f135529362469bae85299c95936449ece62349529487a567b12a80c8d9aab0c9988f65287326c21d06818e6206794d9b4a54f864cc4818a7399034d9ec234c2a555841cfc20eba1c59b3114a1eca541ce61e5369f01b47b92b367e57c3999a89cd662ab8891f1fc33473459466f0e6ae95d2a3554693140439d5466cfe6aab03dcd47f234e69f0af99e3e4d4fe404ae8afc96067f3d9014c41c5013c9ed3e9b918244df13226ab11ea315d3f89513138a4a3baae1e4948925243ac292a94879531bedf31479cc3d8ca6491337839c3c899fd560f6714db3616ad))
(br 102
(k 7 10 0x91a168b01be270b1133fa47012164ec873fc4516ad1fa8093115b11415013d8638ba9c4fd1f8884055a7f91888ab6169b09b4aa0a43dfa22264d7c9991789cfe1a03dc8d2afd07f1ee469b8088fcc50127243e6280a954244c44e7f0b2470104d3da2626624627352667b9f9132270b26d4a0fe9b91c455aab)
(br 137
(k 8 11 0xa39f94a47c1fd3647cfd5b110c5808a37ec8c54982568fd40460912910da449bd4e3f4a73142962280ab5162b4438dec50c93191260c344d52362c043790e52bf5471713f0de47cc44387f23d4b115685497c89304fd31410f3f88ab5460fead27298bf42b67f0d4dc2c9a8529399fcd414a619fc2d5a2249b48c4e91ac125a9e88956a958a18a489373f2229aa1689136c18680c63fa449b4493f919030a156ce54b3580862a2447c399fe469b10f325422850f62898dbc4d5433980a95faab)
(k 8 13 0x54d1d3e4d54755c345595a7ec2c153074f856a7cab80c8c12b3b234c14f87b2722785154a168712328a7d5a2669193c9f2ba86b04a91232793542ce6ad55c444d84ce7639cd55648c6121691aac9b24aa32168794e45cab929cc9a89f23d2a1ed4e206ab3f87f23e161fc4f9e5373b5689b0e6a726e1ed4e650819fd5a87aad8a2aca1053994a19c92d19622c512b9182ae1f0b1564fc8d43317e8ab26b2345e02a5))))
(br 100
(br 102
(k 8 12 0x1631742c57c8dfa8b20a26b13226a5107237eaac0579968b192562215f52a0b19405fa8b8464f711132fd55a9c1ed0627f3527e4d6627b1fa3fa95563f4b126a3f54aab8b883111404fe20c1fa9d5e7b23247dfa14aa2c44594da9abf4feab918899bc3dabc878fe48dfa48e22ab85ab4465fa2b48b2441ee3254a562241c4a832a4443a9443a56324f55311142404893d93d4645047b9fc050efd91831a3cad12a2555a4d48292aa918d1f111015291e10aa1a091958bf62e2bc4aa0b0710d4892b1111250bf616b3)
(k 8 13 0x4654b110a2abc85a96224051184ab4569665581069f56ced5e146a72b4b309dab5122358259d142b4c146859c44889529c95ead9ac4e2e1668f038a8c60c4d5a51566af85c342ce46859231562262e272a2a6b1f91ab44d62e91acd0e15b2342c2ab39569d422680c8d5a59cd4216c148d4212939b0422c1ea8e724dca739c8d5a42d674557856c8c10f2356a0cb315a6105768b2310191cd55a738482ad4f11123898a2a272345d4f19166558a7283138b889c8e32a10b39493b426464d62245c39c8d4e42d1922e45cab4ee233d4d42be462c66b3989ab4227358b854cfc9ac26470152bf428a7b2cc272fd52a855e444919664a8b37ec64859197ea861305))
(br 94
(br 133
(k 7 11 0x43c9f20e223453d91109188d1546af22248c4c51891985fa21e4f9ce230913e4291e13f0721e8523d36222752448394a9f51ae44f813ea324a7b88984608c148d37889cd5e3f42e53e2e51e0f6a31827357c467614a8f89925123222a55765a5352b08f32d764a163199a9ce12ad)
(k 8 13 0x2450f1363d85f51b143d94aad08d4d9462a6589948d8f8ad578a9c0483b14516a6ad172628c52b51a2b562a3378cd0918495ec5125848a2a9d5ead3dc8c918a3146c515a12aa362a949b9d90354c3f4e7231231cd034d9473b5c846ab448dfab90e681b16129f09f4d89dc3d4a1ec3dc059a1224dcfc92c24226fda9a955a2252311309246af0a3a08ad404f6a562aac334af40428d2284b14839fa2c546b90f646a6e460a0bf50152b15564244460e0f711246fd84b142227e97d461fa8ca8d4a276a383ae53f050c514539ab55e286111406a6a57e9cd235c90166862a6a0df237ec0437ab6262bd01202489015789127d0152b1414e7b11ac157880b14fd52ab4379253f4be18a6f18a9da7d4ab95183f602cd07b28d5e202a352b147e86f89ab55717))
(br 130
(k 8 11 0x3f4509a209f51b454a20e272a551c2c4fa7227d4628d0741bf5733b0b33d94646459c2ca35284fc0d3a34622465823440f72b27f19146d191a0c5c8a3cad238c9a29f7ec244890b998b9284d1918508853f57268c8d0621c850fe2469e7b29e8f59b3442cc1272fd508518a37e9832b0a39f895a7ce58a10652b0420cf651846a0d82c55783da74c12949294ab309b888b37ea545288d6096f0a539cac9f7ea842cc9b2953227f470f69f888aec8cb306195a95fa1fc4ea0c3890688a3582c58487b0f719435010837e8fd52a842569952925106fd0ea4194f4fe03113db144d88689b80a16223144fccea17eacd9aab)
(k 7 12 0xa5a875d11f3b2e447c4c59887ae8ac9434ce9b210fe55cd43f93e47d74e70904d55659c955a344b908759896cd556ad88b344a9112b50710aa32cd722cc91166ad898a12b456aac8895ab366c3495a1e12b8495e66c948495e66cd459a954241c518a34fcad724ac4fc8d1310aa32cda2494a31465992b310e651ae451966254a549487cd4e70912355887a1d66cd1563789947c4d5afd)))))
(br 89
(br 100
(br 134
(k 7 13 0x40ccab72668bcd50b1fa54956265175ba1713133264f68b88b9d43da8a9985abc09939cad035b91340d5709058d2ca98ba1684a5482a2246c8d9fa9315a489525392a14ea9829ee5e2b4fd5591b1355087558bf455ab62e1f43aab43eaa48293344d162ae2e915b849abc489264ac5c9b8fe2fa2657a2e16cd)
(k 8 12 0x8ca16a521257853a272342d4afd09929d4a4ac145392a29c959183aab4915ba16cd0875b8b72ac91a06879a88b916874288ba14ad2233512643a2e12b56cbd571922e46d2f2ad32a952854c760a22f130554ca2f1d02aa2e55cac3990f239ac2456a365051789a144ae3a1572b97855d045494ea0c749a87d21edf099191b15623e97131562ba3b2b8ba95fa45d192a44a884a56470711e3f88f5487b21cab27b174ac4429484a564614345c8c54a2f1b4387f55ab48e92b97885212a0a964623695d149ea56a58bbf454add9b01))
(br 85
(k 8 13 0x1224d91f52c744d9134ad4afd0ad3a92a26c8ca2e929165952b341371b4292f2a49b4c93d26d2d5b89b11645d4a4b56e495371d44d5a11b4da14a093326d4ab707f45ab59af913611f4da6495add4a2324dc44294718c9368d91722e56b766c1444e1621f13226425369d0994da1689ab5f2304b78287e8929fd5ab122629e89a2d6f111fa25f1b42d0f4296e42d5af90a12c4ee888712a492a9e915bc159b0d25e8788fa029b202a5080a053a2050152b34a788e93a66d063f13888a5102b73041de024053699182264e62660709080a2d4a102b74eb360a13666a173743c2b54a09997c753613656cbd9b011fa2655a1fa2b64b234d8ad2029921c809014ca4a9b099247254dc0e3a4748ea4aad15b038488da1426d3ab7116ad66c7c336822722629cbf4adab9354e53d5bc8c66d063e46c4e6a6b787c4df2c5)
(br 91
(br 130
(k 8 14 0x1145293a8b1062c4a120e568090b2c639cae0e7d3442c60e869a21a32f1a25b43c8395d3c246529632520cfa20c13d37255092b42d235c8a126c3a8f2b98682f9362854b23808a50be80a643e880a6d324f25624499919cc4c92b10260a6e4b0312b4ca0d8b1d10392a5648c2949939cac4bd2b92c0c8362c2409688a74a4a464a24a88a444949688ac61a2829d0e212ca51029b92a458a0e292a45a222c92a229b46c919418789b21e4b4e94b2b8092b29e1d51e53d269d1013a9074050221e450eb2f42da29b5c8d123295a9e4792346d2b68aa506cd)
(k 7 12 0x1132c458ae444c9e2e50a9d246859f21d525849258e89b89ab44be4a5ca02a514a8e88dc75090fd43891a6d33137cb1449501345368d8839c4345370120e68a031b44df234616cd1092369156848ab4996284d636b12370f6688489989ab4899134cb145487d34522cd7ca0c23a5cc1d137e85cd2e1a4751310b489014750f4da74898a9c6d0b438194f2994dab483a2612d56c6c929329b80a95f2a1))
(k 7 10 0x3ecc5252b489b14d140441d8a68883c74cd19b1b80c1423a9b42d322469b10f0b5692315a87c2dfaa11fa21d5a668ad09366a270d07b21c9366b44f22b49191789bf54247443926cd0cd3987f898669fad10ea8e95b0d43a86160fb1908552a8421d270d42491a568d868c6ca7cadfa474d141e16b925645d0b24e3688885c3c831268d87b24dfb2b689231430b83b360ab1))))
(br 85
(br 98
(br 137
(br 124
(k 7 13 0x9b29c4f09b33a367f2bc8483f99aad538fc222ad84a1c23a7e85569f1156ced0babad6519bc66884a1ccd8f87ea255e7f8ff24ab74d829cf49b0cd1ceaead53c8c444d5468af3fdfa6694f29e44cd4fd11214cb71fa674dc96722dc88cd4a7936d580d04338a71bed61365299d821376b54d6e2dd6b6a84c94f1d08b26513358d83fd369924709246a70ce10661449239ed05fb0f)
(k 8 13 0x16e8948caf2942dcc157c2c5288e95a9b918a530460d3c296615299b3f1124c8cd0c148c8eaf46a0c235233055e9b5bc44476362f4a4a624b62e204c153c741475d204a944898a0cc10ea1a506894c89b15d33a9d4b417e8693342a68246cc4a081851a34a0cad09b4cc767e8928237880d053223a4699cad53a940994d94f1da0b0622ff07e93a46cad5e424532dd3626c2b49b88a032311a10646abe56568a94dcc4da48d4110656c44ac9fa4266210f41bf6822a68bc7c37cfe22871fa48cb78489f94e229b44843d0643ca68708e94d064350946abca384690b11a085794cb791a6d82087226826122e7f2dea79bd0f07f4ca6c2b428673013fa9d4ad5))
(br 143
(br 129
(k 7 10 0x14e41c8c2358305106f920a424997c8f953a9415aa720df2cd212415322651b4187cc6cad0d252b054eff092a132f7c84ca948ebe4c1828c12dc8ea0a80a647ca9c8287b4c5f32515a6096e6ac264630482a643e582a7425fe9b)
(br 145
(k 8 14 0x40480c94202734c880a65aa265371330115d39c963aa5222809113f516355454764aaf04ad2ad53e4e61c4c10ad92be4578712550139b56bb0911d4c895848848a6aa2a54ccbe02ff1113f5f25b9053e64a1831d18249539519177ebe414e4a4c62ed50d5475424151146add5e2bc494fd7c88d275aa0fd30be50f5d1aa3c8d526ef97e9ce120f984bf5fe3fc7e91156be43e532b766a0c2b5f2255aa4ec735284c87356be59a41439c748e8f6fd07f3090a15a47398809fd9b2f7fa9c82937256222b48eb0466ade0223b0107520254a063b0523a66c44475017c91d829864a304d51aa1cd821fd5b2f13e304529027cbf5fe7b5388ebe47f99a545498ec14495f31125a1e52d3f6621f2852a4534f65bd763b014c8f91aa7c9cc80880bf5323e55a495015b88ebe505608469cdab5d1322648d5bb36129b)
(k 6 11 0x1fa92a66f913122e228289b24aa99fa9da0c537cabc88a0a7c8614d8f94ed4ea510629e0a09929ccc4ca029b10aa710599a82837cb3480a0a26c3499a7ca0d32106853354eff)))
(k 8 14 0x425472315e66c6c30484c8d5ed50226beaf33636474cd91be47c8ff3e50d4c90544482c64829fe415f30199899305198189182f6031b495f2852b42064a7cb0456880c8d036081832f80c0dab090d5609f285a063e50325e84a3b2380a666e9b1aa21442c05f2529017f880bfc878ad1068580be59a4146095aff0735291d2628e90b2f4d856be59b01918a54144bd3666be44054a334a52124663ac182852cbccd7cd3c60a32ff81a9c24a2dcc184a6e160f660abc4bd234d88ea0c8ec8d5e23b2340d4b016a8424f6426469b11d42646af081404f6cd099234814253610684a355ec1182183094d8c1538cd80a960a137491fa952367ea0c0f7237e8829cca560a9c29d830d0774c96e21247532770e666a9e5e1ac829ec7728c8296328e3a838dc05ff2b)))
(br 83
(k 8 14 0x1faa503690a93445aa828ad10ad57c95f8ea6c126a582bfc25e9b32662256fd26d4a1aa4294b5f7cb341fdaa7e83fb5415a738f87f3f656a58e84bd4a295fac91fa39b561247c1657a165aa18242af47cab4298f65265ed58fc745691b27c95cbc52aaa195fb1f6acc53646cc113260c1447d82bd1358fab5fe354ad0c9b19ff1905e9f3118f8afcc4546231f6aa6c8f8a5648a52628fa54a16abf59b2317a488bd12f1928cd3cff1d528f94d911324568aacbd36f966c0c7c89aaf4f94758219a4752d5287cbfd369adae2209b8e99aff8d852b25fa08f98c7f26ca5b5cd491bf5ab13)
(k 7 11 0x11d354f90fd29491b35922ddaa1fc29a478ec6464a3ab77fcac81a9e3985343891b561247491a067f3f4476066b52852b249196ed53e59a0779ac8dff1f1113e49ba1e91b566a4d4a52f4f9354fe2128bb25fa1118e9aa891aaf923a6a9f222485529ad6f13125418f93fe663e606132ff8986ac247c9aa991257c8996aa848493292a22495f21e5090ee996ac7e469b)))
(br 129
(k 8 15 0x1aa889f2830b73549c9f48ea644fa9df22dd11356129b1315c85f24c8f93e9b335f22ab096a84f8ad29c9f7c86ad56129b62c1c7c99ad10ad28d8a19ad15884db3423c9b66b4446ab4445064751123536c55b8b912242536c55ec648688e8b78cb1458c35fe083a7cb74dab42122650791a7c4cadd36c57c84db150d137016aa8413e5bc7c2de3f092e41ecc195bfc8fa942f4a53d84c9828ca943063ed57f848daa3fd831f4f860a3d2f3fc8e890bfc0be8d20e9b1d9987ca5e2a279286471d92824647490c1afa5f3d84c7d6e9b628305372b11b41923294a395ac43349794d91a353619a7fa0c3348d2948f979238f94d29497883a6a35fe9b95adda30517a11960c754a668849aa4663b014355ac9)
(br 133
(br 104
(k 7 11 0xfd4343fd137e99aa114a84a562564aa4aa52e60f050869fa5f898c51fa44d5ab15092b172478d6488a595c1e0aa307ca0aa1528fd3142664acd12366c1466a1a18a7fc3491bf43061248d9b05958869faff89a344d5fa424fd82851d6e1a0f998b14ad25a56a964a3150d0ad4c8eafd89a856e9b)
(k 8 15 0x11317a336661ab314ca4b2314a18491a656ea114a589235e992a318241546414bd4d90d3f484a6c7e9623f54aa1898669fa86a2c7e92924b0d58a8423c9f1bec6578af99895c94959f49c9be760de8f11e60c963a23c7311e8511d11d428912bcfd9c9f50d589bc5ba854624a4ce9691add370583ae484a564255a83845e26b720ebd8c9230ea4cc1c2be6e0ad43cdd2389b55424ac5b87cc954a27eb78ec1e0a354aea966689fc760e87adc2471d828c1869091094391d4260ab711684af6323fcf916e2dd5f0916e5ec66268d0999b92383856a26f95288b265aa41482c942360a1d6270923a8692343e4a48e26995ba8536c5))
(br 137
(k 8 13 0xfd35417c9ccc521305aa35422cbebd8891d2b4a720c1073d41cc28b7cb147cb44315fe246c55ec64629623f4ad315f216e7fa6e3fc6f91b15aaa10a92557a6a891a1c4763254bfd5ac9051932c591827261345825ec3c930c52b51a2b5423157b237c84cbe49348daa1a241c64212c518a7cb451a5095759c62be44e58ad5578a0a2284b147e98a3f5f2d10fd68887629aaa18fc8c236d6918cd10afd689412847e9e4870f24d44851f4748cca33498a46fda0a64bd62c3d6e13568bf4505328e91b3f5f2c50c12658a0ce5b8f943b15faa515a444f91f299629aa830bd295fa2954e1f46aa9c91a658a26b0f4450d09ac8d3243d0efd68a343461a1f2d17e87cb443063a48df299628f94745cbf54a246c56aa85fe9b)
(k 7 10 0x48d19414c909b808c983c74a504996f0720ea582ae446491c1602ff0ff8c85698af921a3fe02d5509920a786fafc1d6e20eb720ebd29632b91079d8c12dd078eb160b3908fc15a2989013163a17a52c157219248ca582c05fea9)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1.H2 :=
  fun r h108 hp hmid  h3 h15 =>
    OMA.W315FirstRed.closed_to 123 (by decide) [] [] (by decide) OMA.W315FirstRed.r_bits123 OMA.W315FirstRed.b_bits123
      OMA.W315FirstRed.closed123 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by cases hq) h3 h15
