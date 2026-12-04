import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H3`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` blue, the next red cell at `p` and all cells strictly between blue,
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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 ≤ x.val ∧ x.val < p) ∨ x.val = 217 ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = false) (hrp : r (Fin.ofNat 217 p) = true)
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hxp | hxm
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
      by_cases h108 : x = 108
      · subst h108; exact hr108
      · exact hmid ⟨x, by omega⟩ (by dsimp only; omega) hhi
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR122 : Nat := 0x4000000000000000000000000000000
def rootB122 : Nat := 0x2000000000000000000000003fff000000000000000000000000000

lemma r_bits122 : ∀ x : Fin 218, Bit rootR122 x.val → x.val = 122 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits122 : ∀ x : Fin 218, Bit rootB122 x.val → (108 ≤ x.val ∧ x.val < 122) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed122 : ClosedState 218 (rootR122, rootB122) :=
(br 100
(br 129
(br 102
(br 148
(br 106
(k 8 12 0x892fcaf2dc509122be029b05917e6d2848925602a320248823cfca1122b7202af3d830a8cb7448a1244951b4a991a4c508c73e89f4488bc1c1fcfa4493345c4cd09abc34f22372548a7c4f86f48e0ea94d88da2546b108b2245052556952933087b2244a95293508af28c8b9173cd24849b4a12be9388b5b94585a56022dc51c7c42d334d9266f0932864a45d3f4254980893419fc4d89b399460f75b24b3b3fa7d62b3)
(br 126
(k 8 13 0x9305ea253629d320daa111259a04915195c0bea326d1222526244a11ad4e1368941cb380a34a594628cb72bcbf45936404a5a9c935985731c4da045baf5134111253a022dd074da369f0834f9461ec9f508b31a62f5169f22e4c9165aa8d12112b711236a8c51a82b321a509ed4eff16a5687fa656e34cff538a2c05515055e50c2b4a14594eff0912f481a08bda8cde2a15e24eea9d8834045092325a2933a8d7c5ba3f4b122869275e8b749cff40d05670b14e1ad465685983ea3517491330d0a720c894caf6821e429d7a8908b42d3b0cf4b5385951a36021465b20c6f2163d85b1ac7b49856c948351d7c4991747d474b40820d16b727cb308b5b88b1accea706b0da40d2cce1ac830cabf057359034b45a8d22cf)
(br 91
(br 146
(k 7 10 0x25439a641cd1a29ccaa905b19eb52467f4a944468458fe514a857195530116a5491b46932610b52bd36499522cc0fe5959aa51ab10b18d85e9741f67f050fa3fc6f1f54f1b2b8539748d934458a78d9f4e633c9196298aa4ca9112342d661467b1523f865135221944d51acd6248c85c547b06533a44a5abe91d14a34989322c195664ed064aa8d9e81)
(k 8 13 0x26ca92c44999e58a34952d44699e22e814484d90951a05625d0cf858cf5a90b84d844492a289413083fc548ba4ccf08b3693757c2d0226ea49cd62ad045a049bcc61612b0b67a6428e022b498a651242441ad5621a62347b2f8418e6b51b4914fcfc5989f42cdb1f11a244b151bfd4f1b22e4c840b3c48d36b15ac1c67a2e0daa9538a78489308dd4d274fa9ca2282a8a24849418ba4c2d82ba0d16424f6cf4083288b1f4b52ba24930f61b46517516cf0651b51a0ba369cd3e0dacf0b64dc8cae1b47f95c39a7e36a74883faf4950a78daa60209128caf4dc5c28d0254c24204a941ad42b8e64f891a48b354a9d634d))
(br 86
(k 8 13 0x246a1a4ccf1021854e205262059e22444a4c2548159946cfa1d040fe26c7f1b55e730fe24d5e81918a329cd37f8a19cc254a3212933fa059e7b14334c4991b53944a1853c5ccfa89843f926a13986114e9b63867d4507116424f743126a914349a6c8aa36d340a7c5999e24c1fd164997eb622436a661ed5e8b266939b859a05310decf4a89b22c4fa2427e629529e3626c4c97c309424facc204c27b1324f8613da9c5153340a4c5792acf92c2c1027f4f8599fd2620416d3e730f6079afa472559892c8e0e7f4d889125338cf84a0546b1)
(k 8 13 0x2c4b32bc0fe9b5893b67c945793e292b14dad42f5365f95e2f8bf2bd26538b52bca73d85797e8b6789f2fc44abc69a9e3616a9b83a647fa2e808b511235c5d621012a67f2345c58aa2ff539334242029f2c4d68dc5c4d4d648d51426569db3e0e0ff3f8875389f48d265f08d588a1234a71fe91ac50e1fcb14facc2cd0927c809273f13540abe462c458aa2a77f9ec4c9224d49acc4a4a6a296afaccb26b468554a8a5a465457e7f24650d51a58849aebe8d40b3e4aa3)))))
(br 133
(br 126
(k 6 9 0x868bd2064ab31352f48192a1ac124e3fc27d668192b3c7f98e31d7a2849b18e9ba4ccf4085ecde67151028d8a124d8e17b376099f01)
(br 106
(k 6 12 0x2bc07b5796e58c25019181ecfaaf60895a0aaf7ca4c40457a0258c2646102b1465016093318e3797e3fd0df29b04ab065a49632204931d449ac61215799c649dc9602b3)
(br 141
(k 7 10 0x14e56c5492acc4193208fd754f3536922c10b1305159b863accc19ac249189da1566107254b583011275789f29e9e1228b15ea73a81e66e9f0de2453f4f9d88929c48b057a13757a6c1d57e2256a48a2e2e0da48a9c26d22750da5aa253331)
(k 8 15 0x499c4952627c9418acdc84a824ae624de2a81232a084ad0566ff0754db1c8a912678894996645880c3c5493eaacdce61f3351458bcc5154084ccb5feb721e1ec9f24c8b26a98a2a811225b95e1b4914f9cc2a4813797e24d5e24439ccd3e799b9194b48ca2dfe4dd334544250286cd42dc9f17a9b22e6e1365393e8313f33264cf86d06aec107b4d9267f98e33c424672be4643d82931262469357941459231172f5265f17a7b2cc45b3ce7450cfa1826516cfa0bfcc7b58813fc7fa12a088131e623fcc78a99ead136499fec1319311361ecb329d2b4116598a645883da6ca71029327e6e7fb04f325))))
(br 127
(k 8 14 0x538d52dc69b052b1f15112ba8a044fcb5d454615f544c33f5b9fab323e8b67c941171f5b9fb0d01bd4b309fd16699821129f116a77e8539ec2063e8b5b8a716ea19fb4b1fa6393f58cec3f6968b51c546788b94ea316e2a4b760a2e3e22c45adc4cd465393345b062af91828d84dd8220d6e8b2cc608c1389069ba8c60966b10c146d4629ab72b4c126efd45a9e3e27c11a7f92acc588b15aa8c4f937518b72b4fe8b2362de761419dbf51622c8dadd1a1d4a5a1ca5d34495633b51a9e2a22c5f94e59c6cc17b8b72b44967e244b196982496a2a30c13f54e28495d2d1f518bf4ca2d9f19)
(br 124
(k 8 13 0x1152c4cf1418f99e5062a8122a27d62c712b5393150e2e1316788b80c5d1512767a021128b8fd4d022248bc548bc048b9f6b1202204918a88aa028b29e7f4d9badc47d6223f356788727c9da2e33a4c8a9ec256a79fadc5b8b124e2ea3099c54734989b28c9f58d0c4f94627d621a66b1ec8b1cd4f579bb044251751891a2eb14053647c3ed371733e6225b1763c1c5993329b4118221c75a0c252626ca316e22d661854d12699dad1757a3602d5)
(br 130
(k 7 11 0x8dab44491b3d90946d66b7212d509f2d91948b045b88914e58ade3613e8b43429d3f1b6089945daa2a71b31c63836b05aa9304da0582354c759ac6124dc4988131d3e26d632512527cb140ade631f11f40a3623e3ee4686cc45794e4993f19609aaf716e051a0d822c56f311261075151c95020a341cc61acf)
(br 139
(br 106
(k 6 9 0x1192cc306329b02696d3e13eb30fb8ca25461339fc649aa6e38c2536b11414a82dced414f8a12bc44a7d160ff3b46c2cd1a4a9126b166609128b51828459599821bca696513190d62047958c953701)
(br 141
(k 6 8 0x518fd2dd4e8d0c12dcfd53a7c455362bc9f51ac44693e27cb716eb514e4553efd458fd15e892c45fd4c216629ba469f4d93126f150a93f53e6b0692c436a367e57a9d4701)
(k 8 13 0xfd41c4d9015449b3ed6e3ee862029b83cc428c8b67883a6c49a8e032523233cb198a0222b3126301a18b109b2e8af51858a056f1522a588fba894154502cf13657d0227e4595caf51c064a33c0b740c962a49492a059f412824f91a928b713ea0acd03017ed14458894550127c33ac5363ec9b51845c04b10b14dcfd6e2028fadd15162c110227cc12de2a0feb780a2c8aa3ea323e8094d103418a9155684493f151418a9cd8293a18932c4304b728e831516e51c064a11649b040bd4d9171f8ca2426d7a24ca326d031506b51819547531134127d1627c8d0575e9028930537017ecdc4d859c954611a40c545196627d37017e818d46b109f4dc060ec7)))
(k 8 13 0x3ed8226c67bee0f31202262b133d8228c9b1633583c2430849bed9e21d1f33d622dc549465ba6e032511f989158c828e668fac4206831592d14426024067e2669b1ecfb23e808952a62aa309b4391f5b87b9ec6b4fd5d821466b13e9b0614dc7c8fac45c632a0c545b9470192cdc5063e10f1f27d4e23eb721c9f588b727ca36789a899099b2a8c9f98b3c27c98a6e12b183c3429a9f2be324fc27d622b2469633f2bc46a7d4f198a893a329f7b89b2dca72fc53a7c5793e539b417a9b578b72153eb50572326b848875a81b4a98ccfcaf53a8e031b2324d4b71331928228d830949893212212a326e3eb711f277338c94d84a7d620958f6af2c527097b88125436c645091a1463f95eafa6cb7408b74ac9602d5)))))))
(br 81
(br 103
(br 127
(k 8 11 0x2c24550b3932c4e652464969ef4311671a08659650d1154688b5ba545ba8650d2a71989154e52924a22cf765c6494a2a20d16b7115a691a56d0d0258ad445e622b62a9289522e3a0655386d4b512b510e4488740ab6322244590f47cf6955bb0408746cfca0d0d96106b090b419d92232ca707b56aa27113b94a44c13688fc65411225527652d7e609ad1618245c5422e731f21e4fd430b33b8c8a1a77155468325196282b52c28d9d8a72d4ada5ca502fd)
(br 134
(k 7 11 0x34465ac458a4715083d6cafcad1a1c4cb5692b32e47092c25895e4a51684896c8c96a572912996cee0e0d19695facca5059c9414151d10938903292c596b52a699a762d5020bf45cfd3ba0bf45394a5a92a32d350712c5159d9971912ab791849cb75a917314e60ac1)
(br 148
(k 8 14 0x14114f0122e53ac452cf736853a3e8b9a34d297254e51a1ad4b1ce5a9113350d06918d115b25af8d115b2528717a5943345ef150da2573941d2546846a055b0923a5691f41c56d0e5a52d093144695a41d3915b43368f74ad84e2585254740f6591b495a194150d3b83cb6025889ca2422d2d5ba5450cf6459232135f50e562972d424e68d688b724e8c9531ecb15b97422ccb57961109afc96fa2321ed2b32ebf59196a5c5d43a6a342da968b8f752e86ad40ad43d99611a36c5e961ec4491acb22c9a8a7369544888b9f8b52463e4940ba8b1b5231747e966b2b88d264a5a4452d226d14b48cd4ca106b7125659163d88b9dacca727645d6f4b0b6a5ab49d8a0cfd3b2d83cceebe57c5ba5ad502fd)
(k 8 12 0x48c215357ec5c46527829ec1b49511ad19181b4d196bf62f4b1625044aa6a8d2c62e4950f45df2cb10a2328bac56a32c82a2eb53690924b15084c569a9299723080a2ca5abe4a13149602b565c5d1a2d5091198a96a494cb84c8c5450965c5d5a08932d1b0f52dfa424c12d4113194056a6d27206192a03175a92345e128d23291a2e2d4c19290f18284c94f93d9191f32545d2365ab4419962b48392bf6a681))))
(br 127
(br 123
(k 8 12 0x2b4b516b1b15a4c5295ac54a8943589511873942865b0e2a26e8acc456ca56a7f16a4a63e282b58a9394eccbaf8b5ce40daa70dac396c6c4b6731d0cb61c56a28d08ba184c96a539872d8d937658c326453ced3757d239c895a773946c9bb2e52a90992d42454e5a9b461932a98d85a9b49baa596c5053c7c859ca8645814f5d5469ac10a953ce6562532d20a4cd744c8852a4c161d245aa0c0c63d9874da7aa6a78d82d4c12c8913056227ec34296c5aa0c428853694a1628760cdd9719)
(br 98
(k 6 10 0x4b5aa4a63615d971704b98e36a712e29a65cc50ac313196a6446c46cb4b0ac65225b430dacb0a69c4da25d531b98ad430d4a29d4229d2254461a844fa4652fd)
(br 88
(k 7 11 0x11b23b5124aa1a363e69682cb4568a74963a14f4b96b044ecf99289d853ab50e9b60ccc388b545d3ba19961360578baa596282accb6768d11926d82ad9291d22e9dcb4568ea2d44695aa79dc6637150e223715468a732c1975f48d67250cb8b9862364aa55491b12f614956b29)
(br 83
(k 8 12 0x2d48ea4a9cb044c525608a5c7672a90b725a1034d8dc656a0a13a931a5cb448e9739549392a49b939a5adc21d5b1960c7c1c4814656a28465a7761036d365b1954ca44e5822b4a126e4ee97310a7a9a6321d5ac1548bdcdd3b0b59c9318d8810f69560d2d6e31c2a4818d916b511b40ab421d5ac18cc5415d521ec6360838aa431b063a2a4b7304da245154949694b4ee2b3923631e4a4dd0f47c9db1ca6a5230e2b4b9c996a946d445998225c40b04b3a08969834b183372a22a25ad3697398f83d91b3b0912a69aaca773909b292a7d2d166389b52d03418a8b327f732d4b9a661ee768308dd849b9fa76970f69dcdc448f62b58e544971ed0225d521ecc336d2e52fd)
(k 8 12 0x544f2aca0b2d24445898ade5a4c636b512950aa2fd16e7e87545d0520ab53889b3f66e26ca5a829cadd2ac116e46ccb2dd8626ea0c5c56a2dfa25b4125a16e578dcc56a47d1730c4dccc5b92d2ba66b5116618c34d88b47d6e9560845aea8dab452d44459c42bf255987946ca5a2d5a812768d916a10a1544c243d4b45865cc48161aa44da9652e62494cb2862b33b92997319694b1c415271a5a051607154a964ed07318dad4ff15)))))
(br 139
(br 138
(br 99
(k 6 11 0x1b49323ead13b24a6b46e5a2163a56aa48e94e2bd129b1314a46712661cb4af129adc260e5445894f2d2be4a1aca78da3429c93a0860d0676405419b840abe52fd)
(br 141
(k 7 13 0x8d3f44d91a405297ea245491ab1061a2cbe5797e2248b15258a0d3ec50c52c67e57845aa2488cac50a99bbf53e6b08d31452e3a4688d61bf67e2352357a9ca898a315514f8890a1469b56e344b1564369a2c5109368beb75a850cc50149450a145ee020c3809a3374a4db4d296a4a521c47da16631d23a28551a6ab4a587329e499886d68cb55204fd366f010c3a5ca5fa7f)
(k 8 13 0x21442a34ad2668fd341cd5a0b19f9cc3ecb340abd1b250d1a0a6650443d4b46c0502fd11a10341568a09f2ad202a894a2bdf28d92831a6cfb0c661b2c848b76085096280a12a9468f9369944695a448da2b58281a690108a194b2688c140d05fb372d62c6b64de962a551658af1fc589969f0fe4993eada185fa6c9fb2c2b6b615a93a1bee0e16240ab45f93e3f8592055e8d92836952710e20aefb509642b8bf319869b16e498ae61d2c57937458af4d9f616a7fa5a05fb29)))
(br 128
(k 8 12 0x102cb46c46d866529c29e9a929259ba3614f1b1b4b324af9a2a3460c6b1fca78d8a7d2d8f1d11b0a6c6d525f236b34686ad744f986498a9b694f4d36c242bd1b23659d1509125a2a536d4692914b3293f52d4f1b8ead48c8d59a82ea9e9a60c4ab1c13d12d529e3ac10ca5786b24c8da7d7e5384696b4152e0e46c8535446abc8e91ab5448c72d54110294a368d2369f05db694b4ee82d55986193f35d6ccb1874b1065fa960da549ae6e651126194b35b1c4f9491b5353587f2969aa2d86d526f1b5291b31c4753544b5582fd)
(br 98
(k 7 11 0x36d0c51662a8d3436bf42d49fa18af15248a7d965452d3eca8922cb8391d1229f0da50b0c1b5424895dfb290688dab52a448cb66217c6d8489689f54cc4838ad36c26a211a36a9c2d4fd329fc5492d369fa570a93f4ca48a7e531b0da2c61210b5147c529fc48d426897c9f548a1345fa065cfcdb090da13e6d7eca522d5)
(k 8 13 0x10f32c8ca6efd20e26d8243caf0ad40a7d96292296332d42441936c16aac42d50952e9a2a4b592844a2d827e81b54ba8aa444ad4598a5d34da26d4b83c248e84494e8b26d5ac11829bbf50215282cb509153253f41f283cb51a54a3254489305fb4b0fd44a6d8e232c13f425ac14dac5ab1f107a094e525620da59a342c6366acb52214e5f11a56acc539b61209f35d6c496474b23a4fbec4b54ab111b3688e95a7348ccb2fa9d52236409194388d27f1d5ba9c4954a29ab744ac56a52c224bfad889a5907294897da4c469861f66d1967da051259a9dfb29))))
(br 145
(br 123
(k 8 12 0x1528cd342128c9b69a0a9a6a6b094655b370f61b49da34ada283458a7b2132b09327e4e2b5522a49f62bee6e25a54a543ed2b8492b8fa34509352a502ad94ce4424a92d45a859e9afb84a344ae125aab52d94c1c9b95b29cb596a02098d9e9ac5689152157e153312445ac0424f014dccb3b4fc6c284d124672264c311f5258ad19691d0bf36cd5824e529548a09225f1d423468b14adad9ec588da5f93e344befb15a62cae12d5)
(br 96
(k 7 11 0x43486c3c4395e434d54fac4464b726eba5686b15a9b9b89b2dc5bc245bc661a16e952c49ca32896ac7c8c95213ea956856c66361522556f4d17b55d2b41276a08a724e9b1986c541b69a5345ba4f1d4b6362334d13b6186d4cc75ab01)
(br 90
(k 8 13 0x4a64a5bc245ba331b25a5bd0446c4a56f1f96a24a6a76829413462a49d594b6521154a67e8fc6487a3ea94391b43c54a5b2915284a5b1f5ba9c3183cc35094b50e2353729b0d1522a6331b8a84569ab7103258f89fd64a91a24646893f5f13eb7ac9534d0492de9ab0c3493a3e59d5f5054d4ee0f2d94ac482847e72634161215e8d25a54a7e52434aca5a6d0e29f13ea99890d4a49f2a56247c9cd64ada3f2d08fd350a4a51ab768b1449456d3b83cb6524641fe771d24ea7cb63701)
(br 84
(k 8 13 0x94a020c33694b378a9fcbf23e9498aa2a2a790ad8ca1a8f8ad94862b542b54e62ca6720f992a34ad27232e9a56cdc4695b291a30d8acfc9ca528086b29c619f629b199f919a79fe2b1b0ae4550147d864f9aa1159ba8b254e4286725153f4acfb92ca4d523e17ec327cd607f5fa7f0114f158dd351a1ab1f1aac51031507f2fc5fa05866a93f29569154a4bf1312c4fe7514e28b2b8fa2ab727e53a2a8f89327d8a5f86c2441e1a4563649d070a7a5c7e524a427d2268b1494ac5ab2d)
(k 8 12 0x2c492c7d2905736a1ac518ad5089137373563e234d5948a729a8eb458b3914d6890d18ad5998588c568b563e29e020daa711b2b8d16aa46532d2520db29568136578f8b324e6d94a354e4b50d21a68b548d5886a9b48da5a36a36021aaf91224697c949018d92d9c8b1404d16a9ec6591b3aa0a272912368d2b652245aa6d62c24103254695a24a5b9f653a04d1a683ed028d2b47510256c9428501368c50dab768853c6468add034d9b8849a2b78685354f198d8b749429d22494ad30c6492a333707d9b4813467207b40a34ad92d7e5315)))))
(br 97
(br 130
(k 6 9 0x236f72c49b23ec50546731b465ee851ee1f262ab4629b63f0907b25c86cc58a43562b523216244a6c869aab723646e6e6ac663ec1)
(br 124
(k 6 9 0x23a43c60c7d5a8108fa2b4d369155692d23e6d0818aa3ead60cdc4b4498eac18fb54448a4a6f154061e56c9b1399689b60d2e3ec7)
(br 142
(k 8 13 0x2548d2145ba2443d527eb1c7bc6ca7a56998b19f93931c62912d58f98ca79153de7e4ce1e1829cc3444b563e87044b563e27260cd460c65ee3f51b8087bc6c80b558a991390b7a5cb4fd8f8a916ab714a4b96ac514a5ac645094e2858afd9fca45496a7e8d5608929fb291fa21d831fa584d404c51017ea6414a7f3155241c83a3e6d7eca57e21c465323050f1f3161f5317559d261aafb1f69fa787eca4c52534b081948c1869aa979f90121a32b157e29cc51fb15878a7a5c3553efb1513150a8a91b20552bf7bcec4e4224b16384a9e4896ad44588896acb44a8c712ad544962c18f93919c286732d3062a142525a2d56286ab2c25b5ba08869ab5b9cc7c609973320e6a84295260b54c79ccedee4ec9caa296c7c3f8a4cb526588a9284b13458b3f054c1e7665bde535f)
(k 5 7 0x36c24314369fc3f92e254db1f68aa450a024063efd))))
(br 91
(k 7 12 0x8968bf468a62b50a79dc549f9aa8da7701099a58a0a72b52825ab061a345ab1f10110f95c569a454b13166e404c521ea61a21b4c584c7daaf9212236895a8b50c16ac248ca6a96a1a25b096adae3f0502ca346d2024994e817e8932c49fa3ea71264fd1f53a555215e1a2c52c67e572969d8fbaf9fc4b47ed2e7ea72be15e7b2625fa5c7d6a14e58858cb53944ad60a21a68a446d2a47dbf5ab29)
(k 8 15 0x106424b5ad9ec92c6c49562cb26e4197e8b062962b5949013dcc54c8cbaf8609295ac044cb149296ab1116f74188098a991294998a60a2d7f1d2125a8b5183090ad58c948b0b14197f1b8f91b15a8b2d422d5b097b848c24b562c14305058692556c7bcad191a30d3edaaa78d521a929aab122a7b8a93f61a6aab4fe1aac50c14098e6abe50587835442ce63af74544561a475016ab057e1a25a962498992d5ee1fab553a0a7c9013ddab3f15a2b48094f1b435524549fabf294056a3ec2b4b540d7dee14e7dab420652b5829f240456bddaa7f1aa3f4c13e54e1023458ef98aa030f4385aac45f9628d9f315404454b50e2c11f6a98ebdc3157e5884e5f6a913154a02b57b860cddf23060a650ad589ee0ada8982b10c12a63af77db1c48854ca56220a912c58a2331d3f60215260c34968fb548993ed831d7bb553f3b)))))))
(br 96
(br 123
(br 133
(k 7 11 0x19e31cb5186a59b9490cbaf97b5133e66264bd26e8d9d4cf9ac6431ccf8c857cdc57b1d7a13f578e84fd5e1b4112a56a862d44b93ec30bf2d6ba998dcc44f8a1b4853a54831aa9315e4f94e8913f573687faf4cf1aaa14ee662770d15e4f93749af5220852548961a7c34d3e7fa9c4eca14f8bd1f55e5fa4d8f39)
(k 8 14 0x57c3495b5495b1cfb0c735656354f68d86398c6aa4cd37d8fba9a7c2730d3545f952c74988110653926c769cec5a86d2d61a6a98e135b59ac8c9a67b8f819d57af9accb999358d91b204d52be63053abe4fb1cd627df6a914e868a724d8ed39db0c1b53349996cf04490d48c9c63c743ed3e61c6e72197530d361c7c2558f1d1a651ccf93c36622bcc72364fd3950d1b7da7c65b3c2158ec38cc14499a624ca97d8af3d827eae6b13efb23e2053e3ed5e7b9b927464a91273dabcbf8d86d27caf17e509873523aa96ac8c2628db0ccb5484cd24a712e25cf64e636c31662d49153b2e3216c265664b9ac2d53e2d48ea65667b32da6ff))
(br 88
(br 99
(k 7 10 0x21a2a63a9f22e7f82a52e6f06f4a9ee16b3092c2d1726854a0c898e93b42c7129d4a2a4939bd0545c224ce27ce61be3a86c2d2a4ed171171ce4a1cc8b91e870b3ea4c4d50b2554e4384a912852948ca167d499050a58c9531d07554bfc1d5fe8faae8dc2d2ec3)
(br 134
(k 7 13 0x1367d15732d0e6789719e773343c3ea441f51f4569ab521e42e6612293a175d528999334164e67a9c4156e54becc34a8cb2472726ca399eb713f0b5acc447d3348cff196cf16aab9ff158c91f2af3343d3b09f2bcbf43cc62d50f43c8c47e5a4eeaeff4d895122969f48a99eb55b83199f5785d043199e21c49a8f4d33ece1227d0ce952d56f09)
(br 106
(k 7 11 0x59926245334d89990948a6e2e12623e9f96d3616e6b0113642d2309ae9f44d9170b7b4d04fb2d89387880895a0a4c499194ed3e4a952b3063a1a321bc7d256029b99c741c61225522878a925485952b30ba4aa6e672d)
(k 8 12 0x196b52322469143e6a24c8b99e91929092131713587a66f9a69f4499368789332c37a6e66ad12a32e6614e57a4c9b878a727d6b1d1f68b9f227c9122e85a548ba16b5968a916a45d22246af19e9a8106316f4d919253ec99b2e2e57d2d2be16733e84999c141afc2d172fc85a7e667356cdc56a3a1f4ad2769ac2d05246829f71d11d4b55242d3f2fc85c7d2a0af2d0fb428fb4ac74ad4fda4b64b48ba167d4884a9bc1f5224babc45c82cb44ac75369f5ac6c16a99c95574a94e12aa94b8549347d12ead1525ba55660cf85952a70854b4b69f6583bad45a873a98ee950c343c33ccd2a5ac749da3255d0f2d47ccce3a24a8dc5c5aa668728e99cee5a7d28227643a5c679983d90e9787ab536ff))))
(br 130
(br 103
(k 6 9 0x2d49cabe24d5ebd0f68789f2bd96ad16a29e325951d5b88922c9565bfc089254a545d5c22d12b59885ac9cb71165ba4f4714f45c2e730d)
(k 8 16 0x43c6d0bd48a1f5343412a61adcdad5095a6a2e6191d134a52f64ac724a9a8c79692d8487fadcd30969eea727988409347549c5a8c7ab9863209fa9a04ff0d624cc34d84da94ad254f6c746ea2a721a16e2d5375750dfe8d9aa434ff46cd508b36d4632890da04c6a64d57af44e61ead4086d2461a4750d21e9513959883579b5aa4e421495268852563a294952857b2563931049b1e1f3925a296c798886d1d3755c49b1c3e68eaf53c408811ed8f0f9c93447cda4e61e08b329866d9b88c9b63623a1272736a54408daad2f58f5121a2061e15a46d4a8b204da103395a9391ec931262b53681639854e23663cd48d887acdaa284af2cca763cb48791b3689525d8ead3a81b66a9bd75514c44dc48aaf0d4f90d4dc53a455e434d50c6a11aa1b61a356ae48a2e9e2050d2bd6a4dcd587ce5130b))
(br 95
(k 7 12 0x378c6579525b95a7ea2c534fd8ba16237172dc6aa5a7ec2d1627c4dc8c429170b35c045b9f226e46136c78b88bb1c4ec998eb560235442b1c3f61a139434c27d1d58f4121a0fd17638996a8d53aa46162b4fd4343f62e85b1e2a9310d49886add16cf)
(br 74
(br 103
(k 4 5 0x21e9310b53b2c85c348594b5b996ff)
(br 128
(k 7 10 0x4552513e3d9372316e4dc5c96c2c1a69f9189f29cbd17b254b6162d45a95c4f9ac34e9e9fa4ea78ec6c4f8d321c99d7d8646c4fa6e2e4b459a5a7545cbd85b1c2deba43c6b1b66a26c9ab0c9304f47d36b32de3ad5)
(k 8 13 0x2468b9970f27c4dbfc30d5222d6e4d9a61fe5ba2c8db4caba364c49a9ba98d50bd57ea28bb1d2614e59cd46191687a6cd3116b74488ec3433b541ed868bb1c5ba468b8b71414c49aa8a6cd3a9a9c22c63a470f4d9a645c3d916ff21e45c756e89a5c7c91a2e8698e1178ecc53915d1f4cdfe4986996eff3b84fb1cf948c8d98f177dc54269325e86d31d0f499172f41bd52a7a8887aaea713b5396e6f18e9f448931fe1ccdea712641916b73a86ac7cc71ab0f0a7c34d5b489f3fe66506ae3fcd58790f282566725054b5665aff5aa241665bbfd1f18e6ac3e5a116ff0d596c3ece2ccc72de9675258448ea22493af9bc31e8298c3e4f0b)))
(br 67
(k 8 12 0x54c4e4b78ec34c716e7cb54389fa2f4b54d87ea6d6e891366189b5a95a31d271523e46cc2a995346e2e22447e726146c2063f538e85b32c8c88ad05fa5ba2dfea70fd48c6992d4edfa1a6277697ea9e7f1d8d85ab0cf9087a2537176384dacdab010b71facb7fb3c1853e8790fa99fe54c7cb1c7cb5445a361fa8b7f88ba988146c459faff30a9c538e22f4b54d96e45c9bbfdfa898f82d53f234747c84d9fa618bb1c6596a53bfe2a45c2f4a58ca4af916a13f257e88ca7e4616aa7cc53f8ec6c2d58630df246c2d4bd43d129b8bb1c928b78eb560232c5396e2d4fd65bfd9f59)
(k 8 13 0x34dfe61a5c37a6c5ea1a21b4d26463af4868a96ac8d171172f552f98fa4c2a7393f57a9d86d20426672a961861aa4d391a2e4555119661aa4fd7fa9c4ca76136c73558624df20af8eb56462a4a70d537a6c63a4e2f0113208b4bab40df1b4b9224caccea0ea5ea5c2d4de9b448c71aa1f4bd2258f0f0d5599bc6aa1a368fa26c7d4ca2e18f395eabd2647c63c3cff10d31c8137863c761e22c7b7fced1725a7ea1a36a643d90f4988b1ec8fa1e939c87b24cc754e82bd53c2c22dfecf)))))))
(br 90
(br 88
(k 8 13 0x954bb0c94850ce254ca53e23a1ee5254838ca58a976184fa1b2323e5793e48cc305d3f8e75f4aca454a1a436468b9230ff5f30c9510e4b4dea92769f949c537070fe6782065291578174a6944893f88f9fe5b236849fcf6956190f02bc954d94a1b3f3fc3fcfa4349fbfc20d2a468e31b8a96c24749434ee68abc0a32341c914f87b23489689cd36b7043c8d171bc85a4694894a7f23929fc8b94585c3c4fd2da08a54fc549e66207bb0926524fc94a54a992bfd3611a39b3c7fa4e1ee161cd9e95246a95391b4253f1fe10e7e9b25a94a9a46aa43fd3f98a124fc1447b2dbfc8d886c8e7e1765a1c6127f9487b0ff9f891cfd2d949fd9e955b82dd234d9232914d4d94d48c344492345c98a325361253652cf48a055ecb)
(br 123
(k 8 13 0x2ccc798c2c0714545f4fa2cb340ca422e522cc8b98bfc4f880a0a9f1293444ccc55e4a44c95b314fc2c4194eff4590524e8c95b29232ff09f939018cc8c68a630b5992910b4a88aaa55a4489727d8b310c58ec05871b1a634cc59891b31e0230d1b918cf0e29f07f918959ed9eb31f64067610e4f9ad52c334e53072be435299f931829274742be7b93899246321ed6b46850cee49d1699244815789fa66939c4814bca59e25c2052e3f99f67062cc4a1ca55e2bc94a5d9e498588125a911228b10248ca42872d4ad665354f410a1a168334d662a71942cc553cc5fecb)
(br 130
(k 8 11 0x61c6c98adc94838ca53608194a7da63fd96224614253113f3d8898e8710e691116814fca56ea71664b92243529988b76889ccc46892998adc4b9294a902cb5385a662b7262cb1a31b0a2c3cb74366232cb740ce5130b10b4a8496522252953a2d6e49d2910d4a8ff4489524e849c6533111249c952169794a0596cf13e25c61a2c13e619c61a3fe873108b4fa055a2649f0989fd32c30e24e5024888129cda448a767a2c489a29b5b899252970ee458f24483c9170d4ccc433d4e4ba0596c5)
(br 74
(br 103
(k 6 10 0x85acc42e6240ab407fafca5670710b1a2a0a62ff106b99f6a5ca516b72c248ca588b5bbfd0b9896528a4752d7fa2442e1a50dff15a08710e648cfe49d4e1fd6e4592742d2f6723a8babe5bd2e52cb)
(k 8 13 0x4d1965bcc4d11965b92e599432971b989a329061c6cb711aff20e5696f172530b9895718e7fa974322f071fe234bd85b2c1ece234d02b7a08b768c5445e0e45cff658ff30cd31a741568a0c8d174a4a086d1dc8d98bfd6e26c50cd37fa2d59129458a09a28bacade3e2cd391a31b14187b2c409fe47cff9496b4a66268ade168907b50616098a52c7289ec4a50b98c6d366982896c4490b3fe2a4753f47cff94a2c2da3a8585b94b4d6e1418ac8c46e2b1714b98bfca0c2c21d1723ab79f9ff2965a9c30c9b918c33d96622e4393f1d1666193e26cc33fa663646c4dc5c8d98f1d07b59987298387f0fe85b4c9fa2c8ea52116a72467f8dd656f01))
(br 67
(k 8 13 0x429177e996b32623ece268a6c3fe6240ab47e95a6596e2de3e89094903194595245c3dbfdfa23a11a8b7fc543fd16205fa69ca56e27f2308eca67f170da3f652ff65a9c31dfa8387f8d99622afd32d86286fd07f7ec6d070fd26c9ecb8b907252cb46e470111950cad16612ebd3dbf409f3f5e902cb0cb4c832a2d4eb79484554eb72324b56e45516cb7fb3c1fa714d9961a2fd2dccb448ff0d17f9ec474ff8a868a343448145a7e69c7652b708c9a73f9188c9fb3f8b846cc440ca5fecb5388ba32475a71b1362048ec6d4eb714f14e949198dcfe460df6f13d3f8bb2c94a668d8b79f8cb136659e49ba2c1fe969bc6e2efd8087f8974044fa0652fd040ca5164cadc25a84c364622d2d26240cfe520c28d2dc5867ea77fb2d9f59)
(k 7 10 0x117196ff15a65b0c3f4cb5287b1bd368913232c9b8b89b32c3fa65870104c89965cc5fe45d5e262992029b61b14579360de3facc61957378f69b7e89b568434fe9b2bc37acd330b0de568a0a031728298a52ff658ff42cf6a704a4f6fd5383dbf56648c98bfc4097aafa86292a77eca596cf))))))
(br 84
(br 123
(br 106
(k 6 12 0x15f23048aa3332161ae5ad13ed26459964eccb27e27e0e8fd45872923a27d163451f4750b48d2612948a5cff65886a3f292a250c7424da250c8d873913e41d868584b93e3fb0e4709)
(k 8 13 0x2cc8e8da6388d23afb3fb0c3fd1642d6610a7f23a6d61861a9c98bfc7f9866d10b59a465a9906d8ea464acfb081b2c2e6e42e1a23a931a639a7c49a2a59c2c8690b9ba3ec39489f2768584fc2d298ab0c85acd8e09733a2c43acc948d62525f19d16c37f91522a932cc42d6645516ffa18ff1fc7facc4a62a0e69f21cda3fc3ee626d2a298a531510e94accfe27c8763b0e36ad1322a69da7c28f2954cfe937d86b05fcecd624df66d035ab53ec76185ec248ebec358c37dca461c6e47070979f8de57c4bcfcfe15f4b9bc5994f30d2e7f2664cd2e4a44dd4e8498d22475091232d4cabe160ae9908acdc9b9fd16c308d8a9224dc9b98c6f36a9dfecb))
(br 88
(br 101
(k 8 12 0x22eaf0fa539bc29af94a4fab70a8bec4b5f2c3424618c34b4a3293f849e52619fd6645c9f9ff291868ba474d53a544252543c7c94a6f8584747d31abc7c94a6f8b854e5b1725a3ec95fe25aff2042da1e7d29a25295289fd869b052c2c14a49378a73189128a49418e71757830cee53bfc7fa2e6f1865b8de730b791a1653407e24cfe4b29619fd668d2a27c83fc1daa2454a3fc7705b8b9c4929f63551b4fd338bc750a1fca53e4fa9f)
(k 8 12 0x14ac30fe04941a34de0faff0ff234750eb313e4a50d31d2624c31d0f95a5d864b44a6567d2130d4d845d23599871b09f9d986068a365a6b23afb8bb1d0b071079488d8a89490986a547ca352621a29b0d289f20b72324645509a6c34fe95235865348da5b25214919fe2467d94a1a952168d82bc6c949fe87c2ce6345091868b9a284d348b91f4fe524edff25092c8e7e8f93b7fc6cb68d59adc4753e4247dca4971a23465aa54992514b173ecd1434928a541e2e48d078492368cb5363450d1369d925256567fcb566d5))
(br 95
(k 8 13 0x2b4f915b2311b2368d4288b56c5c989a27e88156b0c2471b23b3b599162628d25586b70b330d5a1325e9378ace461ca5fa2149922a45cd152966572528b932c38d84952794a2eb3102234ca2362ac35b88b099bfd16ad0ff18e7faccc35688b25ab35bc944297a22cc356a1a2465b1b22a2450d94bf4eb0b11a5e891d348bc7496a8a998d91b10f3b48c5ea6c46b0e0e236c30d641d36459294de3717032d4d4930d4a59c2dfa12d8d9fa7f0fe8d0950fe8d8dacc599f28b5bc0442c7fa1641cfd4fa143f54a83a6536102456868d9fb0b081569fa9f4584a62a7ca2c4594d4f845a7d5a22c7f4cc6c429364bc1c80a5a9c8a11170194bf586c5)
(br 74
(br 128
(k 5 7 0xe6b323a23e3fb0d331b2362658663c1c30cb318659c8cfeb7)
(k 8 13 0x47662ad32ca59a256996c3212475297d98630da2b70599bc8db0d5a2cca8b0cd16a8989a2c34c859ca59632cb304b23662c322ad15b83fc5ba46532d1966a8974a54b56d443fd4346c46dff4b5687f0fec321a8b5b87f43c61932ff5659731344eb0b039cc55a2535128430e5285a46d16a8a8b548bb1d151f61bc3896c8fa7ed3618d368a663549b3ecfe63ca60e43c86868b550da5c7c68a1b150c3344b6247451b4688d1a28339952b34cdb4b8f8859ab091aafb091d3662c3272d13fca56e9308587d9fd871b989a22472918e30e375118e42cff2167fd2cce18ec3ab8871bc7f90e3fcdec38dcc55a09496e971f43c1a236a34fb2db0c8f91d0db1f94b4c4fd1f8d9fe0ff2305b46d2e52b30a28fa1e7fa2d6e23ac348c37a1f0b21f170512de7f2906d46bfd96a7))
(br 67
(k 8 11 0x14a3f50a56a6c7c8c205f50ab445add1ab308da6d0a56b0c919394c5518e8d57c9234745bbe62a23a61bf4ad15a3693f61adc48b56529315708d94c6d3226291d5c16d871b56887c8d1d23b1f1666191d30e3e1fc618da5b0b65f9fca4ff5ba9c408e66391748cc32663646e0e1cd3b30c8d98e30cb339c5dfb011fa11ab3236c34296e22a851fa1f71d3e60e204a13e56ebd06d94b552611a7e834cda7eca6369911612645c74f95e85b34c8b46add4f59)
(k 8 12 0x1532a7514c596c50b37e88d54d970148c6a8989a24b4fd80acd3225c8b1aa1d55a29d32b31fa3e486cc55a1a3576aa6cdf0b0d34b87f132c52162b4d532d8a6f0993558ad14d8fd46c54e62cb53bfc6294e29cc525b010ff1b4c88da722062a7f116c512345502a887fa6662a756885a2a3fe72d122e2663a94c05fa04d2b6a2389394b5a27f1a23891626c714bb15aa4c494a9c206523fd174a6a253662c522e94c0596c3081434c729929434c7b585ec2e8611f338972f4a538ca42731585b45017e923434c78387123a948c238d442be4685b45aa93))))))
(br 99
(br 126
(k 7 12 0x25c5ea4c30c93948a48bd3892945cbdadc2e8230e02a50a0a5c30d17a8a82b385ab461849a262e2b4a8a8268a34bd22e3a97b0f85894b0dfea722e2ceb214a939488d142bd14245d66a5186ad8a9172f42ce2ea580a1c4d85287f2143ca9537178080ae7119e8221602a514a495413451ab385841d42529014550b1717a25d421c480a825352c2d26bf)
(br 106
(k 7 10 0x61d44949ef4134442d2e49ac4142c334616295ee1867116661a847c9ee2bcb385912d12828b9a2b196a1442d260f98294794a16935789358a443e5261f236a4cbf3dd2242c85a55661f29b25cf75682534d3da0e9309585acd6309)
(k 8 13 0x4fc2d013dc4050b4dafc344d385abc3ddfe45446bdd8641517344449bcc385acc11b173fd0b8a89523a97618c317e344ff17232ff12f0b59ac421515588855f83ed62853e53e1e442acc42966f712e3e50ab1618bd2bc42446c5526bf08d96ac45f88d5884693e4d88d49afc7d89346ac62a858bc1c2826f1ee1625c8d21d621d44f8f6a74d8a73dc7c8952352922672277318dc2cb1618828bf3a9122fd059cc2c8b91b7f839c96161fc8761ac442d6641c448c33961bdd0a42d1714ed31a609f9cc2deec30ff42cd3378872fcb126e2e7d8989fe85bdc5254a4aac5868511727ea28d98611b1742d7e27629c9f94b0dee618a90511f82b0c4dc5c4f830c152e6183e55f054d8970ea409629559c2e12ad)))
(br 105
(br 123
(k 6 10 0xb3021d1622d2a488914cbfd66cb21242cc327e6216649c8c3f86f65c2c45b0c50909a1a7ce624c91a3ac32161867f94c544998650d3f0940861c54248c33fce5fead)
(br 130
(k 7 10 0x40ce51b85a145b8c525c7d18b3116e539b532264933157a06d4998a1c531859cc8f86d53893197312cc659b6168156c240a4d1d4f57c2cc507d4b6164fa9e3607b6892984c7c8da52a721e49d1f8d92992c2d6e91)
(k 8 12 0x3e47e8fd528c529d5ac315a4550159868c55015794e2b58649c8c2f4579662bd7b1b4c840c251b15e206ae204ff39568ad1298fa9c14f298facdfb0b08ad049b10245b0d5aff050bf57a5b8cb2dcfd538b720e3fdfa27d965b845add4e8d236869fea509f3c8fd2dccb3f8b749af62a3f49da46b308d7e90ab705b9964c9fe122654b7eaf602870ff04c934d15b93956c2c5bc050a16ea714b5bc2d2229c5ba370115a30c7b5b93e41cad256b78fca44a5664a4815696e4dd29658ad0993faf6370b849071fe42c7f5eb2c9190f4e43793f1b8583fd05fead12342d2924685a04fe236a72527fcc47da84d1369370c3344fb3fc6c688feff42ade2a95)))
(br 126
(k 6 13 0x569cc814a5265acb7459074d83993e0ad3993e712448149ca5f64063665c5c20250da52e5286ace5411ab0112745ebf2959939505298a99f0b)
(br 72
(k 8 12 0x10b145948b325a5ea4e16bf0bd85a530503edee7b918b18b859c141ed362fc3ac142b65796bdd669985c6c4a59e1ec58a6c7bc6c435264d9947b98a1ec9b84a0646204629631b8bc1c0ca89315362244187d20e52cf2c2a693720c719cb15160da330459f739369943e906810fb9cc352629a2064a7d084a0463a68811028d92a6c434ca318c528a7d40a0d62b718a8599e12442e1a6507d7c8539068d123929f59e29a7d84a05622041b4ca409610fb3986c2deecb139424369a3293e616253176290b25285a4d7e1f50d1b45465af90da86ca43444b5a24e50936a4e461b49c9f5f30b10d117493465a2bb393e9094e496939a6a2cdac58283d9f43bcb4494fa4d90d41896c5d0b16e4f90b31c8d9709588cb29a106689ed0794a4c84c8c8d92925ad1424f64a50965c2deed5)
(br 132
(br 54
(k 7 10 0x7f3146aa3422d5a265ab0b06aa2e2e41cd54991b126d585afc3d8fb1ec7da360e03d9c55a936a824ea70708d3db56461ec4087b94d0c2b4993db541d532cb85bdc4fa161c4f61ed0ba18a70f62ce17434088b040ab66e41a4d6e31485a9e360e28b1021ed2b38a4c996a8971029f2627ba659705)
(k 8 13 0x26424e7e67ab48d0ad49afc839aa65bdc0fa46a6c935b99616b4954d41cfa936aac42468ba169b1f28d6a85ec2d3233c2cccf40c2d5a7918a6788d2b616127171270b5f85b996cf828cf48c65c2dee0f93eb2d628520245d8a23459ab4bd858cb678ad0d556a4c65b3cc5828c542c569aa83a4d7e33c6ac8c265970b7b8d50d149a148d589242f6161670b33c85afc50e16f7568cf2cc7d8fb948fb1632386a4c27cb1918b12062e9b8384695b0b3143e51a56a4c8ba1641d0b49afc85bdc859074dac5aa19ead085a659ef710b48d022153eb165ccc1027b196cf5690717a469eccf4c943354cb14754d9e35647077b8839ab170b3569ab0b5f8b732cd5588cb07b4f91ad50fa5ea64868859edaa2cc28b05859eccf40ab4f210ba1a0e659aaf711b8b8d546e16bf03eb2d3e3447d49ac50a7f))
(br 138
(k 7 11 0x33d1721eb708d58b2c859293f8a0c5d0b5fab46789b8b885a1a87a9491a168b9f248d0b86a35961170b19e4948b8593e42ccf879cc42d1648d3681569e47c8cb918cb858cb2fcb18b891a16ad4085b9972307ba055a65c2c5b997179b92342c58c5c3ee46858d12c62e7f8da1445e0e5696e4359641cad32d1d2372312929d5a65c2dee20e8dc5c56c2d7e6d)
(k 8 11 0x45c91a52679ec98a829492317f0b80885c05a29912942d41868cf0de4cc2c85a2c85a6ce6ad0c5918c58b923293294359e15c4c9cd0d1b45291a5846d4cbde1626c9f58b2c469324f9263d871a892913e91bde826889327c49b4562d524a5ba0e3dcb1658b7163251ee58b2e8a48d170923f8da68c2c82cac3de4626616829ee3641424da30b314919a2f719668ac5aa3144cc2c40b3c6a98a1aa933146ad7c194d549a6616bf1021fea21026aa4cc246d120fb56a059f051261f69f8299e4cc49becd11f63da86463544c9a31b14a20532cb85bde7285))))))))))))
(br 123
(br 105
(br 127
(br 104
(k 6 10 0x1392a459850c8f368b342a962a041d0cf6b322a42c8aced0a9f5a95d45443e7a43c979f4599b6ba9921635a3d531111f4553e107155a84ca2b2f47d66fd)
(br 134
(k 8 11 0x531ed171f1866388d185172f08b528812454155bf41ed2e61b045a956cb1162d62216b297e847ad59625c9f608ab31c5e8c166a7cb32822349c9855a2735b88a2e5f0b061225290ad44cc511458244fd4498aaba0820e2afd22acb3043162b3122a568837e86165ca4ae92966953115acec548a99c9394c55a16620c4b9c6c329505fa4e44488b5296622cb34bbf444ad44b96625d5acd11622d464dd1ea9888a90b328cd64d13b9c9848fa258333)
(k 8 12 0x1ac0eb15568a30a330b0e228b0be47b2c60885888873093223a954055b3d84c95d889648523a40623334585a97c7f2ba88a2a8765885cbd230956595a42a168b10b183233a8a0c8c8787a642b494bf4c18590b22cab88cce92b30d6266169f8ad06f56942fd4585b23230499a4c2c448894c91547847cc2fd4555a8b4f89913356a2c22c99266c1a4c2d664ccad266fd5583055d54966991528aa2c45a3a8ca52b565af44554a5756a116b32d4a92ad0a0574cd668b27254a86c351845a932f29329061b08a950ce445516215152a5865acc49d93322ce2156c313b50e2a8ba4c455a0c2a5116ad16aa0a24a10a19cd6c96a521434b8c89da735d8f9c45aa0c2169dab53e30d3b51d25fa16a99a16b3216456769f28d82c7)))
(br 133
(br 99
(k 8 13 0x294b304d2250a23d533108f54861d2447cacc31522a2cd1521331468b32bb1530cbcae9522a4859c855a14ad10ab512947aa6624cd0f4bd664bd3701176b4fab45697a8f9b87b16a5689354a3e77498ac440df2f5392b256476b7414447da5e1c6569bca54a14f2f59850cdc29e6e9dd2411f499bca44f8b53451f2b15d2d4d19b9412d4d138844d7c6d53cbe2afd04a552569bd1e0fa950deab142548a937a4c24d522d4a9388a92d45acf52a8f97c1c23b5f09137cbd4e25437aa43fa841be5ea7499334ac42912531425392a214898ca575726e9d9ec8297a1ee7650cbd3e2228a9d49c9261ee22504fb8a92b0f631bee3b3b2724255a4c56a4e52f53c1451d4a548ad3d9264faf51ec1)
(br 134
(k 8 12 0x166cd2d425ca51b55d54829489aecc56a8f1661bd565a830d52970cd37aace215248aac88ad51f071295a99a9cac24554511e4fad46188f5ac1ca2a67399883ad74b5126185294fb3622ad030d062a11e4e4deab25eb3488a71222635f999bc98a2a8f5486f22a98a228f5ab2cb89a2294b341e8222d2b3441c54a22c9f2cd1b418a855a2c55d16a52eeadace2229cab14e2053eb50d64b986a510740a22ad14997a9eb394bf43f94a1bd520fe1f57aa50dea94b8631bc3191d49cdf5f2572f53825c953f98c7b598b52b4952a47b24c1b4935396b051394a9525a8a0a733b5298c3e96abd478a714e8f12f49ebe51539829455e97ca095f4154ecd1f65aaae1ec5296a832265e2c2fb17a5296b4147ced3ec1)
(br 104
(k 5 8 0x1294e52d14e2d53e454a92d6522f453ad51f1116707047cdd6a53966fd)
(br 94
(k 7 11 0x3fb04a521e2faa44ae5e3f4a940a5c4a9961168497c65aa67f4082d6be7f4be52b316622c9e292fd0b356c7145c44659fa7787aac22e6e958c12a6923f4a52a4c622a8b22a4ac24a0929455fa88ad55607d60a9452a2a06da9a4d82a91828aad5968f21242494a665e424328e699132498913e8cd2d4ca559ec2a5092d6468aa3e2226e9487195da5157e80c249bf4ad2566e730e23c8da44a3d829f)
(k 8 12 0x32c3061f3715a65ca44be221be0e0ee43d2a6f2227d65aac4c55a88a0e0db316583e8cb3698d82212aec450714a98b2d568f19a19b392735b19b31568910ad98c244c95a4c51ea9336227e8b59fa81123464da7e95a8f0cd4ccdd829f12920429e628f24d5a0dea724c538a7379268f6088f06f43e72cb0da4e4cd4ccbc2d51e2d4df0755822a60a4e5f372728386d60a764e5074c49ea3ac14ca3c4bd5b2905aa3e0e22a4e6628f25a8ea7a6f65aad5216a668949b48ad1498ad55b2f0ab0b5a8a93298abf497853a64e64bd0211da0cec994151ec14fcac3f453b2cea3d8a74f90f27d3207d5267ac112731b2c8abf432c571ecfe4fd4d022be7f057a4cbc4c94956a7e5249d3d444fd4ac93a7a1f4b5889117ed2432d113f69232c889fb493a8ee264cb53c3c53a7d56b3)))))
(br 145
(k 8 14 0x9f9a2a31029f061a8da220488a3d3e5b15a47d2f5144397a8f60a0e25eb31a2c3ad9ac18a94ab6122029911e56c2420a80b04cd4c96a3155b1826523e129f5e82fa02b50c280c244c9155aa13452124fd4b3356b295984faf4a2a52b3030a3d3e4a48151ad5a27b1662d50922a84a1ed12a546838a9a553707d4a952a76082a54e204bd4a612ad0a328a87a9d020c6398b643d52a747b05261a25a99b454a46096a68c5416739519454a55a26ebd33583094fcac3365e16a852b4808ea268ee53a661e4250f21e4de132f12d48a126684aa030f12a80a3d53079a91f1470f09ca54a987a2a334ad15aa384cbc16a84a3d2954847a6494ad4949413ac252b07958a909f88b34a9a22245614dd014795b0911e23c8988ad57aab)
(br 136
(br 157
(k 8 15 0x9faa44fd374faf44547b24c9f30e6ed10853355a608fb09f24df73f5487e9226087b5a952cb29a609f6305153ee92304a980a6e9f5e88aaf4a914e3d8a722a614fad5a28f1fa6689f474c35489f11248d044b8975499a7d0894fa1e97a3e8b0de8fad57aab0a74b8bd17a25cfaab9c844a9c57512ab036a4c9f23e7ead09e574c2a513f56e5e14e3b2ae3e977e829cf24484794a9f30d741853f275a8ad0ad4992ebd08f2456a20c8f5295a44a7d8229cab14e4fad4559261853ead6683eb042967a3ad74388c23ed8b3954c34978c38f8d18a8225871f2f85a9528f1568909f2ad6a185154588b1fc97a2586ada485a982852a2a90891525696a8fa4c566e0c1454c2b5182518757daa50609352bf441926c1061529822ad6b5d1fa468c156ce42b48d98982a911e2248d6192655c554ec7)
(br 125
(k 7 11 0xbd2a452454cfd1e24ca9a985ed2454cd442a7254d4e6e9f21a638c78793f34443b1c4563a2b6529f9bb0c5a88f18245a7e9321a94b0d522a454b0da214a4fd52935e8868855a952c08732168b3f10a10b455696b3115d7e8859ca942257a2448986b053f2f)
(k 8 13 0x61b4452652b323e978346524dcca304b547cbed69f0d1166478e241912b597856ca48761b1c1095e86531e3f534f8d12ccbd17a599cca4ca44148aaf53e8f15a4557ac797929252a911552b4456b1d868b0478b54392622a6f23d16bd10eb397b2c6184fd1e638a323ea69f038a1c9f9fab72f2522a61a2958ec34581f61ab32f421a6f23d52294434de47aa57a936584757a4fd1c17a54a95072ce1e19c4fa8d078fd4c0ee4baa4bd2cc4891242b1e3e2b654d96a9196bd31cde25cb32253f5f292292b331e0e282a4acc27cfa37916bd1162b59b0dadcbd5733)))
(br 130
(k 8 13 0x30430656ad15a658bd08ea9e730d11d9cb1d833b0b50316635395c24848859cbed5a47d3b2329c84d53930a7b5384cac465432773995bed829f0989228f27e56475311472b87823b4f98cac42c3d96264a9ad60eab0c756a0e2730d23ec760b0c13ead2ac40acc568ad61b1d0a1076397a2ac4347e7b59d3cfb48829d164c53ead2f4b3668cd0a9a056663d447d93f938c229d9b291662b58e8699b315a8ab2b42b6632b2f4c706d4c95a17acb2b426ac29940826a6522b38483dacd2d10d51ad459c25a227284a4c426569f09f958a732c7b27ea6b304fbee322048f84af452ef25a98627df6134612967da263228c9f12ac311d4a9663ed3ea79cc346194e23aa79c847ad4a74ae3284b1d832f)
(br 96
(k 7 12 0x61aa4b32f49f1f69d89f95887aa4bd2cc3d9f69fa9a0432d2b3ec24e1e80ced52101a986d54a4d7a22b2b0bda9bed3e8f0874c43ee1f39978a690f4b21efb61853aa4498a72949b5d505399dc34618f61ec2554a5094e9312f4a8a9294a14982554a4bd5293a68952850ec3a5853a4cbd95895a669f7d8a943d4110e4994e86ce425682184a715a4292b499cc5676c7)
(k 8 13 0x619570f43430d8f1510d18efb61880aa4308569862ac728298c3676a30a3549515a93f2f4b331e1e4e47d8c5aecc498ad61a31c558b514e5aa8e532b8acbc4356a21a80a1ea949886a1ea921ab54565e2a2a92d454c044be57151662a6770f55b2c32d662cd6a2d4f61f6a9498549f454a652b29286901a998a23d41087978712551f5195ad55621f534fc5ac34c761c1c25255d45419584fd4ca4aa64be56ab5983dacc2865e9715a50a4c2866e4793b80a7c3c90124d1623d6aab5e85997a5a846b0c9f5693b4ac61d6d3729d4a2d4a52f68261146558ab27d5a2564ee931553a044984f926bd106c3308c32ad4ea14058efd)))))))
(br 101
(br 84
(br 127
(k 7 12 0x26e87a64a9ad4ab26ea9a2c4dc6f3689b9fd82a70c14c9564589598c1bcda5a58353539cc25298ced6a4593b9fa0c4c8c1539314556a0c6b52642e73187cee7e1325444ccc4da15d4a60c3c3baae56a321e2d4a721e998585398cab8d80fe8531c3cab95acc2872d858fd2ae362868b8789ccdd47869371171926f1112d3fc3e7ec3)
(br 133
(k 8 16 0x304c68f12e47aac839824a62a1de72930fe5dcc147d4c6184889e9929cc3b4812299578fb4798c998914c8af7da0c4c89137a4c94aa219c4f88962c3528a89b423ce70f0c30c7638789330d5336a9c3691a91989530de4b86f558ab57ccc94a5ec383830e370f0af23ea661cdd83351474bcde1bd477d89da4efb13144676b5418a7272fb498262ab47d9c8892e83a627799933106454ef2f1fd8629c9314a60ccc999cc609267f162278a73ecb5988fb60a3c3a8993981d5335d31abea70d0c1378d54b8304dea72a69ba1e8f31887a644c4c137a3c25f31304dea721a434ea94a5ce623c7f1512465e3fa5cb49fa999bc609ab0f4984cabc84a4c3b83152e5310cdf3322a838879fb094b9cd572b0998d8998692f53e5243497a9f294b9290fe2f9274cceb0daf89926a638784f0ce5252b4bc3d56b3)
(br 97
(k 7 10 0x10d01fe7f334c61b2921e2768dc1c4bd5701102589824ee630f9a9391661dcdf332ba28e732f15d9893d316730f868994c458ca460a5243487b56633b9fc744d69e06d1f5573513baea730d9784593b8d93b6a957358789d9f70d0a31fdf72908ed44c59d93794b567f11)
(k 8 12 0x47c9c8b21a21b5f3791f332529b88f99bec2c6522c61a23446af51f3b0da4688a9cd5a22d3f54d7a4ccfb2763ad761b2f13223c7f7d9292730d0a53061a6f1825ea3e6622c4ca8d0f14645bec4e4c186cce5e1325e91e17ac137ccc5ebeea643d3f2667eca4576027ea1e8122a3692b5295321e95215823ec6f5ea3c446ba13199d7d0f9cc36771d15a36895cc61a4e509878989630d9495114e95cc452a0eb18e8afccc97bec3ed0f9a96222c36a9cfb9fcee22d512b8787dcc61a4ae124244c6762bc973ac365212e839032913347a0e4bb14a9a5616b0740d44878a9bec47b16ae8a8992d657312762a27ea94b32f6670122a59ac63a11f470ef2f25f1b11e4988f51cec0df5fb389509ea525cafc34bd3bccc13d1b97acc479222bc20e3624e666f529332be0e59d4e22ab))))
(br 94
(k 8 12 0x88a5e11261455fe85a9c44aac970615292f4322285842e520c2772547d86a5d9e09e891fa85a5d57332a280a0a46e223d92f558a5ca59e46d2b7f84890f4c9dc671fc3fa5e16b3019ea66352847666cf12b39c2d2e4cc39cbca98afd4cc70b09bce485a3273a9bfd4e585531fb0d2228ea5e1fe1623a671cc7f408613ed0986ab43f63a21a97266739790f23e16a749825c7b24e332f2be8790d4bc2c8da5e95bfd66c1)
(br 89
(k 8 14 0x21a7f085424af15ac11538d90245461868f6b58c915434af054ea31b0c30d43ad51b2f08cc461a4bc7f8d88690d8eccc3f63a8290f9aa5f1b60b0c8ca1eab25e8790943e5654d0d2127eca666204213539991595ca4469330d5792711193a2a9994b95ca4ab24e426570d5ab3c8a8b58c88b0615a9dc7f18349879193f47eb0636244853f453932c10c22a3314650ab595bfc4354a1fa7d29d1a18c1f502cf48885424911235f25c39a370f4c83ea443fa1a932be2be3a9fd060819ca2a7f87a548291b3aa5caf9064b88dcf51d87a658207f7fc3c9712eab13220c9743d02544246a2cf0ee4bc3d57490c24b8912649721c356b0b)
(br 134
(k 8 13 0x1154250e7f99ead14a355228a93233e12ab1113fdfa8ab0c84a2ab10b1264915584892efd0fd246a60ea4ccb666778595313246ccc8115399a2d9eaf0fd958cf85a3633cc233e4e18a9392eab20e528978889debe6f4bc2c4a91e45a4e475314443e902204711fa7d29d052ecf99845616952bc33cfd49d159daac1033b67877206169707ea4f3b67a2d0622c309633b11525d8a58aac8abfc4588122e76505092c656cf5188d0c2992548aa2c3890b3b90b1fb293f88d2058a9761ad4506162830b579622326111e51ac56a256935685a94a8f19e9728c4bb0c93a3a28c6d454fd52897a4e7b4ad1556a4cee4f4b11114ed264ccb567c9c9e8a999c478fe8aa4e622c515a084798c8330c338fe939dc2d2ac1)
(k 6 9 0x2451542493a16ab2c42aeab8590b22a87d0cc611549e62476a2cf51ad443d26678cf8e90f475fe16250d6a5398c1f54e73036a3c7f9b8de87a4e16c1)))))
(br 97
(br 99
(br 133
(k 8 13 0x25b2f24c5aa7c5294223449a954e24c53926a538bf4295164f5564c5154f8b327252849a544fd262b3b089ae9662769bd262aab888a113538a94a4acdfa24c55cbc16cab44a7e0e851fe254fe16a9ca24444de41cee9555898cbc186924651152a630f2524e662ff4591b03c90b6d253579cc1c7fcc53e0da2355331538a1cc445cdc97a629baac3089f1fc8b88cec2548d98c344a95622454a354e2551651cafd0c4a4be45cdd3b4fd262aad1520549be0e9510a895588da344a91a6d2254e1263fcec549164289ca1512ab1fa255532952b5455c37c6c358e72f0639da254e276ad07f56a141fc8a9ae7682a5431a253e0afc1e3a8acec7541526c1)
(br 141
(k 8 14 0x1829f22a6a87dc748a9358242a54ad966a520aad0ff4450a4462a8d056ce456a7aaea9a8545622214969d54d4a5ff4305298488a267210f31c742948531c450560cd45344194da4bfd05428429497fd3442c1583190c14f9461824a62b49568714054a10a4a5164390661508832528aa354efd14e3790e3050694859a1c6a9828309542ac4304de3053ea71015462a3f6a69d8ad106c14f9fe3a14e8d2149b9f67f1664aa1c36858a15662ba858a86d2149560a0e2211aa728c9f2ac6a87542a0dfea9)
(k 8 14 0xb5272c121408760c063aa908794aa96a8ff0fe5348754c75834b14a519296a91d3fc43c452956a2c4450a0a588a16324e507036d44b142c442226b4a90741b5552ab094984c10d14c652a986a1e20e60cd60a086d7d0f9c9392931556841a931515a51ce60e8d1398393960cd4455315690f6a824ca728e730f4558215a9f28cab83aa441ec21066129d4241e52a0845ab483a054130692fd8e88e96c8343c87ab4ab10a2144ad7686b510a3fb0420d0f0ad28ca787d251b1515a5594e41841c545390741978a4ab446a9e1efd01c53f074bd069b8a724c8aa1e1e14a83a2a952c556a988cec46a3213f54c45151159d88aa7e7f07948a928d4f115afa7c9ca2b3707ea1e96224a71fa8711a525fa21d52a39dc3e3afb)))
(br 84
(br 134
(k 8 13 0x4c4b3077979fec123a21e235b0d19791d4a5aa4de228b14628cfd7f9294c5aa59c8b88aac43cad28d079898228d313067218b3918a96cc43465a7eca5aa253394de233b0519313061f398e83f946d52723f4a39fc1e5228c689b49cc1cae83ba8e72a51463f4555497ecee233f0a39d90f28cfd4cb065efb10f988c53041c46d5281c58b5d26cc63a07f316d27e93c468b5276fd4193b3f8a52cd1665043b16d24f52f4edfaa788c6c4cd264b86d2d53e4a507252b34555a20e1fd4b3920e2d47f8dcc41fe36d12924ceba117699cc45321ff6914e20d2e45ccc4a67296a367f6a838ca4d1445fa4e43e90646cfe992667e8fe4fced830b)
(br 104
(k 7 12 0x42c85a2a534cb1125a1f71142d323ed472912e0cb314545f93f232ba8ac450a31453cf487a164f6235d07f29e172d4c84de9a6d2344fc8d462cd1518a59a2b117ec6ca6a2a8890f2171113121f3daec6d324448ace5faff11b43d2922285a1f3912e83c251a48d2912384d343fd0b0973ac8e6288d74da41c91a770f2ae53c2e5a42d1f10653c6c4bc45fad5)
(br 159
(k 6 9 0x88bfc2055a43cff60c8c43daa43dfe29a7fcdd2988a2c2b4fd4450794898c3dab3b13784a3248e224450722283a2aad2224695aa33f652253230c59d90e4f4fd94c45aafb)
(br 154
(br 106
(k 7 11 0x60a470b12a4ed233054f0f2361fe1613dae8fba8a541b6bac509a46cc6a787cc4264ab91c24574fd4f6361831b20efb4387f26e7da7c9bc7c428633f8a5458c13f50f0f9d8428dac555c443691b42d2e4450b52a462a26d3f44fcce0f29)
(k 8 12 0x2ccc12ae879f70721260a0e7dc8c96a128794648d5a8881b53e31c2d833707dc24abc2d5a15b0b3ee2228c96c2c51bee0e14a2fd6683c2dfb292624b602295392129cc8d462cc51a946d8887da1618a94d5e466d2761ce470f019d7f294064688ccc1024f90f3b8e8bf27e46a38391120e29667017eaac27c27d471d13f2983829ca5aecc41b4c129e9213cb32946398c761e08336a7c4c4da878b33fa14ae929968da4086d98a644f91659ab427d4a12f0f31b061606d62d341fc712154a21e8559d444293d368b12aa429fca73e95ac11061f64d12e529c4429328321e953f87d5887d53d762227d070b3a49063895b1674920cc211ab353c45fb1b))
(k 7 12 0x222ab3fc948c17f90f55c8c4c95a609fa3f488a643fab44bb05fe3f4458fe5fab6530b0da5a8fe42d2f879fa1d48710a8d2645690a8b11681162abab85690a7f8a8c12654e2c4c10be2b8fead0be3fa15ff1b)))))
(br 96
(k 8 11 0x8eb54354da5694323102444aba0e51c75ab3b0ad9bc2c224831aaa7106a5368874155a7ec6c8e8409fe460a78cc8dfe3f44bd2339d243f87d3f52eff8584bbfd5110f4cc2c9c8fa56c644c89997bf45684f9cc97859553f854d2b0f319fb358dacca5a762de4bc445292a2cc6344ce6360fa82c6c1dc9f97bee323fc25cfa46cfb4cc45fa16a9713231a9c2c4a72789e9aa9731a544992e099979f4be46cfeb306d2f8a59da7e170d)
(k 8 14 0x1aa8d9fe284569842ae2250a248385f88b148d956719ca143547b3ecab91c25151f62b4a129e36fd2121c456a044b95a468506766152c45fb0d1058d9aa14d2358b110d58783fc6e0b2d429054a46295b46c8c94894a3646fb8488d843cdd1b91b162a21a276a713b53a85aa8dc45fad114356a0e888817e94b09f8ac6c7e87f918fd2652985a04878ad10b11859faaba491909f22d5a25c614cb14455164cc2c859058cc6c5058a1dc6f14138a5c4c8e29f85c1c2ccc24b81c6668da5d8a1335d1413fd329785c4406141ca50212e4c8e30ba08599844cca0cecc29788bf61ab5))))
(br 125
(br 81
(br 145
(k 7 11 0x1431454e60a8aa128c9373558a08d48ce49486d6a83557e8d2fc266a9f2322c31d27e72252ad849394be562b44f6233715b2915a574ad84b567ea916a548b549c8d9aac52e8bf1ab272a45f90ec536806ad9e22855fce46aa8a2725f948b1a6c251ad1)
(k 8 13 0x4345fa1e4f883aa53986854ccd8f1d044bf4a9638a514b354366711131295520c19cc9e0a13ec70d18a8ab0a54fdaa870b22f94a9f54ca6221079aa9213152b552b43907262a54ad56a91821263190f074c4c19cc3454852aa50ec71112a30754927609497e8448c2c79c8a8ca56f16f7e952c78aa7e3b3b1563f4a710e3dcfc9aa4e950b5126c12a8ab18293388d57e88921c7b629dc7e8fd48a12112ab156c59c87b30a2e1a214b1162930b588a72429eda223a8697c36cfc8e8bf0711ea512b1330d6ab048ea1a6a86acfcda257294360e23cd552a1c9592b8391109a2cc3498a732b52aad52474848fd88b44216722b46d849fb3524e1272738909469fa2450962c341b6127e888a12fd60b54444988d629d44da1ad4a06588ced82244651825456262c745898ad52faa53f2f))
(br 73
(br 84
(k 8 14 0x12f5397a8aab44a62afd0bd559fa4e61a5250d8a8ad15a732a6a4bf4585fb3394c1ca9a5622b314e61ac110f2965e7e82a35397af49cc35823f42f6a6af262a88a17ea1eab83c74267094659a4248ca135323284d844fe6e14e6d4551f3927e2851542e73295690917a8127e5ea3d8215eab04fab6732983c8c7e8d14fe6e4c51530415a9f9fc8c5e9fa4d453cfd5b293985ea7c5395119a839825292341ce3335ed4c5e81b6c2586a73353cfd1e30423d4a27e0e27ca72f5833317a4cd4f3f8692329452a2a24497cce0e6f20ea4907a9c3c42abc21b0748ca52f6a68f55c448e9234cd7188a7622c52cce5223c878de47cc448a729886f43c8f88a9425f33378fd47a1f07559110db3148c43511474da3ab054ed5)
(k 8 13 0x212ad09194bf42b61229b110e248ca4cf7ecd427e0e8490b8a839aa68122b0b0e7117ec34888472228d84907287118a883c2ccf54c679cc95c55fabd2128a8859fc84a2a7183885c5622455117eb44425aa0ff0b56845abc8593106d38b3e5ead3f42acb198b54569629f8ad67c461a425193f406d97a9e7e67a2a14f3f11e57d4e47115eb3407f82ab4e66a87f0fe8f12782882a7e16733552a21e97a9c9592347519a9abc88a161b63214ecd1535399cc645454cce334db1938a3c8ca3aa490b15e4fc8e8a475094466e4747ec4497a8a1c66719a99cd7a4e53b4741cd3f2f1398e8611cccd8887727cbd24430c3c879b4cd97c643342f4e666cbe22fd1154a88f4bd4e13982d4c4aea6bd5788aa665b12a734fc2e1ac1))
(br 85
(br 99
(k 7 14 0x95c2c3d81112866f1d42a25fa475aa8389ac3c5488942a7e361aa7ea24889ab3141ce7531aa7e89f8384f8cd464fd2a55f538da0c42d5a2a48910a54a962229452c2c4a94aa96a835652a913994c2e0f33)
(k 8 13 0x4650b3148ea46214e6710e6fd1394893942841a24cf7ecd4368990daa57e8939f48348c344462a1c5222049104890ce2891cdfabd20e7ea4631883c2c634a90708ad4512fd24644a2b115e91106741c9d1586ad4918cf85818d2353222123118584898daa6d0834c92242d2b07454445322230b4ab3e1a54d152670707b8891918d1f235eb342ba66cd6220c62530d99a3daa21aaeb54ea3f5118a9394a48c8d594a448d9330db0d43dab31095a990e4591e2166a9bcbf23c19d1b3797e47d4cc61b43ad743abf43ac3507115288d8912d529272a89631d46d0646ca896262c752912a27ce32b39d4c8581d692fd356522f45b4de4786521b6d2f4ee4fcbe2333838af27c9aa3a8da228527a8e99a9913536a3a5ea766689ab35628f06d3b93e47b5646a9))
(br 65
(k 8 13 0x8747ad44be16c125e4561623cd591982a920e9188398254cf70b868fd0c542cfda99eda230486a227eb459eaf1451b4f65151b236d1428436530b253531a24090acf7e83fa94d56088da2a94c1c2865d8a91b42c4445622fd10b889fa60867c45073f4c13087d939298ac356a41ca521ac110a528a56a90d609fc4291e435822bb114750d6a9b44744cca60e10a4c9942f9168f88ad40fe3558b1152a0e23c9da162a29582fd54a7c5895250c5a9522a5aa60ccc6095d8ac6c9485d16a6d234fd252a98893341c609fa54c6e3b5311141d52152c141e3a8aced3ec7)
(k 8 13 0xd51cd332fc354fd5295ac72bc548e63d933262a69cd5f2f1fa6a85396a5498e224467697909465154142d4f63988aaf462aa4b531c4488cec8ca232fa193907b1b6230922218d1252a7efd27206d56c461226f1126f1d7eb1c4450ab50632f62252aa6a69f15e4f9113566252a2a2fc52b1c4f97e53bf454b54c62bca727c5794e8918e4a94ea59983355e2256a5483db1d2b56cc43f58ea52562b58e5e8a4bf4ad94c56870b08ea52429298abf421687115a87309b8e2d1a1c449989bc4529a1bf55ecf)))))
(br 89
(br 133
(br 96
(k 8 12 0x126750631fd2ebd20c88a321fea0d24498c70daf8579493fa4486a4c21a93a4a5c4b90d24d41247113fa557a7d0c67e97a10f4ad4d022558f09292134f6418639ec43cc67f4a84488dd2502634b895107514fad45797e43ca4bf4be4f831cf4184bebd24efd0da3e97a20dfa73a284189f4acd4184f63985f1d4af498d82fcac184891ee1e3ad25fe17e950939e8a090d4b268c25f86a648d95729f1b11b919ed5e87873087af55740d4c2bc5f93c34c7af90d23686abc7331c19a2fd7d4b8690563a4e5e0fa3aa5c7316131e664c5398d98c48d2a4c9edfe08986b342f5422b27366c8d3ea7)
(br 86
(k 7 11 0x26416250cae530931c3f488a62a94c843ea68131e1231c992d49b5b040d447ec44fa20516222fd4c98e4cc9724c2fe528b10f49888bf4ae9954840d4452d1b50e2a31d151ec9b3115663c456b4919a548cd2a4a2889321532907b87b1e120cf27c7f3c87b206533119aa8a4631cab87c456a95)
(br 76
(k 8 13 0x46d0b390d18dcb50923686bf411b428e70f9ca5a1027543dfb4907939a522461a51509888215a32d2924b5a2918d8a0cac94a37431274ae8a86a375b08543529a09a3497e97c24d222532f848a4ca50d46dfaa72568e852cd12f9b61a23516849111a217f0d2acff88ccc8894929da26dae8ff0c23a89a0fb4994a44268a794b465a3fc23a97d75ff110abae8d196c6e1e2ca84a520ab15e527d21692911271570fa4c449ca92d17eaa48890da0a622230fa492f28633b3d0621aaea0e8dcc433d049390a54c452ab5)
(k 8 14 0x8348b4468b1ccd236256962558eb522a4a4ab84853a3484a558e10f4ab1d6a2124597c5aa0c0fa36cd54246a9c8da1a2370f9a95f2870f63a559b110cd6788b334b510654b45fe1f43e916cd2d48791609b0f33d6b49558bf1d44bda299d7c5aaad8e2a4cd2d49511166a925256aab1563a83fad52ac783843e92b5149142af09157a0cc64fb444b49f68c142c491a491621e4fd256aab8da14528a925ca73a97a22446e1e9125cc631c4194ecd4999e16a8326a86a1ea7091548810cfa5a456b4955886aba8352487a2c9aa9c8db4440a53090a1ad9062854ecd14b538a752b1c419411a34b53855d2cc7a4ad4f634415ed13a896a570f2fc971a35f318a5679575b15b559a2830bf43da22d4d1af822aff54b44ea678b555d250afd))))
(br 141
(br 127
(k 8 14 0x22a5aa8c3e9535a90568a149c90f54e66c11495190a8d10a51982255015a882a15a2116954cc9926288a02b53451b4311610f48d1a635396a4a43e96a875683ea1d822a254e0258a46872ac55a2c31ad446b450a0af5d2031d2621b48580cb532a920215a42a2c4a4aec055217d8299a492f0da609332b29f4919a2a4b55193233497a72bd60d4d4f192669ea56345062532b3454e1567d2a6244f655a2c304b225f1142a642358ea734692fd)
(k 8 13 0x4461f53223350a7406d625a91334b50a72d6aac1a9c6480a1e202264b54194f1943e22a91498085eaa7552b70f88bf4a5a1e40488a9e324052d4645ad2d0f4691120c68c3dfa7b09951982405515a8b5d25537e8429fad124ea9a5eb516a2d6928092f53c662234449cfeb54bc6896a5fd4e0a9f24e33480ad429d9a4056b118c90116a27aa4ad49aa92a797c45fa14988a032f1622c63a8510f97931445018ea6552ab2022d6868c827d9b1910f4292260887aad52990a93365e87a9c465274f893a7d2f2f8af10a9f668a987ad69219b0730421e619c85ece4136932d4890f5485f93e9560a644bd8287a9e6a13948a2aaf2d44b57e5aa342354613335488632350a10b275aa7da323))
(br 145
(k 8 14 0x132569825192c2142b5470930483b366a8c8a4c1c53c2501549ac87885518bd2b44695aa3849014256a18c7f0bd3fc250f608469013fc259a7b06d14d33e1e8d519154255a45453c15094658211146a326b14e44519424235a35b518a76099a7b21e4268629e332b39d142352784a2a4b482ce51514346c254649d6a23246c44ad66909a590542450e12ad12b0795ca412d3a9314061e6b5488d2724e5532b5181ad32a9262b55684c91d95aa42732b53c6582ff2929aa324282166b098395a33d195a887c24b51011361e25b2f3aa6552ab)
(k 8 11 0x4255a609fa5f254a7099548ad8a8a0a330d608b5067957515aa560e14b94cbcab7ec7412339424c19a9074242ad9f399385aab4a330451852ea72f60a9e330523214f192330f5495146487aa414f194b8b692a26a161f3951887aa45496b19568a9132a487b28ca8cbc5ece54f1960941474264f6a0c3d191533454187d2428c7b2d9410c257541a4c64a8a831d4b8812d4d1133418797ca0a1e3047b28e32304a98e8ab638146913069b198fa9dfaff))))
(br 85
(br 145
(k 8 13 0x4244c5416aa0e84b34b525e7f99e41d6b0b1326a9465a90716aad3559a15acd8c8b56293925a9115b0906a98d22a082a9ac4898d3235491538354db292c612cd9aa7c43e364a501839aa15d979d498922cd11e35462a7e763a92966c1c38a630f0da96c05320ea6d1014de5ea30a11d4da56cfb073542c60e6ab361243c911ff3126283ad44e5461d60e6a8993559b0995aa420288a3d5241c3d93ea9c459a2a711538a91ec9a95262c1cad84838c6454c04405524a4e30711e3361625e8f5488f1c54e44c456abd)
(br 133
(br 99
(k 7 11 0x1096acc46a9fa43e360ce2fcf71114e84b551b9887ed04b529d4a83d4c459157e8a7424a56a83e9c48583a4c2984494e3619c33c447fc6d5a25466a44896a8ad042c6e629c952d55289f0debf4be0f33)
(br 84
(k 7 10 0x10947c444aa644a93220d224cd1ed523646d11629fa4ac4ae66956a8952f488b14889aab147a5c86a324ce522d4d5a890d4ac6aa37291071948841d742d61b1b21aae86f4ae66d5989351695ac341c4c654475419275d88a945aa227ec54a9888d75325a89f222445291327586a0c952223f52d48a565ed266707)
(k 8 14 0x4cc96a4456c2483bf446e624bd113f59e83b3499a5e7e83890b33334b5838979aa83b352b2b0fa3f4914c915132408e2fd08352a2a91458d512e498714594ead1073893144499ca55a4c5aa9520e0e7336782684d1c4f3311333c9271119e446d241d3120667293684cc8367c45417ea644a85fa64254de5fb56628a838cce0e916689914b1119efd2364a54183867d05fa22c4b916669bc47ac62333033c45271227ec567619e990cf8abf51145894bf48399e9966a0d6b0d20e8a9fa0e2fd45a123f507668712830714e44bf484c456abd)))
(k 8 13 0x669352632b54a644d53e5e98ea72d41228b116a93348e8cd2a622b5868aea1466cd42156aa90895abf58e830e29a9fa26488bf4918697a10b193f58e2226349d193f488cc43f53307668a541c41a2c4aa0283895404489fa8352a65524044064f0524e448a7528a998c442a622214a93f58e835ad4c93886c9d224d50a8a9fa548c51fe4e66a4658e8545488a02fd2227faa6ba13f354343153efd17e1fe6715d2a1fe714051162aa5322a271254589fea90a988c356aa31225a99a19ad51394896a66c44ff31886cc63226a851fe86ad58a25d074343996a669014452ebd7e9114ec95bfc6292a12b114888f5e9fe3fe5697252488ffa891d256ff9895b07d4aa6e6b20e222f602a541d5333)))
(br 133
(br 99
(k 8 12 0xa7549b454a145894e7b15242a941b5a2538f63451e22d090a936b468715142579521494aee6bd5387112baea9d4afd091578cd5888f4249bb4552334891226686f11f0f4bd526d5383f8a94797f3b1532952b540eaaf2c4bd2a4e24a858d24953e8bf999152848aac46a90a5447538abc23c71a492d4aaa5a3070892866e3891d4a8bd4642f52b1d3e81f6322847d2563a2827d2561b5f26e878a130af6660a15ecdc9e97a958482f53f3711d99d7c2f67254e3a8aa570f22215d3a8fb7325cbd4ec1)
(br 96
(k 7 10 0x1236a98c9dd4c479029ba76464a1c260a9f1524dd3b0cd84c153f2b141426564f94e2a64be56af14e84a7e6e1099bcac3e89584d4c425fa4be8a3f6c2a9a9d0218c18cfa4de135326e3e93784cac2da7cbda8aa985b4751948ec2a747af42f6662a69caf4fa224832544e66e4acad32294ad07f93a2a955f847ccc9388f9998c4bc8f1be9f2b0de57d4d4e1fb3b334669419d97b3326eaf95f2da9d3f0d)
(k 8 11 0x84ab50720efd10a4255a4a5fa4acac41c9cb55228a8a0c1c29683157ec3448e228393941d11222a78a8454c2ad2468ac461214ea541ca494f157eaf448d094562221486cb41c57a86c560e21a914249192b8384ca154a20e632949936cb5aa1026ac9c5ec55fad112948d5a26e4a52aad958af2c453a2aad8684f95e54d4e4a5234cc443894e29e2afd5eb34839fa4c9aa4555a246ad23c56cdc715e868a14991076890748a56d51314ca52425075e88b8aab45e88acacbd84888af487cad3218d154ada28f579234548a88f3688f879234c65ead09786923454919b51f110d14a50d8abf44bc8797c4ed0f47a5e6d98836b452b91b554ea9)))
(k 8 16 0xb521ea7318a54551695aa421ea72d48b54a728ca0a16a53aa48b88c345491653b1cd10c14554e4ad6a4551620c60c3c4dd0f53cac314be8b5498e0b54a9170d31c7e8c582b44f72f053c3cc60c52a5323160b530b52a4c58793510ac55798da3232a6918829fb35436764ed0508aab4a99da0b5d4587e8853f66abf1aa134fd62aa49197e41891c9d2ac14c88ca4e62c152309749c32aa6230d5a9290b514aa93f4a193d628a4ad5fb159dc444ec5297f539695149cc55ac1496896a166a24425a8558c5496ad64e4b4b54688acf480a2b2d5483197c54a650516a5494d8aced8b2368a7c4c94e5a9434a8539325aa5cbf0975393229e9b190992d52e529830f48d521fa8a83ac557e8b22a54a9d8eff))))))))
(br 105
(br 133
(br 102
(br 124
(k 6 8 0x8515e55c1c8690f4257a1110bf2f3ea4ca755adc1fe754b926202970fe204ff3aa5566102832553e16e4993f372be1bd2227c6f4ac354ec1)
(br 134
(k 8 13 0xb34a92f0716a22c9354912505292d694ce52a113394453124659847d4eb32267283cb42626d27ca7a3eb353c6d22b72821169726688a729338854a4c1b53349a2c499129f9b8499073fcc43aa2b414a84be2b410898d9151172797cc44bc454ead09f5a81d622970a09c62a9356853d6d2b14e4bcdf154490725288a8223e6753acd22fd1525b837a721be829559854a0c9bab449a5498a7218cbda0a253e4144165e8fa4c4b882a256626b395052a6f079549221e52a44a7d4ec1)
(br 149
(k 7 10 0x27c55e12505fab710f9289f2f5fa4e4c11fa60a7eae12a93126539ce5e14f352628a9159c9fa815bd1453860aa4bd0c15497b2f4989922a39ab4448ca2644aaf4e6c14f84092b1522a9c9fa891524f89f5e8734c9fac15bcdc97a0e27caf29dfa15e8125e9325e2af093992f40a7d5a29cb513249bf4538815992b095bca427cb3538368ea990ea53c465e2529514f3112b1514eb35ba0eab)
(k 8 13 0x41c33bf43fb049920eab07ea36894cabc3f4f60ca7b46d829f24a88844a64b5948af27e36304892ce1e4944cb0460a0cb31823fa56122cc40652897eadc4c89f568f627d2724b1f5ba0e1829706d98a4660a9cbd12a44848adcc153acc6095b3053144a7e3610f49ab44c5074ca52b70ea31b043f69e9790f112995b89957af48895760a52968c17e8c18da7c7e8a78da52b3398fd182a910f4488354adc2dcfd112995eabc4e531133235b894c8d31569fa1338d9fa8960a7c84a364e44aab65223f5b7eacd024bcb72225495a599294a9d41b532122b759a9d5735))))
(br 130
(br 132
(k 7 13 0x689f234636af0f93eaacb30d114e68accf93eadc1d4cb1b5560dacb59859a0c25a98a7ad1559b56e950da5998e4f5a2b51319587559a642d64a10620d26912556e25481659610cb95aa7314caf44acbd919661b5354ac9c86d53b1e62ad04d598a731d6a4ad3511e1d58f2d256a9854d4ef92a72b47a361d55f1b58f3d4a89923c9513e935e95318e6128a59945639d55ac1)
(br 150
(k 8 11 0xa5639f271055b0df241d2563cc42ae4a2cd330104fadc4c89f44abcb38d849a958ed112b24a83b1c83c366241c9923683b1e0252444adc4792b0712b2518e27e368568ad44f844aad6641cb78698e7c8b52bc4cacc3b8f94596623d2ab7b58a4acc83a62c715663be64a11f2523e3032326485a4c6c524fa2ad2a4a4bab7031a3ca8b1d5e5988955c1da2911394788f4d53e59854d4e52a3df212ac30e23695a2246d4aa9c1c49514e47a2672b58689cc94459869512ab3186ad09523cfeb50751c54a1b47548847c05394aa9d8ec1)
(k 8 14 0x5696c8915ac71f64c94e16629d3d7c98e7d0fa5bc344593292af6729120e08137cac44c34c79c84e656ad16e65af46290716f3944c366241e02b516a4acbd13d36be51e0a77c9b4ad15a44af68a22cb524ca296a5146d49a9c529355154ef91225ace61a08f52a4c49a02a763b045998e29c0854d6ba7d5987d6382cd6ea7868994957b3948848ca4599133910a488895e88529d8f510a9a3c9f5e98f0108f2167a10b3d10b49ae91d49442cf6a2d15a82f6bb350b55e8b58681024898e8e97a9d8f390995ec05831b0ab294b30c34aab47c8b7598b331e7a12b3531d7a919c9250858d8b392c042268b310ab10a9114e44a05662943d94a8f236558cb47a257a63ce56a4e49cacc1fc8b23c939caf45153953be44591e4e52623a22d5b3953b1d830f)))
(br 74
(br 96
(br 158
(k 8 14 0x1094d4c6a72dc80a7c24ef9a7829cb37c9d65e246939273abe6be24c9f5e84994f2f27e6e7307d7c8b32dd7a29cb71269f9b89cc3ea68113e87a122730f4ec9c90fa9d7e560dea727c49c9ca2a2064f5f5398c04f4fc9d1553cec96a2a2c2a2c9d15539d5f216e7f1d48786793a2a935ea3c264e60c66d30c994266a1665b9f44b93f015ec6c4f91ba78619395397c584939bd4ef9af92d2831546e761f4935ec3446d153f8258b66f53833cbd2620f2d0bb152be87c04afc24ea14a9327d7ac7)
(k 8 13 0x11b0eb090bd31e135d0c744a14435133914e5b9264cd0f31cdea9089125379d65a8d896a250a067498c68f1263a97c1d65a6f54d9c2ae639ac674788b29d1b424be2ccc737d2c97887d4d0213ebd8d896a2475262a5af41d65af97f852c739693496a2429d6a3fc561a5241f52739097a954e4bd273b126bd15352e5a12f41d4b2d4568251541849d58e4b0ad2f64a8e8bd0ad3a8ae9d57b258481d51f2b4749cc345b93e49af62afb0ad13ebda289f408378fa632733b256990cebd4794513f338686d1cc6f63863a4c1e4de458c717c6749cec404e69920284a6aaf8de635386f1e49a89f8698c991666396e4faf51211e8b2cc37b1c4788faf88f46cde5bd9c14e59d15f24254963cbceb27))
(br 138
(k 8 13 0x850538ff0d9cad45aa0e5b90a20f2b10ac7568b520e4a692c716e65a0e97cacf938d447f9564097a2f442c6c8da7246d2faeab44ce93076382de7b2f0c7619f65ac1e5618629671539b4b50fe25ea7ced4f1b0b77d8a96196b070b5acce61b3121a6390d4bc5998e5ac1d0217af920e4bd075ac344bd5a83b1ce3410b731d262dcfe2dd4ea105d9e97a25a5ed9d3d216360a949b1c3791e16a36d2ceeab8394f43c7f1fe8da525597ab512f9488b1dd3d559b56ed1)
(br 132
(k 7 12 0x29c9eaac55adc63ab46898e7b0ab31d292525598e93978ad344c78d9b427cb73f87949af4428992dc559328f5495a26e4d152754a65623cb76885596e7524c7f5ec8c55835aad7a31cbd8d8bd6587156a5c2ad292dc3ca654e4a4fe32c992b4eab30754f556344a12457a17a368a92146d9eaad6e139215259eaac2ac7348af596f9)
(br 150
(k 8 12 0x68a6463ab44484f60eff46cc780acc20f0149912ab0a7658cb282689253a8cb53c9c346368386f65cf55623cd11d42cd4e68ca41bda2504ea4e5271bd4eab5ba449e9121765231c55c1cb3a88b310d5598e89a081b49a9ea9c46ccb264e60df1b41d5641d8e899890720ec780855c6c948a722556b741da2b51562ae362ae0e5b90716e37acd3231c41ccb98cf49c997514a483c044a6460da26c1ce62730763b45261a2b70e637b2c1be7631a3c59a6497a3f295383895a4cca45bc04eaa9)
(k 8 14 0x1564faf449d5659b2c2ac891d52993adc5597a94c6c4353d4cc37b1e0e658c7979313e4cb28a8698e94cbd4e2dccb2bb072532f3a853cc42644f5335d0cb3695b5198cbc1464652967258789eaac992022b652751014a646234992dc47ed28798e6f9889959a9e36a90da59837c1c948ad86cbd1215144cbc18e7b9890159c961e24459d442cce64286d2cd4e2f437acc42b1d1331089989695d652d110a2cc9f5e92547491cf5a223c8563c0636b50b32de7a1673d8d8ad1673d429071a2639ec32e7ab35a8658f92cd6e7d1321ac8f5b8c725cb311e86be4dea910d59ad54e1a33d27aab256ad28a9998e978508a33d87aa5262f456a144acc7568b32acb75e8b786ad51339)))))
(br 60
(br 151
(br 94
(k 6 9 0x8b0456566b57a3c2655e4b86295a972ccce7b1a26291224a8f04f4787d4252ecb9e884a3cd111e8b0978f98e8988aac7d9a23f4a23ea7c2a51e3f55e304730b68f4f909222fd32887cad3293)
(br 134
(k 7 11 0x9722aa70ad3054ec72cc2f9f29f15a598a0ab53e25d8a196a94988b15a5b20c9312632d66152c113ead236c72d9bd4f3b0895aa2a294b315a59d05fb291112b68a2b62a2bcad15ab316711345fa751154e48a9a2fd9e9614c53917d98ad49cb464e2a452bf444ad622ab)
(k 8 13 0x43c55c6d252367f8b52a557110da5a95b292521d51b4a4ff2ae22fd0a74695a444ad3696a13211a56c54daa784829e23157e85bdfb2910aac8fa88aad66445452d494957091324c51155c3d532b0c19ea12505114e5fa24a2a6229ca3492a229c87560cf429d6a24a75609119cab4a0982304b329e22fda49254c453c4483a6229e7a22622ab21212e47ab44d29e2275aeb1c2d51e6387ea9ca93a85a9fa8aa9c3dace764e4fd4c82d6235d1314551e4ccf44567a2cd1588bf556d118a27cfa2cc3798ea79d8529533d16654a34ea2227d11e455096587d42cf556f9)))
(br 158
(br 94
(k 6 11 0x10913ed18d849ce497454a98889392a3c878b52a6361f4c53467284a6425d6624c894fb046090f88824e730f08f7d96b15bb89f13f27b08ab1568f25c43d569306549a7e12cb)
(k 8 14 0x43443582f91fa18c7560b1c7e93232cfd3e47eb458a4344354af910f3191b52b1d82a70637c9a263831d1f1118e455a2fd21acbaf84494ac71fb0d94932af031abc37a9c60a7e1a27c4491e60a9d8e06f47a9c9f68ad442a0e45468c7d2b7e9276598213eb5294a210b1b0a5338a53dbf45393ec109f1026f53912cb9d85ab2c52bf6520fd80a34911faa53a8468ff2691b3fcfb4911b7eb4532b30894799621ecb22a27c4494e444df0f5a895a370f3fdfb4959852bf488a02856391b4e51116acb25288915a0bf61a44484a2acb7c8911314551eb5265a2ab20e1d493888c50f992a233b1074c58e6296b2918aab4785786f7fc6c88c3c88cac06f87c6d6636b4532314959f3510a9904b55398b311327cc0413f3757e665a88d23c9387c459624c4792b4c9f4a51d582a9))
(k 8 15 0x282599f25061a68c546898e5e8f902bd27313e455b46122a4ab2d4d18aaf51e0febd31d5b2508ecec75639f2868935e90d166bd8ab048e97d988ab31e822f48688f68aae2b070b555823c99a9aada22ac3d957535e8991325721aa4a52345326f10d8faad661133117b394a58f1b2361fc8f92a3a8f81cc8f37d3d1f3fe522ccab0fe2ad1e7fd257a2032511d5e91da4ce42d4a78fa6e3fe93296382ccea5e957411565994ea0ca61a2cc59a9c4e60e4485aa3c778aaada2fd)))
(br 53
(br 158
(br 84
(k 8 15 0x9320231e2246da2752ac8896a5286d21e8d0852948d88852a141858e8d92d7cc618f1b949374042450b255591b4e511405255ea3c1a32d4695640487a468ab44ea22c455094e5028f5eadc4994a15f1b0fa4291b0f16187d7cc60ff92c044992e46d23113a91b948889d48510b250db092d41246f4b9f55623d1525e2051f095eb2c2147d3187d3a89322c8f5eb041966d9891f4bd662f46d609293fc98cac97b465a25caf2dc8489114e6daecd4528a736b449787d2346d68896cbc3e8daaf12effa4ace362028895b989b4c11961f4c614937c6cff268733fcab68acc2699647a961e99)
(k 8 15 0x910c248a3416a0bb39214fa3f486b2ebe634a44b8c73450a7548abc2468a9828f40915272b53f44b9f22ccf9658fd949851a3f47c966cb0639f4c631ceac148a9c0a3117e92231d823048890a488970cb96a3d826310a2461ab304896b2547b4441e5a445078a892985fa23c9360891304eac7af8489a32d1864798e59bf652a524a2054e2370925244636fd9a8fd20529123978489d55e87c6c4e488bf50a48bfe920af2dcb342ce410b1b3fd66fd68a642949936901294f931d0a434c71394550244b456a3f40c6cb3e87d42be432ce64b89742acc46d2542b1cd148aac4b8af9c81fd6e992958216e2655e611cd6a244ab047add8259a644c96623ccb55a5e1229457a4e2abd))
(k 8 17 0x9155be4568279b52d11ead4c9562ad2d7ca1a0973a93294ab50d95aa416a8f06d54a5a7ea649e16a48952ab95b445690d548adb88ad949328b07ea5c45aa4a5244ea224919488912e53a45560912d6363461e5150914f1b36d74ad4b4688614a48918275a4bf532b315a52844a95265387ea9444ab6520d12d4e2895589106d7e982a521aa922a42837b05094b952ad3ab1c579162b44896aaf2a51e4b8b318eaf0762651e63a5cf62a413c737ea656e16a54a3c3ea5c84a4556116516570912e3455e45bf4c749af45394a4c8a7295f22bda24ac7d256ad4355226494932b7458af14a57bf57afb115459f2688b52b456a9d8e5985b99656a9d52244ad122b312268aa4ea4b52b096d26523f5feb30b37e952d14c83f5269716e23d1549aa57a8d))
(br 83
(k 7 12 0x13255d7425e127ea2a60a0484a22949b43f55694acc8a9023f48aab4da205822d4a52248f22aad0eac1aeb1c639294c5113684694b2914a44d045989752913117e82cd6f3918e59cb447d66fd488a508b52ced830d0b7264da8482654b2d489fa0ab52a3d6ad10b73698e848c7488c721a63a9582f9)
(k 8 14 0x5694b3b4a499222ab0618a9fa60a1288af47e9664a4ab638612728aa2c971cd7b2b129264ab968992adfa0fa1c5162acdf3945656294b508342a641ed5e4faf44896aabaeb44458ad638a5368a57e87e996b30d1968ada8339444faab28a7eaf5222b49f295830d0855794a9d9093057af91565789e958a54583ea129722c1cc8b25dfa8a88aa3c9784cad7a29447a56af7c8ab2bc5595f150995b9564555efd6884b90b153044a68a96a4468a1a9489717c8388bf5661075587b59a4452a2c50909569669714a5795a8f639d40db0d3e445af45790ad18a836ab41b52e4c942bd17af915e55b461214b0d088aac9f45af45583da849f57b45fa4453107b4fb456ac5)))))))
(br 127
(br 98
(k 8 12 0xa34bd5b1515a26c9f28cab99986fd08332d360e241a2546454fd4fad44cd56f90793ee2a035c452e997eaf48d83f89736a94359073caae2a3ec7b20b1b22a1e5058da6c4551eab5a89f1154387922a874dad4448891ad2e4cd1d524f2ab7eb4411f498d99609a9b1a28f25e5e1964c95a9b13f8da5c4c551978d18aa368f3c8ab0809f480ad63646c8ab453388a3c7d91b26d6a7c9a28513b8d92f87a650e3ecc304c8d2b54d8998d95c445866b2368e84cc6e624753d88a03330691c4c398a230d09ba158699be546a9)
(br 128
(br 138
(k 7 12 0x2348b2d445846a14c19982ca3411a8742ccc28e66234cd9da2c32d1b3189b2150eb59facc6091113ec19989b09f26d83330cb4da2c4f8714dad67ebd13316b1b16a5eb050e2acb51526196b070eec14a81d5869551b1c4dc968ff3b458c161855a14a33344a89566b06664f4a3152bd1662ccfe2a4d61ad468d159999464ccd62dca33fa564af902ecf56a21d7a20e5b9dc216360d6855bcf52ad1)
(k 8 14 0xcb31cd12f42ce4a32d2591d743e50a5eb0412535c8e7aa92664f64692b344a9058e87d256ba254a36395d52c4cc1424a73a9a557a23a851362152ac71324d92aa5af44d92ad120a415364a8855184d93f0568843a1443a6c956389f264955ed746393d689515e9533443d8aeb312ac7aea256a52c4c9a299933468a32b9873d099518d1a588d1bc43956658855b9f49923a46b467a6b5487d2d44a91a13f3f07d438df539996ab324a25e665aaf59b1b11d2dcd62a4a32dc6684ac960ac141c51b2c5061e918c1146a98d891a8c8da14c1182cd99d256646c4ce0e22636ab11207f3d9569583ad483946a9236518872d41d586a3a589b27c8fa369582b058e25499a8c35aac3e916b712a6594652cd6a91462474b4ab0443d8283b35f32d))
(br 138
(br 63
(k 8 14 0x214ad2828d2cc944ecf64da2c28c958d89ea544a964f627b25255361648725596b508d2c8a50a32ca349d99aad15a21d0a2b537333093327b1b27a66cecde146102593dced174924a2dc4db2d1616e38a7c4aa6d6a2cc6099a9f11a1831b32d3e4dc942b696305368ba4af414a7b2f44dad45ea22c1438fb1f6ad1f65ac1c262ad475f6c14ab1c2d4c33ee7216b3b1f707988cb12a27c71668cd2556e4ec5c52b4b5189da96ad65ce41bc615696b070b59d8a319e66fda08ad2944f9864cdf69507ed055a4fb34918a0ce6762933312a4599e9aa360c34888929ec49676a332d6632d7a1f6a31f6952856e2f47da94a309ba87334954643499c75f6950fb4ab3582f917a1ec875a94a10aa52f41ed36266854fad4b79e8b514b7d8b59eadd2ad1)
(k 8 16 0x8d2b4cd0fd418ae36a668b3ecc31464aad43c90e4cd4621499a5ac14a9412667db059b491366594b26288ccd160f236a7df626d6a1e4c13343053efb0ad3ca2227d8333a4af4618a5358b543861db5460f6b51f6c14a8519fa56a041566d2d6a2711849ea5f1114617b314ab06ba1828710a60a5446d86184c199a8e92c720e97851ad6720e25b84f95656d167156cbc56d1f9d8c7a592f336662d56e2774b47ca599b3351ce45198e999335ac1c2d497d6e762d46799bf6821e4a5a6707296adab3399885ed2ca0b3499cbc4ccc322d2e4d843ccd46670b543a772d60c343890a30cbd9c8459b47da8c855b8fb5059617a8b30cfb27a51cce22f91fa10a5ac44b73f67a10f31d0aa50da2acf2bd15620d36b597855c1c0cf4d36add2ad1))
(k 7 11 0x88a0ac120ab53352d0a3182cd8c9334f622fd0bd6096a28c95969fa4c5110c32d4e22ad2260cb49c92f88bf6bac71394289b222428e3052556a445fad115a5ba0e9ca226085aca4c144452d3b9cb45fb0d))))
(br 125
(br 98
(k 7 12 0x27f151470f2043e4f22a50e3e48a9530d51a0a9322a456227e9471522d4bd2a68f118d9110fd30922445530d5188dad50982a7c7ea2a0b59fa7ca921e4551b434d110ea99fa8e224260a23a2a61aa37cb0c4e55141d521a3075a8d17e84e61a46da2b54260a294528b53f67e9f10a28c7b27d6ad12f44394a05f51a4c8783aa622086d14408e3512f48787aa451911398a986c25f32f)
(br 138
(k 8 14 0xfd46d2918653b1c8d8519fa93688a32547e89560a9d8f4927627c2555ac3296b79485194b5ba0e7eca5263f51b53cac46ace43c61cfd522dc9bb0da230d8e0853187f9d9273711a4dc52a3d26a90ea8d8b714ac39bb4446d3e23d26bd09ba24a761b1e7a2dc932f59b1111e13f376587f03ca3d7a29d9a936098e0794f952222a949a3c4dd0d3f887a8a9528c53952cd19a8143526c131e7614b1114a14f0f14a7f4ab0414d86cae1e0db111834d4944292b1d9ba8d8621ea3caca394d448cd53c9c93c345490e2848d51823e9a6d43c36a2436a9c34463a6abe7f4a8206576b66cdd6ef9)
(k 8 13 0x20ea907349ca998846aa4bd83c245295a15b3f868730f34b5ebf49790f9e94a5a9fa13e97c342727d15f9ca561b3d6084353e305532f097b0552cd087978c12125b982b54f852b0d8e1871b11a25f1b43cdb310fa3ab05533d8884fad451d3e27e5ec116a434c718e9f60897b04b598c9c12f4ab0656304c363c260a0b718f1b4fad425f1b98aa436a5f091122729f31d4afd948b70915b837adcb08df2f60c343c8a15851e304afade5611eb7938c11e421ea68f97c24519961032f6084793b8eb05862561aea68f2564aea6635bc3c4bd466589ca3c2565f0d3344352a9f60ccdf2a7)))
(br 131
(br 98
(k 8 13 0x3e4549a329414205362a686d6c86a6c4c8a3688fd424e32b498489fabd2a6d12125ac34f64a421e668496b0d65cbc46d7a2bda20f6d1968252913db4430ab45791e1e52643af6122bc9b28c87099a1e8751b456a4b494a1b09146d111e2029b87a1d53230a35a9f26884bce32b22280a6c5190143c6d52c323a61a5e4050e30d4623a43e5e7132e561b47922444ad45aa044752f38a22a98683cbf499aa4548f3095e89728c3c897ce552990508f24b4fd44a8eb65f2822a7398e9234cd2b43d0e54cafa56a9c745a88f54c8d4611ea9047a8e2a7ea1f2b978b5829c42cea9a3d6a23aa354c05a21864be66a90a332c869c55242c25f2ab)
(br 128
(k 8 14 0x129266a90a994abca9909948b31525a8febd3442d57a68c1636b715216a9b638c7152f999a36c324e8a854d4e666687ed4c21696c725aa98b331d538d9ae3a0c79ec6d2717acd1a263cb60a07da9c9c99b343e90a66cb5f2ab17a5487ba58a9212bd4d89ec3c68a4eb50f999b35091265982a4d6952d5a32d55855a3c2f4b33d9365598213617c5755cf55249455cf59b0f0a3548ab4a8ab6887f1528704d9fe62cd5ec26a612a235a25e88f1fd9b091662550568cb6522d499c3c608b35a88f1fea6bd16a5361211a6b96b463723)
(k 8 13 0x12312b9492b52e1a8dadc688b58698ec325a7ea228285aaf45ac3482b44e225a7eb4451a0ab52f92d25a82a52b54aaac889235494b689093f57a8284ae3aa92727e83cd4e12bd2127eb455615282cb4c13f53944456a7a3c9462a52b09868c3445052132f638d119682af4999a2a90ab688689872354cb45492b51832d52a356855906659e4875e87349c51aa52b0917afd94a4c619a225663b0c558c752855a8c4ad5255b1d2ad1498b730c688b595cbc5992f1333c96a895e92f68aac266a3619331272b97b1e2315)))
(br 128
(k 8 14 0xa08f646cf4cd11b3346c66d4ca999a8dadc2ccbd22ad19e84d91e55af4b366cec6884dad49563b0c1ed1b5b859ad4cda98b53344451bae98266af496b467661c14334c132e66336a6152c161885304a9156cd5b9152a455b342a556cb0c347b0676f90c19d8f617a54c445eb04b34d8a96587ca140f35d68ad42b9867c8c33e67aa93355616e519667b11e9b2122bad12f56a06b24e2296cf55224d4d14e5ac452566aaea63342bcf421d3d5485a9eeba4cc99a7e6b29d9ab30615a982548a4a1d3366af40d67b156570ea46aa67a21442cf42dd0b0596b463723)
(br 98
(k 8 15 0xab25668b0d1d1562573961be45e93968888a1cc311e4350f3347d528a88abe6eb231568d99614e87131455a24755354aac5594e0da870daa354b0e22187152a455a144ec9ccad860f242ce556a31315492b4ed56cb7c895956a9156d1085688a30d653a3d531105597ca76883597c23d0ea754c6c3e68a8d854a9cb58687c9e488aa556cb91cf430cab21e4645846d0f3f45422e6238a945590d4ad0e8484792643c349ecae63230da6195613299a129330cab3589fc753d43c45521528724c48e122b71145aad7a1524ac86d6ca9518919849193d152a54e871522a54ec3038ce54a2d4a99887911ea99191128e2aab68853899a1d528f10aab1522a50e112508e28b14a44b4556a30538bd84aa5262144ae12a955b2df32f09ca9cbd34522236d13e612112ab30c23d312228955b456b05)
(br 138
(k 8 13 0x7e93b5ba5ed11a2ab04ad0d869d8aecc65e4bc205464c65f3b53b1c4ed2f5e86d2f5a24bcb70a795b0c5ba5ebd25e5b986d19b8b305ead48b29e5e61cac4bd6a4f4ada561e6872f44b45562bac326649cec2ad4310f2b618c31869329e76a32669b8618d751575264ad3b53cbd8f1122212a66dac57d4e68cad6e254b7095a6b049ec442dcc12ad2b431426896e21aa34f58288cad861a2ab30c7f18693186a710a2aca929d1e31cab5199b110a56188725486a8ccd49886a54cd53b04868a755b2e760daab24c15c6d55838d75268b04aab6c132d2656ccb55ccc5797a558855bb4431cea5b92b438819d87933556a797be4509828895210e55ad4a7598408feb55e84ab0c30536a77c8b7156a329da218249d046884d997670b3539a35ba0cbe1b23)
(br 143
(k 6 9 0x24c9c93b60cf4618c38d8c363854a94a7225562cc932ad9b111568690d1529caae7a24d0d0995497a868b753aad9b2310a5a9826692b0c149d4e123445e9a2ab31e2305)
(br 158
(k 8 16 0x1b6622ce72a91565bad430e1a63a369db041ed2f48848ace122132f4ee6216a42a132f16e61c6da24ec9ca132f25663b0d83050336a6b730e362d48525ecd55847a361cc8f43cbc958b0cfcb34ecaea13538dadc8db0cab5497a2768f0a9469871b16a54aada214a42b0c54ced8f110cb5596e196ab0a93791184ade5628c23e56c11526099ab7a98a310ec12dccb19666aac549796099a11e8741466aae132b978cd444cb20a4092b2a586c19dbe44bc65a351d10ef930d5220428cb79c91e6b0a960a6ea62a4b32f49ca22d12c265936f9a282547d2f672912142dda2b5262889665e8b77cb34a9558a93345a99a54a9ab7152cb0cbb099a21d52c1868cd16e9aacc2dd6ad115b53d3f4d56e4d49b43aa63723)
(k 8 13 0x1a263d444d1851111b5497a68a1b233e4a9939425568da1aac860d463a32df2951526898e16a54a1cb71a2868c163b0cab8e821e3655ab2a9236d1060a9b0954c364630c877ca8c2ad6611b2aecaa916eb32f50d918ab28c47b05f2cd0b34ad564ae8a1a2aba9a3619b412a659a56268c2535413ac261a1824d182a48b3284d130672615463a066d851e21e373f0b533556b311e112b52a556d12f42a67e988a4cec7560b1e2219a5118e8ca1a751826f10d60a1cab7ccbd05))))))))))
(br 135
(br 102
(br 89
(br 133
(br 126
(k 6 10 0x49912409233950410250ce4469433d8489ad0d2ba097c509128b9099588da34a1244899aa9c2855e2861217a40dd440b0445502afa0c94206821aa46c5e7a1028d88d39c5c49b1e4b01)
(k 8 14 0x11b30522468d544a9c0f74398a5a99c044c511568735b982305fe4458e1093394f4e55e93089538811d6129718296a12956a9394c456d5d98c5c55e2298cd63615684a14a0941adab424c1f4a733a45567fadc25dfec11314d52e25af94d526d52128ba022254f1bc093454e12286c7578730e663c24af3d8a125a98a2224c899cd6c9892d9ca2284a54848c71268157c955a45c1127353a672d15750d2e262754051a50d110ea814052b09126184a74051a50abdaa425174953324a28495a0a664ad2eff2b624ea6a7a864951754d43218a19fc9799b558256d3b0be3395e378c71bd4f532129294f3526254e03178d98c4891a1ccc746d2a57480be467a544b92b1b42931494558f937a5c5a9310eb1137a555a45c92d4d1b0f64ad2eff6085f12725127011821563a9be224f52580a55aa79))
(br 141
(k 7 11 0x22e9285256f17426b68f8134c2871be66b11aa8b8d53782449a50962a3438fd5593b2de3e10e558f61ab1731cd411b171572f4ee22fd0c14a91a2627327298a92674893144ade7aa70a7416764cc7ea9e5e2a45254eb791810ec154ccc5256e4ed3f8ca9dfe0b1226b63594eb708d53bf62f01)
(br 145
(k 8 12 0x86956ad30460a1292adc16e86425255bb54a9941869aa890f65b9413e502558a0b061a7fc54354a38ba121aa354fb3d4cc9a41c33adc19d02c1223171465bc5451a0f33a48a195bafd14ff126d50ad4d952ab92ac4a99fe558932ac978811868258a6d5a10258c3411aaf42536632569d892a1281435373f519490cea6a23170c24896226e7f254256ecf058bfd463fd822242547d225830d12558bfc19d22ab5b84ed466324cab15619c7f5bc7c9f8b76084d4829516e893388d57cf5aaa716e5180cf5342a6ca9152b755896a7eb726692b05fe1ec8ba6218c7b2ae832722e9fa342ae2e9faddab01)
(k 7 11 0xa4934444fa5aa552522455a76979f20a4a0582f98bc5446439c44fa848612227d4249a15a18d463fd825bc5c60a667da48979ff3f292794547fcce4ab10a3a9a1a7f95625ead21aa32deb60af49ab47fa8cbe0ff172d52a54c5aaac9fbfe4acf18e45cff7e91733c4951958bfd464bcff6088d1fe632ac93146871fe7b6a8cf3049ecd49ec243fc7c9787f16dfe398896aac56ea7))))
(br 85
(br 133
(k 8 12 0x4bc445b9ab3128250e632d1313992f091aa4be621272f12f4319e539ee2279091988991630991898a6491b54b71aa9795aa4354991b4e699895244b10e693a1881282ad3f62a50c4c9cc39a559f1704da4439a5497889fa1231ccf69525d4e45457a4629cdab749af4a192625a92a1343b492f1598dccc5a86a95a733ad0c1b5aa9398849bf62ac707d4888494f23212734a83ca129542853a448083e94e731224299caf26a4d6e4e41d50a409cc424e6950ce424e6930a7b18b15065a18cb184a5cb28ea1ccde1cd4e29c53ccd3629ca09d4b14b9e55a15a7529c54a4c31a5a8489ec45013ca544c52d3a84f4c66753a45aaf9)
(k 8 13 0x44517988b72a5f33d1463d9118384295a7328df231c42873568634788f51be666b118e2c6567f8a1d0451ac62e2dca0ab44988f99c45f31508cd4c9aa63632bca985d682952c6862c4af979ce2e1cc8513339ab49307139a5418cce917cb3c54e7a1aa9799818e6a8cb1c41d3347aa56254c50dfec72871780c6c5b9aa54cd554a1a5e8950ea7116e7d7c8102b7a0a23178a83aa5c7916e389b46a96e9111e9a91b4d8b78f9118a9351329b2de7a950714796ebd5381e65e9914349683170671e6ca49c9b27b350ceb7a0a559e26c67c5c1c6120af8393d8898cfa1ec8f53be445425ce33347aa5621c49b2dc8d9535b86b29daa95143319114d8969f45b9aaa74abe4389534d8935baf4445255362e7caa60323))
(br 81
(k 8 11 0x8b88bcf56e234ff27a60adc1c4da1b47560a1d523fc7b63a9c8b9434658e45c2d6668f16e43a9d52b125e9196e7f8448874311a40bf62e45d8f0125e7f8893062e4ddf24ec54cbcff0af4fd1b98983172763062e9f93b1831731be54e1f2871f23049fc349fbe5272f1822c5f2ff998a931c23d829f93f4389598d6ef91f23e582464a99fbfca18638c736a34b188831b1c5b98295086578891fc571faa1a4d8281a08af305277cc5e2afb)
(br 125
(k 8 12 0x11726ef90f9306a6a71f33316e286ad304b77ca2f151f254c6096e4cd5a57be5028687ea86a9c5c4dd5af939b3c264af1f33354d0222f15131579535eb3c29d3756be4e63e48914e5695e7b63c2c305522dc9f9828aaa433ce6bd8886ab04356568a93935582a926239a6ea9af6161fa672628f2dc4796eb126258b042b4b7989830b0c12bd31408af2b4e62dcad3f4c186b3c478e62bc739ba1b158b8a911eb135421a40b3cfe33cce33e12ad2a66a8cf84adc568d554d4e2c467ab4fe4346acacb629c8f19e7f99b041c55a8898223d524457a535171399a9822732b54d6ecf40abdf293)
(k 8 14 0x2f48b87b2a6635ec6c257314c87e98256b3c8bcbd1b03fb3d5a22e7f2a582539982b5253fd4c4c89ca4a43a9cae462b458b048b9f23dabc7cd4c5ea2f1b31a04225325b99e2655210c50d535b9fa4aa24212ad14197abca1aa6b740b3e2e2dc57d148bc6c1d56e4499f535e850d9ea9ab49baa6b77c9cc2627556880a25fa25c50ca756be489318b529ca9889a1abcf6c705b9832b45d527c8af264fd15eb73057a45c45d5a4c895a6436c5d6ea915a0db175bbe429d4554dfa56d234c498cdd534c83eabd0915f450ab535baf4e62f41fc97608bd5796e4266f2b20af91fa454892b2a0be56e225821f2af15eb729e44b068b170af4256e2f4ad2de464242dc3eabd7b39609f353408b72bc538b72bc970b753b0656a9040c14635790506f3398d4ef96a82f55e7b152509128abf41ec895895e1ec8920af953b558e93)))))
(br 99
(br 133
(br 73
(k 8 14 0x404bf2c50aa5273150a9254b11e50a1e455a54294d64acf4da2a49515f54cd65f9622c4b32ad2a858e8952fc3c92a58d7c9cced1a23c952fd7b110b9ab72f598b3548714054a224b32222734b3894945e02a53c8a1294bd1561c57b395fbf435889588655f8a72bc548b33c8a94ad7cea06752952c316297a9e7625ca1be425f3329e5a7ea24256225086d27a7d48ce5561f32d073a2c24509233982b5417f174154a2cd0a2148a90b2d22f1d4a84a9635f12a5f963173e8954157a22e5994e7908a18cfab11274554e952f5120fabf1493c92b5f12f2fe5a254bf8ecec1b6a2a984a93495aa66d9ea3b050e21f4a73c8674aaf672c1)
(br 97
(k 8 11 0x60a6c60a5452a3c4bce6262d54a8854d860a9430a2aad458fd09559952d50955293d3f5420c73d3f566c14b87ca2a60d048a965609faa5479d48a982354c10855295a60cbcd62b442936a515aab3c84562245ab40f31155a144d8754bb052a8908d3f44aaa5aa0e6792a4f912b1556884a2a6112d8a8f925eafcc6126d1391c4ad236627c9e51e27a979f43ea5c416ca4155f9ca3c3ca243786f8d91e9560a9c8d9422555a425153054e1128e8952267ac14b9313e54112e7c9e5090ad544524d192cb50b150631c52e2374952ad45250a10a63448635ab051eb1)
(br 89
(k 8 14 0x354c15892d25a45a14c13acbc6090a2248d9d4f211780a24549424688b529d446a9e5e25cd5214c15889ca223a962ad1523cb5419cf2c14a84ab5458a1445b060a6f0bf9989b18291224ce2fc4252eb1a18a710156d0a6b12eb112e42c1636630793796a459392d41bd2a892c492a022d6b66b8d8404d625e9ac0512857e8379e5153f50912a890c63ca12b156858a5c8b21254a54429fa896aaac5754b4a8af116a52348887d3464a9111684a54ea424952123ea45620ab3c962d12bb010ad304136bb115aa551220aa509dbf4f258a243aa343c9aa2727960a554e7b)
(k 8 12 0xbd18c17a7b3c92a8914e12ac13f54a2fc95569d417e573a8569825799829d057cab48abf40f24aab4ea5ea0a7b3988929cc10b5478a58d9826b11526654c4452bf4eabf23654d5a4e5830531a6c1f2799787ccbe221533d52d2f6a92f7e8fd2731b17e829392725490b3d8da94214ad88891225aaf9a992f162630899e97e5304067a4aa253629c6c4e488c6e622932f0f3397c92f8aab47c94a4b829a147ca629144b566615242afc9512e117113462a5d22a3c898b54ad4a9cc488ad1cc38a028525cf210a6a95a734aa245a88e9cd0a2448925daa2141e6129756ac686ab))))
(br 97
(br 128
(k 6 8 0x26ac12a45296a8b0b538952ab0f25496a2d51e29546224a6a2e7921c7f9f5829b22e7f909304b54d8c12d6324bdfa3fc43c5d531b)
(br 138
(k 7 12 0x469366b15a60a1c568ad8c91a60a8c56a22608157112ba143db053695125444fd3054a19c3ab0552438892854607560aa52a930f95684acbd0722f2509dd26a3114689554ac44bd111519ca226d4688d2b55252d2b1114f48d9788d51cedfa10244ab454a547e9d582a7)
(k 8 12 0x2b4d51462ce5f091aa234754fc31a5cf951aa44e461358a38c83aa8c951ad52204891f536c108d8491b0f2529173ea6d82117689e48ba769f984a10c23ca9488a2ec17e88d2541b6624ed2e7ca8c33a364691b40b543e4ea3eb05533d09724ca760868a1488c24b5468a709359a1424d2a53b0552344712827fa143992f090714b92545cae92b1147ad47c91712e639a8971264ba1632c104aacd0a518951f582a999ac46a92d0daa95188709a8fca9b59ad8216a26d82891fa60a9c60ac67628b434d55d11a43aa4428a9558c12a50e3f443aa6773d888449627129c29d5221cb129d833b7c8c126e0b1f)))
(k 8 14 0xa343c5cff47c6aa0a268c14aa4c49632147174690710ea322ec10429bd2ad554ac441526558a91bc82a4cab6a87e9d435a35464148acbcff3da9c060cf553170c615c631ecfd9ebfc7f8609fb3d378ff3dacc4bcd59983567afd59aad4e0e29710a4b98c8b8a7214c14266a45cffa1a3208d7fa9d52a322e10b2d4251a29e321bc18e66872ad52b35882168654889295fb1710a60952ff22e18c7b4646090aa97facc848975a84dad50a10b170a759cbdfa2d44296235c5c588d6ff54aae031b1fe0434ad0d560c7172a225582ff0569c46895686445177eaad461394d4a98d8a99fe7b39cf44d8d555ccc60a2a27aa91524655a46c55fea353888c543198208d2b6a26098e2b1707124a8d8a952ff16a28d5215b4315aa38aaad62fb)))
(br 96
(br 89
(br 106
(k 8 13 0x11b2dd8695105256764941419f96d6e1fc6754a5646256569312e45d095487d9286f2471f0fe1bd53334aac42a4338feb79f9fa2dca93f454843a8c8b5b84ba25117ecac1d5520fa5b224935bc8c9a9525b9fb1b9e83190ea308122c87549fb2f1173793914645aa50f1b99a9c48c429b69a12ac324661a2e632468d90ab79e9174d5fb0114e2543da644f43acb5f29325a4f5f2972688920a5fa6449d393d8a92632727b393fa5433a4c2550a3a9128e83a90af99ea5cc606f268be4a9133945c24c970fa959ea5af93c9350bf4cc249ac05fb0b)
(br 127
(k 7 10 0x12f12efd12a51a5ea90974d8954b50d54ac4588bd3f87f153499d8929aca70cb26d467f918ac8fe58a6e67151150f999a14979f69a4ec97c6c3fc8c536922a6a67ccce5a454975ec041d4bdb396211d2b5625f8fd97d243a9622832daba5ef94b83d8ad3a9325e9e4a4bf5170b)
(br 134
(k 7 12 0x45cc322e2a487919874b0fd2a4df2f22e6191b25d3931832e468b98e4e21c8e86f21df261a555209b2b48c2a63b1b2468daf491a367d5b94130dfb3d0f27e9054990546d6e3e5056184aa6cb7212a991c7c1fd2656d36548cb568671fc9eadc9aa5ca9126378f6425174ccc7274aac4618959d9339792b28257e632f3f62e5064715)
(k 8 12 0x13b30c9e8633ebe461a662b53d5894d2b4bd3f62b171272a54e3e456ac666152794d484cfe3e2b4bd8ac8c1e46312631c9d5a18c8a9e4615e898a928b9f2792567c88ad0e2e50e66639e93d7ec2c958af28e4644854c8c3f96e54cf451a5f335391d10b3d06b3394733588b117ca71059c9053f934272953398c55e3a12a5ac74ad296bd9291d14e49af672790f2fd85d4c5b98623a82cec5bc8c30cb73f67b2f0c24f55317538a9213054740c68799c8c214a910b3d3fc5d624ed2f48c5497b531fa5ec5e022dc414b113d4ba54c62fdfb3527a7e8792557b490de2a4613f86f45c5e171b))))
(br 97
(br 84
(k 8 12 0x91cfc91d4cf927ed512b0d1ab2b09547497ab66e2b47d91d53517a5a55fe29aad14d3fa561b151364588b24c7ca2e9b3c8931178e8cb1ab59969171948bb567a7f4ac2c4d9161fa7f8d8950fe35a5a7d7fc044c89726440ab4f226432a0499a7a7511718d0249ab5461014f5364f61a5b13f4ad3345546ad0fd3ab550e0ea318ca2473f45ca32bc6c5192e3fbfc4388fa172d3a8759eb548fa2a063329fc7d9ec352aa71364287fcb47fc74197613fc352a1fc86a1c8d9fe86899c34ff338ff2370d3fa6cfab1)
(br 124
(k 8 12 0x22d2b1475312b0d0b728d2ad514a0cb205467f568256fb5693b54486d7c3a8c68bd0d467f4ac5420b2d10545c8bd851e6acf54a07f4aa3d5b0b12d5189350848d15479ab3d0a3254a9c151f2d52c0411f05529155684f51e43ce4da28d0242c2d947511464d93348d2b3f87f85cf41029b5195921b3d3fc54958639a8813fd3611f2d11f3d85a5d2aa721a454ad15a751f4a491542c38cce9e65a151e1f4429515262aad4089e8ff0a28f429373fd0d8a9fc479fe86a5d2ab1)
(k 8 12 0x2227f9fc1fe723552ea71622c5ff331058d896addab1f0ad4b41fe6e6acf6721ab2d1ab3d4bc2c26f3d85856c2cb716f9e99623152164f6024087916a26d4d528a52d5fb0113665a7a4745b9373d5884dac4a785a041fc278b6b79e84f8594326c4591e3f9373d80a5696032bec5b3fa6695136568794588f1fd2b0b42847a94ad08e95a8f11d7dbfcfe950b73ec4aa6e9a8e9fa1f6519fc28cfe9b3f55a818ac5c1fc974a8fd3545192e2727f5ba6a955386b21c2691222e6156a8c28c7f9c8634ba544d92a4d5193092eb199845ce442697234163e15a891463f55a81117af9235ba562b0d)))
(br 101
(br 73
(k 7 10 0x12f27a2c4cf1712e3fc2c4b8fecf22e7c9173e67a45cbd3e59e2a61658d1491a0a9f9057c842d4e951024292ab18b9055e885a54b13f8a909ecd49da2ea953a55468f2468b88b9786149ca95887d2543eac67a12f651466112a5194b3d6793b2672f1fb1748e2b0d)
(k 8 12 0xff1fd010954795f0b0a94d8f94788da6c46d619e9158ea3e2eb115e4b897409fecf1121e495539622f52b11f178583c8a68109b3e52f3c92a58c359f3310131a7e0fa53cf5f229d018b83da9c4f4c6b1031cf43197a8f95c2e8a1622f616638d826c5498e7a1ee2aa722a13653c5d41454c6b18690117b0b1623f8bd808bd85a6c272f92f61618d52a77f84dc5cbd136ff0af1fd36425410ec4d682814bc359f2324e54840c9ca95888f8083aa3d0d8a895294548ad7c9d47cc05fe204ff0ff458ad282fd40c5c7f902f907f4a8a545830ab49540c359ea3))
(br 81
(k 7 12 0x1fe5ba9cb140421cb197a460d59ea9cb15bc34a5962254fd80c5c6a94a3a8757f8a88eaad4396e8f8b71ab179e88f29d62053d34da7ec5e02a90f91330d9785498dfe3f4a94bc7cadc3a902498b0b546adccc7179e88bc349e95af92a5623e456c3418df286adc47499a6e9cab5f22733b5361aff136a18751fa815b85747420536a723a7c9fc86ac4c6204939fb0d49c5e2afb)
(br 125
(k 8 12 0xb70633e57f0b09cadca99e8ff99a9c298952fcc6cf0bf8599e254b127254a9c58aa70b08ea153950d16cf31831be4bd0bd4486353962ff2167f97a3fc2167a56a05f21172f86b3e669b22e4748ac5d521e57a42d1522b4f27a2562a56ce5f254c2557b0b11d5f99e2fc53a567a4f51d58a2b1710a454958e8da0b6b13e8b14251d21667ce51556be5021392dadc4f54ea929a9ebe5aa185272a45496e2dca9a9a9c29c22c992f54e610d5264bd53aa65f330c2cf0ad2569a8bc561a93)
(k 8 15 0x20456be4a919ebd0ad4ec40b3df225429a062e33c955eccc7fa368292d475326795220453c15f21747fa547f93c8292a7fcac338cf82d4d7b230b14091e22d337fa3623d1b25458912818b8a72c55214a42cf4589399e9f458ab5f21f48133c3392e892373d143a2a3611633ce6a7055e98c4a9171fa96a7b2b548954b482917273059e9b47d2a68b93982ab5f24bd4b22a9ca54a9a8a54e73055e84acac3c8a74aaf4272ad82be47ea7a3f543a789544c5c1f2af359625f92a12b178e8af3e87cc1517569fa3f5391e49ca557b5340858a0aa712e5b95e4bcfd2733d54cac2fd3d318ea2bc268daa782be5aa93))))))
(br 90
(br 89
(br 103
(k 7 11 0x28a869ac33aac11731a35461ec8b1a2414c6a3a98ad28e1a10aa37f9572b11a3d8630638ba350219d19122fd55823517430a1aa27f4a89d9fd473f0a33f8a346cadfe264950819ea2a28cc28d86b2c5693d7e86319679196254c62b41be92cb3c9ce8a264cb19639916957f891264292cb3ca540e6923f47d2924d488525968898d2a670954c85d0bad10bb497ea2d570b)
(br 83
(k 7 10 0x3fc22e16ab11a8c95d85c6c2262e122ab8588dcbd3b3fc55c2cf6fd23611fafc8d3b3d88143454c8c9d91a54a321533b7ec6d0e1fa81237617fa8c22b0d9188d112469be2e1bc2030545cdf1b8589da036120a4a8e66f7f837a230b2167ea2442ce69125d56cb)
(k 8 12 0xab1414e6462ae2295117868fd445567f8a311aad1567fc452a2ac7e91a37bfd960ad61c5d0d1462229528d96ff3fc54a491b3fe4a49549444526367fbf67a25d962b4cb82840ab47fa92cb2367fc452a3fcab237051224c941568790f75112f1b19e22950793986f8d8797f84452a3c9bc9755b2d130b22e32d862661619717147231fb0b409231330b12a3790ebd2769787f9194b1324ad76167b8d888a0e8da6c8ba222128dcf52d97aa42228d952993392f0b0cb19e2e102672929910a9785bf44c8ae9e45ed462242dfa895591b23630a6428e6685c4420b1b42846c6d46659fdff01)))
(br 97
(k 8 14 0x1052a31107f2ae23152221973d989118a86596f311571144c2c88923416964f50b5450a8a884d0c2ae235142ce64f48d109a1aa3114bac44c5114482fa14cb1c438cfc36abb31628cb8093118a44c44469fb018a8c528245c545884f4558aab13162a029923a9ea023f4ad2262aa340933263511cc44c2c39a4701045add12588ad29ab70f2a8c44ff154ac5ca0a7229aad4e49c9fa7f8a90532c8f9c419d1e265162649743a058a11ea311e424e29732c6596e9558c344b91b528929961b55b311ff118a89ec8d150a4bf43fcf536a58089b25e8b25ca69514c63a585314064626f3d88a1c22f314586d3f92e0e62b857559c50ea36288708ba947f65a6c2158a45c874da8c23f0d38a5d62a9)
(br 81
(br 104
(k 7 11 0xa924e54ac49396ecf2864f51d888af4b6728910e585390da2ea3cf24453944b149d9230ff3b10a54513055b87b1015b9fa892c41c51e4591d44b155611252a5a8ed444494a469fb011125490ac50895b88d54a9e2f1b1155b949436762c445912c5558ab13b2ae7ab110e2728955b162215144b1488c562efb)
(k 8 13 0xff4440e25bc4557151517f96ea707f9fd96cf11b9796e2031b918b291b011f665b14429f665a76b104b17c639da9dfe46cb72ad23055cf52d58865cc58aff95aa4a0844a1d1f0b73f5033d538cb48e2a3fd230a99788b0be658e2a98ecc47fa4741628810e2459414f502cb678a732c7d996771fe5848d91f84d3646a958c3432d12205234c488a267a32c1f665d36a28108d6588d9191b0aecb1973352aa56232c2a311448cb98a2c14ecb0d221d631b988a6a1cdaa96282c49b2dca99e8848a5226a33d46854a95fb1b102548da7e8a714eff46b2e0218b412c458a4a234b188bec0b1a8d0d232b823cd653a3486ac4c610ac5224b155b2e2a2829524e46871236a2057a1bfd0d4588c954a89519f9c4a198c8ca024aea28d101469434ce82fd40b2d9f17))
(br 101
(k 8 12 0x2dc18b2b55cbccf25e67c14868c595bfc97889454a2cc6570b07f588449cc55c5616678ff42cc521639ac5523fc7f20b0112e254ff0b12ecf5e95b15626cab4ac541369539c2c45a0ac522a578ab23c85a24219531539ac4578489755452aab3989925516cf8bd0c5492f5ea3a0e653af50d678ab2c41cd5667a544d8895599ebd8589b22c254ceab0b113646a24de1231509a7e8f289558b110b2c5024aa9c4090b5452aab679ce2f3322a0c67f8599e2153121667ce5fe40457cf453956b119e4cd628aa562e16e8b8c6a70c67f11b31ac5521fd0b0f65593d31a9ccf0fe98a02ff2171b5e8b0cf51507f4a91a4bb3c1ac469e66229679a0b1462a2a21263939612134d54ac61b23)
(br 85
(br 145
(k 7 11 0x58a2a859cc1cd62a90b7538b76798a4f541808a946c45457a373d319528f58c5c2b49eadd4e1324aadd9e0733c9533112e3cd058a2a438c1d630d1118583cabce25b88f11233add4ebd12e455014d89585867962712a4c58382a4d701152b129c3c92ec50589dcaf92a370b478a733c48abc489cd6ed1)
(k 8 12 0x4f48098a58c442c622fb13113197c5412b415165ecf8b888cc42a62315959110cf2267afd68c2c4f54e6296246d0b0858dd6d1229c6b4154a42d9e4447e96f0b2021a30b9cc6c5398b4d18a80c1c7e9a27db3ce75317a4751168a2e54d17808a9c463e2f4d117a22afd689e42b498a568539a561645c42d1e4bb458a10b39a5444a2b1712e47a0ed1588970950ad4ac2ce71712a3f516254e6255f6d167d0c4345899ed18e84bd4ebd18a67962d188880a247ea9c97b144bac63612a8f0ad9793d296361031533dfb1711e44af44489122d9e27a2c62292cc44595f1547b461733))
(k 8 12 0x13223d1b9e9ac4c9e4b1414918e61ff1146cc69511b318952a4e61531b9888f1fa738a83f4c68f46d4b1707d14a71539121514e5128f1539caa2546031b828631cc4e512992dd2abd16e0f23591158c541dcc52324753478b1544791128b7f84298c9e9625ea0a8b9cc1ecc65ea2f3108b47a944e482d74c7238db442de162dd8a2233d098af6167325e859ff33539110e72f117435faa709cd4cc6b76782f4f65ba9cc50738b87f7fc548885ec44a5223157fccc45cbd3462a1fe95344bd0e71798c2d36fb))))))
(br 87
(br 126
(k 8 12 0x1a2ab33c689461a254b16a628d6e67c4410934556c5167018d84cca355926c517a215a2cf7dcbc3567a8a851b144496621547018d8544bf4f5261568551b1449846cf4e6cf0e6504bf4990d204d151c55f62cd33224c529c4091acf052b56666b0d6628912354e558459034367a8d97171965599e39926404a919e818b9112a68122f1b3556633c2659e732366aacda24548aa0424d4aa90c6454cf39b4445d2b54d022ee214de99123178d899222a96aaccd619e6aa2c689158baac5e91145e2a1454d956812f59e732565e8898ba4c2a4d62e85d1ac1e692cf3993d526360a99e9ac88a02936aace5e22aab068c55566309ccdd535ea4c3a8a1345016aacd7f0b)
(br 133
(k 8 13 0xcb22c499966d196cf1963988d2b52632c3ca4cda0f258cad2e32c932ac631632b91aa4918e62ac29d3247a4cf248ccf26f31828ab24d7ebd085354c622c9b3999e2f4b12a43aa444b4fa5ea6e46d11262fc8f62a5e1cc4e66e935b8b112691aa68f0b14f4fa2fd7aab8883697e3ea44c50f25f8ad82a4daa2443e90ab10a99e9633365be44155a32d2f414bf15a6584c9f48d2f4ad399e68a2fd0504894ed1828638bcf43d9327d234ad0f231af63622e4c9e446932bf1314cc15aab3)
(k 8 12 0x29c51a5e49539a98a34be1acf20a628a35b93328cb39785ec04314daa32ce2f1b0b72ae7a2a4d15898a0a9314ea5ea4cb7038a4ca32158aab7c8d11562b479498e6f967bec1f2b112f54b15565b8598da2cd530106f18d22549337cb147cac62e15686cacb30559032f8b87928c55a45f2205633367b2c599965581c61a68952ab32d6206aaa562ab8f85490a2c48511e4bcb149aa4e2ab1f254b2d8a10d97839cbe4a9b10d51a34264b186b2c2c61a68aad9e156a92ccd129b1b1a226a8d59b560323)))
(br 81
(br 139
(k 8 12 0x30c55a24a510e1598da34d531acc619112ad1208898e368d0a921622d55994b3d0d5435f6214a9618a96584995b5b9568b34512445510c32f8c365a2c5349fa3622d973d88aa54ac506aa94899d86aacc5992554a945983450ab710aab9ea26361562a586a51aab365c044444dcab43516688ad40d05f6057a0ab4479fe22caea523440552932ad9629452c450128455a02a9204d161c544291a4891668821333a0ab456a3502cf)
(k 8 13 0x3ec11b4d27b3f5398a80a2ac31f677052a458a67a2a7fa2c25d4e244a162a2a808a7454c58e93d315157f88fa7aa7404439fe5593d61b14316369720222c32e7b1b1967d9873f62a94458c39fc5622a91aa0f7011aa3da9e5e14ed506aced4e80c6d6e23695a9dfe266ff67acc30d4e8090a2dcc312e5093214bb7d251b44aad8a21c8dadc8ab0cab044ade028516e2658625c8da2556c588830e7e05f44aaeb6c511b5b8b39d81ee773f61a9c4be37016a99ed1))
(br 95
(k 6 8 0x2a68bb1445e02b301ce5eab62bec2229c9c48a855c4667496288bc6e02c30972953618c8b22280a955645497618753fc3aaad670b)
(k 8 14 0x30c88acd1f14a2928dc444c9563ac25670b27e3451145c544d8fb498339164bccc931cd56658a726c33a129325c4ba2d86c50812ad1b6199615639ace17010935b852a6c938586891b88b148ac2d0155824e2280c5c24d4a4bc2d962dcab25e14f1b202cb46c5c53bfc53b54559fe6a9011fe55d25162aca4c44a9ae2b2c063645c992b6ab84c2d6642cc529d61424a10a759a7e8ab44628c5a49962354f1121614a8b46e2f0161cf48590b84825d8aab0ab35616b30a4ace1622c97a5d8a2354ec36881574959c2d150a4996b38584d32d2630d4f3d888c30b34f48d65819ccba6cf52f61c5c156cb10a7359c2e02790e645cd1223331cd8a49855b148ec55f645427b3b8d888c6daaa725f01599112669e91b59a9c83a2e8ea22c5223152368bc058687))))))))
(br 126
(br 133
(br 102
(br 89
(k 8 11 0x93a2e5f24e8da0c49cc72bd1b50a9c50a720a78ba866b0912f14f179ec0453a4a1113061a972024a67a29ca120672af938a895150c9450a9c45d25a29279ec058e445015448690680b04948a788a02af99d7c978b7cad1714e80cbd8e0cf45aacc70c714cb719c86156cf45a064e10d53b06674111f45aa224f3510255c5c92b1c8bc36824341fd6e2369133c5c9a88b25e1a8322e9ac944d50d48942a79484a69f352b62854f1784925054aae4a94b1c174d519e67458fe214891425d6386f4bccf39c5e034b)
(br 73
(k 7 10 0x27cbf15a7f05ecdd3e5f85095a9f203173fb0445d0d25686a2e2a4349f10d6a9028b60c9c4a5274cd7a4f84fcce5622cc152c60cce1a9717a4fa561c533868bd22e8140512222710e30d45e2a152409ab2b11240af49b9031727a4ce830d60abc5094e28280abd1214e670fe559525f941579c62ac7)
(k 8 14 0x86abc5788ba1aaf60937434c78a886a9d9e8b022c819a9394461a839390d18283c5c418978f97e4faf6361d553504448cf40867a066a304712044be828986a0c495299a929869114a65621b2f4ac112c133e827dc5ec621a8bcde3673578a0c5ca0c342f4fe57a1a94a0307063a0899549015062e4dd3e112af07f20c4c922739ba7d7ac11292062e304ad8687310244b044dd5e715eb3e664548aabc80c1d8e9b18e4f92e11622c9b1c5231507d39a66973a871244a125d4e204910a0a655e0e33345c5c4c89ca0511938ad08bab8af22e829999c359eab)))
(br 95
(k 8 13 0x45553107a9aacc30eab3037c1c88a02a54d88bc6d15618869bc86adc86ccc2456e948918bc6d667f10620cc38d89ba92c51d501146660b7469fc346922ae027559a2c99966435869703ea6d52284a92b5160fb0d46cd559b042f41d55242c1c429171555860d8c8b98283ccc8394145d15b188f214429171515242c1e66ab318549d43462a3154aab41860c340e3158b92725d3245516bd1539c90a8ab45262933318268a670d1424c880a65261a3493a94940666d50fe445014b4eb1b59abc07152af53655883a6c8b3a8428ea9b22c26c92a53633ad0cc621447c34541afc9cc6294a0a365214268a362e7f11b2934b4d9253451a293254b8a4ab516755984555e345668d202388949c5018b83c9c42f4f2613064aa50da6a8972126d388751f46d60a8526c7)
(br 60
(br 165
(k 8 12 0x45455986a533c67a0445c342828955af45399e2050d3f86f2a6a4b3c40a1a7fa0929116ab46e02b30b345d361fe679cc628514499e8b55b4412645ca4e24352e8386529d6629d070fe4a51b978a78bace0241c265561bc7f6aacda2a90a52b467926a7458ad22e8b869525e8810febd17a8bc34265ab0159b0420268a255626c83aace6182a7182a9141404de3fa9526071a8a824a51780a948b89ec5e0214e47c5e92c161951304a48be53d0446b4444c04272688eebe1bc938b9fca8982689254b52945e031f10d5268245c75608549bca768827ca51780cbd66c7)
(br 151
(k 8 13 0xbd15686acc6193e5446759c6c29d6609f0d6784194f418aa362cccf93a2c5256622c55c6d17808b32722ad668b68aa445d361bd668d8456830d46ca0c9d16c1045d061a264ad1d4d5599415e83884d906599d6931140552971820ea67c346099f174d84097b4144440953015585599ed115622d9e3ac344555657527454809a28567c5d0622ad10a71c5170d28255cac839418a94a50583174994110b011aad122e4a50da081d4e701434a0c5e5a6f22e5e90d67a0c35532526525e94186a5c80873a492b0e74994820e6711272d18687513268a4dab5f59abc41cc120eab39854c1ca0a02a5202c149868a0307222526822a49780a94a0941afb058640446a9c4994e6f0df5f089a0a5224ca213c1749a429bcea97222126a9688a980aad66c7)
(k 8 14 0xb3434d11fe598ff8a88167a2c86a0268c9c4f90286966454ab22e55acda31b16a40867a9445a9e1a46c8da4f174348d89786a953e22a7f46d2721a6aa5d66c118268a02304afc5622304d140480ca64e445010ab59b4636a9093a4c83a494144501306ba4088ac44c1548a90c14990681101304e6202ab2a49f22a8141c6c80820d9e81a0cce2e24f292668b9f68112e8ad0445b0499a3646eb622c636099f11868359024bc7d2b2823552e57d4140c9c8b90245daa4461b3325220e2f1b598932ac46e2e55c5449ce649d06cf07b86837a66360ea996aacda2af15e2a52e2045ad042ad6b0183853c442bd5649d2661c054a0e6af11f4da4e4ba9423d86b5186a96091747c4b9568dbfc4991a304854bd7d66c7)))
(br 53
(br 158
(k 8 14 0xb320e1bd6619d094b8b3455173314a4b99622e99aa66725d56405551a34f24a3454f1f3fd671b21a41c45a2b372230d9989f22c80c5cd106710155a5e5e8face36b516614e8b0cb30c8b57cfea908b378feb310d52a7e662a452a7cb38db0486a561119cc34d120ea920c679cea61cd532932935445911344eb0d21b1f252afcad6656cc14555325e1a32f54e5ab38d860a4d3508aa04c144656a9132449522d4a940827952a51f707455222568ad05830d2368a99ed1b1848c3488a02a9065c3454b56beb310d4b95f2567554b0480917a0c1c444d13a9418bc5666af0af30536215561824fa6c42912ab398af222809a2a914a2a4eac1498a91530706722cc280a9418c755287d54b058647cff08d53a0246cde182754b896aa5572f1513051f2bef75f52d66c7)
(k 8 12 0x13ebd3441be92b32ac68a822ce230d22280aa41f74988b04459155498214980aa4c10ce1bcab54c45671b0ab27c44556bd22260c36662ac0df1b88a02a91265eb0566971561f667a6c4090a33d3245cbd44aace627d1711722c9fb1b3c4fa2efb41886a2caf8d1505572b45d333ed264a50d354949aa86ccd1b21a3545e9331baa90d35533afc4486b3d66af0a73451a5589695e84aa43391657a94c11114054a60d8d261525694f150e218682888612a602a530586345415252529ca4a824d517a5c04aaa02152752248da1693110d1a4a4a3545d53a3566c7))
(k 8 14 0x9b2acc32cc59c6c1cc834ccc38a880c5c4cd56d1678ab1bd2746c94a1a8dd2d668b21a52c8b4b51b59a5c27c41949504e6bd4d98614e7311b8b94186a0cc3458264ea73282a5a2c3e97a2f4d544888d24ea9759b04869a212260c347da6ebd34536283171230d112bd22ad155915304cf1418a98267c5c60c3440af4e641d15156cf19e41d1550922608cf8484f97a4095715a0c5c99a721268233e224888933d830d10a83855d05398a89cc34ab67b45064e4afc45414a450916890919484bd7e224a50da09d44a52257e2268b3d66af089558b530450aaca73983069280a944b94a25c8160a9d8614140516a52848d25c0df1780a242851622d023051246a9d66c7)))))
(br 125
(br 103
(k 7 12 0xcd2d48893d8b9534365e297194551d434d110d97c46660296bb2f2fe670d086d748197c5d8214e5a97b3314f1766a2c27f0d94a2e21a68ce4852120e240ca62e888949c55386aae730889cd7a445a20838893c1e6227386cce5e25ebd08d54ce60cabd4348149c5d9aaf)
(br 98
(k 8 12 0x4bc8ea228b9fc2fe2e979174bc1973f4bcd71152a2c9489f0c39fa1cbf8884397f111564397e1fd8610e7f4fca62e08722e22a597c6c6884fccc4553f1b888619fc27e2a8b8b8d11cc44a2e5eb516e5597e3463a24cbf8b87327e45eb65393f152a535a0c4fd061167135957330d1436664a50d4467e9397abc46cd54bd3f27e97d24389122b489294b3378891d14a354195272f25e1c46d94b0e7f11549274fc4fd0948cbc99a362bd1b978292d554cec4ee7254cbe7f118690d46c9fa668d86acfe5f1109ba24b0c9d566a92f8dc75a250511056d52a54fe233d2366a91b0af27d0aab3551283d444594a368559268b1b49f93830c9f38922a527f0754ca45580fe9f9bc6e22a0848a2ca90a9389229f94c562ea3)
(br 138
(k 8 11 0x4ac5f94661b1c156a35ab448d91b6095e22459518af334a30a74f92646d873f548578ab99a36cd5e84dd3e55ad4af26e8d9372ad6aa36885f99b4313f9da8cc363c443193e55863a1ccd0c64d9fe8652d3d418c124ecd282358a0c9d7e66abd26129549fc4790ec761844ad49b89f31c3fa064a2ac17cae53b1e4f4104f8fe53c6cc795c446390243481568a12965aa063a2dc5a94e3f98c5f95e93468ad18e6b1fc934f821984a114e8161ca54717)
(k 8 10 0x7f22c8b87349ca99787312f9faa4d62f57eaf22283a6a1cd4b49c569873f86836ab445a947306d5694b4b15a2b54b278b888911285873f54a8c868c74fc186a99fcbc152a3978c72a5871b888a5186c10a330e365ccc39fc462e09f86b051d28e2ae5e304cd5e897b05523053f119988b1cc4fccc61aa424e5eaf0891ed064fc9f94a7961b1c638579512d69a818b8409532f0614088d354db170c7434da0e31128552c39fa8e52a7))))
(br 127
(k 8 13 0xde4446f9ea3e23ecd0b64463ea3998558f6cd147290f62848151cf58ea714b4b83aa532f085358f33d638a89834b2233d0a9a5ca54629253a8d8a2a4c11834b296a31294455243488d2546c50f260860c5c4ad2e60aa546a799b0c2a4fe538c16793b0c34f93b2d4c354b1454a76a722e434b39db3c4a61a314a733e2f4b51b2c61a969e89720ca48a141acc5269717518c7106b334426749598a3166b563852547298b9a31544888af4d131ccb0756384a696a9252c73cb0c2a4524de972228aa52c797825ca96ab1e7ab317a6388f8449427b94c6566cd039ca519297153048c92995a5d521d47b27ea49528d276a49619fa0c975994d4453d14d4ee33150cd52c974695a2348154ca58ea35389f344a4a2268879658bf61aa45262214e912851908329e7f1154a8d8b1b)
(k 8 12 0x4552909394c942ae2a6282fd4b3fa8cc58ba5218e54d3b5993b51c741aaaf9988d27c66af56611a4f842a7e2b3324b4b51c5e031b12962a025a982266931334ac94c6d52c54b8a9434d140454a1a46da2c50bf99a36504a110ad108f2ae668d9c58a2fcab46e03175189ca829dcbc97c54294a93c947294058ec308099eb32a6969e8579533d9480d73d80aa4a99014b4558c540d0666af8b8b316a61c344f95646d8667c744f92617caf1412ae669f628578814a4ab10b414fccd4b8088113e0eb094a5033367c5d46cb))))
(br 132
(br 133
(br 99
(br 96
(k 7 10 0x24cc34a87d30d632d0ad1267d5887d5f98c4f4934a84aa4d7e0ad47b0c9358c5c9782a5264bd664d1261b58656a3d2a12e47b0d62751472c52a2bcc30e6b33a84789330cb326a567a49c4ab0c4aacc9ca4cda0614dd4c588eab330d5b0511e1f52f414954d93747c9ecbc409430511e4fa5526bd)
(k 8 13 0x3342fd22bd0bf2f52659a342f54e588b1558bd2c5262fd669516a4457a4cd362728d2f44a97a6d11a2fd7b1505fcdd7a235052f64af94989722a4ba3413539a5d1ab122a4bad5868f0ea49cf68a9151d5f249c730eacd0fe3aa66970ea3592a1d59b150733aa0a23e97a867566be53625e66be49719a4bca497c5466a5e7501c4ef431e52eb155850ebe732a43a92f539b408b369d65e58c5458be58625c3aa0a979435f89758d6c25e0b250819492d504ea4a5629559ab42c522548bf4695a15d4aaac4692aa712aa911e1cc3ab0d2aad36856a2c9b14e2c4f69366858a4c23d2a25552c316266aba26258d763e1d4b197aad2e24ca70bf368faab15e8d156498135024b4ea9b66aa40f69b30c7120a66a9ea24bc4d916cd3aab5f20754bb340eacd4bac44d8752c52ead25a15130a9d9a4a5175fa34368b196a5566d5))
(br 87
(br 89
(k 8 11 0x1050bd4c899658659d55a7927a8283eb04ad5f8ad3c90503cd2e4aad20a52d3355d9ac122e82b2ea6810a5c9495cbd3220a7d65840d5c4be8a336ae5f135a5c944c92ecb56ca414e57a5a0a668856892f10a284da21523052fc269063054ecd9a8264d74b296cd2fc29ccb9ec162f1b1294b62e15a469243a932469266d9781fd02ad828992b48d5f826a4c4b926ad117408933686d1fceaa90f93aa528ba359ad5)
(br 124
(k 8 12 0x17a6687536a72ab304cb35447956514e6123279c86689182c9daa93041a3cfe20c93489623559a048c7d06d507b2f4fe2c49348c96961cc336226a8489d4b192aaccbabd4ca9a6e558ab6a88287d2b5026ab2c958ee8299a1f4bd6284468a7d33562abab953126d524a1b4cd0ea916aaae9723035cde7a6692f0939bb355a16266cdc0c68b9f67a66a05822c46b3355618d170549ae7a97af44de7a1f4bd92aad1e24b2f335aa106478a93e88b9ad0b3d25a4f4713eac59733)
(br 104
(k 7 11 0x2f47d0fa5ec6c9e88acf636850ba368915e845e6627ab5559746d0f248af62a0db5d4b492af6468f10a20cba5e882a0cda2c62a54d9e2f4ab17a96925aec1496ac646b706d9682969336d7424d0a48cb646d5)
(br 139
(k 7 10 0x32c41c6c8d9aa284833a8d562926415966d15a2ac932b65e1cc5b8e21b50a838d8a1a66852b597151531033365b3ca9a861f4bd28a9e9cc638d8bf2c497a36cd998810ad4f50305102b16589f16226737669cd26c1)
(k 8 14 0x2c4cd11a568bf3686d66cc433532498b12fccd31b042acda56a5a2ad2d588ab5f8632aeab66c8c1f4ad6795633cc19e86d314919f48daaead82832d9e7d58894c8c9bb3c930b142aad9a9f040c8c679833322a91982734d8c120aad498b1334995583e95b330852467d5898d961cc930932ad1e4c96e659833d1aa499564b47d65ac41ccabab84bab4d530666cd54caca1a66b486d9899e2b499919821b4c19e891a046126291a44c18288318c45a4c92c8d7e246b7252993059a23c23cc1999ad2f1229889360c144a5325b982cd958cf2228d99e2a499a4d833d07f2d64a495220daad9899e26c4d922831029360c1424667a6d321372333d6e2647d1264cd368160b36a6bd)))))
(br 102
(k 8 13 0x2acd5058d5d566abe415ab355836acdaa20c40a522b494add115585facdaa6d1662cd9eb54582dd262dd668116688ca4499392533559b54ff270f9558126bd3fc8c9713545d561cd7acf4c8f933c7c96611755cfe9b67a0422e816789aa5d26455161029559ca4454b33e5162220e2cf95be49793e27d9f354baad5a1fc3e51719e4faf5364992b4b88b9bccf1269f398bf10232a7c53b3c5f99f6b45cdd824ad1715a4bd4e22e6f55be44d5173797e45cfeb36accc999564ccab4f93308b5baad7a304aaa2aab8b9350ea45d35539b49aa2f332d5671b)
(br 96
(k 8 13 0xb326e409aa47be46a8952fd326789ea645893d3547f4ad7ccf958318ea11e953f92d4f5635f09f58b3df211e952fc4f6867f8b84f88f979ac3f8cb47a557b3309c9fc9a3a83f9d52a4956224c82a2c27d627315a36cd44cd360db0549be44992abd9b90507f49a55351354b53d58a0af912682af49ca4a4ce7a4c52d4f62f6115a5e9962629c931b2af60a2d4951f4ad58d4d1e0934aa9ca92c41011d52a5fd74da96acdab271660fe992cc9f9e8611d42fd664fcf4da162631d55a11e538fe6d14e23ca7458fead1364bd4e4793e11ea7458599347d166630b561a3cff3d8b853cbc20c95399169f23c4a88f829fd7b1b)
(k 7 13 0x16633d164bccc599152cce64b98a09782b2c65accfe19705679632708b13e732cc975398a16f23454972ccfe58c6c0c3479967f8a96619647a544951eb14b99e2ac559966307f4aa0a32d6273156b393cac2accf47867a3c9199eb79383daf45eaac42ace36d124e058c54cf3995122d67279781a2859e97a56c544f4ad3face3717)))))
(br 125
(br 103
(k 7 12 0x444cb25e99a2c7c9192325fccd16c10ad7c8a72d4479f33345b343e52f25e94cac06d334e30d97cfd2601fe7b3f7cc952b0bd52c6692639cfe4a8ccbc56a5e658b5a5ca6a61a265ac468c4441cc132d6266be45e8ab495f26882b5362b58b2986cbe6613648ac48d13646a0446936bd16e2dcab48936d121a215a2345622f59b332ca588bd66a5e305064bc5eb352665cfe46af)
(br 98
(k 7 11 0x6d02b4e651a7c56b0e7e2b646a91630d07b4f95648d6e4bc4f8be86c8d46d117a5896e41d561ed0797851836ab6a69f8292f0499d65f0d25628e4e28c42b2e66ab7c882ab55d12655aa482956f915baeb444995255a530d16e56af646af)
(br 88
(k 8 12 0xa924648c9c498f95353f330ab549f2cd049e0b3d4a9521c54d3061a27c83aada2b51234a9526882de9a7186882cac3192707d93ade9b0d24629a86a7e66f9608a91265bbe59a7f13f2355248d294f48d68846d361a2a48abe491a5f0d6092f48c206470d2464fc55c9d3397be59aa316a12242a67353e8ab0ab66c8d5253455ccc5ba0f298683ec442de9a4ccfa42c8da228d3348c5ba675312f3ac341c59a0e3333eaadf2af2226095d2a5aa51895aba66a4e7b4544ad3388c1c2b66693be5562545a8e2254a3ab4fe8f0fe41ede54a3586c7)
(br 83
(k 8 12 0xc328c4d6664d6362a65598737638cd28ec113331e8f1595831e7a9f13d63b0e7f1127e608c14f953334af16e93b057a2ac4a49ecfd2ac363c1430d8e578a38a8a32be5619b4799831a8cab18e66d1e4ef910d3f9274f8cb23665d65059f85350d3fc55056083061a455f2435535f0f94362a54cfd4626a3061a7ca3c51cfc4351e254bd2a50d46e7f156688abe4a90f6bd57c8c152735a85e9ed5e27ea951895434a9926bd1465ea1ab712661946a9608c149c23d26af24e548a966a8df217aaf0a99f923869b454d7a12a4599a931169f86b041d4bd4985eaa52760860cf59af9998bd14693ad498aa6532f)
(k 7 12 0x10d18468a1a732a54b06aa44a39c86d3450d2f4c22f479244999223d5145515a23d1a2b4e26d398489470713d889aa6d54cfc355a286c9c28e562d5a26396e2a4c76183368f2b15e66cfd2649c93a66cd28caf10d5198621a9517ead334c7a39fdf229e5364e43486b367ea30ad2f446a8c86b367eaf15a4699a13f94a8ccd958af15e5bb35f21231b0ee4f96b4d1414a8bf2569ac1869fe4715)))))
(br 101
(k 8 11 0x3f946b10f951b3c22ea3588b1246a367c341fd62406471b22e97845ce695156a9152a3588a312f55aa58a21b233f840a8d9eb5016e9913ea935c5e021292ad3f3313397c8c5593ea362891133918b726e2e8109b3161a21556f90ab998b71533eaac94a672348aa4a988546d27918c50ab48d527d1aa8b8f955a16669f5889b28c4bcb14dccc5193549e462ae669f252b313355be415a40a6e661632791c359eaf)
(br 97
(k 6 10 0x58ccc4789586a8c58a471b047a7f17435468d8a34344ba548daa5621464b9c48dc5c4ba36a916238c358ab512a3584b8e651a668d13635656a94984ace64b9c44aaa445e568da3562c7)
(k 8 13 0x930fe1fd9a5198eb133c638c7498949fcc758a541d4cd2561a6aa521334ac34d54a494a66cd5882572951b344a64aaf678335372908d5783fa6d9ad5808b121acf162266b166a5c5882fc358a143292670113319f5749d024f952b166a8c28cea9485ac3497b449f2524fb359e4d46ac5e024b50d3348b9f286a6c4cd0a55d3366cd4689f216a7186c9c3e99a29a7d11ecd99aa5621b47d1e4850f95890a1b5335490d5a9c44b5a25ec058aaf55c8c21a334a9a9ac4c5558bf334951223f99a6392ab14046693113354cf4d62bd8a13d33ad454922c719a2167aaf58aac204a14695b62857c544f952b52144295266aad4b588a94542e8da27cb1668a946cc52980a8e2e4a44cd46d1434668cd99cd46695d146cd989a22bc5a9827f152ab5ec04434bd579352a4d126b0d51b16471b)))))
(br 102
(br 141
(br 133
(br 89
(k 7 12 0x48c5c25d2263a2e5a93424516304d59996a83037dc56a8b81f8deb545e6222e25a6f27ea6ad356521bc26753569ab29444ea950ce4b98f252665a87faac378abaeb547b63a2f011165798e2be4622c98a226d0ff39a456e26a972bc22e8d57d14449164b95f3312a2bd17469b41ed2a0dea144437cc51a1ec6f44b1daa0de952249aa2e9122c37a5c45d4244abd82a7)
(k 8 15 0x4cc9941cc1157244c72315e39a7c4ca4a4c4c148d4e3066619c39a7cbf2665aabea6bd162ab88348889223572453247caf10691a3e18d5f452454e4c491c456a1bcaf2fc4ca7e670d22a83899c1cc18093314eaf2fc1cd3e5797f554de63170c622a83a7d2f2fe66c70958b9336388889198a669904a9068b2645fa46621164c923311332388c3445af44dd0199b1c4a89b264951335fa466241e03173a84b897245aaa926a4293356a7c2153e4892e27c971ae66c7588ad26523131458994fc3422e631713e5baf499b1d4eab))
(br 125
(k 7 12 0x2f4c713615e5ba35471716e51bfc2a72327e918e63544fcda8d51c5e622f47fb1c91a6c51a6260a46a918248ca3979feb725e9fcd62222255cbc5e84f4fc8f54c8cff9992304795ea346c5c5ea2e4cd8eff8aa9c5b805b38a3caf8aa8e2e22e9b0916aaac23d56af055a3d3f91887106ab978a70652362a8f8b9fea354857831a244393f31c5547173fd8eb1)
(br 127
(k 8 11 0x8b27d2b45c54a32c71526b18e2f56ea711963952b10a5add4e202539628d1013594eb78b8b129c58d0c53c658e0d7171828b2d48b96a4fc8ca52b541ac46092b4b929a59011299fa5cc1456322333f91a9d52a31014490152562117519aaa710a51c044052a4a6932da8929354c12c45a9830116253c8d5208348e5249546b111a16d160d644a2d47011124a52206e9fd148fa45165cca7a7e832032351a9d6e15251e9251c469472992ac42a4469ae4a5ac04508c1355123052216e832ad1610146b552e1425491246b558e57432aa49fa0c639b42c6522c5134951a9e32b3)
(k 7 11 0x4c5664c547151472901c666ab8b84b9225aa7c0fa9131b1c9189120daaa916e639255484f953238ba8c8b89f1be661ab3341a4ab394ac41465aace0a2ce461522dc31ea6a9358a958aac548894f89f2dd5127846d444092ab711e46aa4ca2354b8aa8e2f01))))
(br 125
(br 138
(br 99
(k 6 9 0x2c53303fd0cf7111fe26e17070b18b9377c857a6c31a2e162168b2ae66ad0ab7c821c579f95eb129e2e4fc234a99fccdfea3)
(k 8 12 0x6096e86a4e2e26c41a9c49ab447addf21627f8b51f2b167a3c2a67e5061a26e0e33767a6df2ad1520c70b33e1a1262b59e9b29df2c1999fc2ae825698247a161034d2b4498c647b05f22b449c4488b3c478ada1c5cff9f90b1567fbe42fe16679fec119e3e4a97fa3e668b2669fa561cc305115ea4c9ca0f0d8593f2ac24d2b47956bd2830d9192b49c47ccc6089323e2255c8df224aa19cd230cf42e868b11eab29a5694560a4a50e22938babc2dcab9589faa4a0c3646234b128283a730d7f89bc949ba1ab108d2c67f11149435162acb70eac14a857d0c4fd62578319fc9360c9503418b847c9d3f21c5787f29c58a4c4dd5a879fc8c2be6eb726e30537a1a2317162ab07f2c43fb0460cfe4616343222a9152c199bfdf2a3))
(k 7 10 0x2ad2f99be44c646122d525f331611be7ac17cc3505246182f929a1d5ab3151c5c040b0546d58b891a2e22ec15195f31868930c147adc86a2e99abc2bd561833d86a8df21471763ac44ac4488b60c34c79c92b45d0d2665590649abc1ed2f3c92514e5fb54c68b20ec798822d5733116631562bd825ba0c2be725b90d6087f6aa4df30b))
(br 133
(br 147
(br 89
(k 8 14 0x125116b71f20c6899ca4ac120e0f6839e64a41c13662a0c955e4e4678f32545d4c888a74d5171359ca2d6e45d5b2904a6728b5b82d49ca2e62955687b25c5a99caf22e22244952af690b1a288b2667d254a79ed85112664cd3d3f94e41513390829e516244652be4f8de952254f3160c3497a0e24ab1568368eaad1391b49194add16ab24a2ae6f9992f1bd4e0df33101378755f9b51622f01266931421bc7b1b51aa757845a67291334a8952628953c34998a74ccc6f945cfed5080d2e4a22e2222cafabc318df074285f0f637a543d8c658c955a40449486226961fd2f2fe6751037a5c7f53cb49787b5fa2c3d89b3a926234a153abdaac7)
(br 73
(k 8 13 0x17b3112986a4614f0d22caf98cbc45e6226317434f9979234ac98c343fa66f99cab45e935948bd0cef95581b55e991569b95a973e44595e7b09f3c8fe3395f2386c4486891a651794953434ab11198a2b294586d5141b47d22e735506da9a2f2957adc4ce4a2a717989f22a622656991f49ba2c9597b339c93345c8b0ce4888b36cc41654c97a7914e6d988b1a2c44368fa538bd9e89ba2d1299ce61ac10af958a72c511183390fe5796b4594e99cc61a2acaf16e5595e8b0c64595ea74cdf2d51f229cb12bcf614e448f75b2669287b1b4af53cc4998af53be5aac7)
(k 8 12 0x18ebf1828382bd6e83982819a82dd16817c844962c116322d82a70c1b1916992624c622b586a0c578a92f45798c60a7d4e4347f4c888c356b2302bd9e99888f933d5a6a96b10d5798d8245c6abe4c70f9b0a224453960c365e2642062a29d377c99ead2460dead7cb5433d163fb04a621a6a98233c9f3c9554d456d4e527f1f2949aa2aa7186abcc783ccc3d8539171129e53b55f267a0e1d4b12d43a8b767a2d06355311171509722d5a0a66f29daaf91325688b97b3c3a85fd458e18c8357c1e662c4cf29c3193e1d5325aabe46ab)))
(k 8 13 0x8b2cd07304838b360c344c61a558952a49b9fef90e253c3421a8bb3d36255667f22e988f90e297c368288a2d5a4dc813fd2b27a67c348697a4353e2f49bb3e5641e2e4ad17435263fd0d599fc45ccf9b9fe4bc2059f5786a2d83330cf569824ce6e2dc20536ad9495613649adca0899acc9320652ad2829bb062e2dc3a902c112699cdcab7c8b71024cce259926ad045d413ccbe8a0e34141e664e43196741abb061aaf0b3ab88b8af99a6cb38389b22c409561d4ab45cccada4a4aacd5ac7))
(k 6 12 0xb72a62e4b56aa32bc13eb55881f55f0d67c9c4959e4cc2ae67010af998ab5ab3e4616a4cd9f2914627c8d5798f178a93327e0a92a98333046984b52c92529d633f9d916a331dfeb3))))
(br 99
(br 141
(br 133
(br 97
(k 8 12 0x2d43a86d53c54458dec109f5491e4284d94a5494f376088925c8babb370ea3054f2d9782ad1280d751712d22446a9e5e2adff49a59e44f8754a4de4bc754a52e2155629c750ea6f22a4f536259fe6e152d5214c10de2a5aa47a34948a93054e15aa91b4c13a92e969515a4e50a5a852cdd1f1d43f89ccdd2f47a9d830508555915304b33f84b65e113497fa14979fec14b8971128515d5292eb50859ba964bb044b971293179bc551eb1)
(k 8 12 0x27c4957a3aafc7f915304979788ba94bd152215113462a7527d7f3314e4ba6e47c974dcd63060a63068bfd3d448912a4854557e1524950a9f25d623448929c429ad050ad15392a153eb131896ac454a5abf0974e5224bd52d516a8aab4404d658852562ff4bc8394abf29a1666ab20a0b542cf5fe22c3055d539a27b978d507f22ceac11a22bd6a7ba5853c14a4bfd2e4f50510a10a895889cced294abfcaaaba68860a9c42983499d82b56a54d26528b84bb048582cbcde2d454b544a85a9369280a144c5114aab415e4a6896a3554f1f22aae87d494889635d4295aff5583ea549126c3448ac5c428ad8ac951a304854552a10a95459bc5688b2c4809ad0aab07912a52a144ab043ea464a23491689ed7eb3))
(br 127
(br 140
(k 6 8 0xa316a830fb30d463fc544a515928b330c56c56924b55d41ac454aba5e861d3459a14a396c041825d5998620cb324436b060a152c3182b35881ed2ead15229a6d8aa3546a7)
(k 8 15 0x5396280acc8aa0258b0c11f31a5d4e2048580a8c58863162c328e2afb060a6e661aaa715246ac5062a458a1412f96c04b142ccd564e42556a3691b1512a8a897c14978a9a9cb60213ba7a2e68a35628525a162a754b541b60a2029b16253aa65ac1598ab2a454c0460a9c3f94e15ca713145480c75824550a7fa5846a2480a527f29e5a950fe53c144a8fa304855488546ac5861864d0c130d13010974aa9c25a8358840c74409b54ea9041aa56225d15272a59f6a953a3547512222d4ab3eca58c37da540c12bbed2a30cfb4ce92a31255256610661bed2a7f8a94b2542d67a4f65ab316a5488942aac6195630e5a52d8225ac354a8e0211b151822b62a968854686f54acc5251a3ed52a314625b294bb0c9688554aad6343))
(k 8 11 0x414b31012c63a82aac52ca9518a893396aa55608d3f962b3286319562ad62a38a8a32ac27e2a9b02157f3355aa603171468fa0a4b5052a6024b4974544b906a958b0c20b3fa99065588328e2e1174a67ea96192710b172ac3f9195451ec308527b078b85398c9f5188ea5307558a361aa44660a2a43193f510c6a38b88f61b056218c58a0cab0aba1c44a8962539293f8b127aa71fe22c30c65583fa544284f9fcba46ac5060c71d0d693a7c8d071234ae35ac42a28d9fa9d46254a31475111eb1152a70ad2a46095b514a88f12a852b5627f61c5e2afb)))
(br 133
(br 96
(k 7 12 0x950c6bf04bd7a6b13e952fe669b1624757e0eb3d14eb10631d6ba86a2ebf52852cec7545d2a272955ea4c254b12fc2c50a4a9be2e07319d2a6f29cea092ab6beb113342afcc6b30ea152851d447a96be15a529ac75978931264bd4e890858ea1a2248114928a14a09d55a8f588fb0fe444fb3588f37cec39c5ca0a927d87f4bc8f9e9d52ac3)
(br 86
(k 7 11 0x559f645a541fd16bf1f6b12725f8a71ac294fe4fa55361ac88a5429ac445afd573324a2d48b20497917114a89712a1fd426f22c20e3dabd1a4b916615f925055124e66f12e6158acc45937494a7358468a93aa97312828b0a3514452a23c379563e5510d2248a32d47a1562c3)
(k 8 13 0x17e9b15e45ccc338a9968b10c2bf57a4c544284d12ecb5622c56ac326e55c42accc3979575754999858aac29d2a235624957e9306d33acc58a5e4f4952c51ec3a884697a29cbb2f0ab3edfe47a545e91a42afd161672f126b128657666bf57c444d82251a86ac52621493558850de955988f2145a97e2cd2a670b12fd0a12659986854ac745f89316ab330d2a6d12545d26598b119d868da889516a1c57f331622c56a688aca828599aac21a9caa52a1c525215624cd7e21454a55a2931a25a868afd0a28442b464a1bcb54aacc2542b333a4ac50ac39684890a44962ab16223c852669c9c57e9317e92acd5f07)))
(br 125
(k 8 12 0x2ac55c44ad3052a09f41a54bf3f8af23a1762ec1088a155e56aad634308b568a98883e69a5e8c6c1222458215628360a0f3b4f8ad41d562a4ab2fcb113f4dc1c9f84ad0d16ad136c17fccc49ea249d5e27e8715a608c158a7e762b4af304568ad10e7e578ad60ac49fa9e2e4fcad12ac11294967e60ac45898333296232ad2367618e66a77fa8c2a50a5690e2254616311163070b129d1aa3111959f21fe2eada88b510ab116307152162a99ec443f87f3fd114a847a147f58ab48c88d2a5620da8d2a54ea39f8a526ca91113fc4f687173fa544a912a312a5188e90d2b62e7f47ac582c3)
(k 7 11 0xab4752f12a518a346a5e214ad4b4c158c5c14398a8288a54b1568404c29b2bea5956a9518a91460ef5f45d2a9b6085aa54a324c2149728e764b656b1182404809ae5e126852bec14a9469b101978c14a893518854349da568d58aa60ec3))))
(br 141
(br 133
(br 89
(k 8 14 0x7f25e5a86934792464bab22467f25d4f0d6af9e89f2467f29e975898c0df0d4b8c647437a2c974b4a5c34f33b17e8ca960f34b2fcda174399b54b9e85ad2e3a0d557a3f3d2552f0eabf9693d25e45a54bf9a8610f226d2cbf1aa5acf48986a6402ec567a7f4a8419fd628087f5fa97170889fcaf9183d8ae7947c3ca7c318f2af9e81f50139c8e5e13c2786b122792babc15cf27fa5af49e89a9a93d868af49d2f53d4e4d4969ab0d44844c34a8912bd8c83f87336cf43faf60305)
(br 97
(k 6 10 0x4f18c3aa0a8b07f4aa0a9f0fe12e45cf44ba248888b27c639e9fd2a14f3f88b44ce60a1114a93c2bb373f8954b98d630d14e4793e13c47a25164dd4b41429e3a27c9552ca99ec04ff17)
(k 8 13 0x9193c2fd3282d4c8b1628298c14c8318e764c8ad82a7c2c56a538a72d420d2d4fccc639d92f0fa6acf491906bf165269392a67a950f24aa9c1ccd54aa253214e389128b14f1982c34318a72c5061626f27c5898d5e4cc4a8a55493e833f827d4e7914e9513eb1414e60fe2556a99c742e8854f8734a89f54cf60317029e63578a94053f231e67a053a7e473d1fe479173fd2d2a13eaea2e8313f3313f23979432a71911e2d2738bc060abd14e3aa7a1d65e58853a6499aa66f0a712a8295d58ad51e4155e63868a71628f0c62a506af8b80959198cfea725c918a798e7a978b582a3d7a14e6d2b453c340f33d24b053faf441c5d3ecb)))
(br 125
(k 8 12 0x2f6332f0a354bfc1bc9f30e2e2f4398256a67398c5d3648c4fc5e4e30c51c34bd18651c5c1330d45d472f5b92317aa8c449198630d2a2dcc351c5d533d1525b8538fe950fea9618b75e8c32f63a1d50d2f646116bd7f85fa7cc309b2ba8c4a98651a9c4d895419460c6a38e8a30b788aa22b45daca55867f8bc54466467f98628d6e1fc9b0ad8aa8e2e49c0df518ba6c7f88aade1a4f551454a8a6c5767a287315662a476a2c38b9fd2a2234d2330524e8cc342dd279e83fa6c7310d174fe8314a5652756a8e2a1cc8328c1fd2b1d2b6a3174f87527a4f50d10661c74fe14b3d51c5d52b1)
(k 8 12 0x4f96e618a323a27d1d519fe2f151664f96e6190d91a0a26b332bc9ea2a7f30ccb1521532d52e2aa38bac42dcc317f2341566415235e83fc951513e4a8da28d6e2ccfe4cca31fd533d057518ff1d2f62f0120a519664b52a445195e9314b51f166b71865cc974156652c9751d4451c654e12ac311956a8c51a6288a322548cab692b314b538fe1fd4717296919594bd66bd8a882a8c951864d88151c5c9689b25d8647546a907d255365b95252505889498cacd620db4d4752d30ca68998ea8c47533458fe0953fc8d4b618a5a54a91b499c75471714391a0a8c9193e885254979f4a895d8c9526da686d12f5ba7f231519fc163a28c7d09951a544d96e54cbe5ab312352d053f92e4152f399192548ccbc4bd253992f0559af602ff)))
(br 127
(k 8 13 0x19e33e974330ca1bec2c5662c40fe957c89586d2d86970bd858bf548286777c93e7f12a5fa2c869f2434bd45c2d36112588fe9b0c61fcea5ea1a1d4bda4c2d660b154cfc4a962f90af9dd2b0d05892b434d89545c5d87331339da960c23e64a80ccc952d53627e8ba6c3e4afc35174dccc15af93a82b69222ca98092b438bd2d860cf1fe6f430a77c87f54a862b6321865a9fccfabc8c4661a50c56a2cc37c87554d2d9618c266958e8a7041aba9650e469b943999fd5af90a728298ab2a59fd5b170a58339527fabcee620ff579186399c35f6a3)
(br 134
(k 8 13 0x266c332ca08bf2c4579165f9474d8ca72535418b849cfe998afa4f3b45d46ad13b9ca9448d1751a661fca72dc2dca7518a349d364e957cbec29526618952d5665e85ed1433d5fabd2429c8b166b597cc64e2455711648aaea52aea5941283172c6aba9e5ebd2c6aba965882f4f2b397ad55e17a8b9674b4bd57595190cfa4a5ef90b3a58955fa7a14a5e92a930fecbb384a9626327a58a7ccfab852a2e5ecf44db3c529678b97a67a2e5f4105d57ccf0e2bd294957cce6670b)
(br 155
(k 8 13 0xaf0bfaf99f332949ead4ad23a4cd4a56aa4444cf9981cd5b1193a5412a56a7b4199c5c9395e29495998af32c8b30c4a94b332e8619fc33e9333968af24e7f29658ccd5af909b9382c9961fc6b4dcf66650d331168ba4e96bd24615a8eaa5171334a895528afa4657ccf99a563a09f99a54ba266b152d5af93f856be419ef9b1867c2e673d2168b885ccd9e954590b45c475528b82c9aca57c891a6cb708f99c2d7b3d039ad62e7cac55e2dc9f15aa90ad54c8c5492b1d12a1434a9fcba13f49c8c3fb0c3fa7d5af907f2ea3a26ca922252df27f56c5d46fb)
(k 7 13 0x2661d4cf578ad938b8abe67abd2795857ccf29ce61cc9998d2a5d4b4ad7c87f056cbce7270f9296812ea5a8e95aaf8b848d37272461375f9995f3d10620ebe4ae472f166166793988ba4d1f4b5ec2c91a3a2b456c2d114765611639c9c4097e58abc0c33fa54812ea3a27c4a94349c9b4095d5aa38b8127539cc48d5f45cfea34a9751d2b5f233c99a3c3c90b40abc2bc67a174b3c85393f274a9cd7afb)))))))))))))
(br 96
(br 133
(br 124
(br 135
(br 106
(br 150
(k 8 12 0x2a66b2dc9712a254a54b84ca94b73597e4f45bc145bafe068b0a1afce21ed05266a1a5d2a41431a5d4e4f44c92e82d0d06bb27215ea6aa695238832566625c2eea68313abf8489918c2dca54a91c5d7d8cd21c6b0631b45b37943050ea18cba8299a9753a4c24c9712ea7428a7508831ec5fbfca9ab6934c95750c3cd448fa866122f3d4a8a18ba933fca1c8cea1bc831ec49906414de3daec3db453ab30755093a48c5d06321cc33947c33e7337287674a9455353947cb592e9c96f3716650d0e0a10657d2b4309723841aecba20d5f9cd5e7ac3)
(k 8 14 0x17e9d0cd958334bfa7a4cc39ba5f4d0b3668f22f5424ad234be1212f2b48e0a335330612f6965f99a52d87378cd143149797e6da682ecc367a545d90650a1c4399e4cafd3a2646312a4e94eb309d4194e20c974aaed9b35062abca7404809f69a2fc6797e43adaa14153a1863cc8c1f47949cbc0f2939585994f5b91c157a0fa3c88329e0a931064a8654154ebb1054eacd9b3905d96649c9c3ac8d2e48d7e45d061669506f5da74428dea75142548f510d19a84192a4c92eb330e476928829d4a8b14a25c8553b0c22cc34a93225d4eb3091a9e02bb32868abca52a4819069192630d4a1869526567013c84acccd1246c32470112388d140cf7da6697459661f431975262af2b48d873950853aed274bd2311e2dc6f4a94e166b724e4e12ac312ad129e47691064996630d3a2ed4ea7d444992361ce60b3d))
(br 99
(k 8 14 0x5318d030ae4bc96a7b5f3189e9e4bf8b9174cc712670143853ce60a9b0d63c97e0e3414385d8b93982a4c9e84994e631d49e8ea6b9792f22a2767296b449eccd0e82b4c1a74131825cb4ea8b8fb0d61aceb33081a6c933cc5e7a29d1782b2c4252e25d4e14e852748b879a69f429e764f62e0f27da697526063286a5968633ea3c1f4f29365ac4296794990e2920f2a79eccc29cb1a6a73373384165b3726a96a731fb58b15944de5b394793d25a751525693a872c686c3136196791ed2e16311478539e49cc151630cd34383eb4c4bc38ce50ea113d5091e539969c9e526bd)
(br 127
(k 8 12 0xbd1864cdb4344b12950e33532184cf1394aa5ea195cd45697a1875917b515d52a588599267916697668cd2a22868abd97c442f49630852a1e82294a717ad1978539395352a8f061a2cb34ad0c336caa0a9b37067ab4bd3cd26671516253d7e32ca76685f98c45c0c81a82930cd5b8bf45932d30bd58b0e6e2c424cf22cd2ecd95822e827da4cb31517db4e5f192824c9f60d64b98455cc6fb978b5aa6992a6fb5f81ad2afb21c2559a24c8b5f8a496b9bb4cd6995b933266bb1031752a5fa2ccb679032eccb099a1a4c50e66b35883fb2d43266958cf9bd64a1ac5872d)
(br 78
(br 156
(k 7 10 0x1a668a1c2fccd69a641bc814a90ec30a741986cf1322657e24c96b4d0ea510669937a08c32f4ca17a9521d43331324393748d2b828819876b12abb6792324d7a17e992f42029b9f4c22c8ca8718626cc545c154a97)
(k 8 15 0x20b030cf53a0c414de1be4626a58c0c8fa5a8cd4c2c6932341aec43a0a5e847a64952828733422e4e95c156ed31095896eb308b9b84c907358f94926a95097a4ac4329433d27b05958872e3370754a8b358a0a4391c21c834a96626f05459765a455054d4416574591b0c5b6825062a9e8a4cad33a288b264d14266a24c8330c849f661a5461b446192e5a60a8b968bd2dc4a99b332921764baf52a66cac9ea570519a2dccf4aa3f35087336671511e5d845cdd7f19b28aca33331414acac84cd69e1625157b093442f6124ca4ca28b6c32cc4252da98bd264c3a2aee47430a4adc5bc55a620c2fe2e5297a45a4c1ed2b22a8b5bb4ca29a2b3238295168305b25ed65291693266a096e68acc9e8b7a0a8ad32e895a4c14e4fa4a56d32664b9a668ace472f))
(br 71
(k 8 14 0x2dc548c6b119626523247055b9869510a8a9398286527305a9a948298630d230c331b2d622a6699ad0548c2eea626e8341596b11399bb0d2a1a622d87570c345d97511975913d9c93982d4d4b2d0d61952d28435a65179e82a8d64ca54c5a689ba872d2068bcf60a25422f3d82891cf52d4aa9c4f4754aa85860fb3589945d86652845a62f0518682939416a72d529b44557e9692e20c49afc2fc95a690955d4f54e7ad35b896a949e9394aa9d8622a8126c930f240c8141b2cc3589f44d8bf14f052552618d6210ea10819ca46889e586ad27a1fe2a5892f0798acf461ac6225b8cb0da2852a828593cce5264647927295093273232acf41e6229eac49cc16a620a2a4f2cb4e41952a24c8334e0ab71274aa5e58c449ea0a1770595c8e8abd)
(br 64
(k 8 14 0x16e58a6cb332cb191669a9cc51625b8b759a54678853156e4656218c5bc14539e67a5d14e6d0b132a828ca7a7d082b2d62257414156ecd020d5ecf18a2e92a34c7f22d7e82adc848fab1a6899a0669a9cc32c420d5e30cd353b4497a2282917659414be2a41672a59e88b4cc8297f03136b11334db3c931153cb0d5a0cf998b181a6c2de068334c82905b58f29366cdc20a5fa2c82abc2544d3157eb72128c8bab1a681f56ed11059ca967a33cb11364e51679116bf5689c87920d5e9b0794dac448d0613267a0cd3b589968add9b53)
(k 7 11 0xcb99906a7099a069b538a726e22bd06f18c10697319753618c8310341a6d96b10974157a22c9b32cd39e96d0fb4cd3610131ce54f3d36840d174185fa1da73d8a88b2869ca6c53b4c34d4e4bb2e5aa52060b7171a30325e3589b264a582a2d0610ea70d69969adc4b90e1e4955483697b3d414955389ea14955b89b20c41a5d622f4a8a725453936a2b3d2a2accb54ac3)))))))
(br 105
(br 94
(k 8 13 0x2451e7f98f3914d13ecd9bc64b095d4e53a4f45bd2e6e0d649a3d8e7fc94264a90931d542870b747a5431e8f0592866cdc4aa0a8f9188f31c23d42639d65f090419d439a549d4f83ccf51e7f89d285119784aa7c12a9f97a742ccf252d42ff05099d0e2844fbed2a2a49f3ca3e663fcb311ea527a9d29623c47cde7aa13f823d428711e3e87150cbd8f1505b8b759a765e5141cd2b0d099b3436c15063ed333452a9d4f8248dab715224d3e7913e5b8b72494b425229513e528b0a028b10680a653b05478a125e9f0d649a3d8f27)
(br 82
(br 150
(k 8 13 0x1ac4797613947a1b3d184fe951373fafc35861cdcff4a8a58de4f98f255f9d4538a7638ff4dcc74b81953f3743492bfd2a18f2f26e3787b63c957f3b27a5f93d1fc3589f2f2fe6e4bc13cfebf4e86b1f630a5424c7b36afdfe9917e4bd4e297393f84f1966b0369ae4a0da6babd4d1e2fc1f46b92dbc5a5391a22cd664b374e95712bafc1c22cd14e830d5d4f2f8682f9f47132cab957a4d05332ceababea9c95fe0e265cbcad832a7475298d665c958e8707f9c86d658592a64f9c53a11e4fd5c5f91e3fc1d2f8689322c8f11e4365ea70da328b208e4fa729d38c958f05)
(k 8 12 0x139137ae9054ec64368aecf46d9b8ae9b5fe0fa36cdd8e119aea72870da63afc488da63c153b2504957e6dae81ad1e4f97f379e95f0650ca7535cbcb4afd3a0f2638685393e47cf427a86a9cc60bb5d4f4eb2f0c62bb253aafd8e14f47a4a9e9b411f6f27eae4f44997f25b4a74abad25a67a576730d11653939478a72728f4990d4f436c957ec782c9c27e4a09cd7d1f3d3193d3a87d2750d4390d21a14f2f4dc4aa3e7a6313a4de7a7527a4bd3a4e4576832f86a1e6614e4f46b318eb2f12f13a3ec9676143254bceabf047cdccb9985766e659f64a141869c4cb97a1d8f15))
(br 91
(k 8 12 0x14e35cbcbf25e5f9f44bd4e19448902d14fb345a420c6d9bc0e4a3fe5a20c9588f11f3d9b9fe2a0d70d2041b4d68f11ebb93a544bd4e5087fa5576434ab8a786a542ae5b539f4818a7969b51e0b63693d1506dabc0c53e56bb4ea1c9e8cd4f4a25085f892a326d47cdc8ca4aff818a2a544a93723e7a6d08f9e9f4cd07d23ca287d47afe822fcca9d9385f86d4aa3cb59a247cdc1374a9fcc24de02ff10e6694523e5e21c7f0ca8f5fa765a99093c354e4c8a704f9232753c3429e6d9386d206ae4fa3d0a25a52d034b44f9332736a3c11ea793c352a1332514b47c1c92cbc4f51f031169283988f37964714889e92b27c8b969b6ae1c48b2026f29c99a2c9d3b05)
(br 97
(k 7 10 0x11e7fa5412d36a3d0e123479257f9d4874aa74a78f21f50e21a4e9bc4bbfd2aa913ea298e2542568a63cf51e13a9f23c1e53e1e51f3d13e1842af03368ff3d47a566e2744e96c5a537929b44cc7f9ec569ea7)
(br 102
(k 6 10 0x4dccb24e49e8a4cc68c9e1a26b6b4cc990eb099ba0c951223fcfe107574cc99b453ab30404ba8525e739b93349c968831be4e136335712d68a332f4e92725b5d09193c161aa7)
(k 8 14 0x868feb31274b68a22a8cd352d63840c552d86a9c4561a23cb322a202c793a9e7a790ff435663f94505d9e85d96cdc2475796c354e87127a298e869034b52724f45049cf64ec709ecbcbcd5c9393c354f052fc369154658e116c7509325493d1531543a0a11654b1c2864e6d5fb141fe2a14f45938126a747c9cda14f274548a8930829b51ea793d1412736a3c81126809cd4f379e927013cdb2753a3c398318b68f0ba4c9cd4f373fe5a272828818a8814164ea786a542a50140c3f98f150992689968cb54e25ad1598a73450e0a23a9bcfb3444e503454b6a74a92525a28a6394e4f6b12792a3c25cc796a4f2f5f855c38cbd4f270f692927ab92d9793455cc781a3e0a9d))))))
(br 129
(br 95
(k 8 11 0x1f54a8322c9325a294933ea3c968459f64aff0935092545d4ad511e23d7645893a3c49a745296f370bb4e86321d4ad5b688727c4c94a9b85da95ab693284c9171917645cb44f9392a72d4988f26c8b14a93b4c95fe6d24e29327928bb16e8b0b74d916810de5893645a3ea62dc4fac45ba2ca196e939b923455191164ccb44e858a6c8ba9c94cf7f837c9d1f2473526e8f8bb22c82a4e4f390808eb5d414da4153b2512524f494f5435d8af3452645d172d6aa443451708768ce40ca874ec954a5992745c07e9196a824b5055063e8bdac9692d92852ce49f9b8750e2878f84fcdd258bd0c20aa59b9374fa3d26c7)
(br 130
(k 8 14 0x92af51eb10979b8bd47a944b8c347ab43151641a7423f3d19a6116261d7c4f4614fa0cc59b8c520d3a285aa214d5b496caba2e92a461273d55e4e55c496aebb25a1be4b6f4e8419968f12347af45093acfa988332c8f8734f95e93040a3ca52b4794f89f658a11949d0a11e67a91a3d87579b84eadc4a9363793941abdaa6d0bb37853e4aa1a2d9e29ccf2bc5d8bb67a742ecde4b51741a468fa98af13a9f2dc465629b14d8f8a14f95e939b8bb19e1bd3ab725a9c84d94237906d19eabdaa9109f57c971bc4f927379385398616252b2c9330ebb378c93b52c4b8df2715f17a4994a6d479715955909b52d7c32cde4094a499b53e24d5f379289b25a9ea6e931364f90e49a84618a71c6ae3d8a762a5e3ec7)
(br 80
(k 7 12 0x14d2f52d4542f62a969d4c533ca9853926bd0bd47a7e6e48c67cb5aa30c9313e49847b0ceb2d63cf43fd2e22eae33cff3389d2ae6117a808d53fceb6933c53d1f27c8f9b92d6acf4b633c6acf52211ec31869d1fe4dd1e9363a1c30cea309254e4d14e852a9c47b0c939e899cf62a0ea43a7492af41bd3a1b51e5a5ab3d918672b223cd5b496c4f9aa5b99e9104eade8e619b65a95)
(k 8 14 0x67a7455d4b372ae99b542dcafa98af9b9aa1aaaf33cf34b12216c914787d2f440a948f9b8bb27c8f33c6796c67a453ab10b727ccfab83293a4ca7c4f9e66e265aacd07fccca5cd539329393c84aa76820874e94b5ec944e97b4130a4e27252e4abdb4814a47da55d928489e673371394883dabc5ea3ed2d59e94d2b449af4cf0932ec6a9fe75b489d3099e8726e7f847b0d8eb18c8b12b29f0cb4f93aa51862646352a3c5496657a3e15e9567b54496662bf49267435886133e96ff09f47e7a438ff47c7b50c8f58b1e5a97))))
(br 132
(br 95
(k 6 9 0x12320c8b24c6aacc24daaaf2464983fa4d1e12624d228b166499fd3a15e932cdab270cf4e86686196a549106f1c5229d6aaec22c9d4f9622c5661b47d08f82a7526c7)
(br 130
(k 7 12 0xd526acc494de23f53918d54189ba3f53107174996620c65c8eaeaf0b7a744eb54264bd6a9fe4a8b89116f48c942465ad58faec48c37907534789b20c41922939b89b24c379064991e8b16e24cb39291e7f0933794241837c95769155d3a1664ba742cc974ecb4244de4bce5ab270569ce6e54c4ba4cb31624986d61cdd2f9285e962732cc3792e93938c324c6196349a5e3ec7)
(k 8 14 0x6144447e8292a6b6913ea4c9c15752cf631a54b15ea3c1969f99a4f3713a5d41948fa7d2c88cbd7b450954e82ecf631a557a66b5427c9a3e99e4ac8b27c63162619966e0c691ac51e10e9b2ec8b2ccaf9578fb0cafa5e93a7ccf4e83892a6112a57952599d4459661d4874a8e29d6a8d54f4870e2b163cb42be6e4e8936389b9376891f3304eb0e6ec74393713a61b448f17a2f53abb4aa8419e8b92831ac4cf27c33cc64bccb4fa5c23d7a2c32f4f8cd67a2e6609b2f246998589bc9348c9a255a33719a246954bccda0a04418955e95358a3d5e1aa7f0c324cea4c95358a3c2565617aa2cce474f5d93d097a7cea177614c92325e7324c4fa0d7a9d09f24e6691cdc4594d4b52a66b564e2f4928c351e5a93ac58efb)))
(br 138
(br 99
(k 6 10 0xa1a6643a94b130c978874bcc31916646537498a527ac30e230cbd2964b192664993d61cdd0ea117a6188f4cc0cb2d47b0d62fb06345d4b529165983eac424a7d438ea1c5438ba9526bf)
(br 153
(k 8 12 0xaf2cc3352f5ea2c3346e5783a93acd3fa7c205162c4814fb3c6197a2c449936bd318c313a55d2f869febd598b330ccb4f90d4dc2c69227cb330bfc7fb3e5a4349692f86847ac53a6113a564ba37902cf8ca5c22dfe2f413f235ea3c5e99e17a9f9ecdc9bbfcf2166ff274344a54d9667f0cf4f66e8b4384f88f3fd7b23187374aa844a88b3a88f1fe47a54c612a8f116ff5e849cac25d1e63588bb1772b0ff4d976631028b6782f51e53d967907f65a54a68419fe864787f65ac53efb)
(k 8 12 0xa52f4cf3ec9308f3fb0c6199e8b17a61acc2ce9624c5f9f70d4887dcac434cd4f97b2309f2f6472f0cf24d1659d2e8a48c5eaceaeaf12d48e1a4b5237f89293991bfd224644e97a53e56fb1863ed7b23a292312b7d87daf647450fb91c3430e5a04ad24ea5e8c6fb91bfeaebb1162cc91966bd17659ac4cf4b82752aa13ec599172dd26bf1f62ee4659d5cfe3ecbf24649cdc53863294bd2dc4f96249d35f616e49d357f0d488498b759afcfb0c65b8a73ed3e09f28a5c7d9e447a5ea15ec8e8b27)))
(k 8 15 0x137346228109933e6a9d2229ab54515514e413eb3b589f33cc668977692885e8c668acc5e96267aecca2c345545393cc3424cbb2dccf2c61a2cc59dacbb3453a24cb36acb44b9454e4a73464648d7615e9b2b4a713a6a9bc53a5d261bc9706aa1481274de354f27f0be8094e4ba45661168113e409222ed3258c344f966459769d41c142ee4614e5d95f0d03fcf4c6b12dd061395165f0d0a737b5526fb0bb67824d024e8dcd11267f5b8bb16e1ed5e931174aacdaabf))))))
(br 94
(br 105
(br 132
(br 71
(k 7 12 0xb52a45691954cbc0eaa12a6221430354e960eaa1202b59ea1c1ae025054b3a85093e5b9d493939254bdf607549a84b59ea54548754f8448eb4907563c941eece3198e1d53ea9cde22196a9206b54089f232a91123a8daa149bdc2556e48cb720493268b727c939e84fb2d1305)
(k 8 14 0x2ec45976a1116a925e3f952970fe254a93a91140466aa5129f07ea5c489fa9309eb7978bb14d7ea4cb78f85d926a12dcfe264910f71fa873a8cd3f8f733526a12b4808a149a553e2ae6596e7f12a144937ba7c4467a82c7c88cbe8a7315a5492f41417d96a94992e22441a643fa556e25c4bcf44c87f4ad4d668112a43d0613c5b966264a95dc3d0e4f5195248947d2e1433d2462ce8e9a96e9515b053f89ec14284654399a195694a9d466a0a334ca894fc6c4bd422851647c509132f4b89e8671fdee97a8526093978937ba8426ea0d6ccb9792b4bdee8926a1eed61427349a553ec7))
(br 140
(k 8 12 0xc324c49bfc46e9e31d1b8f88b25c937f92cfb0c754c63dfd1e2cd0346c8fa78b5265fe8722a4548332d0e2ae89574499528dd46227dcbc32c5adfd1e24c49a3e9e20e3e11e4fad444906c31534e91280a6637051424f93a0831ec935da84973e8488da27eaf03459f610f32dfe8da2435a7532cd09d3f863a8463aa4294fabb2cc4cb2d0e2672f18692932ff4b863c3cff18f2f32d2624c619d44cd26ad24ab30fb978f6894f89d2a4549f4a8a82b51969904ba94fa40d6a0939ba4a4d20695b2d33690cb5ad4c264b5278cb31aa62d53e2d58f110c727e669789395bed1ef7)
(br 156
(br 130
(k 7 12 0x4ea7c226d28f24a41c4c9874f8d9fc93a1a29e8f27e36b50712553e0d29d47b1ca998e4ec3c4788f5d91b3f82b6367f0fe9f31cc21cc8b1fc30c9f2ca0c5a986950a54f9c45a9864c8d28f4e93546c4096e254cb9acad136f0794f899479253f94554e1e2548f63a4c478b543ea663847d4e3701)
(br 123
(k 7 12 0x21ebb13a05965a76823fca93c942930ff488fe970a93e90f13b252853243c3da85a28f086a465e0fa877f840a1e1e2549d224a11e4869fe7d3facc3f90d3c8a14c825489a49e47f619375bc4348f3ca4da213b692663f8654e88f49d847f8654ecd64a9f0892852624cfa09530a7c508fa93928438fe44a7c4aa4a4dd2550a4d86c7)
(k 8 14 0x3463e6b033a3c734c98e9523e4f8fe8798e18e9f80863a3d526511131e02b50551951e31ebe4551ba789331e1e30c3fa652aa111f43d6648c95aa663c454243c54e36639fd4a4f92321f1110e47aed52294a11fc9f1428f23e4f91ec711e63c3d267911e0f31f46d2234459535929a2b307fa2cb33cc54fe1233facc3f9feb706b5ba3d6a1271f10e3cbfc6190e1f5268f63d2c3c90da09422dc8f5a85ab0cb721ab331cce12e65accb5284fa22d3310e4fb0d5221b4114223c9f21d6aa0dbca94e92724486ccc9ac3cc749cbc9a8237534ad76a10ff1fc8950accfa0b78f93f6925715459411e47fa8532126338fea12dc4eacc1e5123fa7da2cd)))
(br 164
(k 8 11 0x1444051eb52362d51f4f09d31c88bf68223c4cadd6b2f04e9134b1770f29715a091b13b0f454c714b4b5aa1c30c992895d11f6931c4e98f0f13a4c912fd18f15a08c71664793f230b33f91e8104fc6cc293a2aa5add6a951279792324c45bfe96049c9d15b0a7da227c4fc6c31c8f54c3c4f87ea5d1b2ccea2b4a927d1223c27a258f2f889e45983ca3d154d53e1fe514ff4cacc4792e3cab4498ff4b87947aa45691e23cc744a7e22f7)
(br 84
(k 7 10 0x11e65142870ca50b345d88323c8126526792361e61e21ab3d1463d744487950d465e27c7d2859a2a2b4cdc99c34499374f51e4fd4c499254391ec77bc442651e24a31e3687a850e22d330ca50c959b01)
(k 8 14 0x24e9f0a0985fa8d88d9fea11fe8da957627b412947ea7d273114249d3e18f2518f377bc4427e1a27cb73fc8113e43b1c8f1fa52e37691424b906658439fe7316a8131d2a12efdb499c97a0a20d421b48f4f8a16389fb4a4e621fe63cbc535414d6b665bdc9bda62229666a0b3118e1334fb1e373d80a2410692d8489478899b86b4e839adcff1fc82a7426b27a2935505fa46cff1069d10f256a9c9e0a8fb48b723c7f96e7f25e5ba74776f1352de8a9b9232951e23c5da54897f99c399034e91e3c88f40d0f828fd0e63c8da8f3fd42939890f23c9abfc7f9377bda622585314d42d66223cff9ad2c5864e8dcf447a1e8dc160299))))))
(br 90
(br 132
(br 91
(k 5 7 0x46c9d91a6c4fa2ea9a0c35a0a7311e4e84e6370519e47d2c47cdd1703)
(br 64
(k 7 9 0xaf14b57d4c5792f23647c0d4e8b0c6818e63f52e49c97112589379ec0d1ecb28aa5aa61fca9abcd629c7f25dee29d0e282a5bf48aa0a91893d4e1e634aacc448834e831a252e25c7e9fd2a06b3fa551ec3)
(k 8 14 0xc7404116839bb3c31c6513e953d8fa12f0f41ac44391622c7b21d362844bc3c8b27d069d0fe3993e224c64cd0343843d2d6661882d4d174189ecdcfb18643d2c4388931c151646cc712ac32362558e20c8b4ea7c4a912af0fe495064494b1eea9bec8332858a6cfa8f2588d839c7caf249429b1063fb0c2547d53861c6cc73f87f27d3a8b2ed1c5993e4ccaf3986327d1e45418c7d9ed1e971ce564cc61bdc3d93e524c727282a6c0e6e11e4386b21d6624eb14bcc64fd249ca624153e57c0e3646c9d081ac5054d9968f296829cea7231ee2558e3dc7b8fe951ee7d8a84c8671cd223ed24399861fd8f2b0e7539e8319ee43dbc338fa6b4483ea3cc7112731863998f2b0c611ecb39d4d6311)))
(br 140
(k 7 12 0x8f112792a7650e688cbcae8a993e7325e9ab10b5d461a29f39a9c146196616f4933c59d4d0e13c9722295ce65e26cc325d630f11e2cc96678f2574cf9790d57495a8e91d35631514a224c3478ff6787fb3cf254c4784dd2347d4eba9d272892869cb3e0a29b690ff92d75630324a9591531a6609f4793b49919411ff258184384f3fa6c3ea5c9f6184ec94a5a9d664dc619671508f92c0c3d88940a5d96f7)
(br 156
(k 8 11 0x2bca1b1c63a02405871b0cf3ea025bc0c4de0627c4dabe372324695a064ccc340e6e56e362cc8da6ea663c3c578c36388b13ac348e36236631868b14e4eacc44586c70cf19d8659cae1f2f1165998e11ec3102b3868c715e7fd4c63b0c3f851cf25757ace362dca548cc70a54598ec3102b323a92967538788715e4799e7916e7f99f4319e449f463a370181d2c1867122444aa36f8688348c9191ecba98c326d3723c45a74c71675387849e1acf19e1647147a748926e8dd0e0705)
(br 164
(k 8 14 0x31c91a1a9b98f3d28e31ed60f33731e22b111eb594a5b93768d2c9ba4e4dcc3639331663ed372731e5e4541fd661fcc761a04a52de96fd063478a52dc18d13114d93d12e39cbc47ac58630c4ba7c446ba8a9fc27d2e3f95e09580abd373d0634795e1cd3eb14be4616225c7361a3c52a465b9fc91966afa5c6c2cd0231e22918c7202970f29b98f159e8b30fa4450e9b20c4d98f270b330c634088943a46808338c68988a5e5e0951e5028314a5b827a751b91a6c478cf4598e80b0c1fd02b3a588f09d46e4646cc69b10283031c551e20c4191e814bb0d630f16630cb30c29b23c599e43198659887c6c8f4d831a6cc363a2622f7)
(k 7 12 0x23633cb181cc46396210e6149def1109b29e1a3fc7f98f0f40ca59535b9fefd9886392f7dbf4a99f691bdca9c3e223dc86c0c09740d1e57c6e7b010ff48e3610f4b7ecc42c6364cd2748c4d98f377bc46d2891fe50cc499e8a5162e52c2ce97698d90f4bc26cb3a9d2dfa43ccf4f5050cf11267a3ede23ccf3fe874b2467fac60646ca9c3c32d2e93aa6f78893d23681d760299)))))
(br 80
(br 132
(br 99
(k 6 9 0xc6828630fe9f7b95f21e9bccd0e9b0c627dee45847e836b21f354450e1a43a92d1147b0c9e9114649ac3d419784f8fe47cdca9c3dee23e0a93)
(br 71
(k 7 11 0x45e96c333c3c1a49953ccf9aa822dc939ec0c1263d8e6bb30cb22ec7f3284989348cb75d98741444ea9507f258819b56e4987b0da93096919a53a0fe451946d29d13050998fe7525ea39479b93e539b526f7)
(k 8 12 0x18d030c23f9129b06743916c31163f8679743fc8cf6bb12f9989f1f69198c95bf5ee47d76093689fa415771f1ef2f0951263db35767f19a4164e818c31531d96951482937ba7e6e731274f53e2ed6e19a9f1872f9a94d25e0dac34fcd6223352f8c827cbc9799a9f918b72465bd944f6a7110891d52e3f8a7225164f4cd5dcd61e21ebb1fc3f90f1fd76612260b1b1265b9a2539f62de0a33c49a5e67cdc438f64dd261d5070f9a84d50ec30c39abf43daecd22dc92a7293256fb4641ec831fea72303dd15770507b20c8b24e5e093b49ec49a0e1e3f8bb67cd4a230c81a0c2450f3d83d9070fa1aec45cb6c9d2a7b92797bf6829d)))
(br 140
(k 8 14 0x1530751c52661a3ca54541fd331b21e7f99e46cc73fccf5285329cc32651f030b30aa93a984cd4e368a847b0c891fe47a4c3fe9aa0a9ccf819e43c8a6aae274bb359c95d2bb118da2b2f0c7ae88b106a720299a9863a4ca72a24deba890c714e63d4d1e9d0bb4eb3e070504493a7facc225aa4ea4e1e29e3613245a7c9d1fe4c61e4fa4c7f91f27cff43ea6a733e0613a7fc0c1ed3a24dff0f1ff1b5db34499f618f334bd86126fb126c33881fd2f63a4c9b1769905f8198e0ea448f25b4fb0e6e23c8710e31a069b10eb30977f98e3ec9947a4c27536598ff274c718e8f499443c8fe8a89330cea9f9293518c4466ac32a629f3588acc4f91154dfe1cc5b1b51e4455363a4d4ef7)
(br 156
(br 135
(k 7 12 0x18e59ae74b167572af1f166638b331ed220a8babd0c458d5275674f0c30f2936a89eb0d8e31cf70937f91e639e4cd36849a3c30bfc246675992633c9345b55325955f1664d926cd3de672b24a24c799e8438f6b309d4f5378ea4dee14e4eacc29cce931fe24d3a8daed9a294b348c4d92529d764598c1fc8b1e5aa4798e9382d4c529a2478994a88e98489454f254cc73567a23c9d126c716e49b560b03)
(k 8 11 0x25f1b11b68927498cf51d113fc935db340894fb0c8ea4d8e95831e3a93a9bdca689f9e89f3fcb8c55ef0307f6a93a8a866bfd2f11226cfe9f8d83991e9f23e26c937fd2e0623c7f0937f99e2ec36a4d1e2ccfe5111f070c24c9a259873618c354892986539a27323d269f7bc8c538634584ec8c8e8a791d4c1fd332b12661b1dee50c4891e4954f3fd4c61b1e3623d3735445a444f99e16e91d5d1e6d08f49b1e0705))
(k 8 14 0xcd87a3640d0f2471b8e87e9cca5a7a8f126c7a0cc487a3624d8e49d0f66891853a4df69bd4def1109330c618f23f59b3716f3993a46c66c3daa832a67f9aa63840cc74999afd46ed2a79885461f2f1530971ccbb61cd66e26f35126c753bde222067ec7491a1e81cf491a62cd80a247e8368fe91c6c818cd4bd1254df6fd0897e94b334ff27a11335a5c6c4992a24d9ad5b48891841fcbb4a94f2b1265b85d5dc5e8b0f988ff0bb21eff6684d66e897bda62246c3566a9bbf602991766192f52d2622cbb30cff187233491b40c81c8c117714981d5fb3548d870f438936693d27b5d48c91c0cfd26a9ec3c48d363f50f49b36024f47ea4624cc387a1c49b340c3b4cde6a18efbae863bed37a8bde22a9))))
(br 75
(br 140
(br 125
(k 6 12 0x13f4708b27c6a98e672f21a7f891a6695a1b5731cff5890d3fd9b150631ec93668ff2c52fa4c3c48d334bc9f4e87324d4595897cce1af7)
(k 8 12 0xc6c6cf70f25899a22a8dac69e435ef3314a818759a8cd6a9494d5ff0f0932c4f2c70829eec3126a74495d5290f40c425224ec145344ecd61ecd1861e475538faf72890314f8dc14cd0fa47bdc0bb1b829ee4359a891058da1e1272b27cb37ba75321e4619d431d12538891fe7518e879e5863d58da4a4824c8961db444a1ea230d5118659acf45588d566843ecec3044b0ea21d4548c6892c4c7aecbccd8d861cdd335043d10232863448a73acd44996661a670d7bc44a592329458936819995752c588cd9592f9acce1213b4913245d0c32d0219d3a6accc18cd5978813fd62c38786308192899cacfa9b102448fac332dee1234f52d430792054e4199655256ab9013569e35666a198e06cf))
(br 130
(k 8 12 0x53a2491a644d512514d528b354cc3c639124cc0d0114e0939aa2532265234950d07f4ccadee0cb4c94f598a561c344e8c33082ca746198489ada87358d835486639e4598ca99040acd325924649a2455e86a7cd61e53ccf047935329131c4998e225ab0f81ce4498c351c2be8649d668110f98a7215e490f633d030fa2c8c489021cc9cb548798d12939589299e24d5c9b9258d9aa9128e40926c78184a8d2408a2a1e9932ac4398832bd022049550e36639844c96b0931ba0c8f20847a644fa0cb29d176478c60c72f4990fa190f8da266b09)
(br 125
(k 8 13 0x2c522638a1ac4d2448911ff333cc546692797bf42252f18e7f976b11fe79a4c3c0cfaba67499b9fe224a9638cd14999cbdfa27aa8aa418d624aa2431986499e42252a1ed623fcc73cd261e13f3316254840b0c9e26ca723cc64fd25ef111274f8f7246b109f918811d41acb199c9441927272665887d23def23be9447ea660c6f725455d0f4ccc6b14088b4792f25e8b1fa9f4e81cd3e952c58f41a484acc41131158d2425e6b3dc91a568a1ac3a9023ebdc3a8f6b118695a49444bc9fa3a629e88922e8a651ee4bd2a0af40a4cc39b92f3f53a63d065709)
(br 135
(br 60
(k 7 11 0x31cff1fe63a3f110c3888b34091e445fe24ca924ab36a89363ce424d8e7f86a88b7fd2e730309520c8b12a26ace2220c4ab0e6e478b2985390c32c8c320d63118d891aec7ba9658b0c286f74be22b37f853a4c29c8988b0d8f49)
(k 8 13 0x35427495849eca4831a566a20d5246c8f31d12752622c6062c4f7a48a720c50d86899a9a42373d0fa6187554c46923dccd2c53d0ea274b2334fb3508f11e59a75ee1d56349848958f63ebdc4eb341847b1f4757b99b111232c6930119a589114aa7a23cc712691a76922544aac42ca766b09b494431966619fa2cc4ab0e625149ea041845db3e8b23849431392269b3332cb310e58b0e220c3639ff314e6062bca92d2991fa4ced254933111530125e7bce4298c6266752058621d664bcb14186320cb39389d0c63da5459a1d17099a99431916425115991e21265986cf23e5618c9321258b0ca1969425873518622ac30b1b3ccd0349163039b89bade9908b2cede95a0739266459665156958c4bd8649dbe57090b330c4a912870d24a91241b3edf494e89314ec318c61a548708961ac58f41))
(k 8 14 0x1114044cd0430c798d86199679819038094d5754588aa43c93288a023fd4f445018d9ee2a47fc951b23646c8f54c06076924a5396925e4ac44a2a094b2c41235d5165e25eb330d63113c8a5a4ab39e62a4cd1b0f2d51323cd15ef4914b8193540c1f6d2349125b1761f52644a44958631e5667f7b83fccf7bcad9b3906abdc8d9aab1a489f33e6a5347bd1453e4e5159f3528a4893a274d6244755894b4cc3e91f457bd244ae4a3de8a28a733549d0c68f13a6a91e950cf6a93a47bde921273727cabb3e6b69289332663fcc539535452629c8f7a2cac578f74f86aac4f76792716631925454ce5f353295712fa4ccc1d52a7b9628f23e3de5745049ac4cd938cf27cc324cbb7b89f9988f81cde8309)))))
(br 65
(br 130
(br 132
(k 8 13 0x8dcf448a9693a1e1128bab867aed0fa288b1fc8f43c87aed3a13d59d2c45d5c9e93f6313f5b21f438dcd41266d4091248aae1fc47a453716f1a5232548c919271f5d95732c8f0fe939388f516365f48dcd52311e23cc69387d4c4492222cb75d9619383f91e4fa2cb751456d43b4cd6362373d16f4116b309774529eb1cd61f1711227d2a27ccf4e89314e4d93e891169d368b32ecb716e5f23c6a91eaf33d2303)
(k 8 13 0x28228aa9c1e62892642ed3245ce445e7a4c86111e18c9f2dcfe9915ea7a5ea713531a2cc39c9452654f0fec307f4c94e4587f61cd423e4a8fa9f538cc6c0bb8bcc44ed051254ca28a2c9cbb8bcc5014c94f132928f21769929d27539cc3c1770f4c9120b12651f699885293e5313e8b29c22ca7478934f99e5b1169113a478939b9ab0f9c814eb13c9136929eabb3c5293a27ccf4584e912409275333d4e6d16e2f95e4789d67a463303))
(br 140
(k 8 14 0x24688aed1511e8f93f1b0c35481f465a289db4cd5770f29259a2e5bd1fa999e1363552647abc3aaed621170d8a9352cc8fd4e3614a3c8b324ca52dd231f23c24cda48abc5bb3e0629ca92748f13aa504cda4cf2ce6a8b8b724ea6bb067a9d0254ca9b5526529e46a84f19d0229aa2d4ca6c5d03b584e8cabb1868f9aac61f4b09155c33dab3357855d9e8b8a89f30c8b112a889f2bc8baec463633c30c8b67d5d4d18645a3619e7d93ca94ed245366e5445bd35aa5454d54c5e1f2f15e275762cc9d8788b47d0f2bc44a7e360ea44d5cbb26b3310e5b88b4f88957c6c2be3616244a4c996a8932ed3b0fa98911e47da2454d4e4ca231b868499231f032a249d2d8da9f1aa99abc265ab0f1aa4eb3e06cd)
(br 135
(br 60
(k 6 8 0x548a6dad63312629c8a96ac0c23c814f440c9672236bb2a45794ecd0935796646d76b188d4c27aa55d94e14b49aa488ac51e15e612a48a9533d1665794e54d2c4989a54ac50349)
(k 8 14 0x2a4a523cd5274951524eb348e884a766ab10952c45dc44692a69215e53a049d2920fd1ba9ac42766acd84939292c311e6aa649a8b71aa4ecd6970912354d174d612b1055d4384cd53acdb4944998b645a0622d17a282ccce0c30957a5419e12b10b33395ecda984c8a52bcc32ca545153284ac51e2eab14bd390f643a2466859185629924622cb39aaa63f52f8bc253b4114e548c6459660894051630a6459c252a264a94267a16645a6414e4e9751659c25392a65e152c31760f5455498c5d93ab35889ea6b0109d938b15d858aed3254cc45053d4089ba874b53e6b098b89ec05311ab398186724a405099eaec9c8bb84a549ea6a26457aa6220c227a6ca924646e6abb84ac488844d06129cb36a665))
(k 7 9 0x2bed33144415e99c36825493325423d5e5dac44f9161628f5d94524533579e6931508b98899c465e29ca9152af66bf45793e4bd16162bb2bc4a96257a7c5b8b74a899c465e8ba4867aecaf0811026557c96a709))))
(br 60
(br 125
(k 7 10 0x730c72ecc618e89264e631d86a70e6638b10b191bdc7fc3d761b4c743d868f07bb0d8e9f057d0c4fcce2a2bd117e94b878a5c3d8e8b0af15ed18a866abdfa12ba9abc91a325455228b1995a3c2d8e622a5b47a7dee4648c8a723e936d15223d76668a71528f88d4e1e93)
(br 135
(k 8 15 0x354813fc4e49cd4d027fa9c15a910638da641f499344c6953f846cfaa54391107d25636a53fd165395344421c8d1ebb0c7539231630347b2c4f4b14c88da952a3fd4e236a74391b31c46cff31e727d2a431cff9ca22ad458ad14925ac51ec32721a27b21e222bc4e52a7f21c21d4e8b4081fe72956a84892a619fc2c53253a1dfeb3111a4a6ea994554d4e1499b939a9abd2a25681abca92c54514f53478a18971929aa4c44459661851195a073924a29e722c4a788d4dfe27a92d4c669375460626692d2ccda9c64478a99f4955782cc94318ce9559ce5aa25465a94b111ea90fa12a449855e1f562535311852729a98c0c81aa7395388b9868923c47996a754da58e93)
(k 7 12 0x12b49d23b4bdc5794f0346cb489105b48d1f6931e07310cb29e8a2ccc32a693a89538d89bd745389f29ea79d9439288114ea524e6f5181c6429c9f093afa9691acc8ca4649d2324d4f5313253cac49986c77b891b0c59c34a5a47538d8d511e9314e4fd5c3548f4c89323d864dd165854b24d4e6d13227caf33d169118649b1e0739)))
(k 7 14 0x264a91522a52f15e54b35fa22e9b12a8b11ec387cc4548735798e334a9878a97bc445899a25ea727c868cf2bc9f95a6c99a4686aa62ee568f7bc6422c50e4a93b1eba0ce3e91e40a8f3328a57c8c732eca0a5e50622a3a2c1628f63976c3958810af4d8e6335171125699c64458c72ec9fa388b40c945dc8ea709)))))))
(br 106
(br 140
(br 129
(k 8 14 0xa52c902294da3fd531d04d409524e4db4d1330d18f2d166548a9508ff0ea369fea93c8a94789d24ccf528419b52d26636a1e63d4c2266a294da1b5536914a50b3eb28712d4992516661092c75536933d2e2ecb323c40a2eaf33c4799e5b157549030f41ac42d8a12758e1129b264929069d36c142cc9b3c8b324d4224c8b1b42ccb7abaa506cd18e408c72ed1e2844eadd16274811b41b50a31d3b0908f4989d294da5ad662cc9b33d033313aa788187a2eda132b322e2058e9b08187a2c9e1265989d285174f11663902294a8ab29d36c95febf)
(k 8 12 0x17ebb132af15e810bb25d0e25cbb1769d5889715e8366aa445d7e414cd061428fabf579355252e29e4bac50526acd0fabf5dacc4e9527d9052c52e5fb1c30cbb4e99a2fc4b97f2517e8fa5e831fe8fa5ea725e4452e0bb36a649d5fd2566265331065f94e2fe669b30c4ccc39799a29e0a5fa2ca4840a5c994189709ca250618d2f4f53ace1a17ea513352a1c9798c494f231acc3c90e82b0d8f1b17e295862fca720c53b0d020da2ed3a872c444b342c5765352661853a259b2b17641987175484d54295a124e64a2c54e931264794e21d52c3638bf1e466836893669e64a53cac4096f1712f12eb1334bf318b13344e8fabf5dcd5670f))
(br 130
(br 132
(k 7 12 0x47a4e30e1ea72dc24f2d49abc4b93abb09d2eca1a5e1eb3059c9e9a22cb36685794eae9b4599769da28830835d986950a7254deb396c5c4c84092a914e8264914993b433689515e2c4b74aa444d9662563aa54912655e6d9684ea443155e55d375b9b67303126538c324caf037d349ab34a8935884aa4c4b8bfa3a72b34eb1c2cc49abca7a68aba6ca70af36a447d895a4ca730a54419662ed0f53a265ad1)
(k 8 11 0x2cc86a64515322661a54453da5a263bdc4a8b353986255322ec2dd0a66976b32662e0c3539668923a96a65a30f04ada4c712a4881be7aa7448bf1bd32d18d84192a6196717132d187c042d8af2dcda18c2bcde93176c3878274c34a89d9294f0f598b314e29d66890c324d4ef714e61837a9c891127f59c6e1a2bca724a43d4e9324a53acc46c9d53942c363848c9d5712257cdc2544ac3d6657d3c24c49accb74a9421bc974ec9425437acc9d8783786f87accbc89537abc4dd7649afcda9916e43d665081be1eb74ab0e0739))
(br 80
(br 156
(k 7 11 0x12619e8b61c3c0c6c3879ee24d9a3dc275870f95aa48d8cd0953ccae1eb308b2d9223f849d4c49cadee0fe5393ab30f74190e21e5627516c387b4418d363452526f332cd0e23b3705d378f23ec3d264bd3729a438879ac3c9abdd86c710f319326789d19e4898f2d23a2a492a02c3ac8d19ec3d0e31d0f186cf27621ea94399e9d4a9237b843b1cb319e8b0de254f23ea4d7f03)
(k 8 15 0x4b61ed121e7bb1c266cd3f41fa66cd5070f5998e0b387a1c7ebdda28921e07f43cc6956690f0c3278e6d112ab37ea644b50e2ccc324c18649d9d3d1a3598e93a878789318ec323c438871267568a75ee6689321c24cc37b9a441926618b330d0e256937b9d5faa913743d1646cfd0fd9ac3d6610e499873726a499870f6385749d336b3250aed645998643d17692c92b3d13243eb25fcd6070103c9fa66c3d6621f1d1867dbf58e07533cfb7bd74fd6885450e4ac3c30d8ef70933a92a9b8f77dbf449cf72570f49b355311))
(br 95
(br 89
(k 8 12 0x63c0cfd10a4ec244b92625c933489b25d6245c754e9390723dc252a0fe84a149727284a749c925296918f73584a549c93584a64a36913617658c252a0db394244e69a9ec3c1ec831d662fd4c994929fa888265a24acf46887b4ac949ec3c5d1a24a933238089b24c31a542ecda1b606176d187a66727905934692126d12549d9c821cc2950651852ab127612274878757e90d7fcc42c4ca2ecf7091033093a1349d87ce5332d)
(k 8 14 0x10633527392720b14d977494e66652449ce5f646cfd4b45793318d77394ca541269957a2c5d8654c84caec5793a4ca2e02266af0631ed2abb84c5c43c4d9264c923127539cbdd4a18c9ca96429ec96a64445253f4f22665a93578458ea31a4c3c893b4a5a99099b489996a7576d109c8c621c6399a953649c87ce5092228090f29672790b184cb526c70da4e8798e9271e44ca465a274a51166509d24516122529a445c76d34927a992d22c6ba6685a69f338e88b254d19e9e6020da990914981b4c637aec934cabc0998798d06438910a6790914ccb5260359b6d296c9536a50d149916b79c89d1494e98e49ccf48cd43e8da22f4b50c31d63379ada44c9626515e4a93a588ca1265bc9ccf48cb61303))
(br 125
(k 8 14 0x21f2d1fa8790f3f5326507987c4429cb72ec930635db0e1e7bce424cc38789b5896e4b4655dc244b4cd84909445fa1fa6f11e37a6c937b831a2c968f29312ec387aa424d529c8bb0cb27445fa2561765f31ce498a92b1063afa5ea7063328634ae724ec9798e22a97bc3412abb30c2dcbb4a896ac5528387c5c6196e4b4655d8b72ee1208baa506b70992dd2abb87931257390de61aa433e4624e56bb7bb441e54a29c7b29536131424ea950fe9b1eea51094a8657ba9d86c7)
(br 135
(br 60
(k 7 11 0x6395e56499599b459b34578c345c48e0759598b368cf44a952929664584a88954cf65668c444c93d21d52638951769959849a5429a4ca5526af04ccf4accb4cd49986a924a2666198c96a652ab3958831269531411e9933d1618c4aa6526af0898e8bb30c892bf3d96aa4438378fb3d4752d4cace0739)
(k 8 14 0x812124b5324b51210e5899a6540acc266b325ac34482c65a6312d31acc96b0e12950694e511b48ca14f39113099696919a7e99484cb5662129ca229561aa49192629ca561831a9c52b0d8e0874ab0d5212a58a9a4050f0912aa914e80a244bcb153a4a80a6567350894392a4d49580c0c26496a1d864b47ba7abb1ee9e84467afd32a5ac33184ca2284aeea61864ca551629f0909d212951eda44c8c642576264897e9952d598a91526310e4c899254c6bb2764c99e8b13a4cacc438991ecb725a873dd77536884ca144a962bb12d9e92d58aa44cc049ba5e9894b9aa5b098b9250d1b4cf44a93d92854912870611467a44a563a24b3d328564d7250d6d196ce60683))
(k 7 11 0xf28490995a544e4c68d9ee3361229d2b4992b424f761aa44a92530c9933e0225613030ea4c86330c37a5e7fa6a86a66362af01818b11329d33612b30c31328b8683354e93236c35491b11243532fd598932ccc363a0607f8daa426636b312a48c0c9294e0fe53cf49d27a8961b1e722bc8fa4e67aec95aa447caf4ac0c93a3e3f65eb30ea439279788925eb358b1e132d)))))))
(br 88
(br 99
(br 97
(k 7 11 0x4494a3ea4c8f10a3dd3a2be95848f305089ab86546444c3c3995a4ec251efb04750537a7425a8e8e632a547ad4828b38ca3e7f8a722496aa44a9129688f5ad2447913198a88ca3c80a331f3fe0627497a9c950c6292635aa3c3ee3a24c7da825b18e7a898785d29a96a0a4d23c1348f4aad447a761297)
(br 89
(k 6 11 0xa79e8a7a6a3a3ea4c424df052621ff313794e82837d25015052529e1e1e49d06fa487992ab63208931ab612972021347d063a09669225c933c886a1d520f7929f6322549d1f612bf)
(k 8 16 0x45c4f4de4fd3606a714a23d1b13e1bd1f038c89527613050c6212734ccde1154252a73578634f8429526f0faa9896d0cca63222424de7347bec2247d4893a4a8494ff43cdf032a64dd0f8190f4498d4e4650921c7b15f2d8494b75f1194b6b282a9a92cdcacc3cf65048cc7492a1f4d2130537c0ca3a22438de731122951d436321f4818498d1eb5112152a4d351d4f54e5294145ca762853603493e84951e5384e9be071913b09829331c50910962a243ca322ea1a4490d52884cbd8aa74b87d22ea0a5a3147d3cd6496a2e2747da087d45cd21c4a53147d3cd2499a4a1ee1361a852751e2944967682a2e9d389534bc7bd0d253ec642053a1bca0a0a614a9271ef253ec257e93)))
(br 89
(br 135
(k 7 11 0x33a0c4167a66a5c6695a790fe18cce334f35326a152631e4fe2fc7907d9a9946f5d828a9a8ea5a952b4668cd408cb354bc6c5d94925442984a492b1d11930ab4cd4b91d14566a3aa923a23a873e89721d5b493cbfc45d5280917848831bcaba3697a484266a7b0839aa92549bd769d)
(k 8 13 0x3dd032042e8fa66c6c819ee265761946129d9a176932447f3ec3423653e666f5da7486a2a13e88d14ff7b8ff55e062a4991e47fda486c45018d91b8484ca750d24e8fc6c5266681a36ff2367fc044ec265a3347ba06ff19a56c6c8d86f5da74308afa9f3346e230d8ca5c1066f29d12275451454cc35ee818418df1b808869fc41d150346e321ee5dd143f8de2ec911fd069d1354b8cd26a9d41c6e13052364243dc6d764648c90d27662994245693b257b86310e6713a8d832a65198683ca1dfe9709ac94de7fa1a8daee6622e3ed247b90d276069920613b257b977190f72ed3a25cbb8dc25222750d13b0910d31bdc3c86f5dc6cfebf))
(br 129
(br 90
(k 7 13 0x1434951b405194248da0253632591124c892a6e59ac8998089bd35258cd7455c268fb4d25a1f69a8ed4d1e4e92d2334d25b1d8dd248d8a6aaeb78cc344ca028485650957c6cc69511e11f3fe369721c4ca128f4ab0c438cf2651e0de536468f84839a9cac912af23caec6418d5e47c2502cb)
(br 135
(k 7 10 0x18637a74ff2247fa644f44ccb51e4ec0419d863796e6587d0f229e331d1124c553919972d479593343ca331d7f82fd0e478de5b19667186974eaa4a4912334ca828c533466a6c47b0c9e99acb3c8ad2fa4c5334eeeb1d175a9d363281)
(k 8 16 0x1cc8e8fa8f2750d0a5478ca6693a3366a13b45d0a3ea3c9d29e3aa6aa48ea9a5288aa2eaf3e93a67a048693a408932dc814788699a4eaae610a926f4d4d4ca2151f694f84fa759e5b29a67a441fe671528f99ad22b49d929698d89e9948f46c9d808b4d355746e1246cff1599b9ff3321291968814354f21aaf23c9f33c3fca9b499e5b24632972d232ccf5a467a0426c834099e918c89d2441071b2d8b71bd22950cd2750620d228184c141f53649892d3c3ecdd1e27e3624aa97f8ff20486dac2da2a7f915504af1e69a8f1174f8954e941409ff430ce3dd0d3147d4787d2764a1bc634642da7e869b0674ca124349d06537a3cff54aee665050524c67c648299e49c2484a5449a7d22bf)))
(br 84
(k 8 14 0x55e9aaf13abb4541ccfa30cbb27d3a66c6c274fef704c8c67f444214a53fd36364449bd353526a0c75188ccdef0d1771713a6692323333868466670d318f742457e3333958c52949d4992d2127ba748cc352b61a5c8490d0ff238d9ee3dc9f09b996228cc343fc5e663fc652669d22a8dc5c456670d5dafc45d3346432c462a1338c89da675188c35ee1765b13a7f1767584bec5d86693a1f45f13c65109524de3dcbe9d5dd4d063349d3fd263fc654b47d043a0c9e9d6188f1944791932cb426cbb2fc41aa6af329f4cd3185b32cbb0fa6688f969766598c1e4ff968792059a4ea4c4dcca3e8ff968974eb0e562051b2eccb25a4b42ecde5bd34ca53c0fabb37b2d1e29b19408bb32d3a8309a94a833288340852a0d3ac3131968418f3318e9024ea4e2f0f)
(br 79
(k 7 11 0xf27f25c8b8566672d1f67910d4dad6922bc4be670d8cc544b89d10220d3a7f093829f65a9ce4e18d174d45a9cc45c9a5a99a8157c245295a6689986a2e294cd19b1922f098297e2bc5b0b796a0a73132266221ce330d5a90d10d8c93584c15971b16a998fb23ab50cd8297f350b5335322fe92106cd8cc353621a84afc4ea124ce1afb0c6294ad33453c369b19232274cd84c1526f7)
(br 74
(k 8 12 0xf72368bcb4a085dc6e2ebf21a968a0c35eefb04eb0d2e1265dafc96a0e2f0f1ee30ecea991b318cb30e561870f1871b8bad47b896bec9e5d9051eefb0a4cbd3646d86b53190509761c3c3290d7b9114552d878655dbec3989a43cc6b5958fb0af5ac6c5bd02214bb8dc3e2e8901ee2ebb5f87318c564e7175a9413ed0518631ad45acadee24e8f2ec5d8bb8d8bb47c5e1e9912d318635d84ec3d861d44998647977370ca5dd4df618c4dd5331b2cc35a8c315e73093578579ce5a5698c3792661a3c5150fa1aee0a2d29a91baccf52d24e195774d10f4990f658bb49c96953a6c3d1b21e5da75070513a43d27498838d91b5dafc4f54d8d8e649d0f6590f61ad62f09)
(k 7 11 0x7d8c35abdd1b1ef1113322b415f8f77d831bdd1b1eecb2367bb0d6b4915ea68bf32cc38d899d751518649d9c3ec31ccd2618d865f0fb2d5968d89330e6e9595710a8733e67517bc6457a4e2d5058d8930cb30d6b4910632861ab4cd3c8c35ad661e4d441a754d030a4cc3a596fa8c763229a4ec3c3f95e1fc2eabd26bf15e43d070513a61ad61317)))))))
(br 103
(br 129
(k 8 13 0x43cbf17f19068aed7e4e8972fca17f86d3fc3686d5da76322850d14e4b942ff1761fa23e72bf45a74d31d0fa2fcda2dca116e5dafc2dd16b517e0bb4d3f56a81a98bb25c7bad45b9414d448c7e9be82d12326d5dafd3a4647e976bf29a32e82b5868a708f5ab2c5f9a24aaec508955a8b512ab75fa2dfe9916a3de325f8a5ad51913940c3c7b97ebb1ee15e815ab2ea623c4baeccb05acc45ace45396f19a5a2dfe4b461906659eeb519641c6443906bf86a94aca322d61214e529b4ad9c86d2d5962b42695a9121224b279c9b429516b510a4a89ca9c9ca84da30d5b61478409a4b7c3c494aecd4b5458b5409254d4da2bb35abc6429ea5a2cb592822c6d47cd6af0916a879764582dcdb571a436aeec3394e931045cd6af1905fa2c1bd16b593ce61b05)
(br 104
(k 7 11 0x2224e54af72a6b709f3aa0a5291754d022961aaf2228491110252cce2a27452a061e8b0992048b9fd7e16e3fafc3998b05938991fa8128442c155e26484a1b0513aa111e13d322fca19ca95ee26a832829aa0b530a11e63aff13952a761e9b09d1fe20d3aa5879392729f7bb0c2544ac155e3dd0f2fd324249923c8a9eeff50822c564b4ab2a4cd5fa835fa653abb)
(k 8 13 0x509374b92312e41c9e0a5fc2491a0a20e324cd7e4648ca5ca161bdc48c3c99b3326ec38a9234ccc38488f2049d7b89b0f74d843265772311e1d4a514af77f8af3dc4e55f0f21ecb4098c4466e5d95915a4ba04658819cbfc82a761ec34acac5f8b51e4478bb4eafccd4c9192ba795282ed3b0f1862d4e6478c34ec260a0f26697f3349d3e43c4ec14a51fa1768330e1e994a9153f45a865abc838297f091960f253266416a6634d827a1293a2b4d0bf52a74fd418a72547961c3d03172221e4bb14f398285a8bfa0ce41e4bf99c662a24ea51355fa6413e45ccd7e106294812249945ccdf7117e830e73051331f68330e72a50c35aa64528b516aa98a599c65961678cccd362d45ac65868117e14a837d90514b19232b561a7def0d)))
(br 97
(br 130
(br 99
(k 7 12 0x25c4b8de931a21262eb44f221e699c85d8ca9c23d07498599d49fac8799c96b3448f84a548496b1fc84a728f34834a5c979bd669d0d22849ca129521234a74de09a38a029b284952ead487a3221a959bd5908f34cd6722746114240cde7584ab48188522c8f87a3640d013c842cbc4950aab91f0326e97a6b1b8c847c0c429263fbdc5ac9f9bc6c14e6d8dcbc9ba6a95c3e72a5)
(k 8 14 0x4e52b2b2730d21ad101cc8f1fe2e953457612b2b345a709052cdc55d438c94a9d4f86d6883fce51986bdc424308b9ae2b2cde7b394784b977090bb394e85694a8f1769d09d04b3ca3eb2b489d1965656a8f84a562e4d5661764b50a2654a8f68c3c34d5a3186d4786d1fc3f9a519528ad27509465660bb9e9741cd32b7169369694aa9420e6a4d45096a29d6e6d25e4794b878fe959ec262e13d4e88b3085ad6d132f0a54593f3714b4f07f28c661a29c8913daea64264fea50b71bc5093645d4e5d05dac8a2959ec25a31b13e5291f53d2a27c952961a23f3d2b44f6131b23c23e9e8f93e4252a9dab96923608f5bcf66f0911ba783ca7d579bce4da0de1b51e8910e14a8b3793e4249bce51e9d5a836ce49685693361988b8aca6d12a3695b619ca3c369320db379ca761f03))
(br 136
(br 123
(k 8 11 0x3fc46636832361f43ec65fe9724687a36b513e12e652848dace1e0854b906b314a56a7e323fc5694a9f69cd4294a1318a51334294a509753e4dc1e4a19ec3e3613ed37fb444486327e6e27d2f7d89f14a449522a4894fcbda61519ba04204c64fa2418d024fa1c4196a998cc344dd12428852b43f90a9b1f687a5469a4c7d9a65aa269a13eb51074fbec4bd3e49b4c5253649c3e76284d31374d9424aad50ec7)
(k 8 14 0x31c52932d302966e65548a52d58f0f21e1530f958d343c27da62648587c6da23f45496a52c3d8e790d61758e5a9f629da62d4539761e4343cb1c31ca4c3cd68118ea511b5990f34da234e1a15a8910f4550a2b512a763976764652323291c6c549a27eb4c46c32aa4d19e8a97ec3d332f1a263886c6e462b63246d0d0899bb1d6a31d6f068cdd0d5396a9f14e29ca93e96b2f69856a043f69214f498daccd116a56b1e1e87256868896385d94d63c246898e4356b1b9b8bb4245a9a286c6e4629a7ea12c77d91b0993cbfc4b8a932943350529fcbb318a51fa99458852a6ced102d4a19e8fb392ed3205dac9534d32897408990899c9774d7fcac2d4a5a8ab20de8929481a687e9a25d43b1e1e95))
(br 82
(br 123
(k 7 11 0x9918e1431b23703236d12360eb5d3cb1eb2206790879966a86a0d523450d0b57fc0d333109d4f89f9a8d3868475fea134e0624a86bec21a5149b4c4d94e49a858f390994e89d5353e1026f46c40bfc9f8183fd34428fe4198c5a8fe9986819c81215366313649d358f19)
(k 8 13 0x11b43c2666a86b4c2666a1069d2031b8b89cb4e1a8b09908399ce5a61069d87b4424c80a2e721267d8cb1c8790d25ad1698d36391540c4dd5223da30f096b453221a8354b4c4f91e879a65ab1e7a6b1fe15240c3c29e1f1b8b94d55c40a033d05f4591f4b93f1b1323abfe065250114e5363280901a4944809d4459271714e808ea43cfd30cbc1b54e9c91743e033d639e42b23aaa65a11e7fc0caca2e4c836c0e731b25aa0a72c75089945c688b49fa96d662f1b29a8b8a93ab1ca088bc6cc7ac8639e69218c999c984265392048f9b8d10a9ac86523ed3178d8a94e58f3d8792d50463aa42a4c623c7f4ccc41fd8e18d3b264c2434c75343fa667b39698bb13986b4c115a69ff39959598bc3c4b51543e6222a7f9cb1df695))
(br 76
(br 90
(k 6 8 0x10f5151b03fa55a62729587cac478fe274b710a8187a371710f27c8f9b89f23e363ddff0307f47636819ef0d)
(br 105
(k 7 12 0x830c67d2543e92b2d0c6459942750e20dee1b52d4a8957ea7c21ea2a9d523ed3d4dd2b2b0fa8e93a46c8f142ff09f21c8f8dda42852d47c0447c24da2549bcf61e11f1b0614abfdfb0311d8789e9f46d9688f3dc8ec3c4a8bb2d9b8495ef4d474504eafd7f81ce7a958d81966b2d07325a6b53d053ad1)
(k 8 15 0x40c5c7fc0c9ea3ad110222dfe46cff8eaa422e367facc4d50d8d89f13ab3435ee2829d0fa7ea5a3293a4589d59cd47ea5a214bb4ea3a274651fa2cc8b4eda497cb66ad11761950a2dca92ed2a21d3b1787a0c3dd035388c9f5520f2436323fe5b1b1fe3fe32f73f48d9fe1357bbf53b0f59a5c0ca86aedfa254548bb4ac5c5b976d18788cc35eefb13e3dc879eeff0f79ac6d6643c7f9f4fd1377b9b60627b1b3f44f50b0f3dda214e45c6d0f04fcdd238d91f030e6f70738f91b8789322dfe21e6d0ea368e6fd47aed2aa1)))
(k 8 15 0x7509d418a932c3c14e87a0b4ca6a2e43c5493ad343856a7d4d21c637bc6418efb16663a5c7ba85120919a70347a361fb412cd8e9511b43e2e11e958183ed2aa712aa12b58f5908d98e955396631d5b490acb4d0f53b44f234c879e422e838790f3ddf652c4192321d2f59968c723643cfb7f90f12efb63d64f21ff1b31d0f1663fe061e49563d2c8dcf47ea1e7f90f3ed8ef70da46d373fe663fc9d878f72549ba1e8763d65433114252e5a31c81cf5a701548599530f11e2a5ff030ff59a06f78c88a87bbec4192f0f448d318e7bbee73410a4c3d6646d4e20663ce443e7a8bc6c87acd2a4e48b98440e72d3272fb569e418dee27c953c88da0687a1cf744852e92c740e72b522e45cc7438ff23c87818878569e58e5adfc31d364e93f5712e4e94ea699c268c6cb7bc65031d)))))
(br 91
(br 130
(br 129
(k 8 14 0x43486cc486848e1e4ed8466a5b370b593c3662991432be368691b27437c3423686da557379b486ad44c89d4896abf9382fe4e91099929b447ad66e1273787ce4a891713e4091737ae836c6c2668f0db485391e6d1329f047a1a9b9b54e1766d92dfeae46c5bd37aea74aea9aabc356b1907548aae51ca3c9d573685095e3353d40b44bb2ae5a84cd754d2d55736a3e6e49c50e6a9c89bc9e9a6d2aecd10a4a8953a8409a2852d43a976952e82d483459a71f2bcbf36cf6362fc5f86f2fe4e910b79b44ca3d16b511e45d5d3b09)
(k 8 12 0x1268b272b32ec20d32d108fa66024e656689414e61a1032b3445393e5a9030d28a2760229c95959a29928a12b459582551653a4444ad61b3993b4c41866a0e3214e2250719698d310669c661a22c4c93e2ed2a838b87f1cc938a70e69986ce486c656605d9e87f96a65a31b0a7132951266989d59ce6560bb4a902831029308527532b38b823e5a66a65a30f04e9cd1b479a616b9e99b1b23687a756615e69a042546d69a3c598932ce1e5da7656176730bb4a93749d7e930ea286bb2e93e3685da3d2a40a0c2761e06f53cf636b38b845a2e6d09322cda24c45a0d022ed2755cb539cdc3a844b366a2ba4fa2e830dab31024a93ed39ec6da309))
(br 76
(br 105
(k 8 13 0x1b44b6d67d2367f934a088b5fa743fc9da0a5afd21e334bf0db1b19b0fb487d21e9d0da43d3abf336324246692a61275019689510620ed6cd14166bf53e2fc4bcbf8d880afd2f4edac4e8ff274c239bf5673521e47c195530f9e84eaa50926efd9799a07ed04b535a04848de2d52d35a3d2b2b20216a7ed653d9b836a3c812749bcf61e495fe204418df1b23c4589333bfd2a1071904de62fd45a74408da935f8458834092b4110f539071966c0c9b99a254cdabad2282cd2fc36a3c8ebfe0611f3d081a0b361e2849eda6360e7114048ed04508ca3fe82950ffa0b35fa4043597e1952b530ca39cdc19a91418bf3f8e61cc6d27a7f35c6e5ad1)
(k 8 13 0x10d68afc27445cfe8f5f9425a8b5578955dc2424df61418ba1a45a4c5053ab35f8935787fd4c49cdc54d1743506fb5dbf45d8e619a9f2325fa2c8baed062844653abf59c6c5d91629c651764748daa6fd4b516d117e2eda254823e6233976654a8bf19d03174192b12a4e8bf40c5d2617f532744a8d1254751fa9d5fa2d670f19a29432a54cd8790f3f4498835da55420651b516955a8478ce9b24c1d49d4d43abfe5a3fd0f0ea918c8692756a26ec52744ece4a6c04ca11e9d21e4ddfa75a0a2d7f03))
(br 82
(k 7 10 0x43c142955dc8c5243a881a9c3d1b689153f48d9773b21e1a49d0f46c4aaee2e830ea9c9525085ac7c5abfc4e8ff2766240c3d0e21d1722e439029d5fc0c9c97e4a8d1254fe5d895344a93590d3449ca544a9a24eafe761035fc64a489554b44ea283034e48a8a7458bf3fd0f81c6446c7fcb6d240c68cb6ae4ac2566b4ec94d187aa50ed3)
(br 136
(k 7 11 0x54c3cd31a2b51fa2a4d1878b38d8a969afc68922122d34f952cd05dc3cd32855259884a2ad30d3335ff0f68a1c424fd25468b35f612a49916bf93a362a44db444a99a5face1e2fccd10f53a1da6810fb34d3e2ec9e90e5f99ad3548d3054afca1878a169bf5662548a8bb20e1220e1efb11b54afc3353e3356919552d30934252a5fa85a275)
(k 8 12 0x212425fa953348da1e43c641a27f598a94264e2ce1e4251981afc3284a99a7ec2487a08a714e7d27632d321e5a8152d340d1e68cec509525053b175f85487ec0d3abf03e9a32d548a922d3ad30d34e96668a8440cd368ad50e3f411757a55070f043ce53abf13a29c9d43b4c1174eafe1f19095418878193b13a8769ad50210e54854c3d2a8ca0c40e32d31fa3f552688ff126599773120669a1f594aa843f53e22cd32cd034e90350859c3d038c846cfeb325a8ca2cd354afceb1d)))))
(br 123
(k 8 13 0xcb24cd317665a1e2065a4d14ccc69b5f96969aa428481da66a2a45ac0e3a9909334d8e6890317e69b4533412d254e1e54c9d18e612ec8198e68932935f863a071d5089f123031338ec34359264353ed108792b1da73909334e6a09332d33355489316a32d0ed3868284de6594e2bb4392a4c4952632d0ed363853cd541272a0d7c538b5a98929b4c7282b530a1c3e94e5a8499f4a72d6a74d1750db69a686daea6607191a2639965d9192a492b1caeb450d32cbb3186898ebf18f0f0a763c65260c72515d47b2c5aa4a9f08f5a93799c345a99692b1c92b45a711)
(br 95
(k 8 14 0x319a30f10e3a8276725492d50511a4a1e6643c80a928acccc6c7037ce519288c64e5194393247431933314658a3ac0c4653909f8ca72689334321e8f25e06494d11a2a0a23490a0d0e064961f390ae8db4392c658e9312643cc618c91aa6875489721c214999892e49430ce4fd4399d1b81aec9c9694b53311f0f54827d4d999f749255191419996b39868b529a9916926e992d69a4ed374d64b19087c764a4c96b3907e9851f41818750f631a5c5493a496728ca1c2727d18682936384ea65412d240d15a0d244f86b439273968899aa50d11e43926d10ea4b9254392549b1e22d3)
(k 8 12 0x31cfd46c659764acc749c3c9ca828cc0c2a49998a728c899a0a22d3049a2cfd14d45b4e1a68875264d306d3454e9314115c93288c54ca6e0634c29e82505354ed4d288ea936389328449b4c4d976498936998429b395262afb4a90d3445aa6643ca0c6526c710f5388cd0d26274465398e94355d39a098537031162a4950be4aa2e1a6886897c71256062b739283494658ed343d2c1a28693e2d50f63ccc3452b87c8d3631d9625cc70fb548a6cd58f0f4987d9fa970c2889f69f09fa0a22a68614450f0d34421e8210f413086b88b1da72f))))))))))
(br 127
(br 105
(br 94
(br 128
(br 144
(br 169
(k 8 13 0xd24493b4c93c61826d0e890894d986995ad2c4892a16a9b22d4222ccb26c4d9cd3209b2aa85260ca993e46195d5553541516694e91b30d054d4618c315d6b651964d9175d4484e92a4caccd73906f255661a49125465a36894f942cd1250fa998c835a3c9b23e2b933668d68b3288b50aa44c9059c95d133054ce4a4dc8c8de32a652513a41532d1142c34ceae26c37a7461a8443aa41fc87ad82750e3f8da39cfd5d2ba6636bb)
(k 8 13 0x2a4991522ed42694745d8bb4787d285264ed16f9047c95579d99605b68a26369f16a2768f0978da253e47452d1ef94e89296a25d871b0c3a5a2c99a4a52d86bb5089f3e47ca768b30d5232c9fa6c47493459a261d2c21d364b868d1d3e25c9b61c6c23a8b4b99a3e51d5dccc284a92b9251a4892a444b453e495f33b0fda4284b5838a5aae9fa6c264c3ab89930e0ebb1325ab2e463e51d0c3475775708b618aaa85f3079985095c5b996aba7c25e4af99d8992ec8715230d429718e4767e9b09c9c4fe345129f8d92c30e7255d3f09930cd19cd6d36264b56588b264b5344c3a595b20e41eb69b0b58e9f261d2e662a4a11525716e4791992aae65a7c65a66aea4af99d868a6615325b29a43696a225a256d32336669f2622a6671d13e2252e4db0e3677))
(k 8 12 0x44ad43e5425accc638c35ad2c3e5425aa5468a4a3e666cd262176c322af94a892aec4c8b52a69930e4739829334959b0f1325a830a7454e66a126457539a988931c44c567eb5ac94909f329424cd1d5ad642d6ba994a827632244b51fd332516a3498616a91186892b8aad4c5a861dbd7b5dcff5d4cce60a1339c9a44cd0e2851f530916895599a7d9b1b11513e63ce430d3b9c89b68977358f8c32d482cd44ccd24153e0eea161ce6462a4509a42d95d133054da7c4cd354d976c3928575335309991a7c286a5cd536c38c86196b3704dc967f231322a2a154cce3af7))
(br 123
(k 8 13 0x91c5421e3fa6cbb6184fcccd130e3e43c5720a9f07d1fd365d93ac39284fc94a2a1ed10fe63a1ec38a89d29e48e4b050d65d9e413b254d976a18ece42652f5992e08f14d3e5b9d861cdc476d230e932327254ccc479521128f4fa5f3b4d93b0d19ba4626c8f9d9a491c7424c979b95791b0c264d147d4d7612d1d11f5324a4556b3b65c842bb499784c8f2611d4264c29f30e4a1265a945575332f65849b2c47aec132cb4984954930a1c6f4dcbc4d96a1e4a48c2896886192a7e7627c5992e6b0a92693744937153252d34930a6e671112e4c96a6184d09f9bad4a5881918671fe6e24d51274891fc7738b0c24e5e1fc7d618c34fe065948e9869d45647254d84c92581a471d1335311249833a247d4bb0d7650c4e837cbd36b523a97a659719)
(br 93
(br 124
(k 6 7 0x8ac9492c8c12e47bee7e1974f233259dc84668479e4958a89b284ab89d839c433a0e9509bafc964333)
(br 97
(k 7 12 0x1261e5164652e5483aaa493568930ea97508710e24c9fca8a2a7d4d833d5c4b9332fc1d1b448692247da227907128a74298be4949ea147c8423d3a5691305031d64999888d91f5311efb9087911ea14167295)
(k 8 14 0x13121e6687982c949cc6c68a6624df62768dc948dccd532126e20a51e433b929f71908da2a8721f0598899a1ccd24b059c89ab453326a8b0a943d943e8791f52e52d164b23e40d1ba396d4d66612e4790745d3c9dc9450b445093a1f48b4da3733b2da40a14593733acbee426912526682c6e72335058893747c92d46324fd37152449320d6b79bc7c285a20d7377d87927ea992d441e4a18888f21c7f8dcce42264fb13f81a1f25125142792a6a3212724e64a2b254c96a31b19a23e420ff218dcccae1254ce37390878d92582cc44963634498a6efb0ca3c91b50a0b25a8833a2c4c9fc8d905929bcb78f88f21c7f99c84d3531a2389154cd193e87daa6794a9514548cbf4a9a7333a58509533c9164cd3c2a69550b449bbecaa9420eb5712b1b143393ccce421a292cfcadce60b1d)))
(br 138
(k 8 14 0x4590e3b8d2254cda1ce415d0228c648c845a1d42a908b30d42116439a56a494cb11e459c44f9de335910e4aa3222c9524a688c745a1d42f910e668cb09b9da677f2673926707908acc8445a6ea113626d0eb534921464792420f271256b3334f888a0f212b2956182dc5745d2c90a233397a24a4a7227eb2285f21e5193e44f8f34913ecb258a10f241eb69289b27d972113a508cb4fb344f8a17ca54ee24aa126721336227f2aa3c87e98461a667731e963441e5a29f18f2f24a68be67625f43222879330f31f31eab5b13e31df231e5f3b1861865e1e63a285f34b4592f25e6b0f9509a24bcf992a1c954d84fa3a2a5f34f0f93cc95961337ca547cb3441e7e9b9551e4a1999259dc85f693)
(k 8 14 0x8ea37592b246d1d9c9f2951f29ccbccd11bac92622c9f2cc9b31c3590e3b98e2b142939c8f9142b48ef5924d2e56493668479167111f691074586f4d994a154c84254961329ca36b3359052b254c84954d95746539232fd13209581bf4d1ac84f285532145841499abcc5390e24ac6c9785f1664d8965b93e95ac8cd099a9cbe322ba8b26c6b88bf4258b32dcd62b6c327c712542de6e7d18e5b99c4bd073caa51619c54934549c433a553721448509e43c99b1115d264c3a599b1905bd2e629cc0c25f4b62c1bc5717e222a56952e0e5b955414a133d6d1656c97d2cd641c4c9a2674dc85271f)))))
(br 82
(br 123
(k 8 13 0x13b4ce235d40c99c3421d2581c840f71f4748ea4b218192513b3112e81c84aec45a29929a1764d9e63a2751d908438f250d3b3eda622a921a136c32b6a79f63a4344a9054d9331d1c89f31c592a4639527d0d64db4499268d121a63986a38a91110563ab44fa0656c92a6ccb63c744ee3e1f5338ea2b0d309252764ec872c93341196439034cc7456d254f84dc958f054ece41874d1870514b63d04e240c4dad427e9ac313653606999b8a931c54c8c5d9374fd434dc0e4a2a443b1c1b51e4dc0d9719)
(br 98
(k 8 12 0x872fc794645fa422fd1923a65c8533031212c8fb8ca7c12f419084ee428ad04456233317e25c7990bee925049dbec7db2e32c711d4c8fb23a998c933889110438c74f8e9f465a3a9912d8ebee42a920640c8ea5e4221d215490f21c4761e27c7b8da2abf48692d125e26751549764651d8183ecbc1bcd12ba7d97cec63865c8d2f3e92f6889bd054999a1e2a4cc9923a1264dd6d37ae824ea651d75967d1334dd3baebee42f9)
(br 93
(k 7 12 0x4144960b1912643933211963c90f47c8fa4a65c0e0a2650527628259568994d93443a764555a2833b5097ca5aa6a39412bb119db2e428b0fb9083dd04991e4a091d7dc86920cf3359486d444862afb18672950969b533a586f133a9a1d7e1f49313a32cfa888998ea2ca994f4ce3a8790aa48a8934b41b64a9b12d43b2e424744ccc27dcb52a11592ced7ef9)
(br 138
(k 8 12 0x1490c7498ff39464a597e1fe728c8bf818952fc86ce41fe771963d044e5494a8d113ec75f89320e7f031ce66e99c7642fb0790f29346427c8b4984ad2cff4186845cec872724e6821f63293639233ed330694e42c8e31912a794983e92a793fd0642a32669d8ad2852624d3e5258e24d4968953111967d89988f1e4a18ee0cea26663a226b20663a6c3ea2c22d4663b2d0e31d2d13397c367618e8727663afc18f3b5fbec438ea3e8e227c8b32a8d3a08b438c67d44418d3b90896ced25277434abec18d5f7d89522e961f74b1169b9da8cfef9)
(k 7 10 0x5fcc4639a24cd044966a0592fa1c998ece44b89da7c9db1c21cfa8b9c9070997dc7553210a4a4a6b9790f4351d495464dd251c642f91054fa1a688829c4956390d232c77e84ec7526516972a64224226e0a67061829ee061161535335c8463a8c4989335afc90a7682a6d3b1f)))))
(br 97
(k 8 13 0x8cab4a9499214e8b52a5ee16a5ba54a33dcc681112808a15d9ee4045491226e66f7a6c44126a33e8a30a5d35467f4a8a911543e9a958093a09325a919eca231a5576f92428c851090a8d2a5084aaed5a790f781c643de323de0225c97a4c8b1761452da4a5642a98e84ce0e95090d2e024cd233ec4de024dd234ad2e2aa31259094220f2148ca6a3b3329aa4a4a83cb52abb7c9d4518d608f4cd3b2123699a557612a7eb443f52b03095448508bba0a54ea1f53b218f8135522d6069b152445256892abb7b89511d4a9117bb444cd2351a1ef925a4b9422967d275f248c5dccc5dc1c3e92a508ef1b8ec86029904aa249d90890a7cc7346362745ba36aba260615b45a7445ab42a7218fa557627431c9fc0d36b52066393ead1214c9210a32313a5d9471d26672957b8c72722725da97214ca544e49f22e4263a760305)
(k 8 12 0x48428d2a484a3334953f91d334ea146fb11e4a8d1599473b4ec54254cd4444e99a3f9471524a4cc8676484d126646484274958ab3667010fb147338a84ce3a4ebecada0265a6642c510e6692a3444388b90aa4ea242a988a0a274957c8fd3451d089908d18dc448da0619b11908a9689d440cb534513052361fcfd6884aa249d06b256a6bb908414cd4492a8b26e9292a9381a663e166284b5909a2691f668942a90a1349214489b9427d3355311050a1d0a52cfb29614ba6cddf67f2ed2a11622e96874ebe62a2a4d10a968b34549a25aa5a346362ed1b90c748e91622d662772116b1b4f9a30523653459a6b2d16668c6c9d97721a991f4140fe3bced3b2125a4ec6d3e1772116a969314fe431b8ea6443932458d112d4a8514e9326b096a5532bb91be602b7))))
(br 125
(br 138
(br 124
(k 8 15 0xcf5f92a58c3cc74d8cd1fccf45d0c12f439f97652d372333b27696dcc1e5398e94d96d0e1e9321e2b4fe176a59fc9b94f96c3d2a4b445e1f37588549368ccfc2da793f92f3790b0c294c63a9439c9439692d287258b858a9c45cca157319fcb130c9f3c9438314da5a4e6e136573149313629339a58ca18d2e7f0ea4b5192e8a711e48902573285d3cac48c98a274ad3158e9f9da8c539262c43c92e5086525d3e25d4a32d627f2c24d962a7232628c52c962931625b825c9531a94b72c4ff5751818d6f410b731ce44a89b1fc4b8fea34854a5883caa43cc657b3f5dc8c28c6352962049a3cf2bd17651d7d522f4cf12a14d629b12a66962931264f89f31a8e862c49f0cea1a4c4fa8d8b33)
(k 8 13 0x3452122e4de429b03ccc49bc84eaa91529c9a248e42b724268b3c6692a13733909a2254cd24c8ba8d6e45c63a2ea30a99b99e8bc8587110628d341908969a5463149b4b57e26cc53c868a1a48d3b0778e93363d7e429b242b79c83cc755231c518a0a8e470d0a39da47218ca942b6621fd0f28d0226cb74a8b731492a6c9527e421867f146c5639234cc5bd0433e8243ca38ba04a196e96a548da6651a7c30cfe62b1e924349d27e49676474f3210fa66c45520a39daa491a770d276c78cac44592616a4a93322643592be25d63494d8895b8458ea38c8430d7666a84619622c62230c9312324d1ebb909e55227c90b0c98a7e9d93f91ac632bd))
(br 135
(k 8 13 0x7ca54459364aaf4b11aa7c962a323a7c8a96a917255621e43ca4a65ac57a93049946a9344ea152956a8852743aa55f21d41fcea955888f152792544b87947ac57ac303faec7ca6cc63e42bac5462330d1626a92154622a912f90897b548eac6a2f949b143451622c4a916294bd4daec4d8f91f28b5f99b4331850e32bd10aa58791f2a19c8b75da546596e4e45baeea7210f652d6e3e686bf11149521b2b352607b4a9629714b5394b499214bc644e52a12f4358836d5e429b23a24d7a9085da6c7f4a8a59769b1f28697a9758d4586cf14e50d9e5488d98d7654d3b0bf6298ccf14916b593e4bb4aaf47cac53652458c3458be4524f9628f92a4c56a98d46294b13544b5622232b6aaa4588bb2a622bd0b154867c7454b56730d25a2a45eac4a3a8897cb458c76864351d62be52733)
(k 8 13 0x8bbe44996ebd0935e952b131c5d854a8d6209da5d62a363b14464b74591912ab75db3c0eeb12f59a294bd4d84598e5daf4b154851ac428d4a58b1d8b3309b2a54e0994d952a76a83354ea912a2a244aa49d90a6d7a136549cc475254b552c30a9af4e6132a912ebd61c645482a6424baf53733589213441172199af44854a58899c752d4c837c857aa92dc2c5861872b5ec64195461471d3546aa0ad107f3aa558606f8baa562256242589bc2a6426398d4c254b195a621368f0c69790b0c5895231ccd7b515d8538d55490563c6429e562654999c445194a13e3da8d33589334cc858b1b)))
(br 129
(br 140
(br 103
(k 8 14 0xa52dca714e509ec539ac2f46d24a3696d425f892b54f91ed434bcec12f49a093216d0f25d39538a120a909777ba5e4b2b0a724a539d45aa9492b544ed255fbe499368bf22e15c7b2c56a710972fe7695c944ba9d02a30979fa3e14e5b14e6ba58a723cb50afc96429709740a8e56c30972455a3549a8bfa4c5c991230ad7cced7e3e5432536830c8f509c423d424bc957abb14a508c62fc6313a4cade921024cad497284a1a76bf9285f96aa31055a92e23a6a9f3435fa74275f26a97aa13889da570f25c7e92b5bd2d4e8b036a3c8b52822d4a4c962a329622cbd1b60aa73c821d7a40a9c2960a7b9628f13240a8c2757a4086f52d4a4ca2d6acb)
(br 123
(k 8 15 0x14e5b1ec2d4c7309253bcad1b26ea0829f2b8ea5cbf92862a5cbf4c87b18d6aa3132928a09855353952bb1325a91b538b293b350a89b53f4d50491a571d92a6c4c831a1c36a3c9b378a314e631414764a9b5ab2c5a89b32c29cbb26d2f4d5291d23a973a851a5cb54c84ea5c5a89d9098e850ce8918e51a4e0ac31364952e14e61a5cea15b2523ab5438a71d4cd1414d53a66a3b254c84db0d3729c50e569bb2c4fd43568a1d753a2459b2582ac44c8936189cd4d4e0899ca8769036a9d7665d4cde24c9b24b1d0a75dd4c498894db0d42236c3061aed1b90a651d4b83ea5c53acc47b2c5094392a6d6abd)
(br 143
(k 8 14 0x285412421d5464d60ac317a2f512b50b70debd458a316251a5c2c66b056185ea24b15a83e57717075519624d60ac320a2f51258ad6fe7107b2d42c5263dc5d4628c97618b730d16265050b6126bf2bb053689d283579096a25d46a50ce448d5629627917a6abf536294992f4b10f6589ab1750455c9790946c35dcdc48c9753d3752d7a296bd2de3a7c921415864d5624145a98f4b1325ea0a18f31a58df1ba989916a87334b1414c220a40d2cb515240b0c992c546a7)
(br 138
(k 7 11 0x24a5a986a317e32c933b8bb17e9351d0465851a2c4ec94a79d9212fc25e4aa3528a5afd6e1259fa469ba8d86f924a504a0943acc94a713665ad50e4b4714dc2b5364fca95dc96be1c49bd04b529c2b4cda0a921769d336b3259dac42b99a5888b136b516acb2860d64bd645892f659dc9496bd)
(k 8 11 0xb126c9332c4dd3617e41542414f92c537374984de0aa52c59717121103055284bc6d62a720a415867c8bf47436c15413e54a1528526c829bc59a5c1b53a1b54abf6a95325c30cd59b86f25e7721334368f24ec48cdcdf055e825e569fc94cb21a8e83ea6c8f5faa44993b123373792ebd58aec0716a8d517a634ca5e42668539966d0f20db371bea60de6d8eaf49bb560a0f99088da9c26cf2cb82a944d976d56293732caea6446e42484b32f4b663a9c26ce25395719b2131d966f0499353246d8653a5c4b53665ad56347)))))
(br 124
(br 95
(k 7 11 0x11713790b148ea428ba4acf2729188b24cc5526764b6860c251a4e6e2ec48cb3cb452d7e769ba6c9badc31d26458934dd0e4b150b7498d62a44a8992559e4eadd160e292cd5761333909da09a28b9c4a0a5a9509d488da90947370b7ad9214b6a6a1c95371f)
(k 8 13 0x26c1aa61cb452c74bda8aecb133c2c54653499d846197b391473750d5229cc32c5371513653526147338ea42c50c64d9522eca32a4afa969b8f83ea8c1f54a5e9635f2729292551aa62a4548ea8d216284ece52314399c746299f212666288b3169e18aa39b8bd2c49333e8715878bb14e51976589c424b594ea2a52e3e588a5c7d46a90bb29d4a25425546a7146bb61847ebf2558a6e5a9717a28e5a2dd35538b728d76678a32971d0cf51cd42971f2ed532d0bb54c84ea2dc9b16e2a4b7ac88eccc689771f9ca5421d362ee3ea30a926e6626cbd33c8fadd77214e8a5a4ca309528d86116875eaa41e4a1a1d2610eacaf53a9b126275365d94b48426cfaa361ade2a22aa34858aa1))
(br 156
(br 91
(k 6 9 0x28d0520a485055d946cf11d2d8bb4aa42265471f11d5ec54136bd4494e30c8b14a4ca8e3e4144aa0b0f22a8ea0b4b23a8aa3ea367ad42663e498990819da8c6a8d24ca2d9ebf)
(br 84
(k 6 10 0x2f4d530ca322a4e9ee47547250a36acb4264bd17a10ea323daabb17b153cc3c3dc24a9b43a75aa29c8aa4c87aec4994e870c35d8bb30e46f75ea8415d1d2753626ca99698ea1d76bf)
(k 8 15 0xcf484f714643d9e28d76909eea12a22946594e61af5ee14e610a34a9964ad4e8967c144991667843a9576bf0a35a97e2b4b5828cf1ee67b2c5097e8aa1e8ea0a935281e61e82a4d7a19e5d8c24ea945297a2f53aa113a5e91b61823d869d2259f0501ad3a932ed4abf9a9c414e4493a97284b58e8b54c8539b49523627646f78284b96a82a9c545214b94223a1bcc336d460a1841f4c2955faec5089315c6f3449921a615f88ed4491a1a8e9860af71264347bc74c22ed47151ee5a89bd0450676695f88b24a53986f782a754a4ccc34744e9122750e18422587377ba8448e3e2be950d2878aad4496a230c31ea24e86d31cc3257bc157a2fc92a84275431f02764aa38284ca8c82a757e07792a7542f70a3448f224b518284d12643a749291d46cf3515faedaa9b)))
(br 144
(br 126
(k 7 10 0x18a67a64544c5b48a31ecc32eebea504cc7d3a5d8996289567b542ed1f315326a8a92d299504d59ba8426ebd4e865a759e14152d1665b3cf233c8b8cb26d37acaf512112cf31532b506967816e969312662a6cbb528475415dccc9ac7c5d93345b3d3233d1f0bb56d320755d916cfa4ccc4592626d8a23e995dcddaabf)
(br 84
(k 7 11 0x13268987571aa5ec946ab148e9575ec54455464549d8d64ed3733aba3618692c561e29451d1f8dac428e668fb565a972568d96e22c9b2ae8db0c55e6ebb5e92d17af7274c56aa843144e98a9b0995190ebb5293b2768b92d92a6c46cfa46d0e4cd2547aed62bf)
(k 8 15 0xeaf729c9d33cb11ee678bf32d628f2945097ebb11b4ba2430ccb7b8bd5d99e142bb1425fbdd3226ea146d126316a1ee5dc153a1429d6a88aa84478b511ea1a9a757a0ee9d2f43eafcb5588539267b895a8c1424cbb236a7a8a944985fd4576d52a6ada8e496762a29dd5d25999415463a55c43cb33e8b356c96beb13c8b10bb529aa30d2524a874ed6297045d3ba8aecf76a8276766f45c9dabe7d58afe924145aac45096a284b599af4829052d56223e8bc157b1b448bb16af716a28636890f212a7d5f8a31cd6ab14ca6c67a2a4dc2eca353c6d1214b96c7d320934cc7c5189d26516cf5f8b122444c544ed4b45b3d6ab714a6aa5a4b867c748dc14b144846e3aa50b54da3643d0565ac42c52622e9dd25374d946d53c85d97c13782c34a4c75365dd5c98a6a2fe9225d4f1b20a2c51d5ab2d32c5)))
(br 152
(br 130
(k 6 9 0x9905463acfa19c44e8bb5e9512c4f211fabb0caba871d4485aac51f3dd329b2d23696a177574cadc40840b3cb13c92d2d4d132d1243486da52d32d32c5)
(br 95
(k 7 12 0x9d4542d63ac507907ea75165d9a63acf1fa4d98a4ccc533c52dfa29aa19a58a9322a22e7962a6c8ea8234aee9213a45d8a9b2ed52a50a93f5767b84592a4751f3abf59e23eb711d99a3efd4e893136519775327c2ecbf1d62a6422e5ba18b75984ea5a2751ea95d8a0a045a9e49291d2549d998955aa1c3ca1f1726536b1)
(k 8 15 0x454bb314991464cb3c8a9763f59e28c9326d1d62a944988ebf54e5d8fd67af44d8bd4755262ac43f48eaa4ea0a728d123c8a3ac8d31d67851b153233cc518614d3ca9d362658a136519271d30d534b152f7528a91522cc9b2547987d657a5254326692a765a57a9b21a4e97a8784ed665aa919e5390d4b532c558a5c7b8254a354b0c4a946b7ac87545c8733cd2528549360f31d499874b1339184da8733186cf1871587d657a1ee9b0a38fadc51a3ac51768f98afd4ca845e98a58850e96bd2c5120a723e53a8cd2b714665b3c4e99e3f4b71434d91d7ea1d1214efd3caf42f5364756e62ac6b23dc5899eb7045adeb24e8a367bf45894665b1532b5)))
(k 6 9 0x47419e798ec3c8eafc274936794a23e4ac14a511d5fa0ad54d8d517e5ab3dfa16b1f4545fb3d6f41))))))
(br 101
(br 90
(k 8 14 0x22e2aa318ea708ca6d8e2766151bdc8894a265172ce024344cacdeec304da1c9914b48d0f3908907f448e2879c93f4bce7198d861d2c9798739878fd27222495276b3430891e4af198a91d4944c93744c452109ba196661c65eebd1ee4ed0f3de324091b3dd2a48cc30fe4da327303fb0d370f13f61bdd7a4658eb128652dfa15112b4361a2e1e7b91950d1522aa5bf4436a27b917485fa812a27b9fa4ca5546cf)
(br 130
(k 8 12 0x8098ac727222cc78c88caa2bd5d863a9422c7f9c853ce5124847f4caf6031b0c32732311743678a533429c9b4487f4caf60262c3c589862c656294931269930e1a09ad4d2b53a2480a429903fa9ea64952b4998630e8739099a98992c657195e852a4d8ef70938c97667a02294a72658a4645457abb0a590c04c58d8bd2430106d95a86cf21a2ee42c587897a6f190935eb1d0d27213262a94bd9dc842f54e17b194c92162cadee79)
(k 8 13 0x62a6cbb29c5d94f2318a265ee5d88b264aea30698b89b2a4fd888f7454c5a0a4c919192cca348d438a92d50c96c8e0228c9362be422e4caa51e2a54e4d87545c99518266828bc3454b352629c931fc49aa49959ac41bd662c52614eb328650e72938a897a4a937baf4081a09629b91941116a74989092386d04409631722ea19410fb5195be546cf162888498ff437c891a4c889fd7a2a41672396be6025349946cb348449af5ee3e5232721f46d116bda8cad9ec3)))
(br 97
(br 141
(br 130
(k 7 11 0x1e48946487ce42266a52c25b6da5a6c4cadc2b6892652f3590829d332b12f358cc7ca183792ea1a242752e9910a2f4de4b933199a9190b34e89512a8912a7f5ed0e72f70791beba2652e48519978c79689d13b210998c845d4d3606f449b4993faf67301)
(br 90
(k 6 9 0x5ea54889325ea244c87110f48e72955ea745292352d214c8a5a557b012424c9214657af704a9fcb726e2e232971153f8894ba6d7ab1)
(k 8 13 0x27254d34992f45998e5497ab123212b4d2f6a2bb0b32545288b26d32a9a6c042646f539462ccfe26536f71768094a146a76a9321e4a3254bd13a5da5e2ed392a547331364ce2e909215ec043197a3f4993d8bd4dbde1e26b3913654c85151325ebdc4ca2e26ca95ec06462a54d17648444bdcaebd1ee80a6632a126a475523dc3a8a968c069a07d485ee80aa5323dd3510237890acd3f3f8f72c4ee9b1ee8090190aa57a254d12f43a8615ea2231d46979633329a4bd7a90c042f4a9a4921344a4af4c650d4f59bde1e4045265ea535444953212c4449522ec9aa9e72a48a580d349a84ec85fa404b154a665a534d52c46aa6a3de9b491ee58a024bc80c84408eab1031a6cb3409123e8892c4eef7a4af45892129e3e2cd214d5ee2cd2180a663297)))
(br 145
(k 8 13 0x909f29b05e9f34b8c94d1d43caf5522c4f95343baf458a42cf4da5c254f92a69612acf45d36a322e6897a5489528c2751d549195ec8542bb0953452e3f9210f2689055ece536176a919e589668ba6e661f2b7242254d12f4b30a54a9a2599e69250df29b0bd9c9437c8a390aa62a035a54d12f66a1ad534b152534cf27854d362e16d335989320a58a428926a4a962909f4ab905a19fd7a9b16e534bd5490513a36c845492b2d9aaee030f17a3893952cbb0d13d97697176a19a8b3142538a7358975daf6320bd50aed52242b135490c7468d342796a50a6468b3c4fd395989f0bb4ca72959086d68c140fe3bd25358087f292aac3c44c149a89a93e5b19d123ba867216a50d5d2f90844902970fa3ba84b58caf536f7)
(br 149
(k 8 12 0x41cea5ea5cb517b194144ba3229a4ca5cb512e0a34097a9753c66964845181d5469990a5cb5998952a51925d76fd0bd5092a4b4255f34d2f4f22f5115886a98c75284a69e450aa4f95181f34b4e488aed1e95222b11faa59113e576225529c87e952d512abb4b854b551113af95096aa399826e86b10fe0f27f4d8951f2a19aa8c4e4f951939b69399a96b102a38c8f92334b20a518a31fd2b3917a17b393e52a97a1d949085d9ed2a07b4b976950674b976bd5883ca5a7cce50d162b551d459f0f)
(k 8 12 0xb12f422d76f94d83a97b5754c54f713633d165dbf4484f90a37c97aa98a819ca390a6dee7e828eb24dbe52196a842b25ec551613a67a2dfa4fd0d45cbd2c44ebf486bdc5296213a58d2c895e933214dad414717b9917a196629c8f28cd64046723ca5a542f4e27e9532f1fa50c50df25a9fcfda5952a3458f72c45296245d0d4c8a9d65395ead4265526893727325a98a52c4cf15299a4854ac54b8b9392a33752467963437c9e48089333cf2264f95191d2f492cd5eea14d8b10752652a2f5628f152525f28ba8d770f))))
(br 93
(br 145
(k 8 13 0x20eab96e62d6c53a2e68c0418e0e62ccc355a2354b10a19aaf666294465664b552b11195984cb14b768b542252e508d52c632bd80c6c9292545d2a26cb76884a8fe25526b71aa12ed5689f2c5ad8294bd354b18bcc45ea929ace43551e51be6662641a4bf54a944d56654ac468b549a8cd9c82feaa53eae9996be490868a4b5712558a3ebe548a99f2635b9399aaf6030f099909392666a1f492c656626a51afc2fe3a2fe4ab1355525246aa3a82943392364cc844e52550aa44b91b538329433992cd425ca1272a74963a58c657a0995266abd18a4d952d568bdc45c5faa4f9528b317ea9588349f297139afa3a57df2a11257cc657a5051d2c45ba32bd3459f15)
(br 153
(k 8 13 0x8e99e588996ac84529aa58a544da6a7e84cc85aab30cf8abe43e49a9fa2652a7cc854a2228ec857aa1095152796a83fa848da1c549e57a17a8e9aa7ca542f51d549e46a97a53a58d50692866abd6687ea64a48791d4994abe47c857548f94ba944a966434f9314a93cb554611b4dacc5e96643546a958c3c484d1348d122e221a245bf53245c8b917485362666a6323a19d0f4d87d51aa54a0999098c3190e4cc5c19e4c926fd90a2c126fd4cb444d836916518c2997eacdaa45c9912a3eacc59aa562bf)
(k 8 13 0x1254994659c645e88ca4ca367a85050a390a22146d58c8a928c9512aa52f542fd067947218e892ad65899ea9af63224a5989951a6cc51255ec660af70f20d27caf542284f6174955b84957a22e92af4b1a8a3c82939264f94aadd26598f91e47ca844e4a9529aa2a5627cd442a54a589aaf751c3c968d52c4b78297e1eea934431552d514e29ea2bd12a6897a139a8a6a49632bd37c144a887a554a202572026f24b1923227292c061e635ea8425aa958afea612e5fa944b97ed517e9912da9a3a6a844cb5625097ea951901545353f48093b21f39a8a6b0524a8885714e92a026fa9c640df5187899828484fa9b5f89912e5fc9632b10a9256a21366f828a489990cb44e468a26a30506f18e924cc652e274368fa993f44ed534393b54d329b5fb55671b)))
(br 89
(br 141
(br 88
(k 6 9 0x26c9699aa91368c85693a7f0e69b37c1496a0a9192d0df2325a8294991c9536335234b5520b23094f4926632971321cc995b84ca54465029d2327d4d891a329d2327d27643a2e4ccb552bf)
(k 8 13 0x415151238e90f4c8a745cd12660b011052663e45cd110a3a88ea2d3a9980afc13a979a81fe87398a87f0feb513697809251398084fb46869b09298cd14bcd5ee18c874bccd1332d6724b99b012724d9fa3343cce4a4939485353494f8ea5cc6f78787f4449726a2749906354e6aa79cbdc485124c9430895aa4a4ca6cb79cc060a3dc2464b9329f7bc948881150e4fbdea6a706d264a9c95424b84f9b49905b9faa6575ac0632bd0a991a5a508995f8fd2a49799a90953234b454aa6378cd31a5a91a854e12e5fcb453c642664212ea78cc163e2649d10ab70a125d365bc8c3c96f0f276496869c8d11e4ae92e894e4994d96f0509d1b64a17e6d17e4ba74bd4cc6602d5))
(k 8 12 0x23241562c7119638b599bf41525ba55256a851b54b75381bd25a1a5e970f697925a19e5630f1524c8f20cd4764a4ca5e3214e25e4b198289094326e730f10f1328e96297928974bd4f195ebdc5184ed62a99984ec9b5882c4f999a6d195ea5c8c96e26d62a38a858aa428d629b0909f29b5e853be563151aa3f9525b88b96ca92deb613ab112f414972daf53701878a4c64a909fc96332b082a764a2fcfa4ca6c2732b9a89725ea78c9154e44e51992863115a49a5a297232b54daf5ef23))
(k 8 14 0x80aa5391a5425f96b1d08b98f0187c445a92e4057e991218f9ee22c5f92e9911d4cc5cc780c14918264a6c9552f704dce58e4b5530187890c04f73145493e9192196ccc828a7c75ef2507b62a652e18e4fccc4e58e549358c91982c9499202454a999c5d7e3dc90c056aa50952660262901314a987901272a599b2131c3f532951ee6294ea95089915263a9c4f93548d52f718f010a76388ca6552c54b925265171373318e4dbdc5bc04525014c87d63b157ed513e6395231c2a27d314aaa29339699aa9878526332529c9908cab4e262b1c4c89991a322665a4649966aa52e23262a7d6ab1))))))))
(br 125
(br 103
(br 129
(br 106
(k 6 11 0x4951d14a13952c752327d0648c4cd0f9cc7526c53f4378931bd9a059a0a4d7e4cd3e19abd50848d26bf5289709727699a7cb687a0d63191624a8cd4149cafca54590f28526464a12c506b7)
(br 134
(k 6 9 0x47926504b141adca694a5e8659075758c641e499908939c9490b590a65395b85288332e66f72662f44798cb7abac6331d16e9c8ab95753cac4494a204a514e7bab96a58cfe3305)
(br 78
(k 8 13 0x3140bd4796f57588f7126bf334abac683190b7988bd9084ca1e90adc16e5fa6642fda093b1025f99b41047c86cab18cc5c2de42484908935fbf4c508b5f83497e2656a8b90ade9229452b1451cb545ade7224c8b25624e669cbdc4f838a3d7ab18cc74246c52de72242c5848b11166590619641ac6ba59112458f64196a20d22bd18a2b85867f252732341a044967e0a3539c9b4505438b841ce647218cc144ce2a2fca14163a92850526bb9095d5445dd244193f0de8f0debb38d5c8297e1068158c963229c83242936294743c670ba9c89cd1d1e8b10a4595747aed6ef9)
(k 8 14 0x9fa671924a29c49ab4a1ade42f92a27e951464fd928c524ab727a1e6a34316e5297afd90c5c2c5062bd96485396296f2324a2a3053e642284a52c4b58e8569331d15b0505fc955af92ae45e4250d3f82844a9d9a48deebd20a7ba9448ce6b18c91d48c9096b171628baed6e4945e94b210b72d4994a8f2545335fc75fa1f3211425a9631d0758e8ad8285f94ead7c84fa0c9099a82a9ccb20a9198c4894e45542715e8a717acb12e4898c6697a7158c648ebf448c4768ea78299a58adec28f))))
(br 123
(br 134
(k 7 10 0x9ba5e958419272f8cc1423c9727e8e49849c849dce4b489f9cccd364cc9f6292b139498a51269f4187717a9365cce331d18a9083189f2889b61927219b87ea4c9ca32265fac397862a948cac4af0a22c5aa9f12ecb14113e669e5fa2945ea7e329303cac69229506292b6cbd074aa6e6711)
(k 8 14 0xa0a3a829aa9320a6aa6c0e6ad2760a8e91d2730515a9bc44fe15b114151d51482a7536106398c649c45fb2111e4093a4251982a3a6a88cc14d5498a513ab12569788f1ce8618b599b88f136629cd5a1c491c64c54ec144e8fd47c742e8851ccda26d5a14a56a6c418f6c52124dbf66f1190a7c11ebb4564682937040912979b9ab492464deb24c84de2282d0d132104bb5646243114bc4fadb239b92f48c24e5e1ce476d92c25364742265e6a89b18c4f9cc9fa4e6f117e854e3b2b039d4e3b330934e8668e693a9cbc24d024e91e4d93f283459284d9269d19a335262c5768f38c8e32bd05ec84c509b5ec549b9ab099190925e5666e26d7b218287d0da3e97a9b3142be5efd027d5f3d2547d22aa50e6bd4d89f26d8a2d44da7dfb371424f53952b5622d1))
(br 135
(br 124
(k 8 12 0x6f4ea6c5d9111bd3611162a5d173312e25cb5a6e1a29daa630ba3592e538952644a9364bac61a2ec974e897a32a76aa0c53858c652e254ad274fe16b4a96b58c34279074a8b1b5a7536c30774d879458792fccd4cca619a5689753a6cc62869725e62a32a72326292a2a69b66abd0645446506971151e4fead04bc8632a761a0417f513155a334952a2ad248629e4952a69798acd08562a9cad4085d2fc25c7f5f881668674aab4334474e2bfa1a0ebb4e84bd4ec505d5094f196aa4c458814d8408852eea69b3188b0bb335324ac34d51152e96219d2a4bd9a81419374bc5d92a1fd7e9d142d50ba4a99a5fa0526b7)
(k 8 13 0xa531a5c54e325b9a229c8ca94b786a0c232a72de1a42466c657a93119539195292b3450d5ba2c17a66d0e62295862c4908bb26c49ade6212661977658caf53a4c420d631986842a2a66cc4be95a50e7a26cb75e99b210484ba3c9628330e97194082ee865bcc4459864bcb141c65ab170935f92a0a50e297a1aa68b908b75e899272a56889516ebd0b7ac8b79cb45aa13952a2c5baec5282949935ce56e8314ac30bb9093b1512dd2a3c8b745977539ca4c9c92f8ccce1b1d13322e5e225094667e1064dcbda224cc311644d0e4220c3ca4c4db0e2e0c645d069519a1fa83112634baf44bb44688975eb0c45a663451717a66c850618b211ac95334539e52614a569fd86819b8cd10661c5c539625baf430c9716f3950b45ab11))
(br 126
(k 8 13 0x14e5baf4d114e52cfc2044494e935ea5c999374ce4226ebb4cda31d23a286af25c31aee420e61cccd14e97498458e69b355062945ea9c9561cfe5e2932f344255a20cca088145a4c1a52e5d98c4ba7e43371121e4954f9a2d50d24f866a049912a89a094126457866d052e3348314a31a2c53a6cf220d6b49978971365751625d0679132bf336330d99c446a94a205478c8a7164b98d54de869b88840a0c409373cc5449b3440921334955e866a6d32486c673578a08ca5fcb430d3a9bc857717)
(br 132
(k 8 14 0x4ccc52dc4b8b104098d2ebd99c6418a97334bb8684d93e13397b152e09b409f55e41cb75dc3562027e66b14b9770d345aa3548319a564d558ccc1ce7e8a8b133666af12547a0ebb16266a2a33426daab1998b12672f57977192dd7b2304bcbd7a484d11760cab199af66e1335eac5aa1aabb5b819a8b9bc84d13558b111864595e2bc54e6e54e5e8b909234ad3727ea3a7a2a6812eebf252dc55e562be5e494839fc657a4bd211772368c1411ebb2bc61cfd07958972be6e25caf978cd23d2f998832ed6e2a649cdc90cbc1ab3f49cac978936690d58ccd8af9)
(br 138
(k 8 14 0x12127257b44176bf8cc34ac820ccb206af0d8cac40e34309d9096ab7a489fd85572665867ecd2669fa1ab18caf42f64216a4854b432423156a50cf2af121294b1a1aee93172468b921998349a3394e81fcb5a1d2c91d5c16e8b349a3399bc740ad40a6cf2484b13342c47d294952f4cd4d98a590cd4d9e4335021166913e4a9cc66a06421e5a3399bc44485266188b2ecafa28254fec38694321aaf186b196e14345a1aee2e0c34d94b4868662a5c88a2e26c8bc847f39926af9b9115648119a58a3c5089d5d893584498c737568cb26c0c76141a5cbb58d0c14e56a04f26689f1069758b14ac853b3455e1a23c832ed3ab1a3c6666f9)
(k 7 11 0x1270544424e0aa12324dd2f82a2259646971624657a7c847a6c8b0994dc36233311720b5348ce645d0540a1a232bd25ea1c5c116651cc499068144c141cc9320d02f9aa90510541a0439907112227ca4c24c58a0d7a24c8340c8e7eaf058c1d195e883a86bd8b8b11629b46458ade0a26c5ba3c4cc3622117a9a3c45d265ba75f2bb)))))))
(br 106
(br 123
(br 145
(k 7 11 0x9b2129f1762fc9f51841a8427c9dafc95361429f628bb09f32a8c2499a0de4fd7e4a9b31613031624489f11e07a81d7cde254912253e9b84af42bf3d224bd316221449f0ca1b60aa384b4411e4fc7672988379b413f5f3699b3f1259f88f0da3ca2692bd88828a74cd2f612a9)
(k 8 13 0x4264e2f5039285eaa6222a4a887f26e724ed530d2f423d3654c0e3a4241e5464d8a77ec3427e9591282a9e12bd1091431151b444e61e8893921a5ec44f244542a997a4c28d398d832a8d2584883272a0ccc4cd5384bf4848aa425fa19552272a562a8e1a21b312a686ce44994651e4b09829513f43790d41942a90932bea0ccca386854d1c9994649cf75f81ce63a54c28e3b3b044a15399da6c97889868898eb142250997a76fd0da0eb2f7e93329c4bd064fd0d51996be1066d31cfd09b32ccc32a8e76a913354873112a94daf6229f0bd9287ecc486ce5052f42a57b2588817b1168a1a9b2620f2bd88bf41d4bd7ea4a8686d106fd21a7ecec5250252512bd88aa65e31ca327c46d3e97a6c9798efd0792849ba257a1023193e63d467621a3d0eaa198895224819e437a06a19caa63ac3))
(br 98
(br 139
(k 6 9 0x31c5fa231b0b12fe930305fc3d1b31a068b20a2957ebb21e8d8bb3ca0a58a0c0895bcb6927c8a78c91b17654bf622a3)
(k 8 12 0x25cbb058d1d334d882d5d77031462fc5fb4636819ec146539532f8c8688a354ccc4b9533f8885197f23054a9d2e25d472f1a30584851c4429e572f2720f33946451d065f0d10d518a70a12f87d53a8e5ef98791921e5fc745d97e2325f51c142ee0a28c526129ca457f2381a4c26651cbe3213b51cce221338697e1323accd47230739388b25e660ca41ccd472f1234ea5b058493944429b0d5897e12d86a647551c8c458e64cc6d3f50606b44a5c4c9944ca0d472f04598c73a9a4641868c8d47058d853632b12fc1d6128ca8c106b128ea2998a39cc748cbe4588930f9adc8d470581a7c5184e50541c6c419270f2ec349094885da0d12a38681948345cbc49afd051058da1e84a8da220a9d17e5188324ca397c3df2107231f30f0a38cac44e63a91afc4e939488a3123471f284cdd3e122935fc1606b7))
(br 93
(k 8 13 0x1a2267195ec6c49d7a2f667090bd4e94a17a9d2945ecce3257d3611eb154c0c5f9115890f0febf5285ec8c98a222a6a31b14a548f948c0c6688358c3c66bf4df170bf84893b36320b147c0e3a2f4fd8888c87f93c248cc0e0a2f49f91957d3f2fe670926641854d1d5f2d8548b199a3cde0ee37c9d195fc0e469307f54a12819fa0bea911145e367f2228bbf52a14b45cf93aa2249a548ea22a326e8dc16a2152a3117549a27f153031f225af90df1154c3cfd9eb0c48c46e628cc5c435054abe4fe16303478475fa24682c363628c96ac56f3f62e7f2068f419113e454bf45488f55c9181ac481949103a3c662e2469d7cb34af9374494e2f491be41651e44c0d3b0537896be5170838ba8c869174a841c5d52b1139a9a221bc4a9468308398aa62e2a6a711796a54837ccf61eb7)
(br 88
(k 8 12 0x91c351716e2f646978a728c5b89fa9c7f54a0e2f1b0a315293978b7152a38bc3c4f5518b84faf4526a266c5d361471710620d7a9f54820e2ea35b849aa61f1109f21a7f31e3613f6924c4f854ced052f526710b791a5a8331e062f503152205238197a932462f65e2ea834944794692c8e069f99c645e89b4648ca0496aa425e32bd14d5061a5e8a9464934b90d51a7e5e0df03136950dea9081a6cdebd14d8194d2661a24e7325d7a9f919331532a7334f9cc2661a5484f9cd7b2308f1bc9f91c0c5ea066388191917aa94bccc7f31d3e40d6e830fe434a9152bd4b90581a4e8f09)
(k 8 14 0x5ea6ca3119819a2549f22a4ea1a2bf4c9234bd7a931198e8952fc26632a39191b0fd5ec64465415ec265e9f028df323868a38ba2245c5ba4e4c9529f22e9189f1fca988cfc1bcc327d3628d6e18c7320cc316e61a8d532f8d9173e48b8f949c9c44437cbd2645c8bcc496a2ef944586a917a4e51d8684a97b1110688aa62e4ad5314641cbc5190661c5df2b7878c746d0d45c2549f31c51c5d120833aa846554c45fa17b2f2129521a5eb3497a1a045a7ebd102389070d97c644fe33117e886a5a1330d0631552ebd8ccbe12434f917a4245e8974cc661a21aa9465f32f87a4c0e71b4a893c2452612fd24e17b193f4ba8b97a7e66a7)))))
(br 124
(br 138
(br 91
(k 8 13 0x174c525457a06699f440b350d09b8197640d2b17e9f69a7422c7f5292a6690f3e8336d6d340d2347851c8e1a49c69a3c2c60613d4752a7f699473721e519a70daf98c93a561a7270fa6692b0f47832a8c51b4c57d46255a72b868d318aa31468794e2855f3fa542bd0347848c0ca331ac44888f4a8a324d02cd9bd3469a4629ccd126950af919a66b4784ac0c5dc8c24d2aa10714792ad34eaf458946314a7878c328cfe174499f449b342bd0f4190f0fea332cdd022bc81a9c53e1e57a4c43e8661a467f19abb478c3868bb2fc6510f9bd049b92aa112a5897e51c953b17)
(br 97
(k 8 12 0x12108f204c6a331ca68c79dc3c4fd761773f26e8f9084e9762054f3f5188f29d8e102589273720c950651be768b92bafa9e1e9b2564867e48490a76060de1bd1741a750d5d90d27d461066b28c53906b163843506bb065a1b3b37902a722e8ea4e1ea9090cae9e14ea34867e4f447b1c4793ea314e2769f49c866e15f47a9c539434ec843794e29ca547a54409264e85d3aa8e1ed30955c4ea18eb1a68aba54ab9d4a2a1b4d95a4613f27d3b451a63193f3729b0d24229562c79d84792a630d331e7a29643370ca9ba1b2b137254f25dc8ebe2a4a52743ea5ab10b12951e951434a87d21a9527546650ad408ad479e62e7f)
(br 79
(k 8 12 0x1cd223fc9c12a5d2742752abda2b4c9bc0c5e89d0fe4ed0c24ce68f0fecb58ccc81a664cc8195f0c3832f66683588d35fb1c40d33499a651869af49da285292721162a31461274390c0c1fd2a13a59518932945297b1190b4e6e4cc58a8e1a20c588a965ccc484b141c0c5fb4c568529c58a2948120d3a3149d32a8d8f3b1222f49d4846292154cde0632c2f4e6408b12fc4fe87214ea4d2e1d4bd5789d2c47b24f4321acb3f89d434a1953371613ac9d472317e50ca1ab6422452117e29c9390a2c3da867f938c51fc935785ea6c9d0b0a4e87218189d49cc527e938f29321a4e8952b4f22550d274ca7f5182b8fe5f9634317e58c0c41a8d8f17)
(br 73
(k 7 12 0x11e7510311f331f899c348f31ac449d339f92713b33378bb40c95b4c398a9668d34a850c65272a4d33cccd1ebd27e9389fd849d3a9271434667e8192193a3c93abd7b2314f1761ea290f28c69d151e17ea521e175a6bd4e8b12da0fda73986cec5d89d8795e21e954d850d1e79549412845395e799384ed0d4a50d271e4536a26290fa1cdc9d4356317)
(k 8 12 0x9d3144a9fc9b9d4818bb4dcea6f08f1fca39b8bf8698c2ecf25f8c5818954850621e3fa6cbf2ec3f97ec7a18c513a7f17e5d9613f98d471713f3f9034797e5783fa54a23a840d36579775f038d5d2747a6e753787f1365d9bcbf4344ba0651a3cc62bc8f2ec8192791a6c81a1e5789d5d98e8314e43d3643441a055e15e3fcdd0d51862a0ca3639ec40c81b2d1e48447c0ca1c3d3648d76194b0a3d462868f11e8328d8e638bac42330349d1e5788cc0caf13a2862c47954d5d1ebb08f5dc9cde29c4e9429b17614e8310691aee4e22c835489d20687a9c24646bb4d9be2ebd)))))
(br 98
(k 8 12 0x10d48c8290586a4d172464753d8bc0c4ea2f0f11724eb645e7a48c9345e6e1ec9323299415174e8a3146539973d63c848189b99890a0687a6c3fa8e2e48486c250331cf6206630af82a060799ecec668cb9ec5e1e812121e61f0d49ac451899cbe1a15b52a8cc7829371054ecbc8888328e2ec790882a1a63c9c90a4e1272724e49ccb5b5193d435a62fa9d436672f26e568852661a265054ec8e1212351c149da4650d4b2111951a4248452a8e0a9d0b14163a8c87b14682a0d19287219d8a8a4f1d24f3d4862ec781a7c579761265187f1bc834cc3449a049d9383f9469913282a761222c8310a631062a67f22c2aa0d321328324d0b0d1175191749a7417e6345861335062fc8529a8bb352681878266aa52a732113d8b93d4e60a9d091ce60a2044ea7aa590cde06b7)
(br 93
(k 8 13 0x1533d8195f9990d93ac4153338488f8188f93af424e928a99ea3e068788f276421fc21f434e8a9c0d2743d1e6f5889d52c5ca7881cf67e17a8f5150d93843d215eaa42fd3a8691f2710f8693a07147c857b518b884c343797e9d2662a495959234243a8b1388e63c905334db275ea3e8e9321a23e0e41e424fc2568a2551e12a8f3fd1e122144fd474d9a68f8192b4b53922e37a74958df0d04aa14834e89b0ded347cf61ec32065e90940d2a29c9125441a659a4b4cd5884ad3d39a8905152b10655887f1b53295132cd127a7a46bd9e841a4669c9c58829e5618e5b5345e7b0f8686f13212a4659b27247215e8afc9c69a074748e0a40d218ba3c5ea3a26490af6a68bc3d3ab7)
(br 88
(br 153
(k 7 10 0x465271325eabc57a32cb13240ebe40c97c65275ea6c4783cc9c66c661a4e9034250d4bd53a6853a3c9d21f0d9d881a1e7125f5128f430e61cd1e3cc9c25f235795339a1a4ec657a9319683a2231c23ec263c7492a333b09db0c8e060bd92a4e8321b2f48e129f)
(k 8 13 0x10745c14ea98bb1c4dc639523fcfd865b8a397c2420c2a4cd31a8e2e1fc65d0c50e2e5465ea949865c852b4b54328650e964ba6c4a99611d40d5d4ea96192b12625a7f41d4c2050610a8332c5c4284996ca35490d6698d6f0f12143d862d325052964f3214b62e4dd612bf0791890a7c43cdec314641e43230419bd7a328bd4986f53c5d522468f21e8ba7420cca47cdd6f0313b2c317818911fe460a963a7c8188163c5c586423fc8c23cfeb74183ec352312529cca41c5c9f16b294cab7518539f427e7691cdc9d9618ba0a9d0fe2b72f879470d49c9c434fe26d431261fe1b272866194393b1e120cb47c7411f1db0a6e5b24e20e9b2de5a8ca4432cc34792d1531d25b194fb1e0747))
(br 83
(k 8 14 0x13b2f4daf449cd347a1e46469c365e11966a3c424e61861b2f5ea4c659230fe9db2e4213a56d172711d40840974958690d4eb4e5e9f0274de4ad1d45d030f61821a63d1d2310d9787347a4d7a4348bd84c75298e4e2068798ec35ac638c7938c781840ea6afb0d17879ec0ca951f67e57e1ea309f84899aa6a587cbd361066f10f3ca4c9798e0d62da3cc708f2d98ecb81a7c84a064e4408df574461ec3548829b482c3420b2721288d1d1e65817479254b09964f0d1274ac265e9f10940d1e27c818a6a56128f9b9219f9572bea32be0c7539ca3e1ec36984594727047c266e11e40c265e58447c2418e5eb5c364ed312345d219b96f47c0c958a5174bd18c9cc744e5332d0c6535a72ba9813a47b4d32194c66b09ca65a632a065e30c584ca818bc3d6f3d)
(k 6 10 0x334954daf44c88f43d2f25ed35ea4c246a94660669883c8e422f4a934e5e206bd34d2a24c991a73b48d469f))))))
(br 130
(br 123
(br 97
(k 7 10 0x2744f1bc5693a9f34490af4214974e6428d895919fc1219bc0cde485239f8bd3450d9791b21a651374ed1bacb1d3e9b27231e4a18e4ecec63aa73f9089d12a485130d97b4c46c48d2f4ec853e16a4fcbe1a4fc2253b2f5e98f19)
(k 8 12 0x51c34287214ac8c2b4399769d90840c641bc8f5693b2181897933211213365f1986a4c4490d4c88dc36221473b54c9313b2328649a2499909032868313a86a4d532432f09dae89d90c8e324855331c978951475d486869d84a7c26e8669856484a43434651e257454f444d0d5e4251926ea284aac6872137a6e4640c919cc1cd1e44d6416c6d184ca4dd1240c89478b139d0c4653a4851123288cbd12d34f8979a7110e2589a607337a6cd34c8979bc7125e9b13ed344c845164697897cf4a3c9491c864e11e9f4bda709125a382753f3f516462c2aaaa29121a4e9a63992f2197c6526bd))
(br 98
(k 7 10 0x90c6c90a330d24240e328110d8c891aa24cc85198d91b84a7c20d094fb1c869a2099689770d1165d9a337909218489f1772312f2729f908890fe9986889265a2a32424bd23869218ba0e362fc9f23256d479cc3413942517474f97f1b09fac93d848af2469f9ccde06b7)
(k 8 12 0x4a98e5e936c30818b8a34461a5e84e61aa34cadc4993e6189f4d8994e56f0312a63a06139939392ea261a2731b40d86d30956988118669a543691b4fc0d6e4bd1b2dd275ec24434bd8884c98c4ca6cb7818811266196e951375bc0cc713f46e5e93af6120933fc351b16e27cb75a98e254a1af4c7b4c0c31c9193ebd8d849a9c378b7478b54fa0ccb14d478834fb1e071924e8d92a26c93126975e89b24c8da7c4eade0640d1963c268eb11264842760690c662e1fc934a858c65271518d951819038c90320d2393c5c69a828ca0611e8990847d1e12935e90327f0912a688d1849fc12b394467ed327e0df374fe0623c7f12a5ec446f8dd4586274345178da1a7f1124353781a1243441c6ea2af0d34265634e1a8b9174dd5781844a72afa6f030a744c5ea212669cad0d45c5853743682224998e96303a3a3d6ebb)))
(br 97
(br 136
(br 123
(k 8 13 0x891368121a548b540a548698e286722043f99552a509f8d8a3295a226c9cc6c27c8969821489b5a869f4dcdd8f4d056d449b34cfd344a94089b3f49c82d4c72f44b4c7e8fd288caa986841d3e2925787a6c8abf45095a5289f0f2a74293144b4c27d0a4a89b2554aa963cec7e846c9e4fa6cd30fa2067aa9236fd9081fe369b2a4d3236fd688652d232aa497c6420c972d65efd86a649b840c8e7e1bc3d9024dcde9b24c9ba3697878733f444aa44355228a7ed4d3f39a4c378ee1ec7d2049e1f48910d27a05529b14926489a285896f87aa3498d9215161a9797834e6e8d98e790a93281e66ea963a253ebd)
(k 8 13 0x17aa945c63c2445cbda8917264bd54897a8d6f1b17a6388ba544baf48bb1d362556e0795eb1d530f13e265522958ed3081265521325d4a8970f2c752bf431e1245cbd5445e9518ba6c4c8b58badc26546638fea913215d5b952536a27f8b89b152971374bd2f515ed1e361173f92e952f4c707a638caa987ac45292a3f47ec34256367eb469a27a7d11b3f447c3e7ad10792863623e1e43d2b7ea55322dc909635109547bf40da3ca551f0f8b834d5190cfd0f1212c6a29ea3d7abb10f48d7a1769528e2e4ec56c5c69974549a6bd908d328c2ed6e9509f51a1e9faa443d2a294498fe7d51b442a4d39dc842b5531715223d2169af66e16e7e8fe952a45d8fed112a58af42ed2a525462d56216aa30ba52ab295152b13fc5e362b49512abd1122f5527e8a68bb3f51d3b69a9c2d42ec5e42153174a9fc9da2e54ac58f15))
(br 142
(br 123
(k 7 11 0x3790f4993f530d32a4549a737408fd2f49da46554a197aa47ea7d3a24618e5ea914912e990eaa997bf6372113e1bc9da7d3a14754a7e37030815a84097b514493227617b5597c85520c64c94b4113669952519c93913987cbe330d27252d5387813e3fa9672d30c63a91b5eaa66e484890fd40d240fad352ce427cde4c428ce54a41ca340aa676c7)
(k 8 14 0x28e8b8a94e65f1b1174fc0c4350316f214c89b2dd1240cc79c8c7205390c73a84d40cc5530f03faa416b175b94f54c863657d1916e55cc78ca3e0654425d2a5e8891e6069b21a256422d606b72d21e642a987ac40a8d1ca31b86858d44fd8b903af90d152688b14ac6c7e8d12a4bd8d89d25e066fa78d12424aac42dcd33f52a9920634e427eaf51e13aa93442de3686a5427552b110d98af434ca223d422f51234c49a3cf212637a75533d87aec2861e4ff178d88326d8e2c434d02588813fad4286c7588a8dbc5d9465a98f5f43d3646c3f9bcb55ba242971727c40a6cd39b8d18d9e6922943c8795e91b27452b1d3d29e8b98f593a8794087958cc445d2b48d3b28942144a163818e7fafd5d439bc855223c9d152c718e31cb543e064ec5be766390a067315))
(k 7 11 0x2f45b953030955b9530f3f43f54a236a95ec841fd4621f311fb414a8959090f529033f50f21e3f49b47c857abb1fa46c3fb1eb25492107990bf43caa57b15102549762a58e2a29b18ea910291ab27f07f3287f5aade3616e8f819155444085b49aa454a2a10681a8d648685da54a93287f5aade1e2dc1e51e46c8131cfe46cbd5488791e3fad56f3d09d3f96eac9531590887d4d0d2dc47d1e32b1)))
(br 94
(br 139
(br 93
(k 7 10 0x2068b029a84ea48ccd34a3c4752a8313a2b9213f43cc355e26438b34b124e21e90ac4e24552143d527947a4c49e368190324e1e13331206879fb531a4819459390324e1e49dfb4166893a32911314189d435270f5889b22c83246a99cc4768698a7448d5354931669632c34327b5348d628f16e50d5226f65287590a99ea6353a8c6e426f)
(k 8 13 0x152c70e60e69f5496f1b1522a5270f12691c9c43cc73c93643d6e27ccd548b713ea990c0c46d0f40cde0b70310346cde73478464b7034f84fc64638c74853ea941927222908889cd6b1b43c4f8ca3796a90c0c2d6362d51981d1d360a92da321e6430305b54c3d26b113e5b85b93f2154845b1c418f620dfa54abc2556a5082ba82cd254de9b08345a0620d8e9f2062d51615e9541add1224e9f2a48792143d06237595aa6d621eca116290a0c7e96e54c0c90c8d4e1faaf19a588589c48788357a6cb7a094289162a91615155e1cc90abe4e2069f2b2af7e857a1e8f549e52715))
(br 123
(k 7 11 0x8fa9aa48e9622c6be2931b5165e9b09fa8a46637234d89b27e97699ec3089b92b434485093732a255212a65284e60e68f12f3d9846391e978631ee6e8969a7c91923a0850b347397897a46734f8d3162634fc164699e4a939a7e6e2ec979cc4dcaf399e4a1142589760df3339c64998e623cf24f47350aa4a4854a3c2a51f2f65a6ed3a989dc8413ba4aa279548cb54e333312e1e5196692154cbe1a93)
(k 8 12 0x4249193f1b43c498c746d3ea909f458cd87adc54a323f4a9c3c142a9466a63f61b2f498a90a98d9cc54b1d3f331521130f46cd35b8d31cc3c92b1b13334d12c74f90f50448ce69f15299a1e11e4f9e4afc84cd69cdd27152366694f57c509534491ea99088f27e8ec8c7ea4287d4d264ac90c8d0d12a90c7484828aa244cde4253e362373d87d4d6ebb0a9abcbb13ea9cce122bcb58a8938781be872309939a7e3651d23266a8cbd0f8c8456ae90c6c2bea7332428d84199432a5c3c8ca7399807b5399a8e8363a7c2ee421e6661e55387a4d52b1)))
(k 8 12 0x3f48aa8c4a8b1548c568c3c8ab4c8a8b128649c561e13790c55a60994a89966b4443d37a9a472119a58c5d768f22a424c52561a295d5e468bc555e4851724228e2ea712f2fda22164266b140fa66cee42524c524e5620c58a8c44a4e2f158781a2a3484cd9bc55a68118a2657622ebb7e8bb69c3427952668a3254cd8a84a942a55d85da54a334c2fd8a5d95d2ed630d0d228d125d8a3334bf62b469a2ec50a8cd31235398a4f54f48d77211066998a28576d13a84fa0ca334c435062d546b11a220d1633546c50cd14f289433da989533491c352ba3aed321467f0b54590609f2f51a9c5199ac50af1fd06454418fe53994b551ac43486f58aee2f1b)))))))
(br 129
(br 124
(br 106
(br 103
(k 8 13 0x51a841ec8351adc2463e908a0a5ab745884c9c22d6f170d71f5189d5dafc2bc508af38a2cbb17e5092aa39393948451a758a2544a93d48a0c41830a0d2aa322e8f8bb37a741172e9ed46a15bc140e28b09c8de955788b50a4c4992a80a8e4e186712bc31a8c388c62747d61a866a24c9aa8d8a27a4ea5425a9d45afc4888b4a9354852d51a0c3e926a15bc3c19aa34c8519161c576bf14b4ec3da776b51843d3c96a669091d76834e820cbb2d242bd2745ec054319)
(br 93
(k 8 12 0x4ec47d36c327a5e93d3188f1be4e274bd1bd3662c8c4e8a52f438a76425188ba8c48d174e9252649d5ec841bd3a4cb35071906f2962e0992acf49eaa4c5919861c4930e262c8cc34b84ccd44ca4cb70de4f5a2315332327a90c5d070f24625d26274de2644952341a763221cc3106930c39ec8c1653a489bd362758a136912744d9514f52247c612468bcf52a835bc149294190a32495214650e18c754143a8da9909111f574c9be461226f21c438c541a962ebf)
(k 8 13 0x7961c3d192fc27aa14668e870e2285525363275095549368ca644854248632bd0e230e32142418df4748d3621230a0c4f4baa15bc1427c873344fa8e3217a4dc8d4113638cb443c652e146c32428c97a931362b3258ca1d4220aa3a4cc314649adc4b50546526619ac4b8a3a0a68a4c5b946c350cac4b9062dca3345427b1234b88706fa0c5d7e28cd150a0a9b8fa749ca2e2f42e97a9316e9d90851c9c5e93a9b090a4ca39392128d6e27536a191827c939dc851f093a64d60de6d344994dc8c5b937175f89c87b4ec3d917179ec9c1327b918712852661cd445ade1e1274d142bd13e49b341869dd664a9d8cc048ca7a1435d08bc3d062469722e45d16a19bcf6422dd1716f0f22f1908f9267d4b94223e7b27d07235182053645c5c4d9169f036c5d3645adc9da4d7e12345ebb3d264132935188b5ba760ac5)))
(br 99
(k 8 12 0x24a9b1433e9a292b4cbd26692ac42d8f60ca62afd3665843a6d7a28c879193160a7b13d4b48387a0acb58c5c46505589192bc8c9a68f1431f5e84664aa1a944186f5091ebd0e220e323160a7b1423ca0a50d7e9b8b91934c62c1469af482ac4829a6416728f22a1f58a4557a0e241c5c205067d5887d2f53953c3c68a2e53d391a68cc962a274c51f562bf9da4c24e1ed8b05ad9a64241ee0aa74d8a765905093508c5828c55fa6c27ac582b2e2e46462c1462afcd31195891d23b19628d34662a6123226e0a4850569a9e769f0a71c52e4ed424ec9d8939ba84498d624e721ae770f5484bac49d21e8fa4c35a3c28c7b146a18acee3226e4ba7450c049f13a5089382c7c498529e60253c3d364ed3709d9bc041373d9da9da6c3)
(br 155
(br 91
(k 7 12 0xc304e902bf8ba4c28c9d314935089327aa769cac5398a414a3418bd0a39ea9d15404414da51b145e89e47a7542275a67b0c29e93a274cd58881628cd484a31622046d62c150f418a69053451736b1447a7542254489f42650640865454fac512545ea642436c96469d13a39a4d7e9b21e6289d28ea76988f9154962e9d0818bb157e29c2fe3e9d14d8bb160a8b)
(br 97
(k 7 11 0x539634d5b440aa4aba9b190a343d361469b8fc144854e58854ce499a3f573084cd629b05b3e92a4d996a99e84a974539267d51a5c51a2a2433d146a94654e55c8b1ec9b21ea31368f8095728c51b448c8a34da3d3aa108f909218a84ec3c9f0935ea3e02d3)
(br 79
(k 8 13 0x81a1850e422fed246515486df3b4796c938618c92142517629ec4267a24a486aea79d849c04c53db4c8c9439085fa0b438b8c520a668bf25acd80c65150a9464d38a89d1a635a3e022baa52bb4362c86768b0cd42926588b140824521829a681194f60c3172046697e82ac48ba6690b16863345fac44154d8cb149d932998bd92a2f0147a6c69890c15620db1913282c846689990a0b2320b1762b2c5f8c5459964ac5698acb91892a2e24a52a7633011528cc544c8838bb1676a3)
(k 8 12 0x45480d0c25d19808d32fca38ac9447d3627f3d69892a6e02484479b4a3105659bd576292534ca34ec8c17e9b232a34e98a1965f946c520a5197e9da1c5c34d3608f919434ec47c8d0e43d1f3da6d3a11965937170834dc8d4ebd0bf9294610e6723c489ec47d0e274ad92a8c23d7a82b2e461ec3d91e5184860b5f4664a22b0f28f052fe869b09e9ec6f878af23d0f28e0acb8bac422b2392882c8e7234c36afd050972fcba82d0c4ca0b394e94717e828a38cc5c3e93a2752e47e0a23d7f250de4785b5fd0d622bd4310f1bd369d232548835793669a3d7a93))))
(br 78
(br 169
(k 8 14 0xc308f87a6c8c9254d8a762aec27e87ac490921828874161ea54d88f21e8fa95462c448a1f0520a415215e9632320a29491a42bd8c9ec5493f47d0f828bd8ca1d7647d0f14f9091f8290587aed2620a8c9a2a30c5828a38ca2c4d4aa4960a19a5511e32bb67a0c49887a1d3648c91c148c9ec8788f43e0a935d85d9d5052a490947191251470147a1e9b6191721cbd08747a6c4aa2e11f215eaed6e254c313c4a9a2a306962a2c1be0a4d4e243d6e8caed9ea122e55c915d917122bb588809629b2ae52aed0e0dabb122b149880a3f251268fc5c499194b443933418fa2d6e102a3314bc9192450f2691eb712624c6f4189ad04e226436a4cab9be32bb67afc30e3292a4608f91c1c30c61c163a928b78cd5cda17e80c652217ea516e6194e8f24e24cc3a7aee421870117a2652629d6e4853961aee1ed3)
(br 176
(br 93
(k 8 13 0x49a8c30e3a2dcc390b4c49c9b58883a1c37ac6660de4c9868f53e4255c61a9f21699215f88f484a322eb711e23e42bd50c8c4d59e8b93d91915277214e45b99e4e587353286796f15a083aa548badc8ea4e4cd219a96ecf50c3c9297a2c62e43d4f51d17499861c4a124a24ce2bf0725ad3b37926836796e266b117acd0c32651f2128cbf91c64938c39190f47484c8517a18a78c8931064ab3cc30deb748e3e26cd3246b715b93b3c48d365bc7e4b05)
(k 8 12 0x1052fc92a46d31a68ca0a6d13b8ca465b04dac4cd8cccc9d93b4f93b6784fb3e0a464b733d424ec47e2e82adc20a8ca7d169db3d7ea3082adc9ab3e3e8b85493669b0cb791c3c33c939da2e495174568247515485a645c51c9c618cf30d164dccc30c4b906cf90849afc51e42d34fcee3213e61cec67a8c9dc860a4cc9345c8c93669b0c9cade1e13ea30b734d265b186699ac2dd86699ec8a926999154cce22c4bd80a6e468f09b508a35f8a1146cf8788ea4687b0da6d1))
(k 8 14 0x1172dccf30c2dd1633d762dd875741c618519165d9c59e2ecc35bc945d9364390f4988b90ea3082cfc8fa5a1e9326c5ea2e82aed6e08b2ea8c29f25a5a1e930e21bd6e8caed9e20f3355d2116ea311f5bc14176b2a7935abc3d86a10874d9165d92628299045c7e4b05b5892a4ca1a6a4d58a50d3f5b85bc9492c66d68b093a182fa4c6f93aed9e23290a2a931169f1465d916cf1194f845c851d1771967d5c14715498712cb196788ca4c8b28d3f259dafc5b9868a84fcee3220a9f30cb792a0e2771948830d4282c744ed3e5bc66ae22aa524c4ae82416d6b713d95b0e1ed3)))
(br 71
(br 169
(k 8 12 0x22ccb21e5496e32da73d19632e66524a7266838789b11765d1e0a1253ea6d7eb1136519968b8cb13365c8d625b47b21ea70dad3498bf5bb1424562539465b84daf44da3291b0d420bd49954499ac368f2c38784d95c6b24d7e24c53b0cb769c041bc37c5e1e45d7e55c4295b2591869a1c15b0f4162e6f1398793969a4c1beae9c88c9be664fd3980837b4e7b235e84dc8c6f1474063240536a10da48d2a48542d3618cd27b0f1234aa844857a43d234a89966b4d6ebb14e24562205462dd19508539468b272bb146cb8285ba2c38aed7ecf)
(br 145
(k 7 10 0x314a7106931624fd0f16f4b4996c5894e1b50f499ec336022b58a29cad34d862b4cd58880c64a934d7a6b07d267255898a1b4cd1627d2f6029b0549ad7a464a927ad3538a31b47d132cd62817b1999a0d0558b2c34d2a34cda26d5a2544aab4cd588852542667a6d3356e2335748490a7e484959cc0490c545488729ebf9bc838ca4f331365b9a654cf57abb)
(k 8 13 0x2da9cbb3144a946cf176588ad2c4a367a5c2ec3e97ab18b92632c9994e49c5c3351651ced3e2ed6e242bd1467d3346d67a0c5b865c8451a2f3d5889b272b75d829e769f06d93add176291d485171395dc9d9f051263148cc053e2eca0a2a938b8c50fa36a4d6e24cb5a2c6695abb0cd3891d4858a334ad8cced9ebf13b8ea4e51c1f4bd8ececb651c20aa79dc7525053ced3e5bc9cda51c27d4f4998a5d8464da9f53cee42d323a4ce6a314d34e52613ba7c7449ab4cb8b8a72c45da0269a549a9b4589f49aab58616b8ece56f0f)))
(k 7 10 0x10508b5bafcd323e5b986136c308b9eade1e1373d8290f69a9c4d91626c8297e8b8b9262fd6ec509e3794d45d5e4848ea9b191174d98626d4e798789b106938289092292a6d7eb11166594628c579468307d335067b1068b878ad1ec8b32c32d5a4a906a38288c8ad92a8c6689aa42cd51a2d7ecf))))))
(br 130
(br 103
(br 106
(k 6 9 0x21eaf28cb7143314f3211161be4a6284a9068b143255bce45f897448e2274bf0a38fa0d6e08b0db1f41cb53962c2430c8b38939418242593797e41a745ea864b19)
(br 134
(k 7 11 0x32cd33150452b1416b275466226a5ba2cbb0a798a8267aba2422d46256a73688b5a8bb16a5289f4192b53a2eae0a728d1d971916e20ca714e8b2ee325ac62d6e1e56d4754c51dac518a30da51dacf620c4b9076b45996a72b616f5b45996b59389aabe7b1169f16f4130e5739)
(br 78
(k 8 11 0x204bd11665977213144597665861c3ede16f5905ab2cbba9d0e42891438789f30e462eccb93865c9cc53490f18a8b2ec49d6acba9ce48ba569287b2ec4792e27d06cb0f61b4834599671938a70f658c956e13e369ecaba424e4d28b13ecb62c245a9266193f54cf624c5a9ec84aec8b4192b0da409ecb5a2d4e30c9320c2f441a046db59ec9f96e5bed68b06f49cac504b1b795390aee4a494909471708151984b5aa68b25cb2a8eb08a5204b1b7ad59719)
(k 8 11 0x33d6c49672848b52b632a30af4196a21eb516a66a0d467b17e27d0629c9f19aa33891921f3962a2c2b6420f29f3692748c83519190a384a73275ab2c6194652cf6106a5c649a8bd8ca8671102b694b53b151620c95495195d8a52f45388b528418df475ec841bd4e4e519529b44198aa3109939478c88162ad5960b593a2e334bd8ca2c42539629095b8ad27e6d040a9ea258af6334b14658a322c56ebb12a29c40ad4da2d4b15eb2ec28f))))
(br 91
(br 143
(k 8 13 0x29d373545e9029bcc45da869b941868d130e372121a495610c3458619957737988c32c48b2ec5da750d28f1b90a6446cd5448459366996a8909b5aac43d9369d388b5504b5c6ca0b55065843692249d6a51aaf0d0c39f851dae6b1b5391b0a38b9873f11651986a50dabb9bc64204a33d91618a9f2c44991258a05365d8b0a543dcdc3d8b14d9162be951b587572862eebe91c953a29b3707b30cb19edacae97a9085392a7b10669a7c16d2ab19ed1e3606d44a6c2da42951a2b58775da441266d1c44ea5536bf136485261126d184bb4a9222540de5a8951a0dab09)
(br 98
(k 7 12 0x16b0d22f3726e4de86344b545e372113a45e6e2d3578684ecec4ed0d1b11d4788b4fd1e429912751d069b94e2056a46c22e8e2473746d0dad94e9f2b653c75333922e45cb5a38354da30947172d66e54445a3c95a369f53c6466a6e20e361ec9f4e836a449d122836a89f2c51726e5389f4189f36c6e7b09)
(k 8 15 0x43d310c39f93e87ce48d89b9891b9ca6408b34c8331a7c2d9067b8d82df374fc6e2f091174dc8bc6e121bcb50b54d89b46e429914e5989116d062756b1909d4d91b5a89ba3290b551b41c268eb125ab490d46cd54484cc366216491a6491abe7b1331d21ec30ded59c91727420e7e8bc6e1246c869ab0f09d2c89d908915e84ed94d536841cfd3786c6417a6f2748ca2e659ba1a26f178d90f10f9b9bdaa89a890d46c6f2324dc24a0e3625a8928268a0e1aaf036a9d094e92a2c9121bc6d4853258537436820de890de998e89558a3c2253a4d84a922af41b568ebb)))
(br 97
(k 8 12 0x13b2111b4ba25394249091248d1b9c93784bdc848894254e46d0d5d9374851b7b98cafa7e54d0d2733787891c5c9baae9f27284d7c57e7246e133f063a9e6229c5e94e4aa4e730f9e92309d356466f2769ba468da7dee354c713a5653563cc45291b354afa76b213b572a71b9ac84ac8de112d59184ea849ba7b25afc263e9b0af9be6e4367e46c1975f3793f370b528d3a2d61b3f7b9350b58698e6a83792f358d9c48683792f358d93563a9c3d8bb1329bab94628e37378fc649f8da638aba24994e61e21a5b1b44ea1a27444a724e5328f9ec3d762ec8caa68698e7b05285f5dd653b5713dac844aa7219ac6e3e46490ce48ca7254e429d1398e879908938fb1deed3)
(br 106
(k 8 13 0x169908b184a4c12a932ecb123e256937b9769990849a46a309710abf1bd26bb9c84ad5b37a4ca386f2fd271f12e5f946f712637aee132712624cbb2c45d8d17bd6409a6f47d76135ee083bcd1d62999092324a930a14c89d0da5e93b2392bde7209d909bc9687190ac444a4627d23242936685893b2392c7c908269624ec9646f784a6c639660f3214d8c72129b388c7283214180de9b1b66e434bd10a4ec846d41d1d7605b44a6c4868e932132310626c37aee6f178fc649086d848a3212af688d1132bb3784e86f2b67b96c245366f198b9390838bc6448d468c89d90a6448d3a12351d6e5b094f90f4dd19276a3c8451a322764299132d109d908ae9b67248c4e8db4796c2526c5)
(br 88
(k 8 12 0x49cc554cc70c793af4a189b5396a4de2e890836685d997170f65d99723938cd11ebd16b0d4d84fc358a9924a246f719747b09174ed2313662d1e3651cc563867066a6ea65aa2f4308fa6e5a5a9353162f1b44832af44e91e6590d196bd51cc72712a0ca831763dd1e6f5e99a9b126419964fb15332107bcd4934189b46ccb3781075324337a1a4e8e13d56ccb63c9c66cd4418de51e6f43037c9e7a9ac6e2e29b314948f85763e9b92927a6cdd1b91c2429e7626c9332c4992137aee2e1579a82064b619f9095766f237b89b0bb9bc5c66c8e3e2d4a748c3353631d961c53732e869f137277614d9375d9212d4a6b1d97171221365dcde4205553b1449d4e8563a4e8f19)
(br 123
(k 7 10 0x484de9fa6c8ea4a2254f23e42d324e2a7378c89b9ee428e863ce450c7b3791f219da4c8f91e464d311b8ea6cde4251923e670b38c86d4848dad53669d64f647457d4c9c8a790a3d2723092ced261bc8ca13370de5a88990cec32925479198dc8d362546127486a24992d50918e4ec95a69f)
(k 8 12 0x9b34d192769310fac8de3d87b47527231094da33172468ba4224e7218c9b34e128ca7c425254d89b8b8c723284aa71b4f9272a68ba469b2a68dc654e09fa84c7494f69b09b8cc8c54c8c9c5162644aeae90d642375341c65a69f4e863cc43cc8469c251908c9ec9b9b89bc644f937094ed0d271f053d1d1e9f890d0d398790f1a29ea3c1bd3a47d1d2613a670f236a3c34d3d47a1e8fa1c466b21a759349214e5198e9bc4264e2370947e322748f699ee4623d1b09d46d062129d23d1b37a6c378f6197514788f9b4929226f4ec662ebb)))))))
(br 106
(br 145
(br 140
(k 8 12 0x48492a8c1ad461b576bf146909218b8bbaba0c1070958833e1283668bb26c24cbb30ecb3721a5d99e7109dd95622642f4faaf2726f5d99e8390d1c26c5dcdc8486f27c9966a0eae2ec84a2e4ca0d471f11e20d9e14675264bd35893186495669728c1ac5b13a62a8d3e0da40a8d9e839d85f8bf37a7455d7e51b145f93e28d9a92ac53648458af417a6f33d62518cf1bd9a830a52ae9936afd77331175899a30eae5b4cd9991730c7d23a4ea65462ae972fc17e994ea8e6a3364248467a8c4fb344e9255284dd5d32bf368992aaa10b69093a264894bac453612928af9989350b357b01)
(br 80
(k 7 11 0xb7068b14a326a54bdd063dc5bb3c54a752a2f430bdc28d6ecf0b72899e9d92ce4478de4ecbd264751529d7b85ba0d9e45c2731d19f5941b449962c848ea429c95948425587395b98a0f62d94759133210b630cf7399a88ea729298d17265351868b933210479bc932b29ca25ee66af53701)
(br 95
(k 8 11 0xcf51927270689e47d1a24fa0d46c50a3146b78098a7bc6c678cf84880a8cc620267a8c9ca8268867c26b64e468a460293938af10983a4468a120fa651e532a3629ac8484247d83a4ca3264c60d135b3c4b92627284a54995198c4991e6f9386f1a24c86d1dd229362aec37a821e49dce64a1211b51e93096ce58ab76885d98a13e334de911627980d262e27cb7162631ee5da0225a952447d58d344e98a5752d5356317848268a0abd26f710d494cdb28498df213467abb0489f642b110a8e88e9e4db0112251b15329b)
(k 8 13 0x485392429cc042565ec7d214986f0de8f11f215daa448490c052640546c504993d5daa41a33d5d99eb71a2c59c8b716ebb17628eb6c51a2cf90826576630a39cb1492a6a3467a34672b780a0c809122ee124259e09540512a312a44aecc61c47b17a589ac27dee2126327e021ad9ea31095889380acc849091f57a5987527a6f68895126d1388b1254d131aee4e1a284c049d093af55f84ac43de7eaf8a38fb0c425015e84ec85010632f612b1af8bd4d42f6025d93a425635f929bd362543284d9be6625b4784ac449a4a84c7c23e728491d51847af642f75484b546991330115219ea32ed332125a8093b43c04d35a659ea39c849aa451a6451b3e42d10969d49933e425890d0eb2d51c258a97))))
(br 139
(k 8 14 0x9b2ec4d68233cf64cccf40a8c4ea0262857b14f25891f51840a8d9f4b04daf5623f58a26c4fcec51a3e7b4e84089d3f4bd4ccec40a2d9e53c274f7475dc842dd7649444cd6022a64214b51ccc05d9da0546cf14690aee3228c7b146c51665348cbf54661c04458a512a8151b3c264a93794abb3cc3c678cf132c59096927a2266b0f8083f53651a669d31451b3c19abdaa866af69a9ac0632a12323796e127bea6a9128333116990b78f89b99c242044ed474199a3f194e9192dc24457c86b68fa669b5893b46c16e91a48b78486f1b4818ca6c9a96e1029f99a2d8a344810aa5b9022dd1941cec4d53e5b91940a2d9e424318b12750e1b4870da3e906634ccd413d3a26a8ca836515d9ad3d326f091506928ca9576bf)
(k 8 14 0x99628c567c8416e4db0e3e7b98a28d9f394042427ea65411ecbd498315014ca7e7606f44a6cfd1eea96184a94ad1139226b6631a290b159e971861fa5bd659e30c5496e61aecc50c54cb3e420c654aecc511f12abb54b0c5d9261871f50adc294a128cc662844d0468a4aa15bb3e730f202618af116a56792520c3798652d071f12e41aec4953352d0630c8b49542cf266142c333e9701438c333c47d869293580a84809016199e9713e47d6e24a6d22d9e835182652649449a66762ed9e97276a090f4c9519285a57a9327ccf99a0d63192362653631516404b104da654a9aaec8c89d31516404f7315329f0f7316725fc8f28d5140632255334f44dbde82939d88c8a168b15012728cc7d6e132a30b7688d1505274b0d12d9351a2c50fab751cec9a82eb15425ba2c4d4a52c4c638868a02997e89d22c6d8caed9ebf)))
(br 103
(br 142
(br 134
(k 6 9 0x99ab98b2126668a8216f41418c53cc3c9c98a4eca0a2c1a6727d5bad49c8b511679629415b976bf09720d324ac20d4a4cb2dee2657e2d41f49d2f5775732d6319)
(br 78
(k 8 11 0x16b3112e5f83f4ba2aa0ccb5ac842fcb5a182d53321628bf0a1cc516b55b90f131458995dafc0d331485160d32165ad5fb59132588e26292e1473b0a09a4995ba2ca088b265fabb5f852c8543132c508b2e890a8e8b3488b52bf417e909a49945add6b491425a85ba2ccb34932688712dd76176bf0bb34a842dd1618b2329596b5a9ce4565234f9162fca317e22d6a51a644fac6ba17e5bd62bb32c9f17e8b9a8619473b4ac1d57e8b01d6b2a32c5065ab2cb232c8314a4ca8c5d996f7276458a526576bf368a720ccb059225fb59106b117665bdd7b19)
(k 7 11 0x22c52946cb162bb1194592346576a114616f4b458a4a32b124e62a6445a9596b50a3a584ccd4b74588cab469264b15dafc349322c499288bb1c4fd314f214658b14b7968994e42d8b75dc8d4228c5ba2c518b13888b6296f3b1322c4e27eaed7e1fa5b9647e98a790f2b116e995a8a59ee2ed7ead0fa5a8da992c45a94b3c8cb7b8b558af63361)))
(br 145
(k 8 13 0x30cbb32c5d996336326296e990b75d9961865dab4cd8cac44653e6187118658c6450add7613e58c6596bd09f5e9412c546618c3186bd0838cac4b612a38906bd16e2f4838cac5764845e963273141dd325e83aa0d631965a742f632294b162ab617f3531447d4719408b72c41bd42bd1195f8bd0b138cd42c57b1941a75762f42ee42295461d52558a74479258c98ab565d4c4269aa0a6a62813ea36296f311332118a2d56f4909aa04b151851a7cb141c667628258a8cc3959352dd192325056e99041c64b7a0986bd1099396e20e32b15d884af45aac53510958b145064258c65970d)
(k 8 11 0x7eb2d4b2fc90c3c4197e24251a0cbf458a32c44f94658a0d97190bd09f52d7a518bd58a0e3232c7ea54a506f4aa968caf449cc546596b15a858aec4c963615fa3c4c52117a7b0a551d04b12861e28c3f5961fb5951a94159a5bf4b790af432e4e5bac56a5241fb4145976994257e2fc2ec40a6aa34188b2ed7e99027a7d0613e835197ea5196575655bd614199abd1063d85297a835d8496a64d6c28365ac6329d)))
(br 139
(br 94
(br 90
(k 7 12 0x3da0265c648c865d1c5987b57d6642fd2dc46d6e1bd2a11e5b31d0e9b04a86943a6c4050e0f6891964d9a642fd12a47536b7ac81be8250eb29b11e4dade125044d93365d64aaaba47ecb218ca74485417e96e4c5212244de42fdac941236b784832ea6871fa92c8632a7127465961cc9d46c4ce4637a3d36b1)
(br 80
(k 8 13 0x5b1ecc326c90aec06d49c05365dd4ca095330eb29d26b1b0b74f833adcf610e14d26a961890aa44853efd4588713e1b51ecd1fa2788aa9a7e99d0e1ec9f66a244ccc7aca753619c4f0fd6687b143a9d6541909bc3f59a2dc9b16e4dd0461cd6428f5dcdc405865d91509b61c045b9699aab215b21a9aed1e242a8aa42ee6e61d653a04b4052154a4c2028943a6d8f0f153538a72746394da987323c87a744db1eb3014386393a7ec7c23cf631d3e30e4a7ec04504de3d87b4e88948d1ebb908a9a9c47aec24c1551ebba9c043da759b19)
(k 8 11 0x4dc7c09b7ed4d3a63c041fb5349d3abb2d26393331c8fbf6a629cf34b07b1969f4e89b0f6fd8f95318e4e9ec92a8665a7e021528f15327a7577212422ec79081338b6939b921a9849cdc32cbb9092353ae89124b214e8cb63ac44ea624d5312d254cf43d8d2276635980901203598c844d056920298d652a232932ed259084ea6c23cc7b4aa42ed26a998e4ec656229c90a32bb1193f54e465265dcdc49b1cf30f)))
(k 7 11 0x8091da8c9480d3429d0224c9b63aa480c6480bf4448a754853b1cbb87a3227a51cd48c9195196f4d23c5da031b236fd4c82ed6e7ea647e9e429d8f1952a844c8fd16e2dd32206331d026cb7217ea32a54e86593651d1f1921e8f94747add62b5))
(br 105
(k 8 13 0xc704aaa58f1524221ec79c89543d21548958fa744e69e5663616e3a932958f8c746c8106b478b4ced8e4fc52d3e36792d290a1e999ea9c2f4994789512b534e828c3487a74479e429d3a1e43c9b51e999e88693a2c2792651f4f13daba9e86aa70f90aec539424e9574844393f1b25a8fb1d520c743aa57a0793685bc6dfa41c3c9434f9096a8f4cc04358f60be262a94e5193793f5710eb520e4fa77214e82896b3f4ee1a54c4f87ba7ced8ef7)
(k 8 13 0x2c47e936a72ec7e8b14da3c54936448fd2667edac7ea7b3b26d4e29c53aa562c721a4fd1f13a86d7d3627c90c34aaa75520b1549329d09fa38a3976fda7c6c4d84e92ab129e8f9d552c7968b12724c8952c5529d0894d91f29d530d1fa4ed522675f4db1e1e2c49d0a55196228d337bc345e90e5192b4ed62c78ca5c8a93a44a025645ba244aa96aca0229f1b90aa4ea1faa747d014c89eaed154049c9529d1525da2a7b84faa6031b9185e89ea5532bb087485529ca74454bd548a79d936c7878bb4045497a9d0793dd7ac78ca844e96244a720bda3a3d1f80847ac4479129d0a54ece463c06be2644ca75fa2744cc044a91e4488f9dd32b15b8bd196518a38fa749699617a63c94cb99a3eb11625e8992f53a63c044e98e86bde32b5)))))))
(br 123
(br 97
(br 130
(br 105
(k 6 8 0x91b449f2f44a93ead0519c976273214f9674fc952a64fa257a9d097c442265f399dc34aca329c849c665e0a38fd641c91d309254ece676c7)
(br 141
(k 8 14 0x8911311294908bd215a220d4b5921a2557a31d4b3910f21e7f9c84c9124e52b1113e2257b5948c4aa9491ab271908519322654a7f68d0c8f847d2faeb450d8890d9c831e1e574a55663f3b4e52f90a6c20ed206d2b4bdb4d0d122f4ad1769d13a5bce64b9768917a4ea66421849d2fe87d645e93e434bd31dbc27d5a21e895e89f4ed0e7335083294994ea422b49d598ad26a3793541a758e25e518689d25c8909f4495c1dd2e3c89f398973fa657b19)
(k 8 12 0x2cc25c739084ba765ebd2423452122213b21a1c7cfe13f8fb44a588fc46ba475259cb1c4c5114ca730d05da0d329c93a24d116a8854e58f214d9391765e98f2121a4853a63c7e6b3b0da68909464a2a5c8caed395e8d1272bd2967f1455ec64e64fcbb090a7251cd6769f13f3d8a1d2c7b3f89e9fd36b3038ce4254894d93938c8686485092c2224e23fce66a0fe652245384f4d8931fe96718caf53a13e3faf427d672133f6891d142bd12a9d90a6dab23)))
(br 145
(k 8 15 0x264752ee7ea93442ee1226c4fb4c972a622bd17a4fab61bccf5d869c4446450b4e22bda29cc689199a8ad2d4b33442547d4ba6d1934e2226c26d2f1915ad35e84bb3c25d9f3f11d8a8d30ad69a6e229f9b91922283a1ed3212879eea68117a25cb53f8b3272bd4d9392649ca02bd27da62ccb4aa6bd8c8bb177190bd4da5c87a028cb4c4fd765ea855245452cbb87a13351a2455092857a9b050aec9b5ec659e9d26a484a15489b17b1917aa9889014d451a422424daf542a94665e292bd34443acc599a25e8bd2ccff4316650cd42b8de0af498891d2f6722a6abc744b8debd90aa61f1b0714a9426889f2857a13ad11a24f880a12655ea5ca19a8cf09d2890967b4427481848d244af40f321679a24057aa14d91d27427e8988a42bd2422f622a11394266a9f8a7908a75ec3d52d5)
(br 136
(br 105
(k 7 10 0x5daa44dcfa52b4426cbba296b2ec9b27e6ebd02256a870612a4da4091f4bd12bd4db1c5194a4c9a25e9524dc4bd7b0d152438ae98443aa57ac74dccc2a57a29c87a5f4954c4b915689524fcdd0206197a0428e3e30ce4aaaa48f85ed04b52726597a261a2b449a841a50aa70a15aa0c5a95a5ea24529ec348a25486921a895a8811fd5a19c7b1fd4a2a419e6e895ea6d8f3b)
(br 140
(k 6 8 0x9baf45ea6e25c83868ad2f58e15ab30cf40c344baf5973315a4f89926b4d5989bab45a90f4288541d358e0a91f532970994289952887264fa83868b520244a849a96b43c9f1132fa4a5d7b1b)
(k 8 14 0x112bd4fc6c8da6a355a227d8e1ec7d12e3388dce4bb36a257a9b09aa1e364d52131cd59d83b0fa43a6cbb5eaa48698e4eccb998c78d90d0694f93b6397b374d84db1c25c47d129b5ecde8631c86ccdfab517a4852f4096b4dcbb97715aa6dad0e5eb1c25d7a2f552cb99829c9b25d7a3f5a21fcfda995354a04344bd3f8d17e87e91d3f4c6832420f66a7e8f26b54b54524a4c55fa292852b2a4c54294ad3cce5362f6790f29b54b1e761943d0812257a9707d448975ea849c8a198d2e29252a5d7a294bd68953599fc2793d50cc61025ad257a2f5a2598790ae43a158e9b10e418836881e692bd17a4cb452e34576fd0ca10b493c85e90e4c8872bc842bd24a11497ea5c5454d9ba92598d563aa68314815d8e83089368fa509492c4c73ca1c3c9fc528ca3e97a525fa97bdaa6370f)))
(k 8 16 0x2a4539317e8fd4e52154a0e370f13511b5eaa60246c5e8bd48636638892661a9b02ce96994e98e061a4cbc63cc636fd5a87ea74d5151409329cc342750d35672bd0a14e8b4a0ca16aa7e868d51e4a19c8971e4a15a4bb0f250a8e42a91fa5243cce5365a47928450a6ca354b1c434a0943359cccc1fa9d26a07b35b4a0c790eaa1548546769b4d41e4a114b699d93d284a7a0ea6a9909350bda89e44966aa19cc6e1e17ac70539ae5f0d13a16abd63814b6d4194f2f86a6c20e7e275664dd535e8b313243a0440af61acb8c843d07a9a049c93f20f535493f143535e93e9d17a2f4428c24ed3aa59c8515485ecce330d101548436725494454af53653d0d47c9ca332fa59492a429c9d1066187a2b399db1da71d))))
(br 103
(k 8 12 0x9350af4d14442729350d195e92a1ab3913b19929374944db56121aa631aa9b68c146a8575369942642265091cc46525379322849b84a741c501378a11c5199293212e50a6e128f20a08984a6d2ed55e86954d052a64da64a9942bd2745189528cc62129d389054db55a3230a525e664ce2223b335e837cdd1d2f44e6670d8788cc3423d7a28c93a333386c456a2d45aaf450c86a4cde28c51c656a84cae0acb)
(br 106
(k 7 12 0x4bcbf27254831d8b39344539a2a997c3c0c59ca42990fe62b453f0510f1052658abf68899202d14153f23068a6e0a1527920c932fc49c16764d49b24c57935878aea65095f98c848993c92137aa424c634b86326c485370526a54c3cdebd21e5f90917b0f9a8bf44509133056290514328cc64dafd264e449495214444e89b5ec245398a224994dc14539324e9530f37b4646bb)
(br 130
(br 94
(br 105
(k 7 12 0x264b5475250999ccac659434d8895989727e9b1094db1c4493ab33dcbc6893212ab34089b2ed1e08f4bd258cad454e029924a21f5380a1c9092a92953809bd3b2306f9293213a86aa61964ace58e6f264d1528a9c255a9313a1329d918a2c8d3625486a2480a6493ad4d11394e98f259d89924c4664a9d09990a7284a5431e7284986569f)
(k 8 11 0x14349553272849394253629e332f14e5a9a2a984d54f3906d53c665f1b26a93a324d884a5525232a712a1cd4e5ad4d024e493c245aa4a53c64849329316a9f4e939464af2332f21c4c96a929a29f8dc8c1be864e492d1d2654c4c86584ac429d093d91e18cdf270909cc51612b12431d37a6c28b1f2bc80a3d3213a479ed4e4749ba4ab106d53d4cdf1991aec37a8650c7b14e4d9bc5a8b54d86f5398c5a92e3dace5e1fd2f43c4865e878fe9725e10f9ca430d31e764d519959bd26cb))
(k 7 11 0xc709d335324942653b5d3363284a7c26491c252abb09d4c92f8484665ea721a4ea663613b1911966a9c4653a9928a6689520d254ec2646b318e424484b528ccd8cc34c72ce5e31c8698e8321a639bd26cb))
(k 8 14 0x1fb2f4bc641e4931ee5f0f13eb508c9ccf64d8399eea609f68d0c5096b272a45ac66372301bd368ca5c37a843da8a8d8af9bcafa99cc4646f26d2e54c7b1bd428f91aec99a364ce5e0f2242799da4e1e04493731d37433184bc65672f5ab2c23c4798ecb9990132d33495411366591f1d21a1bd25638a0a0292cfca0c3d1e11f4165a4c878c78f9ee7626c18e614d84d98e6152966cb0c74d93f13284d4c23c6f54b1d96931369f9664fcb3a2aa6574a52b58e23c47a5c9fa6c56b1e767b978930b5a4cbc27e8f9287323d2fa49ec26d1e1029b1368f8e86b0f69b97cdc4044cd6cf610e3d8de8f5dd4e460ad9b8ca49c4ccbd1e63d0c16646448992b66e4dcca86d6c2265e22461998489cc650e6329134591a6c0ca8986866a2afd1127b479332d43c9532563ced3ed3)))))
(br 135
(br 97
(br 103
(br 106
(k 7 9 0x9d96c4acce930e28b097a4b2b8ca5c344954b89c9fd193f516a50d1a585ea86562733b2327e8fd68d2cb612b3b12a8ccad2ea71123f52a4654212b3b0f98ccad2ea30954b919418830f29552844b443f8c63ca5546bb)
(br 134
(k 6 9 0x4aa956b25e518a34bd2e9b16251aec4a9624e63a7cb2c9a9fa8c951265394663a176b127a977ccec9c812aa32c69af94b9195acac32d2e5d85da0c84a5d3723)
(br 78
(k 8 13 0xb128c8c9fab50e226a7e9748a942a38b9214ae0a8b162a096a4848144817657059ca549da664856722d33b7845d2d390debba984665ea19fb4b4542cb4341aee2e2ec7f0972ee12a9a6e461fc486964b86f5da244dc241bc7f1c6461fc7195ce60abd0a52ed062653906fa48a59ccee3a25c5e94a2ecde9b91b441fe6e5945d8c896aee0e1371f9c8a3137079982ee6a711fc4dc1c1c52e4dc38cd543399585192c1c52e519ec38a2c41843a8d424ba6c0ba368de834d82e963354752138aee86f9)
(k 7 10 0x4449929452cd426e228ba6a9514a9ab4426d163f83fc4445cd4c24ad1915195c45354b89b1fd055daf44592e12a975385ea5d6222a5d0ba7d51be41a29b27ecb9988b9d8659a3334ec3f9192d5461747d266bd4bcae6e12ccb0bd4bcd46897a1e656a9a6e462c44a8ad4da3252ccb7e9e47e93222b43464fd51ad62e13d1f52ea727a3eac4254fe4dab5f281))))
(br 128
(br 124
(k 8 12 0x1b4d3147330458a54dc5e673d2d6a985d116a59dcb48ca72bd0b74a8a998ca9a2ca19399da469596848da6bb1364ed5396a94da29c4ba941fc798aac4fa24291aec69a473912e459a7375ea3c4857a548a92c44da94bd99b1c2f6962f5761268894a7f4d45ec667612a5996f3d91b54a9a6a20b2db5821d05a9cb443cd5764b4195320cabb43cd48ca2b179986b2c44b56282a9454854a2cde2a54a1c47f2a4d349d3c1a6bb90a2a25c69936bb969748f85d1766f24ca590a5b399d8d327212e9b34e7a511179e9949e8932ce73050b79ea6a9cb54a585eb4c69a4e7206b699ec871059aa86835dd4e469d)
(br 106
(k 7 11 0x9ed4c8dc5c2b2a19dcd4484a9af6321fe0a0ff219187f232a58b8a54647ea866b4b11609d50cd566445356389927479688952323fa9c9d06322e6aa15ece49193b48e422474b4ee6a970a52762e132294f3174a8952649d6888925438a757abb)
(br 130
(k 7 12 0x3291e5ac5c4e51e26a26e7b4b0652e8991333d36aee2e952cc9684ba654ad127269b1c069279a73925ca9aed162ee2e04c8d339909399ad556663a744b91b3f88f5d9421769b1fcd34e84ba3c9a8bba9a7426f5990c6d124c48d83f93a36aeea7214c93746cc71165d91b3f89d69d4e72bd)
(k 8 14 0xcb549769d2845382dcfd32a5576195534d151a6952495fa0955d9534d0da2d2959e9527ec6cca28c954789b09b539531b63899464a918eb54ea944a98e455522a4f216a9531c638f22465ba6a8332aa67a2d53ab10b14796f119a5a2a50d77594e98e26ca89fcfd2a6361fa5d89b2eeb29d09e0e2955da3c26aaca1d36c724626eb31b5088d9fc7e88f46c2c4cf334d89d46cff595aaf41164daa62e688971ec8ba6c8b5e85da54d107f4a9620fe950dabba9af51e2d41fa955d8a69b4650cafd54c5c3f52a52b441364ba245aa643092ea12a50e16a7f3f52a25d62bd8d82b3174d826cf2a5a6843a6d7b3314a1364b952895ec6d8f11))))
(br 138
(br 124
(k 8 13 0x23d171662c2794597665823cf250c5c5889d1470d4a8a353d7d36535390cea1d651118e86a8c86b2d5228e333310d5194d286798b8b72046588cac2c4c214a63518a3232276869327a3e97a4ed649ca86a5065d466f113f831d4b43162205476b07d274bda2853a0d8f592429b98f114d81f4cb3725a8c9429d0fa0fa4e99d0621d4251b1c9cc35533b0cb4d96e8b8a7152950b74aa841a25da1d174d93d52cbb54a0d3a1742b9f40fe5dd0d06a09429d2f68a86c8c27699a75062754e2a447a945da8435a7457e4653676a79e8c72f44ed4e7d256a1a764250ca198491847cae9a23cafa76873d4a8539f44089348d1e4ee1a95095a93399da7546d3)
(k 8 11 0x951fa3f8d2a31e4164814e98f590f2a92864d8b55b8c7ac92d1e552b11412845ad24338c231cd3594d9fa2b2a11e552bd1365b949699174e521548a322cbd292d145d1e03fad4b349116599a25ece496a7e4c4a18b88bcf55528642a94e849ce4893f44ec50a4e72d3266285494e5219daa58f1d0699e57a17a8bc8c4fc8b5edac20e4213654a0e2e16abd1fa5da4ced021025ecac1e52a68a2e5e9431173ca6c95adc9097ad340d2422f3b4aeaa2b4f20a59e9627d32aa66e24c44853a928bd6537331497e842a9da6174bd0ba1755a5eb4d125546517aa154cec174bd449fa29c5ea25a62f4a554cad8f11))
(br 143
(br 124
(k 8 13 0x28cb117aa989722cc728c4bac6d69b16b638a3a9d2c869aa458d528ea6bb13d4d5052cc20d77534ea1a2729ed2c1e505418b754d2abb6ac8c20d3a499464b976284a72c49d116355435dd4c24d4a4153a539626109d5092ea3388b32ec8693a6a879599eca316627517433f845cdc51a0e466ea9cc345d92e21a97838a128e729d0974e53a53b1d3627443946c708c9851118f3da7883cf4a386d4452cc231ca75193b3913951c85533b14e2dcab8959ca0e972d6414879a96ea10d12ed43534e94d095518710589bea29583a5e1a12e25d76950a9518a94ba9dab2b)
(br 130
(k 7 12 0x2366a93a7f13a52d8e9b13a5db4c09588c6cd53f8c74d849b1da67911b435599f90d2b29d356564acd32564da5c4ad3669aed7a26e88af43796e2b85dcd4b74ec850d4584351b354fe8525d6617a96c6d0d0fe5bb55a28921a4ad359883682266b695ec6e222f4d516f0d1165b9a69d90a6491895a54d138891a751b31d3613a6acad6e17b5331da709)
(k 8 13 0xbb5e9667f0bb4a946b712b9690d1e6969e90d4ad46a9054c66a62cd3f058aa458af633534e8a585496c54a8e763443caa5773f0bd8cd4daa1399adad5305869654d4d358c8d34d6733b638588892c4a8912d5a5c649984a984449a65aa8e773986c7422d7a12e54a6a1e6433b2d69dcdc4c9a25e8d34287934d5353408a72a40bb6d4acacd11515389544af42644aa04599744d9a654af5120f254d4d4f3d0ad152bd538810fa9915a5d09b34cbabd44c843296a5994d548bb0ba975eac6360f24e56e7ea54a90b73f5a2599528714e284a72252e548892a576bd6a8892c44991258af42b85495d4e0a3699365495c3f449633b1424a85ea6ca9448a958a1d8f11)))
(br 153
(br 88
(k 8 13 0x8517abb0654b6b2a90bd13a5ed668625b5954854a6ccb2ec32aab1b9ac2426d5217a8696e9617a6765977191025e8bd5492d2f632790fe146cb8c8bd4dad45657a214bb8ba1a5a52d54865c5c4ea1ab32a435b1cb4af6331d10a1fcbb25d2a0958da5d6615b196388c8fe0ca47a24814da5c4b8de3caed7a14a650a742c742a33d329f4328cb3c863a0c7abd54c44429764b55210aad4091e1526b638cb0bd338b33f98f4b1963f84c93a6513abd3398ea910d3283fa3ca1a329d5eaed06194bd063cb4ca434c75ea0caf92383a752ef9)
(br 93
(k 7 11 0x46cd59a93946441a661a06fa9c644ca72951e57a0f2bd1527503cce6a61e5469968c742f53a5494a50c8f4a84ca3ca3508d54748d91f31464f3171526897a1752a11754d527917aa19e8bd2551e344bd27a4f4bd3caa5ab110d347853af4ad152d53c8d51a6a72b46994e41d4341a750e4346ad0c4ed16565064b896d641865b354452343c1c1429312e863f8931326b69a3d2a2543aa846a9e546f9)
(br 83
(k 8 14 0x28ca91fa43539548c714635aa4bd8ccbc0bd3c932d14345667e86aa6622ccc72f431d534365e35546a98c8a94649b1aa4c8c616c955e88d98d67350bd3c93550b4428a8221ca38cc34465022a49b288a13197ac79cc747ea128c8849fa8ca847ea3279308a11e50a146a11e5531717a8b98e2d2a19a9a63452b293177e86aacc9a9a6d126a338fe464f2bd0ad308f23697ac79c8c71fad126a7ea5426b394a91b32c63a6e5ebd4b86898e9b10e27a5d63b4d0a45c870958d8a11e5466595d531113635834e732b139699ad1e12e9b12e354a6c3552284651849d21a285aa4ed7e732b51827b5f37a548c9e596f9)
(k 8 12 0x43af49a94a254875e89ac66966114a850fd26ea15e92aa91094e5190d64ad05665e89a97b194e5424d4d12543faf52e2848ba0c6b2469aa2e95a5552d5102136875e9322543097a1033f69a1d5231cbd26a8688745d02598816397b4b0accfca9bf50ea98c8a52cc4c84ca2d4b0d10252b1cd1142479a21c52abd9cc74549a6106a923cd1439070858bd0ca18959d60ea903a9bc8754b4d2a52d3912b9cb4d46f9))))
(br 158
(br 93
(br 145
(k 7 10 0x20ca714e4344386f41a748f4d9a6bd17a2f53a264a13556e2748d91ea769b442c51e3e5aa484f99a89d25c4ca7250df2651e53622432a646abe420d327ca856e272891e4990ea3da1a1ad1ef969a544d8486db53418834e4ca21c58a0c7c9bd3a3e61a16d1952b1687a9517aa6a0daaa9)
(k 8 13 0x13ad113abd4351121b050508b29d9095396be422cd588834ca250c84889aa790b74e9aa891214e9691e5aaa98e850a7449a3c34d3a869ab2d1a64451e2a45398dab217c84d952a19e452a2254a6a7ea8647854b556e838bcec478f2254bd8884a97a8f0de5b86f2653969a749cc360a2f49512e5085d10e6d1d46f69a746994f0d7c87ea5c796acac20c6f28512294a9adc4d90ed30d1289626f285522f521344f22dd0d2f4175a25ec260a4848b2aaa8aae22e42174d39fa57770a9698d517a4a8a56a97506508951a6d11a6bd2a4f3538882ecd5111624c92ab71353f532a4a941e91128a5a424caa9284444a5a8911549e62f1b))
(br 83
(br 145
(k 7 11 0x3e43444f4188ba04f23e43c89cd7df2951024eb447caf52e9b1327c9211aad1a58829aab33e4d19cadc689f21f29534672d30799ca8a0d6672dd2f32d3a0871be3a3d0750f2b12d95e36484f98689528ca59adaaa9)
(k 8 14 0x20a17a5998f698e89b29b350b650adcfd8b844b4444b1d1722e5998e31da6851663f49b63a5e2207a50a1a68ad290c7424cb72d9971711265c45522429726a7f10a4ba6c42b4ca6aae88996a97ccec4c9529c87ec24a9262798b9353f43f9367e90c63b4e2231c4ba1335142b710a84a7223da263b4e0a10b111365bce4408a350aa43f9365490d356be972225483788f21613539cb4df32b0b79c89734ca12242c4811d47a289352dc6f50aa44d881548d114ac7699e63a0d34d6a709828952845e9aa8915c3f53234cfd3ca94a99532baa62213c279fc63a147e96ea114a7e9e42784f58825cd4b7445421fb113caa62f1b))
(k 8 12 0x19695c142de371712a26d7a63c4495a37090799da56f9084a544eaccf93f841acc44a12953e56e851962f4c78287f2d4790fe5a8f317908952f41fe6a5bc5e1232ca6cd54307f418f29b106b77cd2c95a363e53611284a5488a46565438d91195af48dacc478c659895918aba869595be4fe972aa3c92332cc70f31bb488dda48d9e6422d296a433b0674e8ca9b0bd49b2c2dca53fc6c294fe499e62e294bd1f42b8bd639e426cae3f9962248452cb41952b234ac2046541b2df2a9)))
(k 8 14 0x2a72106ac84f244a72952b21d46aa1c79a594646d0d5886acec4b28d5390aa48daa6224a91e5aad10f24aa4258896272951aa792c4c2126698de87254b127279a9af42f51bac8a1d4e422a454b54bd2952a22519126bd236a95889528d422f4d524c242478d9aaa53cc5c4c57a688f210d356633b2428bd0ca1aa68bc6d12224928438daf67305045d12bd9d8bd95844c8490962a914a58a543c9059c86d44af6362a49517a896ac444e52da1830a234f4e4a1a32232969869e4b6729d0bd90a322965ad5162828b10a752c14c251c3676254ad2f410e612735369a741e52ad50d34a96251c3656f9)))))))
(br 103
(br 101
(k 8 12 0x295054843f55988a542ed0620d2ebd062a647d51be424c63416722b6421e44f25cb14157a0577ea8c848a6a0e334b126858b862cf47d2b5f2414888b556c841e54e1372f4b962bd1335395e26d62464fd1847e8b15a8ad3cc9d471725652e3210a9b3167a27a973ebe68a8120a1262d6870548e422643da0a3f6828120abb13220632a52c4232939fa8151ad62e4cc82813257a1aee2e831764ba4c97963235ea745296245c56be52613240c5c58a6a49902f9518f91f305102103398289912e9312e817ca8e562829513249d4140a8d2f0bb28ed69aac48ca731d1461768358a6a378a3146974089528d26f999941026cae77529021a4795e9172d4205367958d241e64e5d9270eec590a644d5024bd7a1028358c26470d)
(k 8 12 0x17a28da3053e42c4bd2962e7cccd2317a5888906992ce5098289728c50a4df217efd1a31d1461c4954b8a31274341d06f999858a6cb7083a9af45e8998eb46469d0d150539828a324c957c851a648ca9451ac51d0831bed62a241a549d49858a0c959abe6660b75897b4117ad129256d57485060f3314a890a0da29917a58c26470d12e12f250d14ba568625526255464348ba229ca544c93a4492a2552e45c9d22e889199aac506bd095888834e9354449951b4451831a5d2af9998712dc4c9264b8b1274990972656335122b741af445cf21ad329512e1e52a4c93a51882a0c95112a35bb4646d5))
(br 106
(br 93
(br 145
(k 8 13 0x4ca367f28c4c8fe519e44a94a2864d1f53283166424994a89892e3cc04e21f24f62f019396914e164654ac8453be51f07d1c5065f939424a21b458af4cb019a9ec2c5523e8b30c695162a9152bd8487f4c9093160a2cc3eaf438be52e2130d0999aacc18c6d4cbe57e3e4bd2729297aa90c65e9f45e854a55f23164248602993ca4c598f9388a71c498882af45eb36722f4d111ef99ec064e18c274abaf6032117a2748959b3459898a0d015eac66a14a4153af93458a04f9ec848ba425eac41c5264951e79549bc5384794ef94e8225a2a32943467e4f62e951173467aa904a97a0d2a368a2429e42a91223452af99e89ebe4bd1f29580df43e8a92f50184a4d06b7)
(k 8 13 0xf91f25d095405662cd7e05d7cccd0735119869524cdf2a52660fad15196612ab35f8f917aa91f454a9cd14185e9f459a2cd11a2a93cc44a093217d371c52e1195e91154cfd352730d1414b5194192ef999a4c21a68c144a9162f4a95382567aa928da33b084aa4bd112d188d4d06b716e628599bca5444f250cb3132bf286a98950d15ba8d0518a90a029910e37a2259642a92629ac26fa832028898a444a5a89e636222529e4849434f66a2a54a1533d88a0c438a9588a53c8992957e631621f48f224b33c9be6717))
(br 89
(k 8 13 0x4996f1f12e3c8a92dc9a152974a8971e64ab110e0f7110f66f8b87ea322a4fd50a4c549fa6f97820cf42d94611798a0a679ea856ea711158a022854e17b330bd999fb01232549faa797818c6f54ac418e6a7e86f54a9c7ec062e4945089daa683445124eca15492f9ca9c51a771f1a28288cc24d197931106898bc056f1b1521fcb72a5062a52a2a64a26369484f90de3dc9c0b72f46cdea90894185b52d1d50add4e29c162a9a59358d9bc1ae4e5b4a754a4e66296931ec4b8cd508993c87cd2c4acacdea92960a29d254d61ec5f9ac5fa0a3e4d150d2cce2fca15181f27d4ad050929c336130526a689f2a12dade3e0b66f24c3c9427b0c73512607fa59bcd629c7c9fd093dc9c16d265186b0d6514152a2fd3a49c1f64b3950ade0323)
(k 7 10 0x18b0d099c458a53aa4d1152688a914f19998d13f60243484b1c848a14d54ea93458b2f26a62953231513f8a7425017e98a0a57ec0484b1696668a70a743b155317109466969c9016688ba9d521a301091459a2c55f8a914e62b4542b7)))
(br 91
(br 105
(k 8 14 0x2a4bd22a80b442a62a80843af4cd5da3c17b41498b5146d18a85aced2b53a042a44c942d15d8a915b4745299b539eb454e146273534cb46031b139425419588f10997c6da24bd414e61a26a95a429d46c1eda221b2b21b3ba0a25098f88da645392a9d5d8bd095346362253a7b80c149c8428504a29daf89d4ca9a6b10a2169a811022bf0d4293b059589d22c4e88693b5b35c8ca69a24bc4ed7c42d348153cae2a5ac4ec8e024ac9e84cb36c3230cd80835a543699a990de368cabd9ed4c539534aa470d153415164c89921d0553a7576f9)
(k 8 13 0x2848ba1a45da2b552c62a0290a1a265a3391a25fb34195323a94a5f9428f96229432942692c602a911f90a02689328490134509308c54067247d0113240512d166c147c8a716253c349294e254a78fa760a1fc82d143f946a720a19af9a9c7c7cc5415266a96f98f8504fe4994ef98ac347c8f929c66c7d0182a7646404335622a4853349ea854e2f4cd80c442128ea5f3d539095884ea6603058dacc436460ca4aa42838d84f6a650c8c133534592354d09549095e87b4742fa512f67b536887b0fab18b85398c1329ca133d31a546892aa350c6e221469d4346693da28a09a28bcf6a655e1a0999ea5424d2a51a7543237c84ea1aa321a9322e0f6d151886dad0923ad12128e9631741c6c4a8957c84abe6c2809092f4848de5154ef94e892a12bd27ed145e3610690a64f986c8e0abb))
(br 94
(br 139
(k 8 13 0x7b2c45892726cf98ac8c8c96280d4c58a2a978a77ec344bcb13787cc54f626c2d880b35153fd0e469d07ea9cb11fb01308fd66c6c166b50c74da0e2a809235384d95263c0499952107334d966b126a99966a7378829151844eaa5622a58e83162458a9639e526cb037ccd061526f20c54cf21c49550850caa549e59693083378b1284154a9659e5273307f1c4f62a4830e2549bd627c89ec16a7234792512afd48c918b123d26cb0f6254cd49a84404a7379060df434dc153a2a35324e54ccd2315b0de1bdf2554c6664c646833f61a12358909b29339a89b0f2a9a8830d65fa83169284e29a8b320ea220dfa7b26640509b2841602416ca691ec2a49d41886b1b48b30b1b4c8c2c613339a9fa112794cc1a50e828912744eaa5628320a588f2b3a89be36bb)
(br 145
(k 8 12 0x4bc8a9ec4260ab13e44dd4c3d8939ecfe47d3324c4cdf2aa9a26f4da74274a724ca4a5e9b7cc34999052229b80c6c455013f9354550153a1a1530113699ac48da1a7f101b68f954a6aa73787ca5c794150d49b2c2c67e82884a4c872566f7c81b484955423ca4c404aa549bea624c7b28493952156866f136970931bd37054e9012a44250e404df434d6360418e23ca4c6f9393d1e552f986aec45501068be4de9d59915237010fe8aa3e1a299be4de4cd0e9d4d8a954c8aa3c7ca750d4987b3e4828df5320a9d1057cc3420b014391d27b532030537c6d76d3)
(k 8 12 0xb10cd53a02334a92d5631b11b8fa03053e4598f227b552a658c642a506792b91e7c8832cd4382aec31cf98a88dd4cf9416024cc8f0aaf913268a03055db4c2c596698549e4cb0f266b4d1e07953962cb63854cad2562b6a66f4785525c479e61abb0a89e519868790f2b163b2c63854a3c37a7490b1caad37c85f2729529c1369d23e82bb0f99ea02cb09d5d8bb32d164cb4e0a9309d4994e8a888c0488a9d338d9432cca70f24f499c349d4b8971e43cbe50563a4d961368711e2d533638c7498689ec4349d31e66937cc55a72f)))
(br 124
(br 88
(k 8 13 0x1170a73cd4c45cde9d04ba4c9a25d2a4bd4f0d0de318fe54901255362a49b28c45cf27fa994526b5512a4ddc44ca6a1f5524d89998d2a53d848aa669a8fe4dd261a1524d9bd3b2321a49842aaf0d3791111e2a53a934c8651bc21495868a94ea6486c264633491c14ad0809be0a9d2670d8baec4c8fa264a718e7d3c899c343eb1cde4241e50563a4e5e0c682b342a4c54167a4cd9b450f218c5498a99414df0d9185dd0c43646598f6102a31772b27a5dd0c86c8cc6134cd18e66a1a3518b05499e44784dcf49ea6649aa5022444150a3ea4d8e56c8aa4cbb0c72eed614aa93151949ccd2386a0e2ecb)
(k 8 15 0xa321b3343899a74c703cc1e670d49ced170a31ad1721c972fc8bc14809054197f534e89ecb51586c8c0ea82b1c4753db089707e2b9e5058689713d629e58f3b49915404c527a2a5768a89362c3646266a70f24561a27a829e58e9320abb1264dd0d41849b1c48ec2a8c34f2c58bb2c95838ab66894f2b24d8a5044ad0ed18a8c713a990ada9d1631c8ac349d4da1e663449c8814144365e2050b3d5388123ac723282a750d059204614ea1b39266a96289ba7497c345bd5b6887199b1c29cfa4ea1a818a83f4150d5da1c22d3a4be1a4540e25392e5e65ccd8e27b612744be670d09b32e66c71f85461ac521a65a9f3d82a4e760cb4db1499a2a9ea9c6286b8aa3c8aa666893338840a1d4e9d0a79ea662aa21e832f8ac3646d3))
(k 6 9 0x8ba2499424265094aaec24e5624d238688d8bb4c89384a5484a062e63b2c2549d26c4da82893788da254e12149a753246c40a6b1748e12b3)))))))
(br 105
(br 97
(k 7 11 0x1524ca742a53a639490a9afb1e568dc5496a42242994798e9184f55275266370113f152878da7a1328f4349fc6e42bb17a21a63af6422b6bd44823d12bd17ac78aa02435771114657e4248d33808952429d43421a954f6562553d918959984f5429525699a469d90a3d76f913a13a9790a3613b2318e6897b1b80886c7c95a468f27e4363f2113f90c6d7705)
(k 8 13 0x22c9b32d010bf31eb680996c52ec62a0215b32e4299b14df2309921d214b445c153a4161a1967519692c158e9320a7c88698e8acbc2ee43050bb47a5ef949826df29d04dbe53a0f935a0a66a6d1f012ec23d7623d1b80a1c47e1a0fef94e9011f2bb47a4e46bd2025150dad90d45656484cd43576095a29214ea36990d1359164e92d24e1a8da24449a211b41af495236d14caec287218e85ea3a998dc060a24e2749390a2d4b4ac5099a8693a20b274844cabe266d72b0328da49927b5a667a49521a3d2c689332347aedf2b7))
(br 130
(k 7 12 0x30ccb1766190122e68aee4648d97210b74491706f6596a891962f4cd4d96e995891715b4cadccb628b122e1633550cc54ca1c1629941add7616226cb744c7c27e835baed862468e93eb72a2c331672166bd17a68c8c4c8c55897b171275e923518d524493af5669f0d117a8ec5d0611d4cc5c4cb454622e68a248e94639a6566b72de5da3e25b1f4d89cc84d15bb0e031b)
(br 145
(k 7 13 0x99be499b54c30c34bb2c4e85fbe68a869aabb0d50d537af66612ed58099617a68b3d772709d12eb17c933086a5d371f4057a4cc264bd26e668fa02976a817b334da5d8621acf658bd04bc7cbf7c99e9d19e6196221475275f208f4aa857b450872fdf30d1626699e0c69914131a4d7ed55dc2409713ea98e97b0112eb117abb6185bafc9093e1fd7eb115e2dd7f01202c32edab1b)
(k 8 14 0x7c91f2c51b6aacc6a8d549a2e5b99ebb32c454c708f7ca226a9fabb9584d9529ac251512145daafd99851d625dc7636c31aa3564a1f24eb3d768d895a8c7c99e4784a946f94e9ab331fa4ad3b22495a4e3e8aa02c71f267851be53a14709267213f51ebb0bb8ec6d86a10fd425414191b15f8a9fc8aa02a0bf56632e223f488a8d9e08499efd9998f4116e7e8fd638b18dc746396f1161ad413584d552d1fb4110932a2a9689ac24fda098c938b8348a54368258899295ab176789f13b59adc5898a808b35dc5e36bf))))))))))
(br 104
(br 105
(br 124
(br 131
(k 8 15 0xa523493d350d17a809052ac82a96bd5d88597680adc3e91aab14b5d8bf8588f3fcab80af6729120231e165d8bb4345290b2ed2b295b8255130b40448cb74aaed562dc4154ac74044156e86aed0b2d1469689921e7b28d661f72918e2665b0b5f843cea05d87d650ebb28c8189996afd8613338c35294944bc6f9183790e56d7f23818c348e1f395e92f1770f092a1b274e52d6386f3fc99cbcf225e37af50f4b52a7112e6289ccbcf29915e0aec52022467799ce61ea355a745f82bcab36add2a06d50afd7a23c25b294aadc28491923a3a529547af421e8d2f52aab5d8bd29606d46a8eb615b918da8d38aad8b090438f7234a53a12a51c044a532bb5b89925493a6608d9cc9c919232d35c04578de2be5a1dc96c061e9d13a1c5014782027196c8d0f4aaec4453940451622445232470f9c9c51a1bd0f4cb1556cd)
(br 91
(br 133
(k 8 13 0x4396c7f0a11237fa667b0f21e132950fe4be1e879ba1b2d10a10a36a1d4a294a11426d5e8af25251e4a7f02066e7f9fe9a851564f65e4b4a11561fe6f69a69b52b150fa21d0a3687f042d5cb64161e2bca6916a73689bc55050baa7ca4fe8f08d4954d36aad2a2349506d3fa857b0926e5584795695414bfa684aaaca5ca65e21cab29a94a0a408bb55a544a69a297292ae4abd848990c2bd05d4b6524b55652d7a950a12ea1a5e91a5bd0f1672f96a1c49d7a4a4febf9ca444252743c87aad1a2732904acd63fd355e813fc4589310f9ca2a969c55e36aad2a27cab29c949572d14f0f137103290deab93d342f53e21d295392743d57394885a4da14f2948c9c4f55694cb47fa6e2567f1aca79e93944c3d32cd)
(k 8 13 0x24c7f2ec49cbc5d8a1264fe97d2c4985293285359772302f522284db278484a61286c9d7614d36a54cd28c8910a5299a2148ece46690b4d4a9fc498fea787faf8509b44a9fe8f2b0a3948429125da5442a869b278abec12aaf29c12a66c9d1ebb8485fa844dcff3f97ea5129247459f8a6a14af0a792a9a6d0fbaf939a3881a69fe6e1fdfe958ac0c4a9394885164621c1ae7299a9cad0a2ad9a0915e90a4e4ab3fd2b3d1222ad2a4ad234b439d0d32cd5d843a1444491a1cab9e97ea517ebd23a95a461fcbba1a544e52acd256378ad9ac86d7d0a2154f2f8a896855ce6469105dcf6464165a852a69386b2ec4a922ab91b36030f))
(br 136
(k 7 13 0x294a30c52ecc39ec3c558af2ccbf1465fb0cab508bf276c30bf9db1cab08f2ac978cec79e97f0b0a36193d6397efb061166859e97eff5290f2ac27caf21e7f93342cfbb0a84f28f5ec547d8bf30cab8593d234fb30c87aad8a0734f844cbd570b176455f60f2ab0f29f10f1fcf236a86168f5ec2413951c3d5618aab09ea3d762627362c3d3242c87c045da657acd)
(k 8 13 0x9d9dc557ea52ac1b54e5089ec554a0c79ec553ac31014cd454ea121429d14248ca5a4c6f4e9e62abd1762fc2ad424eaec4e9422ecab1dcf2bd8abfc4543c922454dabb558c712236aac4252d36b0d4227a2fe2a96b0d3a4b51525a4b4da4eb0c10f2d4e8a1274359862abf5282c903a5a742d2512853a2d23f8774f43ba4e67611334e8fe1dd274b3cc541d5221d55616c914f848aec7f50827caf99ad27949c257b0b09d81855c9c42827e4e9bafd3a4dc5999b2917e59a765f2d0bf234bd4890a2ccc352c1fd1ebf4e859cb5330bf2f4cd94a465f39858bd09d2ae7a66a9c4e99b0b055ce53a2627966b161e9904eafc84b165e4558625f153140718a8388ee35cce729d6395111246c2515334264fa1e46b46a6a1ad4b3962aac4f50a156952962a809232958a0a791cf491c044093b52a47151321ad57334eb0e1ea3))))
(br 127
(br 91
(br 138
(k 7 10 0x23aa11024a942bd0afc74c2a50854a9a417e6d5087f4a810f69a594b309fd4a10ea1254bb5aca466a220da5aaac8f85d989319b906a127d7a2227f041d2d0eb52154a8919a284b58e85fa4266c445a46566ca4ea10f692425aa254aa9)
(br 128
(k 6 10 0x152b30994296a548ab2a59b2308d4c905488895a89511abf5482d52a46922ab12220a9144a7ca966c6c8288daa63a2542ecd29106b9c89f8da257a2a53321)
(k 8 13 0xa933452cda41ca59b57a4459b211526682fd424ace4997e8a12a4991b44c97b07908a5c85030559b64205f5ec85fa5d2427e9ac133371c51635a36cd2528288b1ee061b50790835916997ea55131f09527a993f92227a5f95d4a9d55225288a256a4a44896a8966899126294bd4a97e9108d94a3a23672a914a25512b509994b3606112852d48ea2227b1144aa4cd8789512b4904ac7d1d4091a5ece4144fe9e8282855fa5eb33aa644c8d6669394a8bd12aa4cd6362648788a25fb0b0b3a356a11b394a52211a694a882a4444642b5236fd44820cd220d12bd2722d436c8652955089104fe3b2923b3d36c848391f2a6a0c8512fd129252519188da7f29838a0c85292528d42d12cd4c83693f48e1e8d23a12346cf61e8723e8da6a06d47e068d9485a97c297519f9b63a95222284b58ec8552bb)))
(br 94
(br 76
(k 8 12 0x1254c44fca43c835acd1b3910f40c7baee4a0f2978835fcc5298d82ce4b0b217030d624b593c8b320c35a5d7f1b06f599770f9ca7409a972cdee11d9eacd764758a2025dacc9f48850a4c97bdd010ae8e92949542bb368c323b0723a23c7320d8613c37a5c734fc6ca98977dcbd3b2117644939484f712e495671f07b8835face730b1ee47642bb4e8488f33144450c858afd0978da0e0da4b897206909b652bb225422168da253ecd)
(br 71
(k 8 14 0xbb275151292e8bb1692c8f29d9ca0c22642274899ca520f266d262a710975d93a0d74b0f33d3ee2a95066aac9d36846b349d4ba2a16b214144fb3513012724e44e51acd9485a99b398084e44ed64f21c51234ccc3b8bb7dca42d5570190842d4b4a9dc2565229692fb8ac1c26d6a2d5424890b4d51d097454eeb4ca492274b5236cd4542750e2169d7b89f12e8d66ce4b22ed150a15db34d212ef70a9a84b5acaec2eeb237a740b3653bc54f325142448f22845f9265593e798a88d27c5da859a0f2bb2869ba02895ac442ec3ca74c598834aecc53dd2e52cbb3140a29d9cc2e0e285491393895f1868ea934b4a9dc508a127c49aacf3118a8359ee2acbb9992f85c4440a928d8359442ae0f599088aa669b889c512fd)
(k 7 11 0x1152168dce4c32ec8aa72a519a525298a817d163bcce420cf672d2a5a2c4491d4e9de72ab2b213f15a48bb16a9b126ab13728a7c2971d5653b079c85aa6c47e7288ab22931197a42ab23e149a19e62a8da7d122422ed0b98a24439264b91111b9ac85121fc4ba4c4a91abb1364ba2672a1035c2c4cd433b9e5261a5760774992e7962aaccefd)))
(br 82
(k 8 12 0x27294a75152a49ca2a207294e86b0d64da7552bf0fe207294ead44a53a2724947194a757e52529252b4aa58a4141fcba5fca56a09ed35666b0a94eafd0542c6c6287d23c3eaccbf0c3949b62a2249e9ee216a1bdd6631cf75fce50a11543a0a45438d75ee895a8bf16af708d3084cd3b4dbdd6a62a3d53111295fa0a3ec549131f23e17e61bee529d07194952c5909494e529054c2d7f1118618cc75fbee2b07262888bf2a4619119ea1443cd67b887cbd66087328df0b3ec5064a23c87879ad7e9d9c87b91d62aa444586415117b9b4559032a5664bc81d4ca9c6cfb5f8279ac7d95641916494d65161a764299)
(br 85
(k 8 13 0x50b344697644ad42d48d4a8b58283bca59a16b01274c52ed11908949dd118a9394a50523a88c5431ccd2d4c582a232138c1c2562a41480c456a414cd0952a6373d2ce8da346682ead4cd45c4576485010cd2a6924a4e22d4a980c6c454895a8a11a59a54c458a8f17612abb3155218a4f5666b1663b9e53a2ec5d98aa925e4e4ee9d8788591ab3c6c38a1ec56684953e97a8256e3a9d0f2369124eb0c1ecadb0d1d8d86783a22bb27a1de3a1f51d548774bd074e88da5e972b67b41d9ac590a644e88ea750213a62c75113c8c73344aa4c286225251abb314d231c5da3e8d1335a93d4bcad8bb2162c45122160ee504d7254eacc9093d27a674a90766aec1e63a25ccd8884bc441deb71d90b1532fd)
(k 7 9 0x4851507531532fd274469118a91d4448e8da99908f72547b92a997e929125949d47b83893e4224a7ecf43c845c74a32147a653abb1293a8a6c450a2354d47490c1c276367b845a7642972467bad2498754b9b532a9)))))
(br 97
(br 133
(br 126
(k 6 10 0x1021851a62a844751e5ba54bd17a9d13a286222ac9d5e84ec6d326d1398884a8fb444f28f5ec544687511ebb4a863ce5422ecab272bd4e89d46d3307)
(br 91
(k 6 8 0x22412a898da6444844d354a46c894cce45085fa14a68ea7f4a54b15252828851b5430910e4a8755f886cbcbf36896ca43bc6eae46e1ea9)
(k 8 12 0x14b299686f2fc55b1e729d25a8ea2224d4aa914e4f8a6a7c1d53ebf5286f27ca5828a12a441516a583829d3731e7253612a118e2fc8da1b3b9ca9422ac77b97e31d0ea988a14235421853d0d68952834912a59683ca52952522146d88a844e511222ab27cf2bd2522fe2212b97ca4da10d9ccbc2cafd0aa58a8878da8d08d1b54e1b5569506d9494d2346d88a84369113c88a9e53e2227922222e5e5f9b542bd84883a53150f2919594a63648e7283a340f3258a887c8d079caf417f3b0e2bd9c8b3a06bf94a953a8f06d8d8a58787d41ca505d448bf27d0f1fe368504797ea548c45c1e66236a53f9230d6a587a767206d2254e1fd4b1b12f91a0e11e8dc0c83a5e4f52a748792f2fe0e2532324cda21ebf52aa65a99)))
(br 130
(k 7 10 0x18a544f7529a42960e8da2446e7a8f9ee94a02991565e88f2ac24cd2a32dd2a3dc27f114ba072952844c6cab3dc83c0429d2e5da07294c851a544051f55a64314bb55af4f32111128d1a1771b0c77ba8cb74a887a3d7b09)
(br 136
(k 8 12 0x2ed3f47c62a8c28d8b2f2022535b62afc9f8a52f65e56d7f151522ed32528a12ac55aed7a14a549424cd6d8b212de9f8bd909212433f5d8a914254c845ec2450bf58a2fd071425493b4a54a5ecfc2f4f2908449263fa9547378abec28e6e4e4a9132266664fd239ea14a553817a79508853f5320da9954cf57627a850a32ad1a5ec242849998bf49eaa58a0fa48d1aa98083c94e628ab1b47d44a84a915531e762a556a51125287955af62b0f10d5194e1773729d213f5321b47d18a3092984a3463bf5422644a64a06d84a2a7b9ba857a112c705144c35210428db3b63a53155287d22a8518e4ee1aa526439a1a63a3552f7)
(k 8 13 0x11b18afd16e7e894d1e3613952a8c146909254a50952b79bc544e49cca53a242bb11aa72f4f24a49fa473992814e9d3fce448d47a7c85320af9fe72a51b48d90e9097ea95b88fa745b94e811645f8812354e7918a80a3e997ec0c3f4f2146a59c86d2725da753214a995484a9325d98afd159296727e82ad4b39518732429eaed034ca745b932a9988539e4125a9ccd1f9ca741539cccd1f4caa64613a2754b39152b73f62b0f0a59484a53930a944192a9ca862a18a5da85fa4047daec46e0228d8a5dbf53231423e42bb28c5d92162aacf2176484fdac9e43ed4a5d90e54d561ac952468daa67923cad9768f9c57b3917e638a114a8f17a25d4a719083d8e2a520547291469797e2ec3aca50190a653a2426f24c49a945290f46adca309d2532f96896ca50190a655307))))
(br 94
(br 133
(br 126
(k 8 14 0x4ea8e455274125624e63111222ed2a4553e2fc8124c4fc444f9ee23c49a757f1552cf3491424e840a84558f74bd265fa762a2ac55a44a112625e7b9aa743355657a060e10291275662449f11e9ba8449a0e4d47ba4d1e9d2c89d15e19d668108f2884f944bf3dd1c4792f218af838a13da4c3d90d2ad668ac44f33912b19a19ab7a6c7e7252c9b92b1f9892f1574ba08f733466c7c256931b9a83caac9f06b1e672af3de22892362ac8dd35120b2368f240a4c4f9348893e613145788f4f94b25556899888fa844bd355093f1b19a2265eab59c244d49f5990f1269ac966247cb32bc839128f17e9da988fa624082c8f732ce526889ec8fa22899b89a96f312962266b494463699)
(br 91
(k 8 12 0x2849307b5d9129521c8d90349afc095286374b041a8697293f894a9455a24a136c541854b2ed2717f03456521764917e599c823e2a81847c569687282a4893a072938c149544ad446d3e2bc3a9129f12a4fc6c57c0c2d52b159489327c2bc929520e59a4424d5e4fa26724dd2946d32cd082a444491e15335ad502955784dd9a829fc82a44b54f849a045d99a5a8da8d0fa59a445a8912d6622d45da46468aa544152217cda895588729a41a5422aa6cdca6a526d3fafd4309)
(br 76
(k 6 9 0x2025dacca09035fa945796643a7a9784f967257b9070d632a94b35fa743f89d5d93727488c6c448ef295789d46d3ecd)
(br 71
(k 8 13 0x7929452c6c404bf1e8f2225564f883dbcbf508979ef6f0b2bf528288ca38a9487a37230f73d90e5f927074ece48d84ec8e4a889254469248d112949194a5912752d4652205474445d87b4ec8c8093b070714ea967252c9ca0e88c0512b51565285fca5422369282cafe67290e227d122669f2d2932cce53a086710955d93a4913d9c964a5a256a12652d564cd27b0d2440c9f9c8ab27e931b28e52539919392836949c945792f5585b2d53f113cc54404f65087754d01558894f85a9749317649cc41d4bb488af3696b2312657969559421e56b15928a48b598a2a4567aab0f25aa7c5768e4c5159e92522b377b95d5fa862309)
(k 7 10 0x11b25e5f9ef3907f24c9f28672cd2522c8933c91315044cbd561539ec3caecbc9cababf5087f2d53f092362ac94a44b5049ad33524a746697f1b9c89cd1d2f8a94123655d2499ca4cd282274aba48af25e9316abf94c54274b55284ea4ccd5792f1115d93acd55ce4e307)))))
(br 136
(k 8 13 0x66a6440447c55365da1c26e898aa02285767b043a262a809050f648ea6cd28576b71096288a9e422a7947a8423cf28d5d8979b447d01828bb1cd0eb511547cf64551e7944aac23e4222a7b31436a128aa4e5e2bc8f25c57a1293242316127b07b47aee463344996a66909336572940445a57151424caed6e484224c597c245d893c152f44ad41c51228f215d92f8a9e411e87a3576cd55c1c15eb711e9f14a5796e13b479e53e938a84bc251515e224994fbf58a1fa8f14233532b75dbec4d89923c2ed1f23052a2cb54d89959cbd0e24a9924a2fa3ca5498fb26e4554a1129b5acec23e7e4849ba852e59cbc28b092ecda0e647db4f24a4bb1859a52881132735989b5ac8cf608fa2cca8919a9903cce4849fa97334ca1841d66e79264e67b1165a88b3ec44a2a7b3ca3d3ef7)
(k 8 13 0x4042470f5d92327ca57bc940977bcbc2ee464fc6e424a4bb3dd9a9921249606335090e24a92946e06898f8335131b80840e5284a441b5562bc8d8da24252929b6424a51b66a6576b71767b849c9cbb948f712952b143152e405664055e5dc8c9488f1772957a4c24e528084a4da995dadc252918098a47d012025b90138c9c97448915daae42404f72ec949291c512b705064e898092351d76ab5a8252bb5ba64908912028d5daad9b07)))
(br 91
(br 133
(br 102
(k 8 12 0x425292241b51a44a9ca6a0a94a7c16644a361754d96a7c3a81b4eb4d818b3406362ce5aa794a44559021fc750d2ab204247575786b5a883da4ea4994a5443e365590711f81a37254e4288913291b24e8dd4d2b0938fc0cdb4d09214f4b0d681a2a49a69d6521073aa2c36a4cab94d4dc97aae4e8d86d2ce1e8d88aa48796912743d569ba373123681ca4da46c96ca60e262256739ccdc39a731b25a9c873b4ca51299)
(br 130
(k 7 10 0x10f2af0d52a241267a10649448ab926029914aa492341ca4a4e59d49a5a06a5948ab46d014a5329116749d0314b2d94894c9ca4a532d14a5592993c1c93d3481c6d12b50929b457a53230db4d4784492236d3636075226ba959b556253231574d236a6a256b09)
(br 95
(k 6 9 0x13921cfe3a88d22a6d0ea912d652a104290f3925a40d6a2cf4f8aca4fea51290db1b434446375d22294c54eaa923614a7f9c849cb5221d5520da0ea8559c6dfa99)
(br 74
(k 8 13 0x8e88d1d69aa94e4548da7ea644896a29b398a93915e8910a997e92384a044553d8e94a3f4d2272a6a34a55494d848969b4fd4ca3c22aa98e94a10a4896a8106d54a3454a969a2a5093a8a6cb427b31368494d512fd0daa94cc6c8e89922447cd244932bb112af7e8894e5224756a8490f0da9906f1ad12a525aab96a87c7552ab0da22caf102469fc469b612234969b43692396d5d522126d4f48dcb52223f4b1524251f55a348a91d9c85da6a056b29)
(k 8 12 0x1292528a887a1453a4672a52524293d4a49322422636859c820e3685505397ea6494ad40da8d9482c91297a35562149c9564e5272564552d45cbe52b5528a521a750ea949568d1292ad4a23647d34ab96b2923eab43d1b3d5493d27b2d25a3689691b3d87aa42494b368888892ce7b1b42bf5326b1fa454fd9baae1fa84d64969298aa9499052cb4da7e8895a9312950716b15a5a3ede0db2916a2d44e61a40a527f52c544754223d32fda792d1522a6135708d84a445284f949392bb110daa5ca62a2572984ad45a932fd9791529481142549324e4a952a3c424895a8abc4552ab0a536899428a1112ab2956a14a8f0e21b64aab54d6452932455024ad1e13d1511a57622a955cbe1e87)))))
(br 130
(k 8 13 0x2368587887a36a721eab5d8ab46c5ac442ac5aa42a5ad890aad2b0721a8dc0e3e49d2148c9d9570f08d5a99b1b80a2429e3e1b57680848aec8d9571f123019685d907809f48f9b6422430746c46cab5387129d1b44c7d9a991f68194a127272ecfb0f64b47b5289946c0d222368923a469132711abb3ec4752553c0d6a1568d22455a44990892354e15c53a35330366ca4818892563e4bd1b48c46d1b035387b11255a357709)
(k 8 16 0x4ac3351e40cec3187ea72853353291a762d4a91524c9accda9c6c5a95266aac2568da653b09cd6d6a23552ab5197e6684ca8c4c91b2ad1acd53c7c21248c919ad528d1524288d3f52136a667a11a146469966aec2ad4a284d213b40a8cab156a1295124dc8f112ab54c54469fa1668d54851a2444a356a11aa966c0454886c842d4a955a8d1211aa9146b53365222c97836a254666aac66844a8d2f335572b8a846aa446ad454b36021325ac8423532cd5dc1c11b44cf521132cd5d9092ec890fe6927c28d219ba84a926e34a5244a962afb)))
(k 8 12 0xb32256b090cd96a644245994a53513271ccbb5a99a17691335331b19a3358a0f248c04950912d647255d844c04246cd468714494ac5518c513d5398a2357623f5d2133d44ad448e022358acd8890129cc5123444dabb1311ed7662b35330f1010da265471e52abb0369c51228f1d4cb164242d01202c7043e92809f532bb4892929a8896938849ce32d85888a36028924e94851d6c7144b14878889e45d47aed6a046903295ac041e51e4888f4caec1e51a484714cb159b07))))))
(br 129
(br 106
(br 84
(k 8 15 0x1210c34eca424d8e5b85f1bd8630e0e42d2959841cd7290c52c428d079fca5273b0a362a3e07f9fdb652c34bcb46196e16e61a944f55943ace1613d59c2c4951a474f2bb7f8c32dd17176ff90c3c1075dc35263dca346d072367f146194ff3f618a5163075b893276c32dc9ca9431e53078e851b145baeca8a5b1d0bb3794a28c83aed6f298bbec1765ba3c7b9226f2be5a1bc61a5ca10bb4a9468d046aed2a589ee51861bdc57ccc47a3ea332849a3ea32ec51add232d9489721e8308f5da3404b946be6f6195949887a74c32ecc54c9e44984ea5d86264fb23e8d5da5443d8a18a93284790b75da363ea3023cda51a3576157af9bcff61bde7217c6f0dec32dca28b128d2612a7b9475f61a5c24b1f6189330cbb4a9ee47cf72ed468d84851b14968839eaec49851a4d8a4ac629eeff61a5c7b98a1bc959fe934ea864323)
(br 93
(br 78
(br 145
(k 8 11 0x25c17d7e930bf42487cb4abc84e26f1864987b97f4555d272af5f37a6c1e6720419e533391332d5fc2c849092425fca49c84297c711be4299aa85ec245e90f17c6f4cce48b87b2897a10a6b10a5f21e23c7b2f9bd33213c92924c7b0d6418f643cde9996b147c892bdc2cafc619481226f4cd249992251ca4b6946525075fab2f9968f91ac9110120d1f0f0831eccf48bdc488679dc8f26c67a0cdabf0f667a8e721bc8f33c3d99e911f267afc1ee5267a8e128d)
(k 7 11 0x2527ca76931124c95f949f2c31facf20e1f26f8b86f3e6161f294cb47e92d85d648ea522465a49e826f6789dbe467c747cc2c38966839f223a50e42713f59f414992111b392649091b9ca82b323a9088bbf682cf23ef97fafc7c8f933e7224244c5d0b216f9378448e2cf0cf46be4679f30bac9250f27e835c951b39485ff0f0cf948cf8e88388744cb52908796be441b3c6792d7c9be2efb))
(br 88
(k 7 10 0x26485a465bd243fa4e4da927917e8292e49d3220e9325c828979da2e25d0567d0c25c4b9c647270a8bfd2e91a6cf32110b5f8cf7d85ea5a9742c534f29b2de46255252dc91a42a69f42bb4390a4aa2af60b09)
(k 8 14 0x1b60a911299197e4260aaf2129490549887a0d6e30c9da467d90982a4c43d0541add1230c4260ab71095bc5c214799c929969391072d0f245cc34584c8d1aa31fa1fa8d06f82a45362529ca12f74843cc3c7c92e24667ca4f9379093e49fa6f2941c155ebd11a1367e8fd22f0946b0c7e91acf13626d1f0c30946c8c48df612d36c8cf9031c74f2cf5f88f99e794850982a4c415094191ab75183cc8c3ca0a919213f4eacf2461e60a931f24247c93731a460ab757a54949493e5234a60a17e235472310f859fe1b54d4f49ea3646859c9231bca39f28ba462fe1662da487a1643c5658a93a8e47391234da1604a9372351a367a629e44685f9b48d9482fc8d8a9196848d7eb31268b99f431262bc5792e379b44992e37a1437813501369bd367991c9c498851e646c5908a30de7fc3cfb25a27296ace168b91b7fafdfa99)))
(br 87
(k 8 13 0x12258b143cc74f91663e4e21066d2ccf94d896a427925284a458b0505fa75664050518aa13d8c51f2a10debf4dc5c062a533f41c24f9828949f2c550adc458c52dcf64b89925a7e9213f53227499254a11e6731d25af9878589e412b433cc842ddf294a44292c520d230982b3c25acf0de3dab256532b33c82561f393f45999e949f32d508b333c5093248be46797a4a841be4cf48c260a27296a4c48a942053a4c89ca74a512d7ea64de0ca4e5295ed0d26b35fc2c679660da5297a588e2bf49a3624d6e2940bf5b20d427b03685717d23053d8add8449e136b24f3917f0735a4d8a25a9910f3c97e9d0b184841c252211e6d2457e938587b98a91162315228309bc858a7903aa449d5e93904937a4479629091e562970bd2c4c64248da752113a6d05336a44de20a6d23d26bf16207b9092283628f94e5294ea853723)
(k 8 12 0x3ec0da7b4b91e2435f37c8d36bd27242e52909393ec4da5d4ac304da958649d9e30c930ce49921242a51b4de9b919410a54dce462c85fe19f2919e24d4b3942616bf062c8d05679211f6212fb46c8c9d92782828a9cc258a6b91b3d7e13aa521305272848294d6bf4d9211394251a1e4854cafc2128d35b3d8b236184cb0c20ca144adc126995fb3c5f88f99e895bc5dfaa31fe8381033985a75f242d0713af9498629f2935182730b42896a730b3fd3a9b1ee1230b9690b11d9ccecf924296a17294ea4c3dd0a2528d4eb0d4a0a58ba8c2172d2754225d073fc4ec2d7e18a79424314f284a5e0a9358842d0abf09b3f52610b2d3f616a110542449cb4fe85ac41ee7685a2e235173fc4e4f70b8790745c49cde49c2ca493b9c9f2ff5fa7566c7))))
(br 91
(br 90
(br 130
(k 8 13 0x73428e247d0b9b9fe2448fda496cc485d269a47ca3a164748ba76a3ac50bb7a7f498da249f99e0a5ba9ecb114b1d14b0b2483db1447a7ebb07b8e87b90a16cf2e8589eca523e8ea167da2451b3ce21c4858715894ea51ff231613da3a5847158cfe3626c2c53622c45b3d4b6992ca492a9a3143692947e46a711fa6a251a0ae47aec4fe36c50afd351262c7cf624b3111f5391f11f3744d361629a92a6c428e28d842ce631cdc2b8c71ba6a249ba524a64a8d885a3f3723f1ba69ed620715194eb12048f13f94c959f09)
(br 127
(k 7 9 0xab293144aa2494a4ab112a4a57e23a3987d1ce472958c6c334b19489cc7529152b19f8336528d2f4b18daec2a454cf54e8a9214e59e242bd12b1d448cf20cbf2428a95785cdc2551247466c6c4a99a1fcbb0b538a767d2e528b)
(k 8 14 0x3987380a3e53a6c4fd1e8d83f91f3f46e520f68f84aec2942dac5462f4b15d8a32ed098b88b071226730d8e8589fc1034358abc5394a296a74397e4aa2c27ebd4a89558aec1565a4b48b52892a9b694e48b061b0a9a166732d17695a9709468af10f2307b57a134b2c2a6cb5622bc8b42502a394b3c5e94a12a66c7cbf2be524a58a2541faa6abd7acd448868714796c50d2594a9aaf2124491546d259491f0fa44abe9a7358886a36424954799e8d23684af494a1a19e928592a69b2d24a0e337a6c251e8dac57610e67c7423e5fcc4cf4690329069988bf1032915706db3d366f098a89567857b3512bd14e67a95170b)))
(br 102
(k 8 12 0xbb10949afc225364994e0da84a3d768d05594a5a84a362b331133418780ea9194a6ca908b24e62995fc2c2cd2327e2ee372946845a4d7eff25a8493117685a0f2d26257c44a650796a361e21e8bcc44ccb49888f96ac4c5455f618aa318a3169a9b11f117294988b62a657ef9126538bb252a72369494e4a546c54688d83d96649b08bb24ca792ca453a52f948842d366f23462a1621649949fe831fe46a171b23e85851cc58b4d44892ca4a694727f1b4a4f646d67090a34091e45d1f4a4e626f171371fa6be43290a28ce24a4ff418a723ea38d91f11f51cdd1ba6a256208344d04398895d88da2506b117691a3662a3e0919fc6c51c8e528d26255d6994c2c47cc511696c2e6e1070b94be53305)
(br 84
(k 7 10 0x3fafc469cc4a97e236a6cb5621468d3ec3fafe52650b13294248cfb43d1a22a7f11ab15fc7450a1e0938f95f231868ec3d2a15996c3d6209ba562a329fc4a50d3facc4690d3aa2a8b5fc2c8e9620b6a2a542da36b11762ed2a24b5158c3d1a23448d2b1d5088b2c57eff)
(br 93
(k 8 13 0x953e4439224aaf42a922242ff3e50a990993e50ab12369c8a32465a2543090a534b6b119ea3848b11f2911324a946fd87a3458932146589214c994489214c8994a9628f8b89523a9492a4752990a64b167832a544a88558a3df2fb05d948611b63a19d0946ccf236ff5e8504fe3dce485a470911d3690a9904b53321368418f6bd4884566f0b48e13292720bb299682ea9a6d1fe858a87da468f84be52a47529246cf27e32be5461372e92948e4aa6c244490b29b238492d3fdf28558a8450861c6d12236654c5234c85086558a24f921a32a641871b236952c5122c533214290b5054925a4b4ba92ca4a2865968859bc8d36a6494be5221424897446c9420e7e535122533f91c6c469224954d91912255210a129cde42c7b3e506912ea3e1305)
(k 7 12 0x67a642fe371d1f267a16314930af881a6a562a62962f92527c92a252954983f502952c506cf7d92918a2949144884c2ccf4a8b131448c2d366f1120a544c2c86a367cac50a0cf3da17293e52233c1b52a5e88148c2c9287b42ac612838290533c42c484bac5829629b18a07f40c5442ac43690ac57c88167a8d42af)))))
(br 103
(br 126
(k 7 11 0x2d45fa745f95e17e9d5da6423d6abd13a1594ea657e07937a7440af56b0b0a0a657e14b2fe7290af56aff0bf5188d5a852cbb5a9f74724c28c79878a30f6bd5a851d6d0b1e57f59051d661e2edf62a65f4de5bd26bb5fa653a099a72994eafc0be9d22c79ac88b0f69d9cad5ff1d)
(br 131
(k 8 13 0xfb1f6bf0a52357ea30c32cc5b4698a12952afcb11394e90a849628d162c551c8c5883ca763a2043da75f22043da74c550816329a19c47c91d1f27949b15f6af1621f28e9fd42254b10b14aafc5e8832564ea194899868bf107231f29184b24df623a992c47ca4d7e714e84ccb49195c51c242c65a28e128f1470d1294248e9f294cb4ba2fd262b294d1451c242fd59b08f72fca394ce6469d46aec5e8405491c51ebb28d6213abb25a506d29ca12a34698a5247dcc5213162e08d4ed242751a52ce63a284f72c495234c508d5da3c45858a757671282426be4b54a20438ac496a124ed2b7ba34c591a8e52b5)
(k 8 12 0x25285afc236463e434a357e8288d2469d5884e8f74152213ab12ac2c5e9fc273234e90548e128d50aeca1a4e85838af484ac44e4b248e128d5dad42fe16578469ee28a8d5fa45214b442e4624283878878e3432d72711a5665b0b5fa7576992b224eb540849aec86a3ebf23e4ed02b543d1a2fc9388b46ad54a2fc5a89d0b23cad51b590469654b1c56aa58e846aec2a65d2353a40c3c4e89d46afdf217e27576992944b4794242da7493ca56a23a9d23f295da344a51ac59189d2948e92e50a0a2ed7e475050b11ee97295ad0c2d5622fd26213054089d52c9c82891c2448e128f0f996a1e91a757623b3913f3debf291292060a2c5294ae47095aa364aa3)))
(br 97
(br 126
(k 7 9 0x31cbb0f29d1768089d2ee82991f6bd13231e1e5fc2c5e97eff27210f46a9c45ca0afd3a2549d40a8cf213afb1018d847cdabf4ea8d320f26727698bec379317fafc8090e4057e51a347d97e2fe3627f0f7fa65531d)
(br 131
(k 6 9 0xc718e2ee7243c51b1ea29d051c251e23d3a3ed8f170973ec8d2847c88d26646a35db144a5f628d7e4b50f162fb10e45afc7d97e87a5a2fe429923e49897234bf52a8e3aa9)
(br 141
(k 7 12 0x4cc2c1bc979684bb141b67e12a6d485fe9b9188f1fc4a9331d7d92124709242990b1a8a168582aec5890b3fc4de168f508b111f177d853cffa4a160ac713f8e8f72c4a58284684b97ef752c16a229491c7448ca590a130562a8c45c42cfe62d357e2fd62475230fe4b91a45d7ea5518a728c3ddfe973ec8b8f791a1626c62a5c8b7fafd32a9)
(k 8 14 0x9348d8a9913b4a52657c973ec62a030f2fed613b513142f94ea91123d8934b8c5274f72fd7eb209d5dd7cc52a6468d1523152e46894aa57ea51591332329536284fb43d8af903fafe1642c9d1325e962246b1828275629b4b88acdd2343c6d27220b3722b0f2e8b1416469b509092747fa5c4e9b51a8f5d87ca744549bbe616414f926c8d5da842e90b4e90946ac43e50a4ea958e0bf4a94a1f2a14ea6c82858aa3054295115996aa3174e858d7c6d84a354619ca717c7f0ceff25c8e9ff0f0ca42d3a26c8b7fafc5f96248d1a52852c3d238ea8d5325))))
(br 94
(br 126
(k 7 9 0x57a4c2d49390a24a08fb90a64132bf3ed5e5d8bb23c275767b5ad6411341668cd878205134108123d13310b34391f395a8b31392655e935fc2c48576254cd8797e08f44c844d97e2ed0b2162fe3b1547ce56aff)
(k 8 14 0x2ec5d9bc162b51c44a5595ac05360b5accdcfb18b230b553962469014d894ad4e26f5dc5c2d53641576ff15e41484a73235d80bf2ba94ffb4ca40f62bcde9b091369ba965fce56b0b10b5a85f96b0b5785fa0acd06d1e6164252182abd26216276464babc0daa18b836abea142646cd1ee1fcb12762e2529d3dcb17f8a50bf388db1509d1ad4a91ce50985ad5361628a8b59484dd0fa8cc6b27cc5c87a0a49c2c42e624b9598789b5460aff16a4ea121b42d4e35f4d93929f0985c8d772522e246c51fe48e366d5d90546c49e46237218b8bf85abd222fc7f22f270a2c8d768d0933dd7f0b17e909fe85c6d3a17e1ed235d93d2c5294dc5cff2622465fda6530b1214a62e7fa171b66a6462847c8d76079628629ec875dc8d3a11e2353b2366859ad47d894a42fb62abc316460e28f7daee2f07))
(br 88
(br 131
(k 6 8 0x42aec234a8a162ec718a45c5151b235d98f0924648e1222efba885192643aecc796a7445df62ec4194546a8e46cd)
(br 141
(k 7 12 0x47a7e579ec6687b84a0411ebb448c7335666f0a1d256aa515e23c51d2966abcf61ee94ad4cd214de4264e334af28d8b2319a4dd2315e5262a448928923fd254a6f5a84c9fc8296a6f096a3cdf1511e23d6b235d8c726566334414febb2bcc712326e91aed1e48d5eb53dc2c549295a85aa6c9ea4a8e9215153d42aa431642991255a99a5250b5d9332991850e52b53360aff)
(k 8 12 0xc721446c2494a2e4a4a3084a351e9b91ad4499290a394a6e46cd08aafd3a4145fc5427576275462358f2d8b84b5094551ebb13a275469b91be42cd3a4a4949ed9a22a849749d14aa91098283dd3b155fb1c176621762a29ebf415f223487a7646bb08d2629d3d82cd654d4542e92921d3a4b50946c8c4693aa54dad51f0b091ad23caa442d1a8e885cc6b25489d94ad5360794da74cd234a92162d51a7b11a9709b42d3af95d85da7421eb34e8b346aa45db3532ff)))
(k 6 10 0xc591a7445485a757f25048d26bf4ec1c13b0b2cc11a614ea4d7e2745fc5d4604b6769d49afe0ec7008f7bda536bf5498e1294e9ee9b5a90515227429b0bb4aa536bf049537297b97e82ad636ff)))))))
(br 125
(br 126
(br 106
(k 8 14 0x7328443d2a8927450888cf512c555b1c7b88921a8ea4c45c8ea2f5b44adc10fadaad131162a8c14343d12ab85822d130f24d6e41c83b1c8d92f4c622f76184bcdeab24c9c89384a3a971268bcfca2c1c19546156a3266873dd2e24c95a1e7f1162aa42b29967a5641c5f8932dd2b3193816e5599f2da89a49d13a2acb713acf4a8b751a24524da262bf4e8bf2486d17e8b2b62fd9e9d9ca6443c3a9465f15643a266251c8783aa63a2549eaa497046a54a35b84f662adc3d568933e22254bf0a49074b4392a444b751a241872d4ab3e2ebb)
(br 103
(k 7 11 0x952763a26f214bc2eccc49a56224c899a3a970933cc547b95345e42735eabc4e9325ea2a1569526e998881a45ba25569510f4cd56255219ba644495326649afd214ca763a0ab44a549d01cd2b639a8c317e4ad065a156c390a662ebb2628b8bb12e5791e55d6455ade3a1124bd021163dcdcd29703cd8d0622e6620c2c699cdd166942847cce129f079b092f84aae22b5)
(k 8 12 0x15e56d468919a9e93745d2b13d418ab4a9471b44aec9099a4991b1128151c544548a912a9156cd8792f0a93a912951024cb355e2a511234990af43d5695335760fe2551ebb0999792a2659aaf49c2c57887aacaf44897a258a0894dad4af16a4ba7c937b8f722ab70a9c8512ab5d8930e624d9a1e42ace641a2449cf29357c542762a12a7310e1be428324d12bb8b9152127b87bc4487aacb744ad44d96e10f3ac2556cd116558893dce624e8942444b350624ebf107938798abdc4c93142512cd49abc578f747893bdc47d260e14b4a9ef498a81cd124cb3662bb85af45e9528a9155d863a36a923646d52c51312355246d32bb8e82667e2fe360ada167e46d2e9951b142648d31c469331b54bdc142548974cd3e368b8f787aee222f48a9eea915641d3a2629d7b92abb09d255564751154b1e16c3)))
(br 123
(br 106
(k 8 12 0x1872d17e235354b5872943c0d661ca57e116bf9cc2c91a522fc91a6c25eabc8d36cf58c245293e2129f5884ece586c725a25c4fc8e124444a51a2927b6292d8289d1053db1613235f91118b2321e91cb49d09d316470961a8c889054264610f449330b216791318599e28e47095884b59e15f2fa4caf9bc9ab3e132329248ccf9c8959452333e1233c67ce48389167cb6530b4eaec85a46445235190d48d114f8a344420e1a88a7d0b63836c35074440db433786d47a1e83c2c4790937c8d764ec9921ca342c98c6c36887878772726321d468dc44379079f91142d1b3f90d518a54fd0763ca45193f36c8d86a9)
(br 103
(k 7 11 0x90af487a42b1216af0935e8731fd6214142a73230e32961850e52919c4455070b3155e4152916248e0a2871594a0d6a071a1ca426a9d16a2c53b2938850d151b230912d6524a6562752991c2d77070798aa124c8932520e2bd90d0cf613e45cdd0d42836a6486a144d836a86168f5d9374a4830bd9b91e176bd949c42166627d5d4350623d770b10d41b156b11)
(k 8 13 0x31ca318e850c72ecfa868bb31c639f50d42c8418e8d88c2427c8523d064349792991c6c6295da1c44f64448da1a4250288cbc3e92996c8d46b509b97847aec8da6e4649b34123ae8f6b526223d122d4c73dc24988f6cd14d3366e98a53158886696aaf31c9316a63aee0f0b19a27c484cd4cc8e364bc9f19b532ec9383809d49c56922ec50ca149c565307858931372342423e47150426168f91aec5d88dd0ca188b1174344a3d36b50af8581627147c8d762c4454e2af49847c2436a46994db3622bd09f4e98e2a44fa74c783883b1c918c54be4221448ca597c8636a3828379245f43c2650aa116209b9ca154ac717e0ba9529490a2a7d07f529b686212859a84be6e63a53094685d25e91a349ea1b2109f9bc550962a8c4861a18f3b42821cdac74a432c3463a529ca354611a7319446a430d4caa622c3)))
(br 102
(br 91
(k 8 13 0x22ef9499fc418837cabc226367ca8c8d857a249949d090ff2bd061124bcbf4cd6d471b8290943c9c8469335b2be471b88824c32a8e1a22c51a3557271062ad470f7cb14498b17f84a8815ac242d5466912651ac458aa6221fc8b246af1373292748d174089155a8df31509345891a2a93a0c4349ca9aab93a4d5e2aca9a0e1f0b21e90a2a8d90743c83a470908f2be471b0953491b58c56222470928290a369921a47a36898290d15e87aae162a321163152461335341c6dfe48c2249191c5441a4620e1a1c436a648d11e50cde9155c9c2ae1250c4e67b5396c3df2bb)
(br 94
(k 6 9 0x42d0f4845d8b1264ab1314caee2e7fc6c4ccaf58a2a48d1726aff5da170710f2be1610f4d9cc2351e28e7b4da5c455334d89985abd620795893646c99a470946a3c4d51742e1e90a657711)
(br 88
(k 8 13 0x41c3d2126685abc24e4256e122670d26a96c3c9eab699c25f2a313284851c5d23a4aa216a63d268e26abb12390a2aab7fc6c0717ca7412338ccdf226616af1f245499c85fe9721e2bd0f1217fccce23fd3343d214c9cd56156f942c0e33590bfd7648440d441ee5e205568b84795f3391be5470712e1fe1e557334f5f23e4579ee164fcaf9087b23c4b8f3492a4328389334da3cf2f98a84d926af256bb1264790f216af3d88751cdcc710b2170f31cf64ccaf2ed1e11b5f4bd46ab8489722e7b0f61ed2f470bb2ac7b4bbfe3711)
(k 7 11 0x20ebb236c590a646392620e8a9a48d42d7619c4cc6d8b1108d28c85a65762b70941c50897c251aa30a38d9072367b25e9790a658b0522241c57a661643d3321e8aa8c3fcaf388af31e17074e91511a1ff332447fa469d38c1c1a52a4e9174450f46a8c859351be8693a6576087a667146c1c24e97c249cc3d1aa31234d5464e44ecd4398cf1187a658af9))))
(br 99
(br 106
(k 8 12 0x2c494aa454883a3858aa49d4f8912757eab03da8cab62885275622aca30de9d5d8ab13e27d628313ea354c5c5189d1299faa576c313a9c8c511abb04fcc506b154bfc5587f94655aa56222e7f8ff4d5f29d186889118b8837faa57620ca3088a24a53e547173fc4e4f94e952ab628286ab98aa444ab27ccb410e9d5d84aaa491275573985c3c6283dd1ca35888d2a49d09d94ac45897e88a0a7cb1556046ca5524eaed8612a8797eab15698aa43dac61709)
(k 8 14 0x28c4fc8b41c22a854dc6dfe51a944244ac561642515628c542c04ed2666bf8a86293b33909f2829c60e0236bf394e90909bce54b1562be546ab13e55845e6a82a0dfe42cff10b3987fd0c7c88693b217fccce2ab055c25f207194ad4a909d3889d21553210e254c55fe83838858a98dad49e841a1667210832ec542acba2ad1b098889d4453b45d46b122a5d9f213f5daa50b14b211768593f21ebb1630b46c24212b126d0b4a94a54c56224fc54a750914658c540ea9d09d90a5ab138820e42ff4455227f0946aec2751f0b8389528c3f95251c5442529389094684468e4562e8f112853f88528d52b11294689aa3c7f5885887946a3e3a8288aac4948a99ea2a9521254a36224a458a0a857faee36c3))
(br 93
(br 132
(br 106
(k 7 14 0xa92c50544493be40fea994a23071332468e939113e69e11a5eccd27af91b49d7e2a71187aac8284a94641ca5054481fd2b2983887a55f2b70a395a36252a39fa1ec315223c955893a274952c5050b193d35120bf48aac43e9624d7e9d7cc2c948bf4e8969fd0f2233358b3c9face24448aae0a4fc2accf2f51f335884991eb109e99a7455a457e1573317e9fca54723)
(k 8 13 0x175230ba87b0c28d5614642cfd871b0b1468469c6520853fac493aac9fa1ec325295b3c5797f237cc1c9191514d21e6687a3e162167d0f9478f987a355627e87a14628a12ad2a5d07f28e7e87a35860faa111eb5678589424a9549b266878f243d6a8d5ec449ba4633c5352b2911e8785f33cb5a6af42d652a6ac6161422a49528433e7ab53485aa3d1b589f4bd0a323d121fd2983a3622127a6a2449d5f2333e0a28458a1a85122bd0a3868b1479568d0fe54c34a848d4790f55a55f2b7))
(br 138
(k 8 11 0x1232ac15329588b13fd7a28d871b2664759e618a4c2c559fe27485a3aa09e526715e894b3c479494a4ba129b3ccd270b1338589f9c51d54bfd630712a629527c842a84b5678a325431546a10a151aa5862d442d0a136795a9745a87f95647c2cf22d5527d588ab1624d81dd2b589e6168f5ec445352a2842568651ad44a96a194a13aaa63a2a48d85aaa67a16a8b909a622244b5034a556a50c67d04a5c2d23290834d95650857d050b4894d4456a895e8bd28491214245390ba52cdb4d9486d5591748dfe957c91b3fc5362e889fe8921af929228e52b5129868653eaa562b7)
(k 8 13 0x61be44d44caf62e30c2166ab10e2bd0c34ce6a997fc6c13af9618a1c7423a909c53b3567c1c16a692a490a663a0c356e37170a8a0c8ed6e36ff2870b44a0e25a46a3b530b198a42485574367850e7a91058c350b2d7cadc4f58667844ac42267ab707fcfe7ac354858aac56e36b70f2bd16ecf5a8bd1fe474bd8da0eb70da54b0c2ae86cf90c444c91726af91ff394884d55348aac3e62ea30f2b19692d0ff469333108eb3e6a235ff3921620d1a1066f96861a64cf12a38aac879abe53a3fd3f1398e91a56e7b110a32c512444ff14717ad91142cff27b174189d23485a2f2d4acc552d5)))
(k 8 12 0x28c4e81c60e51be58aab091c6e0a1f6221f616b10b1456220db11628499e47b85af48a98a45529589155e891c54948fa1474d42ac455b15f210ab13160a2ac9312d45529a1a4655d0fa9a0e16b704e9c42c50a3e4b138b160e2ac2f4b1a9a0c935bb3c5b8b118a8aaddfe4c48e91d9ca2a474bd2c66283858ab0bd095a1c75160c242d648ece506b7678bd08b20c57a8d12b7043a0d6e2bc9b5e9570b04d90651a256ec50892a67a3fcb71fe55ccc52a630bae91d16e28caf55d262ab12c23898a216165b857916b725d0610d0b314b712eb155b3e2210651cf4c50a32fd3d2c6371501ccf69b58af48889ec9d6e48ca6a8e91c6c215464bc4457a364a546b758c145591657a1e4557a48c5590fa9a0d6f0b1563990691899a7cab31622106af5bb3e12b5))))))
(br 133
(br 90
(br 91
(k 8 13 0x10d48c29ab14161273044a53098281cd9a895e8224e70958abc5f9fe29489458b15792f3fcaf919050594f8bd57912cd03da2a7d2361244ac4e71b111116ff418414ef1b91884912b12f50539c3c678cf8499a19f053987fa0c7fa2c4163e7f9ce362243599e8897a33e0b093355e4548933c525092a6c612acfa98c533ca9a255e33c951130545a0c222cda99095390924495678912255f2309199f53468c5159968bd84a250e18a8d66867c2489829ce1eab11f848ab4161e17b4b3f454c3c4697b0911a5386d43d36cd21e534cf84c1483912508a4a2536b1398ff0fe7fa24588fe47843d4dfe0f74387cc42f4cd7ec1c44434af67a66963150693f45651134c3d2a22e93a6f098292925b0f42562cf4191515387cb47fa1f1b24e12a8d33413e9ab12f69e8f91b17b53878ab67c2646bb)
(br 85
(k 8 12 0x31c66ac65d98f091155892f27caf9189f162af3fd3766c6c1242c4935da482c4935d4491512a09eb14dd74f21168912a2e97a469e6722c4399773d162cd84c3c7f8b3163152361cd62829c58e1628289f2bcff94c6c888bd9c9c59b0703fce34b5e9115889ba474d29a5369691af42ee9b0517633cbb82891aec5d975624c51515e5dc8d7b2519ea18afcf55999aa64964711848ff564a5273230794254e247052f57621254c8d6325112588b14e45ec264622caf8ac461e8f1273c92b7f9590aea24cfac8892a539a5bfe3a2ccc52ec43cf245a36891024489f22c8f3c92747d2acf889113fc9113a8125e6909ccbc879ff4b4e9e42056709057a04ff15f1197843c9e47a04ffa5a257afd)
(br 103
(k 6 10 0x92bdc7bc44575093dd0d88a14869fe4741392ed2cf7409febd4ebf458891ca5ee25624e5da9ac6121feb125291bde0e3dc4251ea18880aa2c9be825ea75fabb)
(br 94
(k 8 11 0x19b1b2360931594bdc2375d449371662ccf244c6e730f115336363991b43d662370f5dc2413b497b8ff5dc1c9c9394451226e92c4422b2338a4b2911144d25ee5345d09bd1cdb250b19b913112022746d92c8e124448da732312a52d0e253254443dc6d6315149107b4ca646f705d3d87b9283dc964621e7b88c25768f0b234a1213a8d975113d9411ec6723c979ef11087a96674a9eeff4487b0cd3f8f747d1d1119a18c33a1d12ff5d91b0cd879ee57a048dc444e87ba262214e4ec3ca98ff4b4099d66fd)
(k 8 12 0x5fc6c2fc22e22872ce730f11b9495d25242ace22f71ee66a1a7f93a091a7e3645d5357c250f3985d5342ea9b4940452873213338a94943ca6c264671101ae88e9c62a4f438d36122935d87c444e91aa6a2a2a54a2a446d2646247492a61e252a69743da361325478469bc20dee8788d176127b112418146464a5178a9bd1e0e6919068f3dc6c5751e08d38a3d1211eaea0c87a2a84a54f711041c54f73d8ff274f743c1d76b1)))))
(br 102
(br 91
(k 8 13 0x5dc6c26441be61a2ce5209f41abcbb0b1418bb46ca61209b469cc4fa0c48ace370507c8f94ca2d260754591aa959854922b38dafc5f8be83a2a7c83e4dabf498a959a4618a8d1fa990b34692a4ca2c10639bf4eaa9252252b353a46361b4ff06d48e3e3f5fe9511b369fa99054d071b9492d4c9f2915d8932524b6120da937ca5449aa424d1b369417ea655eab1238d883132449f28d1127c89922496be51b533982369939a34444b12f4993e6a6835d83a98b43454abab619c469327395839a34578da95244a92825062299a9c8c109629cd1a4a8629cd324e4bb48be55611b44a9c9b1f29111b46aa5670f)
(br 85
(k 8 12 0x55c50abcc70b116337ab97663c2442479ab98e2135731e6f1b0419e5620f284ac5424e50914354d761ad5d4c4ea794a858c242fcb1919667946c3c6385ece425492274952358e415531fe8d48ca636564a9091a74a8a466a96be47c8bb2757b3938c1c236821e4a988887c4457857a4cf3391662629a9d4f7095ebf42bcda918812669348c91a66af09ba2caf9992336c45f20bb48a0d3348e0e7e91112d94c1d31048cb65288c8e36564a1cd4a194339c440d6b19292f46e62276724943ad7623230af9184699c1d576589e41e4eaaf88be61e99)
(k 8 12 0xb3132af2fc9191214f0f8495920a26aaca84a787c25661157ba367b2127ba3610e2ee9b094291b46c8c10aa15991b1cd370f88905106a108350aee0e0889cdee15f23247338da6c4ce36bb1113991107b9b89b20e37313e5770f4cac43dd1b508f75f8a12cc39a369b878bb4145093abf838931263daec10309102894d89ac6cff59c3c49966bf7e8bb176939ee8d8f71febb91a84839297ba370526e8d84ea37313e5770f07b3f87eabcf749afd32bd)))
(br 99
(br 85
(k 8 12 0x11ab109536c549c95213a54ac65a828bf049ca53ab18ac1c8ea2218a4e87144d0cb38785522c4a91a670839cd2a629e4499669da084f5029d2543fd2f41cce8d61bf422494a44448b1224ba7996862d644d63e2ce5e2cd7e9d26a2fd4a919c8891bc4492f254ee224df2d5484d67291089ac8a1cb5f25647ccd6729d0a5439374486f1cd2a25a894d44aa96721135d88aa61e14d4a9526d12a7d1620f936cbd132d21e24e0a10f54a2436be4b3978c55fa3423f2d1670fac849a349ac3c7c9672d978a1be49cacd7e9d8488392d25ac324cda3ca549d2844e8733c83c95396d64acd2e3e49c5993e5e09598d0cb387a244980fc71aca2279448934c496acd0e4e47341c87926894aaa5fad5)
(br 95
(k 7 11 0x13a5491b428445f3154987ba368559a944783dc243e8f9293074e90b154983c90d3dd528559ac45297612952ce49c88394a911b6532d1074e942fd0f67cc2526294969faa106f2788125a9c9bc84a4eda7fa7566d5)
(k 8 14 0x24a5d8f91f2b342ac4112a52c4f9428b1294929fa8d9bc8a94a7cd2d1ec3048a9ca949858a9d6622437a74548e61bd0aa761b541f30913b1511547aed620de4fc6c9c8950f94293ab18a8952ec4e88946ac6128f618529fa9304ecc4a57bb0dab37085598444e68f03dcb51142acd621528d3e42961c9ed3a07fd6d0e53aa43794b3da751a13a7913ab124a8750acdaa2ccb109b29eb2a513914a454bb5d5091b110955083aa154e8a84e4a7408eaa114e8d59bf4469113e48d5389526a8ea22a7454f950909274f94556211a852754a8f1520a935a354e7c88d14ea11169d5989d2a54ad561c3c20e9312659a1562236838f27ca15862bca12c4b36a8b130c4695e24d6259b561305)))
(br 93
(br 126
(br 95
(k 7 12 0x153111528d1339893383a642128d4e8674b499935446868b09aa86a9a2ca626a869fe8b06f17d175345d069d1337f85f1bc17e6a7f8de834eacd32cf20e55824922ab4a9391662cd3367c253a4e52d0b491b3506d4ecb6930723a96a0225a8b9cb3c274939b8be4a83aa7507311499883dc3e7206f2a8db4996acd32d5)
(k 8 15 0x16e6aaa4991325e9316aa745e9111323dcd5aa1dd6e8a844a749967a544c85993596a659e1524ca6b316abdc20daa618c309961adc225aaa94a853b54c37b8d5598459ee99149287257ba759e8d2124c9260992fa2b0f6190914d84d2d7a41d112649baf5eea1139425221596aa75121d51111e8d13747d0f98a0ed5548ff034cf5063b8673a867264e611b1d4448f90fa5b54da3fd0f3dcc42a623150a96a94b565322bcffa0c1c2de5a106b7579417f81de6a88d0e1e89111564d22dd1f0aa354be154c6354e73544845e968322e969cc5a53936969504928b4cb3d2aab))
(br 135
(br 106
(k 8 12 0x8d1e49abe45993d45c4e8daab1668d05f4e8da2746d55d7662a909d2568648d32254b13dd522644ca7499a461b50659a56a9ac93d2a24f6ae0f2aba1a54ab8bfa1a75f32d0ab4892d2cd522b2832353a1952d028c8d52ab15996a352a2a4a9a742475396a644e92354a35ee26448d56910ee48c9921cbe9d5f8ab08331a645e8834c88350d575311e23d2b2b1324a895558391378ed4d2b4eb3c1ed3a1063d8df232369586daed6532b3091c053218a46c053a2bcc34abe4f33912a055a252a58d4c5882c60a55c8cf94ad0e5a16e9520a9110548aac795e825b233caac968aa3d895415f291966a724659aa51a1ec96be441b3c7b896a0d626f12d11b2567d64a195d55662968bf23457636478f6799cc8c33d624b50e286b1558ab21d7e3dcbf46cd53b09)
(k 8 13 0x426470522a455424eb0c2a7099189d8aac49c93584a46284919fe798aaf41e53a988da59842b3cbd1fe54d2b91966234bf67a7672414215622cccf4ed6446a8282aa72396a644260a1233cc75052b27fa6a91a658613226662449675d2625983dcc6a29d0ba918b3246ac9e459a753256491d5c27499599ed0b2d06f9190a23459a74f7095887b8f33926a91c257b1b1424f5324f51a3fd9e13d48d32265eec311e4488559ac5521623dbfc4aaac6182acf27d588589e57a8f8a8254f647ac4ab33c5599e7d11e6182c4aa7b55a348d956284af93da99e51ebd84c444c95222d2d42491aa51a23441883a5a44a9559533fc3bc6c84aac4c5153e51e2a4889f26d5583bc8e362a48b7fa0c369128a9f2c34a8993e450c5433d4230c7346c2496912a9588f92644c9f28508948cf9a1c260ab7))
(br 132
(k 8 12 0x142c333cb119e19ebf58a741fd6254c7f4cc2aaadf24ac7f12b58ccd9e8d0b7b3d4211b4b3de462460abd08d41586166bf4148ba465597f335893526aa14141e50548c8d7b1b11e3d98623d7a23d9e0fab111ebd1622c4f747a36461535648a99f3d9bccd5623ccf07b3e91aab5fc444a962489290f64462b3715f2325a4454d9b8cf4b4feb150848d2d4aa455623cab07c912834a87ca9a7320d427f19e50e5220d1e534b7d0d568da460ab71334a8cf7b84e99f3308913af933e6629a8948cf933d234b246a181551f23224cf99ac5565254b263274ac4795f4306f24d623e4894a9fc234bd988a71062fabe46286bd7c88367a460a0b3428fab12861ecfe25a5f99a5455a44a1849acc5591a43b3e6648c91969a1be4cf48a757ed5)
(k 8 15 0x4e5234146a93942891b3d0719e9c8cf5fb553a5b1328292d2759e5e83aa3cff33d3941433d234b53abf6a9b44b53209996ca49aa760e5e8ff33c2655f05024d3b2909345a665a24c7b07b45a6441b3e72bf6aa447b8888ff7c9b4949f34b479116784466ea592323683d2d2a48dee8f5e84a6cf23117949f34b5b892d043e97b114a44ebe56205252591a3cffa5af4f94448396e88a1c1e57a246bd8d9411fe24d7b4b83848eaf1d2f491a8636be56e11e792a622951529283fe833383891a6ea1a3c931f4a988ac55626711222f90a188b3c4788f54899c9494c1d3a11149ccca942ac57f15))))
(br 87
(br 126
(k 7 10 0x254f71e4990f2cf1152e9eebd0811e53a3dd7a12f5653a203594c9e5aab3088a5eb36aa84839114499e095888934cadc9899ed59e84a9522a62249adc87a0e67b54444f250511222832829344af65eab0f6244889e5561ec9d59838a749124e23e2a794984eacc8693a1b47993a4d322c67b063939319caac266622932783a4c5084ecd496875939bc4b64e934cacdaabf)
(k 8 15 0x8a93a930f64c8851429959b3c87813b074987b59ce41e4f647c557ebd0f62932d5752b9192d4159e04291699117299684897a3dd4c8b9cafd26d509d588bf20a414da3caad7a0fa4e85d55ac40da5f62a8348d56bd8d8ab33c558ab3eac45f85597e9b87843d23559e51ebd888b10e62c448c9223d0a36aae9524433d02bd41c1420e0a58a84549052858a113055e875105244ba891521d4db23169414da934aaad6e06f1ecf29d062c8d222c41f46d1769691215063c848b14bd4987959c144e9625e8f61b436af41ed7a8b498a5a4c24d7a9d59afc24d233c8750f282af4cf48891a3c935884b58a6d548b12fc9797ef9099a1e8358b3c33d06a98ab84987a0cee4be57234eaadab09))
(br 84
(k 8 14 0xc316e61966d516e1ab2d1ab4b458c312ab71aa7fa22c58daac4f62227b116a9152256e11b4c90906b7fa2c39c6d1ab71560732691b2f94f3d46959444f212d398cf5b22d0ed55987313b1d22221cce46c45bfd325f14e17d2ad5454458ff444b74688b4c93d29daab361c3c8d9152ce1e07f4694b1171b3aacd6e2ac88c34ff1fc52cea19c329fd1a1664f18a5f1fe671fd331b1564d53a7fa2a13a7f26a750ff4ea65670f61afc1330f096a661eb1598b30a54789959ac57e3fc993547f9b47e81bd3a493f5aaa11064590d0a599c6c3fc450a44492a368899431445a76663fce4aca524a4cb2d4c8b32367fa65117eafc4c4b35882bd654a14b5d2362246cff236b322a46c45fa4d436c4446bfc8d9ff2304ed665aa526a0cb35444a78d85a51b357facd3206bb3a352321c4ecbe2654a8b6ac3d86f7)
(k 8 12 0x1294254287926b10cf398738786aa864628526bd0d5538a7b3916214993f53e3f494b55423f49914ed51fa4dd9c04d506cf9cb549952a2e1ec320e0e6cf19e10a737fce5327e867a4b073f54204947b9aa359e5254126a7fce57afd0ffa088d0cf0fce7699a839b0c429594d4e6cf9689ab0ca0a5acf19e5e9e467895d04b6ad3357fa36729987acc5e99e24a94b3c8310927c8daa2c422e2abd14a991498abf4117392a68aca57b072468394ad54987eaf641ca54193c67a0e8b25242932455fa9f6182967284b3cbd4a51b093cd59e5ebf445845b0e3692813d222973599c950f10f6190f19c6d67a2e725255914b92a4f41266a5a5a8da4f357ea6566bf)))))))
(br 97
(br 123
(br 145
(br 84
(k 7 10 0x5352911a26e1e2746d10f418f35d4848d8da641b47d236520fa692949f17e4f93328e9a8527a15c65aea648d8dc4446a524cc6d1764fcb521838369465da36124e5217f837aec4b8bb41a644bcee1ed5)
(k 8 12 0x469ee1e31494a5a21f359ca36369918b070735f92e2fc979a8a741d0f09787cb4808a787ce405b9f89f4b53c251a14a5ea5c2f6369da7c236731ad321ec46af612a762827c2536d51057f88d31622085a2a34a111a9d83823679878db2d11b4d98a42850a6cdb212368388d3161e9d4c8c52128d06f2792933c999a9362658a4e50141c0e33f2dc251a50c20d32c514e8d87a75aabb10a11b52a5c9493252afe864e93f0eea143c509153552ecf109455026a93abf4d90709f8d93a504a4c15ab2d088cf50a05f29dab0f177074ece45f85f2fc6bad89d19ed54d90f0cacf5dc251a234908428e68d848b12962b3713ea689f485324860b1b2745393933e2226521809218288d84b558aa3))
(br 130
(k 6 8 0xbb21a6a98e85088c3546638a32ec976ac841bc44cd4a54288520e2154a445352952ea312e25d3662aee431b)
(k 8 12 0x22aa313a5dc1c848a98690d9d8a9404fd8d907508a51394591b4c54e08b62ce54a9d2768da8c2428b9d8379162953556507318daa61e276a914a46d53074240df1b54a8452a1220f1b4eafe52d50a95f85e9aa4ca74a987931133354a42f4f294d54369357eaa47e890d4daa13a4c552d51662a4fd98a647eaf6b23f4a91527e9d4bd09ca353a4c459a3552999ac3e36ff24284a2a6798e5d851a34d5548629fa4db3c7e99f412428acec5286962a6f1b21a1f4852948d8d89b4ec4b94a8ac6e6ea95f89b17b093f44caa4468a17e89ebf47ea35522149e865aeaa429cc598966fd4c97b1b2da4498a0aebd294d531e4231e2a354249aabb142c77e8264a5ae8977ec6c4294a46b1c21c977e91ad554cee1f11)))
(br 99
(k 8 14 0x13a71234a93f41529d1fa4e952bb6a81468955aa54a24c8fa529d2ce45eb2bb4683e50b352348eaa5632d243050792edfa3548582bfc1f2bb0f996ac50a2eca7294414f996ac41e5096a851d0df29d388bb0a78891112f0551a548e9f29d0a1c462a4ea953610556562794e49a9fe6a847576799691b494bb474ff0bb44b56a220e4cd471d1aaff9ca744d6360ab4ecbdaa82899a9c99a86b125699aa64f686bb88c251a0d2115889a556bb22e889096a935475112ad178d8b4cf5159da9c4c66a889aa8da7644576a11fe4563a4e5aa9d7e84488559cd4a5083589faff053a34a551c7451859ac50a52858a14525625d94ea346c448885590f334e828d1b2b0ea8bc6c88ced4e21c2ad2a4cd3d41cc47f88d2373d88a25075db55530f)
(br 93
(br 135
(br 145
(k 8 13 0x1fe469ab3d111132c52de7b2118a254b12856f1509b132889b44cc06431b0da113052c48da1a9910d5bbe44cb550b2d1621012c51e559ab2d46892a3d1b4d855c1c4b60b1b146d5629e44a98a588956a8b18691b33c92ac5111258fc1451a0a1e52ad5468888f28f0a746b557b09142558c54c91a2c458a6c84a349c87938a664a18a2c4bd4dcf42657b018d92b33c67d0c8d3160e202794845188f3ca34235463e42f8f3399e8a740642c56aa7411ab728e3a28c4951ab75885127a6d0a38e87d559065f4c81cc6f9ec6c5192b4caae22044aacbea329c6f06f50cb79ea0daaa9)
(br 141
(k 7 13 0x8398b545ba6248509544fd5ed64a8a621630927a50c849ecc513351aa09d2a4796a963513f6b217498a5454ac66aff13d9c836a6416279389ab51908a32c47ed644a94628cf22a563511323c9533d9885496eb183c74519622f612132bd90880a55fa1324697b1f0a1908f2849533d9f95908d54ac43c8fd4a94f3d98c4483837ced3518a5b9592dea33f41e4212a284ba3557a46cfe1305)
(k 8 14 0x6f0f94ecd47ca0a4547ca74bb0713a1325d5653d4585593acf8bbf422a9ca24992a63a2160ab71fa4e952ac92d3f43d8d63891a9d20ea99a846aa56ed51fa8084d9e62a22a5493d7ea2d561e49eaa5ab1124a839aa7e8d57c8a33f4d554d3f1aa7eb3d1720e6abe6b21aacf20e6abe66a1e4fd2b211a9d6a9157ea3dfe2848d11aa91fa3f54254a2ca18ff2ac83b55527911e54d0a7e8a9aad174683ca3d7b0988ccc929fa4556e2245ba647916f210cf928b7315ab098284e9425d09521438a766b072dc2766a13aa76296ed57c84ea7e67c943148d4e952d5262fd7f8a12349e8ab286428a9fa20eab235528b11e2acd5a18ff0fa46aacd5549e454d1e0f2bd2a68d558a9ab28d6ac26232b)))
(k 6 10 0x444a92dd0919efd0d53e47c8cf9acce12504d50ab90a6446d331d7ecb41468d678a294699c7c46b3eb233e4323414316225b9568d91b13f9eade46027c853a9913d4ccadfaff))
(k 8 12 0x11d444d525c4e98a1334152d9eab23a889aa11d4458a998dafc26acf4689ab3d32234ac88aa548aa7502791316289aaad9e998e895314849314ca9d0112a265399db3daa40446cf222f1b4ed424ec4292f1b4ca9c6a8d22148da5d32c504caae76cf88c3c5f88098a96c6e3a2669d12ec56a84688b4c9ab330993558b1b7f880acd1509d9998a8abfc4c53a2763e62a2b1d046aad1b80846c6d4e2fc55a8c9708b27b1b4ba658b111fe8f810f119f8ff98ccc979fe8da765992f3d5384392f1162b561ea9))))
(br 93
(br 127
(br 141
(br 145
(k 7 12 0x2433d4cc742ad3a8e91ab111ad513a5a9324047149499588b3ce5aa9b162234bd3552211abd2c446b553a0ae23c855f95646ac4d554823c679ca343d92946aac4a51ab166cd48e91a2a490b353223c90a657a1eea72a417cbf1e4974cc85aac5090a0ca48b12f49935643732425a9525a5218bd6e7a16b3d4e60211b3d27a9cc045893946ca59a2c62ab7)
(k 8 14 0x1538eadc16e6919a8d418fda9af42dd06b1222133558e87b2526d31c98bf51a11a4dd55621329d1fab36aafc9da6a3540c7594d454cedaac79891d23abd2c44ea4254b567e4743caf4d51aa589327b05ba0e7a266022f4994ac4aa3a5456219a995e9ab3d13212a66add7b39ada26a62351d12a66af49aac44c92a17e3ca644497e226b28d4e88d54962d59982666a7b2f42751a265fa1e4b123552d559c3c5596e314b708966cd42c4d5638995245bca67f73418d504699a8344ac6a6242993556705))
(br 145
(k 7 11 0x2dc2a5625e8a9136549e43d901469529d4c9395b84bc84a908f549e4469063144caa47ca728d4784f6728d3da75ab0f09d589521ac551433f5bc542a5622357a3349b19a8d2a532029c8387a751a4dce462c8446aa5aaf7)
(k 8 12 0xab20e5bad46ac14838b52ad6ecd3dc499665e9aa47511272bd5a91111a4f53341095336829355bf47e89d2a5aa0b12ad448b5b9113f4d52dcc659c3c336222f454ac455d060e18a9d6a8b141c5585aaa56231683118a8b12b2bd08d4ea3a9aa646690a3c8a62d4cd2a42a6be7916a458f2bd2ad1f11122314928799ca353a0f246a3d52d58789ed051d10f45887a2e3a19c9aa2e831109d4c92e4494183a348ea824e8559a56a254bf46822d2aab0ce0ab29a35162354111649c753abf4cb3c46890ce542222476973911d449174e869224cf595a95911e953361ebd11625c8d4e84752145d329d5fb55fb33)))
(br 123
(br 103
(k 8 12 0x83a84b543c94a1a1269b479292528d8390923484a6dab0509d4a494c251a2f49916a43d3a2149d23e12b120a28a4de6a4a6bea384a364a132589cc38858af5368f8894516b291329d1325a8b55e893a653b4108516a849f4bda28b59484d68a20e52714eac43890a214f210a734c8428e3358489926aa31359ca7451ad43892b51c26528d8389728c1e52a5182147996a5d626321e88887a764208324e6a9d849c413b4928e122f43cac60a9b0a0cb442ce61e1072d1070f4e81da3c8312641c1c338b2a384a35ab23)
(br 106
(k 8 13 0x10520a415273b0428db214b53212f095890f4e89909d8389987a129713248afe6a21f390a4afe0a09a9987cb4a71314b43cce61e9d08f2d92257e1e538afc3cbf51c251a11a3ca3e2749990c05112430508d5388d11b055193b09629052a41dd1a1c52f1f21282a3c3889b82abc8892d4860a838828c6b127612bf498bf47d2124254c445892957d3a1226326c488f2c55e85b15f3da451a2757f0916218d322135f4690948490a453612d48c244cc858b050969e5324e8bd2666a0da990834ca751a17aa71214e5415ea7499628288da9954c3cdf23)
(k 7 11 0x519273b16a46c31c9d0a24285424b50cb2711e8da6cfa26447a8c851114951eb51464792992c251a4448da12851315261e43cae20d2726c929908324d1a4da3d9b23093829214a492a3c8d91b4a59a90a6411acd11a629ece62d5270b558a6c5aa128d212c547c4646bd)))
(br 135
(br 145
(br 106
(br 84
(k 6 9 0x8d25a2893d46adc2444f2c48d11e799e9bc26642449461534a9465f24a2c5068f998b10bea30be574ee958f8951464797c9c91b88a267aab)
(k 8 13 0x9917b413e42353d4c82ad7f5d234bd0f946cf5221568d314f33910a488bd0954055e62a146d4c901254809c42ad32c53cc8433ca74681c512910e2469e55647c34cf56e17e3ca3451a0a890aa2cc8329c9109c9ac6f269e51b3d4c88924e991e5622dcab0de42820c9aab3ca658b2d1f24f65a28cbf9c8accb410743ad89980c84e213d2fd333127af904c8f3413e67a2accfaccb45f87b5186f1dc1bcd725077558df013cce51a4f411e794cc841e65a2fc2fa8c41a02799c8991434192e7990aad8a9d13a5884bac482a4496a6a95318ab12eb10f62673550d560ab83cd59e9d388912c4955b84e9bcb720a2fc44a8d3aab6284890aa3254678cf5fa742ccaf9eccf4e8bf1dc5f98d56314cf519e51b09))
(br 91
(k 7 15 0x444f90b12660a7ccb450abc4163f090b52a4cd19a55888f908711a28992a5053e6c2968549f283578f90f99fc14336224b4cd7cd4e020a9b095f112c2f98aa3c484cd4c84cb35f2122998285ec8448c1448952953355e222828957cc7d0184aac265414b6b70d222829050a79f8bd29ea629c66af517adc467a11a549395a93966c44a1a7a55e929fc16031b)
(br 103
(k 7 10 0x41a751a03cc752a4251aab0bf469629d38c1c1e446cb5568682cce641c1d3a99111475564b5093493f23b2d141474e29d4c90925a86a1493ad41c64a9d5889d06b4ca0aac95992cb42a72d559352a71d4ece452e6a9c8b12a73592c251aa3)
(k 8 13 0xf284a549122289519212032d33532632362a70107980a665a84a3480a0e88879425464b496b3532c50da66835b153a3153d27454d3b014682659a63212668774e9c420299968a34e87184a3411a71848712653ac5838af3148d4243893246b3622f911a16a26d9b01478b4a928d08da4ad4cd518a495e8d98c8d4288d08d8da1a853353284886a1509156cd21296871a2a7423426cf246a3cab66c45f2b10ee4385593a8d084a3557113d880d64f94e52511a4d98a57880d0cc58d82ae2a71234f284c451e33450d27314f257d150d135404f61229b404df1b0f63791b8ba7532bd))))
(br 91
(k 8 12 0x55af4d5095335566ac4433556f913218d12335f23e4cf84c142ac738899e24458cb4469425892b09156cd7cd4c11246aae2221a990732ad121b5332d1570982838a3453c343348d388894aaadf22541b65a84a24449f2548f933e128d6aa8c46a3a42489a98890ab4f512a911a11aa3548952c44c5094b50646a8d13176a93d28623546286a67b10620d5b908b51539ea0d2a234b5588991aaab2845591d58ad48b9568d51a26224246d41c45a7e4055b4ee864745a8cab12128d212d551a260b1b)
(br 103
(k 7 12 0x2ce6b07043a75f2156914b5091f29d9aa8c254c63891a1f24eaccde50cb325a4ea12a39ab54598849f546146956ac44263094e5aa28cd57c813b398e88d7ca8d0704ea8e3afd09d265fa7cb56b21622752b0709d4cbf47ca7e96892ac6122928d2c4398e2f94ea8c4ca7213a957c846a8cb184b566a26484ac458afc4c8b1519e42c546b51624aa1228d6a28295146b57eaac15efd4ab562333)
(br 85
(k 8 11 0x3f4a983f6a7591fa54cc6661bc4f551a1a67318bb5441cd59d8c5212d5a98a3264d541e870511a1512aa34cd11a95a766a14619a9199cd60e0a717ce6254c75312aa3091276a66f11a4e846a445192a234d638a766b336abe43e67a8a87b27a0f29923d9af9a99272a48d19a2e92a354fa56d1a9ec254620298a2f4305f6293d7ed4e360f254e1258a3c1e4224f28d84846cc50754b545184f4aa8d8487110938a5450cf2992128d66be66711)
(k 7 12 0x9abe450cf263c4488af4274ba3e66a484fd1e43caa622d51358d863d0c7c88d63a8c7ca3c7b46c23c8d7cb36220f64cd1f1122a19a7b59bf4449663f4acad2a8a020e759add0c7eaccf71b5e931263093e44c569426864192b203433d89d25a7ea429910ea959cd42f4224599133351a3612225fa27e56cb38da3553111f213a54cc4f9a18a72875108d549331b599bdab17)))))
(br 145
(k 8 13 0x3e4b115ebd15eb733cd50bf2bd566a96e67c9c5797e11aab2c4b782c6c16a50b34d24685192b5aa4e99ca51b435622dc16b4d4688d24eb188a3d7a4a44e91b45099a351ebd12950adc0c5235471fa59270e2c599aadf21a4bd09d2857e24a9d09dac871b3ca5468d11e0ee9d388ab514b3a56b5266a5a8d1a18e4e43486ad4a15bac59e2a467a749112217ccf4ec845799e152939dd3a2a51eb11273c84ad5e712ded22528f252af47e5a9501ece29d9085798d2a57d62971224799e184a94aa3425c49cc693588ab24e632352a2ac934e91733cab48afdab09)
(k 7 11 0x16f154242be66fd1fa5bad415e66a13335596f1111f4cd5645cb72fcab84be44ed263f4a184795f1799cb5561fa9da4c7ea22ab0ab848997ec5c4c93a31c1ce871755c6d7ed5088c256a28c26b4b51c25562c45f95711163290d596846ca511117469aa27563355fc246a844a7295a096a13a99132d55fbf666cf2424d4bd3544ec45d9b355191717e57d1e86ab0e65193f41ade3705)))))
(br 141
(br 85
(br 127
(k 7 10 0x2230f10f8eb148893a2dd4e6296222462c75117ead458a0a50c8aaccf645488b15fac71291ad1a4e8469332962883046ca58a58d0e961635916262c44809015bace1e166a713218f072cd1ab120e0e24cd0d2ec5828a91ac9d0912656ea725227b212424bca532c507312948532976289923d52b113d4cd629c939808b14d433c5c4e94f3994a3646cd)
(k 8 12 0xcd52d2d19b2322e274c513ab1918af2fdfa2529d404c52c493afd8ed52026285a9224c9291e499469ac57a3e80857d1e92123205466323652b102fd6d328085d12417e429994b159b0516a4059a0fd44962b50792354e4d562cd1463354e272af272b53358a166a912f48e7254ad49c966cd80ade2216225d8ac70e2888b75395b48c4ba0f51588469e44b4e288a260227b232a6919cc40a5d8ab5162123a4d6d8a20eada474980b360a1529d09985125eb7234eb144b812f1144b154627451a7ac554bf427a99cbd1256489a5909222894b84ea34c59c899a744b92a15512b10a544888a2506c554b1dab0f))
(br 89
(k 8 12 0xa4a42854245250ac70de4f89f2349b3d87b27d46cd0f7a98c622efd4c83dd7e82abc7b9117ead41ee53c3e224044a622f782b34f6bd1014c8992028d54829d1b110469cc949294251aa358c159ab708bc3d234e8bf1018b8a95bc3dfa09d404a78790f54c5d8ed50b76684eb54b1639ee10146adc15c7b50c58aa532f79181aac72d67a66a9c548b766ac40a746add9b011393d9625e932f7878b5042ac51a5bb360aff)
(k 8 14 0xaecd0cd2bc3c1f8b52fcaef719a7e89b4d5273f4a931cc57bcbc33646368cd44a2a52a0e424cd3dc5c1073b54cadc8d9a18a5b18a5494a8aa0c972fc62cbc5ad4d237ba7c0b14494a3dc5c9f6388289b2024ca0ac55fc8c2651162a46829050974698b3b24e62c8d7e9f7bb540892360222494a128d2658a525091072958b360a276b52342768ba34cd22eb59ea9c0c68faa33b14b175aac44494a224a52362e33532c517e1ecb1174a55a93f26444c5d1b011013148ba25fad518a0e242858d76228927b095a844b150166c161eb7)))
(br 89
(br 145
(k 7 11 0x9b679aa222ab2f413935a3546cf5ac3c588425627346846ac50a1f25ea750121e2750d3fd2eb183846a749391a13a8d8790f82ac54623e80a8c2ae0226ca358891234ab53c3d6ecd08d849272350a1cca2a159a0731e48d6696b1113a995e8b52744d93a991454688d958992c482a128d10946ca42364a9d4da8d9e2728d26c4daa5fef7)
(k 8 14 0x31daa67cb467ad50516a96a0a67c94639337ebfc17ca7265071ff2582bdc162ab888f719ab1829f23356e1faf77f89d2c5aa2bcb56787eaf4b72227cc545b8ab8891163ac4f715e5ab3e92162678a94ccbc1fe5588d2ae92cd5899f110979fe9d3dd7afd16267b54be4542155228cab1ecff4cd1a2dc5bbfd9ab1054a65fef709d3555e13aa31468d5ab3e4a08d97882ad59ea319a156cd46953110ff5ebf42128d6395208d51c5cff0ab9ca1254cbdfad51aa1fe8d27ad5548ab66add4f0f))
(br 102
(k 8 13 0x13a08d62be612a31014a60a2c501315f211a3eb14848be4fac41f4814fa7547270b188880c9e0a11e4eb14404b1316b62f47999c9df2af13a41e668abfc7c9115e95b47d6e12d46c144449957be43e52a54932b73585ec449909cbe5224f532b753847d3338871235461c48d4cbe53a13538be426ca725b3347df299063234990af4266aa2a5a717cc1c234a97fc9425cf92655e84909468731e4974248aa028fa66af4d95d5147c87928e931515e524f3019395311588992124b53305046a74e25b8166721c4a98b33984a35460831f54639a7532f913254846a67498489ca047ca668f57c458b0f)
(k 8 14 0x3c92a5fa0a589c4b73559f0725c18a5bd5d4b15b2fa765b9432767a8c27493952b16a96a49d7a47d015b8bd41428eb6808a5c7c93d6c4e97b3338be425cf2529421c44b9e53a2c47954b558a075388b39c56b270b1519aac51aa93add9eaf1115e8a32659e2228f26488a728288367a8d8a404a731448b3d6e4cd1f16f0133c478959e52e09f4b4e4a941b15aa414cf13920a8e962af23a829627367c1c589096284bc151d12eb129284a73270f296a1247496d06728d16246a72c567a8c4160220b0953884c158a52457a253911b0967adc4552134858a8d125488929c8aa4e54ac449d46cf3c8589e48e8589c4b75ea255e162bd84c456b0f))))))))))
(br 106
(br 84
(br 125
(br 132
(br 145
(k 7 10 0x5da5424446c4576a304fb2ca3adc5b93337aee1a4e86f27c1bd1ebb5eac4262a75e82674f5ea5c7f8586f23c4fe8e7f28c2f52626d5340cde23d573358b349f94606d4186551a7cab62888cfc2f8654fa8c94abe252714467e7f61837a6c931fcab6689fc941e56288d2449446d26226d0ab2ec8da4a457af7)
(br 124
(k 6 10 0x28e49a22bd31c618a35b98f2931443d11ac90f49c83a4e51ca56e25288cfc4ac3d860fe6196e950911fe0e95a6687a3aeca7a1e43d0e4b52a4b58e2672731c1cc8324c635566296c3d9b0b)
(br 133
(k 6 10 0x49c9d0f196618888fd9acbd0f5ea5c1bd5661b1c2c5763364e0be61bf5ee3346d10687286ab2c6b2aaa99878c31eebb336564bcb11fa9995d87b357a186468bb32c8f379351bd56f713655b358f31)
(k 8 13 0x17acd1315ea744d449cfd0726a4f8939fa5e66b1058a4e7e83b144990755843e0eb12ad961bc43957356288124c3289346cd44fe661b50749c957a1074c66a1444e9c48128c409b67f2561bdc25e589eebd25e58946c507b93158a0e8ec74f92f18eb11337b89accc37b1d630717b315590d4fc28d224b562c50f7468f2bd032cc53f4482f8b13fd1e0ebb4992f21b3f41c4be0e0f24b24e7e7125e27e93519ef316189397651a342c5762c607075bca45e8c5292bd978f7618bb30c29ca9bde5ebd4492f334b119a4bd0f618ab30d8ef7988c50a36288358845af5ee9f1766299a51c668f72c4ca3ccbd7a93053bf65221d8a234874a492af5eec39f8b1038aae66cd25299a5658aec9984f986ad266bd948c530c8793552666bd97bde0f11))))
(br 124
(k 8 12 0x2dc8ca2ea71270b15630c7f986a35385590ea3628ab30c7925a61a1e1622ec7106b70932ad3b330b741863cb5970b668235163c93b4510b458f24ece445c85a2e8b13928a76620d62891a8b1e6233d26a4cc428df2bac899c6443abf314d696254a749c88c5e7b5109aa56a20ff24cb7a8d4e7a1d4ab21eb32d5dc3c619515e820d0ec712ab7095388c750b0ccd4e89ea444b5868c92d4f62f515d87928d8b03)
(br 136
(br 123
(br 159
(k 7 11 0x9b20cbb28c66c941429b5ecbc234b1659764cca3bf436c944ceba1b6a2525fb2f05f23e66574db231374f4be8393536d4d7a931464193914e9ca92fd48d8a1941b4e693135ae9228b08b25e52fd5ea7c468a77e88913ca72a3254395118afd9d86d0da2361b513f6524953518e8792536d4494bf57ac3)
(k 8 13 0x4a4b149956cb20e878a7a1e8714a6f236161fa36a248f43d56bb0a528d332163a568dac523654418d47399789c9698d9b4314caa34f91b142439572f7e84b912652848d4ec3684f4b95183a1c52a0e4b95d21c6f44aae1ec308f26e9d95f99a5e932ad9623cab29f0b46d7621cab2369f4bd8a2a3374ec51cbc225571b61c344597643c999bd566193e1cc31a77331fac309f30e3650e1e43c29a7e67694b84988961cd44f549496bb338394909b2a637a4cbfa3c1e6929f99d7646bd1561370b27cab3189f2ad460fe9523a89618a311e469764dc2ca9a769f26e8d8aed7e6646d3e2775d87aac53e362775d87b0e621873b4ce0ec7))
(k 8 14 0x9eaee62ab176c314e295629f0c60bd41ac4a34f9292933d29d873f044ccd515d8a362887106bd588a59ebfc4396e319fe9f8830837f9569758b34146ff2ae664f4ab27e52a8d8a19651bfc9fb0d4e5447912a588f2cb30e1620f510f2a991b546569fd648394a22c16283a9a2f1b4491720f514e4a257cbd22f5b295073c856caa8941d1b3d5d93f23621c939fccc838834bac4368cb20d2f0b66c3c8b98eab8bd999170bb4a946a51334f57685cc6c612e618a563c2cf2037a969ebb0c5a78893165f332165e97625d8b0f458bd146b725e25e7ac310f439461568914a8d9eaec4f53e5589f30cab518972950ec58d89528c4a8a151b0c22ccd5e83f90e4b8db2961a9ca989da6e6649838a5d862669f12e8714211232ced2e93142c351b167efd))
(k 8 13 0x434bd1069d20f2d0c78e97a4c4a526663c1e1a1230720e9fb2c83b1e5af712b8ea1a4e97a1e8931bc5e9969f2dcca14663c344993f1d27463af4f221c9323c8ba466f0bb489073fadc0a6389fca33292220d8e658449fca35ba7e5b030ff9f90b1fe42e5b5922ea39890b1174fd1351588c326685976176ff8da1c52845d1a43aedfea31568ba1628dfe3fe360de7fa2497146a596ac58e30c17b3f94976871865d98aa304f8bd49ced2e25c4ecb7949478ba965ab18188ba1d2f25f3314a30c879f8379864fd269750846d3f4193f53a1c4996ea398ca5fa247030bd498932256212655a7437ac6473316217a5ba0c4ea2ecb98c2d9b19))))
(br 135
(br 132
(br 133
(br 89
(k 7 10 0x45c5ba6a20495a6711aca1c9691a12e46b1cc6444adcc5fa24c95a0495c44f32f0fd4b47ea969796e8d988fd88a540c2f94189d558532dd1a26b5708db8cac4947e33995024d44a91b652867588b3431c9a4e8aaab33320d9ab1)
(br 124
(k 6 11 0x9a895aeeb2870f226e3894e936392d1e5972f1962352d5da544a9063898e5b8ca4bcb7538614457a1c55603ad365a13489aacc449c4596cd)
(k 8 14 0x1ee658bb32e569325e7bb0c2ecee3dd168ba0c2766a49a221cd622749366aac5b85ba359a2aacd958a1bdd8e3359618ef70f75383f2dd2a8d6186284a9972b49cbc6298e95bdccd559b4658c72f5263dd861865d98c5d9dc8b45d0615d7ecbc95a6a88bdcb1559371861c446a547bb2cb15591923433563532867717a8b41cd452cb15d98717159559862c49149b1e9a18e88aac5e8b13358e93ada24588619768919ab113a66a6458af4254cd98a34296f73366253d4313b5558aae6a24cb117a619768d0cd8891158aae57232226585899453b352625586314a6b1c5899abd1121dd6262aac4c889558f733526cb08d445ee4ab0e6a1632318b110628ea66c4556cb079979ee274bd5891112da1aab3166a4c1c5114ab0e5697)))
(k 8 12 0x998714ad21a9aec12a46cad76b72568fa66c3236659760f999846aee575f1f22ce562ce37535591f242c5046a1eb333266f761c4456d5650d5b0f2a1a4d96618ab12e0f275638795e87cb1cb355b2ca8a22c39982f60e4b9128b11183912ab12e435434acbd3c90d50d864ad56cb7bcbca192b7c86f598792b6ab088a2546bb15ba1946cb30d8a112bb262589313e4c2cb19ab30cd5992f0d6a761996810b12367e156b159cd43c8b330cbb46c466717020ea19e527215d92f28c1c4cb499464bc845eac5560792c58aab162cb0589bc9359859a7e93659310e2b155b348697a2228d4a91724511519590de55a7498aaaa6c3447912bd58aee6610d2f562ab2962350d5189d434bd58aeca689d2c556cd8f84989908fa9a4c9d4191a1134317a8f37aec2aab1077a5cc66a908b195aadef23))
(br 124
(br 93
(k 8 12 0x9a8b16eaf0a29d1867f9573796f2d2b62bc9d4b506ab13345d0622317658ff2dd2353a344588923c459c6666193122e99c44a74682de2f51117a8d2c8c919146629d0de5b9fe18471accb5068722e435164c53a21a8b2755612345e626126a888a5d16628b4687110e8f98430d576712222cc32471f15628a16633d96a5498a224687fa345ba9c558659551b1730ea229cc32a245e7a9114e419865aa3047cec498cb859ff331617f8cb37c5c4192ac314b8c8c308761d665a71a885eb0d33117272ae88d2f6a33344cf6227917a57861a475750e5a3fc38b0c9ec8d3a27a9693b2312d4ab0d564ed230cb446767fa474f24688951a1c5c9ea0e9191f1ff3d4ab0cf321)
(k 8 10 0x4ac51b0c31e762346f91b2c669863359631cab055cc59ab3079a89422ac6b63b0d3b3316e0df232dd66265562ac43a4229d473b04aa5ca395c0d871f0a38b93d2721bea32f9993d28c27acb8b8a332d872181b145b82665a9565850a1c65a5a792a250a55862ad3712d9e89ec44f2cb0895296623c47cf5971711a65926a71373c90ec36389918e96838cbd5ea722e41aac4aa2e2bc5319cb74454eb30992a9113c846c5c9929d5e31c5b98e0ea9129cdf3196b2d9b0b))
(br 136
(br 97
(k 8 14 0x12b46c20f5146d568913d9d84ba8c958da9c4a94e12b5112a55d75130b27e8f853cbc9585843a4c8da7ea79e93d0a151cfd8afd079638a8a344a912799584a88943a34a897a2250e799f9512a2799084492a5114a839128d1074a843cfcaea5707449e67abb1fa46836a5c44a0e36574a1a5e164fc576631b18f0b4383297cb4a94b4c1c44a0ea114a83a34224c50ecc645a5c27a79528a74bc8452912438a122526538aec1d06c708ea3eb0d452a2354e1e48d65cfe760dea5065235129706dae95d99c1d2114a4ee0e20f5157512c75584987145c1c29c61315429727e1564fd966d9c87132cabaea257af7)
(br 93
(k 7 12 0x11722c45d652110b48e4af716e858bd9191611b44cf62f5522e45e423fc877b94458c6427a58ccd233793d8b8f7089aea947bcc50745aac2f42ae566fac93f4acbd9e83a8da9321cab2f64a2ac46dfe90c7459ab444af516484598bd44cf62e7924a46caf20f5195843a46a706121e8b339f9230b322523a99072cc7eaa28995a7f3349444aa21131b7ec5e7a495ee8d)
(k 8 13 0xb712b57b3415ea7669eebd0899b92a25ca59289753b1c162ff107170c68ba9d8e29d6e13f419424594e871fb1762a8c336167b854d8e66c2c20e44d4d2b5e889044c2ebb3141d8f33378c58b854d3344bdc7bb1516ab08b8588da3ab1236a710e2acde2bc39d464a46d4f0b638b123657849abe4b0b27695a16234878da9d9ab312648d1a31c66a3491a2e6f9991717a2cd57330ca22e59aae66cd58820c37a2557330ab51bf58a14e951e4598af29e56cd0794989e99a3caacde25ca2aa21e686b3928972cd4ec7858bd17b431315867e538bd45cec9d93122e86ff05ea5e6b0b266044d758f3337aadeecb)))
(br 144
(k 8 16 0x2acb332c8196665c941ad1b5995629435c8c7f895264cab365c5c6396e6589761854e36ff45c46cc666ced66106b332e46a747c55852c5d963fd2304eb2e47171464b996c381b141e54a4996e5584ecc2a9a0c794f58627445cec9293ba7862c7553ad83791661a94b39ec6c2374f49495a36c35286f22c99599e5fe4fc5bd6c1e52a2a31b41850cc69da0d96a514a1321e50f1b7f853c6cdeb38b817d064ea5a17cf2990b1c485755b7fa64a712d4c9bc4ab0e3629d5e2c42c4de514e8256371730d5611e2797a7f8df4f047bfca54186f658a54ac5c8392ac33ccf646bb0972958a315fe08b62a9556294932ac15352a0e36ff5d849ceca192555cbc3693b52bfd962ac3c90653aee462f44c65e106a525dff1b0da28956508a11b67e4d52e22cb4a0c418f29512e3cb2d4b3b20e9e841aecab4a89ec6cbb53c8d86f7)
(k 8 13 0xa33362ecb30c28d8628c58b2e2f030a58b89330d312cdfe1671720659bfc308892cdff59439170a52cc43932831e5fe8b985461671758aec27e3cd2ca361c7c295766596621ca333453ac5264c4b1558b34c429cc254eb2870a74b91252a8d862a2a515152d2c5994ab116298b362e2c4ab1faa894ac30939fb2c53853cb4cd58ace5f3318e31c4bb0cb3818c32cc98aec92b1c618529c5315d8c313b2563d650e29cc34c54d4b46196622465a94b38bd465e4948bb2ca7106659669d2f4106559328bb2d66224975ed14638895d8a7598892cc8ba95972d58814eb1499969704494e8d20d9615ea713212f2d53cad273106f45d96274b19289a92dac96e8d1124ea84b153acd9b0b)))))
(br 140
(br 129
(br 88
(k 7 10 0x1451474f9474db3455e672105b9ff2d2f62e43491b34bd84a2492832cb7329257fcb62ea516e24cfe55c9699a653784ec5c997facc859fe519261470d9b95725aff4193b3fc92c2d8e0f232a0c8910b849233fd0b92a6d7a97)
(k 8 14 0xcb91b150b18aff0971c57a932168f98a315964a51f274e2c321631c4b8e2bd499fe4cc8f9fec7236389967f61d444997a3fd86a11764b841c7d0b408972cc41adc3fb0c47a3e7fb1c619660e2c7030cdd1238b0d2e31c639767118e3fd766141d66a224a9b22cb722e24c9d92b1c94a164de3ec350a1c6191711f46b0d4a26ec3499172cc5da0d6e106bb315fe2dcc320d0230c8b88d97d871f0ad61b1542a313a15ef985816f375199689037c2d96b31337c9fe266f90b7ab9feb385a0ea21068909d24e4ab350b342f4c37c8c309f65af6461328b986f98f8a8bfc24d3b7facc087a7bfd3a4cd7af90ff4e97b235d88ba94424c3868830de795e841996bd99c8c5688318641996795ebe58b21))
(k 8 14 0x11729e7695a4646b2cc525691aed1f16661858a0c30d07515d841a9cc3628a32cc4b906c38fc6c04b98d671f8db3409790c6d8620d7629c2cd4ebb0a329a9dacd4f1b12e48636c38fbf42cccb37858acd4e0b159bfe4a14f2f05ea265e8761899cc457c8c25c8348d4e99cd42be66226470d1331b50d53acc53846a9d66c7669330b346b1ca894d2f4c7409e498966292928e2972cd5963a1c418c748ce22ccab24c7f11a55926af1973311a558de49b1e62cd1564bd96335122accd093a9956bd918bb598bd3352e24c499669763ac6130b))
(br 145
(br 123
(k 7 12 0x12523c8355b343fd4655850a6cab5e9762f44f8ab25d7b0717a8d942ff61c845195666853a4ca98afa4a4aab5e8a75d93f4a4ab04491a17cf29fa4817d3e89ae89b9f89728642bd61c44858cd0debd4d9460819fa62889b4a3484bd618bd0fe51a1688b0cbb468c513a3165b210c52269219642bd08d618489628f5ec949a894cc51136b355709)
(br 129
(k 7 10 0xbd3348bcb427a79254a3336c227a96b0c0ce9361af4275869511f6198aa350be44e8b330cd6336165d8c32f4c5254a34b862a8d221472d27424e6f4daf5630926684859937334e84dccd09589331bd9615b96a8ccb0795187f9e5361bd9733196379270962857cff4aa742f48d936ff3cb158630c5e89b8b812f3daf9bcff61a748b8a361b154321)
(k 8 13 0x58a7e66cb2520cb94c853a44465c84909e58a21a4ecccc50f2bd58aac4cc289fd114a94612295051578912fac42f51e2755f2155aec5e86d274bd5591a0ababbe52b32cbd2ec5ec44f2234cb0f92cc514451abb4a85daac2ed569d12623c32abd56bd58c2c425212dd3a24a6f58890cccb165890c6d2747c98a4333133485094b890899d4c9f84a0c8f57ac55623612e4ea36b399c85fe14e9715e1fcaf53c44579360af46a9d6626556f9046a9e231b06d8da66444b126b334b853a34889635726a46c4eb2c539668da9ccd5e2cc59996973fc2616cd)))
(br 150
(k 8 14 0x2d69d8fd42526cb04fced096290742596f7109949f23e484b1526045a7e42c59dc0c13b4cbdd8a638cd598276a34cb14f981bfc638cd40cc718666166cd126c7538cb057a4d4ecd7c8b12cc49b1425eb1598b147c589232f49b1c1232f49b2e130b0e29892b25f3340c40e52f70de3de630b8493346d2b40c8da76f711f314a78d91b638c58190328ea7c6deeff90b0c7fa0e0669fb1b53bfd6629c4e94eff23e99a564998a53899a74c529dfefd01be531b8391b7fbdd86314b70757fb0c5ba2e61c1c7face0609d8ba1642d175b890a749098e225471f1ff0b61c0df2a12664cd8e7c89598ac326622f1b4cd62cd26661b1c99aee424ac48a425893146cce1222ecd3e4336622ec63cbd222eccd12e44966c758c2616267070c5529864cd2f30e1a4ce0f2126a61a562c4970df3185c25eeab)
(k 8 12 0x187113e52108b46d3188a424c471485f2cd3f428d2258a2290837b1cafad8b14847e99b111634d4b89d112bd3343699b551fa2c57a2c59a650754a8c728d128d988368e2948ea4e87962abc274e262912c77cc2425c62986a512e18a9922d4a4bcbd61c36424a52b24ead92e19a6d3f446b1e630b8491b2a70b21725116224794c418f0d858a9b2ebf6937ccc9893185c24484c7529120da894b8c78f9211b4c71128fccc86c2cde4c53ec388bdc1571113517b211373f88b0dee33499bf425d7a63986f73e61630c61bfd1724a4e58618f2530e168b894af45eb148b91631d265b8ab9e5869d90be606a1))))))
(br 102
(br 88
(br 89
(k 8 13 0x22e7f93309753c2d0394818f5d4d52f0b84cb43ca3646caca4aa0c0e021fc3f8f33309799c1ca493e9fc6c859253f9259ac0e524cd4912e81ca6422da9b4d52742c4da4e42d2eab84c8c8d91b808a745d4316e4d9664246d2524f0b0b749cde92c0e522934733cb72932324ea199692923a49bc4fd6e8310663c2e13051964b98e48d764945192ea78d93526b3331c998ff63c6e161272532c2764a6f15f94a164d52399885a47254cc1ee8f1780a8428d9e32d3e37830d0d2627ccf4944e9bca7a7f092390928e6124c92a12a35ba0e071924a2dd4e4fca1889254860249c9989392c2c85c04f22633345c5bd05120f25387d1e64a8bc042745e9e64a2f53553c2c5a57a868539866b338c88ba5e263332830191c9c8bc6433c9710aab99cd428c65a4d06b713a204bd4992e214971121f47a839ac2e130f)
(br 129
(k 8 15 0x1969928413b1937a0caf0b4c6447d4741c24de9b1573f9223c92913351e328365a7c02bd270b2de4b0584823cbb127379e62f470bd499330b8c8792865208382c244996e45d43290a120e5245e021fe8f199f9011215260b0903ca3c8ca0d7623caf9bc509fd364a4792324da0d5ebd0cb496323de1294816e8f194191910729405429f919ec5060a32c419f62c87f19d7b690833ed7b511362f5261bd3e798c84d947232468bc3c28e2e418de524f3198083f85b1fca34fc8c4d89b24c9f2d923204fe51c1428cbd91bee12892524952127b0191a1e7dc1c244252b78286f20e329d1324491e3ed051233c8714ec6506bd5d91928546cf)
(br 99
(k 7 11 0x97c64ff2624b9274d60eab1072228cc3e7623284c3d075590f2ae2e25c4bc65febb13524e7909399c661e41e0a1230755b2c8d9ee848ff51c4bcce32fb0895389d10944829a2666975d848cc444523071199994e4d6129755853a129721e43e6684a25270b)
(br 94
(k 8 14 0x3dc8ca130f12eaf099a8491c1652545698c9191024cd129784a6c8792e06f94c160e4a425e1f190794d52f0985857c9c1367d57c6c85ab30f03cd26221372524e7d12ea794bdc4793a3c88f1cc4991e4dabcfb0991aac4853242e12424ff8c8ff1ff1b24e8ca4246e4a8ba13232367b8a19fe130b82823e470742d56264932661c50191a3c24c91a169784a2406f38d64994264644499c266a3fe322650985a0e1ebb1fe3fc9b27e3620f2720f1b3de0a3dd562164ea0c99a468f29c4244ec650642444c64f2931264e922ab87b2c245ee23c9342cf224d5146d330f24e92e446670f8c8931369d13343d2655891bdc67ccd3673156226161bc99a3e462669b67aec48d9e246cf42c6320eae2169aa243188967a6d2b12f48d373f9989ab3c20e6b0b87a5e12fb)
(k 7 11 0x43c4b89726d5651c6c98a0ecb09382a330b0978d9518c90f1fca384bec426161e43de9284c1596136f70b7499362669b4b8635186305b6669b4bb3e47097da041099accc57c9c2bc979092293890abd371b26a12284cd646f75589189b999273fc1d969f)))))
(br 80
(br 128
(k 8 11 0x15f2121e275eebd1179085b1265389fc95173f9ecab87acc0bd94c1c5ec8c63a9d5648d172728cbfc48e668ba242731117a90bfe32a759c6c494a73f9168d8599272529e1e29c7fa2c545667f998b341c558bf43d673317a44956499394143ca6653c3d675d638bf1fa22666bd2628399eab2528d9fa87ace2f0b2328595951e529198e465294991907b3fa3323266859419192929b190df238ba25361194a4f71742c1e4814dc8c51d16cf5781bd3649c8c45b3d7e51ccf2520af484f7478cc5c8b87992a52878a1c945ecce330b0f226d0bac92742c998febd133aac865213a8daf5218cc8d6703)
(k 8 13 0x42d66a73dc43d66cf02670b87acd263ec55af5ee45cbd21eb3679e421eb385887accf718e59c2cfb4985e9670b3ed9e31cbd07ecad1b8790f85acd4f3912791a367b824d2e8399ebd266c72cc4ad7b2385ca459811291ca57a4956703499032067d92655b1c22c2666f4dc8e060df237daf44cd2945c45906bd81881cce4ab34e848d7afb13599890c6dfeb353829e1eb313afb12b459f62f44cd7e57a2ce21ec8b2bc4e9f645af5062cc5997a57c141fd66ad92c0d9e19e33d7f0321e0c33599846e6a6122d061fc40cfe4e9648dcd64a26646c9d0f6af87cd54eb311213549c9446e6aa759b1c494a74e8890f654d66a78d8892cccf81af61719))
(br 124
(br 129
(br 72
(k 7 10 0x10520a7dab4378ad1413891a9d8792317ca0a0e0a06f96c5d237daec8788fd046786f5dc5e0a25b1743c8bb3df6b709b8b9261269b8f8a33ec5b8b71c6428b6781c63ecf23eff0de7fc5d235d9431164b526ad2de160b74d947171174ecb790a2e02bf)
(k 8 13 0x11a9d2ccb720a8caf4ad1f68489d5b8499bd5a7107b23422ca2389bd3a11930a0c955987108b2eeae879bc87a556e26c67a46378aba1e6f5ba748c95782a7d7a3ec710c65b8932ece26f56d040de5d96e9d28e1e28a8d2668ba86236d66f10e4ccdebb2dc4e86f22d3311683a8af633010fb4256e212bf43d66404cf242256cfa0c3cbf5790f282a4907050cf45e1e33d0b82abc2d66f829f6b716133d015064e4064616b35937418f94390afd3a2fc09b37c14bf8f88fafcfb67d04276cf5fc855a81105465215e90b216464cb879e48599e8d578578c24ec644661e254714684cdf6879c48ba46cb3791941d04a199641c857622c506469347c4991612b2120546cf1030b2467f9573fe4220c7107190a2c1c55a95a0aed7e99))
(br 125
(k 8 11 0x9191999a9c18d4e5b9562dc26516bf49c2c48cde4987f2346f5b830c64ab262a0c8c5064637c5c1bc7f98c2d322dd230631be8691c5c3796e919270b48aec4989348d7a5585596f2714122667235d85da66639334ccc45ba0511859332ed1167c245e8632456e0cb5ea9cab9989abfc88c5c27522b712213b357fccd762b4ab09aa54999c55a2629a9c53abb083448ab24c8348add9e12e26496a45764b526ad0ce24c6384884aed3218cc719d22a70714983cc45311d522ab0812dcbd49906083a196f315da76170f)
(br 133
(k 8 12 0x15e9b2cc53a02489314caec29d26598af2ec40ace46970af91848a46a75d8b71314cabc6391657a9d2629d0110145a05670509348e621bd112dd3329e97a4d2348aac4581b51693488bb177231224b4793da5e5853111691b5a4d32bf176638c748c714b9578285f92d2ac91a3667314c846abc5b9664c55f05059c9cfe2758ebf40c24107095d8bb12e93568bd31c46b2c20d3a84aed4e21297274186129508d8486f4ea9d6622ebb13a99acc0c7a2a72bb4ea9e0210949ab42130549abc2668babc8b9e5094a9051e53ab340820e66bb17665ab44e8638c7659be6632cb78baac1266d4b4636589e98c9d5d89aa22ab24d8ea74884b922bf0c695abc1e41c526975688148d5ecb1319187124526ab26a488319bc958c7232565acc69398aed330f)
(k 8 13 0x11b334064625c99a032344acc84b2c848ab9991742431899cc6122fc38aae429991aec26576ff1321c5334e94e2341ae2eb78083ca544ab3c8bc041bcfe5b846c04f29d106424cf4cd2a4c44ba632b5384ecc53913a3cd0602895990916e91a9c38ab611a614a86f2329aa1d4f330b78494e2f45ea0e460dead07137a7430a54438dea799d04378b75383790e9d99c045e84ec062e07155cb4379e4378c746a766613f2766691a344fc9d91add4e91156679fe254559c5261418cd4d170911c55667cd410661a092212b4138a4c9abfe6612110731269fc254a7939334f66a63063282895388495f314aa349aa8298898a4c319be3e7191a6576089246468d2dc4991a55ccc4c895bfc4cc8c88c5d1a5b91724e66bb1234cd4e2acb748c05970f))))
(br 128
(br 72
(k 7 10 0x87c0c87b2c8da0a8785eca50f81adc2757a46c6397a8ba7463a9e1e484c706f2353abd82aec8b851c5d7631d17858a32dd0b01b53717a4c8c4f9464984da7e4642c83a6c8b46d6f2981afc9193e16f1b45a1e15548d058dd2448e37298b91b3dc54e4608d91d4e1e43e173924e0fb55416362672324e7ed4def295e90732c4165288c6c999268d93987c2d8eab)
(k 8 14 0x42ccb31c37a12458a34e85948e3287c0c43d238198e21229e2e8d2128b94f0f4aaec84a068b92a46d414cca0c0c81a371720e5060709468ff16e48d3e37c0c818b3178c853a2f1b828a0a128ba0445d1ab70de53a2e48d1742e129587acc8490321245d0337aed3a46c4ce53030a1d060709598c71fc8b4f88da1263c2d4e42ca8a824cd1722eaa0db174269a5553a2747f22d3f0314e8590922e06838c884a34234919bd762128d1bd669d07fa46835d92342c7e96e8c91b1b59996a78790b2ae2dc6c91996f72822468da173953c3e0a21ecb13e7fc6c18d3f5d91b2830f425672342d2ebd))
(k 8 13 0x2063dd03a08ab25e621e505408ab25ccf9087bb2c7b9234999e19723378cf46c0c8b83dc8ccf1bc8d81c2c098cad2b237b8948eb3145e16ab57838bdd1b3ec28cf7282939185052935a8d9f0342d7e1ee9f33ca724c8297e9b2464652367bec25d4e416527bb2c21e8319649a5caf98c2d7a0cf818cf48e2f411338bcc46783dafcab8ba472115620eab8b82891b318588d0a243d1746cc4468e2308a34107b5f85155c86469519e2346f8b93343e4642c4648d91cccfd21620c8d91c3e6220c9790af57709)))))
(br 99
(br 88
(br 132
(k 8 13 0x22f0f099c3d07558379572b8baec559278382ccf221b332ba59d0d572f018d0637aee862ae671787b2c4d418aab4bcbc5dc5e1f1b06f12e59d1e0a1670509d59afe2f0312e40cf620f031cc818e6790bd3c93a83a9893d1c4a98a93844aec9709dafc9e6b290559a97b1155bec255760e6915587d856a45567324c0f2524aaad15e5f9567d488bf49d34f60e65dbec5ea4e3c81bc93a6a4576222ad21ebd39aad120f6319742f45ed0cc689031ab43caf51226b0f4be66135a1c3c88cbce6ab07129ce6449435a4ba4e8a18d632afca72257a934b8932543c9124a837cad5a9717e87a5e65a75670b)
(br 144
(k 7 14 0xb381976bf20eab17e87a0a284bf2ad3a28446d3b3fd663fd76bf2ae6632cab53827576bf2ae2e690cb24e49d22ab8385092f471424ed7f3345e072912e5d907659070ff4baec2862eb332e0643d071339487d9dc0c43d766595717a18bb15645e1ecb28e4cd259d8a58bc0e4e3fcab0a541d268bc0c2669383b2d8a79025e36b314f8daec2ccf227506cb7f88ba94495fe4b49d8bace0719)
(k 8 12 0x43d052167923687a2443d968584b97b698dc4442c41d27035fa0b2919649e3681879859053dca0a0b0322e99a0b0b20a27c4f9c47f7d852a0e59afd053ee075194892bfc8b892ace170f07d3c88130c0c495fe51cff7d8b332cfb21d170debd8787fa2eb381d46329d17622f078d87924459c5c22556a78583c9230b24f41143178183d22e85a0ead23683a2e8597485a9483a2e85a748d9562066f2962e85907869e5f62ccff43d031fe2cca9aae16a7216296071728e8588b9ff0da8bec81a4a40e2e4fc5927f357da74379fe1ff2545e0651d1742cff7d9173ed3f869e6332d)))
(br 80
(br 124
(k 7 10 0x2329d14e4e58afb1564989315e859c88c9e449a3c5992661ce53a29c49a4430cea449e45992661a765b0b1265391926d3b210935f95e1270b2168fa167231462cec1e52662a6e4230c9492261a4c495664cd261264491e7961c2e5a26c4d946ff082c2d666f14624aff11e5f8837fc5d36872528293b42d7e216611bd7a930fb8c8ff20299a3d3626d0521c8f85b0d3b03)
(k 8 14 0x1291130b252fb1375697a5395629e163151b15af77d88db0ca73144aa6e2ad4f0b2167d91214ec352bdd0b39186316372114e3dca78d8a710f52bdd8612644c3c59a9c3dca79cb0e16224bf146c518651a9c30d4a20ca744bddf6fd09b4e88b9feb312748889429074e8a745dfaab07fa6d3a7eb0e361369f30c618bf8d83f54abf4dc5e06112ab2ba22d7a0a787a0ab30b3aeaad0b390ab30cb31670f40eb2948c343d122ac9321e81b0c55a0ab39ca7455926224539873987859c5d7efd85c0442c8eb150116682946a714e29d8b2d42881b15019088328cab0ff9cb0c519561359cc3d8681a248189b8590b49921121348f2bd61a5c1e5865591b7f87924b1b858ff2166f20a9330e06b34e8a70b328d4f1b0ff49a02404a34854ec3101a084094b80ace2e405870318a53bedfb19))
(br 124
(br 72
(k 8 12 0xab055c044ea0ca79e92714e8d51c3c485567f9334047f851a362ebb87b2c5389892750e7b175d81be520df275daae12fb14e14e4ecd45694f1111253a955622f434cc5f9c44ec04a75d81bc7355cbd961769d294af1973329d2643c49a22948f2ab0e629d27051764e84bd4338a7526bf84c2c2ed0b5689d4050b13a378a54862ebb87837aedf60e22bc8326d7a930714995b0b06f4e9471bd5abb8289b4049d925425369311f7f86f2b43fa962ebb0ad22ea55d8a52bd0949c2d7f03)
(k 8 13 0x242a518a06d8297f0b84ab42771987849d670508d2fd0521279599870f8593b45c8728c43d4521276858a38b84b90f0b61c3c24b1f7fa7685829a6c35a8e2ebf06b22e9b22eb59ee3e0f692ace170581828ea29cc3c82c25f69d10142cf22ad8a2ed0b0bb3ca965a146ab20287146fb07955898a02ab9990159c2c4b451d46321e616c34e85055b2d1014b61e21ca38c851c6494a5b177da760640d0b088c7c4466f2f85aac2ecc311151a5eab9989d1664447955cbe170f0c351bee1289))
(k 8 12 0x21ecb0a3414bf8baec82c0c3dd7afb1467ba0e485079981c65f0f26af765893a7482aee362fd051471be5288883aee6af77daac5f95617e7f20a5faed5a1eefb15b97aad120732ec8d56bec2ecde0caaf29d27050bb7b89382aac2acbb9989c9b526bf9889320aab0892e92f414de88ab52f0b08bacc81b0d3a3f44ba757a22efd2f4465fe3f451a5f19282798b8871e6169d8790b1ee85c2412f36af63622e4bd1684af616fd10f9990f466364ccc3464618c39ac3e169d559030a58b97acb06f4e94a7faec2bcf30b1fe3154624e17050afc85fe0ff62a8e3645e0640c2f49d296722f6129385afc87838c3d964452726e3614abf4144d5539cc3c24d7f0985aad2301))))
(br 93
(br 88
(br 132
(br 94
(k 8 14 0x50e07050be83bec17caa4acfb09144d4cc6ab0978790f40e0a46448a669b7db3c828b320e1e55c5c419564b841c3caf1ee20e1e6f33d220fa3ba44cf19e5f101488fb99a3c80c3c57cbe244955799e224913798e4e494afc1c3d95f49844a44de67c3cfe24c20df6cf09d24a9182933245f66f4d892d145527499bee33230651b949535352883a8f23b9068f678a9d3447da44d4a21bc8d5625c34a744de9a798c81e6ea2d93148d228f047c8d225d666cf7d8b34c4598652a66198a4c1245fa29470c75f33e93238295106598d744192688a474507949d341fc7b1dd2e558610c23d41cd61f0b)
(br 89
(k 7 11 0x10520b0321e41606cf06f8294312b118793526c37a7488a557f170de6786f33cbf9389328c3ac3451e92ad24a9d8c86f4d8938953f87d4dafe0e2863d9964aa03270c637a0267cd61f2313a254cf12a7f8294f4b94753c568fa4a9fc5268e8b9355269f335f895d74950834a92e4c8834ecd61f0b)
(k 8 13 0x3ed26d267c2ca69126792f1913f27f3567afc5b99efb2164ad3f67890d2483a3889498cf20d6f0528a2de8210b4b9d467974499462fd227d06f4bab451a769233c244c667c94b79a8af99e5bc1e43232062accf2ddf68b89724e4d9e44b9468524e4d96e9191c341363fc1df622243e6a63558fb5b89a96f0f14383aac318f6bf8b88797e968b724d03829ec5592d16f058bcc4030d0cbb2d318a3a9b2d81a5e161fc1fdf6184995fa0a9305f10d9ac3d0620e3da157e4b98c18d2e0f6972fe070b21e2a638c3e6a43e4e43e16ab21a244619689ba8e9fc0d2d82ade4695)))
(br 144
(k 8 12 0x2cd41495170499c57a0fa32cde7f599e42757a495662ce2f1926a499fe6789ecd5279184bbfccf202318e3235e91959a64156919f49a95d91a652a414972ac25c9b1433c9c683235ebdc2931713ab309d37b3e0a25a929a4994b89919e4da44a09369d5f8bd09737ab4599f43b9c42cca59d90567a2e33c52c5ce34320a67887a962e1f4cb2026598c7191c9c4148bafd2359a6cf228e495fe2f52d2762eb314932d5a5e92532c831c53acf133869455e90a15e6795737d1d0117b334ec8e3303)
(k 7 11 0x105569054a83ec3e030306383a1655a0a1ef411e50581a1e48c54c6f45d130f88af42ad053ed015e89a8679c437d457b198781e646829414142de0e67beea3290498de595992333d7a28ccf2cc37af6a31981a744892a5984accca3266869e448ccf2ddf645c6788f33d6efb4aa460624a1e596b322e3c89733d3a20ccb1e47f99e9d59c0e332d)))
(br 76
(br 132
(br 145
(k 8 11 0x10d15e538a7518615fa34252629e642ad25224f072ca51a0856d0c56c9e42236024050a08331c341fd7ead089144c60a27f61a34c29512a46483a33455f88d4654649c4194e4aa361e4141868abf28c939052fe1633cbf4149546c3e6243c8d8086326e42b321e0fe614a88d31462c3dee0fe5161f0598a021ac2f88d80bdc928931bcbe1bc8398c152218aa19849113a830c53093a9704ed864e8c88f1bc8397d0f629e642bd)
(k 8 12 0x40c40d9ebf20e484f745aac869566790724c30cab7ecc52a1227eb3d7afb1210615ea4d8617afb0973f92290c0e8f051866789ac85565f838c8493afc4868f05818c54cc9ab0c505339392b9ab3e1e30c8797e9ab3c998fe17e9348d1df6f9067c85064dc8382895558b3157335f84a9014cd070f12a41ccf90aac4a9662ce6619e8b81afe6a50d33202b3080acca1be57e4849182c0cdf170bf8184eafdf22fc1fc49c3e0a2757ef90ad308fb7ea544a91f43e0a4a4611069d5facc4a87f21e30a4e0abd988ad4c49ab3c568bf4ebe482af5221662ce1e870b387a548188d11b4b59afe030b))
(br 128
(k 8 13 0x65a74951fe85acc32d163681e51b3342c37927270c23cc653af93dc5f8a31197cc3c8ba16bf4ec0c27e8d314851b4a32a69fa464617e4693b3510b3dc37c153abd21611aab17e24e0a2ccf30b938af1e4414aa6291a9d91be61e1667c8da9bc2d190cf93836afcae9e45f9f29d85c3c368136bf329b6ba9e87b83cd757e6d2f5220debf28c5f91a6d2f53b2381ce48d86f24cc33fe0a0da1b60a26cc53cd74ae8c54baf64618c1c55e7b93b3531413a8dd562e0c53cc749d1338e8389e465ae9b646bf1f291891a757b19819351fc791667d15649cca829273c9b47c8465fe8b3893b45d8a9d07fa4697368c51c53abd87c84242cf43c45a3ebf8180af9aa352b0f0de106aa234679675581afe16067a366b0f2ac6794a1668b23afe2efd)
(k 8 14 0xe34121a9e98a829233151b3120a9e8e2254a3414bf308f24153d27b3914e4392a51a0a6198cb482a5a9c9190419bcff48c9a8d314c21052fe1646ce451a0a5f8bf2f8bf28d0541826a34c5539866214149a46bf38a742f67a5192322d7e1bd23828bd2b52911a5ecf42ca76722350b26c7117e82a2c1fe8d9e98e5a910af22d0a3c84d8c348cc638d0c792465a246629e55a232629e57a18c7f26c7157438af48c9794a6872d3683cb1495a46714ec844f46117e7110528c28e7a8d96a148c88320b0f28d1a38a768213a5ecf41c53a5692d17c968cb251c4dabf21642d262174991c15221e48ca863c9232d25a1d496ca4c53cab449c71464c53caf48790537867996ad25a714b95d2872d5f9b45f90620d8a20c45a5c498933fd16bf38a764303)))
(br 72
(br 124
(br 129
(k 7 12 0xff8fa173d0c64d8e32106125a4e97a6f9e90990c8c04a9748d96a944048337a767a2f450ce29d2b48b15b1790c3c33cb74a85bc3d2306f4e94b179ebec4681f729388fc870d7179689b25b0b10680a34950de4ec754999e714e89499e932a250d0745a1c8f9418b8abca646a19bd5abf1124955e19e4392623c9b20cde2924d9bd6e590de894e80df2767a468596f0928e9196e9512d8bd244ec955b05)
(k 8 13 0x2026d4349ea3429d179ec8499a16083319748d9e90b0a795d4d4312a448e2b3ccea32d0f222d2a22d178291722e4241491a668326645e469557af4458de1e50514e1bc9accd0bb3a0b2d44851d2cbf4141f73551a9682a26a2ad0b24492a4194e8090516482d443794e4b50541cc445e0a414ab0185891a5a9ca0d1a29c955b82ae5abf2472138a745fa464ad3348e1e52ca1a46bf416162dc63414872accf7d8ab0ab90c8cbf29648d7e82c2c438a31bcbf498bf5596e67bee52095a5aac379e4a096e919f6524a72561705448bf48c5599e2556e9989591c3c2fd05499564156e43d9efb07915695a589348c24c873b917435f841a24592560b0b4e816eab4aa432313148d0620e42157232dd2b0f10b2de96fb12a9194b50d47524a3a92a197c91a5487a3e838592311f277dc157b09))
(br 132
(br 94
(k 8 12 0x14108f85d2cf71ee4ac3ca434319f338b8469064a8f34b256f785c3c2dccf19f0ba58ab12f0b08d92b3deefb0ab107a09e696274629e44d849c1d1b9a9411e58a972ae4215a579e43c98a0de9b18c4d511504dec557a5c838af2b4f68d21e3783d8d6319f55e47aadef2316e2dc55d6d1216efb0735595345d070b989032ac2536949c2d2e16e7ba4c5bbec4188ba0d6f0b23e41a4b036794521662a8a9497c1ee172505595f534fe525258b1107b1b9f656e1f3128618c879bd8b212964ae8e51e929088310637a6c9d28ade4705)
(k 8 12 0x2dc17e0a7d20a8d0cf7d8cf5f890c8ccf82a7448646046cd59ef77d86796e91c94314b748cde4b97e0a1272333d7ead22e11a9a96f290bf28e52c591c343ec90c1d7e08981c156e3dd0755a1611283a42ab08344c145581cd5b433dafe2e4cd0520b0326681c859e8b21e5f8ad85845d7f29276462fc56c2d0e21a95a0a8b91785d1c839f641e2e85cd485c44a9887d0e5643e2e31a172355898a0e91aad6e95))
(k 7 10 0x91bdd0f0ff42d7e8293987a2c2751243cbf7ec5c243237b8a091a283233793342c31c8c955783ec8c8d86f91d4d573987af44e5ee908a52f52e48c48e733d4861e24c4d4938386f91a74678494da909be468587ea431b8ba957f03)))
(br 128
(k 7 11 0x3e4f713d87c0d090ab8ba06fd095879ee11753c3c23695878da7baadfabd216464ab8b9fa18684c8dee1bc618de84a347c947198187b1bc7fa4682af430c6f91c0c2c9055e92a504f31720a468f21e4ab20a6f2de4e21e3222e8340c8cb0c5590e37ccea241455234b79cbe61e9d)
(k 8 13 0x11f518ff413c95b2d13385a2e919f628e323ecc312a41c5e0a20e8ca0b4510f33106a3a0a74294a79f93d2550545865a8c8691aa52b4bda88610c34127a82d44ad0ab45c71528ac9c44688738a9682799683790e8c8a3468b742e0a25c53a34438f6379fe83969848291a20ca33910730ab624f314666611a5b9865a314b7146734120a2166f599054592a21c829bc55106c510628d4e8d0deb73086f30c558f69538d453b0f09585828a6146a564612b3342d562f488a1c3fa55f6156bd2b438aa29d17a1e55a50d074ea1c222c33890a30d0b29cb7308559c4b74ea561e24688a4efb09d30a230f518a343c7d862cae1f411171fe163154329625483a1c2ca2aab2387cc60b09)))))
(br 87
(br 129
(br 88
(k 8 13 0x9d21e5fc5c254835e8935fa0a13e2c89332d2a4957b2317e82d453a254869e44a9969196ca432e2e3c85e9ec32ea2a516e6597b2310620d96cf4ec6441d7a2f4cb4f96e2dccb2fc46596a58b8b718a18a3d9e5195e96e930bf2f4b7949322f4b74e8c53ca6c4650618b0f3cb2e4608bc3cf213b1941b2d9f211965e8bd484a33d8792d69d678cb0deb72f44198a28b0b659255ec8c4189f27596cf82808118eb6206cf074dc8d7e42cbf035906795eb14378bd85a6d2f09)
(br 80
(k 7 10 0x2741029d4dc0426e03171013e5363e47ec05670b12328c9083dca546f94e8919f2a380adc8593e0fd484a33dc6415a4ea6e42f98b87cc2c26e7b8c8ad7cc5d16c512a408813d880a32909ec4047ccb4f20f6f94ec2d660ada570f9ca5af94642ec8516cf)
(br 124
(k 7 13 0x628679e55b21023cfebf8599f0916e42cea2dc26e0e51afe2e22ec52de0a28c519191bcf30f083494f695c159e9d2021bc46c8d0b4e91923285a5c8ca16794981e64721036c260b0b659210cb90c644048cc84f30f6781b536930da4e97b0b5fa644990b20246a6e4624cb59c60a2340be2ea4d5a4d89b22ce226cde41c156e43c87c2c27b2d4861ecf65847d0191a6c17b074da4c3791649c2d7e91)
(k 8 14 0x415170b34e89b7bc8c82c2c949ee0de1fd030585b2c0e2cb4bb3c49d191c49b49a2e24c599262ccc24ea0616bf19e5ba2e8584daf47ba42c532c4d99652c65a372162a5e4624a2f9069342c49a5c859254dc8c24e4620d4d137238f841c8e16b706d4986d1bc835b885a4d2e20c6b42c9b1368dc8646c507149656358c5518524dec545820af496a72c541b3e0a0bd47cf74a53a62c8c379170b18a4da16935fa4433ca3484f76286b254f74a47bc257a18a84a8c4d85ea6e12f7468cb45c4ac2c85923659e61e084af537230de45c2c5e93685a4d7e093a326b91a169723248c1e5670b87b3c2667928c93a33219183cc85172721b642cf42e1ecb09cc9d194992142536137238b83a9b48b24c8493a7e97ab385afd3301))))
(br 123
(k 7 11 0x1626284bac57a24f211099a8994264ebf2428498a9f24226c4bcd431c9e1224b290f3210914d98b0958af646ab21a20a932ac9d5e8bd888414a9aac93097319260d63a98d5723488bf12e9312b0c63cd2646ab58af6130b0ab8486790d55a17094c90b33c67c14242cf4aaad62cb)
(k 8 14 0x14209987c5e031b21ecb059859a662f0f1328b8525354e6aa9959afe030b04b99e992c64613258c8d7e09f6299e58c8d9614b0d72791c04cf12a16f235e93e13f2393a744e9276789d5fa644cd2d24e62c8d3e266cb4a8628c54b87993c8d7ab1558c5162b7091c057a4053218b2325425d8abd58aac6791f08d91c0448d1acf4cacc404c522e7cb3d220409e62f0126691b3d320912759e811569558b2e1e1970f19705126bf0b35fa74314cb2fccf8b90532c41926bf7c90f156468f32311a2546b558933cd2c3d89d558f949afc419314a4632ae464c494c8cf949c157a911013c848df225d672f22e12b18e1f237c93159c15961e4598488c69749c157a45cf9116185f293102308bd0e420cc53a2748b9e44ec648d80acd7e9907b13a41536cf8b8cf09749cc7230f64ba4c246751f5222932325cf2ab5eac61709)))
(br 123
(br 81
(k 7 13 0x19626cc53f5872119e133030fb26e060639a91a9f0be679257d937034cc8d7e13f23095b3c9f91a458a1f655c8c4bdf70d0ab91c843149b91c0d8709084c8d8648c7f83153eaea650991afc91a0a274fd50b0e4213e6189da426130d092360cb35314d64da66460c390836a66132367afe07010a56599e1fec510982b3e06414265254050993aac157214c9f6414ab0979793552646fb84b153eb1)
(k 8 12 0x246315f661a7c20ebf4990714f23559f665986bd037c8cfb4d8935f99667933246fb32c65b3e5b0318a4d42f60f2731646414ab659862fccf24648d7e9b32e0721242628449cc26d22448a790c8d7a156bd658ab1572320a45894a2d4321083a47219493554c1eea7239c897246bf4c91f43c4fc8d12bd6180a137a6d7a13690a948f91f4da85872310745926484484de9b918a520e91a8586bf81c049aa1612541cd5f62ad8a19e91bed0b5f8b110f33e56ab65825d4e1c50155a64559172161923246fb1870511624ccf48afc26d0b5f8cb67ac6062ac48962fb08955861d0491136b17dcbc24c49c9df6618c333e0705049d244db3d630b21619e5f94152483c0cdeb14d82354e996190f09b27a4e254e69112ab155c8d7b09))
(k 7 13 0x618fb40d7e9d33c4361e04bcbd268896e52c35f681b1414f0f3ec90aad8646c24e1a8bbed035fa645b99614b1761852b2c995984cb3cc322e41adc265665bc3c23635a94cf8b88fb0c5994b1711f52cf29f8934d516cf4cafe07010fb20240513035b9173ed035f84ea54252fb4aa9d0161840e0243d1b53add66a1)))))))
(br 102
(br 124
(br 125
(br 88
(br 101
(k 8 13 0x409473ba4c9f843cfe460cb0997a2e4cc8f5589fcf42a957968832367f157fa8c24e7e48d17479217faec8691e40847c841c642486ae8accd56af25e5b92f2dc39c2c51c5e6e07397a4cb7868315354654349cfc792869e859d267785cb5fe09924cee42c85a649f432bf33143319094b4ee4cd1ea311599abd570f0b79b9372629b93fb0c8c9bc5d1f03087a9c23666af85820e7f211472d7f8a728681a3c9fa5a4b51aa38b9210a39da6f15122518910f296a36870f0968f26f4890f46ccd56c7)
(br 136
(k 8 12 0x4794663977510cfb2a7a5953d41cfcaf03fa3c47a8c47b1ea225ca319f659f994519766395e1fea331c67cfcca2ec7b1766393f519544fe4699abd1a15f231491c51f333cc54469374d94646431e32831374d87349937519943fe668a8a32b6932aa367e23c99c649ea162ae668aa355e18eab0baccd535598c26e9b2793da99cc3893d978bd3d91947a4c11f338ca0cf30f1365b8933f8999028d1e55e234bd5d81fd261370b33ce70f266499069708f4688f54902af08732a8e6e25f6f4dca799e979c423c3c9c666af11a38aec9ba5ea32ca4ae9e09f2f2932b15a4bce23dd4ce70f5598f09)
(br 131
(k 8 12 0x15a4caac28cbb9188d48e062de1e2128d18e87aacfa24eab0891e45b8ba91ba8ab4ca6c9b491322bd1e2648f5d9170c7232dcff133919feab5197c81a4287890d4c9d43666485231356796e9d12399c34c73fd76177210e70f073a1b1c7f9765548f14d5e25d8e1952b3fce7335582adff5106586840abd562adff33519c44359e4cc5792d47c0e4642c8f2ac5596e1533d4b55185c34c793871214978af9189d67d84c71565b84d9cc7f2bd9f530a94ea5a9fbfe4283)
(k 8 12 0xc6ab31c5594607337aad8f3706f33d3a7f84bccc67aeca30e70f5587f9334eaac7fa8d8e7110621e67a7441a3e06194833f9373fd4625a84d4c43e929d5d884a0450e4e45517819094561e8fa6adc43441c2d094845261221aa756ccd2e19f2104f558bd49ccd5e2665598c2dcb62aa3caf55e9313a84a5a2bd6e830cf4195620ca7379339a9fe25a84956464f353275260a19c4c555d6ca9a9d5a7387886c247fd444b61a2872d87927436133d093274ab8c893102ab25a8498e1a7fccd472f))))
(br 103
(k 8 14 0xbd21eab141484819991949abc87a2e90839c3c48aed562550d0de3da7485855c866a9905547199aac8390a055f0707387a6662862c3c479210459d4e3334caed5609342ccc909262168c9e6669957c44579220e6af408274e30f13b212546d0738794390a2491212814984b871102c539c3d5612624dfe4e88aa45567124226aab48931445214ca5576ad121409064545587115649a56568bc85760774eaec15396ac6ab4898c1dd564492d1393ba752216c9bc24236a6af40a4c2ee8650cc61553395e5dc852da9a0e1e12222d331704ca451626437a457622e0e9d24208945cc62e95a0606b7)
(br 91
(br 93
(k 7 11 0x4e4578a1c84de21d172f61e9d1215e890af4ca2b4a1af4de1c51a8f1238a8d3879074e642ff0869fe1206f8ba3e0627436a3c518daab93835a624ae233d1a641c2e1e27420d1e20c851b55634c33a0dff3d90a64969161179ecb48bd46a651c9954da6116a8c9d0f34e1a10a379173d22e17c6f93d4456c555611e7111a7707121e91d26866f4e888a2ea8c8469c3c91c55fe91)
(k 8 14 0x2461b270979461a88b4c1234d47c0c908d388869cbd179889cc8495a5e2762e31cc5124e5614455245d0354cd318d230f0839389d2ac4e89d3289cd4d5627440a64fe2049d45cb61575357a4c7f8894b6a68387843d22a725a878895eaa41272b87893939fe991324ac7793826a661e9d69c2c08f498ff434e42bd0391d84e250d399089598c8f8886d106819a67f28c4595e23c4e5a69d878419a69522c633f89518d474108f2b68648cff9cc851208633a4ca71fe7f08f27607471fe22cbaad488a322cd30a5cae9a5362eaf0ff5195a28caf9c8a3a6a24126459948d5483298ca6abd2a569fca0a922ac8d9ca75031508b2bc834d90d3fd464e86340c319fc2acc6a324e90a2d3224c91c5441c9c5593624d3a1568ba4d5f0f04d87f22d335590c0d02c5))
(br 85
(k 8 14 0x1fe97ab42065e2be6a919ff070cb63863b2e66a712324e2244457b2e66638932b499a47079384984ed0d8ead0af4983892a498e667106a792b4bce6793ac449992658c1e623331232d3ab2e1f0b1024989b8da99a055a0af87a4ca7889111c49314f99917878ff63a4597151334b8aca6a88ccd1649911087a4cc621e93aa9c54648487a4d9612f88ccd270f227509073499e499ac68498e8219c58cce4ae126388c3c4248b3190f4cc99a2eab214c8cb19683b1c22cafa0aaa1175583ccc31d5b1513383899a743ca2d5b2720e283631e5321e4136829d5692165c3d02c51fe4550b12a38d0d5a11e5fc8cff8387fa2f5143c3891b1588895091379c493a1e85863919ff391571c462c8491919ff0714f999331c445b1642109a18710be9549cad1787c4532bb)
(k 7 14 0x1a663c2c13a86a4e16af26287a0612324cc785d0491cc6128aa42a72ec988ff90a1642d233fd77070af4984867a995d88a87122c9399a3c9093d1ce1e9953c4447a16047cce2ad31a685c3d265d881a675122a99c6487c2c4b8f284a646392f48cc643d034ccde2130f49aa54ecb)))))
(br 129
(br 131
(k 7 12 0x4e95e3797a15361404cb4fccc18b31a2865ac45b9491974558976531716225abb47841996b19493a9918a5d9354a563091332f432d625da66465b93b28cbb2659f0f24680923132c522f014f822e814d92d45a744d89945b156e45c52e121c516810d6204a5a5ab7459355da659ebf1014793a08f4caed6ed3)
(br 101
(br 105
(k 6 8 0x4047f9030b13240abc06190a6552c510b5490142cff4faf44a89f489523fd2921e206ae891fe1bd1ebb4c89490fa6a44a3a524dd3f43e9aa912939a654eb7)
(br 130
(k 7 10 0x20440b1412923e6ec523512b713e53af406f5ba3d760e6424fe45d16b7628185374a56e7316e45d291e55e8185a643ca322133743d6e4dd2d099a2cac0f29fabca6162048f2ba23e9f619181bc79a28469bd8f3108f06f6390279a6cde2eb1)
(k 8 15 0x2828badcbd29e99a2eb12645494f4cd622bd3229e99ac62b61152244a95b845a7c91266a95e8b727cff0ca3998e479fe6f5885d9634716f290e70b1762c68e162794b616ff4c8a913e5487153af49f853a46822a45da462eb7063c2cde06347c8cb726e9fbfd4e3fc6f14e5782de8f1ce8a5b2442be8ec737d362eb10fe57857c2ce62bcbb3148b8feb1478bb31496c2ca2a5ab17fa651b1908fb08489366f063d34dea72661611f5948c812b2919028d046cc52d6383cc2e6e26e989e6866f8b8a745c1e67a997f84c4f26f42d23242ff5e8bd18a5da169910b4ca824b5318ba356f0f)))
(br 91
(br 166
(k 8 14 0x93a3e9f8bb479fe9ba9c989325451548d04988893882f94f29488389cc8f589735155127f3780c5c4895226d0b2a4b13e941244a9458459769383fd12bb8fdaca3a6f0b53848c7c67a2c7faec246529b941245ff0b4ca0c5d94e08f98a248aa06821632d26f318b88128a9ba2493a6e9f8a99689bc2e62a70e6232674b6165da65070f19e5d94e4c91229c53c5d62544244b15d9bc83478a72168922ec510945d1eb19bc144249149848a4e163153642c8097415a7319522265029312220532cf102c545afc4f90b489321528b4242565299499012131510fa2a6e7f9372bcff94c2d12129225064a8e2995d85d90f85a6495a162630b87aa48790f85a454ed3)
(k 8 13 0x25a7d2827f97685a643fcbd0ba912a51618a67a2cbb42d33191465d891266821744d94671122851165da662e848409334114598c5e1e8d2124c8b118a58a6c8923e6e28c81244992f88931484ac4849169d1268f388b12929d28e8f89d246169b1124e8812658a67a2c479494eaecde4dc4d9cc81116912c4315165d92943e169941c141099482eca62e814995331439a4d361748f838c7d329d0ad408813fd329322e4cb144e871489654cb3d1626432838a2d3a911262753622f4545a0616bf13e5487b22d12424a949894d248b4e83fd16934c845a128906f47a6576d3))
(k 6 10 0x8b9ff491d89b2ec9a26ca338ac44a43dbfd662626f5db3c8ba164985f4dd3e678bb117ad890a049d9da169f09d59848a7576cf37c144984ec7d15315168597628d0b2ed9ebf))))
(br 133
(br 101
(br 135
(br 85
(k 8 12 0x7d109889d48ba3434d8a99049a475b9686f69a444c612578264ef4396ac44e469c4552222732bc398ce9358975162538eb2d0be53b4d222bc358f6378853bb4d324d22e22238a4e1215e7d45c49c250245ca708549c256229c8b94e6714ed3489094b442b4c91abd326308d24e020de84a4ce224c49cf48d408379c43995e7d204428e6214ce9315e53a356229c8b88d53dd48b9234d46f99cb49a8de53b4d222122c65a73246af077408c538b4d3355071244b1be81dd45a1827cc462d050999c5d020aea72645884bcef3195c24a198e50ccf170e24c8714893118f33589bd26166a709524cde5398a4cd05fe4c429c999884fb0cf44089f411619e899a098cb089169acca0cae462b495126244ea58ccc498af589f49e8953a93d5349358c2458a646989e15d9ec8cc62c65659897d8d3363a9e2279)
(k 7 13 0x1371225494eff204235030508d399031711a4187714539cada6990f2698549130916ed39b888a64a77f84e612930f2a763af42f52622e3395e8d04f415172ccde499e4579265b8935ecdce60933c95f174250217a59a9c3ca5a997f89112246a9c29e76a18794258a14d2f4ee7915d5662e194511569a6f99a4d8eb1))
(k 8 11 0x4fac4bb2bcc70ff5d95e4cd8e8d14e09186cccc74fa5c88897d0517123336393322e1f48d99ac55eab2ae5d88109f99cdd2e4c471204a7a6f112462a488a6438b1438ac666af55824d63051260f2935891124cb140aad8f091765b9564cca72ec53adc53aad22252b706f55ccd521cc5056eff2ad320e227d4e44666a98a84c646ab1524c9574cd03291029993d445572f0252514cadcfe12aab25699578611064cc444a9125b89944552814fcde12d3))
(br 91
(br 105
(k 8 13 0x8b24c7f4550f0ff0903eabe828a87d87a7484a2a4e4952829ba027d13941d3a4fa2c4e69e97a9e8a2534114e2bd3b2710309ab89529c2f68229c7d9ca761e8924e1c4a6a53272730fa792f5344e69e97ca50f5386d112409570f84aa44be8209f428df2f538a6a7c37a74504df292ec4a53e37a9e4e1dc4e9567d16682a9e1e910a0d1512559450ee37a453a1bd764bc5390705204910989be8a20c7748d06521fc248ff410e24a4ff4194e91968ab0da3fcdc36881107373fca6120e72f25b3724e96a33531dc9b893282894092f4e8444d63b9349d55cae1e99)
(k 8 12 0x2462530949a3484a0c389021266d2475784aac91891d3d5684aec24cb38297e1028313a515020ca86a4c9d48afd162bc419394987f1069159c14548814c9664049913a9112659a0516bf2a68b87d54932264810a7a6a4516ab94841c14458da20c6f48aad7727054d06af4095350d3a4aca1c5c4090146d4ce64b49d2bca713a41503091fe2757e9913a2049d46c5d26122a74044e9522871729d2224ca9a0c4e526af4c93424d5233ca74888329c3b8935793439b1533555581ce2e84839a454f7509153856d53539ce5a1ce1283598ff2ac3794e48932a1a75770f))
(br 86
(k 8 13 0x55c9131cab98f091024892d425630f176639231024893e58ace4e137409ccbb01be8298a053a7facc2a69b94e734d91742566b1879e4274c793a2218f0918ea7588b12ed9e970254fe48acd9ebf19e5d818cbb91967570934589348d769193829d629725e4f9fe8b0a7379fe67aee6612225e37a466a45d335050288c9c8883989f99cdd03096393546424d233fcc6126671ccef4107749a47312829c8399bc95264f21153cd04ae83cd76873120b394e9315049d84a0498a6a9693114133ce6ca1fecf8a85055d97a87314ea4433ce691898a6e7348e86b1132267024652212b331f463a9c3a962993c87984c461eab)
(br 131
(k 6 8 0x2642760a55837aada64b4419670506f55b4d160e2ab1010de7155b4e6615f05102bf20a5fa46bb25a40a222ee46ab06f55b4d3327)
(k 8 17 0x1331235593349abc91857c14bf498a0a0a810918293953e8293131504f257c8d57271629b9024e9fe3fc38a744eac5264e41dd267f9cc4c4f2aa8c527a561d4c52c4c72355c3c999221cd4e5f895578933fc389069d5e93d1d438a745067a3aa54a71315390f38b1556d31226785da124261e9521e176a769a45560f333157234644dd57090fa26eab848848ceb353c3d6233caf18aab1a634d6621e699f41774193a2d569124648e4e11a578632ccc73ca9e1e48c9b8651e43ea355663c3e12b13d8bb1165797640afc15f41318b13c8950c645a0d235daac9b85db1556d317e13f376984ce826998c999a63a96279286bb55c24162793987f873589e5266987934cff5d895abcb11a6c5053e32a0d8cce6993412b4c69ea096363338512361229da65798c268bf3a84d1dc63589e45390650d2abb55c3d3311)))))
(br 135
(br 101
(br 85
(br 98
(k 7 10 0x1f449c5c34d1b3324648ca30f2938b88aa56af0de7999895a66919e54e0f29b23c50cc663a4e12b122e56c8b93991a4e12126919e44ad3647abc584e22ca6588c24408771bd261a4812ce6f47b4e66a90c625f434cc9e9584f5272b50d3348cf24bd1714649cad2311195a2f3384831c8c40cac18cde3bd6c2a4de3bccda699)
(k 8 14 0x1c5170de8ba440b74d6632b16e4dc8c98b4d221494dc8e2a11a9aa3269a4666a72c6339464d51729e562644da9d172bb3591917047cbede49c268650ca701569293a1c5e2a26c9326424d52429bc2649b234e65192254cb44ca224c52d16611b3d3998f11af888cbc88c5e8618e599bc1beeb118c9e49a83b9cd3644499262ac9c553090afa06568aabe66b1037cc5234b4d31a7331a631cde8ba4c699ad222466b222358af126d337ccc4995f175492d48c1e45d4ce93a1c5c5792d2bcfa1231937ccd62137234cc918c7464d399a454f01))
(k 8 14 0x13269a4c7faed011fe3f8ff808671e4d34250149aa491a664d9338c9234cd322769348c49ccd52a725a3387d29d1a2cc96b1cde10d999fcbb31cf2424a714e29a5eb1c79998c784a4e5e08d9f98c31a2a9993340d144d449b153d37c36462324da86598814364626cf621b23318398ce19e6e0df3363d0c2ecc7aca031928663b1526790af31946105a199d26414e619caf40822b4333a4e6e314b328c4f51549d0c5651149ccd8e8d8b86397a932560f293a1c5c59a569192b48cf2a712d2344198aa19e67a997fac48087d42462976990c65ea124c94142567234188ba4cb311716267498fe45d774302be2b17478bd265177fc8d1a1fe9915f988911449991a9d150ff91c05a6b7))
(br 105
(k 8 12 0x404bb153112644e62a80838c258a2141e4de712ecad8e24cd02c52460859ea5a214a99c4df2399c060e12215f333ec04bb0a30fa8f0e30954b14a788826a7a1b54e4aaec408a29b94e29ca99bc779987f88d8899c48d2f31871135026f20e1362277adb1532ab1524893210491558505326b1414265e434abafcc656424a714e911539589529e46995d8a92041bcab40d04a78a8ad83ba25769d2ac2746bad89348d567d29e02b7)
(br 93
(k 8 11 0xa19bd5a13b0983b3c53853a128d1be46b711115a6f222a75588394625a4e9bd5b33678a71118b9534454f235ba449695e18e8f2be2223c41a14679c42bd1a24c8f3cc44c215b430af4687b286269333884580a3cf3118b85bd0c436470711a4f4f2234715598f1184ac4679114996e7f91733c39adcff468933c831c44b712aa306d388b74aa4c4ad0d5610aab1e49d1069c92d1e44ad3e0e11a3ca3cab88cf416e9528657939506124f4b19698d571f9182766a62a4c8b895d7d1755d0c67a47071193c8254f31724d1e1e5fe1c4632869514e54d064ac24af55c466699)
(br 89
(k 7 11 0x13310b09839090f6798884e9366f56ac44cd62808854242c5365499e220794da74319494dac55aab14145e2a45d623fe020b18699d4e8493a24433a4c9d0e633a9d56b704896254aae2213a7fb3c4daad5a223174256e3fcab28c0f69d6788ba12b155ab4be15aab1178aadc998b74462ecf4a855c4455add4f2b)
(k 8 13 0xb72f4ad16e9116ea916e1412bc9ab79e8ea99122548912a622505175b95b150b7409524c840c24b09f41356e54a663e41e669d04ecf51527a8aa456ea71175793a5e8bd4888f28d520a93593a7d08549a23172a6a75bc044d91a5e952264a745d09318add74a742421c5f3e8634c94956cce5e0638fa645497a17aaf31ccc54d4931a3f09838790f21c57a1f46507d29e92a29e4c7270753197a424ca9b0718488f28cfa4caa49e9330bf17a29454ca1218d4e8d88ac428c79107444faaf08528eb709318ad09d56d040e6b72b53a18c8f2dd5e7d223174091742484a3c55612a354817ed6a309340a5caaaa44e446cc541ad8e64b953092d69d102525624bc81a084698c73989e532c5)))))
(br 131
(k 8 13 0x1569541445d09558ff26a7faae66bb0b155a0acb11751862962cb117266b6ab5785898a25d3a274554e2b10e2c557aae6645c5f8af55a65761014fccc578b131532404378ad264a34fa74ab97aaf99aac21a5598d32bb9385ea7428d294bac4cb26249e520f27199899146a5a66cb2b62a44b98e6671628972b68fabc50e528fa8c27d464b84fd5cbd57ccd62ab0bd4c9295892b18c31ac556bb84c8c23c84932bb071378871ecbb4ca764632cb31329d2edfe1170124284896c8c4ea527fc8532bb5b842932484e33314f9086b22e4e15f233fe670107132e6611148e02659113fc9788ba9a426f38ccc65848eab3338c255242488ccc97c8532c50ff4452347895222256468f4caed56d3)
(k 7 11 0x1178aa66a318e28c55ab666b304cc8d6e4cd1988aec2ed018c8c7558bb166c728c2c58f430a945a0c2dcbd2c51a14e8d5dc8c28717a59514b4a0a5b4363aae2acb1564c9965b880adc32e52998ca2217662932cb0bb99c464209f5e8ab038c8516bd54b2c103233eadc32d665d9560ab22e96815bd04558ab51cce2ad3))))))
(br 88
(br 136
(br 89
(k 8 13 0x93933196c784c2c1e50985bdc1e53393899a4f292ae12129868cf27267090a986c6e162353f0cf55d25ef2318e9f9294964e848a745c8ba7f492de362132314f1b7bc144cc244978698ea710625c4bcfd4eff8d84885264b294d97655c8c419359292f4cd4f0b106998ab1ed4f1b053aad2218432a9d1acb7bc641367d828ff2671b3dd1a1430b27eb70fe46d6f493490b2673f0ab31cbb85bdc999754fd4f1b8c91b1264fd1acb08d9f88d8dadd5223225c8da8463a36a785d75491361374937842e36bd539ec4cd0b92833d333dd568da6e92ad1562ad1a2ac97a56ff0cac749b2cf21469b4ac1cd1a3c9430b24655d5b858ad2144d9522161667a9aac32e16c7135468a9a47494d9525b93585c6e130f)
(br 125
(br 99
(k 7 11 0x4ce1e51aac65c2c2a48d659174786291b492a54715176479063fd46152911ee20ca32a62a848af3fe668d55c1c399065390f46cf720d22478ff29d467b156073a18f70f85814d573322a732928c952a310e58d433da0dfe97)
(k 8 15 0x1761ed4624c99b3d2f3f1e44c99eaf03eb3e66f746c8d90f46e2e27e454cf8789b28e3717a4a128113625e9fa9cf61267911e24cab2f853d4d1542cf61329b679ce1e0e6a706f1ec8f488a1949246467b33ce69b0f61ec31a3d22122879ece6ab07b4891510fa99ece6937b84da3c7f91f070ff4c848cf2714797c27e834c87b9c49b47b3d761567b0493da6c54e1e931ee267192863de4654e66795587949a3c678f61e526995790f4fc21f2b848f29fcdd0d106a1c6c2ae121354ad57094682049b094d897d450f25e91bdd338ca3c8c90d8591a994baf49f96e5187111b3dcc6b522e6547823d361bc8f55bdc5b88f55abc9fa8e0e08f7b845d1e6557a4c12f57e668f57aac115a1a66ab24e1e23d5e24dee9fb2c455fe9fa8cbe12655a6428e979ff330df2355a3c0ab5190a2a8d8939fa8d2ea9))
(br 133
(k 8 14 0x10926e499962bd573349c9484ce134155839956f78ccd446a1e25e324253349c2ad2f0f95aa41ee87a4c53aac939ee3dc7d2a6a79196b290e6558ab87a371905dcdd420af248f35755857d4d6a54e1f093d8679cc3fd2e930738787ba9a56bb4c9191eeab07ba9ad42acbe2acf70f65af433d313c9515a82be8aa94a6462b33129f19031aad2e152aba7854a5c995780b6792d6b254aad3f238d8cf19f410cf9bad4a2a664cd9f197bc341e55a22b4354c318f34110a4647956cccde11a7b25e121c56a25d4e0deab26684a5c1e4712152ea15d829d5629d6a9115653a359625c879ed26c7)
(br 101
(k 7 13 0xb505588325e8bc9d26795ec3c45c27a84d0c84ccd7a8aaac2a64aff878498a955af6465f22a3fd052d47f96ac71055e90563cedee0bb49849977171773b48e8a50d2355af40f2939d83ca1293a1b1e1e7b16e558c728d0f18ef729293a1f2b8293343c2ad7a4fc9e4707)
(k 8 14 0x1ec9f16ab721e14ea914e4cc15194ba2aff2122f4a918a54c855e13e1c57aaf998af2429f2a484a66bd938939e509143293273ca12bd08f28c992f92ea98789398a54847ad499bd93c2bcf64ed7b4798c18e32245366289954a7c5aa125048c98ab5424f7537b90543c1195ec3cf74d2123dcc515097053d25ee7b5ec8e36ab043c915591b4192346d427b1158787b25e3612f0f9983795f2d46f3ca130f2a69fbdc524f284a0f1791a3c3fe1e22e7f99f0f99841c3c978d92743447a370f0e621d3f47bde46995e89320eab20f170e220d1a8cbfd8ebb)))))
(br 133
(br 132
(k 8 12 0x4ce6a9f40c10653cd61eb313e274ab5485d1f4a1143292757a2ac87a524e92355aa449af65e16a9f156a90b543d76bd8da644d83d99f0f558cf206061fc3f93339a84972469a93599aad3e25c7f24b0f0972ae6a92ccd66135a1a5c9a82fa7d024d52eab156509354bacd8ead11a4196a1270f2d503408b54f8935483f87387a3487a0d66b71364e84d9270f40d021024e96c4d64614f91cd666af26a409fd3e45481c8d2909f247574192355cd4878b722e9b5a91755d355213e43d267909d4f84fc8cfe2761e831234dad42f93e26c9387aad7a0fe83266ab06755899aac834ec3d6614d54a6a6f1669d0de55a7c3788297aa69e61e25eb355a4d8ecb)
(br 148
(br 101
(k 8 12 0x4d47ba670d0912764a27c6f998ff4cc0c44a2a3fd7a152af3fe0624c44a9d8e3dd034ccbb1434ce067f2bec759831a56af236bd2cc578a2c95417fc0e468d04ca766a86a362cdee27caf24a7f8188d24a931266f63c140b37fcd5178d9331267faf4a9145505feb37b84c93f3543493a6717578b316693a2b412368ac948dc5c86ab29accd8eab18e5e9522041f58e819bd232dc81bfd2243491af437aa5362a4bd4bcaf1534d449314345596ea92f532b5)
(k 8 12 0x1171ee2f4f791c944190d24ebd91ad486854a1aab838495573515695aa425c91a8526bd435ee1331369155cd455aa49a9fe91af6362ae9b2ec4f9fe7b33c29cde41a471b81a648687f266731257ba66931178d9ee4d666ab4f891a7ccf03fc953ea181846d57174cc246362860620b2b4d5ee99c956625c509254bacc379fe869339a9254cd02ab63ab42ce368689f0fe48acca9818a92cc5995220492aa647034690d236b314e13e592064b038290d2ec0e6489329f4dc0d6ab7))
(br 140
(br 101
(k 8 12 0x46d0311b5e8631e6067314e5793e206a727caf37926c70ab8787381844abc9340d0f639ec99a5e4d55227438aac4eaf61e2a497c34bd8d8548f6730794ca76060af27e074711b3514d4d5221534d4d51229d1a6f21e9363cc45e93e085244794f94d549944fa749aa82ff81c8c5e893638a72d49dbec3c95f33868999d450dfea7a1c86d049b947638b726e6f54d343fd06bd81c542361e25ec73dc8bc3d562ac428c7469bc8211a37c0c234c21e54e24c8d37c3ebe4950627455bdc569e42ad3a22e439e4abae953591568bcd666b3)
(k 7 11 0x4340fb2386a7c4ccc64d6625db1c31eba9aa1ab309d3fd7a4d491aa4a293a7faf5ee1e43d93a7fc8ccf818a92f50d12e3fd7b0f97848d56a92f45a9221524da7e470d0f25dc0e3699067c9576868731257ba669321a495ee99aad3e4cc4894daea6b25598970f248cc5152368aa9abb0bb1e64ab363ab41225ac6d3e24d525ac8693abb8181cc53a0d231b11b53c3d66b7))
(k 7 10 0xcb43cacc6c54976499662d60e41482c9c20aa69e52644c3d96c720a224a90f2b31263d8c7448ab2b27927566cb878a916a20453ace1f598dc5c48d0f2d6b2548a911254c3cb55b9254b48d91b5ac8c54879408a6a258e4ec3d9703))))
(br 127
(br 140
(k 8 13 0x1153dc24aa38a9ee2b52f29c2adef2595acc4564628d8e25c8ac8ca359aec92a1e18f258abec20cb55b91533d4620cad598b73dc0834fcfe522edee7b0a33d9771508f5db3c1fcbb509493c8835b82b9fca8854c8e528d2765da0d46b392c0c43c833ee5e2d499a189f14e29d1a5a9f63ed06c73d8ab97a1ad5303918bb06fa1c3c9fa2e45e8e45c95a872594c0c2ae56a1842a4b2b53bdd6629c51ad45994663c946390f92a7f4316a4f9665dc8c4fd525e851ced8efb14e2f56a5642a66f292f64b038ab2c638b50e6fb20d962f57641431e0b0113e639532951894a4aa31494192951b1c4fd0665af45393b4a56a1bc94a768392c0e2a202a3097558714957629d964caf45599627f1524a4c94f2951aa64611f15d6e8308d5b9462937542a9c5196e4693b0b728d1a2a4a32dd072930c95671b)
(br 128
(k 7 10 0xc527cbd146a90a951841c3d6eb316ebb17a639174691731d8a2468f5497618a9f08ad252962b1c4684b91b23539234fc8b94b9fca56aa95192510a51c5ca90a721f1746add671b22a2d50590851aa497ac2b325a2a64b43879152dcc525296a1ea90b782ace3628c62a369f1765196e43cfeb310f1fe86bd0a38d96122f2587aa646cb)
(br 148
(k 8 14 0x152a3152f7092a8cf791acc31c48d1abd8a9238396ebb15a1ecb501ed02a346952204b55bc8c51851acc7b3f8595bc164b031066388f264bd31d5631d4648c8294391a8d661179183e907234caac292a1c565a1847d2d49911a5ac9423692a7a9d4391a8d5245454ad5051532309098e8b97e0e45e2a2429f08b97d32a991aad8a2a48ba4a53acc59c144092354976b55bc6c548bd24ab3147178d8a4ab7175041fd6654c9606236b305ba0e370723681c8e0a41d1531c598a7638c762833c8d531b166f7558811ee3faf4c723631d3f4191b5191b91aa42a4c58a8f644c0d6acb)
(k 8 11 0x4bc6ccb176658c77dc1c4192e2f483b1df6891465d9564b8bb5ea6431cb35d8c77d891aec525022ed8efb838fb20e28d6a41cc77dd45967f132639f683844932a315b4caae364fc8289d90ec77d96a8913e9965b142cd965d9258184cc1636146817d89f08151a244fa656ab704ca5c48d3f8dad54625cb75984cd461473383c8c4c92347c6d5613f4ba644cd568f2dc4564a0ab99cb44395751839334d5238d8b524a939fa8df626459a46ab20e8a8832c292a4e7efb16e5593f28d124551e4cad596a9))))
(br 130
(br 129
(br 103
(k 6 7 0xb308f37aecfb2928c8b594a9ab705dd4e122dca31ee8f8c8bb23c1f66a2971f40a8c488915990216b3f2cade5325)
(k 8 15 0x1574fc644cca40f2488e6994fc6c24b2942536b7119a3a52cb0bbada8e0af65a37474c89311e9f93eb713e27e57d356e13f231225acfe361fca88c73ca3c9d07f31cf29f24631e9aaf65d1c24d3e24a9f91bde3227d2349491b2c658cb16f47408a6d1cf756ccb4fcdcc72a25254d4fe8f1b849091094fb2d2504fa0e36929094956f3f0478ff5f296af2a6a4a7c3e9260b29b5e83fa6cb7408af3f92c8e527b13e20c40cdc3796a26507292134d5b851a7c9fadc7bc8c5a94f2913e2bc9f91c842049f4d9215d92323eb727d47098d86f204a3a532311e408ad26652b728e1fca3948f29f65a243793e27c9192394c95461363f93e37d248b93e49929918df255692307fa3a7d9623f1942437a125391f92ca56eb3))
(k 8 14 0xcf31def252dc5ba530712584894c95ee4960eb309f5189957853d3f2993909212bd8790931519213352324a60ebd7b849d01425197ba3c94a2e4a64a48533075d8bb49c808ab84c3c9489fca492a930956bdd672302f69e92c8e5216eb50156994fa8cafa7a2f23908c71125e846aac9d5998f018782d6a67741c83af453526c714e235564bd0f49acdeecb1194269a17abb28d12286ab28d2e405294244c894a32f755996bd2329f919175245ba460974fde68e990b545e930116a658c5106b75192332c2349b5a93592aad7a26aab63ca60e16f494045b94e26ac728cb792ca49a89f91c650959c6c41dee8d8b725e9390909408cb091a3e4a65bdc51e471b07b99f5719e91ad64a07346e46b54c9970919f215e8c50cb46e8f194258efb))
(br 103
(k 8 12 0x56bdc56a4a5bc3c92a0e41e2ebb0ad496127b9290a331a57098384855f078b83161357135ab89990abc406122149957c9c8382dc266af74f880a128f10d4c92111a86c251f075d892c2484ab480a12b723284bdc2ae02267273de524ac8693abb0a15195a9b0ceab84c1d67230b757a1215e818b90909b849218ba5e9909b57977075ebec16f19a2892c64a1102b551892cb437c650f5d8a9a3df60fb2ee121665da745ea3e33251767d840bed0d84a0307918ad11ab709a9ae4a14e52e2e92adc494d6213070b6424d72540c8d1a48c92a054226420d6e57cb792a056aa302ea0c424b526a93a6507238396e16a7bc640d68d5197b2392aee5303)
(k 8 13 0x91aecb30a12d48d3d84ea842be46b54d8b54648cc3c8ca53235d967030bb2be42fb21e4245aca6467d90f3ec4d8f64252937c8d76559671b1293da5e8d9230e6a1246b54bc5ac6d36237217d87b21e09b84a526f91c6d76992065987f12980a3484a9a29a929ec9994ad4b310d84a428d8a1234f6bb15eab9181c55e9b2edf70720648c6f8c95614d2051548caf9327b47810d528f29c9b37c0d6a40c81a3663977217d8730e6a72469b2cc4253648d4e5d9ec98a2a0e731998792a5099188d59aac0f3338c8811527984a4e1ecb))))))
(br 103
(br 128
(k 7 11 0x24e2061e20e8d5dc5c1ee83a851e424af2456ebd084a6d293fc7baae0e10993ca4ff5184a5360cf0f55a456eb3084c3d6e112b716a817e8938892061eb72524a57a43cab40bf62f0b0b73f5021425a97e91a3d7a3f42d56e29cb57eaf45b859518fd2dd7a9117e296fd28d6a811765188b12346aec7b83a865303)
(br 132
(k 8 12 0x16a8122c9995e4851193a7cbd05bd05174097b0f21a5ebdc95a4622283ccc2de8241d1b235eaec8689b2dcfd5e8ab2d416f3d9baf622fb2468884697e9b20cbb26250622ab9a89796eab2043f556738b89d1368148c539cc889232dc81a9a0d7b0b0a7948e2216b54087d9065dc8c5f8b52dcbb41ca60e2742fcbb4ec2c5f8815aca64b0317a20ebd08156a2241d0f9294eb39589f11ebd13a1354da055a2528d20546b39191108f92a0e26e22bd7d8559773545c91902bd0ab4f83f8a5ca64a8159ab4558ab9a87b5e967118584093b351514788123c40a8d3b0521642e6a26b3f8285dcd50b91ca491a6a28cbb4948394c1e06a1)
(br 136
(k 8 13 0x45c0a73dc3dfe1ef292ae46b30ff43cf621f2b10745c843890f49d2b173497abb17624e1e7b8af2ed0f8b88b15e810fe4588b5d9a64222a7126d195ebec4d8f72bd565d87b5e90f252f75993726f2743e570b117879ee4f93f07387a831721a9fa2e3dd17a0c8c2ae1f2b2320b57ecccf7a0a2cbd5d8bf08b5da845097e1fa8b14199abcf755a7c87cac45a665152991822d7683252a0ccdfa03894d57331765aa0def0d8588f11e8b2bca18af2d4fe285361425aa045aa2d8b3f0738b95e4d5439f97a5049745aec42d16243638b893243435789ba2c5a9cc57a4c839f85a9568b2f41e52e5d8559272f5792f0a25fd5caf25eb545c3666fd1261e4b53988315e5da4c5d8f25a9cd2a20c933fc97a16735ec3c9f83c96a146333386bddf699)
(k 7 11 0x25244aecb39ac0c5993581a8cad1233ee422b44ae4ab37b84fd517f93a4a546544bf0f746aed1f2581c144f82b5fe0dabb176ad94c96069907fc550f24641526f77d84ea4cb32ec949128b81881ca532bd))))
(br 94
(br 136
(br 76
(br 93
(k 7 13 0x10f48c4fe468db4c34c69c1d6e18c3987346e7a94cfd2b9187313d4a4e7238b93334d0725dfe8d08f4367b4116e11e8dc3c46cc22de7afb21e235f61433d69bfcda27b0f3d91f43c2dca290869a3c4d851a19a71b8787323cd37bcf4939a72991d4c7d9a6879fe236879cd0d41d233087fc3d0921e91c6e7a14299cc495a5c8dc642d4a1a9a572312b50b4e530b)
(k 8 12 0x48ea6949fed33ec48c97cce1e2bc9704d9ec8d8d8cb1ce1f3d7da9c26c7b978630f73f91811ea797cfc23e7ea9c8d2624c3d92ea71feb56589488f919ec3594226a5c8392f3d8438f73f91a6ca99fe5ab2c26cc29f69bdc4cc24d2ef786869a5dfe2133349d1b2370f11ba9b4d0721aa2c8cc22673726ed307334c799b88109340c8ea67fc3c91bdc136a791c6e7a127273dc4ad2f33237191ee65850c9cf749c8ca987fa3227ebecb3b9534189f2fc9350b4e530b))
(br 84
(k 8 13 0x3dc3588d4984249347d4def231268a92e29e1e41c5a8eaab21e933887522c938a74261e935bc2c0934c5239ea2a8f116b753823d368711aab22a48d1547a4dee0eb3145483a2a7109387ade16fb0ab858ff3dc849157da4d1e3ed0916b012127da4d6ed312343c1e48d879f6938a8d313345d3f46c3e0212e1e52646c3c43c49cce5e46bed4e4ecab3fc3ed2683d4c5590f34c36bed1549cbdee0eaab14e8d0fe1566d87a6c7b919639090ce39cd45754d36b1e1e0bf333ec87c25a69323263884a0c999f5a69f0ea3ed0920ca723287b1c6399526424d34fa5e16cb)
(br 80
(k 8 12 0xb3539771b1ee7fb4c27f2f7ba2afb1157d8b3538a79c8a734e5212e5993769ca46184c2c8a90b34e728c855aee0e7111548d4e2468abdc8aa9df61f6936988aaad1713f45d2637c8c1f69336822a4c6f91d4c418e21ef3734c37a2f231ef1914f3936a35768f05fca5a62472946d663dc4a494bdd0f59c2c5aa12101a9c8e1e838794252985b4cfe0f24dd29849537b8794261f0b1091e5eefb1533ca124dd53879098591527ef77db4d260732adef2321e43d671b1357ba3624cf22acf746d0f84c2c43cf73c8fd42e12fb5384a6132334c11f3f91bdc1ccff0b1ee699018d8b28c93d22f153c86184c3d767b)
(k 7 11 0x919fe85aec948f28cb2cd312634cf64661646cbb5ba6c49a2e85822f1b5f90f4bda69b3d99646d0f34d6eb3166658ff69a7c46cf734cd6499532357622cb511693123a9aec599c8d322e458f73ea35051337ba36699535dad6523c834e1e7ba374d1eea9a2eb31537bc8e32ab))))
(br 128
(br 133
(k 8 12 0x18e811422eab545d032916a63a2454855d4e727112398a5241454d4e731b0b35a97e699094a459a9d422128d916a134d124e434d127ba39291170f75384a843392ea92068b90f638d394a252622c4d90959c3c49a2e45a12ab212d31564e4a087fa5ca566b540bf44f92e8795345d5654d6a69881c8cb5206d394891c0c87c5e3221f0921e29c9f8d9394ea3497236639feb51094fb4d1212624d124bc3c3f84ea7e072303ec95094fb4d52cb1196985aca64e4a5198d88c9ec92ace1e49d1b43e2e2745720c41ca60640c84b4c69c1d5240c7f3f48baa70f1098790f81a0c87891c6d0fa991f43caf81ad44591f5a8b58185493f5384b4d12b7)
(br 127
(k 8 10 0x449531b2ec5489ca85764e556d30a98d88dc648391b44a357627ca115635aa49995390c1c1be66464a12a64a5ac6da68f1562257648c46a445590643c41a3512bb082a328b48ace36177232472120e59c6c54e0ea913e4591b5aa25a6b711b91a1e4952123690ca5a68c838a730511b53a2e29e1e8d25e166a9c6d239cad44fb4d124852906d29a898dc644492f3990649c3c538a724e1f2324690921458895a87d1b4469646f92b4d52cb)
(k 8 14 0x22507054aad6e0a184aee0f230898796a23d424a43f61294a8406b33c8e0ea9558fd2dd671b09b5a91a24c98aec4a49d3d8da9b5089b24d522b291a841b536bf091a6d1226d52b58d89b08fb4a3411e9b94ad41c53654c7122d52bf8395911259c64aca820ae46a251e224f6b52fc0f7378c8b326689a089f9ec3dd3652a17e884a374d2a49112215e897ec6429a7ea25370f07b449760af46cf6894dad446e522a70754afd6f031521233f9493a1524ec0d1b91854c6e1e2522471b3890f1bdfa892364cdfaa720640e522356ea95a90f21ea955b2c5b8af3dc92a744e9eeab252bb8392343cb709caaea624e90c8e5254cb744c1da634c448a12457669c8c24a9b948bb247279c847ca4891539ca52ab69c1c2724fe53075d88d21eb334d12b78d84fc9cf743c47a1e9793e43d2f14f232dc9f9cc6d9705)))
(br 132
(br 133
(k 8 12 0x5590218f0f49cc420d231a641a250217e7f43c44ad44988d54d06fd98adc13a8309d4f8ea970c7104f29318e9c90f7ea266248c891fa5aa5d02cb0d344859a25021a72918420e6e25e834dda6899a8a7045d066e892624c6826112b45d539b9a729498ab46c27cd39ba3689236610b38b92624d3e5f93569ca4f6a112e918932dd1248e521975b1764187f43d97234e8832fcb50b74bccb44b4c20d6f1b27a46cc234cb5948511846d449cc65891d966612e29cf2cb14e41aee1e9d9881b52f49cf48909f2fcd39aa461b5334bc5f92b54da6fd49ca45382bc3d771b5085f8634b89525e8969887cc5235bd041fd0f98c144a88332d12b505f92f69ca52644a850299)
(k 7 9 0x3ed03094c8d771b091c863646c92a37038f88d9969f0d3929972306d98a46b794869cbc50c8dee990ab5b9fa3f59629c2ed2b073f54226c53d350746c43cf25ab2c7e88d43c5bad66246cb59090750aed3317))
(k 8 14 0x216834dc819f68b846aecab3ecb37fa16a7024e7e91ca60648dee4a62e0a78dca44ba4659bdc8dc55fe85c943ddfe3fc29e6291c6e1612385bdd031760db8153c6e529917607ba3c0cfb5388945481ca526207151a68909969a069308d81a9ca9aedfefd045adc4a512fd8189d4a59648c92a0e29ca12fdfa1157ea0e5727d363f5270322afb063a36a73786f0dea75a89d55b2e4248c3f45bc5517033ec454558d6f79288dc7d155b8f74cb4c11653a25ee4bc97d841fd6a20d167da462acb1162848c97e23cb78aa2dfa8d9562a691c6c29c998da0f33455f60fb4e9268f20e1a52e49a643ed258a8898fadda654c44ad46996b291f64be3222d6a24da71565c85fe4c5234548ac9491c6c46e4640c718a8834e44594e7dae2712369998adc91a2a40d1525ea23ec991137f45d222e3392e27125243d3a9998b2e16a9))))
(br 91
(br 84
(k 8 14 0x1214042d48d6594629c9914e29d4629d6629e468d08d59afc29d46b50ea2653aab8d8bf102b508da9d228d81856a4a8b2429909990ad5a72920645e7a3aa320d3598abd548d91a04236992892526459956fd46cc440d0f46e620cb34e068790f8dcc533199a8b3080afd668b2325f9562ce2f1b1232568ba4d1a2648140556af1322cd3113255e122cc7fa3e9392c8d1a1093fb2d6a1d48126445cfeb35fc0c53a4a06d81cc5322d612494449023aa6f4d80b4e530b21e27e84c3c4061eab9188bacc48d6a46845d1b0f59a9e36465230b346849944b527e8d8a84fd1ab380c3d9622a23f254261e930b291b3f11b3d454da59a9da611b1b34d231fe47a1e8d9a645d1b157d9150937dbf48a92691c9c41a32919671b1064987311a9310949aae5607346c25670f153878931d4992690994b4e1711)
(k 8 13 0x879239fa168b8918b569c8453a428bc6c8d869a06070b94846e7f0f14953b4c87a461670f8dc5e221478dc1c69a7c8da331721e858a722d4914e92c85a64951724294a92a78dace0a21e8da34d30818788112a34cb540ca6070b0d37f8d34f92714f0f14f1b21642d0fa091b53b4d6649d0f13f1b8bc151301089121506528fc8c62a3e32c65a04539b6533181a0e2828296a810699fcb543e821a6819594120aa096a8181c8c69869d4cab4a65624c8da1e738b94317e4197c4197e69a565111a5f9a66d0de398952051236ad60731858af17651c9c4fc251b11b5dbec69851c6cfb34d4e2a687ad487a36fb34c87a2e8d5d8b5464fb43cd3859b48590f47d29087d05562568bd956a45d1abb23643e570b4a92746c39b4d3f2312743d8a12bb2a16b521e84a347d9a68b5dc1e2299))
(br 130
(k 8 12 0x196f713b69a170f16a1a54f1b0b3314d37f862c6c26cc55ac8c45b4e0f2123220f534d859d750785b1c2ce1e11a2cd3662d26371742442e6295843e17318ba4220ebb0fb46e1af72367b87325d0246c8dc5c34e0f2145891a5c69ad4a34fb162299080b160e29c83a748dc04404f691a0ebb21290a1e4650951b162e15e14e8bc6d093691b90b153e1f6a317c28c62d4d0b80c1d8e4a5011ee84a024955a83a74236323dc8c91b1b88a9d66a1)
(k 8 12 0x274f7314628fd2b4eb292343152e09f8dca6462529d12d998738d94669b14bb83a64196915051a2a5170a78dcd542062aa5298d8a97bc8d3319035c3d968b854c6c46d96b31692451a235531711b41da72194c044658e69846636c74b846c5cc78aa0e3dc8d90b3f4f30f2371934d662cc1358cc6d66a70f734d3e4a50763b148387b20e699a6424d4839518ba352a1a48d41d8ebb5085a9666923459bdc20f0b38946659d4930d39989f41c40a5cfa25df626669a3c4f9a56ac55489591690aec17654cae170f46cf734c16aa92362832169a7d8a9741d3311)))))))
(br 94
(br 84
(br 124
(br 105
(br 101
(k 8 11 0x41c9da470f3fc9184d91e997fb149189da0c4ca3c8b7faec81a160c746c55fe1570740c5591f2318ea58a79f74b9b81bd1e9991bfe4212645b1462a2aff212038d2e429362bec24cc730889196130b979ac0da938a90b43c979c6a242c42d2691c2422c99629764e5270f98828a8997c2487aec23e5e7da1e7fc56222ac9cbfc558997fb140de8f22dfebb129978949be0e48e1e18a94a652508f4fc67b08de4bd0726696fb7fa4e4279)
(br 91
(k 7 11 0x3ec7da243ed1248d1ebb1f62853a3fd0343d093ed260c26d40d092130f8593f2060e3477da3cff1f654d2b48cde84c3d768705164b4b858a2cbdf624b0b222fb8a81451147bec46c2e124a4a7c044c899a5bfc979159bbee426b21610e4cc2c1c51e43bec809073887185a2d3abf)
(br 76
(k 7 11 0x2470742d0323221d769112383a16516064bcbb316122172f87cc49e88f5d8872168495b28b0b87afd8b1110f4390f5fc0449849cbc4dd8b117d901878556521bcaf0f28fa3a4c4eb0c49824ce29d0cb013593623d77238384d9f7070614190720f3338a7411e49d2c8b26e0f0114b26cfb978fb26e0ec51074d88719d074192344499a772547aedff21)
(k 8 12 0xff30cab06f93a1e9308b559272f1334061e8718a80a16bf1236198e53cc35593f7fa8e155a9b14c706f24ea697a469d04d93d3a21d8a92bfe6629e5b54f30b0c499fefb94843ea6a3a4c1ad572316999bfe032113a3fd7662a1611294c84949c6da21cbf054e674b7f87d91c86021febb42c2ec9ec2d0611245bfc35c2e6e80ccc4f4bb8793d28aa897e2267b3785c249b863a128785838c552611238a1d76fb889033fd0b07dc64da3ec8d1f6713593d213291f69cc54f29311648cde24d238389f0e26f22a90a4df6038a033b909bdfe17e711274b31e169d06f3c837bfe4242448e066f43aee4a8f))))
(br 129
(br 101
(k 7 8 0x15142432cf48d106b0a4b191173798623cc74fbec43d19a892309761d2e6223c9f09739b0c2ec9f47c8c4e61eff909e453892d151e494a2a6437925265fe8d8c8c348c4cbfe1e18e539bc2a86391a3c51d1e2a34763a7df6b1)
(k 8 14 0x14512141a7458bfc4067a515632314e5d9624853afb0a2ac4ca22dfe22c438fe45b0d3abf131498932ed0e588d6126859ff154847fa5e320d73b0d717162ff42d7e2528ac5df62fcb11450b1a2d3e173117e9ea6248a020e3150792691a32d15626b91a3c6189b30c9343822e868cd1c931872308924cbb50a4aff908c35fab422e2e618930e280b0e1e2525dc844ea1c4798e4ea7c27e52c313e20c54e42714e92147a4df627c4dafc405360f2af498b1212875da3c5d93e2c47949901494de2db210f25f8c358d14e21263ed065dd844990621d77454ca7647071768c88ca1ebb4689d425421768f43df602172598a026524a4a5f6714ea2d7eb7))
(br 99
(k 8 11 0x3c8de1bd0f114795b0f15ac30bf2ec87a4d1e2ecc356c2c4fa2e8597614e58ccc4cc652667158a0c4cd0ebb8888304fdff294ce427183850a1c50cff90899c950ebb06f4450ec356bec1e61242d218c93310699a7eb12170903796f4ce22895593b277334f8837fc85f622f434ec235564782ae6711418a1c5c88ccc5542526b114e5d9434be162948b9bc22557119985155198a42714e49ea164be6711499e61ecb)
(k 8 14 0x2c4ff1865886b24a46ab453adc46b2dff23041a4e7e29c8b13fb09c6662acff50c9fa8e9327a58c8e4a23d0d24aff568a1a1c9194f2748fa1c856e4fc91a8e8ba7e8f1239e9219fbfd96fb15a3ed6e3fd962ac5b95a23e223d1435b847d46231910620d6e44491c051e56a350e48cc308aaa290a7a6f88a3c20e9648cff9093d88a6486899987397fab448cde48e1a24d237fb2cf21327d8711950680a3c48d321c587071fe2a838a4c8f264f2cb58c3c2347921a4e91e23e8a5088f55aee4611f112dca12fc444f25897e4d8b75583cc94b15dc8e1616e2fe230b2462349e9e622445324355a5baec42d233cb2e1e07949c9449c441e526992b4b715a2dc47d1c90a8b2383844891c850f3ca3e22194ad2dc51d233c89348cca8f928499e46565aedf709))))
(br 136
(br 123
(br 101
(k 8 13 0x7f889a998c225164bb0c49aa654c8f9989761aac187339f852c2cc35a899986a5559332672f2ad0b27ec34bc6411f433188b11a737f92f12e25ce7335592f052b1e5f3327e4598f3b115b39fe558a54558f0b4993f25c44a2a9da668b25e26a8ba1bfc0fa4f1128b4bc6c1f4894baad870f11547847d4c4b8de47ccd5621f0b2ba90a9490a670721e47c5447947588a1aaa654365f3f26683822cca5f2664bcda8f9fd4d26112a713f39a4c1f49e4ed2f3b93743427a04739fa5d86fb02fcfd1521f1d9d82fcfea631c8698e122639bc9997ea70711e22ca9becbf3f28663c565e23aa9a5f335589315d2d4ae8b2ba4565e4552546cedfe0ce3b93b21b3354cbe9325c8a85aa124ceba8926f15bfa3e16d3)
(br 105
(k 8 14 0x40b0c5f8de1bc8161a2c4093f4ce1a871169faa63ed338698e93087b0e72525399790f99aac2669b0ae8b7f89b10f8aa2cde115308da812663794343e2a2060e8b6191f4bd3f12f458c33ee7e424fba99cc4cc6d2fa0499c3422d2e9f8c34962aff4990d15c919367d89fab68aa2c9b0e6fb30c844d8fb399b4c74fab43ed864592624c9f13e6d17ea515a49865628d6979b89727c4fd864fa6c4594a4bafe5226c4991624d2f286c34da941351656e164bd0b35a5dfe991f6576768593b2ad0b4b838a6e929947dabb192d54a1f72f42e0e314bb25c6b15380d76465a53f43c46b1c35ad62a3fc9313e8b2ec4f8369129f24d3651ca9d355733036b1489127614f9252d509559535dc8c18d3e0bf3f45526fb0b53ec38a4b471135d5288954e464bc2d66f498ac2efe8f)
(br 97
(k 8 11 0x11b4cd1913346e0246d4f0f26a9d8c52965e04ba058a94cbe7efb03fa6c935284e52155c8c90bec26d8e22d570f839c44b852a6d6a2fc978c87fc2cbb22c29d2f1b07f5287f5aa6e1e5a43b8fb2112e4992f3ba942064307242485354a5fb3f7d8fb27e18a734fcdc9f93e5fca49089b878651dc9b5f93f1b91a6427e8aa866e236a191899234872ec9326c838ff8aa2e1e0de27ea727a048a88d9f9cc26ea12362a83b1df623683a2d7ead)
(br 125
(k 8 13 0xa9a3c47aa6bf31c2c41c993290b54d15398a550c52d4ca715d50d537ea251e9f0972d56223c8d8b586838ad4a147cce5e0c72851f330c78797e494839c425d6244d251e638593704f449c444a3c1c4c6c7027a24e2638a525f072251f331421462a734f8bf23c224712851e8711e4dcb1286a4cbe426f11e23c9139a7e469b0c62bd3f2a60beb12367e37a3e46bb266a98589121352583ccc9093ba48b192c8d1e4cc54d2f44d6d1505b6a7211135d99c1c456924cd3baea432338aac539335a51525e4fcfc40a1a1bd0f2bd57073886f27ea74c9234fd532044ba0f0d56883a46772469f1330a1a7a652f9432191a0f531624686d4f9472ab2f7e8bb0daa7a9cfd1e93)
(k 8 11 0x4ce3218e1e9726e18e1e43d5d21f4999ad44f8c62950799afc16346d6a8f318b54fc8c132978c92921250a3c50d4e4622b6722c45bfcc714a29e475387a4c08938d75162956a53414d2ea694d80a3cad87d2d54a71999494dc5aa12466669b84ba0f3392a3c3e91541d1620f335a9c6162d45893e10c633e81c5634906358dfd6a848932c64a8f91aac132a58790f7f95616a52a2b3711b24ac7a1853296a70f8590f11a732ac2d4ee424b543ea62342f8da35ad4939fa3e46bb)))))
(br 105
(br 95
(k 7 10 0x4f92e45ab4455f645516b715d5b9233fc2d64e41e670b35c048da1e26c83a1cff07d4788f31d0f0b11e2643e8e28f85a7e6627d0b8488b10b41d16ad28a84a4220c8b87a6586061a5e924fa6421e0e8a9c5f6c5)
(br 67
(k 7 10 0x5acbc8a98a5dc845d90125f3355c3c85a024fc1f67b0f08d2d67a2951d90bfd764658a99212424fb2127da3450a4e2a43e020893991d55c3c8e91b486a6ff5d884cbc4488916aa59ec3e16b70c54063611b331bcb58a915315012124863abb8393324c99b1416a5f8e9232245fa9aee1e22a931158eaa6bb7d9150c75a9f6545572634984a2484b14112c75a85ab1e2a2ff154c6121e46d224a587cf6168f)
(br 60
(k 7 10 0x8f0c387aac27c8b569962ac9f47bfc2ad864bc9f116c356c7c196ab27d1e09f5689f6584ae12ab27d1e8997c2c8a9333ecc39089dbfd0f4c855c1d0f42c4489f8abed1e424ff3ec4fa5f15089878612665f0b65a4c7fa1e43c45bfd9641c559270b3fc4995637c3d1e11e932acff08f87889295ff530677fb0e42bb)
(k 8 13 0x43c929868d93799bfcfb13e61c7c919fe09923d3eff9988b264459c5862a73312f54e669f30df6c508f5b95620c5ba0e8b23c577f8fb1f699bfe3a20c8b26586bb0c384a669188da2ab730df62668d0ca2251b1b7f85bbfc8f0caaa9324256eaf8595b21299a4c32e12c50b531e57153fc62bec4b8be52a2a132970be63a4c49adcc24551b08d84a443288946909b388955517450cb4796eb51094991e92b1e622644c98c84cacc757c2e5e4bc2131f4cd2662d4c97c8c8f893204c730b0c4566e3165e61bec097226b68acdd2f4fdf62251d1f72f1f6c330bfe426b))))
(br 135
(br 88
(k 7 10 0x2ac06541a5d861065f5da644988324df6194257334bad5560932d90937a243c8ab157235a97d768f020c7399aacbb11e4cd06c72f8c32128d98c15d063191b3fd86671fe85986559cc7fa36bb0e64195649b1d12cb)
(k 8 15 0x29cab0fe5398acb06f426464fc16e55d6d1252c6d23a9aec2648b5db0c18d4e4988f24d5605747956498c753cbd9647c7f24c8a98ea761849a3c294972ba8963b2c2c8498ab30d1349848ab30caaa4d8f2f858ff31cab15d31e16cb15642c8324d532ba3c7fa462468fa98ad26587215d9e42b72f8098a91899b149329df60b54dc6c4d847d7d5d48d5b55c244b94a8b15649b1c4d89363cf6160fa449e446ea685ad48d156212895a88946adc468f28f117a18ad23e66919374cd1b48e3a48c5b91e5453f2671b38a2420e36a5a9d642a28f3c92316a89296362467914a44c6e3b215d9013142ac7936a0e7127a46e0262a645d8bda258ead61a1c48d8a10e55ccdf618a5aa469b24623d8aab8591b0e61fcca38b1586bf))
(br 125
(k 8 12 0x9fa34c31fe3fd6e42c27f5f99a351f3d0af9b9fe61c84658831bc931128d16a7147ac45d820dfe224794fb2e7a5f87f93ecb25d6226661a348f085aed1e8708d658b538ac4bf8a843cfd071567fc7447855a248f65ac4196c5b18c5a994e2b48f055418f2cb99a7c56b0e42c708b32cb7538890ab47a5d6215a9f06558aac32847995622a68f3ca4cb75794f2bd3f264cb2ac2a73d46a1641c3c97c1bd962d4be8958a3d7642cc314e85a3c20c794fb2d8f0918e1864fca63618b530a794b0e7e4fc3991e9f99825d873f0539273f4f853cfd87290a9cfd3f330b79ba7622c55abcc74f93f61c564225caf12e578af41cfc30e7e5255b99a9c4cd5f0b212458a4ccd5e15661d6e36039d2555418ca6b14956d554ba1e7ec597827cc38da5e30e7e22cab99b157efd)
(k 7 11 0x65819562af55858a3c58aad7723058a3e6632d8e242bb25f192fdfaff12b48cc78a82ad1e659e42dd5e225315a9ae1209596eab57c8cfd050a4e1261a32c797865ad4ab25c918229c56b1519625d6a1134d1575d1962ceb547d2647095889718655c8c418838d8a9a6e6661bf492a121c66655b1d7f0b)))))
(br 133
(br 128
(k 8 13 0x4799703234ab0cb2de1223ccb81ad4579962d56e4244cd3284994919025bad51ed312329b192d61213330e92b57ecbc5a8b548c5aa64b784844a4652c6c8c91a5aa6452ade1e234b51425aa3cb781836a463fd2316a53612898da3c87adc7fc1da612e19c8f5584ba0446ce2a55ad2c9a935849312963646e5f0f7ea1c32d6a819252642375d44b2e1e48d0f0ab4bc940cb2324d2e9908987a46cb84ac42d54a55906919092d48b818972d5a609f99b1d0912e14cb55294f919170305a9b4d6d39291b18691c249186d276725a89718723296370311e4b8439ac99a5e36d34c821d6a93a72d38382d45ac9e0ed35b8970979a854e4a8b932650e2b552a6c41e6a5b829c5d4aab15612e83cd4a54e8194fea58db0dfabf)
(br 132
(br 145
(k 8 13 0x2fc50ce45f9622c66e53d3443d2634d0e15e932765e08d4986555a04a3ac2aea85ee2ac7f2757e0d6398b68d0f24696a4d0ab2f9f45754520687cc454e8aababee26558c9443e8a9b92f27cbf1a65d934a70a30f8d9530c35fc6d2912e5fa744b8f23282d4cb71a6ac64a990873dd1a3c887252f7508792443de52a14787bb0cbf12f49b4d02ad1a624c57aac20493a3cd6d39797eb70611ada626443d2f5ad3562cb)
(br 138
(k 7 13 0xa6cdcd32322864196b4d2ad039b9a6810b17d8a14cc9669850a6cab20c9bc0d020f2d31627bbec3dd031910e7ba8527251ee206327d92f3dda60f761a057ead1a67da32cb16a4bda62ed0311ed34397eb7)
(k 8 15 0x812c469a1e7eb2c7d9424bda6ad0d30818dc3c5f10f589422f9fb3729d1e12f9ba847bb4d5a24c34d0f16b197ba048c8934d51787ac596232879a72f206879194a5a6875bd3430d0334d02498a14dcd324efb9a893205321427334c9356893205962325089958cd434cab479323dd96811325693743d1965a4e9a971269a95324d35438c3156274a761a047da1e939797e4dc8329d3915669a047da1e43d261b5a61e45aa1e962757e1e439a34652d5632526a4090f49854d12814d4a9a4e964d57efd478fb0539e5270f34cbf24a17efd9a9021951949a5c3c8fd7da3213a40cca40b0d7e5f4c88d2840bec3409e44d8c7619262347969cbc69986bf568793ed0f0936388118e3ca4da72f079879f68c96ab165857bed1913793a96b50da5ab4c81a1e225a6872fd6f31)))
(br 140
(br 123
(k 8 13 0x2d4455028b16a45cdc45915295235a9c4a7102274819a649d454a4e45090258d76464a469d8469a4649dc4292ab9189781a4451d26a11034d90f31d268109357ac62b2512317e6989d4ba044b89762a46721a6a50d39192e812c6ba99097a8849a44a10d34093750d76461fe49944459a6235261fcc761a0422ca730ca234cbf235034d0c74094224d23291a64984ba4cd34594e31d867ddc62aad15da89862a695d456a0c32d6a2814b861861a06bb610971028f5ad454a1fc7da3c93244495fe49ac62acb)
(k 8 13 0x205391c424ca5a894240d0325236990ff48d763fda629c7fa2d86ad16e638ad2de1e11545aa2ad13a45ade061fe4962ab76985a95341aed0334c4d97661ab49281ada6712ed6a53a3c34d4a4ba66368726a30d8e197510899c865bfcb7296a34d0d31e45bd44e230e7221d5a4ccc61e34c56996c78acbc2d5252b58e4949493a274c518b6912f458da648a840c5586ad2de0614a91c944588b408973aab426e6b20e3624b230838dcc53a99106459252648b4eadda6bf0978190331c6718e81d449d2074b0faaf8a94d1c4aea9ab529c818bb9192f258d84bc0d3214d44c3d0321e4f871495fe97c5596b1))
(k 6 10 0x40c5abdc2d5ee48c91ad63640cf7103919f62ec91a4cab4682d8c6711656b1592a3c7ba645a8c73ddf640e46cb))))
(br 127
(br 128
(k 8 12 0x3dc7b98f1b08d89b0e64dc6e46f74cb0c48e1e43c8a9ef23479215ba0e16e4cc3c3dcb10b54cc86db2313f58aa65b8a548d33198daec8ca460838dc658e276834bd2330c9195d2bab544ac61e0ab8dc643992650d870f7bb2c4e57e54cc327f1d9082a68b2d697212a6233213e8bb5ac6c54d6a3597e2376526283d4e42454ae8d7237bc951e099d752ef74845d8d65fa42233214bc6c137532d643074c88ec548d9ac2d636bf0991f57635889496760d75322637215b9690da8d454629124ecae1166947491d4d761331b48cd7211128abdd96d3)
(br 144
(br 101
(k 8 15 0x7eb1431c5746d03b4a4649551a9962bb11661c542371d5d8994956240d2324d2f13249ac47bb0cf30f08ba4d8e30deeab1068eaa620c935887313e5da0d8efb0c39c9fa40d2330cfe0c70348d535385747431cf3535d843d034d88ac0d1e7111f25265624dc22e6f0330deeb520e499125a89fa0e937d8fb22c4f827cc34f97a247d9253ca4e2a1262951e4fa644bd26fb6288f09e8b08f22d6a9295c8da8e46eb62d525236699884f17e7e2d64753099418fa29e514594b48d6b1d5d88b2d24952f8acedeed3)
(br 105
(k 8 13 0x12f51c54e971f23a979f7150fb9789ba98459858733049916c330861cfdf72907d9c6666286f0aeb527efb5d8b53ec99a2a7118a4ce720c5276db33454e34b838fb1f627c8a9c4de9d1699dbdc9fa2a0d331a9aee4a8f061a95762628f4e8359f69d136f71364fc87d6df6c59786b23c30d3b4ba0c2d49d4a50647aecad89b20d4a13f3b4bb163626c494d630d169d3148e88322d86bb83a6422cfb4f88b618ada4a97a2c9791592a6dee4bc8da3c18c738da7c4ccfb97a0e9b62892a6c464fb978ada967d9460e6b4987d1bc93115338c383a2ca99f68f5dab45a9f62d5253ee2a2966b8f88b20c4596a7d91b4ee4b6507121c838d931106a592d4c7d942252715ac7576b7)
(k 8 13 0x14a839c4274c57ea0d330b57bc8c5b8b57e90f92a0e1fa831620c6b52629fa0ea71913220c89106a5a9c3e362b4fd20e23d4b131a9a966746dfab5998a12dd070d253d33284b58e9631b91aec4d90f2fd16285762fd3125c4ba2aad0b14b8bb43e62162bb26c2c6333b8aa3e4a2ec8c8bb5a97e8b13a22ed213e8b14b4592e2a8f1158c88b5f99dfa1fab508f2650654c975384bbde4b1909ed3d77238d919284b52fd6f03022e66bf46447cf78c9c5fa21e831161ef198da5c316361171b8184dc6deebf09b5888b20d76b54c84592622c9b7b88b24d76a12fd5ac313f4549fc1c224a5a99871b5d84f98c9497613f3599a0c5db0c21d7661ab58efb)))
(br 140
(br 123
(k 7 12 0x81a2cb5176a7058d751511a58aee462ec5f96a4ba6e0640c4dd0da7250b130cd3ae8912767222cbb162c38da64698d330d1208b69a06ba48c2364b0309b92916d3142c38aab42ae364a4a4cbd86fd14e5a8d32b453987393f41a6815a8b530ea34d448991a68b069d4512b512622d02c3529374bc46a4450d0392ac62acb)
(k 8 12 0x53987030c3388a708953b0d5a4a5331b14da884698703948718ab2c81931658a114e65cc586fd1f6878c7246a9aee362a71b7e88eaa69b1294ca4c5baa646a9e062d4fb2648aadda63ec5dc3c2de2ad322a515514556f03206698a99c5762dcad13e718ac6c29c812a67181bf6b2870cb638c37e81135d8f8569964cd758b1b455a72f24a5b88fb4d3208fcc5170330dfa2b45689120d331b186fd62afc87838a4abb8d838ad4a709b2ee2b2581846e8b034c90f15144c0c18efb206b5388c71070392c5596b1))
(k 5 9 0x9193f7daecf716b03265071322656a1562c2b55da3c99918c77dc6c2d47db1e2a7ba06cb))))
(br 139
(br 129
(br 95
(k 6 10 0x15a2b48f8a88116a6f27e0e276a9c043fc556e8b2024a501838589c44e88cc8d632504fc8cda46cfd0d2388cb2552c051e31454e0e29637014ca6c3f87322c4a5014c95a7f8d880a2e0ec3)
(k 8 14 0x41e0220e92c051e40596b51519284fd45967e8992b4cb849e43ec8b2ed6e51551928accfdfa176b716a91c6c91c1e122345ba84929325bad409fc6c8b94ad48c91a30d42677e8b54c89b47d2e02871fa8d89f65a0e23a8f30c32d3a478a56389a98ecb32a7c246bb8d894a74c524e0e1135122d966f7d89f41c83a645d8bba9a3a4053e8f091d4d1ecb5a8a7089a1a36bb0ce63a9e4793e879253f6328309b3ee0e24c9b4791541dfaa11012ee362ed322ed1e2ed6eb5438bb03ed3f1547c945a8a57d8bb91c6c30d6a8c92928647c55f6fd0bb9189f30cbb13e47a4df70712354d1e539860a7acbed234fb2cf32104a5f71547937264fb0338debb47c8e3617648d36b509a9c48f90bee0e122539362d71508633a1f23479bc918544dec77da7d96b1))
(k 8 15 0x7ec0521176618c324d970908f5793363880bf586bf0b7578ab10143a34c318649956b15dc8c406365b9fa21214a91c6e02870ad906b715a89132a507320d33238dc8426636b15d9310a52d63721237011215dab480bf586106559774348cc3093314bba8a1224cc3909e431cbb4184269b3348d5626d8614d44b1d26b165c3c0c792a3c63b2e2a2ec10e619273f94bf6321591bd5e0f2af49986224931265284fa4e7e8b14a3c9422958a4494f1b1262ac6f29c933cabe5224c9f89f49a2c9fa86af8abf4156cb3988a87158c1c94a2afd1354fb2d063f4ad61b1c3796e49a7e4f52952a461bcab1574314b5348cd214a98d4c65abe47879578992b5314561f438e891c6d07126cb5890f61aee42fb))
(br 101
(k 5 10 0x58c3c90963031f6879074fd692370f12efb08b38ad6424be0225c99a5e87a944091a4bcfe32f7)
(k 8 15 0x81827c8b57551a9ad5ef010f77da1e5f88b21c35a4c4eafda617f031565fbdcc734c7a12f7bbed0f2fc1bcd6439471f72f2797e28f291eb4eaa40c87a467dbdc4eb4cc73c8bf2ec7d85dc6e46f718a24d3a94a02d331d421a701102558de63936f72c422d4abb5ac845a97e2ed1b7da1e11b3f926a57b82932f7bbee0e40c2fe07333dc40cf75f8f741c83d7d3b4bdf72117e8393b4cdef0133bf42ecd343c17f297ec0c4e4fd40962f78c88dbdd031ee40d1b5fbf60220e87b4cbf21e11640bdd7e46da65105f94f1b818fb1ef2334e0e236f7879e47b9624a483c04b138ad642990fb43d4e45898aa30f438d39797e7b88daecc73dc7b944378a24093e41d1621b0749b4c20e8b7bafc83883a2da6878c7205f62064679246838be1a691c1c49beeb63dd0f9ba8642ad)))))))
(br 132
(br 105
(br 124
(br 76
(k 7 9 0x3f97ea10979796e0f32f57bec5f9374949557c0c878892066196f3d47849d6efb27a90c1e52bb21e8390f9792f41890bed3ec5044a7e5e17630c968e4a427d8b2f32e4623c95cbc2fcda97a85262ec1426d9e9128f0c2414bf48943295b89f10f55c4498b45979cc25cbb25f5d9ea3e230b)
(k 8 11 0x18eaf2ac2ac9f2fa3c4b831cc30b4f90f42d56cb2424a4c2b70cb55855aee1e18e9f7d89baac3ca3c196c74f84796d13d967955cbe171126e929068199618eaf2ae0e13d414954788f83aac8292a2249555add7648c9f2ac2acb39797e4f4bf27aab27d1f11097b1d3e25f1124d56cb0e627d1e2244aaed56b785a44455f60da24cf32f2fe1624c9795cab8389307949a541b6463f8c348d761f642cfb229474dd6f619e5272509eaee1e7d8790da3ccbc3f98abf85c451e17f030aefb1130b2564ad079484aa3e167f08f2e8ab4aaed6ea1))
(br 133
(br 76
(k 8 16 0x4f8ff1b0fe2dd268118a809cc2dcd649976628489033fafe028f15e4f96e17ea3a228f32c47942659035fadcfe23cad08f28adc5fa84cb49925093cc51e40934cb2845097e6124a5b9420a192c0d7f2908f46d7f01919b4a38bf40862afe222fca1206af498408bf889fc88aec40d5e50a4e9a0c262a7c80abc808fe628c2bf129488c25095e932ee467b2024cc5b9fca9c3caba228d93720b1b87d745756e4fbf4c215e6532d01369312850126250a032318657a0432cbb438bb7bc449886b1cca2254ce80add6a890829fd2f3983cc451e2b72b09a44d250112725578929fc7eb144486d3f4c2654f87f1262fcff3d26a610f2c50da12b49bf44bd266d9486d3f4c3252068317f0150a5c2233d5d8a14451227cbf0f7929972317f11122b7949350a144a03232dc2d65e5fc463621e5fbdc57a2502b3)
(br 80
(k 8 13 0x314c6948f32f129929539bbdc3f98abf11fa5892acdee0ff355f8409264de232b0ea3088344cd65e0b38fd2cf71ee1865e236615fcd4f6fd0fe0be8b27c9713e4bb1c252614465679979110fe4fc8d15049a7c7f94c944ae522cc7ed6e6a5f7b83fa04315163f92ec75fab42ee4a3f4952fe6a48d1525c504f2c329646e7a7baec4be6e20d018d9fac5202892e8fd11548d8675202894084a4f3250e6368f2c34989e9ee5fcdc918754ba2b2520e228f2564190e2ec47a0d2a26e23d29369fd7eb7)
(br 72
(k 8 15 0x2d55e6b1e45793e5748959cbc559664fbdc4ba363ca5225d8ebf11112a8159895558ab25c2ccaba5c04932fcf6fd08298c82a0231d7e7b5788da243aa4a2fe2323105b7a022fd8b314f8972464ad2e75075b78fabb222892970155a3c24640d3c40c3d2f59844c3cf708f1f4ea2b711449272f558a08933ccf426311b78fa49cbd3ecb11e2ecaf23cbe31caf23d12205664452e11e5f224829ee97accae2ec895589709744cbc5992f05102639ec57966572acce18b2f29a88bdc918b325cabadc14fa0fe30acc2227f3151e2527f1850224eaea73315358e7b5f92529af70614a4f6bf2920c239cdcab9acbc7bb2d26ad10e1fcbb4a9291fd7e15695448ad254419052fd5a93125828ab4aaec3991e1cc6d55a266221c4a64a23655a2693051762ed56952fe4613e418ff0510255a5494afd66b7)
(k 4 6 0x10e6d2d44a96ab732c2ae96fd))))
(br 130
(k 7 10 0x11f31422556bb13e55bdc5d892c8dee8f1762cdee0f6c521e3daec47925948812528f3dbde461ee8120691a5f29498892ec56e5ea9a46f755ab48f88f3ed0f48d76b712197a4e8188da245ba3692c0e3e2367dd1c2de371f2470f5d8419970343d8a24a65a5c4a48197acc40a224a92992c8dee99)
(k 8 16 0x5bcf5214bcbf15e9797e4844d957534ae3e934541ec935f95e4f956c50ab9e8919ed5330e42bb13e6196e1e5294998a1873d187215da6427d2f2fc95a423c97f1f49897cae2a21cbf6283d987215da845fa5e4c93d1d4615080de7957cf65ba4661c84874bd1207348d0e15b97a2d5661a858a0a1618a1236ada24b3a9cf42867b2cea691c85770f12f44a0e5bce64bd2e8a81ce5e9709f4ba648392f4ba2aa1628a9adc87b0d76fb091a7c27e46a9aad1e25e7da469f0ea44aacf623454e467b15346a4c91aa6ab569530ab8392e25d672f658c348d5309e4b976948c30ca9f9b8194f645a7cb32eea64d166cb4c8978976195d2ee472118697cd4558fb2ccf65dd4c25d5a48d1e4bc8abed5348cf63b07b27e8e1575b3ee5e454bb61a47252b62ccf67d95b2ecfb25e7b61a461875b286598c3ad9ecfb11ebba997d42f7))))
(br 93
(br 88
(br 136
(k 8 13 0xc7266ab2c69388da292755c8c19c469ec93aac469368f91bdc638cf31c2aaac9919ecb1862262e8f99854d868f186c705b468a99ecc6ab9587ba3c156be93aae4627b532baa9cd41ed861ee2f518dc3c618975599e31c61c3c9922a30d232a8c35aa3d1a33d1b19e730b526a3d36fb21e21c99099879e443d5a3da342f9323da84e6234a10ee958fb0bf0fa99e51e23c3cbec658751cc79478f70f638aeabf0f17c4de863e9ec12a774ad532aa3d5619e732ac3d8fb48d5f43d6f3ba3c47b1c4788f43cf667cac1f4673dd4d6b0b)
(br 101
(k 6 9 0x87c145a82ead51e26cde1193ca4c48d366f87c5c48c48ebe7f82849a3df607b47c8d6a4d5231065052518e32d34f29387c2c20cfb1233c8ab19216b54c82d48385c953a1224ea0d36cf)
(br 131
(k 6 9 0x26afb1477dbe45ac5c86a5213646a3c23d1b2511a99a288f15e124b547a344c96a234f6499fe2e26c4cc3441a744d86b46a3d9f23)
(k 8 14 0x21ec321eab037c848f7ba1f230957da1ef907b9b859cce1f17156639331ee9131c7ca336f47937254fe1ec9ba4ca6931aecd52387830a84919e487aacbf0b0ad23df619f0f1865691e23d9efb27e67c0e0a0cf568652352747bedf219d371ee879cc9d10f55ab48785aa6c8dbaa3e461f687a4d4748c91ad49192e3d99f370a1ae8932334748e8a5a9cc67a4e195669d0c2508f21fc976385f1e556ad21e41523a38cf9b82ead4a3a4679ba90319f5324e4e8f85c945693561847d1d0f918b509aa266e37c144c46f93c8c568ba5d4ad26646a894d264ad9ac3e2e29b370b3cde9b191670515e2261f3511e1425ad35359b83dd3535879745252705da4d1c5590f4f4789957892cd54987c8e171b))))
(br 80
(br 130
(k 8 11 0x43c85a0691cdc0eeeaa2881a1f75123a998685d14bf432523093211afb40d232df0b47c9443e2e6185d132314bac39f96628e146168f43e471b19e618b3a98598f7172a2c38d953918629eca9a3dee09961cfc8f33df71112b7d88b8fe87d0e1605d3da3e060f71b1122449d2d4f7039f90b43c51e1681c943f929489031ccc21ed254ed0df220c23c9d92c0d9e0aa4e903a2a1e8d2524ebe48794793c2e46b7)
(br 123
(k 6 8 0x2072541c83c8c12691a3c5aa664a30c932cdfb0b1566793f61867cd553858a9a42992164698a7b2aca1a7e18b43a9a3e4711)
(k 8 15 0xa392651c9348e970b049d2e168f18a08fa594d879752385c6c8b93716f478ff4748e16ad0f67d9372beaeaa70f85c4433d239392362c1c11f2383891adc3da1e2642648361a6c3db164643d235bc6c266462dd07073f62e106b70fe51d236285b9750707495f22ad23186a98f21ecc38da470f1f2918796199e48d6efb88c842ac55893ca51f238385d24687a641fe4707099d060efd8b8ab48c4f51e54445e373d3dc3c47bee2226b4b21ea593743e227b0b51fa5ad2e3e8782f8e67b3e5233fa6443e363ed3743e220ba9a927370c39a9270f0998dc8ece4d4f92351b0979abf6968f8581067b9bc0c20e3620e9a1fe0e4cc8c87a3622b4f54df691c4459e6ea5a1e5a8930be8398903206838a89959e470b0914795621e7b4ebe56e95)))
(br 72
(br 130
(k 8 11 0x46cab0b5948b34e8fb48e2221eb342c57a1f238da643e467cd49899e5d8589b42e461ecab42c9485185c8e3650d530f72388a3c91a065bc938590342d5192867a46fb8890b18a468de732a2918f948c9785a3c42d5187aae8611243d6717125a3ab687c8d0b8dab4a1a369192333c4964ef97d8879ec5f3e4930fa4acf63bc8ca1a9292843e9251919f2679cc7c99e3b9438ba0e161f47b19e47a0c41951929be06b7)
(br 133
(k 8 13 0x49a6443d26cb15623df620c8f1f4934ad539b863d7c3dd4e1f112464987cd1d2324e4a2cc8f46d3233cab2363d9574748d5b4b19647887a0d6e166990ab41adc39956ad1065596a20e2e8fa585596a8f106b7b7a1c4793523cc711e5ba0c798794332c8f2ddf62b44450691a3c17d06b7559110639ee1ecb22259e468f05953d1f43cf634add6a950be0be530f3435691115e87a4c274c787d0cf6454cf0b5a1a065d0b5a1aa71115388c8d1e222b525d96f7)
(k 8 13 0x40c839217e8fd6596efb090b2d3a4844dbdd1f2326655846aaccf04192b1b3d91b5bd4e1e33ca9addf61572319ea9a470f24623d9e18a5bc8ea6fb908a9bec558ab3d87b54d1f237bc445b846957079191133c25656b720e3c8ab2dd2a90c8e1e26c8f12aad32c2ad063b90f24aa1c84deb77dbe45696e32e321663799e990decb246889ec1a6460d2950d32181add6a26657d2c57c8d564f51b12637b2c46c444483dc6d065455a1cc46c6cad59a1c6595a7ea225ba54504f96592388888d4c7b2cd238dc861f17)))
(br 76
(br 90
(k 7 11 0x5bc2c6596f1712a7bc8c2de4648d0f21f3d21e1a5964aade2e51c28925a5c8c39ade16246cb0e64487328ade0b3120a46d0750c34ade4648cb78bc8420e7ba3e4646c5d1968d9bc8394349e372323681a46b78b8b70a9d952b2385c0458517a196e4ad538585f9486f15330cbe8f1cd1311)
(br 130
(k 7 10 0x16ef9859fc126619588596e9da1c3c6582aa3c1ccc30b3f81970b3c94330d1485a4692865c2d6f0b7b7d96869d87cc47d8fe4ad532a7232b71b87c442eb4394891dd491b2c91c6d8a48d2532c41adc3ed23514e62b4b794d0c6196e43e471b308a3c6d250c348e36c52dd3b21)
(k 8 13 0x1943f9e4f70f2328fe09d83be58b2107f838611e41868a4ec1d01a587c9542dcaa7f0b730d152a093117ba34485ee4862e1e4f785c6480a2208dc5d0b9ecc4469ef110b711b5311b1b85a2f012a8659cc25506512468b849a0e16650e63e511565174050e48dee8d3090708385a2f3121701216f74853a196cf24c65a371713a629273166231643231269189348e630b2b250cafaa70b9ec44f30f24648d0b33e6649d0b87867c2dfa232cf42c5b8612747985c3c85bf6623f52312628b0750e465bbe6420e6510619ce1e7ea343dd0f859e622fb)))
(k 7 11 0x57643430738782761f3930adc85a0a42cb77d8c787b2c7d94b919450cf9998efb16e91c3c49a465baae822748f2470f3ecab90c1c1e61e7d8fb2a63fa170f4790b3ed8e42c18d4e8d55c4441ccb2dd4d236fd8b85aadc4d487a5bf61701)))))
(br 99
(br 133
(k 8 14 0xfb067589ccbf04a9ee5fa6d222d43caad122548958d0c588a73c8b15fa4c26b0f505565a897aac7330c930f74d9268950bf450d33284894f84498aa13188904ba2a5d113115a97e91206998439ee752764a4bcbf80a853612e9e888a5c8c85d4466f1597a0aa112e878b59284bcdcfb0f239c3e22b16183c97eb11255f9124de2a26f257ca85268f0399e4bf48889315420954152e910c52ea0a7ba853608297d8a3dd12a112f44a4450d2e1cc50cbe63488889cc973cac55608923cf2b10ea21c8f5889f17d12a161ab43ec9703ca4c1cc393cc465eab2d51210e4fa5c1e61e7b935044be4f218e831124e5eab08f25d020c68988ad5221cc4793e499e44551eb504453e91318814441f52244c3ce61e50f49aad62cb)
(k 8 13 0x25d1558c450511b2b60a41cad8bc0c8d8b141c58ab5f24cd430b139a2a8f2867b07b3087b39d4e22115509121e47318a971154698a7b58c442b3335693388be556fb087c6cad3f5421570710f46956ad588539ef0f08aa3d4e7bbec95a6e0ab1ece64ba361e25c5691547a35f6b1888a73dcad11a4795ab18290f0a14dc0cfb7cb0c5a93e24cf7558315570f18afb588fb40e0a055962c597c3cfb7c8274c53f5565aa2426d6a55a4487a3224c9162ac62ecb))
(br 90
(br 133
(br 91
(k 6 10 0x27a251521e2241dd229d579276588955c8c1568933d224084499f270bb158b82bd1267d2ea6831325094e2659e4f4993590e26489044d252250c8ccf829cc8f99e1a52a1ec6d0da8933e0a1b57f03)
(br 101
(k 7 10 0xcf25c67c044b89767a441eccf47ac4282514053223d2f4891b29aa9c9c504b3d351e23d9f0358c8c1ec8733ce6224cf25d1e25e7ba1e89558879fccf2253246cf70635586347c9c6790f449cc87cac1ee4f5358c4413d2b878a70ce2da3c539fc3face4e2aca70792561eb314ecf398b313253b3c4de622c64667a3e060ee599fcfd0c3254873f87b90cc367cac27a809fc894792967c0d2e81)
(br 76
(k 8 13 0x284b1618b140d06971454dd8617f0f25c8b40d06cf2065f92e40c836788911297252479fa97b3d861dc1ed5f0312a7325c2967325e5e52d5e2929d5f897d0480a4b4b67dad668108140cf60a1406369b30d1220d0308197a4a2c636c34b84164a9d10252e031b59d1c27a4e2cd2e404e695a6e09d8795f391538795e7325c23ca24a48f5fa03039284f9cc4ea02b310f4be6280962c30e627c82abd67530c34795e4f87f5fa03038dc8c3f99e1cd621cc30d173721f1b448c34a65611258a6c7bacea711)
(k 8 15 0x13122441ac4a10831ce6e55915226361cc248f2ab58d2443c739e9ee58d4c5089733ca1292a9a2622186cf127979ee4bcf78783f99f4919f53a5acd0212a54d364188d8e64d2868988a442ea22a115612b273dc7bc3d4b59a04f6fd13a6794226c52636c3588157258a927535030fe9724b152ea44328f24489b29cbaa10ba8a903a68974564ab1a3818c9f54d03b8a0255a4498a9218c979dc9f54d03a6ac481a844c50118c9f4d956136515087311ba4c5495a5c989870358c964654c4b9035390367a2c8a91212e6345d5322a4bc9562ab21e8da060c6338ca52636b14bb0d024dc9528457ac48a8fe679121129b16f2252eab12ec358d245096244d4e228f))))
(br 136
(k 7 11 0x11b29c93bdc4b90f4d90f45e4e8dac40f793c8c53c6cf63dccf4cacc5899e7b8879ee890f68a8ab29287cad1b4bac6867eb0c33e4e24eb1878fd49c4d92e61d0deecb07b26d62678524f6b122420c8f1ee94a367b58d0c538912059e44bf52e09230d1eb111223d629b2de2afb)
(k 8 12 0xc3093ccdeecb24e6594b296cb5bc0c8399618681245fa5bbec4658649d2b0d68cb0c49632fb4c96e13258c0c970974887f4c963271034cadd97230b17b986142cf0e64ba4eb17d92324ecf81923284a7103a3892d1e46b18d8c3093c8d62fb12330d3a48d2558c0c59a462758648c27646b330e5ef74c83d9325091f4494e67c0d6e16661bdc7ba0649d0367a46b165c142256e16e7ea74a71fa892c63622a80d2c10133e968133bf47ea4e99598cf46d0720267bf58619efd2dc2660249cb5ab2a69cd62535272dcfd67c3d9630c2856280a6c58a029908f11699468b128458a029923c9493247c8d370719e1654ca9acf8c8b123c6f4db2c0d2954e99e5391222441b3d322028f20e286c29d29d36224a7132cf65ade0717)))
(br 87
(br 125
(k 8 12 0xad0a987999c2d1f1111549a064e89d30adc9796e858fd67894c8c18646f70da399231ccc30b0c239b3d3633c2a67987895cbc3cc44730b05139925818929950330a6c4b83ccbc976787325e16fd2dd269909fa996e67a16414f74cd032662fe1623dee67c8d3621645623332168a88f7bc8d5618a7b2acb716f0b16e3f53acf4189b3144d98b1121642cfa40d36991051ee8d9b88d92ab442d2efd1292532708394c0e0ab749a44629036791b2528da44790e62462a8d23648b16221f288a4cab1564988accd5388c2d1e2a70b0ee3d87b2346f48a6d32b1)
(br 133
(k 8 13 0x26c832ad6e23cab88841956b7127a0a1efd80a243c8977b879879295f8791065d3dc3dafdfa26c414bf2b90f0c28d0613dafd02b320a4a57e935689320d6e20cbf2063197e9b4787522444bf48ca22418c64ac6391a3c9192a82add569117e8790f498795582eaac558329e527250ab3cc451eb126e7c8a5a5ef948d264bd4724c514aea392549d2c48c8d6654d2319e30c44398c23e66e446a6938789506d818611b6469b1ee2460a4461e46c7328680a7646b34688292946c8131acc1e52b22d03a283cd161e3ddfa2047931a4d2e24681a6c4a51b308814eacc444f24e86d1e49d938634b8408f32f22eb7d0c7b308a7931a18809b51f2581a4d7e99)
(k 8 12 0x2c44896317414234634894d49562244892be4da4eb1316222028924425d2783ac488bdd1e22452e3e41526915bc8c8b99e4143dd223f5113cc3c87a0b1b1114484a4febf1ee8d0f7455031148c8cf622e18e4641440c8d2667a455a09797c1429e2e67c3c14f0f8bc6c5f9014d8cf2751a20267a3480a6e1e0f27311b29275ef234cacc1ae4646c8da544da36b14645689b24d32bf8b8489629b0f64a90758a3426e46bf7c867a0491127430b113a47a464667c941ecb38b858d1e471b13226d221129b3789141ade0b03)))
(k 7 11 0x162fb1257dc1c7da647dbf4cb20e20e92bed332307324cc348df6818fb2460f72397acc3ed4e92b0d322ccc324a67ac59705028a4d424cc4998659d256230c4b97e8792343cbf2facc4088159a9c22d7e41467c8cbf43d67254c849a5ccf2cc43d6651166810bf43d66910ab3992661861cd52e1265a66b0f59a85fa0972ad0f5999e811569108f7d8b355ac5970b))))))
(br 124
(br 105
(br 138
(k 7 10 0x31c7942c27d8efb15e8c91a4e87d9869f2acf28f13921e6f4e887a7435bfcc2275f6b7090bfd3e3fd561cc0d75545bfc42cfb4fb1cc243ca511e9f088c854a4853eff21eab3cb2c30e167d85d8fe9b7f8498ff0b3fc5d94749becf227ac30bf299870b0c3498a5ac279a3bec30d36ff4e84866efb2ac90861c2c92bfc4dec2fb3ca3e2217e5dc94fb21e859fe6110ba589bd85257da756ea1)
(br 144
(br 131
(k 8 13 0x22238aac57a0223cff5da641c58a4a4ab099a5bfe02246495016196e8f2ac9189b99a964cd4b48c9eff5da843899657871558991567da4e8198e7120d420e2658cb7f98ea50ff31ce2a119656d3338aad8a30c919868f10f61aac7d89eb0e46284509c42ce469999bfd76790fb4193240d3353cfb3893325d9648d292ac26d26ff5d8c724624cb720a6fa9aac4cd2550bfe02910fb7f8de49880a4aa161891c041872951c7d9875ba18c380a247d95b618c380a4aa13d8890bb7da856e25e8b1f661a4c618c33fd77470b70bf24e066fa08932fd032ed862dcbf206937dca47fa4a51d4361c0449893cbd566195d7fccce248cc33fc931061f72938c741235fd6e530328e5b871918479c483498937faec5d923196fa82c05329d)
(k 7 12 0x5598ecb197011166193240672658aea3cab156c388aec13b3b24499809011164ca4a9d087abf434e9430de9da095392aed6e176b7139489014cc8d97031760c24b8e64cd3a2758b2f4c8934bc9f658bb88881d0c81a4c48a524eaed6efb0a15da0213350aee222ed01041a4b335dc444e84bbec9d62cbd3240491aed6e4bd11264629767914b1bc9b5da4596ff))
(br 78
(k 8 13 0x4145330e7250c2c2ed0bab98e30d3d1870ba2829c2d230310552cbf093a58715fd161611e7f202859fe5fd5c0e2bf85d160605948a6626248a7d6b48c93a2c2c9890b9cc3e5e9905fa4516414bf20a5fa44378d6488bf38d15322442647149617457d91d1161bc7f4dc5f9c5014cce421d423f9054882fd330ba2c9606545010459c6a32f1013785fa0b014cce61eb712524b314c849d032ecf3311298188297e9993d04e216e458de4cc9d034883ed2a5f92f2fe52712165b8b748e072550887b0c38ccc5b8a238d044ccc391c0491a8e2dc7b309472dcff45892c0c47ccc9491f0137a442dc7b14e4a51d2f42cff4589587b91c3d86a10b2b08bb4cc5160b0b98885c968221c1ac7f91a1ebf21f0580a667307)
(k 7 11 0x92c0c49418eaf49c1c2c98e5fc44264b22bcbfa589541512b7938cb29663c96070b08f444b78582660ab783892cf5058186593288cf50587aec9797e828952fd058097617680c8e064f497ccc5ad535b8ab3fe4701879010d67d1323eddc44cbc23d325bc147f87f47afc2bb2f2fc55c14fa2352f252bf0e62dd1f054c9647fa5223e4b4b1fe52897a2e22658bf32c8f92b1e1739))))
(br 99
(k 8 13 0x41c838911e55b0f079243072228aab61ec30919c89797e8b88830d3aa11565088b5fc442fd4214c5fa2d2261ab62b0b22222ec50f2bb49449ce299927588ff5d8559fe791167162c1c266715d98b11908999869d186b128e8590b99a4417658a4686ad0614482ee43434cd23118abec2c4f24889f42c9329c415195d9bc26e9b50b0d3a1251f7435d9e43eca89bd769156893093d0526879f661a7426c62bee2e61c860f0307126c4ed26c5878710bb40d4ac57d9033fc8f26651e069f14387a4d623ec8d4641169f7d984b18a897c650b10b43962fb117464b11438baedf7211f70303cc2c939789720cab404932ee4210699aac418771be6642cfa9358c3d22cb)
(br 93
(br 138
(k 8 15 0x4642466f29caf2ace24d91afb0594e838a75f605b244b29d8c846a17233ec713cac44fd2206eb11f67fc853a1267f9fd0b3ca84186539e4b1878919870f5592308914f233c8a109ecce2e9115f99927918a1186b1a1a1679a2842cf3337fc3c859364694223443d3358c2cf250d22fb47c441e499bed5612258c2c48899ac43892a910cf38c8686fb9490f868a1116912467d98a85a32797fab42351e7f8a1c855621e7dd0d3a494a73ec3ecba3ed2a9d5091721e496970b12187c0c8890337c8c45e4a2ad29a186f52d0e20d2afb48adc14e8d3edfe4a48793f7dc342c51a4fdf6ff4889f99e2c51efb14e1bd6286c3c9fa762333b878a791893163237dbfcf2cb)
(br 135
(k 8 13 0x15b434444e5117fcfc478b77f9568b11e55abc24d112dd1e7f9071ff1145a84579014785b90e8b7fa642a2aba18ab3fc8f1fc4ac30d5743a89c622186ab838cf2a262bfd967916e54c2dd1185a6620b2ba9a2d5627665a4cb78687948dfe10628602b715a2a34341c1bea311389532bca1d456eab0796595188bfe42106b11ec45d621fc9b9ea3c679562664707055d4422caf2ea0e422aca14a8991331782adc4aa422344c9e562cba2a441760a4a850974952828b95b7d9c642485321332340c91d244ca4e7219e5babf31071618b14cc8c9d8a0a4d9e5b89b61a47391035b8499c47dadd9e1c5860e29991c860e9d)
(k 7 13 0x1050991be467d9394960a8f24a9ca32ff14232e0a19f4341df62dd5116eaf1f64c86f2dcfb48d42122b72b6a2579b4918a1ac5f648c91ac4fe133231bd8a79478b732d197fc84999621bd2206f58c8e8a20a8cabe6f3fc3fd429b9088d3ed1912305233214c862b0c10f4546a6419e9318b2390bee0e053c8e42a10a1153929be42fb14e92892a84f64e52537c156e9d)))
(k 7 10 0x51515484ad41c2348348adc5684cc856e7313242c42d2158a0e933c86326c41d254dc8c92c2cb748a3c24c28b0b5f966992de4a26c930d61628d3d94123537230b11e4de1ed330f0c58b99e49a465b89b314b790bee0e9d))))
(br 128
(br 126
(br 133
(br 95
(k 7 10 0x2d4495a62751634c9d5ace449d4b40e824cd4b505a605da5acc5bc0c83b4d6b2913747da622d8e29623ea65591649b1c4d66624d35a5b4e52a1153339294dd160eeb34e898c0c97222949863640cb31039ba4d5e41c47d0f9a8b3a9a743d88f4452f371079987b2ce97292629490f4dd4ba4c6da699)
(k 8 11 0x25cc718eab0a15d9573716a5093544846d66b54cc3c9288f11f3757c9f12f4f94b4c3d9124c9374a499508a9a448ba2556116ab186a16388908b67a644cd1c33c7f59a056a2d4ab26a8f8934d652a123e8916699699394a48da249926a44aac1265322cc350b1c14a9119e819491d2362cccf29448cf51d32b5063a8440accfe30c44ad49947b4d0f4b1174493222499878459278baac559294e51622c8945d264e586a163814a5999f65a5ca44d833e97294456626e8b2bc59a7459c6d3252c88ccc31e229b2360cf4b40a22b344d256b2f))
(br 139
(k 8 13 0x21e8916ab310f46d3263b0c0558e69643a256acb11ba58a0ccd56113332664ca4b1b0468f689496369587aec908aca561e4dc5d2542250e90b1d422645067f191425296644ca423d368d8658f6491964dd6e614e88d9853359099a089ba3699ac8539125999f4b94a548c9291368dd64cb10e26c8b37a3cb725246c8b2be6e7b4495d554ad96667d6533215a849b1c4794b16f412be52911368d86f1fc6b2cccf4589357a657f03)
(k 8 12 0x255216997f031a6f746446da62a62fd3a8dad48db4e0616a4bccc83b4d1b7ba643dd6a16af743d9616a9908ea552109945afc0c34c8f71f4587b0f647a2ccb9fd2d6b2981b3c1775330c54d76998d8b730cab23699698a989961c6d2a2244baccc3978ab25e6192f489331b5f86390f4cb0c2d4ab44b2c21eb527c99922ab1672fa4859ad4bba989961c6c47d861325a9871f9d855a2459ce450902479569799b4def11)))
(br 90
(br 76
(br 144
(k 8 13 0x32c295864bd6f1b25e6583fb0c4d96e732b24d96ebb8dc5c58986052add19a9aecb330e36ff19e6591b33d86274589862c4c34d96f1b5dc8c232ff5d9432cccf3fd962ec5dca48ca7481236ff6189b30c46636bb91bdc32ea6247272de5248cb78e89b50d190cf8c953a1d64679365dadc52d9e23cb74eb2d071235bc6e2f031238385dc8c91d4cf7176378beca4bb2745da3cf648d1b5b987078293b32d0727632d1bac984731362b93e1131b61ce427a9b22e0e15d9622e3a61d2c91a721b6362ccae46d078e891c6c419170761aedfed3)
(br 156
(k 8 12 0x2fea72310552e3624683a3c9f07b93afea70b10e2ccbf889072ba892ce0a0bb2293e8711a4fa567eff1372471b8591b88897a16596471b82888888aee4697c6c97bfe7e237232242764646dfe6791b27616b323683a4667b0c2b3118d95957c4ec2e462872316585c6d2a2171b82aec5f9fe1864d9ecb3224bf88826d125987b1bd771b0fe8588723c6f5dc8e0ad3a9c3ca991f9491b247292ca8dd2cb591e22d6e49d658dafe1703)
(k 8 11 0x20e88aa70b0a4c1511859fe24a9fbfc8293b086b785d24c31b26e465070d391a17251864fd7669c46a646498b2c98c446996261a17257f8b746491c2c3696e85a32bb20a2ee229116e699860bb91b0c82a230ba4986370f24a232c38d8a9b2d1b8e869d4d1b8889d30c4e859a049d30b4c47aec6188f5dc6e4632c9b23a92b4d197fbdca9867d8467a4665a0e5bd4d1b8e8a0d0d2709b5fadca18cf5b8b78dd644dd3f9293f65c662e32c48ea69bc949ea4a8cc6e1703)))
(br 68
(br 136
(k 8 15 0xc73fc4658f1b1235d89b22c47a6751618a8833a1cb1bad245252a1866758d761625c18e7a1ed2a82aeca19365b8378c32ec864d98f53439754ace4a19365b830add190615d9ec232434db0c4d98f0b4394313ba4c2c5dadd2a42d1958d763612fa4a731b13f46ebab165c3c2a6ff0f66395331d5615313d1f594dc3d0e2ad1b0ff4d849d1f3dd4d570f82b4c49c93d4e462acaec6d661561dd3f54d1f235d8a8a2a48eba7b618576a67b11e31cf69b0f648d5347aada62534316625d871b0abaeccc3795669d4d96f7)
(k 8 13 0x2528e8de4a53d91a6cd31031ec4a6066f29294c8d364a5a70710f858819bd234d9a6cb10b8d90b4161e2471d12b2981adc3dcb1a18ab34cd62467f8ce873dc81890c3ea6b11a639a4f054d85da170f091a548bc85771b1fe85b4c42d1d4a51b4a8a9a531746e43035b8d3063a1cb18d863a1cb134e2aff22e7fa5e18697c860a19c1ce431b58c3c8d9a62371790891c6d630310354d1b8e91b153a8cbd27829437fbdd9627f2120608f2ae4f0569cc47b90334d1e3dd5663d0485986a990f3dd56416366391b42da7491ee4fd21698f74860729839c481887063a1d1e6596ed32a65b92b0f10e6596f03858cb34c2cb0f34d6e9510b2ee1e31e360cb2bd950b11f5369a1dfe46c54e4612354d47b3a3c9fade37070cb2deca23cc38dbfc918d35b869bfd9634d0b10ba18bb2869ba98771373f54da68f2a6c38dc3e0b39))
(br 88
(k 7 11 0x186f72168cc6c48d7643d8685897455231eecf27e4b99f2981a2242c24e85c8e064852f2910bb48859ff694ba2b198da3c7b8bb30e2a3dcbb1363889b3d837a6c922be9b91c0e53071ee879238a867bdc8393f9199f039492333c164717fc5632cb)
(br 80
(k 7 12 0x2a6466370f232f71eed3186819768590b3fda63dc2ed9e6189b3dc0c4390b3db4e53070cf42c92a3685a6e062069b2371942ccf618a1a427b9c487a068d9ee5911b828a1c8dee6f5d8949239284a67aa5c8e7283c2c8da0eff1771169a3c81891c3c8284190c7b4ac6c42c3dca52b035d8bb2fc5dbfc2fcf683c2da6b7)
(k 8 14 0x10f24669c1ccb05d85a0b1b19646c25d07aeb1c23cbf8d9230a25299eb787d4ca998e658bf5b94b2fe37038585b9970f1771b23690b4dfe1535d8b785c3c918ff5b90b09b2ac4d9568fa9c8e0ed307b69891aec838f6d35b863907296a70b216a9a46bb05191947156164f75383b4d1f1b82848c91d4c54e37055dc3c48cff46e0a35b4e23390ff598b710b48cd6cb196cf408d346c69bde0a42c67c0c698cf81adc43e5e7bb2e8225cd343c559964b976f788c642730b8d893d4cb33fc11ea7d4e725d90b2aca9ade4e90c1da6243232228dacc91aec888ab83b4c67b2dee1372507b9e89b5fc1ccb176b720e6596f21092c8ca5b49964f4bf5bc2c9f9ee1ee0e5b93d484f765b3e0729)))))
(br 78
(br 76
(k 8 12 0x564ff153919538dc14232713150646dfe3160b2117e2325fc5e43030b32ed1a8c8c35f859a361e2a72321eb321ecb04fc8cfe2a659c8e1ec382919186bf23648cc55d9962fd870590bdc438b725c5b91681a1f0713343ceeb35f9ee17f0f0b387a32f77f82bc9fabc2c91bdc2cdfe838711648f30cff1b2a6939539188391259964a99be370f828177538783da3b2354cc383c140834b9673b166bb9282baec9ca7d4b13e8ec8d96296cb23abb8385d967531254ba7d1d106c38dbfe42d3)
(k 8 14 0x87ccdfe45646bb0c79cc2c4a5198b92385c0c9193148e167f848e730b1534d91648586ff50b4c14c83638bf42d238185648987c5d0b232ff10e26d0f244829eea124e8cac4df235d9150d28ca2ab111787a0a8911242d42c7618ff1126f1217f90544b0da71b21e3fc45d0555c6d0b20a87b0d8e2cd2308dce529509124144588b44ce4e2c37b91781854d5691ce434bfc929170b11523a23cd3217f8554e3290717fce586a1153458717f88b8589c9c422e4282a3d868969c1c24646e2e8592382c3c255562466f82a4481a1e82883a3634a3b1790a857613b44c3c7f84aace1642e0e43ca9bfd0b44a2c232bf859394660a4552146c29c2d432569adc1feb18ca0a16f052c61e25d0f21653aad056384e61e30d56ff04ba72c344c15ee22c8c8f792bfc13eff45a25a6cb))
(br 72
(br 105
(k 8 12 0x2aea70f16e4f8f683afc9da462cea64f9331161ecdf5355bdc48c1ee8eb78d9237b812707a9aac2ce7607baea6646a9c6e1f05087478b716ea110fa9a06446ba8708f2655e6b9e95331ca998f0f1539288f4cc6e0a16e6111e5ba0e8b16e40e522a6aec463627d1e995fc2c5f92382847ccc9495382c945f8b327e0a998d82ed669932deeff16e2dd238d8b711b4cc8c53d2555d4e0e2645b9325724a1165da84ab839965b8b754d326916e2dc998d86165a7dff21)
(k 8 12 0x2648f2ac2664648d571b08d2fe2e2548d91ebf85c0c446362dcb37f9562167f9118da852a48c1ed0bae89923ea71b82847c2e062accf0f647897235332323665bfdee48c46d4216e4cc6e1f171ee43d198dbfc11991a65251365b933178dc164221e157497bc4441d1b236b755c5c4ce1e314b132cb7918cb2c632ff8aaec1fe82a22ab8d91b41e062fc82c1c22d4222d7e8f858971630f2162c61e8d9337baad96c7))
(k 8 11 0x81a6455830ce2ab83953136ff658acc5c99bfc1bcc3918c526dff1b1178291b919ff075091b11b91986679197fa5c839ee21f172868cc8c6191730e468cbfe36a14caec7f8c33fe0e3fd96176ff0bb34c9452c30cbabb7fc1d4215383a37052963991b4b95305d8d91d30e0ea15dbfd32d32368191b053bdd1aff08d47aac7f9113fdeea15d8c315661c6c8bc0c55962cb63821e8718ef744c44839962dcc223cb720f2150bfda715)))))
(br 88
(br 90
(br 101
(br 140
(k 7 10 0x10b27eff1fe8d89da86ff8ab1c5da866188891142e9b51449473fe2a2ec8f67bdc186f716b446bb0b3d899c5d0b3fc8b8bbaeaa311448618a19c52541bfe2a20c9d29d9f0f216274a7678ff22e8589d919ec7b88f4eb3e4b03)
(k 8 13 0x13a7110f8ba4648dfe9b24e2ac8b9fe918f740d9e8f389e47f91748e4e2ae8621f172367bbfd36891ee22ecf81a4e48d1721e82a2e91d0d763fd2322e919ff031fef74da64286fb679237f9233fe1624f1742c8abfd8e2163ecbb6798c3fe964fe2ac37b823c7fafb0c4d84e9259f9ed1e37c5c4552347c2c44bfc858871fc42d0e3fa649d5d87913a1bd4b48d33672c22ec73a19243fa17254792753b3e072910b3fd123c8ff4d8791518aa4e3ee3689638454be3da3c418c61868f3fd1b3f8a70ff27a2a9b33846933a8a3613e16ab26685a369b399768911e113434cd0b33ce62b2714fd1b5da661e1768919f33013d129b19ebb31d0c4c956454894db0def11))
(br 136
(k 8 13 0x4f1ccf631a242367baea6425d079988d9ec9f9188a92e8f3189786bdc8a8c72bc8ca5e1e10b3d9cc1c51e4dd1b11e2bb438dc8cf6f74dbec15e718aa360718aa3c3993631a1618d1e38a24576624bc661e1ec4bccc4b819e2a4bd26168c847d264f237baac11e978da2a2848f0ce11f5142cab3990b5452e8910b4792f192662375d3f93347ccf3992e8c88dd7616998787b254992ac1ecc28aa6c8c88c9dd32977bb0c878ab7b91546c284f22a2aec66370f18649e4631e86f73d91b07319ce22468d8ce714482e9c48588aa13cc541748a9123d9c493a32a897cf30f0438f6154711ec6f3bd242fd4c8c99e3dcfe46f74788bd148f3fc5148fa1cfcaca3285c6c4a92e4d8a18cf2347bdd32bb)
(br 131
(k 7 10 0x7faec8590b9193349d5608f67c8d762ecb3a7e9761bdc26c837d88588367974ff5d88ba7f6157c9b42d87151766784bd1c9b618a3c5c5d91acf7d87128b5f0d72791c0c918c32ac8ba46bb38855c8e4e020d431781d1c2e929389032ed33233fd3721)
(br 76
(k 7 12 0xc32ec3fd772124642cff48d762d3191fe97c8586f71173d9233fd3633e863fe1625ccf24667d747ba7e22e8f2fe467f8ff4b8af67da6323fe4303186918ff247272470b8190b3fc859ff5d28e3de4617f03859ff698c848e1e8cb0c3fe32bb14782a2e7f90391a6e431b)
(k 8 12 0x81c5c4dbfc9582e9febb2349b7d83898e4918e57966162468abec41646bb22a1652e25e6691c2dee25ccf0931511733d774322e22f5f919fe117afc8d1524a6c2bcf7919ff0b81ca418f0b3fe2a3fc8ac2e1e12f0b48c91aacbb7b87faec9b30c4fe2e8585a62e79919ec859fe971224853a7bb3e07191171ef23a193626c8ba474344891aec48e0a455238bbec8b92591917a192393c0c4fd2e0e3515d94381bfc409fe27d5324b0391c2e522074724a971257bc8c8a8b5a8f1548ce24552392820e8681d1c92c8e9b0b02ee07153884d95d3f25e4a40c9741bfe331b)))))
(br 99
(k 8 13 0x3dd5a45d2926692c6636ab20a414f708f1ee9244c3e2223c85a2e7fab632bb1258cc0c888ab1e489878ff207178cb2c3ec7db0e363ed96206bf4160e30c4bc947db2e329d1767d88c9193cc6d863ec5d87b7dcfe222249713318df6912224455640c8da22898b88925dfebb0a74491ec35690f0a78bbec8c8628e3173fcf3311f63ec49b14315f6ff444f289658ab22ebb156cb048b162e7fbec445769ab0e0f210fb32e2e7f8ab30d0f122fb0977d90b3ed23411967d9868d0ab32c83315f6898890b11a4cd41858cb4eaac0c24ea4e1641e06bf15a6199642c41c4485a3c7f956ad0de3148d889fecb489251fe30e17071fecb4ebee5232c7da4a65a4465bfe3315)
(br 93
(br 138
(k 8 12 0x3fc7f8ff22e91d0cf2ad0fb8b9ff071173c84ec5cff7db2c7fa2e8595a20f0b3fd5642d4311aa18c385c9493a861e4c385ab485b2e461ff3305f49a74908713c8ff488918d9331e49192a3c4690e4792e2552548ab43fc85a86cf24d3a33d271267fc2d22cb7dca4559f615e7baae823dc7b32d1a2367fbec95a2e31aad123dd1748c46bee5245d0b2168bcdc23e4a618c385c8c2251e167494ac479971737855ab4cb09e41a3cfa08da1a168f61c3c2ac9347856a5d1a07d27a3d2b85becf311106389fe12324cf30b0e24fd033c922ff928fb40c23def230fe23e4648c9348c2c2464aff569033ec7dc8c274937dc2c24cf21273f7dbfd9719)
(br 144
(k 8 13 0x3fc3fd23479331b32d070cb23e1f11067c16061868f8790322e91a22fb19e8ba4645c8bd155d33e230f38d0c67a2e91a4a48c9365867c8e0e48c8b99e91c3e23271968da4a16725126cb8b91b91899132cb495ff1902b5570f889252b43ea660a24b0519e7f91b8b8919f5330f3f8495fe8bc3c8b9fe67bec46cde1bd1e4cc15363dc7fc94919ff1b22e3edfecb8ca446793240e2e2328f7f887c5cff1328ca872312e9b8d845ccf3fdf68788799ec326646718384cc141c5330f2467f87167bed969d)
(k 8 11 0x83c8d0508f6587f8ae8d92a0b0320a49447a664645c6591e8b865c5cde792461e64a23447aa679998cb27a7b8bd2457d439f8b31eea620e2e21775246f7a4a661f110cb8b9257f91b2647b2668f22ecb8884cc6c7fc947fb2e0611f11292ad32c879963fd231bc972fa64888b333e16919ff257bc6421683c8c4cc168a1f6cb0cb4950791d160619e91a3c48aa30309747c3c38923929232cd331b0cf7d88599f0f4cb2e329d)))
(k 8 12 0x11b0731ee4b0b59a6426616495034d9560f699599032169761c1c2cd86879567db2c2930b9290b3ec4da16c3838ab126fb65c542072333cb330c292538598715928c324ab34c855846c95861e532b30b34c9f62cc9b61b3c7f849c2df64949b61c5597191f6618932acb330cff928ab0cf293234d926fb097a4a4a40ce2c3838b34c8990e24db0c3fd664989b61c3c49bec61aad97211328c8bf8893a23c8917f294662a2a71127488c5526047c46471503cc46462659f21088c8e424462a937d91522a49e43070974881c4f3238ac45560f61e62b172330b09b8ba1690a648b9f642e3245e431b04da76467d8498a1ca4629e5f71790c1e06af))))
(br 136
(br 76
(br 126
(k 8 12 0x59ccc94c6d7e26c59cbd130b0c312786a2e161124fd8641a5df6cf061224fb4d887d251b5986107726a5d86f72360977bc3cbf858cf24c194794996321733678f733d0b449cdf6af057ccc44c6e1e117374cc61c6d0d2669490f43d4d177d91b2848d9864a62e45d9efb9082866e87c2c2933b4d61f1b236116cf9bbedeebb18a25e971cc398bf27e4dca1adcbd2ec5242bb7d85292e574a993f2144c7c46c4fced2ec50b3a988dd6d1f11badccd1d30e42bb7f87fa6e614a44e5494bb1416b49309491fe612bab59ca242783fa94b33088dd2427e93374bafe1612e59a045d92e8f12e4cd4359bfc25ca1acdff5b062d4d293d929528b5449c44e4f654d0b314615292f27d123fc8f5d86b3148913e4d4bcddeed3)
(br 90
(k 8 13 0x46cc30cb0e69b9e95326d7e46c3091b2bd759caba9544c2c2ce161170b618c342ce632c85b0e6e30dfecf27a4f6424cd0b2248b8c3a1a173da290b2161cd3637cf51e256a9cf53342dfe22426eb66592b3d464a9abb0b8daec5760a30cff9095d4e4ae92b9ccbc30afe163fd0f1fe1b46f47861cfc284f353216a991250ce55d8dcf42a6ff8d883256a9a3c8987c142470f3990f0f7074788927a5727b1d10647912c37fc8576d3087d0d968584d1fe65a25a6123aea16c32cc65a168d943618ffaea6c1968727e7e1254d996ffaeb4cc24644ced30b04d85acc85a32c32321dcb385b2d2e0c72332c8589f8dacc26cbf23cf68593ed39390b087878df1b12a17c954590b598c343c6f4d95c859a6ff2164647b42ca199e3dcfe4648c7b22c91d4c7f8a1c8cf73f69a3d76f7)
(br 105
(k 8 13 0x10b0e61972911e4d4bbdc8795343e7a4fd532cdeebb0975f8bb196977b84bbdd3ec525e94843ea73d5d82fd4b0f6290f26a27d8b2f0c2234b2186a64be6abf8589b0b325d0227d1e25dfe4d0f6529c497a161bea63991e7fb2def390c3838c37f87341c838c34bbfc7f84fca197a5df7294987b282971271857e5052ea527d8a1847315b4fc9c4de763feb62b72f7da5c1665fa04ff3089f2cce62b67b13efb4ba443092e137309ec599aeb6294285263084b26a5c388ca479ee7625e27e6e977d9e411ea59daa60f2a52ce5e295fecb7b828d4c0a32347d0423e0e23e760de8f9190f47c87a3d8627a572cc4f6671d12952b0dfe790f73ec9f84d1c4a12bbfea646c8f266ff8e90f1255691238bfc4dc677f91ea1619b57721)
(k 7 10 0x79073468f34527262c144f447a5e7e57a3646c4d63661a5c30d164f636a1369273cc848d89b7d861c143ee6a4a4e230d36a11f623e4648e4e795d86146c4b8b324d7e2fc97a2c2ca292efb20a071a9c6e1e46d3f11f53919232a6fb909433ec4bc2c4fd1f2321e7d88f91d4c42d2eb3a2aed22f7))))
(br 105
(br 123
(k 8 13 0x8b2d445686c3252fb13e558c7272ff2ae6611679619f6ad22a7e9f65aa3c619ec7f95627c39b0c61bfcab568891e47d986731862d503533dd6c1e48945a665a9f66192125c4fa16a9ce41b44f9e62ac313e4ba2afb5689705f3cd048abec5dad51e2448f9e4610794fe2ac308e9e6428abec4a62a5dad4f7370bb948c723c9d92f4ee3e7b908949ed6a1b46107b2168fb0a3e798ac942ee42186d28c8c50f67f98e619c8fd48d07107999f7210b592cfe521247da4b291763f9253ed261ec8b2ecfb9f9e62a71)
(k 8 13 0x4587199ce4b50612d65220d1315094a2cc33ed264e58a08385a2cb5106fb44bf44ba7218e895a8fb1867f9f6c512b316723ec63ad5130b7e89f984185261c4fe1c485cde57390c73089b31d6a898aa1c0f6932570b2ed3d9c88910f3daed6a47c95c2dfa41cfb0c39c846eb28347cf47fa3641cff49cbc30cb28fcae2a792168ca526293322cc710745a6693316725756a266ff12efb1f6c526e25e524de730b7e84dcf24cc94d6e0e0611e527297dcfe2abf0711265dbfe66619072d449976c312e25d2630d76fb948ff0c38a9fe2528a9c60e13e27d07157da4c23d2643d5641c49a3d1f11547c3d863ed3354c47b0dfebb3c81e6825a8bb61c3c99986ff22a5dbec558f62ec5dcdd8615663d04a9cccb50f2c38385da6e26aadadccdfe454bb16f5b7d97c7f93e6196e3da0d1321))
(br 93
(k 8 12 0x45454cc3a88f70f22a2a68f87c2c16e3dce45bab2b5878b742c9bcad2911e42cf6798a9fa9507b48d1b16e22493aa2793dad61f050c37f83d9868b8782de7a62c3e363f47b0b5388fd3084f36b0e5218ea8c3c8ba7efb1863fcc39b8c34790f3da2c479fe45cff30d8e6707b418b73f54f1b448fb16933ea28ac3c879fc54d2387c9cf32111e42cf6246fb9f823e46fba993f23691d4c47a47419c87d8a730c53a3e473f8a861c6c23d4e61c8ca79f61b587290fb2f94e8903d89361d0ce279908378ae479ed6a26f0b1539b94e891377dca4a9c65faf7)
(k 8 11 0x5fc2c8aa66456362173346d2efb16661a168d8b25446798b2f19e62afe3241461a1c6197c5ba0c458b74cd1f42e36a74483da9ccf0a78daccab30c2fea70b3cc3c1ec53c6d668591508931a5c7304f44a4a38a6cab24df60f64d8711ee526122586f716a3ddfa8a8f7454fd112b511653aac23e2a1c4b19eea77ea4e163dc7bad444c84628bf8593f1cdeefd18a27d0b22dee31666419213dca720d13157d9072d41f72953861045c3cfb30a95eefd1263f54e44c5586c7))))
(br 126
(k 7 13 0xc734c7918f2f2fd2118a49976538f218ad3978c55fa42fb18e5d89327e8aa74a743a425fc0c9f8a5454e29b8959f73f928fb53bdc1cc9329cc57d92913a872fd2181853bec30c90a969352c0d8e5dc5c2248e986a9a74a78182764a53925242a749c0c53b0d8e2fd2f22b2118a990bf2cd3a25e8344ad452d26c312f8ac95a65d8b5494a72ccc31865394792c6c30e96a9b4deeff)
(br 90
(k 7 13 0xbb0bf3dc2c828bb85dfc5d87105fc548297f5db8c0e173710b4e9768321627cff7d976a71a626cd385848e0685a6cd32168ab0d3a0c641bed4e246f721690a0a7b9ed762465dbdc5fa2a0c35fc567e1ecc34e94b2edef0367c9481881afda646cd3449036790f415211fe5860b1b5d87fc851b17613f5da076994c95ee990837d82168f3890b92a76063fc8d93b055d852cff1547cbb0ff81a5e5fc2da6b7)
(k 8 16 0x4dca72669193f4852633c931fe8ba6e0633c8311a31a4c67aa23fe2a33d173fe429b7d9565998725264ad2dc92a369ca2a236b7246496728f0a72de7292a760a0e317186ff105369173ec53ce53ab70cf40e2e40c61c55ff2508fd4d653ed257fc6e42061c0dfe85a47370c39bd0c48d0f858a77fc6c3fe8a186ff9092342cff8a849bfd2312691a06cf4ec95eebb10b4884bb0d3a8a89d17e7b8f73689330d3a7fc564a2ac829eebb1125d98b2113330e6e2ee4a177257fc555ac705ba1c7dcbc31e4a15cc59cafc9ca4af71239296e9d236979062b4b79b8594bcf70db4b06d4eb1e4b158584de2a90ab4b722a8b15ac323690a2afb18a36a647b8bb9092f3dd212dd3a2745912f25e8f36a6cc78ac95fed3)))))))))
(br 124
(br 105
(br 131
(br 97
(k 7 10 0x109132508994e95321121528a511eab242a34481e4ba3693b215087d956ada8d525f13a2670f54854c36122a46d142529293fd531d20a416ba2063a9d152368a0a7f5b14191ca53b6d909c41b556156a69b5420ab40c853a2fc2a6451d4e21fe794cc855301)
(k 8 12 0x132284be17f292650538a029d25e919fe574ff3687b081284f75b40424e0a712653b210e28092128d962fe160c6fb0cb3ca65fe28c8b12165946fb265261f65f1c5010e28093391c3d0ea9424458809e50528d32404851c497a6421471378774c9e4a34e8389972f202294e2405327921c7fa66a354897a2c97a0a991462a32f414e2405329d01ac7991b2e7a28a28672a8a233397aa61e1f432c71449426d093658e256cada9f53458389f465cf666a91331f48b38a745763a4ccfa2b62bb23809f4f23fd2f06f3fcee794ea664244488aa49911aa1222549336d15b3e88728cadcbc4bcde918eaa98692321c88a46a321a22cc71b6db2f469c43c8c663a1a48d1136838c34889f5520f26f4cb2e12ab))
(br 101
(k 7 11 0x42cfb3fe2a849768901b623091113ea42ff21227321214fb0f44aac859fe7d91241455c3d033fcf21e62aa503baae1e27d0343cff90887aae129921e4bc90a4628c7997c3d2643c7922a848f32f858576429910f0db214989351bedfe48cff10d979fea34f92f1119ec2490bfc3e8a8a233321b09978511323ca041f4d684c467a0fa9990c3d56a9)
(br 136
(k 8 12 0x132a3558409433d61c3c619fe284997dc845591d0fb5fa349e90e6d528fb2eca530c97a1e7faad122ac428dac310e5f88f11ac7308db0b13348586ff0ff4dcf651bed4315046cbc28c859ec3d5614e5d90e5fc2c97a6e63becc3042cf61eab508518faab26e97bec2ae7b0b4cc245f9464990e25e4de7b3304797e7b09558874849dafc4ca764388755a8d8622a84cf44f61e99a128710f4cafe1603ea3c994393d9090113e27d573751ccdfe18e8714513f373fe429910d31d3e4750d6193d25f6d127377fa8df6a9)
(k 8 14 0x2663698e204a14068a9d2baa94542acc7a0a6250c2442d3a4355284a2a15b82a7642fb1565d91d435528abfc1bcff21c934e84dbfc9310638a025f9765398e8754986131404d68527435aa4a2a7284a422750b4f6627955c3d0315243a46284a921e5e0714495d54a2c388939266d5090a1c5530926446a6a1e54a404fa1f48d848714044e9dd333955845ced2b2ac429564ea64479564ea841c5015587186aa586484a121e8727c143159b90d2761ec313a8682a61b091524ec853f2f7d8508e280aa45489d4cc84999f661c55fea3))))
(br 99
(br 101
(k 8 12 0x14657c550910a56c85f6892064b903222a313f50e2e9dc85f6a90fb1f42ed038b9fead3c8fb8a845cf30f12efb54a941e50227b3327a979e47d8faa3548fb2bc998fb51aa62a20443cff3e887a94ff569e49987d8b91d0af358a53fcf27d7daa6422226d0f2ad21a3e9217d92187aa612ab0234ada8c5e3211e23547173fcab29c5462e53a4e1e4140c68f1fea310a938b93b53c3c4391221cf24ed1713f1e67aff42bee42234ab12624d564cc57aa3171851b0f08514681a669f2a84cd069f9f91757bee2a42c4989f45e070510b479270f10e4fbee12b1)
(k 8 14 0xa9889621433cab484a8d570f15684a1f0701029d55ce55a50ca524c4cd0e5faacb10ab2fd1614d58c3c9b95aab99c462a2c40dea117f115587958ab6130b2664193e49c21f21a9cdd335596217e84a429f084a2a715f95b4cc38cd4a52668a90a4ea0642ab11790a2a49d2984906b1a1858aa42fcb1a1856a1cb199c5458c2444942548ab4284f93750d3355a163a4cca913355a155b2188821557211565f05b6872124333559c60e1430f222b112188838a8688c851552c5c84a428896254888c862e9f0a19393941e424ce1e45438c854a425172428aced330ad908af99cde22ab088cce2a13e55aab332670790bfd46fb05198c7b42cff4e484ac426efb51a7d5a136498f6a5962484b17dc5c9d9177da7e0f03))
(br 93
(br 132
(k 7 10 0xfb43c48df64349d8790508f87a855b3911f1132c25cfb2fc4ea84be2344ea1b0f21a4ebecbf389970713a4191a13b0521a832353221e7323c38a0a51a7542b7038a761e24efb2425094b2fd2138c3d5a3ec2dd3a48cb74683ca845f9c55b0f9c85197e8d8892314288921286475b0a32430f52d5b959179983c9467711a63919c60eab)
(br 138
(k 7 11 0x2b4878ff7db2d11222c30714855a88aac21a1b5fe8387828e871722d560879ff51519c47fc444ec85f6b70ff5694611e6d274791fead11e4e9fea3618294f222d7ead10f619f6a35582e9b448cfb2ea7430cda30d394ea8d6ea12222524a5fefb6583c942ad0ff50a8d86285010fb36c4556a9)
(k 8 12 0x2dc45b0cab11e7f956a110d2ad169915a222ff9f95e30cab45841adc45b0c619437d91657aac5b956618c32ad162ad5ea136848d1ec31238394348d5aab0c6ff3cc84908a1142c3156126a161a8c999c880a8d050fb38c84484714053250ce56e116ab1217dadc38a02c383a74247070a38ba46cb869074e83cb2dfe26491c1c7d888beea2a35589910f07242ad0a19f8ab3fcf2a361aa43fc83b0c829f61b542b70f245a66423fc27efb3fd46c35490720a08f34a85460f30f242fb83b0c21e7d975421f68ba8546272a182add3b03)))
(br 129
(k 8 13 0x40c55092744f99e09d50b3d462848289ba8d430913a275420a19bca4cf41502fb5bce45881c5630946901508cf879175f8cf05bca49ec5c50b3e428116e28b294862e67a75f707212908e64784f9053ed6e67c85022148327a23e9a79117319028d58b2c4749d49a2e859fe5888e93a50c8d19212bf137329024ebed3e10232cdcff0a19bcf45f8ca7d4749d618ada6e7f88aa04ffa1946bf0813c9461028b5fb0d5a17f171234dac42661e2c5f6931465088b5f96d246730e2650b128ce329275f69f1462c4a34b87113b018792128c4a5465f1624a546717d87d1368116b54e3e8ba1e8b5fb0e0e1e4a31471742cff12112915f1790a05f63ed469f12e2529751923102fb0e64094d4f5ff0f3cb0c4c90b48d171ff1d5361e30c4f4ca9f7dac596a9)
(k 8 12 0x58a8c5096e56cbc54c442c45088558d6cbe1414c6971f21b330fa4e91b5b38c1c15258c8d5621ab12469988558895ccd52ab87b2c2ae5e43cab41441a84b15b8b12fc8f162ab888b727cab156a921e55d1155ac5970b0cb2527b918cb859261298395a65c8c8395a65ccc58a8d3e247051422853b295b9294bc4ec851113aa12c59e162852523c9c4a0a0a54923469433924251942b7142588a325f5348c86ccce3071215488558b2c589523689746c4556fb)))))
(br 88
(br 99
(br 133
(k 7 13 0x14e25e028525a8a91526b1b097a3ab29ad0e12ad1525a8549c62a80c1c2a5695a82b457a3667498a8ad84c44968715047d45ca78aa1283a4c7ba06829567d8a72ac9329489879191178c9f6911564794e5292614aa7819e65a2acfb549191334f87357bec54aae2a22b2f3fd0f07b18d22af0f6a72064c511448a98aa3d6a2445aa3c9311e489271526a498fa2ea2256a2612cb)
(k 8 13 0x41d1712eab04fc6e2e49c0c41d562233b24288c5d46fb20e24c49a950790839aac8f5aa12cb16a548f60a98ea5b011071942890ccc73568548ab8a9f4489194292d54a2b170a18a9191e4a94ba9d4620a94a331b81890c6c4ce2a12d38cce4307056cce428ac4444a329493f45622831298d929968a50f73f0f71b156b6c1e4227f21152236931127e54a37298aa8df622b3b45ca708aa0c6f8b88d53854a2b3b10a8a9531749c3c4f90749883a4d0396c1424e4211321429214662a1f552ab1298d9299688327683a7ea39088ca534311b50d564b67623652a38abec53ad596ff))
(br 84
(k 8 15 0x48ca58d94d65c3c2fe3665c0c485961c5294045ab2c133297d97f1b818ab24699097295233890a25d234c8972fc91a66031b236558ab80c1c43d194184ca6d6a22556cb7bc747b9092d44756a99086a5d32c31ee84aae368388786f22aa6a3d6b031154293243cb5a6bdc91a7a40d5948c91cd65b0965c2c51a36475962d48e8999ea5323061a5d3228c4ba66532d133190998c846e2e4cc848a913295ab2e06246ab242c327695956a30a4c8e428c880a8c4d6464ba6495a6aab96843a8c4ad6a61aac29ea3c852e12e5593662998ec6c10ac32663223b315a88f0c390a2556cb7bbfc22497618c3a6826d1b32d873f8e88a9f6120cb9fa42c31562acb5659f626e25e9bbec97a46abaa9330c73726f3b5ac8465cfd871d0c35aa3227f517dc35ef11)
(br 90
(br 129
(k 8 12 0x431090e329829ec41a24cf0af82a166792d2bca4a1a40b0ccf94d3411e2055e7b9188104d4cc8d3e4a5094856e27c99129398eeb78582e93227d47217f88f28c970f63fd2e4d25223c97909c44b92917ea7a6647011294ba05871b10191a5248428c9738ca44b52991c048161c1c09287a6c94a3e4624687a3c48c9287abe1627e9b0de124a30fe9991a3d860de91a3d9e22491a1e994649093f8689921a494d947297f92929a1cd1a535229b0ff399053fcfe21a430e72d4259e995b92933c90a32949214652967a9d02cb)
(k 8 12 0x444af15eb7111268b741a6c91a127b87fccd23839238d86988aac8da225b9fea31468d8416331b41c3ed0a242992252f117bb0c48cff33d328c8829bc33d32ff20a679ff19445ee33e12cb1072328f55847aac976184ce32af2330d6588389788aac889114bb0c5387b33d1ecb7ba044a48d96f0509790c45f616f498591b4444251e3fd1b435329b2222a3194250a1013ba5d32ab20a8884ad5719236997fa8dee9f))
(k 8 13 0x3fc912163294cb48ca531502b632ff42882cb47d2b5223fcf3214248892996a2a0fb7f8fb82a448ca147f9e64284c348103fd3297132ab3ed0a25cbf10590a22fb4890744456a230542e129f1117da162149165915214fb10aab32d022ac9091588bed3e08524596cf4450b10d3887d888659f6cf0e68d93555c2d0a9f8492142484c2ccf41c2348d919a6a0d2219f1919f297d91b33d0584adc84915424918ca1e2130d20412522246321e4917dca59e13f0982b2e06af))))
(br 84
(br 97
(br 136
(br 123
(k 8 13 0x369f4a8a2b1d2b4fd1033714a25cb52fe9a439331b132ff1152d4992963a25caaad3072d2a53e89183296a811461f4d1973d369faab0cb9e8b5214cb8e90748d3b569fa3f491ad5320a240cec992aa7eaad4b2123226d3b32e1e4749dab5a69189dab4fd7d94d4ccfb0d345976659f75310e464b51f6654cc8e6e2d487ccc4cb4dff3f0ca2946db48519957e4ed4d29a692656a2d5696984b94b1b08925d0f338c89d8fd4ca5c90c1c90a94978a734d0e9dcfdf70d)
(k 8 13 0x28546ff48d1910e29546fb2fc2ac997d8b52fd5b0908d944a190852aad465f88126422d973d07305f45a055a9ea1c27f3732e7a4ca8c4592e2b5024c91b264458fa22d5a819fafc9e9154fc998ec856b0f11b8c8bb17e2065e4ae2a2fd4b1b043c365e9490d0a532ca5462641fd32bf132a30e625ca140a1e373f7d88b45c4c94a4bcfc4c85f25ca5339973d08a92e819f817d1633a04ab0994bc6e7a8727e2acda4fd2e236652ad4aa3025d3252c6e7ebf87bf45290a0a12d6528156907144b54c8990ab2661e7fc8445840916ad9495629d332f3584f61e81115409f641e5e10d40bee7e4754d0be53cf61e851f68389e9461e994387d4348690d4090d28a147d88d9450242d0745ab4a28459070f9f8512d642995f886cfc86957070898d9570f29a94956ff07d4ba642ac4ce6eff3ea9546d3))
(br 142
(br 128
(k 7 11 0x5fc0c90b4cf72421425ac85a67ba047ba942f9034b92334e0e40cf752a8c156a5205eecb0be8385fc0d2e25d19408a31ef192ac4b8ce51afd4afd091a0f2d7b84ba8c8dbdcbf818bf2d48da067fa5c7ba94818b54bdef2324669c1e422fc81a5c3dd7ea541dfa99)
(br 144
(k 8 14 0x2243dd0328c8c970f7919121ee714b8974d44bbfc56ce3238da8c8d9fe43cfb448ff50d1b91ab4568d3236f7388ad1c491bdc38b4eb70711b4b893838838a5a9ea34bcb5fefd142285ee6992325d6a1e4a117e48d37509157dbdc146464be2ad325e48e3634d1b4f84545ad55a3dcd32147b85f6990b5b0ee7d9c60e0f783bedfa40c7d84f3fd56f71ee3f52eb565a042a63b916ab7b92d699391c54612e1c556f7658ff0f2fb07d2f906156453887f9f5972d7ea9481935878ab236bf196b57f8f743c65a37031a64adfa0eb692967d96b5b8dbfd2e237033dcd33f44e9fa7921e43d03106fda7826c6dee65cb54a0b3c6deeff2366591b7bc3c27cbf3fe3703918f71a67b9c47f87fbed2e3dd5648cff5a8f740d7e1c5a75b12e2148b5ab2e0e99)
(k 7 12 0x13f58487ce5514094298bdc2048987a0614499246a8a72817bab487a067b85f4c8614e54aa31022060609728cc44b9fe9908998a9440e629fa05eecb1ee40cf77f9323dd0226495bfc339967ba052e1028332d4afd)))
(br 148
(k 7 12 0x12316a5fc1d33090811e4bf56896a429911b4091b90ab446e4280a8dfed30839e483c85320ff27e3683a048da0f215683f9fe796589092d80a0e991024550745ab57e2fc2fe0e9917ea5196ff51c0c2668e3ed26464fb40890bec1fce251afd4a14abf8583aa5c40ad441c8da5cea1c4cb52cb43c97e294755194240c4b9431b40c65fefd)
(k 8 12 0x975fc0c5f9fed33dc7b9424c46d1fe91916f75f8bf4252169ab4a30ff7bb2c659a67fa123dcd380c1c48c939885abdd0f408fd8b881a1e7b9fa812066992d2b50d7b9fb317f8974bcbf48cff45e021ee650ff7bc64ab1eebf206194bf7bc8c5587fc85015f83285fbfe5b0169c1c699ee84a023dd0125a83a37217fa5e6a9917e7b84b66a86bde5e518ff7e8a31fefd21a2ac40a0dfef76590317e55bf41c54627497a372d4c8f765bfe424b50312d4c996f70cb28c839178dafe0628ccb7bd345f9198bbf602a5))))
(br 82
(k 8 15 0x43d56837b8834b636991f646cf74ca8c5da067d94640ca39b8812065da4506fd1327e83ecd6d39788abec9951847b4c48a0c9aa56ab7bb2c0e2d399a2e7d87d45cfb0718e87d3ee52a38d828df6c71f638b4e0e10f69c742752d9a85f906bb14f51deeab0f296b4e3b1b0a355919274999f6919ee94cb446d4b53cfb54e5b1d69cbd32464bf12e5fc0c475535faec4ce3aab7e8d30fd8eaac31ec27ec5c1767bc3e3a25aaecbc53e1f1d69a6428d8e28c1be5e8ea4c9f69bed97211768191e176f74c8bb08bd34fa4cc6d4640c28d2fa6c3c558a9cb532f7659fb0111d1e8da8a865c3c51bed8e32c9914655ccdee22a21abf3dc8ec86d33311d90a2afb698bf0f7b4c3c5d997193edfb11)
(k 8 16 0xcb20f0119683c850920e51869c84a36595a4b465947193edfa40cd34242027d29e36819a6a3212cb2b48bbf4eb290f7659fa1c4ad08925c8f3890a56c6ccb1a70713396bf47e9073f54241c852b4fd5aa064217c51a5c45e0e28ccb3dcfd2f9a43dd967ea06031d123408f73f6623de0234c69cd47b9a69f028e971b7e9237b88da5d0769c76429918e7e9a63f44cb4c3edfa69cbc8aa1e31cfd7da46475a65ac84d62ec7d96ac71538dbf4428b54251e4cb4d0e31d093f4d30be2d4da691a67ea654612f1b2670b22afb48cd35f91b42cd326490946485a6b52162b72169ccdef11)))
(br 128
(k 8 15 0x33cc316e67851bdcd33f586a1014b054eb0dee33c23b077ea1e4cd23184977bb0d6a41d0b2dc83a3a91b0cff5d8a9a17073fc3fe0ec369a642fca1618cf2aca119681578cf2acc319e618c348ccf878c333dfa990993f59e2bd0f5588b46d0f61a056a1093f586a10c37ea6577172160995a8b58bb0d0b7e820a9d2d532ab08392e4750590a744ed1b4bad532c37b84cb0d0b25a90bfda69f1351fa908fd5f947290f24e96a46440ca5fb1d0bb28cf212e5fa2ea30bf8eb4dfa121698fd5fc753a41d232669688fbf40ba8b206971b9887ba5a29e7727e431b91823e43470bfaea5b3b83c756a99618810bf4c94329065c65023f4b7242cb28ca194abc1964f8a5c85168f4c9021967ea042fca32365a4863a08145d2dfa9994ad59f0317e5a9110bfa9c6d7685a06659a6508839a645e36ff42d56c7)
(br 132
(br 103
(k 7 11 0x1173ed0b0af3f5117d9969f14683996948b725234a8e0b0302d5867dc84ad888c31f644556af4f822d4647c1451a0f2981a84459234453e3dccb1ee9f40d461eeab28cc324625ca394a22cb0a32dd970313365a0685861c2c90bec3ee0e4859703948859f6fd88a2c266fb20e7dc0e52143598580e69797b0cab0e2a39192342c3f642fb88a7d6a99)
(k 8 15 0x1111f698869cbd2e91c84579a645c95a5d235aa7cc71465797663a845f903509032ed322eca3083ad4bb4cc848d95e3ed469f8890b1769fa47171f62449d2470b57a7c2349d1b53148ec2569299c89a8da8d11a5fc8e362750b23426c46d0647d479b9ed0b579b45aa7d422464c69290ad5330382adc1fa5d23529176ab88a0a1152ea0ab520abb8b89720b1b3dc2b66a0ab42cd52188b4d3e4a45a96e2fc8f47d4648c9ead63705818b534cbb05fa1a90ad6522d45aa85314860b031ee2431b81897a1e8925e161074291b41e06b511283aee2e2ecd32d48d10f50956699075aab4fd16a5dc5e228b1314866a4860a24688bdd4622497699032072308b8187388c1c46c90c8e0a3f622975aa7d32c3))
(br 136
(br 76
(k 8 13 0x61c8411b3ecbebf33cbb8692219e61a142ad86bb90bdc48a42d306199f492062e10725d861868b3dd9e5d11630dee10745b0da6ad042bdd8630cab3fc47bdd9e1f6cf10ac334d3f1d9088dc145199620df6cf0c63ee7e428772428b26623e8da2a42632766592f485f73f4b94548576c386ad427e7bb3df646d0f05f19e8342bdc3ee7e8d94956dee9761887832a95f62152ec351976698106f767bec8791b4b90f09797a72fb7bb0cd3408fb28c90aecd30f634d4a1a6f716b214bb0c16b0d7ba1626694c8412e6724cbf99c35f6cf4587bc2c3dd9efb0f76785fc6c8da42f74bb0c7ba362ddf6a312161b4d3efd)
(k 7 14 0x19e2d586f73f4063414ab9ca330f1fe55bdcfd61aec2d42ad12949b4fd61b4c30dfa3f57717242578fb242ab30dee16a7ea6a3f46d90b0da69f1053dd215d890aec8328df669890a1446e2e53bf556c7))
(k 7 11 0x1fb171a69f19e16b0520a6790536a8d6f031fec70fd8b855986f72163f5fed34f8fd46d8e0a686d42ebb055a882ad482aeca38badc416724d5058db0e073719e978ff30e3620a51c0d6e18e484a381bfdfaa7)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1.H3 :=
  fun r h108 hp hmid  h3 h15 =>
    OMA.W315FirstRed.closed_to 122 (by decide) [] [] (by decide) OMA.W315FirstRed.r_bits122 OMA.W315FirstRed.b_bits122
      OMA.W315FirstRed.closed122 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by cases hq) h3 h15
