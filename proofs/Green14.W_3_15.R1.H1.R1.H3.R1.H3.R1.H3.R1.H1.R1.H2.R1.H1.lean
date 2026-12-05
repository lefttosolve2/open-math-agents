import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` blue, the next red cell at `p` and all cells strictly between blue,
has two red cells `217 - 2d`, `217 - d`.  We add a red cell `217` and refute the resulting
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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 ≤ x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = false) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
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
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hxp | h217 | hxm
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      by_cases h108 : x = 108
      · subst h108; exact hr108
      · exact hmid ⟨x, by omega⟩ (by dsimp only; omega) hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR115 : Nat := 0x2000000000000000000000000280400000000000000000000000000
def rootB115 : Nat := 0x7f040000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([106, 117] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 104
(br 132
(br 103
(br 137
(k 8 15 0x43c0af41c3cf34566b674cc45c7bcd55a79cdd5b12f4d55a879e75f0a9658a94f8b7cbd3725f5b0f25492f8c83c96a7d9ad9e7225f392a5e63049d0ab4893b0b22b352a5af4912d515354555a0812455e42953356b82a4a751cd61e21e12f35abecf3513651c2d199cd4c4d84e8f3356592d22e0fa4e95a5e9ec35a8ecf354f891aa445d470b117359f609f318fecb152579eca3b3cd6724a45594e0fe3ea8d97358789a9ec5d5259aa8dae42c2b4b54952606b5ab5d461ec6b53cd5e74b02c4f231d1b6d4d87b09b7ddb5152524de730d548ad43426ca33e89b20ca71ed3a51152a587dae9942b4bd24883879e43d8ee13e7b38ad431c9d4187f13d463d8ab28cb3a0e1e4e4b6d2d5d92a366b47)
(k 9 16 0x10f0f386ac48ca7e4c4469530d8790d8d90d8ba8c11649c6c2f516f39082330d79a2d623cd312168c9644686f2b2692c5530d518870c749cbc79ac4a3122435e631d5af7478911ee9315aa312f3dcb13a92f488f72c48d22a869e55b2310d548f71e2a35e8a958bcd3621abd26a9189d28cf34e632b12328697a23d0d58847ac617591463ce4686c84058b1d1f5151e462f4b92c4c779cbc15eb92b64a86bdd07371363e9374e8975c824663350f191a6d7a2b42f4ad4896a15a3faaa5923d3b3514691a5e9b9280f2ad9ba6c7b89ca14792b5461e56228c4b9c56b3523691a724844591eb115aa39d8ad3ce6ea98692f2a42048751ab421a6d9c9371c48f5493ab18cb2c13aa7216bd21e4de16b54389d08b24d4ea913e53936bd12548ae64208146506af24c92a6e5e49440913370a786a6e2755192a3429c43cde1aa90fa4e925469528cb05464b48b89b91a7420cf348d3a48d47371352d57a42e5b3128e15e5b52f234d9172473f23691d1c5191e48d3737549171072311242c6e6b0d06d4d9521f4a70da834dd464bd2e1f48f22a9b26a48d2f8aa0d3b1958b5c4ec97d4435d3a56a3aa90b14794e23c9f65c666611eb113eb3a32cb0b92f4c79789758a6e46222872532116a26d722d55a475532f498a91f426a4aad21642e92929ac92a3c568915ea6c4745ac34ad548ad35cbd4693f1131d244ad858ad8ca9c5691d2b55227c43ab632cb51c7c96a3e2d63a196ad136bd27e9ba3eb543824536b912d475354b8a913746ce51d49ad4bd0bd4d8cb15246ad526ad97899c445495b15152122b92f537237b84dd1c23e662731991a7c40c97a6a634e831a6d2ead11e23d564dc4bc8d36d71234d88accd239a92f8ca0d62fb))
(br 133
(k 9 13 0x3ce267f43c4945ad666e564b12a70fa1a3c8b9131cc935391e28cbd0ea399262754689ad4ef1f2324b481c94ac8759f91ef5a18a31467ba6c2c9ee831039288b40eb27ba3e6e4b422ea9a06ae4d68ebd2724dd4745c8b9a9f44d8d74389abc21dfe5787babe6e2c4968f32b64af704492687ac96226c5324cf37bcdd1e26cab48c5596273091438ea55a4e3e1439cab4f328e499391e254a45371f2862735751d4335abe26c707fab7579d9679f8878e69d4744ecb6864b51d5666e27f2915e87cb5ea2d48d2bd0f2b4568f213a79878479e55f4b15e59d432cf4b87a8c43d1a3fd0f4ec864a2f45eab22a4a7878a956a1c87993212c42248d2789ccb48ea24ca5e8bd234274b52f5031d53a8e3e4942f55a64cb46488ba6e759c8bda3abe26b317a2d44aa9cab13ab1478bd45ca722639926ab14e6091d548674eace3e1633917b4301dce753a1aaca589da1ace1e16649c9492a541569d28ebd92c844d5294b5eab12a61d43aa4d664592d8bc4d5ed7)
(br 123
(k 8 13 0x479374311e48d361366327e872526e18d0fa1c343893932464a0cc60fe38a7cad32456a9c0c74364a0e6a574ad435522b410b2d5ece45ed1d371321a588f320d5a061578324ea7f56a0c23e8f589ce86107370834f95f1311e5a88756bee6a494b51e622686a4a6141ab51a27444e8eb51238aab536226fb13620df626c8389c546487d91e834e88f46bd447ce29b89b899134dd070d54b1c2756a11f0f5889d4b50d29c2b65a86a5c1e70d5a8934549756cd4e243cf314387a8c64ae479836b254650d3ab112e54d464bea21274b1233925d159aab4fe1175c97b3923e97a2ead25ef34d864a748ba769aab447e7645e6a21eb594c3552cb)
(br 138
(k 9 15 0x3242cdf62b459b2459b5e0f351fe8ba3e9b0d72b56a2cd92a9091a6d6a5e91f55881a6cd70fe359270757857cdd0747d6607dcd53ebd2d4a913e3fab5967903fa0c649ac64a4e0e13a569528310e9b47d8e2f4af6b84d8a949ad4bd1533f88749ab59641c8f8bd21c7992a6c43aa44ec65672f10d8b92345d3e22ed7af89b0ff0d4655e137254665e3243caf45462e59a6c32c43accc9a88a79daa464967198fa8c94857ca68e2d4ad13ac997894b26be13b2f8c8aecbc4e9473a99329548c72f42d43ca74bda3a7ca4a96a98d79b8ab2f68eaf0d71aebd3253e35c325171b57d7c6b94735d7b2f9ac4c2b4ca32cf227465ab592117598839b9966bc3431ebe7fbec20ca732cb34f81c52eb35689d6484ea0cb36bc1c2b53935cfe19cbd41c6bd7d3e1f50d063b3b5d5e2f65f139a851c5c48e929bbec2ce5e4f85ecd55f132226b9462f43cab6a31f14727cd75ac35363244f9066b88326e8f64a7420f294c4ea4c53e1235ad45ae26c9f35c4ed3732a0e730d5489988b8d95f89cd5232a22b6a72f1064b46594f0d4f81d47347a759213a4bacc5990622c9d47b1c438874fb2ca756cee32b1)
(br 143
(k 9 15 0x13e1fd9653c4c4f98e930338b8b131a8c222499d451ced5624d8e8d065af51d998c732c5caad262b43cae4c90f278af54615a4e96a63a4c5eacc2d4f63c57aa32525ec8d3629c930a75aa8c45e6649946ab15649b1c29e969798e4bc9329d2e4bd3a29d46b346d444f8b9518b517a9f6591121ab52bac10b525eb2bd5584d92eb52ad8e4750d1467fa6cae87586a344baf5661c45e9cc4fd6a5ea6c6087b5aa8c5196a28e775eaac478bd4fb2c5585698d2ec723aae9fe4b5251ae9b5eacd3a3fca2af432c9baa9935d0ff9ca530d16687cb5622f4599d49f4749096251c343c4b52cd3a5e85ea8e3b4912e4e888d65135a946ad53d0c2e489b1c53accc9ae87b29d3a2550f3244a94e8d18e598cb4f8b38787b32d929d196599261d54eada285994f3b053ced6232ca7acce4898d7518cb0eab35387535d6249ca61a24c5598e599e463996558c749a542cd1253a8e3aa90ab1d63a23ca325c9f82cd0a9f23c979d8a308f65cee730d4b5624b4519671d196918ab28e3a7b166ff4e89d12e51ab45892e10ead51c342549d51c754f19)
(k 9 18 0x10d12f2d0af29c90ace764851b2870f44d573521a1562ad7b358987513541af4ab8391b25aab7d9214c50d53889af4f36b9fc20cb34e8d720ca7242b386aa42476d2cc91bd50d3a87f7991b0fe57c4d561eb2148c9a8919d61ab52472d5ea6c8993e5e9f623cfb13f136389ba3c24a6b20d930728e8882f66a61444d71357889b04b52acaf0418d69f3faf5ae23c44d529f0fb44d5a1ad7a7f6592317a26a27e8654b25392f507130d651c1f66a96b248bd55070713a96a3c106af27e0e27df647aac4dd1e2bc9f1ae261fc8da7cff23df6c703ece255ad4ad2ae9d0855790744cfebd9a8446868ca7c1570744d43388fe8cabe5ad710e3f88ca74a94f89d4b51ecb58889844d0e3cd03356bb04b51135aa348ba32899191af139a88744e4aad0a1cd49ac5d21496d278844e6ad746af478a331d53ccc5794335d7a598af43d0308f579962bdae59d2c579966b9672f928ab08f3d8d650cc941abcb383859cbdf626ca32cc51d666f18e5597a7f1ae59c3c418b5324fa324d620c7b6b966af898c72e483aac8f0835590d1966b9d5721d51f5f20e7d98e6b9673f09b5a91d5488d2ba8eaa5672f10d9b93521aa98387d28eb328f0d152d789abd264350f1e641d0d87d6435d82246d75ea544362e49416a87548b346c361ea30b32f4a19531d839070a983cdd4386c84304bd08b6bd7cfe4d5432cc5ac3449b5d5e1474e61aa90772ce96a991b3587c4d4e1f689d749d1361fdae4d4ca5aaf4898af25e0e4d86f106af4ee872d1ae878a724c83875a1a5ce222683cd4819e63ad0cfe1e66bad53632c51e1ea71124b879cec65ab70f4790327f07499943791e35ccb29e1eb554c356329))))))
(br 120
(br 137
(k 9 15 0x4a5391392c9e6c128e79b155651c54c7445616ad3cd8e2b4f36594729c9b3ccd715acbaf9fc232ad2d5963158f2f027642b39e9314f42cca760ce63a296a1aceab0a33297ab39689d3142263a9cb045491d0cf3924556c713926ca98e92d64acdeb1f0a9465da4cc54c7dea9f16a2758223e9d11f1dc7f4ea8d964540be3bd05294ec7c94bb44590e3cc3ce8e833fb15562bb1f182ed31494850ca93b8df418f9254a68e9d59876ca44e9251fd834316a59982a94645991b3cd16c553c3c54a322a543464599754748cc90b32f4de91a9c54a3293949198a84bc2bd0d929b24697a3a50e42284d72ce522cd039eaa51976892d052f48c4e8a12549176ca4929238a8a2c95da48e5a351da8c947282a3a74a08c9a2bb64a969238a88b0ea244debd0baab09d64a1c4b5ea83a4e53530c94668a96a726110646c64cbd474588b5387b50c50e5347093959595ecbe064b4508853aca5eb3d6293d4a4a3c845691764cb48ea5a8c93d4743f98b2d4666e156908eb1da392d8bce616af)
(br 131
(k 8 12 0x559662b5972d0c52f55626476aa48fa5d66579972915e5694e4e8a762887a7eb332ddb190c53b50b166559971f968af2aca70c9578ad54acccb8a9411db35049abd92c59291f15659997151663155f253cd2c23ed73cc8f43c96a52bd559254645e9db29578bd65a54768bd40d8a2f515192ed418c518b1515b1949810f1546526ad65cbc28685a747d5792d29ca3a829aa2a948f385a75662cc87aac599572d6282bcb3a18799aa74a19299aa9c1fd22598a3a0d5f0b0f21e55659b157b21)
(br 133
(k 8 11 0x33c56b1c23abc5798e8f1822a4ad6384d9073d57cdc5653a768aca7441abe7a1e687cf450d2a51c7582a70add5e762af679f83fd3a7108f629573fd3a831e65653187a3aa7a18a31e69ccf66eb30c712b3f5791e23aa9083106c151b3c4a94628d1e41abe6e4a460c754e193291462bd3f9ec749e8a798c3d66f523a7989ea3b43398bd4d8a723b175183bd0c48a4c9ea42f328c7993a5ea5439926485e6a75589b2ac4dc8ca48a92ad2a7309143a423252a936392d25a1da56994a7aca1c9fa6e324f3a486093af353cf43b4795493b21081264bd21c6f2689ca1ec153a8d671f)
(k 9 16 0x26aab15e8cbb462cac4949ec653a1464ed0d2b0a34ec65da2752b56d8ab31194e88cacdda2ad8a09ab1686ab13a76a8cae4944a88bab64a60a8cfed71465989aa4a8ca747f8ab2c4f93546491a72c55784949acf6a641a865aaac458f24a9252871941abc26b3146441c9582a36b895a7cb3a8cb565b3c469225497a153436289ac95192a62ce96d70ed4d64a13b3d8cd0c314e65052927b35419292822366b3d182ed59cad0e19723129629cc50e32f34a88d1239ebd460834acd1b250439da67cd6871951a9c1c4951e69f678f32545e88725295629cd4e08ccd54e495351e4952c65ec84ef4309eb044ab14ee4854ef35583c92a970ad79a7ca76582354e972749288d1e6a91dac153a1c2a63a25d8a1eb414753513d4d5e64d597594e9e5661354e9da770c13bb5ca713a1fc9d5e95ab387d2b53ecb046c95124953a1474d4de8d53acd471f18a7689ea9c2b4a963966ed8e8a1936ed08326d92c531c49c9b4e96acb15a5a93a27642b39283ba4ca88f29b09331c93a755a21d6a13e631cc9ea3a9354b2c2b52e549492a4f24753a90ace3e15a485da246a79eb148f8ad62841aa420e5ead76b1c24d3d56b2c768c50c51ac9357ab46294e49aa48ea767ab38cbfc678c733c2a59e4a53d62abc6294376ace421661ac9557a74548712a566ed0af3884aa3d52cf8e864927290a1a6d5e0f2ad28650d36af6389b0af4359bb4608af958a32d5aecf1564dc94cac8ba52d75792159b164a1669d15e9089babc2046b9d9feb30919ed5ed79eb14798c18e8a92b2b3abe56146c127aaf6bb3e3303))))
(br 122
(br 84
(k 9 14 0xa32cd930b0f787c84558a742eaa3dd93111624a4eaab8833dc93958599d54e4ac44d0f59a9ca21630f23e6b99659c44f210b599d55164cf44a521047cf5eecb5c844c7c2233d87a26a72730b5991f42c446daf763a34838f3197478990ba88a713e7b4ac8fbcc578b329ce64f997071565999632cb33cd4f0f9091f1363ed1f44d3e28f134189328e8395b1c7b92b2567958b2c3cace229d0c9519ee2ccc92560e0751ed5ec9898a72cc2853e1e4a3a855e59c4e4221e47e72791393cabc5391e44c3ad0d0648427c8f3cccd271553ac7d56c12369791e419337d8958f89b24c4fd397d91e8395b1c878573a88784f3ad165e20e525765643ca74ae4228c4ad1f2891a879cace22ed27a98864c2c3a95664c4476a8d13ae863a84c90b3859e48fa1e85a8ea232450c4c8989926aab15679a4c75858c77683b91f4b43c5598e2ad5f13629e672133958f69d18224d66a70755092b6391359bb4838aca8626c590c749e8c527f0b3de6231445d4ea31174ad8ef72c44688d2e54627e579956231c46b2def29a88b318e59c7c4cb148fa562ad8a5798eed0f24a495bb50b47d8e08376cad1f2568fa9d66870a78da3e948f221e8fa9c8788d8fbb566a323e45863c7cc58d90b156c54a55f132569499624ccb44c4d6568363bde721731115f2910659bb42269b256a1a0d8e1fd0f65bdc6584fb2cb39582be8e7ba0ccab120e1e5364ac3cd0d0620d136393720c2bc8ba3c4d560f313598914dc836bb143cd0a5c894cfc76c3c234872ac7d665a4a162a9e430d)
(br 96
(k 9 15 0x2ae0e27cab0f25cabe26ed041c4d5ef70d78784993e5594679224b94e626cf0734f95e1cd5629c5593a539db07296564b9908cfa4c4e6a711ae2ae3e146d7878a7274ed8394715653d2c611728517a3ea3f39898a323e28c51ce5af0f13a76c1ea21ae9f22613e83769eeaf1397b9ae2969cc3c9cc4d9ea30778f9136791f43d0744ddaaba19fc226936798e143132224e51167b5d46076ae6231f3ec27488a263e6787743c2f8ee9f76c4d5659c9c4e49ca9c29e72ab12128e76ce53253ace1e2ad1d4c52183813d12ab2cca72bc4b63b49075244ab2b2a13c8cf4cc845098e598b888367a4467a948ea855e22424c7f8ea84995594f3989b141e5ae166798e82bd06c51ac28e3a8f1e6b315ed796865132b321eab0ca23cb396a8c8e9124f6d22646bd66baa19893d4c419ea18e9af5d0b3879af69888a331c24d5e12679559461eeaf246a341cdc559471f18e54ca36788ea8496b155f1307957b5cb491d2f542a72d22bc7d132bd475424f423d564cc74bd3c89996ace730b)
(br 78
(k 8 14 0x2ce1e7349c18a59c3cf31d10f65887a26c5558c55788fc1d0f2b68fc4c62a6444d3643d13629e5672d20e1e6160b3859e63a44cc504ba4e9f19f2b35cf2b112eaf2b683a2685ace5b490a1a3e59a5d471670f3cc4444c8ea0e87b1444d8aaf13644c8793ecba0865c9c89a6e56b11ae65927898af0c662a5e0ebd10f62a3eb33c85e9963b567430b16591347d67270735390f59b15332120e8987dc5d1341d060b15995f07062a155f13958b123e37acd0779859963070b3a59630ba88b31eca74ac2cd1a0ee538f4f3a58b34acf342a4f130ab07337accafb787332d2f0790889b1c6bac444e964babc89ace5b29)
(br 72
(k 8 14 0x2252925289bb411ef73b59241d1326e6ba274b25e52226c90cf89d2489ca58aaf0ab8590b67813cba8913657bdc15f133191355bb68228c85a26cf21a83a26af226ab94ae453851af4b9678b9768af2f5ee2bca76290f47c2e63e24eb976a8c6391b0839acad5ef7868ab136af2e4a70ed5ca8c13641cdd5e53bde1609b96b3c3dd9ebd23e6797a42d2925b355caac3dccf4a66a33c35953a194251e1b294d80f4d75751c63d0ca12530d85abc325354747521c4b6a72925acf2f55e4748d53b162739096b3e2644d5e32c4199627ca32be26cf5e90729c5ebdca1a3e4a626cf0ab2be5225351539ef0d5c84e529869298393910db4ca4ed89abc41e524ca9d8b21)
(k 9 14 0x4692aab2962929f93ac41da85ced172ad7244d0b11343e4f4158a8c35d0f6284990f76aac86a1ecf5c844ae483a1ec55990743c6ba924d107a4995629720e85a3a64859c2dae2e4b1316821c49b21ac54b8999cabc2657a1da995984ac41d0e1acf5c8ed0d24caf4b95194326cc5578878831ad9ebd08352cfe35d3635e4eb114247d136296643562c720e50d0741966315ae1d462c1cb326cd7a5841936f73b486a26c59cabc5986ba1acf5e8f72225661acf5c92d3b50d0c62e4833faf5622c433e56831070f41d8a973cc8445d0f42d9e6591742d8e3b4b121ec509f0b598af11243ca1abdeeb90f25c91341d921e7131ae659670fa190f44e4eb11074350f44d663255ec5a0825d9e3ccc963ac48ba2685849ac5e644d92b317228e495884d98b1364abe5207bc359e21e86bdd46b91da29e3e1465c94e62c7e1a11aed3161e25b1f29cc5899131da53a8e16b328619e5ca6e7a7693d3b61e1ef2b46e1a19e284c994a6c2e59e94cd6266288da9cd70b323d7241d0c24cc994cdc8695796c4e16af9c9130cb44dda21a9953acc4199627c973892921f4129e6a4f52921a76a664eb1087c7c9592ba1c359e2c56643d4644c5899f3511343d9e2569b7bd0c1fe870d57ae444d8e44d6624c899414a61a4dc87c4ddaa15792921a9953b164285)))))
(br 118
(br 96
(k 8 13 0x88a52418a94a5354ad2643c8351c4c9592f474a389c0c8e92b88889aa428aa4a7a7954c453efb0f7958ff42e3e7d888a0d1f1eefb54b1c3160621739051ce6870347849a730b5389f123353143d92141aa42428362c0c9089945e3b0b89835cbd032171311d3ca4c9aa1627d528383abc287394794e24ca314339a9e3e22c20d5f1d8988f18a1063bd1d9e4a5412534787c4e0623a772964453e40e1e8705d578a94a61e4fc4e0e44488a3ea32222bac509e3fa82a98e91d4b5274fc4df6ab14625ea98889f8989d22624e56445213aa1e8d2264ae22909138eaa490a26c58184cc740ea4fa36568fc85fe13c672bc20d1a4a5265d10352e4a2a622872de2a49e9684cc755e21d298793f13838495332112150a5b1d12192c3c35899439464b48d8fce616b3)
(br 84
(k 9 18 0x89bec7d84a9d50f8fc449ca1e4fc6447e723ed1f51a270d0aa232fb44d0623d0341c4abed138e88ea3294c1d1387b1412719147157da0e21b394644d92253c8497a364351955bec25271a0c1d8a0f2930a0c34f289aac3c9264d5293fa8d72d7093538936b86ba87394189ca869b29c4e66ea1a0dfe23294a42832361d4911ec8e9e6720f339478f74848bce5073712641893ad883a1a9c90b5c9b9ae4a5eeb98683d90f35c558f747a1a37212e43d87b5083dc0d3622af741b26264bd2947458c348891394d144792641c560eaf12b44e1a4a42568e9e6730d12a9cc65f64ac1e63afb44e0644c4652a8991921ab6a8b113cbec8892986bdd72cf11e7f8909c48f20c2427933c90a52f74d9213dd07378688ca1aff09f86bdc0f2cf7b9537fa6c67846d45157ba3e56444474f33913721136ff1154788f399264dbde3e1ec8ea3e9b13625693c35192668fa7f11aca1c948cf8ca229511e5589d41ac420d39888631cc95a0e1a13b39a3c9b20e2af77db1c88a1a8787520e8690787ca51d1fe83897a2c831ae872a883a1687569434be1f19a89411f6a3147899137d8a3c4e0f2920e898a3c1c49bee5e1d49f9ce3f11a285540c2e63f114741d67a0ab1f7d81550e3acbcb17fc644dca7a590f4ad1fac81b506a55890b45d0f47d470d9c8af12b14b398c94951442db592b12328fa8c8f93554e321bc8c9927120e0f2f1073792f4588ca6a51e53072a68ca832f57c4e2a21e57c4c97caca1a7e8a90f1192acfca1abd4f0b0a3cad1f97bfe42b3)
(br 78
(k 8 12 0x81bec2a3039287d9e6228aa3224ea8c9449cf31109fa4933151f68ac65963eccb54481aa3251466598f1925e7b8a36b8f73fc3eceb41465971564ab4478819e5368c850d37031ff1906b31a061ad262332f41c1c8ca1625a90921a1c0d371364abc6484ac9f3e9e4a289b2ab269228a7988864b2c15440e827d64c4c639972b908cb20c7325d274848594b2d2924dc6bced2fa88fb20cfa1af3b52c5632b1141055cd683154492d24a8aa5b0b0ff4691f49617214c88d22b13226fb11b039487314658c3d2d21e495ff2107fcdc4b8ad47ced628993b518ff97c5632b3)
(k 9 14 0x23a952067d92ec504d19546464fb63ac49e8d73ee323250b51ae420e163260640e6e6b8c935ca198b038984f926b93160eaf1622c44cbfd6610b5290b4cacc41a1e6b992b1518c91438598a25d398ca949510b43566995788fb1c4359620c4fb2d8eb120640c1ee07434d94b1431ed8b038988b45c4f6babcf32104e61acb2320c595a0c465fecb9084fbec8f21acb21a62a32839cb1d6220688a1a3fe33631192328fc2d473f10b8890f18b2b86858932ff42e328b126a198a18a99325197f853cfe17212064d60e1963213c4c9961642c83a5d8b2d598858796289b42cc564c8507052a0ca7a198a2c4a5316730d18a859433fe4229d5750d5b1065393d59bfe731957a140f224deecb569622332f484428698c93626c41e7697c64aab15984f9e43ecf26bb24a4864c7c568991e53e4649d9fc4495592fb65ac44bd1f4d8a4c7e3243e16b35184d899858284ad265ff2f8cacc4da164844bd66ff8c92f3dd0b898b14d50b085a98c31983b255e19290acc46566a52327bab432e728f9490ff397da563ed9225eb313ecb11f0b11654e36fb8cac58f151323de7231c678459373710e22c67a6def2525e7ba0d8e435153fc1fe1a8abdd9739569034351f12afb5588aa72ff2866b8a1b5e430b09ca42c5419214e48fa19434dc0c1e53611741bdc9b827a9e872162c3447a2a62c1c315156489b316521e4859034d8f740d8ac990c4d5e1ee55946fb0af858a1a3f0b5190f42def251565792722e8fa6c23e868fc2d4650c8da2e9b0fe4d91acb7bc34157177da268394143d1741d03117578af23d570b92cb57291))))
(br 134
(br 90
(k 9 17 0x54c1c7916657daf3d44ca326e6384e4979ea26f35982792ef355857daf391af5151c7c3ed139a8ff44d3650552139545413ca2675152872ac5c95244ccb2ae72f38f85492226ca979a1d131e6a32be52930ff07944cea1e5e66f1e609f598f8ad7fa1c548ad1d4f28f59820e9343c7c3ca3d562cc9b24c8f15a79ab28744d8e47c79a3d464a423cb39ca522e67a899d55f0b1168d829ce454c1c4d65221e8f9546d9cbcd0e46e2657c2ac7d1b43d46a70890d235d53297992981903252f322a938f321d1a4555138a166b2168e903889e67a14e29c46ca5aef3518a1a8f114a4469128d8ab28caa54c49d1d0b3c8a324e3a2aca324cda57ce626cf2621ae9b42e5a3ccd7a8847936d71af033ceb22a24595e631c4444ea6b9e69b949350459b4af539af0b0ea3c8f36586f1f46d1e5ae2267d57a6e7241c5194e35d373f272349e429d0a26c2faac9894ad7448f349c6c3488f29c3a9e6cb2ba0e8b54ac489913498a324c49c4d9e1264dae43b8de44cf6589263aaa5962245799671048c54f224c9f1d57279a6c4d92643c499d48fbcd96a9a096917254ad296ab449ed2549729f8884dabc6599e0f69b578579a5272b026e8f1350d5e910af8994628d970f095a868f6787521434a347d13624d525765bce52f7)
(br 84
(br 123
(k 8 11 0x18c1ee731313995a428309bc6d2b4a526b9137478794d89592b899e69b62879a569b26e95a4d72cf0e2798e60e3434d848a5679cdd261e47f4ac4f99f471473ba4e26121a3c4c89a42949e7371264f84b5789f9f9ff2b41b1c1229b8986351852ce495d45e64a4518c649c6c9ca531f08f3192612f0f3fd072bb1832d4495a3e1e8da8ad04e21fead51cf311ba3a5679d04478dea195179ca41d6820eab9252913fce66e26c8311a4a4cf3cd26b91410ff4749b1e42cb)
(k 9 16 0x2e5391372e6730b143ad81e7598ecde72c516665a8315085a0c93578936789b975562167511ec51563aa4d6612ecf65849966559af0b33d733d1fe1ff0b14a35eb31f448ff49c57a7f29232a09429f8f31f2821e4afa5c55262634b08fc3de7595391f42c9fa0679b3c8a89f95f3785a3f4b639411e7290fe4999e4ac59c3dfe43c49b5e0e2831f2832b21f4b79d441af41a5c54498793f99e29c1e63f5979ce58a87035d131f29d0b5c8545af1f21e5463ea759a8c4441fcaf62d06364a48dd062a27ca3b3d1f18a8b19e18e62d1de71b1473dabe731315e63883cfcaf3fd662accb22ac73f821475a0bcc4fd570b107a8ca451ccb7f8f31e63e23e94c1c27bce7eb328e9b8f39f8f28db1c44cf68d89fa8e832e60eaf4982bcea79ae4154af4c8af154ea4c50e7f84690e21cab1f79acd4e1ae24c24d4e8d1e5e6b9678899ec564f3430f6ff25624cb39f849aacb3a08ab2ce6e2cc9353c1d8b2111ba093f948651b6a2106851066d9c88fa374107f15e833288336d44194af4288336ce428e792e9210f239907513289f0beb327e4f95e830833cce50a1e51b2bc4992e438af41c844492612d0e2bd075136857a3e6d0af41996ba2dac8546ab291ae41879a6c833c8a711622e52f3aac842770f12e8db5cf321721acc64d23fd0711e3fd07191391d5667983aace0f3f1ae1e67324d4e1e67f1d5371b10f32ccf232731a50a22b411964d837a0d6648cff53c64ea8b9888f22d0f13665a7c59b5c1b672f31ae3cea2232694593d57a0d4ab1))
(br 138
(k 8 13 0x29c9da46ab939a3a0c3ed06538ad558b1295aec502a8f2cf41869154f753af44d879272f756b2c8fa0e658a1505394667a284999088b58832e734b0a6479973d197213cacc44cf71194f9291364d4ff397bb2d621f49ca144d94e41a6441996795e90342d66a30509d5660ff292528ccac8ca7c3e8834288336ce562464226a59c88322e326d56b1c504fa3154a0fa34ac4a3a86522da9b42d320fb410c52c6da4d46bc2cfb393c9531399bbfc35d63078cabc4994e264fe3dcab25642e26af6382849f3fb2c449073faac4d88344cfe28c3cc4c8385abd7a31ca70bda087912b41bdca0a8e2f6a7139c883c851394abd8a91)
(br 144
(k 9 13 0xa52cc599063dd4eb11e65889da8ea191af3679eeb90a75c859bcc3fb5c7ba0ca758a8c18b3919f195285c9d46790785b5d32af23e678f733c995783a8754cc2d6623a990d7aca3aab23a28683acabd8a42ccf1ee67a8c3cccf65a5d7a49c3cd9f191070b09736a6c3cc85acc95a6c819ee26e8e85a0eb26927a3de8222628d968593739a39f5622869b24c1fc9b2f562a309f3cd9e23f413fc419372b2f562975c9e44c84194653b3ccb588264aa50cd2a710665a8d7a0e28cac41a51a47e32a742c839fec55990b31489966465434192765ac58e14e6785894a8326def4346441c5297b43419af0b08335eb2c557838ac48da9c50de6cf3dc23f1942de67ba8c8d883252a733c41936f7a18a1a0cd78590b8cabd7285018686f742c8f91385aad8e2acaf030a8d96f75e879b5cab15657ca426c3ad0d569491aa73dc29c7f5590750d5f0b5c84e45ed64f250c819270794abd8a91)
(k 9 15 0xb90f2b33145c8fe62ac45c8b965bdc5387f27cf76588fa9431ac42aa9d66106cf196f75e93f21f1b23e859e41fe82f75ca8c1d6161e58a19e8f9ee6323632c837b9fc3dd06c558b1c20cb6ab33718b132e6524f495ac5fe1070b1425ca6c418ca509fc958a189906c57babc5c94e5781e48d5cbce3e2acaf28d1315ebd0be89b1e1631ca72bd8a1327f136468feb92f48988741b1c4dc308eb1356e1608b8f57275143294d8b929c8322ea3aa6308b954e53133f86322e95a0ca0a8e21cbdacaa71362abdee9104a506cf5190b24c43a26c5598f721e6ba8d720c541b3c8f8e262acc5993e2cde61967f418505727f465aea3047b3de64e5194fb1d620bd6bc2ccf119418835cac424d62c510f479361633910ba1926b941bdd5e2cc819390a325c7facb2dee2b29731d9ead0af7b8832bc41a8d9ebd079d658e2b497598ad0d7aca5d5620cacab55ec50e225e322be1625d362b43cd3720eb31934ac41c68e1c5ae5994324ca0ab2b38f93d679ee0ff4743d1f42cf7518389374713649c2ccf0b14192645c9598d36f757ae4f22bc5e8935cc7c558ad6391357c2c43c9c9fd5a1fc935c98e17351172610a1aa66b89ca55ef70f744d8e44c4b8832b2a9c4e72f757b15232d)))))
(br 123
(k 8 14 0x5a89f578ad63d0c50e1e49d4b4cc4ed0d5acb13550ca94f85ccb4275214fa524945c9533d3ad1c2e65a9e942304fb391254d56a2e65a9c952ad0ad13a7d9a93d4b6164f552c95792d0b52a67a1527b4ed1c5c8a528d825493d50ce41e53a27ca324d6a4d552ad67c4c146638785a9529312697286afa2ea3648a9147175684ea7c548a949b242a4f64e4a945536ad63c7c8a93a2b447b256a2b4569929ccf48fc555209f96ac44f992b50838aaa423c8aa6ca9299152a506ad6391513f2d2e4c10b94fad48a8b59eaa46393a5a8899ec9354ab59efb)
(br 125
(k 9 13 0x97a369faa44fe7a96ad459b044e48d91a931139c8a3648ab49cd56a5749cc741d51d3c8ab8da4d522ac4991ab360c7c5696a54913638c717c0aa8eaa6269f55860db4518cb31cf631d9345948a90c99a8a5475535d0cb648a32cc4baae3232c56acd53458fa74237550eac99e95d11b4fdae65cf56a2b45a889196599d432caa7954cf6724bd3345ca3a7eab4a65ab118e659562756632c658e33d5a9170b3a49971f51929067170c7afa3e6307d2b49dafa3eab5883fa568fa1c47d667928c559aeb14d8791925591f5991f65cf43f94932e3ea30ab32d3e478fe368c94eac5531511508b41cb5625c82543ca0e5ab10f2ad6394344ca2a32ad1498aac53a13f4522635d1d3986ba247913e56ae4c7355a89d11d4b53d529564ec6582232117393c87111622d0e389356a60cf4a29454553e296569d2265c99645429a54b944d3627526ad0c14989b1829389893226c7272a2a929eb04f207b4eb1cc14ac7552cf)
(k 9 13 0x42c5899f190759488f85896acc96a3d621833d4b45ac759e31caf2d487b0485a529d0ad5a982cf92d0c8a85acf45195f2d58851b04b512d4b946b167857c2d1513f50d825ab3e4ad709351c5892f23d272908f54c5566454af96294a2a8f638a923254ca4948a4aa62a9d1ae358a9419294dac55e23c4991f2708f4e89d18e9560c641ec8b47aa59f2b1ae6393a5884e962c73f8649af5f153471925a83eb26529d1925b68e4ae7a50ca1a6c649ae5a1272d6bac55e4bd272a432d0c54a8e7b1473b851d3b4341aac6096a8c9529323a569060f74351daea367c4c4e921858cb10e3c90b5793ab38a859997390859ca9c2ccb19cc2e32152af1392d443aa67aa70b30cea61533d43ac65621c951cc9b09d438ea9309da184e50eb50eaa91529d49b2c318c92b50e47515485453a87560854a9315163454853ab38fbfc0af2accb3ecce6a11f42d668d11355a7485c758242c4a4c99aa7455c76422cc54ca4226a9568a93063e94a9cb126623254ace3e0b3b6d1c659670f94a768a2bcab1434655e65919559431fe8eb114381835d63434bca42973f5595f0b9683cab42b592af2a659ad464996558ab2566359a7457c2c97849accf232c3cacd3a2cc59a1c5b5272f56aa62b07))))))))
(br 92
(br 134
(br 144
(br 83
(k 9 15 0xa3a8247e76a1a52970f74a507a19a647d438c9842cd5e265763ccbd25623676b34b83cd66af1024c942a323ea3a562331f4ade66ba5caa132bb132a30a1a0cf33b9435991f3fe569730bf44d84dd0d2b4b83fa6434d029b079bd63e26e86838c534c991a6f395a5e82132a31321bd02bb020566b3c7e7620cf3a191f264f395a5e3211941abc5993b4ad652572979a5c13d3f2195e7baed1a6d27a838a1a83093dcafb38af0a333e7b0f35c3de86bba981bcea6ba8c51aee7e26c9311abb1e63cd26979587bd048d1e69b10679c1c14cf320d2f2b5e8ab3cc84a0ca314641d438488286fa0d0deebb3b8c5464419e74328c2dc6f51cfc50e3e2de5309256465464ade64ad19a18a0ab26f83abd668520a4167e15ea89ef3747dea13629d4c3aa0b3f838d73ccb734c5b83f698f46998b0520a79a36560b795bd5070ea50d5679a0a2ed1a9b4f8d309f799321eeaab4cea3d1e623ed33aa8420c932788fbccd68d11b11af7a19a7053ba4483a8643c3acada644c4dd0c54c234b79da5282d74d32b7b885244970751b502830de799a65987f465068d0de2162be0e8dd1d0f3ccea20e753ccd211f3ad0632932791311a4bd0c24c7a33d1a14d4224cffa0cf4a186f79a0a9b1362bd0f299053ccd23cdae3cc599a63d35e832b1425e8979496b42d2982959504aca83514a5e70708124cea4259e8291f102aca835179c64ba1063ba047b4a42ec143d5198fbccbd1262870520b292869e93f4dd05193791923f75525421ea8cc7ca1a8f0f3fca0a133f419d546a9)
(k 9 17 0x69c7c13e8fc654620f434655e69ac457a32bb0b734e5612ed33bbdc34cea464a934de6107a8aa4d39489b23f19083a1e79599ae970bd4d8a1c1d6e9123626e8624e0eaf23ed35891f2268fdac4b96e5992b43d5f431222a469a453651c69c7d2e25cb32a527076296b10587a3f43059d0e1e8fbcd7647c4891b57cdc2be372b077878bb8fd0dee6f19e629ee2c4f747d273f459b15ea1ecff17662a521dc9f8fa453627c7e962629ee2359e9725a50deebb1434d8b17eabe5647c37c2cf70f733de633cf74f8c533d069705f598a8bfcf76589b4663e28625c9fa3cb53f83aec47d3627e0e27d560feb13143bbdd9691b584da331f13626d224b90726d5eb11361b60e4b42ae0eafa18af8caec2bcbb1fe86156912bcbb15f434dbdc5d922c5a0a64234f73150726d5e1414dbdd4625a952641be5652e0e8d07fa665a1ee57a068246a6d7634c4e5a657c2c69a561a6754dbdc4993624c49c1c9b57b14a082acfe5793f474fe0e08d3ad4457b16561e71f4ac9594d36bb3c8559a7071a69b23e222a3c1c95bfcf3a8aec2bd1f4d94752e0f0b14627d7627caf95895a3e7308fd4686bb4dbdc256535b837a0c29c1d5e2bc990d31e91f3991f5d9bd36c548c945982acfe5bd060e24483cb448d04a09e536504a1c8c65cec1de1e4d9ae545655060f475d83b825e92bb8ccec465464f8b334d2e20c9f13e9125d362ad0709f4dc6d2626d1941d435dd063e17a69c8c8f854a7c8ca5d973b67889d1c8f91f3bcec54487b4cee4d9e620c9f1dc9ba1d05ee51d372ba8fbf4163a8a4e6f070de3f90726cf75790747d76162915bd0e5309))
(br 132
(br 88
(k 9 16 0x4ee3e1b64647e7233c245fa428db1746e6a1229b0d3428dab394d5425ce22ec47d3ef512e5dc1cfe6988fa362ee861d5365b91f698f48388f1adea0c63f8e6358de5d4da7c2accb3f8af25da6246408af34cde3d4daf52212ed32528facc8f966f52528fc1d0a34c8fab44b9a70706f1fd462dc6f0b69f488ff47d2e25d0357a6cdb41069cee3e3cd659188926c698d3569174dc7e724dc76a8f230fe41da62724b9b5371fa084fc6c1b5da2eeb7179a89b15e5190735d2ebd09b3791e47d0f4bace52791322dcde2ecd729857d1c9f13747d17378630f79cc5ca69122e51d438faed3628c9728f350638fd0cb71177ba3ed35684dabccf1565b92e579435da543a8ba1bcf211fb8d0cc29f23eb37a8970bb418e649a0659d1c5983fd0f4bace8669c7e0f2d14391840a5c479354ed234f9e426d5e48d3b4b9b59e25c8b8c64f9e420d5e29cd74b9b5da12d30841d8ca722e6f3695550459ce50aa30d63e8c237aec167759da5e3f19)
(k 9 14 0x10343c34ee234cb34a6a234cb3a0859ca5271f2822877110754a87418fa5241d2548c4eee2a0c7c3bca6a2bb2464dd43948911564dd063eed09734c811a6918f8914c48b94391a6b51123a89718f87f2bd0f47e534b5d8545353ca0531156b8a5298a45da952461679ac5c7da8723a8941136512442a61ebb2060d3ad9de1e9394859d12512ab294640d39cd2e2e3f422672d30bb0daa7a4c66760ff5d9e4b50a79dc66a2811ea4ed17698ff1bd361365117679a8a445996b50dea0797a9fd19b3d063e03c96b4b40c5c43c919ac6c55cd750ea250d3ba0c8ca1a8256d4348ca455e4627e2e8dcc49d922136b3a0c7ddaa30ee51cea5b8518a3489de1e2bc598912a4ef0f4989107f4d856926755483fa96adce5a7418f93534c13cd35a94754cc59e4a452d233514348929a5a060ea31d7cab4a553410a227d6a11e4f8fe611aea393d233176c4c9d8d31a7179c84f96f3b928a19a73b2ae69c5e5a4ec6991a1964dd2e2f39139a3c949d87ed6c818bcb4318a9a4cef29488d32861e4b55193969ced2526e8f91f50cef29a8834e76ff1970f28f13065d44d3409db1798879a1f131437acb43ce6e2dc77a1ca41dda65d8a18451bee7394d8d37ac7e82f7))
(br 90
(k 9 13 0x770ed3b9c43ba8c3890f2eceef712e1bd3614e7b54903918f7224479e4549edda4ad070eed349d0434e0a1bdee14e49c1449bdcee9119e1d49b11e1e4a72b41c699dc3a8f2b349a8427a24e5285cfc42d762049f67cb442d262173943d4e4ad9ed38286b9a68f2365d9da9f12646cd35384bcb51b34cee4d53ecf358a71273ee7e878b37faec378ad478757fc2c1564e3fc8f85936ed518ff24c878a723e566f1464b86b2566f538ad06324d9669cad1e811221fe9b568cf958cf5d94334e1e7715a959433b9369f7bcc4599ae45ccf4fa168188f11e4dab45595e47b5c67aec41d7647d2b67a7c5d82ce16754783ac2ced578ed4fd2cf225a69a3c9f14e34d1e4992d4fb3c50d9e76abe2627e8d894ce5a6a709fa1a4ebb09cd7d4954847cada6cf828ed1a6a70699de731f12747d1e47cff3bc2c2ae161de3ead14e29e3ed72168f9febb035bf63e9f5189b1464d9dc3ba444991e24d522a42ae3f511372d3bab453a3e2871f3baec8995a44cee8f893176634da7def11)
(br 126
(k 8 12 0xf70b350ca45185dac4544ff8fa8e336b13e91869ac4f7958cf8895112b7ba342ce56a1948971fe205e6a38ca9c28ea24fd3914a40a7751588b12cc5395369dc67a13d5092ba8c8e5233c4f94e47d774b27e1a71f9c92b27c912eea2b111f9cbdc4a91a428f220c65a5653a7cbb388a77a84b93eb12eca5a9d673d88c5c35cb76281365ba4652c533ca899ebb4a8a725a29717a8aed4627ca322294a4451d9ebb58896c4424c47aacb74897695ca5eefb)
(br 84
(k 9 14 0x1e6a106f3dc87a4de74119e7b9297d8579473f2831b3ddda57c3d54723034cf60b2b20a7bca54f1109fca5e6226cf7d8511418da5646d118bd8c79cddef311112234b8b9297d93741cd72571125694d2dda0a6bb41c628949fd7667bec8d8612454b9487b24c9b0fe57d2e22ed4a8f34a43ce165dc5c27c6f5dbec8d91f45e224ec48cde8f9d5173ce323ed0f94a9c93a323d652ed5191744453a2e769f645ca73ec5b99eed95ca5ef5112951a2622695ca60a7b8a344c88a17050de4aca685bde2e252af34c8c9297a83aa83197fa8c2861694a2e959295790f45d1318a9e91194cada6505118dc144eef28b91f45e222dc9394bdd4e11751d44c5226cf113678cf29ca39f89fa4cbb33cf3292a689a3693a529584da57299b8246a69fa57297abddf65048da568f92b47e9711119a892947d1ba091b47e22a3095a6e8d48a8250c8dbed1f88bdddb39)
(k 9 15 0x4c459ac458828e7f0b98dac2350588889a343ba56f7057abf2b69c15021a7055893128647da711062cad5e69acc7fa2282a06ba27e1d5ef1f0ef1b0ea47de634d6242e0b19b5a9c43d030b757c4e521eaa346c0813aa8cf353b4e3e47d294adef412be4655e166a769a164c48c9a68598aa120452ac5e62227727a47d3695a05ef1719e0f29face527bbec58a16216a37681de7611a7727eb3253ec5f503170a21dc4adfe4fa6d1aed7b87d8d38bbdc92a2f0b24a8bb160a47c44d1f7bc5c5d91b7bbec256513a8f78ba0a4148fbdd134f88fa82f745d053ba9c4f95e8f8ab45c55a2e795891b49d1f5195f45d2747deeed8890f4fcaf0af37889a56f75ba4a8baf434e262dcd31a6a78291f43c5b9af3f1261d54ed35184d9466f14629a4ced7b9de52910659670f35d2e26d763dc415febb928972eca313d5d946811074bac483ca47b99e54d635dc462e1feb13dc2c676cf1fe949eea31115067e50c44551a1cad9e0eb517faedf60b3879ee9728c7aa0f290838b37f8bb85dae6226c7bb1682990b18ca822be389673d42c26d02f7988bb33cf788c5c106b19498a7b9116786f17ca1a56cf3fd76fb4281b5369916efb0a63789b4c84d9d5f643c3ed62ffa8aec4ad075888bc1437932ff4db144ca2f0b1433789b0ab309323bab64a1be2e27df6f71ee42c89bdc4fdeefb1ef1729c448f9ea8387741d3241e2e136559473f7dca5232d))))))
(br 122
(br 144
(k 9 16 0xf72cc89b144093288c7c444559e7358f8a743d766798b550d38f97623e1367518499a1a7dee2bc91057902b34bc3d8b4119e45dee1d469976f333c67977173784fb3cf74c89f2cc99a3e799eea953a3413e83cccc214159abcd3214a926a3ce830f0ea949e70737854a7cbb21e798855d97425ca92ecde8d8b83fa7c40887add0a1e6af46acc5189359859c5d1aa953cf44d94657865b3c65936bb16e5592e578b7106af7b90f6788398509265774325650d766b0a325c61265a6265771f4a8f703d48ac439a645b9965195e610d68fa5c9581bc99a1c3d968f94383aed3e47c4ac9f43d2eb112e8b8c14cb148b943878971849983aed672d0bb8f8ab839962ec3fb2d520cf3cd96614f92b13f1f41c4a53b8facd321ee5dd0c3dcbb3f93e67b2d07106276955d841ced3f1f09f276bb8face121ee679334ee3e9f3cc27d968394b4ee3ebb1968385dd4450d75558fa462e1468b9e6a9073244a92ec9aa76f38fa7c9592b52c265473b276f38facd4efd06b4f9561fd1f51845c633f4f2b34b883212472266b5784893e9b122cb136a112e5195e4f9ac28c9b69c7dee0b387a5c6596e57a44839965589120d5f3312e48c5c698cb48a658a20a84a2e910c24ca7c4d8a198a831ae26af14365a56137098fa5d9e09e8d106a318a235664250623efd79a5c8f98a50aa54ebd)
(br 84
(k 8 14 0x1072565595e53af450bf6663dcbd0918dbf5f61fb238b83cc1d1376ca48b9f64154e29d17117a8bed5a23e94bed3345dfa0eaa310f3ed2a27efb51d45db1913d7b92b15eb347d763f459c7c3faec9fbddf65753d23e4f62ef707d883194578fcfcea8ba8c5155b055392f23e7d8a3598a353cfc4a8f32b25e99aaa9e828d26ba176790f2a3a2c5ddb11286a2891af6921f72320b191467bc7e7e13388d245388d5dd162e087acece89c2c8b8fd236cebb9a88bbdcfd10548af65225e94c1ca747c9790f89cd444d1e8f83ac4eab1711f51a5e1d50f89acddb09)
(k 9 14 0x2edf6fd1f63edfa60c642edfb11058c65117e9132273914e29dfa76c452249c318ed5bce482a228caed822224b62691222fd1766789ec4d4e76b0483943878cf918cf3b451d9e6189c266a9f11f848e620d82214734d884a0d2e18a9711e11f09768fd7ba8d961db6729c3c9429ba3c969fa324f384a6c628a73152e314c244d3d9192b7ba0d5e08f47c55bed222bc7da5cbb8ccb4508bb8c857cac7daee22fd07ba0d5e5db0426cfe2ecaf3590f3cc3a962ab1dacb47896a8abb8fc252a2ec6f2262053558c64589ee8fa44545624ccf74f622fd26a3b64e4f5fa3f632c10ed2cebb65a0e4d6265445dd15418fc253f1711fae9292232b9e91922e12f173ee32b12264f62e94841cc6629a6618fd042c464ca62e4a4c52c4bb7d91f21e4bac49aaec25c9a36b16827996808558b262f2909fca44ad2f2f7d92f1454b976b18bc6412b3ca5d6227caf5d8971121e52f1f2edf627a94c5c9fc7d2b53c45fa28cd30d38f8d38597621e8fa5c87a3ebb58cb442ca72ee6a29d028d12f949451633f8fbf447c8f9cd02119879418fa04aa45d0b2171f3088d20446502615791729221f5b8ccbd1f4b84a91b175dbb6121771142413542a9e233d084c3c49933398589310745ea2635d89962cb48f88bc7cbb8c8ab24d0b29cbb88bf44c89ac243153587a1739448859aca340bb582b326682a2612e51984256973cac423e97a5e56a120e16f1b7d9358ba45fa0974491f4a89911f69a26826113629c7b932539855e0f30b14187a72f7518b347d2e81106408f20c2831ad5e1674950d1f4bac47b99e59d3728e9ca6a4e535b3c4cd62dcaf1234fd3665bdc1fe465066a94ac68624af713e4db3df64e5418fa4612bd)))
(br 126
(br 125
(k 9 14 0x102488b0a04caa37692b47c204fe4fd457627def170950bba8ace3e256a916e25ca76ba56bd8d8f72c4b692f2c5662457a4ad442cdda64a862f290a8976b312b13e33aed66950bb95a7eb18385899ebd35c9aa7c1272f5bcae373107b99f2347d295493b4a5661629f1ee5889b67a44d75ec249f9668b88bbb445d033fca4559034b9264d53ecf09359c7c4b53345d354f91f59929252f754d84ca1638fcd42c717369529691747c97b3e6b5526a59cc4818a98d8b3979358b8a92ce3f494491f23e33e7ea92cc7692f4fe5303096bb42c4da4ad46aa33c44a44a7a4c5d3625425497a7eb3948b382a4c4bd6e25566ed1262cd2eb113f82a9c8f8c15465ebb95c44415762ed2a29c4193e97292a2aa24f92abb17620592a38b8b10b1a8aec58b3e060b19da571f1499ca572f08fcad265398ac112f4fdda204612aa9f89da7e928927eb18f9174fd4ea32569392945e3e1035110237d265ebb59837a24c52569fa4ca719e51a7cd709f1466f60aed5319)
(br 131
(k 8 15 0xed13eb1095976b32f5624cc59922ed4ac7c12a97d263e1495465ebb1ae17648cb52a97bb447e5ab18bc245988322ed754824ceda4acc2cd931797848bb5174a9031925dacc95a8ebd5885aaa499af4b382ca43b5ae29c4be3f0912e54976ed5986b97658cce064cd1f18a2a5dad704eea29ea5d62c911f4091f58a0a5255197aee2f190b3b293e2cc9f5d8bb09314d6e314935797655974152d7558ab20a7f5d9cc828975eb2c20d6220a5f5da7e6651c97d44a3ca427e62b129659692a8a6aa3a52bb848d726a9eac49eb1413f33a8896d85494f696bb8b92b07354a449e88d5489959aec414e620a734895213d055da7d4f21)
(k 9 15 0xa92f4b30bb4d966999552854f21166102b33c9ee0d34bacd6232464d44a1948aa96b9ea0cb326e431713e8892b2cd6a25c88a7cb376844cec94a764dc8612176205daa32722cd763dde6971da9f11e15d464f8519664fbb494a56c28909cc8c37b4e969b111b69114a9ee4452958cac4792e12f2b3cc4baed2a5489728c9dc8425e565dc450228c2aa5ca90cf2252e549e53f3d8bb2c8192f176ff0ff90c7d662cd215392b057cdd2b47c0c5791e4154ea9998bb12f2c65657976b32a5da24260a0c589021e6814dabc4193d79aac4b88fa5c79a9c6488579a6d02d31052a32f95a3ebb25679897648991e52127a8fa044ad1f4bac67223e97182a89bc162c94b9828f44ace2e4ac41656a9176485529f23e33c4fc7e430923e95bb42eca926ca3276afa42978f8b3192a32a5052c51e2ed9e3b4cf1da4ee3ea319ea923ebb4fc5d9719076c464e19ebd2cc67c861625e9eaa433d569527a9f28e360ed51cd494c5c4445993f7953a128bc8451a6a4a62e13f88a9c88a53091565393e51c5e436112a51909a48ed9a8a34be2e147170922eca3a8c26427721225f09445664467e222a34be6a4a440a5a94a8c51cbe2e89088a533f548a192199c453e3b488a9d661565393e65ccc2a4c14497653accf31429da8e2f3d8f93329d1f18a4bd29769214154f1b17625ebb5a94e0c6954bddb1113e578c13b5665392f2bd7717958a4c7d0529c4bd52818a74be433311f19ea997c245244ee92a3598979473f4ad52ed14e2cc9ea049f5783c9033d5484c94e6b4157654454cec42a3ebb13e54902ed09fcf49f91f9dd4502a751c5e32d7)))
(br 118
(k 9 15 0xbb444911828c85db042c4c12d6be0f35f5dbec1f74b44d225a90744d827512acf8891923217719232a5aae0e1975f2accf2be5599e6189c266a9f0b1216818c85dc1cfb888929254fbec3de6241e5244c4dbeca8a970788cb5220f744ce21cc635452740c456a20eaf2eca31f683a229f6084bc8c25cbb97c6425e9112abb1929aa8e6228e32d725a9a8af2c6bb978af2ec96a6a9f5885dcb52b0728a25f35ae90b4d6971384c5c26d4687a2644e0e235132a2fb23f0b889070ee8393e9592b96a1f1360897c5d1f12f4b87fa1e8bac412f494d4ab2f5d91727e1033925e931f06bd263e5dcbd471912e5d94922f3522e8ca6abb58c1c5795d232af2d49ab049e4d49a93ec12bcc31384acc156369e495948af2ec9109b3cad45bb062207518d6e50d7659cbc1672f5da5a9ac5e1212f28c954888f33d6a60ca45d95512f5bcb52219f435a851add83117d8af161488879dc3bb3caf5a8ab28caf10f5592f43d6e7711e57a1eb360ca4958af33d221223ca3c9f33c25a754dabd6a49c478ee598634fadd8311097abd3623c9f1fc94abe865566a5052f192aaca56f0989c0c514c12bc9592baebde2612b7ba5f17106489af137d821ec1b4cf44ad429790f89d160e14581c4c8fa165986b9372f1ae59caea247c89ca45d83a93d672fa2c1c23ea39f9ee4e43ccac899461124dd8dee4ad74518f345a4897c0c9cc5c4a8cf3ccaeda28c95b049fa571baabee2250d2f0eaa312a1765993d414d65f0708d11b17a28a0ab49ad1c1d682d7a4933505290388ef1b87cd6ab138484ce2f071fe7dcbc838bb7d8fb95a54a322e7f8fb9789f966fb51ce44d54151a5e4d54189c2632a9)
(br 130
(br 94
(k 7 12 0x10f559466110f51ac44db3c539626bce445dae4cd0b1ae7db3c4db165a9127e33da6a91f62dd073ed0a04dc955e5bc4c7dcb5223153320ea719efb54ca4494a394e6798b2b6b89b20cd721669ac43e952a712e34c9b48952c583c8433c4b95f0b6b84d86f69ac454d1757c2c4f840d9c48cc536cf8988da4a35e52a73dc54b3df709)
(k 9 15 0x1435dbec469133ecd796a44898bb88ad414eb79e87db3cbb46b041f7119693d5147da232d15e5ba235d60a545d9ee233632127188828cde48cb45db051910b89a330925a60a13114a86323283314629a634d5a83865c24c18cccc315f6f70899af394296a29ca360cf40d641abc57ab62613f98aee0e4c509107396bc2d031708f2dc60abc2de124f4478d72d57ac42bd82c5212425224258224e8f1dd6acf899174948ca152d10b8b932c11114a59e85ad442e4a42e33096b84a5198489f35ca4ade5ab1182c50ce2f892c24fe445334faeca198a4ccc18cb3df70324a8b8b1314bb7d844e535d0b1698d32bd4f3d085cc5322ed0b8b8b12edf72d428fb44c4996e9fca46bc2e1224ea12124a51a41da6a727a25b074d892a0f114c51abb20e41e630b5a883c2c4c9294ab148b907314de5a849a155d09fcc5398b87395a328153cf4aea16272791cd5d628af27d768d60acc33ca7059a4ccf378fe29cb3579d49f16a53c3e2616b3f4ad1721615398cad4e2cd774583883c453914e8391b0cf29d1195db5f72911783cc428a7599a53191172d48ba9e2613f98ad51722e4456a4dcb353d160f3d468cf22e9ea16445314259f1308baec98a9e8b070849fd7628b11465316788bcc5eefb56aa47b98a0af5bb5cc59591a2ec85a56d704cd1c69ccd622ce160950b337a4c99609234b12a45d66976291750c3093257c2c2ac994a966c55dc1e5b21))
(br 132
(br 150
(k 8 14 0x90bdc9088922ead699410c64fc8469a47174dc7c85a2e2f5178f92933d1f11f9091f4ac2ec22c45ec2c5ec7d5ad70ab5e9664d53e819431667b99ed322e2bd7a23caf59c2c4a966859eeb7b0864abc8f99e5e9558ba443dd0b8b97b3910b648b3aaa145bc0d361ee9a851c7da64e6171719e7b8989fd6233caf85af458c0d5b1326a1eeb7b089999f0316ebd56894c0c67af48f8a4c7d76b34dbec97921113178f8b2c859e19e45d5f138586b47c8f0fb5da544b8fb5da7c45e3eb326685c0d63190d312ab312a34e97171a7218f8ab26cb728e479476babc2f5178f966d31f647890a7cbd40dae293472c6a5a871f59a5d6245cb323e26c4d9de064d48159cbc3ed3e51d3552566b107f27c9b8b93150d924a54759a545252a4fa069a9338c90f1294a93e75a1c857707)
(k 9 14 0x152255a713058d562633df69b05b9a7133ba321772f20669976b1839f41eca722ed33b92140d360bb81a6df68c890a9c97839acd2a0bb3190aee0e8d25e0831ac614bc7c52c41cbd7634d630707b9558fb4d0b23ea93a83fb4d63138b82871197aec67bec67c4e06ad2824d855869bdd0b51952771035195e429529b162ad89825d36cf7d894c844d89b25da6b183af4538954684bd9e43e1697242a95e8cf42c4b976b156822f6758b5c58c2c9090327d62cf8c85e99f2315f2f56267c6c5e856aa4bd67cbc978bb5899f197d8a71294a8a8cbc954851a22e79cbc9556aec45ece0c65dc5d5a4cc4d96659cb369d1d7ab18390b2064fb3c556522344dd559f5d21620654a259e23c7f27d0358ab48599e588cf43e62bd89cd45d9ee20eb3aec30b3c8387726ebb214f84650b5d9f4859135a8a75791f42cf252c9acbd215da35661e72f44c57c2c4aa42544fb97aec6ba26cf8189b1ee5393641c3cb5e4258467a16d741cc2af0c23ca8c1fcaf15ed7858af1f689a6d9e136cb136fb7ba457b25))
(k 9 14 0x16b1f0ea90c944f5258b8578ab4f9f4a713e2aca327e4e26ca76992154c5e26f713d4849285195ebb42c57b3e7ac13e885cf56a15eb515e2bcfab1018ebac13e84f9ac499dc2da3d6acf89c0c2ccfaa8a422972192892a2e5a890c95172d57653a3453849cbd135aab68a40ca5b4c8ba5c8b88ba5cfabb22e2cd4e85166a2a425d91713e0933a93ea12ec854ea90b35d85ba544488549acc529662cd2abb3e82a5424fc854ec12062ed3e34d0b14e1e577451024bd45661748592627d767954ad67a166bb15e4b8b35dc5c1af0327c4d89f3cacd76b596c1c7b87ba7cb3a884485d99e9595d758219f032cc0fa56b3e06224b6963324fab14fa44599265394b4bd7640c9f67ad429c7f33d5a2533f46eba2342eca7afa2e4bd9eada8aa66a152609d47d166949ee5388393ca75da3433d3e818bb2264a8f2cf54ab68a11e4b8b1d4536cf07f5da545883f8be4dcbd762b4b51fd1967c0c8b9511d4ab45d767b8bb244c12d59e9f27e28e9758895a2e9f5dace5afb)))))))
(br 122
(br 84
(br 83
(br 144
(k 8 15 0xf39b846e1a16f5584cde4615339b5e2e3ce261e6cb4360e46ca9c1d131465d9e717af9fc95848cd765c5e7a76889d7c65a0f312845e996d79985b8fd65c8c27cac1cc8327c1c868bd50c4e8e0ed95c345ba85ee9f091ade6e27a76a8c51c8c21b5316e5ec8ce6305471b6b828622ed958b32843ab1450a7c4767a16749a397684c360f3f27a7e9da1e71324648d0679c348d9e6d75e92b41d7604e68e7589dac91a267b0ea438f66987549c6d0762abca9a76959314ede62d66f24c21e0f3562939434226bd9ad5434d962130d83cc68e4adee277192232b769470752f68f072771b2764e91b5ed742891a50bb41cca38d997179ec3c9e87b21ca14653a1064f9b4711d465464a3a22a17e9da10f3b22e5890e4b1ec94a4d8a1ccf35e8999676b2667b29612e76a3087ced4760bcd771f)
(k 9 17 0x22f3d142519ee0e6428df6b4ac37c5e0b1d10f1cd6243d464ad1782af47b89f22475194a18f93f4d63691bf428cada863a8f91d3b61e89887cac4ce56bd131ada6f1d82ce43ee1a51c3aa0cd75e9177eca425247d462edeefd0a326af75dc34204c17b91f519314a46bcd562bd329591bced23e46ddac121e8f8bb304caa313560c4c948b71d5fa76ac6aa46d1726651a2e868a35ec7c7b94681051c7d7691079a46bb4a8bb47d467bcc51a46c99a631782c244185d9ed2a54c8fa669f4fdee27a44d1f9cc3491a3e48d1f4a846aecb77b8fd58cfc575513f50f2bd1f4a898aa30d3f5632b3a84e54786a56254a32c486a44d79fadc4a83f95e9546aee52146652c49f21e0cab14fb2c254a346aee2e1b4511318b8ed95a8495a3e2cd332888fa62b31170db3f8fa8c9eccd1abb43856d6f0d27b3121b294cc2850d13b49ae846cf5339ccae0b112622ee5244c4fc6d23a48accc52923f1126291859c7e22262752663a2ee52950fd88a52b123a31637059f81bc93838af89ca41431b89c749ea3a2b33d878c58dc14a48953f67a27c8f47e67119587b2c484ca485a364ce3e47d3d87a1c9996243d1f51af66a35c9d0d79abf4899471d2f491b1448d2a223338293123f3551aee2ef1042dae879e689368d74ad3a4fcfb3f4286370d628832cc95cccf35d91d10b9fadc9fa3e3cd5a48cb798aec1673b8795a1ec3da64875d8c179d652a0ed9ac3c22317a2aa260c7c3a82596e37cc409a8746c45761aefd60cfd46315090b79d862a3f2ba289f20e7efd3b56228a9c95a8f0c199a7c5153962abd0f89857caf99cac85a370d11199c5c2b70b8e834e3a56c2d6e3ed762d6831ec8e8fb9c95a8115a9362cfe0b19))
(br 118
(k 9 17 0x5248fced0f10f3ecf232566c10aa8d89515e59cbe0e2be27290b35190d4ac7d89fa1e95a4c7531cbb86a548b837accd79fa8c4de2e2cc6ba1e8f9da56b11ae59962256b77dcbea31912f839f6899270934acfdae0e6948eb2f5981ec93a8a54b19584a95943cacfb2569b12b8795e21c58946832ba959fb5c43e56b35d828cbc5890f2b16669a2e9591f45d2b4194513f2b89a85820873d94c7d98cd311f9791f7ba0c97939959392732b2868fcbcf20f3437ba6c978834fe5658acc24e97d0c9791f2ba8a558f1118e31c8bcdd1e2ee0e106c78f9352de2645c91aec3de6e50e5e4463ec74d88ccbd2925228e46bb0838ca52555298b8b19ab25ae095abc5c3260e89ca43262e87a262c6332f272948b13049e69c7d670912b43d0627caf8984aa4c498fe2ae8f135b85dcac31cd38f94387a0c51d0f2f87520d5f136292b47c1ec9157c4c868f7a1a564463ec712295aed3628c8489587d0cb708387b15ae095a1c3c2792b1f0958fb4c86a1f2b0b7a39a695c4d6721)
(br 132
(k 9 13 0x47caf2267b9a6c91eeb70538f91311f1f69844c7c4ee3e8bbdd06c71237d87f21c3893b4a9dc18e6921eb27ba0e3ebb1625689f47c7bb4c7b962af5e89090e24d2b1f12a8291f23e270b08a17a912b47d91350e227529bdd8e07f4c8519bceb230fe3dcdefb147908af94c1c3c86f5890e4a87f21c6f51c7d769b1265890b3f458a429d6090b0e24352b295b887083a8a427909b995361e49889fa88fb9a935486ba6541ac57a45c5686f44d249aa467e93a569c445c83a8688cfd6243d3f5192350e4283242948fd436622bc83a870f9aa5576d710597a1a51c57c5c9888d436430f5d91944c13e7e87cc61644cab92a89913b6a744fe1683a62fd22e89c36524c443ce44792b3b0a33b8de438a31fab141856a1c6f4acfc9d8bb4a95d55432d4513170bb4ac842ed2112ab19d8bb24d4794c363eb309dc861e27c6f8b89f13e4787f27d7ab10fe3ecd74f91e9d9986ba3c7f0b13c992fd0592253135cfebd11e41cff0d948899fc89a2e8f19245d5b2f02f4ef439088bab50d98c3deecb)
(br 125
(k 8 12 0x18ac78eb045891d5d8bb196f78b87ebdc4fd178facc2f562d760cc41bd7a3dc8b27e6f0caa1a0e61869172571b1e5fa4f43de2f1d1eea389b32e36fd64ca44fc2cccba8cbc97a7f29498cb31e66082ccd969f25228c51c5d05a8cfd7618a589394fd064aacc51aec7e92a58b1e3f1919246d6e2dcc719663ccd3a4cc9591b64d4425751a3a7f0d2569d2aa958cb6488db2652a3a66fd58824c8f60acc2ac7b4aa261ed3a58b1e3e236b713339831c4c1fcea534d93350d06c726647a5ecb7b83cccd1722e999513dd369f26a52e2e95c7c5995a41d2a27caca868712a4997e564348d2a2ad48cfd7711)
(br 139
(k 9 15 0x2268788f419e64854ac5053508a14187bb251e0fd58b25360912b51622e265f12b4dd1345a3c86a463267a9b26e9ea0d8aaf11e2c46491a3093f546231f15150888a575147bdc3dc964652130b1506465294851318b531ef1111388913858a2a4313629ee534db1c958538391127ac51ee569471f41d0627caf1e70706f5186f9192179c7d36bb041ac53e47d461464dac59213658c857a20c9092152aac3c5213c90d1073d58a6d8a0e24194c2227f1ce670712a1fd0f2233f41a8d76d70c9222378733f5933d58895a1ab106f9fa263e193314a48ea323265357192435620dec144996162b452a26894358a28c87262958ef0f2bc28d066f5dacc22290a7c8f9989f0d743d1e4fc447eb245451f29088a7488a32fd4788b1ae88a0d3f335883f593290b1a2905a8c648789799c858a1e7511bc1bea29f5d851c3c989bc64a3deecb)
(k 9 13 0x22286a2687acc3c4898782cc85112230da3b2c6b9962be1a197218788dbc465a6f21828f10ab2f68f2189b145196282ace13fb3a563a4c44163af19b849e22956b91189c2c62992041abd8a5bc865615ec5446260831661f2121e97c4596f711d23ac19c8c50b39fc2c7ec7e624fc4167e6f23a86c7c136629671d9f90586c2e3232c83aec59c7c43596f721e13b0541d0f3b865c1d131970f379137b8b38fb164220ac13c412b0f8f865b25ee3c47bb261731166435964350f5d89b2ce3e286bb21a2cb2dee43c87a3f552262f61e651065986f1fd9620ccb7bc158b21aea642bd212f4c750822e42af31d8a1925ea849aa6254e5290b160e47c89a7caf2ec88b1c4f9563dcc957879cad11111aea431363a8457a164ae0a0c19c86122e42af12130b1e26c5418ab15ec9156475131fb290c31957b144ae0a8892910659d270589b1d1e31490c6498a5227e430742c5889f6089fa56955dc45ae2366391609390c1463c4513af9fc6b98a13cb3b1d2616478a3290b14d745cbc18f1d8291d4a5058992b22e228f0992ee42898f148431cc3112ee0a4c42f4fd35ce32120a7ec651158a7d9733))))))
(br 96
(br 89
(k 9 16 0x226879a49c9177e888c1d179f92b34e1e892268b91343d215b827d93177e80be9f255931719313939132428893b84a0ab7a3ac44960e425258789f13e958b89f13e4e52537c1511088d6e2e2664b0f93827cda89254498de9d8c92b0891133d4fc5d277eaec8b91320e56e1e2bc89272449f627413ed2645d211173ee5e82a27194e85f1030f25e82a2e879bc90a0e4861e89d1d324c490a6489ce43f6568991d87c654ec524a898b694e9d1f71d8c858a0c4ea04a2a54c923288a243262227e8313ba8a8a958cbec4fe329895d55493566429927e88a5e25481326770913b909353c439c45124ee124ed3f8ca9dfa2221f682849d49da64a0a12bd2ac8c9214ca742660e4789951a9da627283a267da4c3ee329d2722c632a70818ca7244e429962c7c89a4e24f49574abc5e3a50d2712a58cec9916244c5d92133390759293343272968bd2664b4745d5e4948489caf64b3523298c5e1e4e4c92724654f35145ada97178f82fa3f3911d37cc48894950e3a4e63f5d19298864d6e32a4c5c25a5e93a47ad92db38a310e37a563f091094e63e8c919232a32628ca73058ea9e7f0b024d1325878b7a0d258389d19285226260589ce930714e95a430f21290c4d6e41c224999cc3d13628752ad0910a29c90a648fa8e730f296889358494b90c4da623e1124cc74bb146c99fcc49891f44e5b0910e43c99518a726464932a38fce616ed)
(br 83
(k 9 14 0x79b5c44e321124fae8e6414b178a0c32a164246bd25fa35cfd47632a30e67888996278cd4ae9e30b16278bf5120ed98a6b0b3f6124143a94a28d031d3f6324246b99e732128ca143b5a68cce6428b0ca45c8bd74fd1518ec166247cd77891d03a9ce42d30a190bf53223f5d1ae8fbf49a8657ec5e120a334d3b0f13a7ebcc294a31ce2e9fc747d851d444e9fb458faee32950ed9c8bb3c5fa047c16235d20af14e5a620cf308388bf62e0618dbf42edfa23da7114e43f67af19a850c844e4b6399391ce42d34c8d30d70c3139aa7444e6aed1336b9f64863efd848399e2cf0d6959ae556267dccc4d52a90c7c99a7e8293389c74958bb90bf6329f11222539879392728912a1ae6544c266a2ba8928e91a64f12468f8d751e4a35d2351e622ec89bcc3ce96d79ac24459534fd32415124fd43398582c532256872c513310d7285332112a35d3112a449af35328d745d23a0c25fa4e47d9ae408fa4ac244e62639a256ebd)
(k 9 13 0x23a7ebdc5763acf089d74c95bbb45b9114659e950ed3f50b4655e3b4cf22276a7d571715e5b89967895a26ed33d1608fbf532f7132cf23e26626ed4fc8444e16565194e49092b512421f689d7672752e216ef716f13aea263a26290bddfa4653ac723e47d134f87f274895589cab31f272f726244e730b639393ed0b5b8fb0998f9f61333989a7c8f93989a8d9ebd256838b710a4f672af8988ca2c79a0e7d91d3ce26ab2ee2e42c8ea328b890a0b1741cdc8b8b12849d82cad1f0838cbec1e6424acf3476320a145abc0b32f3cd16a51f6ab9cc4d8ec503aa0aaf62850a8d9e12f6798a8b2ec4d51249c7f041a25fb1f0fd4f4ca27afd41b3d02a38b8b722210e57c46667d932bb1fa33cbb3c8bb49cfd4c89d2c4bb84c845250624e9a8817eb3d461cc8314a4ca8d77174a81fb17425471f07da0e324d6124244860e4d6128cccd1f968829bcfb9eac422e22829f684858a3c4a89dbf506a38bb3d3e4247ea131f2424d612b11278293584b3c4e509678834e616af116b710626a20d5f094a86f217234c8834eaed7ad7)))
(br 120
(br 94
(k 8 15 0xcf20a85a1e89b1444d8a9119ea12268791343d8a67891cdd13859a45884dac44a56223e89a6c89abd8a912268f98a59a74b20879fd625db2c7e9764eacc47e0e2bc9d89a1ec53cd044e9561e489ce55a18e4fc4c5593f07508bb2c49d06b1f4f29f65ccc1234ad9e9b2cc59a2691b169215e5dc8e531721e89946216a3508518a324a865243c919d42aa0c45d9e8f85450b50ce61ea3091a863a4d61e9d2ecd2a717650996598fd42d4e29c65a748793985b3d0219e9b2524a56247d76b309f7ea9c43e8669b2cde284a723f0f26294c2c858af94c4e46990af8997641d1350d621132733757c2c91b3d362ec2633591b3d9646d2315f1312985a6a7d1464ccc54e26b1727f29598c7106bb34c8b93a859a6b31394a5414893227f29505629b17651a9e3f09)
(br 99
(k 8 10 0x59856ac597110b1659670506488956c96222cc4bd12ad2c6131f0b14184195ac5050bf506b19b8ab25e41ab40f2fd41ac63e256c52ec256fd58c7d671715a498ad69a860ad9bc25174d834d5b098f88292d5888f4aa3f0916244a3f1759c2c2cc2ada68bab63e11757b2464acc8ea84a4a129c909525393a8889fc8ba3d12ad8588f9972d08b88a3216e8ccbe1245c8b96ab5622724e6435d0af3789ccbd172d097a2e5a28b178cab58b13)
(k 9 15 0x106358fd19e9d2c8a39fd0f3eb2c53962b70cb266d78d93715f2b82848a6653ca60e29cab28294a8eaf89850d761ec51ae539962c494a9d6e03c9fe0f3323e83a644fd32a75d82668f6584598c9b67ac4af1072bf118f99e164d726ccf13b0f0933cabe4a41d1f43ccf2bd3207b4e9cc4cc8d4ebb95a5434d194e8fd46427a7d939fa8cc844ce0e87a3284cd562087889fa1f4fd9aac592464a75b8938d791a3e2671195ac59e1331f1234ca9c4ee1e33d219189e90c6324e56cb5da7c4e8555164aa449f4ad3626aa31224fbf54e4b4519364a93e9d6b84d946b10a344e16af6484bb3c8ca9c89a464652341abc4ad9e48d4e44d5644c2b72f41921899752357a2d8a48ca714620c6714e564ce0e0a683ccd230a7a5a8e3e132654ac20c529fe6707296a8a92a36ba55771713a43d4e21f21293274a5624fe1613e87a748984fd064e28f214d61eb1658276fd8ba8c92b4c44e529313223c978bc2ca0a121457ea831f8b92949d1f2523f63f1751ac59243c22c37a744ad473c992af898c92261f4111987a9c46529324ba4151325d131762853cac53933211514f87957c94264a79fc2c14b43a53119294e2c495848a1a0e85cfd214cc7c1e4896294e12ac913564a1d0592943495194d6124650b4cc3c52437ac44692ac92e846a170f1631f3993b2c54b0ee4947f0f1625ae0a6f448950953c9052551225563514fc5d76b3)))
(br 100
(k 9 14 0x76922b725abb0911faf75b95e28212a9176cb48c996fd58907444fd2220fab17eb2d7611376c2483a267babc123b3c25ae2448565ac425a8498e0e41d0f20f0965aee6a9f12a4f8525da4fac54612e7bc243165a7e96f4d87eccd3e23c9688f3de127ea047ea7d46b165913142ed2c44f4b17eb1489bdc2e9093f5621ae4dc25da3f58a44dee810d7589ee9f578a8ac454476c8d335889122546cb2623c829cc51f4890747e12955dc5c76889c2ced579171094ac7d7616ef72447b8834652958bf54222c45c9792b1f76883227392ba9a985ee44c30a0d630956b1c7685dbee222ecc53b61e1475d3b61642cc589869bb51921e8590b7685da16958bcc4838c520627411da42cc54a5198b8c541c4498b13a0ac458844c7cbb22687ac487a26c5a09e65a12f8c84bea2892be2ec509f2be2e15f1788aec508a37d850ca62e2245dbee231f1328bc2c23efb8892b27efb8c856d2e5f25651535888618c96f2ed5ba0a0c2ed3ecb8bac5fa44d1f0496cea344c953ac2c7e87d3f5324d51a4b52abb22e28e3e28c6988146cbd0665935898852052aed08f3a90a3e92d4c51fae9314092a45c97a0c43d77079aac612b3)
(br 88
(br 132
(k 9 15 0xea26e5b4704798c4ee1ef748b2c18485519234ed2ecf12e538a3568af0e69b2329aa8dae12d67a6c9d0276a2cf6b91987a8d971714e43c912b61a1fa48d0f3ce1aa7678b79e68f122cf43c7987d879232111e67a1f0d65a2c4894e6b894a461a1fc8f0ed5744dc5ed226cb796a459616ed713f91851e5b21838768c288c1e2e7f099c1d436babc659352973150daf0f21a8bc7d76951463ed2e5393645d23247356b92d4ed230919c4956b91353c856e45d232871f5d8fd07d7e9434ec850d2469d92345ddb5d12326b177687ec5c67cd666852669193b4ce2ebb65a7c4be327e8526172d20e1f61f21105a3cbc6bca56e277172229a8de6b89f8386f85cfc8584ad0e330f21a4850d418654ac7d76b323e18c4592e537d91e45d13141a1c7c47d2e5dc650642c4ed4385a3c79cbc255763f5071f5989122e3ccad97856c666615a79cbeba611cc27e2ebb65b1c44d9e28c9f2ed9643d661769123697a86976b90744c48e929a8c247d234d5228312a3cc4fd0d06d7146a72360cb5948e8652c7321e83aee6acb3f91347c5794679a9c8facc5766243caf2aecf9ab5e164bd1f19e263334fb2c988a3a467522682a77e8af0fe37a441e66bcbd23a484a9969198a3e732368b8cf2ccd73ce5e33cd79186bd063e972524d62e5063e47c1d4df4391aed36bd)
(br 144
(k 9 14 0x41c4658e5bc4c274bd6793714189a1b434643de6e8fa2efd63a0c47d065596e26e8b08b42c4c42a5689a0d5e1ee8fa5689a0d8ec514633d22292b733ce62f45ec5ced0cf95a2d2e22e76923491078baf48ba55769b091276922643b692b74f84ec5c992864b53545e0ebb2dd2a1e5332523cc5c13f431772737a46995eb5c2663e0998fa5d8a22ebb16e852528ca752a4352741c2ed3f1722e2de0e9da488518e5b8b74fa7626b31412565212abb8c88b9dad70fb0f0f34983e9db274fb1c6383fa657a45c991f48bbb53ebb3c843d2643d4635c82d1d333b53e7911645d2a51ca476c641fcc58689f76a650a116cf1765f1fc388aa2f9333ea7c799ae3f88b87876964459da6b9327127aa49327d4fd04416ba8799e22c35e4e8cccced24e994fcac438fd419161c532bd4e85e9dac50ed9a9f431527458c58b87bc355d21a793ed24639162de8b998fd0cf4597b558bca40fe7d5e876c9c9b4fa6522cb15e20d2b3cd2e0c586941285fb292648f8a354ddb194284d93b4a56e62c34ed3f522a7)
(k 9 14 0x6391759cd4f22cc599e44b8b393a2e9226acb0a18ba5445d96c7222a0acc89a0e20ecb99a2ebd0bd999118b8952f5f7519486399695ccc31d029ad044196644c9b4ad9e26c4facd7633d97171f663893b2d1659841996599f6c719e1ae59c9d97170b393cad02166ed3ec76adb171da2edf72b4ad46329d1222ee2e32c41cf3629963cccb429230d4588344cfb0fb3ce1a8523e4188b899f69121a7da2ecb6382dd0b0d1ae5dc5c419075dbed6645cc718ebb13b768b344cf38b9f72b1ae658b335ccb8b9da5849ad55f613e59cd43b5667da56d2116c50818ba1acb0ed6586510f76a557662accc2851965988127cb331c8bc352e45cfb18eed9387da1acb196c706f8b91f7dacd76798ccb42444fd0441a576918ea14489389f95b2cf232c5b9963cd9f0d1f63eccb2ee562ee2e95086add2e79976b322e20cbb09539895599072b7db1c65850a830da38af23e53d2e5620f415daf65245cc743499a3e9f282103455062ef318e578a72dc8fb1d2e31cb332e4f2b07da2e99a7d9647d662a2fb123a28529aea3174aaee32fd)))
(k 9 15 0x1fa14f3f4eacc3ddf62454e1eefb29dfb0d24a22729769394a54f215b84ac85c4d163dc7ba0c678b77bc4df7390a1c4dee4359f211163ddf6fd16e57926419295992b28b1345a758e4342062e2173f598ad4ac12e93c752b5163a744a91f638c762bf48989d8f895a759e434b290622d4efd62842b148790ab776c8632a1089bb4f78689b3f62e28689a74f73b4769eecb0a34a9dad70cb44cfa6ba9c44dda32c9ca53137bc356e23ea732c9f94187a3ead0f353876c85969f2ce48d0f25b0747e4243d2347e1a3cca3051d253ecb35c9da7e4b535a5c1ca593328ea31f8ba557623ebb1ee45d76cb067bee0a3b4cf978d320c4d64b392edee10669cbc236a2f78f85ba24679064698626ad638832ecf733c7d8838fd442de0a47e82890e65063e47caf8587f2bc89ce44a9cc977b841c7c1647b372731367850e430745c4a895a1c8c4192b1f5da6c1ad5e5586b4d89f176ad24233cbb82a6e4a4cd1f16e57c2c9a87b9196ebb4a8ab13a287215d93f4dd174bd2167abd06d7099c1d231334fc5c9da870f5d89ccbca09439ac3dee26c288f33567b2d7a25c4bc5c4bcd376acc768c21fd0f1db179883fb2ca19fad71477ea9e423cc8ba3e50e469b12376b2d3e4a51f23e43d1f49a8e45d0b76cc487a3e2871f8c89dc7dfb2159aec4d89f29cbb988b315ea70fe4daee4213a43d7743131246fa35d16fd23ed337865d949d4a44a88d51cc46594e6bc842ed3629dfa69d0646196f733c6ba9c57966539848916642dae9d40af53309))))))
(br 98
(br 120
(br 137
(k 8 14 0x10f9e9bd52cb1960a0a4d96a987a9c949294654e4a52392845a0b412529ea46a754abc538a74e9a613d94a9ced5784f6535f14151e0eaf14514f3d948ed4f4afa9e824f507a3c3d1621f5d10f2bd1653cf45789eabe1eed54c840faad42c29e0b2b478ed8f883a2c4994e76b041127d296829d87856c149ebcc83c8432652416732b57acc5793a2dcaf4889b548b799891b4c3faacb309b48adc548b113626e72911a4a9a7aa9aeabd1625687a748aa42416721bd2394abd4ebd08f9c9e6a3a6612f9ca6ca09399789357cac4be664e496d264aad82b1c2ac9b9691918f2d479294b55e23cabaa6af9c8a5d5496d044a5e656d160e50549156244af85ce60b170a3ce60a51c4d96f2f948930f645adc47aae660ada49932f10f5588b5b8933255f2992857ca62e2aca3a52b725a51e42296a391c879925d94abddb03)
(br 131
(k 9 13 0x65c3c9a9971f27a4153d8da2a414fd065c3e573d37aa4244f21a68b5484b922792a596bd0f23f53d54849a2cb734cb39b848ac4bd10f4b93ab327a164d724516a965c845e8d717d521566ba2c25c8b2eaf6b62f66e3252b242b7121464c2bb1ae8f91eab4a85d96e2dd172112e2532f45af424cbe3f92b37aa597331050e71913d39ca67e10f3cd0ea94a4879e7199a88a93121f4182aa44f4e61270f65ca656164a12444fd335dc641d5fa2ec9165aa642a714e5784e96ec990879abcab4ec64cbd298193b4a44ad2a52d3f82a244ee32949e45d8a557b2567251764f4bb0952acbb29e7b3f10b24d5e5d94f190d78da7a2ecd78ccd5522ecc9252a92c4495295da54549256492512a53c661f351596495287843b264a11254a1c9fa1e9594cad660a92cce33d0852ce7a950bb2bd9294c9606ed19235cab2ee064652979856c6529136c9698a90eea9b4c94952ab0febb11eb32393520b4148456cc5291af191521529b698a95784ea04a924a955d9214c457c9566c92e84a936d31a66b87f79aac438ee0a671254febb0de24b4b47acd1317)
(k 9 15 0x9daccc74849096663c149083ca75670f25627e53aa457cae3629caf8b8af1e6a7257211024c50717829354845594e56c5c48d5b251960e6955d9231cd4e252768ed97aa4539da4a64a9549cae1e13d5b9762532b5788babd360f30556c9606d717a95849ca54e242a976859d45490b36485d95659d25132d15564a93211562cd9291ca420d4a55848a1d4e2247959825da66399e8314e5292eb31a625d9e9b58ce62e14ebd31c5d92556acc1dd3d4854e76aa449566c97f8a94e45e96729122948b39c93d28ea1d75532109cb3d62909292244ed62a5ce5664e49dac6a599da62c5e71715214e55a54a969891163392b58e2b425cc14385590e5f4ed633913b4b952c959bb61627aa927ab305e95259cf652a715230566ed28294a6b2517623729539393256629ced54c861f1f23e9f93f59854aed1f90a1e48459cf5fe12958a43237e89fa9d370bb1966ba2e42116cb29d52fd12b4dd1e33daf03999212cc5d8256bba9a1c27506569773b598ad63bfc2753706b4eb5c9dace7a3fe4303929255144bd219aa74ad0d38f939598d781cb41032f2c4d252458d54fa2043ce46b1a283ccd3a4cbd7152bf62e14ed727eb312341976c715293a3e35e5e91c8490847ced6297cac2c6a2a4a7225441ac6ab170b34dd175782b552a7152b39f854acc5493959b4c56b1e3f0b0b163820d62c79589fb1ca9568a52546593b59a0495aa576ff0a7458a74ad2a2868327a9aa86a7549434842150295152b159c3ddb19)))
(br 100
(k 9 14 0xb18c9f6b340c5895e41c7fcc42566258c65672d0af8b89cadcaf81a44698ff659761fe89a55035b8d711681c4d5e12f1f40c4295e25f1f4bbfd67211ee3de763ee721175d966fb25f0794826da659c7c57c4e4221c952c45dbec8ebfc2ccbb7dce5218caa42be3247d0710747d029b32c3ccee4bd366591f41aec56c9e9ad425884dcdd024844e63281069509033d6b86334e0eaf8b8839f6b720e90aec8b9626b858ca52183abe061574fd0f190f245e7f3927e45e5f4125e8fa2e41a6f2127a9081d5629b10e12c4fe468bcf562838c845d365d83abc45d214388ba43075788308bce506fb7baec1be820df3322e420793dd2f1f1ee8f8bb2d520794c95d0c31752d4476897a969727ea98b92f7d92f8ca045da2a4f52f8c9712043c9299faa60f4104bca60e12f170a5a5e2f298f8ada5c2f90645aa632b115245d061ac939b99632e0e0d33ba4e9922ea5196978fc8566fd)
(br 96
(k 9 16 0x41c929f6b31664750f255761131d54833d4e5b95f1baecac4acb77db1c2de4a22e26051cdeb32de5f1d7dc0c968a724a4c94e29ce65dcfd66638998b845e0f1d54cc45794e15f25818c71565386f29d67171258196163c75f6045adccf81a24549022cc5995e8b81cf45ba1e29c48add1e29d9e57cae273913a9888b2649513b2529e560b34c895265772d0734c87353c760f210478a76783794ebb35e7f594e8833ec5da9c53acd170d7379e62ac0e7a2669dc0c6b92559839a54a953cfc5398e5ad6615e5994e818b89d2a433df69581d444085517553398ec648da2e8f835d5263c6d1705996f2f8ec0df622ebb40ca38935d9aea98384aadc81952af29c156774c8bb2ce2e554a153c7c5d941549032a66e174734a8732ec8eaa54f07908c7266a9152a70734cacc0a739a64bb59839accbb54c1c11b47ce72b538bb27e95a9d52d798895967272ec2ccbb2faa48f91e2edf645d0314aa96b897bcc43aed1f23c548734c97d674908f2ce56152b379857c0ca96bcdc1f6b33984cacd7645c33e7efb19e57cce0624c58931439bc8fa667313357c8d52831f68ba462927daccc726703167178e8498b38fbed33958af0818bacde63ccff2bc95a2f1f5da544ad213984cacc955d9214fc798b195d14918d79f94195cc43989f9ce0b1d54a9e32fd085883485faab54847a947e91e41aa4ab63846c84fd3fd66156cf0835d956539671705daa67a176a92ce5f297d810f47aacb711eb32be072908b2cc4755f0323a87aa67a95c86261124cacc226ab2be062644c9cc9aa144caed662ac2cca79e8af899d4bb54ca60eed)
(br 88
(k 9 15 0x4d9166f368989bd7b15067bee063ed8e44d0715e4b5ea44236fbae8459f6839bd7aa911608b8991b7d9b6ba9e8fb96a4c18e959b62a1f7031f6c748adc13245bcc33de67dce50a0cf79a14798a91701fd07477d9e4ae9f63ed5da3c1498d055220a8b12641cde44d0745d051728282a9c22cfe9fbed230d091a0a2e4f4a1538489e7178f8b718e81a1b470fa48c32e1b4745a0c6590d5ba45f624cb705794ea99f8a0a461a81d1e0e5051f434fb19647d8e5390d57d1c31c978f95f2313f2be1ab795bf42465624465af60e29c9c9533d14f2b0d32462e9b08b5384bb4cb709b24c793eabccb29e56254a7252cb48c1dfa45cff1230b43c48a5687c4c4a952d776847caf959af4104192e41d1661256839ae854c883a56a754cc45067243c8335c65936419aeed3c814d066bd0552a520a286c732d3232c50ccb41cac65c1c8986f1fd969ba086388395937417683f4b32b117070e669952458499654936c154e9186c84548c756841a5caf0d25694a8b14e25c8b7d84ba9c52a2e426d08bcb47dc554a790799af418aa429c8799af15486b2851534ee723ec46df6d722af3ac86f3fd412731721e43cd790a2a415179ca9e623ec33df71552aa61a4346386bc2cff5650b2d0c78f8a7879ae0a74bcadff210691a6a5418a58788326caca9daea976830c5c7fa47211174595ea914134e6e6592316669c5d4e18e59cdc34e2ecb3385498e69cecfb18f23277030fa52a8b1741ce425ca94d854a6c548d6b39b8b322e7db1cd32bd2a2949712ed30ed988ed3ecd224cfac713325abd0608b54a3c76bfc8b89db1ddb1f65825abc4092a59a5c4ee8aa953cac698a8a3d8e538a7578528cf988a9aca9d41868af8192327aa0aa2a2a049ca7aa58bbcdfb19)
(br 84
(br 140
(k 9 15 0x41ca732d215d9e64ac578debb3ceb29d053ce4a10fb4092610249cfd4f513489cc5c6394f3f98ab419699a046f8b87fd0e062d6a1acc37c1c7f87383a9e7e25c45d568f2bca7053cfe62a09426f1429327e2bc79a9caa819cc747d91b45682455170ff98a9c9f9fe67bec8a8f3456823cc4ee3e95c554e33df759438ff21e8da9d173ed2a1a53124ebb143286b39f94393c74f309998849a9d42a09411662ed0b4188f33d971719efb0f32e8da2171d4c4aaa740ce60a2765667ebb05da5705988bb35eb2a72b23fd4b4190c3446d0e1766b906a5978379fe49c760a2722929fa9c47b2e67052668bcf5610f335c8235c41aed4a1fe5f4fd338ed05024f52f0c72be7265849d6c65cce3b050ff45d3f82a9d424ac6792f95a2c505662cd4e3fd0629daf3f98857aeca0b5c276a799a364cd17311766b8972664f62e8141a9642fd11721c97bed0211baccfc4392acf02aa1d7613d672f0bb4dc9529e7e4de1b070b329e1e08159cbe3a20c97a1c955dbfea209b35c83529e4872841ae41a967a817e8236d77ed644dcee35d2b256ff4dd368992a1549713d7f8bb2bdfa8141a9642ed)
(k 9 15 0x13105d32eaabd0e64aa6e1cd4e52c4c8f622cdf472829365c74137598d92f236af9595d237552aa50a9c979ff331ee52c5e3e0eaaf116b32eca0b5c3a976a712a2ed4e7309353a2e24e6645b2e0efd28643d9632e0e44d0f47d072989b136cb41cfe127076b87b99433e5689996a110f65a6e51e57050af95a264d9666b87f43d9651c35ce235c9165a4e0f414581bdee7f8f42adee6511b65a6e26c6fa18cb2369595c147ba6231d03488598f7659dc289fe9b1fe8ec1ed213783c74f22cc87b2c7fa6ca8c1e0b6b0c741996599ae47d4323e7fdccee2cc599965335e560cb3fc6ca1a26f747cff4d88facd372360fe4f458f2cb83d05322568794cd707fa64710873ddfe51b490f5089b21f074ae0b31106698399bc5d24c699515768705226f729883d0d133f9ae41ca109b1ec152b1d0afa76f728a8282837bdc48d966b93d321dc379032b41cff438d749a454f0d0ff0d7122d350c2c8da870f8f84d826cf3398fa567b0ff9ba3f6b46c2acaf419662454e24431d048f95e679e467a8537438689b15e7b8cf21aaf3dd374312b4dc6e26ed))
(k 7 11 0xb729d2f44c23e42d061a2b28576c844598e0a7579213cd0f458f363d04fb86c542063a4758e35cfb0de459f67b3fe068a86b9339594f5990a744848f4592a63881a74c75b8418d620c95999bc20d2aed041cdc29642d79988335a2d5e21c4e67a811e70d10245c848e89d22caf79a554efd))))))
(br 107
(br 134
(br 88
(k 9 15 0x82adc6596e2de0a911da7d8ed256fb5b9e4678b7136cf7dcb4a4828ea289039a9d1339408794fad40ca9526c898d833e4695bec93a7e3cc5c38d04448a538ad6a2041a94f2590ca3c839a9c5f44d6a899caa45e8d225a6d2bc7d9e62a20e7da548b9f6bd48941139574b7a0cfc538f38b832a4682af22e26c9fc1c697d9e5521468926c5594e4b8af4daf421e7e26c8f3caa56b29106658ed5b85dc5c67bee5a0fb368c23b4f2a30ed3caec76abe2a09929cfbac8a745cfb989942248329c7d9da53cfd37aca626d22ea506534a624dccb2768352ce4539234ed1b7d9db1554c642a4ca958cb2a4914d885294910af9e56e2ee327da091b256152cf8d92b57bcd4e76c84658cb4a8cb838bd1b5125048dc8d5a32c951965e99ead17689197072362475712f1b56a0e631075d89727d9e719a865a0c8b93767a3cb310f47d5628d7624731147a8ca48ba468da273567a2451e6245e6a4fd4794c1d5245c5ec8d1b27e579172cc638fa8c91bec038a6e6554cd6364d451dad538b93f27e9bc6c5792e16c6f54d5e46cf4d90f2471f1238faa45467ebb10354e6a4fc4b89b2248f54d5e46cf8c89f1d4898a38d98c27cb33ad1c9fc8c9191309f372cd1283ca56f09)
(k 9 14 0x8f9da45d2322e87cd5765b8bb1da870a75bc4d6a26c3e9135684f96f1344c542b50e9089b3f4b74d52abb5e84baf49316a598a75ec7c5abb45e8fd1c56acf11a38894d2e2e5045189359d2e3e47d0710e1dab35192a90d4428d214092176c667e0ff07146909671fa389513f51a6d1991aed33090cf2edf6768abaee8212b4feae0edaccfe0ebb4387694eb723e9faed4629c7d94e85859a54a324f1376adc8f85460e8720e5ba5421df6a39f88ba555ebb2a228e9fbeced5d887237130a744d12a35ab3e221da8fce5370e3292468fd048da3e4de522ee9687024e97295b93522e91a1f315da5424e3e21f295b91748c23a94d2e730f2729494ba0c7d760659a85ad666e811235d9235acc59ea30b74e6c224c27e8f151475ab3e6224c57838adebf15252ed47e8313848bb0955b99e8b13645845b2d2620e794fcaf5dd0465a3e51c545474a60f3f5d84de469b67c248d8bd7991f27f2323e9b46612a7176093599c4955bbb642a9))
(br 140
(br 84
(k 8 13 0x10665d467b330cf4593d8bc0c8e88924cbb29ccf14f3f9ebec26b0716e5d8b167c0e661771d8b89e88733d179ac3d4ef108929c8b4e85da1d5a2bd0f8589d2b59e2b4aba2c999419bc0c91867c4ca356d262a2eccf19e15b3f8fa8e3b0916e45d662dd26678b71261669d24d6e65cf4cf3c8c91124999e4fc8bcf54ec110944a62bb43865d05150cb14b15a0a4cbb33c23f592de762062ea79087dc5484a2f1f21245e3ebb33c4863e4ee2e1431f33e7ea751bf43f5092132f0a0cbe13132a245e12b127e4cd0b57a84598fb4250e4262651ab5924ad210ae4252653cfc448734fd4f1b126898f2ad5b8b148490cfc5b562551628114643c97a6a9ccfc9aa5f0943ab576ed)
(br 89
(k 8 12 0x849dab11da53897c256214f2978a743b5321fa9329c90bb54212f76a647694ea10ad3b612b15183b5faa1090bb63e4961ef123f094eb2ca9a569d8f251851a055a28c8b9e48952887a8c8b9db2111fa191f3b67e13a56a051f196a4bb65f094c82b49d82d0496a0a788df1727e54e5f0925e293094b53f83a1687bb562bb11512157c2dda1471f24c4855e1951f51bb5fa15f0b08d8992e2b546ed040ab546b184b241f49916e9aa74a0a4e5212637a749792587a8c969fa4494994a65760a4a24bb8bbf49fa42a4c263e12705286a9aaf098588493f82a74425464fe0b1d1e24fe0b3d09fcf49fa8d218fbf54ec1)
(k 9 14 0x9eac4a70ed13b3d58a8c9e90b10a9cbb592af19e13caf1e673538829f67ea9c113517ec7c84a0a9e9facf51b0499844a943c50958a6c4bdda9910659ce691a74182fd9da4647ec6a3a490510653ccd2311a4153a4edfa568f14249dbf4caa3a88f12a30511226ce265bf44e8a760cf6a6bb0b712614739485daaf6483f55351b3c43d0e2a2fd1e67ecf5024f54aa719e414fd53c85828b084a053a1f655e12834b89093b1726a9fc25460a34992122a814e87d58abd9224c49a8c519421173378a0a9d12624d3a20a9351ac56e22682a74b10fa2c49394a8c498830939e9f562af0a51267d2855e107171423ec950951b3d821dc892664ce7a81266a50819eab427f053f5029913210244a1d054e89ea0d4a22441c3c4489ea04facf51b0433d5a33caf3e8e20fb3d2741f6da6d41ac577031f6848831f55e20a78c5c9ca7e9ac25460e67d03f8a89dc54e2834e8f10ed2b61242482a6a4164e8a9c53ab1658a1105499465053b4153ab15b89316e2055a9d10956883c5d5eed25a7681c666afcd4a8c5e12b1649173ec829faa71124b48927a96a0d6226a8ec2490bf54f3320e08951c5c90a9dfa4854984c7c58a7a22c58bee2229cfb45e0a55d5322658ccc389133f84890a0c71224a77eb3d829f)))
(br 86
(k 9 14 0x1175a883d05531d107a488b27cb398c5440cb38a88907928e06cf5a8a49b43b692969e433df68ba06915887d96681917151668fa16b56482d67a89c0c17676cbc598c64a90f3da885a8b321d173d8ac1c76843cbc97a7b3f5d88babf3d8a84990ebb26acb67bed531127a88896a4b0743c2d6223b525446931f59859c7c4ea7c539270f08aa5caf83849ace1ec924a8292587911455254144951b0f59aec1567a8e8a710eb5292ed8aaa6561471f1468ebb4988a3a4c5498931a885328d073f9074d952bb8b8b1117969114151d9589e9647920a9992aee06f11155e88acde064548aa172d8984097a85897c76a3178f91f23ea90b32c44d91a1d552a38f9414e627172664cccf7da6e89c0c10ea95d96267865bb48b952bb22eb183876b24b112258b3e2735aa8912c52d1358ba2a88ccc888ed8ecbc549da8a8b15e8ed4556e17a81a450b0f25aaa59f131235d9460799c96a9b42d662c458a2a915e94b4bc2d50228e82889e27554c7e9225e42ca98f91f9facc2545bc4d222467f58889d062a2460abd17676a2a22aa3046a0546bbaf858846a8cb397bb454d7705a88a9aee16282a354c5c659762eccf5e81c5965ac542f4ee3f897a1eb543aec4385aa054689b3d520ff1515f5abb5923245ea44679235ea5c48d7abb58cd66222a85885a6576b30cf15da8aed1548af45b9768a8af8589167c0e4b09)
(br 80
(k 9 17 0x4eacc4e96abd13a4c49d5ec849c8b312a40c735e966b712a5987f5e96ea712b9087dade06494a724b0359a4e522f5212422d6065eca48e91a29d7b396784957b3917b3148616c1041e52a922ea4c559216e5995ec990bb43f93a4c445cad4e4cced236a75b88fa9c9365885adc83a4c4996f3d13383a7a2dd3a41d1f4992b14a54cf54f2114e29c938f8b385cc5822bca92cc4551f59a1c45e3ea323e47cfe1f5264cd174e9da42d1faa9173b424ced599f4a59ec8592fd08f857ade57498a8a4c145a90342d8325ae88fb0454c551a324b70b781c844f99622d925b8b742d67151035ba16b503ee72594f92a59a428590b81b0467a2632c8b45cb5838a733c87325f6a99e91519efb0759ea162a50b1133d946b567c0e3a2cd2122e59ad427e8ac1d6ea9768b52cc60a4c5bbb43d8e649966a70b782a5e25697adcc13267afb0952a56e60967310a75989eacd6a2cc599294a88754a9d831f7ec4414e52c1bd533d49c3c4a5117e8fd3b483a7642274b509d7ebb6571f5987eacc4f91f59a4c2529359a748291d54859c7c82a232b45dfaa76090724a43ddab309d9289d5389ec3ddb211139984eca64b035b84962e9085acf5530f0b12d6565262f052665896a414b592c0d9ef1)
(br 74
(br 132
(k 8 13 0x266859da8905ea6d62475234bd76fb1176092d5997a30496af4ee25abb2f5371f16e5e8bd4b562166c12f63e4d49fa5f1d23e1fe8f2d5d847552b723a2062ebb76c1c216c12ee6a162c93050b2eeba0914d96eb11173fa3e8796ebb1670b968b710b90a5e8faec4f873948b34d512c17e8b112e59b2448adc3f65e163173faedda1075d90b2170f42ac45d84dac4b742e5a2ee0a9110e41cfe4d4fd538fd4d56626ab14f8b35bb057b3117a2f616304b70b74eaf42752260aecee304207295ba742f6668194b59aee0e2dcc910547d0b48af42f5224caed3725)
(k 9 14 0x59952c913d548b764c844e9074c64210785d645754e49cb77d824e5659a06b7286859ce4b290fb25aa8c5d120de7f2348bc2d333160c142bd764cced5b8e647ccf6592b17699c1c45ca752cf41f6899687d9eca4858b727e661667327d327d89a9cd0b2570521628c9a9ce366553cc582fd11720eed122fb968b16487dc747d90745e42234c9aecf490aba11b5d9ebb43b65616e67a2e6232c65ade7afd5486489ad76532b21651d514a5770714745d3f7d92d839290ca4fe3e9aa25fb3107dd44aea263a0f222e7d9457653cac8f8f2897ed2499a2e29d17828a519e8b2527d818b12a458b25f63ed350399526553c7dfb3d60c448889d13b178382ccc12ee2f0796895a9c67c5e0a3048baec2ee2f070bb3062e2ccc153c7dfa11345e5a324a9948599b623077682be5693224cf0c11fd6240d075d85d917035b8fd40c8b54ccc67956949e688a0a27ea92cc54cae1e2dc8eaa626a716e0bb33cd35d548b3649fa176a925a0e637d1d52b33260eed9e8539dab31293f54e76adc25b0723efd4caec4ad3241e66146cf132bb8b91d22f053f54ec1988768f294adc8389d3489b2de523b44d96f293c846cad072069b4caec3c88d4c9434d4b794b04598ed5bb264af1))
(br 68
(k 9 14 0x28cb7282b37eb2423ab729d7a20d1d9c8458a75988d54ca5fac10974f9664296a16a16b1f7eacd922cc81a8c3f566a71f6458fd53a7d822ac871754122a7e88b429e43ed625ba1659994539f68d20e55106898cf45d96a527e81a171d54c4429d8250489adc4f946c10fab1111a4a6e28e26b58187694e9f12b65a2653c3c4d44dd260e19276cedfa18caea361f1f59841d0f948ed21e22552071d54bc42ed6229c49dda46a8c82a2604f455dac951a2d6a1058ea7a41516a70c993a6a425054f51aa360896a0a1926d11b64a0eed8a867cd612b11e2848a733c51c5e0a7eb053e11a7eaec1fb1f43d76f11fa7689ea127ec7c235029ac3de2b522a768ed84ac43b62a26c96a16ed5a847d470f78b2426b0f78885cb61211a9922ea327c9fa7aa782897ca50b12b4c94f1f7eb0566266c14544d495d7d3f1765aa1e7a8ebec9e889d744a56a4ae833d27e8bc761ef116e21f3546c245b9765988faec3791b4ad4e46b050e47c60a1233d17350b5678b58fcfd46fd5488da1697859aec45d9e9f1173f90f8593f5b9faa782b044568294a6a47d3516e54c565e2dc55c2d1514e4553e43c8b54cd62645c9f16b5142c48d3685cb48392f1fc9f33ece246b5a8a1f355890b2164596f1343c8a8bba8a171782c257b31)
(k 8 13 0x121085c156e33c9d5ac0c839564f8bb48494c1536bd2164890b90a66120af90bb44f90b5796a4853b096484087952859a069b4caec8193e2352740ad44f883bb55e59b25e2484b32165d8a367c0c235662ec2767acf81bc45b90bb08b783c25821058197613a67c0d6a166bb4cc243b487a0e90882ca6069d5b84856681a744856681a65762ec82b3c89a0a9d5abc4424f111b155796ac914e4f9074e88d1e52f1294ec4de229c849032f6529d82b04e325)))))))
(br 101
(br 134
(br 88
(br 132
(k 8 13 0x2ec6789ba0c933792327687ca51ea90ded326e48ece244bba9893639fc7f8ff2367f4891345d154f9763fc8311e910638faed464e44f9e6a92ed9e9b1fe08b54d2279cdc799773b3f89ac6c1c62b3b4f9298794b5053b8fc1c27d8e43c9f42855d9ef343d52276a1a944993e855d89c90a9f272879394fa8c272794fb1c4192643d1e4faa4a188727e76bb3287322c9da14a9039cedfe87a3ebb4ac64519165052d3f88a9fc4ed5b4f8878fb1c3f87f699158ca8cda2dc87061a0861968ca7f488cf2dc67851d0e3e8713618d462658e4dd23459fc9ca2a678d30fea38fa7cf2ad)
(k 9 13 0x67bed170f2b50f2fd0da34cfa5087d3ed173b4f21a4bb5a84da562b4c75f0b21167f56a1c76c5d233909b2563622e9b4f45aa2f2b7e8832be8ba449524e959c6a247c8ba6c2d4fbafa0a8b99672a914212b2cbfccf298690da5924433d2aa94d829a940fe37a6cb29113e26d074889b9c84fa6c47ebe530ca838afa2d367f3c9f6820afce4c21e74936b4c0da59196721e707a4a4420a83c3cf33493b07f32bcd22a95385d9c42560e7f0932fa623cc590de833487b8735399522a90f71e57656482cc5521f46548a6d325242c8f734ccb392644fa7a9592b0599cbfc9f4d9e5db210fe24d07698459f4950c73f94657d16a17e89912a63bdc83a2c286828b91734b4d0a1fc7d9a49a96e1fe424d4b741c9b8a8c77e9f4f221c9b07d4991ec719e3a9e641e1e8b5a8b5282410ea22b41116b53892b311169c9fa5a837a2c8f4c62e1ee837d8751377b99469a0a95ae9a5523eca713683a2c4daf44dad48b9a651dee651ee43c4da0e7f459f441cd3aa8478df173ee5a9548ca4459462557628c348ea1c55a52a2e2a4b48da5aa3106c722ad31215647114aad8aa2cda1fa93b1c4b53ebb146638fd4e5155095a6908791717968833cc9ca7dfa15a8b8aa94f245cfb2b28f89f2ee7afd08f27eb29eaa6564a5a0c542968276c8429543394289929d171f63ecd245d4a7923e8b89f43d4ed312627d367d90f27d4f1b19e4fa361e64a88aa7ccf3aa6c3a8b2739888f15987a9c879e6cf348cf52a2d5319))
(k 9 15 0xee29cec3f4ca43cee12b3b83aec1fe770de3fa6dee0ff47dfaa322e8fa6d76bd069a9c5d9c50e454ed8984b994879dc3ba6deeb5031a54a38788ea2e9dc3c698fe617b89da82d30c251d463e0879abfc4ed41a888b9a9fe2a21d5f246ff0c79c87f21cc7a0c7ddaad0b576856c3c56c7d762ec7b8797687b8f4919e6a2ad3f8a733c7b99e245da8aab44c5da3fd1f7bad4918cf8b831a8c3fc8d438faed361471f26e1471f3fe76ed2b48793b8f81063f3bac887ced1f90aee32990ad7b8f729ced2ce4229cb37e8ed3dcff0c6a4891948d324e731f24ecf5a93d14e76c8425ca353bf42dd2e4591f34d6663887a3eb351c5632a11764c51b11b5399e5dd452a29ccf21eb32c624efba8aed4611b9ca9c49ea2bb24e9cb3e0a1d48f9f729059c14a39c91f8da9c2d5393caec8b9391271b7d8499e456c14a35ab3c67894ad63e49ca3976fd23e8bd44e2f788851d1f79a4c3caec47ca626cfef70915e929498912ddee67a2c4d90f3fd2918f1f4999e136529e5761c49b12b49b1c3792abb7ba641661e798a128e7b964be4d84f61e6794c8d9167f256f72563a059459a67bc3c459597b88b59bccd23cc590e6379e6a113e878cf3dd1f79dacaa4ed292ed22a790837c1c79c4ca32550f2261de1e9312a2449b464ad519414a5271f07f8983fab5471524694a3e2530f2829487f9dc7d46296a1c3d1f4a81de1f3b21f2917d466771f90aec23e7698a6e2055a8993b90b3c4ee3e4e48fcec9493b90a6f733291723a43e5271287210f394a3b373b88ebfc31c7ccf4d93b2769bc75350eb3156bde12a9))
(br 140
(br 84
(k 8 12 0x23f1713f330a9cf54eff11d22f3d9c92926b1f33c5399f17a2bec4ac87cd433e7b215390799bc44cd3a499335d9394554125efb4ce9233d1523a988a197e4eaf82fab4b167cce5619e0d35525467a86669d90899a9cb10ee4f8debb0775d89b56b3e2f0515345d628994333c9dc7e425262a4cccf9a9552560a12e9523ea30cf8bc163a2ec99a2a67a3f4910299a3e2059f1712f8a99f3556c242548fa8c9da369ba6705a48a70f347a3f3302c4bf5f99c165622a932ec57ca54f89567ccc8299e57d1f79a9c67a3f09908a713e8fa7482aec40b3c4e899a3c9f33d1623d1f84ac62efd)
(br 88
(k 9 14 0x3f59212d8fc24ed3f67287a8c3cd0e4e8fd51936bb1da3b65a20a8f20acf4e867a7447bb4ad84840a3ccf7e89d1fa76a86428b2127e8ff789174287d9daff33cb722e7699c8f91f7e9da8bc25764252b19e47c5d3a951e24cd3a22257e0b337e8ff768bb2142ee5a4e5db0923e4e527518810da8925576fd1059da665d8fd414a593a762e0fb96aec76ce47f9f7152724cd3b8a9762759f0910776a12f19a88fa549da86653c53d1095d9424abf4afa2e7fa12ed0aa424ed5292a9d90a7ca98ae5384fbf42131f4fab4f24253d22efd1fa7fbb50a45cfb4248499478cf48a92f4edfe13b8fa5e6584bb447c9f8bbf4409061563e2132f3fc526131f43ab5463b4569db091fa3f6131f13b4adda47d2f84bfc368ff7688bc7dfa6f109968528ab177e91776a7d7643c7fa1e8b093389070c31f52893ab4be9f22aa4a6a4aa3d3ab31f64551f848fb2668bc148a88325577094e8811098f9e47fa2a3fcbe831157d88aa6b2f3fd1f84a1c82939849e23fe2a8b5692123f093ec4f95b4ee3f177e85dcbc8ba7c4e62e8f08f9dc7c24e3e47893d0431d0d3e08347ced2afd13e24efd4e6be27d398fbec23e546569343923127534c82ecad2aaccd325617d5a8b0992b8952750e839dbfddac7)
(k 8 13 0x25c25e3e47d3a76b1c2b49d9792fa9876cc51f8b89d286ed90aec10238cbe92154871bca58ba425262a28d1713b218f8569772f1fe97d4c544bb2a73997c5d2176acc4f8a73fc879ff2b1098fa7d7622640a9c8f9217fbb5095989693b2109bbb642b34c87fa3f093b48f8426932f5d92f76b1c999db2b56bc427642454959098ba755a1177ea131f11315095849fa4bcff1fa8489590c7d4647cfd10997c1d2eed5989d1179e88951a429f107132ff769211214f62ea57e92129612b32423b53a3b450d1f90a7612955db248b89513a27ddb215b8932744eab58e0ff569fb4904ee7b177ec7c8aa3e484fd4ba4c7892b146459a71727a45e3f217ea9c3ee2a12efb8f83ccd71f43d4e9d11f4ae2a13aff90bb566a1)))
(br 146
(k 8 12 0x1278b87bab58e43d2759a744f8ad6387920e9d59c5459ad43c96f2116e275762ed3e11abb2d566455f6485fe1771717707242ff76b242b44495b5126cd35e8a8ab45692f47d769b0ad30b4d8e3ccb32ee422ec23e9d5dc85922740c679a7427d3a7d5dc84113153dd6e47c5b9372f5d8ff0799dc875dcbd1f56b1c4853e519361369d0fe5b936bb4a8b71eea999e9b19e3cd768aa3e9f4491522a9abdc4bcee5b89796c793f90ebb26a4db3d5abd48c241f479a253a43cff0d34ea7cb50ff13e4ec3d2abb958c928426c87adc4d9f53abb9089b2dc4493250ad497882a132f3fd7676869937098fab58e2ec47d12b507d3c876a3e9f44a748f8b54989f2653b271165189595aff6391f12ba8bfca8c3d7608f34a253a8d0ad7f93ab713e4ed473b5fe4a484cec998fb4d66f1)
(br 86
(k 9 14 0x8bad416b073fd67150b52756624440ad440a762e47d1523e2444d916b598bdd8e107416926d021e2f4934a746392d525398ba4422ced959454f62e20e8b3eccf45e6a47ca28b322e8b8ac1e92795884ebec3fd3a5acac8a88710e49c7d6ab322a13f15275f67bc5d9209d2fccccf3dc31d177bc7ca2895c162a9988fd144fc562f071ee998f78f91f0a74f8c75f1133d8c62a27149b3e6a3dd1f33c9ea7e2efb54c442d4ed8f882ac4a4c54969310549fd1653d262b0714f1f5e896a64a9132d352482a661524c9fe2a8fc4d8e2ed153b4a3a2a538d3999da13153aa60e9f22276bfc2eca79ea2b0f12f5662a12b1d7fa1e1da631d48788c7e56f11da99a2e0ed97c5c7692f8acd66222abd1da99a7c2ce2aff166446662cddb2fa49151153dcfe7fb1caf9fe97849aaaa967cd5f627d2f33c22d3e54c5c4f967678a933eab350cf4c66af70d38b8b7a7ccf9abb4167494c53e679539789f122cf07a5a993319ac562648c319074313248a6c588a0985324884a984b124676d30f7a8a763aaa4678a951843aeccf10ea3318f1146b14f94334c549a64b1434384dbc47b92aa93ac458e12ed32a5674922652e4618c1d52e4fa0d5229c9186ba58ed32676971da448a5c45629f69c5e3f09)
(br 80
(k 8 15 0xc707f25af447d8e8ba56fd0b38a883a3eb30d38f840ce563177eb245b85ea9caaa755224c9d192b109154a9c5385893b4b4ee2f1f7e8b13fcfd76c84538a95a88eb1dee2a46993a08933d256a4a5dab30f7a4b1c9c9334ae92254b504399cc927e96b32a67b177e876a3a9ec848eb1ca91395a93d27553058983c93a54c7c23efd448fd27692c71921fa54cf673177d88b9669d2d427ad352567150799e88b2dc53acd3b211455553a4bd2b4863a4ad174867aa983c4417a54a9cb5166ed7f8274a95396b2b8782cca99e8a94a9394a5632b129539db210b53b6769483eaccb588d25fa02d52653aa6561e67f5e9152c58e257494ec1429e7a2d454a9e570f899154a43b63e4a43cd4e99c557b491fa6995227aa91fefd5aa661297eacddb2b054af494bf479cf54e2dcfd99c860ef1)
(br 74
(k 9 14 0xfb4eac44e8b12755222f1f7e8c976c844893a20e5d96e9d648fd41c7ba0e33c758fa9c4e9fb171074e9fa3dccf8ebed53111235d9ee27cf38983ccfeb127c9787f27e66bb176ed838bb1fa1d65a1464dcb57a9113a4892d5dac45d93b7ea3aa98fc2429ced888b32f5118483cc4ea9e5299c15093b6260bd3e83ea74bd9793e4463f3323f0917613b1f59bb60ef113a45dfa88a424142963f210679763ac7d4e47e66176692962e20d1d1fe53aedf711549211173fcfb2ecb74e8a2949aebed53116489f15276bfc5d95259c44449530f12b34d62274d3598691e57a21ea754c4c4bc5897a649531f999db0778cf40ff90bb490c14838914490741652fd5882456e59a42ed648bb0ed6997a20e7f26d76990fd4b52223e912ed363cc7e9da96a44769fa96aee0eb1107589354b5762ecb72cddac984907424b71098f8ed83acc41d328499e16e9ac254ebd78864bec27afbaea2c64bdc90c1429da629ccf45bc5092667d888bedee41d1647d0584bf55331)
(k 9 15 0x2f426ccf212a722a915ebc44d9664157a31c4ae528aaf4849da3b5a6b378a6484876c856e5a88fc244d612bb3b566c9115325223256a2d5218288bc54649ff2176863ca5fa22c76a2a8fa7c67a3ebd1165989b5e8c92ed3f0784ac45e96a5488facca97e84d53e454fd599e48797645ad4478a7256b514b178f91d2956622ea515f33e6b1d7daa6221fab10b57ea042ed3a768ed7ea7c1e4318ff469a6b588852c5d0712e76c7dfab3648b71da325079aac4478554763ea921e274ed898a70aab51768eaa44d4c919d6a6916a69bb63eb37884098e23e76b4d662ccc75a8ff47d2f1a622a9f4896b130de7fc157b0911322682cad66051bf57633c7d0f31d6af113e5b828deeed5a8b516a2dcd38abb42d4ed83a26f159b2424e4d9a663ad6222d60a1f44b62e8296a45d926d22e5a8b320e9f64bb4bd8a90720eed1152ed3627da71710f27da6b30d34d4fa969dac7017a44fe6988a9768f99e9106f19d76b54daf6122a6bd13ec723f2b7eac44d52b7e8fb16af715d2e96b3d20e4d5f65a8b57bc7445d4631dee8d05aac63647deefd8888b28c95c14aea7a8ec4de243cf15542c5139aa0abd162829ee83a3efd84aa66289)))))))
(br 125
(br 89
(br 96
(k 8 13 0x49453cf49f88ba57275891722ea949d77310939788f1764ad272f8e89cade4b290898f89f5d88ed2446a3b310898f91f47883cfd4f3d5484a52653cac498854487d58cbd6f1123a25f295bc24549115b82a48ba3b5d97a272911f548348ea39aa6931150913226b79885ba8e4aed097c7424e5f2919249a231f23e29c93474bb94a56920c98fca495a7e2c4bb978892547d8fc467a0bb97c449ba56256ed2ee5f1d09f9f84ac1c89a48a5c46571f98bf44ad2f4fd264acc927e2b84fcfd273d5887ea73174ac9ecfd4e4ad2727a4a4952753d82cfc2f89d28cef2f5d88ece54508e956930928a27c51b267e17655a492f95bf63f19)
(k 9 15 0xbd2ec930eab716e418a341d770d21a21ab79591f5dbf44bc53cad3a24c95a9d5214f3921aa4c9d2f1494994f2b5889d3b42b92d4e49dbf63eb16391f0ee06fa8c34ed51876d447729e0f3f06f3b6a32f27e4b84f9073f5187693b5183817ddb394b4a8bf65eb15dc6424cf21fb1f6396a4e83fd2f2b1fa968979ccbc232fd8fb1c4fd2f968a8c653a26c4be5b193caed622c53f27497a4ca70b13c93b1f02f9e63e13e5e09e771454c4ea0e24f3fd59516a28713143a9c4a97e7ebb54c444989b4662a5248992a4eb1e3e415294641c495464fda4c7c98a4a0fa7e93b498ccbd761ff1505323d131f0ad4c5298f919232569dc13dfa56a1e5ebb5491f0bda39064f85e9fb1f5dcc44dd078a883cfe530d226137479ff318aa3ead05729dfe9fa5e5263f1958c244e44dd456a2d48882ad2632a37e91310e1e51347ad42b9490ab518fa8e2a3f5091319fa127eca48f91f1509acc61215a8744e22b5498a945456c2420c9fd6e32fd5885acf41c56a6724a7912b49ca8c7c16255a8cbe32fd13f26b2f8c88728c46cbe4a4bd1f4752b095d91741d253f41768724d531924a2d6621522931f51c549791f0cb3f51ce44bcb15d8ad518ad54d4632550bb28e2a285fa22b315a99c2272f49a2ddac9))
(br 80
(k 9 15 0x44498bb53e3b60623f3d2747b93b0523e4fbf51d22245c4ed263aed549055eb043dca9298951da17d524accc8aa0af7319114645a9826323260c1449d4b60a5488a324751546511318278592fcbe5213c88d2e0aa94997a12976c7428d93154447693a55ccc1234e98c76a8e227f11d455923b5052a44e982959484153f470952fd7c1524a92e524e60a2d53931cbe228ca4e0615176939589198a9e42c45898c934f8931febf1b13946e22f786adc2d61a2748194944ca71228ea2c9ea1a56a4d52b588a3240c55926a91522f48eaa66204591d49cde7aa99cc1412b76a3b491164753b3d54c44273051271d54c6582cf0711fcb78681c4e72b143a3a0dfa1ee4e454cc59f05609153dd921154ce0a9d08dc349d8a8419ad1f7eac44cd3f4e60acf8c87f1192f91f330fe57e664c54982c542d61a8a91928f317eac44951d3f51344847553134e9631f1364192220e5620d5a44c958e8b522655aa61acf1234d833e469b2aca65842a6869b3191d434e619c8f1254355b4341bde22c7)
(br 86
(k 9 15 0xbb19e5d8419fe47a2d8f150c78aa744984abb44db3d8e24c8323e679dc7f8f24e90d3b67e2049325eeda8a1d76a9048d462e3f87f8189d4a8bb206912759e25448c342460a4b53931c0d6e4542465a950919cc4c4651e2768683638a710e930cf19e753b88d1e4fe274348e33f3dc49946419d44ae7e0c6a38f8951c48397d450ebb10e7b976414a8a2a8fa1cf74d83dccf3d90e534a8f72762644c7920a9d2a2a1bdd06c70f74985da66953188b2267b09e2aa4c2452a8998ebe5451582add531110325e3a8a7a8a4d5243503588afc4cf712eb109b415138a91958c0d6e4fc2553267c8c408e220b3f081a8cbe4a10548891a89fd2b0314e47ccf3b90540c67cd491c34fe4bd1f43aa5761eeb708792898c8d2597931495fe8faec2349b5d89aa0c92a2641a6d2223b6120b3154b3d7a1769507f8a9770523e67c4c28691a6ca620506f720a7b8f7388f74a97648c679237bcdc951313ac4d3647c82c54bb10598a1af741aa420a54d47899fe2a2de47c0d154e8ff4fd1f5d8819070526b136789b137131434d5128a923a894c9a8cf23ea223e86837ba444591e3588f9fcab1fe47a2ca62dd4323cc626a8ca3c3fe5a51e468cd0d06b163c244e8f7548b14bc7f8188991399a74b12262a506f711f8988f5885323a9aa0def09083589ee1069f23e27151318e9318a8a98cbb58ec9)
(k 8 13 0x1075d89328c12b234caec89ad61a28c91aed7b09212414878690d5e89f4ac0ca8ca7e268b1fe9490d82a4c86a8d6e3dd3d1ee20d2328e7f0d10e46a545192a12b2386c249f80e33d9fd0ce61cd2a50d3320e41cfe0a2473f51c6576a921211982a4c4152622c9151c356e2a44f55311424399069f8a99ebf45a95284c3442506032cfc32d0c8f4f9cd531967ac42f60a849053f882a4c22612bd5b81967b114241cd7a2565d4c51d9ec149893113b3d88a122232b8ea555245c28ca99f8bb2a6573123a8ba1294931828b62229e93f4ae627332a55fa099c14e651906fd20b3d05dbf52a33d3382cac1ce0a1cdfa13b3f51c5e32c1))))
(br 89
(br 134
(k 9 16 0x1471f1faa71138a89544d2124e3e2548fc85dac722e147198788cc3e864fd3b25243d0c988c246d2ca1a7ea3c860e1434398446d2c225fa1bd3650d3b56632a31fa4ee860c33b8cc863ebb14e12679909fa1271f10e89c2c8594e76b4d6a22f0b29c76c84fd13747e827694f158ca844ca2e47d6a0ff5aa3f11226799fe2b3515063f094483ce42992422de528fd04b510f94a3f0949887a54a308394a564e63f1121e5692a5188795b4189c244a90f11d5092a755bc85da21f0920a2324246f83cfc4fe5684bfcea20f212530987add4e4fc43c7c82883cfe624148fa8d02a70b59be0b172b25192aed21e9fa3e50d0715f579e91f51a0b410a77f852471438beb50952fbb42f93143a9e7e45d5f111fe504a73b67e47cff504f228276d0d0757c8487a0e1de3e2771f21e83a3f4b4389aa5221e3f514c52a0de9c8a8c66870f14e7f84394f3b4093b0df4ba0c7d462df0f27e94a8f070a7256771f90c2576a9056a328b639a643c51a5a43d1641da719083c3d163b4995dc84da0bebb31c5d98f0b18f1914eb728276c8420f294662e4ccb42250785a32225191d5075ba2c27d1294a328a95b29d5f20e72d34288322e8fa242a6ff988fa9908b34d06799772914e3cd8e3fd1f505175dc65fa26d192324594a34c4d96e69c845d96e69c54fd3ed045da328889f52c5cf20d28b06953c3c23d0622e8f79b1c418991199fbb50e26252cfc7937aed524645dc5d0726e89a0e8ba3c8ba261471c4c2bb83a7c9b85dcee3290bfca3ab64b519232bba19434eced25b472ab2983c3c3f4d34b95246431cbb9dbf4a934c962a4d32b4a1c64698950e29f0e2975dc1cc22b49b1527ea32bb51c7e12b1)
(br 118
(k 9 13 0x12a9d097d24954ea844ee324ad494bac4509114a51d4aa321dc256226956aa42b50e46496c252a262466932f04fcc4c295125a59174a52513f2d25b2b4abc5324d4526a32f27b3f1114650ead09ac250e1b46121c6357a55524450909f84cc49a92fa48a90654a9ce7e4b9434fc6562bb262a48557e93d255e227a156928923242d1f78a565a1c4ad2329aa56120e31914b78c944950e990a1a7e32b12628486d78a5576264789f44661278ab48ca927ea855e14996a7f31033c56621c49ac4e12ad5a9094fc8e9fa5262aa1226293152829ac250ead2129554b242a6528891147d2d4a5e20b19fa5a7325a8523e89bc4559494c88e8ea4f1cd4e47c874fd2c444f19f935848ab2648da28589cdfa7d9889911a4c92d52d126b21646a1e4a222514fd989644bd1394a3a07394d1e7aa911d8596e07397cc5fa4bc3aca51d54d2542c1)
(br 132
(k 8 13 0x2b45697a12eb734e5b310a98e9355255a21f2d486621e5494847997b359288d27e9d8fd9788d0993ca764a710a4cbdfa8ea4a8913a274a98e9434ed2f7ea548ea4a12e3c91a892d65eada8aec3e9355e9fa40d132072f92ca44697a2f4b13e8bb2f4c9929531633b4be3221c466765251e4fac44fc4c24c8b238bd4d5124956b2f56c548c95a928c12a4adac9253c829e77195888c9fa46b044da321cd1a5391d4448d4faec8eaa52a2a251555589455452b3b52e2e2c52f4ec232bb34d6223b193f44ab4d824b0c12eca94385497abb3c9dc2c536549a711a48a1c64464d396852ce6bb27dfa95496431f)
(k 9 15 0xa79fa429d4542ee7e8a8a72ee42a91261f4a75b9158c92d13ebd90ac443d514485d5489ec4d1758853aa5760891126f8ecfe1621645d7653cc5259089f8b70938e93aa950d04b54965242ca72ec538ac9be16255250969e8eea75dcfd218cb045d895176a9286422171d216a14f45063a5dca4296548a937cfe161cc9f0a9aa8a950a9ca4ad63e13e9912132a9d77316084be2b411295262e2c44ba4e82a16492f26e97c54a4c7c4e89fa6e3eb256232440d8283499495dd0427ac958858b263e58ca8a3f3b5dc5c8f93e8e93b47c9dc5d215da9e32fd22a193212931528e5da3ec13e88f27c64ca444c548a93d60c7c454b1d451222b6315a4ad2e3e2555e2a28a9828927aa8a547d4faee2e2968aa7414abb3cb2434e3e52e1623285a548d5db064a284448872dce6a923a27e735b88c9f4a121e89698a12240af3f9ea3a7354b054e2048ad240899ea9da647616c127a42e2654515a490b4d64ac923a508931266921d5aa95ac449884b5773f8c827d77319081f66294d244fc845081f67ac144cac9fa6a4fd130a92f6929ac566227b3f17679cd6322ec9f90dad4e30447d8210f539544d583310fd609f67a89087cf656969498a9498fab68206798c5421e222a4c914588d263e224c911264a1e2a2ecc91ae533d0a4c565627f3d52653052623250f94c4d6a465312bc5894e5d993290bb568bb98c546491e2ecb557c2c4b5454fc8aa333b58a4213f4922296a5496ab6971f8b87fb4c609a71f2329aa524f56a26b3d47d82930464d33ecf582a709f2558243d6e9d2564ad17a5894cac4f89957d2d3623490a742a93b3ccfb3d9a855e7b3b8caee4af1))))
(k 9 13 0xb186c5429e66858a786a2a76aa4868a745c23bb44c51fa8c3552bb0a75481e606b51031521a22a999da6381ac45a9454552b5382fc16661ec930f26376aa56e22b032073321aed06b8195141c5c21a8353823a1a8318e2e206174c743435da0872fa4d6aa95dc4454889841a455e69c54a713628e7f43e6a22a9b21a9769ac57a227153b50d2f4978d324c634aa26a9115464c625cd386ac56e2044ac0cbd10e1852b0d07786a0625e835e898984a8c5d031da18ea30d4aa4447d3143888cd50d47c86cc52a1fc63087318c28326a194ed2d692989de5ea922e20e1a0ff174352a1067f23e9b5eac5770910514f3d232ed0be11e8b5883a94931c44275123cc95db035b9252aa988ed8c9114f63e29c17d26b52aa8abb656a905d25e554fe4b55558e3e894182bcc69b151979dc1fd026b79c5c4bc1127d95cf6222a2a4c5e5a4ce320d63ecf4236a32f92c0d761a6b12ed3114f3d1332d0a7ac95214ea9988d315e1e6793f8d358a2ca7a4c5434e3e9685496e69d262b095ebc45a889bb49354876a6e0640ca908381953111530b06b286061755226a8b96a4c9aca14fc544191d49606495174d53e0c689a6c9322a1853e8354bb55e12e3c5154dc5c3c53a49aa5a6c9)))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [106, 117] [102] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
