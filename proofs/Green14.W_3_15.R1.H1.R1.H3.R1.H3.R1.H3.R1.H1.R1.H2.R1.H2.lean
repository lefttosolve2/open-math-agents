import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2`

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

def rootR115 : Nat := 0x2000000000000000000000000080600000000000000000000000000
def rootB115 : Nat := 0x27f040000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([106, 105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 117] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 119
(br 92
(br 128
(k 9 17 0xcf8ea227d19f170cb14eab368f683c3c95c0c9a94f2245595f2b40c19ee94165659162519deba14e77164811d282d751a40c8f9d27719e81569171470f0ab87c157a40e1a21e7d10f828b328c8bba453e4e95c14fb5d2228b91145cb24cd17408a728c3daac3d9648114eb387cf445c51c3e7a0d6994cc449670f82af493a2f0d42ce459882a4e5620a9328d962ba41cb236cad561265196c57844d6d4627b4b599ac44887518894988759b2c4d53d435125988f67aae4e19f27166479372347606b508728e6a16a36aac8bacd1a0f6b328c88aad03ae93526a6314e5191748d325925445e4e45ca787ace7ac10934b8838f6af28c1d8f63599697998b328c8399eab2460f59e9b14faea3a4cd3b9ea5e2e4ad2325c45e8a0a64c8cf5398c5392e77aea3425ca79d8a79599612f2b2633b82c750d4894f4ac26b1718d5659a345194e51c51c8d333d60825d4f4515e55946819330d74f4bc74a5a76a7c3417c754ede632d3b14f2b22e9bab8a329c9ddccf526c53caed75d368533046d2bc9eacca316621d4f3b06b579073044694d4f2b166cb067d65224d4b5d651a28d2624d32ab20e21d663692323b07276b31b4e62cd0781a6d6b210874b86b579235191f10fa7ca458a328f91f90cec51a431d06b579464e5214d8a326c909ae9f234c92309b91a3f4b23e0ee8525d6243cec9e88510236a5d621b443b048ea769790cad4e1323c9472347d1d099919038e8a733d1f9dc856a247391235786b539192850f51a1420e87538a11970f51984484c626a8eaa72b258533d91d29f23358a365a5e6619e869429b09b679ac99c749582ccd6970d6a712eab28c59a0e67a6c60a0ea1a5d1429c9712e43acc964d55616769243230a6cf4d89765cee2efd)
(br 126
(k 9 14 0x2d4913051126628c915acc479a0a113314c89e913315a8a7a8450a66529315e2be8e23e9ec8426c799ae9f1923e3cd1212b8c9ae9e25e47314c9191364bce415ec93ccd74f4ec4b9194e5369dc7c59a0e91864a466ba7ca62e0c237cc450a1ea306b91a0eaf12b32476485294653135a5e66b109798893908c91ec909ac35acc79aad3210f37a4c4a6569c9924863a97242af999072cc3267621cc92cc964ac94d3d1d35821d3b64acca565a5c88aae2ec512e9d9111264d92f218e89706b8baac2cf298ba6d22484b525c9b79b3c99992192970b285958a5a46c911748d1f4dbcece0e64dc4479cc4429229e9ac9ea668703d98ac49c87fa58c92669ebcd2e51d3347d2321248732521272990962183294392c39847643332baa2a96306932925c6c9194f252f5a58f58d92129443b06566b08fa4642ab50898c144f52943c6c2573d4a50eab879293049ea53312624cc42cf6323cd0f4d4c994a1c5994913d4d896819888ca05830521a4150d0dac99490f24662192978cac4304ee204e627ec93cd0e3f91f10e8f8c582b04cf4888f9292e9629109646cc6c9136f34bc8676a7)
(k 9 15 0xc533d2d2446794ea921e1564891754b14cf96c1c9e8c58182832b1ecab628a967cb494c7429c938799212c549ec9f3d83c842cc9ec849158855b058a19f2d8b840d2611f1311347cf496a430755b3d6a23a2a67b2153c448f98a1529320e9728c21e89a0f419689733e726089724ccf9098666474910c547e822272948cb48cb043058a2450767c853230447d2221d5260c44888892ccc19cc3c3aa22878a946846aa67a126a92669498a918ec854ef507d2f5622ad9e2c455b3c2f5621ed8a2b4ab67ce52213199a4c4c666c507b99b3d5233cc560889262cf5a860a644ae22b5818a72c42626f4992b53aa498ad4448a7598c52573d98ce431498a72a79eb061e20f332620ad74d6c5aa673149c7c8b9414c6662ad821ecaf48b141ed521229b2ae2e2cc88aad6acf968b30b353a3e2ccc1629494cd2b67a349992b6790f2444b9272b62cb453859d1c4bccd8a16b2b4cd9f1d90c1422298a9e361264f54f318791f19f1714687a9ca0a2e224cf538c5166b124ca787a1429e5214f5b8fa46721231f152c5055c3c57a458a67c5e5a4a4c524d1f23e7d08d9493b26e3e11a43cec9ec6c4ede633cea9b549232474b2473b47d22a79093b2630f2268da469dc844854e137391398dc45131f044e7275126ad888469273d90b3d6b0d)))
(br 122
(br 96
(k 9 15 0xfb191464653b1f0734c85b99848d327d51c041fb195290144d46cf146899fa44cfd5e84653930917334e8a310e55a749aa42fd043d666a9288ca8cfa28d32bd808a344c51c4488a7493a0e89af59e404518b21d5531115d101a58e64bd64f22275d4c9532176a8431c9c9f50fa093b1934b9289cc953a49d231274851f9da469908749e964852349d1f9dc96022471144c9dc3ddab309dc4d0f458994b93e0962d8f7052429910599a2c44d0f908ada1e22ed548892a49d27c44e5a7ea1e48c80d2c8fcee42995990f113412221134187a268b14a9909cc6c95c862249c4fc86264853987bb556c523e28e464044e8c99ec960e2568788888cac39c7e0a505255143ece482ccc1d4c93ecf6262571f1530523e62c4c1b5330120e41c2795313a390744e6644e3e25c4ade67380a740e70744d3254cf4575392a6568084c9234b2a626ed90823f399d9399ac4c3b542272ed11264cf4eb118d9354f44ca3285232988ed90aa47682b32b2433b43bb48b398793526b1f43c314894f6631b25e5191b398a5cad0f112668f8a18089714b83a36734cc8412ef32589092a979d90e23f3b4ad1b39c65faa7)
(k 9 14 0x10f4e9fa19e62a2ca73b44594f390a762bf6221169d13a21a8b67b1c4a54e76b1642a118e598ad43d2215a812f53d15a5ec146598a4ed661bc992457b0f9c850b1c1acfa768ed0f29955894a444ea654ec51270cf3ccec3cc8d32b3908af1234cacc43853a84599569990b144f8a15189521ea337830a54a34caf5fb010bd32e66539da14b27e9cc6d0f4392b18b1b63bb6220cb4e91f4349b2cddac712613e55d1c9347d324751327e98c1496a7b07998142733a93c1b656a5a770520e8753889a1f2d2847fa2648e1e7976b1642a911144d5e31476acc3b51357a467211376acc4351362a465a11343d324c666c510e44d3d87a9c8c91b86a1e89bb5522228b29e48d1b399ac52a0e872026293d53abc4a430cf54e21e91d0511628264f32380acdfac9266638ad64883cccb30cb28666bd4e82b4c23ea244451356966c9132bd8f843c449ec1c2ccb62cd524891636c4d4e247252469920a59ab455844c7d5ac70256971f5988fa555ac914648939464fa27c9192348a8c25cc251a86660a38f89b136a3919fc98966838a0a7b7d919ad32bd8089d8519330193a0e13f1141c3f52128d330191acc48d4682a0e2866623e91c05074caf59e20aad0972cd2183854cce0a27c52ace266f1222b4ab294f22b5924ecad23e89aad1228f2127290c4e9e2b6667d04cd5321838872b4ab8887f31c52a0eab0d6a3ace268b035c8c4f64243cae224ad234860e1926b20e878d86906d95aa60a2cc2b65264c1c326532389a9d8af1))
(br 127
(br 128
(k 8 13 0x58d25190f665b2465ce40a391ab4892cd1623ca321c9365ad45184cace0a458b12cca335b044ce460cb58ce42ce7691c963e27a4954558cee321925ecce3af104c97a9b09b5e9414cb2d621325ea6c1a57a4cb2d4618a609ec56a2e664cc32d5a146cb26d626097a7d0cb589828b07f4e4893e89c9f4876582f563390fa98a2536b5272505393ea6299a5c54839da1428b26ccb588a1608cb0c983a3e9b5a8c9314a19988b26c458d64d996999189b25c14d8aaf099133394dad427e8e8face7721)
(k 9 14 0x17a56bc46396a24a32d5af10c95ac45194e85ab25052362d673110c95abf432d5a20b4118f25598c927d82f144c7c49444a72b50ad6397b19509414842b56b1154854b1cb3142bd03f9e4a12644143f9e6927d65ab5e227c9c93ea160c545689ebc4c9127192ccb64643e97aa12cc2552e59b24d615d5b4f54732478a324950d64a547e9064f992a122a4451945488b25e2ad458fd13d4cbc48287d2862a4e61a224a926244ce622b510e15248d3b5aa3f218684451612b4592911484fb3d78846d233a8973c6773d7eb25364e50510f1146c2ce768f89dc367b21272434529133d649398cbf411b83a467d9e8b348e3ef10bd4347d9c88b49499091c842cbc69229e599c9327d4f91101d66f493ebc55b1565ac44f88ebf5920f2b104f922fd58a6432cde47532a90af2cdfac9908c122490b244fe0665c96220b3a387ea44a50cb589f53e20a7b28248b2d5a890b14f8915687b32cde24443848b2d629f0f64550565ab4fb49196a90fd0b39092188cf4fa4848da7e6612358a7c43acc46e7aaf92b25e2c518a4ec9fa493b1667d9c865a0c9f2453223a9b254a10b647459d1cf6c55488d9219daa456843c542749b9dce596b18c93927c44d3e2444ca7e42a108da7e42c560860c950d4744495a86ce46096b310b1638b3166a99689cac5fb1912e548a912eaf6288ca5caf509964c49d933234d83dc4d2323f3b59c8592ed))
(br 137
(k 9 15 0x18a851934b0cf8b94e5aaa433d295098a31553210b5a288eaa6424cc45d5ec533e5a2b4a7acca5a8e23b21a7b149aa8eb58aba445856d1d3d5898a14256ad59e4652907d90a52c514f9a93997894a64b5a3c55d2484485d2b5047d1dd3150a99094788890ad5d24a4b54b41ae9e4dc8592b318a2d459aa622cf112224fa293114a43389f92c854227d8ac176c0c5389b6785ab3cc58885e95a91096455366f0cf9c8a7a82812560de7d56dac22cfb478ac642b64f115888aa6c51827e8e9c9f62ab1026d029d2c62a15a589f59ec7067a467226640a22a92bc3d95a57a465a23b394c43eac62ac513199a3e0fab10fb318aad5d229c8ca7a52e628923229e629514e54854ce4ba4093988b14113314a98a9160c148f92776a4247cc533e7249c21d6b1b4b45399f3918a48d152cd4e26d9f215488da1ea9454989662d59e8ace4aa9414f53b87894c549db3e7321588b109ca856256c549ca465291b49d2143dda4e62ab525a8aa422b4a910ab19cb3dd215e2bd8a26ca512a6d5894f2114e4c53958a4422d8a7688dc854ea927246d4e242a726e3e46c48d3659c85dab564c340fab30c992ca41f5673d58925628b101f4fead8aaf424a9c9f56253acc53b042acd627cfe52d395389f9991557829e564f94956c5456a72b316255966893e9114c522c58284cd151063acf4faa70b3588952853abd0af246a7958a72943dabd5a14545a9d22c518a13d35b155e4d8911369d07d26d3b3d53b260ef1)
(br 87
(br 142
(k 8 12 0x4348b94e14ddac5143190a76291512b8a9db2150c448abc41f57a27cbd2aca341426d6a62c8522246a30d6839361026b95c8542254a31ac26e46c711556942b508a9fb5b91a76b34cc042ce021ade209b9dbb4256919ad3659c048088da469b76a844f6369584ed844e94a799db1642c904055a7b4e9da598a928424e9e998a89d1078da9ced12b4ee4278c059227695c144ed2b909334ae2b01256153418dc1d8ae9)
(k 9 13 0x41e2a7698b110c576aa4538fa1fb2907d7ec652a41ced3f54212b53bf483c458ab109192891a84c590a2229cb128446e7a95b15fac910727a88a0ec510595c54fa3162e20f2327a4a60e82cad4ef10c518b1511b28f2b8aad48aa7e2b636ed8189ea32ab46c8acae1e2427d2424d5111e7218aad60ee92428b8788a13162b17a5888c9492a42ed242b58182c4793a58a0e9839ad6b15998e922e970d6398793a56b0715a5089aba56a0fb3545d8b1595c04789057481229ec861a21b212433d7eb254e40c4dbc41f4e99fc141f63214f1950bf4918a59ec356225a9cb2521252272b12072164bf4959630520682ba44960682a2ef16292902b9ed66284e94dc849e858b159214258b2632fd23632459ba4b19c864c8e430d769192d462a1a8cbf521192629ec8ba4297061266324f5214661e15ca78bacc4853626d6a628f10b64dbf52a1e25b1e69b58c8e033b0ed528ed2649d0b6404d6b58a89d20a74a1ab1232ed4052a1e29d3b48294616c7b4787b3261b0105b4e87d4989d192ed3dba55a4451521ab10d66486b5ac0429e8cc84f646c86a026b5abb5421ec2d899274f652d5b35c05662cc6b26635846ba43251af112a529e41ee7e919294c4e6023a67a3593b294438a528474a44f73f2b274c564a41491a2b019998427b057891141482c55d20b5c5523359053dd3c1ad2e5662b2b0f222a7b74ab6027d2220d67b909392772186874ce41ee9f2180bb58b27))
(br 82
(k 9 15 0x6789ec85d233c64b15e219e628a7608e95acac62bce2b0712b438c51533d1e71574c3c8a91558879c54c51e6cf54839ad443d5290b15930d016b153b5128718f1950824512c5788cf1e619426656465e67d8a90f117199ea9c95942ed08f22d9e55835d3c2fb1595a36734cb15820915a99e8911b87a566785393645d1c8525de71958bf432e1e3149292588b3c524c52b4e988855a56a125655b1642ed8185a8c54895b1109188a472116a67ba48f98ac986c9c33e1a15667c358a8c8ed4541ac8b5ab3c628ed558ed67c84768b3678ed62aa62212162a64242c57ec5d9232440d66cf78826c8b67acc54833d524bc843cc560ec574c749088c98a49458c659ef1058a54b32844b96641b14e990bb60627a073a4a7a792649eb258b21064c858af1163310cf3b56613a9ea9d820cb43acc78a6c999e28b1962149725a7a51cf367a0d63197e8fd0a93f56243d2d2b6fd62b245893d3b56ae91625384d9d27f16a48a9dda0f6c9136629da53cfe3e1e61b47941ac4e908b8e9e6a967c861b3b)
(br 77
(k 8 12 0x20254b1c4848a923909237ea66021e3013b592b315267841d328bb3de20ff17132fd10e22499829471580af48690d548ed1b4768da97079b3e1aa9909474acf3242b4c0424b01b4af45ea1aa98a92909191a643e8cf4cce45e899518f34ad16112cb36c544a9165ea5dfab110d648fd8f9214150d3f56227246d930d7688da7c22c448fa675893d24cb10cf0774cae2a4444cc8c51c7c8f891284999c8e9324359269939c84509624c86f17a4b2ad12113118f8a10fab11d25886f8288f5590e891269995c5602b522a788fd1425488cbf5014cc8d6619e991d2508ed4caac81880ba62a09991c05e2ad08da430d76aa58e10567bc41bd172469978848d46998ac057a0509d5531114248503454f2455214cc056a24278cf44994f2916a48e427e84cc8c35ace06ed074ab5e22469da06b590c05931d)
(k 9 13 0x1d224325242e976c0c1daa116274ab42c5dac581c4433c9d6096213ab12d5d22c44e9624496b1f07b74b3d5a0da5eaa490893484fa5eac40b72b49916ad62c1476916358a1274ed1dac15588b1f49d3b435853458933e84ca7c9776b144c5233e93a1dd232ba8976b2d621263b51635a845588f9189abb512cb5a86b2accb28c5ad6444d2cb4a73252667898b055e88b11eab23e9509325d8a156978fac48f97a5159e25d96a311e8f98b0513b2b69d9ec8b9ca0a45ccf2d66a28c971dacfa2ba55b010cb588b12d63e2b465ac4bd11e48d962ad12b580864aa4b1272ad0be44ad5da2b43b50e90aa425e721accb90ac58b0d1da1262767ba3a67056282856a56bb42d54256b3cc5888a12f42760aad788b510735a4241d2aa764881aacbd0f1568f15ea8c2f5e3050a1959076289f22c6b29c4cb2d6b21808cf3b44a942ab07b4e87b25dda4150167ab44cd3b4ae0a8383da2c8da4c9756867ced1b53b15d31d))))))))
(br 101
(br 89
(br 127
(k 9 17 0x10d0952c6134923e808ed40480c54589da28e025dc26922026b2327a93ebb90a641dd6211e0a6b137a8e3e47478ab42ae6f51c04d6202691212c4fa9f5daf4266323c482c65124240fac74190f150ad2b81ba0c9a90c8bad84ca4a77a3c647e8578a90922eb70d588486329909f2b4c978c958a3c410b392b5624844c90cad78c648695b0921ac9768789258acf478857848878aac493a4b052ae26458a749fa3c86024343c5db190ed3f633090b93261a3b6321fb1984a9492a2a1b436d2632404f5466429916222af1324fa22a870c614c633ec85321e46184a7d764848315a48476932f11330941b1c64a4e8f0b1849153f4a284498d464e5faf10c62f89d27c8493921308b151c24fa9f8fceca3939808b147ced968b9404266033916262aa6423150128e6287d8f851e728b808ad4b5db491626289d276998081dd3d4cc049f325db2178880d7410e45dbe7749242485922b4c9475e34f03da64de4794a13e47c044793ef13ed1e2b1321276854ac5062427b638768850fd62a31da92a74ee43d1e435192730113a5ac441634951858d252b093a84e9dc8496a8f5e880aa642480a1327a490f2e6a9ad692c9e427721e8f202426924e458cb53da9880957495db471925da024052576d4e426f4c89b8b13c8aeac4a13ace446562484f14252a465214c9092664ebb24228490a7a9993c050f0b)
(br 122
(k 8 11 0x969fa90c351109976c2478a127e94690c044865f07095bc521539114b42a4de4fc844594ef16284cc8456993097684ca75211325393f0916f13a4cd1ca74793ef180c4c638fd42484bc6ae0eb0993848d2740a63093f4aba4e21d467e935087266ae7ecacde24ec527464a9cbef1a7c2c27709448994e8992824853243628e910a90a6484b2474a42445219eaa54e48412ac9a0a6a88a472b109a08e998a022a49990ced760a99ecd44a9018289974cae170f)
(k 9 15 0x163158291576915808ed1ac9084b22e56a712ba7c2de208f4e96a2d46292b4cce61e21f3d13987cad079093b23f4b0de19d3e47d1e2b0121680837ab48fa8e9f32493a3f01a484c9bc4048b248b64051536a9c3791f0b9594f47c9f90bc4fb13095225018f886a6280c3c589022c56e12ab176c7e7604aaab319dc3c76a4a474ed74d3c224b12544abb6762c4bb406a71f85889bc44fac447a4b0b1920debb1d53220456bc5122649511256a8c88925789fa9f58c7c12a9084fcc546992c451ab63e324ad89bb44793e4c8d6264f22f48911f4fa654628cada770f24e0aa7956a7d63013e82ec8cb2676ed192a5c0480c1c3262a21a21632c97689f80c4c2c4999c84cce50147c2d0f0902568b9326f2228f74c5421d621bdd28fc8497a2620cad8f827e2f1944c4fa771f589230854fc5c5dcbdd309768539db1921247d0913e20e3e27b1787c6676b122e43895c545d94f3d56c589764f54f192125391f1f9db25faa505acb50913187893a1e813ac2c4a86f4b86f54b144249943d0a21e8551ac43792a21287a426f4c837c852ebb8284cc3c4f52b2251e2843b8de990993b8dea387ad40de9987a3f211464852e879274648947c260241d0b11937c5c5195b5898a28e165dc3c2250598a42101a9a968e8811be9e9da5e2e12ebb2c4a5a76a98bba4a26125ac7dfab9)))
(br 131
(k 9 16 0x10f98ae4f53f41bcc98fa267abc4a3a3e51d538d862ae48485ca45fab1a58c918ab94b889b24ab1feb1031a7522b7788ff2e44cd72fd3d47a925265fef114b30a3a47dfb095d89109d48adc2be7fd2c94a849980ad443cff4e8a5849e21fd32bb1fa4543fbc6263f612404bb7fac51721090ae60a0de2e63f21808c914b12a978f82058a972ee9eb97e856a9c809622c448ab54e6f0fd538b94b8b14ac7e13171fe43c7ea2a9b045aee428cbfd621feb14847fbf5152d5922452545c2452652cfe4b97692c84fd1265dad57229ca5c7c9791fa5aec4aa3e8a94b5db2412b4b8f88fd2d76b905da54a722c9b918919fd2f798ff45445d361fc734ac7e96b184c347890517653a66f5908b12127891d9096420b1d90b14de115484b24552198921629154850986a4c3aa5282adc455214d89ab15217a84dc3612a722a509294561a3c52162a5e5e2564b62e5aa429b47445c37cccb58286f2d4c52ee42b94263e212f528a0de93a09eb2b21229ebb14ec57ac842d67a0de3ba44a52e6830d8788b2d50922a2ecb184c346296e4148ea65262468b5dc85fea908aa6c62899b15eb2154854977210ff15176fd15a87c4c7e89110ebb90bfd620b126262aa60b2d0912a48e9229762c845592b4ba2efd5c83f8b94d89b14b4ccfe995d8489734f4bc8490a3a485ea12f335cbf44863e3fa3a1bd0f1fe267fc56020bebb1fc4ccbe379493fc4c22e663165e314de48d214ccfef51362ed162ed534cbfde213244c543f90e4542b62a7f47d36b107f559322627f2431f4d92f0103fa64fa162569fc971dd2212352d627f4d92f296ff43aee12bd)
(br 138
(br 84
(k 7 14 0x4645a8da63ba50d1e646c98cbd17131a3c4c22ee9224c52b66288c7e0a0c78fba48b8c72d52195cc4478df137b83d9271f1466395b3109347a3f1923a18e9f36ba48fc36129b1391172f21eab45e1a2d48b2ac2d66290a644bc5dd20de23e4e46ba48488b2d6770d79a94829322b56a2b61213245bc62620a8b2a620d8e90a6456c2632242a0a2c4c54164ad45e847bdcb19dc261aff)
(br 94
(k 8 13 0x2d60a47dfb314d8c52847d142388fa9b13b4ca4b197fac408b1fe72a10fe990b6892de11250d6444cd69e8789827c50a3e8f1345c1be2e9184ea84c589d3c7b8751f5465885acc5122428d28d331f4d87d2d49296aa124a524fa2d662892268eaa69186323c9f0da879da65ff0112b283010b24f95a202a3116ad27e922b5327d8988b048cdb493eac48fa2691a65361f4569e435c644c53d8084f977538c89f26d5a997fbc411e4d8fb0107f3e936ad4c8a30a692a629f26245c8b5a891a2e8fc04da9b09f3e898a3e6d4dab56210e415ff3124a26c9f8f84f9e66d2d662b11ee27d6226d6a45cff1feb543c051309)
(k 9 15 0x88bdc2b4b137a1f010f713b4c5eea51e680c256a3dc2a7317ba94a7c2562e91130c95a9625f808e914b2b44dee2ecc93cd19095a949b7bba65e2c4749e6a5878c909b809015da643889dc944dc04fab109b1928758a85ff2113643d4a26c4dad47fab429ca24ecad30a959215b1321ea53fd4209b06d84ab5ee0ff0979cbcac9313cc2b54f3b52c3c21d468c87527697a6e874d93b56bfd630d07f274c52b4216723893a90ac60220b331b52178856bc456a8424339288ea82ac449576997f844932ad0da9b8a7ba66a86ac6120b129e6b01414036a266ae926a7d43563090b3cec86cdcfe4ed3543576ff4384caac6490145c3fcdb214caec3f8a2c7d0d1fcf2ad1123e8f13f5161fa891e27d4850d3f81f662bb262809d247c92a6642869fcda494a10fd3b4929f64284c7c7fa130d3cac53610d58c5c3159221b194c562fd0bb4859248428d0645c356221abb43bfc7484351f90cec84c5d62f352a7c4e895a029b5a9130ab89ab426c89a627fa1d6a0ff4e9f55b011090439b6029b5aba512109749f4a50ed4fa6c1fe8780880a1c95a029b74ad482897a76a9cc5ee26de280ab5321562643faae02788a794f2d66b0143c4c44e021fdee3c55a11343933015aa6c7ba32a509da2c9956925133015abfd422ac3a53a8b0dea310a4e9e22bae982a7c4f8de870873290d388799b4ed4495a1e6891e62470137d3cad26e4dd121d298923929b69e9f3ec248087da4a1a27c8ca749382856a2c418faa32129f9d8ed2b4731262426f4f9f53207d98a1b3909ad3e270143bfc464ad45884a7e2e25e932769f79897cac9f2124be32f343a9562c7)))
(br 145
(br 94
(k 8 13 0x1213fc6291f3fd62147175cbf4998bb908c55cbd423c970a9ae4929ea913aa8e161ea9915a9289b2b61a12b67485ea915d889098a4512568fa8b0fa4e50f5c95aa3098a1abb37886aecfe3f4a99fe3e9b0fa8fa7d6309226243197f8bb09f89b144cc2dea12a2a69126d5b1f163190915dbd612f105d8fe9b489425c84ec8444c2423c9fabbc5391fe2613ab71423c5328f242973583fa3e9b1f44da841ea7f3e936990fa4e91f23c84a72ff35a44214fd484de4783791f093a8146a7093f436c84feb9518488770ad489bdfe8b034bfcee4843ec241f672ff2e4de2e4fea308f977091398fbf4f1379093fa6c788fd3c5360599c932772429b1fa894888fa6c7d84a7d6301)
(k 9 16 0x5d94ef5424324e97a9e27e83e9d2bb2b428ac6024044a9d2bb07d28ac6129f14f425eb29212425013a53ef32223a49b094d5d4f1309f56976f57889dac48ca55fa26274a024cbd61f2b1625b92f43d4e2332f43cff5d82ee32fd1322ecb12fc042ec5dbb6132f0c5132bb7ac3c2de022025720299589014647aa02995dbfd1614e87bcc4a54e5d90f62bd4858f55dbfd5214afd17646563090f13a4a95d8a962bd42849d5b89d5d87d58c045488090943dea7d06d80a6d764250158a6480ace40562f34fc841230b78879ac5fa1db191622724cc7d0b56bc5fe4b4fd2b42b4ea4cc2c26dd212a51c7d5aed08b4a8913cc54d5d5195d4fc7d123b5d21e7311471f5685193f3b0ed4fa64f33eac6121223ea7444d22749421da8f4c8994dad44252951ab413e993ccfa0f3ae9f43ba741fd16ad2629ca42ed48ac602c70f5969fa25f494dc5a97244d2227d2f47d3741848b52bafd29c4261e152649628b19284a7dfebb1fe192a77eb14425fb1f087a9cb5909fa1224dad4b9136b11161b53ead84c049087fa3e9116ac909b3fac612ed9d92d172fd2264a963090a931cad12a63a6e131f0775cc3e522d458cb4649625cbf4589675d8b52c44daa54f211765889f80c25e70d15a5d8ad10a48a9c9b25e3e2b44d8e947d1252ac53e1d25d89f58c25e613ec91631904dc7d622c61b0923e5184ac7d2eb97e92149c1633584884972bb909bc28c9b1029784c7c48858d3d4e15a912e5470f13624eed4884494f3b4fa273534dac4ad84a7e0317))
(br 152
(br 84
(k 9 14 0x11344962b52ba2d58e4cd538bbdc8e85d94f2187887cb42961f3d25b11085a1f5d2428ba564dcb58b1d7bba43a5624497a56890c2c47e4274aec8922ea98ff4a9d247d12b10e9a79174d95a54c37c5d12f796c248e94f47e1610b44b1d358485dc245da65fef10224ad8fd4c4a98b217f83158f1f053d163e47e5a7bcac7bc5d214d9333152121e25c8f23e879be662ec895acac102976286f44c5d730510b31437aed72425210a79dc3de632427e76bb3150b7f89c9924aefe8f27a1bc5f5686f31d174d939486572f032672779d837ae48ba96570f2124153b5abfdef0d21229e87c249918e3785ea3d0f84a26162430543d5d264888c787ccc8686f43d5b097b8ff13b45890abb3b424ef0f1fe3dd053a61e6f20a43dd29f5d817ca59dc3c82a1e43e429904869e5f82882cae1f3362886c6ca7c2c86a4241497c3656f709da4295d750d3683de6a6326b3b243052fc3d4ef5)
(br 99
(k 8 14 0xf70897bad6222d5197ea84569122d5262d430ab5ee2b5da47c3e9122f5ea56c2c4354a30a72f70895b96a4bcf756bb523090934746d0faed4c9425b86b1eaa3264909faa1226895e8f74255a26cad284489362168bbb50e990fd7b9173fd1343a256b0110f2650a4896e2249110976a641267d8089cc248fc05da9b5aba43f8c53b53e1f4509329b1da918f9255b8a13d4284d701142c55e81471f7fa16224ed84889899f4205ee629da9b11f8091f3de1228e161566b1fcc5226269156bc44fa0210b013e88322c9f0fd8c9b4808b4a73015a9fa897f8ff43d2721e4faba93d3c2649f3887349d2b19045c9cfaad0ad0da9f9393b3cce689849013a47fa1e9395d49e9e56c244e55a5f22217ab58086d8492d425da894884e5ef0d21686a32ed0a11f6724489dbb632fd036a56321cd12112a31e68b56c254ab1)
(br 94
(k 8 13 0x2260a7eae42b6cea9887c147e9ff1f4487fa5ead0614a9129f0f5379fe995dc248493221647e1291212859fe995d9191a58af107f5183e93634c844d95b1323e7fa8d221ad2111647666f13f4b55084fc848787a937213fa0447e42879bc8487726e42ff4c851a143f8a326cdb2115a146772b4d709256fd5c88508f47d5644e1eb5227093f5130110a5a8991769b214b582844a1487a72b504da64b936c860247cb93fdfa1464dae44f9013b9367d1364f916ad13e2ac9f4286f4d4ff488ab1769b5aa2612b1)
(br 134
(k 8 13 0x256a71fe87ab41ee9b2cad43d57644cf74b55a1dd6b091014889f9088ca9dfa4a44e503015aa843f50a26d6a4a43e95b4916b3948895a2c56895a1e8b7e9844acad96a44439164653e8510e16516b55282d4809e65da6e43491fa3b6431921e7994b49c9b8095b0936ac44054e1fe951feb176838a5ca50a5a4e8b28d626d8492929684a72ed1e694843a2e9f76aec3dd0f4593e0eef74854ec518a3e890cacdab1488bb2c426dfe44d1784a4e2c4a387c044092236bb4438a724cfa4894af75ab243092b488f784849ab56a21c978b8ff3dd2545d213f45d83f8dead7bc252a21e24eff43d232545c10f588fe6d808649b5ef092165d88728e0211a6d7bad4eeb9)
(k 9 14 0xe9162fd1fef11764ed0f49d1b44d63091625c8f5488ab2b485aede2176f1232b1266b97e874bd5054043a5ea574ed1630f80a4447c9994f13808bb82bc447d19789424e51958bf53f2b043aecc23f4ed1db2b488bb0ee913d876b24ab2dc1fc617b98ab90f71371faea0a2568cc7dfa4acc976ac43a54a0fafd5890b192ff76887ba4c9538546a6ff29c7f4caecda2174f2132f1da2e5fa828b9244c984c7d2e44d0f0a73a54ab71224c8ff1d30f52aec13b87bddd244c48c3c648499dc9b4cbfe02b5089a32ff769fa4bc4ee0282c3c1363bcee0289a32ff369013f44dc14beb14585094a1e2a7404ed48adc4c8474ed809fa9153b147487f9b5923fd0f1d301425221f43d4fa3fd1f4d9b532bb12247d09177197e9011feed14747cff8cbf47ec14dab14fc8426d3264880bb562405721eeed0815cc14409db014288591d4b5eee92264851f85bb4379453b4bb2c41dd4648536b92b502163452aced4fc052221ee9216ed16274973050de29d03015a9012c482a241bc9f80813f3580ac4db5d0a5255764649b2956242c37bdc4fc7d132d0de4f87ba035d49cda5291f4052ead0c95392e25e3e29e9789ba9ac4b514a4bab4de11293aaf131624495b334fbb61317)))))
(br 82
(k 9 13 0x1fa5065654bd47e91727c7f9e61a5ee8b9cc34266a97a9da4ac58c5dfb1921e3dd2b054c2cf79cc5e3a5053d5442c48ebb5225a8b187ce61ae914e7b9da21af75498e4f87ea7d0e226f78bc444f876963191da7bbd58e1db191dae9216a99611db49546671f8b91b49cf724e1fe919bbb48daa71f86c243dcff888951769f089858ad7bb1e123dc27e42ed1db0989863c2c90aec96ac442e12ff212163098b8a190bb4276ff90829e76b195a2efd8c82ecc564a7c88aa47b9da44552c71da4c9721fe87aecf706f4cb1553217a889bdc84a7c889118788f799ef2b11342e9e1db099789da2d2b4f61e2eced13b87bcd3f21216425da16a4ac953d7bc5dd23248ba5645cf39eaec7e9fe79b14939ff0b26e1774b4d909568a91e68b45e7a4bca0b24369525aba656f70b57485065e9ba4612ed86da4888f5466124253e1d2a90e97ac3cfd0a97ac46563f47686b588f70fab1928ed2a5ea24af707b48bb4309528913e49ac63f09638f71ef410f72572788823d172774ad445862a2d922c44593eed748b11164fba50a22cc75a87f9ee8b2d553391e67acb446676465fefd09f5d8186768b0c2c77b84e64e4751f9da45da21c6390e4fcecf358c261b5b)
(k 9 13 0xe98dbd42c5e2ff23656c24465fe445ea3a612a922247e02828fd2a5723a405f78c14dea902fbc60a88a7c7492a445530f7acac7e9ea3d4fd8c9393f50f13a1ef394896b278083fd22bb185190de4fbd48788f27e4f0124e5caa64fc7e12bd0ed0e98fcd60240497c65fe3c44e61f017a8b13a427d7a5755a6108fa447d588ab1bc929f55af112d749eaa984b1c88885b1cbd8086393e3bce61a47c969fa3a4c9789053dd532b1d21eebd1d2c7808f71ef3986a463a202bd0a982a0253dfb2b4357242d1b1164fcd485b1c42de280a221bc9f6290b445d32b23693854ce52d97c35ea27cbd31c93a5f1924f010914f8bd2a4255daad63c7c938ed8d848a7cc78fc361220ab92428b84e9e3051e30b95c7509136484fd5c88f84c649090931e1631c9f93890ae42f48f7b855c85d31d958bd2e45c9bc4893b4cce984a7e2f0125e8d876cbe42203173b64e1db1b0ad768ad7bcbe130d24218e86a3c9f938c753e16242869dcc71d2525351332162848bb61a9f8d880a16435ee8f27c4860a11d37aa6174f95bd6d297)))))))
(br 116
(br 89
(br 132
(k 9 14 0x12513626e5e4fa1f2d2b40ea6f0ea8fa395a4f90d2b49f5888d4351d53c541ee9e97856a1b4f81821c8ea66425acbe0e26486cee1ebb20e8988695b3b918ad938872269b4f82b66b1345d3b5792321b3b87c0411e754050f468af53e3a294af56c2c2629991a268b84053614a53ad677230a4a6ab5a3c4d0b479171772344d3e4ed0b44c9ba77175784cc8c15ead9bc0c3a84cad55b131214ca06bb978a7c8c97c4c2831d48d21a785790f0dadcee1eed21e24292cee021bca4a43234689da0490c8e5a1bc90c8e3a2033b43c8b830a8c859da5f130e644d014dc8dda24685d3d070ed3d91aaf2165d93b87a1c2ec389d64689a6d522249b20e4386d4dcb44386d4dc35621b43aa3a2ae758690136a6c8e90136a644ed475461e43483cd6028d5c8f5040abb3b4fa1e8d4749186d9dc3447676878a756d494de4610b3b27d0f89bb54a4bd2329327223130f2a507991a021b4809e4768eaa989a6c4051a1250f2033b40abd5acf)
(br 122
(k 8 13 0x1470b21b1318a5daa429ecf26488c96162832b20a88d76269d0cf4590d538817693b10b56e3a4e64692cfca08ed8c8a19295d88cad3a1314458a4cc2c88932bb10e2630b37a1aa72725092ba88a8cae22ed54c3c3b4cf28298aec769315057667cae1e26443d764ed060e061adb14cf0c22a502ed89cb44adda29ebb33e1a08b4944ebb656cf29c3c88b5493a10e3dbb52a48d32bb8784cb144cb3c679234caec1d4bba5a9e0e099a3b142754e52d274cb3c52d3a52c57d1cc251d52ed89c842b64594ec5898a713f9499e6d0995d99f21838514da51d3c9fa6494a6a23464a3a6d9fa9e16f1)
(br 92
(k 7 13 0x13d53c3c37a2e5d99f2d1768b93153aa42354e5dad45a8ab152c5152cf16abb9694f099a391d85b143251d85a9c476963c952cf11d4c96abb90c1c8b93d2570d87843932af23c1d48baba95a14999e88f2161a29d1b0f5a8ae95d8e8cf9ec5c26e2e2354e4c9b4509321aca746ad64301152494c2177214c8992228d21c8f21e1ad0e5796d4351f0109927aa543aed6b03)
(k 9 14 0x8386b29e0b1533c33e569cc2c44a0e43ccf95c044056a40672909e25249c93e879934f8aa3432515589076299f2d14f8aa16678b58292145495912b580c34878b52a6428a8b581bb419f17808b131478a425ac04bb22a4ade2176a990b3e0e40480c8c1b62a13a6f33e43078e837c0cf12c44860678b1441d054588d415074c947415075ac542648aad51e2d53f010a913f2108f1be8e35ad606ed20e76880a64ed8a90790b3e269b117264de21c6f17e7e478870bb4c9bc2ee9e95cfe424761e08e9bd8a42c64d2d4e21d7644c2aea7c2d171d67c848796d21e5d94f3d5a89945c4869ecf8e88d33e271583844e1f15152b127422e812c62a8886f90b141367a37932bb1114e88f8589ea1d76b5256176b5868bb9290f909114951509fa3c8626ed81892b14bb22a67c1c539172f8990c94ae6a8ec5cde264a3479394acbb22e28c8fa7c759f0b78a941031d14f3b43c67cac5386f29d8a2059f1382848451c548acde2f3b2762eeb22ee8a8ecac359274d4f619e51d1b214d91719e35a64b595c4e024848a8cf286431d1325aa3b2b07b4e9176294e4552d29e1ee972167c4e0e2b49910e4cad43d8de4c93b26c8f2769493b809ed6a9d13a4686b8bb144dca3c4cf60ae9b1012b9ee76ed29e9294f1023dcedda4bc38a0292cf5270ce3dced32bb8189d2d623af1ab878d3d464860f17040d167a23af18c945454a2a3b2183a9c80a064061e2a26d28d0f8a8a37885da74a2cf495a0f1d90a644961e4d5374949dc662a06728d022ed0e264f74f90bb449d3221c8d538529328f15a7b4e92176ad616af))))
(br 131
(br 84
(k 8 13 0x25aaf29c959e62c71748a6c2be66156a5245161d48b112ab8489122d4eb70ad4d890a9d5e43c2be5687cb41ed5e4dab62615b3107b99c452b4d495a6b2d0ee4d94f217a8959115067f4511796a450f12e10b4597d56579134d89b22d4f218eb1455921121a7ccc55c252643c4dc841ecab96ccc4b55648537176292115648537171353d91d558969d53709678a12348e875244e6435271b23a8483d90a6d4eb9043cb57212367a6c4dc7417e9e87bd51615e67a6d32223453d44d8990ba879ecc5154747990f35434116439767a8689fa6caf2dc998ec854e1cc872bc3aae43a92290a6c90c7481ab487c3612bb058cb52115b154d890a16932364da9c1d52643482cf50ebb5c8ab11e932c421d72bb0871cd16a70ea1bd624be2a1d50d2b63e9b8493542cb129e26b5)
(k 9 15 0x5da3a43c82ccd3b4519e5d8c547c43cc2bba08a0abcb904398576f599cb4516820cf5dbd51399bc47a8f14894a1ea9d02f8ff3d5283f33d3a9b5d85da6c50a7aa75a83d51d4e94aab0f54e8529569d8e922a76285055e4a49991fa0aedea9d022dea9d5b8c533d722e448d297aa2c57a65095dcb433c5c95f0115e1d67f0ba58a794f294050b4b92f4fc184fe57a64aaa5694d0480c2422c7585d3d771d4ac844753d4252d5c91d10b8ea7ab945489bc45cc254e29c456168308aa859223aa7a7491629ad5e2c4b91016292d4f5732112d67c2462bc42967f6498b154d92115656a26f142415e67d2e0225e1684c74256b15c867ac4948b18f99eb94d8c517226c6b48a3a95b3d5e4cd1f13a42922cf55cb52a424789364892d8985594b218eb148988aa6c1fe2aa784ad517171ea12a2454eb706d52aec42ccf156bba794953ca4a82a79b54eb990a2a42c91aed6a0b5a5cb443d725ad045ac541fd1fa087f9a8f397aec569495457229c97a6a9b22d62cf84c344652125ebb504fa26d324a44dc056a13d5dc8448533451210db458084869e775dad572242c514196a8a5156b290a3ad6522d5219ac043269e26c568d68b5ac562626cad4d41d5372d12f568f32b56b1507711e8b1263fae66b0105790e8321a5788b254fe9b97aee1303))
(br 137
(br 103
(k 8 13 0x29c90a6c2be4295117404f54293a2bc9d9089b236a748a7c12290a6dee45e0aa91153dc1855b094f89d4b49ca2a495ee82a7ca99587ba0b390a7a97355555a26cadaec2426def2d8b853ce44fc544dc24a986ac44853620a7acb4488f557937214a86d212790a12c4819ca161a2428d23c9b1174d94f0554ae44194628c5b11f0920a9d07d4ea12f50849ad469156882a1d52276830ad4892a3d5426b578f5405092649684ec5e728aa12ad1322253b12f56e5a7584aa5360c52851a4a87d4289c9f461489ac275093e9dc299478da6d56c7)
(br 138
(k 8 13 0xb516a64a9cc526c579095b856a9495a1e569234d602b513652b25170d11e5392b4d89b3c457c158a11e41abd6ea914a4d853a955a578ed29d0d1ef2b5b8ad1ee82a6a3e94a8f2421f66aa7121435234d6024d5477ba0a9b5a82ad1e4d8a79a95d90bdc4e8369f4af958c92366b014158a9f18a17d3e0d6ad13e46b155e2b4835b86d314b514b51d6e1f56a61479014844f95ec9080a36be41535a7a5e484a9202909b68eb54dc0c8294227c4fa856a1428b28c4ed06415169f58841a7c8f276a30ea9da2c2651e5b2764ee0648e022060a9d56887a9e5f558ab2a443d4f2f92f35a84284d654a3d0e1063b12b478995696cab056c153a10f0326b01509ad5e2744e932af13aad132a928e828a7cac47d1dee80ad536c7)
(k 9 16 0x424c51ea8496aa916e2d4b7548852a462bd42158a789f44458a5ba453f2b0915489164885122a95ac349a93929735153418694116b35808b72aca97a8610f74daa6124b49da5a9484f96f3b2adeb5d78b1c3b522788b714ec50dab914eb59085684d95a46bc54e55b1426deeb91364e54eb58b8a73b4b1122b704e536f7428a722ead7889b29d22c50612c5ee26cad80853a449b76ad53e25af716e8925ab104dc75ee82b15524b4ad15278b14136b5368b52724fbc55b011625493b568b54d857496b123c54b149dab44056a54a6cdaf726a2d4a9ae93b96a02575e28963cc424a80b1d179c8a2a6af75a853e02b716ea79084f94eb114eb522e8688b63ab61229c53b14c77881da8f5a8a962a7c7889c953495a8ad62a9c0ff0115af745b1c1dd4f434f63dd014a516b748853b149d92143652b77a87f24490a12952a443c7f90a1a8ba8c203094861a54a9d7231d2d4844f9175cc248b93e2d58f391174357213ef72130d5aa1415a478754fbb6120f64ca3c96a3a76a7deea912145d8a22e64ab58ef14dc8c8b854aacb515ec5908a927c5752a86ade1227c504ed86c24425da62aa42a5da22c45841d75daa962c85ea2769cadc62c5c45e1249e42950b58b90f42539868b7316428b12b4856e275216289b5aa7c276b74190d478b54daa5ee27490a2ec913e45a4a2ac4593b4fd76428bb15e226c4cb142d66a257418682d5369f1225acae4af7095ad6222de123149b90bb606a5)))
(br 149
(br 77
(k 8 15 0x40486bdd45153311017893a245624555ec91e68ba4a3c476c862209548837d6c98a55532d2b6678f58fbc44c4db15828af818cf2067886d22e2aad2c481a2eaf80b1422de22a6425051b12b218688e9eb1b8291f13f150ed91c860219f1d1524f92f67c547aa763d51d67c35ee27a4f53e1331557cee06bb0f74fa3e14d1b67815dda62a449d1ee0eb1d80bc4369922053b1512e9ca2acf56882b3c98bdc7b99e991eaed548929328bc54cf57b1c4348ea1af740d2212a81a447ba066d96853ccf37c35039090519e7bc5d52b9036c0e2a13f251ef0d08f8ac0d050b18ac06761ee809b45d9eea95c8769c417c718ac141629f0fac78a91f90c0662b5)
(k 9 15 0x1567ab1c528cf558ab2c4909e2a515a5d9215bbd42b4de9690d90ae52e95062ac4b54f96e41476ced0b24a895d8829da951625a96e768b756c06621dab12ed2e20ac52b4bb2624860276ade3a11621e9f25ddac50429e2a1678971e2cf62aac22c4e9e2ab63ab42a5da27e925697f13f6b46d2abb04aaec9d91882a74a909348ab4da20b2d1530f44addea16e55cc5230a9a289923f174886f2664297085559764b5214b888aad52cf5c9dc4b8c55489f9bc975d83b5524bbdd6e6788abdcf11164a93ec908ebdd034b90322af34fb1442d0343d3243895678ed0f14ab3e76bb092bdc8fa1eed9dadd4a47c87a7c27f0f76b1c43d3e3c59243c971ee9f33d8ead0918690f24278922cf4a876a1c37a9552bb0f71ee272a587bb5222427b8892961eed54addea4cd0b2c4a3a6685b142dd2abb0fa8ba5c3161e78a0679a2ea513e2849d63a2e3cc4e93e31d4325a2a3b150957a9e628450b1c4b5213097678a564a4762ecf5786792f0d02c5230596857b3cbb21686a5e429514b0320a3de663de2ea95ca0c4b94a244ab1ea4748ea22ed48aa45753d1ef1d222ed54a958a264cf1ac1da919891167bd4a96387692e3dd0b44c9c42c41a1686bdd223dced54bd42252227655bb55222d3aa55b8b740455b1462a941b606315520b69d1ac79a3a3e9329363c555e1572d0c54b99e9106299f0599aa57215b013b43dd0b5ba24358a2a4d8eaf2e41ee76aa62a446061ef3b1db2786a956a8f))
(br 143
(br 99
(k 8 11 0x46c8d9014353b20a86d6d1e7b10529701569ac1da7b5486b20a789da7b569571d0ed9da36ada460cf3b4915496b3b4788f4040db1533e768323623c839da455b092762b709276adbb5523b483277311099db3c49c5f35d6d5a18b3133d56f50ed132849db3b3d9098d8f74b480ce515091c04fa4cbc48a99e25d2a4e603095690522aa5c7482a64ed2a233c76a267654c38c5438b3c3892b233ac255229711414325533e915569db012620e2ed27301919114044fa02718ac256a9b)
(k 9 16 0x315221924dae4b736d752d3b44d8bb7a9733f087adc36aecc5ae90f2dddaa509d5d9015cb3c5890b5c84248abde772f242f353884a76b12d49d852c2616b9518b9558b6aba96c24c925e79b14848f390ae42e642325e284a5537172126486d3d4454a59dc245392331a7e4ed233ba456e3d48a8539b642a524a53a44678ee276a548d2b095d917136a72443f9564899e771053d4df2d07726c3d4daa79f99f2125ea089da835b5299e1467726e47095c856adca329cab0f6b926c4ecbb0f69b84c8d6b0d1625a8bb15ab53e829e42c5276b712a2644ea254ebb7a884a1b3b46c21b2542676b72d492a124958abb07b5a9568f10f9c9e248ccf226122dc1db318db1486aedeaa748843d0d3e8f78b9213dc5b538b78496b3b19e79a771b0f74267616b3d79aed4a162c90f57890a46cb148b14809e68687aa131b14af390aec7b87b8ed90c066243476c8612b54da7c33d1e2dc44ad4bb538ed0368bf3b9fa9c16e8d9b53148c5b97d4ebb083769215383aa7682a9c27e7e90bb4bec57a8b51173b4bead22e76b145197648ced5ba547696a62a3c41482cc56e2d4569daf58d83ba2f310735bcfccf16e6292e163c44ecad9191267c249da7e4fd8af52d8ad4341d67f1d5da9c85853a124fddb3b5b933425768348876cecbb2169db146289d9e70d5aa3d4a2630514655c5c67c2449ad433e1a8f0b79da1620a6f5da0c82867c167a2370523687a42f311b82d14ee3dd055688291b3f7aa9d7221b09131829323dcf53cd0553a12bb2222451782b148290d4154e3ce2e544679d612b91722e5317b896cc60a246752b4ed2470d84ad536a9))
(br 155
(k 8 12 0x10909f0feaf8a90167cecf713e67ab69dbcc18b1914a57c5677030a53f97240c948bf3f5b99e1daa945c45d4a8ac0d5f0b18a5a9151ee67c2433e12769155ac2d52247114549d8f713b54b3de64ee4709638246b580852ad5db270b55299ef7123808a57b99f0915e202b548e131586927495191da2dcb58494a5cc8c222b584c56068f2128a9098d8f70879fc6d150778dc245799e13243bd42e4ea4cc767f0b5485585ac25159dbdc84bcc84c6e4223a8a91d78c2c4555f011da48ca55c8b92bd9f098b8b51eb1b1e652cf37ac851514a4064615ab58a95140479a36b167c261aa7)
(k 9 14 0x19e8ac3490a1a63bdc18f1504c9a577218082246b5a9730113e1d58eed2c41e70d484de4faec4f8b92c61a908ad63b3e13230c718a5aa7e02203153cc80a13233582c4e25cc24519314d6122bcb1788b990c059e14ab925ecf16a6388097d9f3b0b937bcdef1712f8a862962485771524a119454bebb3685d85f7bc956a0812f8cebb90a9676203151da2c62a48e02b51254565e91aee120db254843596262977235cc0c2d6121ef1548c8e845c760a475237ac3c8c8810b94096f3116ef18e884c64455e667c766b0b5493302ed3e33d171d80c8c22d4a8aa470f0a54c4cfae8649b491768778e8a324c3b16e731224757253548294a71d45c2e424548abdc4a521456770f23a23a102b929cfe428ac2c5da2a16f1d2e4549725dbd6421ac9b2ec5a976f333c5d8774d91533d173b84c8e1a33c80c5426c36a2c737ba940da34a2e2a4edee3ce1648479c55053dd373110f246728aa42485153c5931d25e9a8a548c98a6a97c5497a62ed5ac249c9238487ba444c6170911d80a7b21408f7139484a70b1ee9b54ae62e19f091225a88736a131b22a173050be37bd61e15e2f8df1d8590506f445364450ef58d89b0da7bc4491a370923a8c9e64399e33cdf0b9aaa48e848ce65e11d9ccee1e244a913e2ed52f58d8a58a82ecc6f32770f1354bea64fc6c2ede69d99f2384c36b6a7)))))))
(br 122
(br 89
(br 137
(k 8 14 0x5750d19eaf3149908b8886f22caea66029d132a915d4e61611e8b2649f62a02c10c59c84099f398c86294f396089ab0414f3b9a8a795ce6030f17231454bb4629db416483fd164cc2c4cb14ed60cb45061a28294c354e0a33ac9d3531c2927557a3f1107547b0616265116789ab249aa22a925a97a6ac1768a0c9c93d2443e728395b93cd603091394952d4492748c8491615a64a2cff1929cd3e168924a3e8a7a8d169d1273e94f45b1491a52a7a482b8d70118e31d4f3e916c511657a9f0b14fa289eabc5b1b6aea795bc451e9e0f19c9f46f2663e276a3bfc60c242bd3a2bc9cbfcd699808b91827d22c3793e8fa658a296c110f53d23a3aa5da2644095eb929643d1f9cb0450932f10b79d86f95916a95388d2544d9e4539daa111da593b52cc22767293a659f21)
(br 133
(k 9 14 0x1013052d14e2f532f123e3269efd05cc744cb25fa24e94d25e20da7ea660247d492528fc06124264a404f10bd6095d8895d80c3c4a51625691c0532fd9e9e43d878caed64b60e30460cb495a9e27b2b53bc509ab860cb5091294b576808aecfe56f136878a7f2b4058e4a49fcadfa4c47e89cbb583010b9304a995c449f9012e488aa4929114e5dac195d661e8704cc05824ad354943064b014c61e2e454b241fe879280ea6f369cc874cb065a1124cb0422499aec05fa51caf0c1369fb4f07363c7c96a629ac3e122d6bb0cfb59aca71294f52d4ca124f54f571274c99e4a52d83837a6494a3aa7426ae6d212c711d3c8a7949014493f4ad32fd78a544fcdea7a1210193b0509080a5727b5bc4da27292b04f108fb04ea56c258e0a7cae72c115d958993064b0187c1493880a1c84c9d9e424f14fc9293984c9d5e2769ea73531db3f87892a46ff1238083a9dac996cfc91c3ece2124d55392c9c4cbfc33c754a91229d06494f73b8f8c91398ca630f12964bf49393549d0232663090a949e1e0dea9a6b0f173279cb049c841ce467c74c99a8c9a4bc69ea3)
(br 145
(k 9 13 0x3f4b9324c1107a290d41dfa09960cb46097a56d1f9c95a64c24424c9ad9723254efd979ac88a02305112bb018791119e5164b070cfabc05e2274609e2c533c33c99aec05fa2ec5694978972cf0cf369fb01849e4808c93065a0da33ca7abc045d94e678cf36c1de229ced1572bece83a3f0128a83aee12183314048f93b53977098784ca131f1329ea52a70997887b4f582bb1e2cf10f4fe82848b756d2b26b1faec05fa9521e29e5218288c3c2beb6539830976857d2c84cec49d5e87d6e02172808a7405fa849e33b1fa848bd78a6e3e2933128449ca4a66130113e8e96747e02f167a8c30499132b962827e127fb0495768ed1da4c95c7f9ae0220f4f0fa4ab044aaa4b904f95e7bb38952e69e2be0e995d9072844dae47697641d2a5c845d5ca34ad0780a659e10750b3c33d4f41cea80d2c848cf8090fa7cec22d9e2a45cb3c9937cac83aed4f21)
(k 9 14 0x4a94e92bc478c44928639932578c04369470915d8090184bf4325fa84c349294e29d722e525436722e499132265724a9ed76133254e484ca450bb6032121232492bc44363f0936880c75fa0cf4cc949ea9c53ae44f54e67c74608a754857d1d3211aa7265722e4a78faec4963f0190c1c13a78c04bb3b6323b42bc044f8a49320fddaa912eb9a7aee4218290bb49ca324d50990a9c84a82212959892d4f5356083b50e53aa4c12e642bb10d30672176c1988a7152ed8ca021db0d84d6e1e50480c943b499808b9306eb0f09528e024960af10256ba8912aed63861041ce436d05468186c24609e264880d75321465dae48cb0451b2428e0228d0164d754e324c140440a027921a9584bf480895404618489d2844eb0484c04fa142c10f6518834aaa5da1463c99c929721ce027725c809014087b7fa7d321329712aa90a986cbc2558254adc21a466c73941a8d4f218fcec638b92a45c93253c1476c0413aa12e4a953c46423c4c920299242465294a8c13265ea77e9411418f85d94eaf112cf928a0c7c67c94daf12025d99e47cc52ee8210e57aec5c932cf928f13044bae45d9528725e37a3e7308d5c93254abd4f210bba091d13264d0464ca54efd83911273411824ec14c510eed064972c527260a24304de9da08954854141532255db1f1fa4053a1172f274c19c90109ec050e82ae49e9dac14283b65f1927b314452124288c1552a713913a76c86221da8580888a1572cf0993b4988ed4f58225460cf603352424853d43c46ae4d443c954183aee1f2b))))
(br 83
(br 134
(k 9 12 0x2dc4b99e40ae412e775c889c3c4494a23e774ad2ef764a446288fa5c4b9dc27ebb276974691f57441e3f4b256679e647e7697409b573210e6216322465292f196291944488a148889790a344860e4ba844391a9113b244f39093b33cf38ca057242cf712225d031f23f191ee3dd3d3a90f1125e14a44cac44903239e8224da2958b2b7bd0428d2e2249745ca592fd2968d9239da2648d1b41c4ac7d763cd1b25d0748ccf041cea9ba0a76505ee4ed9e815c891bb41846d12e83a46831f0e24692a48d070ee9748ca593090874e59214682d463228c25751368752ed12878889fca44a67e97a3e89c4427e94b261695cc5ee0204db3ba8c644398a5759331878f743cbb25d232530716e5dcc612137071ee439b48390e8d236256564ad3d989299192b22e0eb7246afa76829054ed234f875415264c487c1d0ec506d988959189583aee42a9)
(br 84
(k 9 15 0x56c84a1e7bcc479c8d0714287a12b904f61f31439eebb10f83a264c4f1445eec523646d13af9133dd0f2269f9d9e644c4494243e329d3b50ec111f838a11231f21c8ec161621c43d6d1f13d3b42ee625093d3b58b5b43c4443c1c06d4e50f5b62a3f058d8c547c948a13163b0b12f48d3362a628fc45ee29ec147c5790e839058fc44999da274ed5098a8fc6421d766289d97c47cc5ae9b59218a414bf1d60cc61f3f2524fca14c4c5306223062623e62c449cb060a3255741c4460e3061687047cf582445294f58b132624463e16c98c74989b5824ccad1b58b05789294c5131e22626d60c15ee25e4488760c649c9351833d43c443159221d1a17d5a9ecc61f2b0a18e8da47d1a47d3127a94c8c8d917075b91f48c8e91a43cdb310638fc1d764c4828953ac7c09327e0a6d989431d13147c9b3d2268290e508838fa7421c8f9d542ed6090f12b60c153d27e05f82a04958aa8791343cda8760a4683a7448e1e22c60cae0a306261cd2383c743052387843916c189bb58b21)
(k 9 15 0x428915d885224bb7ec0487b24266462244cc7d4a23e4925c6d21683a3ebb64bc48da1e7e8f115d82a1f418f880a1c853c4bb23678a02405417e9cd321e247e035d0e62da1f3d2a280c7592414f143c8f9e6fd8cb042257646c7ea1e4ee122331f8da548dcf48fa12f721e84a722263713609093048da1c42676f712260c4d9211262891a65770110548d3244d8af111b4e827626f136a1e7e8899b447e0a89c6c82bdc4f5761029d3b6730f11b46511439eefd4481b60a4f4f77e9cd32c11ee3ddfa3dd1378887a551321e89a3af760b26569f14a23ef1425223c49f5092346d1f2530712983c044fc241854a47cda1db3148d3e995d9190cf41e529119e41e523b48fbf632a119e99628a5274a799e6b13a25cbb999da809f4ae9074069641d0f79a8444e66809db3921e799fb191fa76c242568d9cd320734e9da999c89d23e9112243a65769f1fa3f47ec7d764049dc7c7ba024ee3efd84879d2c47cea9e8f3809cc9eaed32956097321)))
(br 77
(k 9 16 0xc77ec045db2464844b14c94f91315b1f63891a0e0ff23899657af10fd5e90544cbb1057b9018f92983939024ce52991a4626bd7890d44cf13f5922f486cb4408da20e8fc3462af523215c9bc78841dfb011eef15e848de3075d9011930d1017b99f2b1015e891a5ef162c4eba8b0919ca5a2edfa06d808af33d2abb78883aecc5549012a48c92341d1f80bf48fa5648cfe7b92341d762468fc050767bc57a0fe0ff237b8911ccf167af42e52217b012e4e641c4fc4d52c5123808cf8f8cf5060ebb90a644e84ad8e5ec044e57ab97ba5a2841b53250af47b8a5c1e3e2459e41c48b3d7ab913233d0747d72bb90847c41d9f2b4a890c7d3ebb082cadee8fa26c778c9464891324bb95a1a63886c6c898a331e37191764dd1f639ef1154850b14bb11f2ec4091f26eff44cf2c552889b1646a990bb43dc91bb4bb548a947c91a0e678cf8fae6421531f0972bdda47d76c919e1be3e23e6fa98cf1418f9bceeb98688392341e27010549e23da268f122549129f91bdc91880c8de23c60e24626cf17619f213b891a453e52cbb33c89a9c7d7a1da67c7c25ca98fc6c3dd4a17a9167c4d8f09)
(br 92
(k 8 13 0x3baad9f1317633d4307080d2d8252c529856e5586b4b8ab678610fe995dc7c9088f1ac89489821ad7615e6b2848f10e47d2e1ad5e3051f33308b70fd35a5caf379210af5dbf45db05332b1222ec83a2695a465a4acbb9089748c1ae974112f3b2b6f7276cf23e294977b9075da5425c44a46a32ae3e41d7625dee2ad9e7784c3423e3241c8f948ff44c499770790844d8a8f91f1920f2925689a0f213791341c44e168f47c24e3e7b9075dc3612a90f74052225caf23ea312e57aa494946fd06b2555e48d460d71f18b074bc84c225c33e2612f2183abc3f602a318aa937847d2e1ad9f392461ad5e47d074bc841acaa57835c7d46fd4c88f0a32bc2461680a3e471312e25ca391c7c80c1c2266b57b3e12bd)
(br 98
(k 9 14 0xf72a48caf419e5694a8b3b616c71925493976c34277217f9114edee1daaf85a0c48532a092176856bc44fb245593ec11eea9268f1484324c137d04992428da22ed388ad1570f12e5687d55b3c3b49990a0a324997ba7e024145498278c2d112163261a4cced88cdc548a9608fd2a62242de2710cf3058e2449ca657b01479194150d043cfccf2be7a82c2c608a93065e11154982bb1da4cb3e422a421d52c182c3c3c55a5d90b2430d2430f54bdd072b09f7899227cab8085ea7c4e8c1224c94faec60aae82122a92f455c853224248582ab1117b8c125e42a9768ed17a3b552711db3718e5ec051e03ebc58ead09727de2bd2424151199827697909e4f776aa44cd52bb41c7c202789e499559015da1a4844ad35484f22bc50a2e52f15e9210a79c642991e221e2290ccd530703051176a3d5217c60a3d160912430778af4839daa957880a2291067af52339484286323b6223b48b48e42a91232965648e42f10ed2d9162950622c99106a9908418f76b46d390ba3fa2c54bb66ac14f855bc44ecab78a9480b3c4f84eaacfa13b395748588f9d956a545b058f13)
(br 86
(k 9 13 0x44c3dccf1169d63c441ef2b47c5ba4667c4d7a11393d25290f7958a33de3e33e2739638bb08fc9c9587b2ae3e2de273944b1d3b0132441d767b8c94c8c72ed1318f111eec99990d4a451a27190c78fa271176aa42bc89a7d9209544e3e44dda7ba4420d222460ebb2524edee44c9776b261a18498aa444d330106b809ee4499e5045051267d4e3e52c2bcd72f838f720f012245191ecf89a457a42cf70f748b3c1acab4493bae88925c83105939aeb62ba9167c7c30952529351064795624e6f3586b30a459f1363c248f8bb8388fa547ba7caf15e2942ca3e5f2bd2abb958a3147013dc8088f2be172b10680894bdc41aed0148880d0497cccbf1f0519ac7f809ef13129426024c43f95e2fca577075e89dc2455c4c4ac5191f4b8f92989c0495a3e296270b21288a164c42fc050b9581ee66614244ee1282953809f63e0bf3b11ea589bdd8ef1)
(k 9 15 0xfd1daa912a2349d9088c9fa952167b88942cf7488f77ec3413b198fc84fa04ba752a4fc84465299f84ad073f90aa5dab706b20e931fe0244dda41d9e33d192644659e075649f56f2b4a88b1ee89a5690c748fbf487a6a24f1326642ed4f8751169d2269591320c41883899d642ed54b04226ab789821e22947560c7421d829d08fa5627e26c18e843b053b33308858b719eab80cac40672405fa9088e90baeadc6499e936088091331202c133d571f156788f15289cc059e20c4399ea32422729d9a889aeaad83133e88910a3dde2cf44c33e5640455a7626c145b1c999ee33c43ccf95a269d8c92b41c8ca73132266110f3f51344c7c44895cf5139ca330b12b929354ae2615635c4e42f721e14695c3c51c4e7241d1390895c3d138cb3d8244c94c1c89a0e8b0753e8a3226839fd164cc2c4ae1689bdc8f93d116f795a0ecf7895d0fe5187a39b0428e3e485068391f0c695c1c9f1398fa26a39998444e721463f9135d608a31fc1aca38fa2739465e27d0c13f442d8ef147842cf79fb1c9f43c7ba3c9c92143d8278b3e5648c44a322d6aecd672c1899213f494bc60e8b11f4b8ff47ccf5189728dfa0d64f94723272ff60a6602bd)))))))
(br 98
(br 137
(br 120
(k 9 14 0x769fc37c0c378fe950de40d213fa2c3f8c93dc91a727f4083fc1e06ad08f459da1ee4b4f4dea9152244fa2031548d074592341e2ebd103136bd3f85e9532b0fa2b54b0347aac51e0e24b07296563b55241c8a9f57a24b07818a2c1e2eaf0913251e979235788f1bc91abd5240483a4448d5f2b3244890ea914f83a2e424bd5748ca513a515dac108c952ada2c1e2ea72d614a7dab9033d8454a590a2f331563da371f0b614a44dad7f458bd2b4f6f72f82d854c16662ac5296def2b183034788b2ad210ed60a2a3e9234894b2b46d4e48c76957539ef2b40c8ca5a5155798a471722ec9192548c92a6620f6abbde468ac85369f272938ed818a4c544fa0e47d2c3d9254451e83cb45762a88a4a20f1524f259592581da4da12a45936204850867d4f99c3b5363b48b5686b819ec15d478194729d0b95a3c2bd018b853abe5707a281267a7d2171720e9591a9ea9c579523689f24a2e81842a7c2da3e56ed13e11e4fa253a57895c1cf325ab8ff1fe13a7d26ca5a79bc83a9c9f167494de4e51913679324fa464c92a5da41d4eaf90acc82855a24a92962a2449b2964a2245593e4d92c57956598914d939348a5184f22ccab13f1544d74fa1ac6515e59cac55a243c9169b4689f244598d6a52d652889244a59294ca78af959bc304b3112915894a8b968a927c47937231492a6d7155e82ac8b2f9129f1123ca3c48c8945a44478a98aabc1f66e9b07d47845a0536b313645885ce5198b87f55a955ac7)
(k 9 16 0x969039cae43688b3c923488af2cc9b29d720a57ba2ca754c845062a908a92448aa9dee13e8b81b244ce5a9091722c26cb1136919c855a1a8bce51222e8b64852cf48960a7c4e55a58982c70a5aae9b8b85f23d1623d4ea97b92d27b212964fb04516be41ccfaaaae33d07a5c5e07110cf13988cb44c86d4d9164fc55621369ca45720bd37ac422f2d5ccc4588ad2f49d409315662b1915a29e1a1a53a08f95cce5b11548871668f10e8aa7287a9c988abcceb224e54cce2248a7c13f119687f246731711e4fc0c2825d2329f12b94d3c23c834ece50e48b1d830513e8189895ec911148ac65a46457b24558b13255e7914e91909291feab8a558c6433e0640c67cae5b111360f64fa0c4fa6d4a22c7fa1e8714f8599c579ed662448726d9f2154843d1ea911f0311654a9c81acc49ca990891819fe9f60bb48391731c9f12b45dee31c9f93a06cf09b81c1d2222e8697a9109f2f6b72321a2457a819ec27cc7aea1a5e86389b4f9f426d8ead136bd48b3c6795e638a787a324d93ab39c85c9b44da32b30a75c8ed3c922cf14e4d8af29c9b9189f2bd1913a9b59d5c26d662347b33d2226d7a4ea1b391165e86f1fcaf4e8a7c7457a7607079084e54f2f91e8b10e43d16a7156c71394788f8c90f83acc8c932769229f6082f51f33504a3a8231d21ac85599eaf18e872f41ed0e8b1827d9ad3c14e8b102648bd4ca7c4d54150932c72cd0e15663966c10ab639661ed3e993e863d3d3907b64a7d5e27c4598f4f13245a344cb3d376b133aca8a29e6a2f68240c29e6a8ba7c1e2b01))
(br 131
(k 9 15 0x1032f445d6319444598fd8b9252531781a430109b8b9192434129c94c95174a88bc642b48d8b8bb929e5661e44d5234de327d09594c5d7af104d8a71729de2a90b32a42832b45e5a9519321788991770d1332b21e5dacdfa4b46482f52bb4ac4da515531508732464ace6a2cc3794ea93267e47d0129e563252f4162ef10bd4c8f16493d4150d54c8422576252b148895a432380bf5373110f4b52186881d1429e979ac860243c8d087aa45d8bb959369198cb40e74752e5a86901216a913680d2e9f21829174641762f0112b2cce620b2b4354e4ac55af66731252808532ce4243429c85032ccf64849490390b24819458bc053640c94c5c43a3e2948125459a649f215dd3dfab922251460a8a9519e3fc560204dc5d722e567011025ecbc406969594f81a2e957e8489317eae459a568b922c18284895ea94dc0de578cf4daa60a7ea546489b54a9c28f612c298d45fa131a7c2ca7ac34782ae453881a447913ac90f29933d3629ca5c5c8185d95637a5ca64dd3d72172409931757c06431d136999321330b5990117699bc57a325153f61a26cbb2cca5a36324b94d8952e57741172548b95dccc5e9664d829936b9324bd2cd772510b598bd12a809cd152a53621cbd2a4b35da6642ff)
(br 143
(k 9 15 0x21a828998090d405da971117b8a98285b3cd1b58a7c88a0a1ecf380aec4a8bd435117b8a982a3c8085d9597ec052a14ec1828a91529f2565498264a9c4ad4e5b1526393e7b12e4f9113cd4ebb7bc74153117b858cf38b89963bdc76c86020a92da96f11532d0817891754b1c54c860a2ccb105896723808b11625dc84b3a7a6426642a712a9098e26566ed7e882c54a2a2a2a622f71177b8793dd32508b364bf63a9b1822cc60922a7909e60a99d8a764c3455c45ee4e42658e12a5d93e53cee42c114311142484958a79da2e5da558214e1cd3e4bced63190f7106b19d8678b87959b25fa22ea94444652a3b48da9e430b04990879c652a5249548533166ed0b32569219e838c85f20e73179dbf5e2a521a5e8830993b4ee41a45521daa90f68da5c8363864c94990ed44521415527b16282876c6460a64a990c6d3e4344caf499aa57618e1e4b1326427d16227cc77892164c94908f148552ed06393f1590a65364b492892bc52a4ed6297d143db1c4653276bf44f8f227d3225d92978649329f3d84c9ee172159bfc137177b92d48447bdc24672f3869170b35890d2f5ef3909559b04559365989b2cd7a1dc9b2ccf7218081373148cb414f3354966c10c15592e25d065393112254b3d3612e4d9bc2665ac12a56721828c14844053148536bd06198a02909624860ab30972ed0647842af5214d83da54415029723c5d8c1415213da65674f2565eccc1dd9223d2fa782ecc99da569723d66a7052ced0610681538c129576558675981be46f34dc5dfab9)
(br 128
(k 9 16 0x4545e9765cc848a87bc767f031215d9ee9884092c8d3262a12137d2d9f170de52cb178a2a1765797295262b17e88b1164ed5c7b90c8c05c94c957ec8e1a43c22eae2e4a70b08b4eca7239082ec40a96919ad5e484fd5c93b48d37571213f53648490c75225787ea057253262608af8abce2ea713e45d0342d5e1ff1921643457b1e4e81d648aa3a5e8b93fcee26a869ec36aac8b1565c95e6ba795b4b1154c9565690d5cbdd1e484f72e485a2eaf5390d4e4b1297173c43fe971522a679157f87b91c8423b1591bdc4ee468ac0d373722a3f616454fd919154e44a4b94e60b5d18e3ba322c55b259385cc161e40c81a2f3b09dd76424fd3b1194cc8c9dc5dfab912378a2a264266775d132ed90bfece26c538fd4799eb909b3c83b632f14aa42af03dcec9b90bfe6eb30c125c5e9825ad769f15a8f14e15a5ea5cc147853bdc60c153e29d9f1d4888ba0af1162fd4841b48f349322459ef71153f6968291525dee25cb31229f909150f32167c75360da9b10ea72cc102fd0db215387ea5c7ea426d4dd3c2acee2426d3054e17637a5437a6442a9d670f05ea5d2225c48e9f4b0bd8ebddfa3dc951fa87acd828f0a7869032f48187d4ad15220938ea558247448c94a790b3d723cc9b29c7ea425387e9e29547c8c25505484fa8b837d3d174d84e5457eac48ca554e1e27ea551e9714e8b8aca1d4221d92204f21b47d0fd3e8da9b29d6315115272913c64a2c5058b9214d905435451e29553b3c5162e494f221d2164853c84fd5cacd5f2b)
(br 134
(k 9 15 0x1211fefd0f329e2a3b4a7908155023cc30ced4aa77ec649096695820e427b9e6a520627695c85ee9b45a2e3fc7b92b93c4414b2b41881a4695a6f1d3fd36176ff59c85da1428710e82a05211e73110b7b84dbdc246162cccf95c16431d53aa4679da45ced4d83f632692429153867cac7b92567a6c3cacc9ca9c7e8da6789f5988bbf4a92b685917679b5060dafd53c654a2ce4e0912a6562441b632fd53843d16fd59a94256f73cd524852211653cacf30de53a45fa9b98885acc9b7fac422d4a2c52245ced5784b9620957ba7d76911174b8de3dd3e47a94af9589ca42ed12254a2af312176bfc8a9167fbf5360b115f2176c0c8a84692a54bb642ff021e2f3b52bf5664849c8872c5318abcc53d2b4b9150959b6772152bdc58830d05213dc0da3f458feb122e4853d95a368752bf54ec9166126a93cc4b936f79581bd36910a533e56256f74d88d2569526d672192891136f30971de624ad36f71518c85997648d6b3cd3751a7bf62e21f5b484053a7c2c67cae424c61ea91222955b2a61ef312e25697488859764d887a1e57315493b12f4b9414ed2f36cae42f71428c84ba865612e919dc52cac90b244291740c66762423ba8442d2390b244291748cf325691aed0319a7bf54eb9)
(k 9 16 0x4fc5cc864633c5d8bb5cc8e2efd04faede28a9fa2ee423f52191bfc8289dbf5624f5e2276a50f71548e43030f14155224257bc5051764ec5dc8e2efda7a9c0a554bb4638c757bc61609ebc4faaf818799178ea6c9198e8ba06a509b8ba06b92068b9da53abdfa17a7d3b43da7c4c9da266069b7fcdc53ced0815c9922c5375cd4a9e8f12c5db170c95784caecc952a3a324bb5cc8dfa3f60a3c43f4d75b25e3b642bb04198264d6cbb7e87eaee9e48443cc9ad8a7a1d76fd4c84f95a21d76f19292d3f421d76f128e324992a5772176cedfe243050a92c65a1fea990bb44399e33c8f9d92145ca722e485db3b5789ed5c43bb5fef1858ff45c9dc942bcff92cdc6493d789820d6fd9b89dbc49dbfc58a950627af1929213f44f83edae8e0fc671ed76f14a83599e26576fd5cd3e06b312176851d258186f14f43a3c96b3e16a512185a2e9294eaf7888317695162a71431d1e69d843d4f3b58853cee42264f311e504308da39df56553ced1d97a94324b13794f242c92c4fa12aa10974aac54eaf266798af5d90f22e53abc538a679aeb4f5893b9085e9e74f45e5eb97e87ea3a9b1fa4748ea9d52af0b333e424cd172074f7eae60b2b))))))
(br 92
(br 128
(br 89
(k 9 16 0x45c9922e45d5d0d69eaf532a322e4cc0c518ab28e2e574bd4c820a7d95d7495a273d22644e570d53c3c1bd2545e8a2ae993688f8d75d5184ca3e061125da2e8d24e55ca38bcf61ec110d4d51e44c82d751d08711f051ae573d4c89e9ec0a70d958ff9ea1d425749fcf447c6f9c88f1be7b0d11e8913d579ad4656c92a1a33cbbaecac15986ce54513247d76570512baea1b130cf42d0e4c88123c8d2266f2165da1d4e26495a6a8f41d573d13d85a8e1e43c35abc89a0e5086b4cb3c44cf60cf95a849baba0e8714b3a99e174814383ad1c93b3e268f81ad43fc87509364352a2ac9b2bd07469070fb5d15e44cde67cf43799f1d8b88d1bc575463fcd625d767d24625dfe37a64296a325cfaa760891cac1be3b6b0af2aaaeb3ed654437d151d83c5c4355d9592bb58bb4760ea71364652a3fd322549b3c89da9c9926ca3cac819770746c94da0819ec2cac90b409fe9aa8417c7741d9e20e2d8f48f887d153b36aed4e8d0d61ac47e566dae8870d68d9ea3a9928e8f886c7cd65da6d6b211134d91744ed61367992917146a5cd4264a33b9135d3e887a24a2867c1e6b4b26b130731e64a516c247d3617667cd60f2146836a5c85232a30db255e812b075799e8fd2c2549b3fccf9bc863a25cada8ca594b55c51d6e268922633e6e4e63e9b86c248793b8fa3a476d626d3d0d72b9193f48c83a3f4b0a38fcec1567d204992768d908a59b4a5a150e2766d13b1ea15632b5389b23e6b21e4fd2b85a1c8fa1ea308f26e971d13633cf243d0e51ced6a23b3741d0f129a98c92de771f1464a9318695b2549b41e6a33e43238493719f4b26e33d1fa5c744dd074f61620e4db3c83c7e9627aaf43e57450af33ca647ccf338af51cee2efd)
(br 94
(k 8 12 0x45e1b3719e43d0d589ee2c4891accf82cac435ef1f2629199f130b11ad1f4b9131ad5e25c44a3d5625d463dc994da1425cee33c7b2ac6ba785891f53cd69733e56263171ec8fa5c92a2ecf4d8ab26d0323aa7a5e0e41c6b2ac8fa8c8fa0e9726a4c8abad717aa87340e4a9b36c845799e1464499f4b3dd1e16eab056a326b91a8e3e2622146d47aaca311a55e830d8990319f1710d5894690c8c98a4667cdc5053986c4c8b925a9a431f4d8af25c8e87f23e6aab24a9aa6e0f0914683a5615629e6b51c7d0730885ac4a79aca32bc81a0e2969c9be3e1631f16235a434f91a6d320f71ad2f2b15651c7d0724294a6a4d63a2bc7f47ccf9da6e2e45c5799e3dd1f371564654654ccf4c48baa7234dc7c4d935a5c1e12fd)
(br 74
(k 8 14 0x3599e6f0ea35976679f423acf958cf2ee0f030bb26cad9891f4b9571376b6787d83c5c9191f4b89b6788d4745d9f60e4ad2306b95a5c1d46b2ee9e67a0f1d0f62acbb26c5d9ec97a7c35221564c54713077559462acbb25d1979c7c4b88f97ccf558832466b57cac8b925379329b23b0736c8440d2b0f69723a908aecae6692add4213b3bc7d1751b0425d03a291341c8f9a891a6d1347c4da268fc5c9ba2703ae883c5d038e8af06d56a3c91c7c2acda3d8b744c4c8ba6e89a468fa6e1b09031c7d0790a062468ed74af0d6972ee5627679c7d0712e5d8b73cc6f47caf359318394b25c559851f2b998a79371f41c579772b1214769e91c0d3241c83c7c23e9b91c361206f2bd2f2b12e5586b51c7c678d60d667d3e1a1332333e3e9b1453e8ab242a5a6e3e50c1e2efd)
(br 129
(k 8 11 0x9f983370fa5a8f7a78c18784ca5c359eec147860a8a7d12290a64b567cac2d4b747909304b50b546c859f1316a7e8b54245ad14fd2c89325c4d90f8990e8f16a53dfaa19a93d12e7d0fe67a86430722e9582d4bf2b26e7e0b595a3c53e124ca6e4626447ad5136791d45c4d9323ec849ac2449976b516a26e2efd83a0407767c4c21cbf0755841c4c3ec1d5e41d2e0d6af15687156f70b5424c128b0755c4d1e48c4869e89d543cc7b5ac3489932227075aa3d366d)
(k 9 15 0x831ac2987ba44b53f65623a9e9077e9ce1648c1b6427eb3cd6a72427ea3e47c8e9457ec1e161428fbf6569707e9b4484fd8fa5d4e47cd61fa8923e9785a8c7e8ee25e3e0fc531eef321f2b47d4e14ba29318ea7b2126aa2a7afd83aec4f67219f554c51f84841d428fa5c9896b3ceaa8f9b64233c6b4dc4ba0ea106f919e652e0f1f7ea6c0fe9b8b92b5392712f2b12f1748913056d4e4e95a3c21e56227314adeea75a86d14cb529e48c4ede69733c3692e5395897276799b536a790857cf32be87151918b13dc879fcee56a71358f92142d359588f26c3ce562c49dc84a6a791d3c4ad4e33d3612e51a0c9cae24e4a6a70cf9ca6e9f177e8679ac8f12e2ed3b5394c23d461fcbb53a2447923538cf8f8a5d053989ab491a3e2af2323e9733e2e9b84845e4ea308933d5633d4f0f10f4487bcad1f4b9133f825e9e7d1275193725ada4447c88a3c9355913089adc7d4608f95a1c27e98dd657051571328e1e28c51cfd3111ecf7bad44b8da1ec6d33e4a1e6971e643ccf4fed66d5381b4cf5394c559ec36a8d6b2115b9192356c7b89790b3e761234dd3d3747e962973133c15689ad87f67ce6270923e08787cc65611f2b14f3b5a8cf8b93715b9dc7e1247d2b48c33d4e0f71f45d2f5f23e85a5625ccf8ba0c45c5d9bd360f37ba3495a1d4e6da7bf4ef0d)))))
(br 134
(br 132
(k 8 11 0x29c246fda7acc918ffa5c1c2ce1e324bb1630f918b381848e9e9b10f9890fad8b191a9de62ac25f03498324ff0358a6ca884ac8e9ebb83ca452cb14beb62ec4d946b19182c65e948b19dd6c21e5bca562a8c8dfa504193655c65aa0d2e0f1f0d62e8a979a265949ba775112e3cd365965e25c9b9da0453e77299085dacc42a9c4e63e9707779a6d62cf0ab4799e089478973bd6e3e23f4b06494e9f3b06397a775b538a09ac9894a67cec4499e52aae2633c97a6244d9f1714f97c0d36f7)
(br 90
(k 8 14 0x2b6228f26c51a2624c3f90ebb8395b105969fa4ae7281c2cf713195b3d1e48490c1495a0e28d1248495cc53b9ebf444a22908a8ab45da2662f753a042429312b5da1e0e3dc9f89897e5e7faec415215d9317b9bd3642c4c50794a4c4ae62f7111819eecf4792121e41e43050bb4ac9b9f9112049325e6f98bdd4ea901fac951a263e444932627e9137fa8e1622444bf54e24243bf495a3f055d85dc4429ca651cfc478c951cc5ee222ab21694a4c9092182a9c9094b21e624869ebb83888aac87a427ea9c263053de5693679dc64810e51bfe2228e427585895c2d1f1570f2524ed92fd538558f70f103889d59e222819dc27b034bd0743a9490897a1dfaa7105378ff4bd0743a6d76b3)
(k 9 14 0x43ca328459946b11ee9112b8c90b2ed2b98bf43c97641e3e4e4912ec5d8c21b5632b20e75858bb1b43c8daa52ca30a3e977bc841dd2b7b89fa0f1f14a061488db2b4bbde4241c146f39ca5a90c7c4ac919691f909feb1090a1eb3829e6bb23e26e2625ca51213696b3cd2f48a6c79a5ea995bdcdf4107bc4485851936777bcc42ec7bcfc7bcc4ef39488ff20f1f2620db4f5994f83c2c4d8ab28c9b3692b26d4af708d5293b4a8bb4db3e4325059aed0b136cf9c8bb1470b4465a43de60cf29506559315052d2a2914bcac4c547131223f99e2448a226246573137a6dee03252f1f589765445dac59f190b159a322eccf32652216a31363ccd6b13dccf095a46958caeea34f7ec5c33cb3878ad89d90f5b3bc3de625c9b4ac879ddee21e774144ac9b4b829a2495a3e973bbdd2219e8728d0514641d0e5053182c3c4ed0b4ae7e8892f11337a6c56e5ebb42c488abd44b736cacaea2656d76151259b6570f98bdd5223e7ba6c414f314d2f2b23e4fe17070bb83835a352e7723e47cee52c2a28113c8fa16b19da5e5629e4c656bb079cbe56977b9b42532b4991f40907488a7c1ca7b3cea2174f06f85a3e67cad074689b4ac85976236564d9b44d92f95a5dee48c97a3e9723ea8c1c959369db3de6a99090b2173f10f9f9dc43d76b315fa884092e8d25eae8f34ba867a576532b11245d3645e324c5192bb219590f16290c8c94a3290cfc4ae7e4ae1f31162cf3b864a245d92164cf48fc644c65e07e8325e9758a432b59cec4ad1f598912c44b85d1ac5518566a19492b2461e61b506819da5621d77518c82ed670f3cd0b1e65dc8c2850b5888311a6d7bcae62257290c97bcec9d8bb4399f0b192489772390d3dfaa7)))
(k 9 15 0xb190acc678ab19e9b8bbdc599ee0ab489f41ed661d4ad47ad59f0325a5484dc8ccf5e8a32ac6795a9b0cf559372d8b8f7056a44d6155469dd564e5472b51e4e54759b3e0709084a5b1740c3c887cc50a11796cc522bd12b45e62a94488ba9d8230443d4e47aa44252b489094daf4539564dc5c254d61dd5651d1f0367884b3c588a9137096794f4511f8491f14b37c2e2ea3054a9ccf95c3c4494e20443e573127295c459eb559c145990b2ee4209ed1576679f410eb35d92d2c24867b1d2c2928b39ed159eb5818a92d495b046085dcad665e84994f454445d84994f4595cc5530f28225c852ee662569302e986573313642c875d8bb24c9ec4656b5548a91845899e85844a44612a657315e8ab19e9b043ccd0b40aec5d8cf54c462e33cbb43c858a96784d90ea95dad5672d025cde608c2950ea98aa46784dad576b39681d566bb4a49889759c2e3a14f4bac454b3d7b21828b3aec8f91f4757626abb1772d47553210ad1f535475771704ba3e9b5899ebd2cc5894f15f470fe418fa21d672f5d85e4879a9f48f15651d76b367c0e122169723e50a9c1934b4ae3e9b0fa21683121a8a9c16290d2c90d8cfe9b8faec33cb148a3a53d33252a8a3f095d898aec22663339585295f1d22495ac4cf13d3e8ab20cb1a429b8faee2e9523227a7d5d91967a530313247c48cc51226d9e25697212ab13148a6d62bd2568592b1930b588485930b097948b510e8525ca5ad67398cad4e12aa5d450f6794f27a97c0ca283392e9512eb14869f2328a0e643a9c43ad6632b09721e92989310ee3392f218f9311324ac859f4b5dacdfb07)))
(br 89
(br 128
(br 132
(k 9 16 0x2d47f8ff60a3452ce641c9b6789748dfe57a644f93747d3615e4d9347d4c8af27c26e3e5787d23e9b41d9e991324f89f0ee46c7d3657ad44d93e2d63e2ae9b67886b244c9acbb33d5eada59e419f378591940c67c9d0f1823fc76b3d33219d847cdd0b49d1715e67c1e96870992f6169d88d2155e1ff3b24e3fe6f0b438858a59ae46993e891a649da168707f9ad327d3b899132bd18242c4559f3b4c9f6322ae9babc4dd32cf19f173fc12e8d6495d524752935b4ec378cf4b4cc7d362f5171e4308af358a0c34eac95689f0679d93685a2e26aad93b3c21eb70f216a587ed245ac36764dc7c21e1626aed2b4455835d9dbfd12a3091a8eaf858a4a1a9aabe4e7f843d4c9dc361e3fd0f45c8593e57925485ff3b0769fb193e8bd11efd399192b55f23b388727cff14e264d6af9b85dc8c2f55f4b83844c2cbb4ec9189f25e76514fd8ca0e7d2963f6761da205fb3b8c93b1ec7e99d12839cc25d4619e761da7e99ca3a5a6e3e951764de2e938bb1cc9b9184dc8d2722e28e476726a4d88785a47376784364e43d6e1e49d3713255d7b2327286a422dc2ba8ecf3b7f89728c24e9d99d324a8792ed3e27293c2c19c961dcb73b519f43f67631cbd3b455676fd3384f92f3b5b9cc2a745484fd3395b4ec37d2c9751a6e3e19e5d8abb3d37231364d59f4b83ac4338cf27d4632447b049910d9c8b5a0a26c22f43c9469f43c4e532cf8c8a321a9ac3c51b3c518ab3c8c29f16a225462accf3ca3d5a43c9ab3e0e2164f99f6b55c9ad6c4f90767d2c466de479198784b67ced0e2469ddbc28ceb472aea3a7c214ea3c676436731f0da2ba9922aaea1a9aab4f22650acf4d8bd11a4a59e49c1d693234ee2a485374a5da991364c907468a0c353556b255f13)
(br 87
(k 9 15 0x4650728c8380d26b9ccad1941e2ebd226359468cab48b9764853a7909b9ae2e0611f6172b438518d7174844390a41d2b26cf3150a3468811194ae733548cfa27e3a48ddaf16789f1294e50a7b25683a048384b204206726b1e656875aa8490a3a93a6e23b218393f51d3749d1d819474fc9c93d5ac9c1fe7b1ad5a8ccdc0eb3f90c1e1640d2122e81a4e28d058e8b54649b90a0426e42ff2324a9462eca390bb67621635d1435a0b1d15985a2a8287e8798acf5210b7059d8671cc438e62dceca09078b98c33d0e398d70ba28630c6951ae3a810d6b5a166f959153c443c8467a7c1ae065641ed9e35d164e4ae2a42c7b1ad2b26d0790ad415a671be162d8a333d362d6aeb3cf62747d2f45aab4d739899154750708f41d033d1fa9ea3a83c843f67a26f1d49e426b07fc9463a431d789fa9505b1ecad9ae7a42d6756e324da8c9c8c77891d3b642484959363d8b535ce62b1391a642b487a64f21b483a350e264a78986b29d4610b45e56132799dcf49da8dfa1ac0d72b9e9f48393b4ad0e899468d226264d6ad788269b41e67a2ee4e7d0faa11364968e41e1642dda41d762768728d4e8d9092121644d360833d21c8ac4ca3b69d42354643a9c4d890a071d207454c9ad6ac9)
(k 9 16 0x9d2729922a9ca249c87b2ad6a2d62a28de2ad8f8c1112b516a3b45ad1d830318e5a8b5608c74cc54a293bab923224da5198ef14781e5e2494846d0f6a32d53e26411e8981ad45096a4e5234cc559e20690cec2154f2b24695c1ca3ab64ec53cad062ad3b24637cad333987829de23b58249d6a8f24e3b48653a7c485154c9da4ad07206890de76a656acf0aba9e565bc9914f579dc3d0f130f133e5619efd4864623c09990a2c85789facf8389ca8c44946b518e2773951bc428c959196a132a32c5dafd07d50962648a33f46d4c8a31546d76876a64c95ac863e0a34c99232420f6f4fe7ab528ccf3cc54081649331f5189d1acac87545e971f33cf2fd2062644fd32cf919050f267d2c9da96a38fbc42ee7e2659f218e81be8e35ad416b398f84744ad75327967c848f851c7cde458a32bacf4c94756c2251e37dbd5f2731f5ac54274ed4793e31c6f26451c5ced8fbc6269b1625e83ed75321124164a6913d416727d20a51a653a099859475d4950560821e173d4156a2262c44cc4e733b09d2d67a0e725b3c2c4c9674f90ebb8789b27b5b14649562bd1469916a28c2dd164cac505b5822d6e21d46b192cec46946638c7a090d5a8992d689aec4e2a1f4994940dab14d64a76c641da692727d51c7c5886947d465e8b131c4da8d332311d4c84e58e9921ddb0b2622b67230eb7a8a9ca2c98bb693137883e93747136359075dc8c3d92e4f8589424ec94ed2d43ba64ae28cb71da7b26e3e27c4bc7d773b1167693a274ee4b8348fa9d06f39a54839da5aa84973a8929a57a25c8ca545aa8507438970ae3b49fc74d2274793e9dc1deba9e94754d5776a3a6f276874cc2e42ff)))
(br 131
(k 8 13 0x12133c8a82a4ea64c2c54aee42ff0d65d99e15ebb16a54b3e3a0ad5ab3e2622a484875ac2dff110cf09b989138cc550f09b2bcff4a8bb29e1b215485dc848aa1f133fd6243cff60c140cf5da6cff58885976ff60885bfd92fd1213f6163f4a2a1d764b4255774525b213f59e090c8c45cad76cf4d842c92cad06cf0fa2655a54491cf4264f3294a8529327992aed5e22a94a16ad216c912b8a94e85a3caf89826d62ad162c908ccfc64c85330b13226646bb7fbc45694b8f94b538206759697b4712a3f536c913626d2e1552f3fd16ad43d6226ca3c0d1352c89a5e58ab59e11d2a3254364224a875acbc2655e4b94e1c4a79087725d621fe9728eaf4ac8c8f9256794933c9892b1f7ed2d7709)
(k 9 14 0x859da226b567c0c22cb58a83aad61676bfc4c48fa1688bfd1253bf422290cad13678af5d9215382434f5d99e8b176242a544d9eb581852c84256431d067c750f90c4dda11d3ac2c8788e9d642ed04c49590d3d0ebb7f8bb24289b3c21d76ff25e8793b1775124687a3f414a91743c9d83aa6e831f51a262550f27697aee42ed84aa44ed210bb42d0e6794f13e67c8677030830cf419766d8c84ee1f1998bf54a43c43e5254cb51515281ce4679db21898568ad2bab68b26c8f9152b68b3b6333b0d23e851ce50656c2c55cadc3c2b661a7bf63210ea51f642bb7f89dbfc3fc5bc7c52b3e768319e558a705b5bc7ccf9d8519f4a515687adc3c47c8c8e65b9d9353b5564da7c3e93b33d4a4dab4b584d9bc3f69e8725e5ebb84ac429e6b2835b898439d95b22a84a433b8f8898a34dc551f0878aa135b115ad9210b7098fced62121a78b59e84bc863f3b5d91529f2122290ad44962a4954f909215acee1626d092ec506261848b26ea7c25624bd093fd4f35858a434f5dc547f89dc869e4856b0b818bb0e228d42a728285a3e2b6875d8a127a8710f21538831b562a501ad17374ec91d6d6227a909633b5d8b58f87d2433b85bfc26d622944dac63f097e8a091381ad42855e2c498cbdfe5045acc6271503ac2d5e1b4b52a6260da6b47cbb42c8f9773b7fc849b8a0cbe461374f0a9a0d5e2613e57c4cab94f51c5c9490e8bcbc25d371fa58579371313146952872b653a8c388da950a34188b21cdab19dc25dac9)))
(br 128
(br 83
(k 9 14 0x1934f16a609931d20e64983131152dcc18991d16b134260e7f1071f62a2c43eb067248cc141e130f2564760e52cca508838e7095a8a5c2562cf1622c67e609136491d19260c242c6130720e3c583133f9233061e4850930426a7d84ac59e2569dabd130a33e95a42d4b4edfb091164d91311626d2f0958879c5428d36212a335c8c8e835d2e130757b24485398986b13b8aa8c958d7390fa41cd6c95793122435b3cf30af8aa8c4887f45c1e12b51ee9087bd3d1f0ff078e87bbcc10f4b3fc1e121ad2b0992b4a2a74d70757aed03171fa06b91abc4da131f213075d889bc44ba0e2b4db096489aa3e7e91f8ec2422cfa43c4d8233c64a748eb042ecc18e95efd11f648c93063a11ec18992333d5ef1958fd2461db1378adc7892ec911d9f94f91847d3636b266211aaf1931d4260ebb16e8994f0fa39c7c52d3b8fbf51d84b064295078a2a7ecac36c8576484f7272b15a88bbc592182f72645a9929b8e879c8c9d8b1ab8c179c5c918b1678a5c7d8212ac15dc861222ac919e424c98aad490aae3688f4e9da16d22c12564549145ade269f058912b5326562421a62a95a0412e43cae42c95793f24650993218e90f0619199f210b567ce45b93907d57d16895a843a2d93158987996e9108fd2d3b26ca321c22e2b1344ad44567643d1322679c541ae9653d164dc8d6a48c458652d5033b67ac4254569b64626cad8a91f4bb26130d)
(br 77
(k 8 12 0x19ec72ec5e8cf63ce49d1325dad483a7a41cd64a89d27eb50c73253a48d6b4f13d5ac1e3a2d6270318e31cda2f4c729f0314f819b64619258c8c8b97a63c7d2e2ec4d696bd02f4c992d2cd647c0e0e15d2ed03171393cc345895345d22bd226c767c248b93e10d58a2c1b69e83a3e815d83ca7c995a89891f8490533d326d5e8519569d2658e0ff03146578ff1705f25cd63fa2c47cfe58a7c89b1d93152628f8b1132950989be9e8fa0e818b94f41e0607f8ba2c498fe9f11d8186b47d318ba0424c7f989458fa559211637ca49ea3a8bc6454c9bac62b0915e48c7b3f92254cda995e91748c7bcdc7bcac8a8409327f98c4c89a961d6461ec76c8ceea987b0ed1f6467551c7d8ef1)
(k 9 15 0x10925c4ee12b72ec519760d69728cbb84af412a51c249d264f64550935a26c7064ad61a3c57a6389f2f4358f6c78fa0e13b368f69f33c518c931c3c4dabd7ba3c4f9460b19da969f0bb25e46679de1a25cb128d7a2ac225470b63c7c459630784840d1eb5023c7744ad61aa311545a06b72121e49d5b96a42436bc5929f08d23d564f8892c5165188d13e58a2ca38489f1fc8aa8de2bd055c266a113090d644bc662117092baf14e6461466b16216d128b0892faae2a28c8f67b1e267d18e3fd035b99e08933e12bd085a2c7b2966b93b1d1e1dc5d92f4f20a1774f7b97c0d6c7788977ba3c81b3c589765b86f4b835a5c5ea247ba0acf47c9e5616a176770ef2384c343cc3dc257648d3f4ad6e9514648cff7b84cc75e24352584af423e1625c958a3a588185cc4cf3585f3fc82c9c1ad4682c2c1ad464951f4b3d867c9d56c78f84d5764d57a26e6b23e0709838a311eb520e49d1e2727723c8ba12cf51af45e822d13398694581adc4257a4d5560994789938a2cab11655889518893c4994251f0b9888697a4c8be2651e8b91885a8c35aad9ec789a446787928e2a454849e22662abd31d0347878c14951323c92a8f2466788f8a9ae562126b04086d64d2cd7031e235af43c50935a560e17c1ed3e8313e63a84678c98ac34425158687b818995e91563a3c4a9093c57a2f45ebc42056b03838b54e45e89ad9d23096784c89964c0cbd192c78a9ae26af)))
(k 8 13 0x44c0ff58c343fc9b58af62a0f65dabc5da6d531922ac90ff86864c74588916796b13819130bb5abfc8b94eaf22e538935aa6d5311051e53138184dcac4a937172061ac958b952af3fd762a49b13657c4cff648bb0fe4888a9fd3713136465495dbfc8589922a7d5dabd7af119e8f88b25caf15e8f26e2a9291547e1a2dca70bd45d0341aec818bd788bd2ed22122bd7f90343448af55e6b0f35d83faed0286833aeccf548bb33d7a0ce524febb81a6e5e2f4c92062bc9b549171fe8f8fe9b28aaf78894aa28fc5c97c0ca8c3522bb4a91533e2622cab0a52469ebb0fe1fd7667a6c5d99e33cfb03083489562452e23e81cb56308acc4fe67cdd36bd08b368cf529fe2dc47ceebb48877176911b4cf4dc356309)))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [106, 105] [102, 117] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3) h3 h15
