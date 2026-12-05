import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H2.R1.H3`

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

def rootR115 : Nat := 0x2000000000000000000000000080400000000000000000000000000
def rootB115 : Nat := 0x27f240000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 117, 105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 93
(br 107
(br 129
(br 128
(br 159
(k 8 14 0xb922ea51669916e9d26c8c9338a84eca421e9d4489d295825ccd67a871121354696f3d2663cad31d6093d1371d788b39fe12950bd4f4a19375d3ec998ff092282b8c6339b448b3c83925a189d8c96f0f1367f3e90d233234cac44893a495e24d52548e122949d8aba44593206d4690e9d26421d3a529325514a4c9574ea04ce26a2064a9d1173fa673d1331d83afc4e88e8b346b044657e9d308b70ef351828ac647f212608c18cb3cfa212b30675fa7532a327a1d27b23a92a8e4e1fc44a1c1fc77589d3071d27b28e6a0b32e67b25476861162964a7f4d8e92c4a326d6eb5)
(k 9 15 0xaf83ad73d14739121338b12be0e51cd49c8cf9ed4c2f44a9eca39a9210f6fd28e7a1ec7e8f75f598a7abe772247ed042d8b325c8ba96bf3db4822cb5ab94648afc589468923244ce4428b9116997e83ea548b28d820f67922d6b3d67c9c9e8f65b8cf43ea64d541ab83a57b352425a94688cf69f230c148d5e21e2c6bf1548c5e8af4ab067a1470f2be3257c51c3d1219c60a2a5aa47570b5264da45d02a35f88ea466f10609941a957e5799c9a891a657ea3a790926a91abca884ea0eb30f11a7e88322c934eafc888bd9ad3e0f330afb7921afa1e28cb525c892427e8bf5aa96d243c476d6abafd8217f5713d4596a92d7e2a4948adac4c96b5716aa36784d4b794a4690a2ab52aa146cf1fe7b1724e5a5210d64dc56be11a5fb06af25bf83d96eaf0c5ab946bf0f61e4c122eae30546cfb3883033a764613ab522e2a20c8b132a360afc26c4690252a0cce0fa4c9acf6af0a8a42710e28d0a590bf4d603f529b48aa44fd28c459321c445bf54b2141b3e9e25cb50b321e9d9e8bf8ed4455e4a2c499116b521e9d9ebc44e9294391d4abf4304810d7592c4e93e844cf44eafce945817e92891e4e95ac560f3b12147457c5d4a2549b16aa517244bf4578de5a929484b54b8b54851752cf6d21bc2a9354bc3c8ea7a106bd588974aabd8245c8bcd457ca44252b1d13d9494f2d5099a8b58ec860e24a2a982870a5264b59e9e47892248490c74f225d82951e26096a2d642928f11324a92ec14847f2d67ab105ac74f260a8d9f43))
(br 116
(k 9 15 0x14341c91a0eb913a2a49da490f1365493b23b690d4854a232ad48c8ca96666f27a828b12461a4353d2bcbd21a9ea949d90894cd45889b4ecf5e27d25a41c7d908f156887a6719485054e9354f50f4cd524342671196896ab66b0748888a433d4349ea1d4a8b04e953492e6423c60a0ff2328e9d8b9a08a0d249510757ae69f21868712e451a4250e1eb31ff3f0be3f9722e52949c1c3f86f1fd5293c8e5a9914a5490d4885bca5e22232d12d5b68e94c34e241c93a4296d7c48e1b4f20a888b6a4e754f45bca61b3f24622e0e599214354abfa493d24452a5c29616485299a93d54a1c90a6572b528e96886d450b939199985797f2759851c6493a6b51233339f85e9322f49fa66a30d918888af17a7fa3cb4af97b3583c245a932254834e84ebc4b52725b5e32913b5136895252a8a6c85a6446506545369d918f12d43f1e226d3a13a8dc2d6a8715186a7a1c50b4ea654a274589e25513a3c96a9b091a75e32913a2a9234d92d2f494a469d38d44574f28493908137d5c9cc3d214e89d2656b0b59c94a3a9255e7aa78b4d2440c640f2a5274e34f3e852c4457e569fa6a9da049593fa4a441c6329ea9333079529524889d38d3d1615f4721a28e333f2674f15a4e953498484d69e711365487d588a94889b2fd69444e3495a8389229b0b588840a6e76a50b715e37a6d222533f4ece226caca7b1940a744e95f4fc3e86f4dd3c2d53641cecda59ac64b15)
(br 92
(k 9 14 0x54cf428e3241e422425f890a4e7aaf2948ca8d827d17e4b5625487f2fd46fb0a996883a5e422957e5187f28c31a0e9710743aa67ab50a50feb128df62453210b3d13f1e6ae8dac4155664f5514a67ea39c8a321d524ec85a327d1273148cd042b8d631d3d0a2fd1936a664242c85a6b3d10e5f9472924e2949929e9785c856b0d1f68c88d2b50d488fb4465a264b322ecf908a31299fa5c4bb3c4bacd6a0614a91b252166291a2364a8ca64fb60c14242a53e853cca5fc85322cc975a82fc96d3e429909767a4294ad61a51cc133c67ccc51c5c598814850a998c8bf16b2914f9994f8b8975ac860e252a8afc9c91999a52cf7dbf41133f48cfe13251c8cc15f99e4fd4750d33484409fe5457ea38c9512664868f2d03f95347546431d8385187f5883ac66434728e41e462fccf9385fa4491a52a39fd461a4fca7aa307146c1087568ad49932cf0a39f8afa1ace4b09)
(br 146
(k 9 13 0x82a767e2569e50d5a7b09d998bf9fc1c17e714e90556b3c9fa8648e0e50d66102bf4859e9912d9d951a0855e2a7927eb59489087d4eacccf8292d45496a4425a9b294e25689fc54fa79136b58894f135a79359fc1c28e7ea1acc4c85a9f43b9c53a194ad51b3e12b109105557526b110ea527a3ba325fa8cfa5742c9e5294a81dc834eb144c943444b0ade52958293328c16c91589339084eccc48cfc48d0d7e11a31afd467d16219f2113367afd3a711239f8bfa19432d34f858af2fe669584b044a85fa429d3888ea12950a53e95a4aac4102529c452ab63262afc33c3898aa596838b3d3b21998ad11d4ca12950994252a10ea556ac44e89d162ad8c917474f22cccf849413fc1c69f1d4cafc8d909a18952649d2b67f05a88ad09b2de469513a2836d574fa2cd5ab110756a222766abf2225bc1652166ad2d434a7241d2333e329d0b54e8956787d59ac41f5464a8810de591a53ac109b235666089d9183ea6c9d839e4568953487fd7c7fc64fa4649b8ea667af1)
(br 140
(k 9 15 0x112a50895fa742b48943aa414a4ecf43f53a52afcfa2fca944b04848528fb0d24309588ff213155f84ccdea90814e9335282051649a74a560afcab8da99ac6da711525284ecf49ea2ab126a5eb04fa8b837ac5f648d2d435053f49da468bc853213aa326aa1c861207d67a74a545c22cfbac87da74a38e890a2d4a2fd2114a4ecf45f99ea33eb04ac90d528f116e51c54fab121e57843d3cde7faa41f67a8ea0a21ea98689494f90d0c8799e7fcedfa99162165351630d2a5462645eaa49d90c27221e48908b1bd1228c51ccd3d40a744246f43946a921e2fe66295167d8a38489d0b25e9033d24640afc40a8cfac1146378cf3049d7d8a34ce12304852749a8b79c9b467a8cfab1b6a0c0fab31029d51a4209e9467d408bf38a744ccfa62a942067aad0a56783b9029d266a55f899a2e7a89789330ff96a7a2661b2110d3f4e23ec46d4a6f0de84d651241c6956a1c91a7e4c88967a8d5206f52afc2957ec506f9e97e51a249e89d5fa42165355185f88737a747f8872ccde990de13e424cd2b4397e165474f10e5f946897e9f42757e9089d22a7d51c25821542128926cb46d2669d0db0d0d25293319ea384ab426c8a9e4c11573396e9d2d833bfccf518f14150d2763ed6f15369f56349)
(k 9 14 0x15a628fb111521c55a62bc45887f969a7c842658abf609153f4c10ad54a2c5495ab58883dad49e8b582ab43e90548516c578d244a499608a51524c93594b05fa0fd1e529609f43c8b21fa59a49123fcaf17ccf54a2e222661a4799ea527d26653dfa8ea4253c7ea24f60f667d1e368b27a9978a544a8c512a44bf58212b3d149518fd4f52a62b04a493f9e93d2f8ad2559ea9888475127f182bf021d22894aab612fb13da796a628a93148ba6a952662925d8b93da791753d8b216082565a3c96b3d16e4684696f3d4a89562b04568418be8910ead2a296a42959eaa62212252bf44853396933123297ea2c4a5fa7d117a4ab49a92d22f294a94f90b142a4a79a41a52ac52b487a2294a25162553216d2fa256a16a91c4529484fb3d7891d099a3cb42a299a557e07f96a6ab124633e66bfa4ab6130709da950720e7f95f4923683a56821bc33cf2a341e9e16f4113f8392251bec9f8e2b529e388a08fa994a8b5244939f693215881b49196bec448e2b51074399e4fc4a90ecf7d844b3c439c56aa98894702a642af33e8f2312a33e932704aa8ea22d467a8d5221c7117aa885bc1e52954885b9468926a96a52951c491a4f4958cfe130d))))))
(br 89
(br 133
(k 9 13 0x4847f843d5ddab130413a57d5dda1c4bf5aba44c48297b25a3a4e4c45ea5a4ec969647c9a87576dbe862e49097e2e60b314945fc045f9fe93ba56b090b5a592a679275f8256a73114b8f8512352a5fc053211f7ac2488a54aba5a5791d29509213314ac85524ac8bc1c1f52b3d1feb7a0a5f95314f4b3fc84afc2fe974f4acc498a5a265114252a2657ef517e2fd1b016087fa648f854933310ca97908cf1313da0f1fa592b4b4c1aba1c7689945d8220c4c9cd5e19612951825bd279889933caf90c1572fd0b990a7612705a98794c951182809d33b1215c8f5608275db2174d3c90d2cf63a47ea0274cec9086f5892174d3d961ea8ca0335054ba5019ea33210b13045895260c45ea2e4b13a5db2bab92b0b988cf531152255724650958bb4849592e642566630513184a22131a8aa52d26b095888ba0d2526284a5582f52464c62e2c66a1db192633d90c04426463b6562125753aed90ba6870f)
(br 145
(k 9 16 0x4845ea32b13042257a26e4a1d289304bd538a38b85f8bf8b97a895ac0474890c34538dee97f890ac44cba42564ec126288837a6441bb642a97a8c10778b96a182634cc9c4ea0e4d50d449c4274b5264c15192a1dc6f3ca36030f0c15e8f22bd2a3fccf09b40af5d220c9525c97a6d621db3f27eff23e5fca4468c15fc5c4e95215d62cf24e3b50d8c88cbb44fec30da880aa9786840cfddb19097bb4ff989828d3a87aa9c6754a65463b43e93b010852544a52a4e9c66a3a536274ed8c8cf4a47aa32ed54d9c20f0d3b5322e4b10657690786a650a43454bb52a26c4da557a404e94ed44679fe1bc4c952af4a4cf7a88ca647aa32a9769d6422640e2998684ca8d72ed12f0f633d1aa31364d53abf4489b24e9fc750d4cc045e89fa6d272a532e95a84bac41de032712e2c467ba53a25c7b4a9327120229c974a9468d14e2bd063d44cba4de1d29d234eea987c2416b1f4fe0212a7b16a4f50258a5dfe2329d25428c9b3ea1237ac42d63e55d5e9fa365208da5a8c6f242af8b88cc84658af83cac84a0ea94c845535494ed5296a465330124a7692d3696a266430716a2747d26498a4a9aa04a7a3547096792512a304952c53d44cd49e9461333d4d52a8d12a1bd1242662265ea27a9974aa61ef1)
(k 9 16 0x1194d5273a44653a3fd46b12a48ca6a28c4b9529aad5218f91523254c85fef108d295460aaa54388bad48ba959e3fc2256b1f78867254459032154810ea325e3eb53b5175cbf408d5a9dd727496222d524f44f52d4cc6445aa642202778b8b94045a952f12c66b0f2428282b692b548612202892a421c975aae490a0b097ea2e4250120c7e9ea88a12809dc80a126f0cf78a133509d7883e8deb12644c8dea97a8794249d80c861f43038ad5d23a60a2e45c8b974bb40f6b90795c9533d8881bd96a974921152e976bfc32d62609d2282935c85ac44c146c1444427597197488ccb48cc856226a226a26314f1960858ba46594f311db2114e22ddb1154bd61e4848a8b58f8cf13f5ac7d1b051da92867c5ced04d6d36d5fc94da32d259080e28754cfc2949938afc4e93254b3d6b072223b6329093d414769b4829d2b54867eff1624a84a52b35388659294d64a9d19692ab490962ed8c92529c9e929929e4658f54c54e92c149e89992a6294a551a2d4ed29c76d0c4ac1c4e91145b2d530f7884aa32414bf0ff43e0a43cff4397eb517ea514e8ba551220b1f43d193d487cf42971f43e6243e7a954cbc44c4f5908a51124552938cc4988be53bd50e3fced1da94a7af127b1125a5390f21f2945cc52aa913a4495221f3d4c9313d6b65051715797a7a5fa24484bf4e9327d27af5a4844a536944447d0f44cf54e4449913187cf4a49524c5331f13188a6b294ab04888af2c731544469264cb065e4c51126288cb41be2e4f54b8f9fe10e1f512228b93129f2987b050e47ced22e43ddb112a25790f2651760ca52a14e27a815acc457c44539294cb060a4a4a727aa88814bad429e932963e13dfe9990ae5fb2b)))
(br 94
(br 132
(br 145
(k 8 12 0x3d45694e245064d841a449289756ccdf62749b0b654d3a6b80cbc2dc855393a2345395e6343c7f4c831a5c319fc31a6c3d4c6af10625a513d4c6b74884d4c6a71417aabc0ee3d929eab760a54869358c89521a9116a86a66022bcb727420d5e5b93f33d36912329914341aa5eb210ad26465a2441c66144c6953f8b510750cc701292ad0fe4d52d26aa1bd4c6954b89acc50d494a1c049ac1c4ec6483a86f54189fd0c31a7f2f0f5549fc578f567851378cf4049fbd4c69126286a3233dea80c842252580ad536b10a0944c24296a0feb10f528a9d2a29c4863254a0d3a4850f21ea90a290a1ea71fd32083999538796a551fc4d5497a84d5514a9855a1554e5a98d2e33cff4fc3ba7e7f1323fc6f06a7f544cf54c8431863a98ee9fad536e9)
(k 9 14 0x2973113567a3f49272a39199a9471965392b4f989314b52722a2249598d1c1f5624a9d335a4c2c8dbec90963a39f6832624947ed259e4c5194947e9eb49608f5434909fb19494113517fcc47f92f3fd124bd9e4c4cf8fd24c61029ab3c5392ac11474d4b76099e244fd1965b8cb2dec72198a0e1619e7fc6c868633064a33c92a02635a93143460c65017ecbdf75313224448bd67e134b115b511d2a740485a0c8c9ea7487e96b2f7d98c8c9357a90b74a030f4b8415ea80a4493a2e4bc6f489173fda445e0a49d3f7488bcd602b52327aa0246d274be62fd1414d5ea26b0b98a030f4486327efb838a70c695101449055387f2bd2a13c3fd8d0f41c2c97831cbcdefb60d0c2c6020ab48a2c4c922568b74d52a631214668e174b7a089d2a66a2649d0b796ad2912a46a8383840ba4658e9809f448962ad0aa48885a6ae93d4c27d9353f47ec66a6830749eb35588e9538e9244b15693525a2466a5d4a98d2e10b4d562f53a4589f4488a665ab59e1624ec042a6425053558bd4579627d065808878c9eaa708d2dc63a78fd2dc63839474d431d05ea956089d0fe950b798b2c3f96f012624a9d2a7097658978089aba54e4bc80ba516530b74a8a95891916f01979351315496f5374a0c8089596a3a7a9192628092afd236f5a991f3fca089596cbe921631912a58bd429e5f0120ee99a98d1333))
(k 9 16 0x94a7248687252244854f1912a4cd4e416724163213348c4e933537fa9e42f512390919589214c4a1906085a9e873144b060a2c48c88348d3241c4ec8d532116e8d889256862622c633593fd3514e664864654c54cde9accc1533d90c8d06c17a90b23a4965641e434321623296a24977f9217ad4c4c5fe2c5411c498aa5eb3310b90925a890d4860e13b217ac8dd229c8714ee92c4829629116254d4315f234c88b2bd2321112225d221c4cc8e7e1d33345ad442d0622444a0e83998449bc731ec5a9dc4c9d28391a7450c2e96f534192525eac96f3d10e4a96335998a7132951064bac646c180c3c29c8b90848bec41c156229d8226a93bec53cb4c1d221f56214f592c6322dc4e9ac8ba1c4bac513331364489d244893588912f1926d632380c541c48d8fb46e5e6f3fe624c499d650247d0b4cc45a66c51168c93362c544cd070708ca2d96cf9087d907999ac4ea1c45a5499a2e117334a95127454d3b3397a24988a8cbdf64c50799887cc4893ecde99809213ed010cf90bd412cfb8c899c85eaa71524c94e1f695a9c54d3a4394f190d67dc065e29e0a8904d61e8da9d122650625632a9c9939a5582fd))
(br 84
(br 126
(k 9 15 0x3c41829322ca795cc453aa619efb49c342053645837cad26c5095ca4cf49ae429d3229c8399eb9488cb29d1626283c2c3fe622e60f334191b116cb29c45ca54d8a5458ed20e8b49b1467926b92ec844493b4188ba0cc522260a26661e2892e462a2c67c246297247d217a8892e656c1ae814b338ca12890a4cade23050790a3230506c51196088941e12b94095350cfb17241ccc4863e0e25c99e5e22b2f2531f3fe9622c6799aae22c49b061f2b98833e1a7a89b6285f4ed721bcaaa8298a92436b29ead4a4a7aaca351263112388892d54e1db194c483a630f5c9ce368708b4b45591b1b88849cad17788fb47d0d8488ba0c8fa56f111641c854a0559cc634893346d0da0c2476933264ed9591b8bbc422d17858738d93d25ab999c860e21c86c448fbc445c3992645cce0e86c859e4ccfb1732b11a8911a93093958ca4251a731172433383884a2f338f9f6836086705f49860c3c33bfd0f2b0cf96a3660bec42d1b4acc13991b86a6460a9c949296093544c241ff3d8d867aac42d8267a34e61fe2fcac7fc2d2643d0b41827889144ceff17c6793d7fc86668b98a548b852982f51314aa1223e952e4a760c84525129e8cf8c8a514ec17ac5e661831725a849832f7d94956d43065679720999e9ea7f4a90921a3fe62b544d4c7d9da282895a9dc9e9118690f7ac5e36a3)
(br 120
(k 9 17 0xff43d070cf22267ba612146ad4c44499f19222f58b8113438eba474cc53d08753c6488bd456a32445eb1727a29e3250deb3587874a431f24331242f57f846c544aa232d2233d08b96c847a93d748909d31133ce23a45aa1d123b48b4acd44852f41876a0d0e1c498a0c953f99f1783ccc3691f4896a41e424c4f58b93d1da84c649e982f513d7fcc443d098f9098c9099889ed7517425ea63a988b84acd5da5ac1d0914e23b2119e255573545ce6053a1e7b350ed4ac84c70fa185356c908897a8a1bd450d5ab52250e22476a547aa7aa739cfc839eb170ff9e9098c87fd2444cf49e9d35b7a89aba5214f60e8b9989514e891dc29d12873d429cb57f94a67c84569eb1751c6c1dd6a14e9516a849eab19490f1d3096784ca12e908384c644453d4a54e4a53d4cbd67e27ae91db1914e4cbd44d90629e839e96b0790851a1f314643b52a2429b2628396c1c26c834a5322c4de53bd62f2313f4589fa1d4e25a90888a7a5f112cf99a2c94a4233e5a205239ea6456ad4569114bc31b3d2aed838919bca992131831a56668b29c2545aa24e626b0716a53c46668710e3793d4c90776a4dfe116530ee22a9eab4892548d982a74395b2b3071122265f534598c659354f4ed4a88aa7462bb44392a44cf54e7328215a449314acbc99c1c378be67b2d164c81e59e9576a4e1f2b)
(br 132
(k 8 15 0x1355c82551a5ccce930726a147155692196cc451a431904c94e4dc84a3918b92431b147236781c66691ab426b3343ae4556660ff1791a560eed0a38c88728d5a0eaa30895a9dc448892b62a87172838632255a7f172cf96855897ccd234fece4fc46d2531a892f45a242c4fe15b3343c1c4bc1c55b3343962cf9abec265da2473f8a912679214d410747908ed2ac45b3e6b3326b2383ba4468b114f214e90f769331fc91c3c446662b48d989112c6471715a4e90f28d1b3f449292463f8ed446671715e11aaf9989321c8d3f8b121e1f352669193b2183858946652da95043cd61e29e429d60bd45a890b3ea633d4623697a247fa5e5a93f3fc1c8da5ecf7d9491fe87a8f3104f21e772890f44d043d6373f16e43e0f2914641d631705718cfe4850f106879bc4a8e27a9367f28a644853651b3e470d)
(k 9 14 0x119224fb10e3691d4b4fe2c488a56662554607345a2e9515d7fa9e42f51119692d95923869239093f27a45a17190899ecac9593f8e93348c44cac53c867ae92563a4a8c86470d7f862c8414f3d90a56e912b90c3420d4a67c644d495c451921ae9a89193a65b077688920ca72569aa2e2563a1471796cc44352d9898211b53cc4c1518cb20d631913329ced14e21d5aae9db2bac82251b3311aa73b5175767b1108b9893d8892396841ea33b48e1a20c872668b10e2dca2a72329ca5aed0ed48e5a999fba4296ba08352ced234c92314a91b2e2e236c148d4e46ca50a19fca34a94e2bb4341c8ddb217ac3c86890d3c3895b598c84d6b3194add226a2750656ccc99ad420e325689aa569b2668374bb60e08b99a4307267314649184c546a722c53917219dc35fe0fe56c449986295b3f0ad226673d88a1c9ea32049cfcbe8926c8386ac48b919435fe14f1913d8883a91b3d4350611b3d4354e8914ead9fa8df715))))
(br 134
(k 9 13 0x28c8c9d23a4f551c6c319722ddd22c45ba32968ffa8ba4255625cc85272b172265d20f3013a56a2c45aba483a4e62ae49398a9990c8c5267628e2e45851ad48b449491e467a2e1e5f70106328dda28df7195892529c4ae16ed2168b74c548b87d98d171462950f439dcaf10e8b9c845cc65214697a4efb448952628b25e93bed3212b4ee4243d4453897a9c6c8babc7d9318da8c529535a88bc6d467713229e95c45317d91118c98a8e3629ecf41d5e955cbf48aa0e2659e12157932ed292262a0bf53289132589d2cfa995b4c4a3a6acf12e9fa1e67bb425c7fada623d67e95172162754b93f4c47ed6d1277519290cf28e8e9fc6c32cb74988aafd472712621c9914b54dfb29448991537eca52e264b167cbdf62244da4424a83ca522ad12e51ae42dc31a25462328db3d2e0a23aa44b533d36b105ba254629c77489362fc4dac4a38b8b126c26d62a3678712244882bcfc7f51a429b0aa318854fe431912f80a1ea88a3484e93ac9d32810af9393fa896e2e483ac6522b683ac62e1361849f98c753fd441fcf7274ca564709)
(br 139
(br 74
(k 9 14 0x223053d42bc79a18894ec049e8a3106997a94328e0a223051462c499399114d4c6f58db040e69914a4593a8980880a8c20c90aa27357c1c8d84052141c1d5ecf032c8546a55c8a7141b1a525c8fba791283048a3a8123692949724c9cc808997a9f6a360bf4225fa50e1e0fdb1c1c468f57eb04e60ed50e525d286892c68889a9fb6322343a89da7319e98898a6b5b50deaa38d8990f5678fe1eacf949742c4998387a9fc58afd82123074c488a6af5679cc96a3a889074041fecef59a852a23794a45194e52d25fa8999813a9b678f53f87f4855f0709d9a9357684d59ea327f43aec047a85198b2992a6b0f91bc43b602236b1265ea0ed31d0c9688d1fdda2e66a25ab97eccc2349b5f95e544753fc8e0e4c44ce3a98a04969fb1115b8d90fa18adc045fc1e673525a15ab12366b234488e9fa3d66b331061ce870b25a2048d9ac8d8309)
(k 9 14 0xf126453b0501242829f68306794afd80876a6482a2612414fd43c7aa4a98c6de21069d29c90a958353083bd47a90776a661213a5288753bd58217e90c645fbd43f9216789d2657f077885f8bf2be0e91224c118241dda990d63c87929a9603330a731451ae60a182958c1182992b4a398c145394f488990cf76a449ea964217232d12a7242a35a8418ef2313941a941bd4e894ec061e1fc92a62ed1070514628cc582b044e8bf5188317e62d25390a35a8711468d4ea266624e3f93646844a349b4ea8e47018a844841a74a52c699a9ca38cb0497a42454cf9c8a50839793343d0e9d44883ccc20d4a83a1d322c6b527443d3b151534ee3e878fea533d47010af4c88cb054e0ce835290108fd44ce4393d194fea5232c151ae5fa0897eae45cc1c56848946b976cc433c28d9e28d82fd99a471901c4834ec1c1fa875194e21c97a1ea32fd3a899989ab3e160bf4ea8c4d8cf5191a41d3b3519e83a6aed91c06124748d11a4d8e32510799a4628d1a48d361fc3fa8c36a0e4498e86ad10547d254c67208929656fda4b145461e919353f42760e588fd51db49aa3a274c151a42a799c645287f8386f29c4e94a8721e3fa8cb144862a74a35f89b09baec844e936b121e678fea391c05e281))
(br 144
(k 9 15 0x14a4ca0c8ca0274c3c4c89d265fe43ea6315070c13e98b25132cb49cac4e931488714c89d29d8216a4e94af123262a649a8a526632e90c582931465fa27aa7274a5265eac1a9c6c33d07809014c84e9c48ca4a809f4a70fd16f019da0d8219e9d264932ae8374c2c84859583197e8e9406161d2a71ea809d29d20274a942764a809013d54ec117e997f8b52948598a99182505333d0933e89317eab33ce241a74529224f4cf6087140532fd83ccc265ea314f514339c960a0c595a0e988992e64b0518249d32f529e54e7a4f477a189991c044adfe53e0e13b1f13b517aba43d562132651e60253c33ca53b9eb431234e89352cadd2ed878ff20f2b1d23c9074c9054044cc1d364052d15649a74ed38d0c83a0224701949d33507fa1eed5284e91733838a791adc2032341cb23b4a548d073cb15e21170b1072c8ed1495299e83cccd2f1107a0883266514594e4747d23ea794b0447c55c6e624f60e41c579170b808a32168fd3c419cd8299039cac57a574f4c84c99e26583550ab98a0e4aca7cc439c1d332d99ae5fa25a76ac496a6446c997e9da50e7e1ea9d266467b1ea8d943859962032991a5c9a84cc8e3a253230633aa6a5bcce5a0c71b4cdfb071ea50cb742d3a0a3018e8ff48d0b969070752fce71b25a98a030b7eb061295)
(k 8 12 0x18c7f86388bd44f45bca4c7051d2173110a8bd4ed3888b24d6ee99684c5270513288bd5830f057a45111567d9da4ccc5720e6a72645f8a2415125cc449a935398bf43caf49ca582fd24647e361d31f998910af4698a27e8fd0c8f95ec531c6e0a4449a91b62a4419e2218e37337f9412472512639a464c5253689fca522ed10e47c62afd56234c549896d0476ca496c4421d633531cce0e1832924a3b66a7127a92899989351cc9394a344493548ced24e52c58784c4c139c6c1cd4f1f0e660ca455a5246c52c3d1618d4e890e64a5ea24c7398a65faf1))))))))
(br 92
(br 129
(br 131
(br 132
(k 8 14 0x8e8b54865a26a96da44b50e3f93e910eeb5768754a45a87590c748ebb6c3430fe1fca9106af0fe24961434ea9b978504ff0d58891c349dcd52d749192871d28625a618cc36434723a97a6a929471d2ed9688709e7725ae95a82a65a5c66a839990d26633c8c9d68f2d90d3c9a8e924697c351d1325a8eb2d0b22e8ea8e82a4911b96a7596c868e3ece915b2517e53c9941cb6662a443d0c3a552136712a9fc59936445d25fad5db492ca80a52095419f4b35887d09f4326a15e439768654a0c3187915e3f974872c9f69b16ab39789aa327d25e99a52fb0e25b4c7435f94711ab31f5439092328f2d23691ab41d65e8da46ed74d144bc954d497c95f649494a5e4bc872fdf646d2374d155a1fc0fe9b7d9672f07148afc18567218e8bf4bcb30ea3ca3627c7f91ba5da174631c492929a1984b39d21857e9128ea1c861b51)
(k 9 14 0x252ed0599532976b047492580ad44c96a27ab0ca5da3b4b574cb49187d2a2b39a84392aed9493310a4da545462e99ac632fd24a26a9ec04ed6089e9db11465250e991c36a2464a3a664bd5948854c3c62a45da26d3d5ac440f217c7726d22ed1362c25f54ad622e99693510d1f67645d332669ec8d2a1f72d58c65fa1f4b526a91c045aba412eb5265d32d25a2647db2a4613e2e17cb31f66afd13da0a4697841841cb4be99a3c36434f09760911969170914dbb44dbeea23eced16b6909b76d4488cb4f23b480b04585db2d0af26dda7d9661f7518c820d675180bf52a0c638b04b5060ca48cd4686fd5f85bd5f0d4d44f9563ad3c50ea253cabaa34380c5c1b6a280859d25fa991663b90d097baac7432f936b590c747d8872fc3eac6322a454d042ea5e91768b312226c792b2979668754bb44a5473c8a19e45fa82af489f42cc873c8875483c90f5948bec4d9299097e043278f74309eb39ead6221542f8c62fc8736abc315da4d4fa7923a19caf17e558b9174ce32fd24aa78671e4918bc845f8bf2a8b31dc9aa867f26cf2b5808b50ee914041e4a7cb5f608796aa5da4d49b0bea95ac44214919366d968fa26a549372d5ac85d345))
(br 125
(k 9 13 0x3b4fd2fc6c4fccf43ab42c901429114066a4044fb3d237eafc548bf9a90b19119445015292f599190ad2872d74923112528ba3292c067e232fd13e9fa5e5fc46469b14750d3eb187e8c63fd8d7e11b67d1c1832b3384fb06860c69f2565fa4e375f097a8cbcbe20a7ba7c91afc88a032f4dc740a99191cfe2324664659901415123b5056091d3e21a809d23060a9f1fa809d282994a19fa3dd2f86a0a8920b192f8558c66d13e51c8c80a9449b057f2706d204a8cd60209b5a92f2fccf7e89f4cd83018e87bce49a93549c67cbe727ec061a28d011826785199e46fd8c8b310a54922cf13e4fcc15f92b4cd3f438fd4659e4908736a46598bf609192a491679d436922918a328a51840cbdfa67599824bd450cf3313e4bbf42b8c6418d69167d4407946667593dce9a194515274cccfd3387ea1c54b3e5e5f88d3c2529b97894acc4fd125295159cbd0e29459d028916744cfc9392926537233f91d48c49c874148e8912d4748751a0b1927e9b0ce318d64352d589d34f4f93358c234a997a1c2a65f4f678990fe16d0e12cce5452531a46892862ac87999455552580a94518811c53ec111b4bd0e499330cf3f4fb3d7f09)
(br 95
(k 9 14 0x850ad30c2482b047ea121fa990c24cd3d8222e99bf499c26ce6b2124f5337e95728ca7c2499bf5827d10952830bf59e11b054248b93222488d3cfafd60d0c3f49b9585449096b3591a6c2466afda789dd7452c848c91a8111a7e8c18c9b4a2860c2e7a515fa59b38609272c8db4f10e368ee4d92141891a34fdb3d74678613b53d60a5e184b52664649d359fdcc84a041b491246fda895e11aa526a9db3e1213263132fd2428d609aeab011320db010c7115a84a6865b0fe6126a6384890aa35710651937674ac4867626c489fa834c89b1d4544d6995195179d3e4610a1fcc20fe4d9b5332112140532fd13d909274ed3f80ad4136a34869e3de860aa772866b186a3095281b53321036a669efd10e1fd324989ec849ac053eb52a2a7c259f0d1015aa5a102a31029b07f25a9b36a649a9369f9187d087888771fc798090d4f642b51278682ac364a434eda1c254ae9)
(br 89
(k 9 18 0x45c3cc4aa4299a789f8bbf4909fb050a893721929195048ca52fd2324dc85327688913f2fa6c88a42a09dd6a1413bcbc57a5f218480ffa898643250be545fa1fa429365f90a64ed1431372fa081ee7e87414ae9e6220be8526e42b5958b15042f9237e8fb19076aa26b1526151c24368a9519fa4f4ed09b3c9d41ecf2cf5ac4427d463d89ead47e27a7d2d42be166143823aa0a8e97abd265193e612d4ea0da464c32d0c30910a1ec9b368c2af4c8b516a419859f21a7c3426cd63d8304da2d4f29f0793db3caf238ed504b527e92a831910a3ca6cbe4bcc14242d67a909467b0795aa13413b87743c7e8ee10b3f8c97c2d4aa3c93f84b3c484958cabece06d5789f235832527a868af1b64247582272af575fa992a260bb421e7e33c9f26cf2b595c049682172b26cdb214c84bcee18521a7c36124040f3014a4ee2aeae9e43dcfe561847542e9f0d0ea4ca564d84fe869b94cb428290da65a21c9f3c826ca91c50e3dc467f3d5a93f4b410f519582069f2d88aa491c25dae9)
(k 9 13 0x2d42061b0905a9de02748be4241e46d5aa1301212e93f8ed1d280ad480c5d3ea50914c9015a89107797c044954ae984cfc1da5aa426d2432312552a465912f2433b52a466b1224bdfa26642c58089d92197a941b532445015acfc2d6764c9092d5e7238684056a2d54b2510d52c844f9da5a9332374d3c484c11855e18a3050f0f0aa319fa5f1324e4c13e9dacf15a6285f2476727260923909fb4f3eabe0206d2a5ef4f12254cfc7e93276a5c3d838a47213f4faaf242cf86814a6d38a1c5f0634b5214bbfc25492a467eaf086cfddaa974852c8491bf4911fe4f95e48e024b521749b491bb408736ba443c04be48491ba5014fad53628662c044eccf90c34e914548862a964218a52c0582404c17e9f433d51549513f43c90ec1808a2a1ea910e3193e144c94b4f691a45d2ed10f4fc4dcbe821da97d3e2243d4f0e23dd5285b3e4210d469fa4dcbcb485f9f93f3dd9f43808ab4149e9da80a952309f93a16549373f74ad4ef2b)))))
(br 126
(br 89
(br 125
(k 8 14 0x13e37c5c3789533c7c37a6c67884a5aa34c495ac4de4c4cf4f20a2651722e814153f2726a47e7293a6223e93cc65a4be12870892544ad2f43c44224bb313392726aa4cbe1220b2b20b3124f2f60924147179ca6a2c428cb18ba5697c665a25b1f4be122972b4bd8367105958952c4a2c163e4bcb14164e5f06f254b1a7820547494d63e53c9aa54a7ac64613e37ac6564b52b25a98a571fa5873102678de9b25288a6284a1c33c6f4ddbe5f51)
(br 149
(k 8 16 0x22f394a483cc42d6630523e4a62e1dc9f8cac497a9e3b60e26280a4299296b58f88cbb4264b597c044652112f4158b311218cce5324c56b1f0b58f97c414b126252a64b58f91f4fceec66707fa3e87a0e879e8ff20eb529e7fa66423fd073b41b53e1be1f17588297015ac7c4bd6b07052985122045291d40d2e3e232894f894a32872c4df17338103318393b1369ac5c6b80a332f1296491726632b12ad442c63288951163191fe20b638f8954369f3123e7fa9f214c898a233d13d40a23054856a76cb44a847ce6951194090e21cde97111828631cd2a9f8b88711b017684ba0a812241bc6544a1d4e43cff1014f9fe21e1f7725e87d2c98a3249a46525ff1f1014650e47c85a474f3fd2790921829bd32c10c112f53e1a83c85014c8812428d2429941483a1687a1d4e24e87cf441ea24e6032f4162eaf)
(k 9 14 0x2d50924e19557a8c5c8bc3c12f1f41d6a4849ec644ba1e2c495678551b5071853f518b9177684fc1c414ef0f0953d882897a4a052132c7c1853eff84cec93a421dd3d33caf8b92942460d24398ee28c94cf4b137c5dea45c9493b14e4257d3e1a4d53129f2919e4b696a7c860e21ca328a589542fa2e5acb41944ba5642a4c249084b8de2f8e699968971bd1a17c7b1cc6f82b063f0b24e90893a7caf02063b51adcbe2e29f2943c5261327242405219aa53177a92125249e7a50d5b97c5e3253c4eca8d3e530f2531715e53e132f86898d25211324056a4862e08bd160298a8cb1414ab6321a56d638b9014856a205594f52109920546979554f511320cb354854e19c6f0ce37d8e2ec18fbcc7a876a12cf4a60e1464a9ec3590f51a9e02544af232445ea52d0f27e02a323e5448d94a228c9354f6029521e20d9e1b5074f8deb18b9354f5310ff53d1951d444c96b2d25e2652aaf132545460c3514a842db49dbfd63098690114f4c86727caf8b89f84a542349f2660ec121227765a7c664323)))
(br 134
(k 9 16 0xf35f9314a656f720eaf13d26e3e4c497c86562b667c7c90c1c43caed626caf3dc979512be42485317bcae9e53c1feb69184f67c7c91a3657c1c3de6279a3617c6391afc4992f529fe1846d5f90757cad2a08d9ff314d8b1cc60f3b23ef30b1255362a3195fc8d3e99107418408e6a541c5f9ef319592b8d90b46c97bdc43a5e908c97bcec2940de5318d1b317bd3e8646d462944ed2f8c95194d6c43d023dd1b4bd0f46a3331798bf28d1b17e18e42af071484d65197f5191a9c23f3b3b97e14f230d71f41c3590f2b09b2fd079184ccc5232430795a7c4a44860f1f85843c1e5628e4677a8835cac95a469b146549369590f3bb2c9482fa5e9493e430713ebf969111964be568397f318d832d2b989bc658634ad4e8117e4c6569f252ad85fc2c97a9f3b1272b9899e777bad494a564ad5e7b89695f5b48e2228cbf3dc67a46af808a51022992b0b13552bcc8c92b23a8848e5aa8ca44f55195a47117a90f13ecb2fe4e17158aa31927aa899e91c0677170fe4f97e45d23112bfa888399e8cac467a0f5108128e2e9195b48ccf88d3c2fc9c49cbe48ea3319694744531263518d92d2b64f85f97ce52925e51c54d0d2f94b3c9794f17cbfa993e4a443cbe57317bbec25e2e25d310a541b3ca5aa3079d883cec5397e50e0f358d90749c83ca4b3aa614f5b25d0733cc72f7d8949970f26b17037a9eb6528a71029b136774b87767cbde6067a776558cb4106772fe03350a7cbd3bb2c84a389b2549f19e9d9067780cc428c48ac4ee2347b4aca44654641e422346b1c4894f848a8cbf3b9294ad464709)
(br 139
(br 131
(k 7 11 0x837da574912985a567d90142cfb41d148f880d154947d073b2428484f5027308141b06ae206c605352a549ea128ca4281a8894d4637430a62bd05418e654839c6414c6787357a0ece14f1fa8c243199629833c7d073b4083eafc5f98cb09014668a59e92a894d3f331363ed2e465354f97e4244265a46529a2d8c8fa0225e52f54a94f4d53d5464323)
(k 9 15 0x304cf0db232545faa22869f35b2c295965450f1bd1241497a0a7706143a9d822552191b14304f7a184669f234d9234cd7e224909f448913516589eb24439eea510e5fb05239586b25c329234f0971de1e3053e48d5f2b106bf4a923246c52469dd0c4bcf7a18f31ef43528f742451d3e46a709f3598a1470f2469f242cf848a1b3deecb083314579ef434b8628d751106f75289eabe472b40c04908f74d97e26d5220c5793e5299e9b13e5289f67b2c2944ab049ea5323b3afcb2294cf1219d919b3c8ca18cf4ae9e33c485ee84a948495f23b3a54d621ca52423dca76092191a7d8af5099d44cb3990b27a3597f3351939485e64b5093dc404b532ea27b899b2e128126a42622445522672d0a32969b808a319e335127699c2502891514b50925af741899d448cced46465e6a5ad8a527cab135246c6f31465551979a9c518f34fafc449193d4e615255d8e56858a59da0d8232c60d0d6313b0ce9541ccd9e4e5351194a5ea4e6136714536a6a1ee9e93d88ddd35408cb11424547634ad447a92a5f9457bdf484a333b91c7c968f79196367949515822729aa04ad99e19e9148ca994cb49489748ccf9cbdc4b63294b06ce2553526aa2c44a2c6448def39248112bf96b04a9a729ab3d23067a6e5e26dee25cc18e92f2464b982a31126792eb11364e52d51bde9e810fe53d2e286632a64a6867309b7ba0d9e09f5f9cc836096391a56a2fb))
(br 84
(k 8 11 0x21e91d9e1253860a9e3ef504a90f678490998c1c838cf889113393125e5f8d92f33d6784bec849234cd8a32ca77a89e8a762cc427d4ec10de5aa12cf8f91b48ca1a468dad448e53090a717cc610f092bece4d5054fcce0f210c153827e63052d596304cb3b460a9d8a1dac104f90f055390510f17d2699a1d6b3113e2354e4a53d5ac860e21c2fa230510e378bf1b25e41e0a414be670449248597e62f71054994e113054fb05f72b)
(k 9 14 0x41d1918c98982305061cd4f2cf235f8cf65857d9c3e98e0f331ee2be46a794f3dc8cc8d7e29e7bcc45fb043389ecf8f87313139a47332669195f4f83a64465015f99625c30a94b3a76c18f9675460f091827b8f7589234655e17f1b10583abc4388c98d5ec11298394a262bf5598666182932764051997a9483bfc1ce0eaf0ff304f74183de62851852691afd32091d453648d6319096afe6307768a541c438638fa5c828c65591b262f74397c988829cc339ee634d8a541cc149907236224cf3143afdf72b2120bf679e723809114c49992324733a8983018f85945f90f5f84d0c2d50967c8c15953ccf1f80cce0e47d0719e19e3f11266162cf91a4f09107a882fd22cf88807321d7e91afd46631b7d93332c91d3c84d0c939098d898b2e664cd4f91c642fc84b2d4f91c04999e62771b1199da0b33276f39882fe669dc24798f35fa649993b79a9d821e6991973367c7c4c53d2625aa4c5a95184d0e369181948d0a6b5679573548c31461acc166707909013ec446a6439199da9453933658b1c7c4cd4482ccced8c86743cf78091d266a5c4426b5fa8c6cf7067448b1954673dcbf057dcc4a3a663b9195f8f540441667195384650218d131d297110a2a063288c15f6c11518e8bf7683b5515fc750fa187dc15269984a90e8fcd51d80899c144096b4c9015456b1d90c1c3dd4e5a82c49583cc421e5b98a7301465214cc8e569f)))))
(br 132
(br 89
(k 9 15 0x80a0e41df73514643de627ea323e80d15f719059428aa254928796a29e8fd2c80cfd470b2027d91f0b701146fb93d7423293bed1f2d90747d1950e4224e54c8e1e486163a451e468fa16f51214d6470710e49cde2171fb38b5216a30b58f952858a393d24eafb26cb47d89b808fb43c4d602b597859e024bdf68f96d0f4a854c7c8fa5efb829191531f25e938f39abec9792f9a91926e7f015187dd1c4fcea30c2d01748a1c049187509713ea2f3a1c1e431d11747e8a3ce1e4d44068a87bd479beca2a4a969012d50f9ac1e9626af30f39ac042790e0719aa1d6afb9789796afb828795743cd4391bd44d427d45e70790a347a8ff47e3283887bd68650d07254b112726e027fa8c2a2631860f2128626eb64aba447d014c99f2f918b524ea312953ca7518398c64dc056b2f7d84acfc379515ad3c51c5c4fe430715e4d81be829b2a519519434664228f414056b2f296a78af41c37d3e8e2a497c66b64647b16c449bca7a8e9d952469dc13e4258925749c6a30f79c3426b4b8b90d21e9521eb109b868757a8979359f95632a326a28cb54d952e99184d61e9fc044fd4612a43d0e1ef509991ba616ed)
(br 84
(k 9 13 0x90c8c0ea76c8e86e90af33e5e1bc912d5e646c5ac8e870d23691851d6c43e62f308151c8e1a4349f10d4293e7b74a9c56894c8c4194e8d0831067b9fab5ea48e1b1f08fc754a3d51f11f8eba6460f6ad989051371f3a59e0f626d3f2322e79a944db3e1acb21e578f53f90e0eda2a3a96c5cbcaa215643d0ddb3511f246eda0846a4479c3c43ad6a30da58593cc419e7171e643cd424d6321e830d979334b51d2824752350529a8c364220419503212c2a09848e92d4767e5061a751239a89ac6c678fe4fc8e1b51083969358d9414d646ed74c1c43ace9894a918b3cce0e41d2f3a59e1ff1b49d2f4c479c8c21d5a8ec1c74b3ea24652310f2d4a421e5e7b90713643b3d5b510a24898228b0733d5a50ca348c829d297ccc3fa0c3f90f07969d67e2536709b5184388751d05125060e7514628e3613ea39184a9fc94a1e0f5133e1afb)
(br 79
(k 9 13 0x23a8293376c6410ef34693376a3b01091a4923a28a4c8d33768bf266cb47e5af512303e9cd7e4aa368a4cd3176a3a96c1c65a3e4068650cbf47c546670746899c647ba3e83d0e5a287078ec842872380876c8dd23cd21246e953899bcced048a3666f5133475e701246e95f8f53a480c740ab4f809f445d2e48d3367bb5964052d246ed101545e676cc4a794bb38cfad8ed125a5acf6d999012fcbc88780d2d21799f421c79a676743eda1dc872676743ddb431da475e691ba60e544a89e72723b2329e3cd4a1574f23279d9d2e2eb1d4b513332a22c48d2cf2d99c1c41c2457e8d28f1d8d8912c43eba6462da48afc96ac666cf7dcd42954647d0fa1935196ed262475414d526244a8c3c4c5daa8ad4a8c8687078d8498e651d1c9aa3b27151a1c1df629cbf24ecb26c28ccb33ea32509933df71b1da8b91f9d8e92fd0f4844d97eb54cd0c505434d5221d42abb56a87a4217e552d6a307918145225acfd2324641e7624645d1b48d12914dd442d50f8ea4243cb5486474321e488a32a8408e351137015acd451a424ed5b87c65e70d)
(br 74
(k 8 12 0xbf2344657e21e972173148d962333342e3e0af3aa6a8cccd2383cb42fe020f31d536544c74383c74089999da6325a769857e17f67030a955a295db437a9432ba1daa35acf3aa8ed98afe0207f8e86b7a99614a7318d7f3325a6494a294e630497295470b1437ac8e3e0c2871da4cc24db420d5e919a98c8d2424752d3b5229b1355b4ed4b6665b6467f83c5c1ed0a47c49afcaf27e8730897afc4bc844b9310f7235fa8c8f8ff12efb41e6a913181ed7e83c851a282f348c5297e2052ea30318ee79838811e52f210815f95e18d2e914d90726a7683d9d47324ca898e0f1b051a87518f89b2b4f565899132610f6635f8611dd1718d5183c8c9789909b97ca67e2a299919291d47a90f5183becff0d)
(k 9 13 0x54421d4a60913335f88932e0a28c528a551afddb190bf2662fde77d4695a244a714e4bc57bcd7e8d26218491b3a86ad9a8a726691afc5f99ecb14b437685fd6c5292f672671f0ba4494b438ec040bfb6d444cefb01468633cd5a244b6a345aab66a9683ebce3a17f232633316a4bcbf16a87a2d0ddb0707f51897418a321cb3a5c54491d9d127f25ecf7d8a30fead658ad15150cfe0a2a33dcaa0c6a33dd6a890649554690c654e10a21d6a712428d0a7a89226309348ea218c3a94e867f83851ced54632a30f32a31748a3433df6a1a76264cf91a2e7f19e16c55214a1ad532484b55387b11f54646a1a2546635f837c8c21d4a1752ea315150ca633cdf2124641d17299fc3a64629c529bc31a5d463fd0747d1b1472345cfe550cf918973f831a5d4690a14378fe2a33f18e0e3cd17082634ba453625c5aa1ea514aa31ee276a587d0c20f357a94319ecb10fa1c1ddb1b10720d4a1aca1afce9538b11632933c58a433b4b8830ea7f0e983c7d2f07f485d2cf4d92f0e620d1f9d9fc9dc644897f2725e2963e9b51c8c9081ed461e17ea327e9797e9143e6a43d212fc2161e54522a74685fa8c83ab64eea30f8c8a51233f1463c91a4894a484a1891ad9bd2f2f242cf4dbccef0d)))))
(br 123
(br 134
(k 9 16 0x46a9c9b0a746941519dc298be4194342d4e3150b234ee4bd3629c9b14e4d9dc4da7c27d3629c770f34fa6d1a29d2b1dd926d988a329c8f9f60a7434d8c962a7d1220c45d4e530be29ca641cac82943319e61e6a19be2e9b05f49df69f1263194f8589f629361e6a71e7173b51a774ba447d899428c528250663438785f99695c5c99216fb24a4c9f7433688908925d318b895a5d314c9317dd4c988569364fcc64a29e9717e4fcc53227df74348898b2cfb088cfc37cc57f0b17e7d8bf4c8989b4de9b51cb4264f3415364ad43538c94b69e428a726c6328eab132a7c2cf317e25f434d84be869b2169d90b7993ba1afe4a156bf26e9e3154327ea7c2c9da1643d0b4be8679a3462a16c953cc4da3144dd0c859f499122558f3468a9cad0b13282a77433cd02a74b8c51e66f1f42acee8509592ba1cbd0e26d3247cbf55846afc9b799b54a05396a6c4d8de8d3cc12da1a6cda9967c844993b3cd4e14f58d3b31a9c4b843539c68625c5f8be9328e4e2fca78586b14cf30989da6314e56277215fd0c4c5f624c635fc9c7984392331a1a6d3e257271968f882c9c9b958bf85a4c4d8bf85a8c9794f4bab69f890cad9e4ac18c9d94e568d0c6710a324d7e67c2c9fa5e4fa6e63433bad441936a186f0de9b79820ddb2948441d065610f297d87d96b515045a94e21c5f27df71144821c6f2d6574105f7d96b1116b21528cb12f43e872b13e25e832869b32cdf171264ac3793f434d89b1267765ad4518a385814d3e379fe5b65f539588d13e97a1e2fa0511090cbe5653e166fa1887887225439792f45d0fa79bde6a7041cbd0e26d3e20c8725e4bd129110e52a8cde21c53d2f37a4443926b52fbee624c5211da9b16acb0875abed9ea9)
(k 9 14 0x8eba448982234c587bd45a8c560c1450e8a3161e3064626cc58ec0456905405238e93121ee996843d1f46891c951d62c05829511d7491d808678dae913646bd48fa4626cc523657014c8314faa533c8091ac1236958f540511a1a16799b64a48ce94047aa0343105a189909160a46a76290f748c511b05476032b1e69f901416621328d60c7d3f210769b6624454a2449b6792318b058f8c106d29f1d4b5225acc52904896a8198c1492a5a17e8d29ec519e50d234fa6e8b117d86d4f423a810de475023ee226d2a6a1b3e8a9118a27a55eba4ae8a9546b043cd1a3cd3627ac905fa8cc72740ad43154a4b99e136cfa189e86d295374379a47218092d0a5a1a47213041f6ed4b52260a429f7ac5c5a8c1828a1c4495bb448e3ea77a853841bb6571d14f111fe0ab52cf56a4753d53c85d247442d2394bd4679822869fa8cb598c14989ea29f2d246f59fc45f6a9))
(br 135
(br 89
(k 9 17 0x4145063a41622f522e49e7a1f4c520a8daec049d829e028d31656276a3a8c792c453b148d79c34828f52bb0523262a6258919314c30d4c88cbd62e12f171ea611d22c5417aa0a6f3ccb4799013d62e079c64bf0d4c89dbcd4e07b85a3ae911af54354108d7ac5e7e11a3d58a991eb1796880c2c749c41bd2e1bd26c529e404f58b86f20a8753a355e43443a8ca727c43a644c94e8d1073d63a4661b3f12b465fe234c57acb454656798f3838c5235ea434236575d80abcda1e61bd2e7110537b14435fe7ad3c4050b4394342cc5828711ea8d79c944f602235eb173cc844161a21a9925dd224c57cef51808ed2a23ce430d0874c92ee938888a43072622a25390c341bc739783b976a21bc83a7cf3014681e51a5d4999e9db010972664276ba616b510d798f34ae0a222f58b821e0b072a29887990c3427a794b50ee95a8f53a40f637c15124151a43cfc3d50d90abd4e22307256f526a95c644465696ba5daa9056657078293506f8bcf4368772566f8ba360226a4ac2cc52a492a823ce6a8ba431d0c52a4de4ccb5ea152f50fa46c05dac1)
(k 9 16 0xf320acb0af419234c4a7cfcaf53851d4597011234c8979096a1e69729896a432b4193b25b671224c9264bcac4bc5c2b4fe4b946b56592b21446bcca8ad4838f3a8905628f38cc854e1e6971ea79a9465a8c8088d79a9c8b8a32c6764392b829ea79a4426343829177acb4464c5a09053ce4a46482d0c919e7512868c98a46c6d4f2119610e8d95890d0e0a1d35183ad4ef0d18a8b8cb41c65a64465eb1711146882a0eaf1da7762cae5a18aaf07d468a5629dc798a33ccfa41c7ca7857bce4a1fcaf4cc1c42d238b8369fd321de3611a62a94f2cb908a33cc4f6027acac79a570760a5486a0a48dea11aa0c85e624260879306868d24260b14468c162c1448c933c8299b50d23474bb5221058b9dac560bd6563cd053a474ad49f9438d9013d64611b5179c847a8c5828f579b054e05380a228d1da96982c5043ad4c180891c051976cd44c874d456b0d0a69584c96a539cc5a98257a9e8294e8629e460b59e9c429a35e7218390d20a6f135808e945d357a8505ea83cb479a0e7ad461a910f58d8f541d1f968a31ea80c8cf3369232a2f33cc85969f0c516ae98291122248dd2ed7a8e921b0522e37bd43d50d3c9112472d74982ed418182838290d799bcb58f90520a2bde70d041a0a51cfd238892390bd490a623fc3a9114391128bd43dc167ee90a321deac153886bcc13f2b989174cd9f0506f27e2ef565898c14f51ea86856e6695d160a20d0d7488348cf390a9c4c5218293d41424e572d13ba8c3496a7b2174ad494a32959199a9518690d25b2b74bb60ea9))
(k 7 11 0x12d95a2efb099cad218f92b45c92a3b218386291a9f45c378fe2faa5f70512f95894a1e0eed05f93d4154e7d9db114653e41c3b50ea720a4a946fb548a709927e86bf09962c1c464c54c93d53c7e42f5))))))
(br 122
(br 120
(br 89
(br 133
(k 8 15 0x3f4a310f0f1464eb2c528da7e9474907946a54b38254da63cfc3dc3e562a48c90794a5414ae92fe7e4a511a592a6d3f4254f70fa7a2c7fa464a48fa474510e4a52a576026d23e4c69f0f9f96b2026d0be578a56783697cdf5723298882ce531aec3e569923e5792b256afab9394ac2a48943cd61e07b1ce8a953a453cf70f05f1be0a224997495d439b67ea7099568a1c8d1f5e8792551a518a1cfc286874ed2b1f6393948d314d61f090449634996a622342ae95d265a28e636b37856cb45197f315284aca4579132d10f5197f3164837d5d0f2fca78af2fc878388d2249512a87a1d2e6b17)
(k 9 14 0x459331941c275099a84ca764213a45c86770f06f3c912243434c94e514aec84c7808a7888a723a997e87d20a8b0e98c9518887eac53d4163e4f50190d8ca891a6284cba4b1486324f52111a54b1cf73f7f8a3c84a2879264c5909fb4111a369453f63e2a642a7067d2d510fb574d8ff33ca2aa2af1326d46c960e3f46386f27dfab105da2c144d55e678405fa9f136cf58d5c47cde67841d1a4957d2e2e139829d2c50c5a09414c90521d4f1f20a9d9318ba822b279254b8ab2aeac66b010e64955e1e4a92250e232791fa46a2446b2488aa52a5052574845c448bc6456c95635111154932113114d54e445051933592844b1421d124cbf6833d87cac47d3f43c9721e519fa9f3e8ff1623a5524bc3d1647d0f27e122870912e53c7c404fd5897c2a6126f09d3d8792551aaf9488c9fa95045c860e8788d849e43f51650e12b15e94f11b09084a349b3f54a8921228e324253653c7d7eac59e26c8d08d578796790f3f53e9515d809532109b3789b3f53e0ab351124abf445a6d9eb113e4044fa244487d4dac59e28b631521bd1b4b8f89ac061ea38b851c0451c241b68b07095578cf1213cabd37432124c53d87aa44ad17a285b1b5459fa4319096c5d4617c892ba7d5884f53e4f55f2b09f2be5b174a93d4051990bf53323))
(br 101
(k 9 12 0x2442530733d229d2469913a3e89d1fa7d8389d67ac43fe62266464ce0e246a1ac4996784bcec7313153bfc458fa58936cf95a5487867c1e663a55b4c5078d858a2c589d29e9f41f5093a562cf9191b0792660f331194e88b1f56267933239082fccc589074d9057fa4c192fd9eaae3161f2395a7c4263627c829bcff43e564248d8a1bde1e99c843793e264a77f8992768b87cae6229e7f890cee1e8b14f94a9d0921e90a664642494ccc4c94f2b13227e672183aa48d837cad358790b236ff0733fe562fc3e6226b0b13b95a670f6792b0cf958c5908548a94f94e6b33839072024d52183a7c99b3c0fb359d8b1484e92fc3c27a8b266baff0de2754e2443ca425f4c83cb14a2c2cfa4049ac1c74c3c58bf5174f1679a93b879314a5351f49aa469f0991af47fa1e2561d25f99a770f4b89f10948af487a1643c51bfd12ad21e84aa662c7)
(br 83
(k 9 14 0x1312431f41c9a874bfc8292a7f2629aa449cc3eb62422a5133f4c44d52a5497a738fd4c54e3e2a69aaf517ada8c14695988a39a9290839fa2f3122e9ac1c988879a88713ab19ce7f1f5488fb044ccc454d3f41dd28309ac7d82a35ec2c3dd1b98957608a5445070fa62bdc64a541f4c58d91b98836c6d8353399212f443e7a90a0a315eea941cac5fa0a0fd83a46422644c9922266b3d19248932bf08d44c1446c9d4cc853e59c64c7c8391b2763f2113e838c92263e41d0e47d0739c5c20effa58609f66a264c914a88c663f2b4a9053a482895a1d8a4163e23e7b74cfc4f4e92af052a88bdad168492b47e373107fa232b8294614641c7d2b43b044151a9e917445358f864a1d8a4453574c1d522749ac1c2f8a33a4fd3793f46d077fa6482a3e1b5d20de7b10e4597e621165f21e0ea910e4c92a3fcd64647126451aa439a563e3eb057b33107958910afa7aa64227441c8f9ee569518a424f728e3ea99488cc8441c7b95a54254a38f9d2a94c87e9524cc1c4d636f723683a54a788d26c4daa63ea38b8ac8b75645184a543160e7b946a9098bf5199091f7b8839fc7b4a8731f49b51a6420d3a1b42f93675548ff1cc9b20e5f4cba57b23)
(br 95
(k 7 11 0x64a331f24b071265189ec1e671b13d47c7fcc5434a9164c50541e4a1323f4c54ec1c4ca329f0cf1faa58f839bf60e7fa566721039c1e6607e996021227321ce3334f96b41c52a62a346c9a99252907438cf2951f1fb0739ccc438ab2c66a8886d64839984ae95ab10a63f4c35152d0d2b1712a58891569093fc50ce71752828cf748cc496a668ba9616c7)
(br 77
(k 8 12 0x1254242f67e18f3f84c2c4c9095487ba7e9927f095ec8c14e7e3795e4c5292aea59ef3527e7b9325ec8d9f170995e895638379cc6794b5350c67a62a38b852c853f42414b214fc9636132a90de4fd321fc9128e12bd03fa64549bd471791c7c15e738b84fa4e3642414cfe57898a559f17a1817acf84cd52119e9091f2bc9f2765166acf5889f2bc4cb3ca5c7d2b1791c1c5793e3dd9e31c48a7e4a11f3dd22bd16252a0b250f78f9234f99f1737819d2a63bfc5e93e63c7c4fc1c2555e54d234f8b152d9f17091678cf638914fc94fa15e67c5cff10691cfc18d5e6793e0952c682af33c2f55e67d2e470745849cf46494b1f2a6ff048c8d7a17c91cf5526f17a4a86324c2a4bda28634ac8e0eaf080cc6a6404fd0aca36035741e469f22e55e4624695858af83b3d332b)
(k 9 13 0x153496a30f10faec2c498de24b3f2174f2f83e8be4394b4324d2387ab45067e8b94f269411ef1738814a87a1c3c2c9929f80b1443cff8c85799f5d859522bca19d242d629515e464e9879197faf44661e7fb1c2260a50dee1bdd2a956882a166f0f737d3c5e88b3b98e294de2a50f0f152ff14a2457a45d52af62a0c4ce6a9585bd4ca39899e4ad359183fa32859f414e7f093b89d0fe5bc948ca1614b3f3f9f47fa163f952991235e98f09418990fe438a0c251952c5c06f9fa1d062faa4959332a699a0ca398848d0c4ceb28289974a0e7e13942522772b274a0c3dd224a9325f91af43fd31296663b8445d2446b33341b1d5a03caf647410f7a1c5c25c91568910de9d5e87b90f1754a0d8b1f1214e90919f33968b71fc6320c4869e84c8c3fa160feb19accd7a22c18d5e991334ad1620d2b4caa40bb2b4185f0ba839983ea134991af499a464150717568892f43a66a908915e9f410f5169f230d6439d3339a874a7caf9590190a2c4864627caf3588913f3329c5d8b07))))))
(br 132
(br 89
(k 9 15 0x8c9522c5fa33e971749c404e6595419381a563351fa1dd52a5162c99dc3c54454cd44a52a80d0e420afa8cd490ceca789529e764b5252872157d1e1e4c45491335143988899ac045488d29efd64ca62e2bc486029f13e67b2c4d6a2a3a534f93bcc2235313682a5288a8cfd12a41b1e3e524c74a4a4d04589d33593bec578a49329f2bd2a1124ca6dd250c4ca7c93936cf5893112ac92a44c93654ba45797ec111f8c95247d4317a4a92536b1a28cf26a234a9a5d3c4644cd2e2e86c7c2a44da32998f8b1949190dea97693b496033f1112c6b69485eb3cbf80c9d4612b0130483ac48699650e024ac9c405464052a8d0ed7494e3789557aa61e2324da744a4ed405362c2a1c0495938a1d1ced406329924ea19438c943404954dac4428fa76a32c10cb29e1e3cd29286ed3788329c4c91a9557aa642324a926280a643eb052111a60932bf1521ccaf609014ca544287725c9f2866f448734a86f1964a93d413eac5fb230c926531304a492ab1a7a3e1330112a5eac45eb06de29e8fc442389539a47439f848d25a4d3c17b014cc7c8f935a78bfa4c9c938ed91a5a192610fac111b11538444c13dafd2a184b117ec119e3a90f1141811cd22b8ee3790e39d9e033f5189ac8c9ac5c4b62f1f19653d2a2fe93277e93f47c5f91a4ab244ee3ea924e0734ac7eea4fd27a4ac58e4ed431394b546246bda1d4c15f43918838f89596cfc50e63171626790e1e49557cd61f0b)
(br 101
(k 9 14 0x4fc9c2b5221d4ad21695549330f13e2b62e0dea912afd1f4418dead639175749abf57a1354fc6c8893f2709131ca34cd3f17088a7c6f8bc3eb68922e0ef273f85692a2657b313a4a7a76939f44a86f4d4b75e98e91878893249922e8d8e99396748666914fa5c4ec8da1a9507143922c75f9352771b27679c9d3e2633b1434c676255e7351e607d3bd0d319dc8454441d6e770d87896bf4a90779d9e6556661dc6f25c3b8de83a1c3c1cc8328c43906914a98ebf2929d927a192750de650c7ed9e669f8ba945be764d97e434e948458a4274a7c4a93e2744f8f69126516bf9384d52180cec0feb13a6aaadc9e1e1fab114a4cc8416e910a2b12664295127769339a852ac476a443ea66429f08bbf4ad48a42a924237879154fa07e9ae669f17558a426f48af69f231331224cd62bd12a4ccbd58aa66a1fd0f2465fa1f4b0a8a457e87cee1a4cc3f666bf8b879d2c3f69f23155245fa54cce430709b5889b12224ee990a743f4fa1ae4214b3b86ac51607496248cd69e4d81ad234f93c8c4890d4c8fd1fa3f9470d58848cd5214ecec488fa2c66a13a7190ccd3e22449c9b91a6485a4e24e7d4f93220d3a22f3b0ff234dac4358b20fb352890b49c7d8fb353ca457acf)
(br 95
(k 8 15 0x4cd2313191c6c18248cd666296ada92b1266470712613a7ec1e6627441d3ab1122579369991c84286b11fa99919233b4f63f47e98421cf330ac43cd237ea454a10e9d2468fcb47989991bf58246cf311b58933230f221c993092d3f522a510bae90b47e5a2835d46dfac18ba5479899286fd2b64aa4646555455049119e5284e9c5834910e1cd8252a56663cd1b09d236956091b14346d3b2348d2448c1c3f54a33d6248c67c5d223f4ed08bd9cb29d60cce6a0a39dc7cf304e9c4fd5299e4c88d20e67bf5220e29d0ca38bf5833314f4ec8c294c19d848a94c192d0e429f1924ec8b4c845a0d6248c83488a51da919446132426e460fe6152ac441a463d9513f54a914ac3427c85a6679ab5221e67f24c4ce8287125404f24d4aec94c2c90ca42e021e67f4a92d1e69d38a454ac7)
(br 83
(k 8 13 0x41d053dc41d22274ed29efd60c84304f73a66a20e52a4483a46991da0d68f9c4657eb06429f23641e46304e979897294519f476cc44c5e74f41c224c151c7e2e3b43f54a911da295fa9923eae91f7eb064295030a94956487e984428fd30a553220e8faa651c6c52e2e8792183bcc51935748fd2dd2b2348c343f4de2628095446a746191880a7499a16468e921ca8c7d073f9531fd6e21dfa614491b15ea7c8c4c8fd44cc45ba16484a38c9f4466c71f0fd4493f39bed82bd23628c88cce3e46c9991b436b70f14699a431f989194e47dc6c8fc4499a6a4888fbec43d0f3388d6c235463ce1e2f666445fb31448b72248f9eca3262f70bd28ba43dc86463b41cc877ecc49989dc85fa5ec7c9fbed82193331357d8f348e1a952468f92386c8428ba60ea9)
(k 9 15 0xa54c53321b2326285a46772a68590d91a0c9a8976384fa24919457afb25a5e9230fe48cb61a2a5414444e9525bc8e422a49f0618dabc869237685790e615ea5a7f9ac1c918c7af90d091a9a6628c9191af4449539884aa9666c73591148c48a942452b0d31c21cf20ba9196f3b30922bd27e21d1291aa50626ab1106910b13a67e8f92716f1fa7b1c49d2348c3420d222548386892906915e81bd6274c9c3ccd62231f41a1d8e89079a458ea5133638872457acf7d83fac44395e1ac83488f320cfe951060f2b13f879a5474a0d230d0e930a020833c9fd621e62c64677080d2e6a6b26a8348af4438873b88722291ba506a983ab42f67e27cc70ee6393f69242225315e98e2953f5f0a931c9aaf6fe3bcfe362943dd3f3110d22652908c9224eb3f8b8952a4bd1622c4ea5e856aa4bd4c8a9202bd37cfc145624c9675483590128a4431ac57aaf0fd24521a38bd486de9f87545cbd11a997ba7e4618e5ecfc5e94aa382f51351113299fc6c3dd3e678714447ba441fde651ac67f237d88b8915ec8ccf054922c7122bd9899f5f0e92c44b96e914a89da9523548a913ab113f82a457a58c67d4d8e830a0a95233f8a5548cf0ff235e9234fa663e2c4bd2361da45ac4919e6958b8951c43bac61a21c88a5488ba4869dab1548f308095563235e9fc202992a52a45ca0c343fa3e4188391af562fd21a2dc7f031af646af27d2a2021e691944654a9fc8d86518e46af17acf27e8da7d621da4fcd491c35d2912862528089fb5cfc80d0de62c4992f49f12aa1a96af296cf91c860e9b)))))
(br 126
(br 100
(k 8 13 0x26c52b2c7ba9c3689960afc16248c5e5a56ca57b94f21c3fd9653bdc65ac448932bf45c34525015f91b48d0765923538cb19653984c10889f596b120228280c8d4ef79590713323868405629b18291907306923052380afc41cc1998f74f646a7044a8d4a8393d4450146646cb8ba7c41a0e222837b87d8fb8387152ac536222f711642a0e52ac596222f741cc153aa451879a2f3522f2d5fb1c9a91245d4a14eada64232876592b48d1743eb6a5a08958d73d08ba26a2a311abf8886d2829e88b9a98426abf4f62e8d14643a248b8924acc299808872325253b4ad3d80a644ad0e896084192e4d916751419a9128504dca5352a916609f562b3)
(br 96
(k 8 13 0xf71eea91061dc837bc5c8c9164c88354c848d879a3e47d7a8906598aa66a47c7da3f118b8a0a245e92a991ee43aa42266a9ead30115311958a08a332a6448ca3a472b4cd1faa91f32aa6423ec51c5ca8a8b2b06f9582a499b2ced338fc8632a723610e9923229e4fccd1b0633ec8d329520e27457a6646266368b9084e94a46c45ccd3e590839189ec8e029913a4c92a2ac662ebf2428b90b45d2a1212f949484fa9d25648e0229cfb45e3e958c858a2c932544c4ea0ff4469e514aa1d5228cb10de730de2832b539118ba1d122571d24280c5c98c2c43e829323e85bfc54e624660215f0190c8d32b3)
(k 9 15 0x12b25683c84116595285fcd60e116cb67c5c9097b3917e6292a5057b290a33dd3e639662663de5665a7c43d1765b1c29d46b34e8a72cd2a29c6f14e2cd1695246f75ea24243235f85f8bf90c8d3e4ac909174acc2a52829ea4295a3f234a8a70f728d363dca353c8d7a2771f0df1742c2bd4a37cac5197e4863211657d052b2359a6410f4590daca54a3988fb1f69b29c23516b310d4590d47e2e2354e11a7f47df647d294f5669522e7da36a30cb8b91f48d4e14453a35f6f7889070f798a468314a9187f94b2b48d1f27b074c92341e2e9b1fe4c50748e9e13f079989f8bb2c13f1f8d92b4edee27cff15f2b15f4f9191b29f230ca46cce0ea720e8ba462474f45e5222e950bea78face42a910688a024644f9f47b9ff2b1124a47d91c1e8247c8ccad0d24648c838399f214c91f33c8f99f1123f197d891c1d1f44444c044ba0e3ed1f2be46286fb17aabaa72367ca46794a51647198b92110733c8085f4ac8e42990cf2470748448e0f0d4588694128c8c918fb86a2f0722e51e5acf4a98f290ff90a1a3ecf34cca8c5d4a4cd9e434405164ac8647195f9212629a90fa0a2e20e22890ea8b91726731267232670790aa4548a91074f09b4588b4aafe461fc8b9bd12133289fc48d3345afe0e24699a550d2f420d2a519362549b96c5d9f29099a7ca94284ea0c4d890a74852fa2e462f4418df2b0df1744887a464c69e8b3ed3313ba8c5d4a2672113a2ac5d9f196587da2ea911f4a88fa55332122e1bd0fa0941247214cc048b91705f4ad3e4641c8fa0efb2471796837833a557f23a0ca4151879ff3b22294cac86a5690c8e9e09530a4323a09277d895c449da942568a2fe83238bc6566b1)))
(br 123
(k 9 16 0x43ca74c98f013a465b2433d8e27c85a2e86afc8ba1acb648254db2b236c709595c3c569624cc35d32d24624a96c2d176794347e2245c1434498b0f9ccac5ec8e020cb18b2b87d0496ac467c45d29d056c04e9324919f6406569f22219f2b12e67997438086d262ed64c5c94992445d22b474992ed988e967b1c65af68a2471743427cee4190b1064ac35175f8256631743596c9236918546569587a1ae996818b0f63865bb4a786ba413efb2568fa0e1a6586289595b8d98e6a85c354ec90a795862cad8e32d2314191c7d7b019ca44a19054a51d95a464ac65d0d234c8988eda1c8c988a533e561db4391a6c4b44ca16624352b0994a8795ed0d9ecb5890f045a961f3b10616ecb10665b161e32c26e7e1c49b67a561b2b286266620a1bb4f24ca6cc552c6c50d2a136957694f2374c8417df665931122fb10d4891798a0c1bcff43c37c5e62cb10d3ee529191d43420ca3a8a1a6d087104db5d98a9d92095bb4a7a891b4aed30d27e91cb44759610665c3eba1454e7dcc5d21238b9da9b22ecb043ca246d3e62051aecc63691a9c113354c5174f8a8cd5394c63e12253c5c4895d368a89b5471f9f93f91bee2221e7747c246ed95876cad06c523e132a53b65645ced91a6c13b4156e2bb537fcc65691a9c4ca2e11a9d8ff95a9c50e1f4f14337c5e62cb90aa44c8449de567d8fb09921eed959f6835488328c3e933211223187922ec93898a9f5f84c913531125b98b2311f9a96e4c898c2c48e3a3ecd592951122256e85af464a0a3ed1f88882cac82c7e422a2c91933d20a255931d98aa54ec1)
(br 135
(br 101
(k 8 13 0xe932486917598f20ee59a8c52a542153e4592a59ac5922c44acac505330d74cb431c6397aa3808a3131a8a55920f2cf2b4bd4b56212b2d18ac7435d29108b6789a97c775988b9f48b8885ea2ea309f518b745e0a8922e5ea644d566b18088b1f44f8bd998296328345941444fa505332b74a7429c4ed17a8a2c3b94ea3116b198886a5b3108bcb54a13395a2f2d98966b18c82f63246c5ea2e624ed2396cac58aa30d7492b0a39aa9c1d3514cd3d416568b13199895acea212c739ec5e22a90f21667927532246950c53ca9429d8a9116622ca79199e9d07d1c44ec9c5287959a46c59e891a7c1e58ab3a3a65d2274388cf3f9e45990a0c2b333d3b1912791a0e5987f1c59e995881bc9197d332d46c9193b48e5a575178dcf48b879a2e6245c4e91aa75994f83d455321)
(br 89
(k 9 14 0x62ba441656990bec9112a0a624a830a5498a644cb15d21064ac6428683496327958cb445d254ac51a0b3914610b37a8e72998084b58a8cd0495c45d242c266170112585ba4a785f95883518106ed4ad452da19e71958a748c98a28e76c64a194ec51fe2360a49cc591c05322027913a9903f929e71958c840ed4ad0cf38c83788776cadd243476cb4a19e686a5a50ddb195885f21c48eb62b73b43cb443c5c2f90e8b1fe8597f12b2b10ef3a887b09a8723516a79888724695d74918aea1d0595a9c9184a9cc7497c45a1e56ed27a95c5e2222c95bb420e8b4384cc8cf357a544391a7982f9ecf34e8438df2b3cd5ea790aa414e0292864a549ec0482c9445e02113519ecd4c62425891f4acb44a94358a74a0a6a7faf63225b4f45d5228290a0a8340443a9d8a31490aa5da484ed4048b92a5a603273145395ea9918418473da9c414f6af0ea1163f4c926414f65f1461b4a94c8a38b9254e60a6f2564c69e4d62e5be4a0a995ce5da87859315044a89521d4f351192a54f2110e4a931adc5de6c1)
(k 9 14 0x121079909f417b3948962255d254ab427de63eb149089348d1642e4a4fccf48dda20a911014893ab112698891bb622a91dae956848552294a96485452d54bb5d27120a294f2649830162cac2756244505549054858a131aea641bd3abd222c7435217484e60b0110588aa442cb74893ab104c5113b50ea96084e552c182857b04990874c9daa990b143b56e8697a2945693ac713abd62885282889e49d0309db514ec2c545222455eb74a85f2945292337a6482a2333111439113d94a91bb552e995a0c257412de5a4b496bb50da8817c8730d6498a2345111999db515494f287419085ec045e95186ba43b6a22648b98a22a9568c915311404445521c656e924680c858b0708f8bd4cc0438871a0ba53a12b0111f26a85cc52ac93a522264465e691ba6424348691f4a93f51c6441d0d20b1f1339fc66a2e91e64a899cfd1b518f310d79a1ca36485acdf3374cc49fa568b8c9aea3e46d2b20f334393147d464c51f4ae0a42c43ccd2374c443b6563ce6226af38391b1d29d2be472154879a0a9f1e64c62e0fa6395a5462a3e8c831657059c91d98aa48f89a9f49cc7e0223e950faa38c8991a47997c9989951a1e62bd07d31454a0e5631457aa64603faf4a927e771f79c8582a7)))
(k 8 14 0x26c4eafc8bb2c24459a75fee9117464f352845de7195982333b7fa2ea51feb365ac4629366584abb566a908f94ced4d851cfd3110e4a947117d84fc5c51bed962631f0ff146623fd4acb122484428fb4ec654abf588851f676aa447d469113196afd920ff92c7c2464a3fdda9b0ed4f92524a76cc5fecb1254893a1337fa4662bf26a4d5397f9473fd1f4b83896288a7488912a90ba4453e44a72919f828c637fa441bd124b51d2faa662fb7484467a45e0a9f10e82aa483c8422263222446b3333cd0e0999e99485a3a5167ac90a2a3f3d64c448fc652a23ea909998a32bd5192b1f695ce43ec51a671f5ec660a2a4466662bd8b0523262bfc9ea6691c1c4c86517b05548bd8cc7e42a72322c491a644f4e6439164fb243b8fa4ac462e099a1a3e95135458a19e53e7f9c47fc642653ec590afd831b))))))
(br 116
(br 132
(br 89
(br 133
(k 7 12 0x5ed9e4b3b24a5797f472629183ca74bd92d3c98a473f1494969e24b4f819253fccf2fe4e49c3c95a769455ec8c5697a7689d5392b1922280c767ea327e2647faf6462b4bd938bd92ad49da7ea1843bfc32abc9b5e93f4642f51d9fd0ca38ee1a4715f8794dc953a2fc46676ff1454c8ea9dd3c5291943a9ea1cfddb210af21e4a171a1c767e1dd192862054792af43bc74a1bb6430f)
(k 9 15 0x12324681c9487a0640d0f57cb457a06839254b61e296470d21f1d12181a462433b87bb43ec57bce5e4860e2b4bd1124a9ce463b486a944f94a3b50eb538cd42f50d18eedb7a1e0ad6389d90cbc14b3b51e1b0f799f6146ed090bb4a1a0f0d4c8495024aa8c76c853a1514c912a7255255e9cc2b51d3b67e868ed90a96464ec51cfca7843a8e7f1514a20c4e9c55f4781c64588b1264a5275963fc9f2bd2a24a4d49ac957a5692386d447dc544aa3a2148796a895e891a76bf4e86956c04c626afb2a21d5517f8992757f4908ea945fa750258c9421dfe67b2c4351d44879568ee2b492a757f012a887ac4b514b1d14a27c776594381c3456cc74092aa9a0628f559084965ea1afe929d38c9c12b3b13a41e1a99099a7a0eed2925260ecf9191d275f643ced21ef304d919f69391d49de66f12743eb641c45c8d27a490d65b3d4a20f1521e2d65e81c34446a249d2f8aab42d65eed43886c844855112a6186c3c1865a274ed90c0d5ea916a27480cfe422250d24b4520292ad48696a4ec865e202274bd92925a29255acbdf64b52125a4d64b3f09d908485e69d3b50d38875544ed4852a8088297b5192cbc4852a80a4b3b8183799e751e4274ad3b6da9aa868113258a3a4bd4341e1a50c379d490bcc83b3d3a2a4b517f3b2a69933dda7121a17e6798e814e97b250fb50e7e274cf2f44ec84c7132b59784ec860f0117a638977f8794fa56469b))
(br 77
(br 129
(k 8 11 0x143484569437690186cbc86c9453c3ea434397a5c969432a238bee3628e3216b0d1029d2baaf9358089da8a264b3f1259792528d119f896a4b3f7d8296772516954511928c72d28180cbe9f1510d49549b38954bc992f5f626480a4abd4bc9d8809bd325ea8cf3a7c8c10e9521a769c6362b5474d40ea5d2d68aed21a434e280c565e3b49da8e2234f38a93159689f276bf0bd41a021325ea0cb69daa8a5501b18a8c343a932ed389fe4621a75274bd13b514064307)
(k 9 17 0x489155aa3a76c6c2d5e60fab167c8c4ec83bcc65b3cba454cf569232470733dda3cca1c8c256465d19e51c74798cf91a748f8f38399ead9faa4808838f7a1907799d65a08b5292b018e8873cc50e4650de697080cfde70719641d16cf4e90b46c8da5ccf0a59d86322c9f4c96753d9f2376c8433e3e12a45da4770fe90b3c5392a244b53893f90c1de62b72f4fd1f243078d8a30fe289dc295072029f16b1f3b87f4fd473b0fe9f8914846f27ea61fc2a4fe4acfd469914f4fd4616280cbd4f2a280cfcee1bc7f2fc928e24acfc6af308151838c1cfe10a99196a990b3e470d1f6405e62433f85875276361460ab45a9cc4908fe1d50151cfe3e46ca99465ac7d624bc7f2628f87dcfe4ab54485a8fe90d0c0fe7540642f38388da3ecb1f6858cb48637532168323685a8c41e764d52197a7ef367878a6427e86b109d4fcde32d9e812a62a4a27885396e379443aa5ccf27e4fe829d4084a944970facf58d142d87a328cf41d628089926ab1214988caa0aa4a24fc9ac2de27f1620812a87f5492da9a1b1f2884bc7c4bd3c3fd9d9e075a0962809467ea30a2a1a513a81fe867d589324353544ad44e9012d5321445d19641995532191af4978a9c5444d0e3e27f732636322a2b4bd9888367d4df650c3ac7c2d50d8fa244fa3e2fd4649c548fb3e36286771fc7da9eff27c28d1221a76ad4a33b0e24351243451bb4a29923ea183faa280a6420ceaa92884aa02fb44af4a7a360af4f51b3e46c7))
(br 101
(k 8 13 0x3b4679da910a2679f4a522a67915133af9e69da243891944b3e3aa91da2444fa1d2e1018e93a76a44799327d9188ca751d1fe465164fbb54a27c76a941c6329d2a59f210a92662a2c4b5438b122421c71a7c552222a2aa5769e56e869144aa63a48cb52369389191a65da1da456bb2709ad3cbf8a82ad7512b112eb53e87717f150ee8ca5c57c833193218d0e50443d0d3baea253ac71521bd3209f3290b3b9f6462dc87a3f0b246153a2a6b2385d3d27106874b83f9525bd0c8fa324ccb5988b72029d2d64a96d4c4b8b55393e54cd512264a311941a7499a4e2765e46676206162266a8721628e6a7d67af45892a49d320de3f93e4ecee5f9452213b5fc9d1f162245524ccbe2a49c4c9e6911e68ca1d2e28c9da6451ac43baa59e0cf549943ce5e8799e772fc97a3e939431175b87c654b0d)
(br 95
(k 8 13 0x474ed09976ad42327167a742469d8c92513a769c68621c7d244122718ea9448cf338ad66a9f0b52c4910fea507f52b3c48a66462d4294ee7f465e70d1322333f10b9fd248c8e34f8a8834041f50d489325a95d27e814ec9422299a1e4b434483f89d31a0c9ac04968b5265da4e9c60e154448e28714950dda869fc8c93b85a0c9f048d469249e0220d019d82ac34858e29d929dd4b031621067d4c84c88358899274e27d10e3f8e2918a8939f43b47d389274cad421d274c891c0522ad3d90d1f4494fa9910d4cad43e8834890ead06314331a1e4e0a1a0d0e818ca7512c7)
(br 83
(k 8 15 0x1230e2f31dab523627cafaf8732bde62628127e760555aa32893b50e25f1950d071128383dc6507878b69d23283bb444a0e2255a41dda9113350cf683abc224b61ec46d199aa243ecc641947155691b76a1e7ea9045c2d2350e3a12e52943919dc91c653a13254c8c5293b2664743768f315291a031d83c842455a28e32a184d56a90d0e0e152449cc911520ee855285148871224915acec8393b1c686548a310a3e94b218ca66464d444aa51925e2a51991d3c9192387d0c8c9358a82d4e323a883b9534790c1de70d10a2a4ee254852a2998c90b4d48d91d47c40a3a9ad0e173f11939c8cf64649910b146a9c65fe69216af4b9230fb186673f247212469f92390c74a0a430d0af53e42439533583843aa4b7041cfe7d1ce6a51262858fb4cd0b9fc144e8399450b1926292a1a10f019aad512bd)
(k 9 16 0x21a8946425cb75e93163ccc1fcb74661b2314a2a50b328a521c2dea6bd31c5496f0d4492110e39cfd0d48e32830a28a398af6160f239af6467712227c773e87d5e818e9ebd07f3b94f3fc9f8c9f4872452e4754a1527313354a1c41a444f98f1d1fe4f9194b441a674143a74638c73986343af512fb10e398a3abc8723e14c831ce8e88a465a4b5da8e84b2bc8725a11e8b190d257add7a057cce5a769c43b636879a8912469d119a2af48da46ed10e0833faa4b7075a3c45232d818610e6439d443aa414a773893b4bd0f0f2468e9519aa5a918685798430a3e1ccafa3aa491a031d0b72a68ea8c3450c5b9ac4095283969018ea744b5458c8579e4614066a1a4af5baf643071234a90d808870a521c913b92b0d12a52666c735888a1c25cfa43af42a50e3fe46c74350612b0d0914655e21c7692b55544ff0314a16aa94392215147cc679a44874aa02770c24d5129193526b235e90f2a2918687f21c3088788abe068383844a0c41a6a2549fa0d1267a1c4b946404fa2550120ca343af4a786f9388b28c837f8831073543841a02bd2547f90f354b8831339aa1d9ec713f4bd0e21c4393c5290e7f4a91580c0df6ad))))))
(br 127
(br 129
(k 8 13 0x3e922ad24a8c9252a30d11692c45233f099274fa2a29948c8c868c5909219e88788a9451486a9491264b50b12d68a488b552c96d224b4524657d6752c8492ad67a2be8b2d62242c8c92f4ee4216a9916b3b92a941b4a38c83699ca392cfc0f248d446a17a4cc84b59e94723a7a6c8c93d292ed908991da8727c26e4278a064a4aca090325bb8a8c94494d627438a4516519062429d1f5253b4b54dcec18b7f9ea325461a5044e9235192a6646bf25e9182d67691c8496a8319b381329d0dea9a4c8426e5a48c3c9172152c344f45e8da714592b19a7815262cbc4395e7b90a334508745890c35325a89ec85daa5958791c44e932af16a0de712053a5453d3ca6c54532265e25a86f28c4cabd3a550993c8991333d788485373d5a84165e6f25e51afd3a6907e27ab5438b516a2d54f4ec84f14ca964ab3)
(br 120
(k 9 16 0xa789b32cbf9296b3b091cf54e2233383848d165aa6c4ed234596acb0afa263aa79aaa44588ea2e661333d9188ea7b234d87b8c58da7a96cc63e216992957e254a92649e933236584ca4699cb44e9322469b29d533d83c848c92d988892b5312fe6626c8eb2e46c711927b1d9181171da7ccc99c6c08b4094697cf53525f1da7c8d4e053a8e361c667310ad41935538a7264b54dc8e3e0b58dd4c85a8c4d56a1368b26a7da7c8d962429accc26e4222c7d2d42046945a9e6b2383af41c4634a899a5499b160e46463132a9087d748ecce16ad073226662964ac541824a7d62a329f23a2b662c75f89aa447d47424d3e22c9320d533107d4fc8d961f4990992d55288a4c8f89724aa516b318dd4c92aa615226a7d5ead67b234dcac485358c93f4d40c3455e93a16a4ccfe7b2113253e7f1d8591d2324f63b6324a8ea222d4999e885a3a614453d3d8b583cfc314bd2b68a928cb9ec3e5627c515414fe3a969219ea6441d4e5aaf646b3)
(k 9 14 0x26e569711d3b65647cbf99cc476828dda80d3d36202995f90d40449d194cbb5972309d8c84c93aed918792a2809da474f2992d48e9daa927656b306a888be4145ac9424ca34dcc63e314ad12e568a89db314d8246a7254498c4d912a30be4dc8df616b2547444876ad5362d52651cc4495128c892d6c90bb5372365828c62a465a9096b31062c96929aa43235fc6c7689d858915b90d15148a632d3b5524650b122a9569251232d14b2125e9d25ea9628a34cc5ea1a90c8c8e93388a628c91d49499cc5195e95186d6d4e26286aa492a6280a42c501ecb89be3b4f9f93f0de43cf43d92e27a92a64de3b47943d3e430b11910e4c9013b6770b28a4192aad9daa93d8a8bb4768eda8aa4929da20292d4476c84dec597cad664c427c8b9e93b46e6227b3b5994f29f3d91c84598a8cf6470d13a4c4a5498c542c4596741d464627c3494a6f59cad970f21a24263afc528a9c8451b1e62cb18e928a9cc6431f8d84594c9b2fc98b2e162fc5f90d21d9753032d52995288724254a6465ad66293141a2a1e42e4a4b63a8690b2dc4ab1445a96424351d12152bb552839585ba54a90c762952992025aa4b1f24a8e9252d63e9b29c9a925638a29da9990afe46f7)))
(br 87
(br 131
(k 8 14 0x12b43486c0c36883999222b49520c86a8276ace1f2d1034ae7a9aa5af113656a06599033e84dc0c5450f38a02b34c9352cc48c354e40dda20c809070399c54464539418ca22a999966798b716e62c065610b5e894af4fb3521f2b7892b2663b66a95aa4a48ed9aa56b38a826cb3a793d2f54f0b46ca394ea0bce4245521277192da80d048a8952b49d889112eccc4d62a0ad30cd6322644d9f642166870faab88d3c246522a455cb455523298884d944798abb607451e6868a73ce4242cf327c7690b4cacc4c9da1e65153aa62b1d)
(k 9 14 0x56a462a67890d754a8b0a581c94254bd0dead12b01153058791929485a3292cfc22d5b158194112b257bd14454cf7bc74a783ce9f0b6792b2368590b95b3dee15245c2c8594f49449a64cf7bcae2a53c50525a28889b69f3f12113248da64a06db3c968a1326d0a2325514c864da5219dcbc4884592d6936bce9f1581a6c8293f5ea1a203433ce42295ee4850f46c4767e3ce9f0b78864c349990d79aa62aa722a23620e1679c561a26453e8a9d15192a1a9106d4e89b4c9254886d2562464a5d3de8a5144ec844ede6162545329b979b412637b142b8be37a6e5e91a7c54768d641921465251da4b24a868ed436432736a9606bf20290a4e092bce9e38a226d04ed254cd3ddb210a78e850e4295a649fa9e8a0f64585ec652924d14a28958ec869ef185941444132bd102504f2ada2bc4a294562882a652513b4193c043b4325db45476420f72125229c9590bc69e4054f0a79ed3b2595c2c9e9294769e3164a29f1923aa986838a32a728b2590bce1e1844062b6943c4c93d27a8b152ed52c844b4a9b494f4961e10d4ca9643270ad2967a40656405151372122a90a336b4c9192032ba08952943c93e9913224f414a52f37a764a4045f9372522290d0dda1db1127a4e9dabbc844ad0238c544588b4ac644c899274e24bced42d1540941444f325a7d1606b3))
(br 82
(br 129
(k 8 13 0x87232fb0a9202b5439257994f21a5f4cacc90945486023b499a88b5274a0977859214090b59a664abf1da9e89148480c3c5b98a7d2d492a1a90bb4ee27a76c8427d6b2511516b3f2f93f2b22a9086d1db2122a90ad4be435150fb2122ab54fd3d365140fe9f2143c2a61a92a42ed24a80ad42f91543caa5493d435324f5015a9250e3151532176a1c3c8e29f59876c34a893578c648c93343cb59ec560e16958c549e840c54c5ae9234ec849aa4af115d8aa4a119405031529eb4a4659c867a5443fc861a990a4ad2b15462a2749b21642ed21a27a71908589dc2ccaa871fc8a93e59a6e4a0ee5513a6b80ad57f3b)
(br 120
(k 7 9 0x11540479a564acb387859c548a9f6175d091a1e8b26566ad11f80a0e4ad21167494953a4ac4ad670f12b8ac2eba2328aacd5b3b0a19e70f09929e9f0b5988fc549f89b29e4642d67019a887a17432464fe1699a862fc9ba7c06421564c99f0b045944ab3b94328b2567c06571d)
(k 9 15 0x46432a333f46c8390b1fd7e3b5367917f2719653ccf4da1679879c760e4bd3f1fc0fe794db3d2786a2c9da46236938389348c4387126c38b2d9f357d92741c3c96a16b3d8391b4c5277dcd44da330d79a7c32de62223b59e79a6e0e49c1e53e45c74388650ce714d88e93b1f41cac3693a62cfdf6a91252d676938bf13243cfe1633c4399f2b080ad67a264ed67cee0e0b496b3133cac26a85a1d6b3f0a33790f277d8678a72d60f3b29f2324286cbc4f4cf45a4a5a9f73f13e17c408e26fa786f27df72779acc15d90a565608790ced661964a9454944ead4ed59cac9d89db2cb39e8b376c843f96e276cb2ce4f0d8093320cb313b8acac4ac8348c95acea30d0cf13d53c6e3b21838b30a79c8cb29ea28ec34495662169ec74288459fe7a8cced4e24e9dd4454a2c494ee8ca75972179c3c5aa2223e9b1e6a718afb8a879a9d1f19efb8e93513f4d997150cf7d91f9fc75524748784aa463b012764d93b62838a6c7d9da8313267b2d53159584ad174524f2513b62a22255314ac53cf245c961642c1f54e65a3e92cec4eca965845ced072b8ad744d98a0e33b5389b27679b2d1624e9db2d533d12795a2227aa78789b29ccb2fe16ed2024f5961970ba78cb17e67c2d0195c7642504a0aa42d6561463bad63f5115229c67bb4db3917e4d8a909b32d16769e59f211964f4cf798bf32d462a467a2d07152164884c9da9b32d5232cb70bf76c2e431d12b3b97e1dd1f2fc95916cf65c9e1af7)))
(br 77
(k 9 15 0x5ea5a2b52d889db1b13f8589fd4d0516a76c1c2d45a99e569fbec2466a83c6cf34f82b65ef30ed5f99e9fc2c2b6569fbec4f8714fdf64fe16b55988f92d1f4ad9f8c91c4a38dbed8e42c216932cd6b0725a29d5af316aa28fe16a713ce7e4b51b4fcda20d5afb54c5426495132c713e63ada7d2b4bd8f89f8b5ad6c71f8292b2ccf3121a7c8c4f53e7d1929592390a643ce6a48d7a2f642a71669a992498c94d4938d890cf44a68a2a66abd91ad60e2a49916b3d12a7d16a1033f5984ccfd4f2d656ad0a2d3d164848dc7c1fd033f5385f0bf234c96abd85bc45aa5616a7d2b58e90897aa49da369f1f63b4b528e36c71da3b5064bd3549cae2a2d476891569235ab1c5754e4552d7d91f5aaa6222ba76c842b53d3799ea985bdc33e9e28efb8d8bd204678cf639e463867c06569109186ce52d0de5067e3ed238893f85837c2c525f71167aa48d8a7cfccf85a4617f0b33e57217b90719ea7c2ca7c8cf308d9e63cd2b7da458a4ca7c679da243070f3014c9017dacc4c9237ba0229f237db1c3ce9e5847ba0a85cc5214c8f741d05539da0e33529c45828a7ccf1fce3497daa62a27cc71214c94ea94448da3e33d1f95c14798bd31e3e33e564d4acad33f09da7c86470125619f2b037cf6d73f4c8a1cfd4e33c37aa4264bebd2cc4fde68ba7c2de31d)
(k 9 14 0x12e6796e19f0b78844480bee2ac51ee9d88dbec919e6f762cd53e2167bd3c4593e3dca1c3cee43d0b3de9ecb0c580829d3e16bf202256172b11b24679a2d4f0790853e16f70e28596f21868ed13276c1c839ee41dda8309f17ccf4ad497bbec2648b7894f7b9157db2c90916217059f9074162a1133f7882b692a7944f17ba9d523dca920a3de02c52027b822ab5e31f101569051338aa430162afc27d8a548c54eb2c0bf5f8d8629ccafa8e5f18a2de02275974f8abed8e11151d0b9fc0c86a4af7125629034abb481a1f011016392a1e696880ad55b313bc7c40d3a22a5f549012464fd490bf3579c553e5753540d5a3dc4a67e91c0d2afb13a13538bed0523a4ec053e22b254061a0a38abec7da4701639012a3251f72381afc7d8319e6fb4f88ac048abde56274f30f345c5453e3a33ddaf790892c848f845a7c5fa797e4ebec888fa8e9da16b154ec058e2d4ed48c4fac227e5627d7f1586b2e4e91))))))
(br 128
(br 132
(br 89
(br 77
(k 8 11 0x90a76a1c1c41d5e67883cec83d2d7f1724256521bf8a59e52128c5155a3e87d5eac4ee247731f70d22a28cb5b6a3419c6f79a757e2d52183cfc495e681886a645466a2f486d06de494a32d67ef3ad838a5c872bca4a422257a929bc589de8613b21242fd10e648874cad60e15192dfca589d2db0d9fafc589ddf72f1299f87eca6a65265e4ed432625ed2c5ecfe1641ca48b533c9986cbc134c6264bd3385898cbd3b85ea4ab1125124fa1037b25f634fc9a9937a8e471f)
(br 67
(k 7 12 0x43e6a47e174b0632366a8c8fb7ecbc43d079a8ad8587d1db2143e333b25e8fa0e2b61f4309fcbcc78c87d2b4c717aa4ad64e3fc97a3e87d0c3fd2f7da772786890a1f434644ed3f90c2dda2531f43ca0c9c2fb41ad9277dcbc4688ca64952f4b5409da64cedfa411079aa168c87741d4342dda1da7fa64c117e8cb251a43c65c5c3d94f1f7e8790aa3cce4264aa3cb2c40ad55b45)
(k 9 16 0x4d49795385846a4f491473f91a649f8a34bea62432354d2e24251c8d5337af4469464a92e28d275fcec67a3e06f85d9d259f90b41e1e0b1264957ec8c79962518b11fa8ca8e3e3ce5e6f146cfb18a325c4b8a341cef0f0ce1ec9951b3c41e6a163077e8fd27eb3a8c2aac4b3a3f218ca7e7609d2b490a64f2588992b519519bc2d521132a3b0a7c4b91d4ed3e37c7c9793e3c89d2d47b27cc15186f24c9d27d6277939270df2f2425864e18c9727c25e5e519bd7b231679fc2c28e3241d2e1ac634fcedfe7d11d9f8fd12aa78b99e4bc8bc7c4fd2f79a46bf26a7eb3ec6147232a70b7f95352d4313e5fa1e4559e495e64348925e8e9fb192b481afd325b9394147c58c3c7f92aa708b2b8ee28e2acf11a4e9fa12a8d78a3a3f60e9f0418ee5511d1d3b451ab6321ee162651d9386b10a831ed1abf9da94679fe4f844a948d2665e33c878de9d2649f3c885a6493a148d13e770855e837a653a3044ee3e879239386f97a7e993ec64318a531c7e0c77e91a3f978869fa4e94a77879fe23a7ead4a567a254628697a74678ce3793e7d0997e94b4fc1c5054a43d3a20e854f9dc3f47d378fd5290d3f54689588859fa9923264a9c24f433ee3283a7d2a1fb4b11a4f9213f53a49d513f52a4124e97bed7e7309da188c9fa999791914a4e91b072b4f20f2ad1e6132bd2dea7a18909fb23b3c643191d21e9098e862434348d3b8c9215151a265fb074a85292a4693b2120685d142648d9795b93bf57eaf)))
(br 95
(k 9 16 0x9fbcc465272c859e0e8d49cd61e6a513a897dccc489468389112239a75e62459f2313f4c6163044e92f7ec1e661629b11a911fa99073246ceaaa76461073588d3f63f330d7234f93348c41cc14e9da4cc2669f237e96460aba7ec7c25ef342d237e92376cc52b21127408528a527e93cc502a38584d65e9d2343795b9a89d13a7340a241cd3e4c52ac123a1cc53b599642c3fced4628d2711a8eac33b4f91d3f52aa504498d35569da255fa1024a9cc305da649026346c1e66504aabb4aaa6a2546ba0bf4204fe52e6a2ab35505fb0791813a56c1c99a95035109f1de6a4d545469234cc957e88d1ee9f35d9cae8d624683cd44e8af1cd1b334fd0355182b6852a06fa1228156cc5e7171294fd4609d2651252a8e4e293311473f859312623ee173f0d698cbde62747689aa455a7b09aa448aa6a8756837a4426b2f31a1d3a890e24d4d64547dcd55a7691f3ec449226b8e82ac749d92a966632c3dca44a8fd2754a48bcc9787f52893ab5221e4fb4da6646c7052d151a768608b34f2477327699c1c26d324899e09b91a7512235835d19e9189d3b60e81aa826e8a59ea226d67a4cbc2a2aa9848d83ccc9a88d28cf3998295377997d3c9a92f8a933576aa14719b395146448d7c516336783cecd626b2513543ccc4954b2748c21c9b928a526e3b2f7dc0c122a34494a294cf9793152d3f044d2d639a93133dfb2f7984d5e73f14a8a94f5248767cbe062944cb3d031351abce76264a33cc3cd224c9fc5888d255924bcf348cd44c93b5189997c9c13295a789126696fd0f34be7e7d8f34be9e28d2f8fa6e470d)
(br 101
(k 9 16 0x1347d9da943b937311e6cf2670711d3f45293a771fa65489314d8ff1627f3ec8c35a628787ea9443ab49b378245fab167844a0e41d5b353b51d056a9483bf50e474519ee43bf52f1f13a518fd529235392f0f0b54488726c5a9f52e1471d3b443e86232beccd238fbf54a6f16226c7e95a4da46a642d46cf40c5c5289116a9733c7ea94ca33d5a123a999f2f45c0df179199f1f4d92f33c4c8fd529949b1277f92797a1ead4584b89d9c49b2dd4b2f13b4894b0f136cf3bc34a29da0fa9d9a89b869431279aa2ef34382464ea513a7d0fd5293a895189d0e244941514fafd3b4489da4e92745d1548c91b3c99c1cfb3511f4dc356220e7d0ca3eac425d073e8cf32a4464922a523291a0e9d90a7c4e84da8d32077a79f5620fa9d10e912661f64e998a8ad15a3ba74909ee993d8ad0fa3586b3ce424383fa1d5a910fa1f5461c47d1da652b50e994b82a9f413f352a89aa8655ae9434d5417eac421d2e4da3a26dfab50a33e949163354895d4544565e7fcd50ead10f3fc9f5191f50dee45443cd65e9d449434cc1bc9f44873879171724e8587324525a18ad99a1c7b9274f8869c65ef321a3e95a7b94621a71439369952b1c21e9d09b9199ea39a87d0ee8a99e850fa9f27421acf408b53ea6d6220c7f22a679cc464de7fa1c48e167d03fc8d461bd2367a6d3219ea313e519dc519ee9b04b94e9e25c9f33cee8386f25ccf4d90726c6b19e83ac4fe7d21a9283b8de9b2dc7fa09e2ad488a72749b16e4e9ac29cfe16b1f16b2722a2d66b2f31a1c4882da44874f81fc6f3ea4498ad536b11353f6a679935a1bdd12bd)
(br 83
(k 9 14 0x20f333cc91828a75e6953dc79899a1e0e3cc4d686f74f8f30a5226864d4b1bf60e0fe5d79cbc878fd0fe4bc2c7ec8e3e25c89a1a8c06b1f66b154c5e64d491bf686f74083f54a91bcc51a5e7ea471f26a7ea46475e7070a58f88fd2cfe2453348d5e5467e7b85291291a04ad87d0d2b17143768519f52e3cc5790e7bd0d4a2751d246fd8393f4c4c14cd230ff4e92f53dfa304a59ae460d71d275e7074594341c23b3b26687233cd3e2869b06328c1c769faa514a838a1bb4fd91a644b943918f383b24ae90750e3a46452995fac14ac8424499a1a5e3248b89fa6d32815189b2dcfd1367ec7c4c993434a87ba87171225a9924d9fa3de872f7993f2543cc632652e296f35289921d132f7dc3491a0e4bd438e8f314643cce2a3ccfb27e1f7198aa0e8122a83bfc4e8fd46642234349947fa7f19086cfca29b518359447b4a87da869b7bc8d321f42da6c4646539a541ce5e79897bec4d93b4391bdc7d89ad0cfb99a1d122320e643bf4ca991064650e9d1ee43a243f4ca26b3350d0e57a549a9433cca38596e0ab59484a38c9f582bd)
(k 9 14 0x4365f030795198ea50bd3ea6286a5c48a1a24697a457a4bd8ecf21a2c66a5b90d31c37962bd91903132c752d0c123454554a6792314b1d4a87f20c9b1369514a4a53b48936778684dc8d0f10e4bccca322a21cd61467ba344591a16915e8873fc495129894a21c918a9ac51c2ca78ff418bd33c994dc8d8f1f1353f95e1ade6918af20d2315e3fbcd022451d0ba79d152a2671510f355e9452865159eb11454d4ee26c9a9dcfa0792369e5ad148ed244393215e9b0ca7f4088746d44d72f81c1c1e66a8690d2f53224693a5f0d206950875191d49c9fcd523a19e65bb1c9792f47cb7a087746af52249492a3b430df4f0832acf3489330d0f3488a2a82953dd32c7528a1a9f1d4d51506fa78f326ab128e4e4d49ac550e7fb1c4d4b748af491881946919fe4e17b2716a2aa1e5e297277fc35124bc21e5f03246c710e4d92f48af59efb)))))
(br 127
(br 120
(k 8 13 0x246999ad052668712b3590ec926295a46cb2664ce0e98afc4da0e13fa7a0f3348d4e41d315f91923e4ce62bf0a62324da64e62332f11b0731a9c76a0a516325152564b16569514620ea726abf9989b29c4cb2e462a28ca6505232bf24687b2c8c92564b16569f09b9593348d0b8f83e92b48dda9b628a54c50b18b335f82d4ad266632b09b51c8d96c723e1f6324e483cf5326293f25e8fa0f332724d60f2311d97a0f2b0fac12a6546668584acd75141ca391a654e1a4991331541c519221f5624f51d4cc8d96bd11d41e7e14658c645ac7d251da65c86762c53d4849fa429916a4caf646133450954cd448c919a291931643630992c4792b93e4f48d37885cf5053d9514860f3f0ed9e962828952648718b0592c3e56b3)
(k 9 17 0x91a6c1e536990ed435325a84ccac4eccd4a47646bf2569894f2d486a3a9991b2c93a7e59e462ba792744db244749d938ed5ae7e9995acc5ba1642e8a4e92f13a9962860a545ea8d2317a45a47212661125118cbd21d05b4882cce62918bd2550560cad4e099568bd2651323242272993c8ed6093d2bf2115f46c14f60c5a2876c66735327a768b53b50e5e93d12aed4cd465f2b5989d0c74ca4c9da8c505450f351958a79dacc163395e83cd750d485332365c3c16790cc61a5e8872fc86a9c6293548aa29c951132c590a0c32d0e49c91224c18289b4ca4c29e1e4d63e29c266622654b212d61a2d32113ec162d4e5624a9ccad211364858a991362dc5ac749cc7d4ebd91bdc589924c967b19492c44397e99136c98685396a2d52227443bdd3263089266a68b5e892b244e8f2992443ea8d3e22cb52329398a990993ca7c2351264a9d6613ac726b0720ec520e53c9ac1d3e2dcc51831f26b075ea9c988c50f244cd53e09d4cb158ebf99886a2c5f94e294911f4c565a7c484bfabacc59d7e22d96628a70f245b2cbf8689b146cb091a0afd8e4949dd745fa7a9783ec649b51d0566990c54d92f28d4e1468d2d5662c458a241aea299658a32c632bd91893c3491a7e414cb28e4eb317e092a253aa3319274cd0e16665ac491afc4da8d322329d24499a7ea9a660ac71225253d4c8b1415124d53f8caf5f715))
(br 87
(br 89
(k 9 14 0x1324a91ac113a45ced60c3c48e060d28d295921da46d647d60c848c91a23495a1e2947d90c65324346d0822a8b23497e264533ca35931522e42c4ac8c92cac5fc5eae4155726b431db078782657a76a54ae9da2cf5d454d28d09b91a2a7d2948b9da464bf4ca7642f127a3b6423b6320fa76a358220e95a1d924848d0a53265690a473d4cbf4255824ac256a1cfd2b23788c927a9924645e56369e62a1a47914ac90cf4da1699908c117ec9265fb1d092a42f1838f120ea1c8427a79b3ce62e0957e894cfd177890f1db3f90d0c4648bca52178c1e1608d4c993171322ae4fc5d92fd2d60e695484a7ab92525299838952948d4e446a7e2ef115a6088d64837a351942d3206f4ca1c5755b4c98a799c8631329522e839e5054f8a510b3f5029907d4c91ac939c3e5615a790bf46b245ae56a1943276b5cad3e50d2b4be729981d144649d2fe8a4648ecacbf9095d28a92aba82a745750595c861e17f2322e82cae2a12f9ca43192432b2fdfa294994ac117629e657153f492917529153f532bf64892921574873ea341e6ba1b60a950fd9e9238c9174744ac16565fa658327)
(k 9 16 0x10345445e8af70f2f114f4884365681a2e917b87906d3cd3c819ac4cc362a48c4094f5e9f491d0de29b28a04748d160626a7d08e998a876c0d171f4819ac256074578c1c255ee244c923ac12391d4cd251e290a3aa29826115d78a428a8f72568a8db387921c48cd63cc8430852b251af714a295e260a569e4fd230973c88ba5d2324a8bc552264cac91a42484f222e1e606970798187979c54788957e8792de4323488f1454fd11b2164d3d360d64868b1905ebc4fd12b0329f2194a4440cd64ab0445de2476421218ed448e9db59514b4ab290d3e067913e81a42c983b141cc833cd4a0c72b8a883838a520efd4567650e0a20f3348cd618c5a686f348dee3cd4313264cae1a0f38aa468387bc8d333cd4a910f34ad0e52b0448dee48cf30368fcd643cad4ac9459191333ce2a838f13f43f521a1bde469921e7b932c15e94514a91bdc83902529332124611b0748d32fd0a541e8641de61a49991bc44757a52835c8d32c14aa9c2ce591e6266919e69d64b162a314f37893348c628c58591541e66304b111a9123a1acd29991c85160ed7892b48dfa592564764629523305fa78b152a3f48b9320db3b648c92664679c561a434488b127495a6491909fb23121514d6245063f4909fa6b3144cc34da3b4611fa994aa9448a3225e799bc5695962a2cf21bc8b648fd1ad0d4cc5411641d3c25491a7d748edceaa2548b6287ea649135b04466a23162a4ed3f133238e8589228b3b499a2c1e06bf))
(br 82
(br 147
(k 9 12 0x10318f1f1ee40e72fb0b731c8b7dc547b8d22d30f3c88ca7c90c3d823dd21242fd64941494f38f8ac886ce5ee9129222d321ee43a2d92fd0f27bc54818fd4ab05f6c525621e2e4345f0a38bc3cee3cd150c59097c86a430f112cf4590d22e9d247211621f4f24d5174493b45d93152b246562465120fab121ca364bf53e2323c912870a3878a34fc5c2329d1e53ef325e3c9461c6429963b2c299464547e9de1a28c959ee26582fd4a8fb2247db244963e3258a7d85386c5467a2efd4f8a0a647912651a7428d3b2521a7686b4e9238ad458e2a24e9826b1695a9fb0d22e24d826487f4cb147e9825164afb81afc8685f1629f132bf0818b8a34cc3d3a2252b1333d2fc57e724f4a8c3532545930f5a88e88c97cbf81a65170da5a8994ec964227b190e23e95a7913e8b90e27d1f79a2427cbf8b8fb4393d79b2428d0fa884ec66421f4ad3c8595fa662a10ec9224990be67cec6491223f194ac3dafd3216b1f33e766704fced1228cbf4ca74378589dc4c97e1e67a2dfab3)
(br 157
(br 89
(k 9 13 0xa2a729d102a889942899204f24ec84324ee4847726cbe4f8896788ea257eb5058cadda102ed908a2c6453897c6458ce4ef173b53a264869519eb256b0f0895a85fad420eb54f97e434388d6b553b251a0995fd048d23a45e7ac919e17d0e4f9e41e53e0ce895fad5360bf92a744293a1acf27d10781a1f3d09936ab63211a45b245f9e58b1516a2d50e2d4ce25485ac52147cbe12b8bcd458bb446917569da878787927e494f28d1923cc7428d129d4f869264b52568aa6a7912a5191215d154d4f28d0954c8f31d09b4ca32ed6792522e5a9331d0d23c89aad5124ca7442d328cbb57ef11411da1dc5721c9f8bc65622064f85890f2b87d043388719e3e878676784ea345b4fc5c97a1e22ea499c8767ad512254504a25a92b17e1e1442fad63e8712a22cae464ce4650e22c875ab3d3240ca0843d04438ef7d19e2e3f0ee438b516a870d643a9ea22d51733c7c4ad0e2c48745c3c4f4e244a7d92fd)
(k 9 16 0x3cce4c90c99089b31672f70b17b87ba0d1264bf410f2b9c8cb9083cd7f3f11231532132c53ccae2a29c95d45fa136629fa9921e3f65f397b83f937151363fbc44dbdc4550f3c89b9081de5e87a0d0e132837bb14438a367877878c510f1f43c4da6a7eb3deecb13a106fd1070f4384b1063f7ba9c166d22658a136730ab8fcc54ea0ca37888328deebf8ba048a9e241c3dd0687cad8a21b2f10d97bf50f0d62c8691441acd2650b3196092b64c844ad92f7539214344352162bdc4e4192c597c85ee5f1368c9ee45dfacf12390c3d968b03162ec17b8ed182a70c54c8c564bde4224b2b0f2ed11d5163e1ee87a3f4595ab4147178e92b76afde21a5190c2991ee2648fc6582a77ea547b98212a90b063212af13f44ec84f7648954353d1e6324c19ec54465824493348c8764bf44658213b2364c846091250d92f7538c92d49b0a68d0d68fc6464b143258a3ce3af1246518b579bdd7e2c48913ac91163e9e4518a390c3c8c91248ca364bf5969f2ce2f99e3b94f3c53606d22cd71524af18388d21e4f9dc17d2a1fc9f35c1c3b4f207f2f079a7c85924ca6d8a4ac8326c90bb4546422662b0d0fe265363b49941b147886d27e2a27a8698436a64eda894f264b518a4dc95ee55d21135aba8aa8c1c31533154e89918aed609ad7f03))
(br 142
(k 9 14 0x315eec70cb2140c7e8fd116cb29e4217f173ee07491493b8775f916c11333b57e59bc42cd463cd7e3f45fc0d831908b8a8f740cfb22a434fb819fd0b5f8fb45c81a2af36289f254485164ab158250c3bcac8bc7c4963ebf07327e2eb3789e418e9b5a88bacc5fad6062a3170fe8b0a340e2e79a7c45d36c70b4c5d36b38a863cfd33098a161ce671740d7e17f3f598bf42c9b95da5e22aca1a83030ca2accf5acd42ce3e2fe5633c5a916f397d24a08bf4ac136b3a8cbe93177ea244584a936bf2a2459bc26cd6989031cc9b2ea7c5f859d448b37c2c599ee60814ef14a9670b14e65ccc5f96703a884ac0e4a3eca72cd164b8bb2426cc54598e19e518f29b598a31233ed8ebf0cf45982957e87928cbf17ec717eb30cf8b81e536cf95a55e21e7170fb629fb2b7b837d3cc52cc20c6b102369bc67a7afc3ed8a4bd664f497bed7e5f27a51a6e0619e3f50b2facccb26691a1631c952cdfabf10348cbec514f2fd462cc8b67a6e4299)
(k 8 15 0x5fa64c90bf85bb48691722ead22f0d488a8b2486b2c4c95164acd6a32442d3264cf50d90827c959ea9d830f0ad638a0a7a9ac3e563244896b6d2b429d823256b3d8b9173048b9a4c91238bcf64245d2f484b586bdc264b54d96e62899132b55988932444966b59a8b5888730bf3993662d4ca9ace2e18f110bf62c5e660b795c4448cd4a98f745c5df647c5998e4d4c586cbc236be628c99a85fd8c9ed6c408da266b7512c74fbec5de7150c98b8a8ac67bc5cf35391f45d0f59845cdac906d7ba9c36946b32feda13685885d4cda217454aa655a42c28d21254bf4cc5ddaf11ee3dc799968b48982117211e2c7348f34ac2896a25685a46b55fb1c4ad7f0d0fbb1885a4697ad6a2878512d46f43ccf45acd124ac959eea721a3dcc195a548b10b2a3235fb1c3ed6aa090f858c591acd32fd))))
(br 77
(br 142
(k 9 13 0x41ca785f224c997864cbca3378fb0de7da2444b257e9d1461925bda65e224995fad44b8fb6793a2dc792469906f48d7a81a256af712641d6e14e9534841d6ec53c92b2462d60e59c0d9227e4fd4318f4f918bf59a8c7bb3d33210a73ed5a3dc7dc158a0c58ba048b27cf20deb33ecb70b349ad43ce0a358b55991f53df6bd448b51f66d257210795991f5192b7da0481a4c2cd9e53d1f23eb3519f7234c83cad48f9f645c90a2d8a9d1f61f64be3e8151a6593150fb40d6e314d247ca717c6f2dc22ca725efb4a8fb7baf4498f75ead51220663a421033ee5e51c5d029d64859a469529648e9e2ce5ebf246f722e31c955f966a312159b3d32fd27e3cd0329f2335879a065e9bc9f33cfa3cc4fe9f0b14f90c8c408695e8914a92f55e7a1932f3b99f2b9893117a63c8c3c9322554f3f33e8631cbd0f2204c9539dc4c5158b98ea3132cf8f84f99e5fd5c6797f17095132792f8793b8f34ad7f3f0ee0f2996786f0de9951c7d66f1)
(k 9 16 0x85bb4bd246992d45ea1a76a448b8a70c797a0a990bdb1a7e2f4b346a22b512f41532192b35ac1c59889264c92c48f8de67c144c992bfb1c5e560da489165b8ce63d7c338bdb1c7c8297e51c5c6385992689264c95a9054892526ab59935151cfdf645c17f518b883a9f2f45d8c4c90d27cbd22d2222d933f79c543e91242d234c89516a891665fa648f9051224cc557a639350df051dabf8b956c641d0b1665e98f1f17a63c8c7696a0c797c7d0b48d332b17a41672235922d51217e434cc5ea2090d8e570709ec869f0b25e90c8c1bccf2fec71745882c549d96b82c7c265214960e4863e2fe2ef3089166409269943895a2c9929d2a5f837a6444ad51782c2e7ef10bd4492b42d234c8b316621d8e5ea246391f59a644c8912c42c656995e9071325ac7d6622485a469963956c60a75e9a425ebd5aa248f88fcad219791f8585fcad0d19c5197e4391a66a22c679c2d232c7071f62f4999182257a43533233cec72f12b8392b4345facc4cc86475745bf48b95a485172566389f8bdb4fd2568b9e70d06f2732f8686f06f40b3e2ead4892107dc552186a44b5256fd589153f463ad51222e79a7c21a913f5f633ca39d91779a0463a4c4f62e90c8d32f7))
(k 9 16 0x3fd160e33df65181e4b5839f745107359f75197882adccf207070fe5e98f1f23ea7bee2a0ef0b10b6397b1f788b51f6b77b82dc359be56838691e4ee9d105116798a88f9f7151f63ee0679d15eead1f69f6289f0c14abf422c85a865bcfd2af116e3489f4cc8427e3e9192f7d840d8d232c691ade56f75389abc42f5faa3099459074ec842dc7e96f31132c5958f3132c52de5e146bd31e3e67bdd9619e7da2d032067896a3ecf29f07da2cc78a9e210d3eea2ad819fc117314fde2436070b04cc8cf37b8932b49927e062b48b2662ac50ab1f6994592a246994fbf57e24d032630f17a7b9336395350ca31e6f73bc7c4351751a464753f48e062043fda41ad7a63d662afb20687905105609653e24d433ce3e0c13b8772fa7440d2e5662aad1437b88ba46f741672415329f7db141e49d9a9352164ed758e13e792c43ba8e2e28d7a8689d28c4f8ee44ac5fa09922d5a22c9d44a56bd03cd5a8728ea247d2f4eb1c275124c8fb1f50d3ca7e2a16a4f93a7105fa785f25c9f959f44f9321fc8b27e46679943b54f919de4225c4352e43662770b725d7b1f094ad449a661a454975e97c5eb3deecb21a4ea464ac51c5c91c850d7b8a30992b58a7da2c469338f8a37d89962a7c8e95a1bc6b4eb1c959f6266470d8a84e95651a543ee924ca7c7d90b3ed2656d154c6664a49991a2dfa117731164e84ea2c99609ac27c999184ca7d82c52470d2d6868a3918a4c7582fb81afe4e91))))))
(br 101
(br 132
(br 134
(k 9 16 0x1c441e768710e21d5a1ee8714a43ab4e34313b7f8cf23e22a877f8a34853e67d84ca0f2a5166875693b48c52d0d7f2710258cb3308ff49cb638a4222b3b23e76d0ccf1666f1464aa9ce61ff513b4ad966c7166a32865b43c641e6461ef2fa192f22a91bfea618f1525e7fc8d4648c90ced9e9b0b3439273e8a34d8990995989925ce2871ee49d071ee774b9f49792f3ba6d6a2cc7320e4ba6d2a2628a9448a8879ddee711667b9854ac90e2194979c62a28c195332f598a5cbe0e1dc4bd267167853acc4eea3074a87708b308a340867cbe4265242978931ddee71098ced0f3ba554a1471f23e4c47197c549793b7f88b9be3ea541c5193b9083bcedeecf4daa467932498cf264933892a1dc4fafc639465ac543f4eeb31facf276a596e4ed4b7ec1cfa27c3f94b4edfb070639472f47cc631ce2465077eacc97851a0676cf438a9cbd1f0a31dca32309f0fe5acbcef072464bd213dcfd9db3d361ee879dcbf1164dc5c97a1ccf11f45e863dd0f214fd2a6768319e518b763871195521c47d5ad2487a5e3ce9622c773f4419170f9dc1d4ab10ad87a4e0ed93a7c1dc9b7985bd4c9d89b3a9ddee4ed5376cbc9da860ef3b79c3c7ec7d2e50d2747456e7643d17a1a0c7e8bf2b6871f24e49eb656877388fd4ad44a1a4eed5291b45c54ca39dc7c9d8a3a5aa62a49b79cbc1fc9f3291f5697f278a86f1fc971513f6c69d8fd7fa4f6121e2770fa8927769dc9d87f939fead16f7f8a1932ed97825652fd8fa6c4d92a3fafe464d44f9fe879628fd04b1a932f0fdb184fd8c77a8cec7e92613b308ef510c23bbb6460e35179d2e0e91)
(br 140
(k 9 15 0xfd3b4ad29e2b52d3f63f592bea78fd8f822e7643a94b37fac49684aac459a65db2f12a4e8b356c143c63e49c4c4de33c7ecc5031f1124ed2759a62ff829330b333e0b5122b3110e2cc9b37ac4f197af43ec97a0b1f4092f7893328c4a912fb24743588ed1da448ed389541a51238a7491a2aa908756bc447e2a918ad3b54ab16385684e9fb3bac8ad4b5622c4639fa8182c7cac8ff58c9c1dd62518ad274ed63cbd674912a4e92f28d522f443eb297a75e22675f14f99a5e83966870a308322cd23990ec77fcec5693acf1f68393397af45e99f0f58cd4255da20f3356ced97887266ed3257e136a90b39da8633e6681828678ad37c14998a52ce8250512295234abf48392d5554a4ed66ed58c5c99a7643e862a70b7f82cd0a50c83ccd1f4aac433e6612b3b8faa5fa2cc8399ea920e67966b1162955e92341cb31fe3fe464ce0e67923267071feb3116cf588ff1ff2d4c9c53a294b313a99097ac49959994a187b4d52d988ff2c72f59a55db21)
(k 9 15 0x274488febd3f40fef15ea5c7ea949392d85905549fab304daf5e32311d3f44faf52253d2e474fd528ff264f30772165ba2522bd9192f49c4b69f1f59bec9a8912763a7e9da1f72d3f63e17a7f17ab72a4a0bf6670722a4b99e2c48abc4678878aa469210b3792e42d0f495989b286f78b878a5ca510b3e94a50d0b43acc3c6762a6671525e2654978c8d8e12e67a2a9124e2968648d538f848a5c93acca5aab1c0c6894895267cd5f62a454c5c26de63c45ba457a4bd1f548a959d260ead1338b98e14a5ab1dfa2d4fd0fda9c157a48d0b0f1416165b9053c536bd0b35892396a0afd4a851aa6c7166244f163d745a88aa6de22249b82af463bf4fa4155345c4161654acc9696a7b885a449b21de20c2992a60ac75687d0a78691cd7e957e8913f41549158d74fa0bf489535d56b1c488895889112e9512f48a269247c2b4898fc145acbea6bd29e5f8216513ba457a12e910cf589dc45afcfa24efd1225aa5ebd448a791b49ebe4bd069156cd5f62472d454fd2cc8da67171234ee1e8d8ed1e715a5cd44d57a7ec860f310b1324fa1e2894e85b96747e16a541c21c993cd4a839f64212a1e4894ebc4b120a58a4287c2c485321f49d2b5632759848a5aa507b4894f22a6513b8586393afc52a6d321e6a529eb3589f41bd2212742d7e7ba44f62644ca1d6621c7990eb12164da654aad12d274b5408c2474b506f8587f12747eb29798d0ead0f64392f31a75220f35d2b49396e4ed5385cb56210e7f2dc9b78a258e166ff10e909fc438fe918877fc2c9b166448b59a87721e1616a893f844ad536b116a25a998f3074a87b9ec54e5acf568919fea996c5b9366f1fe3ec9d9aa163f89d5b9e45b936b544a457b25)))
(br 120
(k 9 13 0x95891a9cb58fbf458cb1b1d212c72b8fc149aa5690853aa4a9af4439524acac5ab1e3f0b095918953ce6a132a096a76d8c52ced4ac8e56217633cc6294f9ec8e430717a5498e42cf79890f92885c645e92a4f9ee19f053de562d49942d8f1f4dc745260a8ea6a29263ab46497a63952c58a93b16a4ca5a7b8c9242992a4bd8dd4e6218e99272a4af646254ad3145ec8d3b0fa43dbc4cb1d66246b322a8d93b598bd91cd45148f9da62a465a1225ac444f8cf23a585a9da938dcac4c84ed2434952649333d4a8a762c860e22a265078dc8487a0e918a727d8b2b044933159da46c7020e8aa2d2d43ced1a20a43a24c910e7962ace4a23e62cac8f8a762c5490c1c1173b46e429592d22c265db1ba9cc429ced2652a8f98a47cc534c8c54d32958952c4999d848532ed2565e9bc90a1ea73484c89976cec3b4aa3b6432b43ace32ff)
(br 100
(k 8 12 0x242ff15245df6f72324c5eeed1624a9163c88b9d8b348dfe2cc8b0b322de6116f34dcc47dc9c2a890a649da1c4d8b18ca2d4a2d438a2e6222d22ff8a8958ee47cbf9392b1dd0f2fe62910b52a45f9b6a651a2aff117418a0a426545856e770f22e798a0ce49096b319dcbcee4b5214aa95ef0d24e7f91f1ee7da0f171fe7bcac52821e82ff83c858a24e9da942cdfe5297f2b0a32fcb152c5c7f91f2cc8b1fe0c2879db154b218c83b91945c3c8d9169f0e23b97e16b3b17f1752c9c22c913a94143921242a72d4969ef419dbfe1afd)
(k 9 14 0x7f90726e6227aff13153c7dfa4c49891752bf4294ff7ec1d8a0994acc43dc4aa2c82a9c38ad6629b1fe136ff8a89913b7b9e6a72d6623fe0e911326788b798f3136992d5417b8c721e7f9e667a2d2aa58682b62b0508b98bf4909f606545cec4591b19e3e1dc8b67a54678898ba8dfaa51519d89dd0429682a38a88b0c74ca964214ea314f217e88a8a99471b4dd04263538abee0aff8c85192afb1f68682fc3662f71ee23efd23ef798a6c7b8f77d87bc9c9f8b88bc650d3ec86bdd9ea521a1448ad4ca32cd4e113314356a0ad51a0b157dbfe22a910b92843936459064abdc5fbb61a3b44392a4490d4590d3b48799f1741bf63243c5b9531522ef70a97bc345b8bf85836c5632ed07d9c8cf19e955491247ca0a7643cac3b48b4ac850d8cbf407d5acad1782890a2de6444ed0be5f99f0d7b91f4d4458ed4a91f3ec843788b3b5074f9195fa3f2b1162fd6b0d7ea6e6211267c944864a98bb43ec8b4abf40fab52f8655245fca62a2fcfb3b6470d1fa19ef78687bc943f6570d888fb0e24488b4a87721c89254b65fbf632a5939312624c49dc54b376c94548525ee54cee2a838549332d2969daa68b0a39d8549332b2fea6f7988bd1229991c3495889a99663f43ca9463c55070b563a243c9fab3438989672b3ee0b1114a98a461db3108776a96424361e15b413ec4c58e4ec8759bb41166d9888b21d4b0d8a9230a998889528b348c59cae9e8b1232cc9d92b31909312ce56ed7ec65feb1))))
(br 98
(br 120
(k 9 14 0x7bc54a4a7290bf48588ba0d0f97841bf4ed102a91e64243d2d3b45989f95a3efd4a9173b44f91241c0d7f190712562e167178a85862ec9267599a87e9da3b4f6958c8979032aea2acd7f1913e5992ac992c1c3eab2528819e47ec8d154d8790873ea2e76a0d250fa1f5175e9253f65695598b340d7e255211234a90b90a6c1f6422f491bcd2a27d218b8b3a552192acc2561681a2ebf12187a4645de63cc8d2b490af616a7a29172fc4a6065f22a94a6a8b9c49a8ed27aa99689ad3c9abb65245cbd8ca5440cfe40d2325095a2e952425e8bd4aa465226a8ba544853553a4a4d4f348e2e818c9354848ba0492acc45a2ebd07d948bd8ca54f22547945ced10ea754d160eaf10e3b45f4a8812257e8785f92b2b485fa3cc7ba4279c3c7994e8bc2c79a664854efd8f8548ed4acac64adb350ed3252a192871fd7f171927ec860e17f1b14f4ac8c2569e5fc2c548a97991729cf38281bca6339e71727e8da9e1624648952a77ec7c7688b2da5e8c996c5ced4a89aa42c992879a471921690a444aa42c919279a46a953c1d373118e5e8bd378bf26c44a7c46b1cbd3e8318e691cac60a469f246bd5389187d9da0a7b5993d0917b92a267154c4b343a9d5209f29907331064c5233dd4f2b2cd921254d53e2572559a243190e2444f623334a92527a9590892c8566c927a9a839ccc952369587399a1d4ea983859d24529364e8f2830ce1ed3a5153d3c8b360a544e94a243034ad3683860cad035f89e8799097f3b21d67251219f85ed4e362f459bf49aa8aa91fac19585153540af646a720e31e164c439a96562564648c5f8839852b3b59891b1cf21367921ca9a553d54bb632ff)
(br 96
(k 8 14 0xfd4f882a749f7d88382f8df03255f624d7e9d1164aa9c82a0e7da7e3a9120640df64450776890a2f2d3ec5489990c1c4388309f47e76a79089f5f88793f3b5845857595a2f1f3cd2b197ea945397e4760a1452ca54164f34aacc164f34aafc2062e548593cd2aa77e8a948481966156499c4a7549053f52b29090a9c818598ba55fb1983abc446924443f642994f90554848532a4bf56627c7eacca94443f5332183896a54a9455f62fd0f40c8ec145f9664ad4f2642cd331f4a859a472b53bf632ff)
(br 100
(k 9 16 0x90a7c10f1553aa4b33dc295234ea0f031ee3de067fbec5988ec0cb37d9034b60eed0997f94a136952647ba0614f3b36a96423fc90abc22e421ee79cc52136a962a1367fcc483a224ac0c7f843916b33fe630f0a77f95e3ec8352bdc40d16106a52069b4c8b3768ff4754f2154907099919f62fc5fcc5e715094abcd64a92520c25f4f91a2a9b41e424557f0312a2764396f2f1bcff22ea0abd06242838f8993cc8b932832557e106a5455f647479cc406d98da54195a87210a64c6a679c554ef748c342be2e1feb39792b29295acd0e3fc599063fd4ea59091740c29506a4acc7f92352c857e2fc91a9c7baa420ca752c848a93b52c5c485fe08730d45114854ab38f891088a2ca95296624427d4a5989f48d257e45def1d7d88ed04a0a3b1717f0324659a664bd618ec860e20e1ac8753a4429d221662ecbc873de8220c91a9e42a5088d24715289c887a4becbf48c9c10ea52454e25a20def414cbfe1afd)
(k 9 14 0x13b52848bfc3b50e37a94af418ff1314c92376d0c768a5818a548d2b4f4d8a52bd0540c21c4ad3d32ff23a7f95eed598f71950520b314744c491a4656ff5389da9498c1411b53a6e6252bf44c9314553341931538872566f29d66ff8f8ff0ff2bcab7ea548290526e3a579057fa9e0e1ee81d3c7bc5c256067bbb47ea9c82a2e3f51d0f7a093382bfd4f1f0a799a1e12d7695e9581c1c15f4bcbf0346d2a27c4fa44a57b84ce7a5260b157fbee222bcff0fd4d8fd3ecff2fa1c7fc1426ced4087ec74455f6ff828fb20a7f8ff7dc544d8a559bf50e0997f85f7e89b2cddaa590d243b5234adfe2bc76bfcf223e57a62fd076c86567dbfd0e0fd98a6caf2067dbfe0a8308eabc7ea428dbfe0a5147ecc487887cf4ed8dbfd0ea71fe12f5994eff87857c46061ff0d14a7fbb64211f98a6c51d313391647e36a523646dda53bfc91a0e5994eaf7ea5632a9))))
(br 125
(br 132
(br 86
(k 9 15 0x1848116c38ad430887a9af4aa8a5282875f9237b826d02b3828a54a90512a9b11f598ff41a1ea6c70e24a89b21e4b0318e3f927528c712a7f4d8f745449ca449a835143c341bd661fcb30fecf4d92f4c5111194c555af8712aaa79992f28c7fa3ec7419551fcb583a2483a4e0e2b51fe88b1e3e97acc16b1538b3d0ea925e9392520c43cd5464b495267352ba33ea619e87a8c960626c4b90f3312ea35e8a510622ce279106a3868a320c33d3a7d12e495e6a50f24d53126b252aa1d8eb117a4c67e2fe0610e8310f5186871093949630d06321cb741b1c4bea25baf4858b121ece53d2326b310873fc36a221a5320686a0d6e954b843aa4a7096a1d524bd7a8305bcb482a0d7a12b2d638b59acc40e241a1e7e15643a548f9fe43a0d8e10e3f8875fa548381d544383b8fea896e6321d2a2ac8753894cbcff25e8741c34939fe439271114aa1e062ac358c641a1d8e2dc875ec95122547710e8b1434192aaa87ba2a8792c0c9aa1a21d2a3cc35a1e4ac75287b90ea92aa63898cbd7a8310e20a79a1c9b63841a1c799069b5ec959e91)
(br 89
(k 9 14 0x2232f21617b2fa8c8c5165e1d65a1832d7ec7c4f97f27292858c70839f90b49e929aa8d1a2d57a2a71f2932726aa4cbdfa22a992c44fd8e4fd470b17aaea93274d458bf4fa57451af48fa4e3fcbf85cb454e3efd4acc428d3a5e9fa17aa324efd3292349d2f24e97bf4c125eb13e89fc14b11630705ec8e9e8f843a34bd1f67ea3151519fb2f418274bd1827d9fa8d4e3f46093a4fc4e9fb494cafc7eac4a4a6a7ecbce226a96cfd1f27f273cca3c1c5393f51cbc4bc82a5f498fbf52b190414995fc2e8e21ca5c2ca5833a66a69b8f8a8ad48c84cafc4c9e4b52c5376f9784a9cc88a1c12b293e963350b1415fe17b5143c643e816cf25a9c5322f43ea8d629b9f8162609f5466f03ea8cde43bfc51d35475469f03e96d32bf93c9451a0e2c4a3c1c4d91940c95a79614967ea3918951fab1132bf0ff48ca92c692264b19289f2fd2aa3938a32d421d32cf1279887149cfd6489b0ea8754ca4549364a55b7eac65f0d)
(k 9 13 0x41c83b2479a24ae9293cc877e8873f42351210e631ce0f494a8979128728c4bd054e9473f8caa42467f8e64bc653208799843cbdfb1913b252667e96b314487fa168c9f43f66292851cfe327360af44f89f28e464a4a5a7e0e7f81ce0e953dc3fc64a6e46a39f8799c444a0e7321c4d8fd3890e9913f8394ac9132799ee9488744a465f0d0c92c495988b18c8f34954a24b33091a667192a459e2c49d4484693b191e695039a46799c6324a8ab08758922f323a4ea664aa5131ad87ecc52a1cca198ca323a7ebce9250c26c674ca8c43bce4a8963843a747d2c43eb0448e2a294a0a1e667124613a914494a60a329509129427666c19384ea049522aa50719f87197b3c48a250e089a8cbd4314a4549144cfd372581826a64328b526ac44c88b18d362659e204b12454a1e6439225aa0eb126513250814c94328c97bcc64c8d22a716218d364a5222c41f47321d62fd252a8a460e0f2631cc9121d12494f752a561abf)))
(k 9 16 0x3b50d1172a6222a4c986bdc58822d92873dd4e1928ca7c64b1d7e0e286b24b498eb111943aa5671509f31c21e367ba55626094e12b8ca5a45aa4b159bf48885a8a320cb554c45ee25a28e7a3f883569050a79fa8e32a922ea59ee8d95251841d8d0b48854ce28b5aac4449da51d4f0bf4896a51cfe1ac98a8524834492a47d6f46e32a910d17e4b9ef2b3890622c95c6cf74aac5fa9b1fa454fd8c9195687ea54505fb1932452b057f27025ef753a2433d4a33d369525e7b99e1fccf4dab4678957e853a8c9540d37195484492a86bdc7e8fd48afc8aacc4bcbf81891a8cbf7e93d8aa6d920be3dce72b0fd3dce7170fd448fd4a8958b87125606bf2cd831d029e32c1828bf31e2209fa0d6653a8c8394e4c55b0510d2b493a0eb336841a4ab351925236bf2b58eb120a5f8a359b0427eb331e324e54127f3186b2441451cf55231d7e07d98a4b3f5984fe0a4fc83a2d0ea956c462aff))
(br 95
(br 134
(k 9 18 0x2327ec8c4aa945992a9b518a33f44f92a59a6c870ca5387ed8d06246634a946624bd0350c1f492c9caa1da429944bd2d4fc9a929bc91a9d36a324ab509bb190e2d9fd023f5270f348dfa4d0c621c5199e9b32d44918b341c31c8d2a53ca4a184d90646ed908fd14e4ed2a7f0b62564225566af12a53906873089f8d64da870312146936f324627de6a713527e9dd4452d0e0683048ea2fd52a55230906d57936528cf4c4a57b98e22481a4683ca522206894a56a2bc9b18e20679d3ced36c662a24a294ff4c6929b0835254a266624ec48a62997fc2c1667d4c898a652a1327d29491a4c9c528ff0db493e8ff4c4529b52b199084596a4ccc44c8993dc8b98a0c94a32465fe2328b26662957e82ea244d9944d96a4d16a3f86533d37250fe4d89b244997e897a867f26e06830f318c839fcc241c874a4f326d223cc1dc7f3091f544c7237ea5612b11fe4454a24b0322e1b51695488af12b1d1667d1e64c8999d92742e4aa50fa5783fa654a0994aa95ee6d1ee9388314a83c94a714e7d1e69585a46424853128290a6299136b124245c9929cdaa5127379163fd4e14f352627fc2c92c9cca918a891147908999688b9e891a484893d4ccad23a0bfdfa40c4dbcc8184dd1de67d0811851a4894a0c3191fced4c851cfc8ccec52d0e06831024fd0730932528f31f522a71072cce65294720f293b53620e9b48a5612c9)
(br 140
(br 132
(k 9 15 0x2cc9f13e8eb04a49233fced9090331c7eacd9210e9f166af60a349a89f608c120640cf34f98e4d9689f8e8c72cdfa27cb3246c776a94919e6a1891a2c19e539ce66818b857cce0650c991164cc1c4093ea533c48d33458815389f29d4ac1909152958e5ad43286839824cc8cb5a0ea1c0c40a6a90bcd669d22e8198e13e3c58ea58e9fa166c14693328c1e6a314e438a739ccd0540c5c20d25519fab32769f8831153590325a7a8650c41d02a1a1e6703041a868143b1d3a890fd608f3073528389cd3a53ccc60a8c274a799a2e2e3f4f3141ad94e2c6933316233e6651cd448d074e9fa76c853e1e745484fd0a327ea4a429991a0c9aa7e90c95664ec9f8a324220d2551a069ea1c2c204a30d6f3a7841a046b83925a1ccc3cca360c560614a4eb24243234189d027c8d06a3b388a98c789ec769c43389d50e46839d8813c52192a6446cf34e8f3398599db3b49686b1639f4448af91946458a7a864d54979a474528d664cca31511e230d5667072463ce6651d3d4381820d6652ac440e9e0f647b88439ec43acca5a4a643e87b0c2ab28d4a204ff4d50e8963ab418d3a3b4fd5891d3b4fd4c88d24651e6a9d474ed3f439a06908d60e12376c84c93c4f625a76bc43c5da791e6819fe4b5da7e9854a14625a8ea0a7399c5c4393610f332ca870315a8ea5a4eb1c8bbf5121da7ea644868e4869e28c76d867e1ee870b030c94671ee8ef30a3a7a86274ad0d233c76a303598731627d0c647c82ccce650c6343a7421e16798a1cce072d0999cd3b1d079d1c4f8f3414e691cce428bbf58295)
(k 9 17 0x48ddb217f8ff287451ff2d0cfa2a4305818ad4cc4ce0eed8a8818b395bfc2f9173892725681bfd3a48c95acd0307143a94c25909b2bd270e2499062664659bfe568b883819b481a4648c81a46ff0ff4fa473138c841034acce8d9854a48d5e112989672b40c4cc8dfe957eac426291c85fe0c23ea76068a895bfc56e4e1672b40dfe590af2a2a538848e5681bfd626d0b3888476a2992cca538d2448dff217eb244747f9f60628a90a06ff23aaf82846abc29d174fa941672b40dfe890ff90890cbd1748c4ccad665251d3fe067d1233cd2740c4ccad17528a3d3c8ba56730e645c8d5e47d2304ca4e8e2663f2b40dfe957eb0420440d029d0b340a542175327c7ea24da2368114f213e8ed4acc5364d499c5c3b69e2b5130b25690bf4256567984fd2b4f266898594f28699a26071d04f92a738b966224c7112b32668b9071e5da958584a9849909d1563a4ce5a892667d81ced4a3cc79c2c8b18252c0c7e903256fd60881a874583a544e8810e6a5121a7a64fa1e6815691740ca7c2c4a6067ecad2ab35789daccc72431b0938d876a94c1b183b6c67b59cac9d96660c0dfef1))
(k 9 15 0x254648c12249932662485314592516260993314f84d9feb115ec132567151826491d88c0c0cf8e9fe9560992133210539332b4a89aa253e10e9959b0662fd14322f0b56894c5d254a9032cc81966ad22e0d3352ce4a9504ecd64aa59d889042cc32b2a317969fa45dda9527c9a8b5859fab31e6294992d4fa27cb34484c9518bcb4fd3b52a9b98933262928fd26688d24c94acac9291b42c859fb334ac8495acdfef10b3469357e96d3b48b135b69da7ea7c2d6da7eaccfa01f53f48bcc234d63ecce6a9f13b26c97a664d6767135894a6c4ce92aacd4fb0314940d214d8b59aace4a21c8310e630c626351799fc2266691a2ca889124699891a8a06aa10e6b1134326aa8a2e930326a918439c56ab3568b695a96a3a4cddb1725a8ec8446ced4d89b242b3a88258c67f11da89db49a1c0c48846a23331e2609fc25a2291a4838a744e9f4b3928ed98cd48da421131ba4bf52b09)))
(br 131
(br 86
(k 9 13 0x13a116a53fe2a3fc4362aaf54c642cc99a6259aa62a2cc8b9373d09b97c7607111668ba1a81859c34bd136813c82d5667116a81438af0b3579852a2cc2ce5e06387acd2aaf0951e4cf3f96a9b21e6787720c3bad5024ccf398a22875487128699917435e681a1c5e8f38b838bce1a0831ad3a1aea3492be1948da8c96072f083998bd45e464c421e530d7990d24a2dc8794d4410f5135a1b2f81a55220ff3348c1c4953fbcc9a8558c8f34daf44d64687acc798c28787f26cb71e67748c344392253d512661ad23492930d9788321d9e54525167359518692f4b687493fc0d63090fe45cbd4892b2463fc5d323cd23264a712691ad55245d150b7234b3a4c949fa1e13e2e21eb181c648b96731528bd4ac359071725a3b5699290f1f67b031294661eb303e92953c8d7a17492c8e560bb430baf348e2e49492a2f2924b2f123a79da1e49992cf60622b2b48c389174aca49f92a8bc64949154a62e76d244c94b3cc95674557879a6caf14598aaa8725a8aaf492acc579153b51143933247454557a48cb559d241fc9129447ca4cbd06879992d0e27f2be464bc7f2bc52a1d2d455e6246af59c5c5155e494fe035a1e927f588a8c965f03848aaa624182a4c73348e92bd2924255791acc2cd368585263f054453154cadfef1)
(k 9 13 0x16a3253e324b51929f162cf8a822e62cf2467692eb1325fa246b512527a76a55323256a9f0994589554b3de29b24276896a431919f1181867aa48cac44c61ac98a84aaa42564612a1dccf41ced6319058c6676c97e8388fa7683eb3d6223467cb48fbf4ed4ac648c91a2363e4644aa353e55d9f251da4b64213e67cb4fd3b52b3178a9406781c4490c341faa7329033f4e240c91bf52b19548389530f07186c552125e0fa811c67a90bf5922344a5fa9504ac8dfb19608328fa76cec1f50617a7d264e253cf4468fb21090a368b251294661e4f52925276c65fa4656525a7ed44a4a4b2912929323a791992cf68a9578abc6099221e224352590848d3248d532146412b9ed061a2473d90a92c97e85ea77352621b6333f29eab94929c959fc843f4a0c852a26e4b2b1255887ed8e7a2c73d90c8de2ff07ea64a98689ac950d3c87d43c8c8294ee4b9c61afd5887ec648cc36422f5352971748486c3ca8a6a90a624a55186bf52a2c5250871e4927d25429c439c65e21c38cbe4ab512a92896a1c1ee8e959a87123297a1ca3a543b8fa43ac61b0f0a78c875544b12a454a9c978a9279c61a0795793747928304a9278ceaf4a52b217987149497846a64a95793e950a0a1ce292ad4a8857d1c9aa8ecf8c8358c2af53d2f0af3aa52a8d0e1a92c860709))
(k 9 15 0xaf7984c9da1554ea37fa1e5040e3594392a2946f51d3e0614a51a0425517317e8af1fa5a9db038884bd323894e4a8a992b2b43bfc8e92f988ff3b48b4aa6c33e0679881a65062d47992f7fa06993b4e219e8b4aa9453903a09da1c47ea829529e5614afd0e24ac0e9eaf90aa479a0629e8b7e91522a49642f30909534f678389e4a9036a2e9f199dc0c22e822a65a5049dc5c20e9e8b8cbf54a2a4fd14a3c9314c8a554c847e9535448a88b7ed6c7ea1f4f9882551676a1d4a4843cc54fd3ec65feb110b2570f119a0a4248617157f93f10f47e4243c388db1598a94152718aa42af798a92d495038a229b5a94154cbc52ac44d9475295f21121939218e8a924a76c855f4314a44452ac4ed549414456a504b18a89b116a50f27d13254abe434f8184592f4b497a2e76a50999683eac421cfb3d45bfc4661e93881152719e8529c51197854d04991fea714a3ed3e42af7eb2429d252551547d462654f2831f978b12324d99258952a312a255525899e29f194ccbc4a94b2632f0713995e4dc853221e57a555226c994ed0f58d0dda06b4ccbc5463253899224a51f6b6a307dad84f9f49ba1a5eb104bac63e957e8549ecb10938618ca644aaa4f7210d62696254855234a94192a2c64aa30b538952a09621c4a990cbc153514a6b25881dce32997894cbe4343819171212c6a33f07729e532f15e438af21ea30f15e1629f2be2e0de4eceea50a92c4ee9b0de53a1caf978589f44aabc56a328787d6c24a948f30fa592a3f49b12a53c648c92ac914e4aaa5462d4c70ee4398e21c9e57d047e98f319791931c48ca2fd10f0f58d3de709)))))))))))
(br 99
(br 101
(br 138
(br 132
(k 9 17 0x49d1b26a54a333b096c7da2929058c9374edd3530fa928a521c7d275a20e2878cccc2dcfa8ca1a294b79d8589f60a4ce6b131314893158885cb458a26b50b72f52258c95122241f68327cda1f66d3b4cab18c9191eea90cab10589fc9baa4ca4da461a2a454876ccd6a9111e276321da91328ed4497353c82adcfab17485494a489b426d52529230d16a7d03fbed6a9682c5fe6d8ca75a3392469989d2944e94abf415f6244d12647d8d19d8a79495766e6548936a974c745e8a52c4fa292a7c9c5664e899293516a53d4958c9ca787148aa5d2039d053b54cbcbf86886ac4a927486a9632f32a64d5419389acbca7c9de647c4e94a1fd2247c7f3ec9ca7cd45ea1a9acbe2613a5ece42256e8c937410895ecd44d6b63a4b12fcff279194152429e710fe895a9625e83e8e2d1224bf4ecd44ec645aa3a4e97ab799c04518b53444593ab10890c6b128c9d4f8689629f4592e132711a258a7482cdcff271627f97f0b0976889f58adcfa2641bd628b2254a1fc3d90d263133faa4899ee8293a3fb453623244d533fa4f414cc2a727a0a22f10fe5284ed4dfe4650d76a64294b32a93a21a46d337dcd431946599e7272630b11238c64dab10fe4e8971fc89a2d33388a33486d0e2a558b450e2c5132464cdf64d6274f2ce59e02929133ce6216f4186cbc41a4642d46ff1f61ec87939111e7510bd91a66899e69dcd4fe1e68728e16bf0b7998b19182ad6e7f898a918d461daaca232743c7d22ad)
(br 127
(k 9 14 0x314459eead4043789d7d87f24c9d4588b202fb34a848087d789014e88598a874ed224c445c04ad34ac44889b2455ad115a5e8fb034a1d5a1f4695ec054219480a62829fa77d3c77a16ad58848962751633b16642c9b89a1c5aa1677965a339236a4a3e9291f46df6087aeae25c693132922b6621ef7192cede217e89c74ed10e9d689130fa8e95a7513589a1c8993991af60289085bde1a1da868da4eac44593aad216b36891323ed123a8795b3127725789272a662c4c3be7214a8b18a9da0c8e029923e15af18989b1135aa2489ab6623de1a15a44a8d057d90f20b1d0fe7bab49d16224def0d68aa44e97a7887d99c42c6c21df69d17a46c5ec4d3b359268b50843a9421d16ad10e9d688a127c3b5468924c9d93a830d22a669828ad143459da2ca9a769ca021b49d56a1d6213e41bec4eb455244d1b48ca7a832f23689d1c28d3e5685490d2d1628b275073b13e10e41a76022748b56d4d3319)
(br 137
(k 9 15 0x7f12d7d8a52447d1223eca5eeb129622e8e26b4b17e3fd1deed10c52dcfa13a4989358a1e3224c5a91d5495a7f15a8716e4988dad6924c9f5a3051222d4fa4b48d274c50a94c8a39c56a1fda29b0b750849d74c52dd6249cb7689f60a26b393cc50858a7e360369fd629f458d14e9f45496e6291651e361acab296b09a27f968c52dd3a917d8b12d4c516a5898a28444a756e7d16a58837a4c8f1fd5262845ced475ba444e4b79da6a16a8f1fe8e2663a9b7bba4508ab48891568c54d4509745fa4c568e94f9262d4b1112bd9a98a2c4895b9f43fa6c315e631532a516e629322d4ad7985b98a431126b2a6939fd7a9145862862d2e631d18b410bd2b522284d22d5d22c4a52b4f30fb3faac7daf513357b8d12d4136a13489b748ab44adc26d42748ad4cb1403ec1656e9a2899a0848d06932714a5052f43c643ea3209b3e9f6a13485a9f6f32f44d8feab44cd53b010c53e87d10ead688b726c5095ac518a8c92b4ce9e2f64e1a2ad232bd97c042c58a3149348c3d16344892c43cd26992b2ad07f2b5a24ca6c68a465a2b4d1142329126895ab711e2b516c516a68c2c2b58a87262a49a2629f48ea821feb252d2653c8f5ba6deef1)
(k 9 13 0x3bc55bee221ee85cc5e21de5f9470b16efb68877afca31e6f70a7a84d2315332105fcccbe224ef2dcc5a7a76020fb3faac508f346d56ef3147991b1fcc57d84ee9ea33cdeea90628eb2d275f691addd2434d13bc68becf325af116e388a1348652b5322acad28c5ea2449a66a21a421e5e5f9468917e51926994ec048685a96e8b14248d6a9d808318f6458ff231daa37d854cb44ad6a9d79ba64e910ed4adee3bc5a8b55fbdc7b97f0b1d25fc6d2647d0b1fb1ba98889d4ed5189d0ceef3dc74c6c3b532a30bd26603238ea6c928f349c45cee1a4355222495a728711d7d9ee4c47d96a45d25faa11ee5598aa9888fd0fd90946a91f68584e916fb9d88b79ac6322c48eafc54d4798bbc4757e27d624b51b22c39c75274ed46fb12628f0b51854a8e76f768879bf43cd623dc8b509a42dd5a7ea2462a6443899868873cc99458559e68917e90a653b270909eea1344d2266ab24e77bcd1228cf74cc7602a5))))
(br 82
(br 132
(k 9 15 0xf32627d8f547aa43ccd649d46464b71bd1643ab43cc898c88f2fcb4a4e6b49449d7efb68843cf39392e712a5ea9d15a49cb72a63a23ad14e9624b51d23268a744895a1ad3e1c50eb10914ca4dfe29298a245f9128692343d398cac5fb1f10f5591d4c890c3cbf799193d48791e7f85590e912baf35fb453a474913cc156a38e95a48c7c9d88ca633b51c3c9dbfc8e8c2244ad93afd121227fa1ea321e48a3d1715a871265f9675251ef358c2c47526798ad24af326292a3a7e96f5d3086894325a7ecc5ea50e1b0f47486bcce64c4ff23cfd26c449a255ade724b450e1ef523a489e70d12d9c88f24c89879e73154bdc0bf8c9855a464a1a6646450d337aa1b278ba7c4585543ab5622ba8912e5bab45ba16f50719396f0d48bb49784790f2fa1923a08569db1942cb79991f11d9290f98d0cb49e72f11f76ccce63fc89c64b726c3fea62dd0b4668a2ae6aad23e91a2eed1370d08958bf67221ea311f99c849a8ad389365bcbd2e2a29722ca0c7c9a95a7e94386c3c28d3243bfc1e55a16c6b58a7c4c89889f21cd733a893392afc4cc931ae5e43626267514957e4d4fd22ea4bb50d58a3e4f01)
(k 9 13 0x28e764e50f0b12b62bf427c316568b9d9314384fced4979c3443489a2e9da483f4fa3891343d8a76da4f2f507fa651f2c43bd32c50934c83ba4d6af78684dbdd337aaa425e90aa58a10b394b5215890b242c513a90899a141470f8baa65ab17a92d21b392564fc85da242c5284a9824e5741439413ec2ce56ed9d89ca1e4fcee2e28efb45de6b17ec644643fcf336ce447aa562242f32642c50a4bcdb39146499e6a97b854c4d0f08b9e687cb552b11229c89691aa32c53987c2c96a4243d139c886a42236633b2631754bddea4c51914658ce48690b45d0d9cbdc488874ec997f84c93b2b4749185c85dad11fa4e98a7687308934552a37b8c53dc859ee62bf4628fd4f8791ef2d568b50f3211128cbf6561fac59cac44e5eed143843d3b3347c485ea7ebb451a1e548c5153319cbde2e08698522f71f6fd2164c63e12afb629317baa47791243cfb21f0b4e9dad155c443c9322b50d15a869e6724356a1353c94751133451325b91362ce53a5443c8c54cd14568c54e88586ce5ee24a512aa69264792925aa32348f248d337d1a2126854c879a2c790f798a4e995ac345a93a344a134931314f70ee9d4cc74489165a53a45cd28c9233c85acc43c97f234cbb642292790959e48b93c8449afcf72621e4a2a8319938145165acad279cac421f4195a2e43c5ac7c9aa1461988851e6559698bd2e3a1468116a3ca733513a4594b5d4f34993a25fb01))
(br 89
(k 9 16 0x2b50142c4b55b1f7892141415a95a74b53461f012528fa021e61620a929e48b2b58af13ec4c869d28c8d1435523a58a858a126449932b504cd149a96f393ea76024ad0b2169d08fcae0a0a99da468386ac47495210f9693ae943474c7532c513a275d26884593a834cbb45088b1dab51e532344991da4ac774c9a53b01908a908b988ed8cac5fa2c4c5142474ed4cc044c8a4cad261627d3c895c04ed45885a24b1314ed969648c87d628a1266021214cc65da1f4ed0ca44a32998fa0c458f23b51f42d0ead78bfc10ae9628e91e5622028cac422d8ae912780a16d14e84752d27616d15489d24e46b44519291db194983bd0f3ea4cf220c8b1da6924e5b9de7d4eac4628a3a75a2a9908a912b9484ae830f11f1780a16b17e90113b7f92d898494fa9387ac450d3b24e1e1f48b89b150b78bd43d5fa2561a21b274d4fd2dcfa3c45bcbd0f5687db442de5ef54e90f0fa2af0d274939f5e687c4d262b649c9c127a0a6a7d1cc9aa4e870f2b608ea649d74c9e8691bfc3e9265a88ec9d194c893a6443a5d5a3fc9a87723e4e5b9f53b2f8088f50d232de9190d08756c6676ff7692713580d5c89a0a1cd62798b180dbc939199d81956273a1c3c5192a274959d91d0ee7d095a1aa69d9cd3224f012b50eff8580ea56a649e7b286a9a4c54a0c568ad4ecff8582b4c2b15b8b17e81d5264f09e97112689628f939f44b81d53b51a2552222754a90123a9692a893b5324b4fd3b4419da99254869da98a3d62731195887eac672282b12c28ca66022c451a0485c444a8f251bfca1a16ed56a1e3f09)
(br 145
(k 9 16 0xfd42420d424247b4a9091ed3ab71623c5094e49d286028b0b11fa8984909266161164ea12bd26602264b12b5daa3242485d213a5193e3fc860228c8b788ed12176b4490ba426643010c55e85310d623b5161df0147d0b51bc5fe2642660227d12bd1d2b51131e4a380899769132fc93a16a344ab43456a147010f2d1568e95ba744c8bf3453a20c2ac04859fa47d0baec3d461fd331fb1f4f83cd3a8b23e85a8c3f43fc9c869f3688fa8c788ed1fe4e9f44ac6127d2223b61a1dae97f91113a2a58a43562e90a35e89722d6a4e53544d274ec061e18ae90ff588ff62c343fdd243562ed093c3449d32ed588869dab10774cad43baf4bf3f83fc4caaa9e76c9ca587793c753b019085887922d8b0f0ad768318ed33a8e3eff058af66a7685196f630ff218ec044b85bc84f63b4d151c2de24cc868a93c5121272a512fb25a4eba666b104ec9d460b186d0c58cd49a8bd2b49d09d31ac64f5b2183dc9cb79984bad425d12bd112b1226ad2fcff0121a0fe97748aac9d39404938ff0d588a34355aed17a5686328e8616221dbc9dccc298c64a89d74963635b828e3a8954c7c4b8ad484bf3d87517e991fe5f95abd51c2e12912163a5fe42c54b141fee95abb46287f5e87f5a8ff4753b01908a32425197ea12a5fa314ed2524c8c51d27f5ec0458d2a5152d898ed51c2de20fd888fdb193b1f1e22a4f15e93244c7fa8ceb0b10d272e95a95aed2262f5d25181d5d2b52b4519d2bd4b8aeab4bd78c06129b)
(br 152
(br 132
(k 9 17 0xfe991322449980af4999da0e678a45362027bc349da0274bb532b50f76888b1e2939fc614c893a16bf1e2f748ab41263a95b051263f4ea958584abf443e8643e770d2b5eea913212aab5496a132ad0ab4c9052ad525aa4c5484d90f4aaa5ea6889b28d5a7585842d56992d47a8479263ac3cf33983acb522217394daa443878a44c226cea3c6a2ad7b8ab03d50b519566b48932bd09b4cad41852221621c9b97a04ff78ab6022ac3a532b57684aa4c8310624ce21570f3cd2a731063b8bf2642fe4e9f388f34a93917e445572756a1c3f53e47d0bae8f30ef0f398b71270b9c94f43cf32b42ae9e5fa7e4e7d25e4ee1e378b742ca21bc5ba4e7d2569e42d7e2dd0b49d5a91589b48f87ac3c4895b1f858519320d6f548af474ad451ab60220274ad448ab5da9710b54a8247d0b788244e6154938fe5b87385a46bab10919aad4fa1fcb74a4b52aaaebd444d6b35568aebd442ca25490b36cd4938e64d84bc066ab55e8fb21e48aa47fc7c4d8735b9174ecff4449b0aed0e1e799cd52f70ad0bd39c3eba45eaa1be9223e913fea70b96847d4647c9b7baa4ae9534d64e5490f25285c9c9daa71f39ac5fa27c7b9d2ab039a0d0124e9f3686d0da7349d22b11e2488aaad0b1a98b12fe0226d1749d3574ad5da89)
(br 123
(k 8 12 0x1a28096e3a5561395bc3444c05424050d1d242e72ff11743d12f558a145083990a893fd62fd1d2469110c301568b13a5da3a51d1a30d162ed908b115ad116e3d562e996843542b725ab11da21cab45e220f50d80ab672912027489ac050e22c44a4c997f88e9da3dd2c809da86a152224c86a0274a1536b510b4c842d131d5088923aa1136993b5561da68a6c9290b415a28ea856e44c80a6c405367d2164ae2687a34ed0915090b3e9134dc756a4750b1ea48c3c4395626c87136859d4b226cb79489b4c92510f5d44c4d5af1079bc5119683ed174498ae98e8b53461a08386b444c912435a293132a37f88ec1511111aec3c518811bc8d47c5c2f9174751efb21e88849a0c8f868b724e5a4ad0f12651c3444cb51ad17a83a4a1c44be8123a1ff1d78a0a86a643a50d49ad424e5a5687586b4536a9)
(k 9 14 0x1012d48698a126b58089328e16ff16242c95a2eae951574aa2c65b331464b562d154bd428cc52c5ea15a5ea8c3695a9c8895aac602162f32bb010b125aa962bd5d291054cb60a1225ab443bcff86aa61654c488f345a170d15299bd5622c47fba4829ea4163a3fe1a3d4a9bfe5aa9628589f44caf4588998ea1a3a57a851362f5d23fc7fc351d26d32b5808991d242d569107d48ac426c4da66023fdd2b576c8417e9b5a8222b58fa169b3fd421f71f42cc5548a90fb8c88b87a16890ed4193e415265193b45bfd62fd1fa8988ea461e137053fc68c4c74946899fa7fa263e23f051fe414aeba5eb0f133968b72b517136282b632ff76895a6cf5112748874c8a12b48789b8fad6c65502257e74c7656126b54ce3e27ca124ce928e1e8999c4ad338e8e928e1e2dc54d5b2789a2e02136a309b3a89936afc3d48eb460a264a12b57e1370521c768f34484cad4a149afec655112225268993943da228dda3be666715a548ab7684893649aa4896884aaa43a87544a8c8f97e7fab5332d85bc442e1a23e44522b17d8a92d50b13e518b5498b12a58ae97f8c534415a3d1452d48ac462851b46163bd3b1d25897e66a97a91f42cc5136a92323edeab17e82455656b443fd6ae9099499467a90b3fc145d2f548ac5db1b)))
(k 9 13 0xed3c476a6a78c04fd216879d2809633dc49cef2dec7011275f9ee51c2de23f4808a385bc5371d2324e50f2731917a54c75d209130c3e027e8fd4d450e1f250d31904ca4d0bb1951a1c75e2ff0c2809a23a61e1628596862c3cd1406722f44650ab17e9191f68bba41d30f968e98eb45523fd192828e919476770f42de2f50b13e8ad1269994701438f54065e2f496ac49aad5d2126245daab07f4faf43ca32ad30885a4e878ed8faac24e85cb4ed4892552535574fab123a76ad4558de49d0b3eab5e22b451906499ff1f25a2bb1f8eba45697af51063a51ba99469b54c243a61a5447980885a0276a8c809e21f71b74a463a3ec9c9fb01152d1152272a0b161ee920220ac587a16f17a8fb3d43fa1ee90937a8b543e1b2921f0b024e3691869d2ed24e45d272170f5189ac5d2774826a8779ab479ad65f011d210e7f224ed298ac9daad2a50640454a242455aed5183a512b52a5271f8491122276ba4345db0d21b011f61e695c861a74885a6695c860242d371d0bd7e8569e45ec85227884064287a74b76890f3b42dc90aae1ec574921444d11a28b9f72922e7dc2c43dd290a227db1552f51f6749ea9491b768f585824cb7a1c9c2f546909d3330892b5e72f80c26d297))))))
(br 89
(br 133
(br 132
(k 9 15 0x98a4af31e2ad1e220661103a1ac41474344bc55a455036497b2068979c6422639946993a845ce4735889933c9d0c93eac64a4fca92c49c9e69d8c8a325aaec4c57626a39d51d24e9fbcd120e68926c1ccbf3fd131d27ef33252a1471f3fc2060b3f1329d152cf146890971844cbfcee28cde43ac55afb11651927438449264dc744e50f2d8f94355c938f39fbec1d4b19f875bdc7c49e3a79856cb482c763e4da4879cd42c6872d12da3a4e5267efb07396c7ce22b447e3a7993a67a8c3ce9222c79a1d1536ac4649e6bf08d24ef61d4f35ac166e2b47515a870ffa18bf2be6f03276938b3ab26d43bcc28e931d56a5892756c164a4e4c915e67ab467bce26d10ed988f149c8e43c872c51204b9b63ea34167227f1911279c5c5897f27a485fa745fb24c12c64a0f196a3e4b54993dec4ecaf3090f789315264e4708787a244951f828989d478a24a1ac61e2ce753b592734a92949c525623acb45888d6491c798f156a241a4c193875ab8609d55e678ad2763f3989bd41474993857d166e43e8616739d1476d945f8735892b5d9f9454e48fa1f5321f4307358a265fd1c1cc9751873588af21c9b5fcfeda1cc870ea49c734a9271cd624392989a3c06f4c90f37ac8751864215b5d89abc58843cfece1466f21e6ecfab88fa948fa069396739a543263e87937578ad67a8c9f90f2be861fa769ce3f210449866ea388b14a569867e47444bf4ad93afcf63248ea54b127f2113f76aa650e6a8712192921147237693f8ea65ff01)
(br 122
(k 8 11 0x16256d831708954b44589db19404689db111194e88749c57d2d832524a49454d650e23a98b4467c04a1a9725060bb50e79bbd463060b391928084e6b701938b19593f094cfe56b108998b04a49493a962c97d895a6a94c062efd10112a89a263a0894acfc8092b0f958589e4aba048d23a9694b9a858b26525d19e3f52d589cc9d95a649351932d58896a531fa588f4b626898b9294e444c749c9132d17c64d24314899692d9cc4c112a58ec05a2f1)
(br 127
(k 8 13 0x1fab71fa78a427b43c0d6459463dc5632465e2ad22a7e8d1788d10f15ba2d6228c1ad46908519ad0225c8b588fc3c52a22d622144b9f49590adc5f92a28ca9256427b76b24789fa3c52176876b461e0f254c446889fc65daf1569390f25aa1a4fddb2126a4fd2b76bc602871fa9c822d624fe630d64844e6315688ef22b252d4fb22ad1889254e60243464c04608f264c94928abaa4c9868c980ad4809012559243552ed2a64ff062a44ebb676d1909d4162f15687ea5abf44d924360215b2d3f4344ea27298a427564c344c49d4364301b8878a2c648f180a8c78a1e3c55a3c602b11e24ed478aa06bf09cbbd0d21a9ca56d13aa1e24ad14341f68eabbbd920ee51d1c458e6498df5380c85da4350128e9fbbcaba2a78c4c242793d921399213c51695127a3903a1afc262bf60889648ef788f18c8f180a8e3a99)
(br 87
(k 8 14 0x9cc1482c948ebb490a3224a8cc85da788f12d4ed0ed64c9519a2921444f18ebbc1d5423b55244477a4a0fb3b76c85930d17e8c82b62f439494b26f039289d3b64243c81afc78c15219585fbf45a8fa4a95a8c97e27f0595bc49f8cfa1822ebb5795c863a2d4f10b5264f6bf10e5f8cf51ca3c947e8fa4edae422724cd154706b3c8d24cd660b2b93c041d60a33cad18a7d465e217e90c648aa43257690520b2514682c34ab88f95c064e4ac5fa42ed17e8cbc44dcbf1e5e21e4754ae430128e9fa6f058eb445aa4a688f38683461b57808c9304a4b462a25295c7420672ad24c79852ce62e4b44590ead68b15e313)
(k 9 14 0x21a809393cc5895268ab62a3cd014e48d112628f368cb4448f2224993465a45ab5e23bd01162689831508951905474f22d6bf3bd16465151271d60bc4fb1315234486aa60a43602324b5769054fc54b3c3b52b68992bf0a928672ef8a8a90bf508a8c7d3f4cc05fa0a956b14568a36485f95b4464bbc45ea24dd1616a76c7e962b44cbf67f01788a921ac907955e1a4ec05150fa264d13c8ef458993465af1898d13b45f89967c049da7e406aeef0679934b7d93712f3f55c8fd2e02fd1117d8a17785fbb50568c545f94777c0c3b6322ae9fa64b5779435444dd7e5463e67d2c67d5c4499f3f8081ee971f0674496abf132cf68bc63a9b139689e62644fe62f36488ea5ad18184cb24899deab8b53467ef39085fced0f10d3bd5321043cfe2a484ad2330f9d8bf4863ad17692b434c97e91f44c1fb3f98a272b2b50f0fb3b55247cbf43da2ab16a455f640da2cf88817f274ec0c2656a76850e2e791a2b58e8f30b54ae3a994ec849ba562648905f4ca2e819f88b23d571327b17f2b938768bf5aa242a230afd6a9998bf602276ed047a1f3b2fddb190ed4b6428f896bcc51ab6329391515aed0ad3cd0e5197f2d9885f4de3ad10cf112998ebbc45dfa2b456532fd0a3254a8afd32ed988d108968bcc0e66149d2a518b52257e99132358bf44c5c1e4898b9a2cf8ec0456893117a5a263a3c95d3bd16264629131717ed196c4de2a5)))))
(br 125
(br 103
(k 7 12 0x509528285493a50c75d29b0a988a7622d3b58a944c94220454ac4d1968e94ec4c464d128f01088cb69e87898d10a3c4cce2a51f112730152c0c4c488c7552256023d562fd13b8f86115aa99b83cd3a46936d11478ca64569e6a98984dab421d5a1d5a2a982854a1d6b27614b237e88754bcc3e8e62a4ca2329d2a62a8f5883cd1a8ea6421e3246936ad27443aa5d309)
(k 9 14 0x3d4ed24f0127e9387fc9e03091133e8a35289a9df13a5a7e0b13794aa323a8090152a3c5899223ca380a1e4f151824e880a3cef4d8b14054a274c1146ff04e9bc4499d461633b47a94398992d8731025f628e920223c5f74954ea1328919274899808bf68942753385f19d3a9b8a9274fce90b639936bf0b7131ea929a210719494d13a62a9d24a1d2759388911d749d5363a56f0108f92897202a4a4a8f938899dc8920c2750d9da3d520fa8f5bac6134716a20274a6c76a02a54e982256b10f558b14ed12b8e81eddea593c05fa25513136bf127a7a7e15aa33cc799c4b7a3ac42fe8e28eb113a56ba64e28cf309d2b5d3279fc0612099528b13a4bf4f04ca8cb1528e984cfc9384eba4c189bbc112a31ed4a2950943868a026d08933ad50907551a7536bf12316f3b58830512509d4c920c4eecf2527f01518a389bfe2a570a4b15a28c864963192622fe3a7fb45da1de4dcfcc10a9275365fc74ff88844a6c44c4d1d15a1129b8ed44324894da4f3f13244cfac111293939898a37fa760209532622508a88f34b8084aa22891322ad130198a6c19d1258a3a254b14e422495549431d8c8b164828cc23c8e74552ca48799ac9c5894944cc602a51421064aaa62223b194458264888a324fe532b2529ab2562f57e8a32544185bb045b9526d236ba2dc831d65a203274648c8992964ebf136958e880c64aec9ca956851ce4a4c744a4f7017ea241845713d4618c7e9366723d7e2a4b749e262936b444b582a742d6ad4b9012b4c919263519494792d8c89d0eb2d5488f25c568fa835b8398fa8c9ea83325017eac6131f))
(br 137
(br 138
(k 9 15 0x4ea0c304fa8f0ad8c952464a9678a962a1c5095225a87528c120a9d3ecac3443bd627d4e860867c653a7d4c8af15e113013453a609f454a333b51879a9478962609f45a9332b0e94266a8c8225e27d2658b3b212cf4786899f014144497ef31a24c9e6344c13e83ac050557cad265b046a1d8220a80a1d5e1a32d192af23246c254a18b391de8cabd3a20a3a9e65b25e2859e4143458a8cc0d5f2b19e3155f4b4984688568912a508c86368a7502192d142abc5b8f14495e4053a848b7688b7235827d519ac17e77a4cb74e867c0cce09ef319d4a2a468cb4404933e8b546b045fc250eab1e682893a3301416569d83cd627d14f79a948c9a2568ad62a1c79a0a9a8f329f056288777dac8c868c1447bc58b3bb796f18b0f3fc4c90f0109d8c98b05252438b12760a4b0b120a9d8c96e3c58b3bad8f108cdbe5f0113b8c96eff21aef2b84bd0f010b79dbfc2849d8c8af569a305084a02a5979def335821c9980825a1c6f82cbc80a0a4661e7799c3eadc8c98a4654a2834f52e1e1d2654655e465def349a2c568d1325fe1262756ae90afb48962766b51b46062644c8712856ae907d4b6568e857b3d5ad1828a5c7453d5ac515a64bfde21a3392b4c98483a90f572aeadcbc84916116a125ed14e92c1f46d848751fe6b459054ed4c509054593755c871d612415a222c754ca8c4c8569326d84b3e029b)
(br 128
(k 8 14 0x3443c95e45d74579170d11622cba16e62cad350c5559175d0c62ad8ad19ca744eb045764e286ab9aad43c95e136d12644da6b394e93515ea2a6a7111e4e95e9b5a87d12b57c758303136aba564d5fe4d4c10996296e852d63a2aea5899a3a2c3464e26cd1a19e4a1ad61a1293fda28b96b4518a93d7416e7950d8b1d4d53b210c595a623465226e0a1169b1fe5788b48d39629f6ba283290f245ce4316965064e1ae730516e23c3ca6c2ba2d8a1e4ff24e94abcd74556850cf224d5e45a6c45ade3af11399a92f4e632274be893869d64e252b71e29cc64a4a72a08e99a85791e5fd5ce986c9d164652719f352dd561029d47c4ca3caf1d23cb3c97c0c23d1f3e91f56bc53709)
(k 9 17 0x8cbd50d07d82a1b0304ecaba7a75ea26477a2e1b21052a2d5a2328288b3064aef3ebc44ea1a17e47ced4a40caec9c8190d939c49dadcfb090e981887a4ea1304e9828d1848a9156d11a3097a8ef1a274cb43bde2ad242968712a6130d08b86a5a28ea9848c90f2ad78bd42de0a0f30d9090d8193549c40e76b784845903b68892b6baef789f562282274a968bd4464ef748774ae0b0f04365eabb24e93453625a57c34e9a589b1f435abe570325a7a8ef4d868c743d64a8d5788ed0c4ae4a87a3cf33ebc4878673ccb71a264a6ef62a4f11a32d5750dadc2527292427fa0a07d9cb042ac319569d9cb44548c13e90f68c85ea262992d52508f304faf523ad11397a857672f53c89cd751d60a5a8918296ac5e21622b512f116e549564e53626c87aa527adbd6131f12d5888b116f5608609530511214b5b51e72f568845a1c459a2af141459a2f5748264a94dbfc3784e526c13e8428753ca4c3ca6c1e5569d0f28d688308f2d12c44eb0516f5908b13041ad361f4af49b44274c14c91147457c350568d1e0634444c94a5c14798d160882c5d25578f345a34948f56090f45851e5679d2479224416b61e4c18fce4478b1224ce79ca4fa43cf3304496564dabc4a5e68b46d748b9160f5499365299e724165679cb44392927305494f21bc4db465a23c9b578571ac3cd4b4708bcb5297a89b1f60b5b45ab5e2c5125748e9153050c59cbd5a221af30b114b4ed3ae93089b2c48d11a4d98a852969593649d569d68bd6424851922e5ac4425aa595a52a3855d0c57d1e1a2a60ad1819390ad51c9c0969d2b4235d33940e323a5533b1352a4ceab068a75d254a6e12cf)))
(br 129
(k 9 15 0x9dc34868d18c8d143656ff12d9d87374a1b090ef8e8ef344344f6e902a61a68c7656935789b4ec9b9372ad630d84ca426d250a59dc5e322bc4cbfdd246525093579fee91ff050a59d9ff0d1213ca0b1d68860a2e2569368abe523c42c52186896bfdd2992224760a4163213aaf7492d1e45494aaf86b468ec51258c851cb5a246409949c9696e90ad1329d7490568cac16a7b1063da34469363463281748e91363d94ad162ced5e03dd3e3292cedfe20b493be3a056a3c9d0f335afe771913b928af9bba41a21c4a958cee9e1d4ad24c1ae76b19bc36131507d20d2f2fe3a1061824e9528da4c85fe136af0c99dbfc609e31d09b8ea4e4a24288b14889824455b4919260c95de15ad115154c744e5a21526495642ff121648a968abc9084a8554195b3b4dea228d2f4855213ba1c845065e716492148d63098687b26c9288332569908309028d0ad46aa62b3b12b868a4a4b3b0a92768b2b90bfc91917a18af9bc25d2ed093629de3d93616a4c90243eba93115979ac74a428cd1e5609d7797eab0aa2fcf22fd3b2b07b1ae56af9394b2ac978935fcac2fc9512a49475499ae56af25ea1a569b8e8ab0498d7375f8a1a4e5e9b84c04255250ad888548f32b90c34889e28cbbc0e33b8693b929212c46b0a90aa6b9da1e56d107995c054a254a91da46542464992a6570d0a12d49995c043d8830f7251463dc667624c87142499ac2763262871549ee56d157813a834942b49d41a4b679dc64242a934454ac6770d40612cf)
(br 121
(k 9 14 0x67a3219e2554962a2f197e8a908b9dc84549fac513b7e88c9a33b23254cae42cf25e8b85f22e56464c910e46516b19dc561a22f153f42d435c5dfa19f2b2568bbf5e28ac7422eae3d9258a88e9bc8f33e572780a9443dd2464e91530d498ef43492a5643d274ad26e98a9170fd8cb04255177ebc424e1ee9628f1434116a14861a50ca5c961ee9679170ad788c58a9fb2b25e1e28ad6c22d32cf9184c92a3cbf6571d15a8c91d51c2d53a7e8b58ea4c8eb3e572780abc6893a435623450d679171438e8ef4ec9c8ccae024a458cac93a56316831911d9582263b4193c04106c99482fd6d2b08f93a2603177e8a908b90a4aef09d24d8251d5b6895b74b1413b25748a5275a2cf87bd44355243c12e1f3b8ca4e21e192184fafd12664aa5630d1fa54a2e93bd6522772317e9792f2a5630d15b8ba5e206762755ee98a88ca8d211172f07b096879daa429676295fa21d52b12d6ad843aa42c4875695222c875287b4ec6676d12761fab1978b193bd49395b1533b438409525693b3b57ba59e2ad5b4bc4588b57c8c33ed655c9e0309)
(br 145
(k 9 14 0x9b1de9584cc75154dc04808e912b199dc24455fe13a76963191630d7e828dda12d630d1154dba6123f47f95e8496c8e8993fe2a204891d27584a6e035b04cc75da8a89b11d4a906c518a589930d18a465daef7e8fd3c4908f143676ed0a34ca77157f85f9d3150ff45ac49d84aa6c9097e50d633b56e1a0e73b1fe5fa6dd2ed848265fa78a6c1d29b8a9fa1214a946af26d331d13222d5f2722a23af145532ff0fd4ca524d8ff2bc2665e5fa6eb7098095c2027e96c4c5fa809ed3218af10a345ced8cbf6764048ebc48e9924e9da3c58a0a34ccc602fd4d8994ec26632fd14658bc5fe2fca31da1468911e5b875324ad51896b1868a32c5a33b112688c95f8952fc1d4454f1448ea99bda8e029b84c7c788c54348ec65fa1fb3149c8ecac7e8f145444bf63a21ad193a2e02232fd08c9a2a345c055e0a9232998ebf47e9e20d13cc85150f24fd32f18ec053616268a8ce920211952c04d1518d124e8c8737ec056274a2c549a208136a9478a6456aae798084e952752b50174a6e12cf)
(k 9 14 0x4654a57b1421d2167b4433d5e8eba445423ad16798af14d91528ec51e23c5d22a5a2cf57c1429452a65178f91d76857a0c47435a962e950a9265363c419e329552c7d8a11f64a953186bf43162a789fa33c5055d629fa938792122f1518a76bc49c91250532fd0f13f532769211124cbf56a3c62e9b98845d37150a8a969fc7d36f11575f88f2fe963b517095308e699079a5a6e3efd8e84c935475a29291d3f68233cbf19e8f8ba9423c9614c8f498f6af93c042c4c12a52a80862c05e216283255017e886aa5017684e9e301688c547c57a3f010f2748c582962cf04ad2e3e3c4c16280d6c9a58e644cbe0211e2fca447c0455911a5c7d62fd8b9192dc2549d224b1a0bf412e5e5296ec50e94e9823a6724653954bb4445051394e844a1dfb410da2bd3b2580860952ab0c16288cc45528776a4c324f1269064a8b7202c5a09a24e458c8462b04256424e622a976c7c45cd13c88d3150a24b192c42be4a235dae91d29cb453a1f48d78b3e1ef50e2549e24346496a4cbf4f11e2d18f874d6c5487d60816c83adc6532fd1a20f6d1549d23a43dc35321f4d111f39a669224f4792c84464fa688e99291f82bc58a1625fc648cbc4464a91ee8e4994916e8324c8b1267bb1c8421cb19c92f8c9d23d854c84f1464e949c3dda22c7b10e3a476cbd325153982a4c8e9da274b52be49aa6ed4b8a4adeba0f26095f4153ab79c81d4932668f0d1271d116b712a1d53a51d1d4c9ee4f21136588ed1371d528f61375d2b49abb50e1ec3ea4ca387d49c948cbb48c9371d4c87b2b49b24ac582bc602ff)))))))
(br 125
(br 77
(br 138
(k 9 15 0x19e47ccf20eb242c809ac569fc509a254b3c4b63e8dbfc4183aaa4ad68c260a2031f1a222602649cd7e2371f08d4fd2d46e3e8908b4b51b5a95a6b152cf083275018f99f0974d4c5255268a0240415a754f91e67b4612444495230921288b448ea124ec042127f2754ac9109a3c6d7e1934753c202b52b4a93a8a92b4fe4e99f0974c8c688bf324237495fb4448c4ccadef018e8344ff0513e4ed1ef72761d4891fc8fa3901a7ba49dafe13031390ea4ec7542132bf6889d2a5922b48e93ad115a8499268a3e6e13ae9284ad21274a4448840afd3ac99288c9d33b48c2b4aeff418749d47f854b44e98ea248c9d268a75de0ea4390964c7c4d59323098d463f4b09964d1c1027fa1cc93acfc8e9123588f7ba133726e27ea3afe1252d237fa7602a313a5494719e0fe4c4b6cf54922ad84848a249d648a9212ad4743dd6e51d1c9692d3de829889f33e136b13b54d473f8a967851d1d4f86ce44f8ab414fe67a964dc5250933e6f5da38b6d1d1fa9c6da20f7ac91daec7c46e3f531de4e4c94144ec763e67d2c1929194a5a15af733e6a2dc3bc5f5ba74c91ee4593a811ee4a53aa11295b88751b46734f07f5a91a6491923b391565bca53b477483dccfa5cc410e4ed769ea3a973515a868594ece44d5ee84cde0313)
(br 132
(k 8 13 0x11320a899fcbf14622651b443a97ae99185eba42f522bf1222f5069711d4a92d25a8ea0c8ea55d289aa5131f12e1cc2263ea3153139887f12a51c7cff2fe46224750755497f23192448ea829cc54a8e7f0b1a215a4c9b49114a7309dcb4fd435122231f3aaa6621461b506ad17a529cc50e5228e3ea99f84cab47313e5fc0c4493e1d43aba4fea991bdc7f856bdce99f874ad49aab6462a71f0b52f4a58fcfc5a97b23398a3a6ea797f238193f47ca323ee94bc047497a4049912d40b4468a7468a027924689906911a2405d2975691f0e31b1cd230b61d4a68dc4d52cf)
(k 9 15 0x11314625a8517a96aa6631f1ea2a6227491f318e9918a989b142d6627f81deb574cc4c651e463fcef51bb474922434e95484aaa4d115291ba63a3a451dd28514268856c452213a56d1dd3391294463e444e91dc446ba3a4aeb463a8697e8ea989b3c3993a5a8a5236cf2dcad2629199e910915b59e33e3a7aa76720cf48d142631323b2342ad48690d21aad488cf4d50d89ce6024150127452894a156e56cb491a26b5091899235bce5a20ed4055a9112380ad488bd467a471d080ad6622b48515b3967c4dd2051cdc839889cb3e270d4148ba1a4366252bd49888933c9891b67c4e3ae9139868a5b3e5a03f9ee5228e3f3f7a8aea7296a527f041ce61a20e5a89017d075d51ca3ce61a969d6622ac518c65591328ceb3148c28f1b14e2691b3e3b1154bdc7692b8091111d88bdc68bb4a2a7301528324d176a027bc7647031318f99e274c55090b3dc3154a9fbd44a4897bcc447d1267875225ee2750b3b4c518af733e3a1d48723e9528c988949ee7ef77aaa62229452912f56483dce6519692669681a94cf0f72569aafea3230bf5e96a28c91afcf74c825d7aa30898fa46bf2568fa46f750cc602fd)))
(br 81
(br 82
(k 8 12 0x444ed1fb0109d22a4493a9184931494ed275822549d2259249c93a644266a42667671de7f89d93c9602bf0ef405222328910b21e32b111a2028b36b262a2446498435c0442c5580a2480a4a21cf38c88785ac612ad1621df1d768c1808b147c939deed8d889ce42a65a44e730d10e4aa2711405ee13b54a4f1d23a4797f0b02368b1f23e5fc4e76f727281a4e49d0b4d6269d0c92769f3cccab111949e6a49e3b018489dc2464d250109f3269289a031911e5fc2c2c67627d1d44aa44f912b70ab2663a4760256bbe2ad1)
(br 72
(k 9 13 0x26af50ad3d62249c94bbdd29d1fe939deb11de2a52aed1da809011da80c9e464744ec14ed23b0160c0c74a028e8344ad9cc4c9c9533f25a34672544752c55331368ad344bf3d85fc2cb7076cb5ea8eaa5122167340d82f703ba752a23aa92dd1240458a03272ba918954067f0b2a435893cfd3a7b10b80a5c8087913f8faae4e25e1654a255a1b4609ac42d824b45d54896c7d6e8910e3d95649c8d60a75a20d69d4048d0bd9192330827aad1206f1ad829d0f68993c2d7f090ed2764e778b12255224e77c04749836117a5b8a92dcc17b93b4f0fa2acb74ea1a895090b08964c9c27489848a122593134043586b1ed121d26b4ebbd7e3bc779257fc4410689438b12266e4e91385c2449e6e0871be9e8fcd4a989843a24b10c63da75dee90d653d1e44e3e7f88722d0908f31a764e224238c69d77c055a2748916e8309d93c042de3e5f9822a4b744c4c1ec8eaac87448d624e89cb4a14ebbda315)
(k 9 14 0x4eab4bf19274cc476b442755a3257e689ec7688358a5c3f456c263e47a2498875276723dced688a4a757ec123e7684499249e02bf216588bd80ab6121826b20c6093a8908364ab62aff20219280a3ac14490b21ac911ac1508890f644aa450962fd11f4944e67699c75eec17a8b10a97ba02950c94692a40512bf11a11a54bdd2a2a4951068d4488322562d1849cc508f73fd62246e93443fe022c5191feef0ceb7749a3394e9fa1d2509a223cef58a2c1a29f58c6c2ddd22dd0b68bdc26aad2de023bcb77486f27cab68a744e94215a9d80bfe2a4042dcbf40a745fa64226995f9130319e64e858ab8cc055a8915d2a9121bc8c8c69f156318aa3ca255ab115a202ad3591227c8313e891b56222a4564e859449a8b3bce4618cab8ac653ad18488f3fc494954e9e6202859ac89063408de9d68c243de3a798b728672f5609f42a62a2a512192b12a4ff2029722a20dfa1ef0d3f552895089fa2a77a7425c898489f4042ab262ab122a768419b56222b0913f113b512a9688b12741eb3f888f7989311da88bd512a91522a6622a49d3d92e26b4108354a0454c4480bfd1309111448b1224da4247fa6b192126342c7fbbd3a20c10681446128954c555a87)))
(br 85
(br 82
(k 8 12 0x40454b144062aa111f84b441dad19688c9a2ed222c533d523cd11093a62734c913017e88984a5488a024058a42435c0488a124ae02cf81bdc1013f99f39202c107f80a331550821d531118222e2b01629010fe2649167c255a47ccf1093d63e424a94e59f1b20211d3b8d7394b59f0311246cd63bd16112a0c048fce50f1568c4c62a2a456223b4a48f5314b311465821db030f68dc55a23049f93f39a0640e4efd1323d93f3049d79c56020c2f707d2b471344ff151e63cd031cd228911579a749990392c0612bf)
(k 9 14 0x1d21a256ba59e7685485f5b9e6e913579afe2a0fe831d280ccdee19e60a84ad20ad12fe060893050580a848687f80ab48087f2026b82b44609a280afe4e9109d8d868ad66213b0309d74c6d9e608a1264809d2f70a39fdd268c6cc106b8da6a5ba743a53ea79477797e8b8a9113dc46e22891d222d1b27542688a134552142e93445093b012ec550e47cf7206446368909d88a0213a44c45015f9a2c105095b110ad9ac06060a93bcba344ad9aba44495b118db3c6084495a5fcd4b780844cd41fcef33e6aad7496b26a1c47f2a68f1b1123fadda31548c4c404f74f839a24978f91326419f3530845cd602e9098a2b354f87922c7f4493567ac4445123cc9722a9fc45628715f24e4720cfe25c89d7441cfe3e044e6a71819ac44e6a8367a455a22a8091541891898b1af8839f9fc58893a2735476020899ac4e2a9f1222de6628a8aabb1b899012629539c7c8d8e60e2911cc83828831cdd22749aa4626cf688589cc1ee9f245633528621de6202489e6b139cfc21699a4e91809ec1e67d5891a1f53a4c9352271b1ec85a8e9abcd2315093a8f1b89a063981ed2243c547379a243e87f495010e649cacc56921ae067148b057f09226236e94283fa442c4d13a6365f548a92122a4fd62ac484ba48f93347e12d14b8bf0548e70974a24ed1522fdfa1cca915a9784ac4488fd5894228552f79891f3f4262a98885b9d49d1f672f720a27e267e8a4ccc20ce7397bb1425a8913ec52369d89b444e90a5250948afd8212311226e901ce3b3962b0458bf41399aa0d1348883162732731368c259ef5))
(br 65
(k 9 15 0x1525bc149d9524cd3b5bba42f4cfac862b060b0315220aad5bbdc123353167233c914b44698b39568915b95209cc449cc055a91122c181847ab45895a9d056a3deea9023cdaad2ddee1d2ad2844fa723689f30ac5161d2ad4e8a1609f460962548e93bca90fe479de8b568a12b56e918ac4c5b8a9232a127ead266d182848add62ff2726495d4e5d211e44e872d58850ce498a156e222898a19cadd8222e88cfc50e2e8887311f6386cc44c6225443a90562ce63ac154854bdc25ccf12f3f949298b895cfe225bc9712f2d2873f8cac5faf516e3d51909196adc67a328f5891f3dc7b93a0e6b18c9ea8f549150679cc8a919678f27d4f8918eb0d232a196e6d4b88f21d3ab110e414fe4e83ac346d12e4551e6921d621fc3d8e69f2468aa3deea96884887554bdc829d2488a943a74829d21e6e9918692448780879a8643a7c48add62414877b84dd624793a7d11e275528711e5496e918a9b42aa3197ab7489151ee8faa50e892461624b4793e455010e28c96eb1a78a1ccc9d9fe7e4cdfe10ea9163aeade3e971624b88aa024e963190e944da20f28f58cd4fa4d52244c92ccc711a240a769ac648d43b3d5b09)
(br 69
(br 121
(k 7 11 0x679fa44e2aa1101689136290933cc5131515fb014aa9413a918a88ea270122ae95083f99e47c25a2b50e96293325c98a7f0b0a589898cd53f2964e4fd2f018489121280992244c935c4c849928713a43922e98aab4274c52b62a08f0faefa38ad464ef3169f158985698b151398c8a198bf54a4fc9498afd7a8a4a3c478a52bb153fab46787325eda74b4612b1)
(k 9 15 0x1db1b058c5dee3de36f513746da21fd0111b35c555b090e9344ad1d31d3fe2a2b42b5d2ff27e7fbd6362d47aac43596e1f5622d4b147b44488d63a4b147ab4bf848b115b11474768ef8e8bf7a877ac5ff1b0bf142e90a12dcad74c9d2233c56a1d4a07d688c956ac456c144c992bf7fc5425c8f5883e92eb525ab1295a227cb15f8489b430a243a4b12fd2243c54972955b0929ccc5e89f58874ad44fac5a2202e911eb15685693eb12757e216bf236b11da0d30184ba5fe3fcf71da74c9c5b895225623a4b7688b13dd5a2c49d9325e9857f092022b6122b56211eb12dc8094f77ab5d21c462b04809fc3f8e285992535fc55222030919e4458a49e02fd2128aa2e4251b67ac4f752c8c5f98a1ee6291315043c062abd17e7eb0542344bf3a4fd20233c9f6897f095a89510b4ab14f75290b0f57ea1353115216fd528fd7a874932a4c8c8c94753e5a5ecce128f589cc5292960860d1d622224ca942468e779054fb058a2c4b720274ad4308b12de72910e92dc48ab673230c5122b79ca244e5ea45e2216f454e602a57b9010da8f2028914a2253ed108f4889f23e6218491448f72c4872654aad0a3c2eba42c47d1e4ebf848b50fab10225d2915b96252b14749821625ecd50b314a6434bd448bd8ca843bd6a1625294efe26a51d35589f4a53fcef8d88926e7d2956ed119227cfa192a113e58942531929a8a185a3ca3c6d22bf09f358424e99ba7ca65f8e92c51e274a793754e366d438ff14c84afc4ca0242e124d49d74a3d2223c46cd629a1c9952ab62b13))
(k 7 10 0x62a1a25aa9314bf13a74ab62a9104eba55a54bd40c15fc658a858bf8a8bf17efd80a945a88919f05255521123fc049b891344bacf21625e029519e0a94550ecf9fc155a1a2b522a67aa423b3767a2a4549ac9e02ad74839c044f885a455a52c557f09))))))
(br 77
(br 137
(br 138
(br 104
(k 9 15 0xb51d29cabc7b85aa4cc92deae3a4c5a7cb44092664a742735753ee23c4e9b289a9fd0b276c2ad25e94a6a4bd2921335a78a9a0905a3d749ba9e42e8e51c9f53d1f3bed68d91f3bd6e0fe4eab4b513943a9451cfea99792d46d013dc8d87d1053fab6124053a4a5ef4525282d1c77a0628449ba443a5282b14ce3dd6f4fbf92c3aa52828a113ac914a64ad4529021d48164ab4a7aacd619233d3ca7a76ff2728099256cbd0e0a53ecc4a10a53390136b14a7875a3c344eb257e51c78a8e5c53b7ba7c5b8b77b88299d3f4f0ce8dafc8d882d1cfeef0a2a0a763254794878ad4a90fead82cbc962fcaf51c9593e2129342d227d1319593e3152264cb44c8ab4896a21c7f2367554c3484a742047b9fe876293a51cff25a97bbc55cd4fead1ada480882cac284b582d1c9ac04789d2848b52de035d3e8b52726d29435a628f9d2891fc82b165a0ff859d496a5e216f1416624b51b4263e3c53742d427f26e404ff438ff85b155a15ec951c57c2421d8a55c053b5315a5b94a47cef1474c94a64afd12505354eca51de874ea8c80848ab447526a3aa60a2b45693a54944a7cb42b54751a85eecf)
(k 9 13 0x2f68f3128f0d48c24928b5295122172b475420fa898cbc43a9257889d84b245490b4741f4a5a5e8b2d4993fab5e2ef116548f7024e5291578897b9f497a161a4897ba2de2c517a2853a10e5ea256a0eaa34c89d1130d8481453aa12328b122b525e33d23090869d56a1d4a99ad16c90fe67a655a20a9784ec1434a1c574d2bd50834af5228b19e9962c046288f33dee12290b145199ea1578cf15e67a853a4d4c51022053aad1124eadc4bd358085696e6b82862abdef4f4588932464a447b8f73be1aa11ee9d9289319e49526af10e64ab48ea1a56aa53228eaf0b748a029d0ba0fe67cecda4e8eaa91320da3f99e814388fa5e5799e41a053aad848809f4ad24280a7482a4610d2b4fe99a38895b8a124526648d43f9294782f9d4930be9da7905779093dde23c5013692c28ef79886b0efa4a7493488f7908f778a356ae9))
(k 9 16 0x43423a96a52a968bd48681a3352065a8eaa5d280bdc3a9a2244d17ac245767215654d76124e49cbde3a156548ab2a5eb1f1de5f86715691325a30b1524096ef716e2dd1ac596bc480862bfe3640612296425131f23a1fed19c926344ea344346971d44c2c4588b3465ac514b45a130178874ad42b4c548ce44e45a8a3c44a35fc35a280880ad5d28512b406da202629b6ba3165a22e85a04b7276ff568a5afe3af111d3a91d4498a2232d1ff0d68aa5ef310344ea4cbbe1652c792163fad43147f28a1428a76022f4ad8491d22ec509d9cb4415f3968c242f66b010ad9693a1d49d5a89d1a2ad2022053abd9c896ad50a47552e97b91d16a68c2c8e91d3a9121d5a2f714390c047b8ad9285b42e5ac578c8c7f9ea8489914b8e9094f992897884ebbd091923463a344c9132adb288bc74c944bc61623af121278bd421a78bfcbf95844bc53e56b45ee485031ee4c84fa3a7f68aa4859ee346724b4a94f840c64459178ca4a7956bc58a5153909d9cc0c3c90a2161a192d14ec8486a0709139192849323cd155a28d692ac998ebc602a510d54917122a5b45ea14b42abe0203fa523aaa5a3058d8a5c5c2b4a38b9322664245c999cc042665a4e87d286a5c5e722971705ed0e429942ba44b50a434a11ea205d29d246723a448ce55ad111d23a9974896ba490a7295c35a2a97b89107d48bd44e95a2b522d115a232ad244d14eba43ca0a4889d4ec969394b60a7574aa612cf))
(br 129
(k 9 14 0x4748dc35deed12b68b141e4b595a1301192426323c4ed779091de95c74212ad928ad86bdc959254ae3aed68899133193c4242ff9584aaa63ad16283c9e290cac978b595da497a4b0980a94212c97690b8c8a7a648b933196290923a788792fc3cd1e1ac51218692f3fcbf95bb47f9375fc2c95bdda23dc95bb5097486897a4ccbc518a34c97b4f086ab486afe6ea7c26021113c56a4c9a30b133011524359294921121a4a731d4c890a1ac9242d19d87f15dd2ed77c8c42491648a1212c98c84cc658a53c4e69f1921a4ed09b38f716d3de77390d649b269f251928c9190a386a32ad07f86b267659d191923dca3a3c36133712625eaf9d92110b24e0a5fd242fe93118ecada24bc978c992d2c97cac28e46264c9978a1192b5264d195c74918ad9783f8d6ad1a2f79b92f21b375fc26020d1629254e892d9e8b2b1014965e2745f13a7109d4087b64c96774f04f9c52525e91c069f09748a12a41657e82b4451e56e922251c998c92f10f3968bfc5254248d1b105a4cada22432b1332f80c75df15)
(br 133
(k 9 15 0x404991ee8f989013c5fec507f788f73c6621eef1849092125abdc8ebc5fed12127882b50f3fac8f1a58911e2bd11178ab43467ea97bbd4648d114ac942875244c978afc48602152f73c5a23dcf17ab3c4653247dda92898c7ccf3f447ddaf180847d058bbc482c24142549d49f99e91a1bddea2bcff0f73c4bf3f0ed9889533c256627aa3b3f7889512a82cfc54b3e131f055cfccf2bd2a2acaf8483fa9480b3e423fcaf21a7ab3def4368825532405315a8a58891d67e9523a98c15a2f11313a99e4c5db21779cc688f1809de256d11fe67a87010d154a524353267bbe421daf120278b143b622202993b6424c5e2ef0ff3be424c467c75e22bc7584b452a3fccf4adee0ead11fb010d18d8c9345012531129a148c99268a13155fc8c6895e3456a345522d45fa128e8f13de62d1948b515e0d3315ab44a9828d12fc77aa4b54c901202b50a97aa03091ea829ee3fd1d7890147e12d10d114346cf15fa655617f011ee829052cb456a3bc829eed154cc4da42478a12345ee8f13243bfc78bbc4056a1295acc51d425e2bf448549e32b404778f5344ce3c50980aac628f723aed0c998a3af168876c84f1778f14247e8ef2180a654a0f74786d5fa128e9fed11fe2fc5ac16628ebbe2a9322a0b2897883da2ac9869251daa911f769177eb24224758f99225d2309067cdd1f8487522448b3e2ef17a8af0a97aa428493119248a25e31f09142864a942563a897891d8aafc2a63a3dd094555acf68898afc8b9173b498a657efd03459eaf3fe862948933ca9cc4993b4d18f9174c422e813459eaf9bbc48f89f95b1f4b89ca631f55de309808a94445489933e72d114233d32475a254c8423a8b265424e4416931d68c54448a5cc5394c87aa3a8968bc5dea3)
(k 7 12 0x4c58a678c57a9093d4d126267ba5da484f741476c447ba3ef511f7aa0ad113133dda3d438c263ee93bcc61a2cf2727b9fb310cf455a274876c351577c74768a568bd4689d23d4e9548e98ac25261feed048aa612324a976c7c3b5fe6784255a1da7554a55258fba457854bd42a51309213158f8af0a9455ee82ab59ed1044c7cf7428e93451d1fac98aafc2263e1ff394762a344434eaa97690d67bbd471b))))
(br 85
(br 95
(br 82
(k 8 13 0x10d182ed2167ea2618b1934606670c5509191daf50ed2067d49b1582212348b2930fa9d6887b212772068999d32425131d061889a21127a88968c2de215d275eb0b21b030891c5261c4893fc4e12911158890344c89a069184829d0c44a8d0322a7b98a28d131378ab48a862a16f56090d68862a17191ef13789153d513149449ea86d447ba2a244d185c9612f30f62992749835abc35925424ef275185f29699a86261426291d26f093599c8683935a8e062264350b9887b1fc778ea649b835c76670924286895c0cf18eb445c50e214873589b9ac30933313fc5ca2a2a1e49891586a64da224c54ec95e701)
(k 9 14 0x3f41a31d8591d4b626f10ed10185a275d11368a0246dd33530885a45e3091010f168a030b8e88688cac5fb1b1a2809e30b578e91622463f2723247e030b101225d21ce1a92bce133f058bd5fa3d4629267b8474fa9344c4de23d443616434bd80c849aa16f70f7898d124cf723a8985bc52213248c2d013b47ba0212299499da1e6898f785d747322727589b440491859013c62615af179a261331093232a134468a241ef572331b11930bcd6223705688f7789f62613a4044e91af344a1c85937496061064f8cf47898a3c95e67d8489d21280b441f5e63cc799f479ba53ab122619d1b95a028e9e6a11d253cf73e8f38691d768711f52699578e93bc8691d77c2c3a6024063a4350184c0c84a6a13a8b2247549546414efab9098dc4c779e23be021df1d7490128e85c951384bcd2315096b460a8090b217018e90b23a24cc595c0c818f385bbc3149395a3a0fa9379c647e9da1226b31442a863b01578a1c0d0b47c3cd1a4e881a7cf31cd1240c8abccfb1914f2ab3781891122891226585c061240c4998a85cac99a3e62a7c78a2a22612f308ab153b0123268a022148d6283fc7542af093a070944905508931124ec25a242e02911e622a8e974798c522b0bae8aec2e3a93789f62607962c747d0d28ca74429423ebc45883ec9d3b090fa62bdc0faf78e89d2160224f0948c2ca48c52149d8e8872153e0f7a5a4f4924f0948c6c3149d9a8fd3e91b6889d84bcdeac1))
(br 119
(k 9 14 0x10f47452a3aa12827694a879218eb144c61e1d2894895a1d2ed8ec349291f445a256cc12872146454c34989831176bd42a58a1cced688c5122d1438a93c52a3c487b4546048b45db213c676284929dac53455e34454a5a3464278a54122d1298f112a5089168c86867315e9315278942568489ccaf68a8e3a49460bb452d22548a39cb443064a44501305da30498aa42a662731473968c3c959392731d11248cb5a2f17ac2c26305939273d422deb31878689d30f628d1434579eafd2b70f9487aa3b2123226460a842963ad190c9e02475310873166248450ba63b2b46c28d052c4a4a9e87149464fa6b509052c4589330162c9e2a4c4808a568c749283994b9cc3da2f585bcc809821db1141450c859e3b50114256890d1d0141496a7290bb5a2cf257158e8589f495a3a3ce9ea10fa769114e94f20b2b8eb44808ed68876a358ac15784cb145a8c52b5db1121662bc467a2b192568c82849990cae3a0794ad644ec864f0121688a024952d0b321769374ae2a1dc6b25a952021dd521cd321dc7da4c863ad152c0c25a8dba61a152d17a91d1232d7892121662bc4112d1858d162cb486c6e623c425a892b5e30b121688a98888b2b5e2c55291f1e30b09d8f8f185b4482844a2c82a5ad17884b43ece53ad12429683e8d29d9ca2deac560828da2f5111a19470346d9e43495a321d4631e66b449f452a64274b19589d8c89d42d128b1399587d0e979a2e9e3c512c523227487245d22168b78ab451e0651e164a52b474c12568ea8e8b16f2d82b462b13)
(br 137
(br 104
(k 9 12 0x43d0125a4b552f50c254c2449529425ea8e89196bc43161e3160a47c8984887b150b0899688984c7de3310f31e2af8590912644bc63e1394e952f5116578f396bc58a1e28b116436124e9dc3c53957a126b80a944d5272a5ea0f13eabc9d94835abe161123ebc43a9092a53a4752d14178d7512f58f8af10f0524a416da416ba23435a965af11424e899a0d520bf2d4487d1164fa24a3a668313e57a9e6b9cbd58a1e3294d48598a4a44887f84cd4fb5d1274668a2466a9d1e281c7602c10fa42d16415012371f3f9351e280a950e0eaaf13549e027f26a4990152a1c4064e2be169105bc063e315354fa24d61753502eabd8a9adac5791930d5ca30a92855eb741c542466a294919083ecd49184848cd62a2548aa0c84a2a7d24e85a460a51c4a83aa4cfa23489529226b109515398c91922280d0d4a771424e8fa2549d1f58a1824eabc91a1a0e064250f08d11da19de434b26a85844b047913341a758a2752d4251b39080922a335c9deacf)
(k 9 15 0x1fc9f3ea14a92ba8ebc4449ee809019091d78a942e88594cea80901272891128b5e8267598ea6a8c885a6b5d9cc04429e2893e93946487a2d3ac1242304a63049aaba86ce4facf1191160d6af27c7f3ecd4276325f8a90f16e27c839abdc9a953090fa50ca92ddeaf11e284cc48c87d22e6b154488d464a91158081ac8d48831ce5153ecd5ee3dd217aa859ee91d21ef39809010e99a986122440a68ba3bd4b77884266af71ee3dd6a22cf72dde24d48984c0662275090fb1913a508f328d1217c7f48cd448adc5b88f93e610fe919aba62a4242131f44bc43c509455123dc79424d63c515424ff01529090670fef7488915a85194a9aa249924613011194e9358487b88384cd522e967ab4308c1224fa22515135574c2c10f1449f53e126b1284a5053e02933eb055e45c405827d6788909d308991eeb13e8368c2b1284a957c541524fccd0e43c7f3e8611f48b1e282a328d57b044e481a66610f59994d5e30460c0cfacf41915152284b18a88d29e8760c142949d306422bcc10fa9d264a7a2e2b011820a0ce53ac13e88da1e2429cd764ec145bd4404fa464a91f59e528831f5830314a1e656a962e4b446b0666224c10f244a94fa267192b4f5224879e6a545bc4bec5))
(k 8 13 0x3a5a30923260945749394ec76b05a23a480857ba62ad184c0c33c42cf74061e3c50124a306030367b154a0e62843e8c176b15270f33dea22a678c10b13dce9a2c545151d928cf304fb036283d96f1513a2449d38833a549d62b3da2af3d5072b0a3788a3849171093c546ad7a8498e6ed62890a024b51d78a944e9529c9434e5e2f509d22480a954633ce70909350c5289548a8de224ea30959899e73849ada2182ed12ae91298294a1f612d10ed8c9d212eb116248a56121f456c24588ad48bb662272999f4c56084a939426b727262ad9dc5f68bd6371f))))
(br 121
(br 95
(k 9 16 0x913d42255a4fc24454f156862bc44e9223ec543c58af78986f2b6454c17b92d5f2b13340e123c58a434f140c12d233f8c18cc256244d054344f89612d1b097b8589f4990b1868398c13eac43ea76330918a8ca1a2447ba75d2af8acec8e9ea46e1221709989013a48084ec9432a447d5891b50c4c8591b0fb0b58c24649624893251e162130d07d58c643249995c049590949636e936abe2a0b51f4918ac4c46d0b58c251211b42d1d1f50957c6484885a44aa98aaf8ec047ba168a90b3a9213c43ec55431324284a26426162bca18dbd582475154348ac9492c4c8691d8084662b09ad9ac51e32436623c450a4b158988185ada4e7011ee26602771e25a9a24b8ecaca39197e8b13461a4662a4cc8ca1b1584c6c9288c9a2f13f430a2a42c3662344fd7a8609e2af1015a9374fda24b8e9014dc8c9245766e5748aabe8f258493722aa12422bb47849478ac96270b52a4c7ea2a899034240fa9d8cc541827d8990d212e93451af79d8fd45452c043f478a2a7ec054a7a8f12028cc56135b2123a50d7b8e908952c662b3b3582246b468af1831349ca486a267ebdc1ae1274a327783ec6627158d816e7646494c0484a2b255787e925849848cbc51525d6c3d6963d4a59d9ac0c2a530612276a5225e28ac4e16a30c582a1a22a90c8d2b808ad101224f168a8e160d18cc2c8cbf48a898bdda30d266928b510b78b4478c94348f244947338ec054a07d8a98b1922b0d07f31495bde2ae908aab4fd95a1622a90a449922a90ccd0b1225a9332b8ec055e314489a2609fb0b7a87495d809198ac8c4c50d4662b1b15a4c468c954a9fa6e464f59d8aca950e1f4f527f0157c2e127b)
(br 119
(k 9 13 0x45c54989a215b157488b62c142f441516ad0f6224d69d8ac048692a42cc5242cf688c511e418f71522aad7488aab4224d62851545ad6031d0b164822e46b133e421a262b060a13945a36b1152c5236cf748314a12455258a4c2f4c123660a1d423a55a2c4ad304faa3050ba56a434286568c90d449f56246453d0e48ba55a8b8ac4c8c82c51545a86424c51908b8cb3c8cc54c57e8fd45447543212430b28c242d14e9826b1ec8e91d7e91d14232b14ad8aa2e02a507ba589d24e564a41fa8b58c64e90c249cb648c95bf517014a895a0c3f48ac65628b508e942c2268b0f69d74c540992864e8728ce98ac055a1fa8aa2c4a5167eb047e8b18a8829ec4162a8b93c048783d9f52516211b4f48a2e2ae962abc5696248460a623061e40467a02a190cccc2404ad11987a42a908099e85a8546c1378fd404c90a590919505fab10cf4050b51b04fa3246793a0cf50a742968e67c36421278cd1d014a5fab110b33e32808b19889d3f5424e4b106b98a958ac145887a172d48480a16a313ab10c587851cc51b85aa5a2f5)
(br 137
(k 9 15 0x90a9427642cf202c10a584848c259e06b22cc99ad148c96f9a9278595d49d1709047c2d46465234c516f126a2126b5184ed74296631c47f4486b64cd4478d71945c5602ad08f58884c0454bdd5a40454bdcb11627ba8c80830ab5ee8b91878ca422e13010d62d66a54bdd12274939f4b52a48c88b41abc274b64587d275195888b5a88492c5b54a3c26b3b8486b06b1ee8f9dc2546575494647b8fe3269f3545ab62a2c426b3b84ab4af152932324948c953094787d13556c24d6a367ba47b85b67854a2421687549424fb048d8f742cd6a51422356a54b3d264a5013dd0b1627b99e831123dd0b529012029f60884b051942c9294327679ad4640493ac456bdc4650b58cc47ba0285a944e89f1fe0285b0516d10c1344b615e92ba415f2b9cc05ee1254b5eead0fa9f182af788ad2a4910f12755a7d1252dabe2a1a2f109949656858b135c551b4988ca5a86ac43a55a58a4427cf72255af11d22c4ad405ee15d3eac43de8a4b522ad28eaf78c8c4e6024647bc94aca9e85cb5e2a515e294652b456a32a114a9980895a9e53e32af2941ac87a788742ebaad788a7a4413a81246ba10248a1e9ead748892b4a514aa115e48a0d63151223e9ea25af12baa7c554a29e8c9ea5f57b0516c5)
(k 9 14 0x47516f110d40525528489bccf1273c602a545b142a63ae90c5285261fb0131424dfa62a94ad1fa3f50b2fac4cf45bd474a0219e4b21c5487b99f3b19e8756ba4678cf569524583fac44fbdc46562cf9db46121168bbf4589011ec8933d5a54c25ea2b4315a274aa48a9e223a2755b1521aa2a3acf748589828a8c17e9e3190f77ea2a232c12b27b96315232cfa2c044948b47492cee2ae962abc548cf86a022328bac460962c57ebd6568311d8193123285c75e28a845696829ec4151595a2e4e1ec8b26f0b8481424956315578a909ba2e5e4abc43f51545ac54b190f74544148b56c9d2222d192654a42c7b14a2c4459a62b2b57c058a42d05404678cf858b580c7443d8a7b919859030a998bde1a1e31d80a94518a515b67a8e1629493a451621c8590b7bab4859eea93d86b0f752c2c4ea164a50121f0bac8f12b4a97b9ee87096881eea98ea4422e4624e8b449013dcf624ead24eb1276a967c242029d8a8c51eea98e89992c49d6262a2c49c8d2a53a4cc9dbdd8a7b2a249e4a9357cadd21ec68c2c6492908b95c65175888ecad0b45e02fd2762b258a94cf85858cecac9630ba1c25ea8f))))
(br 81
(br 137
(br 95
(k 7 10 0x455013bc1eaf7454185157bc266a22a9d8ccec274f7528d14251225282a4d820f7259bc4ca0a3aa4e2b1b2127aa66183294989191260c9d1980923225ee1d4932024689377a447b850c15267d8aa2c8898234480a9480b0642224ad404415223053a44c9e123dc4991d3a8fac12943048bae8912965a897887d15a3ea1a44a444886f19cfaa1132609d464c962b0b)
(k 9 15 0x2a43ebc44d6728c87d8f86b7b87d22e020ea5e9ae16c112135860ce616cf10b33d520eb0b225e242c7ab3d8213a57c54cf0fac10cf868c17ac6c869e28ac2c44844ac62a60a2d42ef05bc044b5e284ac42dd16f79189d0fa4ea1a2767d9a9de27632b10b19daa4468fa22ec222c2dcfa18c51579ae9e27632a18a88da1286a5b274643ea1aef0fa45adca94482128f93a3277ac4909094789d50af423d22a967ba48495227c9178878bdc78c2d4a0939ad23096787bc8c3c51723f092d8f111f46c24d618d168909d3590341666414f7459052322c66b3b84c549391a549ea4e5152a5ee46c8c9533b84b3dd201ae6a86a2e4f0906b4588b8cc544786493b151930935864d6c8accc788c98a9ad16631124588b1f4a54795e28b1f1128f149aea72a2b3e130b8089d13a22de2b11e28d843ac49d45c548c9291173378c2c3a5118db3ddead13a22a9f2bd622dc2da7caf7b99e20a4155f1910558857cedeeb74582632f20a74c3d6249ca4464b745c04f70c62c55220b5b8dc7d0b3b84e87d9c95b1f33c4a5eb1b115588a5455268b0a525a8ea25e2474a11f4ad8ac2dde2dc78923312024153e42d5a46d092856e48864d05351265bca48c87ba06165bcec569430557c544690b7a9e216e9f2bdee2350b8ba948a9ee808f53dc7aa7e761013eadc8d948914060ac123242d2a50896a248358894a449ccb444c74809f482a35822128d22b0b56b3cd6d1))
(br 133
(k 9 15 0x27457a86f115e49d9e21e870909d3b64e0ff9ca62ed7892912ebd21c8f067df64e6b84c7c304d62944b94a44c2454a12ed0f149e126b56856a24a50fd2f4a635b0478893c255acf24a76a12495822030967c7c609178087bb064a10f3133d5b4347bd457a12304cf7a87bced1d23aaf0a510ec187bd487a067bc264a3c478bd457a1f0980867c2467cec80a0a2450167c9c4889d212cf56a0287087528936095b8aabe6e1267a90e274ed325226d2243d4919d90e7b1323b4f19da944aa022b48eb05e211a7321c56d9e9184a3c4249198878ced4a47476a0a9124f016091d2b43c52a9124f01679ae3ed11093c55a1230d22e948eaf564878a940ad78ced4a4dd053b4f1579ff190a564c341e31752982f526878a94911fe8487fd0e0614aad78c64245930d091648913d9175284e8eb1d0eac960bd52a21248cf7225831d2b456e2a60886a654ac915b1ae76828c948464c561a44529325097aa464a3c45e8f660c9c84bfc91982819e24fc2f6625f63e9289daac9d033c612910d61e293b0523adabc37891224d6262ed24644c74fd435254ca9602bf0609f48b50876c057e404f156899988a9284809e2ad2fc399321ad158299ed10ad67a943c57e3c55a4554256c6b68abe3a4a4bd182af21c92a222a443a26628c8a130460b46730f0609cc87999394b51d19e57ca5a2f17a880a6412560af4d6a10c1a48f15e8531e3434cafc80a2a78ab5feef)
(k 8 13 0x7d4f95e14784c551ee92761ef3b9bb444561a74a0229464a34344234d6c98ac3413784a362ae90569926b8ac6676bf11d998cf183012b64e0d18a9ac3b51535bfe96ef0c1928a92626b568929daf515b310f53fd7a4255a6b749093d4528ad8493149dea6b688f513a44c251511220a84c9d034e835a74ad294af3fe2b19060a2aaf8290d2bdee7f894a4c44a744895a64c56124a49d3ddea8d0c9868c1142c97abf57e3b476c3456a942b5daaf1d233da31d0a1224ad8fa2a76bfc304d113960bfe66948d176bd5df1b)))
(br 129
(k 9 13 0x47a1207d95a3e2715041abe6e49c60bfc3b90123c6b67a948a9821f59eaf958af294cf1625299e1d52933d827d14a9989b14476162bca520e6e20a8e9216084ec64244794363ac567abc47482a3b155789933d4a8f9585798267cac21b4767c6c629825288c88e9e48520a9162abc62a959e6b89b44629a2265053163a42c837f90142c325011da654a16a58c4c404b13e8b14cb144ea36a125612b57c844ad5f058e897c6dfe53d5751d1b89b462a18b2b184993b44ae3a89b448d88e9f48f46da2b567bbc4bc8f21c2c4d13e92f48c4c749924c8c93a49997abe56213374ac62943138d8869158cac4f11ded11a286a4495a363450d8ab2424a7e9da86954ef95c04325011928096e56404489928ed0e163dcc5456369952885c74769057f882b163b2b2524760a4761613eff42637191114d43a9271dd331d95c04405151d48c98a994a48c98b0595850ca5158dc4d82bf)
(k 9 13 0x3c48f2dca925ca52264388f2760ac11e23d44ca961e21c90a65fe10eed0972953154a663e2943c62a3d50560abe2640487bd460c1482c94152a5272406b2c143bb444d829947b1450d4a294474ea2d65282b055e212b14c4a50ea43a0ac18f84c5e290bfc7889154887244891ee7e2c4aea5a8eaa482ad66252c7cee3d457bdc579d47b95e991319ba3e182f595a028722a47451e56af60c151ed11ea22515898d1578509a22a5fe57c848ac4cea1a2b51e24b8f14485098b3943e2ab1115688f576aa490922808a98788921ea9b28b1a99153c468a450143eb2a543857c745892b10d52d1e42ff08978a2b134c8f11ec7a94297226273136283ea8f13475a31582bbc488899fec1508435931520246c7b16a8fa48f564b055e3f51507547bc477a1a7a9e284a443c5093f50d52898bb498bf50947c050e40411692b24fa4050e50d1b48ac42451224582a10f621a9121ac98a88eb450160abe522c47b10e5788d942d148c5443880ac4a1488c526e4668e8f57b060a0ea80d1c50c747d08980a1c62a028696a9121a434f623d0d8a91d2028f0f168a32929f582af23290a3a48868bc4fd127186427ea2b0d6485abb51d29642c35093c4fd80a9532bf)))))))))
(br 96
(br 89
(br 129
(br 133
(k 8 13 0xb58eabc293218ebfc9e9da82ae4444ed16a509331d579217f90506d43946ed5c8a31473984c946290f28e3a1f51d7f879c84a323a4dde6bf84882857c8526d15cc64629e20f7217687d16b053b572243390ed92b25feef0aed665628d3f51e7a344b51fa92d645acd492b2492bb67649445cb5346d33d3f492bb47e88f2be7b275c851a3c0a34cb4686344b512a5fd7656af8e89521ca316a51a3caf2fe13010994a87d2d45f9fea7bf6922643fd0eb55c893415a24f422cb59ec45de162951a25fa9e931a252d435fc24849424c9622fd3a14395abd0f0f633d3d27059293d1095897e5460a6d1354b6132143e32344a39273d126484fd16b3d4c9ac9524a52d579ec3c2d67a2af1992bbc9bafe02d7)
(br 73
(k 8 14 0x23b3d49c88a82a3c4c23caf89a642be32899af050f38ca0241e3a28f074061213d93c05ae20a5f202bf2425aabe268b057c742d62b09838578af46c260210f94a2b250fd948fd8ec05ae10f76d0457c442e5da80c749aa1c62a648ac14494b65a95e5f8892af3d87ca6274b129455013b422a8f2d9f6262fe1241c87c4c4ca4ac510f89bb489c0572ab054cf51540454bb45f8be2dc78b15153b49e2324e58a8f2d9f626314485a2ed7f9254648ab447994f459294164a68b14576b24d41ad6b3d18a46d7626254992d63b01579114144945bd76b21b492d5c92c3eda2fe3a0fa4aabb6d7eca4475428c8fd464fa929a3156b88ca427ea64242d12d60a7eca4929279e9fa16cfd2d63b010d64390f2d626ed5ccac9385b2d62625f1d2331324eb520294bf572fb)
(br 53
(k 8 11 0x68c242128d5f9ded7119848d17f83ec64d16b86ba3435d47191aeef1374adaefd44c543e9fe4661207d77cf477c944f92e4c947196bac41d49f7f95e3f5251197ea6572c5090bfe564260e087979fe4fa344fb162614321090a855e51cc93ec4c1927d90bfc25a9cd3e22b977bb427e2623411b3543a7c9dafe122347ea1c4649ec9e26495274666e264b53b6569f27a8cbbd7203dcf64f6b1354f97e77d2c4c9075a8991c48d5f82764b1977cedae28e93a5f6b1de62d2c62a6a93925344b52327ea663b2b212688855a8d113eb527a8e9fa991c84cc747d132fd6487b76ced5f01)
(k 9 15 0x13e1f51f1335c6b94f35e3250e021dc3891a54a1c8f27e264a4c540450bb5de1dc1da995ca3c405729f2dcec929de80a264064e4065e0971308d80c248a8ef80b5e9644c5bb5caec0440632ef9da2c4948cc54ed13e5fc061240492bb572ab1258493b1de8b27e779edae1930935d3d588fb44cf33251d0a3274f634477a2516d78a9133cc559193edfb1d628559f73d1579ec4c3d8ef45b5c9fa5f090fb22e5e1ecab9fc745787b778bf3bcba116d71f668ae5095bcee021a30927677b5c16daeb113d6b8d78c8b584c540958cc74fb7eb148491309aa52ef89c95923ec478af5492162c4e3aed17e57889a3caf057a128d9dafeba44c2749517e8d9a96f0911eb92bc7e2bc8f2266b88f9d96c4795e7b08f5cbecaa242b90f645b5ddf01b795c466123bdfe2d477a8dae3fc232a344da30927e7792128e2ad74e87dc247887d6bcf4256126b9151af3d3ec656217227626b50894657b0908c96e7d898b5345ae2c446a32a384c548791a5b90f28c46ad51e4ad1304b51ced5e2435d0b6558f6b5156234f6d15c85b16a689ec579de8b6bcf43d9f64244a9b468a127da8e321e48932455b45093ece22544f93b2128d6f1d8087b22c2da3c26490b44f6ff11668abc55932415f6b9628809473b1470912177bfc3bc2de3afb51ae428d4f0a35b8c52351e893e857121628c5689ed5e445094d4aead31d08f36a1e5196b295cc4ddb47))))
(br 135
(br 133
(br 81
(k 8 14 0x8bd6d670954853949ceab91727fa24ad85d1b572495fe4d5254e613190959e8618c92d15f3d20b4f202ed5cbbc80846a5a89438465024ca9d5e20a80a2480bb572d10ea11e4a9de7512a811de5e9f4ce0ed23caf0baa74088b97a9723cd24e5053a92d063bcb7083a79de5391e692bd1613b4f13b053ccb2a469c9d44e95e8b37896a764b5db3f1313c539a792d57bbc9dcd4f61946d1f49c974204ba7fa227509aaf69eb127a4d5fa174a996a242863e52d399293996bb50ef5)
(k 9 16 0x2250e275a3090fa4a84669f454b4a797b3107d2664e549e33d1564cd656217e0a24c77a3c3bd1e7da594f414939e255d539c9533d0fda7a561fb4f589123bddb592029292577d2d0ef510e4193b53d3d26a98a4a9e8f74b4a89eac4871ed321533d0f534468cf525a59ed3a3d5052970926526d70fd5c9da8c84498b053b5de18a9ac5ced3fc485358cc26023f55714398a029ead4485318293d4c5fb4f2628089aa43438cc25ae3b4768ed7795155d4f8b95153d571daa7d666a4329e7694f8b8ac1bced8e9114e5317791d9a9358bd2dea97125a995b10f434aeb224c8ca4a49876bd4c2872320ea49c9e4b2125692c141d4ce7994f1eaf31586893234552750aa7895242a9cf635c79bd5273dbd84b91e6292b49c1455d5995a326895756c9cd0dea778ef27a9ca6af5a7a1c86484889da314ed338f73d132344ed9ec043d8ef338ef3288f1da8768c949c94f9a83c92b4f8e81d4994790e4999c80a726f1ee7a1e49517a2849976a1e4af5a5abc5787b4943ac65de21c1f6321f53151656ff2be021f43ca0aaf18a3a9094c54e8768898bf49aa623bd319ec045bc15ae494498753cd17265025e95223da33d12e77a62274932f87557884a32b73ea5417e6253cef29f2b9c83495f4b4e64b051da25b31269454b4f12c92d4485393c5599cfa11c79974888bd8c8fd98d3cbeb10a94e67aac854cf559338a9152611d4f6204a92028cb16ae0a73166b4f14b56662ef79a1dea8b))
(br 149
(k 9 14 0x9d05b7aac45a93d5162e92c0425d7225ca97abb44e8fd105a2a7b170f249e0b252322e51ad18092535c8c844a5c997ebd5622e5133f5da3d5414bd0520a4c497c65397aa042c4877a9055cc444e5ea25d72ed3fd8a43105b683dbc4fd4a92313a5b98a7e9f417d3a1f56e62d0482a02d11626292154bb5ea20a7ea24829fa41682c51524bbb5731f20a12a5cb5dfa22d1f7a87eae42bc9aae51a7e8af22f0f015a862bc45793d6b98a4f5730518a255aefd1323e84ca0c9ec4c9eae58a18a9925c5b8fbd6820792555e7fc047f862d0529898556bbc480bd4908b7316723d5e24064f059287d05890f3980bfc43a26b91922e51321e964b822d8a879c91154bd5da9320a769fa1fb055c8a912a58bf4c5232549fa62a3dea1f4b9558549ea5d1ea25632bd10e8292afd2262e8a93f60a7b5789abb42e602215ea5d1fe6b9eab11726b8ed7f8fd27aa93149ec5c629fb41152ed7aa5c8093d50495788629533d7a8f52e4d77ecc46b9722e56e27af5548b96285cb5dfb052d862c05053b4809e27d1192de02ff1e280a0a515faaf20a4f494a7b317eb5c0fb395b8c97e98a0989d487416f28bcf4ed54bd516a7)
(k 9 16 0x3d4ef24277cec7a87b8087e96e2e27a7a96c7b77d6c908839faf5588955787ebd546135808a94d5ea2bca5b5ddea33d835e6b013bc4edde12aef579af3d0b92bcd780b44629de3bd5e6b89ebbe7654d170952f662efadbd4b62c44f276b73149d89eef1ea80bfc09ef55b98a12c3a93dde7d20e2a5ea1eddeaf45a9c12dea0974b5c9293bc779edae1ae5c9eb3f0ce3d8d12d8f551cd6771f076a849d2182a50ed146423315808ed29c53aa5eb210a77acd5460ef7ac7c909019ac2477bb45789d28cee4fb4442912979462029ccd47abbd1ea70b94f8ee0893ebc501424a0a6af5478f5498931019e9357aa3d4f4b2d88f8f53b5055396c54a8c7aa0276d2c27aa77a88aa96a7808b71697aaa5db210a77a89ca96a7809db3523e3d53a27a82878cf5ea5b112789ea3d6b6a3539daef3d8a3a022a4c57692721127351314d49ace602788a7779013b57251c4e9133510a54bb490a4a0f6ef9ca6aa724dea5b5595753c82d4c1a4879a87da387723c8725d2c9a91a5b98a3b5df3b202314b7688f577d6c7aa028c8a93142f91940a0b53689151ea9ca2ab731476aa64217a41e630115640bb45588717d02f59a92313a9eca50527af510e7abb5dea70f5a594b9aa4d17130ac9a3054388994ed1848539df3d14f190f1839de45e32c5578fd24c3be0a0f643ca5faa70ef7eb157252cfd08b989392e642ef0ef988a790853c84efa3ac427c932d84994f35558932728ca9d16c51de548ef31477a429929c62b46764853515262a6ad155c7deaf3)))
(br 87
(br 133
(k 8 16 0xc508d1f5de34519828d1495db212921f64a68ad4768a177a323b5a2a30ea4b4ed5c8bf92882c95a218515242829d63211b494853f3444292a1851abf80896a647d17a96a544a9494c84acd472549b436879a057a3e9da3aa8deb0903ea64f329e324e52b3cd8a474ed4f49925489a0a4aa3602119b5a0f2b3248c91962bcc132733e88ca576b41d1b0118a3ce322129aa34ed809ea5747998a809097a8bd236334519279cb62612a46c069612968cacc911a4ac044c94ef39ed5c9223ad10e23b51d4f50a468871acfb015a88eb45193bc8ebd44c8f24a8fa46c0546f112a49e7a485275c92123a951926bcf424e42b928a4863ac583896a3a95cfca4c9c88cf5ea4f52327af112b90a7a7312bae93d2fde20df074bcfc56495afc1d46b4596b3d1ac9e02fd)
(k 9 15 0x4ec51d6c9d88d3be965728e46547091099d91727b5dadbf445484d25218c93b2f66a7e87ed7426676459213ac245e932d1939352ba8489968c9cefa59ac779093f6b61faef3d451c04ae3f54b35bb48086b78845a55fac508ec0696147018a82f60294cd4a922b19849094648c9eb1d2327ab243a83e932a325677017ea9c628ed404a724cf6404ed314d64064e23a94a9cc53b44698a4f64f01a58a924c2f6329391a14e3d9f435af48d9ac0480901468f554bb6123151934507233091490fb218c88d62c0416a8b80c9c5aa12146d18292711a1ad6b3580d2e2b1321283a323f5211f62a27b07424fd13b8cc554e2332f49c264af2315d4c87d5ad1cc915b51e330925e22e4e56e46fd1154849ad2e264265e2268b93a4c48d16233153f67627b353be96a78085b11780a2611a8b83bc446516fd62bcc838bd474898b55160f3d5384955d4ac749c9f492a34468fab505aa1cfa1f51d5152aa723244d1da5a4e6b8088d08d80a0e16e267ad5c8091749529838499f48d89d158a17205d88bd67aa724e575262554e13b4d646973c52735c0480a5224e9329e3229d7221c932529ea9d52c57e82a54e62c1c2a5a28c98b0511d0b67d1268da288e97a3ec9c49a3642234498d7275ac0429e322d45aa4ca71ae0262bf62b2b))
(br 81
(br 133
(k 8 14 0x5f91e7890143c4c3cda211a235130123a80b463e19cf35fc2476a028e8f34769e405fab92627999247e021e664d3c64c7e121052f4991f69e8bc74779398fc048bb25e2f5212273097a884c048ca5a64896c5cbd78bd51e3d48c949055a4c661290c05fe2728cbfc7abc5df571113ccc92ba8fa2e91c05ea1de8cbfe2a0fb310eab91397dc6479b44829e664bd4438c22548d0c27d1d52e11a8cd247ebece70184cfc12a5c844c74f30ca2897275a4c25f61731d3cda2274bd1d478c7437bcc3ab25ea1ecbd23e6f2ae3457a8f2fc449ea5fbfe0327)
(k 9 16 0x22aff1ea345179385ebbc77b5e962f4aea4a348fb3b01f66a8d29cd1496764ee2ed78ac0445ca5c7c47d324fd4e4ee2f017a8a73b44c94b5391f2773f49cf7015cbf447da252dae2dcfd1fa96aa46bd2c4ec7532552ed7a87d04797f35259356b9350f74922c7593d6c7f97e2fc469618c9fb1f9f89f23c35afe4f3b15b13abf9392f2fc9dc7dfa13b35e3f6112f35a3ed11aebf46d2e030908fa4ed78088c877ad4a745e02d78a88f94b49e02f514e24e6b1eca780ae48a88a9158094f4b8b91513f019395b0b59fcee3ed77e91512f49e2b193d49d8d74ed7e2b6fd9f88d12e1f62b1916d2f4a7a5bf65e93c0612f316e406723b5524043e96c7b2327f9de6b788a4a245b9f5191498c9a30917a689212f4d11f633018a8808b976a7c809dabf09e5b8f5172ed54c7c1af1f54868b5d6e112d777bc45491a7788d345013bd0e234b73bcfb15a59092127b11f849ea9d0fa45ac43e9a279a0b1513e13584a7cbf3d9170193c4c13b9fc644fce7118f87b1023d93b4f96f1f23a8b89da263eed044c067ea75c8ef49ca4857232a79fbfe2a16f1f09dbf4b78fd244f91a4e87d28e7fc04399473ec545e941474ea204b79dc7e93272028aa4e11a752a44697a4ec754153a5c8fb19a38bd202aec9c4486f3aa34a90ea32676fd8f84ed2f4153a4057b1919248e02fd53cfe12fb))
(br 147
(k 9 14 0x40453deb0b1fe80c547aa023d6170910b3edfe3fc64bd5e3451e284898b5cef2e444972d18285ca126b41485a1e02b50a5c04d640480c25e69590185c841df01358809de8f884c04efa59ac80a3e202b977aade60ffadb1515242524b94c96b1f035ae56a8bc065647498a3a649094a97253e92f50b54263f0116a1be9ed785842e924abd48590542d29499296289580ae5f6fd05fc26023d48abbc4a97e84c04f646462bd4ef1de27cbf3be77013586b1fe254b9828d12d6021fe991ae5cad5fb1f959052d41d6528fa022fd6b0925e42501415292931d8fbf5f623afd23a95b44256127ebec256566490536931444b95244aa931d325faf51ea12b311733d23f497eb5c1625f9595d2f41ec6fa5bf63e2d47dbf51e485ff01859cc1a47f9de7d80880a1c80992ffa28859e6d7216ff908d706b439ae1df593ec056a0bf3ec4c58895c7602ff2263d6167f992809e6490ef5898a2f4919e71d808bf3448ec049692b53e3af5859b43bd138a8779ae023447fc0616b5788f511368ca45ac5416afb35e621aebf928bf2a45fa75a211e5f9b5eb0b07321cea484952c4877f91e2757f01848ef3ec9ebd4498a49def38ab5c1ac35bcd2b7a86f0d6ef6b8f33ec8f2fe13012024c48087526662bf6b86b9925f22235cf3988d784a54324be479315fc0410e6fa791e9e828a757f497ac2dfa8b)
(k 9 20 0x14e859057dbfcd71ae2c5fe202f5919e628a4650158bfc95a0264882cad45444daf585bc442cef7f849bcdae48cf3314aea47011f679a4c23a889934b232b19590191a9c475e248d2b17f1dae82f97f1d98c2deafd1193b5ea254bf80876bd47f963015384988754c1cf5405e6202538fb193f5f6254d12fc254b12fcfa43c641cdfe28b19589194397f0129e378e68286f5897e2330143bd617090ef20f0b20afb7f8f34adae0b180cec47daef31056b90747dea465057fcac1072b404c97ac2de211f4a9631908b839ea08d43cd602f312a5890151632fb1e6119a2a5476a3321808b1414871cdeb0b849013d42563e5b14e8b1ea45d238087a96cab8fbcc3d4d73fd2620283bd4d73fd4e23ad73d490a0ab90a73b4967305b1cd72ab8fcac0e6958f895809114f488c7dea18a9515544a524a58b055cbec3251d8380fe3e730831cc6f83c74f35c844c244849539ae60221ca79f77b0b12f90e8b2024383ac75014a93144444b2501589cdeb0b7e87792f16a68c8e02d712345d1147c4463e85c74f323e85b241df2347eba0f2649cc2ea3e44a1e2f017a84c5f71f1f68394553c414e643cc63f2b21642ced838b88314edb8a524b2acb739cae3e4c45bca5f71d216f3246958798b88f9ac79254e645d211df2312a90c7e7622e0c3318fcad0f015c91516d113318acac94c7c9085e94f49262ac973218fc2daefd0ed8391f152ed3f5ea12f35cd447e7639bf6023d50723a2d48d9a8448ef2f7ec05e61317ec7c47844bf63f0123e4b52347dfaf58586890b4ad145cad48fa02fd7dc269697))))))
(br 85
(br 104
(br 129
(k 9 14 0x41441adccf11e41942c51320d6bd488fb0108f4c942242ef3e892a5290bbd22ed14b2724acef90965da24a35d2c769159e96602a519e0ef4ae7a96c2c2363228695a3642cf8285f8d68d26e9090b3d82dd0cbf3bc5792f2b9dcf6024a5250a5cac77cb6222345a4d70b92d3ddab90b90ef67a460a06b77c849092580afdda0cf48c142e67b01b09e72716a3c9464a60a2bc7d8c87928e024843160a31642af2662460a18aaf90b3c3c8a796aaf2e60a8f95819f2b80c860e20a51a3ccf7d899071478992ae1ce671941a94478791cd263b53328d12b91f6928b780a457f1d099c76022434705bd1d43aca931d17f41768bf15e67c145bc5433e7a2de3b012022a55e3e854abc5b12d448faa35c8cf28eef48bb6c21dd33062c75015fa4c5f87d3bb3c314ce3155e2bc91779ae960fa25a8ea4d5ec54540af99d663a46543126b79ec04498a92bc7d2e4912e8872446299c4c92249abe9e21c9144bb418b1dac862c86ba20c892465a1f4296424ea0c80a3aa3a4c899e8499124ec4672cf2cc4c7d90706b8085d1b47d49a0d5e1ad1320afb679152b30124a42c8d80a8c92a6e454cf7dc151e0da3e92546ca43ec5450cda3e91a8aa16892322263a49d0b48b3c79885a67438e93750ccf0d733aaa742463a3ed554e86b46c057f09)
(br 141
(k 9 16 0x172579e307222ef23e47cc5272ed7791f3bbd4779e2799f63bd1113942d11779f6797acf447cef76a1218b0711176bbc3ccfe1e688bbc8897d2e444e71f04f458fe4e52e3bc88c7ce6a77ac842e53e13b093b84d2e5f62e4af49c445da85bd5dea30af789111171d216913cc9f09d4760e27622737a89d22493a2a39a44143389cd3a46a7cf384afc2fe4a53833e567dca47da3f2723e7d94347d4f09488bf05d4992d44c7c4c912a725a888a926642c57a8132bf41e867d85d8fcb415d44974499d68633df71d20e7d8f324e932ba738fa357212650b146b2fd5f0503ea24ee3bccf2fc47d122953a769dd461da910769acc53a8634acfa935785f1e2a4a422349d848f15a8f59c8594d55d8e87acd61e1eb1f799dc49dea5060a78a123c56a3d6723b476bc4a72727897e1e4e51548d4c7a8ed252f1879e6ef3f8849e27d2fcaf0ee5fa742f95e7787d212915fc542447d2e8779f4174fe9144bb4488f5464ef50a9c2fcaf958bf1eaaf8e857bd6721e23d6725f29e1e17ca779b151618a8b14623a5d234fe28c7f76ae428c7a9fe3e8a931505da9119e091358fea1768a162abd3f13)
(br 135
(k 8 13 0x22a78a7a82cac21d054788f1de87a194c3b57245e0223ddea31474c505a18f11e21e672f54c48a8bb059593929531262788a39cbd5de831ea475055c843a74c58388fbd4874154e25a4b53d98a7290bd5def327a9aa2a3c501455124d49abd59e4a45bd048acd5da26a8ebd4ed1daf16288aa3a9ebc4a086296f398e8892766af50a990a524752978bb4aa0fe4f14e2bcbe28d069f07987d199fe963c5013b5467726a8e935768f5508184f13b8be7f3e8f13d58a8ba38438a795bc6622a4c52f48d28294a7b530b28f9272a5122248d678789fd4f5912918b41b3941a9893a24a1b3ca7ac97453ade0a4f4518b71f3144e58a484565352d947398fbd44f58a948a38fbc425b414a60b1508992a2a2644faa64294bb5df13)
(k 9 14 0x47495a32af0af5f946ed146ef17e28e4e4ccbf27e2330193a8d4afb13e2447d5f89f415013f83ed229f40482a028b938fb123050fa1f4fe5b87d8ca4f015192942cb0c14628c54ed4712624d1651cd4fb0157c4c21d01528aca4e49d7e404833bd46a505fc7480c7d462fe4ef507d7790716b2b498ef5189ed5ca341abe1613e456034b22ef30f5319398b93f3315f3f8874f87d5f96b24ced3d4a517e779f4f393a2c3bd0e2027720d4a0b2799414563e7f10b8e9e6bf3bcfaa322a768933b4b24064e24c6b087358fea113980a3a406527da5abe26f11574fd468287a88b45e02a3287054788b5388f11ea38f8af24a7aa444e9131d24b015f822e7f99a9c21cff070a385afde6173270e22357241cfc1ce661fc399169193afc8fa2a4749b9295ca035d9391556420d13059fa8df627d013cc8b88d2753f331e67d9153e8a74f87d5fa2ca391f9c9e60fa46cd60222d1708d4493a9f998f322a9f22abfab86b1dc4890127eba892ba7d93a8c49a02358754a5150d7013eabe2709))))
(br 92
(br 119
(k 7 11 0xb5226fb1324f54ef50fb9487ad2d3d0f536a8d1388bb442d4629c53bd6264f4f57981e4b22a479a5c450113985a8d1376c3c33d290da94a62ed4889da229ab3c53c7c52d3d88bb53e1cc8f92780a8df64fd2743c12e519ae4f0123687a9c98a52c579bf41acfb41490bf58a3ec9ead45ac1448bf59e4f45196b351325ac860213593c0444e5644e5a93c44879359389127b0f89ca5db03)
(k 9 15 0x242c50fd5fa42cf1097b93521e90c659e13567ad4a343ddb132124858a26b0f7687e99d2167c1c92a3a7e93d4951d2c91d28c46ad48ebf6ba126bf3b47d43c4791ab517e95bf66a3149327b0f2fc8e8b5469facf90c04474c533e26839f6044a3cbf7dbdc0ea2448344d5626839f6cf849073edfa18b4b1642b8d62448f67cd51114f1dc891128f29e44b3cbfaac242cbec23e265f90f43c1dda17c3150653d194acd6af0ee7d86b20c7789a0ecf1350feaa7d8aaa9ef31db3724b3b14649d37aacd4d6bf1da3f51d272ed3591da3894a3aed25711ae8ed17e89892afd9f5d147471da5a9ae6a8f809b4809fa90901426064049ea5af521290bf62e2463a426823dd0f14e679ee62c144698a87c04679ee62a032105a9f7056788ca4305628fd4760303ac8f72028cbf429dea628f54053d476272110941c829fafb678993ed8a4760303a381cd4f1f14ef50c549dee2248d84c4c8da12234fd7bbec7d8f733d6b0388843dea2fcf37ea9c2425fc1d1381b3c7ab1423453a3efd799172125d1b435ad42566b5aa3607019a888a12f541c445eefb12ba594b4ce8643d8a2131793823e1f099ac4c9b91d9591d4d57e21cbf83888afcf77d85098a46cd511127aaa5a9ac26270376a7c4663e40e264b60e4644fa57077e889a0e88c144760efd24288bd62e23cf747c90c1c679ee40d0f96c4e1222e8d90f3de56f512b43c1c43e0647dee40e2243c418ea87d561313768679db030971fe363148eb3e060cacf0caaaa248889724c838cb15fb0513f8f93f8591f76a8c7a895ca5da40d2b8e898a0d1d08f47e632b7ebddf6a9))
(br 98
(k 9 15 0x126478789fdde0b181a3c90c3c8190f7687f0bb0f78bbc7888ea4e06bf4582e9db0f1ee505592ea6a112f78887b91778a25da9f111958f78b8f724277c3ddaa91de808ef25733788f38d905242934d477bb61e8b43c4c79a2623b0710f80c4e4217c89a0c49906bf2024066a8ca3c8e9114051936a1e3cdfa1f4ed11d80a664277041cad0790a268b819030459332181a0c485330f0e61332181c0449e02f3779193c43b6167e8833be1e79a1c8fa0e40c8377c847dbdc4390643d031daf747c4d52a50bf20d1a444ed41c2fcd23cc0519479032421630347cac8591d8190380afc79a42476070724223c932733381c4d160ed50885286731341c35903418a12148d89c653e3f4476068f081a2cbe23e5a45d41515fa48479927058e9db0708f20e568187ba0c7ba3a8f8b88290f2fc1c82cb482c75161ee831ee8f11e40d074f11f0776c4d5229429a3423cd23f5354468a3cc8352c5c3f5521faa9a287ec0c80bcc175e24e62313349033cd1352a2c87a062c90f165e23cca7c0e027e9f421f3d41e368991121f3921f2914f3d95932c8606ed77abc79a1e8d91b20b2b26713788bf41d2b2568ea1e9cc4e4211b45a74899da7dce444cfb4750a22ca74ec64465491fb113b62e43cf713987c4e6a8911390889c85da994f90711e222fd5790b87cac2f9e28793390c4c43d2643d4a44e429926679906898f32428344c41bdd4a88c5c87a2213e41c4e42ed2228d9eefb548af25b133f41fd1679c9c3b50e4183b553210a72d9474d51739898992a4a3a6b3979c3c2bdda2231724243e72ed3189ca9c2572188bb4e64d51189822e173179c6ddef5)
(br 95
(k 9 13 0x3c63af515e48a1214c8f7ec0442662ed3ec4d4a5a4eed8093378c4c8ea127d8917ac6c0cb312860247509464b9bd63640480d3e27210fb4e87da364a80829e328b2370943921444fd07192c2493835c251a3cdfb014893346c67c9cf724e7ec44ed1ee46439bf63693c84798a711953a744e9fab18dcd5ea9f0fb1eb0b1e313518f31421f5e30b578cf3ee4e44c22e627e9ea912267aa7c7abce36ef02da3a7d8984a5fa76c749387ed263afb1daef13345499a433d242ed9593333c94bb6aa122711db218ec4d42294769f727266679da222914494f1228926af7958914fc4c1f43e89138a76521c483678a1a6a714fc24213350914cd12b74ea163c44493b0938c764a5544cd15959f4459422c4933eabc4550b33e5679a94678cf4f87d79c240fb334e8528fa6d858359f436a959f1d8c9351deed0929b4d677a94aa8d62346d3f4d20d66d1da595288b13a36c94359f64d6aafd48c9c94a2a26693a42692967a22ced9a8578a148a34b7aec4c1c4959dd4a3ec9f05d24ce25ba2d231d06d236ba4ed3508f4696f5daa82debb3b2671d7d8a7ccc9acdc2746d388c63ed074551b3b35c260303)
(k 9 15 0x1032f43f5130b23f692f74f8475ee3b6269f8190524e818b77bc057a91206a50fd4490f4e9da679013b4cf90844c89bde6a406431d2027bbf48da5644e6a26a938ff1390bb53e1f6751173abf42270f45a743aa5602fabceb1390bb5521169d0fe20e47a268b9a8fb5bc2c1e27f9988b938a344e1f0123e4cc73958531f6267dbdd7af50fb828f340e021f7497e8fb28d037683fc04cf073077a7c0e42ed5290b087484a33e9fb0112185929292a7c8606ed5790f297011331b1463ce36274bd87c2c28b1112b88c8636ed7a88b1fc3c4f551c7c1eb3951c2c81b3c275163ec545794607f98c1c88bd6364a49589f92c86061eb2187bb626ef1ee8b82251939c257a3ccb14143fc4c67a1e7990f89c84256f37b89abce120899a9fc879ee3fa46269f09a9e27f0fe5bbdc3f845adc3f84554b8392d17353ec3e263dc4d4fe85a1c08f41cfe45c4cf39a889bdd6e7d84af602424fd46c2263679c3ca799e0fb094e51987c8446c90c3e3244478cac47ca18dc85fa44c23b3989c3cf70f70a127c4d131b9aa7c4668e1ccfa124710799fcd625e3e7d9a53a1e67f21e3cd133fce439c654244c8990f1b1139cbdc3f9e6972367b9cd12bd7a846d0f8ca1c1ce36236fd79c8423290a72f38783b6429e9cc5267af38dbd4769e2798f14e5ea3c5152af3d3b5162f53d174911293e94af11398f9219ebd4ed87c4ddea7)))))
(br 81
(br 107
(br 125
(k 9 14 0x3d40639ea53114654efd26694c244244b53720d1a7ecc53d4489ea4c498fe8d50c543f845bd47a9fd4e252a70fe53c05fa324a51129f07f29d3144a049894253aa62b170f311a49d674fd272924f018484f95218c9f5ba24528fa930b284834a24832e8fa7f1093fa329d8ab442ba895891922e88831cce32a70f31666693a2e88c05fa08f14a831069d2cc042720eab5a4966022044e966327d07f3d91a4ea84566324cc8d16e41831d04f399bf6624cc99a04a99e84094f1706b918593d9d44696e1f4b21f56263159262817ebce928909e974949f5122945d1f4fe4eb462aef212a093349c8487782cfd7e27a4aca420cef2cc64499124ac1492a53094e87789d8c9f4a10a93be7a42632891de4e89fafd26d18a81addf111df25192479123ec656213b1927649bf468a128d13aae88d8a893cdc91a329d9e844c55197e835ceca7ccd278ea7c13323475299991516f5d1ae762347e95c939fafc4c9378881b5631194bbe0303)
(br 141
(k 9 14 0x33d1f212829fab91e28a8a77ecc41faef47d42589dc1357ec7d7242429d52fd0cf81c4c236228a9114a5faefa48ef22e4b5def104fc551b0910929c8b54867ad4a72653377bf662890849fb4905ba5613254e9258a90540c98bf59ebf19e1124ebbc1f56249cef67c0de224e6b33d1782853aa45ca7c29e6a90cc4132a74a972252b70fa34a2d3326429cb7a0a6a33e222de52f144bbdfb3d1e63c4ff424425120da22ccb5953bf55203990e45aa54efd909090ff2fcfa9d06b3eac42b29a9f61217e9eab2899f64acf8184494e4a5354544ecf4faf12829993a1f59e282a4cbd3f53bf5df1919e16a8ea9c1ec7d9ab3c3f9de1de329d04ec959f037888ea9c3e91acf19e3cd3e3d86b46a742dcfa4653b158481b4b72363e892324756ea724e8c8f146b3e0ad113e7e8fe77822d0f35464fd23a0eb494fdfaa91faef21e7e8c910335192fd8b8b768887a5e9fbf55245d3525efd07578c45df3d53877952a7088cf5de7d5889926a9f2124c9534fd4ea92128887f2de0ad10fa2854e444ea285e64cbbe3ef5)
(br 129
(k 9 14 0x213194948c9ded124e8ea6b0124a8ca121a259426222d492a327d24b099ab3c898a51f632226891ded1089848f34d4fb198a88491177c9441a124d48d3ec659e45ca3c744553f79a2e21d9f3580a2c3f6423462a23a84ccd3d0963d854a2505424d149ca468a12cf05fa4cef2a5a3158986d1f48d126358ef426669d2c5150d178a1277b3e4a48d254545f9121ad3e4a917350bf33c67d3e428b8cf17f334fe3afd04e99e494d7599085a8fa5922cd18abbe034b16e829fa34441a2627cd7338c83ea26898a92525a419121acfb195889aa0d2504c8faf327aaca425941bf59e1068992c878b75f96c1069f23c9623cb74706d344aa5bcaf2feba11a8fa395c2d9a23686896d1a1125b12b217eb3c448fa16a5799e5fc864e1f44e8fa27d32689563226b1908b9ac551a1e62cc642653e264b567c840c34f4dd3f157e9ae033b)
(k 9 12 0x4c5124e67a27aa733da24649492977a32d18ac142a623697356893b0b51128b9aa7c9ca928cb462b010c29384e9fc8da5830a3493a755d4584eb462a067cb48da5a2ad182c2499a02113054b423512464fb1510f4490f3d27a44a32414a5ca4f69d7789da1e5b1de7b12982a4c8e8b59ea9c5094a2a49badc34bbc87448ef3ec5446a32779174a6129d22a5663a1045b9ec05a2f12320fe9aa2e2e49c93c748e87f3e93a1a51b3568a0a1128cbbc4d4fa0fe43a743d9f4b2035ccd13352d53e485352251925e8b97d087acc6666ef45c062a0d10fa3451b679a9535b1a21d4fe27c95202d14687544d534b08998913689ea474274fe46cd6022bc20e66cf8ca2e12455092771f22a8ca3ea924e29cf514e4f91701a5901233411194593f3308b2ea9cb59dc8449c54cce3227a8ca2c98d2c44943278aa3eef20277827e668345c5dfaf3))))
(br 95
(br 129
(k 8 13 0x84a74cf3b4358ed5b84269e6b1234385c743ccfa52a52212f38a88e9067d2959e0831726ba7bcc9d9fea19430b2478fa8314a3e9726ba7c761719094a44ed33e4e3b50b7fbbc7784b1423ec54ed1093251d25bdccf9d8258b6938d8474fa9345c4c5c8aac25293dd15488fd22a769ee5b2521ee99c9499a561214b338ca763a1db250933de129564bec898832844ea3c156325b96e760fd2359e49a45160ea36a3c2463a47a0e160db0b02469efda58458db332669185c7422e6a4d492cde17091224de1727052c94da06d47922a50da9927caa2e4c61a2a52164dd67929379aa2b0946cecd613b2dae44c88d9da943f4b645d1d16f3b2ab294ea45f701)
(k 9 15 0x1013de763d59f131ea2325c9ea612d60209d2c933454f511b0135cee12f31fa4ed3e3f5ea8c89f41447c9e3cc495ee4963e9f39bd63605393c0480a2e161eb1b09d84a024593f4b1da8583ebb517272024fc5627210f11e2f72325b26676a024051978a2e261faa7122648fd4fbde3646c7aa035d1317a86f80c9c5787f52bc4849e28c8f70c220d3a76c24f17aa0456c91808a7bc50121291122c97a8c93c6268b85829ce74b10185c9c53c6c808c92348ebf4e61ea9f4744c5eac91930193bdc8094b157dc5c789ee1ee7b22e8e8e93b2de023dc0955ba4c895c90944e3a24e89a3eb7235230513e8ebd6363c50509fc242246b96c9d158289d7aa444fd177aa1247cf593a2a0fa8b083a8ac31778c74aea4e295e3018584ec25150318959da76122770913a8ac654a3dced5ca7c7b8f78284a6970b11d4493b2784a2a9124e476122462b017d80d73b85bd447d3580bdc8986787bc4cc33b9aa1611340677350fb27c2e96035a36cf01464fb39c2414b85c4cfa4648bc2d4af179b441473ea9c45a75e24651752c98a27157984fd3380ae48093b2711244cf33e8f35283da242cc04d148c55f62bc913cc1f4ea4ce02f185885bd49499efd4548a99e9f09d2630b7abce36ef))
(br 104
(k 9 15 0x82a127a8f5123053ba171f10f7a8f523b0548843d1f9dbd4b923a7691d82a4616a7082c2d723b44e57b0b7abbc449423dced2023b8ed115849fd073b52843e0a94a172d1ea14f0f82a033d2071d0ae99512ed5c83d50596a3a890779d86594bb452d1576a9d223b4456027f0ef1f1214a5db0f094c3ddaef3ec4c42484ca48ac7484a067ba0c1ecbd45613013e841c54ed22a7691540e033b5288ec7d0b3dc8ec048da06ed5c91f0633e8ee9308fca5da8e88fcb6123be2a1065d1b60a8948bec49e163cc91426361ee9d84f43c2d064ec3c5093d672206a58e8a51170940e030b4787988117a4ea1c82a4617090892449d2730f20287a3af185bd54e09181a372726a98a6696a72f577848c0c48a54799f422a913ccf6a114a20689285223bd03206a11ee84a2a7f3e9ac3be2a13e7b8788d22b0b7b94710946cee068308c9530f438ef48a9e26cf0f71ee7d23aa1859190bd3f9261024e4f176c5c84a321ae0303a1c2d1e42450922f546423281418bca2cd63d542142839b8f5ad8ed4644892a8bc06870b5391d22a42dda910408f33d7b9da9f1221e52a22d032765b93b9a98cfb01103678a50d69f3f8484d7013dc94a76ed5b9393c445c548bbde168310b488bd3b519b38475e280a6480a5491a18871ed42a78987885ece5eb0b24e1ae170107b878f1456164f4918da9c4e63621c35a661642c9483ca45326b81bb5deaf)
(k 9 15 0x85abd1321645627210af45e16424f1486269508b5789c909a587d8acd48ac6422cfab7898ff0594c92a3c4faaf03ead4f111665a7935496330985af4424ff538404ee9181bec9084cb3c33e27214a8ed5483dcfb133ec1e2838593989b3d7a44cf32361db09a58b7466728b0f346e6a8c91b3edfa4d4ed324f1254414c984a323251d78a0617172327e919899013ccfd2728ebc49d90f0f858809fa0ca35a0617090f346c35c2d03191e6995790b2127d13a509a56ebd090a84ea5e8e6a953bd423e061028f29dea45c76a7c7b835cd60204f98cd73576a3303898a710b8f94e4249ebd50189c8440451ceeed898769069f7dc0d6eb904a890bb542911da7d8990107b8fa16404d6a10fa3b512808225171548a9dfe1da4e63f0f13921f3d53939285db1b1393a89ca9de2414bd24a98d3e1f0b7a8fb0eb0b266266fd7dc04879fa1f6fd48a9c42e1e818911d5394c63646d1394bb57222278cf478bd43ec64234a29d49985c043ce022361653c90932f576a841ae061d43aa026b85835c0c87a5b0b035ce5ea2067b1b76ae49ea524f672464a18a88b0fa509ee1e0fb193d48a89cbd61e7b798f51eb391428cc548c9ea404f5464fa4047543e7af185843d724acf47fa1e79c6432a2278a32266723b542f58da9d5e404809daa11fa40d0b80a941473ec0d054a903207053b5431323289891a227517aa112347e970185bd59eef))))
(br 121
(br 95
(k 8 13 0x212d13bc3bd4e464ef1de7da3efd23e8c9de3bdf6cf0fd8cb153e3447abbcff1b084c05134f90968bdc46dfa314a18aabc6890b2568abbc3153385a555e22e42d174d613130e63f44cb152b0120a26b3b42e12d17b83e93268c743e86b2325b4c90116280a2a1f59f198481ae027b91d0b655ce7196791962a95a33b0a1a7e4669e955781b69f1940496a3ad152c2e06830b97e889a3a42cc54668a475faf15785791d7ec05ee21642abc9592b8d9cc89bde4247c8ebec5c82e666959ce3a84a26f74f90b4248987ac150939c6c80a0a84bdda221662a0e2a25c95f2b8c8a7c2c1cd422bd8b2b0d1399ae031d06b80937858344e31d141b68b98ebf4242954c9a30595b5c8cc260693)
(br 87
(k 9 14 0x1fa83404cf0f740e024262642c81b3c9383ae4818b97e88b1ee82a7cae8f7a2a3a7ea56027a895a2c7b917178984062a8190f2568bd15e28b83b1454845c5c788a2972877ecad8a11d4f4439629ebf62e27a7d3f6428b0993d87d45af60245d1b0a97ecac7b22615321878859f6122a4649532b7ea2deaa711945a1607f7ea2e025c90b11a7ec054227af546c3e9431505092d3d9591b4549dc85053d9011423ec64f52ba8a95d25d153ecf516fd538a72569ea2c565172908b87bd43d882cad3d45bf42362a7ec058aef2161217eae47d053e0b297e85b78a56561f490a9c8b9de29e17a4ad3e7b01133a7c66070b4182e56a84b3cc51055c98a4863280c0c848cf404fa2652b53af43d5014c91522a8dbf54eef3d8831217ab3c2f47d909fa7aa9c829fac512b4f5fa6789312141b3c46d338492b4153d22a9ec85faa78c8fd6290919f217a9749e99e0facf8c8fd0ea52a0c499f602242cf243017a8ef3c48ec049e94995a32fd3d58a7927a485294260248453a52fd1faf1958f14260e10701203097aa5516d7)
(br 103
(k 9 15 0xb920a8fb442a5722330968bec46468c054a465ea3f572ef0d1508bd21282b456a1de3892aa91de4aa02a5292415de1ae02b5458fb424295fa2c61333242688d1808d11022c57a29517338cc0d06d708ca2a84ccd1b7d8809fab95a882c6cf743da224298a729eae427a5d5cd6423290bf5733b408207015cad480b44879ee3597244daf099a8f51197eae42e646992266bc244266644dee0b71387b447e9191af1542666fb41823b014894a7aa841de872c54ac508c8c58a976b22031527b194854a0f2a58e88921c2025d50c866a232bd2060ad745a7c6b9f6195de3443edfaef43c3444edfaef5c8fd26a90c3dea0958dbbdae7b4b84bdaefd1f7090d7788ef22a90b5cf524235ddf197e87dc6458a6a90bd4989ae43b4613331f6465de02a6aeaccd5218cc2498949448899e8abbbc32c8632fd2568cc15af1b1ea4250e3d6430f45a9c7a89544d096b8fd4257235c629056bbc51b3de5608b7aa9c7e88d23efd9a889a0eb58e92ab903f632a745b5e420fb52a26c51f641cfb849fab90892e6122328b7eb5d5211d80ae50720e8c90595b5e061af073d42963a16b1d8189ac4def0114e549194748d92790a3573050fa9389d8c9214bc35c8da32fb46c14839ae7dc74ea1acfb35ca745c25a293)
(k 8 12 0xfd1159d9fcd64644656309163157dccd031fa27aa12262a4253f47c7d8e6424ff270d7038091b40d8a7b28280a0a68a12455f61a2fb3f835cccd14248abed2e2966b23a82a2b2b42606931a2485ea44844d0549a84898a8358b23ca9449a8435a0a898082667ec64d6a562a2c9784f4f7157792b04b3edfaef1de42e4227b15589fc4a489465fa57cfe21c9ec853e10f3d09e974878a84b974878cbf5de8b9984b8ff1f13dab889cd4fb20a7ecf4fe9f0ab9cc9e92a977ebbc4f5ea4144bbf4909223d497195fa4f979054cd1526a629fa8ccf53e2324662a32652224652d444b267afd77a2e36a7))))
(br 125
(br 69
(k 9 14 0x44c9110380a94779fe295fa1f6123fc1a5febd226ef8da9c529ea9391377889a4477a9606c50fa22b0511313488ed11d80a2a3b6073b52b44314d18da062c477a321a2c58ec6c26648b163b0312a23b0123b1962bf54a465177a8225013d51939af42a60ad184b3c52cf22d60a504b5898d13bc2dda3130bd4fa0e344ef5b9e66611393897b3c8ca9e7e1ad1325666bd1335bb461214e25ea949cfc27d27271195e9de232ef3588caa49f1deb73c8a717a77add2b337e882a7aa70a782b3c12aa96788c98b53539cc6789f99f119e87797a31a9e5f331de224c54f9193bd4f138d82451315044a7a8c9ad1f010d682b144e89f3be6649adc4049996a2a5fb3d3c9014452a2d60acf81b5c7792b474fa4cdae24f0145c99a26ef34522049c550ba491542e6245e032719293bd4999072dd268bb5dfa4cccf24e9d84858ccca724e415fe93247172267fbbc24cc533d3e3d5424eb4636192931015a8fb09202498b56784eade66d70de35d094ee2a5898a2473b8086b16e8916ec527462909928fd80ac666475096784951394c14928c589c442247192c250149a4606bf)
(br 73
(k 9 14 0xd720a6bbf48c8bf8e91d8a85c9ce0b271725f99e2e60b1b22a809727a85b98e3a678a13d4263475b9394c51a7eae60af717e475053d47abf6360b78e8cf2de0a252bf7eae4f57ba543ddea52d1b1faf75c88da947e92b8d92b7bae59e12b0912e2328ab3e7efd6baa444d055b9135f8796b8b7938d71af054b8bf0a999b3c469059992eb78484251a44cf5508f27541447cff27cd623e5f82a5c5c9ea415228e85c9ea751430539afc3b446c15721ce3a1ce122e47d2449c9648511b0989b3e362444a5dab922b092223abd45cc148290545498bd4ea0c7114153e9590580afc88a2a84854c44509532989b3deed10b58985f20b270ef1324e89b1484a0ad1488fd05bafc743de3a93a267515329094c74bf055c8c916b1d1fab90f74563a88a0a494b944e52911055c8754a4389295cc163a23b2524b292aa8ec16127305b8e75f95a66a1a5e20b192de1223a48d0d2f8996d7e3f47ec643f416e224be029cb1495c654a0e7294e4a3a96689055496c344a9a8a0a7e9c5731d1723152218a912791906752b144b447c7572a92dc4c5c9a28c953096782fcb799c741d53e679414a57f0915f1d53e41c912862de669f96d7e29450b14a967c442e5018e9294467a4452a33d29252a11114766694a7e5b5fbf4489194a47eb3d7223d624dc675bc15af03)
(k 8 13 0x5c9eafd17a5c92a68c2433c7f849fad716e7784fadc5bc25a219ea535c5c8bd679aefd12a4643d519978b1678954fb5d7a2dccf68c252f330b94a87a9014151d95ae53e22a84a945ca7da22e4476022bab9829057aa545c9eaa90f58887f27e2627e12294918ab456ef720a9e98a8aa02404da4f5fa4f488a12b123d07998999fa3f49e464b12db5c7e8b6a51333f4e651d3f414f72dae45888cae4d74266612aa52c5222c5fa976785b1da6296244cce0ed4793f1d163094bd1c2e5da2558a424d75892f33897c75094bccc256b98ea2684bdd6f03)))
(br 129
(br 73
(br 107
(k 9 14 0x9ac047ecf415ecf92c144f4d15799f131116797e16f2582857c1cd62bc9f21c99416268b0711ae2a8e8cf1fa87a132919e4cd8a33c997ec760226acf2bc94adc2fcb74311a4758a6b11a0da68ca56e1dcd162c164a4951d17e57ca42fe522359f09068b163a33e6b0108b5b98a2bda30589d2c90a7a50d015f9434390f06b68abc1ae6ea1afe523f48c97f014c8245a2af2fcaba8e1b66f1982c2c8992a9e8a52baa192854a244755e52a541a4a54759ea14595d29424a94d5cb6b109496d62b712a3593d454c62d3250b15bd7652af14a57b3cfa14abf13d1b5213a87d94abc8c8a52bd8a54b3da21119ea3292ac49a925888eac50c55895f2925222c7d888b6cd5299281c4a94ab45258eb3de22431d2425fc541f6422bca15f862a171d4a9d45ca1c4a87d2e4955786b5fca45fa65fa15e8e92942d722c44aabcdf250c5224955ba2c578bf5ca642456e216949b49157b460b2b)
(k 9 13 0x76cac3b637072125751b76c4c0d6959590f2d482a56831ae2646e0eaf05a98d19236564a5192d418d6b111321ac775ac049691b46c24a18489ae4e2866a54bb6261da84c6e0ecf20e5c9fe13eed22e2611f1908e9f5072b0a798e5646d298c91607b90cf5db132561db130d71d3aa53075784851949d4a3b57257cac15e6b4948d8d6ed8ec1c5295e4c82dc4495c0452c85db1367b142e4be4251e7f882bfe264751311923a94b160e6b23a3684756f2b202166570b5aa3c8283e98b1325282929416431d958f721d2926e95c1616835788ca4e2bc294b65aa3e3b2b06b8486b46e3b0720aa38a911a629ae96314415425f08c99d4a3155e6b9584f11d5297c5aabc938eda198a918dc4d9ed1212426360d74b2ae5ac6c82c2e3a4442e60a88c9c5762282bfc4894a42c82b155e3b5731d9590b1931b14a5c9fe33d0b17257ccc57ca63b2b8c82bcd74b19e7e8b976cac94c6c92916454a1ca637098390922c48c2c769fa2866a2bb1111f35938b711e5bae4af14a57932558ecac2464e284992e4a58e883cd48b42e12297071225a9da9eb4495a5e839b55e6b80847cd452b145c94a3155e19e94a0a4f25876c94abc64abb14b72b22a2d63a489922e45918b1d324761f48484eca4fa4f259093443ec64c52dc6c76a024f4ed45423b294556f5d0b594a2b1b3e90522b1b5088e8ea7d20a9162a2e26bf))
(br 107
(k 9 14 0x1fa266bd3f6329ea7c324d6a38892556e22441512b71578d8d6bf8a8b72127e96ebf99a7477a8e20d132bcb79d89f11eaf12ab72745f96e899984aadcae11d1598caf49aa22912951e4ee0e9f2225293b83abcd70123a2326b45d4a4cd7e4ec7b41c464d18995c445224854a6b1111c52183ccd5e52d3b09d94a765751c12c5b10c4f98e7694ccd6ec50fd4f5325e90120b1927a82b447ea024961288a54ea46c8d1ed29233170fd9e9d494a728cc158a14ac51066291d449e41d5a244a54628952253b055b8991328f09d92a02b525288a0248519829378da8495add7f0b1a21f43ead4a59e91d1526285acf5de2952b1116b059589090ea927a90a96322d49390b8ea42a58090527a92909809944854262c1c54a6a82a3a8492152c649ea0a894f9194ac2550548656486331b27a444fd4a91b4ae4307578d1082a12959c53a4cc949da6a4cc044d60288a364653d82a857ecf)
(k 9 15 0x46441e7a8cac44787e9ae0f0104a6270776a844f50547842d2a8f1078c9de3be166b809071531329643a42484913594789bbddad10fd809224192f21e488da2463a7ea3e560d73b13946e421ee0a65090bb5059db45de0f7330c64f9ac88a029ca1e44482ce52246e42652431903f5285f3db46264ec2b26389ccc2d30146676949ae0ec52164654a42dfe89877c2c8914a23e5683890bfdde294529f626ed6889ba5683256839010f32177a9442d051de5727105478ee85a0f1d083a387d2444fa0c14a659c9128f99c4d8ab712747476a3b015295e2bda22a41ad4a2429d9ad5ec583890a22809a28c9119580cb3d4ad8a68c8431643012027ec6676a577b3c47492a33094e96276892c758a809061f5551daa1122c51624554262c6c9a888a458b4b89848a13553251d15e2be3a84c042c6122c4c557a0c578b715ec58e8af8087d285922c49d16e8920288b15220b7809424458a914fc4c629051fa82c45222bc629426913a7d14182a22918987ec8505445fe1425ba249d12257b163b2b998b1314446ba7ec04266031d11d8a9da1927d46562ff1a28c88711a9180c24344ef7698a3244663a7ea648e9117ea4602af358192a1a49a28cbfc80c24326360db191330147abc4264a77850a341ae129d11b3515d628d6fd16a5bc76029185888bbcae9fb01099286031d04fcd60e8c89f80c259ebf)))
(k 9 13 0x829ae0eaf15e43a0a4158aa71072527d5794243c8721f0553b5c3e942629058c893bb62620eaf24ea16b8851432780afc4157210562c1d5e41501538af22c7ecf5076b9011af0520282abc57a3a64a026ba2c3a93282bdd7e24e2e4d7948b982adc78a4e265eebf1721e4b93a93214e751ea80a65e21aefd2baf194894d7527132f182abe56951093b529213055c876a0c95a3c8391676b155e21c754144ade28c88cc760ac512a7b90e4c887c760af55390904ccae1ef5121458994a42e55f2195bf5aea912746c8ed2c78cf5131ea898f595bdc4adef290737a88ea9d223dd726bc156e2d5291228aa1c8a9e2994148a9e2244d7948b527f07439094748e9226ba860a4ca2c3d4b93a905488f141656f75f8bf455093dc5f9ee8a9e47bad49ea3af106b23e728088a87578bb478a2a7db8a1c5a8b58083acf51d1064f55d3a9f5e32923a96a0211e794b5da1d45927aa1a566b23c4f6567d78a6490a1240478a2b2b9e92b9680eaa720e7f433163a50c96d4d156bc155ed1)))))))
(br 120
(br 101
(br 81
(br 89
(k 8 13 0x23e67c9c5399f0f23e7fcec37894c0467c661233c67cedea3d49da8709878f54264f0b276939278f93b14368c2e1e424679df012528e8cf91c2cabc4c859de4745ec059f2713b8094e26abd2653b85891a772167c3dea3b45e9bc2f6123bc9c1be162473553c3dfe6910133e4e26b3b404a733e1e2470f11e23d9f278584093231a743bd33231013b831a753f3b0de4ec2dfe13e9d23493c2e2643c2c49f8f99f2711e264de6785ea3ccf9393587c2e127d24e4263e15a44c7d191da8f94e8d899012b44260256c9e1687084c9e264043693a3ea6b09678a907d3b676fd05898d3e19d0967c9e3e7f8b129c54a32cf0b12763e5389d94e812359f358791f33c4c90167c8dded7)
(br 119
(k 8 11 0x3f5051371d10b3e88b236879f562f523e4f61e44636d723606656b5e3e16a5ecce023d6169707fc6e3e2f48b80887af52d1225e96b1b85cc44d9ae35e5213a80b5c7f936995a892b5c27bd47e9ea275af2910f6b93d7f9ea995888ec049b2020fa6892e16f521649e02ff5ec8c80880afc68af4ad9390b1a2bd126ad2369b8e919524990fabd42c17a7d4fa3a5254156c6dfe27499a367d07d9189399ab4459234e8878dad5af152163f6364064e34453e16bf2369b8e8b1c8d0520a48e02b56b90513b1108f1f4d788a025ec8c5e89cac68eaf4b199c2deacf)
(k 9 16 0x48afc8488fa1c84b5c809d27d8a8f54243a4fa849464635cf51193a4da4e925404f53ec259eb1087a259e1316b942b58f8d74263213b36a44454cf84b5dd21ae7eac5eaa902449b4cafc76952b516a97988e91370103ea7e028c9eab19187d35c9b142137013eac448afc5897e2c4fa9f1d2a98a84c9629b093952a15ab5c1365927d62f567c848fa1e1f487bd4ad21ea72a6758586721e89a2d0980826e3ead4649aa3a42cfa4dba48e8a72127d1629b212919ac044e9538589d0fa4da2d0913584a44a9aba9980bd4859091f4ad8f853a6e3226a7d2169b7489a83fcd6127d0ff4bd4e4bcfe8f953aba6c4266a9180946463d487a3f091ea4269e46453bd61e2463f0b13b56c85a1f437abdc26d0b43c4fc7cce475ee4d613014b90b23a98a9252626a124e8589126c878fab421d5b191223dcfa1ff490f745a6cd21a63226d194c856c9d1906b48cd613018a880a4485a0220237cd63a9b2164d9358c93b42d231199cd4c58cd5d24644dc8d0b10b3e855d37234090b48cd603092128e849d170109b2466a0fb3593c264659c4252353858a70793ecd61ef567af426e3a26c3ea3ab5849ea47d0104d4febd7ac3c948f57b90f80a3f094b8948898f8ad7bc24848bf7bc4c1cc91539ef0f048afea646d270e63e9230f3b88e992b51224dafd130b9889126c4dad4849097a89b4e880a6d4ebd91855a7480af4c908e95a2b50f899fc5ea7e4e859f44ee3e858ad32626870bd2b64e5485fc4e169115a3b5322033548d7a4250b64a6e2a40426e3e27e370913649c9393d230b087a743ec7612b5042cd7358093642c22e02918e937216245371f24e85891a0497a466b012022048726d3b1984849e132324e1f66aa1c3c59c9f0b7aaf59ed1)))
(br 75
(k 9 17 0x3b52a6885abf4bd3b476b14d19085e9a3157bc7c2d5faef22a96ba42d4ad7788aab5a24848abdd7b011218392b7e89ca0279c84548a95696b2b7ba6c42e560cf509a321255de486021de68addd23a50121654cadee3a479901908830e95e96af395bdd371d082ab443d56266f356a565622cab26679879c059eb59087920aad0e93f5058f93348e2a222894159e11240917331d32380ad5de08cc866619f218dbf48f92f25462c866707049c7c24e526f9e88f89337cf5de27a4ec7e4233c8d93b212566b0f5488a8b58fbf42d490a663f0523e3be83010379e477c163e4d45a9331f4e8a0d0d26485234ad4f0f59b5c4149da461ec3cca475416668b1239090595a9d520f2ef2a55618a8b116ef1eed15b84ce0ac52548290f7baa44158a8087d8592f254314df0599bbd5a1057bcad1b12b37a6a9899f0f19e77c2c3ca6a8593595a0c8d90b3dccf87907430f733e560fab39e53e232879e487aa6b22b494a44ba22ca74089f0a95390f6299f2b236ef3783ca7c3dce940a9c6294ea99accc4852f3be02859214d4ef1523cb160e09f90c050b9389f18aef8d869264a91e433cc590ba61f235e8c520a68c042669f0b2424ae0a0f33b6283cd052b498954144cc8d4e044caeea4ad354ed3e170f59bd45249f47d0f5989f123692327ab3c7aa2b1b3dc858ad8a9eb272624be324bcf77a8f713e918083fc2cf733c59c05d33522a25421e6648ab63e4be323dd0b33c9f7492f3a4f780d4d7a47c41ca759e6648e3e9511d5a89323e8aa1d5a10e7f26cb75ecbc27c49c8749ab63f0517a4ea2a27d9e27e3ee90bd2b64e15b538fbdda309)
(br 84
(br 123
(k 7 13 0x4744265a8ea444ac863f93345bd43243267a8e9a5fe0ea4498b2d10b95c75222b490c7490a2653e1623ab5485ff2b4d8c9414245a299c2d090a795a4299c744ed43908aeab6570f7acc42453bb1856a46a62b49b798f323a9123a79a6dd223ca711e37a6e5634444956284d12b5262b48d53821cad1e344fe474bd234a987f9bab5169111623e569b89c54425d2cf)
(br 135
(k 8 13 0x23a4e89d67b444add213a53ace3213d4755d74c2c74a9c53b16621328492153c642373d53b44d2ff1624f54e6289329cc59882cac4a7116c58390942c45a9d6613a58a64d112b59a2644cfea714e414bd628fd1669d2f5628b2f8e929c538bd45b14545091a29d85acc62a7a14ec599c1ce6f515d475d222449c84b13a4ce34444cfeab22699a7c2d87f3191d39a9c8399e4ad214d662938d87526224e27292c42c5fac5121988aecc626235d31533d1629c8933d3584a445591e5049ea65261bc735388a92f4467a931119eb3d162751d18a4e99e3f8994991b2754e29c9333d173d9093145447c8cb30792568ba0a4dde22c9d18a5d1076289329d6667a5429e7a4eac66ad7)
(k 9 14 0x44c3a63a5e95a47c68c1ce709111426461ce0e89bd427e0e3d44fc1e4277b5c839110b12f497ab60f0912d88c4d222232317a588b1243051e58b077a91329e13e5e25412298a4d8b2167c1dae8b15a7a9133a56a25a913d5a223a5e95a9135e1223f0542447ce9a985aa3e570b0d78f9de4995323ed15b844a12b5264d147c546b89323e12cf0d78f8d14261667acce64cc7e91362cc43a56222289bd58b231fa498f55898ab31fe484b115b133a5223cdaf15109489096bb3d172702261268a453e2250934444ad536505090d24d9292baa99d31548b444c5fe77ad4cf4984d4c6a70635391d498ab24c98a9dea690ff688f59092a1fa5ebd562475d225b070ad68c5626910f542474c764618a6d2a6475df152130733d26456269b0ef91a261132c66684a7ca629cc6d73f88f9df0b3147fa12932127f9faa7068a44d78f89b35ca79591d35ddf151ea8489b0b23a9229329dfe2a69b2a6ab6bc1c344ef3a5074890926ca76bb3ce631474877bf4ff2fc8c6296239862a7d3642513162fd4895344d336ba248484f2c5ea29e624f54244c27e66f56284fb15af071fe27ca71d2899fd362c44495a5098b133a5224cd136bc547ea3a31507488e984890bf4b56bb3d171b)))
(br 90
(k 9 16 0x107589932506ba9c3fcfab11074e92920ef35399e9126cb22743ea9c9b648989af274cc047b87b266021a499768fd26e460592657f273f62a3f60e1232735d9ea127a80a4626d278aba44d94e2931524e87a373133c45a623dc8b8ac4c3f89499e9143cf345c1d422128b13a4c8bf8489913284c54cf398a110e48a651727055cac8b488a1ac6130f1320fb534d6124750967bde0221ea726c991fe4dc8dd2bd04792667246498934cccf39a764e22a98a4cb13a448d152c49d47956d7878cf1128a99e87a4c8799f2321e33e3a43daf334581264d49395c550b4dcc45f9371d07f16274c8d36262991629ea24e949bfc4e9628a99ed78dbbc41c8b8990715b6720ecf1058fd4c2b56e41e6a10e7fa999e8b849131ff510938aa74568cf4ec24245568487490e49957154e9cc8a99e127155691522aff44c8aa4a899d3094ea2e4e0ad498cf2fc734ec2422c749cd4e212749d48ac1526ff11d448ad275358385fc259e22c2dd161fc67a2d26bf06322d6f1313ae98aa44415fe848224c98fbfc1fdd25fc2e6291824d7f5713a44926670ae53a2c649fe2a9b8d8a70899fd567d14e849cc0fe67aaca790859cfeab29e26275d291878931928712643c5424d5a10f354ec2411343256a1274c64c6262b51549bfc5b494ab6624259e15a931498596f138aa44226ad033a4e0a3fe272b9892b257138aa6deed110b19d094499e20a74bfcd74e87f9ae9d24c265aecf45824ca733d167d10b3a53a3a54e849cc8f839c7d3a13321678894ac8b53b5e1eb3)
(br 123
(k 6 9 0x3ccd10b74d92b44d7e44c8b0d24ca13013157a1fe84a26bd136418899fd26ad68c54558e9242f5589a23a487bd57acf)
(br 135
(k 8 12 0x2ac4950141cfa33deab106bc1ccf558ff35d1353901315131564d4fd58a444ccc556923232cf58bd53f2b063898e97a95641ccf1ea1fcfa9f2327aa2d6229c91a0e8b5bc8453a2a84845b144ca13014889918a74a2c74a9c90a6b0705f9987353b3deabd26a74aaa9284cd6ee98e8569633315941d62559f44ed6e58a2c24a90c8d62997a899c545bc8daeef0cf1d2a77a83ca264aa7d222269f5688aa3a9aa44f555b44484d19398a256a708eba5a24cc2c4490518e7249d0b4c9f4459013a6ba4ad35929a5fe3a40693bc051958cd6124941a4633c9f485b442fa266793544c449332b5396c4989344d2319f3b2f89acac67cecd28b15634676539191a343678accac68cd616737a849c9d1907b22d4eb723e49bbc2c4ee8f83f4cf4149925678409cc8b53cac2c63e499096789553cd5aeb3)
(k 9 14 0x1eb071ea3d484c1e6a9f080c1e1248c91a65eabd0a997b077a91520f5333e1289b4456849c1c24e0e9195a7d345ea2b5aeef0ad8e89ac25e62b509080bbd625682fc049ac257af591877ac4ad1fa62af43f53524e4288afc465a22fcbd9ac24d783880a8e6bc64c51a22dcc53d8bf49c1e268b2a62fe5617eab688bd1a2ab778ab344bd3bd9e23acf24a4c9a22cbfc67c24909fa7799ed75987aac4678b12dd3f211d27a932bd0f52fcad9990545532ef19e12639d4c2b613330a156c4e2ad13f85bccc3a5ea5696e2029118a475d2f55ec8c3e9425b8d1314a15e9330fb135f899bbcd156c543d5095e8f558b3c165fe4259e1d289a0a8f20aff3bc84a0acf3682dcb2ff1117ab3e420b2f535dfab345c9c5585b94ef542456bfcc6053bd57a7f09b23aa75ebfc495197f87d3a4c57a9ae9f13d4cd3e3d4ff458d14dbbe4635c74c7462cd42272b62af4495fe6bbbc5f8649fc9f1264fafe121267f2f449afdfed18a85ea6cab1222acfa47cc69f1ea84a4c1f562558d73248996e9f9097a18c9344da23d5de7f121918345213fd4e262aa9127cad234a131834652911152ca324cbfc4c8bf94bd50949a2c7a8b1325fe116ff909a23d5de738383a57b1d0bf3e97a0e649afda3090735390958b5d9f1b)))))))
(br 89
(br 87
(br 133
(br 135
(k 8 13 0x12141462853a9ec59ebbc2b44eb463a0a7778c9a79a32914e77c8468c767a29467d64a796b4595ba43256a768adce5294f55a243436895727a9ad455d2b616b213a6af450cfae9a35995c0427a4ad3e4e147394d467cf646286e90a39ca7b5b27a958e821d4e68cf4e92730595bd44c95750d210e223a812fba54e42495a86a767895d14a2c5c9dbb4418813a54e18430d152b4f6293d27695a6a9ed5c4e94e95ab7390a39aa7a3a4a38ed0da319)
(br 90
(k 7 12 0x29255e7a79c1cef127a4845593494a60e77ab4292a32fcb224ebf848814e443ca5421ac678d630a845f9c45193d47476d157e5911d40ab53219ca327a27b57959ad93011265693a1e6809c57a14e8d64ba44a55a6483ec55059582ca74519f5050812a927ac929164c93ecf6024a4c90e228c6b3ec0434c4e3ad1)
(k 9 18 0x53a04995e923aece43251a5697b2912a40421c9580d2c6294e84ba51a25446461849a23d54ee95ecd48cbb48c8997a98a3d449c4da32d2324ad3229713539da49c7acb49ba269dc652968cf483896a53073bd5a33c3ccad4cafe322569908125532cf2265fb260219267c7449ab44754ebd7488cd3d17119539da8b88bc64e99f9193a6065f27276cec0e23cab4f62528cd3de645d3f83a2d8a2b4404ad4ca4ced1de7a88d2b60274b2479af47992b7a822de6bd74810e819c9327d23602cf0bd3ce329490729ef34588d2f54e1bc8d227191e695a525d227398b9dac524d14509de22c67a860e19caaa72ef41d2b07d9da2e76b258a1327699c2e2813e93a6797a33cbd53a2e76a0cf38c829de73d13214ec94697a4e9a4ae93aa514e29d7b451324594f1d74895a7b1d23b45046d1439c76ae9fa9c2fe8e092649432b266af5d08da290739c5c6487b5fbb6024ed590aca74a541a0357142264a119ea59593d475526923213b4753e562871d80c0c3262680bb5a32114252880a32ed1d2829e61762e9d40893c053245c5fa6f092644048eba4f5849329d1d2092818c891a96817aa9d7a233393cc8cc749c94f8ebd44264e8b95d45e864f5199bc059e11a1026b1855b013d59249ca189d9bc7420e8648d2d4a41e6af1d49eb6f509d13b4ed5d0653d375694f13b5729e3b1917a4852d769290f73b4ec4c768fa1f4308d6855e8358c31d3b54a23a9e9855a5453b4ec05a2a30a2b165664890a3a9b127476432b28b0722e76afe0214f41e7e8b27ea70c94067e95a645fc5deafd)))
(br 103
(k 9 14 0x212d123a6b9fb191fa234991ae9614f7ea8d162ae88b5d36f5085aba963f44dd0c52dea688a1242994dd5cf2137431ea4dd5d2a0fb190f216532fd13d464f52da342f66e2128ecdc7691a4cb5eae9b51c041cd2a35890c049ec3d16242d7243014d8731ae486029b2028b2026ba5c1c8c8a4c244967a8cc3dd21218ca7ad71191e4992d9164dc8e0214b91a77452d49da1e48d25a5cd422d25a2c860ef313d4c84e9c4c5688b527a5ea3a9398ad1808d70fd6ba2c13a529468321da20fdb3a9ef3072a34594317aa33592534490d3cf73b8c92122c91895525014266a28a959693592d2c399061cc834a9674391627b19494f627ab3c64c52d44cbf4d73b83c0c24e7ac5e021a292cb60e0f274c0454c14b623ad11a305132236328e846a7e2f0122e92880c5c81a972524c1e8a4143d54e315a292c1c255ae8c98a57d273164a4f45293b494948368c0c51ca728f2528b5d469591024cbd57a14ad18ec064240d0508d92c1c8e8999392943a0b0120683a0ad15a854c1441602b522a5667a1e64694a6a4f60ad114520294cd52a74a0b1709a975424a932254fa21c95414e9469270b63dbd53b2512a3c93b689457487924ae9116956b8748f2c57ad761f2b)
(br 98
(k 9 15 0x3d5451ea29ec693bf4020dd2bda2b4474c963213f6b1ee42ff0d14954b359261fa7353c1c1c4814783e91741129a2c95264f4548bd408817a92c54c14a29529553c3c4a95a45d922560208ca06569553901076c06772115a80c9c808c983d2cd72312522e4e1aca18959927d3b4ce3dda67624e1e45c2b9191e4c935cedfa1d33b25645e022349b6495c1927d1e44da055a27c95af52a1173b45d4a6b1a293a2c0c254d6214f64d849ab494c069626c8b1ac7b15293818465259d87b9485293e6b24e0f030d63392b4060e293114ecbd11b293dd2c0fa76a0494a4ca5a54d610b7b11a2f53f4b3d8649f44293d4a4fad14dd5c923445e89f8bd1480a4a9d8d1948812a4689a60a2047d2342365301a2d2c4b59245d194b43e91b297a85751b290f33927691c5603572d9070a7469ec6713b1ec9381a0c2748dae9db0128a4947d45ced408ed68a7c3e88d968811368d76b264214e252a0cad265b09383a2e1f13087ba495a2f13ad889d151612b192ae29689a34ada2c048cbf4ae257132274121e898ad50547a2c952645d0f41c45c4c232952034ba2cad4ef3)
(br 83
(k 7 11 0x41c64809213bd9268a1e7b22c8093d0f6a96893d27aef2a49e91792a528d64d2c2034b8b92122e2624a2d66b4b83bcc5e832546f5146d1ad883c04f506b3e91a1f48d8087d235eac90809ace254b46972304a9649a91a692271923a99808997a883a268d08d9ebd47e94a0d643ad4fa21d1b01648b52429d23a4566a44e32bd0ff10f0f3891343d0554cf5a32b)
(br 118
(k 6 10 0x13b4092b01121809216890720f01a59ac51894a4c6b8389ba2e9186b9da6e03031422060252480c86322344851b0114946952ad648909ed0f0992763a276021f5920b6519f55a9b10a3daa5a313)
(k 9 14 0x56d0723a83d2c68c9c908ad085ab946bd16a242b53e8d156b253617a4e55a9eb46320a3378a340af64f131323e95a7e8ad25690a64efa589a86bd5d36939f4a523a4f48ca8d273ea6451a9693ab5a2146850692af19519094aa04519073be963464e995ec8c5a8a532426d92b53e87b17e68c8468a8c68ad63a24eb50c94da3293d155a3449913677a8c4091d4cad57a2644caf49da56c97ec0c408fa2047d8984650740c048cba440845632812db46760e246903134d89b08f8796ae916a7eafc6896a3a4bf2dd1e562348ca2644e56bd0d181a267b12128e2644de695c543892740c4dc4c74cad02136815f840afc9da42791234da8da3012b8f54642663293c041ec814d9014a63293b448c9ea1eb172d44dc24998088489396ca380d6c4053693b5c5660213b89ab7572d84d525abc05471968c8c8a9234843e902b5809172029ea65fa48d21102b5a58fd0fab50812656a7ec564f2b1d2689234c8d13d84caf44c94a3db444da8c3bd02b516a4ad32fd80c0cd69d105a2a1e32456b44b52725aa1c7fa3a990b568c16021a3453f4b543e5224a93d04938b58ea641ae56d0c95c1d325a85696b014945691ae9648a912b388faad153212d5a329818878d193d042d5331d24f05256a5941438d11deb54c8d182c5435cad4c91d1f4a90ef92a34ad648850e224ab4464b69d0b645aa5a20fa5255ac9136d15aca6262332b41d1320e8990f74b248990744d0f49e4a8c9d3152068992523a992d65641d2b25690c4d27127748a2cad2149e26b564c05e693))))))
(br 81
(br 133
(k 9 17 0x8932456a944e84c5154092c849ed127d033a5a4d29e622b4c98495b29e3a2743b55a6484e9f63b1f0fa44992225e6bf89b4433c47c4d3623c8eafc8eb3d4ae922e68887294a8913475a24c51d5ea6c6897b098f9134ec1ecbd9b9294c63e9b5f890a3e98a94345371d07da28893449b8ec259f012265f89ac059e2b48ba52c90949a29d8994e4d52b1da7896a531711329e3a649294e602d18fbd4989ea22c3991645c873c8cef58095aef09d89909475d24d46495b297a91713684c044b62ef511d84a0229deabd23a4061229c45d29a1a77017ab451e4851d2468ec24f51679091948e13017f89c93779c2435c748c82f66b1984835a963ae909b8e93b2469aa6d672ba8ecde13010a7a0ca79c8a726e3a0b3cd62e792470980bd59e1394759e7908b96f297a89b2de3a9d22f2d77d5ca188ea569e08984bce6e212cf6888ca470910690a46ff74890a32cf2871d17e4ed9f098089d4b4ad099a188ca769f1d77c0c1e68e9f49a2542b51d84cddd23245f91d67d6c64a55ea1bc5ea2e8f2fe2614abf1164ead4224f5678a55fc5c4797e2f59ed10bd3fc56d7acf2fe6a26acf47d378ec26032714a2750610f095391d465310bd34bfc871398c88ba2662a5749173b4d1286ff28a0f3439ac26027793d4e48483c963095e99f3517aef11d9d93b9888493b439ac5c4067a13b439a88ed0c53c7c3ed6e7207719d135b2b6a798b45eb0f)
(br 129
(k 7 11 0x35c2f5d2b1226ed13626d3b5fc045f8ef589da35c9ba4e9dafcef809ac8489da9459e76a3c263208d9da9428b3b46c2602475de4244053d93a2c424fd809df4b0897ea4a1f4459323e89d68a0c459a30114a9693b258ccedaecf)
(k 9 15 0x13b528d1405368f3fc2b6121a3093d4d70aba967614b5b939276bc053e3b45ec05fe274b10f5a5c05de6b1ae1a3359d88e93b091a2588d14945ea553af50812648d2a4b784b5cef0d1849ea7e9de6b8d12f44e8bd849bc275a25ea3c688b15e99d3701a5c7c2034b0bd87a2dea43c8f9013d4d187d2e1221e43e134b6ba9c9d91f465254eda22360224e8d11ad13e82351d84ba424a8d4f9062a63a4961ed11214d4d18ea1222e4e2923a66a892af19084cd51ad19dc054a20284c9c8e9278788b9a27911b0980d2c87a9e405de53cef93a2c27d0f11684c051a57480c5dfb3b7a84c91b0922284c9c5491a24b0935d2c2346780cedae2135735c2da8a97b098f91d23c1e51e9b9af09abc0536cf024acf52c3c49c87a4f1967c25a2068b3d4b0f09b43d2767c25d222f090cf47d1a7ea9426b0967a6c52a124f90967a3f27808939acbf47c26aa59370991868c0492c24929a3211fa236134993b3daef32027694e7781f4b74f9acefad88ca7c8f1194f91e5b0b72957e57068c653e10952b44ff5b9ae76274b13b50117e47d6c8a96276856bb4409bcd14e95c3b509274809e4de6b4d8ed23c64909809af1f11e4fd7c768b14051e4057e09d68c74275a2ad324509172f6db018fa6c538f53463ea92528f88e9931f4d91f529056badc6b8ad7abbe964244269277c7c459092129f35c043588f3bd16b10fa52942293095b8bf3bd169d9388d3bc275a23b49d90cec77a7614ab73beb68b109276962a4b79dc7c0f6d1848691525b9df4b45a9e1f13)))
(br 75
(k 9 16 0x7fa125b1fe41c5ba1f5b7aa2c315ea8483f602f558884a54b121e849095896e3e3bcd73b15a648ef80884a5484ac63e9b0d7538315a2346029b14e7eb5c2a5433160a808a77ebd63e47c6294e80a2226e3ef50d12d63ed7838ed314a727a80d0d077f8414958fbd4688d162bfc20b177a8b520ad17fc064e14ed1314498b14154f0112620ad153b5c498990c92a8c962d0448444c1602d18f864a55051fab153bd61f2b1018490147d36035cf5a3012028489320b1f23f0168cfdaef308ba42c962844ba48b96b018e85e96e730b12f56e8b28a5a96274ab4406424cb25fe2ce9528ab1091d157a5aba61218a8340430ab4589d2c9094ac57a45d8a2c4e964d5c14ec94a8bdd6cb5a0e44a2e0a26464a9c5ba0e8b749b433858ab355255062651780853a2eb164bf5ea1fee917a4a85f254a7d24ce0fa9cdad571d26d568b10bee95249564bd423d1f84c064e1da25690d74ed80856a3abd74bfc438269cd6249c53d5b5ece53174c2413a4cdd495a2eba0891e48162899648992c57b75272888bd9a882bbd6e8ba791d4c4c9193358b858b244e9454d562bd84bd61f0b1de5898a47509809073a49dc043163274bfcd7a3858ba4c540450e5262a02ef09f84c1cd635d272ac345af2b498325fe46612e916784c045aa9e132c97fbbe1703)
(br 90
(k 9 12 0x7ec04e912653c1c809d3230d74e92635c878099ef31fe8e9e63fe0e324ad27b1d7785d2fc95a1e022948095b0919256bfdd30b06b8088fa744e8d701959493a4679092751f01858e92fc89a74899e6931130def3498bf35c041f549568ff17f136886f23cbf15aff74874a3c43bfcbf80c2c415e6778a58081ae0282bcdaecf45c9c344e9798ef8991f24c2a4439c5256bb3e56294809de87858e90ff20a43b5d4f2b1124e887539de08984a1e0242484a9c7fa75d30b399133a43a6169d10e9310735c839e71327868cad13227071a2f34385ec8cf313d236630b74a9c4ad0e4952b3cda24260e24b076bb3d170f21226e2626c35a34bf6b91d24b0917f1349892ba4bf2267488b26d7e9d1d21129b5f95c8985fc9e12136bf8ea4c2fd4a3e8bf398ef4593549c9aa4ebf849ae0224c84c1c22e2626abf84c05da3fd054747fa12e923aef24e2fe3a2fe1301858779a207179cee4a22602a5093afe030905b9d86b16e564951d1550924a9d3d9014ac9292595bcc2034b9a9fa2a67b0745b5d9f03)
(br 84
(k 9 14 0x414ff1d28aa32838c9314ed29ccf9196b23a56bbd0723ae914a7f8c92b5ea49858d12c4c533de74520e3fe467993d3143465a76a9495992ff1d268c76172120e6b853c8c64c2deafd1ae678d1316563d495a92d185889bd4ff33c68864bd56242c7ab24f310ead628f367d1442e7a5898a35cf34e91d3ccd767c84798cf778a7c2dea33daefd45c9c7a94a3147ebd5624ac68d2d3a4ac3dd2d124ad261a2769af2b678749a2a50953be96f5858ed3446892644c2a93b2b53bd46892b498d1256e967a944e9124ad9e2252b5392b49b5cb6264cf2126ba9c6899f3b1da688d13d42ab5c9d53cac27a8eba5fe3a474b454a344b13149fa9dea464d13fc68bd53a13af523a98ba6130b3984c53dbfba452bbc316622763a4c5fa88bd4779078997f227079590744de69312b888d721dfa3d51321e0e79a9c5fcf3749ae0879ac24d783b3d170f0d74252651d194f4e9588e9859da44c8990e44e0a931214e8ff476561ff3d74c2c51d294752d89bb5a2121415a2ff25a7e88cc2e2e6891376a958a25a778fd265178c92168a9483c249591941c9092b2b45b5d9f03)
(br 135
(k 9 13 0x899f4629d2495a2a512524a7b67b5c10255b16264ed4b33c629a313156498d18f89ac5c93c959f2b0be3e91753c3d9f6970b7a9194048b9a2e919f2b07d3ccec7b11990a26749a2ab52844e3e7b2ac55b44918ab1ee56cf6b99c6892a2554e818849a25892b1f28621335838f6cf9d8cf558b1344d70fa4c87968bd4315eaa7959193444663ae93fc465d30914e4662e849a246468ba4992f85599c7b23cf2f5859cc3461229c957a8cf6b87aa7a68c7e762b53d2823a6729ebd474b46b63449dc64ff12667b5e061d219ee968a95e60fa53b14ad8f31ec574ef438f8ae9ed4ed189849b144990553bfc485133a58a2651319ee968a9474a4a19e7b29da2d70ce498d18f89ac5c9eaa3256789953bd6565b2266b92b44d1e35d135b913798b74983da545eba48292b2b0b792a0e23cb79cc4cf35388eba4475d2ff233091d23d8bd3451e475195bbd6161eb2b1ea6b9ec84bcc95a124adae9dc1d9e8b)
(k 9 14 0x3d9094056f232126bbcc9191d42474bfc4a97ef58590935de64e5011d31d1015891d74c8c848e98e9aef31ae41dea17e575d30b8ecaed26d1ea808ff3151995867b5de625b2b20295c743a5075e9a2ff85c84465018e9fe12b2b7a9aefd2762dcd6679471fb1506b7fc0441501a093268c7e56344e93d468cac3463e47909345ff01858f5424ff11d4f6027ac8c5f8a547c4c6899e6bbcc2dcb2569ae35de63fc589d32305919dea476030b22aaaa4a3bc8f9cc4c689aef3b49b43b8966796e29495bd4ce6b8d133de72114a4048ba9f0b0ce47cadea6bbf5172711345d8a13294a4d7e4a4ed4f5a235d094754712584a3a939f901344e935d2b13e6b91884c64ef0b1929a2d767891a528e91341e5a4ec406126bd2e4b6f067a7d4a404cf6b9495648297f553ec9c42e5635e0e494749ecb7939cc62a52345da17f193a4ef8589dc646bcad9e44ca399f0935e0e4f1131a3091de68c7424d7e2fda2d79490924e6ba13251a249d7f1d8085fc950123a89b45da404ef3a6164951909dafe3292c241073b2c632276bf92b5d9f57368ef126bf27c3389eafe02226d14063a9b0bf809d21bc85afda21e58aa51164ec9b22c809ac94916935f8bf68b5c3458a768aba0e16ff18a265a24942667645c64939598cb45aecf9087d0b244a2ced08cc5d8a2565064ebf80a948cbfc22ebf8093d2771967b5dfb03)))))))
(br 85
(br 129
(k 9 14 0x4db144249b80a56d125684ba485868abd1d8098aef216426021ee688ed47603133bd6e3bced3dc68c04769a2af1da346162570b3b4f73e94274ddd7e2325f8ed68abca917e28e83958ef2fe4e89ddd8aa51a22bd8a17a4a52b4956ae9314858fe2570b57b453626626e4a80a331d1338ca02495d30915723a84ccda2a510b3b50168abd7e24b01314809294652d8588cc04c542e8aaf162808a562c9c3456e08b92add3a0935ba54bf808b512a5f8b22d536d185c75df3f0a9121a7abe5623a5295f2b689194042744ec76329593b80a941c63a49e4a80a457e24a68afc495012b2d15fc7424ea35f98aa577b3c5f9da2fe0225a8caa42fe6a9d628bf67851d62809da629ac3165a50462bb45fb4652314d1929fc1ad8acf22e2fcd194894bbe4a2fc35c04ed14a68a4d0e17f0133c8b8d192b14e212b5fac50133c8b9a2c590d155e314464b7316663bcbf49a2c6898a10ead0ad94c6d6a4a45a8fb3d17e6898b2518a56cb53a7f1da8090127c90d1d8a34451ca590b14d6504a1aa72918a68d1d26af8988f2f444e524a5258099ed108f99a02e91da15b29404cf15a496027f15594a02910359cd1333eab334eafe1307)
(br 137
(k 9 15 0x74a9ca90a58790757a5414a892744ead54629d1b0894e8d72949153a174b45bbc455074595e14aa32bc52bdc42d221f4a1404f78a90b2168ca760e8b27e42157504fa48a8c76cc457c1c57a962e20e8ac6c44a2a2b616a31260fb3d5893a528a3a862aaf77afc838894f8224fa7f77843c9ec860ea10be222bf3e9ae52a251614790a7c87bbc4f8a5965de27d0f28b174ad2a1649527c9ea2e43071177983e9e67945a955e1eea50be17e2a4492d2562665f90cf60e1e72d52a2c43d4a21f2b83bb552c521e43d1608352922893f90f0d77793e87a2c2961e799fd8a1ae8b1ea7f0933ec544cd0f459290ba49d05593fc1c458a9224fe1074187a9455e2a52883a2e6628f152943fc1e36bf4e83bd12d7085bbd12911da3f8f542d12a51267684e9f62a11d8593a911de859f5121da4e9dc832124e9f49693a8952afd4622a9d14a8391784ccc1fe1222a529fd3b0f08a9f4898487d224a54ea8c3bcfa4487f998ef27b3135e4e1dc5f107779215ba9e1e8b07f4cd3a22ca394a7f5395d4c4a58f88e9fca3a7cef8ac6d6a12924e4a9d18b2d18a948d72465aed13a1fced5083a8fea15b849a758a2443bd0ba39267d5ac548a9da938951c4629ac49d2b8aa3a316727da592d84a955ed10d12a4fe344a94585fa2d092dc84c05462fcc53bc2fcef518859dead3452234468b155f471012847d5f90b3bd5a2bc2bed68b6290f0ff055044887d3155f47689743155e2843fb44ad48ade2a13f331a25496b1b17e4f8fe2b4bf27e36464a905f2eb14b787a2c2f8d61eab11a27f25290b150b2e94b5babe0ebd)
(br 121
(k 7 11 0x27e52c7429e4a28e0211a3ecd4e983c2492a0a8384f51b334fd2780b5c8084bbdc4da0f0913f4da0eaf749012369b14e80a0f0968af48d9ee3467e3a62a528fd6b9331ee46da32584885a2f09216404a7c2da2a51fad75190121707202749174260ebd57afc27c8b11717345ae20e8b9a2a512b465177eb5d5204f97a54d165627ca96bc542172b4a88bcad1954a9422d259aa568bc1d5ec5)
(br 133
(k 9 14 0x29cf53a5071ea57b1440491519077682760274a4483abe42bf012287c5cbb357a96e0f2a51d28c8cf2965683abd8a24c83abc528a52462ea35fa5423ab77488f41c3d4af4190f1ee8352c5c52841a1ea58fa0eed62aa42fd5e404e9849ea18a74abc41d16f517f092e82bca38c8a32bd0980afc57b144048341d5e8e90184ba45191f2452e12e3f9012448345cce0ef59a90126caf1d30921253bd56ebd05b926918d91912241c852d0b5488c587cc54a1cc8b16ebd2fc4495ab529e53d4aa38e8568b12fd231b17a4d5394c58b0f10fa78bf2962ea37a8f52fc4994a9902c8f27d628839f506455474f1065194b1709b74ad55eef20e455079a92726687bd58a49c252f583ccc47417cba9149c6d7e0e648c7d0711d48a360e68987bbc20c41c3d4a4cd0f7ab1552084d25014794f330a51ae3e8393614b1d5393121e8dc75de731073fa3e4788dc75de935a821c95989012dd4a67c7c3e8834054a1129523b0148afc8784c53944adca3a869aa963a262bf0d644addeaef5190120c47d0c4662a25af5107194054abf05d2af1526acf2950624ea549cac4f62a4d52d1471d52bbc4192d7ac1d5ed1)
(k 9 16 0x17a8bbd467a12d123a26caf629a22bcc57acac4257a7a8a93d476a6d8a4944acec35c142260af516a568e24a9053b89516b054dc25a31f0bd74826e0b1d0a1ad5d216b058fc25a203aac57a977aa9c4d5176286b688e911574b454a2d443d52c5043a4353aa8b595a6e6213574b46121095889f14e6627c9753af44593e2f89f8b84d61e4f9c496a521ae6aaf12d8284ed4dd25f6889f53b15eb0710e4944557a6893f1f17a68d0d2b09f345ea22cd127e13073989511d84b45262548aa0ebd107454e629526d1578d13d44f90968c943456e9551afc539da242ed29d6e21e15290bb490a0ad18fa5caf628fd45c5ac1495a0e7ea13351fa5aa7a90bb59e51ca7152415a23462b1f082a6ad18f85acd662cf0344955797f07358c509762a5441d8aa91524e9222256ad18f8b73154e20ad11524a505689742d60e7ea1211a4ec1d09688b542553350b6aa58aed67d4ce60ed67abc589078f8ed29d8a264ed45d9e731da0738795eed62839bb4b567aa40b5679ed5e43d05038b3e0ab54b883afcc53b482a0f1f29c4d60e2bc912d60acf39b46860a787ba490adc4584a93f07398950f32124287b452e14956d125f2427123e87a5552c520e9e88b9096a2a562cf1163446892a5d2dce6bf99867aa4678b787b444f8cf68c943463e5f99e9551b5c14ac5578a72c46bb3c989ea568fd6bb152e0e998a447eb5c314fef522a6287ab14feaf068a5dea18a976b87a9aec557d0cc623a9d1aeb517a5b8bd2dd4f2914e5e8fd5ac7c8394a345ea4d4a0bf5116bb144c656b1a3a6bc5447444ad4c57eb3ce624417e917ea1f3118a1494f64a68c1e5288bd45aa5267a2b1d4982de3ed70cf4a931508cf6bbf48fbd546ef)))))
(br 81
(br 95
(br 103
(k 8 13 0x23ae9464fd1a23463a9b23aef0e98b9a22049f12527d3ad184844a7c957eb5c7ea028ca1235c7ea7e422028cc257a40418e6a4da330968bcc458e9132f5404488997a844c74914054a9509d3a52280a062e53ce910980a6c84a4480893c050220242522819abd57a24f014744a9e653cf7419f43ddea8089523a447aa3a4751f8091d8d9ee9b12279a020d68dc5e3aa5688a525280a66f504894b4f99c75df0b0f35292213a7d08385a9632094a2eaa9114f85c75de1fa49d0985a449da9602252849434c9fc1ae76495578dc649dc05af03)
(br 138
(k 8 11 0x2049b74c5cbd12549d317b8c927e1213e9d05bcdcff056bb4413291988898e9254c44494256d25197fbbc2847d4587d2dc9b1094d8fb195e83ea2d191425e89da254a2843d916896badc64a6da22bc9b0934593a7d11b4489b22c3dc6cfa50bfddf130d73f8e92c64ec053623235d3b80cd53e15e489174dc0484c657af322632453e62a4a062e2847d0fb195e82752224436a959226e8953e3ae923b1368868a6274a440fb49465fe89ab4a3933a7c75df0b)
(k 9 13 0x344689df1d1a30922e68b5c2028cc2440502d78b83fc2484a6da2f304da0612938488814dc25a277c2c8c891858811035725af74d8b712d4756e9120245e3a64a6c49d0b8290b8e9f5a249d3342ddf13112404ef203270fa48ccd1613244bb65a2bad10814493b76c5e12090a456f3b1018ba6dee4d5191aefd26c34440c5d36f7798f32123f5df2923e891fa2f4ef7fa9c3251d899a28bbde36123011331309933a3640513459537ba5422d361f5324891326a89a2cf6bd1928e8da226f320cfa0c944a2d361ee6d0c9969678ea2522d112a204993e9360eaf7489132447ba6d13170fa25a8948929a58ff26c44a4636ef85cc44f9a23fdde26a9f3463e7b8ed0fe4da647b8ed98cec4c8ed4045b936f79db44ef1199d8ed404f74dc5e261366889dcdd2574bdc23a9b89bb44d9092dc76a6e7701818ed0c974a030312244889648ed474a2d123280901819194c4418899b5932d09db3a071d68844c75de99202be87f2763a245012024eb266a4c43a59280cd448a022055b3b2b83f91e4192247512d10c23f91295076cc52dbe8914066a425190d632a24e98ea04971785880c5c92a03030d148603191352542772574c0c8bb45ee9b2628c92140c27cd71780bf489a3e3f9133084ec753526ebb92dbe8e99a92c958b89ba9f198189d2629da272d202406a24e931545131d68c2de6a5)))
(br 103
(k 9 13 0x6d85c248589b2124e50252820c9b409f66b0b8bba45382ecdd361faa71019a91f96a6d02f51361fc809ea2bcfa9bae93a46d3e2371912d84ba5524247d20c274fb2540606d709aa5222e034b2c7337a892c6daeef10922e167790b424859099290940c84c2e028f0f342e1257a9c1130b8ebbda2485032028b9018191b779f446d1640606549dea11318da2e81826a88cf5fb1b77a2449e0a49d1d26693c961229d2512546c1492c2636040c251f25236ef81b45aeb521208ca066b0985822f0b84a3c42d5e21e8d94c9ac6612a72128f88fc263629e8b1019ac5e169b7490b0abc24af85a0c49e124760647422e6f0985a3c46d0b21e124648ec2d5ea723a24484c051d8588fc1501123a7a6f0979a6da22543f90eab95e8fa0c809014087d9a8919a435a45168f116262812967bcd62e9b23e4c62e234a12c47491980a1e819a8af91a9dea34426b0b68c74476369b2724e4f2475394e83ccd51d23f39b1bd5debd)
(br 91
(k 9 15 0x8b10f45c2c4d93185af422d3648d4e11642d1f84a6ca98968589b2a4a191a9d7af5080a2d3626c98bfd4e2d49d25421e8b53a44af29413aff2be168faae7ba6e2614f232bc7ba6c579421a54e262ff2bd370b5e880c4c9b81ba414e295da94a5696404ed2844e864cc5da959d853bd4a109ec8d4e76a563623b0127a4263226c9d92a032381b5c528f5244a53b8f71931f4d887c748fc24879294163ef5538ed252a72530923e8ac15ae2bc53e127aa9c26e8b57a6c1a5ea4d8894894b1f858d78191d26c94936f50ee1f8774fa443dd4e3ddda4b51d3b5123dd364a5056bcc443e022bc9f47dee47d0f1eeaf948f7136a75ec8c5088b116a74880d2b545a9c46c8b5a90f64a243da36a16b90132537151ee768a2a3b0113653d06f70d79691f8ea2443d1f3dc87c64a99091f85bb676a589b443ca5a57896a24a73d8951ae878d799a251627aa72c468943154a64221f1f7a889294a5a6635d4e7b13344a2c8a8ada3f39a5a6d3a24e061eab113a952668aa84d110f8989f245fe4f5298e8d17a91d13123b3d5a9d468ca5ae8909ec75fe4f49ec3c4a662757a83f65331131525fa8ea25154889ea83152324c47ed243d9173d3d512752468a8f63d513296ba9e36246ff1373109b29e46f509ea263a3a62b711122bc9b45850e3b1b2754e44c455231d2ae8dbd4af68ca423a98d3c8ea24f522a4b494a631d44b452222a98d2d574d8d157c145096a3fd1d3d47ac6d4e68af616ef)
(k 9 14 0x45d0327c8bab41ae260fab3a86514d91e425192c499132459ed4ebd0a75ebd48c8ad4661623b0b8087d20287a9cf6ef0ef212a74088323ca713a13a8153a6d9214e899df0b08b9a86b8ec057a13781a6c31a9c4050f53bbcf6d108d4595a1f513122ad5e82174f8ba6d137490b40453ab5de0e984a9cef0839ba3277c2c2b6164d9de232466ce6b1193bd0b3590b3bcfe7d5e845c2c74ace9b64c4da315021c569351931da1c5e168f1068c88385c4cef68a943cd1b82a122944d9df234e9092624d6122360b1b11646c8b448f71308d84c8d4e13a9f3bd0510577c4e2a4a4276465911a0fef340c2446a061179ad6de6236464754a898088b1a28d10f68aa490892a0309688689124d96257c0452bf62ef313e90889262ad11258bd62e15a2b48d5393b0911227a98a864c66a631ed4f0f68c6c9492558844936b511d4d94aaf80c0d92d7))))
(br 121
(br 95
(k 8 14 0x5e9a30935ca51158990b84826b0992b454af704d4d63fc1ccf19f0b849ae33c4663b0b1254659f3b52c0c3450944e3644dee1a2a520e67a4b090cf95b5e06932124a9095e89fc25a23a50925484af4258a58992584b45ee24a8ba130707f409374fda2a581a6c474d7425a21d2bd10974a7c4988491f85cfd36d18d8d127c44da29320274a7a213013a57a4fc92a95a29b7b852c0450e4b091293a47bc946bc04da344f74054a13b014f60e9b81ad47ba16495011354ea5b074d90b20249c1e0624d0b0c5968a74253a40d219ea6c1e4fe6290b40c464c32b49a952a0c54dc05191174849aa4295a9d0b4dc1c83862ba490c067e31446532a7959ed7aaf)
(k 9 15 0x81a744960654ac4a7206415194f91b064c5e2a8b5388b40c4591553bf552c508b808d114a4053d3a62a8b538689fc415a31b0e9494fe9e86b1a29e9fe03034dad41a241d16a52367ba6c7eb5d5214ec5152e90974db5d62344749a30910b425d268884ba484b46363a5ee9b5e84954a21681a0a8f0e61ad16a78e8f7043a2e4aa70d70784b44ac9099a880a7e0646d036890541c539432520a83b441ae4e1ae070145b5d6acf15229d0b5e8a2a068111341cfebd136325164a87b22e9b07d58a2c91a2a2563b2b5ea9e022028aa6c3dc56c2e56456268b13623c9b117ada9d2e51ca72430114590c2e0ebd24a29e95838408fb2b23a4851d4c91da790784af53610b46e6a90af54ecf74874c5426e07010e953a2a1e6028b2a44ac92c85360e32b484284ba8b5ab3dae464ab9ef1522a13f15809038cd148b9178c8f7116a589117b457bc542168b488a92168ba29faa595a3c40e4a1ef1542c8ac5e8a3dc8ac2c22e16cfa7a6c455198b88abde56a708abf65622c52bf62e48c8ca9492b3e06d709b28a48a2e2a24af7116494a722e8a27c5a4a7d65ee8b48c547b925498f625a911ef4545a9656116a58bc4c95874cd453aa453af5033d87d29d2b24b3f11b1740d3640d3f14b9aa4a2b4bd8a92544d4f96a450f04aca4a93a479389354ac94c5e174545c1d8aaf))
(br 129
(br 77
(k 9 15 0x216d14044f50568b145aa024e94f62ba4a7890a32c53b4f7688b131490bdca7c2dd24744851724359326d34321623af742ed34f8085aac49fc04a796b0b77a5c5e90b404264b585a02bd77853cd7013b49083dcf56b0b2022f656f76883dc8525217191fa3dc058b230e9948749fc909ae0212576ab42b4d7013a5921ac9499325145359453fc5c7e8691e4a93f888aa52948992ed62c1c314ed3dc2bd8b19688b52bc58aab092329092584a3b43808d124b0924292ad5d289874a2cb50e92751668927290579d8938ec042c55a809127489ec849ec756a3fd1d68c2dde16a76a12572123a5295aa4e0eb720220268ad63a1d280c24252d18ea02b53684b10680a04496869fb441b6023a4ed4053eb5528c51fb013b44ca4c192af359013fcec1169d2d6526285acf6022bcb576c4c4e9da2f47697a4b80c260ebf1075f90748d6a48cbf0f6918929bcb583b2448caeb720e5b8e920f256493d0db255aac4848bf6892b83a4e523f5234848da3283a2c7ea0f172422473d8cb441fe462fe0e529232430757c958a06f92a7452a0ebf2dc7492e26b17297254860e4f646af13b8393b9083264a9ac1e2e4fe3a1a33d1fc6b91ad602d7)
(br 73
(k 8 13 0x2a4ea82b14629de315ae344475296898aef1a2958d162b5d2e34468a654a40529252ad12f92a5276b441db133aa52c583abc8e8569056895e7fbbc8286da5b5e7e48529252458ed4a6361da629d52957c4c579a274c241d52945b5e0eb71018ea124748ca030911d4a656d73689d13b2b3b44bd3595c050b143928af2d4f795a363a5014661699528244b594c6c4a5228b088a52ad45892a74ad8dc244cd1695a6a94b5c16a4ccacad35e7a4bd4b4ae0244d25769212d4fd27a7e95b4546e52af83afc0d70757925344459a2a96b84152195c748388dc75ded15a92b1a28cc7509256d70ef4063a84ad57ecf)
(k 9 15 0x89a0a4f552c5192325d21d30b405de6b92b24652bbc9f94a216779ae470112395a26f73b5a235c24a913f51e9587b77c8c514573f51e1aca7c2dde6ba5c6b90615cd62b4d10d67ec647e44e2ea56283f602bd1ae252793a53b0f2d724a90a5a94c4cfe4f52d25296a449ec848ba52d71294b5224f5fb3b2762f5293893d122bd90d14d6c583abc4895e344e9528af2950608f7ba02e9316262bc23d223b55f0908093a9147c4c57a262bd1376b449484ec4e664ed0944e02e915e89b160e44d332329e95a4f452ccdd2b10a59d8958ec04464757f8d12b55e52c2c42d3b5789129626c5778749494f5254cd2b3f01fd3356c4ce9256530712a2769d8394b0112a8293b4a60e52b15aeb7049d1ea514553e5eaf6291903ccec4a43cc868a6b57b160e2944654ab123a68ad5de1e495a549592b8d895a55214f60eaf10595a0e1df05689059292948602113051425d142871a2449ae7ab56bb3c2031d489011334eba6120e9404fe99a75ae1d2b747412980add224056b091013fa66d7448b524533129405227f1da2d44d6027f223334ec244cdfa15394c6c4d6a69d9ac80a7a16f534ee527f129a9a77334eb5c122c5404ed3586bb1456bb49792149535a59299dc04feaf838a4bbd2b47427e330935c809018e847523018484e92950cd4fd6bad59ebf)))
(br 133
(br 77
(k 9 16 0x8ecfc3dc83cfceaff74a2c538913a48f4596abd1d2416367bb444f4b15a8aaa624c51d2532374cfd162ba48d5d74cfc3697ab54bbbc08ebbd6a938d889c747491589889b456b2b7bafc4763623ae91235ebd5ee2c44592b7bb155224448aa445dea3a50184ac420491398ef162f542440a12e9418a742646bd4bb3c7a895c55d241d7e455136287a9394658a50dd283a0d9e46c588e646529a9c1d1320274a260c539d8d2344e0f2145876a2ebf29e91a0e0248f273a7a5d079594f44e2ec512b7a9d22c7172c72b62b3d2a0b17ab242b4759f8399d65653d1312256c1d1644e2e41d1776b1552256a713f95bd433e3a95ba40bf439f99f0107d839091f6021f5ea29c8b2722ec5d8a1078ba57571214754e50d078ba133f74a0c4ac8b80895a9c8b628994249ba0e8b7ac8c55e56a98992d54b838ad116c58ac4d7a4ac91484484b5959cc95a4c908e92fd05b48791fd212d67b431ea1d6269f8c5243435e91b4589ea3a75264478a2484b53daf6572323229e9f8e94f6af1d959572aec916e8b04f4fa43abcae271509fc06862451d117014ae4654cb9a472b03acfce6b1d0c7b41b3da222abd1a274ad483840c1dd2c917a539a21f4d19f85bc5496a4307b1a0c4c88ec55a25aa4ca581f4ba5acad4b8ac4c1656a6892d445920fa53d16c9236d1948c94c88f2264a9627d5ec8ddeaf)
(k 8 13 0xa90f544cea3a4ad4cbbc20f2121c7792a54ca454a270553883a1ddac520e52907454ea3bd0722b134c889c5490c1c8394a871d483a2b05628870f683ca44788f3da0f055ab447a853ba4c59093d21289c549fc75a21d257c74968b54ce7a16a99cf4e98ebfcf544dde1eaa91134cd161cd4eef0733ddea1ef3f47c89bbd2215b0757b46523d52105aa5c8b56a267a8952d55eef0737a93f47cef48889c5496c1d5ed182adc227337784ca95a24547f8d17ac1d163d468c54a57b8265431320e48c04e913f45a36ef1133fc94c74ea2460a43b456a16b0712b4c89952a545391b23b3f4c8e95abbc5a85a9ed1b8a81d53b2125a912d60e12d649229952b455ebf))
(k 9 13 0x4f5157791f455a2b51a27798a8b13d7790723a648c5488ff154588abbc50af48a9154a63ad15aafc27c8b908ff22c91a769f688bd2633d2628bc748a88b346632b1162962e14ac595a757ef705e992f5949da11d35a86d12f48d808c94ac5057a257296892b8bbd4469db01628a1a9c29cef7aca429d92ed11a9ec046893e5e90128b16960469236d50d7af50a13d96ea1b449292d4e5a21a276cee4248468ce57a8bb15ee12a54ca4ed404409527790190b245392d8ba42c525a90a564acad949216293d80af42d6566491719321629257692b486034b1923254e4858a2b449cacc9949db1b8389da0ac50a762aa45f9d227c839ee8b62c848095a46427cfab11a456aa454cfa45a458abd0590fa514f8bf252f7958b39acc5648c9137569928b0d63f98a9f1ef2b1a89f3252b0fe476424ea844fa5664b167a4ac315929590c3254e3f8874b13e3256b1ba9b441270595a36a5bbe2aaf))))))))
(br 123
(br 101
(br 84
(br 103
(k 8 10 0x47456cb62711113968978eba4869168b90d0a386ab5a23a63a3a4475d22b49188c5c8692d0ff0d56b46269b024ceeb586862c4d0d8888788b79c35a248423c8b62c550d11639c75d2a509b16b313ed5a24c9b15afb6884dcb44daf5d22770f0ee47bccad14689845cbde69b86c244852634447c262615b0915b053f48bc75f6444446432d12e4d917559271d748770689dd2b79a5c959e68f0f3849a29b2628892b909f654553848f30e32b68a4e1ab9)
(br 138
(k 8 13 0x51ba47da3ed11930d0c9424d1868b5314ad44c64a130d0649073b8689356b44d2ff1138e9e61fea346cf30fe378ad7fc4d1628c98bce2e25e8f8b54796925f3d37cc6569b1fa262fd2f5420fe989537d9178fc255a3ccfb44d8a2768bab5a22dc899e65d25662c748d74847d2e1f6652b4d13f8e93252b3451f2710f5390f3791e15b0f3fc4c9b88fceec6798329fd5a276d164c2468a2626cad0c641b4676ff86a442d432a2c4dc245042d6573147b261a20c8b93195a3d1112e45c858a434991e6b512241d4c79a2c7986f4c96b2b13b54d06519274c5e7177487328c1a61a5ba0c9908f5190d41c5da2a5)
(br 152
(k 9 16 0x7f8ff62cb47f8a52e61f3d27a4ad6e0a51ed7499c847fcb58b1d0c92b6ba2b499a1e6488d1d6733d4b5a22b53d1c4c98bc4444cc95694f1dc9b03bc3e76d10d15887142d1256c5e5b09090cadfe08fa172d68a432b4d856b443a98a44c5c4852d68cad73050ff958c58784a9d453a2ec5648c99e90b43d1721f210999a30f95a2e90cf51a42d1b12b8292b7fc84a193b68a570f193179684ad174191799b1445d8ac98e95d4247f84ca4e1f2b10643c6f51c5d5af50917d9ea3fc79c7e423fd0f14e4a56a4a4126b982d4cdf1f95bf444c56a728e9931b2424da2c2b4c98d868a464e16a912b4f389d64399365ca8cfe08b48c9d131574896a51c5c6888b184a7345227e88990c8b5acac8b858bed3958d220c5369cc8ba9462a45936f478628ea84a445ca8c4dad41dd2295c840ee47c9c3b92e479473b48831adca35c8c94acf5399174acf34ec4ad43379d5366d116315328b921192909cc47a8e7622de6a5163326ba1a3633d4369ea314b148b2672244c91a33b4ad439097e5e34462889926b5b9a565687f1847568a446485ac8462b24ee126c995847ac5a2a508994649ad509344ee3cd3b50e2e1cc1be2e68a0c9395ae468a2e24c9aa2e7395847dcc52a8e761933b424d145e86f58786321695a4c1fcf623c9b1ec4794ec93186f294279ed274b0ee1a25aa3c5aa4ca79590c326a643c53b268626464a9cd1959cc17ea61c521326268b0c654cee0b5326767752a8dff0d)
(k 9 12 0xb91174897211e8eae5f7110918eba46891d8b8d12e5f625a9174c241fd1743e1210f5bcb5a24e4319573521f1788bd42d61a28dd24450d22274c752245cd11a2fb3a48b9179da4e47d370d84884a3b173ec4762ee94ac1bc489dd46205064e54179c357231448c344d64e8b887c5e1b0910f9590f8bba4d12864585f43e2f117a85a9f68b9a30d03ba572126e1a256c52569b74c747d94f2568bc75d246d2f45d2b49e1ab90a722286b4533af90b24e95c3517287114784a6570b45c37c8490a2f11a7896a3ae92729ab449ca6b1125622e6fa1c861ef5b4a5c908ab1f64f6271727a4f62ed1888999f71d25ad184887b445591668864cf62f110fd2766a45d0f96c243786f45c9d9328bc3e8622c992ad8b217a92118a4451b3510f90cf45065622e4208362957418bc75d21321928f8bce445e2220d1324e8284a54ab1563d48f242799927722e79b44c209b90a64ab3cd8b6904322e828891722d62091506767722e13997a1e779dac5463450979d6e1aa5))))
(br 90
(br 104
(k 9 14 0x80a22ff222809472712d42c2486850c9395c141f67a46c0493c35724d52d22e10e37c5e6b0113593bed1f097a2f29a195b50e6b0d84a5c9e889cad0f928969179eb262243c9127624e4ec98690f25a86b261211695a1c1ac7751cec2192751c5e0249d214349a85c993179e95186c049689b4d61b0979a942e61e0ee27d74b9569454f43ed752d649214956d0ff648a51f61f5d0a5878a564cf4489372d7490f0852689787cb449936938754bab61243c25d365ccac7f93625d72ad8289113b89c3c879514d9232909392e755694387c241d53651856a8c934bae429c3fa4e9624ca39383aa4c46a8d2ec986cc422280a4c21e02a3898f3445015288f2964692b93a4c22f27808f386a5d72226798ad49cd451a14244719aa5c92a029893b2b61b2784b3c7f92242527091939ff1b2a70b06d4da4f2b4993b08b43ab4c9192a506d18e029b5195304dade764c616a09b495893d045e8fb3580d262715)
(k 9 15 0x13113158a2a50c943252e13693a643eb26624ed2b67953079264c951cec2864ef31924cc4e2b010779392e43caea7b019893b3cc87c4e2ae909890d4e0c62d8a1a16b921cc480b3c3f45b8090184a951e4052e4244c61656a1eb90fd5cb2427ab9425fa33c2951e5fd064f0151901425331d221c23ccf93a949b80a8c27aa529e26d1f15808a5425d2f309b42a4e23d4b1345c5c2e4bf0fea121248a9cc61fc8707f4ca3c64a12a78982e51f2b1727f17e2e6561727f5693d262e4ad5188f21c95bb42154b80a12f328d4a20287146a50ad93c244ad1e15a4f4ad26b96782464f0132432c24809927982fa4e56b94b85385ca1536a998c479222ad321325ca1537130da2464e2c4992e4c2264b109193b24b927a4c4d9323fd7264a8c5589e122ed2184c93d260e93fe4f0108f3fe4ec951a944245f0ff274992726d46972122956224c4bcad72cf3b87fc047fb248aa448e9094389125d15294cf25753939fe931013254a6790f2b421e77010ad4394ac98aa8c8e8cf84bcc1fcbfaf89e4250a1ec2ea99a3a464e26c48bb54a26c24602bf09b588ad649b480a8e93a662b1345c342272933e1a1274d5e68916225d230d84879c75090f311f44a6e3a09b8e89b9aa244753544a46129721244d0e44c9748b3c297130ff3b4ac3fc9d223fcac9369a87f5264ef307f9a8b72ac7fa4c4d120f318e4e9126d324ed2f0fa18d132712254d133584c56023fd0910184a5dd2bd))
(br 78
(k 9 14 0x19ee90513cd627a8b13260274899628c93a474bd52e3145b91358a6c4ca4a74a5689afe2a1d2bf1eab167c8493880afe122b52e136b11e6ad0e948a12bf8a84dac4849d249e02bf0fd26e027a89b7498a8b5282b5eb090ad426269288b7aac45f92d58ba59f1722a485ea09144c944894387bd6123cc8491d4251279a5c264e6519e62245b98a918e853cd52b22e261224c98d137f8892dc44cd6131580901475093cc8e9018490979a5c26e268e9ea26e12cf74af426b090fb47e12ad4b8ed404e90a223e5b0932480a229689913679ba4ed90864cecf31019aa8b1784afd4a15b132429389b2c626e904dab6271110f5e9134ad0f58bd47997a24a8343c23e4af35887d494fb56c259e2033b4ac56a8e3b54794c4c405fe15afb84871146679f46790e3fab4bf21248af627351fe2a7378485fcae270b08f5883eafcc6246261f49129480992b10a13e922ad4985e8a55fc042957ec910ead51c9e2ad1)
(br 94
(k 8 12 0x49e730d3d48eba42e5fb01080c75273b91d21b0f283018bc24485ea26e1a21ef568887c85d213648c84fd80885d3c5691787d0c68bece910fa1c34488fd40c06136921a56848c3448ab61224e7d26c9da26a124e49e262fc879da449da4e998088f2fc7f0fa1bd23130f21fe4e858792466b0968c54899217a913089ce522f56888bbd43d5161faf58bcec45e7313809134748ecb47a93721748478faf53a4ac9011fc9b3f5020f2488fa56ac48ba066b3b42ca288f26e9e4d4c6a9c4e12cf)
(k 9 16 0x64afc494e93b8c67eae45ca5c3f50525a7ea94975c9093b5933133c74a025099252899325138a89b2459e1153ec943e9fb0105967bd5628b132046ba62a916483b87d3d4a54799f27015d9f3b44e729b1351f74f80bf5622248099284a94438a564c555a26c3d592bf13923d364057eb9136ad162154615c95a7ea244488f43e163ed012031f7e9369721e80a5a42dda283017e83a61f0b1f67a86580bf5724050956911424e924f015fa944b54a4887d1d32d3f562404989370956b3d0213623cbf8591f7e8e93f61eb909784ab43b57e1db275c9124b94ac94ac5c4c83fbfd090ff9ca6cad5889154d1722ead09b3790b50d3b133537f89ba09dc3f4c242a4ebf5c9214245895b390bf48c9d920c2bf04dae4b13784dae51e4257e49c849852b1702c6728756a2c4899224490b26162c5362c4b9276c97e9dd4a07f26d729509156848c9d3b26d72774b884a64a12b43a62e54d3b8489b45ac59e0fa7f3f47f99e89a369b142489273f592bf079808b1848a564ab62b0d122424ed648969930921e0c661489930d3b57225b392170f212c95884392764c2505568b917e4c5732d043e5a8124d724050f58c251224443c24205221dcfe4dae52e10eb12028bafc43dea43e1a80a1422e61404ed9c896bd5014357e9125a569174d88f2fc8745e1709529012029121222709127809d26dae89b20d094e61a08384ce50f96ac44884bc5e12ad67849d3291132648c98ba9422dda3690f3e893a166d13b809f61219f0b52836ce40c67d1b677014dac43f90e1fc85937173687f45ab62ad1)))))
(br 87
(br 137
(br 138
(k 8 14 0x1e655cf394c34818f32c451d169186c2409328cb63da048b86b24559362564894a8b548a0858d3d4145bcd92c513626af3958ab26c629562d5372b5e899424c54f82d73546b2464ab449d3586afc2c5561a479325e6c54593526abf09ace516c581c048188b6485bd841926b5195245d3c45cad42538484ca2acf395a2d8a2a451a7c6290164a2c325354a5170356894abea3c0c8b27c3cd2258a424851ac51522cf3b52d474fb3d36e916e1c52128a90b258a04ca528b3d8a5ca56f0b49835a7c9ba2c14f399d850b2636631172702c46b64ced06b70a1418832b43593294b25170b5189aba5095053907d3d93b4ac1e4fa9f2889dc0d2b3a85316a6293a7b3185b95b034ae5213281a44ad0aa3e9229f27685a6b2b1ada490a7280cf42b6160ae1ecd73b818c6a314b46d3e1a54528ea294d1b95b3d36d1)
(k 9 13 0x51ba44add2ab1d27a95ac915a405e62a556c5117519014848bc252a202ab81afc419261395b9ad46d1055a73019583268b013a45fc262e4b46498b394261a222c55488549d3920cbf68d6c0c55e9ec62a2e02172091325428b5fc84569275c97f1710b5c89cc25ea13947a2c568a26b1ee02bd06b3d86b428bd29e7222e4e4a45e9ad6e19256e728b85b454612276b451140509088c5d8a1730908d9ac057a18a792569d0bd7a879848f5a33905ece50914262c86025c851ce4ed4249aa7b012528bc45a2850d122f1125b093b57222f1162aa537231d2498d110b5c98aab0e9569423d521202428859ccd450c9d0b68a8cd6216e9216b931442d46d141888a02405a2911d268cb5090a38b8e94253e4242568ba05d29d202915e895a74436567914b46ca33c9174ad3a404f5488f5a33918a45d2110940a0290af5d245d721e44f90d3a6572d10d9ca85a28509cc35a24e4ed0f6d18891d4e4888fe48cb5d243496ba612314d13a44ada31b90aa536cf))
(br 121
(k 8 13 0x22aa715b538a74da5624284a6d9eb92124a453b25098aafc5c8fd4e4408b1458b12c852a2cf25a55d1174564c558a0f70345c48d7227264a941ed025e879325171562cad1e2f44ad9e45c588a122cd222cf32b8ab14679214ae46b94d85e9ec9b22a8b0c98a891d0d37170815c90d64939242c95284ac76461644caf451516c98acad4e21a3163b2b0b655c5c92936495358b8991921e4c99a864d158a812f657151093f5064798a3d91740d37235fc0423a86d6ca505345c554e22f4310345e9f1510d0970ba7b3d364744758aa5116204a90ad48a2d8b1511d5c91d125a2c558a4559e8312511b018a892a430b25a909530d1624c88ba7a4b1567a6e5649521042e07258487b90a0426e5626e7604ed3c839dc0c4c90b92cac96a7a28ca14266b1740c557ee9)
(k 9 15 0x22ad10d1284c97a864b462aa70e93454a13d56e2ee924a43592d18aafc7a9d21d3155faac2a511325060a364c557e2721374390caccf5c89592b9189b67ca43b467a2e1b11045c8d7a50e2f097a82a4cf9ba0c14e5fc55262fd464345fc8507530bd51906539365fa2c136a3a7853d47155f824b394859e9ba1c5c548e6152a5116cf1574754545c550629454c55272b7490d2fc22aa7ad8bd2fca719e495098aa0e6e8b2728a9393590924b15ada87170c94c892afd378aa4c26ea38a8f5918a7a8ccf8ba6c91a2a455272b68c2c8a856c55d25c8404e945a4b156293b48c5498a85c55a219eb916e5c8b3ceccf2ad8b0114a8aba48690d52a464859e244b70e94156f458ab46562565692b91845a56c58ac044365618a5acae2ae9111435014254a4052b918a931441c2c4896a22cc5a2cae2ad14785b9ff21076aa642688b5102d15cc344b51b45d21a1a56e922e848b516b4f8e88e8f74f50e430125616b1d13584cde032301ad22bd24a4966e1228f1ee9ec58089cc9462cc597851a0677012129c851ca49cbfd0986818cf2c580cdc4896a2d26d244b53da5e5b92f16f05a2cada22b49293b80b149296e5a892b14b7a2cadd3154d826d6a4dc9b848b38d73b1099ba6d47010e9404d13584850d64ba435c05460db0155a94345093261a27622e6ead26ec92169aa772b749234dd2b0e962cec9ba76a380c557f03)))
(br 81
(br 95
(br 129
(k 8 13 0x52cee1659d370922284909678d18ac4c476222e42464a2a3235cc7446972ad849151a25cc2592fb12d1b5722e49134494b2479a3a89848649e72109b9ba861231d9fc254a13b79c2420d1348921504d152b262a2770967c34929124b5722b51749426af392a261216a848db49213374964627e9dc95378a94313d90ae479a228489eced239093b8acdc426765b9450d185d3c48a4268cede72552ba4558c91354ea25f61f66d224cf1f6125849acda44e2a67a3444add222ac1b64efb48d721068992c59cfe53c92cdd1a6b0b730932ab2762768da7bed4a4fd374ec276128ec8c55c4ed3e769ba7e4de466d09bc8e121029d4de2a8929e9b94f1a215d03579da953701)
(br 138
(k 8 14 0x11b2167dcfc13713799f6631f611a53c1f6d34985a4441a4aa523a42452cc5e69b748ad93a9b13a2752252bee03170e9285014d88eba47dc0489c84649017d8c98d850912c989c35228b13b798e98d8849342752252c05f64342dd230110d48b26269f11356891868991321099abccfb2ca4602bd24a27c9bb254a4d8c90a593c05f629420e2e0da7f9db24748a78690992a46160bd48a2c529370111652b245288b3e87d4ee6a2947d5ba7e26d1)
(br 147
(k 8 12 0x648c9868bd45d0d74874a94b93249168c6c828b932484af464b45ea244d11fe4894ac927e24662b98695b1232511d5e9a3370a58697ab974c2c56922435215c886a45a22e44ea8e9111748ab6122e445a2e849ea86a448ba9592212ab1355150d48a2e0313202262b97e85ca02bd346123244353264c249aa7e0c3094061a913d90d212e91eac940480b449fa1a435927490d6889d80a4420276cc62e1bc631d4689fe7eb9368405fa91192869a2b913a2c7012461a21a9168c25124042461227f093f6030d1d2516031713b8493d80b454afb)
(k 9 13 0xd1135435219dc044844867e98c36162630d7eae4296362e4e9344c985bd498931495d23a498c3616ff088a0335a28c94448899279b465a08b3cda2809928d131868c976c2e431310b74a02649fe10d3ce26d13a4859e6226f368c24fa2128948c48e1248e42b72363ee46fd5c89521290ae486b24849922170979b454b5d029642a8852c5d370113345e02fd2770979852ae42962ec91315c9930d0b8d0d3e8bba4988c97ab46362943a50146a444054a9d05ec74a58090d6489fc5cbd5cbf4528b393ebd9185c9849d244869fa204912357a4953b013267f097d9cc8093b6490918dd223685ba44ec9b79c042e4fa1928b5094a6784aa023ec24ed98c4e420f384972e923e7d99e264e92e47e8e99ac24849fafb91c057a192b9064cc613131724c4a564bd48491d5390629572e90204ae9b7989b89945544fd7dc062e46c7dc0451c2dca59dd5e27090c63b94a2d4dab90571fd3624296ae6162e5017dcfc8589da8f0989b3e1a21af322220e1a80a94262913ce1a80ae43ed3e64a02f527618d174d894b25017d8913ccc985c24193114068a1eac93ce5a26d0b1da7b1e676cc44c9415c992a514a4d922cf90898c3499cd46493179cb54503d94a77799358093f5d84c4da285))))
(k 9 14 0xb14048aa844bba44f886c0d1e27c7710d5487745dfaf38f884a1a889da9f42ca909f86a1623f1110f86cc5528911e4861621e7723d52a58983f62e8f0ff0308f4baf420cfe2250314a44c5d1ea90a69893b49c7ea4e534b896a132711186bf4424a6a944a7df6b9064890bd53eb9172294b94fb46360fa528952f54214aa940d06e913e859035588493142c34bd212296429f35ae447e0210ab9649092d4b91399da943ec553e4a44547aa2e1e4fced06d1898b911689ba4286ff85939456270d2025c92548d1d44dd2bd0ff74c0c46e7280853e2b132270337b4536192893d44357247dead117a13d90a3aa923a87af5d2286ff2524a5928ecfe1a0b93d59248cfc5c9317ac3da30b1d2809725e9a222d0a1170d17248b4445af6722363d98c7fa2d522730d2a49d9165ec040c93698d22d18ac4d4e2124bae4e922b011422244ba45728e92f80927649164fc34415154352226c8948c91a771580886a4486ae592115a79bc7f45844ae45aa128a9f44ed4a425726b2269da0d3ed10b93451341937037dadc749ea0fe43c2da217af510b5eba48490d8190d3d53785b451e13b4262e54ba4f51311378aab61640498c350979b443cda2749eabd4d881901157094fab442e2e4f952e908bce616d10e98b8e9455a254a6c1e6809f5a2b5212285ea1f41f67293a1654a3dd214549e1227e2a27e727d11a4e5ea8090b8aa45a210a54ba4809359cb44548a1a9ed1286a7ba673174daf626cf))
(br 90
(br 85
(k 7 11 0x212ad09f2de2643936488b109ac4d7a8953c04528f340c5ea06fb848479531515250480cd57a89152a589ba419f1b4988f24e8923a80a1ea533e264fc44cfb849d21b6028f07723e267db3e06222fb1f622276c9e273123e14df6971037d84051147c9e26cf4f879a3c23e0679a6c9583fa6d2ee911d8891223c7f5290d23d9f130fe1127f8e8674d89f256cf29894861226633b21b5147bed52b9)
(br 77
(k 8 14 0x4248aa1a5e8909165ec562681c048991522b134f97a40492a87093fc9da2b1381ba498a2a29309406462568f3fe162028515aa488bafc562612da488f4fe87091213a656ff44e06d10d1498d1919114250121286a5680b462608980c4c2469980a12424f374a7c27a7dc8e0274af49f8b998895a4e16425019182525ccae630d4247da1b0189880c4cb9425e6d1428e9216d121227dd222e02425a32313e958bd13f0d8495f55caba644d61a436ae8b1124c8a1436aebd8088b2af014ada31305b80a127490121a80c257af38a91508ec96122e51d88bec888913ce12295730d14127f294165624b0979b44525251214954b434f836ae65625a92c24b979ba41ae2a9184d62e4d5259dc548ea122db1daec8d1e4ac7f798af863abced3f5bc0606bf)
(k 9 14 0x10142626d121a2f49f13ea5809d2424749254b50d84a95a2bf08f091a7c91c0612fb689271fed114ae91d313044c0d225290d40c81a455a22a7122b0122b1311291202a568bed6e4244894b3b064c36bf1353868c444356244da30924e2031d09d80c9e4644509404436124d60268c562691074cad1d3e9254ac849a27493526a5bc7603232263891a3a6163ed2b2bf135bc5426b1d80b3d23035fa2c3fd4e68a061d268c56261930d0bf03226d110556897455a24494e152a1344be917d9011a280c9c799017dc2479ae444d1b2368b869a25c82245f489730d344b61624a499489730d10d48a0a3ab4617311627492b44da2798f31f689a2c235e69f1d280a270316e41616d148c548190121274a7c11a85c9612d179a957e1214c656b913e5f92b2fe07011279590979b4421e064057e1118dc0c8daa57246c56c449aa1246e1af368c4c2271d9a8ad5491d0a1ca607138090121a81952ad84895c3488a3a9f11343652848ad88931525378eaa5720a988a1ab922a948a9152ad88a03131729b92980a270968bed9e93)))
(br 84
(k 9 15 0x1d27aa9c8ac4c8685cc35a23449fa9deb29095ae5a22568f29deb0508a906e922a3fd06d1958d10a574a2e270322a454be284ad1c4829155097ca7488859eb290fe416667ecc57229c4a94e23cf61ea29e6f38a264723a89a3ca744a44a545854cbe7f3f49d92f0ff3b68a94818d1444ed4742b52f059992b7e84c62286a26d140cfeb922a868b1c14476c71595913425054351d45606454a50fe53cde8945a4506fb079b44435e6e94788da4e2609f84b44bd23ac512d88856c4456c260a869fa0be47c0ca8cae3a937d84ac84b93cc56a5618a389730d79b448e85cc8686919151730d425e6e92124b5d25e888c758a122631172c73f299fc1fcea4752d4c53e4fc96a3b17489cd72fb12174896a4229ba62e12290ba612242c57687915b2d13e3b65721245a21e6d10537d9da848629645d68a7c15a8ea3e97173fc4d36cf0fb2f5ea44c3ed134daf447d0620c7f2567111d95876c544c5132d89a451eb774847d039591f41a9429656f511f8da069b07f528769fccf4dc4c529368f8ed7a90326c99bd5f6116a533e271122a0fe90c7444521475313fc4d361073d08344e42ed08f3ed067988f22e7f89c754a4ac9b21f0b3ec52c4deae962846dda3b5ea74cdc1d2a58b85299ee976cac1fa86985e71f2124247f4483bc3c99a1e8f1fd4a2231742494a22ed67c4c20cb725e3e25c29a253e25c0db3127a251e56d310cf3f3f8711fc9b26627c677e94c45d2b338fe8f67bed72ab)
(k 9 16 0xf51363cca153c04448899fd36e91ea8989b4549980844c4c90bd4a574b14559a220c2232d68a6c26e42ab7487dba445b448991374a6d7a13713207090fb55889a47174450948536f50f5107097d8b6ce44a52195bd44bdf6899e7094db4442e567d8fb42d06255564549ca2aa11e64ad1789cb536e958b3c20274a9d56090a470b74af53609b45ba4295564dc843a536bd898e9404246022469b74af5f626c50d36e904dba62b13047ab6120bf154894a424455d3452128aa4536fb81adc688809d3212122654a242a574c0c8992512d52d0c0d68d5299f3584a2ad19d8ff081b14fd8088ab15d2a595829606e9040e4b091d32152b461642484c0d0b3ec245f6424ff21248c4e0642da3151d2808fb42da2207013a42172584b45e6a51a242484b45f6cf4988a8e914924e2b0113524e2f5458ad26471d2028ac4d22344e97a8cf09548a02bd34612fb0d1242e97f91d1d280c8ccf0b7809fe5053589c552229211e5ba464afb15ae909aa464616e46a462b0184c0d1642448c0448881adcf384a24809d224a74c24fa425131f62248b5b93579c04e948c54899ea3d51388881c4c48bee123150b74b3c3ee121b60274a955650c1cdd31b01fe7b1574a12f32461431589a2c4847aca5095892322602951ea224899133cd1315809253d48a86d91891bed13018487348cf374af4899d251dea88a02404f3848498cf0b46c45a57138ab44889258491512379c25a205054b4592a428acac2472584bcdd229452c845086f3ecd13c8a13ed1274c54495d24693f48df70980c0d36bf))))))
(br 126
(br 87
(br 89
(br 128
(k 9 14 0x9b26b5b2322735b33c9ca2a934d88a98ac910257212cf1218ca9e772f11923233e7b6b4593d33e77271573594e3d5076784c9024a97f6f1ac4297b4cb3d364653d1193589ea659e7927a584a626d3d7693f8ca8c628d63b4996794e959d8a32748a8bfab8a39395c4e532cf17e57509939aeb72324e0d683cbc5063327459374fd434d88c9365707b4cb3c5c93622c998c951839ae77031325c9453159216ac93144e98a7918a950b58ea4ebfad84756ac917249d7e99498b932439a72f50b939a73452554e2772317e22a9ccbd4f1702d693215744cd463a50499a2c0c2d5175c97f2735cac4a6864fc48e7ef526a9fc1eb21731036b9cc9d2308525c51c9cde246ed39895d5d2735ae40b23e9e4959aeba93b267a04a9da73aba6c9d839d5e86d70954fe3a2d55d93cac4aa7e6bc1e4219227533271924c817c671eceaa1aecfd7f0b)
(k 9 15 0x7ab3c3d491a5f0d67bcd0b21627703206d78c86bc851112179c261a56ca095b459da3cd2b53a04119b5a2ced81a163d51729e571119e538ed23a8b81a161ea8b29e572162aa47692985a8487a06264b59593b43c48e7690bcc10af521eb1b5e232b2464d490c8e7608d6bc44839af210aa1ac90a0a7b428871ed52a195ca54e16c7a9ac9ca3a9b2424861a49d218cbcc53d07133199dc0d9e2427b4ac9d8814d8811035144657171e6445211518ca0656a762907222ef20f037692103ec44538df21a7a2e485e6444a7c85af0d09fa56a788bd45084ac74d790c1e16b924e87a064650d44521958486570d8a92945c1c48122e1a7acbc3d5468a95b4ee7b2315d2ba79954a95090d909192430d8a85754240952f50d6d79ecad4e3bc2b8d653c645c8b983c0dda1164d95c529ac90a9c485da45c0c7793b2061a10e818cbcc4194138893222a0d6d5245d72204a5242a953cad8a2fc90ae435e43071025085cd3c75888276d7aba4f5d292538995cd3e430d22245cd629d465fbd616c9))
(br 121
(k 9 15 0x9097e2fd8ac904bc852662ae48189b8b8813244aa8420d4ab12e65620a64972508649b4a558cac52c5d4e24295c8c58a2abd22a91c0d7e14eb90a162a9429cc55484ad4f2140d931520626c992e642cf6bc648c94f6482954258c6452895c550e11695c5562c95394f29e48d1e42536b1136c51624252128c4dac646a729e46e3253c58c2536cf5c9095f92119f0914e6292167ae44f54e0a5a3c86162958a2828117e51a4441848ced2b53c862ac96bc342fd3a17abf2e45fb26162f44a5214ae46b90a525d162061a54b254e214b911995a3c9595227f0913d64973174ba6c52894c34908a98ccad2ea717abf58822e2e2a49ca2e1ac9142588bf116b191c658a090ae4b186a9cd767bd414ebf8c9234540964acf545c8d8b2908aa0d4e45440d37235fc656243c4f64213651cf72191a9c48e4225d2394ac4c55c8872fd2127448d7e27aa52332390a9c2967a5057ec51418d88ccad06164a917c22e819ea5d36314f52530d2471913662cf516b164bbc0fab15c85297295246529458aac58a45d030b15c8295628b62cad1e23a90a5e91cfc9192f1711d9fc0c628c54a94512ef558cac079869b5622470d678952464359e8aac58b4f4d84d89526e4685c348aa4685af448e1a8b1154591525d3717048676c98a852939918c95162b57588974acad4e22c97c348a94b1711622c839d9369ec0c40c1949b8aa2d92a31721172142d9e956b851c74588935c9174349dc85929722e2864262a9458895ac58b1518a22d2a282538533d58a8b0969e9729b5889b51c8dde4ac77a572322e85a56868f6528bd1424a97a511b44c9724cdde7b91a144c92b77c548b8c58592b8693342c8ecad4a0998ecae2a91c0d7f01)
(br 129
(k 9 14 0x649627d22c284b145a3c2c4fa8ba6c4ad1b588b1528b131646116c98aafc53e165899e3244dd3d8a284b90b93694ab121694a2a9110b45516c95fc346491712b2108b5096319094881a8c5ced4db258a121465568b83fa6c934cac412a8ca42ab3eb14485560b1559f506cf13650bb5730704aa2d6e6788b628c518aa188831642a9099a2d8aa18c8bf28c49a2b19256858488e28b2d62b0d1073ea2e455165fb159224cc533d72d7192122995c899933192853a0b52648b5fa862a2fc4cae490941136b59ea2a22e530d1563254f4d8919ac934c8bf142c945c656220eb9324ab17e83883aa642888418d72127652994bf64a2d8a2c490992a10b12fe2208354a95239092164b1420e919487b48e22b976bbc4acfa769234792b117a2ab28ea42ab8386b14f91a0e992d44760e27b4f91bb536117190fa4bd172b12b48d2a465628f15648448a54b145876aaca89594a537a2a428b35c1c4566e1d53b0f24a864ced628ba7840ae4a7c462e48c2563b0776a6d8a18a5c96a4ccaca30934c8c524e8eae5077696aab06524294c1d8a8b0c9459da12a51d1d3f8e891a6490b24bda788c8fa86a548cac5219da6dde19e83a2c41e429b0f683a7a6b10745936952763694a13b4db262a67a8dae1acb521a990a5099359b5470b0571ad0ba79172662a58e0e217172d491926999fa6c5c94a1e4b976932ab146099a7c2e4626a2663b2b8a93327f1d119284e74583a2d7f01)
(k 9 13 0x18a45dea12154895ca52158b144859e285216284f9cd622a526b9838445dab92222e642c518a5c894b14b931926b17789d3148ca1a12a7383ac428633155f8a112150972ed045c855221572c50429172154891444489524ac8572cf6b83254ef5094a44a17aa1abf232454cf86b5c1ed155096229ced1db235cbbd471b050c54e612162aa4c92e526192c522e20d7a29d52b9054916d75088b91648c9353aa58a2ac8324c49a5c730838b94e24daea95cc860e132538838b99250c29d52c90a7315532b58ca4314d729d53111622fcb15e867a1e64ac452afe2f097a8499469128429cb99c8f595ac48394e5f848850952a741d3d7218a67907a7a2ca72e5af2117235cbf458b933d4e5ac445894628e2e1ae751ae999089907a9d49358a9d5222a9b0d64a56229d46f5242d724e2c4a12462abf45b261a2424ed46a714e3a90e4ccac41c58b3ce629d47170c5a794e5fa0e29e1a1075c9cca38b893117265727395a545884ccae4627eb13989fc24b5558bf065a1a9c29d9f1751af45e873589422c4bd16251b254e039a6d07949174fd234ae72b113612e52da52395a0f21628c91e51725483c85ae48c3d8be83a46855fa2e030b))))
(br 81
(br 92
(br 89
(k 9 14 0x2125a9328bd2d3b27627cc935e9687b2c989172d6a2f313b9f919a89494d49dcfe6227cc94fe22fb23a5447dcc5e65451164888bd61f0b0ce32d0b3989f264da22f3b02bcbe7ef322ecb42d03b68552d48fa1f091de2329f9fbecf63bc26d429dc7c5ecbc9d9de97c0c27e132735c0435a2e213019d9fe1ac404d6265371f5e90d265172b709798ef406061015ea4e87c5c225198fa1f096587f8de9921e478df17037954379b6021bc79154617ac26164fd271921e4368df3f8095c4c4bda591909d9b6324f06d4d8b241af67f1f043cfc9e4fcdf0b7dac442d177d92345dde2523ee6227c8b99e47632632d13b65c263e4ec464ae1194c4c2a119280cee3efb06f80c2e7e47c9ac2e1e10f4bea29fc0606ed22e9187a95f53e1af31f6c923e97c04d7a8864bd50d1e67dcbc80899649af1f848154f7230f60963d956a2436133b21252c9a8ab6780c2e1e3d4ef25f012528691d0b1368aac98c8ed4643d80cec0ca88c3d1d11245d02c97aa030b2768489dc66020ca991ea8ca0413e768964bee7ea7)
(br 145
(k 8 11 0xfb10d8f94e7d93329ca3a9efb77ca4424fb80877a1a80a14a153af48ba1a32481a64bd858f326479922ef2424c942bd5384fbecef768ef216544a17dcfca884a9ed434b13245d3f7dc9c122994da165453f7dc0c4c84890a4cd44d627e8553af602bf21a21286a42b113342643014f877ac6522329f3249da4e1933ba8844a7c64a428184c044888f24e9f64bb423c6f27d22b18b828666939093fc044889b13f1936ac57acb)
(br 159
(k 8 12 0x424f523e9b23e3261aa70ed4756e4a61eef23e29d6e29d42bf08496aa9989098891f4f41dc892dcc454c65da142ef0c65b85aa250ea953b5c868b1222ed779ae0774996eef21a50afc2c27f9db5e03032a2266ef2a662142bf11f50b5d261af2f13f3b1ae17e7b50a4e0247cef58bcc5b83b56f1f419362f50d53894af40c2b70c2a15ec042d66293879cc69f0d5fc2c8092f8c83d912632022a5da872ae221948946448895244f632512bf07f29e2e2048921632d7a8889163191128cc7c29c7f809018b8a78cb5e7646d1911b465ae3bcbd5f9ed42fb)
(k 9 14 0xab10129cc281216798b78d8f387a4f0d11b4252232c33a2efb236d743e22a924e4650199894cce1e4449140499b5d277d90f79843d232923a6b9434f61f118dbbc7d8a7a85de46d4e232fb588fb7691729f0d3ee16213171f67797b2711785c3c232fb3387b3cc0e022128dbec8dc7c2c5f642ccb3ed0980af48f8fb93a1e424d78dc348f91e0c940c7c8ca3eed133297094097b0165c5c465019984063a8cccd277d9e63b4fb96835ccb50ca4879af118dbbeb69709fa89174243ce1a8bd448b8b58d9177dc45125451114f86c861644519222fb40c43e22ef768fb3bc21b0f8b893a77174f90f77b2d6221627de72121e93c348484793ecb9d8cb8786b42c4cd0f4094b113334fb2ea31726679899a4f352c63c96f457dbbca787b3c9172645fbb6a30380a948fa4e1630d3be1e202bd23a8289320a8987bbe6649d0f09f6b9df330ef99a1ea721f09798bd12780c3447e6a4061a9f1013b64e464898f8890bf809daa1044c7666b733888bb65aef7d9011f6a901961277809f6bd17e3fd4f3b87793c36161aea91f665af485c344d63e76a7c24e52588d776894ccc6ba9c8e88926d22ed5b8a5ca53d87bbe3731))))
(br 128
(br 129
(k 7 10 0x571ac8cb3c7787da24a093267d65662dc52a7e22d9e915fc9c136b77784f96e67a249790b3be7e9b5985aa249929e2cca19fa6c8593645523275f62168933d16554654ca457f1d13b1199da659e2cc45a1e8907922d12cf5a84767e754a42cd154fa1e089649fe7f3b5b83f99f4b49c5a93245cdc3588b8accc2653624ccf459114d51711248927297dcfd7ed7)
(br 101
(k 8 14 0xbd3bc27e42779095ed3c8ea9e9d9ae17f1d1de5fbd4a7c24d73585897ab7a3cbf2b835ede8f2fd4e2cc6bad45ea447aa12b167c5c598891de9b988b3122bd8e840ad40ce358af3b44acdae45c5fa7c4e52952512b32f6131f17e089848896b9631f2fe2e1ea45d4a8aac53e4244bbd57a244a508ba25aeb51eab11eabd77ccc27ca0a956622cb30ea45bbd6a14a7722c52afc4fa3eb3648a7c2452835a953f173bc45c55621de59b5d4223ccf0a23d50d3ca7c45bbc4253e45afd22464773d4a103ba2a9d424b250a457b270f542562081849aeb514a11242e9e7d848a514ecf7aac62e212b114ac98687729444bd4b577846562730a758992f52162259e45e76a526a4d48126aa532676d7598f51ea3ba457b0f)
(k 9 16 0x27e8785894e8967cec142bd3ba7a33d125fd2c4fe7629c45a76b12659e7d10f4fe76939090798fcfc2562e284c95391f84d2ce6f514184a4e23e35b26762fd3224e8b0ed4493284adb4b11227a5b4cced1567a94264bd9797e679de13284af63e2fc8e858af6131f33e7e9b023aef44b5d6a2132f13b4bd234c96a48e133f07ad75322256a35e1327598449371722c3d4d749e5e2d5091be7e2b2d73d5278facd9214253966f51324259e9b5e84da6439a2a8959c6b899132c94d9d40deb32f536a109f2554a2ace627daf3317a539328b89916a4cc744493317528a726452967177a83da941aece911ce12099294c9358ff176bd2d7ef31366482659e9b5e90d2f40f5165a891a657acf538cf2f45ea4622c9493284af6962968b25484af67e9114b4aa944597a17b1722c5ecfd0a9b14a19e954351711e3b88b35af523275f91723a8488d1e5ea9bb3c4dd36bf13b528475315a9da7b2f53645dea2fcbd326131f099325ea326122648e9eac94e443936970f5426ce5563e73a491d2ba2fe2ef509b3787b6797f093ccfc8ba62226120c984c7d177ac3c848b71bcfa23c575285fa655d23e6797f093d84cbd57b2759c2c8aa7e11f270ff3f8693f4f91f11f4dc748fc2426d1984cfc4382aa254b27598a50c96bc3452919455aeef5b84a5429127e9b08726c93a96b159c257a2249913244cfca510b9fa4426d6697a6a22a912962e14f0f24e9cd22ef99c743992f47e9610a910ae9b0bd48992739fc244fe1a15c7f4fe2ed7064c35176b886a64b75287b294891752de9244d8c8bc2c778aa25491d54a29d48c9d7efb)))
(br 100
(k 8 12 0x2cc24eb352bec2fe2e59b5c5983b596b36b82fe2b1d22ad72cdf6a109f95c2967f1f29d661ff031037fa857e48d1714ab3658266bf81c5417e9d24e067dcfc7694eb36bc64216ff0992454f095f840e2a8f93f15616ff0b144a95095990f08f58923271195064607f29e768b8abfc2ce3f0965844c7c4f489112fb9f8f359a9c2a489296823cd0390822e828948c55af0d10b5390b11b9f93d4a646a78691f42c9f1226d10d53c8c4fa957e14f0d09f8b8459524fc5d4acb588a5c5cfb10288942445130b10ea091f3ed0b41885c3c85c9d96b125e8f90b8788fa1d2328b0b9fa9d66f5)
(k 9 14 0x23e85bd50d08bc7d2a1558b9e7232944fb3dea2261abf12e7da1a2fccb197231970b13616596cf7aaf426d7a1eaa71238692948c96a630b7ab3d661af311ae8d92346e429fa4f192624892390bd48f91b67c357e99053af4529fe3fd4eb77784a51f252911112467f0b3ed4eb77a88da9c4d66246e22891493bc45d6d124548953845a26062951522a819194a5de897daddae216f5085c267676a94d723a14a4dc65e61e6a510f79c261a46486a33036bb3d6614ad711f6b8a535d662d5df3114a29ccf6ba546b8b522a67a2ca7908599234dc7c32936cf84c349099e19f0914e4ed9ed708b43d9ea559c644c5292cd4e1670f44616f565aa446c8dbfdde7a9ae17a9b244d76584dbec8d9f67691b3ec9b8e9feef2362ce1642d1b539f6f515229289779317da06d71fe8e897455316b8d759b2c454779ec77a252220677a247d88dc55df498e9036bafe2235c26d66196ff3d54ebd14e2068d9da9b779f63edea29c53a66ef266fb2667dc0daeb711b7f9e649d3f40e3a40cb36bafe32a10f303ec6676835291940c41c2dfe2b70f19ef384852a12b37d87d9e68da6d2711b5bbfdde0fb8ca1294a16b310d539de27c9da170f59adc23eadc261e2f4848834597aa7212212a787ace16106b33bc52e4225e32a779b3dea16721099a468b9c89b94bbc27d0f988b19168d89187cc5de891de3bdfea1141939fe21f0914b278b8909deff50c6427ccf2ca3228f231364fc6d0f989190529e4ee919393108b98a2b39465fe84c3445d9e1de267098bb3d2233c33e2233cb3a2e8984a33334f854c5c5999e26b4f8ba1b092671987bd596b1))))
(br 90
(br 92
(k 9 17 0x27c236fb5492124e81c053ecf2fc4f893bed1b7784f602a541e062370d236ef2024f5217791b83c0ca58ef999094c6360bf88a031d81bed9e9313e11d41cf21fe7f0181a6c4c48899ed78d9070f3018188dc7ca4bb48da06cf0ed4f6373123e40d9f2110e0cf31c0cf301779310e707207011f64b843c6e6283bb49e911485de5cc88cf5ae839f614390bbcfb2430781b3d3e0896ba0e82a446ba0e82c24779f613343a25ae3bcfb35d9f11129498d785844bee0b3112641c4892ed767c8552ab10f8099e24c4ad0e33e2e974090710e528a533d263b501122cf55c9c559270f13d989314482450f3176890aad9f1b105409339084999e76a065a2768744467c86369777847d2e55c85052220cf3182a24879312530790907067958673be1f3182a4c889114c60a20e9107797e4e8da4c868658f8651ddae9790b3d52cb21621c849ae021df1d27c85b5c44a7b0167896a12415131f2130b21301095a4e3e445da8090b45d071319590b4a4c9205af1f20e8091f434d64acf335c4c90301909548f90776847e632b8099ea23244ae3e931af0b15221d02ed968fb4347dc2ced4048089f35e9286a431f84d2c538fb768a72060242cab2563ce16939084a5429329e0a0ab49c7c44657011f6ed42d0f3f4b90914e49ca494895b5e3e83843ca61b5112b0cf9eb2e3e77c4455882a532b49843a0b2b5399e256d785cc40cf2b438679ccf301878fb1926bc2c9483da4c8ebbe22ed08ebecef35e2235d4f13b9ebbd0790b3c33c930e6879f88f15c6b0f6cf1264f59e5b3cc0606b3)
(br 128
(k 9 16 0x40d6e9b1f6559e6a70ef87877ccc64c3d16cb19e19e798786b112cf81acc19e8b7d9561128b659661668905face167dcfd373108b0ac9332322a9345bec1332333d17035f82fc89779fc25cab5e8977799c2adde791232257a48c1cc6343a25de9d1622fe465262a2fcb14499e8b65826606bf102163449922acf22ad3a7325dde09386c3c58a3c79926ef112cf45b2c5f92b1de95cf4ce33c1550e143493c97e89274e632435a2516b352c9c1e68b539362930322c4ba069b59879992a72cc4a52264b2c4c9032cd929b9082de069b0679f5165b4cf26e06b33c865967272161cc91c9df64da2c4c9495986b3ec4c9492662a8399e133672867e8b4894955caba5e83d2c24cf24c88b44d3c5996950cfd37035fc742f6160e6bd2470d7d9e617afb3cc4fc488f644c9df68b5f90f12e25e2e810b1878b12fe4e49e4224f233cc5fcce2e8b09b24e87448878ab9392e8948af59633c872fc42cfb25e83844af63f4b43a5c3b92f1564ba1d125fc9c3990f0f59c244097a33d334592f12f45cfd270ef0c98a94c891152257abf45ccdf60ab2129722e4222cf32743c41c895e89d2945ea5dde45c21e2aef20f2145ccd9619f2743c13222516cf132bf93a1f0b598558791ad3e59c9c779215e93e4bc224d72759a5c32489998cf121679e4328cf0deb3449ae4e1fc44b3e7e8b7989f0bf9493b27ebf8e83f9e464a76429b27e1accf3c8bf4eacc19f1d0fa52cf4f219f2943832537152cd0733e420ea3796e8926467a0e915fa2e06d7)
(k 9 13 0x1d5de32c876bc441117fbbd9649c839deff59888bbc4ba4e87acdaec90bf32c1268b1265965bbd6222c84af47dafcd709126d6210f9aa56b154b2c22c489af1b7d88da1eb165bbc12782bec49e16d743e12b344cc41e659bbc5393659b5c7f94a22e6224c9b11541d269111b53b5d52cb908ed136b72cc27c8b5f96625cef40c40e92bf8ebec43d663fd52474127153b64f491da2c66722e4e87845902892a6373177b2c40d3611531bbc90a668b2a5961da53cad0342d66d788a84117276590b08b59b3c45a36a76b92933d0b46c42d7e59885a4597270bf8587565bfc85843a2636598cf81b5e22262a70cf459562dd36ef2367f88b93afc98a1e4e4912964ecb58844489938a72430b7facc8d962294b193887916b17fb2c598505214dc0c4dbccb38a879136599972185827b2b42d16b3236f353b5d922368727e8dac433df633de6d716233de6bf14e8f92743d9eb312743d268f99e21f071e6cf58b2e130d)))
(br 101
(br 88
(k 8 13 0x1564cd16951f63ec534f92645b143b8777d9170d256538ef33d169b08bc651e24c62a7e3613d8cc5e1e24f471219da4ecf2621e69dcad178ca24878f3a3847c66664659e95266465e6326760f32121e79c659ec545a9482873538b34c454e62295671943516ff11faa9e68791b43caaa1f354488da664592b2121f178c883c3c8da1f1f21ecf86c2448490c6511a7883c8452c65de4c477c8d073f8b31663ed0998a3c7d889849fc528f34496646511127296288c97ca52328999a2e4e26653cac9692126731aaa444da0e52b2483a2229e6229cfba3888a325f99a7e3628e99c64539164ce2f112625562e85c261ef5)
(k 9 19 0x998b98bc648ba6761172a11fe325ae24c9d21ec53254b411ea5c8b98d8b999c4445ec250852b16823d4126972cd42b99491f3d50d8487fa850d3d443e5247c9f43d1243d9eb988d2c25cab2dccf9696346d4221e7799d1b0ef19d128dbee620a5a09de8bc3c43e1a3ed1f4cc99b3ddf598c87ac5c8b99f230e64dc7c33d172718a6787a9af2b538a733e2f0f11f33cd77da2e53c6c628c5529ea33d175c93545d1f33daf338891b21b0f4cc7aa630b24e86a2f1f84a5414f1b8c9361133123e4c59f198490720e4498a67c651111d43dde1865654c948614486f43d8b2b10f62912254c2ef33cc423222662ef998933164e8dbec12ec5266cf88c5c44a6209727e676743d9f095cc145ca7618a67c8d3647dae246c518a67a2c8fc5e5a434cf47e121ea9d33c8f90d4659f0907f8a8912958a3142ccf35293b6bc659e8b938932dc8c956cf23e509ae47cd76788ca62839ea4eec24ee3e6129e7a9ae6f6289db146798ab90ac9bd8a4659ed718af53c8d7173311ae4ab3c1ae7a9e4c21054a5724ad3cd737b165a27a8ca0e53b5c6294ef54e8d747c8cb3e129706bc563e7789899ed79e85cc245b9266793ed78392341dea7f1427a90733dae09191a0ef522a8390767b5c27c6f8b99ea562a2e664249991684a4c8ba1235d169d24622c509ce0e4ba9c8b93148c975389b244d729516c50c54d9095c883ae4c548883ae4c58e84f92f330e6a71534cd8a8b6bb3e3721))
(br 89
(k 9 17 0x43509123948b185bd4958f585a947f9ded71ae1f6931ae43a9cb18c909868a742c56d0b3aac5eac910b8e89356c98c2d4a1e485a56799928712653ab64c616b17ab144361229486c25e648d198e9aecf2167690b849ea4ac1cc9b3abfc858fb42e7252443888a327358a0ca795bd442ce6445371d62884c348ea841372b7fb142528c9d562f5648fb24c7da130b1066ba9c222fb33b144ad0e21695c452aed5c847e3a64a6c47e1b09091c8443c458a1deb129d92f505d50b5c7d84c5f64c5131f314ed9591f0b724e5a84bee3a7984263f0b6bae696970fb628b1648c94390b6b81e6897dc7c6bc2cc55c862bbccf23f2b21a2c4957a8cf6bc2c8497232616fb398325ea6bca4649af15079bbc43d6dea4ac9311d4ae3264d6d4ac52120c552b261a25464ac5ea6bc2c86822b1952bcdde1218cbcdaecf45c9c2e5da848f52e54e43486a62a5262b96784c58af523298a9484ae5e63142c61a24d1f62a9498b5c56d8a8f85b2748b53bd446424daf117690553ae6561db114c488a7a22d0998b5c0e65590e8b88843c45312c612f585c3c0fb88b153623276b15fe4f467c3433e22116ef90b148a8b1162816293b43c9dbcd1d67c654a09090e8b49c550b09dc6516cf6b855c650b20ecf0ce67bec50821cceef88bb57303)
(k 9 14 0x29c7684bcc71b050a331590bcd4e8b24c3cd0b4b8631cc27642f38d81e48745a2e7dc56069b14e3ecf349ae47d883c0cf323621de6a745890c2cfb498f32422233f7da5c88a423187929c95398950cf2f79c6c20e8b45e42147a79bcff4452b034db1411939c25f62430d0596372179c65ae098c6e32fb21a8c898c6d0e10986bce42d74d9193bc1ccf38d89fc66120458b71b98bcdde9b58841cfb4888cbed4a26711243033cdae8b0ef10745b5e0644410e4acfe22d77da4c798d73ed2e1af110736bc844585b25d4f318da6d8a2128f232ef12efb2364852ea723629e1e20eed819332333f0651e62303088c75312fc6df6931f625309798fb27c839f69109742676f38da6d72cf1ae41cf535e5229e0a3b45c8b9768999daa545bbc9590d2249545b5e062c46b9e5091fc445726bc0c7a8ed2623c92b2912e77a07055c9036ba4c5289153907294444f289099a2622956ba2df6b7058bbc46d62f5044d650e1427aa7642d75e87abbc42452c451250a421128b4ab5d6e22290a629b11b4392a3ce624ac8f9f71d43c87a1e221df1d20e42a508b3ee2224d472668b9f7191167dc45621369f126ef90bd42b31b438fb0a64cc8bacc6c1ce369588841d16cf1334b9334589f9de67a2ced39c6e42d762840e329092b98c1c33e1615943cc467c8636d720e448a54458a2451118a20e916bc859f1723e262d7858d767c2446c9fa228da263e1e648cfe164458a1cc21ce612279c7d2e89314cf4a93f26647d2e46c94cfe0e9326688a2488b149893340e22cf82bec8ba1e21f07818a18d883b5e1246e321df1b26697043c0dde7d89ec6daf3f081bbcfb35d2acf88bb572ab))))))
(br 129
(br 90
(br 128
(br 87
(br 77
(k 8 16 0x90cec68cacf648686979ac3a8da38ac45884f55986b44a324ae93d92f2fc86a22b11115893ae90d7a3a8cdb3f0f61d23c9ed3a15c15d474717e50d3751d470b3a8752fc36ba4379e526484276c93e90b690f23a932930ea4ca8c4c9272f14390a562d31d484346d313446be9b9ecd6b306d5193d4346d5885b91eb117e7795ede0d12cc6d2ba8c35e7ab1a38d7146ef3f93753c2bb47959ae1932517b095769f6d29626546ef3588ed253d4e52927299272bd85c8c749622f4129494b238da509589d25c8e964db4fe2cca3921779646d498c917b61038cf51d16249c94c9b4a8b6d35c1c688d14988d6486ba3ad1888c9163399a8e92c4589229328e4f4a3946b191a5ed112b7993583a4a11b455665ec9b689aa23374ad2309995c75de2c4c91e49dba56f15)
(k 9 13 0xad22a26a9302fc9d26ad126d1679ac22c5caacf22e5d20938eb44d707079559074587318d46256e90f217dd28b22a31a8d5a508f341c9f92183aaca35c824cf264b4426646b935bbc4544597b077492306d55927075c83a90755907499e48aa0e4590755ac48392393923859234551d779ac91a2aa368a3c47686859d207f33cca689ec678cf4567633e4e779ad460e95bc54b0a7a35946cf16f070d6d145b5c9391a778a58591541cd61094093236a2a1a33b529ac1329da94d70b5183fa16474912ba99424d7231093a66a77c545891a498e94753b77c1d16bf08735849afc35b45163d87b51c3d9e6930f6cf1ae560f65708b1ecf22563dd0d3543b3ca5a8a4e909256295a3211a22659f45a189d3464e6b3884795d471272b12667a2c679462db072b4f22565724dd27b46849a2c5c97e4ee0e6b778e952c50cfd4728e6b17274904a38e9a28794849b9ace9ae89d33ce919e871aeb32b0e9a2abaad09323cae2849fba4de28cd6bf13a4986b5182cd755952d0947b4616b3))
(br 132
(k 9 14 0x1dcd1454475a2fb2769ba4a8a856c94e99fa6c484e9226909b57250da3070749f73f0ff075ca7c689434ba2a475252c43fc4ce983a3c91913449158387da2c48ba48ac4d5a0f6529227712658a3da210d47a7e15c9397b4492a4697ba536b7083a7d161f4771ac3ee468aa3c8aa7e7f5189aa4b0726a9bc54a386fa782f6ae6b1fd3f230f328c8e9d474c94ff3f4db5c50c3aa6d2e15c6b4394308b9aa352728e25cd64994724e7e9b10e519d30b3793550c4d5277495c89a3a9a8e922c519d2754d8a33a51393d1c93157519d30b478242e94da4f472749308d286734da4e6b4facc2e66a0feab04796d5651ab451b46264bc4bd5b357d851a268949c9d91d9fc2d6622c4cacc9aa8daecf1121ae4e8593524e19e731fe5e5bbec3cd4a59c2d2627efb1574ecec2cc9d7dc9cb70d62cc32a049da4a6b52c2d46454b325ecf41c16e71204894e86791a939ad3e730cf938895b84ea266a85b5c3293542cd6234b78a8934483fced3513535a360e2359e9145883d2c3895d0b091a7e732ba163fdcc4d62e41e42434458ff359189d24c7f2263a48c36a163fcec3f9273f9295422ca28b341e9725979159b883d2c2f66b57918aba24912c4d19d9ad36bf)
(br 107
(k 9 15 0x9f93a9f067a7c972d8469de9d3584c93e550e69d3d89d85acc15e761df237d8a52ccef35846ced9e2465999f3d24e7796f1dba8ef07f33ed67b19233cb659cec948ae0db391ed151936d3fbee7e0ff3b26a779acfb0fe7b16e77c553aa306f20e7f948ef0ef9eac4bf17e7f9190d1624ccf41ee1a2667a7f9093b04f9df238688f1be2a1a2758ed1c779662dc2c9e894a6f0d4f51d3aa4a27e766b12386a7a8e9fcf211abf1bc3ca9e7797f230ef91ce448dde4b92341cff210e61473b35892b446d4785b25cde12f237793b3fc553a23b4716e518b7399de570b696d86ca51d3a894c3515476762ba794564a7f9fa6c5f9de2fcef059688d13fa94748d6972528ba2621727868bf24e77a8cb78ea26d24cc5196e5710d4451d5196e7f9f92916f254749ac860e2fc0d7259da3a2b264ced1db6a6c7484ea6d922fd13353bc9ba8e99874a3cbf2244868e9b9dade2a2529c92228d133511d48676ef22e25ca59dc2c598d690946474915fc9d9e8b)
(br 92
(k 8 12 0x4999e1d5d2b30499cc909fd36bf0773f87f778909fe0e41c52a8c358fe918779fe0e9b5f83bc3cef05b1d536519268f28e359269f5989391a4adde3ecfe9311a2434341d133faac95a167793d4ac7b46acd9e791f63b8fb434ac9b5361b5277783bbbc9b0f650e0e7f3c8773bc839fdd24d48ebbd463ec95956ef6789b24c49a5c4ac868713e1ed9e27cb6790f6468eae91362ba16a359886cacfb0da24ce63fa6c7d93685a8d7f3f)
(k 9 16 0x778d651a241e54210d4594689689212c44f92177a6dd2b7077a2da2cf216274d6344fe48485cfc1ae2a9d51afc1641cd36bf3bcae23cbf858bf22c5fa74d60ef3f21677a2c4ae1a1748d9e9e59eb31a23ed6e15645bbd9e0858d70d9199e8b5f822d9ea112b3ed163bd9e2429e96556d119e4c81add27d9e474a7546bf0ac8cfb191668c8539868b1954679e48b9e82cb4490ba53ab352c9c25e77a2cad156d167921156795b915224cf1acfb1265b89d27cb71d4bd0d62fa66462de2a2767f252931ae0e0e277a7c24dde85a659e8b5f877a2cb71565b8ef51b4428d121bc9f3bd9233c90c9d0b68acc4c9121e477a16f32652622546bf529210fe9f9e41129d358ef27477cfd469089311e50cded13cacc344c9978d148468cfc49cbcf23bd46b707f22c83ca54224d294893248c3f93b1516e1bcb745da5122ae48c52ceede6b42c4f6ae3be5e931a27f3c8488a32bab4dbd125742c599de434a139a4c2f499b9851c34a1265de7f9fafd371d17e13e5fa943a8d61d5269b59856967351672767868b3c68aac9b3f8b317ea51664394acf518d12fc345570709b5f96f150552354a0ded122437a8d36b34e8b709b26a915f874a3cbf26d6f1509b0931fe6a915f8bf344a2ba56f0710e1f66a1ae4e4ec6b4dacd1713)))))
(br 116
(br 138
(k 9 13 0x26c22d1e4dadc68acc4d8d64893e1214e9ac7f79afc4dc2c56f2b47856a2d2b12b45c2d7e26f0b59838cbd0714f85a6a274e32b25e95c953611655cac9b15a958932c5e6bf345de1a32b16e344fe35c1c24516bf0d185acc6890d41d4f4ace212264a747f256b1a483fb264a9b9dabc838ad7d9254d89b23c4dadc4953685acc2ddf64da4415e8f2ce6ead688264e28b1264ed3535a7c48ab426d0b92bcd7f091de2124ed1cfe136d1598b324258a6c2acb1a39264a449d7d9277b455e23c7f28c424fa2b55e931de568912c51e8b036abe8e9b5bc4c27c284899aa16bf048ab4fe1c53a222ef44add160d13f8ec64962689ac5b9521a23b3f8d73716f250a144844adda313236458d6ef518a93bc8495e4ec2d66284d10fab11a21a28f2fcea15e7d58c2c1f4751a5a27f21a2752d436927127629e5767f6d13b4ed7cae53d5729eab95f3b05291e9d2be775f3594f11f5729eaf859574fc9dd7cff2524685895d1d2368bbd36d7)
(k 9 15 0x3ee1289b4477a0eaf15a47adc2464954ad151b5c8386bc8ca55190935d16bf1368388d59891afcb3938b72ac57ace2628c9391ab30e292a6c83addae26c889a2af0f2968428f29b57ae45c855a372d89c1d272913709b83c4d358488da573f8282be0e8f35c48d1138a6e5a246a310983aac424e28992377a6e1a16e1ad5ed11a244a4683a3c92b5c79916bf9981c5254d89b5160eaf44c494ee44a461fc7d286839c5254db5e520939588b7793f48d365fbfc436763cd7ea514a83abc0ef1b9f91b1ae460fb471fc91bbc2747f52c9536d79eac43fcaf959ae1fe6bc85de0efae93b2109a0bf57d756244845936d71e6bf4ec944d97e26c44a2daf0d0ef88a42134649ae35cdab12264a1aed10bf7989b6bc867a344909a33d1328986da54a11195bbc21aef8da524351195a6c4a52b4d916bf9f88f3bc77a6c4887f4d946bf29e4d4e2485de06f1fcdb5792b5e464a43ac34458d74e95f250d74e46bca61a84836a928b14a575ae9d13aaf1121bd3a6b8ff3ac264ad10d71d61a1af25ae85c9d49d2b68a2b6131115e87992425e621a264ef9eb5cff2e4515fe8b424ea524ef212529fe6b95f254ec85670b23652888becef9f854cb44fc260e15aef26c5c92d7787f325370757889a5244e2284ab488a262bc96c4d0983a3c5294525296c4c96c260e9b5b83ca429b1fe8b1115c94a1ae129f22284ab57e242ff42426c26dde85bfc20a8aaf90b241c475a08a1948969269f1d6222227584ae566ed))
(br 104
(br 138
(k 9 15 0x15e7b17c5197e4ac649af254e8889fe75324d75895c46c8ecae922bc3255e5fc24d7928af899ac6b8c9849fe23b491af377d93b3fd092fc9db5e4a1094a4f655d1e267f0fe479662451d5f88dc4d2557a4c95aae35e364987f51d2f9c864c3458cac7dc743f97e147473255f130a30e2b1a3b5e5251d29147390719f9059b91e5fbec64897a52afa3c4c25eb3569926bc96136d1f61f6899fd362571d4790708f84bec2b52651c4d9e42489c74849fe2f90e4142fa1e269321289b3d6608b67acc46c8f5885b6770d3fa6c2da52a127f9b87f89a8daea91f68997e295ae42513559470d72bafd362fcfb1931326e89b5d4623ca325644e8e1130d648792247d6ba6d620af38957072fc2fc7651b5c4248da2412c43448e28b6bc4c22dae2fc51b5e12fb3f89b2fc84a3b070bf17e3b2b212fb11d5f886abcbf1349adc1362af054797f498e8679052dc829628f578cfabd25ae1af394a61a2baaf3fc5f8d6295664db5c4797e324ad598b32969b6bc264b0b12b2b6929c9498985b97e8b15a9ca6dfe22651a7b4109b9ea42a0aa40af3aa6e7b3916e678bf079958d647abccf498bb9f48f558af51847aac41512b74dd263a23c44adc4f6ae1d5052c48788a6c3190e6792d82a8daeef)
(br 103
(k 8 13 0x92ae42be57132d29290b96b5c49a8e4b6171d057c7656475f60a192a2cb328d476b82bd22ab28e6ba8c2463657a4e27291ae09357acc4592ed795855ae4d777c8444c79a866bc2eb244d522aca525c9ea4d724743ec27acc469ac7b5c89328caf89d1c23cb35295e2b2b35c8b36bc2e7209359abc24d5f1311651b5c5984791b47558af49ae6530d0ef459464f43288f95d1d562a44ae7aef4990b3d89d42d2b41e1e2bc558af49c4c257273bc86aa526b93a82752643c4c59abc3bd2e49c96a36ef2a526b9568a91259385de5749859de8b2264f51b77a8daf111ae4a42c55659aa60e1272923a414875c91da4aa5f635c6bc9c2ce56ced662cdaf0b928b349c5b68a86d1c5168e2cc9394ab452d4751b5e2709)
(k 9 14 0x2acbf1f644d5e6b892bccd75fc24939078985fc1d3714759c4c5f9ae5985197f3f48d3725848b949c6495a5f95e83c4c057a6e3b2b3ee7e15f13475670520e1729b9f8fb938af89c344156743486afcfb9f9374945f95f13598ab2fc5597e8d2a489ade0f0949ca448e7a41c55bbe1e1de4dabd9227e4b94b3d077c8e7a9b6b8ef13da49ded71365252928e94a6daf3f829390af9bc8c8995623c9b5789ba6daf4709741d5e05196f6d9fa6daf298682aeda86d1c8397ef30775b936c9091bee5a86a4a4b494c35254db5e12b116e48d1e2473d578755f92b48d2d475de294475164ea5a23a5c9d52957ace4a07d28692bf12d44bbc2d2af4fe925654929249abe4ab38281ade6bf1362457e2c5af231e6948478a35fbcd122b4f335d3a3fc3c94982a3c4de96af3aace120af91a3c8e890a72797f858ce5292532357a6c2529b28e464494abf087458f317a94c8d36d720a475e69488ebccc9116d744821e7294cfc6b9fe8ea2c5765250e4211da5c944dae672af3aace1b0b)))
(br 92
(k 9 14 0x13f212435530711e4455e4260e7d90f0af3ac44612861ab31092bd662cc59891a8c48e7a8e95596accea55c45de143291ae2957e0ee75558aba9653d467559c44295de26d5e6b879a957e0eaff0b4d3ceaaf59c861b0b0a12ac93898a97d827d672b29295bbe422cc9307729e2167aef4ad075587b4aca7c2c95ca455e166b87b79cf56627b4341c9ec6c7b27a94cad2721868b32430d1215592159c1c9092251d6648435a4527131022a522fb8484d4c654cac236639aa4e54c4d070639a91d21d52fb12db2a7a4ad1d23b2d7d83acf636ef14f23e567d8a94860e1fc4f9ac13e6aa19dc49cb68f8996510d9ca5a8920e52e36479d446c5f1e55a10b2123cea4fcf5deab0d727cf257a1253cd78587da566b96d5223d0b4fd2d0ea6b93f3d77ace22cf09b77a0e5056619f2b26c50afc50acc4d843aa55621d665fc1c518936797e28566fb1362bd5624d9e2bd67139484dc1c838a55183ca7d36bf0a5d0d0d779f651457c4e0eab1f6939133ed524b41ac9e2dcacaaa7b1b778ef122548a9a5c4d56cf286858a321dde1530709e54c4c4f87328c4f3abbe5a0ea86c2c9b57ace2225eb3282bf1562bd3659a5e26d7f0720e44491122936789f102c959c4e12ed)
(br 132
(k 8 12 0x85b240cf7dac53e799071e715126cf083a2d3a26afb679c44597a8948afc244e241e66136918a8bf05ea462a9b2ce160389b4bd8a8bd2466d85a6d6217e8b2cca32c427499459667167b5c10e359c5da0f31d4e2a96788f28c9b226891124947126f2926e0dab738d1d36b124222562cf6b8d72446bac42dc9b3ccd7588329123fa6c931ad231513eed5fc341c5da678915f87133c2462a2ce162cc9167c95ae28288c54a4bb44469292b3c359372f12606b8aa4516bf8396d0f7250e22fd232909badec252cbf92c5426a9192b3df6054c46aa1c56729091aa966ed292b08d72fd231524e35d5235e222fcab48b3e26ad)
(k 9 15 0x33c89913244f386afc1b56e112a92dc839359fa464fc38abd6e9b86b5c0715288722daeb328e9c91b08d95e7d5ba6dae0fa9f216911133ea0e52a4c488fa44cef2c8ef91a0e52a6d7eb186867bbc16e9f4ad1d77bb44d99e2644ca7cf35f9670d50c847794189890c2c5bbb44550b1deed57ab44fd3616e3aa769b8e277a6e8e14151a24909494947158a6e2a22c494ef9087758a6e16d704dd05218a829eafa49df218592910e89d052176ace1ac9146898a944d9e44c2accf8e845936b72accf89c1d5a125435625684dc5444d1d484794dbb50b50adc4394609e8ebed1b28c2463a8b50b3dde21c8b06b1ed4383abd0b10e45bbc4354aa90af89a2a242ff2bcef85b256614a679f448a245290b4499f0d10b13a3bd13435268b488cf3b53e3bc77c9c8abfc5a516598791471b67c4d5a454ed27c256ef8a98c44877c550ba49d4778795994645b3e3aa15f8a12922dca99ea244497e17e7521d361d5670b0fa5093d4351211277cf41f62a4f67e968db25075a3a5285c3536b111246c858f6b31de2263a24b0b9ea2d421133d116b30ad22636a354b3daf11))))))
(br 84
(br 103
(k 9 14 0x3bc778fb2acee4251ed10e243477b4468a1286a2562d709322dde11b38a4c957d87741cfb22290bbc9089588a4c4ae2241c22cb295bbe42ab5287948445a555e3ec90bb44895e3ed1b2fb443f91e45ced3455eab89812b1195b4488bec958f24452a8b6bb14435a2848ef15b1907589c2421b4344cf644e360f33d4b447c1423cb70d95b4446e0e46dde12d88a527b8981e68a89ca43bc8f2d907508f211e5b96c4656ed03cc75139488eb460a3461a8c905256790f241479a29c43b52d48a1e2223a4b8cf331ae4796c56a0e44c8723cd7689fc96a3a6ba4612fb4991710d89c2495909839117790944626ed143436260b31d3b449c360e46c82d0c76a0a597788292b1d244434f282cad1ed107699e264e4889a32d29f0982bed56b90b97d86ba8c8e9af210a8a54a32c6322bca527695b5e42993ee1a434a51471d24251b5c558d745c5c4754a19c8ed1572fb88833a84254af8e89325a95256875ca27110f623b3d778a52be1b21768484e247692a509d9ee1a958959ec95a4c8712b41e1e8bb688b1ed0720b2ba4abc4588b95810f2b9fa767186b5c19d4a12d88ab48792d51657054383a95a2c8ed879ed5f130799ea5a0ee3da349323c878688d44c87768a292b90a4c0bf2b2da1e8d82ae5a223a56c1d1916290c348292128e8e5688b6b858cec25b21a3b44ad8388eb45f60ea569aea31e66bac432c861b492327da1a1026d439194364282ae451cea6b857d145b276a356c4e12b3)
(br 89
(br 133
(k 7 12 0x20b4f45c48612d72424c828e3b1127b2176bbc51852b16421ff21057d3e42c94c88ec447f8c957c85db0d1217f87335e122bca507fa76429914b17242ed62844656ed5cba453cff2be4219d622b50e1ff2176857c860a4752d24251c2484a3b058c83fe433d415590579477fc867a8aa944e95b097488722c829b45448b7fc849b972a314f29f4390abe1ad1)
(br 73
(k 8 13 0x119414689d32d1ae528f384c3451d0568cf44855e1ff1948532232e9445f61ff0d4451d24e96a3a90c15a2c50af14b2ab5c16f4b6b95f1d2e61a111a2c4d1d2e5f644cd72e4af11d5692e44c458ea4bc855f0d23a5c91328b2b57c15a244cb920e2be26d12426891e57c36132910d0f35790d64d3d161fec54c86499c89c75f644c58c34b78486f17c8499c3a92194abc5792b6ba5c17caf8992f7494528a849b50ead057d1509569138ec15a315151958d13a62a44e122e487083438ea87cb52b88888c4c84a563a34495ba44adfe8487b57c344dbbe421de5c95f1d21b0921e5150f2bd5a4554555d4377c4e52ed)
(k 9 13 0x1a2324d786a7ab11ae435922269ba5e4b2ac4391f3b68c544163226457a2e4246457c552174874a94ff13645abda2c523a8491d4a61a77868ca456c26262b5d244c5bbbc629a226e1ac990bb46891934484c3421a90cacd768cf56235c749af0921ac9212529ae8e86d4f4649af0d5891944c52cad1d35d3ad18a88aba41d68b1114a8ec84588a59087fc85d2991364552174c5c588791feb144c459364b87557c861a4548ca433d4b5d2d16290920e7790784a4228d1368c7468a0e1fe26d5f2108b4ac261a1372177b25da571ae28e1223a9b35c55a95a23ec6b8d774c2412d749b52143e2ad14e8fb35c8c86bcb5d235e1b090fb1370922e1ac92328a837c24d796895bfcd79e8d71fe4b936518db090879dc87a3e7679a961ad15882961b2127a96852c861a991364b911a2bec8989b1edfe2ac485170d2329eba54a29474a0a3a68a1069d909ed5ed16292945477c849099244c89a8da31d121869216290d45521749211f71d12133c4da2a50ef08b90c35927491d1134ad163dc85a2ff0a348439936c9869d30915a869111363dc858a1293dc4da20671ee433b74abc8ea56474899d3099d84497441a548495e518512852a7b22668a36522232d4251328a43e5ae955846ba49511244ceea33aae5db47)))
(br 107
(k 8 12 0x172fb1a30b22e7d87da8c9b688d13ee7ab10fb4984abec5892d4ab453620e9ec849545b142333d0d15bcb56216e2e57b2185ba48396e5c897688b77d85ea6c99126324fefb1264fd4629536d15889915e91b46164844da6420e9b3f926fb1261e67907f1b5623ccdd36d162c34458b77d8d10fb8685b972fb83a4e522f4345f60e93ad1d372d0a37d90748d361a291a0e9b3ee530d588bd85c240a37dac41bc3fbed629b868a30a386a6da21073ecfe9b24d130fea3569193ec2b612226328b1167d8b184a6d7a21a9e947689fc42e122530b0ad5787577cada219c949fdf6931f668942345090fefb44a8c8687f689d2464d13a51e213133a55a424d115a889093fa1e7910d21b099ba8c9dba5128b5b8fb095a9729689f6932423ca2c90a2e7d8790dab168a6d8b15)
(br 91
(k 9 13 0x57bb424517092122a32b44c8891b94911425570776ae4435628a845c644fd26b999921222ad22290a845191d44d562551325689a4ca394ae5daef02ad5e7f915899726107fcac8ac4d1e08956a44a541a2e6621615ead8aa0d43048ab62b130ad15a838ac1e120774894a8b1133fcb99598c1dd225c9d44ae7e83a2b3b107579724dd078490745626ab76ba415f2b23aef9f88dc250d8384ed2b41abca51235794b3d14a43d1e42436abc9da95070d5883fd0941cdc4fe3a7f92347cac295d296a0a1d5058ebbe160af7490986a0c528b157858abd1d47cac478b12129dba5070715a2b5fe2863aef04895e932f842455abe8f0d41c4e2a22a13b9093b8aba5073714a435217f91f2b222296421e49528ca58e9372931d3fe2aef08b28956156a10a14997c7494186a0e2b1303cc75728991b5789dabc4ac7513458e922b3b4743f95f1355c1ddad11074356241dda20ad108f68841ba55b090d12b4ce212ad344ff138a87687f8aba4999463f84352d9da0d6223a8acecab76b454a41c224d1b481e63a7f83bb572fb)
(k 9 15 0x3bc42c8f84ba48b9f6455a22230776876c4476c84d18e823cb6cb63a1fe271121a89a0e41cfe44e1e264d112a3b906ed77c848aa7a76ba54ac50fb4b90d4260e4244151d7791e0ff3f86b461620f171334b9053a4fefb6288ebbc4da9e749a2fb21268a22a5042ceee99583f9472910e51c44e97d91d1a228e721ecb0a8e5b1112a43d0e51ca5df3f1514b63a25459d3d87a1c878ff1394843d14439a32d8894543487cb5d244ce984c1ddab915a1370b20e25ca3c1d36b174876c341372176a8449936252ed77ab592126285daef1da454ed2c50b86a0c48616589237692b44c9085d48c362a9b68826d1b2a30d83c244360ed10f674a2e84877d0d0d48da30b1234d9d20d19faac1d52991a6dde8992946c4a52da3929878798eaac3f874d149149a6e0eed5c883838c1e2622b054890787c442b6223ce164450b8781962aad48ba47790622b0d4da0f2120e4188a8f6e923241c83c4e2223c8aa0dd2ab30841ba479852ba474c551f2b1218ac4c415d2ef24288c1d173320e8988f558e944d060ff0720e4862ae94dc5c4ed16475561ecab0ad3262a83a2e261d43dc14568ea7487b82a2c4b622829458a9158eaadde2c4a524c4b50d8792b41e3aab478ab14b2b2c44ae7e1cc889274f8ac144f54a44e2ae90933c8a558c35064650d25682919445d24de1b3f12186c8c74a1a9b874a4545958ab2527b3fc9332627154db449091e243234d89b137217481d47b68a2c74a424a51d484e923a7b68aadde106d18984b53655c444aa272983bb58aaf)))))
(br 132
(br 89
(k 8 12 0x344d73b0ad1a29d15a5e9ae770115a4e92140532cf17268a1a4e8a593a6d8a89d06b368932a21868a6b56b245687b4eb46022943da741f53eb90da0f73b8ca659e711da0af01172ed1729323256a0248572cf3d840592ed24c80b3d168d0c92e4d1499193a4c908ca8d3ad18a84a9b4689925ec84a30a3a8da29d1a26497a192ad1a2bdb4937193475192f4dd726b075a5937bda4e02264c91323aae5da9b2422f4a52b45f94f10737518d790a75a20714eafcc92e48289d90892a6e9d51b463224a8ccdc4392a6d0f65e8c9344bd9ba8ca1c849bafe022b44686d56a4ced22aa2a4e0c21ac83408e2bf276d19293b90a75d30b)
(br 95
(k 8 13 0x43499a7486a66b128622c8374c2ced21628d16435564952f4dc049496235e168686b06b5ec2e3242c5e8bd4e831af499369ac978992c51e2449935a2c7691a5e95d55448c953a1e69791e8125e6b36a6e03230fe275a21851642c4db4485a5e8b4885eb5c5e93b1911a1ac9b4e88f26c6b5ec04e9092a168ca8d3ad128853d3b79c647983fced1b64c344990b4d5ae276830b19da6de6e910d13685ba5e61e74b42daf2508f4bd16559370d151a75370136c54099a8ab4568bd091a8ab4d7013b476ac516202b128699a747f23a488ed809ad560c98a88092d027f0c98a9da2f45ed2e026b4d8569194c9562027135dac2653656925404474e24d9b4d74b1928ea531b49c1c20cfe24e363a4d11c501359153b50123a8a83fc750d80b45562ac3cd623251d68c644195a495e6e911e205d235c0616a5)
(k 9 16 0x1130d64d86b48af41ae261e51328d36c91364047693649add2206d35a4c9b64c1c4ed0b56822c45c4e2aad27655c1d1e4fc97c5449c1d362c44dc04137475892180c1d7ae9216404f642e4648d1e194ad464930ad1574f9aa3283898ed29f010a39b562748e9216a7a6e6d80cfca79da5746d10b488a32c46b42cda90d3e03234d8cf1ec8da4ca18cf868ed7491321b213a68e184589da9114758af4a39da6d47aac21a5e8e90ff0d36d1d624d51d23ce98087f1263fa44589d23f9b5da9b83ae48a8932459e12949d0c6795649c660e294cf0d674a1b071072955743051a864ee0f475884ea8e2a28cb9146bd8089d13b0767c6474851cee1a20e529fe021d286a2d6249adc4560a455d30b419012172321616285a0c74aad6f150bd1b632544fe12b012c4935bc1d1e43501058c36521b4e9858869e4b128e033f1628585ecbd3780c8c3692242d4613aa3245921e5050c94ea8c3eac4519630d9b94716249adc2754648b2627154db4408d648d14ea8ce98089d136b1137013684dac48cc2c85c052e464464d135ac50142c2f6164849508d27592a38090d17a2f4db2558a6e4612a68a669d13517b2d27e86ca536b1046d2cf645858a42c914390af53701838a314636a6c1d2389b536b11378594626e6d4db44489264dab48695a8089b5881b5629b68af48589109d68a8d3626d1323268a4a89a8d5ac98a835a32b11628308358b44ad1060d74b49ae59ed7)))
(br 138
(br 104
(br 72
(k 8 14 0xd720286afc6b899435253a57f0b0434ff3b3a50620ce98388f106939583f8ab49a0e2620a9328daeb7035c1cbf35d13948a4c4e0a29294a73136784de7264a532f0bd3ca5264c8449afc4ed539ca531329289c1494929416262274b9dba516c50e925882b14d63a453e0ac52fd165252924289ce43b56ee95589d24c6b51bbc4e6fe5253977a2692891a167fc94a0c4e1a25f4544c409925bcedd243421a2eb26425f94f74c9474bbc1fc6b24cbe4bcb721c4ea6404ef17a5b993211932f126629df0525264afc51e564ae7624ac53269ee9258809926b1130c72564a75469b)
(br 81
(k 8 11 0x101277192324668a4ee028eafc5895a1067f64951808b713a49c643f93a9ba2cdc2cc6b9d892acc8ca0e1624a2f4c9809acb1232749252767b64a75374f23a21441ac676324648e940a74b14d8a52856e5ad1b09b1ac67a0d621ec6b4ecee32d71193090151d233c8a12f6726b84ed254f8ebbca0aa609d41aad1ba389d06b4ea14324d6b19d8a10fe58a0d6e106ab22c499ec6b778b1085649ac7f2727693ba38a3abe7b64a753713)
(k 9 19 0x571926b33c324d6679e4314a1324d718862c1cb7b48b79c92f18b072dcf2514a51de9d9ae51d3d898a12b6da2f47796e3598aada28998e9e447464d155a5094a6112ccc20d625151d4c8c5508b73154b211da3bd6215d8a29ed785862c1cd767c3c3254a4c867a843a95a993c9fc20c7d5883e8793a68ac50e90d679a58b28f5688f28a8eafccf4c87f3bc4edd2b71923247ec518a3160e6bb3d4a6d041c4d5a4bd2922739272a4cacfa3bcc5528a5b5c9ba0a8325e9ca9652cf62b5398dc4cfe129b6b5c252c53587d29516252c53dc4c959de89c76664342de26256b7275ae7d1924c99ea50c94e9331d90883074ab5925fc6444c324c2e956adc3e95a5fbbc8c9923ca5267b168a9303be0e7d4987d0fa9992b3be1e790793ed151e16e832522de73130fa76d151d106959473b4b7898eda29398e9e54223a76afd3218b2144cbf2326152890a263c841c3dd2c5111809118eafd3aab1266789d24ccf3d894a4ccf958264f6839ac1ee1e9d33e761ec9720a9301f91f3b116cf36a943ca4287a758a1fe991d2a509dcae8e0c99d9ed6ba7c843a525a7c3e16b30d7164e9589324bc7918a2ddaeb1348c524c4c9ac978ce35d6eb13e874e04851627495389ce44066e4bcef7f9371933b6b840b16263bca5929a3a76d744cd226e89cbcfb693f895ca51920299324649da56ba474963391626287691356b24b335926792029c992164e93253a227654e4f27f12b44e528c9254644057f514c8b19c880cbc80c95114e4f213b2b1633912fa7ab5d26da2937147a28798ecac1e5321f479508c9276794e9ec2ba22649264ad013251da88851e58b2f0c5215421f4869ae6d58ade429b)))
(br 116
(k 9 15 0x1628b1632b2841df0b45ab4929da9b058a2d1e1b506494ed4dcec5088b5684ec94a3bb5371312995a169d93b4da662b516d70fa26d2212b20cdab140445892a6d0291ac8a124448ac66a28cb3528a3768a51625d1626d29e24e562c5e67d10b9292b42e9e3bd1999a7412f439327f24d162048b998859ac8ca4e9ead0c222cf2eda2837a741e725243174cd3a81166a5048ad26d4dac485879c96561ad0b99a4c234fe49a2daebf20e1da8b898a2a0c0be93459db13568ad137858619da0c5087f56a2dae4ec3b4ada2a4c0d73b36a8c4ed46132ada290d235228b5f85691a42d3293216ed598a2ab446a4c7f1da8513b76a2e9d29295a9e8993b45ca7c2e4a45ced4f8ed45a4536c90814e92223cab20cb3244c22ac831221228190a6cfa202a5106b11fd332570f14b2120e9585694a649ae9e914589d09d4089d3d957330b320c4ea6de66f2565f9362ae6626c4faae9e7d0c90f264a6c48992bfae8799e8859e43c8c240b255a8ba286b20a7b26c13691469f4559842b48d9da0a23602908649b562065234adafcd4325399695a46cec4e55d46ca4a4a730548a2e26c5)
(k 9 16 0x5f96e6285f9fccf10545b15ae3b445891d263a95afc41516c57786ba744d9665193abf33c998de4cd0f21b2145b1632a10fa5ea324861a274ed435421e67d2843bd224acf390c35195f8a32744dcf43ea161b537250f2a094194c3437885a4c494da9b28cfb196b822e1a791de26daf1122e2a71345ca490a1e369213ea6692c658ab10bd568bd6b826cde459e57e08b349acbf0f64d89d84da0f2f79da539136838c65750d79d64cf459e58a10d3c88b8cafc1bc7d4db5c26cce7991115645b3cfa22e1a5a43e921acc657ac55889b2ac2c5e65589b8b8b120e868f3569e516c51164e835acc358fe8b3c88b8cafc62a26839ae46566cf50835936bd09dd4441c36947679dc659eb327622cab26c4ee326b23293a793b868a322c9b91afd33011361466b26c86c4e024644994628d162b51d16751cecd7010fe5190145a84264a590946146ed1468b216993690b1329b2368b285230d5f844d264da172546424e1e184a15190b90c34186322b53651492a4d1b0159856c9412341378a52b438a45170d29616753d063d8d6619d86f4d826d465fa3517016b8f31e611ab330c944056640537170ae848a6cbf92c8490b5e1a4bc26b2f569e4b12fe0229e3f18d2989a2d8ac9)))
(br 144
(br 103
(k 8 12 0x2c5011571322258a0307024526c5359434641e5561013cc74d6c5838ab464c541c436324450543421a6d528ec5291d3c93aab62cad06d124a46459435a2264d111968a4c3090d68a0e2621aab10d68a0e0eb90793883dcad1a8c94f858a7a4a76c344748d83a57015090d21a995c8832568b126458f69908386842ceb014c9e4958a5389018598a850c51c4f676a75a2b30835884ad0745c45421164cc7432c34195326d24448af6021664998459926995c842cf4286993cc74bd27a8e88b1ec49cacdb111228ca570510a22c8352853d5951cf2b34cc35a2d7)
(br 131
(k 7 10 0x64ba41332d74a1ab923a86b44649293bda21af334f45bd15d29d24a688d1968b99e81b536d786ac48b8d76892d475925c8d18689b14f96c4c5e8bd68d15d2c50bf2e4daa293506b4ca2e68d153a1225cab2a7cd57a226a2afc4c88b26daebd11751e26a2a9eb99e8ef17222d8b4f097a6cfe314c935c5c22e5e0f29318a6b95b463b01)
(k 9 17 0x16280ae445b1449b443b5a27494319221ad15cd3e023b4d108ca033ba3a174f62a6c1da9b648991f4b10fb015c90127aa7bb5a22e4e90fa45cacac8fa48b458aef202588d10991f65668ae52626d3322c3d926d162b5c202c977824c79a2e8321a8b8590d80b25ae35c831de6b8b13b5073b1131d2ef76aac588ef8588380b25a2074a0c7e8ba2c27a769e5d23bc276ee8368aad8a20276a8c3b53279a4c748e98089168aac51a5624ca7a8e1613268c04e955ddd7ea50997484dd1d116882661ac92e44e8b91b49d4db452617288b5c26572ef09b1320f6993ad3d722647564c34515e61476b9930d4c86f17e994eba45c885508c93fc649ff0d4c842ae4a790551e560eb1da1a65263a53ad1858465269913252ba48b8934cae48ba4a4ac5fa5692a347dae88ba6d2b8e89dc961ac9093c64465736935af445dd2126bf4ca7432536499473243c8de435926b10a36a4d3221a6b528855e8792f48c8a23c9ed3ad18088b514a524a8b8fa1173b45d4ac922e4b92a20c80a5c9f24c7b3eae424c418a23c9ed3a13b41a754ad16285094a4e8a562ba42fdde43501082e94690142b2428489b250a4e892d3c5a677438598ad176acc0eb0b315a231485b44275a32977864a843db143d946d17694f0b93aa6448972d1035b5cef518ef2fd16244689726d4dac44ad4f648a12944dd369168b144dda226cbf2ccef64bb61a16e06d35ae54679bbc344f6d710b17a6b5192f45afc68835a644bcd685b457a344f6b31a276899344ed778ef8e851a729bb45176b93b09d9d8a2a31325ecbe9e9b1325c9a253e1a22c4bcd69904e9e4f65ba5ed18ecae0323)))
(br 78
(k 9 15 0x33c51a665999e58c6441c56942ef649131469cbbc778b389ca42b479a49923bc9b948c996859a647924683b26a22ce732568bb45f9070fa2fddaef07b67acd4209b3ebbc514fa8bb159228e476662cccf51a1f190cf2ceb2791064db240f649948b1156592362fd564d9263233cf244cef26d934513642ca359a568992377ce5a3110de76859a86b21365fc8cacc1cb304d8d6bf379da913c8519be3256451ab31d13d2fe668789b48ca517ab351c65a221e51acc52a0e598519ae46bf4c851b5c4186b51afc688d151a6d920b24acd6bf18a2563db24d1778c5345361648c8ab2b291aa8d1629b57f3f156252910951e556d1628910feab1564991c4ada2735fc1c26d0b378f61ad320f7292641ee264ed2b5f93b51c64629364c8f6499e5a2b3a28419361ec9b6bcfc4d85894668a6daf2308984dd14f2d1368798788c8bd4ed3685b4546b39cc044658a68919083346165590ba2c957e142569a27b07d629a2ab14a344f6d7156bf119559199d8a2cce564e48c9db4585a0c68a4a0f725488d124a969b54653c1fcdf2523288b468a9b9f88ca6494a032507b94b44ed24a346730b07b26cae49d193592949468ce616a3093258f624ad124a7692568ce6170f17a62a1625285c94de232808bf92c2d327691921e8cca5a3455993d1411a2ed94a220612f4d155cce334512a3bda226461252d18c855984ed156d188cb60ee9)
(br 72
(k 9 14 0x67b14126ef4b99eb92164fd8a35c94c4d9ed117e9192e83925126995c85c963290b99cc2c22e72c56489b25d070a59cc2c359075fa261ad139cb15a30d09b7784aa6e0e434a109b77a0eb912977a2683b159241c929134965ab91de4db2448dde156951ad4583823d14cf89ca44d89b8692377ce5a2ed0b13b458942c9778b1324cf6b8b114b0b5f85899e3bd07a29f42ac7b48dde8983685996aac498b19ba5a9b83bb57241d2520a67d3ced1078b90725b1376a6c8989b2fd9244c94c1e8a3bd139ca2d8b110a525286cfe162fc95a168328e53e169b09b96a1a9717e86a9422d0d96c1d6215a8b09b3ec9420c8d5284dcfe0b391a226e7e83cb58a0839ca941a2ab24a86a0ddf3f155948b91725d09b5c98b1196c1ddae91174d8e921c859ae1a4ecab2268b9e6c55285f27683116d722e928e92c4a386a6e7e3bc35936d791856c4cd76781d27d8586b8ecac88a3a53dda8ba6cd10ad629a224cab5fa94316561d32b08b74ab4d17783eac4e94d8859b57f3f18a16274aad720bf94b14b94688b26c4a4e945936c510e5f9d2932525f9ad5a24a8ba52c50593446d559254dae5da24c3fa546b2fe3b070c52b462b4626106b907922cd6c583b3e8b01)
(k 9 14 0xb11630d16267a842268b889133b5923b50d58b149f966678588a324dde599f6222c4cf1628599e9986ae4858972956212eb1629dae9095835cad42b36789b2ccb13a57a1dae90ed4b99eb16290d1f51714636cfc4dc8c6ba56cf0a31ad321ad0b26e2eb35cc04628c59e85899e629f428c7f9fa4667cf62233cb3166679f491852da52333c264f2b3958510d7195ecf6023bc629670176828d362c4c56bcfca509b809da28e1662acc42cc55991b6b8519ac7b89b3e1ad108cb5c3b483a2e2220c22d069741e32c5588b1113459dac564886a6572173071065f8d74b836afcb983ac4588a2a668b88b1462992ed74883ac4b2a2e24cc994864ceeb2c521623c6b2168335d621d23dd14418934a9b58a12b2b09362c4c49ae59f112161ae41ba4975899f050b12948599eb9418c514b0b1065cb3dae3143156641b3e1f0d1de899d2ed688222ef09b88c1ddab9125569722230b3161a13707315dac903699e52c35ae4a51962883bb572b120e4cc43d6683d458a4fc445730776ba486a465990d48c88a3286a5c5ca23075891d0dab4a1f0d27620f3bb290f166ad82ba58a17e254c577cfc77c8c2556e255de62c1dda1ac28c9335c4c8c98a28e1a8321a88b5c8c98ab367b44f32d))))))))
(br 90
(br 132
(br 104
(br 121
(k 9 16 0x13f12e26e7ed7136bf17a3ee5a41c2ace29ba4ad714616735c94e6bf0fe4964ecb4e9454d4294fe39c941ce4a1fc8b1ce6b0753cccb384e9264f1fcbf9f8b69b62617f2321eb3093598b11fdaf3f9289187f4d4a9a5a8c5989b5897f3f08748c51d6d4f0f86858aaccb214439629714e58aa60f290d72fd1a7d8cb35c6bcfd1625eb308d26e463ee7e7322e9a97a544ada469fcd61a855190713665c5c2ce2e4bc2cd1b4b358538d6b335d473527e4d62e50c6b90e35cd65f0d29626d471d4b847b2cd717ab30bd59c94479966b86b59c764f0122e26ca743c8ea3ccb08551a36bf528448fefb1264d880a1546bf9f837cfc379574feb62fcd2a308792c3d670b196839f615b25475ae17f3f0e265ced37869073ed0512f4388b28dae41c4f946d739c948da46949219dc344363641e4235c6b9ce4a43ca389d7d1a0fa671264f9fc6b8d68b0a36b86ba2e0e7d86ba8e264f12f43d66658a36b88b46df646d0f89ce4878d714e874584d29d010fe8da1f1351a145f9966b8bf48453c3e0e4cc5fc6df6731ae236d732e1a7da5e6a23ca72cc4dd4e8b2ce599374fe0259e26a38590f25a8ea2c2c6462cf338e839a4c8b8dbec4ed666ba3687c4c6b94e35cfb9f845a9cb332e1e544a735e370d54828e4ab311e59a02cb09f28e3a102a392b5ca49ae59c4e4ecf)
(br 125
(k 9 15 0x1d4b70ad43a26cf10e41ce64d626ab056c54cf488b39cd3a1f4ad49b2c319564fca54982951e454a549b2caca0aab14a5589f3a8e94eacce7271132349d559152753632cb727c89b3d262ac49b3c4dafc4e92667a7ce6226ab126cf20a5f9966789f32cb955d443a51355889aac89a4d9e750c645526b73fc6c678cf2fd26152930bf88c2c97b3d662fc5fa5ecf919351133f97f290934f8932bf133f8935fc542fec62749a9c4e66bb3e3612fa48e94bd9625e9d5fc8c1575f9a8bd4b515a4c4c5b9962026d5fa4c3a4ae3fcbf49ace4e4049d1ae4f9133f8e92c51eab0fe49a0258901244d7568ff35d121628a9af494051eb70933f92f14a4e9627347b2c27cfa4bdae658792c50547b3c2c40e48d474e2cf4f867a444f926319f48719e3a68a6b9cd3abf99a2c4ce026b9966792f1078a99e8fd2c679ae1fd97331961d49359c9d0e32c6b8b32666b8ea244fe522b63e2dcb3a39158ea4c8d92f2931b4cea2cf82865c7c9389a9c5561c56e24597157489f16f011274cce24fd36d758a5c44d2f9492f809472fc7f1263fcde2a8588ec5440459c74ce2dd3f498f89f17f2947c22cfe35d7e0ab57cfe5b9f53f158d84bd16670b78ab5c5e91a4e88aadcfa9f0a5456be2952313e970d79cc569e97cd422b013e99627c39c057e25d230ff156bd9e6627cd71af2d13a44a1613f434be028ac748084f97f1b8a9d225f015ecd435c9f58831c8cbd80851cff69545618ac364e27c4ea2aad09f4eaccbf12644ae42695b15d33589334a5154e9054a488a525454982c54fed72525ea8a48c3fca61a8ac067ea3)
(br 101
(k 8 12 0x49cfa33e4a4541fd2612715518934bc7c49d264bb3d5a1438594eb31625388f28e173124a89b3e1f050fe1ccb38f8b38590b4981ccef254c498c5429caaa6c93a9c7e362cce987bfca18fe47d0e48d174bc8ba5e25e3e9b23e7f1368982b8c637a6e4623c7f272cf85d5d4610744d6e8b16e9711f8a935839fe661fc3c89d2956229547390a386a1433d622cccf519cc978791349459a4a4d62aad12e598b3929494d62abd29633c8b1fc35a5c679153fa8e76126b329435a5e870d0d63f92e908a55f8a50fe499f452a249d92f8b97a8151c764f01)
(k 9 14 0x8fbfc3597e5186b15ecf0a733d462bcd6639a85fa2c970e60d74b6ba8d1a33c51cec5f83e91aa367a2c28dae55d7e15ebd979ae4e0ea55c5ecbcd6af22a12e8d1ed124bd1f15b5fd5cd6a34dc048a9150fe39a9e6a22ae90cf92b5c29d7a49c93b3ca8875a4a5d1556c7e0a22b371ae93c941f53e6b8cf4555b1f51c6c99855cd62a33c22e2a45493abc93b3ea6b3967470cf939660b78fa5267d2d2745546d70a95599e29ccf59c3e0a08d5999f3909b94a14678bf16691abc3590acf518a3998cf0f645acc2ce72ab878d70d6b393cd428e524d61e4a451cd69643c18d6667abe720d6af0d6a306b59a2c33e525666aab93c344cd6e9383fccd279ac56031313122a35ce7258d95e3a45795a87499252fc43caf92ba56624a89b3c8a93f44d1c8a8a79fadc23e739f95e9b11e494b6ab73153a3a2271511ecf56a8c4c498c552da39274fc89c555a4fd258ea4c28c89a4aaf569258e9ae24296a63432861d68f2587ace0a242a72fc938bf9fa24518408d6a35ec8c51a2e55a942fc2b6bd93a3c8ba4eab9ad46cf0855785ea154659c87d0ce62b4ff0ce35af64eb317e578d72675310e57acc67966a39c85299ea317ab3938ab1472333c2f50e47d675189d3cacce72517e17e931261e4bf45acc5557e8f867d5cbd59a8e4e33c6b88b59c8426e7e6789f94d66a339c76030b))))
(br 89
(br 128
(k 9 14 0x92cbc9791f4be7efb073878b925e839ad2e15735afcad0e689519070f2ad2fd5f2321e48d072b55e06b91c352e10da5abc3590f65a5ce3430c90cf3ece6895186b48c97bed2e0f637c1d2307b8395b13578368df1387856b24b90bf3feae9f99e48cfb4b851b2d1387a24c610e74a5c5399f0f11a67abce33502f646e94b92f0bd4c90d3b572435931f09ad6c3266a86c565e1bcff23c4c912bf9192f2fe2757075ad8972b8324ea4495e460ea577d86bc8e3f3f519171272f0a3287213a8a3a64bf2b886b24b935c8c9ca2a1268d21ab9a5c4d5e9b1494855e4495a19ccf2fc8fa5c6491d3b572568e95fabe963b4ad09b2bd0abf9f88728c92ba421ca39a9da8910ead87c2c4863a1c43ab24e9868bd12e51c351d0994592e930bd8f93e6b24a74a74ee2927325c3fe6a9d2264d5d225d0ebd19e2926b978ff2ae3db3d471d0e64592e1ac631eccf518871fea37d867a8e270d448932746b916216932166b57a648e90e39851c8d0b6ba257e1e467a8c11267a8c8b8684ba266a8711752489c353264abd5b27)
(k 8 13 0x10b13f7d90725a5ebeced3aa1e4b442e0abd3b5ae8921e0e6bd938438e7274087da1693b3ce207153cd52164c9448ced4fc679db4938885abd0220e65a26ed648ed1aecb146cf54ab43ec9b4999e1c51332dda11a454e2a711a44d3644ce2ed64887a4c4388951a9ced0f345a1e11290bcd46cf54c3483a3a1ac9728e1a4bd3f7d8f344cfb4987dd2c474d729d52a343c7d88ebed13434d744c9e3e21ed73ec43e0a8f8f37da5c89abc3fcea8987549d3f7da8e161e683c3c869618982366b4b83abd9e1972f04d8d71d5532386a8c1d5522055e2cea987c4ddab90fb88886bcce2172a310d3dc3c57a1f131aecb7686ba929d3b44797e2f4ad938769d4ad9fa1f3113a27f317695b1117a76c8616e9))
(br 134
(k 9 15 0x23e8a9260cf38b5ca70a2a083bd45413c94174ae408954a9c4ba4e50552b96ba8ddb1b098c9d0f5c88b6b88aabd3615298ae4ad04091335a594b8a915224cf54844a933193b5d4643c52d154dabc4bd358aa1e93a2c6783f95f352da5bd5c9a96f0f4285bd5e2a2e43d916bf07f368f68a9121ed9ed793a8e031317e324971473f53889adc51a9c1fe263245694e44a0546d7053a2d22bf8a8974fd1b1164fafc24747398a74b9561b47d2528951b5d622fc5f9fc9712f6b83fb5d464bca35fcfc44d6e2ac64a8dae21c6b0993fa8c43a4d7f27808bf0bf35d172f12f2fe622fea22fcd758c6d9efb15e4d94e2a49b6b97e0a36baa6521134489b588a315a45a9c45a6d92d71362449da4a813fafe2a13f4bdae970892347f6b86ba349f9fd7e4da8c56848d1589a2d4e4bd1348dae1fc8d13f3fced7e1b4974dabe024045c92346dae46d7f5111615e4ba057335071569215c844d448da2daea967bcc8b8f3454ed1163bc065e204a92e63e12397a3e4ba6c8086b992ed4064647d2e25ec98a9fc2b63e324d72b62aa908f2fe026791589835cfe4dc06464c52307f91bb45495b157fd5d460ff1513548ea2cf0ad41cfe4b89715a6f246838d72b4918a9fccf4589c92f2f08591a0e3a52e7f33ceeed8d9292c44b84ba8d5a0f4147313fa14529cc3a4fe973bc04a8b3e1e0bf488a935cc9116913fc548a8ee5fac4294933985f98c529dd4611e5f9ac934587b0bf2b5171507722d322a65151c8cfe45c49a2c498d63a4fe774bc045697e202bf10e48ab51628c266466d1ec2b89135926a51263fa5ceeed0a35693b2f48b80b3e4ecb)
(br 94
(k 9 14 0x27c26d6244afc53a262369fbed3641443d171355b5c489354e49a85bc9e0ad743d12cb2165f9962bcbf32d9e09f4d9e6bf1233cd36d710f4791619d0f5192335cf34db2d6213679afc7f9278e87f19f27798b187b2d13250ab3ee6a1566519f2585848d3f928af28e2a7d4d82167355936b121d12133212c45888945626ab11533c99225164bd2efb04f9acfa4d9321166b4489b49562f36b913092cfc9f8639aa2516fb09fa6d5ef3136a35f8bf2ac9b2429724e52d3349ea614e519372341c1f546cf9a89b8aac45f8ee28c97858593f93699043d4cfe4d61e116631fcb70e65b953263353faae4e21d2e8965c041e6485974f41c92a6a89538a310f35d12ab12754daecb8f853c3c4cb5c7521e4d5ae8914e659e721858a314e838d74d512ab1078da462171b47d2353a2648c79a46859ce4a9b1464d9534d51243cd791b2d621373f1964fd369913f39a240a3659372341cfa1564da2d2715649d969744cd602e9)
(k 9 14 0x5f9ae156ed74c6c5c9ae5f936558b928d9f1317e226cf5c9d23a43992e93ae602f31271fe025393a588b90b951c04b16b83a62aa727499a4f0104e94516b15f824699a2ce280afc6b899a367d5fac42fce64bae59efb19619f256b8f342c79b5c3b53f48ccf85afc83891ccc1ae4667c9e3a48c1de632776b2e0229c5fc2d012262470135d9635d7eed749250f392b5c3cdae5fc04809dae923e678ab47602b94fc84898b922a296ed89b5c2269f76ba43b50a2d6adcd64e2fc33d5a5397e8185c0546172d7404e9047c9d9e45c4d56173073a40e66b42d7e2b7350d7156b86b2ac9b4f8d745c05e621667ae451ab428dae25c89a3ea35c8a356bb41ce1e43ccf2730b0ed4789d5f99f27518870ed85a8d2f010489ae2fd5aed9889aa24bf45458955488896bbb5d210ea333c7488ad5d469b06523a5554944dda894789d5f99f2780a2d971712d6b84fc14f3f43a4d9efb0974d89aa2aa73b4899114c636cf51b5c4c62a448a3539293cd2644cd767a2ecb568ab1db1327e11197a273346c2b60b3f67bec7991d8d93f7d91376851a26ed55b5c2b4891d6164a5214987da2690a4c7da5d9ecb5c90b29c0ef3f41d56ed2167dadc44a3e8ab2dd2a9)))))
(br 101
(k 9 15 0xb34ac92c8517166d10a30735c9aeab85962ef08b3cca3649a23ccff252b93252614ad132464a8d4e344b96782428b529aeef1264c43baa5464c52b22691b4516ff58c344a5a2162116a953b45fe4f43190d398ef51ac5ae3bc2cebad113128b07435215485499c9392d54ca56677a4c68a4234425c939588968cb6630b12128eacb455626286a42a9498a92870d26679921a1b452ecf5cc142a4b35c84ae62bd13a53a16b36b88ac4c68a1a274a790a9459ae5e64c5234342a647211a248e1ab10b368a2248cb390c2dfe25c9322227642869318aa9422290cf616b90898fa2a1128a9ccb385b5ddee9059ae52e24c73588b37483b9a2599deb91ded7518974d451b4425ce928d72efa2831a9c93132499cc2e4de48ccf3f8eea314a6b8d15ca5e42166b9089112b36bc14918d721a958a7224aa73598551333126225caad75eba4225661dd4a2cc4cc35ae2163bc5cd1112b35ca8ea217264a16a30a37f8976baf458a262e546d10892951e173053a52e13382ae52635c90ae546ef08999274cf54a25c3bd5d4b94a4d4ef51a25ae33c7b24c49bbd72b3338869de912948f09111ab96887377aac3b883ae4a577a4c6b8cf1de1a6884f5414e52191b5ddea31725288f234294fa46a244c94acf3983ba24cf51accf22671548c5991548c4c18c736889aa8695a167359bfc1469909990ba56622451b25a2277211d34577a943ba2e1dc7320e9ec8428d1335598918fe3ba8c7377b5d3a0ff210db3926a3a64331455072622cc958c94e627314547485ecd673233ebfc9184cc8d339389921b3141c5e9331589a44678e99ea1a1463cb248bba51a4356e2572149d4528b3b77a943c9d21930d485355181c5131722aef9987f4853589b5d1701)
(br 89
(k 9 14 0x10753ba450e422bcf2749470109d29dd2768af2b647dae793a4a3809ec778ff748a58089394b0167a2c80836a6b0151890aa41264ed2e033519274a422b52120f358093568abc224d182867a773580a8cf62e4e934501558c93a41153dbfc54c154ed125298a4229c939aa4f0145c4c29c45b3da2090abd4e22d2189b242954e22d9ed11512bd4e2427b67ae61a4844ee42b913b90abc93ca51574bcc889115c8b9748d12a4649530d3b5fe33c29d1f33d7229ccf68a34748b98f8d115eb967c9c7f894a4ca725acf5caa60a1f4733fc24cf2af0a8b254e08b3c932af679c41573f0de1bc6d25d45722e4e61f4749924cbfc64a951627421c7b5ca9c3ca4c21572cf57a34578f62e63e222af2e5262e48b2721ed325cabd9f2780cac909da4c60a1133148415e47956730af9ea5a875cc45de4ad1f15f25172958d72e6622be4b056888934499276c91163984bb264251bfc3b443d4479398176a23ccf49abb546b90c9459431133911633d660a0992a9cc4499c4ca2d0e494264e6264cf3d3cb5c3d861164e61f4ce484164e637ae419e42c9208992e4aca7aae9e4acc16563255a2b228c33a3e7b5b35da2af8084e9c4a749422662ef243013b4516564ad318883bc0451a9e422f49992bfc4c8ed2a8f24e890d0c9d4b82667a989d44c53d80a249d339394f444cc516d70592a45194e49c867a12f2b445dab9202406563452b257019488d24c6513b2b3464a1de7f9a4d703cd4e5d9e97a4ed14ed90abdd30b)
(k 9 13 0x152e91058e9722e4e957bbc435722425ea9c45c1c45bbdd20909ee1ab914e44c8b86b459ef302e62e5ec0457ba42030b57b454e15e45a9c48d15868458eea790ba4b90cf8288b80b46261a31346c2e452a2ae91158eb455f0b7783b9a27b10d748a7909218081f62b0168a2c768e93b552162cf16267b460a3b4b177c6daea303bd53116b811544a2e26a717a2f48b89b5e021dea717a77abc869524c490c1d7a3b51577c4c86839c2dde42d522035910b44add7ad7748ed2031320e679da1fe029f113829e619e49c1490a1ae9226ed83aa44463641498ba5118f84752731242e911d548db118581466d85c45da484590e614d466d80bbd7217cb929cd73bc2e60e2e54e0cfacd0c53addaf050d7455313991d4c5460a31cd4b31455d20ea538d7679745395e50daeb782828e7e67ae477a9454d4339b5e030b1de20e8ad042256f29051a265a45cc60a28c51a74455073e93d4d5ae6727294972af22a83a2e03131de8992983853c75138692974bcda2ab))))
(br 89
(br 133
(k 8 15 0x1211522fd213264a53d3958511568bd13721414548c2ed5cc4c6b97e35cc92e46baa6431908d24aad6497255c44e5a93a4a49ea26d24a8b876a5ab9326ae4667e3264ea3053b24b9518b94aa0a496a30f40876ae4c988bd46786d2a48d2b62a17f1d465da2771d273270735e97f254e84de3a93a8ec24949ba4b3524a9a9252fd3a71a8893b3e222fc575e68d47430af49d3b642e909a9e55a485174dd3f08f275f81e4fb5d4748d0f2ad11abd1199fa46bf4c9130c32106d2366a9fbd48ba4224c759fa6d721465fcfc5f8a5234ad51cd44d88d5fc8593010a38e89396874d5c8f26a82a14202694290f3d50140a8c33c754090a9b5e90121d1733d4a20a9323c3ca2674d5c4151f0f079678c2a356847ded2111d8cc3d5235c80a4a8997e74dec6ba0227296bd6261032574d5c495d30f1436bc8480ab68ca8d3ad1)
(k 9 16 0x1a2649ac2fca368c54a71a226c4c9ae5e22c9b9088d26c4db4546cf21a7aa3254851a43190a9a08a990c344194ef5648a90d72b88c96cc235a548ca8d72ed2962757e29d2a1b49d2143a93a5398c53a35464649504ece5274563222b192b51aa312a3c8e20f2f50f267ab51b4b2d82b50746d2c4cafc538c946a8cf6234a711a3cb3d161a29a9c44d5172f6b64d49ac86771914338d2c51937ab97a5f9195c89728c8b68c9cd612a1e6422e442b2546750bfb491a51cabd6d469d1a26484095a5eb44c95184b9b48697a855c8a1b4456cad2f5a264a8cb9a59ac9790a21442a654652d1505b2697256d5cf2cf4dc04415523453a21ac9242aea1ab913a568a982b452620ad18a846a047113e46ae487b451909928cd62e4993dc9c43cf6a913e3a4a93455a9b6789b4648ca42991218c8a5c5d21469194d55ac9296464c2b90ada28d721ac9aba42173414861ea9768ad3444a6964a4f68d1a25c8519d4931926b42a2a21b29486969b242344c95190710a9b5c85115a79678cf2fcf52b43dc1d1a4ec24ca733ecf4b87cd4a28ed42a72247498a89ace61f1919e4a5261ea689245c97a689d4d65250d2b7353d8bd15ac9345172780c4c4994e548f50e290c342a61aa76487aa0e89a424850f86a4d7217e64c94a4a4f190a7ab8c951c34e98a829d32bd24e10a7b16d1a4ee322148690a934dae43e9215749fa4e4748d1a24e91cfd35569351269b86b26023d5012770d0d780c9c45a768693b90c6497a269b25e4bd3648632404811c41370140af48a8c2404f2ad9a845b5d4f93ba42053e9384ccee3252c8c96d1a202a8a42854dae42b60e55d3511a4ec8632115546770749d1343c4dc85d225f5743c9fa772186aa59ef3))
(br 121
(k 9 14 0x45c340466b32f36ba61a9b15213f9193f8da6e1ad72024356208d45c5c468459f62ef52729a88b948456268b26e030d5393f0c24da7f070a91b54e8388b80c5c8a851a9c9b2968ac4e030d568519370145490a2c486327aaa426e0252d1b26e2a26d5240456a3689c55170d6bb24455464a90b58901568cf10725d6267a6c3da164d962484b154a9dea13f4ea024949758a6c13717ada9c4588f20d3a2333358a03071061ec4ce6a8d98c8593583a2d4e4849fc048da7eb14db3dd210d2b523151138ac2c26b0725d2a21693a5d0774c042455a3e84863274aa4489f51622d0b202485ea91419214144067e48636e94db3c2a50b5591548c869ea92a033f27223663978f540491c967ecf4dac5aebd21644c3da16d72469fa6e0217a8f21625e32d70e9434da9b588e92f50d13717036c857a5489b8bc8d4e45c4dc8454a4286a4c2f4a93d936a71564dac60e1d21d27b5e91b86a9c13f352a4f7071524193f2270d0da4889f24627351199aa7f213db5c44d525ea424fca8a0335485d2236e944c4be323cac52186a6d9eb90a54548aa0e1640480c553626c4fe761ee97010929fe96496361fe7715868f51630d217010b1259012c537231561cd37070466426185846c360243562a54a8184c67b1d29d2324dac4a587b26e46065a89fc8d26e7f0109b20c809edd30b2261f64a2c632244b18683d936992449d80c557abf)
(br 133
(k 9 14 0xb927ebf192899d26b97e8b0f564972202a54557e1d2974541cdea809d26bb3d3625c465015194abf4a84dbd44d536e9052a8d137a9aec91d28aafd1717089ae420a58d0e7e91a6ca723dea23ca727e67a6dd2464f56baa48aa2619e4fd234da04479054d9235f8cf89a4491a1eb17a89b29cbf1ac4d6468f0a367c5c1629b29e873f809150cfa9a469b6b856cdaa310151afc4651d9ba0c4e962476029b1ae20335485369709ca0c8d4d54e2a68bce53f227354db3dd2bd1365397e26cbf3e890a0a9b29c7aafe8629c9d749013d4e92aa3d48cc168674a6c51905a188374a9c7491d32686bf3688b1167aca422e021cc8b4daf64617e2b60b1935d131ae8e95ae98a8479015fc5c3a51e45d015faad4a0a341428d6282d5423a72e99ba0c4893756eaa2f49d2b5d2a7101a79138b9014dd133e8b128eaa74a6c237534db5d9ed1)
(k 9 16 0x4dda27a9d22c4e912ad119e4351d49943162a0c3454ba5dab98389d20eb1049a45a3155f883ccc1ad33838952e52eb11075cbb4464a934572cf6b8b13b51533c2f51533dd2434adaf486b25ea26d191ed2333d1568a9c4e83dbd6528aafc2e5da254d129cb1232ed36853972ed9190d3462a3459ed751c6c7688b4ee02ad95b29c2f4d1ad94e2dd1949c9a93e4d4bd324c74b3586b2fca727cf62b49aa1ad145c04459192fca72b59249c93c5c358f69f5cbb6461015ea9c48ab4a58a72b4c68c86b93b459e3a4325ae56818d924ca2d7f0d1192fcad80af41928b938458f21ad0abd0bd35a369da76320f29f2450135cc927699a0d6ed18a8d117e5c88ca6ab113352e6b015e935185a2172ed54c1c0b13eaf5ae4357e26a7d122b72fda3150d72227688d9aa7d722444e9f499a0da2cf5584faf4428ad5493951cc92b697290c95f83aaa572ed1171730d428d113e36c3429d1abd26a2e4db17a5c0426b177685ecd60222e5ec050a1d2bd4a49a992ed54c1c5e952688d13a4ed4f82a6aab917af517b010bd80939b3b445689aa5ab13b53e80ba696cf09ac057a06d45c061a2b45264697a6a4d61b0168c553713))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [106] [102, 117, 105] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e3
        · exact e4) h3 h15
