import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2.R1.H2`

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

def rootR118 : Nat := 0x2000000000000000000000000400800000000000000000000000000
def rootB118 : Nat := 0x3ff200000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val = 217 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val ∈ ([105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 120
(br 121
(br 99
(br 101
(br 88
(br 140
(k 6 8 0x7907ea717c22499aa8f2ff13221b4d1ef21489214bd2353abcaa92f4ad071ab233ca7c2458a5a912063b1a9d33918852362a8f)
(k 7 10 0x2b488a2b254044c91541e924ad372655a214ad10591a2a7d86d448a90792a022550908f2dc5449c1e93271054557220f3911eb9928952e4ad0af91c45070ad3e9122bd7315a489cc1cb311e57d461a8d2564ae1a44512203394b5114349594986c264627c4fd341fd264fc360ec5))
(br 92
(k 7 10 0xff0e2544a8bdd1a4451d25e7bc66ba5451986844a3caf9feb3166af9aa64958fd222cd4166e49c4483c98c8b36cbcae2328acbd273590725c3c9122352f2f0829e4de4bcac335054b91144cdd2654466c244450766a2c88a4a4351a8c9e6669f)
(k 7 11 0x953dd212bc4aacc838e280884c8d2b0e3074a883a54895787fa0e9559b34466629190720e44a7d5e4451911b071fe434ff91a0e46507469e4a59ee8955b144693e0790f3217fc64485ee3dd13150f27b88c9e6930708123279a492f3de57096aab42b4c5958c583a028c90d0f746c65220afb3a5457c84f74491541d09122335130114e44c65aa48443c0446a3a97c3415c4f90857439077bc6532b5)))
(br 87
(br 131
(k 7 12 0x9a8de5fb14f6112c555d6c7d8a4a022b64b4b3d84fd2d167f25e0df3b125465aa4959220a8d5c90d62d2cf6296c52e4829bd1650492a4eb124ed532556932924589ad24ab9190d524a5a2e5e25e8b292869ee76f7)
(br 125
(k 6 10 0x2462e4ad8a9210b190a9e3327058a54ad2e62a14f5251a62a8c8b448a52b48920cfe11aa32c54f17)
(br 140
(k 6 10 0x4494b2f0b14864e484628faf791aac14a8b9792f12f4994ea52cc53c8e02455237bd2c908834365e3543d906b1a391521a8acbd273b)
(k 7 10 0x1526493b3dd73151562ae2e2ae4711296528a59784c97264d843dab54f91c145291d1fb213d8ab0f655a2490a964e065b9a2cab2cc51943458a32a556898b8a7a54890c63f905629ec2558aab91c04116899a854916890b59c95222d8aa5192629ee5e2347f16220d533b0c99a8b1629ec589521e48962aae470d))))
(br 136
(br 98
(k 7 10 0xab1ee9f1f695ac4959ec479564fc8c2ac4fa2e4e2ae2e117338692d7d88d2c4539574f0f645a7c96afe56a51164992b266fb4f9434cc49ced7e27c4f9c5570709596cbf22c5c97e7b5282d85b9592b5f9ec9d8a4aa25b2b28494944afe569358892a0e8b1625fa672b2b2fb4f8b12a489162295125f1494095244a7d573f)
(br 92
(k 7 10 0x3da94c34788ca93274dd334fa2c495079f83dc8d074797f3b1239c9259f8a5234b114a5898c459465727e5fa1c2a86b3c9169f99bec14a5b498c3a788b2cc971473d8b16185296d268f9f8a74cc2a33f2d92e934f91928efd0e27ea4d7f2b)
(k 7 11 0x84a7c9ba5627e84a54bfaa82fd0595c2692ad1eea88bf484f754c344cd7e7bc64848a525709468fb4ad52938a8beca887f84cac9d87942452d4657495688529445e72a491da8a340b316e773f4aaa61a24e790554a95a9907741cbf4aaa64a49429e8799bec2951e23e9e5fcac16a1ed4b494797f3b8cac45597e2ac5fa949face56838811e4991c64acd)))
(br 73
(br 157
(k 7 11 0x58c14988a92c4bf928fd2fc4497e7bcad731511e978b317e629a2a5083225aa62aa4296caa8a2ab90aa52a428aac5ff190c92e4a90953fac4bf9f88aaa5ee08f9fa2ab117258c649591268a328aaa452a7ec597c346892a0de436821b65e6a9ad522328abfc8f12549d15829bd7225c8f24a57e1a7f08392a32ff588d50fe8c98a12daaa518a8cac48c9921e58aa30798cae57f07)
(br 149
(br 164
(k 7 9 0xb310755b446a94e59b2444909414979fe7953b146a98a3351223246bfd0568a943de2a192953460e35612235fea915b57d279291249c54a4f254a90562ac4adabe5f85994afd8b8a5aa2ff8c93541612534829635f2fe2ab9)
(k 7 11 0x11d2ccb114d45507425aa6f12a2555258cfc8491543462c25523156214da8c650d4548ea1a848a98a9bd732f1525887b19a970f71e6a26f11d4d6128687b9c62a5b5ca7c628d53450d07152c64c24650d3b88ca3afd1c572bf1a2629199b8c9334c520ad14a8b14144148dafbfe4b2d))
(br 85
(k 5 8 0x45c8ca0e41da3271193160e8bafc8e88cb1499a3a8ba32d146862c05191079fc9562ff)
(br 69
(k 5 9 0x41441cfe7facc978a5a48156967b1c4225073a91a14d4b494f933115838a58cd2dfeb9)
(br 61
(k 6 10 0x5cbf63a1fab98a8c5868c584cbc9a98aa1892ac67f0707ec75154340f2a56294949562495515cc665e40458973051725893f19938435625cd447509f9fa6a2c4b9a4c960f4b)
(br 53
(br 165
(k 7 10 0x29420b2546ac483852c050d41da2a90d51732f529662032725b0714a4050d4494983cbd526f1625489115493ac486a2ab9448f70b93895483a327952a7c5491252a628c919232a983bfc4488558855172fd5283ca958abf)
(k 7 9 0x20292cb48aa1280a1b571625c909448c52e57f370892cd723f48bb154a11e839ff253156211786a2420dfe45e0286b444951b0754cfc1259799a8d5c925589074358a243014344861a893444bc1d5333))
(k 6 8 0x12ab117eb90c5465623fd526d18a49c9f5c919588ff54a2482a2e464a921a8aae65e465fe2332f25b175fa94b3)))))))
(br 150
(br 88
(k 7 11 0x1071f61643ba0f49469079389fbfc5f8b7150b3a48b32acef075483e94a8d20f271f68aa0ea94ac94548ab5264f010fa1325250b4b1ff2b07da3becbe2cc7da2a839667d07b4acfb3ea964a9dc6495877a482ac9295c8e1210622546fb8b87b09f7dd36322ae0ec5)
(br 84
(k 6 9 0xab1ae0f2520f0125684a0e4542ce967bc1e4a11e6b22632d51f62944a94b1d808ab0d5a8a7629491929ae0ed105b5287d9232da8d3e08583d0437b5442a7d56c5)
(br 82
(k 6 8 0x83a550120e3ed2780a248c92a22e951074ad2512d524e41d1245d073f8a5933a4c1d018cb4422e691e48ba25460f78c838bfcd53b9e48ca2556c5)
(k 7 11 0x56cfb8ba253ec532480a4a83a629908d6a85708b28caed54c8992863fa5424b0766898c55ee8d64acc4aa4a8c89512a8d10941d2a4c9c59a4048928615e4e95648992348ba0e956888b94f3fe46838a4a4698a3283bfd1a79256989318ca0e2fcf784a258aab))))
(br 66
(br 164
(br 123
(k 5 7 0x3ec8c2c4a992c1c495630d058957237fa0f191434ee0e918612365715)
(br 69
(k 6 9 0x314ad232d115ac911e378be89089528895a90d22aff56ccc41c64bfd5a5716a454c35688d529ac345fe1e53ea7)
(br 60
(k 6 9 0x9f18d46fb0835f93e1cc537faac558ff518839fea32f89f28c98aad12262a33d95c478b14b83dd34a54c5075194f2fd3f22e8cbfd566b21a536321eda21ed8aa7)
(k 7 11 0x166a90bf3da945891a93a5c162837d8f69f242828571ae2a2c4bf416a227cbf3a90566aac2c5f62948baccd62474b13b4de332149cf617f254150d24693a67195582fd12a509564ab4828958aac4649154352144aac1ae0e90a1a27c8f21c5595c6b8aaa67e1a2a52b4c925e2cd7ea922a41cb38cac6a2550589fd662ccc3548c32cd4a1076496266a555645d2f1fe979ec46cacab3ed4e67))))
(k 7 11 0x41c14ed12b60a8e84ab262b310f69087b8ec047b93529d563de57190b13588d2c6564d5511197bad417e32b10f74fb14f62fc629d5570d12168862a8c324d6254feb311564ab662272b11a29907b568469ac7f5989558b248a94183aa64a2d4998d6a50995a9331a26b528831666b54b5490ac6322cc45ad43451a8c952a505498a833c88311e2f906a37bac61b3b))
(br 157
(br 52
(k 7 12 0x12a2e50d4657e971ee2e4bf4ba94525728690d6289723e32b110d4652e1330d31447c656222b190a6ccd15479234cc34354d70754a0c233074c83dd1e465fe414f71acdeb952a2c2fe623fd1583852ae4c508354b543fd8a90ac6323145352362ac447aa4a69924cafe1aa3256162469533f27f238693108b6a8a558c65fe464869fe0eb3)
(k 7 9 0x568c5588b959a622b4b329462a4eb192c145f962354a3a95fa51dff191ee4b9061728ca95164bcb11ec575188b59c1c5488b5988d5c8a96487ba352f1325492f3dd731d528a918a419e41ed4a828a323d8b510c53dbdd630d))
(k 7 11 0xc35ca8c1564a86a0a495056184b91707257096aab492925868ff41d096a89761aa4479053543ee46c55188cb552e4aac4212d54a86a9e69e15c4698b339f92b5f862a5456b0c8ca0a6690962a3482a428c87ba7e99a349592ac5feab051b147f9181c6663fc960e52c3ed46559e44acd751089979fe8b8c854cfc2c47b91d461aa5))))))))
(br 104
(br 81
(br 143
(k 7 12 0x1725b9662ccb70113b0d16e9a90d4153641557210c53d8a0a3ab716f054d86296e4fc15572d0b92fd3a13eb90fdadafcb73590d16f0145d360b7316828e9dc5c98a9f45d573310755c9c5c8d51ec98d057e24683cec5f93917e7b62d6cee2fd3e26b5b59bdc6785b98c5296e772825c94180acc2ce829aa7cb614a4fae4405aa4d53eb34b8629aa112c5a09dc62a7d571b)
(br 150
(k 7 12 0xa48a7a92a57dc64122c992c1433e3646d23a784854ac30bd93ea58ca3abf97a4f010f635a3627e4e2cc629669f0f6bf7bc4c828a11f6a9428c92dd2a52c4f98655d5c8c9ed4a2cca7a77199ac1c2956e4cd7e0d29f2358a4744494a9f2967dafc8daccca13ec50fb4fadc4facd2317)
(br 157
(k 7 10 0x13141d8a5353121b075b8d541c1530da7c6d667f20e49d1b1ef2341d8a23aa55ca3c83a6241cfb2a43ba958a2643d8fd2f92e931521ac938ca95732f11620d0146c46c1d6e46c0d325a5c1d66cf11d808c586a268390d26b071264c94a6ac653a4950744deebf)
(br 80
(k 6 9 0x11b22e25cc52fe5f190b39194992c1417e6297e322545f5262efb1669894b5f91b97c4c49d5794842d25138c92752e4b07)
(k 7 12 0x20e82c8d13045cbcd613f173fd2c1e55645895314a57dc9c52a2e14b5122e0f33226f70a9204c91a6963d92f45d3349cf22332f4cc506268399e53c9d162b70724293c4dee41c97a0f192470d0f71320213f3513ec52de1b1baba148b82ae4a8cc1d1799880a2686d5c8b3ec41ca93f43294b195c84fc650d45d8a5fd2e5e19e5b25e224a541d3e67d2cab1724c507a0907a4bee4e93)))))
(br 75
(br 89
(k 7 11 0x47c8fc847f226668931ac7f82a344860283a1a6aaa48e9058f89f89bf48692b8c90d9a84fc8c4dc7e0af70c3429aa898992ac89a349f23e55c51d324fc85fed53594723f357b92d13e469fb1f8291f27d9b1b)
(br 95
(k 6 10 0x9dc4d2b2321ee272d04da95411ecd59d8a52a51995c8444d2b2567d9aa41d133da84fe30d524751f44dfb3f2322e6562a48ca1aa523a2e6569f358fd465f6254751aaa123286a953733)
(k 7 11 0x24c8da6c3a8774a91f3d88fc0493c1daaab12144d5244d4a11941daaa922641d1944deea596821a692667bc649ea5428475aaa9226872268cbdd42c310589880a1a8ca3a8b1ee76274873347e8f266a2625f333de326521a8990e465eea5113469fa1fa8b93c15264fc3294a49cfd82cad3b14a3f52a49cfd8285060b27093468e33513e9fbf59aab2322773f7e9ee3eb9)))
(br 102
(k 7 9 0x1e51a509cc83a2c7b91649c9309f0ce8d8dc7d56b907dc754a0f64fc1c498f7137bafc2953f14a4fd2c52becfe26c8f9ce364fc89bfc8e9014fa248e89fc4cd2a5085468d24fc1d16b707f838892e6261571f22e3607f929254fc1c4a4b99283fc953e0f72952c4c3687126c8d4891f3fc15eeb3)
(br 84
(br 123
(k 7 10 0x1250bf30d4a26c9330d9e22d1b59c645f9264fd1b619210ff2d24294a5aa51fe8f97e1acff2559896b0ca51fe3facd171323230cb3968c308da5ace4a2772516661cb5170711a33d362cd2613659d063e2fc45b3e770d)
(br 141
(k 6 10 0x252315433f559866d0ab628955b85d61a242ad8a22d6e07f89cb586a507ea032d20286ced162032d61b3c9287fb0d0a474c3529aa3fc6f24a2354a6a9fe26b3)
(k 7 12 0x1175b9874b0fb5b98721186bf18a20e529acfb5b98641ccf1568399e9516e67c84e72710d3fd4a1477dc649dc359e19f3b4b60e2946a98a48602cf19e2dcfe4d52d53523079385285b67967010b71fc9fa5c1c9dc342de769693b055b2a44fd47444acb217f8d512a1a54ab725ac33f82e8d6890d6a54fc4e7e8b)))
(k 7 11 0xb904aae5fb1d2770d187210ab64973130a1618935c89330ca15fccc15449a3ed555867a4d722268520e89a8587271365597214b2d1fa89a85863fc92cd47fc642acba4f9124cbf48c88fc94a0a9aacb55fb1359c6c11313f19aba14a161849c4c89a1a7f4649b5f89347c49c3422d27195c9211291332d89a1aa513247d732512583a1b350852fa4a508cf458295fe679ec96b0c9aa34a6a969f2dc6566f7)))))
(br 84
(br 98
(br 103
(k 7 10 0x8d91b3ddff194045195e26dee45c1c8c8f728cd64da3641d3745c24889864251145cfc3ed0e27c84a22c33f907079a5a5f0912b1145892a324de129b7bcac4ee3646caf27e99a2c9b916f728cd23dcaf22c27a8e5e444a31465b2fd3e12b9f8bf99c45870d)
(br 82
(k 7 11 0x26d271571b1aa4fa2c93a668f9338890744ca7a44a5bfe5aa308b20d223548dcbdfaaf11796a4a2fe2245a4e1f688a6cc32ae364b5197bcac9d9262fcab8f83eec2913f55e2fcaf15e9330cab22e226268b9692f354c3948b110645a7c4f916c388cfc22e7e3de662ae36186f73888dac41e46d5898620c5b4fccc8dcbd470d)
(br 131
(k 7 11 0x11f444619254fc9c92bdc4944986b51cb6961161ad472d99c5c9393b49d16324ab0d69f24ec35194d3255e4649dc95ef3515e7b93b12655abe961e5092127f1364451f55bdc8b99c341ee9f618c31e4b545849492cb5112189aab2a0c7c38a7ce6f725aaf22d573f)
(br 68
(k 7 12 0x7bd6c5ca3649e26236b12fe234d2aa1475b96889cb511a6c5c28e5a7b9198d91946df656e133507bccc57c8e92146559864fbdc2dabc4fc6c5893f23a08f7226af1167bccc6185b4f95f1ba6c34292fb44e5a9492d44e12282ab11355ac45f9ee526269f07f8997ec38884f9873509f2bcea9d8c327d174115e45d261b3f)
(k 7 9 0x3ba0c3b91b44cf74fb0c4f8a591fac9de362568fc344f91f3bc45eeab109435eebf0fb578af46cf74d80ef2f86b241dd0a4b62eb15189588f9fbdcaf11e424eea35587ba7c588286132b7baac4be3646511257097ba6c3b9566a96211e41c64774fa8cdb23)))))
(br 92
(br 154
(k 7 12 0x83ccc67a3f1b19e4fccf45d2c678678972ea8586116cf13a2ea5d2657cbc124fd41d5e1dc46a4b072364b83bcfd073f55e5d0973ba0e8f5588b1fa9367a542858657afc50a3e20ea16193e224839d526a3)
(br 149
(k 7 10 0x25467a2221d664451f55c6c24e2624e5e5f838a4d4a13e6b4bcbf0d6875a8ab4aa5c5a91511534ad452e3257d3f8abf69249e762acc323c8da7e99a7c4ab3e228b04552567a85160b5a0c7c9286d2ce3aa15591d43437c5452a4b3324526f7)
(br 134
(k 7 12 0xab91a5e8f89bd463623e49cbe6624e76970b54ee3609392a44b59f92f25f494ed1199a2c47ca5cbc49ccd3b3593723eb38d949444912224954d1c4ee49ccd56266934ec33e671145bdc8f9668391f27e46125529a449d051d9d849a3c2d917a6afc3b87529526176221b42da949734a7e660d29f1168d9ee8fa945292e9397a8c48c4999f2f25f572d89549522af)
(br 139
(k 5 7 0x2d497916a516aaac451d08ba4a5e7da3f151f655a364589157852d2d4725)
(k 7 12 0x15e7bc8d1f1ef250934a96a1135752a47d6b4124e1125fbf455d963f4924e8fd562217e186499569722e275512a2e9fb018e845a476115a2be474924613f592fe66fb16a97897ab28b99c1cac85596f61a0849cec5faae931f8a92f2fc0a63bc4556f71fe8989dbdcdb691138d8a122693445161f4770ee7557888a2c1d54249aadee911079797e1161dd571141def332d244d1f11b3bb0913a4bf64b3f)))))
(br 100
(br 134
(k 7 10 0x22c67a6c33e36b3097ad4e233d2aa32667b9259f84e917331173f19ef79d9dc41d463f92e4ac97a57157b84255a7f23e7e67a4c5f9362745891b3f4b9462829aa5c25d3656a8e36277490e251d04559469dcd5ef1f097ab62a242691f49192a6aaf)
(br 128
(k 6 9 0xa34fc57869425462be2e2ae7f070bf2ae774a89b24e9d9dc8b9a9072fe7e9711a97a7e5b52f0854d92a6990b3c9091f9a95e2fcafa5925215072fe7e26e36b3)
(k 7 10 0xfb0a396c4c4d97e3de57151aa28cb79682aa14519a62b0712214628d7e691079f96691428b36a8cf12b26e36ff0fe51c1d2a46ccf0fe0ab9fa969157c1cfb2510722628cb583d265225c7f8d589ace422bd1f1aa6191a0f23ab54c3acd262a4543f95e51c1c282af3eace4aad)))
(br 106
(k 7 14 0x41d1943946a11258d88dc951990925519074aacc44c7bc1e5a2cc9994e9733e324d49994749449072570956897455070b30a795a5e327da26839077b9bc44a0e1d45d4ba7c47512599194bbfc1ee51c9451c65fe46df683b3d42c3)
(br 90
(br 103
(k 7 11 0x276a311b43acc88a2c28e3688a242928523b114484ce229da2c8da8c88a7645bdce30d24e9f929486362fd4914645cd50b0123646d6641c1a692854451695067439ee1ee872327d8872fe5697618632cd4619c711194ad4984a0461a3a6f0426925d2565683871134a78c9a516a1)
(k 7 10 0x13f424438c69593e4446b12cfb9fa5ca58a53392f16f3384a8c888692949f3591127c9ba6695c644ac3536f712b8a895c56123dd2b4d44bd464bd162cdef498c9374bd338692b0574f91b3dd3f3fc345fa244f97e2cc893fab6222fca310e5190c4fa7e176569710e5193f5fa244590e5f946571195253645bdd42c3))
(k 7 9 0x11595bdc2bcfa2250a2bcf752c3425caf52c042bc4d83b9b556f73ec94446929289dc3488d247da773f4b92d4ed2514a8aa7f21579410ab24a229dd244d86d55c95ee951194352d4454a224a4c350a16495a7e4acbf4fe22136f71367f1fea3a49f64ac3))))))
(br 89
(br 123
(br 102
(k 7 13 0x44d25459fc2167a0e242c4e622e64a8d21249450ad6a217305426872b125414952c5361114aa4a8296c82a4a6d468a111f50c1448d4b4fd2b1ecff50c9494a2684a22953f8a1c8d1f143295ad2483a3e4267a23f0542662083ce63e9120e41d6994a864b35)
(br 90
(k 7 11 0x8fcfc475972b23e2828d95ae491a3a8f91f19e4da84a8b2e5626e423250911d65a3e8920e84a866b3d28652e464144fc55099585c97ca18f8c31fc569125ca36274923e4d8b91972ba88bf524af32d1f9ac3448d0d23691834d1e27219e89f4844f99e5fc366e2fd1f08367abccb09e95d964f91b6188b1eccb46d9ea19a91f08727d7222ca49ed9ea1046a1c7b67b2e5719)
(k 6 9 0x49519232972324d89b257194eafc3fa32cb04b946ad254fe43451916959a9351234ad5a98c5422e6b0d46b2421a4ae4a5b0da9723e9291f46e1aaf24a9591f86a451a1232b2932529632b9)))
(br 87
(br 141
(k 6 8 0x4350146480b5426b1f4f9354c847e6b052551ab92028992508d51c366a1bc977eb244962e4d9259a8a111ac92e4809358fa25facd)
(br 159
(k 6 9 0x202d51427b0f66785fc04a16a8a122d9a49491649fc5c96a07b8fae60a1ec8f9262bb262622c406467b66a342fd3b8f8b91ec2ba2e26fd)
(br 165
(k 5 9 0x24313141495233f8cf8c919869234666b070c919217f016a96cfe28cb920292b351b17)
(k 7 12 0x4150129f0d4645aa1b070c94d8cd11b155a9190955ace61a1465fc05051925cc566a17e7d2766f0898297e7b20a66a041053dae62b357e8d50449225b6497e7b2321ec9f7eb2c19f016a8d50fb25648892059a9b90c7c3244fb34404aed54dc5c17f3b9a8808cf8c93b86a8d21202cd9181fd7e919ec23321a3b2e262fc255492430166a6c7ea1a8989e95a8cb564226a9f66b2e3f57))))
(br 141
(br 102
(k 7 9 0x12e6d2d492a62a313e679054863e9b2222448b9f84890b010d264a5480a2642b7044ae63e4c467a861205b5cc7cadcadff3512a808954950148847daa57508b2a1442c05922226b2569a91b1f33d7221494a844f65227cd59ac7d12fd)
(k 7 11 0x1fc909191fa9567b54508a1458b733c67a851f2dae42848cc85aa13e5bc35355c91f214679358f96d92a308750951465621314050b3f042cf5faff07d2361a7ec7d92284ff26a1adfb3f21a8289f234b18c935235fb1f5ca5c4d6127ea024d61a8c88ca1ab921a8cb3e761fab94648cb3e222422243dae67afd21a11b3b5ccd44ba7a90947198f84ad3d5cbf40f6b98fcd4aca2619ea39a8cf90c6542b5))
(br 81
(k 7 10 0xbf21b35ad95b1924059b2d21a9aa75371f21a33e6a544cd33d37232324760233c8d838356628cbfe4217e9d86cec6793526b094650da78bf898bf25a92a467f33c5fc341ed9e4f91b358384f90922cfe1729f9ad243f64a8ccb62f4b)
(br 75
(k 7 10 0x284ad5896b2b10d45513648889ac935c824d17134751166889b2448d1d80b341ad6ab9a8a3423ab9335fe1925cc560e09f82ae63f35064c551147488a3ab9958cd112c927613e93a4a224ee6224e3ab98985c99a8d2762d956d527e3efd)
(k 7 10 0x2425d2540ef054696e226b2a4ca17eae4889fe44d2b2f856c44a13f82551b2b67ad44d5221a489908cf5a849bfccf22688a44b54683fd13210d288a456e14a771a49307b1a509b28d55a8d544a84fe2144757244a4c4ad7311094ad4893fa85facd))))))
(br 134
(br 90
(br 69
(k 7 12 0xcf31467a241fc9b0fe9fadcd222428ab26967cec3f843dbd3e8b88923e8e45d0799856636a8cdd3b4cdee30cb7034ae53ec59f91d1378d93f95d659f1123626b1741e9644c954867e5051d9d8c911a8cb3c6499ec597abc33e5e41e96455074bc1c50e4ab3e6625d1533c1bebe9795167945eecb)
(br 79
(k 7 11 0x4feb31b13facbdc62b3c2567b26deebf13f3d9560e2a325e122fdef49141173394cd3a25e7e50433eb3354649aa32b98d959119acae44dafdef1f05fd466625e7e122c516e19f59629a4992a2b904bcdeb3198d8173510f7198dcdd337bc444a863247130b13dcfd8a20c629ed72af)
(k 7 12 0x12b84932bf30c95b2c15a4498d17518af3dd9632c659c4ada8a349c8a36493241453996f7132bf2c8af44882a5cf719ea312b7bb2ce33514618d9628caf1da2e3eca3256f729620e76af5fc6429cab8d853a45ee23c418f69157b14518f7658634fd17578cb2643fa36c94d8cb2bc8f8ab5797c33e3b3b9a8a32bc8d95f231ee14b9cc5d5f0715e7ba36cf15f3f6288da8c8399e44abd6e95)))
(br 98
(br 87
(k 7 11 0xcf4fb2c3b86f4f9ec9f88d25452a04898da4646c9aa72112ab9fc7d23ab96c2967224b0748ca4a72a55889f9167b33ca4a72a53c8a5c5d120f73f1dc9fa2e8b649fc3b9922557241ccf14a770cf97a2cf222c9aa731744a8c3ec5191649d2d232f93924d124bd250fb22e5f395288d20c6f03bc063691a3e5b1163bb24f691)
(k 7 11 0x4cd0955c848bf7b8c933e36631126497e8493c8da5f171722cf8717e3fd2c97a3f573c9172af238484d94155cccac97f3b7b89dcbc3f91e3c95d52d3d1f8d9dc52cd229572227578491f7b8892de8b89ca66b9a7c451f8da7c8d9ee8ba0e46d9e4cd4b19f3b24e5e8b))
(br 100
(k 7 10 0x29c8b12a8aa5c4ed1f31a2e45a8c928ee45abc12ab12b51b4b88d93a4ac7cab9dd4645d2f2f73b2467722d5e9b08f4fd1f558ab2e53a2fc8d9562757e9522c849ee4e9dd460773da64910f7489f44d87f28cee9d2362248b51a355f3519632d2a8d88db3d3f458930ca4499e8b22e83aae2124eafe667747d464fd212972511267a2d5eb7)
(br 92
(br 81
(k 6 11 0x1269f13a7711b24d2a2562a3698c4e8ae9dc9f18cea1272f11f9a89399a5e9f8a94b2231b29652d3b3c93a7b91f8d9dc24e5e8b52c6446c88ccd3e24b4b14a4a93b335f88da255e4cc8ac6e3eb7)
(br 87
(k 6 10 0x46c143a91b3525408b97a4cea2dd3a4a94b22b5b48c4159e7bc6c92c4d1a1ee67a344991224d1a9f23e9a96e95ab96c4b92522b1f5b89507b82a366a4563291)
(k 7 10 0x13e24c778cbdc9f92f254f799899ade76119978cf7bccd968b1334f9054e92a27c8b2669d056b2c93979334fc547b87127c8b99a963247c67cfcf712f65da47b8771354fa4e7e9111f5599627d275713a45a7a256f752a2a2b4cb4accd1a97)))
(k 6 10 0x1114dbdc959f63d88a94b338c8954da5c8c8954dabc4287bcbd465bcbf4fca388b0c9ca120ee9b465ee48c4da331512248cff0757b2c1f70765a365195eb7)))))
(br 139
(br 87
(br 69
(k 6 10 0x292aabed1305c98a9397889b153f4d0fd112951f6a3113136288994d4e60292994536028966a94146b97dc546a8a33568e25ea5c953545448b152612da5b144b525a5b34ff07)
(k 7 10 0x9b8094226d12cd0ab83841ce549528835242ac5ba4c4d12c504d512937d9394d556b90c63f9364944d89b8393544c059241c559374914232c94a59f6499564dc059a24c9b1127eaad8a8118a809258d8890fe4696e27d8aa30896697262a4df6294bf2268941c495355ca44494fd5cc555619b2325a9cc1c58d8a66a253695))
(br 81
(br 165
(k 7 10 0x80a3283cd42fe028ca0f2f0ee1ad12838ff454f241e121627f3fc3fb24388febf408b90b93685b44c245c9e53e4bcff4545cc1d174919a2559216e7e8fe955f81131341dfe9508ca9507588adbed070d71344a7d8b2d)
(k 7 9 0x23e20c6aafe929b0c598a3227e0e5263eab26288a3e4244f97f15a4d6c2d4a4ab4b64186291a8f22a9f5593109f48d8b2d2323b89ae0c5ca9c5cc5513497dc9c0ff4f988226b6c54c4629932596a231b))
(k 7 9 0x292b509f5a83ed62c917ecd498293095a94940562cd4d9fc3365a256cd888c92d4cd4dc6c649721dcc5262839114fae49894a83a3a2e4a4a253eb7668c91aa8914e4fc4ad9b494fa844688ac9c83a273f233334fc456a8b)))
(br 144
(br 79
(br 102
(k 6 9 0x17e57cfc1fa812c8fd2dcd22fcaf4ca54495059393625d492fcaf7ea845b8af2fdfa4c60a8916249cfd2c84f64eaf2fcb73489c9367eabc65ab68dadd1301)
(k 7 11 0x7da5c47c91a2b2757b2c899fe067c9d5ecb142c32fe02142c3146bf7e8cf22c19ea16199697162a323e67abe32d517ea495a05fc767a990534ac9b2fcd349508852bcacd245f93622d4257a660228d1533c7ba14af12e25e93b3d16578bf7ba8632b5))
(br 69
(br 100
(k 7 9 0xab2c2af06595eb58988aa0ab798a2444e9244d9655833cd2a0bfd6e950cb27f494960a25c7e96e15cd557cfe261fe57c4d258a8b727e97c549fa5f05196ff98ab4558a6bfccf5b93f33ccb5a832ad497a255f01)
(br 102
(k 6 9 0x33e9265a2467a8450a7e44844a859f0112a52834a559e3fc7fa268095c44e7a809a512b7050a664a29a1aa599fa849928e9fa26260f65289b67a846791d5b89fa8efd3da2602af)
(k 7 10 0xf7132641e5438a9fead14a2325f3fccf5087fa84cb56b0c1131127e4bcf7378a5c65fea1618c3113226c3449273de334d089a492f8cc559612750cac82a244753244542445133d0b24c94b50d4944c044b91229c895784d26649cf7a198d421c4509224c934a198c204afa464efd65c659eb5)))
(br 100
(k 6 9 0xb514e33d4625c49596a7292ab2ac9c32d6a0f71524f05569627f2024cd2f2031f51a369b11522b2746ca5a373f3f91f0abd95ff3124b1533d46b7)
(k 7 11 0xaf1fe2649b808af069509cdfabf1152255e1494b92f57a6d7e2bd6eb10af4483fa24a4a6d622bd3208988a6c57a7e995f8634553f5b8bf07b1a6228ecf4224c69fc0449cf72b67ad46789b2ac51b3e362ae7e44452a5c7ea8d7e08eaca8352e7e7f0d2679314c834c4d1d46d12a35b82948d936cf4fe3e92c44206924c89344c4c137574087744c055ecd))))
(br 79
(br 154
(br 92
(k 7 12 0xf75747c8d8aca3f1b50ad48fb346684fcca870cf8d93133e5683b35421fb0520ecd19b3365a2c99845ccc8d932218bf40472cf5088da84cd8f8491147e93abf133959744ae3ecd4989edad553f484a027eccd96972122335722a83ccc22b732d92e839f7274995b22b1b8fa8c404fb8e94d33e328a901938fb06351c06463ee3604898d9f271273f8388abf465a7432e0a4fd157e96e3eaf)
(k 7 11 0x9519650b0c4652e51afc26e9b25d420cf7ec7c1fd421fe4b0757b34212a155896a3e47d7e895183da0e694642dc248fa02838f78ca044951f8294d83907848f78ca4483a0a84a255ec518a24e91c260228c8b46c5fbde3218a7518acd8f8c50fb41d0140932955789fc7d1523e8ad248da0e8285fc7602990acd259e8392780c2467a0210967c6d0e5f83d936bf7bc6542b5))
(br 90
(k 7 11 0x4acf47bc648a88b3de322547184d247ea92568a4c158a8c82fcf65b5cc7c9985b8d8cd2564e0e31b2b4c52e44564e95ac97f110739f8b909fcf60a316235929b198d927111454cfac9fc6797e9784884cf5494649ea6dee41466c448a93d828a4c9c628ff3f88d64a4b5516a1)
(br 102
(k 7 10 0x84a84424c57bafc658cb509072951b24af74d829acb3fa843fc964e12583a0a295330f73f8893f48e127f24af762ac44152e16c82a5caa25d2512648c151a222731964fe228b6286587b49a228b082c44d627f0549a5dfab9)
(k 6 10 0x65b0cbf093c9596b111a7e8f78f93365ae44ce126188cbf57e4cd6220a9314a475114a9495362a55e0b272ae99957223335287bd362b1923e3597e2264fd7ea517f152be57d714467f0549bf57297))))
(br 90
(k 6 11 0x50c6d2719ea72fc2142e4698a8998ea8493c459e8b23e88909455ee8da6c3369249d1b18af720ecd8f83167e872362c48913d46ae67e5b88aac4266641c45b3e4e19f1d4242c4cfa4c55eecb)
(k 7 10 0x26c7f3f42ac9b7bafc3f9365fac41ab31495564d849cf6ad0cb92ac4fec912632dfab917e4cd6224e49cf66aaac5264eb110993ab59207b2c4aa67c9c1accfab91132e668d156fd5ca5c7b88ea12f73d88ea52f7528cb2fc7e91a975c84d483c9d927126cab89799a3484a221eeae11e8d99b1445a36524889cd399fbf556cd))))))))))
(br 125
(br 99
(br 101
(k 7 12 0xb1162a7a8c1e4a315b4f4c845572808798ca3c1fc999bcf35f588b157c8c919ee8382649166c64c5a79230d727246b512acd24e91b155eab2a610d4568ea39383cab44a9463caa6b911954e5a3cac66628c15d46b931418b2d319271ab193cac6469f0ad2ac988577ca0e2c62aa39d92d0d59cc6646ff)
(br 136
(br 97
(k 6 8 0x44aa49089fc64897bad44695214f3f23e3227e87c6512b120e5466e2eca787892d0c4fcddee24af726f599fab423c91a8c448fef7a68928f78aab47bad50eb9)
(br 85
(k 7 11 0x3dd523dc7bc356a294aea9ab53544cc959a7110a3dd6a2951d6aa243f512355523f64235492b34e29507114f194961e4ac7bc8c4947f334f8a1a66715fab44fe324cca77c9233e4874687b4a9193e4949f36d17e7ba944ad4f5b6727cb350241d3f0e241eda550a343a95520f6a1a0c5791651a9512c5)
(k 7 10 0xbf172cd234f90c56697e21e5fbe546a5096a957e66b5423d0651ac457a7e7b9ec0f76aaa4b1418525ef0f518458635dd0c58a0ca78bb87a8e2e53c5dcfc6688c95333588254aab15d9197ba3e468712d10741c5ec61ee531ed07a9845a3c2654d83d4e6623262a2eb14848ca0e08f54d2536f79192d12514a7cc654f96d1c969497bc8c2b4892e4c53194f91ccd469f)))
(br 87
(k 6 10 0x41c27ce627d0641c62cb41f2c535ce5471728650c6b7e8733de0e27235c9c16244b14d7170794552a315127b8294f258912c535ced46ab19a7b95a1563da7296bde0e49cc529c4e5438cbdd4723)
(br 150
(br 131
(k 6 10 0xa316738ccc3586327ec7170bf52952232a524a8caad9a465621c525628519c572ff015d3eb9315462e4c55886f176ff669ef2304fbdda23dd722ac5cd3562c3)
(k 7 12 0x2767fc64989f291c5c28d527c972058be5463e5334711e51cec51bfe322c48f052c6562a38bc9418628cc352ae45593ec58c855a244fb14b92962efd1251462fe8613552d18a8cd2fc4a98ab11234c52a27c52afda248c3fcd2a562a8e2e1565da642ee86998ff51986a510e28d124fd7635aa413512928ff41ac632d5))
(br 157
(k 7 12 0xf710fb1a6641cd57b87b9c486a3226e4a2fcf799a15561196aad4b90bf5596a2fd5a854598c20e991ee21e32d55a907117495194550ed5548d512f07588d51ef071fa6a8ff83a155683087172573490f2fc2bbfd160c6ff18a6aa4a870d55f842afd5649521273197f9ac15ab12e490b147cb561e354c55f86ac6490b15fe573c90721aa491543c3deea3)
(br 66
(k 7 11 0x4650f3fc7b9ff231631704aa8ca9648c30a58ca8d632522a0cd8cc9d0f558d1618a928cab1129f2962efd045a266a29b2b48c7ca46146791468ba6c9ca394f3f19a43cce322fc890a33dd52d11627d8ab5428d4a344a92d53e3dd862d4cd5586892b150fa4ac959307)
(k 6 9 0x919fe629233fd4a3fe4aa315387986fd27e30e4e27eb1919fed507b9c4a32663de1f531ef23558b14fc9fbdd8619a38a94a92c5ff07)))))))
(br 104
(br 87
(br 126
(k 7 12 0x1467b1061acf6c90519ae5e10a62a0e8aa8e2e9f08da768ba8c9390f49eb7134492d4bc35a8e0e4dc89cee2ab711b43d170df13448a3255138a828e6b27112488739acfcd645d76ab11d25d072422debf150ea9f29a8ac5e4e13b62c6497c4d1522a44c5e7e9307b24c8ca3a2761e839789d2c68da144291248b1642474243538b90f97a3a8324d2acf)
(br 91
(k 7 12 0x1fc25e8ec3d2145b3cbb14a83aa65d8a12442458a429e496a3a8aa1e475394be4295678256964e643174bc90c9cd68310f458d622c7b46c939174d3f9771322e454246332f41c6791215ac548a2b17a587ca0e2b62b4b24248a164e9304859a896294b22e97be51541d2a12f8dd84534ca0a28ba249935d2d4a5352f0d73b45d0aa3)
(k 7 12 0x1ec5dc8d1309b48a4c5583db249f45ca18e6cf4287bb3c4fa2e1ef3524295679cd1313648c8d331b0f645d2344d3e2328a94390ced17232226c5488c590cbd26ad2461ecab33d062e464aa4c549894a5ecf87894b3c4b527173fc1c4ed2f4993e1394d53f173f93611664cbc22e5e294893e62e93085979211133510b3905f4891234cb62e9f12a44aad8aa3)))
(br 150
(br 93
(k 7 11 0x931fc919a8ab38c1c4ba2e51d175594f26a62cbd86a322e4bd0761907558652559efd0a16291522f0707f8bbe49c9facf4aadc22e934d4ca1467e92f19f4b5b99483cad2a990d21e4519a52a28cfd1864396c934e91748c369fa3fc1d15069a492acf5490748ccf28c934c8678ef1b454a5a5e2dd2a2559f1744d22d5)
(br 91
(k 7 11 0x9984998715549fc8da66214d52950728f152328a88525636cf54a2c2153b9393b8384f9075fd2ca49f28aa3685a38214d649afc52cd652d269f29642a2a7f8b91b5848ca0e1ae2f4b09e9b0a4c1ca53e6328986b8b9178da165ea3)
(br 97
(k 6 9 0x55c6c6abdc122f7838bf6a89aae5fa9707ba460e41c8db3dfa25d1b236cf122f72267f6aaa453e368387ca7e4e24e9f3de464552341c4fc6e8e2b23492731519528a55cd346294ab3ca65ea3)
(k 7 11 0x41c27c9367bf42832f4993ea31264f91b2369b24d9ed50a97e91b25daa27d46ab049ccd2e33cab8d89f12299a4e0e0974f99455a55fa254a52ac8b9174d495232a597a4c8ba9a4993a3292a22f1952a7d46b91334b87f09749957338387f233331274991999a5daa24c93aac4f95667aa44f99e49a5dfa4651341c4d557472822653e3dcbc359154992f156d593c5d46bf))))
(br 157
(br 81
(k 6 10 0xeeb71075fa4c6296e9b10f6285f43d6e22a98adc8ba4c7b5fa1445d7222e935fa7499a0e52e5e2fcab20e42ade4e1725787a2c10f0d628d55f972f7)
(k 7 10 0x19e9b16e1ab1541d3f548b90456670749afd3a7f0d55fbdc3890a7e8ab6a95a1074be66935c81c60e3dc7bccdaa935fa5c3549355907354ad27e6790787aad8a1fa935c93343c8a8fe2accf8788733cab9989d49c1c1fd3343d42d55f89320e45497b3c8ac1d533343d6e8b))
(br 164
(br 81
(k 7 12 0x4d49784ecbd236a94b5294b13b339ac64315fa49daa2533397c4c4a56e618c31ee5f0f1fa4e6da529396294b6a893156509269d9ac5c1f4bb558636196e49c93c5d2715093a42878f72f5f84564e879e427e2af76192743d1528e44e5e87a2d6e1e45bc562e85)
(br 91
(k 6 8 0x2871541d3307f419870f10a3fb348c8a0a964e242a533c94c1ca3c55528b08ba2a9b4a9524a5214c44ac5542bb)
(k 7 12 0x1338aae43d90a25c8b9fd26bf067a161ec322a0e2a9284498ab30e1e9d9aaec499864fd2743c45b3497559155c89b20e8aa7c998c550aac629155ca4c4d60e2162ac3232908c38ab3d522845092f4eb0c8ba4c22d5225e8ba4d3acf5dbf449c49ccca50a524e999f5431512619e89a2e7f3f5429d5f824dfb274cc9755822c3ca5e32c507f939157bb0d522267e87949a74266cf4fe328aaa576d5)))
(br 80
(k 7 11 0x6198a972dc97a7a22e6abf25e9f8a32369faee6a234fd2de6246c51c3e7a21ed522efd0992dd771bb697c28e5290907126fd25e8ba8d7e236a35b846d56a32dcfd07e97e42995da542367bb56622148db1451b567a3f51b9f90f46d3f2ee5f1321e16f1398a424cd0f1332f3f63a17e5bda434aa4f98a93321e7b8a36296e315768329a22c5fa8cbba190f4ccbb97c4e3365)
(k 7 10 0x9ca432f02963aa397d2c6796e13acf4560e4646792f1d14a4bc4e5e15256c7441cb745c55ff3322a8985cc665ef71aa3f65e908569fca93f62b3f13e5b8b71faa6c542dcfd8aa0f41af84b886a1535519965f27))))))
(br 124
(br 87
(br 81
(k 6 9 0x24e770f0b9315260d6c5558b9156c54f8a6a526b5bc9c628c549835a556e4fcbc276ad64895669722e4955b93b09e1e6da53ce58b17)
(br 135
(k 6 9 0x11712188aac83b3c6783157667d4d6e831160eebb1ee5f1325e214c52544aab6a64eccf18b2f9f8b72331117e4aab62e4445cc1c4aadc3165e5bab51693)
(k 7 10 0x9318b1111364864cbd1749ab4cb126b722e45e4e41c9f94f17a993f9194b24b3f15a45e4b27899fc49d565b8b967883b24cb2ee4632492a3258ae5262333f11792d2c929932789a442de2232cc992897adc66b2e3216f135692f45d1325e8b857e4f4d89adccb117b187b9fc458b21)))
(br 93
(br 101
(k 6 10 0x99a9e83adc264b1a7c8c2556218a97132588955b93cf215a4cadc5095a9345895354b912ab196cbc28c9e11719b78498a12b5174b898a31aa6391bfc25572cf)
(br 136
(k 7 12 0x33c2e50e2e59ea914a61b144ccee314ad45adc678a1a5ec5908cf0a92358b510b92859e2865e8b9981c50e49b14ad09923cda24e66b918aa19fd841fd5a4a88708f99a1e3fa551a13d5ba559a0f248ab5aa2e4ad1564cccea16296421eb75252a58c09f2f4399f336a897c853343d8a9b27e568ad8a83cab54a2dc3f93221d1e5b9552ab1)
(br 150
(k 6 8 0x12514a92a848b9175b91d4ca542643ba94e241d2acd23209197c65322332f233175186345c595324d4e3194960eb917e48c4894698c5d2a1c497ccc4ca8e32d5)
(k 7 11 0x8ba5445d134ab5443d6e51b14b112a294956a897a7f132dca36285ba556214a4ac1d7224a56ccc99c1c9ca8654cff99c3ca999e24a8f41dff3fb2a4c0bf9fa3ca3928a5a7e87cd49fa9725838529e49d58855986a314aad10f4cd213cadd8aa1))))
(br 81
(br 135
(k 7 10 0x97c442ad8a5b9dc9d8b9272c5a4c5c3184a942b730daa435496489798c4bdfe2ac879d9dc97919486769cc5d8a7913b868b9267654ee324bcc32731719a77a4a746492f4ed8a1272f4d5723250232452b1488ae55a8b)
(br 147
(k 7 10 0x284c312625a5093d6f2f0776184ccb4a15b92f24a8ac5d26bf13a498892548b932b996a7c3149d868c513e50926b92bec383cd4a48c5499422853a2e44f9872596ac43198a2752d5b8c525ab72785b9869d3f855b24c3478c3292c93153e85)
(br 153
(k 6 10 0x9e8f2dc968b11193cab5962e4c588a7c4793f070c52f84eac492a6ab9222c527818d726297d26044a2e224765a4f5b888a2c9d1732d4fcbc6684492b496491d45456c9492c1d7244d8aff)
(k 7 12 0x2fc9f277070c52e4cb8c93b83921196275ab314a626ff2aa4ee0e314b72fc2b8c532c196aa52ae5268b16e4f087264935ca920eab92b5969f8c893192629e49d86cbc5b9626290a5084953eb913ebf2de5a0fe879d87f25a9f17262bfc22a92d0ce22e4cd5b93b4b4fe4a56d1a47962afd2717))))
(br 135
(br 136
(k 6 9 0x30cb112a2c632b9049ced0e9799ec525e9e93d618c35c842cf58a31562a9099ac679267495b8b72c6325c84296e550ab4099d8acd)
(k 7 12 0x334b11868512a589726188566adc5f8c52c4ad4d83159ed509762a15573b16e30d2919f198381fd16bf31417f358ca7ac36aa845c8c54bc5fa5c649729d56833b34b2895a4a745698a42a2d6e1e4671cc5ca5c2a2a6a932786a325ca742a6da12b0d0ab355ca2e0e1533d13554b145f8a727ec32dd522dc1173bb6afd3a66c65aa93))
(br 75
(k 7 10 0xad35526bf20e2a4a1465aac323283848cff5114b1988ae46aa0e25e24ccfbd9b4919fd2188b1424e5e1fc93838c36ac9c3544f99e33cce97c4419aab38c1d8a2b48c98b1122255927075c862956459134fae497849954794fab59733)
(br 69
(k 7 10 0x1fc56b24898934c95a1fc938396188ae4444fe44642c514e41c62c4556cd1aa24d5a2ad8a2ac97a4d720ad3553a935f83fc4c8cb352d0bf97a4d6f270b7648b75c84f9aa8389f2acacb3e22c520e56ae4464b99688c9c49ea248990e4aae622b754888a0eab13d8e8cb89867d24cb8c88f1fc5252acf88add9b33)
(k 6 9 0x2acb9242c31563547149afc559076192f49aa44f96e15b171498badd2616e569aa9d6185cc1c67a4c5898a9b111969114b4ff548336deff49adc5bb2e667f)))))))
(br 84
(br 103
(br 106
(k 7 10 0x12f186f727e29e5e24e971914ea58b723687b0e7a890f721d6a455190875a9231b27ea5a4a1e49fa1e7b0f21e43e7ef761a844b51122e88d2576950b094345c444594f199f822d0f1909595c46664ecab1194f67e9aa4c94a6a4fe22c387848ab32d13d9f861d6657118d925445eec5)
(br 97
(k 6 8 0x46c9ac3c97a1e446360a788b1488ae4242c5889c67efd142243112230f02f94f3d88848ab32196c6d8a85)
(br 73
(k 6 9 0x83a4b0d27e87c0492a0e951117b90f4cd6e267154b4a5c953583915274a5255fab9038ccd0f83917117b6cfdfac5)
(br 57
(k 6 9 0x41c4cedafd08ba5f0f7ea0e85034a158b2d13226b3d4852f7eabc5f89ea1a855a8559c44853f4fa158b11)
(k 7 12 0x11ebb0fa2fcf75c8b6afd8a4fd1b2dd6a1124746950ad43887ea229f42b143f65a494fd9d89f1a45b9d622b9998c911d99a1ebf18b210712e60e1c4b988a4af7558852bcc54d8a10714588d47ae5765303ba55218d92e46d07445ee12f7bb15362dcfd31483a847e88abf51b5a8694bd8a850e24a92f628f72fd2f20e1d57e595c92f2431da1c4516172fd2dd7663)))))
(br 131
(br 164
(k 7 12 0x9995eab0858788751b0c08ac452551a1cfa21e872dd2abb0a34f9560d28b5b85dcfc5b4e2f761ad41268749cf76187929699a7e8749422e83439561dc6931926955db545190f2bc7f3e87baac399ee9328d2a1fcf72bcb70fe7b9c4a386b245d9463dc3fa2ca34f88b28d6e14333112f7282bb558f710ebb618a31462eca3529c47b861c94ba9d12e61a1d26b9)
(br 136
(k 7 10 0x4f9873f0a3146b94f96e2533f61d8c24cc387a2e09fa8cce1a1169f13e6aaac5ca4cc39f9c4176499865cd461e8b87ba82a78c52e6a33386899aac99afc31525b089549562bb07f4cc93b0ae44b57292b0e7e87)
(br 150
(k 6 11 0x46461c9492a543fd252557628586d510e3884f90e5592661c967e28e91a77259585894b4fa8e2ec52b24eec227cacaac7fa4cc39585f89351849ccd0f619a8bb0d2a324e2eb9)
(k 7 10 0x4548d849ae633350ab49529a9893979271570d919154a52514b49cd62eaf099c356e3dc4388786ccc999ee634d891bdc22cf79aa1b335584355ec92e50616e1fcf743c35462528c92752d3f928a31c61ac507ba8e1ac924a9aae5273b))))
(br 82
(br 98
(k 7 10 0x4b461c6c24d2e30cff3f0bb8b9565952653d3f6199c7f87fc6cee4bd2650c9dc3d2f1865b4c64fd3e2246d251337ba37118692f25ab125a9f8ba8c9d89b4ae4a2932b8c91b21f2b2c258cfe22044bdec258a268ccfc3f8ff1fd7651c5e5ad5)
(k 7 9 0x8f0774392d8b986a31865183ba5576b7095cbc9f912fda485dcac7b91295c3622b509b5d89faee324489687fa5717a4aed2ad508b5b9462dcb0a8cfd968a322a95bf52630c93236958873dcbf9fd8622b9))
(br 138
(k 7 12 0x4ed170938e91a61ab421d175d9465b861a6cbf2b5922768ba4c2fe2eb70bf8ba8c49ab5732518626aab45d724649a9568bae65a27cb745d5f1b09f30d422b59215e4984995eaba4cd424e931708949ced72fd18630eaa1a6922dc30cbf3ec956217f3348c932ac56b0c27cc35fcacac89f5197f175cc444d849aec898c8519ee52e560a743d6433c4cf79fb0d420c37bc455ad5)
(br 145
(k 7 11 0xf74fc2164e969ee2bd5a4ccbc998ab30c36aee7f251562ad864948bae445d46c5968bb242ab57c6cb0a32558439f4b52556228c51aad7211b3dd0ea32ac2adee8d91b3dd469f6284392f90c6c97bdc2d50e3dca71fcab42cfd871112a5687ba6cab1564fa8d8a46c4b94e3fcfc2ae22f76193f0ff2ad2a62cb41c48f55c4576d5)
(br 75
(k 7 10 0x9f146498fd44556b907bcbd115a8b57eb0c6190e4f92627e9356a3621e9fa5e9313e97858cec9da9227e9f2f90a8e2227f2f2ac9fa7c4a4679fb0dfac525a4a61e8c855cfe2243c94a1e88a3aa113f88b148d843a4ca79fc6586d5)
(k 7 13 0x8b9fa3dcc5888c56aa7c8d9aa18a5cbf5110c942c6c46d8ad539911355eeab04fbf487a32d562a4c4991124d320e32511349b1449c65aabb23624ab9043c4636c57e8899133de22c56ab0c49c88bdd1b618851566189f519f4498a34f91146d86916294146c57c752d2373515661927115c8518ab28d8b176a89f09157a4c6aaac55afc559113f526b915a216220aaa7a873de22916ab0e7e89)))))))
(br 134
(br 90
(br 101
(k 6 10 0xb124ec318691a0f5f0c649cee459ee8f03bc9d565babc1ee4e5b95e30dee23c5f3dcc62dc5b9944ba447b9ecee2b24f1ec83add172f176133474dd2f25e870e631a563621c95998c34cdeecf)
(br 136
(k 7 9 0x25697a2caf1765f8bf4d89f33c4f99ebf45ccc1a4992e6a215e45a1457913459ed8a22c85116872fc57976b18ccfc4c9721a4992256e2b26912289a24b9628b90cf97d66331b11da892f1865fa24b96293f4ce32f7)
(k 7 11 0x3dcf72f186518a33dc6193ce23dc1c5364e4c62e22e5eb702fcd2b719f074587b19e5fc1dee850fe4bd074b9ee19e2265fc3e9ab717e6793333d6f2f17e41c1d160b7649dcf720e21cb71ee5e8b51cec0ea4c9dc324ea4ca2e5e5645c9d49920e2952351c5d3e4ed1722f1b22f075589d8892947b97a8c97c4d6e12a992dd9eaf)))
(br 98
(br 87
(k 7 11 0x24c4091211321112a34289310aa348a7c48a4249ca554d6e20d130f6a3122518a52268945a4e5e919d42952128cf644c3ba8d6e20e8120e93a7e2950787889294ea8b49cec4494a8783bced2351aac44a0e24d5a5351327289a95075b85593e2fc1c3ca268925e9ca9547170935b89565844c850acf)
(k 7 11 0x276ad099ced2707236224aa0b13d9254a1873f1871b186f74887b5cc443c89f48972cb0b7498ab2b4b788996bb17e8389e46d231ef2f319074be2e2c4692242967622444ac4a50f6c997bdc4288ba467f2367bcbc535079dc3d62793b94f4bd1712e83b2c4cd2f88bdd3e10b2f22e49a24448933c9730725eaea9516a3))
(br 100
(br 87
(k 6 8 0x3f8a34696e5f25e4564e0fe9913ea39a8754556e892769182acbd239392f2375348c91a8e6a116755b9ec4d5322359622d6ecf)
(k 7 10 0xcf44d16b715a44d6e7711e1fd3213b3dc9d5a14b93a667f0f667a2d6e931ee27e4e24c93c4ccf5b90733d1b3dc49a4661c9cfecb0b74a89aae4bf2dc4d89d9a88b2756e779d89394d8788d131a5ade5e8b08d2de9611f358794d41e4e9d26641e7697bdd2641c4f91558c9c4fabe9789f83cd596a3))
(br 92
(br 74
(k 6 10 0x8da8c2ad5e27d96498c7270ad28e4a8392333d075786d88824ccf4ec1d967f0ab889960db0724ccb5d856a0f0f57a3420e7f43d2644c44a4d5e15e49c1d46b7)
(k 7 14 0x1fcf720ecb22265a5c998a51d69645d3a7ba2204ed1e2a3ac64454f30765a8c32cb73a89ad4d23113133f85ba4d2245d234bd3551abc9d867a4c8c96e464f667abe5e8d99688843e2651ab49396ebf196578554994707928a316e4ee0e930a39dabc28d3e9d99ecb8a8cb1968711e24d32bf1564993a46c31cbd073aa8e6a28c56a0e1fd46934454a8b))
(k 7 12 0xe623c7b444b741cfe93222267070852967e4ecbd269707f25526af10a3dcad92f7b9dd464eb0c5196e4fd0745c8ccbcb74985ba944c96e95888b757aec7b95e1763fccc8cc6c18c9f5187b57c9e460a3a3a4e49e329f8a84f9fc3f93ea30f797aec519233fabe0ecb)))))
(br 139
(br 69
(br 81
(k 7 11 0x41c98a0e2844fae4ae6d05d296695b93e8919a5f98a5ca22262b5112d550888a92b53145f91a6b4298c5c9924fa1e2255eab05c98aa52b8a5324ab2de3a41cc53251a15b1518a5aa9487a25ab3b0c5448c92e4c50ad6498a859385ba242dd12c90954d51227e2a1fd4ab92b62e4891a54a83b169693)
(br 73
(k 7 11 0x2dd0710733e4a8aa6a9116e2fc9556c3c67a4a2fe6a2fe2a454cf2252a224992b54afd16e112992b4b757b245b8fd0f29183976c5067445434bd322fc31672a50af2e4a79fb3c5f95e897e8a5a256ecd)
(br 137
(k 6 10 0x2fc6aad42dcb53564e29c9f11988ad67e6d16e2393e0af32c64a106588ae56aa505b9565a94ed5a48d5968a72ac9f9f8c53f43fadd5e89)
(br 65
(k 6 9 0xb919e22448b3d6e12a224d6b75c88f09167add92af15e88895838a56292d445aabb0af679112bcd61564f844d259efd44467912b7908cf0695ba24b1c1d2ab5)
(k 7 11 0x21c87a9657adc570ad578af44556bb21e9097e1fb1b4fd9acf27e1ab115d8678bf6aa848da7eb1c456a1232d4453f142888cf42ad4bba998c5c8ab6684a94e44a1453a8453c456a1aca7579072b41b54257a6496a22d55d8cd324b909542ad45ccb45ac445a89512ab94cabd9e73)))))
(br 79
(k 7 12 0x930fd649725a9cc39c6c5f96a58889649722fc4ab24b12e4f2888bf2c40fea5454295629a98d2334852d2d26b907d3694a4886924d725c54d0ff195274b12a5c8b9adc6d12c596a8c26b014485197c4550649845296954553551a2572016d62a55ba0c52a0e9320e52539529212972d1724ace5353074944a8d8a0fd41926c52424da659eaf)
(br 74
(br 81
(k 6 10 0x26c52b14324e262a4c2649695e896689b41c896289364a341ff4f8d931448b93262a2bcb952c7452841c9ebb13644a9d6e2e4a749cbc4d8a5628bb2fcc9318c5324bf558a54c56ed5)
(br 93
(k 7 10 0x5c8e691d0d3f1333516e48532589514c5aa5c8b7122d562852b1467ae5fb2d18a4e4c515b252c9552c68dd0d3616ea516e6d58c444699a5a9621fc88a2ab58390719acf2942965683ae5fa41c9b22a4b60eb15b92d163693f5ab49)
(k 7 11 0x17eab1925c99a9322216a6305f1b59a679cd571b1360cd88aac55b3ce62acb716acf41888a72790bf39cfc2e62a2dd9e9d49c3c4c9562ac2149966972cf398c52dcb190a1394958a4e5255cd2c9ca4a3f4b546d8d6ecf418a5136cf1fb070b7316422d9535245c99b557ea2526af)))
(k 7 11 0x5595ac9126bf24a8890a6a8935f833e1e7355b3446c8555ad444962247010ab4ea2498ab444d259235449a757ea30fd6794a164a15a98a20e1f62a52a8d6219e9d4fdaa314629648da6c29542568a58cac622bb1265d96a1130164852c947e9470166841ad449b359e20c83a4d8aaf))))
(br 79
(br 144
(k 7 12 0x25c24e8ca25462251548d5ecb1fa5b95e1018ccbcfd1871b508a11fa9988ad4518b52dc4aa8e9219e7f0ad939faa3659012b48988580a24cf57b243f433eb31b50a224bc4493f97bf4224489667e226919ed2f7bc4458861a262250c6c55b2d2e0e72f48c9fc4c48e3224c8da2313449d449d3f89a46ab1238d996cf5785289748c4b8cb4d48c6444d22c9106659234be223fd4f8d923236ff89a2546c5)
(br 154
(br 87
(k 5 9 0x2375323608951b1465946b93a8b9192a34ccbc9fc8c7e8f78393f1925c9ce36cf)
(k 7 11 0xbf156c92328399265ac4618b633d26107998c38d9fd96b91195f91b4658a11d44b54c5588509270722a8dbf4998c38db2d729722a254b983919099c665e83a2c6aa0ef719e4d88733d871b50ad422c9d8c88ca2b4908aa0eb94eb2c4658a4bcfd41d732d9984ea5b072623f5731593862c1c1f52d62c65ee155274ca2dae46498a112c55892f2c28ca0f4716141e8e7f5cb2e36a3))
(k 6 11 0x324b92fcc31073f4c316d732d19e931fa285865891b4649b92a489fa30e3699c458a22b07126fd236998c34cc97a4dfb115ca5c8a8d58c8285ab190a16ac569222d3315962a325cc6e22b5)))
(br 144
(br 69
(br 100
(k 7 11 0x18aaf0fd315123dab48713f7e8f7428fd24e87a8d26224c557aac5794d4c51593856c545369280a261eb70c5878b52bca6adca71464994e7b80cbc2b4891124552b4932d6eff1fa65832d32b5808cb09387a36b74a88dabd8acf)
(br 98
(k 7 10 0xf651cbc28d7e2b4a31ed5e1ec50a5c3ca9457a265e93112226820a556c3c112ad22844ab4af3fa9853cfcf73daac126919793915e7952824d5e32d13a6a4489b340d68325b1357a9512b70f244887adccba9858c8988cdc50e233f3d8b50f64092648abca516e65a22257538dd665ecf)
(br 102
(k 7 10 0x2227eb3cb717e578ff5296e0b550c44fd2dd9e690cf5a96e658a52accf50c647f87eabd2611b57bf59e0c646e267ea54145fa3fe2632cc6b519e525fe1bcd24290157a956e892263fc5aa84a9abe9f99e7fa567a1c457a8488afe4a0bb2dea6ff19692cbe3299)
(k 7 10 0x9902871965a665e870bb65bfcab0f6295322bd2f3fc8992fa4a22bf44adc4c8b73f53116e7ed25121323891132cc7435085b9fa4bd97530b24493265d0e02276406cb2f13b286af97bf49d95eb7131133489335997b2e32cf))))
(br 98
(k 6 10 0x125177431cc2774344a0c57a4ca08a597a8c65a4a276897ec4c918c97f8a315ea55b90f03d9050b3f48ca0bfd5628439abccb67c6c3d90a588ab48c9715ecf2c896841946b79ea451311)
(br 100
(k 6 8 0x16a99126ad12624e1e8dadc938fe46d6ecb2467f8ff4d8f711555d7d233fcc621f394952f46d6ea3)
(k 7 10 0x50d2f03fc8d32bb15e48d76cb176b708965898cbd233fd3232d560ff4bd764bcff8dcc4a4c556e10b110bb2ae869928631b2c5d8c6b71761cd5e32e36fd67ad4529025b8cf57857bf465aac67adcb22947eb3c67adcd228ccb19efd2267e91b31add123f42ed3f67c4419e9ba9c6c57a5615ecf4d93f5fc948dcc532cd))))
(k 7 11 0x13f0b567883a22c517ecd246b54d8b53dc8d90a88a5c3250a8b55858c1c7e932a11fa33cff83cb44be4667c45766317e48cff4d841d42990b136a1d76454669923350b071fa83cb46a866c3dfa19b4917687d660ea117e214b19f858a2a83d7e1f11559cc87962648839fcfd5c87ec3c33e1f116685299f0f14987c1c5899f1511541e1e9f8d567c457693)))))))))
(br 137
(br 93
(br 104
(br 106
(k 7 11 0x23566990835b91511a41c1c46acd0ea91222dd2a1318ca053a2ac87a7e871571d548bf08754cfc5492155d2f4e9be92770a913a1fd527783837aa5ef2d13b5f85bbe4548b72a6762ddf3659f89f9b44197c62afcab9be5e0dead27ea908e7e95246a74aba7eb37f88d1fea97ba4c266463d87ea7441d52950fa991fa915593b18a7ecbd262a42f8f67ca447ca556eaf)
(br 91
(k 7 9 0x2a49908e1ee1e4fd061533f96a5420f2554821cfd2f149839f30f4a9dc29717095a5a2dfe254912644aaa42469624556ad9fa4c36a0e8a9f225a7f2668dbfc41cbc418fe1f36548cfe9a3fd0f069264da3dcfe42a1075549424c83c8de3dab43db1522454f94852aaf)
(br 76
(k 6 10 0x43cbd170875492559cec3fcfe24a6d46837975657ea842cafd1523f9fa17cbf2e6ae75928bf1fca90ffa5bf52a24a98a5e96bf60a930751564a45cfe167252555220a929bdfaaf)
(br 73
(k 7 11 0x4b9153157f2f11a3f98a45d46494c515792a2a969749688b9989298a919fd94f738c1c9783fc1c99a7e83bfd2fb287f27e8d22aa920e7cb14ba4be1a1533b2aeff7bab413a6f9784e9bdfe5793b08b9da66ff1172fb28ff4bc7fa5e8b0b35c9532d17e2fc6f97898be4a92e5fe9d2bcbafd)
(k 6 9 0x21e8d314879c487a8c5261e4963243d1a50ab42a4f95095e9688e95f1515eb92ebf44955256817e0ea9062a1c8d25e5ea3968a6a7ec528c5487b22d8aad0de0c236aad05b29052a4f92ebf542c3)))))
(br 84
(br 106
(k 7 12 0x222f94ac4fe230710655a1e3e4de770ff4190e4788f9689fa3e220ab27a2c43d4a872ae9fa3cee4fcb2c3cff49c647c96621c4451eab24e5629487c8c9ebe4ee2dc41a1c932ac5592b4fd0e59cf44987ba0d0e55d260e951f222c872228f11e939584791657926f910e41a95238c8c321c931261e55eab83b14848b79d85b48e2208659c8c9091a37add5e3e4b32344bdf2599bd26ad)
(br 90
(k 6 10 0x1bc8712ab710e3f50755886a033f27f075b88714d589faab1fa4fe0ec31219fade92771463a820cd23acfd6ea12764fe462965e589290918bead9fa1d861628f5588c9074a94256cfd6f11)
(br 98
(k 6 8 0x4190e7127641d0ea30a39194a838812bd117caac4bc7f88883a2d42c31117c9175183fe3255e56f97e8751c4389bd5a45c8ba569f9760e93)
(k 7 12 0x1d48395483a2a255070df1528ab43e51543845526ad21e7fc1ceac322a3e622072889f26d9284abe5467e93d4b43395e1dcdb254560eab0fd0ee8724ce22ac4bcee8724d46a52024544ac578b73f55a2e2428ba1a870eeab519112bd33253e8256691de4a41e22871119fa563baac92a0f17092a22875f843c952d83a64838833badd2ab1))))
(br 89
(br 126
(k 5 9 0x2bc17293356570f0cb958b503f8de937cae47ca324cb5676ff13b4b69717)
(br 140
(k 7 11 0x444cb24a991fe87a94658a1122499c54acd0878883da851132d32b513b568ff658a34442aab54a32cad8a93f43c2455a51a2e15d3211acb43bfc56afe4ab115a528498ee714e857ced174689d08795676935884721ef94b43dabc55dfecb21e4fd577fa4d32d5)
(k 7 11 0x2749522ea517e37a6443d4a5a9aa8717e87a4c3d9115a95a10e247513dc1d72255aa196870a15187fa559610f2345d5b515885cc1c5c962cb2b487a2f43499fc1de1e5786ac3cde4b4f74fd0f15a2c46faf8b19f8ad3561f3b438af1aa56a0f3f1ab0f49883abc83cfe2e2b4a3354cb25a0ff499fc1c4c8998d8b12660e2e45264ab165d45fe8d)))
(br 124
(br 98
(k 7 10 0x24ccb2bc494d5498d545a9465ab45790d498932dd969515622d4a2ac23e227e9972b0cb43c1d2ab9083559253c88ba4cc3242879faab458619568b14d83a222ad6f3f1864951155bdcdaa108ba4d5e3f5115587545c7eb0c839faab5086592731568839faa11293dabc21c454a81)
(br 106
(k 7 9 0xda3ba94499573ba7421c93388934e8594e2932bccb4cc64848ab24ce24f51a196795b9fa9513222d09408cb3c95332c878cb909dcaba4299c44e22043fd96871fe879c51a594af32c659e4818c911242af32c1e46f578ee52c6f65a456ead)
(br 102
(k 5 7 0x32c992c41ee7738a9432cfdaaae4558bf498933f911296cb469fa24298d944cb2d6e95)
(br 88
(k 6 10 0x65a1c52c5d5a7f2345f9965c87f07f92a34b7509b45b8a1444232872aab54a12115a875285691e554ec649f95643a34b7929dc65909a1857c9465c551a1266590f3ba1c86c5d6e95)
(k 7 12 0x2849912549a742450e4c90f4990f45ab499a1e21cdaa512a4454a12a99087b28951de46a5a19fc12355956ea4454a32e2a4f4ad1111dccb438f72bd56264cb37d7e4a8d12210f499c4915693a4693343ca35288f32c3fcafa59254bccb37a4483c3d1649432e4a990a39293288a94db1908d26443a95162ae2fe97250774e95f458509268b7fcceca10e952e996fd)))))
(br 134
(k 7 10 0x196990953d94a49852c4586b913b48d2a24cee4462eb1132444ad132952225699677588af46c91b2c25c6d2c67f115ca3432d321946d0a53ca127758adc5ba4a979268899632d3d2fd2a15a659e502c5)
(br 139
(br 54
(k 6 10 0x20f510d598a4ab724ac53f46694a629aa2656a354b540c64494d53f45bcbf92c1e9641cd53f66641cb73567f4926641d199fc442360e7e8b7588a4a55aa2845fa558b2d)
(k 7 12 0xd5156415722358a244996a9495a92927e92ced110b15ad242dd9a629496a9632d4a84e95ed5232b1155536321dcaba489fd5622b540c1c569aa7e8b72b4d5444fdaea922dcad3564229288ae4a15a8b73f5074444c9732d15e354ad9fc8d2a1fa9916b1920e9f8a15ad2458c4502a5))
(br 144
(k 7 11 0x274996a86f43d5a7116a568ff6590f1262b49d26596ff6ac64558af4c865c6450a65fefd132274a56a96a43d5ab71266583d9962bd6f19488c30f74fcf6ab508d52dccb3cb141dc87ab4bf388455964cbfdfa0f6659ab2b2227e9aabf628b2a3b3f129328cb56bfc5267a0f2d52d4b13b94956c3d6e95)
(k 7 12 0x4c962ff1415c91132d628724c91925879231270f9789293265ae4b508792932b17f8cb41c5a8cb2d5721332520e84c44cb58a1c47a0eab0da52a4ebe8d0f65591141ccb49843926a50fa84aadaac50a1498932c8b54c87b21c2e996932ad72fd))))))))
(br 101
(br 124
(br 87
(k 6 10 0x63264d523262a5e7b2ac16e7a0c590cf68e314d5918c597a7c25490b16b227aa10ee95122ad6aadcf70f64dc8c92546a65234f83ba344692a4fb15562ac4868e8fcf44ccdc254916aca56f4b)
(k 7 12 0x4fadc5ba2c4993e24ca8a7d5a47d569703193ead2c4c53c8b124697ae497ab6a21fc4fa5ec58493b24cc32a2849094ba7cab9985c95a8b48c930f22e516c31095992617d571f1869183e95a8b0574396279a3a7c4996213c499dcce2b4c53c894ab516ffa5a8c519261fd8618a8f558632ac5ca3262b35fef7))
(br 134
(br 98
(k 5 7 0x22c4f8ad48abc568852b5473115f2313e328b52ac9f2e65621c9327d5a97)
(br 91
(k 5 6 0x454b30eeb92d44cd2764893cbd6a8b24e17248ab62aaf)
(k 7 11 0x42491a648a8a359a46b112624b5f618ad24695c548acdc974fae4919667b89f13eb3578649729799855a46991ee5195eb10b37b89f1bd2e48d5eb9a8a3425d56246a30934fa5d5a13ead578a68ab579ec0f2ad4f957151154f95e27a9f3fc8c4998655898a7b054fa5d722bc4f9495353d5789f3fc8d1558845cbc4795eab04bd7cfe57d470b34d47b0d6b27)))
(br 144
(k 7 15 0x16ec92c461966b516e5793148d3e15f1959b54a693ec507f18618a5aa256e37a2c55986972cebe54c64ace3e16e6295a8b2be45462a2556a319262a5d3e25451e9a9f18a4a89f44aad5efd12616a59d7d8630cab93a322bec32ad8af70ab7e8b3316ae2deb53146a98a54c8b5acc4325fa8cace36315eeff)
(k 6 9 0xff27c48d3eaf1238f93e27d5f4b0b56195628c2c65a55b35fef712e979073ddfe1512d5eeff598a8ab5251518da4eb933449d5a28e41ebf274cd728b0fe8d84aae45ca12c599a5d3f2b))))
(br 81
(br 104
(br 143
(k 7 12 0x438f949c5c5989f938d5495527e8f95b9ac2e4c5439265b88d17259bf53a578877bcec5c97e598bf25a57d2c3c95f0f5b891cb42793f4b2469dbdd8a43dfa7b20a20b2d52a467ca2a2a691c3c54a830d0c5a5a6693be64a1f353234a925a3e4f22555eb70f23eb15aa11796a246289d4493f3124af9455faab0990b7054f93120b4b1670f5b91551c5b9aa226827728252a635327d571b)
(br 66
(k 7 13 0x9f96c5c126c520ac32de5e24ca5add5e6b1255794748e0e17e2fe4a90d1d23ab892a434748dee495238785fadcc543e5e7b1ee2dc82a7e4e20ac387849d6eaf186bfa385b20c618c649afcaf97f332a2416930f97a2c25c8755c7f43d8a5983148e93246879ed5e116931ed7e296af2fd0f5bcec4bd0f619474bc97a770f5b8a58b63152f4d12e994153f1b)
(br 165
(k 7 11 0x8722e9330c4996e61d7c254d53c88bc953a45d2641449c1c3589182c5e5a9f11799830d16112fd314f6a1a3850adc94b0cfe57c4593f070cb1749afc4cc5b9fe762ac10f3345b0c3b966b750c3ca39264f82664a3364e9f3f88ba4c44aac4a92244a7d8a3540bb4d44b147ca42950f63f8694192d48496a534d44a956eaf)
(k 7 11 0x17eb7314fd43c62bdc4f8935f9ee2933387a2c20e8b45c9f9993387aac4be5b1b25e51c2be474d21f0545c2deae7b8b787ddeb62a69f4bc6196ea18d8af10e3556f0f9d90ca3a464165e9d89f558c311645e5a9f16e9d9172f12d1fa9d559072774745afe6627c5bcbe3625a20d2354a7c50d86a3a76bf7b93b14755bf4156898dadd5f61))))
(br 124
(br 85
(br 123
(k 5 7 0x2322562292ae4c917e46952d52762bebe7f93b458af0899ea8298a153ec5)
(k 7 11 0x426b64f95f271234767a578ad4a523a485890aad9dc3c2be9627c9eabe4e6b22e57aae54d1793894d4c42cee1e43d3b0c5909134b7fa4c3c88545a1218aa15253b878276ae854453e19a5c93a49a2c4e91689098d44c542a7dff3319a254ad1d5726284fafcc90c64ce2ec53c862ab499c444495a2258ad5848c91fabf0d54492ab74e8b73f44f4c64fb155f1f))
(br 157
(br 98
(k 6 8 0x10e670f643d27512bc1fcff43925498ff99c5c1ff5199a1e21cff7b98c4282fe2e87a4c838ad87a1e968b)
(k 7 11 0xae49c6444a32225aa2948ca64935f849a5489578aac6562cd0e23f51208f9d4c63d926bf4a84690f7e9ec2d93142a1c4b97e87a4d5ac9296879ee16ea24c9622a29905b999eea52c4c643c87c6497d4487bf4f643ca9464a5a1efd0ea2227e96d4a8ad450e43c20f313fd443191622e1f1912ea92962551587bf526b9))
(br 165
(k 7 12 0x64c1cb7262fd1175c993251fed52be43a2e4c5fe30cb713aff2129faba142524cadd7e29a874a445ade1e4fa2e0b945ccd3118b297fa4c6296e12945b0cb7879291e45ca745ca2dfe1ec45b0cb70ee3fd168ba4d7ea11726286b5b8bf3248bb14f21725fc94d51924c572fd0d6b74e85688762b56131f1aa629262348bb153e1333d1aa62ca56eaf)
(br 69
(k 7 13 0x2fcff1254858a5fd1caf95fa4a9a29cbfad8af15e4f96c83111b588a98a7b27c6a98ac3ad926bf848c518a6196c5ba0d0b2704f82da7d725bc46be18a9f2dd0733085a182b692c3998c50f65ad26af212648ad62d265f0f)
(k 7 9 0x24cb71868f16f1f12f48eae315ee2c48aae4c52364e9f03e9129f6296eaf11f4be12495297ba1e2fc84a3e4f0bf5b98c4ca7aa6a7e4e51d2f13f2715e4f9ee8311a628c57b89f93c8c3168e9791f25f09938c57bafc33456b24b9979295bc3eb67b)))))
(br 134
(br 98
(k 6 9 0x10a889268ba2449662bf1ee929099792f30c43d12ab8daa4a5855c9c93a4b4b5787b8483d957117b94112f3d4c4578a92250b4d8da7c4995e4293b8da4a2bd0911243a165e226228b)
(br 91
(k 6 9 0xa92222228b5fa24b121e2b70f3b92f2aebf22b0f49915424599131b8f845a255ec907b2cc4fa5e87a3ea53b91b15e8dd2c9395e832ac97c3d122243c93aa545492a22a69ed7eb9)
(k 7 11 0x58b0c5fa362cd2388ae44bc7f3b89f222c35a87b46c3d94b46d3f4d2364452f2d8b522ab1a698c43cee46d3e715c93146c47c93569c593271624251b495928d08b46e5e4be224ec934444993e55c7d721168dad4950ee2131549ab5921169f11545b0c8aaad7ea9)))
(br 139
(br 165
(k 7 12 0x24cab354fd15e9d83695355414d51524fb165b4d18a13f25828bf24b1f4ec629732d7e93b4a413ec57e835b15ab2d7fa944b5aa27e4b23276354b73f47ea465ab324a1925c98b0512a2559215e9f629ae5b07)
(k 7 11 0x20c2945b8d57fa25074197f3b0c5888b617262a7cb74181a4d544cec96a229f13e535316a98c448ff196aa2258a935fa2c8394a355124f844a9444c249e112d527d2222446a9496c1dfeab0b93b95a1092a65a88d35494485ca9424d8a6aa2444afc534ca53a144f97e2dc9f17ed544c25164245694d44a455727))
(br 144
(br 98
(k 7 13 0x21f3b096d2d3b5290e31bfc3fe36c310f9d9fe9311b3de1e464897f8895faac24cab0f27b9ed7e236b724ca9aac5fa3e7f9ed1295156a6abe050d2cf6bf0f6afa38c30f657aadee1265b9874d276a587a2c5892d3dc42c6d521227b08524c91a69b5923f429b5b0faab7bc447f91fa3c6d129f)
(br 100
(k 6 8 0x952b52505faac55bfd2a3dd1b56aa446d0f16b014491f2ae8dbfd0f4aadc51c2cd0a3fd6b3d449473fd3b4755afd)
(k 7 10 0xff08b4f834a2d6e2b48d8bf43d1688a248d8ff45a8586b503ca32a53e9192a5421e5192a55a30c7b1865593f270ff4cbf427e8e52dff195f8b114b46d66a113b4a43da84d2524f22cd52955bb5487926558af9384fa245f95e997e871132951fa25aa55992a3fd1643e36895b83d95f4716aff1fe5bacca3a7e32cd)))
(k 5 6 0x47c64c3c43e76871eea5a7c458fd9dbfc5f882c7e964ee1eb7))))))
(br 85
(br 87
(br 144
(k 7 12 0x147294f908962c6c14222c9f449ed8b110f623b3f45844a151f18a1eda227ac910ac544d1e36fd1014f4fa5092a284957e95219aa1022e8e7b669f6321324a9444fdfa7b295a23e4509ec12abf3ca958ad5142628f94a8951227b10d3aa95a216a8b0fd4a94ad109345b1512b7)
(br 104
(k 6 8 0x112c524a6492247e1e991122548fa261e22441912a525522b70951f64e1f29524eae12ab74883bc7e1ed50759284b9417c91327107226a71b3793b4fc9fc6e3efd)
(k 7 11 0x1571072257264a44928b744a470f0c94289f2263efd095295aa2e5192228941d6a1133f7e90722523171323152727e938c53d96e222647b224c90f644b1636172489eca511b8fa4e895bc349f8c588862a85aa20e315aa5bd2c254a14649ea32c56a96eae22292ae4839aa92b25222530718a9ea32d587925089a0a7b2727e9ec7dfaf9)))
(br 75
(br 141
(k 6 10 0x54a1ab920ad113e485ff2d059c659a15a80bf5924b47f93f2121f0d62a1454d474f8b53344491e4387e2c53eb921a5493ec59fc44193217e842a24ad6284fbf5a31f)
(br 126
(k 6 9 0x2561a32d1a29d938b51928547e7e5b10a29e4e24e1e8b172628d110af91264aae4215f2c54483fd1721116a95a92d4441fc7c2b4896499a1c58a29a153f33)
(k 7 11 0x21e5abdc4668e7fccc465f24b499be58a8517268899b4454e1e595fef962a4c4659a0a9464b648895c251f5acfc1628f47c3da7cb7270869f35f4793f335c88b3dc7cccd1f0b986a4223d521628faf91f4ad0f3f0ad1ecb62b41f5128599a7d8b11)))
(br 69
(br 90
(k 6 12 0x89152f71523f53a1334fd863dc1cb73f4d544d24315ee2b43db14a711e30e1e89a4a148b9074f88929c15a715384f44c246294e44a167f11)
(br 102
(k 7 11 0x3fc838f94787b1f2935f85cc4453a843da0e7ca153f271662dd92172a116e93488c51f2b727e4244490a842f8b97fa4c7ca144c85729d0a9f7ecfc7e92b1a24fcfcda528d55949f8393b0ff5ba0e5c8b76898b6511e4fc45f333119489195988535499c45f2f7)
(br 84
(k 7 11 0x8942bf4215fb2720e8da842264e3167f1113e1fb47478315129f8d88f142911aa5bc84286ee2249fa58c342bf67e16e61d2462cee1e571aa5090a2e49db160e4ec62c45f211eb93154a2dc2d8e288ae430d0ac505b628855bb5513330a54799227696c1d116288932444b15aaf7071628de18afd41c62b54b7879fe93)
(k 7 9 0x850f77ca8487adc464fd2dd264cd123e499a1f191f2fd50afc23519112fd9fa1e10f6aa858624d0710f8c89393b5499926fd5fb443b8ad498ad4950f4290f2145fa4d6e22a7cab43b926d1147414ee42a25fac9))))
(br 123
(k 7 10 0x7cb557e255494359327056c957f1918a1aa5b4f91141c529111634942c65662148c98b1124ed57cb343164247e1a839aa08518b1f2791f0d2cc464b69f88ad4628c58884491ec56a8b911ec52ce36126b93144292b378c54793b2857f071335fc445093d4ad8ad50ff95c6ccea9)
(br 135
(k 7 11 0x3b94214eb3429274b084a3285599a31b24648df2464b748d6647ca168a7491a763f4d530d1b5083bd949fcee662e4d14947cbf468b5468c6e3e19262d9526a9054d24a74289f9673d166ad8fad41e5fa2ccf96aa36464938e2ad08d465667c91f2333b68b54475414ec8968bf53a0c9429633f0c542c6c629124e92b344898dbf44ac9fa258a1671f68b55525b)
(k 6 9 0x16b3f3fd2b13a5a8b73f4485fab58facc285114ee7e0eeb38f8479423b8d73f4adfea91fe282ff15248d4e3ed1))))))
(br 97
(br 69
(br 136
(k 6 10 0x14a414875cb142dd4a27d3f4bd2920e8725243afd8a27c43cfdaaa909f9ba5e10da6cdcfe48451e9b0d99844d350993890a52bf7b844ddc3897e2f838ab4fe35a1c2e48986c167eb5)
(br 150
(k 7 10 0x369c5730716e2cb3f7e9926aacc628a16ac84839fa10b071eed53f53ad10c521462a460e125245339fae452b456e2bf071d468a14a520ec57e91941c2460ea13144ce0e57deed104b4f66648a25aaa9)
(br 164
(br 90
(k 6 10 0xad2947e93f5ba5e4ad2983aa48686b32484aa55a2fcad6292f20ea1a5f5f2669f9ee878a95fd350544a149792f43a0a35652a1)
(k 7 11 0x4694ab90c55094a5cbf4688d116ec9568878e23fab499a1eb72e243833cfe0afd5c821eb71f2fd56b2464912d1428b92b49990ed550a7443d664a492acc7fa1f15a190f9793f4cd271665d0a57f99c6288552cbdfa4fcff1ee9f9fe6727f2f6a8a545497915295ff3321a485fe295fb3f43d6e494d527449c544197e8543c5ee7e9394d99bf60ea9))
(k 7 10 0x294a91a23e43dcfd72fd0bf5c952b7115548b91434bcde87aa69aad05bae53a4fcb73552f5490f1f283a7e87d0487a7f2f56a1c5c95b0521e20aa6cfe0e24f47415fa3dc7ca5e8714d4f54b879ef296a8891fa6a9478dc84d120e4cdfa569436abe45490f3f5a246e421436a9477ed2df287416caa1))))
(br 75
(k 7 10 0x6290c1c52625ccc414b911921ad4c59f825ad4c599c440968599854b1462a0ab92e8284968790c19d53335abf47b8b9a89113f5f23dcfd689ec46566628a5415a2484b93147eacc2d4c57eaa442b45422cc7eaa420a854fa5ed19690d21b051428c88986ad454a1ab9095a1d524fb16231b)
(br 84
(k 7 11 0x22296c1c1feb73b90a214930ff68b55ee4944fd0e499670f27e96a1efd0ffa49a29f9f22cd3f87b54b74b12627f1109f2d6aefd3fcac224428896aa854e2153e256285119f99c9f96d0e43d253148a966ad0b6d11ff2d12b16e89166ad9bc44ff1b)
(k 7 12 0x1f2fd5c95a2ccf96a82cdfa3e5aa93215a34b0b97ecac7c8873f4d568893126d53f5660a750b442b526b33d853b4468966a1166931fa7f95c3c14249b449f07b8c8feb3568a127c235272db45aaf70b15994d6885caccd1968829ec1ed4ed150c6c46cf78892b46c6aa0e8dbdd3e1113fc6ca48b6838a18d8bf88bdd66b5))))
(br 141
(k 7 10 0x4bcfc2b552c90d14855e264634b8fe1a290abc978c84ca5aaf1ee2bd3282d2c4fe9a214b54ca0a97a9a7c5a8d15499a54d3b458b61fca9a9a94a843fcee1e0d17eb2464ab43449ebf5928510a8291f5aa652eff0853594e3785d22444cdc6f8f91f4ee1e21ab909e912a16a88d68aa4fe4ecff43d16b7)
(br 123
(k 5 8 0x57ae42a4af9188b7fb442a5a222c52e467f9ee86ad08cb34f711092a5b4b4ad3e52e4707)
(br 135
(k 7 11 0x7cbf52e431fc3fa2c2a5925c99a4651d14982b2495a32cd7e9011533d2b45799b196aa0e9320e6a8a1b54b60a757a345c95a6a9fcf72304ed3ad52d9160b69d13b7ea2cf6ff019e767f1294ed05a5a74f612954d241aa693f8d549ced16b7)
(br 87
(k 6 10 0x6ad2c52daa5b048e86d541e97170a1ab507a59111a2abab4a5c1c8385babbf41a25baba0e345fad59da4c35507a5a7c6a89327ea229723469230b9235273b1071a24cb5697478c82dcedfa7b)
(k 7 11 0x11b3b6a932571079d8d550d075aa1c3fe862fe0e9307f2fe761fb377f9ec6a8fd54864c846497224d12fd2459a2774b27849a233720c969274b1073b3f8931aa9d2a57eb71264f8873fc9f7e88724c8b08b7fcae0e97))))))))))
(br 101
(br 123
(br 99
(br 85
(k 5 9 0x262354ad315f28ac7c57c1c8f89311ab37fcac466be4c4f941e3f33)
(k 7 11 0x14308cc2686b518a8c8c5466a64550946686b10995a87cccc3d9f28ad0d5a07ba1c650d454a1be562056c95f3110b9ac4ad7cc3428d63159da1c20e7c89ac1e77250f94687f159839f28d9dc341bc7ca3cca44c656208dafc1c46a3244cbd729322a16a992c6322cd15119315625c94b56be63e4c458c567618a3555a589cc932ce56ff))
(br 89
(k 6 10 0x5ac64649466696b1f2326184cc349aaa7192e486b259e08cb3557357fc6c558b92ec4988ca4556cd2a2a1ad5fe11abb3244dc8ed2e6aa18a59ec52cf6a12ac998c886d4486d654346ad59f2b)
(br 124
(k 7 12 0x2ac3255e335565c848c35255883fc358a831075da4c2c53621ab19a8c921a92ac51a4952147d8aa308aa3291485764545c9631933d46465fe28e3f432766798626cc54655618ab92b497a8c55b34ee30ccf09397ab5173319e19eab628872ac93568c55c84658ab11feab668589aa15a6f15a9749cbc90bfc5cb3d772b)
(br 134
(k 7 11 0xb1324c518a569632b0af6484e9234d58d4cb194622c979982ed625aa0c8aa0ea39da1c4792b0954bd4c638f89720e41d152e4c93eced5eab0978f897c9d5a0be378ff074556225e1bd161fd2b0707f22e771525d729305f1debe09b25d6a771925a89718a5f1bd728b18e5ec30a34a93a578a3276af629192570908b4ed4699b24995a83f96a8b1dc18ea661c6c4e96b330979989d49cad72cf)
(k 7 11 0x2128aaac07383d4d571f0c649cbc2d662ff09318d7218d6acf02a71f55d6c2aea63265f318285a9923258b317f8c91926350d2b8a895aecc9256b512b82a22c567862b242873197a1c12e37a332f56a4c4be2a5ab0c569195abfc6498a4cd1b50d2b287195ab3d1721)))))
(br 127
(br 99
(br 145
(k 7 11 0x3149f26c19d462e4794f85896c1e5725887cc258aa343c7c2b4794f9667f1364a88ca1d6254492a632d4caec5a95a2b501465625c8b52c4b94a44a9624caeea22c4b90b94c962bb968b12e456b5429d6217ca755b14f34b20223e9f5c91f0b996c1c2eca7669055897256c951a0f3211565d9732d202123019a889a4c258a10eb53144cb34494f226a995dac4235464f9210ab354cb563363)
(br 149
(k 6 9 0x6a88ca656a424a5a42d556962559cc29c4491aab62862c1d622c57293092972cd2c6a2968fd163192e48ca36c6b3)
(k 7 10 0x47416d6352e9a1274b7cc6458c543361219b0959a2a3144b4798c98ab112652d32b9162a5956ad7cc7c2ce4a98892ac4b98a9631462e5274b01e51ab19ca5b251625cc560e2cc59b34c5132b9059c8532b51aaad0f9628f966aac2acf94554626a45099214aaf9455261542a91abb59ac6333b)))
(br 93
(br 89
(k 6 10 0x1353f5211075c9aa58c5446a7a6689aa446d588d5194ad2d45bd069d90c6483a6a132d58c8ad4c501058cb4fe9ac1c4ec66af2308d82a12909fa334b18ccac4ed0e21d35918a111990a64df1b)
(k 7 9 0x46c49c1ccf2123f9095ac8c4b5230b52b5331b9889348ccf9588cb3c406a6993348c8cf8da56d545c848a8a31424855a6315a8b8c8633344d50e4b64a8cac46292a212812455a46532d5918b11aa9910e4c9ab2323290a4c62942588fd56d8e56f9))
(br 141
(k 7 10 0x41d2323e5b5c8318e2b911258b1556a31466a8a35883f85b5192b3d0b99ec156a0ab9ec649e89f2ae325b66acc19eb50a72ad12839cd2a414254fe50cfd1fe0ab50b123556cd59cac808c3406b62d45a956c30b631556a3988d52d4c5405199185bb54c50e651861c6516b56793119ab70b544992fd19a0c6a322daa354a31539ea76fd5ac656721)
(k 7 11 0x1197ca42232f955cec5891f1fc319945b5c8649aa6333c27cfe424d567cd5664d4c518b0119f199092518b074644252d839fc21d664b4794fc7df32311533c8c95a8b2028cc8e420955c95b1d0b12acee45a4622e87191725698a18a7991c1c5c89e4fc7df34b))))
(br 99
(br 145
(k 7 9 0xaf2542be0ab515ecd0af66b54a696657ac4999aa569662967f579bc464c557cde315275783cd2e3eab15a0ff055c81f52db1ae59a0ff272723165b635883e92aab24e40632b10ea82ae425556465622934d56b54f29f)
(k 6 10 0xf2b9132a68f333126297538f8cd0c53c99a7199aac5893e2c6b14982e4ea9f99cbc2d50620d62166999bc3cc7caf558953143f8deb906711a8c98a798f95f3f82cd6392a335f37ac5273b))
(br 124
(br 153
(k 6 11 0x13ec90de4fb141172f4995622d0e1e4fd4fab4438ab4aae47e95a1dc4f27d621fc4fbf57247c13d0f2f33c7ea7d8aa325e0b1354c527cbd0e13d6e67aec23262ac50e1fab94f898a456e25d56cd)
(k 7 10 0x25ab33f92d4fc8c31492bf59e146cfab831ac4cd13ea30de4f8c76391abc4392667a5617caf0ff5791aec4659e46566232910de4f9fc27d92799188724c08d59c9572cf19f2b11a4c87f43c8d7625e8fa1c8faac9298acf1564fc8d474b))
(br 134
(br 90
(k 6 8 0x2bc59c7c518a393a66cf0b38f851d2c45ccc51917279789d2649511aa3679446185d916b730c51b3e676f)
(br 98
(k 5 8 0x9327cab13eb907f18ea691abc97926bb084b0c8da7d22156955c891c244fc6d9224cab33cf2a3)
(br 100
(k 6 8 0x266cf09f5c89f5896e7f25e30c9f8d8ad2ac2acf29f93a5c0eb1b1369d9a87f0c69f33e4e09f569e51aa308d11aa34f96628cb39d88da973549e46af)
(k 7 12 0x166b727e96af89f4184153e79919fc91887978be21d233f857cf27f15a634fa8c8d9192dc7916f0997aec5b95625428d567d9d8632650991abc458fe13f27418b712648d1b4cd3e7f3c897c543fc14954b89f33c2ce3e910cf2ce7618e467f5788ccbc4e92a4d51acf5d88f93e7113e0758da7caf5598c54d234f9fd46b9))))
(br 89
(k 7 10 0x8d3259ea30fd67abc578b524ab967aec1fd1952d5e27c23592cf5184aabeb108d5a9aacf5dc8c0933fd7c32546cf2be961fc9f09f25a8d64b3cbb0c96795e1aacf5dd2e4623e872aca3a7c6aac252e62324b92467acf30e373511f07f5ab3e361054696a6ab3d772b)
(k 7 12 0x6496225b575ca8caf0975c8b97eccc08a648678ff5791abc19f579195723e678fb5351d56a3319fa08962972a361c6c11b33aac4cd56978f827aee5e2d45aaed9e2c491ae4cd22c4cd8a4ccfd568829e49aa0afd5ca5d3f2b)))))))
(br 141
(br 89
(br 123
(br 127
(k 6 10 0xc949468c6424a548a78ccf642958a914750e4a53c645aa666aa112a3364a5ccb45048293d4d533534b9414d5571f)
(br 103
(k 7 10 0xa922483a22951433111d445530d0999b91138c642250a254712166acd054a152a12a9aa166286b2423a8d4650d4cae45193224aa3146995092513a7b05f9aa4a9957851d44a9d0c4c9933513546aa50ad1)
(k 7 11 0xc91368cb4492c3c9aa3220a98a1b356489914786c65722b2851374955e41e5b4d1079aa6496935a9a470568a7c42a3e5490f09583a3e87cd45393543ce3196688ca6572ab09f2330f9a9a227c9488ca166b0f509079685a8a9a7c3622c3)))
(br 127
(br 80
(br 102
(k 6 8 0x28c853544d572711724d61228e528d17294bf429dfa388b10f64396335518ab27d1f10e4f556a74288747c9d95ca6a9c4d54645b3dab19)
(k 7 12 0x1aa5ccd496a4a8c8bb9aac43542dc995c9aa952c67e43c54ad4fd958d11461749f7eae410ea367932b5152494a78cb566b3d084cf56a176990992357648ca5a24b53f4ac1763fa44b5b0cd57305202346522d49a9fabb4c8b524ad5548cf1762d59e5f0ae67977251ab0114658a9e3321))
(br 143
(k 6 9 0xa92d4cd1724e9534a53b549fc58a426693d2522de0b411a25c86366cd4254b99aa433bb996c68871464d166aac4f5fa264fd41451933355c8429ab21415a22e519085112d59ebf59a97)
(br 150
(k 6 9 0x1532527a951195dac44a8389213eaa64a80b2416e91051c1d2ac992a02485018cb3492a623f656414cd0ef0714666c666ab9)
(br 157
(k 7 10 0x3446a963191a2988cd8c9c42a5a266c946a921415a212f394a425ea66a9631966c0411b359e86791467a359a34535828a31fd62b9176232d54b8bb22c809729d26a87a8c82242cf1726892ab72629e9218cb54b614725068a64d59acf41be4a2d4d58cc855269242354b18c8c9334b19284db24cd3460219254c9454c042c59b19a38669a26496ca935848552d1048c9552c93f864953252429ec059e85)
(k 5 7 0xcd24a8c8a99e99b3f1aa589a24659b3501a5a2a9928b727aa9809471ae3321)))))
(br 131
(br 92
(k 7 10 0xbb33c10f0f5d8fe10f45c359e6913e4ac8ac5cfe2566967cb4a9a2e1bc4ba7e8e5d89da2f153f92d11a254fe54cac1c8bbac8cd389333567a844c87f4f89a9ed9eaf152585599a9592a61a21c991fb054f9051527f28d6e4ec9ec1487cd59e334a999ab50a9cd4a148952670fd26a5d571f)
(br 74
(k 7 11 0xfd2ac9f2dd0d0fd968fd57c5c4e59e588bb6a9174d49ac24156fd3567aaaca59a28c33d466964904429421291aa9719d56cd8f91f19a6a992851322d652a167cac3f9764ec37848cecfe8521a1fd6e55c7d924d5294f44293d4b53b34b249292b9eb559ea9)
(k 7 15 0x17667ad45d85d9dccf5489ac359359034c359e13b9ac35922946947c4f99e8568a8c64861a5da30511f26acf98a322dcab68b34142d5548a903f59e5590ea93e922c99e8b733c57a623495a3450ac951848b260a0faa9142bb588fd19e4fa444ed9e57de52b66c9442855c7c9f66a0a4145796a4bd1c8faac6695250adc334872dca922cee7e08966b3caf0cd6794257a462f01)))
(br 103
(br 102
(k 6 10 0x1292e47e96e34842cd51a284896a885356573d091192952e4a19e93695c9446942489294e5129e9394f4579ed370109188a6a4d4af286a63567719)
(br 106
(k 6 9 0x4950108b5493a4cb449dc64464acaa54226419e32a12a6768720226aa12267a4d6322bca126b1f2033b68a8c214a99e845aa65695)
(k 7 12 0x5385198ca95088d3f4a92a72b4acf4849124c8a354c34909294e51248d3b9ec04284b2ced0e54c34ced47190acc453b5a9352773d0fd9ea575947495c452a26a4f6a71f4460ab90a90919aa8e3e25448a3b2527b0142842c1486a02a357b2447d3b5287b26ac3428af82892a849ea6aaf135a9c7c1ecbe80ced46d1)))
(br 139
(k 5 7 0x253010995d94e324bb29cc6af0b13f97635458a46033b17311)
(k 7 13 0x285110a917c6725c549354bae46a90acd1f92916a3f52e54cf4215534119a2c5523370b3537c7c4a54288855cf492839b35574112a5186aa259b298fadc10e53aa64a16282a9d4220ab929e22c323e4650d23254c7c26d3d809727f0ee1ab214d63286aed0e4050d0a9869fc33c7d6f3b17221cd1538a15d93d1a29ea9c4da7a68aee0232457a9c1529957aee1b23))))))
(br 97
(br 136
(k 6 10 0x1e4872c462842d345ca946296d5093d4490acf54cac0a92e4c697294fe0b982a5e5e25c4da953e2a4b52e59f0d)
(br 150
(k 6 8 0x465424858a648414ada8e0f355ca7c18a5c99f358391918a33e4b211565ccadfea920a2e50541deed1)
(br 80
(k 7 12 0x6aa6cfd314879ff19232629721d50526a82c1c9abdd6a9f13d3fcf7678cf0cf51bfcf78c87f85f67a8cf78389193d67c3c80a4aff908b94945392e33d0f0f10f079f84fcf4cf0bdcbc87a6976214d567c3e5621e2adfe6790f156ff33e33350cf4961e12e3559f197fa0321b2aa44a5762ee32242a9242bb92892aec9fa46a712e4950a51b3e1e24acf0cf5197705838318ee9b29c9ba7deed1)
(k 7 11 0x24aff1256490762cd43152f2b20e568242cf87cad8a1ff4705f9abdc87a9e3248c58946ab0fa569365399f0f146588ab26e42ff242f792aa433e1e136a92e84f90f4d94e9d24a83a1ea93c90f5189b27c87a8c4daa5ee28e0ad1))))
(br 81
(br 139
(br 131
(k 7 11 0x2622a61a928d2cf1014083ec9552b10812a5fe344fe344c5678b531454b24d28d0b724acfa98c546962a10c933d8a5c895324325614ab145596ed14682b248b250a34b145655b2b76134ae53e2e4c52a5632d21a4a9a24b5354f93518a9f2045a98a9516e62b459e102b125a9aa7c192c54f91acf9192927cb105f67a3556af)
(k 6 12 0x1ab3b15653e4629f239685cd0e1f2514d97a6219f395785c9a3394752529e9c92f2c4d544d3531062c84ff6a92558c8c5a8ff3252a2d5024951d549a2cf9dc045b5129199e294adb3d5f0d))
(br 134
(br 135
(k 6 11 0x8ccbc9183b916c5116b99da1c1a26488fd058a57a98a9316b6ab0314b99da5e8b1012e6e677a692fad84a8691dd733b83adc26c9e85ad666b1f214648c54a9a2afa993516a62cbc5a86962ced16cf)
(k 7 14 0x10e5b9a45ab3c11e872b29f62855952c52d59e850a9629721dd561a48513d4d5415c98a3490b534f8a993f4b2ad6e4ec629924faad9f1f063234c5558c51fc192ab9ac7c3f91a628c555d1d234f8ab23e55d1d3b5b84a8faab48d9eaf07725e8b439110ef3b47c5cabd56048a5c71ac8ab54b1458a3eb94f8448a94aad4c90c94a9165653e4446954b159ef7))
(br 104
(br 131
(k 7 10 0x1423b95eab1925d8c5578bb3251acf0cf2ad8a5843bd6d1f5c923172ab3255e9f15e1430f0ae134772fc7c319fa62abd562629285caae6b1f2729aabd3e43ca125292abc25295aa8baaad4b92c7d6e0d2428ab50b148f90a50adc94a7217e6a4a52a92abd9f53)
(k 6 9 0x11913592c8c9195e9d8316835b8faac1de024943bc7d4ab726a25eaf4ed1627a92a14a124aaf2529d89529e7a10a3eaa66b1fa9b3c8790f2be46142bb24aaf6788fc153ef7))
(br 144
(k 7 12 0x24b05038d0d561923fcf464a6d9e4956e112ab2a6cf629194052f48c4f489466a614ac53baacb714380a4a3551d1428fd4e7a47c48a8632cf54855b1429489808c58cadc4ee022bc5a98b3b8cb3d170f04aa656a648ab27c793258a09fa7adc5aaa427c529dd52c580827acf50c3c2a69eab928bb0915887752b14cf13b5aa2c668ab2158a9f8c855adc94956c50a993ec564cc45b98a12f5354b3e3eff)
(k 7 10 0x2470f0b19dc1c172648ef078f91947c2b8a9c7c5ca84bf0787aac83a3210eb120e92962ab62972ff192143195a826e4a8cc3c8fa32ff1570762b3c62a6292a3224a8ca3ec505b8a8ab16e3eb97f8579122bd2acd056cc6ab4ab24224ee254c92255e2a469214a6a3244992af2fb14b0ab68f8951d4fd57ae60e9f)))))
(br 93
(br 145
(k 7 12 0x136991aa62c045a64a3560212287c950157a2243c57c046acc492a6a5865a0c69157c1d2b170b15ca222324cac433c634aae55f0d11726ca17f87726cad274a18791726602142ff8c856abe1a284589aa7715f0d26a969254b5631783aa44d887b54ee19f079684e9074a90141d22d51aa24295548cf4d9351ee9143c80c84c6995790f41ccf10f242f741e6a8296392a6542d1)
(br 153
(k 6 8 0x80a3268c3c294cf298cd14cb1839dc254a97fcb411ecd2c55609931a5c66a4258aadfe1c48094d6587a841c51733e5711)
(br 161
(k 7 10 0x2dc9594b68b3c0c6952c66a12acf4fda20b950b3e56ab12b48437b459ef70ab57c5c344f623321528284953d92552c856e202a541e7635495a545c8636aaa49aab28e93535676d167880a4aa527688b3e2f0f)
(k 7 10 0x7fb4457c34285fe8b0a17fcad1716e43c40642a14445095e2be1a68d34f63fc265fea1988a909d6890d4a972af6790d15eab33c26d524b8a91bc4ca5d42ff10126e7688890a9c485430115f0db99214f5251224a93256c36b614aad314950a9a699ea195c3cc753))))
(br 145
(k 7 11 0x24a8cbdc173575791f070c580a3321085649115a9014c49b142284cf0766887c9448c055f1719e9e9622c5fe7b8f78c862a153d2c51718b21808c52e49f1ee5898c3395f1783aa410f54b150a888a90a94790ac52e4cf57c34404d52e52e3365a5086ab3c6a98a4a8cf0f6c58289f66c1d5ed1)
(br 153
(br 123
(k 6 8 0x4951918a284776788c9c462c953f070ff62c8418a5cbfe5a8fcac6488b1dd72324b93e91f17267c4467a15530d)
(br 102
(k 5 8 0x11f143071075c91f43c96bfd2b2b16e62c8495839cb60f170978f84bc7dfe12d39916772860ed1)
(k 7 12 0x54b150110754ae43463e958689355052d54b14b912e4ad174d50ac983a544b992536762e495678c5142b921c27e55ce6a927d0ac98385acac8e84fb1447ae66a95aa450a3ed17fcf4838b91365c9112d58a9595a2e3161a3544aa028525a889aa13e33c1c8942b1552b111f6889292ab73f59221498ad442aa58b21)))
(br 161
(br 104
(k 6 8 0x2e5fa47e1e3fc8fc3c8f99e734a91f23a6ab3e42a908f508a508d39c1e3ecd23e20a7b4744ab559e45c5cc14cd1aa31a560eaf)
(k 7 11 0x11a6ab34e71f33c67c3c968678fbfc314c9224a54a8a59d8892846ab146498a8e9aa9567c84116cd67867b354288822481629724aa4a334814849180b3d5f1714a12139cfe3e314b17f8c90d543b147e88d43ae45c98a648a09aac5324e695202214672bd8ab1838fd43c7f9924ad07ac9254d442bfc3566b0739a545a98a8e8956ac859ea9))
(br 169
(br 57
(k 7 12 0x2bd110cd50a22a71354f5194955ecf15268a7a9a862a54d11595b642a99f9294f46892a54cd59f1f19e314b9274cd508869a29289d4a9ac5b4be92866cd5724ab3d5e314b918a1dd729f0b94b92266b447e99a5aa544aaa42a4b54a8b928294ad60a669c46899a9d8fc1c66854cf5312bd921526d15286c3c4c52a12a56a5ca92684bc3caf33cf3216290543c57c3572f7)
(k 7 10 0x29ccf04aa159f2b0588cf4ac355e88d6c5495e4b8952a67e14e4acf45b5524acd59f1f0414e23f4715c8fd215931f4b8d112a68a5c33d428b668d1172c911a4892acf0cd324fa628a5264916892a6b57c1c66841d0a9515f0d648a923e98a0e869c4a72562161a988c983a558a41c47caf4cc3572f7))
(k 6 9 0x9f088b164210ac52e61acf11f0c645cf59f0f18a22c8fa329f18acf908a16891f53656ff1428895f17)))))))))
(br 97
(br 131
(br 149
(br 99
(k 6 10 0x4e50f24b3f444869272b5a210a6b24d922ec0de713f4fa3f54a0de9f2cd1a935cc149297224aa4973052ad1a2ad52b1)
(br 93
(k 6 8 0x25dfa33eae9318a5c9a32d0c53c9574fe0a58a848492e978b92d59f11152a4972314568acab50e38aa6221a25cd65430f)
(br 75
(k 7 11 0xd124c5898b110a95085fa0a222bf549c58a414b527eb1868bf68d6c10ab12d5124ccfd1314250e49d095fa0ab5166b150887afd0568d249f9154468e2852d4466621e8a94a2c58b4d18a872ae7e8b387c1526b9)
(k 7 11 0x23c2ae4a5c96a2d60a9f0713689f345fa2141c50a9f5496abf0929729324aa1166215a3494e8ab27a5de229b11128556731622e4e69354c3c49442aac5484ea84935cafdfa525115a8b54142e4a97e8a4b3d6abf93855cf4215522856a2a4b99685cad622bf99810a38aa6221525ad2542cf0875c8791728754a4e1e8b))))
(br 145
(br 93
(k 6 8 0xc52e451a850d0b9314d250be43dd0550b444b65e67867c261a14254cb4f7689f2771364792f3dce23441d4e2b99694f4be22c7)
(k 7 10 0x5aa7c34552f71f233d52215a23e4d12a4ee18a689a53ea30d1519ee2c4a3639ec979aa869f233e1e55d0f33d0d3e5460679352954cd44fbe5ee4cc42a8d0521e4fbdd8e9b1054f9334b8b38781c5f254a143e8e29f09f9389f3fe66775188510ab14158e14963c3ccf10a5c9256aa7deeab))
(br 85
(k 7 11 0x2b428d7271325413fc51e4aa09ff2d2320f79aaa47bbe4c7929353e65a3e4c72a438ad47c95263ac42b62a2a4a331e4ac9a4a143fc28d726acd5521c49d2448ca4b573fdf228da2a11725a9362d485548f962892a14a7c34f94392d494c718af9434e311)
(br 93
(k 6 9 0x12d285110d554cf4285a21aa338fc8893d532f0b7a6ac47c8a368a1a436229718e7c8b9a48d1252f9508c73e6230f)
(k 7 13 0x111548a368afc438b96788cb4492be54216a8328413e9a4399e7f9dc2fd52568715a8ff4554249dac3fe4a948bf8ad6e9229444aa421ccf54a8454b144197e638aca1e6a1ef257cae44b8874a454b3d7ed19692909f7b90d5fd34cf10d5fa1e228b05f9c5154943550e4e9924652538d243b99e51cb55216a97d245f92f11868f70d57ba0d0f1fe977c838aa4ad1eeb512d97b258e9b)))))
(br 123
(br 145
(k 7 11 0x424215a3050ff3b93f191f22327d2e58e27da32515251a1282921344f929655c647cc94454fa2ce12988a91f53192d250a232d12a426d52135a259d0c26cbb688a37c9532550ab431e121f22ad52a192b541573f5498e0c54faadf231ca9152ab18f2f051aa5569f33e3311)
(k 6 10 0x1369cc64a4c345261a22cc787c943e6323e50f9292f5261aad24a87a12d5156156a563851b15f20ab26d9e2ae7ea914ac71164d90e4f99e55be64a0e2ab4bc5f8b567a8e1b11))
(br 127
(br 149
(k 6 12 0x21e7ea5c415fabb07eb457611a853f58e354294b94852e5dbf45295a2b4b1429214bdaac78c863b56121762a52642ab4314b925ea53c8935f8b382bf61f4908ea0ab97e8a925c54aec90b1dab2d)
(k 7 11 0x3e45fb443f44eafda315146315aa7e96f212425b9216ac044e98e9a8b19f8b17c8bf4be2a2fd3f31c67b44459362fd2f6898f49878ad142b733ca390c9434576136c721e20b254658e850d12a576a15681dd365d85dcbe3292aa48c85dd5e4af91254d976c7518a31ac5187928d8e9b152bb0a931cf2359465dd3449546598bb68b3dab23))
(br 149
(br 136
(k 7 14 0xc508cb3d6ab313d509622957221d8a294d531576f916a4656215c48902354a53c8e2bb10597a9d5a1fa46a1c24dfb055cb1c5587f1f90e67856b543f99ebf2c6d621ca733c849fc3c8acab50ebbab862c84bf2c41253169a2c62a44dae6616a8b3f9268710acf3389314e5da1c5091242b3e5ea9)
(k 7 13 0x8c98a1665493a87167055cbf427516598649728754ab45d9660cf38b14ad27a8954b54b68b32a526678ad3146a98a3567aa926a9ea0ad1538a992862882a9da2fd05994b254f515af8a75593da68b3344c782ab692851494bd2512fa4a4abb5691525e971498ab44b327a26ab9438935fbe5fa3e44b8cea91521c52ecf12242a7a43a9c10e8b4987c9ec97a2d9e53dcdaaa1))
(k 7 11 0x116f931c458bb9f98f2524b0d1aa9f85fcfe4a25f152946ab3c528a367c95a23f5f2a115a1f245d356e7e9159294197d24488b1928529aaab33c877c843a5f1963c446395a6a8b331c569561e536a90a733d521523ca9ccf4db464a0a32b49b548a32ec51aa5a325508a915a4db1e2323)))))
(br 93
(br 145
(br 131
(br 87
(k 6 8 0x10d34468b3c7c9a25599e7704caa61a2650f26a916892f7c98ca6831ce44d44acb5aa55d2d231709917266a34f60a94ab559eb3)
(br 80
(k 6 9 0x7b58c9d24a969c45a8812366a55aa4468c64b50f558519068d67b44a5a5a264f6212ff4b4c623c4e97d56f9019e6b4b11a7c9632d7f933275094b59f1725a84a1e7f8812646693219a5751a359eb3)
(br 136
(k 7 12 0x7187a1a2c4997c96650c43d2d5894966d3ca7ac72f639ec3352a255174356a53c4b5f286cbc959f30f5290f15743d2b2b24a17c8f43c774abe45248d4a8ff174356287117478a8895b6a132b152628c538be61eab16a254a95c8b32a4a4a55aacf)
(br 59
(k 7 11 0x1ee87589568f0b112a80b566a4d53d7c8a8aa61b0f09d688834683cd2cf76ab3c2c487a34f621e2e47d5185f43d5a4148d2d51eb143854a3c4690d2e4d13888d2c5530f558a92949511a9d344548f7254e2b52ae2a49527696d567d243e4c75c9562e47b1724aa3d622adaa34468b559f2d)
(k 7 11 0xce3c9fc2c50e8f0f943c3c5c99a31cb3588c718e6610f1705741b1e96ff1a28b8d1b284aaa4d10feb36ab3c28c7c92a548a968a650e172f9344b30b93165ec73d82352ad512ab10716387f59ae463b144a917928a888da4a7a956a8d562972a97f86aacca90d554b459f2d)))))
(br 127
(k 7 11 0x464549623e454ac5322cd1751c94137159284dc5cd12ce0226c2a5064d99c31cb34c9ec58a3c7c95220d8e59a8e32d50a931c9997846ac4f91362c62ea91524da8c999289b2a49ea6292a5484952c56acb418c98a32f9345322a4d10f768b3cb11f28b93659a8c7c92d599a29907f28df21eda25493f59ab64aa1)
(br 123
(k 7 10 0x20a8492f50ab41de1e52612d5048532a19792f33c96b5613311465c8f92a5aa5686ab3da22b4af4761e43ccf14656acc96b1c509462bd2d4cb460a4fc9fbe6232512f19e4795b255095e474b327ec711d9fbe62319)
(br 146
(k 7 10 0x3c93aa314aad09534486344a93c8235a2a32b53aa118a6aa2e264b963858c5ca1b1c58aa4aa19a23c9958d3c2e52a59ab458aa67e45c4db1c58aa4f311172569322b48f8b8d52b5523549d6884ab54991ed66af)
(k 7 11 0x2da50e7a50ca520ab1a4852d250950ab4629a2d5109588b13da7a54479425424f56d568589fc2567a559054f56d3da34a95c86a91eab62c441529957c3445cb316d9c93b42556589dca1518d114658921344f27712a598c568abdab01)))))
(br 149
(br 131
(br 73
(br 92
(k 7 11 0xff1523fb3c0ff4b4bdfa0ceff1fc8f63aaf5f1523f51e19dfe0e24ccce8d67aac31cfd979fe970d131ce255d1733cfe3e5174bdfabf0c52933511a4d55359978979f29a9c47b678f717982ce49a973a8c36770f)
(br 104
(k 5 8 0x7115a7f2727cbf447897979057fa3426491274e246833d2c49696f7548bf11a7cd2cfecf)
(k 7 11 0x47adb0d0f9b690f1fe92ad142264fa2bf3b524993e55b2508faf97e3fe666384cafc8babe7faccfe175308da167492aced092761e9507919ef72fc409f64a21ef92a55a2956d08e5597f1125288a4a9ec3d2ad50794151a2fe224bc3ca345fc44e215287414a5956879e4bf928b19e455aa4a113b8788f3fc9dadb0f468ab43cbf889c52ac5)))
(k 7 12 0x4797f170b14a942ff0acc3cf621f1117e15b491514acee1e634385cc3c2861e636789dc3c2550e21e63afccd38c441ceae87a8557430d5318a155863156a17f81167155b34669aa6367ccc10d4951a54ac67e24a5a9a57e0d16a9c4952e61e8b92d285fe3e48d11a335f2710715092a285a22556a2af0f5c9ec68a4a55d0f4ab559eb3))
(br 127
(k 7 11 0x87a64d502649d8c9edaab30de4cd7e47859ae5fa3145288f54967250f93983398e6659a55ab2d0634c90f0f67c9cd332424865a56ace4a43c7c9cc2e65b3310543cf6b37ea84569aa49487b54fd3d8344cd36a6687c9499a1ed51f2fd4787ea544a952b90b98c895232b987cec27f738c9539095387d265e93)
(br 123
(k 6 11 0x97a1e344b92a59e9325e67887cbd422e467c9526990ab5082c4f99dc3c1514ac3d1a4d9258c91554cbd26ad12649449952d167a1218a6898c92a4e1ed5)
(br 136
(br 103
(k 4 5 0x49cbcf90b35c96a7b0e25492ad5)
(br 73
(k 7 14 0xad464c519a2b563490f96299a0a5309527ca2a1ecdb511f25558a542c98e235622cc59a5672554792eae42c5423e4a922d5a2c52a2947f14a8aa0a8d2a573590c7314d55f8554a8afd0c7b458529f2cd12ad53cdb44b8aaa54c57c96709)
(k 6 10 0xfd464f92134322a254c52b5f22b43da543dae5661f30997a1c999515986a951424b156be44d962a5212b331c5ca694a2c62a544b127b097c8255aa7c9635f998458c73dd349090938be6a6ab)))
(br 73
(k 7 9 0x8692a5ca4a990a50e2f96288aa0b1720a29515979f33b5cbf42769223445c64a95c8f91667cc5eda1f32f848909c4a50e2f9292184552752ab10a5868fd82a2a16237c55f2b99dab433eda17c15a4eafccd8c9c42958a9ea5676d5)
(k 7 9 0x55bf42cc31a962e09d294f929d4d56ad15a255aa34915156f91aacf15a8a8d52a2ad7c98e863f443899274953db55673b15616a1ece65650931cbd321c48d16622d4b172a6294a4be686ab56822d4b170f67caadfaa1))))))
(br 131
(br 136
(k 7 11 0x38aac6aa1cb7092a1d2ab113d49484d245a97f6143cbc5265e1c556c70929c65e1072f18a4950687ced0e5b843ced563344ab559ef90529e562678875f8870b5314934bd8e5f0d0a5588cf4bd6a6a95933d56534256c3151626adb57f17)
(br 73
(k 7 13 0x21f2f3fccf1fe9789558cfc8797e2b8a90e3355265e455fec706a97e764ed35678cfa58ff33cb95f8832fe5e23cbf1aacf1232f8c8bf3fccf26a9fcbe2ad111e9f93f9d88397898b44b9679fe23c5c9aacf8c89dc661ef919e2fd0f33c465633f9d96318aa4c265f0d1a262838a541c59f4b468a525a7fa54c57c85ca0e5e1fe419fc8f58856cbc56ac57f17)
(br 80
(k 6 10 0xcf15625f4d5b9152cf254d59ed116225cc63fd564b56e13b2512ab967be48aa6a988a516e529f258d545899f3511a58c56921f258d1c7ccc65b17)
(br 59
(k 6 10 0x25e27f3b41856cee1e8713b978d12c4a94b42c67f3b4193b87adc3e4b19d919878b10b196a12a347aac4a88d294a92ad720714abe59a156a910655a75a2cf)
(k 7 11 0x16e67a2c20d0e162835bcfc9a94610e67d9d3f10f3554b443564a8c8a93550e67be4c7087978fe7f91e679194d57e555154d4688992957267d345a94a3459e711625a8b533a1d07171f2688c7152d10832e632f99d85cb1cf97f8f913254b456e2e44c952d1678952e4588cf6885898ccf21d728313258863528d567afe2f2d)))))
(br 127
(k 6 9 0x7e9aad11a31545c7e92d6ac84295524851725ac751854a956e14b1724dab0106d29454b3cf9b2867b444ebe542126a916e528d167d261e31cd108397be47c8a354c862b25)
(k 7 12 0xfd35632454a592aacb724a86b3c31d173e6324952f86a4c22e3459e9d19f09518f90cf38a2c68a75fa495154bc8a94b1756854a1aa519a68b3cf94556f4905aa64a4ab63e526ad978cf3e6721164ebe5fa0e2530f24593a8356c63ab6936a86ab4452c5e020a516e9d58ce4629658ccbe1b3b071639f229eb6a1c712db1727e38b1c53d0e294d538be63311)))))
(br 89
(br 145
(br 123
(br 131
(k 7 11 0x2453ed10a9a48a968b3c4c99218e66c3caf2694a20a92c3da27b1251924e943493d89ad5c3892a7b8f8d15452d4f92d2845493e46a159f2b0af0fe8727d9a1c59e9b2ae2a69618c648a49c59a5cdb61e3353e214214a1a999d9eab)
(k 7 10 0xc92e4d126c8c9926884da1c4656268884ad4a32bd927ba1ab487a0a4acaf31d724143dc3da2149469ecab0af3d93ed1568b920a33d36d151c943d99e13e3db34cf4d93d27aa4a6ca909b66953254655711))
(br 135
(br 103
(k 6 7 0x3342564a990675589b348af46c1c4748d9d84055ec909d92b4536a3256334a3808a368850912cd28c4aaa67ad5)
(k 7 13 0xaf425473919a4d94b4f5053d95707082a34a95cc44668959eb545a8b94a8af42484a1d461368706783aacd566984828ab66a7428d63338992b455c1c639eca3468cd4d84fd572554ac4959a21ed460f72b19a46aae220df2b1fe7b1124a942334e246aadaaa70ad1019db54b6294c94d851a942960e50e22cd12a569095190528cad57b244aa4a27b3b80b54f67f))
(k 7 12 0x20a155624fd0956957242669edaac712533eae19e9d9da8c6699e0649adf2ff21a46b3e7628c9db3447ccf4dd8d5e0b19c8b196c7c0cdab9eef67f6387b096a94d143c7c68a7c2d4c92a48d268851a54a68b3c1ecfe25a990fcab8fb1c295053d87b8f8a5344d61ab494d46aaa4d11192a4d6a567abe9707)))
(br 123
(k 6 9 0x3fd2d28e4945fa1f437fab452e3e5245c8e36d8793e2a425cb5a8a7e8e0e2d1071495a25caa420a85a49514d64acd12a2e54209a8525271a4ad59f07)
(br 135
(br 103
(k 6 8 0x5a9f22d4f7110f938909274f61a466be47b33838888c15724aad5170712517ed108b5f99b194e8a110245c656a2049322c345168725552d5)
(br 127
(k 5 6 0x1aaa1192569fc335fa5688b6aa4c335fa2854e31c9d8557eb35267b)
(br 139
(k 5 7 0x66963110cd49c645888d7e8b1568a120a5899b1153866c44335f2fd2b52743)
(k 7 11 0xc710c6722c3d9167f13a41d8e434953f445ab592464508e24abf59a08d82c1c19d9a2360afd5c838b34ad254669533d0e22748b5f87166c65aa9308553856a0eb119ad54989eb547c9626a99c9d8f8b52342959af9354a1a0e26ca933ac622222a712e458cd2e45c974ce932226a9faa58d53f53a8487ecf535b1c7ea63f49f8baac6b1338fd41d3b1f0ad6491912afd6689919afd5c85f1c4956aa4e76ab))))
(k 7 11 0x2b48ca3afd0fd66a42d511d7e9aa972429693f27e8547d5a4751f4b49fd0c45a7e96a3e7b7e846a7f430b1334bf8ca127b6ab1c5f926559fe354932acff11a414bf33692711626a93e7f956951fab94b8b1c7c829626f116bf0b18f8934b4de2152d132429a258a4d7f171aa58824a6b42916935f8a92342b4675f99a7113f52cae52cce958faac2e65a06f2fec6939292d8fbfd8f07))))
(br 131
(br 99
(k 7 12 0x18b0f20a51d5c354fa4495a6292a38c9c0e35142692149a8c3d0a27e5a5710a4f9492a2850cd38c461e3e4b11623c8cd96a15ff33092ac6ae1065a95a68a34a9a58cd0f28296d66a6c4952da5aa5922ea246cab6a6279079426eaa3131a5a5b051492cb393ca122365acd38c7c4a8e2254c90f63b9c63e07738db52512b49878494f2314d598a153e046952b13ec951924a4ab155ef7)
(br 87
(k 7 10 0xd10d166972630f9669728d2a47c86b9aa1e5a8f927cd1079a0a5546c51623dd3e8b854ae4c586862c14a30ea62b35a34d21a4a99a68a748b87d2d487a9735315278687d224b90d62e5ee3c946c57c893c14c56890f24a68a4552c9)
(br 81
(k 7 13 0x25a630f30d25ad10674b697170c50c684b251e424cf86818d1ec91fe18d1ec57c88f8b84a9521ee5738b2438838d5d1ec54fa14315f26894b8ba841f2588f28493596ccc8795c3ca1296c7c3a94af75c8750f2952147b8821d4b55c856be50d849c484aa59245cd10b95894b2830f55e3e7915743eeaa5c244f89f7cbdd8a77)
(k 7 11 0x3c89168a7c4294213b1f42656424588c5354f22c612a919e68a74ee3342e59af917258aa466b44cf0f0de3453e334d127cd6434d12822766a3e4d19cc7e1e192854b45c92d64cf48698a254c55cac412a38a15f268b3666970cd369225a864db4429aac5878436783696ac516a142cd19ac931cd53e2da84b144258a4952d5ccad520a54b952b90714295154d2e2148f16d9a9c552c511e0c6854fb25f2f7))))
(br 123
(k 7 10 0x4ab24b923ec518f1918a4c51f4658ead10f668cd2e451b153e315f215e51ae487b15521f4710e2cd0ee8c98aa311a62ab58f251722b58e5483ebe41c6829eaa58a3146295ac717262be64a2e45299a4f58af92669ca7ec78cc44325f2549092b58e1f3111397c8a99fc258a15262c3c568abaa43cb1d8b09958c512b64a545698af90ee3163ec798854b148a8ad88b1e4ad5)
(br 135
(br 136
(k 6 9 0x6695a62b1c2a5726689fcf58af90b16399a2a5722a4c712a569aa7325c2552e54a3d8b2b12a334952b4c563862ac55325)
(k 7 12 0x31cc54f4628c557b44638c568c7c0cec73150a8f8a70a37c9a25251d4258f1fa1ab4275460f254b1467b250a2a4335363b9a2c714363ab41dcad63879275a2a38f862a5451b445caa5420b9314ef0d18a9531c58aa44c8c551b455f250cf9d94331c3155ed180868abe4a26a92884a8d8ac718af924a9eaa494a829c95d9eb463ed5))
(k 6 8 0x2333f19a588851629281c4f34ba1c7d5ac714b7c94b4258e17263c0431d1a9ac7c63c66724cd1719262be4298ee6295a99b1e4aa3))))))))))))
(br 102
(br 121
(br 104
(br 123
(br 130
(k 6 9 0x9f26c85a7e9313731e622567b94a944dcf65293746d3649488cdc9b9ff494faf42d8fe4dd1b4d8932228363ac44488fbfcc7a483da9652b30975989129288a350b11f98bf53eb9)
(k 7 11 0x27c9b0b6428c788acc26c5993ea916259cb6229704fcdc524b63f90b46d37255884dc9491852a7e6f115e824a94fd12d9ba37111fe94a372559a8431cf6948a524cb3094acd26528fd4f96c7f81674b529fe527b8985cc96160f73f09f35a1627d37331529ba5263cb622bf))
(br 141
(br 85
(k 7 12 0x53c2a6029f162264a91ff2962a84495fa0db019c9053f572bd08d2471d0af4111aa511b0512a469392fb167e48ca541454b151e2167b25c9f8f6c54153f112462ce9e18e792a444646994f846ca5397fbd45993e252a6c0448852a66430b968995649fca60a266972ce831f)
(k 7 12 0x7aaa547010a3478b34fc44528a55b8b91125e9115ca2d3e2c536518a52e45ca35670510b588bd458bd26e4dd2333ac53611282a46b1519134dd594a4a959a844584caf4b14d82245f1ee5a4fe2227e5f7aac5461123fd4a8b28d6efb088a7d725987eacc4ca7d7a1014b67254a941533f272ef80d548093788bd44cc156297))
(br 147
(k 7 12 0x4b882af50b41842d1150a0abd45cdc8892eb908f45a525c852a2cb97dadc2de521062d91705126fb5ca8c4452e7d89f24d7220e4ae229709927d062e5270512d0fc5751bed62c71074751e4742f9373695e7e1330b41d3e414a541ca09415bca44468227e0ab95188e91a4f90549ae47a89982ac52e12b8897ca0a3a859bc256227aa7d8eab)
(br 126
(k 7 12 0x2fc1deb77d9562cc26ebd222b94fc14fb049bfe3a24c9f89aae7e8b04467f1323a88beca58889ee7ebf5c91f0b91b49f899058fcfd56a304993f373fd7e0e68fa2688cdcff5e844cf2bd559130ca4ac75112622633f8f895a633f88c15729722e22e85a4d113ed055c95259885a2e9315758e6e12b2b9fc4556c7)
(k 7 10 0x9b3ec948a54eafc3ed6e2856616e54cfd568b0bd2c4e69491f1624fbd5134e8a92f4bf2cdfe2a5569707da657e0f69a9ea82afe520a55faa44167eb755a8c8884b55301444499670b5f87abfc4ad531109996c2d56294b12227aaadf61de85a94b12165190b5588358a660ac7)))))
(br 100
(br 144
(br 128
(br 106
(k 5 7 0x77a6c4dad49f8978faac50afc4b8ef3d8ef91abc4f53628c9b5885b11657d7d423bcbf26d2ab3)
(k 7 13 0xb74bc8d9ed0b15224e2de7eab12e2dd46ff0fd3bcb79e9124dc6cc742d942e859a045792e51a25fa2cc24e7b42e7a951658d8b77f98e892369b42ad42744e994589f49fa26c21a48d93a7b1de63ac69a0c69f9947f93a8916e85afc9b42c1431d1b27eff5984a9371b67885cb44a93a411468313a8dabcf725))
(br 146
(k 7 10 0x772f67eab2263ed059fabc8d882a16936395eb319e5196e1415bbfe7e0ff4fd5659a2cb2a8e26950fe20a7fb3c17e7eab27a276ff3b90595acd162acd51fa54bfd4628c9b33cb38d83dcfcab3543dc6d5ea1)
(k 7 11 0x2ac7f8ab3fdfb151fe4d87d9edfa2bddf051fe2be26d508acfdf60ff51add27356269507eabd0b3a82de262c4af77c6c51bfd0a0ef8dbf51342c51bfd6a0ab458ff2c50b59a1446cff42c5191657c4d66d55091b16628c8b1171b5bbfc2fcb52ad2e46c5195d663bcf70923689c2d2b3d1059ba362c459c2d8e4dcc746c9aa5e46ecb0915626d66d523689c2d2a44cab2273713677a171b3554331)))
(br 128
(br 141
(k 7 11 0xff53c2ac5a98e7b156fd2dd7a3d4b715e50912fd598f554cfc51822e7a655786d2bc9191228c85aacda6527aff7a89b495315ec5c5a9525b8574fd5e2c44b49d2babcf618e7b10a7a952225428b2bc7a9314b5121b67a975984957a57bf45065a9ead425ab52f4af44857a353d4bccd36ef)
(k 7 10 0x48c988a32d65a2ae473f3bc1ea6d998d5948998d55190b2c58ef52f6631727e4ce2e8f81434b8bb56520ab8fcfe4afd282246ab07b505573f5e85595e2adea652f62e1729727e91abdde07b84cfc216931ed6255cc43ed463d9572341d8f27))
(br 152
(br 99
(k 6 11 0x12a38c2424c574a8d50a23dd3d3f2fce22649585aac46dea1aa51a2484a36f5469071267ac24a58f546c2d2ab312624d1242d1509b906d540c251b7aac4257091df0b49884bbc3dc2d7ab9)
(k 7 11 0xf74244b97eb925233d16b70f72b9273d9096a93385aac7d8b72ad1642c51916d59987da8c1427aa2daaab93855a845586d5bbd63717212588953d47a9371b5bbbc9f9564fe521729728daa2849fa5c5c8f56aa8e124a446a16b92adee10b5090b3bdea6d8dacc8a83fc267e1172bc250b998b725c45cdc2b8f685a6eab9387a9329116623d0b559b47796e85cce36bd))
(br 132
(br 122
(k 7 10 0x1231ab07236bd2468dacc1aab33d916146a92ce373f12e11ea92866e1fc973888b25c7f4acac4d8b1205461b66e28c518fea14a91541c559b4e3170c215654cdc2ae4e8326ea0a550220d6245cab12eb512e83895a5f518aaa447a0e3d92eb138b1c9b8b3286520f72763858a5c589ec2d4b19eace36ef)
(k 7 9 0x5984b8feb35ea048a96641e6a8b84b8feb317e3fa56562528dacdde4d42271b59a1442d7e42d66256b33fa567aa115711e5fb1e561668b31c9777840c5d0712e5991b27b273dbbd5e3f53545c33d163f52f2b12a828b3a08774ae6aef508990ef4d4f625e168127a9aa842cc9777d057ab9))
(br 148
(k 7 11 0x236fd59ad4d508dacca0abdfb2504d566f740896c1cd549522951fa7b91325715498f746e3e1fab331cef57ae4166ef09159c163615146a0495a45418abd47ba360fd57a34d58b895c549f9fa8dc9497bd48a92e83b555225c2ea4aaf24aa335495a6b1b26af724a4962a829aafd59855cfd8dacc7eabddea1)
(br 160
(k 6 9 0x17a7798e7b18e85ace37250a5a4e9fa86261669fa86362aca12162f4af8dace4afd2267d8ff1fe5e9671f17a2558efba48b317f3f31e4a08b9fbfcbd24e4cd27a4b1deb15)
(br 122
(k 6 10 0x63c1c63c2c25e56638ff598a99f90b7793f2ccae16651a45131b2361533f7f85191ea9171469f6810a99fa458f15)
(k 7 10 0x7fa549392b8d8448af59c5dfa2bc57b1c2cd631f0af63a930712618e932aabda884bacc49b1d632b8aae42bdfa2f58e216ab2cd2a10b45d26af0f649daaa35c8a90f685af417a578dacc9697a42ec2952768f90b5eae52216628d9f1b2564dc54518ab63c1c838c759c2ce220ec72cd4915e7783dced8e59a042cd0738aa56325))))))))
(br 128
(br 144
(br 84
(k 7 10 0xc77d9563f57ea5494f514a2cd5631cbd0a527d1263bfd7e19e55a544f87158bd52f2d09b1febf929eaa102947fac4e32d2d88127d422fc5292e8da6c46d3633d1663a257a2ca4fce452497589c5eab5)
(br 68
(br 130
(k 5 8 0xf67d9173f0b32bcf72915e5b97a4fa745196a5896eff2171b)
(k 7 12 0x4d93ebd1eab109f5790b5e9632d09bbbd6222d1b2bd4a162857aa84498511956e23625d8eb1136bd0bd5796e95b2845af428c8b32adcaf0af32b1d4afb0a2328ff31eca13a7fa8caf216c752afc778cf4588b3985b99e8b1cc7e96e579482bd36bd2b62c546ef19e8b1de5b96226cb75e9cc5888b5b8b726d7a578d852962ef7f825ca3b6ce442e7afd408b111d42d16216af3da958eb5))
(k 7 12 0x123558b77d8b70ff46cee4d9eab38291f32c27cc627e7ef55ace48296e559272dc9b3f4d55aca49e8ca7a8ef4da5a1c49b558329372518ea57d87d09dae73f4199457a367726c639564b93f31cab3b9ea4dd260a09727cb28314a9b5aac45f9567f87f1668b09b91abdaa0af7dc6cd517f370ef7f8b32bc3dafdab49348ff1665e97e9509f7e9364f6365453d7fad49fbd61216afd17e4596677b5652a1)))
(br 119
(br 141
(k 7 11 0x16254a8cada66af099ce57a4cd5e2f4b12a5ea1229994663aa65a97116598a91eb094d8a324aa92bb2991867966a996a84aa884936972cc2f61289a084fae45e90b099e852ee23fcbdb08b3a0aa65a224579473f152408bd44acc97a765eb3c358af3d54656d37239cad429ea533d52162a326d4215d5e2bc54a6d7afb)
(k 7 12 0x9bc752516a5251d7db5452d3e974c48ecfc5c96acf18e2bcf610a9c94a6aabc9727d964a45c8a16abed47231664d89ec5c24e99a2d3f9bc756a2671d7dbf45e8a34ccc7549293fc449362c4bd7acdd424fc4492f3345c67c9d6b09))
(br 139
(br 141
(k 6 10 0xaf2f4f51624f9ea27d7a2e444bd444af56a2acb313a9b222fd50cdc0a958a3c9f888b12ccc513ea97a847ac49f5e8c52a4ada66598b351a346aa669ea729b57c8c0da52a3e221129b5e84495d5efb)
(k 7 11 0x27e8b18eab1164da965989fa2c51d2d12b50c7a5857a266617ac7152ab9fafc9c9123567efb0fd1122f5eb335088918eb314655939839125b4bd59d2d6a0f59992f1eb29a5a8c41c8999abc85956c75f8509eaa313635652af31e47091129f8ab31c65a92d5272a497b3f0ab6acc5f631cbd27c7a8d57da8c27355328af9e8af7aaae4727))
(br 99
(k 7 12 0x5f9f6fd16213eb90f6b14194b4b8949ec4f97a8b5a9397d849b14712a557271f64b9555a9560af44ad5fa3ec4fad4ab628578eeab54c6c8585797aab32e463d5551f615c651dd573f16242d57310cb2ac7ba7c8e4e42cc521628cab62ac4195055eae4558f54b966a98dd740c525552ab32e4616b2f7e8a92c4fb09f6294127d52ab0f6529ea1c60e22ccb02dc754a7b44ad64f49)
(br 159
(k 7 11 0xbf2aca1ad496c4d230af5c96f1b11247c9e9131b5a850c6d1f558895fbf4918ab8d87d9ec3ed728b12e27ca12d517370914b91625caf22d6b1b0e2ab9387dae45caac88cdc559f71b7eaf43589bad5167d86d1dd07558b50bd5aa2c4b955368c55196aab8484a4d645ad4bf17eab3edfa0f551a3457bec6794659a842bca129859d04eeab0b3299294e51213f397aad636a9)
(k 5 8 0x133054a7d2e57c8c8fbf420ea955c9c9ba2628caf9189488ea85ab2f47dfab3))))))
(br 132
(br 80
(br 119
(k 7 11 0x585212573512e5996246d7b4112b9fa662ccbd4e87aace521474b32d2b7fcb45193f58d4b5252e858a5ca457929a58af22e7f618985c99e2d67e97958534f64b99e26662b993c1416331938bd1721fe4e7b116894f9362d45aa2d9e27c21906cf07ad064ebd1367aac40f6cf24ec25ccb0cac8ea52cb32ae52e25c858ae67c6d6737)
(br 149
(br 75
(k 6 12 0xa99ba7c9513e0d2711ed9eb527e7f93eb327e9993a26ca942c85a64194733fc44fd9b92f27ccf8d9febd13e59a367fac4938e2858934ccb55484fc15fab9)
(k 7 11 0xbd2d66e5ca7ca5a6eb308f27dfaab1fe2e5314f937678b52becb19f370cf40936bf3fccc4f88b082a7d16cf9b9572706d0daff559661ec9b9b48b4f88b13627e6a62c1482a6a628a95acdd9f1b2461c43da557e4e84aafe522ccbf167237f9234142d85b4fd5d3313f314b3a0a0afd558414c555cfc5b51b2313d7eacc6288b5ab3e6e2641c6471506d55b150513eb510559bf572f7))
(br 122
(k 6 7 0x5f957172a449e4228c5ea2e7e832524a52145d560b398c8e36951164fa4227d1b22e7e1fc5ea2e2f37)
(br 131
(k 6 8 0x3fe5b152d4968ff91acc2f6962f44fad5162a4c555cfc55927475235c87b948cb22dff3509f5a8ab578a5aad4626c5195eab32e6717)
(k 7 12 0x2fd1b1632104fcdd6219515558a35fc5c1fb2f4fd2e246cf519237b89f33e36b320ab08859fcfd4d49fa4f059b8958daf45ea2e2accf3b890ca431517372629aa431b4492d4bd210af1fd665e90513f4b458a98d89f2bd573fb091b4dc2369f5ac842accb1712e27e975a84fd6b373faf43fa829688d3f49f9fe6eb39e8bd24c9f42c3de6a909372e67e7b07b9f87ecd53f7b93f51aad7f13)))))
(br 92
(br 130
(k 7 10 0xa4a041fb499facca4af4ab9962233f1474959825e2693bf57a32d0b24e931233da16bf63cc45597e42d2e1eccf24e9aa16974f844a7cb312f598814fa5dfa19e35a7ccb5a83da644c9629710b3da7c2ccb65f893954a4a344ca92714ba4d8f2b252126a32be2622ac70cb24eae979580f64babd03550974ccc64eef)
(k 7 11 0xaf1aa9a8bd32e2632e0e33cc795a5c1de6a8b9351ef3748e7e29e9facd1726a4aaf66245e0e1fa1b49799a3c7ea66ff1415e99631523506229f95aac33c8941cef4084aaac22e2e4dd8e25dde99658b0a7b3f45d070ab4784bd05234f89767cae22b50f789a5612f2b45c8588d3f47195b1d2645d07579412833528298c557a41d2b42c42d8e7b45495ad622bf))
(br 88
(k 7 11 0x26d7a52c65bfc65cdddeb52364558e6a8bd3bd2182cc42626d558a320eab54844ad5de07b5a95627cab32e472b06d829573124655c1d8ec504adaaa92cc93a16c713e5993752553234b84f92f3746c2da6e419661c52ec78289b27c9708f5497a4f9df1b07b4f92ec75a849e92c745c1467d1943e9025daa8f29f1078ba3d56f5)
(br 84
(k 7 11 0x2acb5127388d589d046a8d59696b2108e90746aae462fe6f1110727ccf889072229f33d7e44d3748d0755b1490a52409564a490a534b5f844855c9ce29094d88a5e6e42c95c865a0574dafc51936b5136bd2348da7cd513e3888d27e2290aae46f5)
(br 122
(k 6 8 0x1df0513eb71114c441c860abd099a6d5e4846ac5d46bf2561b62e90aac4a561408388aba4cad178882b903291df1b2ae42b5)
(k 7 14 0xbf046cd285bbc2bdde571968190ad4519215a8958639572b3d96115e63c8490a0c5bcdd12b5156088b1d6a7b2ae56bf9f888ad488afe0e146bf2bc6595eab0712432b63961485119bad6469510b5b851a7cbd31d7e0969bc9f63aac638d531d46bf4acc428cc75f8ef31ccb1074a90763c456a28d111473122c444f69f20e13ecb98b1d56c5))))))
(br 136
(br 92
(br 99
(k 6 9 0x4dc65a5693a367bc8c49e6213ef749e0e25c9311549a7e570527ea7846ac62a7ebec4ad317e8811268d2a62abf)
(br 139
(k 4 4 0x46c93a372322a4c636fb)
(k 7 11 0xf7246a0c9c549373c8b7456833320afd1fa15646d5cb53f5eeb304153e55a464e5b8fb13f057e9234dc33e2afb2823edfa3ee36246fb8ad84505565f9f7255490548c24aa955bdc8f89722e6efd26e989239ec6d673f15216afb458bd27c27e0a9309f829f68b7e9150cf7da2e6627eab4149f8b567cdc5aa6e82a5e4e3144a95225d3eb51564b9662d53e67cdc5993e315564bc14a79474fc7b67bee372b)))
(br 80
(br 141
(k 5 10 0x8ba6d0b22ec5067cdc974f87aabc9f8ba4226c9f5ea64579176288d59ca49f99e4ddeaa9)
(k 7 12 0x48c7bccc969172b1160f6459fcfd5e88b19efb54cfc57a422be66939ee49cf7292fd3c89fc8532504fb0b346a542be66939ee2fcb1d867f253d4839071b67ec554aac95a2e4ad2e4587f16a929eaa907b4b8b30a995a7d16fd9f84992f2b196194f63d52e9f0a4a7ccf9589fa7ccf7aa2e4e2a2b30bd2a5573f7bcdc9b859cfe562cd9619e5f95f2127e579374fdeeb33d85faa448d5f1715e7bacd1b29))
(br 84
(k 7 13 0x23aab156c7256348ab8ead44ad567d87bafe6e8d167411666393f12ac77d93f49c5067ef725aa0abc9998e1673fa088f969c428e7e939ee6388acb54157a555609b9572d2199f33266f71464dcab99830aad8e4fc55b1dee952664cdee42d8e715fc942572325a85a95075592b1ee67d256a0ab9fbdd7ec509fc6c9fc852e49c57a4227e4eab46e464fc15f33558af23d3f63c549fc6df6f5)
(br 76
(br 99
(k 6 8 0x2c4ab2fc292af7d93f20eaf20e9f5592341d6a4850b262fd5fa544192341d6a12d3b97c3da7d562573f4c43dbdd7ec5)
(k 7 10 0x4de7e9507aa2d6a4b84dd2a8b55c9c7a8b52ad8a1f69693eab2d52b1b04fe5aab14657afc46d9e9f8cf48e92b54a8bf2ac1065fcfd3f0513f2b8f64fccf4591b4fad5eb210c524ef55a97e49c4a9ea62a7cb155846a629509f5596ac5246f58dc5c17f2513e9524ef59b84bbd636bd))
(k 6 9 0x17a9b85e9e5561e58f250ab11ac70b525e7f2113e6388d55c9e922f455c9d1b26e82a36c73cbd446e2e0a55b65698ce45596a7bd258ec5)))))
(br 92
(br 148
(k 7 11 0x4d53f45cc718f253bc8f828d8aab50c6d071666390711655ad495c545097e4ad572508faae56d554bdc0a950c55175f8a145e6efd0235231b9a96e12e57a352f7e8af15e51c9c5195efd778914c495a4d8f05)
(k 7 12 0x41c1469977845a457a13ebd13e9363c147dc6c9197e0ab9fc95666389facc85b1e0af70f75997a122bd0a39a9de5ed842757a42c6512f2b49b1e0a126659471715f4fccf4592ebd13349933658a151bbc25d7ac77d851a54499429f2f48589d5eb1d7f1517a2ccef195421429f22a85af485b1d7e14265bbc8aa168daf4c77d8a32565e9df2714628c975997a44d2b47d3f3f216c7046d256663bde0afd))
(br 88
(k 7 12 0xc728c9b14663936fb1fe2a67eab10b2a65a7d855cfcb3829f41fe8dbbcc71468d95e63a95157d828ddf1b0a377bfd6a4fe0a8911b44885a0a9f09b8dbbd322bc55c144fddeffa4a849f844abc51cfe2e2a454cfdfe12e5798e18e8325e7f49156319499fa660af5)
(k 7 11 0x679564b9ab2d25263956b51562fdfe63bec7f96a17e579f6ab3fe2a26d2b3fdaaa10a4a3eb3a08b3969150639ff2d4aa94cf7d89b156af15ecf14657a36b3508af23e89a16ab217614dcff14a2ccfa38b1d7f252968aa7e48e364549717f3f0998dcbdf6f5))))))))
(br 101
(br 124
(br 125
(k 7 9 0x226a316e55ccc11997a2d2d7faec4b5623fd5628701464c552b1c58902464f54c88ca6556af0af31c6a8b163d1c29a912258eff8c8af31c55899aad8e9112d4cd8eb17a8ab1352771950dfe24ddea3044ac69a88abd7315)
(br 85
(br 123
(k 6 11 0x4082da6647dfa81226919ea629522247daa8a88ad052d858951feb34adfab922663a5647c4ccfd40c4e82c51662cc579fe59d2e261fa48bfe564d448a9428b166719)
(k 7 12 0x1fa84c7c212204863ca7e9f0b1fa8f86f27e67072668fa124252d29699a7e0e3d5194848fcb50904092a6717e2e3f5094b4ee242c54fd2dfea30c591a6625b534dd1712d8fa0c90aaf2329e222794566e8ccce1631440bf51518a8cc8462a2a466434b1179e8b9a08b98ccce26af2324ccaf9b8c514b198f9094b60e41d013d4536762462a7e87196c65fec7))
(br 75
(k 7 11 0x4c4b910e4fc1c4550197bbc2cdaa2cd8e3551547d730b0fd9d915979338389f8993324dee0bd32bdcd512f4c8918ab1c7bae617190992f65e778bb2bcbd2e4b331c2e62aef3782951f63c2cef4388131cd50813150b84ae53f23)
(k 7 12 0x5197657bd44f95eb912228cc77fa1642c638a6a4496916995dbfe420a5a5bfdfa41c5b97a5895eef998979fe0ca9185a66b111e99a16245fea57b8bb2bc63c2c2457642d234a4389ab3b63bfc294a3388b32ecc72e4714888758bbc578b31febb48972fd031e8699a1c93978b90c54cb1e1606348a949912b50d0e31d32b17fbdd1b19))))
(br 92
(br 119
(br 140
(k 7 13 0x4bd3b1ef0b0a36a8a38296a3f5273d90b27c7ea4d2f4d21616e31a3c9f25ea624482b1cfd49849bed463ecb50dad599cc42f61642d263fcfb5194712f2f0975ec2e671515e31cbb10ef78589f2bc2ecf79792f143357f88785a766d8dacc3fe9625cafb185798e7b20a9f938ff2033313e43c2e3723)
(k 7 12 0x3f44551b50bfc449668aa470502262f157d91b0da12ebd99c56163edfa22e95c549192362c9c4552685bde0b3123e8b8579ec9ca7e4623afb7e8972f443ad418d4d4485ba2662fb1024792e438974fc8e37010499c501978bd266162c3153141330b27c934ba2b2b0972aab3a091d45529b08bd96995421666516237a2498a2a27d2f2b0feab98f0b8287fd841ce169725e85cc56b09))
(br 99
(br 125
(k 5 8 0x23cff2168ba2242d1711aff8ca6417d0e418874e899579192251e3fd46b1)
(k 7 12 0x2ce3f0b0c54f840531554a69f858ff2530746c8c27e0e3f4f72cd150b18acec9aa2b237f89f132455555e93f0b4b88aa6b0b0b127e2a27694a2e9d59bfc62a2e2c515a4a6b0746c6428c9f91824d1b198a89d24d66126b37b84eac47f8f637a6491a7e0e25c398de4ba6410140a5ca69f26e37897cad2e9385c14107232467b838a1a4709117197f9232bc8fa5e16b5))
(br 139
(k 7 10 0x1090b50875089f55a8e121564fa8dfb4b0b52ad46225074591557ccc858af9b883cb55628c83a6498a0e59aad6a4060a13ea315b16a51db60e672a218edaaf91844c044797731083a050e1628155a8df71b20a5a9f62d5052ac458b151bee623ee2a102af1568f27e4727)
(br 94
(k 7 11 0x1072268ac6447e26fd119839f62470b41cfe464465074fbf4a7a5e4ad354fc2d2f3316e4988344d232a7074f81ed234fc2c91c1d421154fa844fc1cfb4590b4bc0fe16932ac1fe4612731445018587f465314051189a7d2f2713e7d88723c9f508b31b4a9c1c859cd564644fbf427ea70b4bc6c2571549893232ff42d6624c466570b4b848c1c48acc85a5d56f7)
(br 89
(k 7 11 0x8fc667707048eaf195dbfc85cac52e0e2edfe85cd427d5e8f9579792b0d58c9572ee6b2383923256bb7fa170920a8ca5627cb72ae268588caedfefd1fe12e509626f20e7fa1c4b94282a7c42c8cc1e3e7faae6b1b14223289bfc8287f3f5424bd2f2b49825dfb533fd56f7)
(k 7 10 0x42c85a0f27083a2e0afd20f1b20a508ab25ca189a0f091fe112468ea36abe1622475162509b6122847fa0e918dc6448c42e2a93509235a825a73839417bc7cff55893a12a120f051093fc99c1d4255c7fa0efd82a2c41484a33338587ec6493a37110fd829330989a5d3f2b))))))
(br 88
(br 132
(br 85
(k 6 10 0xaf509b43d93d40432c64c536862a326d51a7c1b491c1e36464f57baf449d0b808839e47f9c63241dea24c1e64683a658ac713a18d0a7b87fa758eb3)
(br 80
(k 7 11 0x1370716a891139b9fe4dd1b57a7c8d883c65ee23cff5d89bc2c83a6f233fcfebd07f3fd760ff0b3fdee21c638dacc82a6e5188cd4d3746e9a0bb28e0a8cd4c7bcdd1b98851c6cff8a9533fd3746d66ef)
(k 7 12 0xa30ff5daf47f9467bacc7ba66ef15d4c533979fe3fe46c71ee2cc24c833693ac7236478a37fa24518bb5e94d28dde28d664e54d639963249cf742c519ee85a368913f231ee63a36b37a8ef10b3688f0f29991b1d8b050ff4483dd1b44a9c3dd1b44a6d7a4545788f46d363fd4689778918c6890f636831cc51262a658eb5)))
(br 144
(br 125
(k 6 9 0x112a32ec44abc4489d5daf407749aed3a8d87b57bbc4e841c664622f31233232f899274f627265164713141c50f195292d46c8babd12c7)
(k 7 10 0xab2d42155f1913b46e3227ad528428e3663ad646246528835da742ce7628c9d26646c782bbc31d1255863cc489968c715e55ce47798e999184195f0118ec5236891764c58e99828a52bc1069d9796677aec4c8af5a956c78cc2c3bc9f55e4608791af44993aef1ea959422de8310aa18cacd763d52b2acb513980c8c07141c8c4eacd762d54b19638b327a2ac9f22452976878cc8e36ff))
(br 140
(br 99
(k 7 11 0x127050a39ee46fb057d4d564fc1c8290b2269a42e620deab27c389133583862a148d10e711f64393e3ed468923e460de3fd0e8d2ad671b0ef488599651a106ef32893216525fe77a34919f68f38846c2cff0ff5195efb44c542cc456867b07982a4e5e2cc4bd4e6f21c7792f37a4e162be41acdfe23663262839e556f7)
(k 7 10 0x8d9b53345c9a906a309d3fd7621731454a993f232a7078d8b52ac95c5455c1deebd09aa35fe3fd46112469b4a3156918d846cda48cbc48aac284ab24cda4d522ff7bacc7f87b23cff5d90b57857a3c4993e9d3564e11e57c8cb310e7fa8e361949d2668aa3cb324c4196649a36266934ec2deeef))
(k 7 11 0x20a55c9d1b237171eeb310b41cf5938a13d63624e9bc5455c947d96a55bd5eebd046d24938f6839e5ea25683ce4995258ac70a12d4ab2eea61e49d246af8b90522efb1176ac8dde10791ce485ad49c94983aac4e64685a2efb63823d6b390c5828a7ce5563ec38a1662ce47da26bac7044beeb248c2f6aa2cd23aec143198a1b4af31502fb9cc5c98a7228df6136b591bbe3701))))
(br 80
(br 132
(br 94
(k 7 11 0x1378590b4b90b3bc859fcfd5987f9184d6467f3f60e952467f8ff77a628cc543fd764bd2b7b8992a6fd8c88baec3bd1e4e9572798c143dd36319de1fe4610eef0e69b8b87b92e3fcdc43c6e162a2a68d418e33532368391b59cf5feb5)
(k 7 11 0x7fa2e14699c549777aec3bcff5d882bfdeeb31231235a83fc8d772b4a83fd1651ad4bb0c6af8b842d2ebb0898b84b9ce167fad5de99082d4d1b5990507f316264ccb377cdc298c64146359c6d5e9f12320f171ef2b4a88a9b47b41d3e2167312b7fbdd66ab))
(br 140
(br 94
(k 7 11 0x3f47da0e21c9f42c932752f3307b4e91e0d28314b97c54fd7faec1f72f3bcf63bd264f957271f6779231f72f4388723d56116919672f0571766f4586347d4dfe1cc9716677a1e16194a9a0e4f5537fa2d3f1b059d05562cdfe22b434cc8aa4cb4a22b397836acd2b16649bbe162a2ab9fb0512f3dad4598ab31836a66489c4fd49a96a6f7)
(br 89
(k 6 9 0x41d0b176ff2c685bbc6a89eb5626294bb85849aedff2113e518ff5d95efd0de0de8b5285a9465741d0e25d3e21c859fe7355c6c43a164b5fe0db2f3bcff49839d4c9591b9abfd56f7)
(k 7 10 0xa3a0a31a9452a6576ff0992956a1fea55d95f1723620f1b1337ec5c6a83569a8ad1dfa106ab85c855e9f0f725c8b529272171b3dd3242c486467b0638d9aa9f5790b3fc8d89092196a0dfea513b4cd16242ff368ff8aa4d76ef)))
(k 7 10 0x3f53313f2746c9189f85897a2df7211eeb32163f50b99892c2c55c1e4e42e3613397957497baf499a4e8dc5c4a411707a9c9c94c6d7a52c7d90b44a531b0654f54a23c9f918af2f513278b89b0af52a46829a47e9ab29136296163edfa8990890a375915e5ea47292527e9298da6c8d95e46c8db556a49d1b5ea25df01)))
(br 128
(br 68
(br 94
(k 6 8 0x31c27e370524e294a78d893a9d8efb1662dcff4598e216c70ae85c6d4e07348ddf1b216c74dad4778ef43926236ef858ef1df1b09385b1d3e97)
(k 7 11 0x45cef216c720a243058d98e9f20a46cfd7d87f93afb908fb46c419f6af77adc5798e2bd1b82857c6d1a42cef4bacc7f8af1fa21daaa31fa319332b91b4756e24e632dc6f6aa2e2e204ff2723fe431b236d5598ff46c18ca53ee36b722e93836a1d19103398db55de1fe859ec871fe2ce2e859294e50245e9248d173fd0b90a958eb5))
(br 144
(k 6 11 0x11b4a477cb494a5aab14a558ab91a52b514a6296a0c732a94d2fb1067f9561572563885b1d2e0bb7f9568d8fb63a944fb169a0c755a94f5156b55983db1c7aaf431e16ab27e4719)
(k 7 12 0x16a55c9c2cd6a1198399d5627d2f1b1567d84faae1611942cdea527c5a90b4baf48f93eab216464b37fd7636c7083c666605f23df6a548e4e2532314a295239cbee37170b38b88ca4d1727e4e1f68ca944fa5c5a92eb316a2d4975ec8e36ef)))
(br 132
(br 90
(k 7 11 0x25e918a37fd8422e0f1720e9192324707628ff42d072c3238cb1c979feef10748d2a3bd177aa0445e4645ca4b1d8a45deb110ff42d132167fd6d1242d2e315193d647210aba9a2e31e4618f233d838c8c31d13176a81bd8f231771322ea1bbca1bde5e1ee48c735da548daf425e36ef2a6a19538c92a3b8979ec6d4d8b5d355544b1e1731)
(k 7 11 0x2ec3fe46c710b7aaf4918bb2f4c79885797691c853111991b1cde2dc3f98ebd41c140859c632c723285bbd763bd5e225054644151985bd57a970a32bd2a0f683abc4858a974f9072173120a6ac640f67991a0e4bb158eab))
(k 6 10 0x46c8dc5c83a1642dea216b57b84c52397a16b525e36bd21622cbb25f1b12aaf7dc84828972ad4a2baa9bdd6a4dc92c8cf725b0710b3ba0efb4a91b4b4fb1570716a55bdd8ac7)))))))
(br 125
(br 81
(br 99
(br 85
(k 7 11 0xa3c9ca1a670f2022a6321627caa5ff2d2423fe3209d9cb451987cec6293f4b49fd2632466020e31940487b15f20e29564a14344c513254a567e14ad1133a48a525e9ec513254a561e3444a8f938a64a95fc444b9a2272a188199c3c5fc9df20e2956489d9ac2aabe7fccd52f508ca749568846b1462be40af3f4291b19588d1255323d592af)
(k 7 12 0x27f15121ad91199c3c2fcaf2b8af3bd4e4fd1546ca7901344c52e67f1143c8c214891f28ca3d622e4892140559fa368958bd5922147c87168cb4628c538c447c8a74493f2fbd51a1f2a52647aa228d1924cb557e1125c95c388cabb43c5c8ca4a8a8a949642233150a592c8676404b911a43aa48088728e7b0d73b8c891a4b2162ac65a232f9044a763dcfe327cac41531599b25eaff))
(br 124
(br 127
(k 6 9 0x58c667e4653b2f4e42e519499eb152764e5eb210ab2652a264a95f933266a1a154b5b86a96ca588943e86935c8f5143a4943809dd632d)
(k 7 11 0x24c1a27acbd624390f45c578d1589355fcbd2645477254f55ba7415e87cbcf64450e43caf14d45e2a52d2b2d5b93b223171629a8b14d61f2f49ae44562e15f159f85790b070c58bce64e50c8ea5b07444243119fa2e730c5344f5afa768bce61eab101a49494b42ae62f58b8ef192858c889081349334fe224ed26b98a92d2e51912240bd51127688c061ed5))
(br 104
(br 141
(k 6 10 0x2948d0894e4ca3bd42b127e77882a421de6a9f9deb1979ec4a8a53d52246469429174491ab71724b4f55494f51d3fb08a13d48babe6a2233f13f88d1c4685f47c5d62ab)
(k 7 11 0x247150995890e2bd170a58ccbd269d1527ea6a22aa915f1913b4cd2d87890b15159fc4447862c85159f8629de1e26a8ac64c557ce56241c45553330c54c858c55533fb0aac5892f4e61e2bc8ea2e937e845d265bd2d2a1570f3f66a4c4a5cbc5b927278288745c2055eab1338885b1a42dac65a25477a2e8957adc9f9275b9272227ecfe762731d222b18ba4e2ab9))
(br 119
(k 7 10 0x5b926ff14222ea18d93f2849f943497fac41fe4e917455ab495884fd76ff1fe8dac49a9629313343962d550c6421eb74e897ac48745c44952b78d8872368bac4b76a852e5ea52dc9fac4549431b7fc045084cd3f44c4d1545d2623a98a845babc9790f5bcb6021aa7b22aa4a8e99a1c5babc28e871edaa5bcb49f91654a4e32b9)
(br 139
(k 7 11 0x2c44aadc20ec94563a58aac498a5a1cb71014c5129397907455318e84e5132758ae48ca0214958ce458c9642ff115162f52e6620a750b2452912112f554ac6422be0226252cbc4c9528d10154ac6231b0b1a4858bd5150539b45f7ac6c49cfeb998858942a98c93d4c498c7443cfd36cec448a793d26022c4b91425caa622d5)
(br 144
(k 7 11 0x4bc25ec945adc2a67e3243152a9916a6494f56ca754a1c2254f80a327aa62b797c6c509624747b2c5322844d67e87a365ba559246d3521f1d07d3167eb154aac29a895b889a2ab76485356e892849908ca267642942c94588b1267acfc192b19fc944ca5a9194a142939fcbc918f59fc6d52ff)
(k 7 12 0x7ac6c559fe6a8ff25ad587851cc6ff28eab8dc646487fa37011ea91a763fcb9354b1a38a13d54f192365c9aa3551b58c450e354232979dae425cc511ab18cbfd2640511222d50d58ccd41c4938ca021f4c518a92a2a7188ac5573f)))))))
(br 73
(br 126
(br 92
(k 7 10 0xbb0ca44abc88833cfd9e44a2c95a54b0a0244c67c56624fcf72764bd3b9fa2e32ef24a1ab3f20248b3d158c8cf454958d58ccfe22a9092a6753202a8cbe322c3158883c92f9fa5c9392f9fa2e62bd15e2247b4a88d9a94b4fe0a24e9faac77a7e8babe2ad1)
(k 7 11 0x132bb2a42259245da2af0bd2a61e2a5ee5d8894448ea328bb455e068ccddeaf4fc688cf54bdec28f15211701344c913f90a222833f80aa57a1fc8b5b911112c90815e8cf4fd524853f3bd1744c043bd174492e9f88b9de8911ea98ab455f3702a6f75ec654209b4ac453227e67a2c8aaf59222c459158babc54e32f712ea9a0250833d058a9acfd522bc57c9c628a99acfda2ab1de46552d5))
(br 106
(k 7 9 0x43c5cc448a9270e64fcb14bc3e321630f1194b88cccd9e3d5633f88aa48790f3dd6219f3349c8abdd0f5cbbc9993f0b745ccd7214e29e332f0992ae6280c2e4e172912322adeb414449389d8cc061ef9)
(br 91
(br 135
(k 7 9 0x445011932112b08958c5e2a4454b67aa413a918c8c99085cb3e022a4a9a92b988af444a2aef07929a9d2d95e13af5162c515e5e8ab31a16ba1564ea6c54d2a3fcc6850c53687f3b8c6b12a89d15eb111e4ea15def9)
(k 7 8 0xf93442e5a31713b211fe2c48baac9d90aec678f97f87ca75763fc679f29d3f8ef578689fcaf15e679fe8b11611ed129ab957bbe2b3315e465310fe57be43e55ed15c85eb24d113a55be50a172d10b98bbe4bb2bd6327))
(br 136
(br 123
(k 6 9 0x1eab1266172cf978b9142559731925e589eaa99f8a90f597a6719a9af4998a51ed158588127e8f2e65ed1)
(k 7 10 0x45d2f2860e655d0c7c8ab4cb1455aa6433f15615eaba18af978f94dc4c8cf7caad0a2be54cfd1f3315e1f28f5888b917bebe50a31457a042655e9507abe6164daf41e5ea6293f1631747aa66e0a51ed329503dac4f23d532bd14a4b91ea91019695e232af102c54287b232177197aa3d62f9a98bd2a45eac5730f))
(k 7 11 0x1331622bd5264973271533be322a6bd45cef80c3c2f4cf7796233d525cbdc43d9219ef71df0f8c8bb0ff50a2c3be169b90f4fea74307fa961667116399ee423447ca3248ae417a689b468a74b98cbdc07325d42bd8c84bac5f30f0af4085d9c47d15e4bb453a0f59f97e4fd8a970c6294e21433f4b58abb7fc865e99)))))
(br 65
(br 91
(br 87
(k 6 9 0x95192bd090a260264bbc4493952b4421f53688b111599b45de8f0f94847ca2a3accc6b548f92a4a568aac3452a3e47ca2a368fd44b4516b9)
(k 7 12 0xff07796be44c8f296b4527242688d54b4557c854cb4d1222968aaf93f877152113012e57a25aa56891d1ea88cbd211532d7cd4cce1aa5b77c3c4c9532657a7783be1e939e4559337f9ab2d7c84cbfc338f22f89136aada2bb1a225eff908d11aaef1fe3fda27c9df1511152956525250a952c049e8a580a248ab45ff21998f917a689f2ab1f25eae4839a27ca3e4e8b))
(br 106
(k 6 10 0x7abdc99a1f1922246458c45573f04c90e67a863243e023dd62ef1720b996aee1ef911546552588f7919190c92a4b18cc55fe17c7a9bc7ac3d56c7)
(br 126
(k 7 10 0x29caf1ee4b88cad4a963a5e872426890f2bd7a2f5730b0975a976579de15ec919244c057a2bd72cf19e0cf64a2e7e57850a233f0d6af548792028ca16a927e4055ec902bd4e32b95e883aa483b258e49c8f0bb31e2b0f26a17d8f3f10b8a91d42e0e3dabda2ab)
(br 131
(k 6 11 0x2855657c65111724fc588e33349c33ea70f8c8b90cf5caa70f88af42750e7f95e49c4795f332a70f55b44558ab19f5387be4579ee17caf09d58933649f2689bd564cdfec7)
(br 136
(k 7 10 0x689f2992f45c8f713f7caed1e8703154ad11365caf55e7b13246487a64b95e90f2bcb97cb3c689337c8a9152d19f8af045a658a54cfe427b8a90792e4f6bd14a42e2ad119e2948509190bd6ba11ebb33d02f987aac7b84cd528f07baa51f23438af1f22a7193dc3d56c7)
(k 6 10 0x2f4ef87c0431e2af514a4fd2743d7a17657af457ac4cf7792363c643bc33e1ebd0f73db1e32294639ec87976cf908688b12d4a934632f705dcfd7a2c5f22eda30f0ff274cf4b88c9a2ff5dc865e99))))))
(br 57
(br 85
(br 126
(k 7 10 0x13f33c851ee4cc95bdd7e2c67bd261e484808d18ca4363173319fa84508a164867c5e02142c922e9faa6422549726e9f9727b0f69968abca9919172d18a92e27eb9988a9c3c28632649733f3daf4998a9cdd17578974561e1323da14c710a63d644298f319f86aaa59f11)
(br 106
(k 6 9 0x21ec944432501446364461f170a18c90f33c5c9633f88aa42c4a988864c3deac705cc4448bd61ef9)
(br 131
(k 6 9 0x5dcfcc70952a5928c9a31b1234fd8ef72224adf28e99e46495be495c46a70f063bd59212d38b1e320b138aa43d41f9c6a6c7888f51ea889c5a254df333)
(k 7 11 0xaf63c650f0a1ac47faa67b9fc8445cbd80858af63217a4a9ec8c9b4cf6487acc458c64579ead10955785898b3f2ed422edea12aa112aaf2a6f568c85331b0b12330f2bcda6783384aa06870f7c8346428b9f2af11a2868d97d627ccfc92a324b9437cc3c8e8a1c3df2cf4c8c719f1b3dc33e868c92162cfc50d2b858f7048af4d13e6323461657a9c3cf711))))
(br 93
(k 7 12 0x8c9bd1ea11fad13e44d8a14291eb1172589f2d512a6390b3fda2444f515eb9172c73446397a68c8ca231c37c2cff2f8b9344689bc4a9ea5cad446e2e2a2f7859217fa84da45cff2232f485f29909d7c8b53e5322744cabd72cf)
(br 77
(k 7 10 0x15ec90c75a9233e55e991fa3e532bd0a929d8e32453ac6366317a2c47baf51e29c7cac4a1242689f2af131a99f246e46bd4c8b16a9bc31d6a43d6231cef5790f485113f57a3bc0a798c6c3e54f0fa9af65e1df1b1115e891689de63bde467b0648c94cc6d7a101428bd7eb247ca4299578bd13346d7a8f12a4957a4458a9935552cf)
(k 7 9 0x88a6422ea17e85ca2efd5e88ba85aabf1724456a649151ef1146c97bf57aa71fa2f49990a2e0fd5e9ec83890a24f69985abc222975a921222324b95ebf41fab91fac95ec6d4e2432d2362a697c65fabd17e5ac45522148ca2290a64908b98887b80bf55ecf))))
(br 49
(br 93
(k 7 11 0x17aa12c48c97258933689f2ab1112f5a22ad425cbf44054a46cff222cf5091b58888a32a12c483be556850bd5299e2adf22ada258adc19f398b9625c87aa44b97cb542e450bbc96b1cbd8c87fcbc55a36b19091b17c9710e558ff4be6707688b92dc8daa7171621a297a9aae222f4f52327a9113d4f22565b0f0ab4a98a50cff7ac85f21ead51a263bdc3fe5f210bd8c9178889b6891990c6e4699)
(br 69
(br 153
(k 7 9 0x6ac1d2f1a29098eff047af542444c95a88123cd5548a11c450a3d72cf1fe354f94787fc1c5e9a27ca3e76ab27657dde4851146e5e22abd215fe2e5111fe97b44f98385c9f32d1f246572bd0929c495548a95cc459eb7)
(br 137
(k 6 7 0xd51572122e4d48555bf42f56e559172acb76ac9c7f85ed1cff5585e9a32f51d6f1b054dfb1925a9fc457af7)
(br 169
(k 7 12 0x1fb17050c062e33e328886395667bf4639569990cfc839118b8889eaa72225eaae7e2225e8b57aadc2dca5484b58897aa797890bd4bd31ca77f8b9119489195aa42a10a71c4b98c92d4f45725e6d80af59f1b12f33e36236ab1421c4b95eb3e322ae22f7)
(k 6 10 0x11722a5c888ad5aacf12188a2eab16aff16e558b71fc50a9dab2708ca22995a8ff5293f3fd562f51153b1c2d4c77f888c5cff5385aa848bc44b2af59f1b25e35488ae59ef7))))
(br 85
(br 99
(k 6 8 0x43d231fa464f56a84d94f0f88d8c139add4e1e14f119f8997fc6c4b9533e52250c589931b1927cc1d0a1f47f9dc244e3114c871232526028515248bd5ab33)
(k 7 10 0x33c2b8f95399f630ae1925caf54e12154cb454c459f1b11b648509237ac6447c45520b14287ea0f5348c6423c85a9963115ebdc87888bdc88cfe4643c445527cb56c619f111fa1a2345634733e228f1f24b5a2444e23e5eb0799827e71486227aaa4888b17ab4434442ac6325487b5caf63697))
(k 7 11 0x67a3c67b550f0718c85ec8ccf445524ccb177923689aaf70d13bd6219f195e877c8ccf2d85a898bd4bd53d4c3bd6b233385488f2a57a2f5df230a95eb3d2f1b08dd1cf72fcef9192d19280ad4a929e2ec7))))
(br 41
(br 85
(br 153
(br 99
(k 5 8 0x4b8fca99fe7722227ec558838c1df21370764a14524ee578af9de22991498ca0226e222a5ead5)
(k 7 12 0xcf079479a211ea111ed111ef93baec888c50876299f1111ef5549532233f23cff689192147c9a25cc1c43c44fd5ea5c4c93f4788f11ec90f242ac42c51eb95e9070ee2e4f547c45f22a63f67e8f68abc284d124a713b8a107190b4467b245eae483a7e23b1167aa4f9b0840a846889fb3cff38a0277242475a2445157cabcb2232cf27f1b13f68bf43fda27cc1c33ce250b566a284c93e50a8b))
(k 7 11 0x454f91f2c7b1c3c4290214288aa6362355e111909fb3f16a286431b45b3c31cf9428a12f4f9488589a27ca747ca34ee2371749c7c8b96acfd162f44748d36b44f947aec33e7e33d5e1ac2d52154b3e362569fc6438c444fe324fe22bd7b87fc2c24b193e899628bf4fce2f763c8c9f8bd7b93f27e7bd4e360f93ba2f430f9879ef531aa47cfd7607e9aa7caeebf27242484b55dcfc232fd5ebdd1713))
(br 93
(k 7 10 0x46c6ac546abe44c9aaa51362854a5e8689f27f22d321a2639f299354df0b0a14584cbbcd12f44ebe51e1326aa5c77a3cdeff1325889118a997c84ca3da2b70f94c881133210994daf5422042d53299a2d72cf)
(br 77
(k 7 12 0x1024e887a1d8f0b17a6388718e7b68bdc879191aaa97b8a9af636cf2426798e1aaa93bcc718ed17b91731c3dd7aef1524857acf8dc8c22c4cb1d6a3bc8b5e8bd11b5ebbcde1a25a91b355525e93c97a2c1fa8d96c975ebbc4c9aa91b1d0e274346221128f5ea2c2257a689f2455deaf5b8c90714454211997a2d92bd13a479aaa909d5e95ef93bd9f33)
(k 7 11 0x15e5707babe5e7f9ec2e4d53fe66216b52958e870a97ea367b8b9578c90d51c55235543191327ec84f90bd508d5548f91023aaa5731199b3c4797245c9695f139388aae444b54689fe5ca646a8d17f8f934480ad51ea50f94ecd2324f9404ee2257a9d1013451e1d4995cabe66b7))))
(br 137
(br 85
(k 7 10 0x4fc771a27b25c9fbdc358fd354b73baec1ac7b9f8a9344ef1b0f93564e3f67e484fd49cf73d8f95b8ff8da2c17a68c6cf615ea93e454902588f95d91126b197baf51e15268c6c6797af70b79993f33e36af3b8b723ca39217fc6c5f95f2724e344f99991146c93ade424cd270a5548671eda33f7ed943257a57a22b507ec65115ebdd1633)
(k 7 12 0x1fa5795c4cd214c8b97e9aa46c344f95ca3699579bc4fc6abdd42284b91fa90942c92f54e4dcb94bd5e7b064a32ef1155c9fed126e495ff2112f22aff5ebe6664844c69af915ed117a5783469a7eabc37af512b92627cb564e2228ca632f202ff153579fed11ff2125eef8dadc7f87e86b4ca5c6a9fd9e2c46abe4d15b8d5264b716e7f10b4c8d15ba2c0fda9c657a17aa1368ef132bd679117ca3c66bb))
(k 6 10 0xaf266c7099355de293113458ef708b9de995783daf4af63c6c4d826e92284b18c9f2bd0a15eb3d1e274346c28f22eb908723e22c722268a321eb1731cbd438c74dc6d3231c479364cbe5aabb))))))))
(br 133
(br 89
(br 106
(br 135
(k 7 12 0x1eb0924a27436a5cbb2963212daac6453906f584ac42265a4b8ce4e95e24d5252a844b55219d92508a93264a152a515ea18cc847a87aa5cab5892525b193d5522332d2bd423e573111558c87c9928ccee4222eaf9291b2423d85c9d4deaf9e88d0973ba32b12e42890e46e768ba267301)
(br 141
(k 7 10 0x222a917657ae41b5623a89aa431943a5c84a32495193d5525caac8fa76223195488d1de8b2bc989de975cad42ae6ab8a02889014656a7e8a946642a11317a9215788b09bb1dde2855e7b9d85f242ef14246abc7a8f528501579be2e3d48512e42c7d56c9)
(k 7 10 0x1572627c9df151318fbf4ab8a14650197c841d4972d5723f5215092122a96a4275648b9284408b580c24549921ec378c93dc4c8ca954321a5abc91848632975891912eb516b2d5caec0b584c051242444cb4ab58844c65524c48ca4a8092b212328088d7a91f3d52b093f592c7)))
(br 91
(k 7 12 0x244d108d68973051525c8a0a2c45a347f85f19e3e9168aac1ecab4884d95685122f50fd29d12465254c477bd522bd398ff276429eaef45b24688c9425fe554d112a82c25725553a09126d931b038a4d521927c95d8cdd480a3268c6d22ab2028ea74ce20b0946c58a6c559113d5522a5391532d68a3495a4a214bd444f52347ab263654c3d686a9a0e5a91274e70f)
(br 126
(br 100
(k 6 9 0x1174851b27a4f66a4ae8290a8495a7a9a915157357c88f92b4997a719cae42e50243ce246c1c55250aacbda0a432513b8e91b9e887a37179291f4be4301)
(k 7 12 0x57a22a91564d52b12643a2e3dd0f55cf45d9ee2f6373150c242061e1268f99c85559122ae62f917a2d445e130f40884c3d5616a87a2455aa63614abf15eb5156a963c0448a0a224a95f8f746ca9508f908b23636a955b442be6e46caf82880c2440526af8785e91b3dd57372130521288c3ce2b9))
(br 131
(k 7 11 0x1fe5caecaf1720ff9dc651138b1c91a5a25457ae4aa9c44fcc5922ad0568863ac491284d10639bea67126a235a210eff1bce2b98c93112eff27c57c5e031b0a18c91325592234bf20da2222957c89cb444f94231da319226c924696a32f94287cae4c71fc2aea2a58c796afce2f7)
(br 136
(k 7 10 0xf72130f21e34441be5ef372327c88ca123f87aac8790f4990f55b1c58942909213453e2c50914b1955c6c4dd5e2bcb52ac68afd8e0bf7c92d4e5a33717ec72adee1a290a8457ad44faae36162c721257ae4d10ce7ba124051963d742e55e84a045ca722d48d286ba296327a88d68c6e1e7b)
(k 7 12 0x27a8906d0de4395721528779042ace225dde6d58c6427c9727aab2345592e46ac67227c8d25c19d4aab0da2ac82b1286322849f14a6f44c044850f55c87bd56221c82a2e9f2ad430913e4688ca948ca848d37b444653177a023bcaf22e9fb584dc049ca0298bd4578a125cde4f99755cf49ac9))))))
(br 73
(br 106
(br 99
(k 6 9 0x3242257e12f44ac48faad9331087956b184855cc59215f2d21c48aadf2f529a5f992286c955c041f5621c5521213e48e2ac97399c53211536ac458aa51319)
(k 7 11 0x10912e15e8b8ac6417f315ca1224e7bcc592464c92ac97044ac63225e230f54cac64919548bf25ec913250c65172117e3d51957887adc8caec5da1ebf4385cc3d190f72ec8b7f931464f649cf743e56bf4c88b19c579722e633571761725587d0c22c8795e2fd4d1a47caf43cae2fcaf43c8ab755be423264c855e7b890a02af23290889808797cade1eef))
(br 91
(br 124
(k 7 11 0x1729995e4dc80a627f13a5c9eb271124e972af5eb244eafc958ee0f32b4387a9dd2b4c85fc05192229cbd44a9ea771fe4e9732b5e9012029d27a96ae62e0f273139536029d2e5df0f17268a0293895bfd7610a6b1b48b0969469a9cc5d5e2e438bd41224b4e2f58b838bd5013bd761eab)
(k 7 11 0xb13443be1eb905cafd161a2fd1fab9579014844a9eaa923290a02bd0e61cd72ef87a24424b94dd7e778fe5d8d127468916b917e2faae4f3114f5ca6e558b95fa1e42464973318b8c91531990899c650f15e87ae5de172af0af5cc14bf1fe57aada315))
(br 126
(br 99
(k 6 10 0x1114243250f9ca22b917ed124288911485f2444f95c9a31f1932526e878c9127a0afd125292f4bc04132d12e60a224b91127ba657f31)
(k 7 12 0x2ecaf08957b245d95f0f1a254887a9c459ee4d612a11429f5e8a522e5e9a2a15f8c9102f9445013455f370f9878a13e4d15fbfc3ca124c8a12223fe42c5405526491f455a219d312564ace214c67409114c532c50ff458ce57b45f2ab1113462a4ba6225715157354c5f225c68a57311354c6aaf94c898c1482a1f2b064a7cbf93935579114061ebd34487be4f6b9))
(br 136
(k 7 12 0x1e5424b87aa65f30f1ee87a624b94a2fc548794257b0f9585fbdda2132b121e4baf4af132bf7ccdc4b9f24545f97a7cc9c54d7a7cc3cf6b91094657a15df21a222c677c95d32ab0b94652e424af558f5404808b1328f93892a5cd6415d4a7cd4c529013d48ca02a512a5c9ecf2314b94bd361e0f73db444fae44652d3dd4a495314dd193da657ec7)
(k 7 10 0x18e2fda2f70b92057a639df0f48450a422bcc71fe63bdda2a5176638f53443dafcc79388287b5fb45ef310bf388fa2fda22bc77bdd0f9b812ea15dc642ec9790afc848b17ca430f7f8891de974c4d112e5fa1ef95c85fc842fd2d7cae44ae4282b4452c94629a25c8b9649095fcc47b90943cf264852a257e224a71c4b94bc658f2f)))))
(br 85
(br 137
(br 123
(k 5 7 0x42483c645f850bf5074fcaca99fa46622bd1338c8b9315317e9aa10a3da7e22f9)
(br 87
(k 6 10 0x7cb547cd5c6a9f31513583a2227af912d3e532d1ab9114056b2726a8b8abaddf33326a8b8c57c8b92a4993e5a2fd07b25a99889fa1f4991328b08c9ed16a1246956a84592aa912a68a656f21)
(k 7 10 0xf9ab94d0716e8aa0ebf20226464ade4210afd2ddf2ff2223f45054d62c44f63e60e494d52027cc1c41eca5757afd1691d69aa0c457f2723296a3e3fc62a7dfa83a5c3f5a23f511938d53f62e22e0e3e45bc847cbf5febb)))
(br 65
(br 124
(k 6 12 0x43cf711f0f5346a70f2b99d431ee15481879ec5d95e7b85c9ea5550e1ed5088c3caf8fbf45490f5d91f4655e1772727a96a72a1a670f3b85fc9cff45adc4c4f554e4e48d2d465ef07)
(k 7 12 0xb9232284917a9e61e7b13193a1eb722298a730724a2e662fd0af455aa4c5fa49c2e55e27deec915e7bc660f351fe2dd1f57a1e26492a323b91657aa54a24e7fa2c64abdfa4251917e45a6577210a593a1e4cd270af3dc3e222ec1b5172722a22aa990abc3bc3d6e17616e8b19e4f317e8fd11657ccc998afa9c9e0ed1))
(br 57
(br 124
(k 6 10 0x2550b0f0f65728615d323dcf69f068af55787a620c58893568c3e3efd088c6501202f58790f31e3e254b94055ed517647d3326737578f545c809dc689725587adc579fb07)
(br 131
(k 6 11 0x3d4b94c4fd4fb244585090a4d4fc64325ef2b26223e7154e3288a02c723e46499c055f171314e4da4b6663d522444b98a9fad1)
(br 138
(k 5 7 0x142c92e43c9522bd72d10b95e9521ea5ca45a2b70b957942d502e69aacc3e5711)
(br 145
(k 6 10 0x162509923ca7c7a8aac6d3e95a42638af2428c919579397ac6da29912a909a20f5849730f958f72152b4841ee36d14f919344af47ca1c3d8f11090a230f95887cad5243c1f49584c7d8ed5)
(k 7 10 0x4947ba1f192333512588b1c2548b27d538db445e85dc65423455e87a232104cc44b987cac7aa32908c748487cae224852b31daa0c588a125cc7c8fc05fa9711b8b8f7099639ef110d125a7ac5d331b1ee2f5119bbf53e24296a12c706d5e89968c6e3f31)))))
(br 145
(br 41
(k 6 10 0x35440c444443392ef54c8b9285aaa90b3a568788a0ebd21ed11013e9115c8285114c90a4d7ba7c5e87cb143feae8fc6464c945f9fe87a3f014292547c8098a68a7c5487b4cafe22c7)
(k 7 11 0xf6d13dc27cd17a89f42c6c4f97a19df213e6b2567c9a26399d3248457af487be42649b87b44286956895e5fb1c495ee12ac73c9a29f3dc4426a7c9a29f9385c8f93ca7dee2bd1f4b5112b72763c1c4c8f5488c94042bc6fa9be487cad2a1e552444264faaf47d8ed5))
(br 153
(k 7 13 0x264d504aa1cf56ab1caf10a4c8af6aa2c4458e4594f3589727d371b22a17b01344f9459ee12780bd6aa2f63227cc722d552567c9e4d196880a327c9bc429ad5f0715e2225eafc68abd16b71013454a3f4d50eeb77c9070fd35572f97b8f90f9429dd7610e245ead5264465018394a405f28563850a14839f2ff132368d5262b78aa0ebf4587107ca22f53ecdd01256445f25eae52e53)
(k 7 11 0x23e7f9dd1722e838b92f4d17fa2c485f245d7ebb0bd18a1de02a9272d1528bd2a488b462a274852349918a264e2265a25c95488a05f30f0689aaf941e3e41cc920f0120262be50a202fd41d7a41c58922d57a8a520e9d12d388a54c64a993b89921c3da7e22c7))))))
(br 93
(br 76
(br 145
(k 6 8 0x5fcc48daa67faf47f9aa3fc7ab549e3d511a9be43fc9e1bea6d113a4b4a15c9aa12a5ca1c509cc7a9edff2b10a4657a26d2b50d0f2a6a19433dafe22c7)
(br 65
(k 6 9 0x25e7fa2c1ea8cc3ea67faf4908b954e623fe0ed125a4b61e25eff354f72a66ac3e32f905ea1ed13d53a4647ccb5feef)
(k 7 11 0x77a1e5f9ec2e5de6385fa5b316887bc65f26f17e878d52e65a43c6f4d8b5284bf4592f3324298a0e3d50712a5c9df315a92b31cef15e7796a41cef50d2c639de1dea1989f26f8c8c73452b3bc68c1c5397254d4331828c73bd2b12a29c71254f2f9879cc7f9aa142af0f6ef3fe96425210b977c64f925a82b44de4449d232ff2e52e354970af7c9a27b13a6a87b5c9217fa2d7f13)))
(k 7 10 0x639de7b214888ef8ca844658e2fd194b60e7ebe4689de344c718e87888f907b50b44c783ac4419fa3e4b1106d1428b52269713a830f746e3284a84f6bd10f63a2e589722fd0f1274857e87a54919013d61e910378833da355eb97cb54415168b8a57797a7c841bbd6211a733fda2b7))
(br 106
(k 7 14 0x109153213e48abbc3d5523d5de4bca904bcb6328084bc6542ef5a864bbd6e2545096e8b5fccc64a323251948e422d43d4dec98b891ac42c439a86322252380ad44ce624ba46c977c6c7cbdc8c9254044c95319909014562e11550c64918a1266332112191c05de204f5465017cabc8c8f5648992327aa02c957821d1f3bce3190f643c056a19243ccc214af4cc8d7ec7)
(br 99
(k 7 10 0x91ad45a97ac92fc27ce6fd0893e57a27d9227ce68516a528f92257a1314060eb520282a46af123839017eaf5927b1313156a1ee96b44889c4444f7255f89bad47cc3c4466283afe6623498b248c91198ad41a2af3dc3ce61f268a149296a11b989ed92bd232232929ec3dafda2af11a4cd7e2ba955ac464699)
(br 141
(k 7 10 0x1bc509925aa7c779173be6e1a28b9dea5878ef4bccc12ebd8784aa655e344af4f8bd3243395e9977c8c8b8a132477ad532132b51de98a2ac95e8af0ef5a877ad542484d157a64de15ed121ebd0c95ebbcf61b42d4a136a64578f2242b12f5422f592143354856a7b4f8c940464c84449154c592bd16a5e9224c93164bbc8293146b456e73)
(br 78
(k 5 8 0x7cbdc1dec90ef64abe663bcbd2865ea9a4ce027abe61eb7)
(k 7 10 0x41c8b25caf4244155efd07922292abd322c43f612bd24aaf3dc3c7b8bd9990f3d826701779f30f5b9171318490144992bd16e5ebe5fa3dd090f97b8d13e52b87c4422cf725d7a2647b57bf5020f69f0f6bd1ee878879ecf29909f5a89957887d4c57ccc7b0f69f5ebf48a9fa3bc8a9f2af998f91326490144af43e515969153e4f2d187adce737)))))))))
(br 137
(br 85
(br 123
(br 124
(k 7 10 0x11943c8c98aaf232bd26a9898a43d33246328509ea352a296324dc5b05b4fd5c8cccd8b11109388a9245699e855e12c9246624f498a7a8d263275cb5444441c6740d24a097f314a84451b494f4235ab315c85f8cb114c541629410bd38a948511142b1632fd)
(br 140
(k 7 10 0x55d1b0fa4886d45542fd1225891b50cd419258a14a4a6a45a860e524a4a85fa2949fa14b92c622b315e14257d1d1e286362bca18394123aa0a4caf22a62a85fa282314b258cfe22a9122588b1295150b358a16361534d516a12a6910719aac60e2a68f1ec8527e5aac62214347445531222955250d05fabd)
(k 7 10 0x31507354fd1fab3125549326aca449e564a5319a935142a94c60e12b35142a96a8b37eb24a48bd9388aa85524f52d628a4a629515ec526687a866a26a952a5aa4c4549312cd43412929893150cd5fb090a09c5379993745949172fd0e2a959838aa57b11)))
(br 126
(br 79
(k 7 10 0x5ca044cb44999e41d50280c24444fa54a0218a9968c6c64909216223443dae57a4fc2f98b332368395c368f6a750a2c2e4d19f8b984890a64c9428a932464c6c90a63098f9094cd1b10a8fa433f88a8c2a41e43c9ee6eb9888a980901254c507b35ae50222a575087b07582a65a2af)
(br 90
(k 6 8 0xb3122bd222a91521eca984a544ac7b88952c517a22cb32f5922827712ebd54c04988b333d31a49318f8cf578cf0cf8dace22b9)
(br 46
(k 7 10 0x8d119425424853222a484ae53a85928b033a3645a85922326746c9fa36975cacc465016487942415d928b2ed422bc975caf4404ea484a0c662a2c2a0c652192883966a11558cae5aa445210a124ea7192574162aa447ca11431b3391b1733f5188d2657615227cfc4c94754afc236928c8a9a0bfd16116a90f6a12655ed1)
(br 24
(k 6 10 0x1673d90b249fa0e59c2454b142ce22b9045c6d665ea430119212b2a8ca9311715aa84c8f254902932142fcaf9ba2d8af908d41572549f21f2c541532d1)
(k 7 11 0x99142c900aea1649733f45acc10b0109f99516a164972bd0a1405928783eafcb329682a926624c9117e7fa2e96444af9b94b2124595f3315f3faa899282a91764595e8162be452d2743d51049d7d473f338548554cafc99bfc828917c93254cfd160daa92655ed1)))))
(br 141
(br 79
(k 7 12 0x4448ac6462882a3262a84db0928e444859fc04809a28cbfc315422a5195ec1c889193150a2e490b15329720e425012a7199f89ea0e8cc266a20a9968a42af0c91730925b199a87d2a454932c5466424644cc15a2a3)
(br 90
(k 6 8 0x1094c8b76492d44656950b633e222548399eb9404eea91225496220e324a99fa3e023252abd19254911355721115ca348524632b3)
(k 7 12 0xd14851f1aa59b3c8ca560f69155da2214c526642ff09745488942cf2421dca18cbfd0115e2333550c1d5241c479626d21e579ec5c8a9244b18ca5d7a3244bae480aa42c4a1429162152e12eff33d2319598508b74891a4cc1457c1c82a32a0bfda25d05ecc592888bd064a82a39faa60214151a673f0da67cad35067a866b0f8484b602a90955ba02c927a9aa1ea094162c264365)))
(br 135
(k 7 11 0x59c0480c8480be44c88d264bad10bd2cc84aa682908a92ce027cd3464921344ba17b29346464a42669294b460b2510128442be59e33d5e2a5334b87710af91653bb45464fc94a127ccac2c57a7c8a4d95a2775dc1c80849c645b5988cc255248df2d5)
(br 147
(br 131
(k 5 9 0xf9479114fa8c5787ca3caf2a69f519ad3317a2c5a27ca46bb0a35493e2bdf2cf)
(br 106
(k 6 9 0x935f895d959331111a488b2569598ae4908b10d6539eccf4f9531929288a430129215ea4d05115c8b2b24326cb0904aa8e12b998921057a35735d4f6024445c94d3eabe32f9)
(k 7 11 0x2cb314547b10a33e3268c0468c14f905ccc47116b218483892341484d14c5f34d17a679928c8b4a64a368c94688d123271ae8d1968214a34f86d58c5c8c972bd132266d227eb151b460a2d491a54828b55c8b55952b310a95f89733e56c5848a518a15e2c546c54fd343455e215163464647c85a0d95f311)))
(br 132
(br 106
(k 6 10 0x8524c90a62809724f877444a75acfc3e85bb24a94a8bf47d3355c47cee49cfd72a312abb07cadca94d572486020b13699e9f2a632af)
(k 7 10 0x3e45acfc8b9520fa428c9504ef1f7ca8cbb13f5ea2e33e427cabc26e91a6448e92a94a88d0bb91a5451c154208d2a56b3f0f957947570a32dd2a4ad1733d6b335c87cd5c4ad2e679377cccc486ca969379ecfd8b11042a7e9618ab54584566b4b247572328b8b19aad55e4fcbd5d8cf26aaf55c9aa5b3f518770eebb1f24fa2c4fa5c27e6a7c8b1194bd8babe6707))
(k 7 10 0x27eb94649f891abb44464d15bbfc0a95fb45465d84cd728ca2cbb5e9351626a97a4fc649991951b455f0708b2bd728c845af51f2bda21464592257ae5aaf91a23d8bb0f65893ea3928a6cfc3256e0b12867f4d8cb560215e315019fd945b94162c442a55e116c998864ade020faaf8cb55f321)))))))
(br 93
(br 91
(k 6 8 0x3e4d11aa831325891b132ff68c14106bd80962404c5255f22bd1b1063dbfda30f17a23cc5222954c962b5)
(br 103
(k 7 11 0x1ee87a544657a4656640444547197ca442f6323e824d7ef94aa6445e0e8d893ca51b889110fe41d1b46acc2468f83af4ef8488d93aa4a227b05746a8c22a7ba3c47c6ce2bd16a92a36ef8ca84142b5849fa41cf74c501444fd4a843cef072bdf22d4465431b3f5de08d5084d5425ad2ca4c3cf70711949bf425a8d4ab5566b9)
(br 73
(k 7 11 0x84afc5ca321729784bbc2057ef917e2e60ad1071689f284862be61e99172878d11663be428ac65fe232ff7bc944260a424f7949172f4f9479093dd7311212424f98788ca12a1478f72324cb445fa32f97f8d13bc779a3152628c9a29721e8cbe47b92f4ee1e1026782acd72fd080ae566102b9405f28c8255f2990812bc997cae57ed5)
(br 127
(k 7 11 0x41c3c3461e346328d146bf0996890f7c8b10834cb4632851724c9632d232bd0d111f195888ca3d7a4a47ba4719247214ca843bc2cd0b198d848d7b1923721246d13e5321324bd7b193444ed325ebe5fa172b33e5aa6f202465aa21e8cbe52134532264b33bd622e4b19681bd6719404878fd35632f908cc8532d142877c648c9a277ac48c9a243c77cb445bf51b90a65427b)
(k 7 11 0x7ca6447972fd17e5a95e96b543453215ef911ab36ac8c4a5ee34484a1f2b15e2f61287ace0e49c93862bdd27a9a047c8f749c466c33f5ea3c93ae6220af5c8bf2352af9057a3572b36a929404f91a27c9de464d121ef93be760de8d11b46b4484bbe0ab121e21305465de48df2236fd0e24ec3da299202264b58c891c6446602b5119809f30f38909779192331b7eaf65e7b)))))
(br 81
(br 141
(br 135
(k 6 7 0x1354649ab4459919314a990bfc599a23bcd1448ee3bc64c84d13dadc2863226aa18491980919143092330154864a5440a85190953da2642cf)
(br 75
(k 6 9 0x162d11214c921648f6ff22296844b2488c6497a0e485017fcb69a4647fcb5324d45c98ad182a7c4f88911250c6552465de3bc9689f8caa58acf)
(k 7 11 0x27c77854ad4c94167eb727e77b3c688cf27cb313e852be321522327b59b3d421329f2021126b1ee1220552cf5a845adc548469ad66cf27d934b1de172b5242c94153e13f190a12c632ef14d5a993217f8509524fc645993ec9232166895a8a113e8964c8450bbd9e5b)))
(br 69
(br 95
(k 7 10 0x2128999b5448666ff1023f5093257214ba3c85fe7b089649a23fc4e9aa5cd6c68a2e7fcce5a354b988a7c202694e9aa5c89d1f264b5493ae6b62427ca7464b54848d288ae68e08980a74888d2b9112d53fe66b705cc5c5cb4468c560a22ab97e9210cb17849157f844b544bd1793ae44e9095c8996acc48aa124bd1793a05f293)
(k 7 11 0xd11f4712bcc52cc354af3fd6e2a4b92653e830f62e5fe1deb949a84808a1848816880b72f77a4c5b93e835cc147f8f62a44250288ae53e264a95bad45ca2e0f95cabd261125cabd6e2247ea2e45df2b94f93320c2e5fa5bd2dfec9))
(br 61
(br 165
(k 7 12 0x49c2d59f09193253f4135424f959b3e0e5ba743e4d15b868adddf290d12ce4613f4b5a2bf5b85f96a752127ea6491c153e77ae4247095f8fd0996497f094f9210b74669a9499f093f56619f0f15e8d3243ba124ee7e57afdf23e5ded50b7127153f5f21de1329f8cb5464bf642ff)
(br 157
(k 6 10 0x9716e62afdff211922c632689f2354ff3e6424145c9f268c6442a6a7cb24977ecfc081a4b24b9149429fb014656619e6acd4fd0ee4bc65f24bcb73f5a30f)
(k 7 11 0x5f9de17e7ca4e5f092124645cc25de2bc94afc6a89d58c65f3271414a5354bdf268c3c689f2909234bcef8482fdab09484404c54f55ef90b982bbe4e2fc5fd1c7ca1209d84cbe5a9913a166779a32f5cc144e9aacf9f896c05294252106aa267a2745b99ed54a60227b273f4b75cbe4ef1de414fd979295bb461f5b)))
(br 157
(k 7 11 0x41c649358cbfc27f197faa42fd6ed11a22c632465aaf917e465aa17ed57c88cb545fc95ff210c95c9175a9191f2c95786ab3c8ca42325f2ffa58a1112358eec9082992b93556e16719102c967a0c679fe979fbf4689f25b86aaa46a972f93467e20c8090241b3d661dc354fd67accb70f)
(k 7 11 0x48c96b542e5fa45c849f2224b92a646756aa7c2444252d59a24a9285aacf1fe17282bfd3e3fe2e9309f1aab733d6a4cc2dd17839fb3f6484793a2dc88a7d733f09f5c8b968c9e0a0b56a8d188c9e46213051fac92d42353e27d925ba743e4d15bca464a4a23e9f24dfab9033e12b34684f99f094056a27d92d52325c8c9908c97ebfe966b)))))
(br 141
(k 7 14 0x3f415ca78c91a32464a9dfb3705cbf54f0f1574ecf64143450a6a97b19242c93784650a6f14e29b194a5ee7b87818e32854bbfc428d50c685578c94645b4ba7c48912234891dce22bc46912b510111b1987a85aa424c9428b5244468af5aae4878e221f09469de2bc8915152d474d5537b91133a4632a11221dea14289f2849aa355ec93db3c649052429d90a5eb2516b7)
(br 123
(k 5 7 0x2049ba52196327b2961ed3e050a76967b67c1c204b96792b22c465f2649edfefd)
(br 135
(k 7 13 0xcf12ba09013e5094083e676675c99e7fbf449a563fc48490d5c80a7a8c99e762132b97a4c97b3cb6d511249a56b706aa9c9316e7e8a16ab3c2e60e3e5aa7f1fa6aabef61fa9314e49adc4653a50b3c5c9014a4b9252d550949354b99f9074e84aaf493286127f19e48ccf6aabe9619e8115e2be7667ae4ff2762329d7f8a167b54b67b)
(k 7 10 0x7b212485096a8a5a6ea1324bf7ea4c22446ae60a274d12427eaa57e2127eb549095253bfd92b720e25e8113f33a5eb927c41cd641d16ff7ea5c8485c94b849ee0e324d1116142449a27b9ba04277373dae5fa4ec6488d5c9427b0c949a2c4694248d7245cfc465f246464be64211a8cae4a984d2daaaf)))))))
(br 141
(br 89
(br 131
(br 128
(k 7 13 0xb5244ce4b98eab0de5ba3f0f082a2cc7379394bbfc4ba7c2d516cf09caa48d555050a9b68b1235231943d5643d6e4153e042a44b531d564bc6425e73057fcfc1465ed55920cecf11aaf9185ece60b17)
(br 92
(k 7 12 0x28c8d2dc929c48788d96b441fe9dd866a12263a34fd2de0a2a6ab26acf2de1e4d6472911f2856a16e67d4e1e91c249d89aad59e45e5a91cc47fa7625c6a93e58aae8e284509aa929b46aaa4d124abda988b2bcbb33c5c59eb0a844fa8cd51472edfe8f8a1679c66b19)
(k 7 12 0x64cc4988b12a67e18eb19ac6410b3b2f632d10ab25a9d97ab10a3e047fd5d3b9a8a99fa863223254a8454aac43e7248d0f948f78c855add528d68851a0458a143995e1c5468d21e7e946a10ae27e8e4d63e45d2b08b3567a441aaa10e2a3438a14687106767a84f548aa5932512350854dea92a4428cc7928577ad84679c416e915e9237a8a350ca4585ea50c243793e8f85b8e2912d4a367cc59295)))
(br 119
(br 100
(k 7 12 0x16c4ac2427a952dc050f0da4889187bd427aff8c84f9431922ef58494d12e4fcf602202cf8e89f57a144fd414ec57cf49e9244f9844a53d8798e43cf6abe042be7b21809410db192329ec048ca7b217fb545492225c9f369014750a253012ab194957a27d5e26c8c8a715e4a6523e7ba14809558cb5542fd)
(br 80
(k 6 10 0x7f8cf54c846aca46a95221494b55122a5297ac048b97a4f99f0907e8fd5d9ee7b978f7918a9a14d54f89f1ec429bc9daaa27e9a6d1aa577f89a9ec3d9b480b559f19)
(k 7 11 0x8bc245195e2766d2be1f01135355724ed621cc6f33d522447eaa4ae19f1f1622a5fa216033b3d4da57c645e8b1354de354808858cac50e232b11ab014fa5c33e32848cf464a910a2157a16c8523e96a8d9e2731f6aa260211f40a8c224af80b5572b5)))
(br 127
(br 140
(br 54
(k 7 12 0x5e88d9dac4a9146156f72ecb142a84688b142854c844b95691156b111ad18f8b15e95328c5b9aaa97a82ae7a27655d451a85162a350a9c25e3e325ea509252735d09f51aa74d1a255f1629575b9cf50a225ab0111a6a96228c973489f2346f2ac519aa978f97a29cbb28d42b9)
(k 7 11 0x469564bc7c5496229d22f512e559922ad6268a145d94e29a9f8ba9aa9ccf6a86895754e6af72eca9a9d0aa11a22c4a910ad19d8a3215422c4a111aa97a868a143d93e37e2e021dc4f94689176575352da34379568b5c90448962354a3549a2244519aaa95a88096d1f146f52f5921c41bd16d526a4d4a991a8d4257))
(k 7 14 0xd12e4849aa4a42b9761568d53c25faa14b41aa4b956a990a1264909485424a5415c90568c7c548b75c8ab12246ca4b911aa968842947512dcfd146a925b2110f5e85796cad93250d554a526886aaa487add2964bd43b912688f51ea84992852767ac5cd14689092f2d43c449427ac8d521212da1ec92ad6f01))
(br 123
(k 6 10 0x34411b5d58882a35a3191a26483454f2f162538da4d6468722268a7c54d4e6489f43d62ab8ca144c63e4f894b24b94c4d11425e8b9286ba17aa13d93f199799efd)
(br 103
(k 7 11 0x42a86133d12b94a1288ae44e59290c944bd5348a131904a9cc39ad5123f4b726d19232ab4894259555039af51248dd48227a8d26ca91254f51a64bf49d8a3a99ab19368a3136851367b354448f62147b3b86a90b6d8ba355f01)
(br 91
(k 7 9 0x48aac4a922c917268a4a324418084495301152236b29cb4480b25eb5b024572aba98ab6892917a2e5233b36c7c888c95e88d7a8f58b9213451940490bd67610b3d4644292244993010c9338d137bd6a6a7)
(br 85
(k 6 10 0x853548088584d0d3514e202858fa77192b612319424b98f89ec462e46676fd1626a8588fc429bc469626acee3e214871aa7e91b17539b51d)
(k 7 10 0x4042c48d3b95f5b1254051a57aec4491aa70a52f48d8087e91b0142880bd5aa4242a5ead5919bc325097a9438082f602fd1fa8085ac0632bb094a84d1405fa2ba9a95e892528d8ca9e5e7b053d76322f4a17e93d495199aa463262e14f1917a8ca43012b653bd4888d57ac5c7ac8c8c8fd2431980cecda87))))))))
(br 81
(br 119
(br 80
(k 6 9 0x232992628ca1280a1c4a440a1e0323123425322134d48d6220284ac50f17087a0a5a1ecb112e998c88ca52a791bfc8c8c58088746612cf)
(k 7 11 0x58cbc578a9346522145b3d65eb7162548b6ff202548b6cf0b12be03231a22a4d1a08a9404d19492d2962e1630191c3c7a92d3d65e2c458bd52d0b17ac8d0e0f58cac496ae53e17210eb92a6032d09f5c9622ecb14cc65fe25ac567a5c254c5246f5549721524c962ff8c85babc5054b9794d7fc7c58a96455318bbd48cb3e120ea9f2dc10254a5d3f978f591a1c4f5317ac5c9691f23b2d44b3e02b5))
(br 135
(br 104
(k 6 9 0x2468d2944d91a1fb014665e7b22e22271272f59fadc62a7e9182bd4e0e47d1741d23a18771395058a7e95c264eeb72027ac5eb6ab)
(br 99
(k 6 8 0x107162f5123439ff0110e7fc64929ea21cff8ca343d8871ecfd808ff8c90110f197ab242a632464b12a60256c90a643d4e2504faa96288499280d0d2aab)
(k 7 12 0xf50a162c0444425513097a88d17244bf446d0c5786d224a533e86445fa8180c5c7f956212f59183baae0e4648ca12a16787f956970632adeb23294224a19e8a1a9b3e4240453bd47aa022c6333b13329e32405197acbc50939465eaff12a448956488946adc4063e4662231542cf09580919889252e5010ae58c64ee15ccf10ec550aae7e14a67a222d4c550c0488a4248453c24da162469ab0944bd62ea9)))
(br 127
(br 144
(k 6 9 0x64a54508b12a52e55b1425aa9558a164c94246b5324a1549291565a942a962c0482829d6aa991bd46291618aab638893244c98a9718aab18a55a855319)
(k 7 11 0x101076358ef19232648cf31556a124629701648970af4b2c632f504b8c555ac44b9568fae42c4715a8911c4b14b942504b155aa633351924b5725084acb529929ea4949190782ce44698a54a84648c992a52f580c5c15d2dac416cfaa98c85c953011325c85b588a70c66b54c652e0c51c56254c648c98a3d553015591f0a94ac9454c045385b5c953190a754bd592c7))
(br 139
(k 7 9 0x4f99ec91422bcf50af9cc056a2e47ac24544952a64b0164d2c47931212f54f880ad4c92859e2349f21223602cf57c8c428c967a5a2522a59284a3c84992cf508b7a3c9f7a9291235cc2494b444f96246c055eab)
(k 7 12 0x2dc9d943193248c9193b91950aac9188ca8448d428f25a0ae91234b18cc7d5608b55a859e03eaad631925a4b9315aae4102ab4a834c7caf5cb253f3515e4144295f234f8a9c7caf1013e92a9f55b1c28f194ba0a5b846a7e460b18f8f54784e65a8cd1d5e1397ac8d3f351ea142579eb298291f284a693aaf8cd4d56d1)))))
(br 93
(br 145
(k 7 10 0xaf137111ea2acd5286021370115f071094cbd62e951ea5892722e9b24f298085884dc3d32f514301849011633f0997fd4e32bd24a49cc526e0208f58af5118c9115cb1c14e7b0c6979c87b8c89726c5e9728ca3d6222f0721e8f5582b68d9cbd44bcc63d61e43d8ef718e8bc1c3148d7a9570fb738cbfd32d1)
(br 153
(k 7 11 0x2025c95650bfc8393216f0194880bfc45d3534557075ccb42f5569a884b3ddf190de2f4d15599e2ac3bd2a9726c3d622991013d536b10ef848997a867c251919f1138a844bb44c64a47ac650733ce70f)
(br 57
(k 7 13 0xcf34477a2e0ef4c97b197fa847f8ff172cfa58bd344df0509517aa17f8b733ddeb519e3460e3d495a847ab451533dfeab1324694240519558405192dd7a689de264ab24a7aa328096ebd3be9b533da0e40457ae59f0f)
(k 7 12 0x7723c639be1e43e2eab10f508ef5cb3c678cf3787eabccf55880a327b41c4e54b17142cf87880a944d97250b3c8287ebbe32678d14044297a2429950c65fe972628caac2447aa6484a02951dea112229c954c8ef50d34f628450c64284f6429370152850cf4d10a1a689938c648c8da62c052e2f4a167c3ea663))))
(br 145
(br 131
(k 7 10 0x23d0f162af21280a329f2da466ae35542425ea2c57a1ea98b25191425cc253f3508d7fa1e578bd3d4afa98f525c99abd3ed115e24a809f4950de715e86887fc664a7d2547f9c66ac71427a95b33cce404bd639294e5092f4849396888f80db55f17)
(k 7 12 0x2229b345090952f4c7389a23458a54888b445ea2242c5c4cd2da9a22c74dc048497a2a45498e4209ed6e42994e5a215b4cc85114262ef51522a5922f5a22f46391a62a16021a24fa84bd8c8b104cc867a9f235eaff0f58c8f50fb194f925063588bfa3ea64fc657a4658ef7))
(br 153
(br 135
(k 7 11 0x88c04f527a4d9ea1eac91ea50c2425e127ac4656950cf2d9015055e3149540446511959c52e19e5b202a0abc5c8c538a0297298a123311232808f57fa5c3d6a70711948a22cf39aa494a128ca0240507294ae23280a968225c80a330758af44458a7a89b276718c8504a685232d580b1c222ac9c4e63fd2e53c56ce3395289cd4e0ed1)
(k 7 12 0x7acd4d12f48b22e9a9a229abc405aa428e2c726a68a2e731925c8b93465280cb422e760e3536389297238d4d7a54ca99c5a23445786d2157b25116b919e688d14b8d12f5162db1f639c66b19098b1e224c411e719ac1c9ab3e32f716e24b214065a2125bc7c9fc0682ff))
(br 57
(br 169
(k 7 12 0x26a7124a8092b2136c7c2157aa7286959113d450e027aaf54e2a44a97280a5e3f4d1a295a4a809ea2027aaf4d13d92f5b25284a428ca02cf067c660a4661e465317ebdc7a9050f50bea12e66a7eb2450923194f838c250143c1c5427ab252a52c244a194a030f26aab8a148c6552244a12bc94c1494a6a9cc3da307)
(k 7 12 0x4ad0f21290b3c1164fd34cf90858bd51908d28532d19a83f5934d95bfc929ea9899f17232464d13b9164b5194f91f9586488cc1d53354859e1ea57c1c2a60288b3e2e1430914e284c94acac7ac5c8f82d65b0733cee7a8c550aa4bd0f68a91983b45ff43))
(br 49
(br 169
(br 123
(k 5 7 0x12ac93143f65683ae48892983bd53119e9a98e41d7a1ecc72f54e2f57319)
(k 7 12 0x4054a4bc7c5e9eaa70f53892a92a024acae202a512a978f823cda4baf54f4d2569e98a15321928fd4e5a2294c725e027ad6c4a84bc0552cf05eca4f5489017e87d6384ba444d6ae48aa48f89aa4b573f55ed12ae489251c5fabd02166a718fb1e3224a809726898f2904bc7c7eabda25e91f63c642f522192809ad8f39828548b79c57a4a438cd5a31926a4ac2494c045eab667ce61f07))
(k 7 11 0x33e6a8babc8b232829b4828bd8c917678cf33a444fa0a8cbf4c720e3d488a9e2e284c908d57aa59f0f14a22e549a28d25b1d1a34133895404b90bd285227e9847e97aa733d1611a4c9f434532c529d8eff))
(k 5 8 0x5e9a2ff14a4060e344264eec77fc7c6898e0fd5097a8b31dfea70b53f5214590108d33c3d52cf))))))))
(br 93
(br 145
(br 131
(br 132
(k 6 11 0x57ae49aa8458d327f87f6a888ad4b907b18cfe55a8656950e2588559c58a1ea57a652a2bd72f9097234af5c833a6a81508ff58acc1feb54c96223c479fe7f50af4588c50b1a64f6b9889012557ac7)
(k 7 11 0x2846385cce52d95c4463c044b496b1e92286aa98a63aae7223652d11ea639aa949014e95e23443956552be9796be43e57a1566a972f9344c60be83162809115c9f27b63c9c4657a2e5664e431a64b911b29688d511e87a1c628c6ab7c88cac45f98af908f58b445faad8ef7))
(br 127
(k 6 9 0x1f2f5167191f2908a184a022c43dda2991a2a11a2388c6bd8ccbc45cb350a0217af78c89d3dd151192fdee9968c9446a12425729289ca128d808f97a84b932c73e632d5)
(br 123
(k 7 12 0x50b44c7424828a184cac2757a63c64162bd31e3231d722f49498e87a65a3250a1a3cab157537a89f943a9a3cab8c88f2fc5cc65f24a4b918a50e52a99eda24a4b9598d12fd254658f1111163888cc495ae5f2d5)
(k 7 13 0xa1a4c24848c74f49b156d19c899345eaa317208da488d6898aab2e5f2286b929231956c58485e8c5688c57caacb91463dca4a188f1ee9ec78081e5a25053d50df224e2be867912b09a9aadeb11096d25397a855bd4c72e6224e4c722263ae6020f70194c9411b115ca4a103172ccc710a8882ce7a8d57be6022cc558418e3214cbe5ead5))))
(br 149
(br 135
(br 89
(k 5 8 0x4b4509730902e51b2f3d8284f6b967c1c5c9a21edfe2e4a184bf425d72d5)
(br 73
(k 6 9 0x2f4c70f29588a642432f4c9097e87a9e5092132988a8450863bd622848c73be32b11023f4d5425114a87b1fa9763ae41e4973bce22acb7355ea2058a2ac55a052a3549522258a0572f9)
(k 7 13 0x1ecb712d5091958d34cf2222adfa29daa0e2795bbe4464ef5097211eff1ec345de314f2b72adf2731a25c9422e59e3556e2e50922a3db4447be556132b90e25392a5c9f2d52225c9f2849ec6aadc9f8d58a86aa5b1183a120ee42a05f2ab398f933c6896284899205f2ab1094ab54c7430fd1f28f7f87cc1c5cc44d5679113f4354f939d0c3e4ee34488ae52e5341c689f28f558b13456f33)))
(br 127
(k 6 10 0x24b19041e92bf415a27c8a12e450acc4990a17293a5be632fd0a17e899828d517ef92cc509f35333e33210b52fc96b15194c9621fa935c849966fd26659c1d4309)
(k 7 10 0x133051218c96b090b5848d182adc2d56e2649742498a12b90675092f1949bf43565a126b9828d53f6122ac24c9797a644b90e0b35ca849749956fd8cbdc508cf848b71339faac508b5266ab5cb3e5a4445996e55b44438f667956b982911222f9222b9156d11723d8632cd9e3f53355a857f07)))
(br 135
(br 119
(k 3 4 0x7ec5c9487cc053ab7)
(br 104
(k 6 11 0x995889288d88b1d2912f2d5192f277074ea1c27499929faff115928973e457bd6227e88783aac20c7110a6292b017c8f94a60eb7)
(k 7 11 0x35622f52ba4089ca054b012225091192855c45ea1eb530f5a9a44478e2a120eb18c88f3f455c1c52ade02bd2320973ca9284a32b17a87aa8c5592e1c54b1141c388b17ab5602c718a4ec3baaccf5c8aa891968a535622a49c4499aa88a5a5793ab98c92d157070c74990e2949531557112dc3c93a8895ed5809070795e83c91ab1638912655711355eaf9)))
(k 7 9 0xf99788aae5fb191098cb3c3f632405092e56b1713d969ea16e6ac860292bfc1ab1784846aada24951507f102bf84c5e963fc4d542bd0bd508c7589722dda3159689aae4d5156c712e50838aad62bd0b14396e23cb155b444b8b733d0655be63307))))
(br 89
(br 145
(br 106
(k 7 11 0xaf24a7c8978cbfc2bca71ee020838ca8c0f73b8cb1dff210ea5586497254d2d5e2ad8e7fc2412d19dea5b4acc64f47cbd4de252a14059e0aaa713b7a8909f33ba19fc808a08af80b24f97abbcf628492a027112e50a3425d7233d2a509117aaa5570f)
(br 81
(k 6 8 0x13567d5c6789f33d3a5cd2c50a52638b93e62aef2327a8a94664a90bfc7f8f931cb918e9b439433bc83a4a889fc9a9dea73d894cec2028d94a6d9f0f)
(br 131
(k 7 12 0x1567108540a5213a5c9ee96af0f655b1c4d81bce297084a5b491a258ce4e26755843a6c84a024ea524d5295c9ecfe404ab222808ab849c59f0f13a274c719e71958639c5361c43fa5468a745f95f290d1193498797e57b1cf60e29725a2127ca3335526ae33ea2672ae21471a99cc42842be49a232f952d2d56f7)
(k 6 8 0x162404f57c8f584aac538ab31cb9a19ec4d939143093e5195588d2ac286924a4c7689f29b18e55c64f6f7))))
(br 123
(k 7 12 0x97c3c638a155a14879f243d92156f918e55b250a950bf235a3252e463972438bf43d5621e9d2ac5095687ae59e7123252e3e879094653e4150f192a09092831950882a34a12f5a3371225499224ca4a6e879ed43291a264b1c4f8c924b1943c68a621c6930549ae65e505051a22ae930f23e4bd2620b495092f5ec64649f2688c9244d1156a18ca14a484fe9305509edfefd)
(br 135
(br 91
(k 6 9 0x1cc7ca120e7195886aae6222e47368a343d4b93f8e6c92326887aaa44a922b934556464fd1aa8896244573094692d3f44ac246abd5935d1624a5a2234968ce912757305)
(br 106
(k 6 11 0x2a4a0a224a542fd0a115264a5446ae5571f1563d8b1444a143a9c549294851950b3c589928492d425522c4a14e8558b6a9638b12e4a133a4c1ea444712c632509732f499fe2a4712c483ae55697)
(k 7 9 0x9333d3731c465623d5197caac29e5e6789b464ce4bccf849ec254b916d5c949689c556424ab4a43fae59f0707f409925c8ab68863a4cab18e31e5e324a1345fe7b9f8979f28725e7b0b950a4c549a213949d4d72103637caacce0ab548a4aad029512624e22b91262151a12653cbc538feff3da8612fd)))
(k 7 9 0x1925592f2109790b54509922f482a866e14f192930947556464465272f4bbf48c8b98491914e92b2464ae49f92e8297e55b45fac720a2e56a354b75f9560c9a4b54b925a2ae9709071649721aa9f2ae96fd4b8689fe192958faad8f07))))
(br 131
(br 123
(k 7 11 0x2c4509eb53354a990946562bd1315252a5c8bf23c5721e6f38be42a62249632143091526a91e2327d20c9531b266a15e9531485172d57ca7c52e3e8787a942a92e4633387914951e127ccb4b6a1f3909150d4486244142a9368b948a7c42942bf18ab6c3ce72b041a4b193e98a3252a0ae6a91a3f24aa4c3c6492d4c5f2bf1bce2c7)
(br 135
(k 7 11 0x97a9962bd0a34091f4bbe44ea5ad125284884d4c7aa92808f584ac57a292711024b89aa5ab1378aef57c84bcb4af6898c2c4952a622688817c8286aaa4a061244438be49d222525a32d4252e4a4f93443e6eb112224b5f2f51025c8a14ac24e72b11192911629391559ca5af91365487b38d2602272710e32d2744eabda2c7)
(k 7 11 0x7fcac9f08f5e9354fccc318854f89f08f7a98a857c87a9434b8ba8c67a662c57a7c89ca5af913331cd53e2046b15b5e8a92e488a548097281b6cce2eaf266103012555e5eb1c4797e678cf5187c92a6897a6b19e3d4d13e4bd99abc7a9f268a8cc61ea6b0aac266a1e5f24cda2af1f20fa40abda2a34f86f2bc2147137ccc4295d8f27)))
(br 123
(k 7 12 0x95ae45884acdabf5098e2c57a17a234b17a95e8f54c6413e58d84bf9295714a929535058a8e9628f8c8a117254a7c26e4a7a88f1ee32b15e8b9053abb1462cc41528f62c65f21365fcc454c943db14589322fce22fcf71963c442e6122625c8b17ac25114f9254acf5549114c525639112233112bab88f98c9f88ae5f2d5)
(br 135
(br 106
(k 5 7 0x8494164bd48bc041c602c70911c5ea23602f90b9958b99ea4a4249ca7b11485eaa9)
(br 136
(k 7 12 0x62b1cd113933946a49726889ea14a362be454a9242542234a95c88125ca4c15a21f28509784a3d8b2b0c7314a74696325081469625e8b1638b1162a31632bc794d9eda215c9f98e58a8d522542053685315f30112a0f6b15e8a0a92796882fac457549414f45784098e1215ca73cd25f217c848f9344a95899c518f947ccd1f0f657d2733a9c26d325048f1e5f212aaf1e5a223ca35495ea6f5)
(k 6 9 0x468e2629530115e47caf25a57b1602d10817c95268bd458a822e4a9152a1948992f4264a9a48af9cbd44b6b68fa53056888b96caf0d16292d54a8e0325)))
(k 4 7 0x20218a80b1e3e7a850a327aaa64aa3))))))))))))
(br 99
(br 132
(br 121
(br 69
(br 100
(k 7 9 0x809de4aacc2556625485c15deb91fe779661c6322ccb580cb4988fa809314a8f74157218430a5c4ac555abd0a380830acc2e50248c5632af05aa3c939414bbbd2a4fd460ad77cac9b931a3c2e0a4c441cfc41c543be7eb316a56a5e5ef5)
(k 7 10 0xa34cc644c93e57aac4883b996998290722556c52022544aa455618a9924632465311ea8c8ad98a460abd12a1ac95938894ad0711a41e233920283c9c8090e974c9071ea88ce45692a5351283c9c2361a2666323e331548ad47b95e6588d2d45e9269712e8718a7928c4ae2af78c888cdc24e4e85cc44bd960de4bcbd37858bd8dc641265b9f96627c6f8a93f55c5e9f427e7e27eae934bcae0ab9))
(br 58
(br 100
(k 7 10 0x1aaab166559352a6570d404958ef3da16b9121868a380abc97855c1c97a0a16404b92b4505de953daf43bd5642d664bc3bc86032d16654825e0295ac94629caf12d3551ab31aa25ce2a90f2afa6e4bab65e216912b60af5)
(k 7 11 0x2bcc52e41217aaa65a404a920254cb57a97096a4ccb2bd3215f0d3d552153213dd7a1ee51a640e34144512918808e32d5060ea962aac88880abcbd0974cb2e5e19489434ad908b943488aa5eeb529244493cc43da458a49c2cd154999627e232b22227d9608d95a1715083534f72749cc57305))
(br 168
(br 75
(br 122
(k 7 9 0x4be3282af4b50bf9b897c6c97cac1e65e5fc2e32a91560d63ccbc99afe1626eaecbcaca0b3f8d85996a5694e2b4b538cbe56c92325a91a4448cb54ca17f494653729d5a1542aab48d2742ae6642d1b97a4e95ad4e2b1)
(k 7 11 0x58b548ca0221a715890112f85a57196a92f12f95c648588a9c656bf5ca4c958234652d57f2b5cc445685aa448ccbcd63c85c95b1958880d6c16b2f4ce329bc2c8c87b5ccad7e13785a371982af42ad194c92f2455a4157a4bc8725e43a656a2d572cb))
(br 84
(k 7 10 0x202c91565fcdc222711f44450e4cb15572305f947238684bd06568ad1b4e2c97a90b25f1b12647cae33151922357e24e561c47d17ef5315570715a234c94662a1271912f46ab5aa28cbf25697c65ea3d56ab3)
(br 138
(k 7 9 0x48c41af4869eab52569892b48e1a49cbf7a8ad196499c4245966317e8d9491c6561c46565a3e32b115e2168d388bd568a3146912728d14e46ab428d5a717ab2495897a7446d5e8d8c96a2748cabcbd6485ecc44f88d275272b13e49c2d7eb9)
(br 147
(k 6 12 0x62ac50526e959573f1562ae564dc53893245965c90647c669a20cab0b17ab2465c16627b20a589464052141457ac5564848cc1423c47a9e32b165c8c658a4ac55707)
(br 156
(k 7 10 0x9aae42bcf6c50d524636b156218ab90af62ac51b190f74c97a6290d232d527e2bcf28384fc8cdac558aac24ccb526323d57a48d8b050ab2ccaf2f6325c851a448d7ab244053258858b14f5468f588972b5)
(br 57
(k 7 11 0xc99599615ac905538ac4c5558cb07155996b12fd6b07131858bf978cb42e6e324b52ac1f4710e28d445625cafe5623462c4418a79479222d532bd919ec5e8b54c895c6428d330114e55946f564857b24b52fd7243462a0b3114daec65626d)
(k 7 12 0x32495a6ebf065589aa8689162c8c8c8f59b87ac64659eb3798832daaad08d5888d48b16467b1321eab12e53a324b92c51a3d522b3156435371ab193d5662fccb2ae0e2ac58afc4ad7e3d59282cfc519961aa7131557230f5316324dd2f5f85597f2b1571b9f832ac4b92f45f8bd9aab465b545891a235222f4cb4cb16467b1ea5c9921eac96aaceba61)))))))
(br 36
(br 179
(br 101
(k 5 8 0xbd3542832b09d49933315c92320d630520e5c853c8e4e14947ac62a20a9921d2eb5)
(k 7 11 0x2fcc55244ba2abd18a77bd45e9315f84bc8e0e1925aa0b2f4ddea7b0bf5c98a12eb17a8505354b954c55e89fa669761829d1af55980974fc1573271625c9c44d5115c8a0bd5628d17ec549cac2d51e4f864a4cf537859d75279b8aeacc25698a54f649c557e4bc7b24c5c97a24d7e891115c9195ea7c3d93349dea3d54988ad52f0b))
(br 190
(br 88
(k 7 11 0xf51560e3153d5272b082ae656a4856c14d598865b54b5809055049b906a4d352f7ac9c2569f9392b16a5f9053d52f499795d11256d24a4bd66f0b22a12f377a8f564897292a682ae4ef543682895a8ad24ef582bbc96836d555d9888da573f257072baaac8e7224e792344451a6d12b39a4e8911a448e232d3736c8e92c5)
(k 7 12 0x4b97e93ad424f015a855d2501156930bf80abc48632cb6a8cb1963dcbf3dcdd8a990f5828f56a8f54356a15e4e56a7b62a442f4c52d65e2d5ee17b155f9192732b52511196a4cc60ab9202455722370d405195790196915172809ed7a5044bad44bab416a7b2ce5e2cca69ed0b82a445065e5fa35eac9))
(br 101
(k 5 8 0xf531458d5458d0462c8c7bc64489327b94158ad4316568ca6213f3124f415c92b48d6305)
(br 122
(k 6 8 0xbd2d4558c506b4baf60a9112724e97c2e8216a8914985911535de979b9272cc8596a9782ac446c29e5f2b8c92b939052c498cbdde4c4aa9319bce495d0616c9)
(k 7 12 0x17f154144ae0ab1037b24bf8a9274652b82ae45f92b8cb545f93182b142fd235885597e992c5aa2c491aad8a17e82ac44692a4ae0ab92325fa0ac549d242fe028691b8c85898aab2330ba4abc648fda090143447913195a8ef123198a85ccad490918a86b4bc660a4154962af420b311df554a97a4ad6a12a42c7b46afc5fad424e57055c844aac95c8cbf09f95c158b11)))))
(k 7 11 0xbd2423262af50f564a0a404f55fa0e3d66e1015797b352342bcc29cb16467b17e14ec912eb17a92717e4bbf45fb157a2625497a6f1335ea5d862fc4fd1af559cac2d5122f4f54b8b527c2d5ea6f09f93cdc30858ad62abf162127a4ac5ea0c23c96b495ea5cf617ef559c2c29e4e5253131413241a7662b926291906b18292320f1149c2245251e7158c546a8874ca5d6acb)))))
(br 133
(br 89
(br 106
(k 7 11 0x152b53245a91143c87bd5195492d065cbd771943d328720251d432a6a389797a1e54aee33210754b52e558f54061e404f52a5929523e878894c897aaf2d43d0e648aac3d56b112fa6a6ea1898a5b4722a4c4c34310e4ccbc24d1337b784a9323d53130d7515bd84e8614aac496a6576bf)
(br 86
(k 6 9 0x2ac3a89ba1f4943aa48795e4e5314863e2ec43a5c829cd9643d3117f5588a64444773d51a1847aaed7e122338e632cc355558f54452eb11324a92e4dcef57897272ef255eac9)
(k 7 12 0xf525556b12d423eab8088d2d412e9338c15724149797f0164bf4554ca8288d222ab06788afd2a26ab13dc1b4969ce22950889956297098a334d0bb37d265e8dc1572194750755cc1449a55922568fae51925a8fcc43d95e43cbf3bc043dc95a56924bcbf98c456a990994b8950ff3beaaab5889110e1d4e6414874b895a332f5da656acb)))
(br 97
(k 7 9 0x9aac458a0abd03d562975e9492cf313d56b110c98084aa5c98c1572fd0c97a8ab888ab1eac97c8bd5342a50e8d139454a4aaaa943ad4ab9210e63cac686ab44ab42a52a2d6025692d7a8ad07aa555297112b5a68ad23287aa44c54940512b5438a1bd44394d449f290c7d56d5)
(br 73
(br 106
(k 6 8 0x8fac43d5630f036a2562bf07aaa61e649d425d5211297112bf58a1c7c992232b14b84492eb11f2bb5fa644557e52475535312425fbe63e1ea2fcb144d0e1eab)
(k 7 12 0xca5e8555cafc98b24750b95f9929508ca5b494bb145c8b94b8b12f4c52e663050bf2ad2a7a898a540f27b878810f6795fbd57a43c4aa2abf5c8ab21e3da5e972fd8b11097a5c49d12bf8099217ef925c2867155a247c9214bd2ea96290f324f712a405319aafc4b91f98c1572fd17a18b3122a369bd621bd72132a70c54665e82af447d192c72b82ae52e3fcef2421e532c504944a2a7cac556cb))
(br 57
(br 101
(k 6 9 0x37a64254deb117a26e4c6a2955887b08f989126f11225e8f98cdd32b5043ad5324bc77a3e97a1d7a9704dd8af9448d52d555489053544ba627cb153247d3112b1523e7fa248fbe562ab)
(br 85
(k 7 10 0x8fa629509558bd45890f3bd32c51de2c63e1e5ea1e57a47c5ec848f91f112f587ac6861ea7922a7cd543a9557cc7c2869bd347f0f1f248686ef88ab48ca224ad5b50dea2c4a69f28090f4a9e63e2555ed514d3e63e3144b5ee82a666216a8948602fd)
(k 7 9 0x1234cad4908ad15abd2665ec90c9578991eac956888a656a061569fac9222b55e9ec1ed153e66e2346491a7cab45ac46469f062c4532265aa3562a3d4989ea8d7c87a8ef5eab41eab54aac45a856c3cb58889512ab55ea64f6bb)))
(br 145
(br 101
(k 7 10 0x2f51f06aa655a26572079ab8c5b19ecab8a6875ecbc90843c057a4844b9675dcbd3212f5e9327b1326f21d62b51272bc9ca86abbfc9caaf1f58aac3d93e8f8ad4c5195a91f6289d26421a7d724dca48b1c66a32f47d6305)
(k 7 11 0x2f42a58a254c55ec444055e628612fd7a4156a222bf3245552a80ad552990c930a2a3255215248af52ead0f60ad4aa5ca93a9392a532d50bf17aaaa545fb162247c5fc448f9053157a47cbf889e55a4051f2bc578eebf6aaac979aa1314ab565a4bc878872665f2b8885aa644cb147fa5ead0c52b43da665f3107b97c6497c057abb))
(k 7 10 0x21d5221cbd8aad48ab24315314c8f954afc3d83ca64f98784eac4995faec3151221ed5548f90ef62a26422b4891eb5118a56be5620ee889c57eab0894556a2d4f987854c44d55f82a5aa874b90f2fc4c97a975d91110f88937255155e87c9e47cc3cbf7aab425c7b94cbf7a95ed55593713e21dde97a5c2c48657aad9733))))))
(br 141
(br 135
(br 93
(k 4 7 0x838adc8e1a8c84ba647b80af412ab161a2ef5)
(k 7 12 0x3243d6b68f9843bcc5588c521a8c88762ac51a464f564ce448d0e468f564aa40c5adbd523439fe971177a87b1bd113d54e8facc28d433da463d50131488b54315193d686b1449113d5661669518aa31eb0510748e863bcc5ad966b19c8bd3d52e1eb590f5ad93f8fc8552ab1724342d6870116b195e85889513651a25533314d97a9dea53443aa4fd0f64bd4e3ec3))
(k 7 11 0x28d170b14bb0ca08a93254617a578c565d04a9c6562ab04fb2c65abd63231625e8b35a992152a30c5a0a32b155bbc2cc404b925592a32d87519218e3282acca0a0a2d4d58cb0d2e2c521415562acc31560b59798d3323233055e859ae4b1166918b18a83f90e4dc8d76b518a4d5410713164743454554e33958aad96ff))
(br 145
(br 101
(k 7 10 0x17a9f13e62a8c18a7b1bd2e25e6627e4e5dcbc558ab5a84faae4e5dac4629414bcc21ab199c8b510d40480ae56b353141ec874e88725e6aa0c4bea27b4c8831ed23195d8b9146b118a1e562ab2a68aad6aeff)
(br 93
(k 7 11 0x10558ab420ab15692b6abdc4a92f2ad6a1ee4aaa5aa12ac318cab58c1c6282c4c587c05463144acc5aa40454922d50b5808770f63bc3d2ab10519c532c52e60f2d18a8c89b4352b8786f262637f87b4c47b963190f22447d4bcbc87d0d5a2b46318a7b3dc1956ab10776195615b1fcbc7f314f69583af49797e2c4a9105a4ab46188d3dae455b16562d4d50b5a4a544ab142c4f661ae60f11)
(br 85
(k 7 11 0x80ac48fa1ec521e7b862bdc095baac61f438f89118ab121f435eab443d2a286556570f568a34ac54bdd8b1107114688962c58fa1a80854d24a09529cb143bcac4453e1dd7e3163f317bb54266ff2930f1f257e1f1f09556af44cd5b8092aaf5885ec9c62aa57e2b49512a62ce42bc794a87162aa5ef07)
(k 7 12 0x324879ee3de729915e8fab487b54254f68891145d0512ac956887cbd07111ae83292ac91ee8292a8d23eb59c9ed321327b6acac569fe0b538cbd1f2f60e3546a8a988c3c5e88d47cbd4a8bd58897255530795b0c83a227b8959c8771d55212aa32b48092b076488f8c92a44a9d499abbfdaa47c518a94ac1c1ed2a7b89588ad46488732552ad0955489528c3252a3cd34549d5fe4c5eed511e56af5869b))))
(br 149
(br 97
(k 7 11 0x4151f2f46484ba63055cbf45a83ac7d92d51565a9fa2ac55a251556bbc569aa2e5fa50d2f1515cbf48f9ead512f2d505a488d25ca97ac467f0f1721ea712e592524b9878bd2ac156d5549732d17a12e559cc499bd522f5115cc3c1c5523d51f43e522b438aa4ea1dd56c94a8478bb4b9c4bd10f4a87721ef538aad6307)
(br 89
(k 7 11 0x4bcab12997c1c889ea1724a94f113d42e6227aa1c435194c992415115c90d3d5aa9397c3c5252d5f8fd1ead510f1187c5c5c8c94b4e232441526b97e95541496a5496b241c4958fad48792eb94c8ab56c9521f495691f5242352b2d6a81766f4cad458aad96ff)
(k 7 12 0x873fc1625cc3e2243d7a7f9ec43c5e962ef3fcf61dcff2fe0eab0b93152e2ad0f8884bae5fa12f0f0b14bbfdaa0c52e65f0f0444e23f8713093a955887127572bf83a4c1bd32588b11626f49a2a0b1ae526ef4b9173fd6a484f7107a9ad4d5105484e625c779fe73628f76aa6439849bbe628a8af9fe7383ac556cb)))
(br 153
(br 101
(k 5 5 0x41c4f9de9709777a2eb5146465621f35f18a8cce5eeab)
(br 93
(k 7 12 0x3fc25f0d11158bd61ef907ab551114986a332f878a32b4d57fa5c144b2a74809734d5261e2c4398992bae57e2c4b93152e13225ab92c526bf8b956162bbc3c5345ed261e2c4b94bcbd86292bf2f48097262cb5ff07)
(k 7 9 0x10711f56a0ec9087a8d7225e1d4e3073556a2d4c943d5a8b0975497a43c4ac1c3d49583b548a90f41deaad648909eed51ee25d0f97c1d6a9b1923e489568f50a97abddaa12a589c454e3e0fe1ef523e7f9dc4aaf60eab)))
(k 5 6 0x1725e962ff22a77a2e17258c55feb50ea315f258a4e2c5feab)))))))
(br 144
(br 100
(br 121
(br 152
(k 7 11 0x8910b3bb4566750f65196696a54bd0859deab4a844a9d7a49d0b569e41ec97588d22554b216979684a9a27f3bcab2fd2642d7a9d0d18c85f994519054bb44859de49cef9f9273bd0b68a5451885a4e768958877a54859de8955841c644a9fcef1330b598551466312e7f42d5a85)
(br 72
(k 6 9 0x22a59cac59d844a8af4bc2bcba8985859994579dc8977c345a90a07b57c8cfa2bc1ee467d0b59c849ced0a28cafa6a249a14eff46cfb31c644355255842e76750fe495fe85a1566d1)
(br 62
(k 7 10 0x126851fa7f9de3dd2757a745260a346022bcad7e857bf486bbd3b3f2767d842bbc778af4e97d5615e573dc5788cabdde9d3dc8c23280a766a12691c650142a249f9fe26549778bd538a71fa82cad0d4dc524eeef56935255529712e308d120a7ea1725127190ee68913014287725c5fa5552b3)
(br 52
(k 7 10 0x852744ec34429524ec0425ca34288abf50d26b014e89729d0d5aa241fcef28c974284352e751668554b4454a162fd0b276ef86877a14792a6021deb129ca968a540f24ea9c435194eabcf62a5664ad1943454477cfc86a16793dd252e2920d749112a79dc6546ad)
(br 42
(k 7 11 0x10524efb4ad2435505a4b44428992155a48d1544c642d5121327b1063ba5c3a90ab316a89268ef50ca4c9d2b011de5493a2b4f23bd2a2d5130d03da16855f8b52741ed7e852c828e02852742fcf659a64ca4acbf5847d95285d252a5251713215d333dd0b1922b0b5683d9014b86b1fcf742d668568880a162d6964662aaf2562764d18cfd8c90b80a15136d)
(k 7 11 0x8b56885d252a216ad3442155b1915a4ac352e1a2a90ea5a9aa85a64950ad8c8f768a028559919434405fa77cbc3ed0a5aac4559261d55f0b4489d254ad0ea2b49d4a855abd6a8911643419507194e92a465131515a5496a4aacc8359))))))
(br 125
(k 7 11 0x2249b1126330c5e885af4af3d9230f6bd8da644d95661a862369b918854c44eccf2508b3197b437c822a635ed0c559871b4485398c8589f91af485a46af3dab4215a25693f1ee9f4ed0b30cf615e9b2aca9a2e29e76630a1abe1654c53a1743559cca9a7614c678ba0d12fd091b447ea250a26ca94a85692a4649b4289554ce45f9192a5ff253f67626c45d1256a7c3287b455a2276fd44aad5ea3)
(br 133
(br 126
(k 5 8 0x47c2156610a44932b38fb442a4af156a5ab5f214b4dab45597e2fe969959c944b92d4bd6701)
(br 106
(k 7 10 0x29c8c9f4989de52e92ad0fb011492543b8f6995987d20298a65564044cad440a1a4aaa53623280a14a94993448d5a92923868559dcbf26e02791265589d2149124e2a0ea9b0ee2455eab9184ca1566d1)
(br 86
(k 7 10 0x9f21e7ba1c5497a86928f2f925c8297a5785d254793bc8c19c9a8d8852d515a1892a0b3126277c8cf22467768aac8292755877aacee3e63ec308ad0e9250dde52c57ce52f49446d0b312685490a9b265a2b3)
(k 6 11 0x2028913180a4a9b24ac3131269a2b308dad4bf988a1c050d46531262262b53bcbe464051923f3115ed107768c9556152974989290d495318d9340af47e97253a9520f637a36929d49342b456699))))
(br 141
(k 7 11 0x1ff3312e244971844bad4778ff54e02854498c2a6028c83dabc80a15df230fa255aa2624bb5444a62ad8f90f12a92bfd0ac3057c04ff4d8408a726cf644a74858c89723280a24ad7e842ab49554a8c7f9de202a9968ff0fd3d8977fa663e07b4cad43da44a957847e4a8cc14fd1a298a4a49632ff1197fc050ab3)
(k 7 12 0xff8c9dea1ab44042be02869edde7bb543bcf73d880a1495518ff10a57bbcf7568ef0f64dbfdaa0a9569faf725e2a55a26ca96a8771327b7ebfe56b307ca6cef0974db5452c80a5d36a37f8852543dcff3be92ad1197f9de3fcef3d81a2691e69a3abfd363bd56d59184e9ed0f045bbc59aa65eff1fed51a2568ad77bf656c3)))))
(br 104
(br 125
(br 121
(k 7 10 0x264264f62652ead0831ea3d4eac3448751ea9f30d2ea909593a7e26e9fa5622274a97aaac3e84baa52a1063bd465f0ef51a241fdfe779ec939de974281fe7e7b25c42a244baa5eab11ea27677272448e2f54e8b112ec30f6bf4287a8eeab0674b6929d8671ad2d9fa8d52a5)
(br 81
(k 7 10 0x2b6b19ca230f0ef2933f7b93f222ef43c8c529631714a2f8791532d18aaf18a3dd531191a7c9fabe21f393f67614a7798b3913b44bf55e2248790fafce5ea13215512c527e2a69e2247ba1a5454a9622ab27e939434461e44646c3)
(k 7 11 0xf6af15657d0c9ba66a98ab0ab91a644595661a94ce11d62a643d53e4ca244598655a9686065a1a941fe8648d8a30dde85a145890b4a90b3bd5a793dc441ce1627f5310657d0c7b4f89ba7f110f6af5589d2a4ad61bf48b9fe264a52ee46246af22e91c44f55594f43c529434dc3fd3d2b1110542bd5871b)))
(br 121
(br 95
(k 7 11 0xfd0c22a90b3caac2ac973c87b9ed0b246a342a642649325daa50c3d926958979dc644f96649c2d0ab128628f050f73dcb6161ac674b4f78ca943f9fa4b4932ad2b1ff3b8c8a590ab314a9385a74a5a76518850ea42a65662cc895594b4ed0b1fc85a1cab2769693b8ca8d4aa9)
(br 85
(k 6 9 0x42cff0794a90b4e90b54882a362a616ef3bcb493a2e465fe404ff4150b77a4c7e8ad0f2952a53e1d49ba5496a95df1114a4164e1394a9e49d778a54b552f5)
(br 130
(k 6 9 0x3d9e44892e1fb2f42d0ab321621493a32a4a5d86a51221a50a2927b27c994b895c44c30f6993cab43bd2e236978c877cec95a36974c85193e5f262859de7b13b8c9de97262ad1f4f2b1)
(k 7 10 0x3fd627b09397acc4293a2cd5258cec1edde808d5868ef8881eeb63f4ef8dc0495c465a4cca724c4bd4a6acec2c50a4b54a275aa4b6370113293a7695853a74a96abf4359261ae36958a515a1ad5253b545290ab19dbfe3297))))
(br 133
(br 85
(k 7 11 0x1ec3b8a949a9420a754989d3bacc5792310f47d669d2a4ef1b119265224c4f248cb3246793bab41ecf254882acd3250447d8b2d44bf44c8f247e1e3bca1abe4614a49aa41f55e498b348d313ba76321e454d4c296ae1329d3d9de5ad51fa24675254a55482db2b4ac8cf311)
(k 7 9 0x4cc8c8c861a4459a155a255fa2152325e2154a93092c3c23cbd0ab34c87e92f3f5267b149568bb4cc8cf305132444d522292a154a2c41ee46995d835562215327b2227ea242653a58488a4b2d42a9526294fd0855284ed27194eb541dc19696934e9521946724c979bc3ba227b42a6566bf))
(br 141
(k 6 11 0x1230f6a330c137234c84c9ec9f5189959891232851e587051463be464f8d5214f5123465054cacdfe3d50f61a5c2a44e952bb9695e8895b8f87915b51a244888951aa5ea48dde0b330cef1f3d5feab)
(k 7 10 0x2b413a48abdded51df1103dcbcab879190fd82d4dfe29c2143da75aaff3de46b30ab7f84991155bbc598f655c3c6a905498b10b342a648c8fd82a4ea6ff95825b2f4c9ab01262214998cbdc3195a1664b8f6856abfe46bb11148d560f2ad2232382888c15ee4647ec145583ca5dab237f9434448f8f56a87988cae1ec3)))))
(br 88
(br 121
(br 140
(br 82
(k 6 10 0x2bc5193e52d2621c9f24e921f55e266a329c9f2bdf6790874484295e7b53ad41e444a0285a493b57842a1d660e26121526bf0f63881e6927b538a49ed5a97)
(k 7 11 0x17e49d3e852445f96a8909da1507310832fd0a5ac8c998ffa894d9da5a8da5c2448514eb58282254eb565a362a3274ccbf236ef7d98c41893b54b50ca56a16b24887dcecb5449591230510b27695c36b2d528e3fe76f54b82fa1457a7649d6a91918bf3eca3a76ff0934c94b41c144988325d3a20ca397c41ced0a15d3356bd66279))
(br 84
(k 6 11 0x14a9fbec4292a2fd4a2249517f1535682354a53c8714acbf2256b0d12a5296b010958eeb35583eacca55fc941674b5f838d453b5a892bfe5a22497146a50974188951cfdf6f5)
(br 119
(k 7 11 0x5250d21ad5404b4a824452321aa4d067e07780a1ad515b2522222286a5e82f53caac27f1132c32abd2252499202154afa4a250a0cb395a53a404a6a6286a92a50f652c94f2fb0913e90a20d3a57885a48af274631062b52e55cfd32274a54ac80a62650a5a49f44ed0a65bd41468515697a4ab4f30506589fd85066586857996658087da230d19701448a514b41a5c4ad1b88a25eab5)
(br 133
(k 6 10 0xf29695eab15e265494b852c35014c4a4ab4f30508986a02b51255253e14a1e5129f2be2efb0fa2d51222422692b52692d16b4925a5aa254a14b4940428e7ba154b3dc94f2bf)
(k 7 10 0x5ac343d4ad9fbec828ad4296b4915a0fa56c14b59fa647aa4a296923ec7fd2e6248c56cc486a4a988ada4a94c203da96930d2567dbd52e7912b5f865ad602157253d62245c88a2b3f14a8b87ac44acc567e7f7dd0c4ddea26e7b9286585fa5ad6020b59f88957d2498a4b17405f61eb01132a693952c943c90632c934ccc60b27)))))
(br 101
(br 90
(k 7 12 0x4351921a8cc2cfb1f64be160835dd4dfe1769d0ef3fd56992fcc42be320ff8ca0d3a2ed2b15176273010af3d8ef3fcbe53c6453b15223bcff2bc2573138aed321df811febb4ac8c91a2e4ee162bc99bdc5518c889e5561fe859cc465ff2318d4e892163bd0b44831a254e1238c9c50ea5)
(br 125
(br 60
(k 7 11 0x1192b505122c513950e022458a49c9ca875f8c8464e28509f3fd0af59897c859fe464652b4c5919ec4647fab64a1f4a3629177abe48ca6250dea1fea362a249397629858d1ba1a4e9f3188724e9f3fd46a5)
(k 7 13 0x2542ad464f9177c8ef3fd1744880a6299247190834fbe48b9ea80a3289268a32c696a369f31841a6448dfea35d93318d4a8515e938ab7798a27c7c87344aac579ee83269634b43162f1b2be9dbdcc608337c8c5f5d89998a870a6319bd4a910f620c875d94a9d))
(br 85
(k 7 12 0xff2462cc3d8e63bcb4579ff234c92d7c8af50462cb5130b24e2247d2b495b490132a821669982bbc918918d91b7b98c1232785905214f52167aa0aad0bec598877bd4c54484050b6287d245aa82bbc3be0a62bfe460ad8cc94f50ff8cb15f279)
(k 7 12 0x7924491926851ea9d3dc27662488a310a91275ea2ee46ff10b3bc1dcad8589377d2449c64918ef59a650a4643bd3af510a177314ec8d061270b15a2b532628f54187fa8c832fcc427c9da1d464653903e8ef2b7797385d249cb1526a525e315fe77c8cf305))))
(br 125
(br 81
(k 7 11 0xe28ca147799454bd41ecc38c8c37aa9c3c93b7b8ef579433be2248cff45e360e2809de7952a247f8a99da02214af14f3b8c9011ff192322ad52f58d8f9115afb0d1729299bfc8ccec3d94a45df2f5929f41eaa749479318f58c843c3cff44427cff3cbd4e257ddead1114490f112af15b87a1e76236854b4968a754c440ae9faad0a48abe461e4449aca78b89dc95fec5)
(k 7 11 0x2fc2f686f92169da864aea67b156106c58ba1618aab42e6630cf91eaa5186314f555a247c855b14b544a668624a3ddeb433bc92c2c4fd569da1691b14f71126625d7622323222730912747992a22c33d885132449cc7ca3288cfc9d07b9298a7a9e44fc9d558f53cb0c7c94abba1ab47f863919532b6a79119fa2e631ee4fd4f31c8d561253e92a2a5ea29e3214f0f44a147aa7e87853c65fe3fab5871b))
(br 133
(br 93
(k 7 10 0x11b429aa9712624659a660a355567d0ef5596a354993292f43e569516a2cc9392892cb42c8b538879274fa4ad25aa4950d88afc4353113a294d53cd264612a52a4b498784ed26822643f9de97d260a4ecbd13a528a54bd244bbbe32ad)
(k 7 10 0x3cc148292d62a5c0f27b92afc8784494a851e57f1101e58b194b879464f75fb5446c9d4c92f0874cc6d2e24c4154b4c89954934889aaa55facc3c96a21a8cc6d2e4155ac31322647ca158a0bf92a64d53e880a151144892c3d414155a18b110b392a645483e9dcbf4cb5482ab49a232f91ec62891a66331b24b11025d8b1d1327d24646d50d51f27d4c4e23544cc94aa2369762ab4f2ab))
(br 141
(k 7 12 0x43c80a33230ff8c9de9724648d8a3d4a93bc3d50ec525e7fc64808a58c9432a5ea56d8a89878c53d5014648c88926480c658a54bfc7fbbd2ea31014144ca1c405194cbfd2eb3097415fe2027ad0c7aaa44bc661ec3051a46c5247193d8c5146a9449661672543501143448a959bd4a19671987889264598b34cc6492a327aaa49197347d46c57f888acca0946ff15e88c8ddeab)
(br 93
(k 6 9 0x80c8c50ce254cac989ea246d53f892afcf5548978856ac8c1c65e6aa4b2b8cbfc2a42ad5b199593107da4c6646f71110274f6ab61ab656ef)
(k 7 9 0x4051921e77b14879197f87ba8ddea1ab4579462be024061e7bb541227b18a56a8ddf111ee77882bbe961fed5444a39d94335477c45562a449956f7125356324665eff95acc5689707982ab6961253ea8c43cff10a88bbe46ad558f53bc07b53c3cf21ea713fcef55ab656c3)))))))
(br 84
(br 90
(br 121
(k 7 10 0x43422506bd14a42cff59841911599c61a29442acc4297abf808b356d44214bd5f885448714acbf2923be228986911569d425c898c8ad13252c641c54a20d330d59cec30d0e0c338a5c46d0ab3a8a76f5)
(br 141
(k 7 12 0x10f0b38a1a7a842d0e9980a945e93e10b0152c8ca7a1a80a3248d0d3d442c054abb26643442c04f5528474c685448ef136448e24ac345ec049dc6646ab21a7aa02448854a9112255ac31fe07743b5421c6a852644cab6322acad10ed512a42d3b43a661a21442896bfcee99808872acc32b5eab3)
(k 7 10 0x86a9452aec7b9769590d85acc619562ec4fbec48e3aab628fb2167dbdc7d92385a661a21ec31564f93f61bedeb110ff599864061642c6710e5593f4330df6fd2164f8a4c45763dcbb1ff2b2223bc2d6642cfb4fc7dbdc42e921df6152623232167da249594985acd86ad12b30cbb7f8a510eb325e1648cab2167baec7bb0c4edfe85ace1a25d23246bb13648b0c85acd5ad5)))
(br 106
(k 7 11 0xc302ee569552a4c569234aa8c0ff3d696c32ec598b39dbce32832165698a42c3bbcd1b1e64d9e49da370f8691b1868dc3dea256c31871b18649c2c4e94a56895a76ff7abce32970a5268f92cc7ba964a3cc9b29442eae1dea52ce36799c61a14b252367987791c352a42cf91df230ee0ef2b504e21ef1b12b49c2d233ca958a3cd1109330d2b0f21e973e487acdeaab)
(br 98
(br 85
(k 7 11 0xf946cb4a5a91a7e18e36892167d8935292328633bed2d8883ca32969dc4ccee9707d9de968f31d3bc8e3699033a4b4109739947a1cb6164fc6750df606344d0e36fd0504ee95071a0a1c7aa32971197f94356e1e77a2636277694b4ff27c7f9399d8afa249dcfe223fd3b42d0488be5f6077a031d3bc6c475f677c4646a3)
(k 6 8 0xf5439fea50f55050e4fa5c4c833a657e4b8969fa9749c2c0a3529e61e2232313251a957ebb099529437c87f93f1b9189946cf9295761fa9f1f2994187c9fea51f287141889ea45d2396a7d46fb))
(k 7 11 0x10b3ec892167dc3421a92a029b52886a02ab44c6c4954a4997646d257da642fd4a46c30d4a44bee3214afb80bf446d437d97611b44bed86ad0f53ecbf15610d07198a94a4ec538f541becbf22a5287586885296027aaad121f50d404f52b52ef3))))
(br 124
(br 98
(k 7 10 0x4645fc2c91899658cb11649c2d2e48c91925b48cb28c65bde32991467ba161197eabc4ce32f765a255617a2871115ecb28d56890a1e0556539762ed46997da14a19196a83fe63235d810a5dcedff196584d996a513665a64878995fa4c6a9317e9419292323f4165865bbc449419c8e71fa1aae164947a97b4317a992864ca8c225561df5d22f394954a45d194cb2df679)
(k 7 11 0x25c85afc2fe022167d8c9ea9d1763d4f2ad24a2ad0f808cb7a8ab56a449884b57f0b9292332c3c97f0b8093b52cab2ec7fb2c5597e24c9b32cf30b8ca642455a26491ab5763fd0f61856c650117f258584f82baacbb48bd41bd23150de7f95e2fc9b2b5332524a286917ac45f623e9712d859ee464f724a8cc2d22ab23213252c669e48ca1c5d0b4f9311073b7fbed96bd))
(br 128
(br 90
(br 76
(br 101
(k 6 9 0x11b52c7f9e642e5a2947b0ef0b828971ec897dd6c7f905859172a6ff7dcc47786f1fca5a72ff13a3cbbcafb38a79fc3b93679cbc3cabc4288726d76ffa886ad7c8e9aaef0d59cbfcbf23)
(k 7 14 0x25aff0af4d95643cbd5dc8c4295e3fe3e1234daf57626d193bc96a3eff59c6c448fd14b433b9761194b666a528ea1aaea98ff43c52cbcef234d81bd161be3611f43d365f9349533a14398c2af0ff2daaca631f8d8a590a30a965e4b5fa7759c2c8ba163fc4e5365dc8e36fb08b4490b3ed7e2543dafd7a116952cd5ef3))
(k 7 10 0xb3464328a725ca515eb38c8a52ac9f1edeaf30635295610a38a965e232f33d93946616cb15e3cd2365b545997a3bc859d50f558a9a2efb0735e91f559670b7e8a50bf3d956af0f630ce2f507b9f9fa4bc3dcfcd65faf43d91617e7b216a38d68b528565f68b55a15e63fd2342c3dbcc859e66b29642c7f9e685d96728710ebd2961ff0bb38793bca99c48eaa6fd2faad9689))
(br 94
(k 7 11 0x8caac8288334a32f325a12e52d3c9f7d862c8c62a5ca58cb2c7d90b18d5620c97232ab0bf52a745590b7d8632963242d7e857989725aab0634294afb658bf15649d1b2963242d7ef30a58b9174d5e62932785bedfa89087cbe4613f23658cb01de5ea549afe16232970f665a3693a3285c14a5a4652c7b85afde6216a52167b1233fd771b13e27d0b7fb2c2962e85bf43fd4e1ed5e1ec8925d3e5fbcdf699)
(br 98
(k 7 12 0x2ecfb5293ea30bb87b5491a3222e7fd4d0b0978ca7df6cb25a4652d21e96c8d762ec51cff3c8799687fcb50aab8d8bb05294339a46793b9190f64bcb50aab09121a43e727952a4e163f485a4646dff2d7d9230ef3fcf2a510b829170f3237da9c9690b07785bbcff3caad9699)
(k 6 11 0x79a160f2cb91aac91a170f1e62ac13665a92ef559e64646c3cc2e1e177233cc1ed267996687a470b5f8970a32fd0a2acbb176793ec8c12ea33eacc4b87d0ca795590b3cd235fa963299))))
(k 7 11 0xfb2b47da170d10b43cfb2fd4b250fb8e90b1e691a16ef21679cac91c744fde64dca1b2df648c8ebcddf61568afbec8e8e2f30878d9f69191d79bbc526470b86ad427691bbc96c2d2e5f896c2c25aef8ec8c85bf5562167b4fc4597645d46a5216972461124baae160ca89146974f90b1473b48d3f3da148593e917d8cb2a68eaad0b13f7d9ec27df685a5c42d962933f256bb8ec8d6ac5)))))))
(br 126
(br 104
(br 121
(br 136
(k 6 11 0x18b2d24e3be5a46e324fdf6a313f10b4f91b1ec9977cc5561532d29ea3c6c5beb33f7da54f711913e55cc64e8d8952b49896699126b995c149b854cb44c97254cfe56bf)
(br 140
(k 7 11 0x2e44b4a89172f14e49cde962a4b995a364e6769718a3154e11aab2e526132ab96a77310f7468f73b85ccbc46c950515211b2f2fe56d54984c51b2b4ed1b12f4c93146a9c7f89d2a48d9797e932561c498a348397bdd0ab3)
(k 6 10 0xb92acbf037a6496a96c997898a657eb3263270ef3fd264edf61573c92ba8a7e935f8ab2cca996c742acfb4492512564a1566112ab08d95ace5b172762b2a5bbcb324a80aa65b1b)))
(br 125
(br 97
(k 5 8 0x1271194e89ac1d1554a145593a28c9d2544ac157241d532d25a98905958a925698ab482ae67f11)
(k 7 10 0x4c9bc7b0894d8f68705ca25163dcbf3da7c0f6991c57eab13e2ecbf5598c2a44cabe164b42e4f7110f6af4f90f4fd274b48aa629fc4442d2aaf559cc2a4af8b8f722e88ae482a2eaf4f81ee2257a543dc1556830852fa3643d3f15f2723688d1d560ac95e1e0892bc9d1d57aae7627227e5a9dc1c4ee6a2be723548e9ab3996a2289047512aba4a229dc562ea3))
(br 133
(br 85
(k 7 11 0x12d2b2a49f230e7230e631f1fe9324a98896be5318f81853a56cb354c7eb28723e41d319688fcc507ac90725b1f262839ff4b4993125b0761a541dd3211f4b696992744ea5aa9598839e4c920e98a648949afc5060e27e6264839acc39cc53305)
(k 7 11 0x1ee43acc47d0ec31314c84cabc83a2a98ae52629c8391f1e692ad0ad1e483a3692b96188791f9892d4c4de9959c143985c854cecd72f276f74152622aad2a505618a92148ba774b11a4e5325d3dc1b53242c1566c903da65764c49694193a2aaf15e3e5154eae5261269d2a41ee9224a98a16a24744950b319689bc742ac952d1ef31a5a6566bf))
(br 141
(k 7 11 0x25c8d12e405928b93ea30974c8f745c82bfd1a45c42bfd92b312a23f07132b38288b2a44e8f2649074c87d5497457a7c8888fbbe628951aac2b60a25e9889da6c663e5342a52aab4145c952f79689fc3e22c3)
(k 7 11 0x2fce62a477c45562ad0513a4c9075cafd261325cc14649325589949afc3d888cbc82ced0e27682c7d1155c3c2d93f4b99221e1e02fa1533515fa0aff10a4988724d922fd0543dfef7598c92ac4be32ff097649570723e4aa5f0f0ab4a8c9092324c23cd255a4b51111a935cc15872b)))))
(br 100
(br 128
(k 7 11 0x1538f97b5925eb330c8f95e42952a317a24e5ed1cc33d84a61e8d8a393a3aab15e5ec5d12fb11224e0e22e9330c8bace5e26a96a244752d42acd7f0b0a4d2e5e16622d132f1465595ed58b92f2fe1625a8715ea325a8ccbe36f3)
(br 160
(k 7 9 0x7ca14598f9558f35aa24559527d0aa5a9aa4bca323af73285995ed53ea045488d9eea9428c314e42bcd6a14e44becf35e9c42f4e241c85be430acc26cab30e0e216bf21d66a93ec9417a7b928fb45461c3c2f6b31b43885acca4b0c8ca2af3978851670b3ec8abcd7e15f1b3cc9dbed46ad)
(br 64
(k 7 10 0x1391179c905948fb166f78ed84829ee6192f23af74161679d248e92f1e62acaf83967053ec941272b59893619154148ac95e610579abdf6414f7126c322af31ee82c2c518a357bee727cae4415fe4bc42bfdee4bd861f43ddfe97acc7bb0c34972a38d93b276a327e4e9174ecd653c1430e522ae56f77d84995f291264295f2f2a33b1524ac51c9d3bb88b5356a34d13b0af24d732fa8c55e719)
(br 56
(k 7 10 0x8bce42f637290fb46cc39487dc5d0b9cae48d8612a5395988d214a9839f3251ee6185e8a39dcfdf6126b3799053dc4298442aa637191157d885d260e1668d2b4852f64a2b442af42f55a2f50a550975a8fb30cf3569a430cf3498f9429f6321e6599f683cd45e96624e0f2512656c549d8b396ad57351)
(k 6 8 0x2648d599073e4b33ec648c9199d8f730d0b1158cbce923ecf35eab4619e6858a39d90b22af3186859e67d498f33ed7ab9)))))
(br 92
(br 128
(k 7 11 0x878b35a897c3d871b2a61e61e037a5532b330d6a0bb4a9315ed4c5e8cb355fc2c49c9bc6c5797b2f8c9190895ec5c24e970b5fbcc46d46a9a1613a5292a7b618bf31425cca17e7325cf69512a5f93f51a96222fc4fde6a31469f578a30a5c5d0e45d46a565841c5d0b30c3cc834488ba0c9aa4af330cca952fd7afb)
(br 136
(br 125
(k 6 10 0x52c5c295163dce70b1157b8bf3dc25d1753318bf414a1bdce654c44a2a82c5d0645d469f1319ca2a4dd478d83da245708d12e7b5293e6b9fbcc879318d9059584c4ff1b07f82cae7ec3)
(k 7 12 0x1ef3b105498936598607152a4c4bcf641526b304b91a3cd260a0f2a724e5ec387cac45c54ace6e21d2e2cc4bd767b8790f61c6c4ad2e08759ad66e08ad465f2b8784a92d529438aa4d7f0b12a7b91b28cf78c91909f45cc51b11616d6a24cf213e934bcae0a27ea88f21e55149cad7ef3))
(br 152
(br 125
(k 6 9 0x10ba5a0af320ca313e1ce1629495415872d10b798f30c242cf359217054fb2c0838ad1d3e254bf0f64fc15e60f282a7c45afe1613a8715a9514f4ec1586bd)
(br 95
(k 5 8 0x1fe7ba4c21ca4c1413e9d38af4449ee9949c2c474276571542d262571542d7af3)
(br 130
(k 7 10 0x24d1a37906ff41c13a7bcbc276a64fb2d261ee933fd660c23c8e2a4bbc25e3f0761cac4c8810c53caf6562f446a4c1268d25e574912a4693a838abcc2ce7630d7a27d9641d371074fc9ca4cbd2641c38a3c9f968b1a4c27c994996661cb63f0b)
(k 7 10 0x41c61c6c6190e4ac2c30c61bfe568d8bd4ede61e6438cb7ba3443af62a32cb330c65bcc24d96618cb79a5d4a126bb32c65bcd8b191fe8587ba372f12d7bbfc47d330b59885bdc85a1d9647c4acb586b5))))
(br 168
(k 7 12 0xf35fcad0724a24cb39592b61c3c5e986fb25af90f749849bdd6617b2f3fd862ccbb30cbd8d8ff1fef76589f22abd30df60cb27a9427acc95a76970bf958bd97c55e63cc518b33cd4b3b10e3c94acb0c332cf33e53a3ccf952a4cc2294659e66d196b509727de66189f65926790935d91b6188aa0cb525de72f11b4b9f6a3236256ff659f62972f46d2b79bdd0319)
(br 64
(k 7 11 0x11f4dc3dcff5999612eb38d92579c1416a46ace561272b61c3c2bde661becf917665966499867993b20c8da5d463fd1724c659672b0b37fc6c9dbec8d8a727c9395bce0a27c95bfcc3256f37b89f30c47d8627d9631526790fb9291f32d4aa32367d8469264fcade70514394a7e3ee723ccb395bdee319)
(k 7 11 0x3eccb3cc7daf45fa4d5320a8d1075a9f647d1b82b0c92be43fd662ce3616aff28c2f67705126f7658cb1969f0ad274a7458a941af5f60bd24e0a5f89f7bcaca597a65cdca6cede623e96c6c4b96a47c9382cad8719))))))
(br 128
(br 84
(k 6 9 0x9714151aac24d2e20f415597f0b12e13e8ba8d4afb0bf52bcc858c37d89797839becf35faf41e69f12aab30e3a216b33cc619e45998679cbc79afd4ab5)
(br 76
(k 7 11 0x14659a5c4bd66b512a51aac21c4d9e61e20e9511f4ab555641c4be62839cc1dd0e47d0f1bcaf4aacd6a26226b0f2a33752c5dcb56ab35fc2c355562ce3214a7921c47512955a896a6ea5c2d7ef32361565fc467e54d0b4b9114b5395290b45c93c65aa21679a1cbf0f342d12444f6955a90b16a564ca2367b79906952fd7afb)
(k 7 12 0x10f3ecbf2168d8f39390b46d0f4290b8f94b65aac28c955590b3cd7ea51967d94929452c5c59a1e1606ac5d271172f24e96c2e92a5798cb1e74921e9fa3647c8fa2ecb23647e1677a5a1c7d850c7b43eb31f2be1679a5556b52a66591b1275faac2d6529ac5df62d4ab1cc93262bf85852ad4294d7192222d4fb8b8ab8da548bafde6bd)))
(br 124
(k 6 9 0x52e322628cd2cf75e93752c1023cd2dfe7bc658acb0b35f847d565fa257a262ab2fd5a3dd0f13149afd8b0b)
(br 84
(br 136
(k 7 10 0x4ac8e93f52bec2256a3ec7da2421e36b36a88dcbca31e6bf0ab8d93f7dbdc28cab8d9f679a254b19166186b52fcfb8aab411d55bcc2aeb2fb9f90b1471b4b8a30e24a8a0bed1f46546465eeab13f7da164fd2d79afd4ac5)
(k 7 10 0xbf1a43dd565fa9430cd22fc5998679bdd4a9dad47da76d50fb46cf31ab3b43946494c5475ee3fcfb1871b276f328c418c555894a6ea54756af7b0a0425ec31fe7bace562967baac55acc9297ac328e3617a9f13f20e852bd8a41ca5224c55eaac5eb0df61aab32369dc55e741))
(k 7 11 0xf717e7bbec7b97f0b0bb25eb38d8897d8b379c645991b3ec2fd670b98a547d84fbec9b93ef38c84fbec5f93ef317f0b98af45d81ce6f318586320a737d85fa5ca4cfc8297f31798f342c7bc7485cc566ad1057787b92aab8d87baac97126bf85898a0c27e6227e7eab256bf7990b27cab28c3be5a42a728d9ec5da72a523651a5c2f47b25eb252cfdf6c5)))))))
(br 138
(br 104
(br 125
(br 81
(k 7 12 0x5fa9447ac49f8bf2bcef7b9ec7aa229692d1ee52c464650ca932415238a16722a622b12325692d3dd52d59da1c1ab2746d0a2a6224b454c44af414a4bde4635442a369698c7aa5a7125aa98ba7c2a59209534aec5c9de6596a227ab0c46dde548afa37271174ee5aa97a9193bd5eab)
(k 7 12 0x48c4f962850bf4f976152bf2bd5607aa75feb127cab41c1c3255ead0f75f91620d62294ad13641a1441aa53e17ea50f6952b4a955c444184ed2341aa5ee0e255a957e1528f25cab1ee2153a8358b5427dee828f76a842c1c2a5eed59689541dea2a44fddf050854f93654bde22c3))
(br 133
(k 7 13 0xad1860c3490e2b949c1c4a8b324dee0f637962b306f8386f23e5e0d72f6aa4e762cc4a88558a4e2e10aad0a8a92a5a15270782b243553a21d52266a5096ccd4b110854454ad54d8a508752c4410e852bd4a4eb5566293330a530898a25193250a464c94e87b1c438a75730710b110c94667643896a1d4a3241c46b9da9b194eb5526bf052afcf53895a126b10af528934eafdaa13e57ac44a94a54afe22ab)
(br 97
(k 6 9 0x1eaab085649aa4651f3d636ff1568c88d956b14bd93071562eca1aac88cad62152f59791f3d6970f0969358f9eb1b64bdc888939df1141e5610b1923e42c1e3705)
(k 7 11 0x3250504edb4e2bf49911162a955c1cf711155905172bf3dcef4983d53ab124c43926970ff5888ca74ff49afc43c54afe0e7faae66bb04d85896d3ad57f8b110ac93fdee1a493946854447bb5576414d52869292d2bddea31df1155c8c166ff4b8568f72c50aff1eea36487f9eab11ea579dea3415571b))))
(br 100
(br 121
(br 152
(k 7 11 0xb922485a545192f3dd4e58a347a8b12acbf498933d51a2ad7a7116653896a24448e29358b54568ad6a89596858a0cbf254b94985fc957a9d12a388b16a8599c46aa244e8deb9498a314642d2aab13f4aac5ea0714aaad7a910e20e244a8c498fe85a55662fc892549f9c5560be8127224c971eea323ea27122485a4e9558943274a1a2c9dbdc99c6d5a85)
(br 160
(br 122
(k 6 10 0x2b4b128ca72a24b6870708ba1a333314e3891b2f11e5f88f97c2c539064a8a315eb1a4c9c358a324e7628caf7d9251c6a216251bee4f3f)
(k 7 12 0x57bec214552a52a2c4a97dd24429265e8244caaf2f53b418bd2bd4e1847b9c4ada4c642b4c20bd839c5232508ccec933484aaa4569126112f7b8bd8d9c6b22249fa4c4aaf44790b44abd230d11942e1a21a9123286a75262757a2c4146812764a28d5a612455eb9))
(br 168
(k 7 11 0x5517a9108f58922214bd17a5508f588a75a89323d5269152429265ea44e31911a4084590a588e255051cee92698cab442e562f45fabdf62bc938394913a930ada4abc48af632b9047aa4ad4684191ea92b50e2a4ad25e5ed1a56a049c8ca8ca443fc4191f2f5495a7151885aa4ad10238a357e2b46323d62f5)
(k 7 10 0x2bd812ac649d88d30e521468d42e72f50959287ba4cbd11b7b946af8692f42dea2bc46a5ef5948a5a76ff041a3546af21661a3c2e47156676224b925a7b9c68e3de87818ca447d8429c64a15f95a1693112af8681b55e8d5c87ac6d2d2744688d41912af041abe766315e2bc85a4a5a42d1b7a8b9292612447a8e2a99da3e32b1))))
(br 125
(br 122
(k 7 11 0x2b48da0e9b2362c60eab0c6254bf3dcb14785f92aab838712544087b3892a9b0e25f92a58aad5b430ab2a4b13de0e8315a1533f07f98c6d2a41c21662ad7b842ab48f58b0ca1a663dc879d94346c54cfd8650d3b1173314e54cfc9fc6dfe49446ca4489629f8b18dcc62ea3)
(k 7 10 0xad1062b50e58b546a88122455568ff3d89ccccf743a8c8c8b19288b5687baacb1418f91257c8ab21e7f192de21d3a4e4d59f9ef31519070aaa3494519628909b518ab1628328c58b0e0e95a4a14988bf2b64a3dd331363dc8e364cc9b20e0ebd24a2ac838393348d5a4fc9fa9cf722e9f11944aad46af))
(br 133
(br 71
(k 5 7 0x13b2f4bf414274855f8952c4bf928f72fc4293ab16aa4c979315260ac3)
(k 7 11 0x2cd2518659bd519156254b92fd260ea8d2444c4da48a55660bf26bd42fa2424cb330e62954284bad4a9152bf09aab12e3786f42acc52c97166549be5e2f53e0aa5cd457e9338c1c468d6a8a6248d2a8285e985561fc9704b9895122c55bde928508d409625547545cc2f515230abd661ee58a0b4925e55bd586ad0bf8c8a1afe9245ed65447bcc49ad5))
(br 97
(k 6 9 0xad3550515a51a5ef51364649b9191f162f548d5a6a9314642054658bd636ff17256855ab6324d50d10b1923286bd636f712f4d8a30ff42ac5562a32f2c5059591f24a853d63707)
(k 7 9 0x1ff190853892b251ee8eab4d502a50f2f7b892a926115197a2e8d2e60e435250b16a8a725a9b51bfcf791acc7fa66464f79185688d3da4655bdc988b17a8b98cbfd660af55c5c7aa1a2ad238cbdc254b99282aebb439889514e4ad44a97a8853d4539735d8cbfd471b)))))
(br 92
(br 136
(br 90
(k 6 9 0xf6bb10b3dacc7b8f742c91bbd0ecb1ee8290b5fbcc3de8641d064cd0714e859172b79a7c7d9e642c9fa36fb43a5e1315250e4f916ad7b8a4bbe0ac3)
(k 7 12 0x3ccf71de41c599870b96a5c235760b3469ee1642c8d61c3c12b0b3bd2e27c3dac4859dea532865a7c57879b2d3e9507795ef33d996b113e61bdd1afb0a34f9862f50649c4b6570b3bd2e07dd3d071272b82bcc579ec58b2c57586ad46a44618bb2b4f346849c2cf34b8c320c95106f712d4fa8df61174fbecbb3cd7ea9))
(br 101
(br 88
(k 6 11 0x93a75070525a8d8a7a0e834e9ee24b2d2bdf2fb01ee6d5293a8723df6091a0e7f95d79d453b38a75064e438acc9ca0a4e6760e35523de69d0f779a451b19)
(br 152
(k 6 12 0x43c2c798ff0a5234adacc2d0e5185295a8d7bc6451d3e1d48d294adac9072b52a28e8ba7d467bbec7b885ce47ba16a1a667143ad49595a1d456a7485a544b926712360e24e8ca750705)
(k 7 12 0x14312e46bbc3ccffae8f342e921e69d49845a1cf313b054f97b1923228df67bbe47d851a763223c42cf78ca1d6a3ecb512621c79a5d4b1930d44236324344166a3cca33de1a5ec64e220f0d5a92712eef0a37dbe4568f324d3a10f0d3e54b1930d045e91a26656946fb7c89f2f4568834ea961334fbed0baca1ca33de3291)))
(br 121
(k 7 12 0xaf24e9592b778711857e930b15e81c4834eaf495a1642cef9c84697a9126a9d38a4e0a1c50b15d4d4e29d0da1c53abd5fcc4518a523d6252495c349122c95bdc5461a54a9406f82a2c673dd228d10daa86147a4a42c4b97f2b14b4b38aae11e38c36769d4989d2345fced0b08351a7c419494351e468469ec8323d3ab1579050913589d58a5c8286d275628309720cda0e2834eafd7b19)
(br 81
(k 6 9 0x13f23276232ff3be46232ff1192a5ff078da5c49afc589311c4b10e25493e6189c9b5625b9688ca7d5efb)
(k 7 11 0x9330c0a2388c2935fc2c5784eac4f713abf5ebec5d858bec7daf5871b0478e26f8289d05338c657e2bc31af45895e5ea0df62c44ee1e4b833a350b82815e929a9c57e935d8829ec0df0b82a4c4b90512e37c2d26b15985eac423657050bd5893f17b1b4ad0b82a3d87071435e8b15d846d3eb52367b89182af586ad)))))
(br 88
(br 124
(br 101
(k 6 9 0x3fcf71fe858a8bfe760ad43bfcef45e468d232969434cca1a76ff2be16779eeab24629e7fc6499855a1bd65a4ec46c5d5efb)
(k 7 9 0x30c24d7f0b17a2773330dea57bec5f9f643c5f9570b27692a66fb7ac443d61e4ee32157250f74295f199192d13b8ca148c93944abc9992d2349f9964af57da8c61825cb6b308d92aec474319f50a2f51148aae4625c8d07ba350ab330c46a22ab8588ca1492a22a89547aa75f6ad))
(br 140
(br 121
(br 71
(k 6 9 0x1272f4cd2b25628efb938fb106cb99a365f2be919f613afb4197f250a75264e48d965252f1f61c57f4385838a1b4f8d87d97e91d3d5f95d44af8670faafa48712bc2a50624d6f4cce29d46e1b3b)
(k 7 12 0x2bcfa9325c28c977a95e8d11ab515a3e8f54187aa0cad1f5de38a744b871419a42bd6a890339073b448af2fc77aac33a0cfa1a4bd24c3ebd4e2a924648d2d7d94713e53a4b4f3be362fcaf15f0d9d98c1fe5f10a4edeaa329c2b50a2d9968708933a4c498893dabd1a32c2bcf6a75a885a143dd0a579ec38a4d7e1514ecf64ad26712b52ea5))
(br 101
(k 7 12 0x2ae99bbca7a86ff08d529232311b7d9ee49d053ee4615646d5c3790546957478584394646c8c8dd1c91d2c52d0dfe5f21648dfe25ef79588f0a32cd0e8d2ac99a468377c9427df60db434ae5e9185e86f236bb2f2468f8591b29343106a1cbc32843a94e3237fd444995e4ac2be1a6f9787b24cab20c499be0e2bc999468f7d8831265190d52905ff3b)
(br 125
(k 7 11 0x21ca38bd91a3c9283e9128510a71838892767d6a8a8922bd286f556aac9193b3fe0e275aa830a7107074290b4947ac6d1e244f556b0c448ab3e83198655d1cff9693f0da9a9532d11e15c872d8d29d9d8a727c3e912ab579253fc92cedeaa3)
(br 133
(k 6 9 0x2a526711662f586ad05f8ad46a150e25d862774910ed549a942f8779f50a1564b8bf49c1ce221c9717e936a89d25c910e27aa355abb2469984293b30afc55e0e82a35262ae8524c46a9af52f5868f)
(k 7 10 0xff24af71562adfe2adee3de56b30ff3de463fcef0a57b87b2addeada5856bbe56c321e83897bdcef9584989338c1cff9d88d35434a8c51bde46bb0bd9193b1de57c8c29cb6ff1de975187b48d3b12e25d0e82bfd664945f29d0724a53bfd864943894e92bdc38a4a2354eff3bd571b)))))
(br 84
(k 6 8 0x4ed0b11efb18647557070bf2ae0e4cd3f7dbcc2ae0e2957e14abf38c94176859570f11e51bed1a08738aecab30c7dbcd6af5)
(br 68
(k 7 9 0x42cf73ed551566592d2fde61973b46dee2d477aacac9eebf8588b9df1b2ba146ab77bddf73110b3bd6a3ec7da1f0b1f68dc5c85a36efb4bd49c8af3ded243c28dee57bed1a30cfb272f32bc7d98679a1691bdd6b49)
(k 7 12 0x42c42deb0f2d442897568ef4abec45de67d8fb83a5641cf71eefba1a1646d2b7789720a7d9655b39053ad43cd0f12efb46965ea24e2fe16aa9850515f838cb1e63ed0f27ef3958fb43e0e6d2ca3442cd2b54a85f8a8bcd2e559855b49)))))
(br 124
(k 7 11 0x30b2c2acfb7ac447da2230d5aa921a449ea3ed5a24a65bee32464ad42c3bd2ecb978ad32dee91102388b330c5f946ab206323ecab1765994657afc3ee8232ca7a35230d07d997413088740c654a3dcfb2821f67bd05130d28242cfb38c6552504810a34b8b30d2a346aa47d95e2acfb65a455ad5)
(br 136
(k 6 10 0x107186fb12d28cf75590b3cd7e4ac943550e4f8f71467bbed1a5f87da1c9f25e247497bb0d6aad1f65f830e7e8dbec4fd0f61a5461cbc859e6bf21620cc37dbdd6af5)
(k 7 11 0x2165dbd426cc32cd0e2ecab2ccc37ba14619570708761ab44ee36106872fea20479ac8329ea2857bbcc5d956224a761891bdc5fc2c2fe4afb478bb2ac9330c832167d9c60e30d5a25c83040ced06bf156f779af424ce23ce823fd0b2a25a92e41bccd61513fde64edf76d1123ece2a50f342cfb38d650e3cd1b3ec34ab546d5)))))))
(br 123
(br 84
(br 136
(br 85
(k 7 11 0x1ab071aaa5059a456a5752d136b55293723f4116a52c661a42d3348c99a7691cb64a7127e2154a3bc8dc3d6a2d485a36d586a242cd378e90b14a83ccd1b20f3b8690b48c48cb64a9523a4ec7d852a1e333314b371254deda8ec8ea21131d295199c8999e73f48d0796b148d9394ec49987371ab33529664ce0ef5)
(k 7 12 0x28cc326c85a46bb1aa9d976832362ce1646c4988759c2e1e46d0b24abb91a340bd4fcccbb2ce1625b0b79afc43d3799949919e646cf309bc34f552c2d6610f3710f4dd671b1069b9072b4893d5498794991a6d8625e96c2c8e91d8cc8d76b50a329411e8328e7e2d48328ddf23438a1c1c5ac8c9f8530f25f97e46a320e1131d0bf6d91a0d3e27ca310e5e88728e533f1de9fc8c4fc1d86fb))
(br 140
(br 121
(k 6 10 0x2d5390d1428ab6292d5a92d272969c4b95292418c469065fb4442ad56616b0b18aab8389317a629ac559c4b952d44958a3a9eab8d8b38590b14f99aae0f25)
(br 131
(k 6 8 0xfb1365dc8c0e3537da36106544e36d49646ab17613e8fc8d5626c92aae362a2854b450e5abd7db0c0ae9b24d325597b0b)
(k 7 12 0x6496b2b16a498d159c2c498b385a46bb0ab919237da8c48d762a2448be9a96b233e58642cc31922ed6a8759ab4156b3958a8a14bd9182cd328d13659afc9196662aae162942c50a5797b237dc941dea3558ab10f49536c31fe46956a35282ac9b5ebfe461326310ec910e1dd32b5137494ef42aad671b)))
(br 124
(k 5 8 0x43c246ab6283147155c8e4b070c999c3420e96aac38afe4b0b)
(br 104
(k 7 10 0x30c6ac2c61a170708db2523186fb83861a3683cd451a9447d86d587ca48582344ccb5670b5f84b577231670b08d7a88dd0443ce55142b0e1f250b329636356521e6bf20efba8859bfcc30a330cb37ab2430dea9dbee730d)
(k 6 10 0x10718659ab442d6642c24e7655c760ef51662cd0708f28d22f5356730d0ab3ee0e2568dacd5a3cd07256b3868b3186559f7077a8bf0c32cca3528bb30e4b0f17641d86b50bd61bed7329)))))
(br 90
(br 136
(br 93
(k 5 8 0x14a479c4952369d90f25a839792d25b31859310958ea634991a6414359cbd0b2332343986b9)
(k 7 12 0x3cd0b23a3ce5232cc397d441e679868a5286859edea25e559de85b2d1230c3d912ab0a5a8b2e323bc919df494342ac9b2ce166589b27eab10b97acc99b2cc319236558ab2ce164b597314c879b2d735d096c65054f90d12d3dc65e610748d3fa8c648955889255861de419671910b21679cb6328911da4a62950837d95679b153285))
(br 100
(k 7 12 0x10b30c86b5448cb38cbcc21ad541d5621ad561886a327b42d1b262ad1224aa5e4be1655c1d664341075157a5b1979d2c3561a3ccc32ac569eab3948ab3cc4cacc91855abe0e15e9959d4632610c37a90b0c32cea3071562558659c6e6220c20e0eab0ab8395ac320e8dacc48bce3285)
(k 7 12 0x4288383aacc301851e5392d389ec292969ed07a5a0ea225a7b46d2b2fbcc1069925e8f079a951e6125e23e628386352a16a2cb23620e0e20d96bb14341d7643495a1aff659e62b58611b42d32b315ac30c342d5a30e0e8da5abb12f86943286b37f8bb85b2e62043c6d0b4caccf315ac3151278a8accc22a2f314b2166143acc8b52b2c2665a41c42d0eb310ea565aee32b9)))
(br 150
(br 72
(br 93
(k 6 8 0xb320c858ff32b2e32b1232f920a62861c94c53692a11b257cae421ea36190b12551c3daa46c9dc3c98c8c59c2d32d1)
(br 66
(k 6 9 0x12ab14947db141f68305fa9b2d63190cb2f632f912a112ab1567d8c8a304aa8e3683aac21cab8dacdeac904cbed5e126464d64ca3479a3685b2566d1)
(br 57
(k 6 9 0x7ab243d592b319255af41f665b1622217257c87d194cb1f3253d4859f665b1632b101b62283a7cc37d862a661642d96b9)
(k 7 10 0x83996b91eac91e61e6b38384ccc616d1216f92163ec85acd322c4f96588d79c643d59230c2651ab36890b7c8ab2cd071fe55b2cf38c93c64972146b16282cdeac99a97a7c87d96679987070b34c9e70b146599870f688919e70724b0b20e659e7191366184cb444ab2566232b112ac955c6c9f39))))
(br 66
(br 104
(k 7 9 0x12327c8d8bf91acc3e53191aec445194f8a8a930591bec2c4e6414296224460ebf4983da5e993241ed32bf59c2c2c4afa963257c58a1e1e14b19162877d88dac592524793260ac3059a6616294a8a16b18289ca34bf88817e6283ac4418be42d2b5facc5fa9632f3)
(k 7 13 0x176255565eb145ebe41565fc2d2a9289893244aad8a065316627fce4790f69f94a838c346e730f20e528a59cc947a87f98a6d98a0e17ebb5989328cc317ef32cccb52d463220e2ae172519624a65aae17197cac483a1620a839de2acb385a56621c47991b3ccfab18c84c6168da0eab2cc8589530c38a8cb38dac5eac9))
(br 78
(k 7 13 0x77c14f9464e212647c2d1b10b49987071f6a31fe4388d42d1949b2c32c8f85a32494e2bb98ae4254b998b24859724950750c20e9311ebb32d730b9882ac5dafe17257c8494f34b12552ce43894a7a94330e4abb8cac416699858932ce0e465e61aa9b132b330c49632f3278918f5a191b236c39a8f38cc1c48d4648d663d5870f0c949986599e70b9c8919870f1264a49361c1c49a0e3e5aa4cc2d76d1)
(br 104
(k 6 7 0x49c2d32af13e1cd46b909f7998620af31ea6ac2d261f67351ac4126952364c6468d51898c8d3224a7aa3485b5562bb)
(k 7 11 0x49432d255ebe40f33bd569598842daaab28deac9049c14bd4f824e169f4784391949a9596294c504ab0df67312625586bb51ae446e32232a3628f94669624a62906f311ecb30c4698aab2785e8cb42df325354f5055996998cb14e60f9469493e617253d423586235ea196931968752c6576b1)))))
(br 156
(br 66
(br 100
(k 7 10 0x10f42c2c64648c1f6474956a63051078582ce16959893b2ad5b1d0a321677a7ec3569073bc46e6283c2d5612a77c6c55c2d66f5091bec3e906f35790524cc31237da8c4188f2fbcd6228c68b0d5a1e698a4652471839348d98c7dcfd560e3493bc9318c95cfc488d65890b49b456719)
(br 104
(k 7 10 0x41c266172544448d0728649acd221e6a709385d966210eb30c6c326e53a4af3528bb13158bcd07191463e492c8d7613248c7ac2d0e8d598631362cd1a8761c3c2da52c8e222bc2db233ea62b127cc329632fb)
(k 7 14 0xbb4688ca467b55b148791b82891a0ec5089416770d21691a0b315594943477965a18896acc5f61767d14acb0b385a8649a341f48fa494e65bec498ff3eaac598da4ce1a831493e9233ee7e2573f5994b0bbc8cfb494fe0e32d4b2521633895bfcfa30cb332d1a2eccb41898d0c1472341e927d7d97c1f4a56190b8e9ff0f8cac428cb35698a4943561a62ccc9bc2c20f253e9316ac8d56234c54361ef9)))
(br 78
(br 104
(k 6 8 0x11f4d43bc94d520e30cf38690d85b24578c346d0b7abec6192926b0d494ee42d5e10ec37ac3c2bc93488ef20cfa2bc79a1693928933ed4b19)
(br 100
(k 6 10 0x2f51e9f994518fa24ca330c5790653bcccb0d186ad2169521a48d3185923778339266511e9f9f6330510b5684a93b56c2e62d5)
(k 7 14 0x49487b5441cad91a1e0b330cbb2f91f418fb23cbb779966508f5797a5994f52d49838932f67f2515a32e622bcfb0524a21679a4ce21e6499947165a9632b124a878af32df61b451d63492f43cd1aa58c92548d071270b246ef1e62ce1632c61af4ce3e94b4ad0b49c660ab9)))
(br 54
(k 7 13 0x3e4869eb1110b41e4a88c8c7ca225c885abcf568c3c2bcf568a22fb10d58c141945797b25051abc933ec14a50fb51b141954a3cd8acb58851996c55c89368c643e847abcca2768f9961a1df0d4a85ec660a26a859df0d6a8a3216518ef42daaab2cdeac9)
(br 30
(k 7 11 0x6564c3419593190af3e95a324fb32b4459a1a235a25ec943e91964883c342ce1a8d5c95a434ad20eb95ec142acb328d92f52325e9f22b4a33eda2a51467d943658a33cccb2f5721061edf70d88857becf368b148881f4f70d6487b295a234485c35f2d5)
(k 7 12 0x7ca22ab222fb0cb929ea1ed8b19085c1cb35cc14355265e9eac90f5599366588d8c83dac4b9828b3649113d446562cb7d88c9eb113e5564f222919117d8b9828b325f0748e32bb1a23d6322e60a2ecc318644646fb41448d8b194191124af90fb19558b1093314459265dc160e21b0559ae452b4468be51a0fb0521ad525441d5659bd59375)))))
(k 0 0 0x0)))))
(br 135
(br 150
(br 104
(br 97
(k 7 12 0x152d54448890b27294952bb6a838952ab83855b545da171116955c6c529522227107338aa55707aca548f89b2ae6646c4b9f283ccc7cd0d235da8c4b91e42885a992baf9254450e564f51ec3d4faa355ac414a9b9997685cbc41d1b8fa164fd49244a4a157705)
(br 85
(k 7 11 0x859235da54919434cc5fa0b2338c1c919524944bc1c59c6d62246295531141d7e48c9182a642363ed0b46ea646e67594a89516641a7448e0e7aa5d622863d4f35d5fb542728895d177d9071528bd6e3620e92d9c48c1646a3)
(k 6 9 0x979ec6a8316735b5188da8e2efb11f91acc20a9912591ac4de12f4ca0b233d87acec92c8d0ebb09912f2fd32a90a92157ea54d89948d7626427442a64f6b1132bf11b4bd330514a4c8a96aa1d670b)))
(br 128
(br 151
(k 6 10 0x54a6e66c30a52c50516254af4993fe46bb2b71b0f94790553449af50a09b91d554d0599ddff490bb2a57e58d554bbe5330b)
(k 7 12 0x30c224a961a171103daee461c4a961c1c132bb2ae462a51b7f862aec7b18a3ed52ff09d296323edde54b0d7224b2315342c6d92a307d5188887183b0cff5d848aaca795f53e0ebb9185db0c51bfdf646455b145d98a8cd4e3623ca6aa711156619662acb3a9c6e16b11f622283aee462ec852a51185afc4e6b641d762eca9b163611f5346e1705))
(br 136
(k 7 11 0xbb42cb11863ec5597f0b38aa44285fa957a3ec97aeca69670b5a85f95c979aa930ab30e66498b53561689548bb038d4d568b986fb14d565122947c9535938c2d631912b5a84ba4ca323aab588bb42d22256ab3ec49a5e5fc2d52c51f60c54ccad192467b5d8a92ed264943ca9483a54b54158624c52b0c438bb2cd6a9904997aa53c8955a9ee16b9)
(br 88
(k 7 10 0x1070f6256c3246ab838912a5672518685bd41f63ed87077abe46192b20f335d83da0eab276a34cc7faedf60ca62972932cc52967250e61123dd349749966d5858a9972bb25e7fa8ca6a0ec315d54e165dace3719)
(k 7 12 0x9311a54b0e0e24aa951ae45190b3ec51c6eee4b9668390725e5f843aa5ead57c85fa642ecf62ed2661c1c1ed4a3e52646cfb61a8d721aa5ac652515630c935496af50ab838a32ac852a64a7ad0592711f68392342c3da0e24d67410a38da16a0bd592020df6a36abd5f20b985c6c619762e6172f11b237256487b24cc35ca8e3291)))))
(br 156
(br 88
(br 141
(k 6 9 0x92a0323232232855692e630add4c44a0f433195b91aac4645ac050588883c05195eb0c4651a7798a1c4ef4e92518b012767fc650a47d1154a8c8690b0ab42a9e324648742e3e46501202852a622b3)
(br 78
(k 7 11 0x11d23e95acc20283c8d2ba4919247075e88eb44549df0d20e77c6676bb1492f441e3eab998ad41e56c320e618c33fd170e28cced46fb126599232ce4a40424cb33ec6455966d16a8ab1f2c30f63bacd5b0b)
(br 87
(k 4 5 0x41c44a32345570b132418c545d46fb)
(br 60
(k 7 12 0x2b50524462a4b1d24648cf61f4914768614b1149462b55270b0e641e6623d074188ea333b14f173fd46fb0b507d958ad7fa16920f941d52939df0d29a9f94a83c667627e83c657a0d2488b547c04d12e45250aad88aec80a32464893448091d2963265888d1404b92caaaa0a71838296321f47117c414fa8e8ee928556883a4cbd2461c60e52a164ac3)
(k 7 11 0x494c542c4ee0e85c643162230e32b51013d94647c8c892a350a215532b5982e54988a332b5d886a4a8ca232b619111aa49546a922e8ca4a857dcfc4888d2a63a29d1f20b2b598ab2232b618f948c5ea22c32329323248901464d142ace1667)))))
(br 81
(br 84
(k 7 10 0x9d9565dc8c2157653bec30d564cc61a9df6671f27f8ff7a9011a2ab918439ea91aecab10a7ad2d862669daac53b0c53c5c7abfdf6790ff8ca3e888a6b0c4498a64a1c2144292271254ae4cd5b44aadeb1b)
(br 78
(k 6 9 0x1df0118630dde2949323ec338ae44343dc95362367dcfe32c908d3be461eabb4392313b529238f8573e5ea711ea8d5583e50e850839f27155bd586d1)
(k 7 12 0x2261a7abe424caf329127a9df010a521c9380b1420b1161ae43ed1943a3e0f27b2ad5e236ab7ab44328c3869a292844c34d16a91f4a855c6deac91127aa32464998084cc044cbe58a3ec9d9ec1e576870c63e50ec36891d15a389232515a3ee3a46d2319071558ff2ae361c586f51227ab459285)))
(br 130
(k 6 9 0xc52162ed1b42d226295b0bb4c98b1b1eb0b5ac04469de0f71113a935da162f44addf1161ae4496462456624d863d616c9)
(br 74
(br 104
(k 6 8 0xc9106fb2164690e3d841a1532bb1ea41e864191b25ca52a7079996791aac46e222ac21cab6aaa5ea21d0ac3)
(k 7 12 0x20ebb3ecc329208561957231235589361c1cb392861ad461a461a42c388e6ab24c225565a952c310248acdeac90fb2b30b5a877a567da0f5510797d24438794988da1d8646cd555bd55230c61bec30d6b0b5cc4430d3a106bb13683b0cab488ef2a5721262a707559e58a194893d45796655bbca7b15aa1ed0b25e7f8f61675985a64919598da0e46deaab17a7a8f583b0d6b01))
(br 67
(br 172
(k 6 9 0x30c30e1a7ab24f91f2548b55c897a562ac44b0cb38daa5eb1117a5c91b3ecc342d6b012661aa56a66ab85842c44f55d842c2d660da4ebd48fa2292a1586d1)
(k 7 11 0x42c3d59230d722e4c93e6a2186b93e52247ca92149191f61a75a2ad186598b33e45d98659b451a6291f4ec41922a89a2f554b549191f2ecbba030b598f561c6c34454ae622236b30b9a685497293528b9345670b8c93b0b39da44d1868c3042b45735dc8c8b8a52d6930b09b30d7b1b80854a4c3461640636b30b5649a24051154b0deb2f))
(br 60
(k 7 12 0x26442d4a4c9363549939906fb1f27f8de4ecf52f4f6bb21646c529f30ba18d51f2ad41e66152568e3253e46aa4ad116a2658a6ac0646ab20e405aa1f280b561693192688c9344f95691f08d5588354bd5aac31320f55ec4480b552641c7cc34388a5548935cc6420d0a6ab445285ac453231527015d85c9a307126888a514ab95ec650112b535525ebd5872f)
(k 6 8 0x3e5012032324c5ca222648d688852a49d1074c883a457ab580aec21480ad532232b5216f564868a7468aa5aab3222274b57a85ac057ac3)))))))
(br 90
(br 168
(br 136
(k 7 10 0x42c859ec3db0d1d15218655c1e92ad1f6264a955b14838529670b438fb42d7e20ebb27e83aac47b0d631910755919254478f7495d89523d8626c43aecb320eab043cad2a97b0d52f50878c9234bc91c2d322fc5d9872f54c044bc875d9f6246bb2ce1621d86b9)
(k 6 12 0x20ef50958391b25e61c1d732916629a872fc5dac5aa30c6188759c2e5e14aa90ab2ecc32cd525ca1c29af561ac636162ab30e0f1924642e321928525f198d882aacc3839ab01))
(k 7 9 0xf52366ac3447e366aca49f9662ed0b978c3216874bc1ea8f61ac63719055a4659a1682948ab30d0b2bdab0104cab69230d722531730c99a5f0b8c855cfc48973238081ed762167b5588f2163d9568961ac458a5e3c899d652f8d843aecc39faa5eb11))
(br 84
(br 168
(br 136
(k 7 10 0xab15659c2c7a85da0c85cdc8ba9e32b115f7d89526cfb1623c90f2b618ab12e3e50ec312a932ce1624a80aad0b91d9c529ea45d0b11a3cb0e4a17a468daf50e224d72a50dad5061a36b13895a858cd6441d7617af5618970e6f948c46ace172f)
(br 141
(k 5 9 0x246c911a25e63203233caec3550e4a91958aac7ab0c55901378f5439193d562b3097c65eaa3)
(k 7 12 0x858876196719099326020c57c96652aecc314a56c2e332f1f2949a2146f9869ea42c45cff9f8a37c92b59d0c6197624cc32ce172f8cb547a9f66186accc7fa8c559270b0f526d46c352851bfc852bc56986bd918bb1eb2b0ada49ea57c2d672509daed2652499a56f521b3b0f94050a2c55f2355892a5e95bd58707)))
(br 136
(k 7 10 0x1231f655ac52f0bf5d9567dcfc7d90b4697e40452b44f5246955599c294f948d763d52325f2b618bb157337d86192689112ac9cca4a87234be16791567d93b16749247432332f85abc555a28c8897a8d146430cf255bd6b24665f1b)
(k 6 9 0x42c43b0df259c64689f24ae5227ebb16624cb34cc2e332f1a22ccd1868c53d491a5f0d7c84ecaf86a5f4134652d51a29d8d186a023450194861a1c59ac4619fea31765198659cbe331b)))
(br 140
(k 7 14 0x2ccf93d43445d986971a2b33e50a52864c2eca166ad7acbc1773b5588561c1c978bb2bc4caf54a276d1324b142838ac5eb1b1ea7d90b2bcf524c7a93e9630e4e3249992685ac4d14283fd63492f44fcb358bd577250e2578ad0b320d02713242fce2f91462ad66d19d8b33e5ead5)
(k 7 12 0x1aafb15e276bb49c1c15b07a49071372392b244a60e869070b385c9692428fb42d5e24a797ab4448c7ab55079a89b0c368bd64b01028caf68a1a2c5eafb17605568a8cb12bc8555c8c7ab0e0e4d5013d5aaf9))))))
(br 90
(br 88
(br 97
(k 6 9 0x4dc2ac972a622712328897c4bc047a898ce4891eaa9888939ee02952224461a42c42d4a7110a5f8c886abb11092bd809114044dc97a8c65ea8f)
(br 121
(k 6 8 0x959377a838d461b1127e49c89a0a5a3146521a899cc044dd1e2147fa5d4e9d84794f5d434bf1904feb30d3d6225045ea23394b47797e0214e4497e32ab)
(k 7 11 0x27f013d442932c50ee378ef1de54c049220e88ce4a92fa241c483a7f010ff388712a602223392a4be8929ccc29c891dc5f808a78c8ef262710a9809de2bd112fa2488a9ca7230854f90d113111124ba47017798c0f701918264a980c8d2abb156112ab29844aacfb3190d2622ac63449314c8ab45c4898344d76730106f5594e4386347c6646cb)))
(br 130
(k 7 11 0x4349187b79b1479c6432cc5958b330e0e32c57bccb330e3224679b1428ea7bcebb1988ae45c8bd8692927e83a53517a881059abd724e4e29106b3894f518cb241ee7e1fe445e67b30eba12e59d7479986b9a089b8bb2ce7f19a882e69f232cca7d4e5a176434f685a942b6bb26e4653d193d5e615f0b103195990d61a44888b3578ff42c9965ae67301)
(br 151
(k 7 11 0xb30ef1c4a759cec598a77fd4498854acccb196bb8ca164ecf30b365cc61ab910e4e45e95f41798a8bd461cc43d986152a759c65fe43519099599873185b24133190aaa1d66ef2b2ae843932b3aac36171103ac36463548895396a6499a46bd5d821a794c90d43c8d9645c77a1c4d8ee4352d5450e4aa6566619512728c9194592aaf0869ec8b9caf4f54b5e701)
(br 165
(k 7 10 0x14113653d447f8f32cdde8719642d662bde647d86b923a4a57241d1d0c37fca5ea1e661a4447e162cc57bcddf41868fb3fe3207955c8c85acc255fec398b247f93e10aff558bb25aab0ef55b2e4613944abc3bca944aac42a2de6618bb1323bd56b323a7a8ef5992724e893d4f623b3f45bccc34a90b1565d8ef65c8c3d52377accc325a4a5397abcd0f01)
(k 7 11 0x3ec1eb3185842deac3282f386b242ad660fe54bed86264a979c4461877a5d2724ea7a7e112ab77ce5e70119215277b242a69e77c65e60a977c66164a53109112f51a3c65f64dcaec7c7a8a7ce61a3143d6a2a99ba32f31e6a3a2e30c3dbce9e4cc2a58af30bb5cb0e7efb05a5399bace162730b79bbe2227e9727ebb13f8c9199490b98d744351747e1642dde45d3f3bccb7dce60287)))))
(br 84
(br 85
(br 88
(k 7 11 0x3fc214fa4ac1c256730d3d492a3e57a5a3552515f1d1f672d11aa0be891dd2a21677a243ecee956887dcfd232572d629eb111aa2a296c1c7f88583db4f53890b9b87fc8c2154b5452d3ec1cb39292310ab377c642163a7a82cca0a9707929f44950a919c8f529e8fd4e5b01)
(k 7 10 0x10d13f7da1719059c35aa1aaef7a8ef3cd8b11107a895124672a088fc2d07688b30ef9bbd479b1479b46229508fa560e5061a7a8c324af31fe878c9073cc79a55a23d52d12d9192a990f259a142990e3d52d4a877bd477cb4d6f380d2c3bc7aa56223d59212a77c447f83ecb485a0c058a2220be891f5ea9f2771f20288bbda2a3))
(br 100
(k 7 11 0x97c8c8c89741e3e40507969070956aa5deac31f615b197f896a3a2fa160212a6908f8d65f92a028583853bec809197fa5c6193e4e5ff077aa8c1acb18c9250de95838d14946a90b197f8839aa21e3e57ce61a1d49512f7f86f8ea160212e254de43cbc42ac42b48d254de6189521a809ade643d2c405e6405197fa8deab3)
(br 125
(k 6 9 0xc67f86391aec5e888d1c91d3c2e6233f4382527f21e7f114a87fa7ef310e8558b0ca7947345014f9de2464bc05fe133506474f26629eb33f8893f29e9fbcd173fdeaa3)
(k 7 11 0x4bd6641d46d10b328e1b111e624687618799ac9d8851dde64cac49786b7791f141a5bbe162c5fe8759877bcc4fc1c19c633e9122f8d61f4a72dbfd471920e86a023be221aa870876aacc6ab0c3bde6838d53145366aaec7c5398af57fa8e320b14c883b45aab31e6345aac320283818c5ba78c58fc0427cd7197fa8e5a97))))
(br 150
(br 88
(br 66
(k 6 11 0x79956c53d462a16d112a628957a879a167fd75538c89bc2da25f061a55ea32505689074dc858ab2cdfecb8cd443fe6241cff8ccec558bd8c9072cc59a55921330514659b25a325)
(br 72
(k 6 9 0x2564a7ab244a97225d8b110ab85879a472720b0b12ec5aec047f862ae452b2ea22ac559670b3ccff2f8ff20e7fcd67654e4b19)
(k 7 12 0x27ccb30c4691262aac6588d559863151951d2c41e4a829aa2248d528cb11ea315e8faad8b3913e27d96618d512b3ea6457a355651c9c5285c8ff65a951a1f53241d1ebb0fb41d0b41572415a2808d58c9ea0ffaea8d8a9712a5c88bc1cff42e6213b9aa2f0711f55c2da254c91aa7271eaa9c2e023ec9896623d2f0b2622ad662e52eff41e329d)))
(br 104
(k 7 11 0xab0ef8889f3be16f3038aae0e2ae16c310b799862bcbb246ab044bbe16f3156c33cd2c0992749155bbe0230c4f89f558bb46c5e0e1e74f0854fd1c5793f173bdf6a30ef808b308559b26172f1564f8bb468bb4c90b5c8a88c38598b4b18655c9c79a0e4c98a972ed222bcb32ed0b05)
(br 100
(k 7 10 0x1193bc3bdea8ccbc5cd2c3d493cc556599233ccc32ce962cd1997c2c30cb34a84fae442c5d470705ec1d0a2f483a5522217615c851966917ac145c8939deab4a879d2c85a4e4dc14a34e882aaca30ef4aacd0b01)
(k 7 10 0x17a2550ac5082d4d4a1fe42aad32296a521454e0a21d2e9908725462c152e1370555a457b0116630cb37fa0e4c4599871913146546ff12a30d470718aa99df014b8c30f6438ff233474d5174f93561a8df61fe61c1d1118a85c060ab9))))
(br 156
(br 66
(br 100
(k 6 9 0x1311f657c1451a0a9b92f166b177c643fd36518a32f8ad2545e9627d3d8630e22c4c6ab28cc38393b47d672513651844bed074158628c44bcd5e2b4778c383a54895582ae0f4b41566f5)
(br 104
(k 5 8 0x30cb33ce5e3cd4625d63192468b8a3a2ea30ef2fac6223cdeafb)
(k 7 13 0x1191f655b147d85192a995589f2644ca5c4a946ab629233cc4aaac3fcc6265e7055ec047da0a1e6ab2dafb628d54dc618c5799aa8bbed05868fb18a316baab217050ef315f642e0a5f20a18a7b48cb318b0755c9602196ff18ad517a7d1f627efb91986858997f9e65747d3fe0a5f1072cca56587fc8c61c1d7b2511a224c54b8ff0fa7798c29e7eb355cee32b1)))
(br 78
(br 100
(k 6 8 0x11943572f320ea314642d0761c7c48d053d9253bd564950d112ab79845e4b0751abc3d956224952e5e6bd)
(k 7 13 0xfb1362bcf54aaac4394a7a92a0e29555830e0e4daac9982af47d8cb82855b2ce2246ab7792514aa18d27117655966ef135355571f14655abcbd0f23fca32cd1a55b2e32b10c332e0241d1a166619e68d8c81df2343b2df641c41d86bd1234fb2c3d966af82ae4356323bcff558a330c30e1652dfe42cff83aae3e0ef51aad5e3ccacc2c51bedead1))
(br 130
(k 6 9 0x21a4ec579f632b1086b15198889730d7a28c7b2cd5eb90f32cd5e2acf35e8b30ab2bde6599f5eac90af5881e6859ed5e791ea9762883b0c3fd76619e69712a3887b4daad7b01)
(br 100
(k 5 9 0x4347fa162560f1f10b41d0d3287d929aaaf0f34aaf43cd5e3cd565994335546f5)
(br 125
(k 6 10 0xb908ba8d3e55b44558f345d46b11465588727d8a0a6518c69f5c845d0e29c8cab20ea3a464062e6358b2c6a8f327e8ba8d8a60c95232a5354369464692ec558c44f5)
(k 7 10 0x2ccc3a5ae451a3ed10ff519864dd66444af79ac47fa0e1fe5799719589a23ccef88c8c3bcae9decb09b20e7b4aaf60223ed1314bd3d47a8cb2f451cfd4a62c06329710b26cef8097a146af3d5a21aaef0d58585f0db2577c045e99611acb32c6562ab))))))
(br 100
(k 5 9 0x13146498a3292a028503ec64d1137015588ca027b79891a2efb137011570751abc559362e5e6bd)
(k 7 11 0x65aac994648c9054caf425c9faacaa4683d6bb0b9b879abcf52f64a3fd071e70d08f86cec3ce1af5246bd3884fbed0b14659bfc8590d839feab65ac45d865c052e2167faccc33cc7f8bd32d4a978c861af44653ecb7dae483a1a2ac2cd6251a94d58c859946993ec4c9e642cff3ce771942893c1c28d56fb57894bedead1))))))))))))
(br 123
(br 84
(br 85
(br 136
(br 92
(br 121
(k 5 6 0x26f0b27c8a9fa5aacc9b88fd06c250491c564b3f24a41e665466e4dd394ce330d)
(br 106
(k 6 11 0x11347c67a129e87ea665a9c47c99e7511e489b6c25313348c48ddf2db0a1222b1b48e3e8913f4b62647e368591347d2542e467724643d33a0a5a44c4fccd0e4b61707)
(k 7 12 0x7da6f6123f3d2fc3ee7e09b3f5a8f94fccf62c641867cc654a4dc9ba7f190ba26d256a3ed374b58a122879d52d2ae8789799a5aa510fa0a5ac521715115a4a1ab5839c4466161de9ea1aa51f685a4696c9491c54b24fd0b46c489fa5ac4c52a7e7cccc488f94feae4fd2d576660e2ef1dd6b23b086296b1384a3c48c91cfc8d92d45646efb0923247138491b44c2b93e7c87777c8e3ea3)))
(br 98
(br 160
(br 82
(k 5 7 0x4647e9c42c9121dce2d510d4fc7e7ea1e8f0efb0a3ea3)
(k 7 14 0x2431d42477a2644cef3e91323651c8428e430d2364791351bbeb648428d0f47bbe461f6389de8994c356467d8fc77a268f21af311d869f643c830e6958f92377a26a39fa248787144d259f8a34ce1b0716121f0738895224999fa879c5aa4cd2344d1e09dc863e9521a7d9c5133bd46970d528e42465137e842944751c61220e3bd472310a7ec2ce642c23c71b6c8e1ef9))
(br 94
(k 5 10 0x2148f1e647da47aa843cd231b51e92a261b44794b379c9fb1922604fd867efb3888523ddf2d)
(br 171
(k 6 10 0x27b1b14a2273f16b4d4490b44df221b1b67cdc486da7aa4a26f1d2daf5a4c8c918919e75127f393f66e9293f89c643cd19495139f91b44ddf2d)
(k 7 12 0x4e433e6e91d25251f242d6b4d2a24cd377e91b48c46dde19c5fa1e58a8e433b243331de339e61f51f37b4889c8446ca390c8c44e42cf26ef950db4464ce19c3e6668f85850afc8927f2d10b1989889a66974fcac9478eb3df64648c9b4a9bbc7d9479ba5b218d896cfde646cf32a24b5de475099fa3e464f))))
(br 94
(k 7 12 0x899234b51b77a1447ad43ccfaa108f8988f77836a1e13e675d0fb2d1f261bf4e241c47a94778319351e895ac64528715ac343888f508f348c96c1c8aa5af915e7793e42cf9479b4fa1e67d23c43e823e4ef30e5a7152c9412e8393f3342c83d4c778635893e06d7794c63a9c8d1ef5)
(br 106
(k 7 12 0x1379ea249f8fb869ea1611b6461c59e52a127721a9fc1c91bd52abb136a0a5a1c61a1ac9b10f0723e7799e774a84b5f255ca377cf47d91b4ce830d448289121c47767c7467842be48933e7a91508ef3ed0f0a377c8deac3)
(k 7 11 0x879f31913f22aef3ec94f513f83a540a31f8ee7d9287d2250a0ee969c4854a9337ab0c8a8f546863266432cc894284322439acc449668d4b52abf0ef5199e47485c24478ce9121e24683aec899f6cf8ed252a294b311348e7ebb122cf1de67a263228ca09c447aec8eb3e1a4ed2310f48e7a998679bb0deab5)))))
(br 144
(br 121
(k 7 8 0x45464b548f8775f851c4d92951363b84b4faa55e8b3454a55fc945f8a55e8772fc4b912bda087d255930d24a4288511259a3eb561859a844b885599f592227152948aa8426885536268922a27e46529c57b19)
(br 106
(k 7 13 0x3bb0c4d8e30d10b4342bc8dc3ccf3bc4c8790f4b59f2b5d8868f933e7a851468d9dd864f44bc3592950f99e9153e58644d9ea114f8791b9ba462148714a214d650cf467a469b216919deae21289be49191f8da5c1de92a3f1b3ba96822464b59e85084a56467711367a8656c509dc3d4a43e46f5)
(br 141
(k 7 13 0x2542957a7123e47ccf33b142327d2559212e91bd45292d67a467762a64ada261fa7318d135358a56d860e22828989af41f75b3bb0d4a4f462bd49b9df19918c9598954342451350b244f92d6191309f374ac54c9e95bee3ac567a14449ea47ccf0ee7aa556a27a9564867a1448cff389def519ea11473fd2e51eb63fcef919dd8aa3)
(k 7 12 0x1f2bf226b31136794ac51868c8fb6489da46fb6281dd867d2667d867a14a189b164aa315747d3b23b494a8a525cb333c898c8256a9a66a538889c54b526c647c8bf52943255e8518f92cd0a8aa859242ca9c4c99a56858215126f21c4494e27571f63fe1661867a14a18999c999f654d3b504ff89a8d8afd))))
(br 140
(br 121
(k 7 12 0x7191a3c9729a4568258a246196253e167715e5050b479fe8b1fa1b48938951495629f0b93691f7e96ab309a0ee7522c7d20e8a966a1649251424d22a10c8b479c5135e889c8d0762cd48da3e16a97294b39b8bd0bda8a944f9170799c34214da1152cd0a5a9c42c4ee429f48aa85922c436a46529dca09625353f275e91348ca5628c51fe932822fe164faf43ac7c36aae59885d5cfd11f478aa85732b)
(br 126
(k 7 11 0x26695ad464a149292b4cdf264a4c8a9f24948224d131867cc95724ccf90f9478f949d4cc352af499a562f54a8e91d628a512b47b157216a5e9c452a4ab91f45c906c5b0a04428fa112855a8b55c9530b5a9a24b95ea4442a2a22459912775a85aa4a8a9252568da676d529c57a20e7ca1489abc2964a23e26bd62d0420e7caf64a429470fb418a8a0a3b3f3e58aa1)
(br 131
(br 94
(k 6 8 0x45491c948da1642646b91574fe9a2e6c2a9c4c91a664d5154b6268522644c4fec2c396885a46a9a449aa4b3343e7271)
(k 7 13 0xf91f68d98689c3c57a5b254544cd0f5f859c3d8685041a26913e889c24ea3e42a7570aa84a8c21a44e24254335428879474946d0b14b9aa7f138ab24418a3215124249a91da4a152d13346d871f38ad44feae55caf27e4f6a6a189b148d8f989a468591f27f413e49f2474d5192d11b44e8285c548fa5aa5282969238fad4e2b9))
(br 141
(k 7 10 0x2f572216bd5299f3309ba866a16b4d54ddf2315e509532bb412a6968a5aed34abc557b130af166f5649234951362a648998a44d860c689af486b0d4a2445ac4cc38a89bcd4ef919668524a54e262e61a142b933ddea3)
(k 7 10 0xee314ef429eb231414d67e91bec2cd2d3d57e4b448cef57628cf3ec8a9270b10b529f267ccc4fe2a7c899af54a67c4c2f6a2272a8af5222a2bd99857ae44ae72c52a28a85327cf936af6af234793f4cc2858a30cc558c4c30cc5429427ac8d4725)))))
(br 124
(br 146
(k 6 8 0x142fd0fd85cdc55e16314bd8382feae8f28e2b23107186d54892317f13518c328430e1689b15fb4124648cc38393352c5c9ac5ebbc6ab0e172d)
(k 7 10 0x4f50d11328cea42d1342850a55155c85061f2b47ca0c4d1d62bf43f461a15422852a20c95095649c61a5352d3f496a957223f3342d2b13d8ea6a3f6831326a254b69c6732362c1c186854891225741133a0b0c38b261a12246ca448cf42461e546172d1262470f3b883c8d1357d0572247512461c49ca130f28e3f4162848e0e8589189b0cc525a8aae542d5))
(br 132
(br 121
(k 6 10 0x2d4b12848992344e92354932f44a5414aa2aa195ae41c4a19583b9431d1b444c4e7e1425acae464ad3583b148991d998852f66e28264a4ca0af6570d)
(k 7 12 0x3d523216172b395843e82952e44fd12c504de82c54486759a8626fd062a14a18fa5a8785ac34f53149507159ae65617a42ad464887d04b1a4a549aa845aa2ab928296a6ac58985aae44b6569ab14a48a19abd6470720e619232831325a87a46a08cf505272b5c9232471f089a0c4c83a4654e1e679233bcad8a41d2b22a23eb543c21ea38faaf414499f138690b48dead5))
(br 100
(br 122
(k 6 9 0x1534192a30d534ace30704192a914ae0ed518a48d079988f8794618691a6627d4654e1f07389530718391e9f10a21f2347c2c4ab552339)
(k 7 11 0x11d6a9e654515087a4ea25890fa0c760f4909594a0e4a5fa41daa4751520e8abccd508559889cd51d3560e8abf692a10e28385b4e3079c87e8ef9ca5ccf0479c4952768f95e97a0c1e3ac51e6245aa3cc38b54b341c3887148c56821c515107498f328cee950a309738c3e0e678dac506d4ab56730d))
(br 106
(k 6 10 0x87d049120e9592d38877a8c44dde95c3e8225cef20ecf48a4c44c37a3f0723ea322691c3e8221ab512ba8c3cfd389dc9ba821d48322d2244c48c8ddeaf12b8a8fb1fb2b8393343d9ea1)
(k 7 12 0x21e8abbc50cac95a2a2bcbd2670d5244997a1b5432ba8c949c891ba94a1265095f51929138a96a0eb514b449a8296a9448a1f151494b4eeb538c1c869de46d238fa8c41e7e2829347c8aa865615f5186bcc5296a254b5488514b4b5b0819d669529295c5542fd))))))))
(br 125
(br 103
(br 136
(k 7 13 0x314b518ad518a5a9aa3aae4bd0a23c9cc5f96a3554234450b14bf2c8bf4298c242bf3485e96a8f0a11e4b538ae53e284b56ad0c1c4b918d16172b543892af48ead51e43cb56aaec628c6099a2cc6bd4789f314bd398c56aa6c2846aa449fa763466f155c92511e4cd729f5ea4c5c8b53884db14b91cd5a0a190c6d0d4296126c3be7a68a927915a44ad4319264da85aac3)
(br 144
(k 6 8 0x68a3217a7324e1b2f15e9d93b929294ee8621a9321abb1194357a7397ab417649a762697bf42bcbda989515ead2857625e91af53609b42a842250a26c9f56af5871b)
(br 104
(k 6 10 0x30d1346c89a36093469873583844d232d285ab291aa1273b9cc3418b2d2bc934c8c5569fb192521933548d3e2b4a4a15861732d29279285ab15)
(k 7 13 0x17a7117a8f3545095ebb14225d7ac31155690d4ae0e455fa24443e56a16aa4c252ad43526c911e2e423d7649c4d02192932c2ae9292929fc95fa16b1b4bd25a8af4e2314b923caf11b4f8929c4b94acef4d65e4b4fda9892a6a7161af52222a08b99af64a2ed6a8f13649ab54319))))
(br 97
(br 94
(k 6 11 0x4fe4a8abf4ad12d236718391522507568525024953a21c935cc1ca514997a5dfb19073a1a5e14b434bdfa43c5292f2f12e9f8dc845c8e2568bf2d50b11)
(br 148
(k 7 12 0xa11119fae414b194467e4b496a44fd27eb5839c444c9b4d4ee192285722e56b611eb359f8a1345dea30ef8a87727e87889074fdeaad050a229724ea648c8dc1cee1a32d08720c9717e2a87a8486bd44395120cb5286c22cc467e28487a22919112862a7310e50a8dded5)
(br 67
(k 6 11 0x454226fd41cd596a1a1ab2d8ab4425b153bc50a5b3f5c84fd472f41e1a4b4f543637191239fa5e9b851cbe1a4bd238dc84398c58d89716b3f24b07868ef20e56965724348abbc92cfdab11)
(k 7 9 0x28d07869dc8a9215088abf4d5a4bbc8d85ca85fa172a11a2f5839371a31b12d4967eb98888ab449b9259fc45aa22a7ac345cbf43d61a5cc1c455a2d5af98c8a83562b49688b916a2e546275fb491732d3d6322b44ebf47ac6e4275))))
(br 73
(k 7 12 0x869ab15257070d5488868fd6ab460e10d88b554b2f092a0f0b1ea2b4fd4b88f528fd83cbe324948a93e85bf4529194367f2f908a522447bd456a5c4bc9f20f532a68f7aa8622bd1aa979393f4d58a8af28e0ec910f13ba0c35116a90d25e9dc452e46451d04d12669fc454a28c568ef53d3b6a8bd47c2e2a4744b54a4fd2b929116acbd3b2565ec2e0eb9)
(br 79
(br 81
(k 5 7 0x32464c3468b54b918a355a25ccb468992344649a31b35646f5024a5f0d12ed56286348d7311)
(k 7 13 0x20e52d0c8dc4c41d8a5c88db16423d5a21730b0a753889d46291112d62b460e991920b597a0f0d46c8999288b558a2842cc4572630a9bf43f51252d0c52cbc52c6c25ab9a1aa7078c94321b2f46e4241ca51729721622bd0bda194a2f50d05acce1b11838889a24457a8f17b1b1a2d591a6c3f425f114ba6450d232d27ecbe22d5628d53f46d0b54550d356927ac1d923f4d11a23a83fc1cd12cc457283))
(br 67
(k 7 13 0x8f2647a912d52868b12341c1fe22d56287e96b0725c23e0e6311e77c8d7a9b20e222d53190643c95d3ca51070785890a232f15a17a7ac651e23e233f91aec314b10b11a2a54fe22d512983b24ee09fa5a9cc45aa86b1488ae5de2326aa1a68aec869116ab14b9318c911564ca44548ac1d930d22688a1a22e2a4b52522ac92228aa26d19fb54b99d92f1dc326525ccfc5cbbe46a3)
(k 6 10 0x107354b92bc20e92a37194857a6aa6c4be32264d53692f46e42bb1aa344c99d8c510d62c84c925a9094a83b45330b))))))
(br 93
(br 145
(br 90
(k 7 9 0x48450ca433d1e33d731111156b548490921329569212e5ab2b0b9356122e6530711b9091b41e5246c0b1b0cfd0e8f88bd433d5a13f61ab6522dacf8d8a1445722f459c6dfe1dd113d44fdea9916d3d50e4bcdebd17a5093f88b3d1f19)
(br 80
(k 5 7 0x7aa4a8f10a1dd5a0be7751b0c0dead215361024347946cf)
(k 7 12 0x23c2b49923e563ba6ca320e0999cb449ea87217a8d5121b6a12485ea99959cc3fd8a7a8ff689aa63111186d1929ea8387ca2290cf5070de92a0ed122290bd5aa23c3d522991fea38ca0c23d6254c929bcff4c8a9b459ebf24a8c9117a91121288ab4f56a848ab4d5213115c85447783cd4d50ff42c642a2ff4286d33cb33bc94479726ac446aa5223c36bfc479ab0f9cbd5a28d)))
(br 135
(br 103
(k 6 9 0x1465ac861a2864a52d354bc5cd4e331b1425c936318438ad3bad431a85662e4d549cac234a64394623492a852713)
(br 97
(k 5 8 0xfd2b4909a27ab541f343568f9345fa3e4ad345aa83c4c4593622e0f1b)
(k 7 12 0xbd18cb346c7a8d13d5aa519063548d8c52b5ab211156aa0ed105c9ddaa8395af989cec434d53895a4a9722e51a2e5422b4f51f283c34568909e48d869ead514a6a92b8aae676930fd354c60952e5f28f498a1598932323f5f28f28e262326328c31ace36ff068c95aa3bc6a972935287f9726acf48894324d5b197c8931728da1d670b)))
(br 95
(k 5 7 0x3f44794625a997ec4c19c855289693d2b1faff4cc2c41d6622296a3e26cf)
(br 90
(k 7 10 0x44d0d10644572a5172b30834393f61c1c8d91ea48c333d426291b0b390bfdea1aa67c24899df115ccb486897acd07226cf84d2c257131671b7f8b93fc52a0f1b6187f99c59a1c529bc4be2211597c360e838589a9c4b93bc2855b2b096a22b9438a147c4d9f19)
(k 7 13 0x23cff12a3aae47f92647af48a9f246e0ec311e51b3c1dd6647847c1c979feb314b92a6acf6894b22a67ab48f5c91342c3e5157e9153fd5a2b6262f616930a389a36045d7cff7e947137ca0ec31254789115f49c855a51b3d421fac31faff11e07e43a460e1ff2f14a7ca0e914cc2d0719)))))
(br 97
(br 141
(br 144
(k 7 11 0x9b03e912855299e8b1662870f4dd9e252f591a84a0845c4e3226cb309ed5e26a1a2e1e50d1991867a7cb314a67a2e6eb50a1254ad21566c92324b51f26662c65fa4651f3d54618a56da31f26eadbd5aa97)
(br 104
(k 7 10 0x33c33d234f9461fc429cd662cccf19f0f45a3462a0e33c77898fd43c51c663e2951521ac53562222294b55ea9708b8c87d254b396831a5c8a92e9f2ce3e07d4f9174d4a5eac9085282d51d6e22329726a92acde64951167856acc9b15a9292a44daa7aa2e52a1)
(k 7 11 0x12e7ac445094e21f134592f1908fab494cf431a52f564831546970b3428972ce3e7ab24214ad9b91f2f56d4b4e22f626b524643d663fd9e8393729e2a19e8725c41e1e8b89a8633350e29b8b30f5388f551a5c4ddea4de22b58c91522b190c7393d5930d)))
(br 133
(br 121
(k 6 8 0x2e52d25b130a0c84b95fc945097a2665ad25731913514ad14f8d159cdc46490b24ee2fd7a13f3726e99afe230d)
(br 94
(k 5 8 0x21ab52fc4f92e5fc1c43c27c8b4eafe4a2fd72fd03ca328b5f88aa2c45cdd42ad)
(k 7 14 0x2e4a0c348ca6e22b194de927a9422665ac652149507b8ab4688d1495fefd2424b5f2d5166779f2868b94360e246d107ca1357245159ba8486ad4459670f5690f25a879f2b97e877cdc978f977cb43d51677c3daa871065f8715a89bad4bf86848c6486ad488a5abf838d125ab97e890a228b2fc8c8ff9085262b3788ad55a121779eb0f2d5ab4d)))
(br 77
(k 7 12 0x464672b4a321e5fc1c1c56a51c348395a2fc83c661a9ba044a61e19e718c8a1345fa56a7456946ff1ea24b070cf9bc454244488c356ad506ad260e14642ccc88a3eb58686ad251f4965a103111115ac366e2042853790a749b8bf20c9799c34ff8cbcc2d55a15b294093a0cea12d42ba8dfe4a4cf14692a0e485ea7727c88bbdab23)
(br 69
(br 121
(k 6 10 0x3441bcff89a6ea11fe56911839212f49bc461ab50d17fa1ac921a2529b9722f61b4b978b943452cdd3e0e337678a1d2c295225aad7372869b935a5c4dff19)
(br 137
(br 131
(k 6 8 0x13a27d3f5c8d14fdab2d1534093a1bd731917a214494e2bd4e9114b4bd5cafc282d14e9726aa530f)
(k 7 12 0xbd17a2f6a71910ad14e8c54957224a42c64d17f854da29d1f24b622b91213e5428c97268bfccefd0a14e8bd4457213c5717c8a9f26fa18ff0c94ea6e3e4d1485fe851929323a4391594a851133ab4508a14490f688ad19250be4a51115a8d196a26861dcad14252b443e5114a5425aa24ced5096b55de142d5af8931a2438ae852861e3fc811f28aae57ea3))
(k 7 10 0x2fd0f0b584a1e50cbd8c8466aec9285f2ad068c3e4a172a51722d4e2cf24a7790620d72f98cbf44961e8690d4250f7ab5419ebf20e32878f921ed521e5fa1442b3e6f1101c5726ac465a1025c93abf20e3220e1f07)))
(k 7 11 0x444d51aa13ef328e1a4457341109445e7372228391f11fa0c9488cdde6bf1f21a286d060e25b0728e261a31f04328e3f0d79b2440868a3424a42c92d55a07e67a7daa274d5838b91923269a67b5547231196897e4cd2f6490d5a9193e48c93a2c2b55c9ff137e8d1212b521289a2a44d1f7cb25aa1931317b0d0bd4f87e96b2f59c65e74b)))))
(br 121
(br 140
(br 69
(k 7 11 0x570aeff1157f95e16b07454974f8d14454ab90b98390d52b145a856abe2a0aeaf0d22bbfd66c902bbfcaf2385cc54a541cde0de4fcdc90c4c5aa9cb94baf45a8bd2e4c52d48d16b1d37890af409a6950ad48a8a15aae52ecf)
(br 77
(k 7 9 0xbd10a2054abf26e41b14628715ead42b57a28d8a4ac67b44bd10a9f5f8a527cbd5a9d448433e56c52222950ad118a1fa71478fa48502bd5fc9420ec54f8c567867cdc7125e8da56839152764667c957aa1)
(k 7 10 0x7721a3fcb96897a9f1721fab9689375f8b967acc11f15648975c897af45092eb9678c912eb947c5ab3c24ab13bafc4696a15c81648975c9ad672b0ee4f8d12e443a844445ca859eb50a143b24689729759c6c2bc9f4b99225d7211abf44464972af17e7717262888c356a9f418358776494210a4f41b44af10d3b8990fc5741afd670b)))
(br 100
(k 7 12 0xd589a172122a35616a11154bc22d42d59491f4dc3594649917130573562685d2642ad12b84b1416741898d59490b09322d3a8d88b7f9ab1390b444a5391ab21456761de161aa9745495b3d26242254b535507456833b46d461fc8ac7caf2526892f9088a9c68250521859d5660af90a5c4995eb333d170d)
(br 95
(k 7 10 0xd14850d445152528aa2286a8c3bcac68a1a2e4a0c34ee52c92a1b334dd3e4dc90c35670b0e29ba4a48485c461a4dd0d4458a5c894c1c47a525c9ff25435a26b038c85115e87fac52a4458a2169b9ff219286790b212a290c4484a425893f418689bc4433ca521642a0c35a29b)
(k 7 11 0xb911b59b445e8354d7494ad721ab3b47d21173114b5a297084cd448cffa4c544dd9e88c957a1fe33e6f096288b1fa84cad7227ccf13a7f9131fe8dc959eb368a8488822d9f374a4d5a48a13fc45c458a117491172b067a84b395ca44dd161169fa4c457247c6789b5ec244597b2113e22c5991e9b9bc461ab5))))
(br 89
(br 103
(k 6 8 0xb532484a222b507a59372310d6496a2842e612b521ac983842926c91493bad4a156cac68846b454214296c8422d43190ef9ea3286c456a1a28508d569a2af0fe45a85931b)
(br 133
(k 6 10 0xbf2c46892e9317e5a8484f5569497e95d921fc41d0650b44c9499d4234a168a1c485112b857826a45ea571ea86a4d923fd0f09d979237fa1e8d25a7fafc3a90a7ab25a299)
(k 7 10 0x284b921a1dca115af594b24252f564c6c23652212ad4a48c94243cef7ac6d9228d73230978c97213256c34509ea56a0592930f5649361fa51a2e2634442b2422c1fa6b97a1d92ad0f52fc8f9ea8d6892f272f564a665609946b445688529e3268887a64d17ab2636ff)))
(br 133
(k 7 12 0x2465888323d4a121529f28320eb54c88311e4321e23cff91cac87a2d0e2643f50ea12d53ec508f4ed2b5288b4acff4c8531f22670d83a653ebf0ad3bd0e13347a7d7e2367fc6446e321de38a3e22f54356a13e454aead29292bf49ba4a3e66610d0e09f234fa3d42bd0f9508ad8c86abbc8cbe61e2e4f51ea449721231956a5c43c47ab4fd8aa0ea15e8fd3544e4d19ba1a7e8d16ac543a97af941d9293)
(k 7 16 0x5a9925fa7e4999e09f4bae45c99eb519e33e76c9358c90c5345aa5cc3c931194b4c9a98b9445535fa7c2b5925fbfd161233fccf9083d64288c3c3bc9f33c89bfe4220e89a7da32d4652e2428cb3d42c5077a1c2a71f8ca5a9f4b942b91fe435213bcff589234f848dde8727d724344f5de86c44889431967ad4214a1678cf458ad246f54fb2636a3))))))))
(br 90
(br 100
(br 89
(br 66
(k 7 11 0x1093f4ad13f194c45687f4a92b42d237a8952628eab66e81033e3b219e895d45210cb59246327a90b33c67c4e631b0859fb2112b099e9ea0c248d0d2d8c8cb11990c6e62ff0954b93e43cef33c83a7c963f4ef10746e6271439072241c60f310cb193d522ab)
(br 75
(k 7 10 0x12b186cb42c27ea0c7ce2f30e2489ea27c91a1e631b21642cfd2891b3f4f396bfc434e24c48f99d124a9ea23286bccc365a04568718388fab5fa2f461c7de646444bf4ef65aac4ad0b4ca362ad0b8389120485d25fa464fd2bde64acab30c97a56f325aa8c2d96b9)
(br 138
(k 6 11 0x1073d486a320b979947193d5020b98cbcc67972cb48d3446d0b2ae0e14655c64b92830d79898a1a95122ab659c419e6548972fd1ea1c47aa06a221a7f9088d23685bd41fd2a46b2e62ad)
(br 165
(k 7 13 0x9f4f503091ea46cb91965792f3cc875393e818cd4427d72558b93d46740d045692344d0b4351f4c8ab44d97311415c9ea9893746cb98c838b2c98a661a910ad41c77b2e62132424af290cf65aac84c34859497ea0e798ef54596b93890d41c5ca3286bcc2ae324d6263bd2f86b2c194bd8c972fd4893c2b53e10d65c645c8818cbf522584fd12f42d7255cb4579975115e6590f434e2468f37eca53261)
(k 7 10 0x4ccac98c2c85bf43fe5a26616cb10b4c846c650d38bcc4f8cb21a7ac6d46585290af32e33512321ed5a86c85322ac55bcc4be32a192189b2c4b6324650d90c2c4f50d464f63f4ef2e50d464f543c6ede61)))))
(br 119
(k 7 11 0x9f33c6aa0c4754111e9725acf898a4c4d0d48425a8f10b5789cc5aa12f414c454d1223298d4d2e67c4c90a628cc8e36ab2427e84353e55cc5aac30ab90a3230ca990b61aae624bc41a1cab4b899c3425e671908ea5e67094859ecb)
(br 94
(k 7 11 0x4f99f1b0a73d91267bf45789392f2b538a4a54448e22247153c641193dd35151c54f0d45bcc22522868918c838c65ea44c951c60e1227115348a25fa292954341c51e0e29144c65e6ab11342e4212f0b19e6310b90d252a22aa711e448a989e8948aac48a5e3241ccf12238c5442d2a9786855ccc33e4e8a98deacb)
(br 134
(br 106
(k 6 10 0x3cca311355946619dc3fc9f46cf35195625c770d655a369f61c7c49d568586312e8aa2de6af093a3e628392e52c5598651c9c61a5cee22b3549d16cb)
(br 40
(k 6 9 0x45bcc90a0e79aac389e622d5ac32421e6638f893beceea324e52c97c9d15989271614bd4c93d3425ce225d2a2ac97a5cee45d2e125344bc2c5364e4bb1642cb)
(k 7 9 0xe23d55ac31414c636a30a334883083319ed5e0f71f4a9211219da26af45bcc4b91e1e67b20d2a1eccf19e95318c3232939ec3895b151193d50230cf338a5c54e42b08e2cf45b2c1dcad618938e2a31eac319e578717aa2e36454cf4848591548abde6226619ec61a5ccf0f61ee5e30e4e1c52e11a38cbe2a4845192e7167a2d9759)))
(br 79
(k 7 11 0x98c6c8fa5b0723683b1446c89d248dc7e62ad22a30c7da36a310a8ba188d9567196c64629ea20e314710c6952e442c4e372d0e25cb55572b042c6ca34a8558328eeab4c92240bf442c6d8a0851562647e366aaac8d9f689a8c2fb0d5b21)
(br 74
(k 7 11 0x21245bcc968f54544258a8583884cb5e6ab13d4dc7f93d79d2e1219f13a8909456864c51533c679e697226798c6ab96b2c18a855583fe628b286ad618fb1f74318a9892f1b51889a1285cf442d57497990b3fc3150a93d343fc3fd8aab4292f2ae4f31055c4d0a93b3c42d3a558c321ccf2acff98c544ae5247ccf89a5d9721)
(k 7 11 0x2ae2a67abc8a99ecb0a73495e49d46226af4c8ab4b479956af12f3d7e8af30c899fea31e67eaad0a3fc679ff31186455fe3f59f1965a2425e2617d0a226f3578979aaf330c8cbfd96ad082a26cb408a32bccf25e362bccf46d56c5)))))))
(br 92
(br 119
(br 136
(k 7 12 0x1664b61691a1c59b3c4591543b0c2cccb0e240aad2e4c4679572d5d90b48e2a4318630cab899f63ed230a37d93b898b32ae472d1564f8ab32d9e48c6d2e1872f0fb67c6c6798648cb576574fb13750d9f1b0a361847c7557238ad848d91b59986454c36593b2772723697455571f18649c6199e559772d8989bc544bcb61709)
(br 132
(k 5 5 0x5d9872f0cf5d896b3d86fd15649ca1c55864cd9ecb)
(k 7 10 0xb328c5d8a9cb55627cab519694b5331b09796aba0c3a59de1a2c28faac7d956a30a38f942c38ab540dea5cf61a236ab1566788761d8451986d58ab2c9d87da8cb34f915226bb2cc8eb2d9e47d1b23e4ee5b135591361bf442d666194613e50556af13267a845196685cb6360fb519669f33c8f95e96aac989221f68722d4240b0dfa25d154b459c2c46d4625d66ab17622e6659b3c5194b4cd0e45b0d9719)))
(br 134
(br 136
(k 5 7 0x4bc4ccc63699c643555661c9c8c8719b832cc34bcceee2662b4bf9b9338ca5de751)
(br 106
(k 6 8 0x49c4886199ecb388ef51292a0822e6695b2ea3090559874b3b92718d2b0cf3fea293a2c2acc3a59dd9731)
(k 7 11 0x2cc61ab4a3156519668fa631b1861dc505571f2890b30d7f0715e848b3283151664bd3345abe32f308ccc494d45413888733d5a257511662cd152569bd44e225eb348c648595646d862ccc39788b2cd9f31ac92712b41ce241d3233d5b510ff6184be967741c3fe97514c87722d5b3129a4752f4cc24a2cb)))
(br 89
(br 149
(k 7 10 0x25b3142482a16143519490750e12116a114b25cee50c6e329910b1164bc6542f304f9573116e3e43d0b3fc4b92fa5a7ca4aacee2168710e9913240a7d42fd08ca2a2ee132f439fe558a5d4411a332ae97314242b8ab06655d2cee43c659ecb)
(k 7 10 0x47662fd1562ad2e5dc442ee232323e3f44bcf622f32322ecab839fa2ec8a977110cf5dc1e461871f11f6194b4559f136588b2a284a228d23efd11f55830a64a125e976593748c7ecbe9719799110f332e6e9790732e5b191514b515838711ddfa65cc61749))
(k 6 8 0x1e6cf10e6789931aec0c73167b2c1dd1f7e9e644ca0bcc67a2a6365aac54c8d98d4246c7ea36a18c943425e61e66ac7c2a7318d8778387ea4f316acb5569f))))
(br 88
(br 140
(br 119
(k 5 6 0xbb146a1067618ab5dc445dc6c4cd8613a40b0d42cb)
(k 7 11 0x7da8c42cee31aec21ca33b8c6cb3cc5d91b5199646ccb61d64618834ade6bf13646d075588311b2fa15467981e47147a6c8592b434f623d36f35fa7c97838a3e160e28f919151229721e852a2aea5b1141d5650c2f96d38c8c27f0747c4d761224d92f11226428e3076182a27147aac44a6c47850c6cc61948f11ea14f927959ede623c4797c84a5b0708f3188f95c5596bd))
(br 132
(k 7 10 0x1767989ba3d96bd18645596ef083b2ea6256f322acb9b8f312ba9c1d5695083a22bb1763fe56cb4a82ae22c321661956cb77cc432cf37f879cad563cc83aad3e32c65aaddec511e5d8ef61949484ef41d5624e8aaf49392f8abbd96f520e6a94d45483a2b4125e20c7ba98c33fd2f3bd2d9626c4be92c526695d45e70d)
(br 144
(br 76
(k 6 10 0x41bcc4bc77c6cee46d3ea32363ce1a4353146cf37f9aa9b09f3d87725e36ab1fe558c54369a1fea31de3baae62cb1237a891a1c834a9debb)
(k 7 11 0x65a36f5186519e61dc43bbc9b65c3426d964444db54a32563b9374db2cf386877a8ccb62842c6c5d98655c4477a628ab2dea790c32ed025581f72f38c34c55189b0a32ee628118644cbb3da7426c952caad96254ab1365fc35e632c2cc35ab4918626c86b0c318f6ab8887da36c511b55bbd462ac506170d7983fd0679a2646cab31cec49d157aaf442d3b55bbd9689))
(k 7 11 0x24e8924e5dd36a624e2ee468f2ae92f523aa686199655a2412b37b4d349bd65ea1126d132951aa55d74558ab85987159887aaacd51565d8ab93da43553642cc32ad1248deb15a4bbc9391b49c9fbeeb26a90b49d7e2671d49ea30d))))
(br 132
(br 80
(br 94
(k 7 10 0xfd2268890b7e929204974cacc8887b7eb0c7788f88a0e44cb3187077eaec42d2e1fd6609f938a5c652b4bcdcf63fc9392f37459154dbcc5d8b3a592e4e913478b345461b3e6e49c67aec85a5e7a04cd1f2f67d84599354bd9f3726aff0f6478cf458c34bd4e32cb)
(br 79
(k 5 9 0x1234ad9eb315a2167533d0212efd7fb0c33c919663159e850b5cad9f2725a40a5e6e4f5fef3)
(k 7 11 0x1df0b3cc859feb325677887598b3798b3858b37fb2c23e164acb37faec659e61e72b52ca5b2c54c718394b7994b0e231cdd973509995a0e0e34b7991310f2b65c656612f47666cb77b3c1968c8ae8b7f81a4e27ea2d3a0bf89a2c4b99ecb23289a86bb408f33f44d62a3ccfda59ec274e27ea2ca4a6c7fc2c8f9fe4dc8cd2d9ecb598ad13543b2c8597633d9681059d0d5a7e89399c8765a75dec3)))
(br 72
(br 93
(k 5 9 0x25eef132b33149512abd0c523ccf899df1112388a0ef50f6356167f8b344d9ecb)
(br 101
(k 7 11 0x8b1dcbd3bc95a3e97acc5ea5677b3c1deab44879a270d3d8f325ec323eab599352f4ef6793c30cab448a9aac86cbcf64dcbd186ef67c9c5ea1a2ae62156ef13d55af51230cab8392f21cc30b641bfc779feab598b33bd9e85232958c32accf77a1b1518625477868892a7193d4619e70d5e88730cab59885a1ccf2adde97)
(k 7 12 0x8c9eabd1de1eb1141d7aab11627d8a8689b09b2ae7a86a244ad5645a1a955ebcc428f320e854a8ef8c88cbce1a444997a8fd0ca839fa79c64ad1def50959ed5b151027f8f555a159eb319e9684d9564fa14889e66aa5e422149520f31121798977e90742c648391588a3ead59842cf43d90a955e8a599efd222ad77842bcc839136ac7e1ac3)))
(br 93
(k 6 8 0x25cc6196ff196cf59cac5e92e54c96996ff59c2c3be1619688acc47af59f131ea95894c4494bd5662557b23)
(br 101
(k 7 10 0x465373bd050a32cdfe2a72b42d1355cc49b8b38ca0455857aacf63bc8b67c9c778a8cbc4ad374be32cf598af1163bd5eb34086a9deab0879791367ace634b2222cce23cc778f34588759cdc979e74b2889d23285accef2f65a14b38c35aa97)
(k 7 10 0xd52545f99e2ac970e34b91acc25d3e6789f434f60813dd2c9f09890307a5b3d662bd1109f88b14d555c4c26285328852f5fe6a91155888cdcff13788af5670b08692a814290d22721579215262244c3287b40c6490c342156645a557af3)))))
(br 136
(br 76
(br 134
(k 6 10 0x67cc42cd2f2f42cf31e7052267989759cdc518a8c4ca34b8cf4fd2f5dbec798cf26c44d2ecb2cc85bce6e146851de8590b33ea29721697aedf651067ccc4fc4df626d3b799194de16bf)
(br 119
(k 6 9 0xb3242cb1665192765976811276593633d768f059a5e5e2ec9b10eb385851a5cb34f8bb246a32cc8567c6c4b99e12390cf4b4cc47aa3b492888fd746d1eb21ac82ed2b3146442b165aab)
(k 7 12 0x94a6e7b22cab102bb17632d0b2ed0233d57490bb7d9ea1164fb14f51eabb8d89b19667a533d22633e6e44c214977dcdd3ec504dd3ec57d996f53289b9f7491967ea173d1965db147d996f54088ea546793ead0cf8e8cf458cf25d3ec509f62a4ef555c8432c9b2369bc2e7a0919c576659672f27d0b10b599965dd4e32196599372f15d8ca4e7b27caec2deabd)))
(br 119
(k 6 9 0x2cccb10e4d916c323214665da66222b3147692810cb4393e2c28cb2cbb67a3c2f50e2f53e0d361113314659f1b08aaba40a266210e67b2c448fb67b0e92d5)
(k 7 11 0xc311b4dd9e61a2c30cf28da7c9487aca586236cf30d1619f1b4f95c4f89f8e8cb52894becc37aa046199e4fb54859965d842e93159b8f519e898d8bb22a46576cf12e8ab0e52b309baca52a48f326cbb4b494a361e6a744c8fb2d4b5d8c88d8bb2ccc326e527b1764da3deabd)))
(br 94
(br 126
(k 6 8 0x1365d91b59cbc4ad536595359bfc8a92e13e8b1ee4ef3116839493d91332d2eb6865a2d4a25d434b522c3)
(k 7 10 0x2469b2463fe16b30e277aec388ef4d97612eb322677aed331b12d38861a172d89c1c4f8898c6975991513f2709ba26cf95a5cf64d9154f44f94f2709138b3d16f316621c8b23d9e30ccf4b88715950d9e8b20e9104f4384f47a94e230d530c625d86fb08722c9e22c8f5d92b3bd2ecfb087f99e93a2c859fe6793c839661ed9ebb2163da5d32cb))
(br 119
(k 6 8 0x2ec4dd5ac313354d86fd0b38593354d3761895a67614dc26761418c75367b2c42d324f859cbd2354d9f1b)
(br 89
(br 103
(k 6 10 0x44c89aec03daece2ad95cbc52cbb89c1c958949ec20cb6459c696f31329b89918ca5aa64ccb6264c42648115ecb51091d9577211233538c6c4582b88123d2c27cdcf64dd4b4382762a7fd0d06cb)
(k 7 10 0x41c8d92b256bb7fbf4f32167990e22c8321dfe3cc96bfe42cb216798f34dd137f92f2370b3fd761ecf342c30976ff65a647e9e640a7c0b713a1894c4e0e3fdfa25e8f87b5fca4ff10b26b4bb4cdde60ae5f4dc7fc4e3610e4bc7c4392f2f3fd96c3))
(k 7 11 0x3f4f31e6215133cdfecb0bb8d8cb2ecf342d0232d0b3ccae32c89aedfe990f34e8f37f8bb1fea9a5e36c318651a363fc95a86717989d266a1cdc5dc6c95bfd96cf1fa8390647a3625f373fd1b4d8958a59ec8b9b8712b27b8db3c4adfe1a4a59b936bf798fb28633de7371e6ff15a428e24b6262049790c6d869f)))))))))
(br 78
(br 104
(br 126
(br 140
(k 6 10 0x1ecfa54e0e4ac8fa5e95a6ef3598ff30df2850f95d8ff5991b6794b3fd1b6192f33de72511b9791b7f8bb46cfb6789295798bfcfb46d8715)
(br 125
(k 6 9 0x85a54d5057b24fb351865e8c92f66b410bb30caf87ce45d9862fcbb2e6268dcc4618c32ed9e27ccf30e362253185c84192a4b0d4233c5f9925cc2d2657a7609330d73495057b15)
(br 135
(k 6 8 0x2ec5d89959cbc283135d966ff0599774989b3c4e5493e5762f5670b1134968225a7d0bd92ae6922f672c3)
(k 7 11 0x599871b0cf5d8bd79987132922ecbd216c37ca8461a2a19e798b92629abe5865b05ebe4b961a2c4b59ebb899351f32513250cc45262a98cdc61828be5267997b411e65e89310ab32929288598aed332d85afc838b98a8282554289f5062b135183da166a8bfa0c4de6237070a0a84a0a16425266a2e65b132968dc7d86c9))))
(br 138
(br 81
(k 6 12 0x21516c912977a84bf618a1a8ebb67a771346c102cf5993e26d1b285df230b91c5260a194bbd862e4ef438853d53efb)
(br 106
(k 6 7 0x169116935fc2c29294a4d7efb10e9287d4295e21695afcfb49aec27e3e4290b3ed2622c45a6d4215afb1f294a9253a85dec3)
(k 7 10 0x49afc24ccf5fa1e33e46bb1f633c9f398ef91864d5d0b1b07f4988724c8cb3d7624c8ca7c465425fb3d661578dc658612224507193243989f4192661bec3fafe170718619e91aecb324d2e2724a5722870b8ca4df6166931367787b12b7c9fc9b59b3c859364644dcfb490fb2977b0d420fe85a4c22c7f4294249b0d92ad)))
(br 144
(br 133
(k 6 9 0x43d193249196664ab44987d97f3148d760ef2f43d2d2fd66990792657e64b54166838c8a7648bd16fa1a8e6114a59a157ef3)
(br 140
(k 6 10 0x57bec7daec7da8c22691a1d4db2889aecfb9aab43fc67aee27250b127c51b2496a3ec3a68bb2cd322cd255e8519162f4af3dcd52567c6c33d925f9355e861a5cbf3884291b9a94a92bfd36f3)
(k 7 11 0x46c41cbdf625efb93c345f8857d8bb14afb388f3284519165dafcfb3266a0bb5f992d5494f3938cf30d233ec8d9aac977c4c619135d9f617ac333e86166cf236c33f859cbcff48c50cb356946cf24633e36c34d891b0ddf0f)))
(br 150
(br 133
(k 6 10 0xbf2ec5ec6c7d97e3e6762ed0e324fb12645afd7b0717e17ef51f2929ea9143d7613e87a34bf59a645f9864944cd244c8995fcc498be576d51862848359852c657ef3)
(br 135
(k 6 9 0x1eabb119598b30f59aaee467b14648d7687146598bf2564d636b324a7aaed1a28d3646c5997651c4e32cf2323889ca2cef519072331b428a0bd5aac3)
(k 7 10 0x14a295472f0bd4f99e61c6c2ccbb9185ca34147497a9c6863cc176717ac8c599871b9a89f24c4ad9ebb19ea33cc4193e45b0e4e25e67bec7da36c33ce330714661822d8735838b3798bf2edaa2e5415245ca934349c5dbbe4a05dcd59f074942fe9a166919abce3313)))
(br 135
(k 6 9 0x57bec4399ea31fe8587aa35196792b494f591aec42c25e7fbd5328d3d8429ea8d67acc494919237ca1ccf429075e86791a4fcef3cc95eac3)
(k 7 11 0x7aa349a848cd525176f546c1c42885928bb7ac2c3ccc31873583853bce1a43616c90c37aa162e44999eaf19e61bd61afb0fb51883ccc7da8eca216af1538390b4ad6717a5ca2de651d954a50cff17a5790b3cedf6d2ae42ccf578c93ecff0f64b99eef3b9f44196620d9e2f459976932fa466a187571667719e79a16931767f8af85a0e4b19))))))
(br 100
(br 119
(k 7 10 0xd513f4c429a9dc855acf49bec49a464648987d8ca1444d2390ab6362267b13589935a4ab4216268dc65fa2423f52150d2489cc5aaab10b3ec82a167dd0e4215645a14939c88ca84b9045ccc50957357cab5fa1133128490ab5aac31095692186a3241490c2d19448569728715a5ca4c24e42ab4b88f12a24cc382ae47d8ee4baae6210542526b904ee42fd49ab439aad9ecb)
(br 134
(br 138
(k 6 8 0xc310b49a3c618fb44caba430b49ab44d5f68da8c5f92642d2a12a7f5e88caf456a4d16f32165e852d2a9395824632b91fe3fab516cb)
(k 7 10 0xc30fe90a4d5a425462acc324ccf658f34e616951f66196229a67b2e421471b3ecf332c67a7f218c89f4ec47a2c32cf33cc86170518679848a9c83ac857aacc315ef33e885ab44c91e79a0c4087f58a552625d070facf6585797a2f516f31312a8f33f83e95a8167b2e1335))
(br 140
(br 94
(k 6 8 0x914f99efd21693085838657eaac7ea6e257154d62622d4e5cbcc4d55383849a859e3fcf31432b22e2acb)
(k 7 12 0xfa851fef3898651bc89bfccf7eaac61afc8594e29b654d42ac562622aff65ab42271b5587d98655c1d1b266ad1f63ed1b2f92d2371589a8e6a2271b0ca89a8c3ee7e89ab642122ab11b29a67bee0a2ad2b3ee2b217ea7c18685a272156a0e0a18a889284309f50aab1532ae4e20cb999b0dfaf9))
(br 152
(k 7 10 0x2fc3ce16ab2842f9969fa26ad14679913658cf20a8dbce563cd1b3ec678f2cb12624d962fc93ac5e72b3f8cb12e5fbcc5fa4cab0c32ad5a3ce272185a548d915415f646cd5242ad0d590a8e2630c49becfe2e51a46d072650585a7c618839ab09898ab41c618bf55b5616f9)
(k 7 11 0x2567dc85092430b13f0bf4fe269720a4b99e9f90822d3725e6b137cbf449885a4c93a16cb4a885a4cf329a94a72a0b2d7a3f5f2b91968384a95a51c55218988aa42fb20e2f62a2571590b2cfe46843e7243e2b2b22abd1aa83be4569aa659f6246d589c86161866590b085065c766f1589a2e42ad1aa82889ab4ab2fe2a22d0b0bf45b0c09f138eaadf224cab22acb5ea85fb49)))))
(br 92
(br 124
(k 7 10 0xb32ecbf1768f85c9430d762fc972ec7126617070ad4ac242c57621e22e32935689f1264fafca151c5433cc38c86197719489190935d88b61a16bf9882ed0b28a4c5d88a94324b4b3299d1685b0d42fd)
(br 119
(k 7 12 0x3ec455266792361c1433c7da1ac382a444559622ac37ea8406199f6196b2cfd50a1e112c31972b115a4c2e0b090fd6188f22c937d8cf27c7ea4d2e0bd9cc151548867c6c33cc324e2acb186fd5082ce730509321d4621c9365c5563190fb4153241523126fb518fb2942be937dc5461c15fa1f6950977ea9485894bed865251d67c54a492a86c159731)
(br 134
(k 6 11 0x7dc1cf332c7da0b270cb24e0a2fe2b0b0cb28c5993e45bcc7d12b3ed0b4f8915990b3ccee45a4e0a24c49a3cad28c59916cb0a5a0d66246564c49145bce2b19)
(br 94
(k 7 10 0x2ccc320a4ae2acb11565a0f271266596641d1b14982b2c244719fbed86fd0cb9387989765cae16196859872d257057ec2433ce24c848a7ccf7e92f22b070cf38bf44ca0f0b498459faa159845ce44592222ce2fd619392ae48c54a6bf5e6116fb0cf479260db1533d1659a84454fd50a5d9719)
(br 89
(k 7 9 0x96a2cbb32c163151270938a849590fa49254c882cc48acade61253fa630565a34828cb8a87fa64cb96850bcccb84c2c2132b5260a21612e9395c166212b948959892925685c16929350bf47ea4a9189712e50bcc17c774692ecb1e64993efd95827d467e8754a4cf65c54519fb05071418935085d9968358c969319)
(k 6 8 0x16cf30ea41cfd8287ec14cf7d90514a6792e55ebb1979a4c5d9960a1659fc8ac2c4565241479afcfb98bf52695))))))
(br 88
(br 140
(br 101
(k 6 8 0x7f9e6499dc23df65591550af4a99861ea5f2866225f4d10747528b1c2ca32169308385b0e2aef0ee1fe7714a839294224c2d9468d0599092f5da0cbeb3)
(br 94
(k 5 9 0x454f51263bd761133ba147b5988f4d994839e611f694864aa11ea9c8f33d64271)
(k 7 10 0x216b31562ad3e1571525685c8567251f24f8ab42d67070712d830a125b59a1a1dc4b24d0b166ab26e42f327e3ec9326cab28dde11355ab44bc6c90bcd66c31063890b1070f17cee41c89a2aad10b4ae4242cc396c95f220b2f25e87c2c535052665e9320a1ec97a4d32ff5990b12b28f13559862ae6f2434785c951b0b33d98606d4cc2c17e42fb49cbddebb)))
(br 124
(k 7 10 0x96a550d157251662cc49d5aab2421669996c2e4a42c96aae0ebf24a83885c965a2128eab495c361e41cb0a544754915731428ab50ab4286c22fd2d7fc9646bb1565083bd0aab10e92a855a43c85cb60ec3)
(br 132
(k 7 11 0x59b2d071422ac4bafdaa2fcab2850f83a54454659864bc15de48ca1286859df0559ab42acbf415662eccb197271565fc2cef186798d541cf35f8f332e0b674a8f315395b2c32e0a4fde6b310565bbd43310f35f90787c34978c348e0e2edaa2cc77aad96f5)
(br 76
(k 5 8 0x55a7c42c929eb0f0b3055dbbcbd19632cf525d760bb92c2d7eb3)
(k 7 11 0xad17a3cd66a11aa42de6bf059afd5a6a83be1e26cef82ab4d55d877c54b3658ab14282b0c7aa4682aec5db543ec77c15763be2a2ad66cb2cd2448d415587f98685c950d8785195abb0ee77b2df615ac309b3bd5abb1315d84dc354acb82ce48297e049a94ef05658f34f8a13d57a24c8daacfb25e56c144d9ea3d55ac31157d836cc4a51ea7b82b2dde79)))))
(br 94
(k 7 13 0x539de839e60cb354151565d8432e423d62a712be97a8e51cef186a3cfd22ac843d86959474bddf5913626ddef524e67a7e28ecb77a462a26cb333c67bce4325125b69052831548bf40f32ed4e659964286882b2dea0cb55c3465bd522233133cc25515414416a64159f19b0b2c061c1e6a9541692fd50c247e907868027d4ce2fd55a46322fe4a12a8abf444d235da0e17747122c37ec9542f9)
(k 7 10 0x196f50bb32d56950f55fa7c5084fa2c568fd98942ab898a11422b5329326241d42ab8592d24a4b662950772ae4687ab5760ab849c48117e47c83a172d44cc5250f2ad1fa1ecab42c9b27841dfb0b15a2bf213f57f1345848e2aad2169b77a8586f9))))))
(br 93
(br 104
(br 126
(br 92
(k 6 9 0x2b4c3097c64fa9349433cc3879f630c9996a547d857a4485a665ad51fe8599e54c37cbc308df0b498ad61c1492a0a46505539668d)
(k 7 10 0x10543c3ed266199f190938589333c7c882a5a9998c2ea68f0bd3792e46846953508bd4bb0c1bc975691acf8c877a8cb321e59c2ca98ef4b91acf4cc6c898599f32b87812f214ccae0a2842ce7a98c4c54d425e88d24b4f49cae32ff07d9a44ae1ef94a844e5b0f3ed32d5))
(br 144
(br 106
(k 5 9 0x88c8c489323152e132c53cc3c948f20799da169325c3ca6d6243d1342d32bf)
(br 141
(k 6 9 0x233232cc3da5c519364a88c9de854bac42449526cf25086d11924b152ec3092a0aad488794a90acf0cf96a0a33e1e54df623297a1e7f98c18d0ab39189120a18d0b1907b7fb1467bbd2e99)
(k 7 9 0xcf30d2aa3226829ea48a641f71541522ad0b151897a770f2170525e67bed5a232cf0938c84da14c57dcbc829f65fc2d330d226858971070b4150f2325086342c8e5e18a7912e50c8c2658b050bd3c9132a72b48d0a2269348c655aff)))
(br 138
(br 72
(k 6 11 0x49cfb11b15b29508a396b0c414a19482bab4a10f6af8c889a8c8f2e43bcf71b968568ad379060ae7b50ca450c6cb9a1b3c5c8633bd4625c5cc14fb56a4c879f6d5)
(k 7 11 0x232bf19ea12324e5fe6ac3c46cc6a315a5391b5083fe468f2b449936d52d861ab50d24aff12ed587893434d52366a98c61a36ef519e4478f22048f4b893146c34a8355263bd467d12b315890b0ef3d9261f4f567987293fc26cef94a331b508d528d726d))
(br 150
(k 7 12 0x55d0f28c545328c8679a499519394643d4b391a1667a661f1b2ae3e513518f92661ed510b879460cf32a648f0a15e8f5589234c89567c3c54d86678cf77a8e36077a558658a8d7210b44d32af24ab10f985a265b43c878cf89a8daa79146246832542848d186659ac4e0e264cf47849a8c995c8509ecb312f3d8b385a644bb0c429353bd46227354953226a8d59b3e3644c254c657c3daa91)
(k 7 10 0x4446aa0ea31fe51c646185f319defb2327a92b4ee1a24a7ac8cc311acf8d88c9f5fe19f1b48d2b6ac3c6aa1619e8d839f626a6aca430e6a628af6ac345797b25059c2cff4353248ccf6abd61e24667abc4baf4256ff928ff42a4e3291)))))
(br 92
(br 126
(br 124
(k 6 10 0x26295a4c2355649a8497a520951948da8a4ca195c3c9d8529ab3117e55c96161fe9929443e167fa4c8711eab90fa9aae572d067c9c5590e62cc6262648d21c2a32f52a4ca9aae5719)
(k 7 10 0x18c8710950aac848fb2fe629322620a998591320b0b468234974989382cbcff08d54d270f95acc8c8989be0a295f6416762564653189d1c4c6273b093256774b87752d4d56465154c4968a10eeab98c4d862945994b54d4789c6497bec93c159eef))
(br 132
(k 6 9 0x3e4ef12a67b2c7cb543e4b33be261dcb391a8c95a16445de3be0a187074458a435ab0f10755865cad6630cab25e85a5cb3196cf778af32e1a1569545487a4696b55f291)
(br 138
(k 7 10 0x932b4cb12b499963ee4e32e1625645a4ccb8cc3467843ac546087589231965acc32e1a2fe4a2a2d532e5628c58b2e3221656c9487c34569aa65cac5195a256cf65c6522f919e498ab30d4624c508a136922cf6591112630c9394a455aef)
(k 6 9 0x19e658ab30d46ef0cb9588ca2305778fb2ad2531430e2257846ab527051f6d58682364a8292ab311b445566189967bbc42d07147114a92341c95c644c9570b92848d570743c23d570b6abe65a91))))
(br 88
(br 132
(k 6 10 0x15b0f10f95c142b60b310b3569971910f779f22330f5ea3c77a6221eef8c92312b138887748d2b83aac2b49597996196b32566204c9c65e65ace32ff12d0f64b957239092b87b542a69587a270d)
(br 144
(br 140
(k 7 11 0x9fa466d17e48acc3e882a4aff36922bd1ea2ccef3ea8c3692225f0d28685a0459bfd4acb0872ac811324baf455bbcf232c9b156ef48ab46580be63a9cbc65cac65a5f0b86842cf6369f325558bd32c43acdfe262919dc633bc4bace3685)
(br 119
(k 5 10 0x1e49997bec2924ccbd4785c151b044cf67d254f5888971ed5a51a36ab)
(k 7 11 0x8d92b3110f6aa372522243e366abd432c4a97e9982c3443cfb4b4da0974a966691fe96a1ef9428929eabd3c9c43ed052fe1a2fd2a0995095af90fa5090556af443873558fb43cbf49a56561ab4914b250fb4165e5fcc497885a093182c3455be4ee1fea123686a5c3fd32bf59c2c829f687897bed0f0f24cc161a48c91a36b31234c9972b7f83cafdaa9b)))
(br 138
(k 7 11 0x55a36ef12b4984795b0f214509966d13f44d1e4ac9fc4d5a65a457a0be5fc2c97c6c2359622691a1d46ff598912170d2560f6911b64aab46ddf1902fcaa48c95560bd97c64272a4a349b9193f8cc95fe25f0f12b65c661af9)
(k 7 9 0x48d0511a3fcb64acef55c6448d667c861956fb46ddea312b23aef56a4a86877b0d0b474ff8cc3c928fb43d058688310a52b2c65af441996b327e98bbe3291097c64659322648742bfd661324991e194879567d4292548c657a46498a324c52a48d0b92aac988cb8c90b92bfdf32d))))
(br 80
(br 94
(br 132
(k 6 8 0x48c56913888cf65c842b65e88a0f0f22224689c451e44cef5699691129167532ac59bfe562ae26fd)
(br 126
(k 5 8 0x5244a61e96be4454d211b979ec32a2d4a1567fa94da4bc96d1c4795649d04978de47d0d2319)
(br 144
(k 6 9 0x44c46d233cbd43d6524bdfe2332333e362372511b8ca4aa5236f536a640ae7111b2ba6cc54892546d431167115637b14f2ad0fb2371997825e37196784592624cf22a66f48c65fecb)
(k 7 10 0x10f52a647fc9465a0e92be492c4423e4a495f246c48cf6732ac9298a8f88a4432c4da3e4a4bccf2b24fdea8f32ec211f25116ad3c87113f3be4a8f0e6479fecb1434bd352bab522464ad11e23cda2468f48c95f22c24dc94f50ef2ae4a282ef7a9e49491b08fa1ca5de7ca462315))))
(k 7 10 0xff2ac3f4459233dc6c3dbfd32205862230927e61919898da2b49952a2d57211865587eaae12ef1234c98609198d0a997f8a32271155891996ff30c91a0eab848418c621ea5cac8798d32ff1137fb0c54e8217e22ccf13a585fd045fa1f539590f9daadfaf9))
(br 124
(k 7 11 0x21677a5421b1548ab45687fa547fc648cc352297089a3c31c1d2a4655aab22a9690f8692d21f0d4c896a1e55a4485a46424fd2168486198cb57e87a652a111879e4469564361e9156b543561e354ab1aa65a964214a6ac3c958a5a092b8caadfa1ab0f0bf3191187c241aaff4286aa161e1fecb8cc844ae1e256ab256ff8cbf532c5)
(k 7 12 0x86c3c20f0f12b4aa5daac5077a1ead3c90d3fc91a3d2e41c8f1ea7e92383a548989777ab556bd2a65590b2ad168690b2adde1f691cbc5287ac3cf75324287c2c8c9198298a44c62c8cf61eb0f10b194b616975e895a26ab1fe44556950fd44556ef21e2fc2fcaf286f590c8d0f4a90f86b543d4a19231991842cf6679e61e11997c848cbf4a9c3c96a331323262c8c479ff0b4baf61299))))))
(br 87
(br 104
(br 125
(br 126
(k 6 11 0x51b24bd1165e8734c9533dc2c5c913445de9311144e9a8aa360652050a399ec4de228ca268da5d07a9896c15155ca7c1cd0f0ca39c443dc4d159b88b8d972cf)
(k 7 12 0x1bc629ec465469f24c64a32cf2169193e6499e85146414f54c8a320a5ca652218a77c448f13e67c6d0b2d12624c730734f99e49a142b8c53bcca48ce67b8889729493126cf0ca399ed5a1ed0d51844ea69f48c42936cf8dc845699e2e424e2244d5b0b33d1624dde236850fe4dd4390ab45ca8d3f15))
(br 133
(k 7 10 0xbd0fd509069f354454fd5c8d515a6ac5592445073f4d55f84295ac91fb054f86ab25de930bf294a18a9222f5fa1fac95689ca449bbf5322845e8fd4cafc8db244647e2fd0286a4c8da6e0fe7ecdd4241a7d0ab3)
(k 7 13 0xcf284678b94fb2418a77a152d455aa325264f862a2a42b259f1312d297193f53e21e9b9ec3da5b4b67894973190ad8a89994a6e4610a7ea644ddfa3d646c91fa3f60a4c8264bd9aa2a910c63fa14fd649190b9a9bf52e9f12242a2a10a44d23351164c91548c64fd64b3e36b3)))
(br 100
(br 144
(br 98
(k 6 9 0x19f1b2b444e362a72f33dfa7b1de89850d4c4bc4c85a2628636857e91325ca16aaac2acee2ad1644c2ae26890cf89a453ea321a25cf9858a11f28925d56224a12459ecb)
(br 86
(k 6 10 0x59cdc4dcfb4992f6116667c14859961fe2a6113e42cf3459de790fb4de6a4dc9dc362a2268b6a954859f6899963eccb9b879a2c43d373dacc59a7e3685)
(k 7 11 0x799966d09748bf43f55642cfd3be36850da7e8cb204455faab42913455aa32cf3132750eafd216798ab7e91322cb38da1444df2d59ea847e94665a6e07ca151589bf422a8b89bcc42d137cb2d5612ea10da2aa249103992eb34c9e67d2263ccef3ea462469b9ec9f59a1637190fb42c8dacca332c85bce0a216f38a8ef42dab0d)))
(br 126
(k 7 10 0xad28444d1b9e885a848ea04b9a4acc0f38ca72c511531692b9408b931522bd0c58c99e9da1613d40b14558a18e899aae32852162153d4d54155c9c5c8a8cde331589be44988cbec466a71b0854492e7cc4d56ef)
(br 138
(k 7 12 0x2148da8c8da84d52b45c9ea21679a2d5abd10250842995221e656ca4b9a4acc356268cbe44e4d54688f232858fe46bcca31e685ab479b55021e66327d62146659e74d10b3cd273919679a165cb55230d)
(br 132
(k 6 11 0x94bd5192b45e8c57caac1ec7c9199a854d0a9f62aae0e434f96ac4c1024dcc2b3569ab0b119232629172f44e1af3119509194881b6a6ab33c97bce1a226c542df242ddecb)
(k 7 12 0x11b42c8dbec2b491a36f540acc8caf49da3248e0a24cab87bbc87a16f92327a84f92946d66f50cb46d67199a891c65de7c865132479e63cc31d85967d0fb1670b23285bccfb051567da1642d9641d0b49bd479b14798cb3cd2e7cb561a910d5779f20bd156ef628ef7a9847cac48991b599197790732cd57ca850a157131eab301f66b138c97262af47a885bd5666a996ef10a216b96a8cb8cbe5232d)))))
(br 92
(br 124
(k 7 10 0x25a456224564a42477c55aaab088aad2a62831682ab6a8a3156d58a88c8d523e6eab7ec4c4793d6a92f356121de49a3e2a4950f4b5fb0b2321be5a4b448a2b196782833362c2499a5a284810de919bbf49dc5556cb)
(br 119
(k 6 8 0x2cccb11b5988abed469f1393f5157d9091ab1585a4c44e122a6adc45fa32cd523689bf52e3546aa232d9189194ccb1234490b48e328f1492731991a8e2aab)
(k 7 11 0x2169541465c546591525f0579a16fd10b2b62a42c62a0a3146d8cbce123ed0b2161272f1e5f7117e85586b8598b1916623288aad1f2d21641d5709166465564644bc45f6fda9af45992a28cb313efb232f31270b8298a6a855b2c8cbce123ec122d5559f7271622b5228d42c28ccf2ae362731b798ad85c662b0d)))
(br 88
(br 101
(k 6 8 0x3cc89a2aab20e8a83bc85f614b21828f314a839de330d10b8c88998c92cb442a2b1955be48a844c85093e451c5556ef)
(br 94
(k 7 13 0x24a8cbbcfb1f6466364c89147a6c1134bc6636455052428aafe1af3077c4448c9646246262269292511b31c4e324e5de7d22677a24495134fb1431a268d88498e0e95428f9464445254e5de791114e5de2471931a4489c251e3150d2271923290c95e6ab)
(k 7 13 0x9935442daaf31f62a689c86162772179c342550722b2555be4435213d88f3553610d7da7d46434ef3e52d08948cf944c8c91344c6d0a1e5aa233233e477a268951c84254f99187cc1e270955919425e6c5)))
(br 94
(k 7 10 0x2468dacc9193ef31497ebec3f4797d83ccf649a94f54b8fd5fc2c25d235990d7995309749967378584bc2c86bcc9190789889255e6ab48c2448d6621a47a5c24d1ebf8592d42447a463152189c4446626fd20e24b2344cf648d1347a4556f9)
(br 98
(k 7 10 0x89156fd4646795633c4da7c56dfa89aad122accf1f68d9569f8cc844f8899fa65c843f626ef55886b5523090cf6aa16464d50fd8cb3d9620e6592344e230914622741465972111999a162332150626fd089c85964ed0b10b137ea04215aa1b4856582166ecb848429414dea713057a0c2d3b7ea8556f9)
(k 6 8 0x21679c8455a841e5421153f542ab898a185be44c8496420de9548aadf233c96956ef22685885cddfa4de2a41d0b96be542cb)))))))
(br 104
(br 138
(k 7 11 0x1726ac8c21e919925fb54f609f57d92878b95fb0d163546aac46aafc7e8bf49ae677131164f891a76d55889311952a7d7e1deb10d55851191a7c3f9fa935c85cbf4af9fc93a8e6305f44d496a9615ca7c24e930f3115c8ad2e4a49e4a16abbd86fb05cd5b50e9a82b253e2cd9e26b2d415193ec8b0f57da7d871b)
(br 126
(k 6 11 0x30c8f21e43cc93ccfb18630df650d3f54d472424c65a853dc4d7ed509f6298619e4ba6442b25671b13e43e7617e87a0a8b618971054bb0e362230509dcc6268d89788b55f624e8dc15e6b9)
(br 144
(k 7 11 0xf321e82b0d130a561bec64a26414c9465e617e4e5633b036ac48562cbdf70d24686a1e33c67c3c938629ed0abf0bf4282fcf64fa158a93b2626d501ed0a9910acf25d6613305464fb48c978994ba7ccf629051f687a4667a840d597a8e67b14c64fa5d862543fa32850636199e4fb15931b)
(k 7 15 0xc579c343161b1b0ee7ac8c8dc6461c3c2e61a7abec44488c6e460be18662a5e231b8c8c312f5998667c6e1e3240f631cee1ab121ac37da143d43baa6c58d87dc45132c5aa2c44f8c961a5444e4e77b55721f687867afe26d504c55b4bb0d572b29c993410be7b0fb618c53d9dc4b9929f58844e6af327c46992cf59c6d0a3ec8da5c3cc6492e9f26acf8dacc3ed2a6aae5232d))))
(br 92
(br 119
(k 7 10 0x1424fc6c425155092e2849749b2c93a2a878fd425152328ab2d42c320a8a915286372312e25e5a525114c62a3f428586444a191c56c23150506d6187916ca191c5562fb10927a54e624b522fd1414c5ab15898fd09f38cb636062a5682222953556148cb4444a1b08a18c836c44d5a4c5646ab)
(k 7 11 0x23665d0c8d997190a493f05325e6fd0cb6a9f6828fb46e321963cd16871f69f6287dc9c25f1f8d91f79c662a47d13232f30c564a32cb84c3493a322fc93a2c89a4688923283136a8a0c4c889ab2362aac5588fd0d924bb2e1211955c8c2851624ca1559439dc4c44e32cb8a85fa2c27c878fa5a5090947ceeab22a47c8acee1e454ab8cc4c8e8ff47e5a3fd1f8cb2dfaf9))
(br 100
(br 89
(k 6 10 0x8490a8a9ed293fc4b90a3fe2a25aff7ec4c22dfe47e1af319e4551f7f91533e26cb12f33cf38a827deb39087bd67285233159a819f0f9ea633519613e7fc4d0b19908214a148cf427d2f42c65fb1b)
(br 124
(k 7 10 0x1191424b50b0717e4fa2a878c58fb547f9aaad886d6d562ad2a2723552aab91b0c4250a8a89388562aae0e49cc54244694256c55aa2241aa8b5fa8450b147fab442a322158a24c7713e3890285569415244f5352bd4d42ab7ec4c3fe328f8c32accf99915436761fe55a149745626cb)
(br 134
(k 7 10 0x951968da3e4687abeccb93b541ee767d99632d1fac8773d43dc7ccb6ab1423e67a559632daa8c8122b197bec27e371f0da4b99ecb62c8447eb6465e649e261b49722ccf44d9709226355f63ccfb4a8a72fc7a9565fa54c64d48cc6cfb4f8bf1ea65ab51715)
(br 144
(k 7 9 0x2ad0a890da2fd0aa112f3fd963fc93a2a4295626ad1866788797f136a85fc4d56c508cc6c7eaad121572346cfb236a19ab1356855c8d1b3ec46cab8f8ff0bed515b1b42c4d8a9f17e22b135586aaac6aafe621e6ab1566ac4c84cf43cd5644dab31938c332d1b0ff65a37313ecfe3fc7fa3e10abf89b547fa3646e3e7d84497e8589aad8a95)
(k 6 9 0x23a8fa2a8caac4b4d555c8c7e92d3f556425156ac4c8c9fa8a9156abec4665a2ae3e0e339245eb1b)))))
(br 88
(br 101
(k 5 9 0xfb46425f217d9218289ca95078c9dc8cbe447a368284998721455f64551b55bbc10f19415feb3)
(k 7 11 0x877d95679ce425e3615b3dcbdf643cfb44d572142421e635583baae46f9050e43238d8d521a91c85f61f61de472142556ef12d25a82a33218d8d5089889074bd1942c352d25e86c85f6444f51132d2828c9199087da272196a1420e462828ca5a8589c25569f109879f68c88dc6484aac0bf2f90becee43d2326c1fe779190f89aadf21f70d0da425393baaddec3))
(br 98
(k 7 12 0x19eab15633ca4a5a4fc42d0642ab7782727b9691346dfaab0919dc42a5467a2c7da469f55c850d4cc446a88797f135591613f91a26ab2453e2fc91868ab77c2421556508fd11155c240c64fd051955a143f5fe3f5aa1b48510efd2a70955a862647c2adfb196589089984b54226d5227119084fa143c9dca184aae46f9)
(k 6 10 0xef44aadf222c33d23909fa20491d262aef22696a1e91be542c31133d8fd559367d9134593212b313d513436120ee45543230992864e49e12264a17e82927d31916a18ac4df2bf)))))))))))
(br 126
(br 93
(br 104
(br 125
(br 103
(k 7 10 0x119474a5a8f1326a234d59c8469ab630b74897b5396c5c9aa5b0f24210e6ac668e2bca389932cb63a12ab9152d588ccc2bd0244d190533bc3c3a92a45d0a45d276f4e8488ca9312641abd7225a45aa442a5a49a75ab2f1225797a8889512ac3a7846a544ac845cc14e71b)
(br 75
(k 6 9 0x23288b5421d3a275aa194d541572932ac4e92f5c84aa3cd546c21e329d08718d46b9a785ccb443a7672c3)
(br 131
(k 6 11 0x11b0ab968c324c8725646e6aab2faa5311561ab2d8bc642bd573912b45d2657ae421c9330d3a4d5561164ea4caf5c896a5ea913a54a34ab12655afdab49)
(k 7 10 0xb91571b216888c34be37551570517e8992f44e9288b5442e8e42e4e24e97b56725f23215e49a76721aa690499d49555c75522acaf0ef45d3a49d16935c85c8d52e6932b232a4ccc5ccc43bd174992157ce4da30c619570f1aa5ba1727142549722a5aa2f53a8dd1cbf15))))
(br 135
(br 141
(k 5 7 0x9722ea3067cb51151a0a730b72ad52599252a72d8088d33e225d)
(br 78
(k 7 11 0x16680c2c52455c662a4ecab17ac3839071561ab5943c65f23e549293252765f9471967ccc142c30737caad2a3e48d2e50e2ad7f2b0993d90e21d86564234f749678c319e215334913b43953619155593b17b2f7f94352d4917b531aa7767c648ca822466a8ebe6ca565410cf2663a255255cd24bb13)
(br 87
(k 4 6 0x2accf1670b1326782eb3d7233daa1755713)
(br 150
(k 6 9 0xf913233d5226a3bce6957caac518cf9a82662695d260a0ab354151a2ac839f267cd52ab904ba545fae65616667aa49950626d5)
(k 7 12 0x42c5c8997fc4c7f9aa5597e50cac5585fb54226b34c92aff428cf0b34cbfc6791ab9172ab13251b5676414953fc8caad7a550ee464f95e8f944c226ab7c99e7142c0baa13d99eb3a982733b559dc0e72b82c457244c8992a25d0f3b2322fe57116a87ccac4ed415262a1427b598bd2fcd57cc4dfe8b)))))
(br 95
(br 133
(k 6 11 0x12d2bcff1f29d2e45c93ad50554c53a5082bd2d2ea548d5c91141d52ab1fe195261b4ff5088b27422e92a88ff98a848ea0292abd11aa8ab2e60a3e4b31723e5316a8c42e656329765a99)
(k 7 11 0x354a4aac558f94e972931564b5196792d8bccc599424752112f512969d498b922b4999bfc4987b13a8ba4d7221d176a87b1314ea4dfe4b496a759e126b9132d51721dc934eb3c24d3a54942ff1470e2f94e8f950836a357215e551b53245552abb28a10a17f9568b156af29224df2988aba0a745c8b92a5566acb4bb13))
(br 130
(k 7 12 0x2164ad0710741c2d1e8d8a5cac56c4dfe6925633e2615e67942308af48c4d5625e2f4a1a88ad2854b45c4ca5cadfe12b50bfe371912e1ee264c498a3e1615f1315f0b5591948455d16a8c4dfe166839ce369913224caf48896c4c55cac49a763986746c97abc7337c6489c44fa25c444f6445862be16ab4a90b41c9733cb312d98a451ab9)
(br 140
(br 137
(k 7 12 0x12f33d531868a91ab910a19c3d966459bd42ff1fe4b59e4b4ded513a22dfe1721dd3a6ab3d1a09321ede08a20dbd9e9d15e2759eb925ed510e22c9da5bfd0650c4adf35749c7792d679ff4b5589333c418de20d9f530de6786f33d1ab913a33d1a2f542ff0ff5992d67b541dd9e132d537aac6365)
(k 6 11 0x6794224ccf2e4d5418874b9573346c09d51be49733e664865619e7316e67956a38dbbc3e45ca6221df34b9582f5564bc8636ff))
(k 7 10 0xef15ea5c1c3fcaf8991b7791b3fc9aace89abe0ea920e2bcff858329aa9189be42cf314be1683885a2ef94e8b726237a663619f1b41d134b849d2a4ccc44abe5130c30eea3b393346eb25642ec4d5e236950ef1367c1c22f3d48656131a99cca907b4aae636444a92e42e59e5d89bbd572d))))))
(br 92
(br 124
(br 135
(k 7 11 0x1094d515355260bb13578653543d9569596a444989e5f92f4ed2d4384ce922ce7630e5a87256bfa791925a4a8ad2ad7f2b39d44aa861a762a28d8a4b54a1ec4c9cc619752aa1057d2b094bc848ab39afe5711)
(br 95
(k 6 9 0x156a124c52d26ff1063d9264394b4944987b50aaf2b49eca55c499434b2ec4c9292b4c6c62ac9aa4a98a4c55932a1a584c8c44c9765b0b)
(k 7 11 0x55cad1145c8e855cad3d8bbfc928ff9ea570b0ca529471ff31106c34a8955590b4bc1c4551a32d4a25d464ec4b9473325e67d2e0e10659a1c21d06a32972b7f8a5a3467a0c24caf469426f15710e5589d67ccec22a24eb3c95bfe962a24e9dc7fa4c48abc328da5293aa137d94508cf0af2462e6f46b2e2719)))
(br 119
(br 130
(k 7 11 0x12b43c49d2f16148cb62624e570915e9d82943d9f48d95a5f495089d94da9c9ca6cad2f40c647d927095b0a7b2d89825ea18a94a4ba4cab22a2d54ac395c449387b07b96a86ab153ab957af82fd8e5e9318aa4b0e561ec770f64c9bc2565a1dd3a5d0c33f9023bad62731)
(br 125
(k 5 8 0x51a9452893a949797a4c5193189aac33894c548aa4d3a254a596b0c65a224465e44626cf)
(k 7 12 0xc31871346d0114265c244ed334ad2f8e855cae22444a12ae2e1fe971317f8a7c065ea512ecf07b4a8a151aae361eccf0ba0eecf0eeab5acc4a692e558cf5ac46272d12e55a2a12ecb5291b1872f5a855c6d462cccf166679563119e4b48b55942a50a1a3a5f1519e55869284de33cee3fcc32ac46e76cf40ad62719101284a344d2628d1355850a5488a944a54288c55870f)))
(br 139
(br 89
(k 6 8 0x11b4b46c89a561fc6f196cfa5ad441865c4cde0a1659bc1ad96cfa5c64a589995865a352f8ca230506f1de028c887126509be570f)
(k 7 13 0x10f12665bec10d264adf71115e2fc954042fcc6a12bd32226a598b19414a5bec4aafd26142670771b65a8f2fc99abd570721e17ea17d8fb96996584459bc99a5643e76969dc93116a108b21e961fe8b37b2e3246451c3c3588b43b2e020fefb0711b50f0f25abf88a944ce5a24c4aabc8da96cb7d8bf103138487120a91122a920a2d447b2e26818c8954eccb8084188b5fcbc295065f91355b5622cf))
(br 89
(k 7 11 0x4f52b26288c145a850d24b537c642033596a0a5792b97905113419135aa0b4967c1c978872bd2f96895a632f82c2c95a2644d2b2131b828469bd131053792f2b8cbfc25f138082d65e0c2b58cc4e92132a114a9684ac25424be227b08d16a4bb56228712a25ea9c2511829112ea4e570f)
(br 84
(k 6 8 0x61bec899f6cf0bf469aa4b4a1618a184c1c52d566191367c044a5422fe2221e30ca3aae5a2ad4309838fb43c49c647da1e5fc454b2b)
(k 7 10 0x5092e5597f07142fb1860ca46d452624c5349d47b0d430f0c38387f89a9e227053ee5e197050b532e2625cab8dcb5fe42c4e8c2932264cdfe4cc3fd8d5185a842ae262661630cb57f3125e7f95644d7e2ac1ed4296b0d2e24cab43ca3cb60f0925e4bd7e2fe162fd2f7d8c312628586594261f11))))))
(br 84
(br 90
(br 128
(k 6 8 0x812ad1b21645e36b30c39495621cc32ae6a2ad1b8bc1c45c47cbdf62ae2645c2ce7a852ae4a52f4ed22772f636cf)
(k 7 11 0xcf7dd8c4acff77a2633df68b1136794262cb419e569433d316967dc6c5f9492cca5878315571b77856b3e2628699a2c99c6ca509ec6d5acf7dc446a99e45c55b14bd10f5595b4912b5256e43d86a183c247f85597cff458ef8d89dbfd2d46d4a296b1a5a2fe662ae27178390f1136aa372f2526ac5c1bc8742942ff598814251b12246d0e46d09478bf459c59f19))
(br 106
(k 5 10 0x1110a0c260eab3ec3e487cad07559f6c509da1d0f3fcfb167134188f558ab1137ca0d8b19)
(br 98
(k 7 10 0x1ff1915e8dbec485febf25680895c447fa372121e7fc66ca1470f9caac6197e285561f6932fc808af9caae2f0722644cff8c889a3cff2268792984a4c43e527fb0d421fea55f8bf282ff113af97e46438c4e1e44dde8b10799a26af27a28696aa83fd0f3888f77cad13a0c2556f9)
(k 6 9 0x11352c0410f07998a9a3c38a74ff89c646790641ccf8c890b3d5a106a580bec7c89141c90a26f9272a58c887a9602ab24a83a2a1f7159092541c48c5626a1))))
(br 80
(br 94
(br 130
(k 6 11 0x7d9df290f6990ef41cff338c32532f166ff4589124e97a0e899fe49ddf314e92f3fe371925e859de30d1b42c4ea17134b818c9b408cb2f3fd6709)
(br 137
(k 6 9 0x1a483a229910f4ebe427491b28ff6589d263533fd6a1232d06f7fa2c458771ec6f48c6c5a9965b8f69d20c64262659a8524bb0f4a91b2ad8a20ec32dc0cb2d4665e23353879ed6b09)
(k 7 10 0x4c4948914c6370124a87be4404ca20277a569741d6a62c24a0a5a53c9894b2f7d892cb48dc65ff211de7d929958949dc48a6246d4b4f22e8d90f94c1e020a5c1d557fcb44ac7f9570796a440ffa5cc61624a98cb54b83a1e9d7c88f53d2f25aff29e25cb387c0446e62ef1dea5859bfe5a09d7c9674987cac968ffa594987c1e1295)))
(br 90
(k 7 12 0x4652eff0bf43e561ee1641dfe95213172324bbbc89a3625e95a528d9be2e0df1b85913257097facc22711486920ce45c5e32949174863611390a2c89bbc8d86f45acdfea512f7da267f9078ba562431945441a95deb7252253070879fe513d8c6978487dcbc98a32ff9081166925a40cc4be3fd4b19425dec3)
(k 7 11 0x52a64249232917e7f92e46d293fcab83c2461a36558c318646d4b2f7d89912f09858bf12f2b7fc8432e921f6952fccb948cb8c865c650983c5c23cab8887d916969318dc448dc853220a49146910cb52c86522552125e12ef113242ff8c885a26ab5f885a2e4651387d4d2922677a1e5faad1626689adcab5787fa530f17e4a8772551342aae12f9)))
(br 76
(br 94
(k 7 11 0x3e51109d529666792983c047ca0e67891214ff276271911162a02216653165a33d5314b2f2b490a2643994899fec58ca5c2ce323fd1342e6215a9788c1452a16296a64b8a7a9485a5c45d2f8d8650ca95a9b3e02fb0fb16e46e167fc266225e33ea7131c63209567d4c679ec22efb94867bec8cc4ea645c98d4c8cace372f11e8d895a9c2e02b5)
(br 106
(k 6 10 0x2fcc507fa565b3124245d0244d67190bf858b519efb20f194ec5fabe2e46455e26bf13b8bc3d670117e8790f628ab20cb69021269d97f5138c3c24d7eff0814990a57c4e32f9)
(k 7 10 0x59a54909de598b341c7fcc52b2d1de59867a54b3a98ef2cc96a5637011663bcb3808ef2528dacd5a3bc959ec77b3c17e36b34ac4498a221feb51febf2167da368b9082ae22a58b849a5c12697a7c04558ab4bd2f117780e31d8989395d4455c4410a45aae264ad3b7fc64318ab458ab88afdf2c5)))
(br 72
(br 124
(k 5 8 0xff43c43d074a94156aac296524e9fe4b91308b89ab5571921e43d1341d56d5)
(br 132
(k 6 11 0xf6678cf779663be021ecab2dd2a2cc77cc495a2e899dead889172dca5a6689b3d96b5117838c33bd2ec50a9c4c4d5a84b9572d20eb515624e3bd2d2d5aa0b314a84bc155a11e7fa5d8abd)
(k 7 9 0x9499e33df71708ca95f63ed198b84a54afb77b1442c67bec67c664246467b2c67c462e2accf465deb51f611783ad4ab10e54cab4ac3e722ac5052b0f12a29682fb21e8390f41d2ab5948832d4ab11345e9a838b5679ac8ba1e32bd)))
(k 5 8 0x7fb2d4b1912e29485a26af8790b41d1312b41d2a89c3c839fe89c6556c5)))))))
(br 81
(br 125
(br 104
(br 92
(k 7 11 0x324b7132448f245a2e2328aa1c7b9fb5443d2f4393e1ed6e21d05618d52543c9943f8d6309ecd32d139456c222e9f0f61ed22ab9aabc5b98621daa25b3f4cca9b093311b4aa0b3f79c4427f19445172268bcd4ca2b48ca2f4b49e0a0be651ed2a44c15313445124452f331124bc9c8ca233f6a9274fc93a7e61cd43567f3b14b8ec5e2a93)
(br 106
(k 7 13 0x12724c9fa8421d2e13b88a328ba1c9f23288a4e7e3bd0f12d79cfd56c51272333f5093944487a369745552c3096cfe324cc27663271564b479a14932f844cc5433f89a1e13555a862a4fe2229288a25158bafc4751b43c87a368ebbd1724e8ba374d4491b28488a368998844aa43be6698a862ab7)
(k 7 10 0x11d45464c5c0894562e9f57842a7c935f893232a161a744c48bc867e99a6a12d89a2e565134c6233f13f2f94327798628c5549933f20e2a62b33b0aac1de8925d3e2254727ef35587f0853d9018babd9228e3faa4a7a5e2567e4fd53116182165eaf18a4a8794293248485449532d08aa7e8e25485454429ee9e0f332d3d4744c456f1b)))
(br 92
(br 119
(k 7 11 0x53d492376127e99861b2c5b986a1a5899abc35666a179c643d850cbe5230d35879358b9274ce3a4cc529aa3d93e61d2c4be9af38cc04a7a5a4cd1b65cc44c62a4b92f4b4b730c9fa4d520a961cfec24fde711)
(k 7 13 0x53d1943a85aa0d2319024394e49a85872925e4fc046192624cab27c94b0ec24a5e7111aa2852d61a0241c65cc425a54cfe27014fcd48a91256ac21c4914f857c54b0c1d0222a96a4c40abc40b2c2c2a5c7454b562a4be0ea19484f8a949cfc6a96e32d3e2c25f2fc48a7c8114aa949d2c52bce3223a25535578b513ed54d596890d227d96a5808a924c6aa5b613ce2317))
(br 100
(k 7 10 0x57d292829d8a12b5e73f4bc9c849cbd1d11d80b55122862a14256c542be325095b07090ad449abcd22acaf8ea2503171224e59615671a4889808ad4066a0f701314ad20227f5f55a368990a7c12719539221aa45a36a18a82ae833f1574927e8da860ea9)
(br 84
(k 7 11 0x16f2912d12a50d2488a9250cfe524052144636c30ef1e73f498ef14129c918ca233f61890b0e3627cef22f212da2428890a7d24288a96833f55b14619175251230d422845b67ec38c82962e1a424d12b0a44a59fc458ad5)
(k 7 10 0x2427793f559218db143562e354485129f92ec5778628816ac5c30cb76abbe32a109d4c92f032d6e3b17156ef44813e4aa256e29288a257f1722e61842c6d335bbbdaa24448a9445d294892913f1b4cc841b4d213f94b5522254284858d957214cbbd8b01)))))
(br 141
(br 135
(br 104
(k 6 9 0x20ac910159c5cc306d2d865649411533b8386aa8454a34995988fc4512b70a98391109acfeb31f3993b4048fc4512ab10a928a93265a4ee3250c4b9593ccf622cf)
(k 7 12 0x101202d525e3552f4396eb911f8ca4a33c8ca7b2f8092f33e6ac9047e7aa1948538d55cc7e3210b19a089daac5994a44adc9db3d2f8085ccf453c6501889250b98f94292ca5099aaa42bd4f4942a5721b4812a5933d18a3990a54c4603171194065a88880a22898f8a0c25014458a444b98b9190854ac044054a44512c512d809295093d88ae56eef))
(br 85
(br 104
(k 7 11 0x4fc449074f99e1524c91744b14cf77cb4224be2251e089a0b15dea112d504b9326c21134953ac99aabc33dde51c4a98a82cfde7111124c89154972264b94860a0f644c85920fa489aa1f58b012e4a6bbe331f)
(k 7 12 0x50c2464c0489a4a3160341062a167630c9f8fc6489a33111094c5722b492c1c41d42a964cd489a324f99e324a0a32548a164c4e7e4b45a992f38f8c505085b28513134658aa913d14256d862692b25ff2119280850997091930183c5c2248ca848caa56e504a0c744b6028ca6480a32a95a884a844865a9913fa0aa58a286a9a22808ff98cb4a991fa58889ecd59fc6572ef))
(br 75
(k 7 11 0xf38f942c92224a541808c54049ea85921fe67cec61c7c5a98b118caa441d094c57212f598b94fc4c4fc1d933509ea028caa4995a9470a147c53c6552ff62827d5a448ff50cf4629424f9671913f0164c8411154932cf5a888a7c99132101a6a7ccf54cb58a1fe79c6496a324ca8572ef02e4d58fb25e6132c56791f53d860f32fc6490c14265665ccb43cd052fc453ed1)
(br 165
(br 100
(k 7 12 0xa132c1e661a867e679fe8ba2c5ca3e4d490ab5969f24a809172773f62890c7d5a464a0a331541d42a90b733e764863e10f3b19f35203178386aa24851092267e97a9ea179acc5b83f1ecb711d2db3e761fc9f33e5a2dc19ea6cf27e3ed1)
(k 7 12 0xef8f8b79db445c8c52268f8b6b730cb968c14465663bca962843cfcb3203172c280a6235632ef5c84649959bccc31214c512549314c8a73be32b768a840579082bc85164092acf0ee99808599df1916e61c25422cd1709950bbd72232cf121465ff2d16ea102bcf467b16423fc67bbc3fe773f8c8a514ecf8096d52b5))
(k 7 11 0xd516ed12a477ae42cda216e61aa46ac8479b444be9a355214bd6eef50c64485425c867b14b968c143bd9e464b71fe9fb0d424d44fbbd722034114a51d3b678cf779111ff3b9fc6552b50a7cec4fc7e7e27c808814fe32a9276d16791747d4353c3ce3e42cfd664d4d14842a4b99fc644be428b85f9fc043fe4227c6793ea99fc4ee6c9)))))
(br 121
(br 165
(br 137
(k 7 11 0x32433d925fb44628bf6489f9ac7793f3bcd72d2845fa4da2ab0ef25aa98c8a915a50c8592ff0c52d4bf848ab2d4bf808ff2fd922acc92fda22d48c992ff12d4c632ef1a24c566bf50b547f8bf07b5fa7d26152bf23298bbd423fe76b9)
(k 7 12 0x1a25ccc52506789f32a9eb50b91a2d53b93e59afe3b011425c901204a16a86495250b56422e433c35ace92d568850b54b977c647788caa4ef9489f232d1142ef5c8d12e4ef193011a22e4a177c65ab270b53245a9933b8c9091731977bfc0fec92fe022ce322e46aacc5cad48c8d580afc7f9722db016ab26922cc68c9468bbe5b17))
(br 85
(k 7 12 0x47c80868b24344a94c51d80cb430c9f5c9925655d25da3058f92d25a6b0b62ba4c5c9521aaa96888d448b9172952a56b5b89cfc285aa23aa113242542ef282a9628aaa7a98bbc0a16ad1ddf195c9172a59229a44e7f6f1318c85f2828989b55a32720220264832c051d4c5a35515268cb63e45e3333)
(br 95
(k 5 8 0x90c7d171292e43556615d89b55a27badcfc496525c88bb55a2264949257faa44e9176ab453733)
(br 75
(k 5 9 0x2a49f3be664067eb534480a323556668b2411f82cfeb6344688d182cfe76b9)
(br 65
(k 6 9 0x4648cc059eb516b7791954b146ab446889793e68cfe0ab9116549a22b717233151a2cf99845e0289a2c809fe405aa23ed55cacc5098a80aa4152d589b467ec9)
(k 7 10 0xef2a58a355a222a6aae4d12ce32a114268857515898b327cd18fcfc779a3275cc1430cd55091f44d012669dc655247c4cddf195cad492a0289915224405128aa2e2e4045095b1518a56b3d52274d52324fe3eb96892145c4491540c7c2d6020a148c95fe5c840c4d1f6acfd66c9))))))
(br 137
(br 85
(br 104
(br 165
(br 79
(k 5 5 0x55283330d60f68967cb46487b33e4a1929d1e5f31f)
(k 7 12 0x6124c2461e8f99d510775fa752d09d6497218491275f219c871dc4f369533f0992a65a49b3c4752d2931f1b67e43c49afe0e24d1f7c87b24493678c44e9331ae5a2433f2744c57f3350926454649727b8f8a93241f4ce2f9e4648c93dcb45ba4d9e5d20a4a931505aa08eb14bf3f4985f9946497ed5315421dc8b9533f2763e3541ae7e77a3e678cf47c9e7b27e77d065a89))
(k 7 11 0x9292650cfca086ad0693330c54b836b55532d282968d5113054546aaa67f610afa0a5a4550519254d045c9924b94154cb67e192a0a4c0ce4e9f57ea120a32489a0abca0cb64e54d3b2764b9498a861a75f2525133315ecf87cd4455f23e64e4c416e620c27b88cfe0a2a44fa5c649124b89154cfd279684fcaf48cd53d13f1224ed4e6b0109f984f62be898ad261f1f))
(br 124
(br 101
(k 5 7 0x11f57c15e858cc5c509024f51948864b3c5cbfea231456b24f247e134b)
(br 79
(k 5 7 0x119504888c967a3f3f02658a858c8852bcaac7d93330ad275920e2c94292111b312124eb263f4b)
(k 7 11 0x9fa4e99857275865fa843888493f424ae8518640a7542093389541ff4b43d3f8ea155ac913f49d922448123e7f9dc2ba847fa4e9649c57cce32b91115c93244493548992a50a1274cd166523a852126d50b1443e661434d2764e9f9310b64ec9d7e2634b43c57c657249c8ca833f10a49909475434b2830f6289ad2d3f28210b1948ccc24e8327075194858c8859e93f2bc8b62c859289)))
(br 84
(k 7 11 0x1ff2145d270cf8ca034b23280a222828cccd4b909e44066a909264d61e5042ba14a144493939011ff21446668b2223be822e52229719033b1697217fcb424ca10a55a94144a16320932848544b144a98ab590864c749118b4180891506233f172629424f8c51270f4b92d838c527ed54487d22287b159f09)
(br 119
(k 6 9 0x1123153293c44112a162c249689687b8fd2c9712224d432784a224451f4b445ad4a3c9c1ae5a8fd2e62b9)
(br 144
(k 6 8 0x99232a10849128b5081ed7e8b23252c9796a7d32c519e4fd6f25c13ecf80d2c4f9ab194cad48e85acfc50c5449d5e0bf779f9337fa2516194891121e49fa24aaad12d2bc8b44b153ec9)
(k 7 11 0xcb47e6280ae4a0902489093894b4fd2780b246a87f93f4b5c85ca7cd58892709f33d6a5cd2c1aa8599a4f1980927234629123159e9f1114489167b56122028924e4fe3a8110a9f8cf10a849c48126a42c0491a589193a7d9317))))))
(br 101
(k 6 9 0x529f31733c6188ab24b94f99f271f23e4a16a8ff33d6a24cc31f2ff27d72172f92cc4e9aa3e5729f15a4eb3c33e424edf2ff64d2c4785466a7ca7d7297)
(br 165
(br 92
(k 7 13 0x87c1498bfc132f95fa1e4153e17ef97f8c92fe2e93043a1e5fbe48cbbd86232ef18643926f97f89921c262f97fa4c1dcbf21df2c34585f9fef9232ef3da841533da2a7982a022fcc97c8a10c519542f984899344a99864fc14b598c7c8296e4d42fcf64bb44ef6184fa462e3bca90f7317fcb4409fe8088f9aa87262b7598b743cff40552414971aa8fb24474d55bc3da23245bd0e49c3df33b)
(br 106
(br 95
(k 6 9 0x11710918662f90937c8f922e4222e02992026288bc0512c907b24dfe8b92a599214d5317ca84498994593f51c990952667e96b3cf6d1)
(k 7 11 0xb72cc2a56e344294877f93ea962a0c7c8f98ca0216f3b68c3c5484fd5229ddf193e58610f3db4487be56e1946145c8cadd66a10a916ef9508f9628b70daa722a3d9f31f0a7619415bc3da243c5088768c7d6610f68adc8facd12166d13145ba253ec9192465314491727c40b3e0246542b5))
(k 7 10 0x30cb51098fa1e24d1f4f8692447b67b241dec3508cf27c3e542c301e59e5b4fafda22fc44c5c2dd124855a9f142144a12049f56be421ccf27d5a0f23ba7c935fb45929d16a484c52763165aa98c9192fc33a7ea17c92d0cf96c5c2d5125087b22d5a27d8b2108b5092147d3b5688ea14a162be592ff)))
(br 157
(br 135
(k 6 11 0x1ab0107b80ae48ca022e6929ab248ca02a90850858c8d59ea848913a7fab592354ff6291f4d48ca2572f9067a15154e88720a8aadd7233c9a885a0a04a0d75aad1)
(k 7 13 0x1aac5049be63282ae4808cf548a9152d55cad43462a24c873fdf215a812a4d167856a345aa142e4ad7c96668c547f8c5345aaa99fb24152b78c8cf354b76888ca1443aa58a153191a3055c88c8d550972449a31516e852a5921ab0110b1911540b243dae43550ea95a845632b90b754ad42dd0a3462a3fd52c999a0c4787cb14599f2c97f82a52624d125acfd7297))
(br 69
(br 135
(k 5 9 0x15b1529314d265055b92630d6ab91a24cd357c8f94250125a0c6b721e82d1adb54ff)
(k 7 11 0x2d42a67ec908cbbd8630d6a4fc7c93f276491513f2782ae430c61c65422e56a22b5f1123462a54cfc978c3afa2f2764b54465524157264bfc25a82ae53e20ab923264a66d55ba0c6193e4e917414a915f49c55720f75b2835d1a250c55aa19268a741a56e1a5864f8f61a27c9951549ae43e68e1f36b498c32dc931ed15adb564e2745b9264f9868aae4988d145d12284d18ab5464bfe66bf))
(k 7 9 0x809525cad4afa2e33c6330d152a67ec925c67868c144e9aacf418cf13282ae57e2e52e1929d0a1779f2b928e678f95fb564e2e433e6a97be425a3566acfa189d2e65ed12024be12778d52e5f210b2f1aacf68d6e1e7b))))))
(br 101
(k 7 12 0x2ac6199f4b0d55a957170b5808c32ad422ad73270a18c9195c8c333d6b3304fb266a08164b3c5a89315eab27d720ad338b6a0cad2bb3c9f64cce2e19e192cf5591f5cd2c5584faac8b95e4fc65722e4578816793eab64ccdf30708cc5cef50841c40a9633173bd7220422d9f216484393eb908ca1cc324d72a11199d83099e3e4ed8aab20e8fb25f2ff)
(k 7 11 0x9b05ca2da2bf0ee23cbf50a5a233538faac2e4d5458bf41c4f51988cfd564a53623e95193492e5f220e67a2c67a6c88a3e142f933e86ab68c3c32509548a9284c99094b25d0f24ac91923b8b99687723c5f13c494ee5150a3eab7cbfc1fe9b4648cd2d4216c45542455734b5a850abe8b26e1eef))))))
(br 87
(br 121
(br 92
(k 7 10 0x3bc80cbc4f50193a2b130b53546aa5dde45e5e22a354a14469b2789c6445e5245e32809274fe26127170cf3291d4d5130122e24cad252899fc452afb22a4fd521123dcd5254457abf1194fa1622a9fc7c9ac6d0bb09394a48da3f612124a6c292cd48987b8fa328abbd2224e8abbcb35089f23eb3055cfe3e1ec97232ab93bbe2305)
(br 100
(br 144
(k 7 12 0x50c54cf1967da2a1364193d9e3dc643bd124b8f70122e9fa724b93549553611494f5f62d603291013293f3e84fe4e7b455423bc8b23289d048f9194f64e7b1170b44aac569194f525399194052542919495520ad67c6444cef2cceb3d4bc6c9e89713d3eacd158c8792fe02d5)
(k 7 12 0x1411158b91959a842262e505de45c8b88925e36ef809e44fd171193dbbd3a07b5069a8ac9c50a02a0cfd561deb32033f455aa2b4a928e8b2cc2b489a0a033f2324fe82ef8dc4c97a362930b4bc915e84891f49d427b77c141aab35089722e892a423e856aace02bf))
(br 128
(k 7 9 0xd515645966b513249d12bd15662aa47799e2a4ef628909df196a9e42257a21248842a2556bd968ab25c8dacc8db3d6a46c3b936c504be9aa0c6d12bd7da546a84bd3f4cb556613a55a257a13abd06d9faad52bf)
(k 7 10 0xad2548caf45e905628892f4d52b4c5898b32366ac84414cf5e98a918cc245297e4251920a84bbd8a167173bc4094a5fc85aaa10c52262611355b165a48455a26c57d8bd1568d9ab13236569ab218c845d3f62aad7ea9))))
(br 125
(br 104
(br 73
(k 7 11 0xcf4ed2f0c54292f9c9531725f1945416ca99ce872125e4bcb71313e8b9de5590b4552124305117139b86526a83a5505233155cc9c978b74bc9f2233f3bd124453b1732f4b890a5e652422e65f1944d9e4660e2433b16e8b16e57e269f3be2b33)
(br 65
(k 7 11 0x83c2c859ec85af442cf69f1359fa4e22b5f9988bc550785aac21e93a66ab12ab944905839274dc93a6f1311e55973338aadc2141e57a970855ba54913290223a95245564552f27f05255724748cc4c4fa3a3dc844b8c942cbd3acf)
(k 7 11 0x27c7b22aab1122753646cb945b3c83a2a4d91b2e49b4f9372e49b678bf26a8ac8557331534f89391bada249dc556e267151378d91742e4e6f2668dcd5571320e4562e1ec9920ac92f61645c2bd0c9fade45d1b4749fa2f21add4c93c2c85abf33558a9cb51d0f73d0c54d4958d888cdd17b191d99917a9c84a98b9a1a7e5643dd8d539bc159e73)))
(br 92
(k 7 12 0x40480888cbc9f1019aaac89b3e7ea920a9793f20b5327f2f4889fc1462cbc978b0cfe0a918c85fc3c93c4c8989397cfe024cc99cbc2258a44cbfa6d4c33cf6978594bd3f3f88af4679562ac2032744a2e26404bf19f2f23250a2305399150ff07094a326f4885ba560288a249f88aadd05b1b3d0649ca92229797e829cc88c55271708b9cc938293344626ef)
(br 100
(br 144
(k 7 12 0x1272372f26645d2f8d88ca7aab939270ab2790a8322e8590b45d567311619c7b2dcc5215de93ada244193518a8511b42a255619c851323390a8949829ce649cbcf73f13a5589bab64a2ae3315062912569ce868991545ec604f97c65159988517a4f916738d839926ad23a978918db1552cf)
(k 7 11 0x44c91285012365fa2a67889a4c44e824faac8ca5e8991380b3e7ea9106498c59784999f1982a2627289252c525e2060a89c652220a7320d135083990a89042cf4f289b3e0317033c938cc14454cf8cc4d0244c5bd3346e321ee52c54891b0a949e6b1311224e7ebf80af494a322de368ba0a4fc44d0626ef))
(br 128
(k 7 11 0x52c5cef2fc418e61ccb1c85164f8734ab3c20c97529130f65b9266793f213bd2229452aac97a4289b3d52c52661369927e20e9ea90a532a264218b1926427e7e67aa49aa7e5491b42845d1e9bcfd1b35a26260e69916e3392e564e6065accdd1b42a252a2a455a2649a257ebd)
(k 7 8 0x9515a415134be32bd16e4fa3229c44ddf1113e25d4a295572162a84908ab4888344d4a245111124b89367c855a22246e429f2229089fc8502931028891b90b3c4fe8227e67a162246d3f33c67a7e6790aad8aa9)))))
(br 137
(br 101
(k 7 10 0x8b8b367ad445cb35ac045b91941c5588caae9b21629114848b88545643196aa8450a0259867c9e2eb90b9489428089713f152becf908cf19f278b9374549759b244495a5c8536a84557262cdc4557262a8333558b93545c8a16a842b144890246ae557338c88f2e48ab54ab26e27e2a33d2e25c8555ccd92f9)
(br 85
(br 104
(k 7 12 0x2445087d4c93a41c9a9aaf90794b5aacf48c9c204794e9423e51933d22232915cc54971153e83bcccdaa90f6678506162e66b070916ab3e4e2322366fa0c1c49922cf5494912319122c90faa98a97483879245f22a4916789733d323145c8fa62a5c5cc54f69f18a292b98a91f093d24ab354c84f54137c9c5052aa91330de8ba4927a0c556e89)
(br 92
(k 7 10 0x33c49922971df152a48b9bc5a9179ea6a1ed423bc3699e44c5ca8cd5230915227c972a66a0d59ea6b278bc04112ef45e5a2164fc9c971ee9a49c2b98a6d08d9ad3e97032d86122de3e899f8d545d9f11142464a13e8c54093d4652226719048b54a7374f89144512f9)
(br 100
(k 7 10 0x2044fa4483a1515091938cf54877a4467aa4ba1f22a4858ca453e7d0855e8854f88527d5301097409012050a23c852425d27d52c51de5486d215f20da8ac84ef22aa92e842b153ea11422f52216f3349d0f7c854d22bd24eef2664d48593be68224ebd24f178085a98a9ac9d15236458bd0a67727c8bafa164289)
(k 7 10 0x202992a4465527c97ea11128c84752acf80ad42a60208514a8ac6d52215f3190379445714d0a1ec9f1099fd050b93c0512bd1112828cc85122251913e8384867e9f44c249f91f9b93d999099390942be5420fa4099c8f1197c99e85282504bf88a422830725ccf8c97442a7c888998571ae37410d7112372142a2552c5))))
(br 89
(k 7 12 0x25e22992848ab244999e44848c559222d32d10972a5161ec808ad848cf1ee32bd21642c7b45b244290b122cf8ab466e8108cbe44bc057a25cbf43da29d05b49885a5d3223241448b25a3153dae4285a22029928480942c9085afd3250b450a142b91425cb462a2e485a8435b4552d517a23280a159210ac9688344d69720247d195c992454850d69768cbd3e2420f6c968cdc809a2404d154c3d9f1b)
(k 5 8 0x3141957ab911245cbd5c9a2bf0812e5a30509ba2d177ca2a49c5ca2d12172bd4153ec9))))
(br 133
(br 89
(k 7 10 0x17225eb94bcb43565e90b241f268c7d259e8a49f2b924a80b24d197cdc4057a20a5fa0337648bf081648734cc15a241422ad1829ed72405ab0f16a1526f25d924065e4052a828a92d50532480a5e431b)
(br 73
(k 7 10 0x242a9242bd0c53267a326425fbe4485922157e41e0ad1035cdcab2fdf22f4d148497afe021565fbe44bd2782b460e8b07948592324b926e5cb460a9f2123e58a12192be5076490f4bd0511582a45721730f17abf20ec98084ccd6c924e8aafc8ac15a317)
(br 65
(k 7 10 0x68adc5e99265204809a264a746490796a66d522e32482ae53e23e8ba42c97cb2c9085b997178091148432e2e90c069a242a922f01528d18a85f8b768c9c8792113f3d2fec71f7c8415a35317e4568296cce0eab)
(k 7 10 0x972d497a42c92fc4856a48592cb1f222e95484bf8086486b7ccf468afe0eab12d414f96290125d7a4850f22b05689251a25ea428bc059219317192f96585cb444959232487c062e23ec52e5f22248fbe5a33d115282a1c1da305089314a13465a9294780c855673))))
(br 101
(k 7 10 0x326671711b64acc0c935aae66f91662ad178485ccb5f295414484c91925cc164e2249e9132755a2e45c284b932557279d875121508f964c5c7c92a122b510657ce6a12b6355f2c990ade6629452a84c90c98ba7c4866eb717212eb93267a90aae36ef)
(k 7 13 0x1df1122e77c04a090f4b54139b441aa40484c461e64cfd52425111aa64c062e0ba44aa48b92a73688d11925c8976898c46541689928b9cddf3d22e2e57a0cfa993e6320e7368c1431444b26872120213d485058fa5d2f4f85cad50f242c94162e1114052a82c3d9eb3))))))
(br 90
(br 135
(br 89
(br 128
(k 6 11 0x7bad94e2659e27f3b4bc9ec5d0e33c9e897af4cf44dd410b3d67a65074ac6c338de3b896e145ccf50e17b092e52a5fc2c1568d9724d5aa870ce8db3e761ed1b10a54a2e5f13)
(k 7 11 0x264a114244cf495d2467848b0cbd4a94947c67c455a06785af43d90225c94a1ceac350c24505221574956b24679568598620e9598729424f62171f25284aa32b44cee0d50a7979aa7b9592b61ca5420398cf3d8dc7c14f2f3d92f23e84cf42e8cf4943cae22b902f65ea7958cf077cee3e538bd4459e878d85ea9c48b3e2719))
(br 97
(k 7 11 0x48ca44b894a860f09047ca5424549788ae4212a14b9016792d11162c6c5ca94508b988c544250a8f88b17294c2543079588ca148cd0484838a5c8b2668fa1e52a112f2fce242421e3655c7d720978d9571f4ac467ea91194054aef05299ea98c825e89c1ea70923e2fc9797f5346e671950854d170733e02bd)
(br 85
(k 7 10 0x19e8dc04469ab1110142a228121233e022a2774041ce57115ca54888808226a695889ce3650626ef0c5a091b80888a24c52e67a222894046a91185ae485b150e19f0104da13334b99f114a864a3262d0441ccf9aa830189aa42668714f138c93f45cfb42c2b31b42d129515b44a0e505534bc4e02bd)
(k 7 10 0xa92f45ec44c91535e8a58bc044657a202bd6788933c8caf4ef5b8d53248c92f80af41aa638ba16bf0bd8c8858888980adc2a446ce2bd8c8c52e462a1622236852524be362fea6bd80b3d163bca912f50af45eb244a95217e97c657b1140536fb))))
(br 141
(br 75
(br 144
(k 7 11 0x4a8ab448c350cf49d91f32d3b48943194049ba3230ccb15689808cb232c35089b12aab2028cb0d5208b65a24ad64ccc988a11568919461a56031d0ad798ad559012f5669919e4d99606b4fa644f91640b24848778eaa55632484a843ed2b38aa42861254a5586c5)
(br 74
(k 7 10 0xb323e47ccb61cac4cc9da3f13559075991f32d2d61cc433c38b0d523ec619e72b19e79bbd73110c365a222f4ef1965ed4522548bd2560a32b62b0d43091414755659889283095e8b323aab0cf8ebcddf01)
(br 67
(k 7 11 0xa1102b9173351095c9422ac56bcc5c92942499a3f1950b0e7e4651f11942586a10ab30d2f89c4656a902e6771f838cb2847fa5eb995847d964253150ae66ab30b344a022ccb6a6284b0c84a331350af447cbd17b115989b276cb998ab32d8aef)
(br 130
(k 5 6 0x222c5212a1222b915a4254226632244a144572b3142bd)
(k 7 11 0x2a49b0ef80bcc232a1314b9405524057ac30998c8bd808815cacc5482f587095084edde4ed67310ab54c45724b4b3156ef0ee2e4c588899b0d42a90a750af6320eeab156b3156598a1232b3a9af603131355c8324b931626ab21288a323260244572f37784c9bc265deab1221331f445729f598690ab8ca4462d043cd3f2d8ab2ccef011563cd3e67c4552425191e66793e2cea63cc9b132b397c057a6b)))))
(br 69
(br 84
(k 7 13 0x839f7292825e9072cd430917a226ab44a0e5999e3153b2f5024b46791344af5222f49f30cb350c64254892867a33d8a294b30b33ce765eb3e33211565b8b92f54a3bd3f59855cfe0e474599e73b2432d25e90af59f011de30e263be320cf77cf423c5f44c4c4ce271955844aac52bccb3166485e6cf9b915112a50a54f95679cfcb0a322167a79b3df711)
(br 138
(k 5 7 0x17b1905ea4632c9061ca51950898b3cc3658fb41622b9)
(br 66
(k 6 9 0x187312943bc7db3d33111124a867c858a27cc350c244f89f3bc4a8537d93d7984260f4b59b3d3227b1729697bbcbd11d67a5467c85130112162844c853f2ce3225e9ec241959e599124dc7602c9)
(k 7 10 0x2cc599133cd3e61a849099e22e67acddecb053bfc9f11238b3e321fd1950859986cf80af42e66e27df64057a3fccf658ef11267bee223bc67b2477ae44fd574f92f3fd3f61a844f9fe1124cc059ebd1fe243192e4a72559ecba59cc0cb448cb9ec062e25f3111e97c649fa5f015e91120aa114e4654280af53e27cab14e52bcdde32cc323280bcd9f27))))
(br 57
(br 89
(k 7 11 0x12f20a4abfc549196488bcf52f808cb5c88cc845ccbc5cc15426f0cfa9a2e778a185d2c90a5e4c51785cdc448b9408b95489f47cef192548cb449515ccf48f9df5943919192ad11f85c06422b483c644890288ae60a099a8c24a923e5ec048895165ae52aab)
(br 85
(k 7 10 0x46b3d11089908b914190a24ee19e44cf52140bbc05f90b15320e2856492d20b115ca7c809311df0144af44fccf6288d2457223280d2ca0a023bd59426233d48512a91de6788f9970722612445520ef44af488a3ecf808a8b2c4f9de3bcbe67c457295)
(k 7 11 0x256bd13284a328091f445729f12141d3e5b854cb5921428092a7b1e65ba0a4aa257a9b19e4a86491e43a24ff05948512b733dde2847fa168914ecf5eb2c908cf4a8a92542f99e9fa59010feb9142bd13f67aa451cbe222b967a7df6c3)))
(br 63
(k 7 10 0x21280a7c998a92951579a6c9099e14b84a85015e8cf77b2c82a4e33e96486026489f5c90144c5ca026f18a4a97280d2c4fe22fb54b0c2854b26e42a9689809370cb2152250d2e122b426e429ec05924b5372a21867621c9f50d2c5653b98a23155c8a599e48592ad2846192d4ed9f012029b901a5ae552b3)
(br 89
(k 7 12 0x325191198faac326164c464c85198fcdc6597a2e5422325c9924ca1e6e26448b24b955dbc264de32485a666e265568512f8c9921ec875cc54979e66188f97a9917a61a86122a6bd0aba9c7d3f13b43bbc29c9544877214bd4cb3e0208777a6c4f642429015ea6433e329164821d9ecb0ee808b73b0f630d2f47d0ea15cd2c2e5e6618244ef4b678953788f8b950d2c6aa1737438cf404b925556a9)
(k 7 12 0x12b0cf44c45d4a6798d1e53b2c808f34c84298c52e0250a951512a52a2af37784394c7f9f6631128abcd7a4550729452bcd529b20220a8f20e875082fcfccf1fe9b54b0c2e50165a2225667a648886195ae52a20f013257a294cf14a67c048988f67b1444e76b920e4851167a5552ab))))))
(br 75
(br 153
(br 101
(k 6 8 0x9591f50b0e124b4ab5ca548c9923cd0b11f84a32c3509131168780af41aa6f1aa87799193248ec259eef)
(br 97
(k 7 12 0x2e455c0464909509073cd732b096cae121073ce57095092b25a8f5ca542267fa5e79c252a315924a47992b7fc251950c844ad723fd131e72b173074fc7fa2683a2c4ade67f8ab89a0f0938895a3283ae43ce5683a32a16a91318a5ca032d2028cc448590983a26485fea133aa411e91808858bf839fe672128ca3d42bd)
(k 7 11 0xc929298a02bd10b1aa5ccbd0e2e4888d55494226271285115ca2d3e0bd1c6322a4b988a2d9efb1de284b94f8b927a48632cf458405524051977b24425428c8ef80af536f318a648899e65b1dd72084cb51f1f679c4656b94a82224d5ca1c47e023ee229513f8c91f80a221727784c4d523fc64c743255a62a7c7fc2c4f99efb3ce4212232c04951e62128f898ff85a257aab)))
(br 159
(br 121
(k 7 11 0x44430cab54a548891f1574964ab4a49374a51d8883fab713186293614a57f2b84a844a63e5251d47d095089e97e82c7c13754d263e8ec4c2544faa4d72b256fb88ae42f4b98985ea648fae4ca10264973139e8ab2f455a5455a1d1217a7b0852863a2e6274b3ed7f01)
(k 7 11 0x9f2acb920eff12a509924b5055c8a125450ae5fec312f5c93e14ec97f88c88f07e9d84a84a93241dca1446564c51145ae5862f45992a5497b070910e244c759210331444675c871173490894a952c58496c2f511a38b94054e8b55c4c1564b4bd67c6422d3e55c46a613a445729f172cf2ae264a45ec64908a1254c588aa454919508a988ae586fb))
(br 147
(br 121
(k 7 12 0x33dde35643190c945952ad12288ae419eef484a93882f5069d99645b3e0213f2d22c9d13a53c25423bd725d119488d52b5522a44588b9488b6ab3e0227c88bbd726b149888a184844af4cf809114057295)
(k 7 11 0x23e659070b3ec2e45ca753e1535eb3d962a48f89f8599f2d1929d1de3bcbd486fa27d533ac248b55c4c4263e324ab21264952509175307f95ae6260bd5097254cb450a75f60a96292aab3548288b95ae616c3))
(br 137
(k 7 11 0x18aab1572d09fb79fe5388b4b553192a6779fe1c4812f52b3be323fcab08b5593aad08b1132d55996c590b2419c8b40921216909079a89f30ea6bd4e90727ccf47d570125a3fe564b5de2844b5567fcac8facc55bbe6241e02b90f34f99e1015ea6461a853a3cccb30c65b3d024ac30d4265cd5720d69f33c538852f5e6ef1314069290c7d5709)
(br 121
(k 7 12 0xbf19ea4cbe3b0106a972b397c6416622cb333e6e285ab2f13e20d16ff8c86a8d52753e5a4cf45cbe0321109909371012e4d535cbe32ef22a2e445aa4d513a6a972bf3fe32464b98e92f0992067a3bcff2fd425cd6e132b)
(k 7 12 0x4f88ecdd9e2329f232cf41bec2f63e202bd485070b04f91f55cae0e0d580c842752d808289022fe023a88750d26122a69ec26431f85acc629192b7095092a47d720bd33e332f7d8c92e501149508ff628d580c8616c3))))))
(br 147
(br 69
(br 121
(k 7 11 0xb94bc324bd5396e23c88bbd5689111569425c89f8082baad133f2925c850b54b98cc54222898c84dd4f19508a126e82c4572484559ab4914eef0d7190bd32e42650a1909df3d0d73f80a9490a221de908d64aa2465cf6023bc6ac8632cf)
(k 7 10 0x8caf45f9732b0cf6abbc30c52b3ddecb16e263050d62fcf6284b952d4ca6854944a5afb558627f5317244b542f511afccc3257aa755c4c314b9405074f851295870b0c5558a9142d58c89127a8cc85922844f95685cc5722165b8ef55a245ea425f92f899ec5b93e32cf22f51789a9602fb))
(k 7 12 0x27c4499e1429f3dbcc2f4ef7999e4248091341d42bd5bb2c809923555219e9f14a67bbd72c30bd44a0e424c92e50141d3e192415732b3bc83c2d8617b0b45c679432135317ccf55bbd9627c4c5015e9964050aab08f288f6c37d88caf484a025c8b9a6a7c5e8bd5396e47c6abbc20288a54bd2fcfd56890a1326925c921156ef1de9d8cc544644653f01a58ef65b3de673))
(br 153
(br 69
(br 103
(k 5 7 0x41c83b2c8cbcc2f49d9972112240a42a98c85fae4bd48622fb)
(br 138
(k 6 9 0x1963bd136192f7989f7dc647d8fb889133cc6aa529dbee32a90cb2acf33ee32c909f30d4217efb88996b9)
(k 7 13 0x157131114fbecff25e779fe3cd963ed0b5f93127a8c8bd90a0288bcc77b2c4c57a9091923b0177bed6e44c23e275f1f62145b91e2faa6273f13190854c8626ff55a241aa2adf679aa6321871950842e428bce42ad12850b2a9808799971922f391df4b1133ecf388aa572a5055c4e121531345e024a4fb2ac4bcbfa9af465c5e3307)))
(k 6 11 0x27cbf0a5222cf4fbec649491674ae133120f015e89f7d864c54a579a6c7fa2617315778ef4d8c91de4c51189ae65629616c3101212a15e91533ddecb))
(br 125
(k 7 11 0x252285aa5ca1c215325c9ec2148d3562e3cd13a390110a79c45212baac54cf33f883d8c4b438a02bd8ca235325e98c4e8e9f25e2232f14a44c5e861ccf619c4fa3d2f1ee26a70c92e45b50a252735ec062e8a92d4ec1c501a9af6320bf8a9536125e4c952853ce22cf)
(k 7 11 0x1925cbfc354b92adde2ac2a52a5ccb4bd7fb0c3fc5c942d5438ff3d83563284a8442b24a5a2ab90bd8c9115c9aa465fea96191152d152a444a148885baf6968a8bd445523148942d1c42a9d57132428889ec84558549fd6644c2455a6e41573119582790a54c242167b2110a27c7f58553118988897b1710a54c4e02f3)))))))
(br 141
(br 85
(br 144
(k 7 10 0xa1143190a12cd253a8cf224c34a89526ea0c74916ab44355a247c853e8429aab350b2452a0292af43993e13e77a2d1222c89528969f67f9cca19f68b678ff1f7111f68c9dcbd0a6ab32d464ea9dc7d2ec5)
(br 137
(k 7 12 0x42501464d10eecf1418ca0268a244fd9223446b54a533d724ad8a22280cfc33ceed12e99c2d8ee254d131622045315128f5ea5c88a02688b9344bd4487f941445019f98b650be9f1725e85ed051162a268e0bd3448987a7f414444f844af5119fd1cae2770f3fca0a32426ca9d8b0d051988cfe668b)
(br 158
(k 7 10 0x1de734498659c4424a8096c50602853e8753543a90a6aacd42c9050c2501217114a9194051152883a8519445aab912920f09508ff3be824fc39bbe22c503eb1423572d58c862a5cb3a084a98a7d0cf6aae622d1)
(k 7 10 0x91424315934113b2f6822e5224eddf1926e7da3e27efb0f343bbd8a1aaef8cc448f8fb27f3747e22d124a0a195b1439c965214212f2b27f07a0b16124ad07495a23fd1f2773f1e6ef0929debd316821ccc331446ae5a2798c92924b6d172911a23bd3f62d04224e661af6034b))))
(br 97
(br 125
(k 6 10 0x11518a971353460e3548ca0268d1d2e3f848522d167cb44f90e4fd4e4859e404b9242c54baf45294f0d531543474b99e33c7f29c9e9b446443d553d10f614bb167f11)
(br 135
(k 6 11 0x3152517a2463e256c54953d50ca48f97a256972ccaac1d430923e25d7a14eb31aa62a5d43194044646292a53cf67e09739a54a690eb94be5711166839412151f3a83cc459ed1)
(k 7 11 0x3449f96c8f94e0b645b459f4b232404d1484b322644e0e53d2f47d67193784be569fc54a7a3eb3a5a84898d141c8f8753554242accde28468913475431510197925a7a3eb3a5b24628808c590974870ea62c4d424a495c4447d1362c8483a26d114f90c065a20e71344bd0a72e5135097b15172a514e998a13460ed50a77f8a189b163297)))
(br 89
(k 7 10 0xd11a25399e8b101445723548b19e505ab1368c3c12d4650f11345aa9712590a26454234fe955c91d11a21e2223632b96aa8415e4a468a0c9471404ea6a8872449ea427f2029725e6a91a5b8f84759e37c84688fa5d1016796e379ac874289ed0453c65010ea4750a6ac8445c4c3a92f3cc79cdcae52c2ba2c87a96849cd1a6aa1d42c9)
(k 7 11 0x1925e98c28443a2f115c8971078ba858a113489115ca24a55ea7c242bd4484857a8989adc6898a5c84aae4c58891944501113215eb3c648b9344a22dc4f96efb4484fc654a1212f6321a48568b24485119ba8e9fbed9e0a3c45f68cae48c97280af52ef30cf7d89f5092e4850115531515978c590a84465012032179a5d7a203070aa9d515355e6970c6484e6085b2c84459df2f79b3d929b))))
(br 135
(br 97
(br 69
(k 7 12 0x22a1c59e3464a80cbc41adc444be529f267d0c5f85c9a35996929a4c1c17e4aa74d51425ea22b93fe664445faf4fe1423cae4355425ccf450833a857225cb33885d2fcbc50a229549cac3e4a6a9251296663e4a510eb3498bd24c7ca32215a2ff18a286322cda2d5b28931f28c9a2ff1422863217cb368b54bb130ffa4955535495c859b464a346030b)
(br 149
(k 7 11 0x2ae66356168726ca707f9726a9748750829682c52e4f293095316527f891345115c9fc5c855b16124e8d11567fb1449ae4ce1c4a710e134933cae444612956aa5c0e24abe4b38488d1f2a122294cfc3552a5ccb4508b9838b94b9e429c53a858a4ac267a12b092224452942542a723212aa11e652a0a2225d0784a4e5e464f9282d14442549762ca4314e24ac24949a288ae57e73)
(br 125
(k 6 9 0x1354a4a9a22948cf689414a4a5779e441cb910ad1a4897c65015ea746aa9ea994a838d54d54950c68d4d9f2d119a08cf6889333d2f88838a82732929ec46533f)
(k 7 12 0x12977a7477967094fc2fcce1e5027f9250a15e9a3671194950133d4cef4ea6c3890a4392e33cce19c972e8bf4648aa7ed10739fd0d0709f9f31941d0e4b483a85119e89fa1c8315383a6d7e0fa62a149fa86266799aac7c868c949e3450123f09073a1cb5670b))))
(br 137
(br 85
(k 7 12 0xc92f4e3192127c915215926aa847ca3284b145e98b011aa629de4bb44628bd314b90853e972912843152699a7f418c8cf2cd3f22cef6894116c59a2c5ca5e0225ccf849748ca124752d6893f424813be862e484b14a61e462c251e12ab9212bd3152e0d5998c52dd27190a9d058a6ac24a99730123a2b8ef6ab451689)
(k 5 7 0x2dc294809a2895ba2c3563280a4c324ce958b93fccf2d8d53fc7f9aa42adc355925ca4d16b3))
(br 125
(k 7 11 0x18c2e50e85afc41ca522666b70d14b97e318a9afce6cf1076484be668742d7a1e4b18bda98f2969cc68a759e9b0875e8d112a52ae488a3277845a25a2d55ba0c68a5a889722f46ab2488ae4d1ac91119ed1222c50c52860e67b267a33c8b111679cd7eab0897791952c4894a8885d80cbd7a10f1152c9fcbd8a5652f1a462b5462a02796491914a6a92b1109741c9ab3d164067f2f52d7293)
(br 133
(k 7 13 0x14ac5088a0284a0d0e4450914b015faf42b4c57c92ec91a2202bd344b93150e354c924ac514a4bae67a5757e2f47cb14d122d06345095647c92f3d39aac7c92f5e92f424294a0c267af96299225a9ebe4212294f32b9ec45722949780a4c5c9a23464a8090117ed14e84a9aab917e80b24429aad11aa97968b935612b3)
(k 6 10 0xd12e46a972a70d55ca4c1f4ad45a122ada22948d5c919284d122223542b96aa1c2ac6aa127ca848f8fe49c4572951563fc8faada2bf)))))
(br 75
(br 121
(k 7 10 0x11142490a12ad0918a94b190ea528a55fc0480856a028c9ccea2b445c662ac90ab4445fc748e8ab89cd4ea4ab444684ad7f11143198a844656fb2fc4ad3a23d17195282ae3ad10a4aab3f7dc44a14aae44acfb4258632542142fb4257268897acc4ce4252d3368853d2d3350b0c6892f9993b344a1a5ae632d5)
(br 125
(br 159
(k 6 10 0x153222d5628a111343c4572274b95ea7c9d97a8a93b88b3c5095a8092f08788b558a52d132232f5ca4c6297aab11568a42454a514f94b14409a238a5a1e4a3a1d42d58c8c53549799e22c3)
(k 7 11 0x2f4cf44c2f53e8312f8ca0225b2f41d8a41c4ae332f5ca4c4744e9ab1997b0c11143a7c88b3cab20e97a4d721e52d1172f25e6799d07628cf42c5ccbc559115c9e467a0e2e65e8b232809729d5eccc4f9564bc97b1429cbd97ae52605caf65e6709568b558727))
(br 133
(k 7 9 0x113404bf0c983a034122244d7b370ff89a0e4bc5eafd0780cb44dcd56297220ec91094f92d8fb1444e5ab95590118a4aaacb913d96b55872718a23f138489c8a12e65b1f1fe8fc4df2142d521296b145853a3155619dff1390875314b90bf33af6034b)
(k 7 10 0x9323e9faac2e5096abfc26e5a4cc42519a5cbe563fd1d18a3552b0912a5fc9c4d9565fa823fc9b2ae5a1aa9b0bd43aae333383b0c5c8d1325fe0932f60e8b1166293a315197f88ccad725d6187d404952f4b914b4fe8222d3f8c849d0612c51725e888a3d8a891090e32d62a7d5713))))
(br 69
(br 159
(br 125
(k 7 11 0x2242257a2245f1e6a562888b5444c4d72ab0a1156892958a20e5f0ab48a24a55e82b307a3a5f19404a1a26979e7115ca7c2e50e1128f113531a280a22b94f844a3c5c9a30755afc252c5648c59093b192bd808d18a96d24d2d06749cec4f8bfa990197af63212a97ae45cafe22cf)
(br 121
(k 6 11 0x1aab32026892b3450e0ef44c2501444d14a880af4d1908a522626ab142569151fe345ab135999ec9)
(br 137
(k 7 12 0x355a25ba346aa84bf1fe6ab247f9aa0ceb935449bfc3390e8d20c438b93fc83b55422f5069f8c8b0a748a88e9450a3abfc23b191dd424658a2cda2d564833b44bd1425ed4c5097a8a9117c96528ae57ec31925c9a21f45e9aaa12e488a822fb15f224c5759888a02b9101a5b154a0c62bc1c6a97a1f58a5f4f847af48cb146283ba4d6eef2222f4c5a08a0af4c58c868d046289094d7b19bbd1d12ab)
(k 6 8 0xbf1563548564bfc296a1324ab959414b4649572b29655c65fe46446666ab0a1949295e9721733368afe0ec3))))
(br 147
(br 125
(k 6 10 0x932ac80a42689aab718a5c89f5ea9427c4793f195e9192b5925c8ab1726aadda214755a8494972bd5fc545c9a307)
(k 7 12 0x5d22441cba23280af4c544a3c44a0e9f089a3afc64972ef0f96487c91283a7d565fc2c558f95f8ab2fc2e57ef91f252b56261928cb55292accf778831134bcde2e4d54fa844f99eab252429534a53342d422ad292e57abf83b0c314d58c88f27cef558ef16e6193f19528c91aa5cc662a2e4d124268b259ef3))
(br 125
(k 6 8 0x4865e77adc5c97aa528e27c68adebe5f8b777c544be322fd1568c1c147a4b462a908810bfb09a347172ef8c88105c9e4bf68d1e22cf)
(br 85
(k 6 12 0xbf24252a2af3232688b95f89f7c94a55cb7053aba7c5c9094450122b195e98a8f05cc568ebf44c4c67846509346aec35fc1c5087d22aa164850cdd2d5c907455a2ff)
(k 7 11 0x7c99e2e4833e4cf7788383b0c2e4bd8a99ef30f321679a7d8a25e485fe4fc2c8abcd7a3cd2f25e3ceaeef3fc89913779fef913e1aaff464df0761a8449497c65e64de262b4d17f87fc945ecdc4fc4c898d5778286bf257fb0df267b245e8bd8aa0e67817b195cc4c68a9292bfccf0b9508b9969194048aa5ab95ec1d86bf)))))
(br 147
(br 85
(k 6 10 0x232809a23bd12f30f98fc2c4ae0e4fd077d87cc7e173d27a8391541ccf689114fcf933c95c1d8a2167db54675ca5424b418593f7d8d107d8cc545ea25e7211195050a1418ca4280a15f6bf)
(k 7 10 0x9bb54c526ebd2e4344c53cb24679062f49f27e8aadd4215b150f2cf64bcc1a2b94f96e0b90f2d18aadc5e9727349bec79a56356161730b5f86a972a51aa5c9a3157d8509932b0bf95c1c13e41c662a67bcc7c8d564c2c4a62a2e4d51272983bece6c3))
(k 6 8 0x9badc4556ef326c454f94d8cf799151fe77be586c91075e9015299e22a5299e9b798959730b61afc2fc49ade2a324d18388ab4449c843cc459efb))))))))))
(br 93
(br 132
(br 135
(br 106
(br 122
(k 6 9 0x2428b12129d5af90f9558f64ba542cc958094390a644d64625691c1c85a467b246974a92326b0b59ac4909112c60e12ac3135559870716290c8ca220d66a9)
(k 7 13 0x10704c9627120e7c9669595a270d2430112b11397ac56654c64152b99a9f2246b91f2c5898cf0f6679671b17e2a682908954884192a6358c8c91a5e67c4e1a45c45c630b14b9de4667c348392e9508d4cace0217e89a0489acc59ae42cccf89aa4b18cabc58a2625c54c1d8a50c25ce2b32a4b18ccb40e2a9254bf2c4c50791668db68bfaaae65711))
(br 92
(br 136
(k 6 8 0x2cc62be44b616ef19e21d8a19e598f73d5a8f925c4bab49924685aa6979ed2a25c779eccf2ce0b2b)
(k 7 12 0xf9a1ab4316328989995cbc5048b2ce6a95c1c1ec97499561ecf933c25e5e48d574107b3e4aa4a87b82ac55a11a4aa4d2325691aac5ab3e0e77232629522d5321669933e3618667cd54d1874983a842accf8386541485a553242c89a169308d40952cf56abc465663e44cacd4633cc316a67a46b33e4afcae0f2d))
(br 88
(br 141
(k 7 12 0x4a9435ec04f50ee44c85c057a4050d26af52872b4a857a6b4d3d4b742dde7b1865550d91c1c233131538cc057a43497cac7118c30c639ea1a7aa573542d2a77a5c1dd420777a94317318651c448dea8d4389915b95a14405194caf44cbd4deb3)
(br 134
(k 6 9 0x45e924ba57390b3255322547f8f6850c61eceeb5a484aa655e25c4dab57b2f0a49c58617b4997861a5e950c37a9c6562f4f52aaa8a54a09c4a0d6c2f49e598ab2a4ee152953d4a8ab68531d264707)
(br 127
(k 5 7 0x12a599495eab51940420aad256922f437ace022ce332f)
(br 169
(k 7 11 0x1012320f6ef0f9478f682cae92254a48ab7aaf45e9134ae927abe48b8a49ea9d37ace86ad29a2269593a95256f57cadc56882ab6562cc59c4e7a25c89ace322a437acc4baf6032f04b9f259a84284478f6ab7c87b18cab4b89759a565648c46cac959ec3daadeb11)
(k 6 8 0x50cb7089ace3280cbc7c97a26aa4cbe2707095d243d5f343568713bc99847be6561534991bd6224fc48cee31af43d646f90717acae0eab)))))
(br 94
(br 76
(k 7 12 0x4441e52a41d8a5a9132271b20b112ccf49aa7246d3348e9a0f71ba8a430d11b88a42f521a409430c5256572f909052463dbd6234910e858b59785acbe2633d0b3bc97c4d2206585cbd1b90c649ea927a885c1425e16c51238dbd4f212b2b44d0b2263cc648dbd497d256aa103dad63633c18cf7238384292a62cb4650cf43c64a118a970cf398de21d0b26cca3186f59ad65f01)
(br 80
(k 7 10 0x8d98c919fc55a7a21677c6deb110c53d4ba4f52f25f13a68629748da474d83895c153d20a9ebd6228f19e18a7abe48db3c8dc1cba19f2b41c95a36f5888839de1ee26b522683a54f5a6adc2b705a4905779231750512e91b1626ad)
(k 7 15 0x2027a855c9d2a42c3bd56f58888990f1b434559f4c5031acc7b0f6ab0ee31a5e3624661c34ab83a550a082d4d237a9ec8c901859237aa5c918c54058655c1c859de6283bd573d7ac451e4340f30d4a9eaf910189889aacfa418832a7134a9ec809eacf5b848cc383850eeb5342d0d414f53d99e7920e7794344c88bbcf6ab18a2cd333d50d4a9de89a329756a44478f57c861ad43b91eab8399ea9)))
(br 98
(k 7 9 0xab88a542ae22a921a88a364451b54a64619424bc85bbd329711b4c9565092f24c8db0c30e56ab5484aa4448dea7186c1c97a0e889860e31155854e5690a4cf50731c557114c889adc56aad2f12b55c4494c1d42f9)
(k 7 11 0x20483aac83a2691c345b8a0c1d567721a4ac7b4aa648393248890a2677966918c8b719ea91fe9980cb4599de83883aae92067d7c59d6e7a19ea92fc95aacacef56c443d92e839075b99e3bc83886c8d0b3da5486885a1c6f8dacd3246d07236b354bd491a16254b33d92f9491742c4a9ee3625497acdfe12b4aa5d076192953425657075b9130e32b1073896e9d22695ca4ff119459661fc8b54c6d9ea1))))))
(br 90
(br 119
(k 7 11 0x12b12f7f9722de970b10d5bc4c26c8f5e94b5b9571b1ea1fc37a3d423fd62142a36188f558cb16286a544291ea1236f55b94446d327f9131eb1b55a5c2366f3fc37c2d32b30a39c850c64465425ccb65e10613d47174748ca5b2f65888b0e5617a133b0aa7195083ba865b2f12f5cc46260a3a9b2c97a842cca3658a350d2e36cf)
(br 131
(br 94
(k 7 11 0x204b1132548a93c826536b132c344c83b974b39524c96e6b2c88511e4da64cb01048d327f33e9611f2358bd4558809628f618c33fd363fcfe1ec1ae5e34a656e95246618a96794b48d197f847c4c7fa0d6ea1)
(br 89
(k 6 9 0x12f17e0e2b94365e12d4c9532f6aa1c95a46ff0bf9585fa5e2854954d8e465241c4812869319292a915242871244b96591b50cd696cf)
(br 84
(k 7 13 0x9590191cb45fa3646852deb0d5894b4452d6a92b44d2d4465e7f880a352f0f586ac6468725a526968d9492565615ad589adc13e46226839f9fec322e959339e8778992b7faac9194b48cee968b98888f22d42cf)
(k 7 12 0x48c4a4b991a1c264e691bfcb712394929af9fec30ee7faac41a8633c3f9fe67d2c67afcab99888a64a12ae262227aa352f1964188d91bfc8d9feb10ffa5adcab4a8ab0ab5c8831fd42cf2471123210f237f8519c59ecb40c5c2556222eb13b858c5c45d62779182fd17a58bf91a64a0a2e91893c8ceeb17a84654b48d0e5bcbcff09991b3d970d))))
(br 127
(k 7 9 0x152266562031959cbc9092b8289ac652b6792b2a4b3b9c6c5992a2a4b38c859cbe0295cb48c96620c95406462544acc519233018d90d33d6ebd21a4acf61165ed4d2b6791926aa5c348b899958b186a54136632899ebd9188084c9be331b20286a33231aa1bc3549e874ccad66cb)
(br 137
(br 103
(k 6 9 0x1072f146cb0fe38c462e8111b5091a2648da5ea19a86acb448a5ecb25ea18cacc4041965e2ce37194c88d9fc5351e4eadd42bd091d852d6aa362f5234b65e2e6222042468197a3d42a9)
(k 7 12 0xa96ad7cbf14d86cbc4790e2e4ab888559ddab3f25e32e1a1726acb4a1548cb142b75ec542ae7e5f84ea3655cfcbf11b9f9232fe5f2b4a893d343bcbccb8696f050c449947c9c255624653209ea15bcbc4bd325bcfd7a7b05ed1c5ecfe364fd5f48450af62246c4c9970d08f589194ca16bd97a5c5f8d59f8d58b843b542fd1b4392d37a665eb3))
(k 7 10 0xbf404f52a4bd4ac5e8d59585fcc48dbd62f1525e5f8a9a37312472b4a893a3c8ca964191146e474f2328dcbd7a7b11b2366acbe422374f2372f5ea5c978bf2025bd72405198dcbd32119a78388cb4c973194065e872fdaab3)))))
(br 106
(br 95
(k 7 10 0x24caf10a3fcf610a96cce0e95107486568587b89a2c8991912b2d8591351acc44d1740891c2d131264d92d319173fc1d2a44c8b9194b51190c2d66b10af3fd13868999471110799abe2eb90ff919313d6162b44855e990fe51ae626f9)
(br 85
(k 6 10 0x2c424323549217cd3c7ca0248632af152678a0a54b1578a924618d5e9548c1c7c8a32456f1f3334792d4442a4917ca1a91a3e7e0b948a2c83a5483aa44a8a0a548d5c98af95785caa59f13)
(k 7 13 0x99c1c909ea95c2c59895cb5fe3e4b30c348a54b18390d3e4a904b5fe637c90d549672f1324cc7f2bcf24cd529516686a02a30a92886f7c8af4fcf64fd6615e812cc5c94956aa59f1346c8c45c9733cb9485162c4ff15e2c467a7597171324e8b14bc850215a4eb3c97c2c96996ff1fe9719e7fa8c89946b910a4bcff4e843bfd2eb15990733ca32260ff9094651918ff28d664b4af83a0d5319)))
(br 92
(br 81
(k 7 10 0xc32ac2adf35f12d41456ac32388cfc2ce0a2a5421dcf92cd2f2f0f945d263e556bf12e48cc345d4245c54a84434f9a09dd560a94aaac8ba4d7f0710725cbf499071662ce0f2346d421632365bfc3d8b12269311989b0d4224cff4b91146d56ef)
(br 153
(k 7 12 0x8ca46a11de8d8bf25d2642d5e9919e1de2565e97a4ab45f9f23e467cb627110ee7f95e2bc1c62e9310d49957415f867cd417f2f33d2657c34a498b178c8a12bc6193558843cd59e7791838a344698a4ca545599e61aa430d2325cab2652af996c1c3e4952c47c9de93508934b845903193bd9ecb)
(br 72
(k 7 10 0x42cef415071560bb351f36583a84859131f30b568971eccf2ce364642c4c72383abc599de7c82ce273515691c5c50cacf983cb495a0e8991377897c2c4ac4e5a41c9fc4e4645cb30cf2d8934b8cf2ce26ef82c448b98a3149333d2e3e4ef1de7cb3d42cb)
(k 6 10 0x10597bbc44d9e77b2c898ff12b0b44d964ad138390744465a5c11acf899074a84ca5562a19187c87b89c4467a47075f8ff45cb31138890b65bbe0a7f))))
(br 88
(br 127
(k 7 11 0x16e65cad330f92cd5a4c5195e9972311948e92969964b52310aa925a91a55321432312f195e832d67190b790cae0b2f12e4885ec542565b17998429971710aa910ab310a659422cd1a9526a3faf6470720a8c9962cc82956951363faf5431b)
(br 141
(k 6 9 0x10d9f8a957c4c57c1c50bbc41d52599012aca15e850c2cab2dddf190bd2ce27051523d4a9c057a48490cbd6611e57c3450c5e0f23)
(br 134
(k 6 10 0x12397c4c2bc5792f45e927aafc3891516e85a492f65c66662bccb1563197a659945e99657a548b97a5797e2fcfe850bfa58a4aa66693bd64707)
(k 7 13 0x2331799c1c2fc5692a659df05988bf809ea19697ace330b1199791945e0e65c4c1be462cca3af5178c8cb8292341459c6491ab4286466596f4d15e12b2347a0b1124625cb328e322f4b382cbe262cc9727297881889970577d4c525f25e92a2569525648df2f58882a6971ed2b1189851ce4256a13d92e82c45de2f47abe415f1799dbe0eab))))
(br 94
(br 80
(br 130
(k 6 8 0x32c89c4489c6c4ae5e8d898cbe17211de0f659bbe8642c67c4d6e1ea95167138d8479563dc4e2291)
(k 7 10 0x11e2de7f132568da26ef227071327f88f2748a98a9189883b14f50cb3bcff56c54f3190b0cad2a233339792f32dfe12b4d1de7fb2d1113a3e4b325dff2f8584acac4192e32cf21fcc5106b74acce0e41c62a2ab70de47b2c1fccacf89cb43fe0e3fc1ecff074a87b46c4a98b07136568a9314de26a6131bfe5e0c59795a31596ff9092f33c6f18a8f0cf948cf479fe2723))
(br 130
(k 6 8 0x2467b15a971198d891cc44ba47199792f85c8498a322dd1b1072f858ad42c4fcf685addde2225ba548dc648db143792347a3655ab62691)
(k 7 11 0x41c8399e3fe429919e4298a265152160e2759644d0d3fd6e911013d4c52267f1ea62c84242658098b2d19e2765e8591b90c65323d4c52b47a944378f67d20f0118a7fcb4838f531636658ef44d5b1948a5c3e45791f0716f21548f527a898ef7aa3c7aa0e46d07809de4448aadd0723683c66267d28242c989ea96bbe2283895bbd071063dc4c9593344e0f2d5ba54a093f48d1989889be51977ab522ab)))
(br 84
(k 5 7 0x444ab1ea8da229917e113a0a471155be48d9fe91986434ff5f8c31fef92822157e7fa8d5707)
(br 72
(k 5 9 0x319869550c1c25641cff61a852a868479ff05779ec4b5114a851a4dde97)
(k 7 10 0x9712e5590d5fc1c5597e4ac8d222ab0ab88afe462ac45e2296afe0e9515632dfe3d455c457ef903dc860aef15685a2e24cab8392125c55a572311b9597f1312f46e62264cb12f1b95bfc949567f891bfcfe48c7fcb62f074a92128c55cb496a421572144e7f051fe49a5dde42d1321689c4489c1c7fa162ae26bf098cbd077f9864450755c8df2a1)))))))))
(br 138
(br 104
(br 106
(br 125
(k 6 11 0x13328c3eac425691a669f944cfb6aa49588b274a09e4a79ff49998b111e792fe4e0da489c4588f27f2823caa67e9313a2262ac87519355258cb44fd525f8634ad174fca49e56311)
(k 7 10 0x4ec1c40952588932bd730b13a678935cbfc17258c8e322e421cc399c660e9704791367a4c4e9521b56248abe0e2be16ab09313349c660e464937f8f94643e44dc65023cda61607fa0e7da49e436969859ff1958885abc1fd267f8a4a4e16795cafc5492b4652e163513c8a3043c64fa9d2a50a28c5192eb125e89aa49d9692b07954c9622275230b38cc2c1ed3a45c4d5f0f))
(br 141
(k 7 11 0x45cef4a45baa42c6167fc65232267f8ff5899e11383c6586971298387f252b78986d0af6796e5e8af56a44ab92251a16330522e7f9134759e1171328d6e45c5ebfc51add6228c4acac3d4fe3d5473f61bec44e3a8384ac143bed31312ab136854a3c45c4e6641c4ae522bcad8cc149f9de6192d2e4f713489170a950cfc475427abbd46ab)
(br 91
(br 85
(k 7 10 0x4b5eaf9232255f2a111e5087f9f642cffa5ce52a790752f68243cfb42c999467dd06721ec7dc2c7dd063244cfb2267b9489395a4ad2ca1c4df2911ea245421dea344cfa1f7411f6176271d06717d06498ef89c2d2aa9)
(k 7 10 0xa941499a0afb05ea44a9879138293341c99c3d13508908baa10af28dea3e4c396a44a97dca48587aaa499a2679878bd152f5266af7dc345895248849666899e61e12f3cc4e0a4cd0f2264ed0f3cda44fd4b89b3d422734b1421e4c619c797789345ccdf6ff))
(br 131
(br 84
(k 6 10 0x15e7ac34ff24c7fb0c518c343499bfdf621acf30e1e7903ed2a8f2b52628d86a10429ea8758afc43cbf7a8953fccf4981466649a551e28430d1d509267aa5546ab)
(br 92
(k 5 7 0xc35195a791562c4ab28cf31107b67885a3d56af0b13f863255462fc38ccca34e8ad28d2293)
(k 7 10 0x3fc7da170d12e50850bec3ee16797fd244bccf30e1e0794a9469322e8589f8f2937fac5f60cf43e867142d57390ab4a9275082fd265e9c53a30d051869719e61a846794693aac2b60a51986fb48ca458836ac67e27451a26919491314227f133ed626d1f633e26917f88517a2f4b142a0c2457a28c7914691499c61b19)))
(br 136
(k 6 8 0x5ccac54bd40f2c387830ce6b982bbc9797e5c84ad630f0a9a7afc90bbd570b1f233d52146ef2a55633c87a7ec3948b12a4ad15277a8d72fb)
(k 7 11 0x8585899f237fa842e6163bca958aac55a5e3d4b958c3c3d5337f89d2848c9f2b12a449ae616bf1ea1870f778284934e956f94362625b1727e429eac32ac937da8c55a0a2ac94857ae52989c15de11397a4b2925f0d87905434b92ae16414466730f10f3be6646525918ef2a6276910549ae49189fa8626cf7f8ff4fc49abc23c99bbc54cfcaf289051f313678bd94d0df6ad))))))
(br 92
(br 136
(br 119
(k 6 9 0x10b27efb10f8584995661962a37dd3c85887ca5f6ad0ad7da1e97861c3d6233c58aaca4a4ca4b0e0b2b)
(k 7 13 0xc316a5597f612c25f86aaac6ab3c83b0eb2fb20eb315a3d8972acbf16a24cff05073468ff0f838ad7d92f1622c51e56c3cbf85858c3c2c61f0b5990b10e42cc33c8298e6619267997c3c33d5a24c56b0d0efb15667a0e85afd532b0a94160e17e10f4324d052fcb28d3545292a36ac5f7172465597e4b4bf11a1ed2a5f86d58c3e562b49595a8712d8b854d867ea3146bf0cb36ac5f6f9))
(br 124
(k 7 10 0xa920491091cad2a1b57ea113ab125a508bf498ab126fb091bfe32a1142bf92a8c1c4b12a44be1e7da45262049157ab4578439471915f610fb0e3134995f4154856a2651a4caf48b541ff5152889b3d4221c7da548ba356248c33caf568b1a7bec979fe44d9e58c6522cb)
(br 140
(k 7 11 0x1e44795a6aabc569aa2450b5792f3fd968b0de95a8221634d865a354ad1aa7911e6a95b1328d262acad216d55788d2271b0bf9ac1ca092661a8d42a9113227494d4b1508cf21cb138883a1eb13fd4609ad2d9f0710e21eaf0b1264148758bfd960975a893549c45192657a04b16aacc58897a8497a4d462c4af5690b09797a4c97a0acf2c596ef)
(br 152
(k 7 14 0x17cbf23d4249a72658cb24d5b071056595b0b21628cd57d8ad28e0a23cd520e99a1651a565a3ed971717e354a5c1df652c83bed970d276afa2e44d9e0a3356bf137fa1610e0e34b67c1c4b9fe52e16d55a89cc1ccb82acc1f73925a829f7615189cbec7da0b614ad96ef)
(k 7 10 0xcb56967130bf548cb8ba262b4bf32e1aff15a2bc93b2e1a2b4a33544ab2e2e2845fc9450926a32b4d554bec509964cc5f8914a946fb8b9512bc57996fb5061a25c67ad45a923052570f59861c3cfb2824ad138789528df69319e504d555abc22e7da3d9e28d5661a8553070930fba7a8546244af5684999efb41596ef)))))
(br 88
(br 124
(br 127
(k 6 11 0x10d15a8693b2f6332f13b8c84bd5a50da4509494fdea8d1ea50a8e4623491a8e5a4cc4794747146464a4bd51f3f7dc9422e8d91897af459cee3213cbd45df6cb)
(k 7 10 0x53c77d0deb1113f7d888d3e1677c9416e32e8e97c4c5696e658872f65f0b8c91132c4ebd47aaf4ab13a978bd2ae7f139188f2bca78b72b656494ad778f58ba74569460a992c4d593d51f3f7dd844fdf6235191f68ca449d1ea5e9e55a06356c3d1924cf551899a568ba5f0f1ea57bed6e1df193ed970d))
(br 140
(br 119
(k 6 9 0x1131862756efb16e1ec836591f0b21644d4656aac978b72bd3317b2f85c344be1649626ff25e4ce162adff1b)
(br 89
(k 6 8 0x11b43c43cbf9da5f071aa8d90d3551b978d55fa1f0b15a44c4bcedaa65a362af13122ad46c43b2d1a2468da1d46ff)
(k 7 12 0x1aa711fe4ee7e4e8f29311e6aabc1b5aa0875a9a45192b1f67fcfd1e8521642df64fdfe93388ff1fe690c328d0e31831c1d56851565babcfa3fc7fadc3fe7f1b7aaa44ae167d90f4fdfe27f2516b138d810b0d122ff4188f559f4a112646cab3fcda8796a718381da3c9713343d1e4b9e48d91b89a455a21b2f2568f3fd96bd)))
(k 7 13 0x85a0a2dccb7d8cb868fb28491b2dfe2d4ff6ad2410d97a1e9d2be162ad0d77925434ef7f85b8ef65a74af7dce45255a3fcad5e8879f655c34829f6ff779e42fd0f13f7fbee4a1f6b70faa3869eaa922e7785fc2cfb3d5522732b1f649e0e85af51712b2fd0b10f95a7e8bc1e4a08f87cad177aaa44e4a91e65653d4785bbd560839e4ab3ed53252b5aa0a99f8af1b62efb3be3711)))
(br 84
(br 106
(k 6 10 0x1112ac88bec20c33d163ed0eb53490f49c43d3f43bed0a1f6871e52719041a4caf909210f25590f190fb3c90f2ae879e6329338c3457a228c83ca2690abd11879115a919445f6ad)
(br 90
(k 7 11 0x3be5f0d1fef50bd2561a3edeab70c3122b73d61a434f57fab47f942186ff7a8a0a5e859c47fa856e10b5592f44d7a3fcd2712860e2444ec9dcfdfe6911af55683fd4f4b27ea31ff2f141518b733c47af65eef1565e8d24ed5a23c6f50c4e37191615091b19f615692921e77aac9fc6deb11)
(k 7 11 0xf51fe868ff23d5a485117a9e4445073ea1a445217aaac56891928f930e2221a7aadcad90bec44d560ff41956718390746c3fc3e9230b41cbc379568d95791c4d1e1f6559c43c94142d567d13f3bd0f389223ed0b434ff90a0d6e46c8791e7956c645b892addf2236b0c45199788da468f236b711ead2c21063fd856e23d5af9898f53fc3d6527fade42a1)))
(br 124
(br 106
(k 5 8 0x4648c8af86a947d8539968d196711966586a4444485a26af3c92322644d5f0f3ed22ad)
(k 7 10 0x44c949fefb15a1c43cab557251274455614741a86b71fecb7dbd42267f8ef559c56e3fd96079a1becff56c642de1e4be3225f0f4664e266b732df70d0ff90a2644477adc4bdde495f689ca465a5e4b53f92bfd223d461965565de910f590a264aadd3a2568c8ef6585bbecef928a5569eb2915a3bc97a9719658ad5bbfcf2a1))
(k 7 14 0x8b87977c6c4bd9e5b987291fe3fc839058da5ecf5992f25eff16e67c6ddf1910f21e8dbbc77b0c4fe0f2f948ef0c316f2f839f64acfb77ca442e627ac6cf23ec65bfc3bd1e6591b1b49d5b8618f65b91f07106cf15a5b9968dbec4191e1bd16ff27c4c8396e6595b0523697877adc7fb2c77c6e9a1f67f9bc3be374b9291330d2f1139f9df1b09722cfaff569e632bd))))))
(br 144
(br 106
(br 122
(k 7 11 0x1448b1e44ad4356be45793a3c966315198d93526b4f4f4abcacae95b437ca642dc994a89946566b10b733d2a2449d9c8a32acb1274c53c94318b1b26aa1a36968f2388419e58b234cb4450e4620c713e42563620d3a96c8d5630c46cc34a906a53e430cab4a94341c8cf2a9)
(br 128
(k 7 13 0x833d1f2773449fa364599485c6491afc4cad497a2685a467909ea7e79ab8872ac59a6616931321028318c7c9dd225a848902b59f842a64912d5161434298d3f14a8b162294b52c522773c9192ba4669a712dd3a2d47918a991671905ba54f269079a1a322458a778dcec1a49d6883d8cabf4c8d10da65465620ef2320d13246899952214a2559f430b79d89567c4c264fe545433189162c8cf2af)
(k 7 11 0x12d04ccb5670b92a1a10689a9424d3a89ace32b10ff3c8b55692b6288da572d10659c2e4a082569e61a2cccf096bfd06a58caa48c9134344bc650a2644e92d24abf4cace16d1096b0d52529222a49156879628ad132569a496a9632f9)))
(br 141
(br 104
(br 103
(k 6 9 0xfb13226523134942b523052264d9524ec7348c91a66a220b531875947686244a92666a95099488509433c95c7b30eb2136992a44052539d64d285)
(k 7 10 0x3987350adc4a94e2dd42c3122458953baac7f9862556e1754890ab7509353bc48add567b0c52644ca16021ec8514250d5629cde3d8791bd36997ac8c5096242c631ea4e95218ca9429bd32b315a3d8ff48d62465231133d4f631bfd3228d235582ad2aa326a4da3262a158697))
(br 88
(k 7 11 0x284284b54c8ab54a544c96e549df0d0ca1ed56294f2564a550c944a95242cb73bcca1c459c2cef14ab716aa93b8b7166994dc04254ef5a8bd22eef3c92302d6f34391a54ef1deb34c84da644c97c51a94b354bd418cef52877cec5ac4c929df4fa693b0e68696b575cc9abd67e3d44ca856719)
(br 84
(k 7 11 0x2864a48dea6d1351e55a50b3c3c9564d8792ac9b38a943d64628d4a5086d08751a9556c52b28e90d918429bc464d287598b728c7da550d0991dd230146448ab59e434428854dc054a1fea50874cacc558714395a30d0a21c6f2b65f0ff4a936574cc8deab5)
(k 7 10 0x294e277232850415baf45bb1414e4d9666f25e0229442a5d8a254c50b31c68677bd44894a4d87b5989516691a6d7a1edeb015aa648085bc065214b0116ef54c8319e4c32dc77a7e59a64cf8c8794a456c647a9193d56a227193ca657a16f2914b1912e52a658aa1))))
(br 91
(br 124
(k 6 9 0xa5195012849514a4aac41e54a42a32ad1539585092a58a7686f507fa14af5095322695ca44652b97bfcf2c5)
(k 7 11 0x152509a2588b5285872b034587257fc4c09da9a52bd508a9a54ff1064ae9b0d58905434ab10a50bfda27b0ee428955e92962841ad489906bd4c9534a44192aff508404f555919494f57fa1a832021661a7aad55227220d52ff0839f8774e95f0d58a944a97a2544a901464f541af4ad4c824a837f93abd508b50ee952b55250c214f59ca86fb44da2cf))
(br 81
(br 78
(k 5 8 0x2845983d55677388919f2874d85f45cc377ac47d877aad2a30ccf42a4a19e55ce477a65ead1)
(k 7 12 0xf9232559257fa1ab1156d123258932b51864c9562767ac656212661ca499629522844c956d1232688ca50ac4da284ab18a54bfc8c8d14c9530d428c3232b110a509ea88a64a95acfc4c986508c32ac3d58655c8ca5548ab7c8f54446199ea10f55299e1427ad2c55a1a7fa167ea95a9010fa495053bd5a2a5eaab119494f554bfc97a470d5892f48ccf272929ea88aada279202629a24955646489c95ff2d))
(br 86
(br 78
(k 6 8 0xa914c2d4f5388c3779ec8599e44c59c2cf7251a21f29323ab358861b441bd66b13e536142c354cbc678779ecb3589a27c8919f259ac5eb43)
(br 87
(k 3 4 0xf92a489ca433d530d)
(k 7 12 0x256918f9a1aad0d0a1be55686a14b51fe55824e32ff0715eaac94a86ea548a11a254c344b942ff1627caad0a264a95acfc3fe32949a20ab88ad5321ea917c9293fcb354a2c67a168990b44c44d2b7cb0c86c8eae42c7cb0d231fe3d4ff42ea72524649d0ba9c44f633c679f26319e33cc6fb1fe86c8c4649b314a97fb0e5e162a533c62be418b535087b33da2414f5588a8bd4529eac57caae8679)))
(br 76
(br 151
(k 7 10 0x4642fe028cad41e4de49b142fe0207132af459ad6322152568a7468893628b5344c595ca4628d10c639926c5958689372314d62d6e022ccfb2932b928932ccc514b391255e98a7316da694d41966b58cbfc5e9262a6bd2bc5898a937d93f137492f44dabe470d)
(k 6 8 0x2a71707b409a2cf11355ea658868c4cf6ff105206a650d4a0de5fa74ff59c2c9e83cc2e4a2556a3ed0b24d8a9481ecf995d4c7ac8c3e58a33c459b4369eda2494f558d0d5711))
(k 6 9 0x50cf5251f2c53d4d11253d562689ec68ca458838bd4c57c8c512a50cf467c947c95ef5548b527a9287cd4cef7aac477b44f6ab)))))))
(br 90
(br 136
(br 88
(k 6 10 0x83aa4bd3bc0e3530e33f5ea2e77c04408ef8da8447885cacf627f013bd2b41d561df3d4063695054c8c54d45562f4a925636f5)
(br 92
(k 4 5 0xa945cef0c3aacac8b84ac2e5630dde43)
(k 7 11 0x7a96694a56a6bd14a67967172323cbbc1e56e1ea795e9191e5023bc5ba548b8a5778f55e9e5198d91707b4894abd19eb394a843490b33eb246dea40481254f58b9292028cc6d6654c4a82ba6e02136718ccbc8dc2c3d90b8dbd57a12a51c6dde991427aa022fca323c809ea628f54aaacd51421673d296022ce322b73f1872b2bb3d7ac6d0a12f43987291ea598a352c6d36a9)))
(br 128
(br 156
(k 7 14 0x77a1ab728cd51deb114621ca36aae45296241d1e2acb15196ea924621cb32a516294f21deab27e91966ff96877a1a465673b8da144d87b42e0a11918d064d9672f42d0e3fd594a852a1d522cc919669b41c2cd0b9e84d91e3bc6c9b050ee4790738a1c4796e4fe0e954892311e1ecee3beb31b2370758af446d7a46c85bbc4fd538daf5323fc1ff659f94ba9c6d52f5)
(k 7 11 0xb94a4eed50f554972ac859aa6828c84caf6531b20e2f4a15b89fa0f193881671b9fa0f1925e8389fc64529eb3d8daa50a23686a1d0b0ff97a36b3166a1022f1b43cf443c665ebd4c8b31355c9ddab510b3488f25497211948962bd0ab838a597aa4e2167190a57fa36a9428f525e8dacc42e36ef1133be361ee0e3fc59d4c910caa597af5332d))
(br 140
(k 7 12 0xcf0f55ba5f3f0b3a0c6c8399e2cccf41d165067e14b418dce477a272d0429c4f51eaa59f91b3556667894d2428cb39dc360f510a9096b550e3fd46b3a882cdab0b10e4d5564d59f073bae4296549de51a274d5b844d7b511ff3f16ecf12d7face5e33c1ee7e679e433d6677a8e3633cbd19eb383a848ba1a50d53436921eb533550d41a26778f552446d7b1316eef9f91b2acbd12f3b97a106779dc360eb1)
(k 5 9 0x959f683a1b5120f2d226959f616654d249acb60e772562ddf62a4b383a84bd))))
(br 150
(br 104
(br 106
(k 7 9 0x2ac4e932b30a32ac5cb0d2e12aa92759efb2aa44e528c9138d89da1cab2cf234b81c5161c50e21506a961c1c0f683429224e895d642adf695a5cac8d2c34a8af5cbe448d2e2558610659a1c2cd524ca8c918959e59e959c8a32fc50d7e9d0cf3d90e2accf48d2e274ab61a55f2f5)
(br 141
(k 6 10 0x1c6a6ab29ec30ee5b9870720a2644cce5eb2309d3d90a15285588979ec89a5e829bd32b314689a6a8292a44d0a272912a4852289910a8d5988cc4d3acf)
(br 92
(k 5 11 0xcf30d3a889ec24a4aa0b434cc82c8d561a5868f10e4142a4ef2da555658a8c828731ed3a99)
(k 7 12 0x82c8c7b17a82b0c255f2b720a2ddf30b24a3e56ef50f90ca1f50a99978c39287b226cf10e2159e1c57ac383a742547aa8e72414cf0a9518f54cc8e4a48c7c895bd51d2cf233c952c305d3c9494cc160e2a6acc1420e9558aa622ab16e4c891c0433d6e51bee7288821a542dcc348b144cc14266465599e61cd60f29))))
(br 92
(k 7 12 0xb1162bbc2c790d58c8911b623171353d99e2c5014c94621658a6a7b28c82857c6446c066a9948acc5594628d050a34aa0a28d4a7988bbc589194c8c325499a869da466787161a760e186518f6958893d6abe44bd265598641c929254452a44d8aab47861d54a52029ea2e77b140ef0755cd5464649ebe52b25e7120e7ca447cd049790b9ec45aaa9)
(br 88
(k 7 11 0x1a49920ea94acf40be83aa5566ac9446cff3554a3551b8387b0ca971568dc1d7a11397946ff24b1b0ca274a938b55671920e9f855a449fbfcda52854cd28520ea912a3d9531dd1e1f532915e83da7454e5e51a36ff59c044294a3fcb70ab888ff5bbec30d57074a88510a65041d5632d650a529c6320ee91274ab13d54d4909948d565eff8084ed0c0e2c355c1deaf9)
(br 106
(k 5 7 0x1074a9667a15943a26718caa430d5230d22152718c818695549c44f5064aa45eaf9)
(br 98
(k 6 9 0xb720a30d46ef1de45cef8883caf632a117a20a913be02256952f622990a352a0e2fc2ad1e519b455c1c3fcab4c8ab51a96022ac24cc350cbc55afe22a9)
(k 7 11 0x1134bd4a839c442cf28ca4a4bd2554c444bce23bc55a0e3bd6e914abe49284cb3e2614b2f09d83a55f24bc7c9254f4f29541622a10652165b89b59bfc2a28352a75322cca141c9aa6c9a8b39ea1c21632465074cc4c26c55cf5072c95b16f3d94859cf47d4cc147fa364b90755877a3c9a9ec26ea6b7948b713a55c1df29548820e5e870cf4288352c4d5301))))))
(br 156
(br 84
(br 60
(k 7 11 0x186d10ff58c9451b14d5186345fef5042b446d92858932d11329298a6d8082adaa1465f0c66d4cb45eb230c36896230d239293b24c8eaacc3628ab236c37ac1c86886a3a411c58a20ec58086ac45017abe43e8f5093a5c64e21f420d6e51c0424d3a7f893869c56215640a029928d8a1ea8302cbd622956a888b5420277a5a8d72a51116894a42911254b9345aacf)
(br 70
(k 6 10 0x19f1913d88bd410f358390733d5a445aab911b3d442891a1deb3f3688516e1b55661bd60e214f50877ab55663543ba159ed11062dd2a406467c8af4349d46e0e434ff2751b598b728d4ab1)
(k 7 11 0xb115e7abe4cf1254bd239f95e132d14e842c1cb329e2e50d83a96821aab91074a9aa4350ad11a2f5288b129a2c67ea52cc3ee5e9d987078ca0c5ba36445aa4452a3e491cfc8887d7ac6d460faa312b4388d9dd46a5a089512a6aae420e774ab444abd4a22950714b2167e21636a31aa5193b83ac632ab)))
(br 78
(br 104
(k 7 11 0x51a0f3b2923895a0f99aced46ab20ecf0871548d80b544c8f24a8c3438c333d460c343c649dc34fa4049dc3525aca143bcab33cd53c8ab4a86a9bcab216779ed62af067a0e839792f1e41e60e954890726cefacaf442cef4c88d6a8513543c9ed2a0469367961c950e2468730c46b3c1352b8f6773891a77aad46f5)
(k 7 10 0x6abd43284cc64654392a2dc23c837a90b32a660a45c4abe4f56ac0428e3292a0a434b3256a221b3ba084a946551668d3be02b903c8ca779f71d5691d2961a13b8394b0d2f4a6a7eef2167face324652748c3d9197fd247c90b77a2eaf0f920c7ca469b8b9de17c771bd673b132464658d89b83af602b1))
(br 66
(br 104
(k 7 11 0x41c32be4cf10d4c8af2652a5189fa65628319e48cf6618cf2654630c59bfcd54390156562970b34c8b316661c3430d4ed5438f91f24ccfc2ccf54cc6d461069958a347f9aa20f191ff01b28bd354c586a4a45cc549480bfc51c34d5b691b202d524a6ac36b23fc12f016a9ff651626ac34fa2167f91b91a65ea79)
(k 7 11 0x119156c510d2548cacd3221c869de41d2a99628870ff0c71b4b90755a5421cb342e370510b82a657b0107f9569580891869010f28691d55a058a0a5409230d3d46293d53cf54cc05aaf91052ae922548e88eaacff56d24578f30d7c83bc34f93bc7fa473f2bc4aa1a42d7a2356628cb377c6e0220f0d12e9fa0ebd11ba6a7eef0ff1df3b8dace32b1))
(br 104
(k 6 9 0x8399eb735425cab438ab4a886b14838db253caf4328b7494c51330c72380a4ad53c86333c858636aaac31add2aaf04dc8d3223691a66962dd0d2acd5438ab2dc3e556d54a9251ab2315355c6d46f5)
(br 88
(k 6 9 0xa54997a3c95f0d0953bd5a2cd173bd731122e7c9de9f8b916f0d22ed55783694b1707746acc85af459bbe37010658693f7797a0cb3b236ff5990d2cd4b19)
(br 92
(k 6 9 0x82cac314d5415273b0d51176ac34ef3c86aaad2a3bc3dace0aaf1466a8c333c59a1c779ecab4a92b3be0b11)
(k 7 12 0x20af51de4157ac514a25dde28caf24cc386899a76af2767727688c5daa0b34b956870559ecb728a541fe9923e462ae1654d5b2ac7a9be37055ec0483a7a77a1a8088bca4ff25c54e56ab0f33d0b799a570d16e4b957014a895a46797a8ad12657c342cbd411b3d1dcf52c88724c519dcf5328f54ac05aaf9)))))))
(br 84
(br 168
(br 136
(k 7 11 0x13320283cbc5c8f218667c6d2350cf4929ea48d1b9e88d25479978b95f9648da6c49445e9e3e4cf3988791cf4bf558a3254798d81c50e51c65aa850aba49533564a494a510742aad1b3563220eab35459c6deab1)
(br 124
(k 7 10 0x19e791bea65cc64464e24a9135692b7aadc8097222695a764657a99628b918b1956cbc18aab42855b1438ae44d572ad9d8ab33cb719e31ab55e09d9c5571d2770d7ac1c83895959ea4ae5220eabcac9510a3b9eaa32569194b389e61a28697a0c7a9bc38a14214e21fe85419e442a8e32d5)
(br 128
(k 5 8 0x16e428314e7194ccbc97a469ac1c8c8859ec6c30d0b46eae204c346d195e88bc6deb25)
(br 140
(k 7 10 0x3d47f8ff58c947a90a58b545190b4c90d428b920daa17f2b22e9591c95c369a1aa7fd3c6aa370d9fa9442c51bfe4a9790b10a4cbfe361dc97a0daab325e52851bfe4a2e4439c5aacf0b730d2f156a7cee7e4ed2fa486acee1b07)
(k 6 11 0x29a92a8cad3544945587949986712b4b2186a11aa8d9ac1c94a4a46c7fc94929b646252868af92a64d55987d9ab29435256794b2c4c515667cd4f535461a5e91c9457a770d0ee5792550ca60ed1)))))
(br 136
(k 7 10 0x13b4ac3892a5ca94cf0f59ec8c3d5aa1ea952e54a1ab2b4bd662e46885c92a799eb559e8b2028c8b155a520b295295723edaa0f2d57acfc48d2f3c8b72accf19eb93552a2ad7e1eaab35562af0953d523368b95293d4059e2e4a52cd1a1ea6d2cc4ab3d422142fac5571b)
(k 7 11 0x67c649f93a4d572f91193d5f24654a3459eb70ad34652294b333e322b45c8af62c4c2e4c539c645296262c35f32f1351724ecaf48e1b417c846cfc89abc9d95f4134652d50a1142d19481eb2342cf41b58b2980899214f52dcff4bc5c8e2a5142b314a9ab3e331b)))
(br 104
(k 7 12 0xf933d231f71d0f99a9354c82f4995999f19b291d406472f21a80a522c52f216327ac6c286a49c5560f24a9c59e5095e4646199f0d42895a37350cf30ce31d7ac1c256f57ca3a94841cfa8517e58abe32d51078c8ff2cc61c1c4ca525cc8ccfab90b15eb9a48839e5eb25)
(k 7 12 0x8989333e0eb32f42349b2dd579293b276772be0f0d16e56a0e2793f33d073c97e5184c946b35c88d83bcee0f0d2361ea7b92af446e563fc95c5e4a0ee930be7b1be5eb358c649a8b345e4a2cd3245daa2331b2dc8ca657b012323d4955b848d1356c7450e3af512b48e0f0d15a226ad8e871528ad7ac656213256cbc33c9799e931c4679268d9ac1d721c50110214b499eabf38c65aaf9)))))))))
(br 90
(br 135
(br 89
(br 133
(k 7 11 0x101324a52128c8338de9521e0290829573194845c83daf48bae6aa3fc9d2e54b0197a6446d862fe3229a47d2221d42c384826c8592ad0bd30ca59b8c38d92111254a1d561553992e995cc44485115682950f1150827aef43c4572054c44a14397f55242a58c89e889264a1aa94a8712197afe02d5)
(br 141
(br 103
(k 7 11 0x2855112948a1aa8b2486c851111357a22509135ca1a21442a866b09042a54ad14645a86428388fa22ad2e451a86124861aa905ed4e7230cd5908991aa4c84142cf507a888d1172f28c1cc6714d0a25e8b3ba650754c045bc44aa4ce4bd212e830952a11429d8719c9528b1113497a7343834b25014441c4d2a90c254a854719)
(br 97
(k 6 10 0x21c6493d50973350de4650e2328510ed54bc7c2550d4291f4455a44c952b50d0ad4abd55210a95434f5649115c888b56027f)
(k 7 11 0x448634aa14558ab4287f464f60c655a1448e868c9ed13011113da841850e8c880c655b978f69915b47d326a846a648f87f29d1f9db550e2bd1125e730fe613d821901a9c7c4aa0b1155ae4948979ff09a0853a54b9a88ff9090917a57a3f4112377c861a21c852f51f29e320f677ce5190ff45d2a53d45ea2f44bcf6af2128525a18d3f9ebd602c9)))
(br 149
(k 7 11 0x2a329153210775264254aa30905c99e12cf050e3f096191f0f6a19fd924259ead1ea8486199f099b909948cf55897a8654c25731112d286329090d045aa59f1923eb944612d51052fce230c7b212ab4a8ab5c8849925c9ec1ed72873f89c8a1a8953291421c44a4e2a1a888b54c243f85c92a8b54c459f07)
(k 7 12 0x3559e4345c9aa4066b1f2226aa9c848d5808a1ab494a1b07202d564907355115c9fcf621a991fe86b244457a3fd0d64911619fc4465286c7d3607a9ce86c919284a0219d9f073545c8e6264b919ea933a131155c8c3d82a6035b4588b1ec3db3d462a2c915697c255a30c2e4f67f14b3d94955b3e0e4a433d43191530921a8cc844d50a1433d90943aec05ab13))))
(br 97
(br 94
(k 7 10 0x1090b14fe12951132549b84c342c513190b18c919434f584a028f08da8448ac632464509629b2a6122a4971529ca2e030721623dde07b44a93094a92f4f423e92a55649ec25420cf9695346ebaa12c63214b533be0226e558571127f8d9ec42439a2a795881e6669cc6445c2cef44a3deb11)
(br 119
(k 6 9 0xfb48c90a1219284a1425592f59cab4529198a921242c91eab110b84a869ab72329082434d85c654280b542e4fe1fdf62c6ab918952c447ae4ab0ce23ce653cb9918f58aa1e1711)
(br 84
(br 69
(k 6 12 0x214f54442430921aa5428895085ccae2212b117ad344cd0a50889889094848dc45eb3f10a232d5509498891948497a4255c45eb150b5a1e67070714850a41c8cb554207184cae22cf)
(br 149
(k 6 11 0x4a42b4a167c6c33d42d52e4ab2365692983a6c236952e63e2e4d585885559cc8d91119f1b26d5a1ea4f4f55262289096955b9fc23e88ae4252875ca85aa97)
(k 7 12 0x41ccf0a16aa5c26e6667a8c8388dc7d2e0a18da8d9f530b96a843b3df6091c269b0d20e8895b294d87ac445cb55564f21a35556222cf7d9094844b9eb0d0a3508a18c91121480a12a34492128d5acf8d98c25d427a8cf0718f99e7310a4a87a9c4b92850e1c4952859ea3222465421c5ea971d88dc8529444285aa21622cf7d8438ce850fb448899ea0e8cc45573f)))
(br 134
(k 6 8 0x1074244e69641cd5559074d89c89584c1e5621490883db61280a56371f2368c91b11ba6a561228c8f22ca0a5592f5)
(k 7 12 0x4298a56b25010ae46cd5858d52331b67a841a485102a0bd5922dcad1fe4f636850e72310e2155694c1e121594543d69b1b43a0a2244bc2556b113746eb294a12a111a3f90b4251e22a7f0fe859cd5ab9888c914947d92ad0f54e94d7fadc2c4c9429093163e2133d50a027ac6c9ea922049fc6cab7ac464295)))))
(br 81
(br 125
(k 7 12 0xab2525c95707053c65aa2e494a036d20288a52a7979290c7190c7017f880a151155cfc5c9921dcaf13b9994f195893b3fc578ef2f80c34192a709b465927b9788e962c55591556c8687ba690d529dc64844d6c64d34aa8da2d6e4fd394bc64d35ff2116eef0ca354b13f842a227aa1c509626353880ac4a7242889623f94f4d2024b6222acb190d6d121725752858ce47ac845cc462b17)
(br 141
(br 84
(k 7 12 0xf51ea52c043d446963019f83bc353f9790d16d808a77acfc90bbe4640480a1290bd56d2227aa9e2e872422ca9ecfca58085098c5295e3240519485eaff12a23e88c242428941d0a88c7480a2256e42f56292d4451f5caac7a94a83889c2512b7109466a247d3d23f0d0d31990a224851923289c254225a3fe72a510a4fd3d50c2602cf)
(k 7 11 0x112b72accf324809ea132c5324cf42a2c88a12444a1c84909927acf44295e50d4f88ce603170f59c8b133e32326422545c9dc5899e852469799e978488ba4667a9633e72af0cfac8a533e7233e1285099629de030d222266025c90142429e73118b901424968405093bd063e47d0988ae5562128093988a256eef))
(k 7 11 0x17280a541de126ac34629729ea1a4460210d40509588ae7783901445217aaa488972ef21a548b70adc265e0ef0119f096ac34f621a434d59da1c64a0254a42ff21a56e422a602b745877a434341c7795258a4280b555713)))
(br 85
(br 137
(k 7 12 0x45c848ca1280853a2e420f6c90f667c269ab71522a4848ada24a580a15161848c91285578851df1f11254a0229e32bd4b880a544a8ee4baa59f1b2122e4cf236855492912b0916319213015ec1c5c864a4280a1516435010ee77ae55ed5)
(br 145
(br 136
(k 6 8 0x4cc258a9511225d32ef08980844c061622509113012925354984bd562bd1aa4a890c258a2c6022c458a42c57aaa4b9)
(k 7 12 0x204950eeb922e1de7a9ce86c90c5909098690916254c85ea17b3925c7a962a925a254ef579217aa64779361df654b482a4253a7860deb5d17b6d17a77d96864b4162899caf4f5ada16031b1ea42842c24e61630986838b24a98e301212b15e819ecf014244ace67912b39a5480a12b154c1c549de3be024350158a42d5))
(br 141
(br 57
(br 103
(k 5 7 0x88aa50d10186c1422519458993b87710a8954c84948a99095980a2295)
(k 7 12 0x77c2d3354c5ea829485ed045eac6122dc9cc343cbbd178087a96e85af44f4f2ef2b317888256a6c50a9405115b95a4f48bd0c8e9eb53429e64289112908bd848af21abd0f6f5648c58895921b09222f558877c7caf22f115cd34224952e55e20284a4254d4e3e212892422de130d14f191125bc057a2a4952e456a3280973594750988cfc354214af3d61280a547aaa6a707))
(k 7 12 0x13f202cf202bd121a6bbc15c40642cf45aa44057a548bd10a8b27e17d16a917a5492e45a1e7a1eac912e42c248bc0495c452a10a9511ebd58ccc8697a3090142952434f5444ad87b2250a5492f0922ea9a7e5659f014a86ac5c80b3c424a75b69a3150d404f5ad9094059f53909092127a90d3d6a6c9153ad95367c060a12a7b2bca9a5d6263))
(k 7 12 0x6a88ea14af3d672c913343c64678973bdab011524d8d54383da3a854ac442b667ade7222cada189b88c8411273a191e3d98a6a88ca227383ac45c84ac5592326424e41e687212429cc0480a951521290d356e4f5091631940456a03216a9210ef1ea84af521449cc5c8734a8438f6b15e873778c590d345cc56230b))))
(br 77
(k 7 11 0x7785e933170bf2b8f6b7889210e711588b11325bc8486839a56427b64d34163335b917266b788c544cd0e5bc1c22d6e8889525c2655323628909de2652a89090a2d1756c547f8ef8dc8d921cc52a46ff22a484e6286122327ac559229602b7242849097a87b294264ee77c8e02484b1242a58cc6c3985496353478b1484ef8dc457b0b)
(br 65
(k 6 10 0x1ec50a22d52bc808bd8ca0e14319405aa1aa8588b3c4a9075487f8cf80a22bd2a4ce2f4979630d57867c04a9458a5455deb7)
(k 7 11 0x2e4f64051150d0ebf11564a4288a02b71925c9195086a972a988a0290b3c15ca73d8a78b8649edfe2b511356163247a8e248c65210af216366ac0442c459e7315a889aa2032f44480b557e15b2a62280a156e354648a988a02856798c6a853c64428f701979191ab01485fe4648da9b214056f13)))))))
(br 141
(br 75
(br 119
(k 7 11 0x6b4cacca314b50602cb06ba98992e5469f10e51bfc5e8aaa1d9627c951328759c2c2833d28cb1be8bd32d1111135c4ca33a88748465ace162f5feab0d6899330d75365880a2465c6498a6a21e32a151b3c57889254b14057a4bd4d7a85c895505133d888808babd444ea404af3d467c45160b14daf48c90e26b1951b3d42f3)
(br 134
(k 6 9 0x61a46870a254a546190e0e2a94fa8c5591f61ac4578c324e852657a4852f5063e24e62cbd97131165785113e912a454c04952c57a08745c6458d45eaf3)
(br 144
(k 7 11 0x4044ad01464cf61a844caf45498a30c2e94628c995098e331f27a4fc9bd45ea0c69fd460219e8b28e53840a859e638cbcc3b901599170b1e66199e2253127e9ba84ad9a8a12ac28d42cf2b55215e8faad8a0f350a7c79abcb2b3e3313)
(br 149
(k 6 9 0x948a9a0c7c59a7ca091f58b0c559772ef116189930ccb978ab2a6cb67c4c2a58a2ce3212ac3509195ebfc136bd2a2f5978b92f5fe17a5c9acb149c175422c5eaa99f91126a8c952186a943a859ef3)
(k 7 11 0x26ca942c285624aa27312722a50b9ec042e89ec04d6588a6cbe27192026190130c809eaf39388930e322e4f529c6b2546a9868ea0e7f0754389f35c65662f53d27b1909f5195661c1c4ddeaf32825e8f330d424f462d56231354cfc22e323ccb3578af2272f65858a253111348963195e89f3149916651bfc598995e8f31e68728d531913e2a58707116519663ccbd33d8665c4d4335)))))
(br 84
(br 81
(k 7 11 0x1de3fa7ef32dccf10d186892ce823bd151ff3f2cc4d542cf8c96c7a87f9de8923f07a08ef16f1f3d632ab13e7799e3fc80b3d1619f214356e3fc9f33cc30eeab1124aade3e4bcef7a847e7ec30811a4fe205164fc83cd50ecf50d2c80a1a435013aa227a88c92980b3d4323)
(br 69
(k 7 11 0x505194dc61a548ca6f2f15617250cade62e49561d2c5097b1301e54ef35e93f5b84dd13979bc55cbda5bfd863bc5ebfc77a02888bd446268f55a242f4f555c1c61889cbcde12f7ab24ab779feb31732f632315012f4619190bb2b79a869614d55d422257a88bce6ecf)
(br 89
(k 6 9 0x27eabb3c50a54568ff33d113d6a250a1c3d4de7790b2ae3e284465326b12350a1d9e67137444a5bd6a21c4ad15a38c7d113a834a1d427f)
(k 7 11 0xb17991ebd22e779e71541c4f8fe648979627323d7b232568f99e9f8439b455d1156b3d3e27e4fd42cf1017fa6cce1133f0b74a8ad89c544466ecf48cfec3132388b910a893a82e47136a7c5ebfc5c92b3f222cfa896e2268f2327ac8c47d727ac544aa3e5e847c5deb0717289b3cceab))))
(br 138
(br 119
(k 6 9 0x892229b2cc18d6e55b2c6592f56b3c2ad5e88996b916e23c43a6c65acd7a10eb306da5a8d9ea11360de43a5e8bccc6310e31a8d96b1)
(br 134
(k 6 8 0x2ac45d661629ac5d474b0a72c4955e8a8ac5ea2e495244b157bcc8f97a33c45cbd961e6912c55f13)
(k 7 11 0x89adcc3187193d48994b839eaa18a715eb944e32b304ac1c67a84cb2f66228ccb2bc9f2f433d662e4af4fa8444c915799633d422857a8b8ccd4a594717a9f2ae4dea32f17acf898b90cf50d541fe96f519e4f97b1979cacaa82854665d2e0e4be620b732e96bd26215f4b4bca3a8b2432d2a5eac5eb17)))
(br 66
(br 80
(k 6 10 0x2651727e91bcc8b94b77a8c15c637fa46859173bd625bb2c1dcf54ad2a1b53e21d66c313e1c4c54594b4dca58c652e63355985985b51d2ddecf)
(br 69
(k 6 12 0x12abd26ecf17aab216778b3379568290b33c67bbc3fd2a658cf7794789c843fcef33eae7a9973110b5e8ff658ef67c06960cb7795e892cc62b3e6e9918a3d52a254f61ad663159ec9)
(br 91
(k 6 11 0x32ca5c4c2c4da3da7c1ee7a7aa2e868ab1fec328e6228c2db0c57aae7e28e0e950c94bd138092a0e631b2c57aad12bd192588a5a6cab1cca3448ab28d9eef)
(br 58
(k 6 7 0x1c421d3ec51361656627d8a99136165663898a3bc51acd5ac91662adde2f4b3338bd06b55bbc1ad7a67acd5e2cca5bbd4689)
(br 168
(k 7 11 0x5ec050d1962ac9f22ea3146559869564865c346598695146619e627d56c5589b428cab30d2a15679b153e26c955e9ec24717518ff147176590d2269f1174ad92256c962a55564351948d870710544d566190d14ebd6589f51b3c6786b578af33d322b4a326e9515acf0713f99e579ad92b3)
(k 6 11 0x88a7c7f9de6791ecb0954793ec30c54d53e32e2e5e8cf52ddeab04393e5399f7541d224c50144532b3089314950771ac3c9cd12ef559173bd96254778c66b59abc8690d629dea3))))))
(br 147
(br 81
(k 5 6 0x41c5353d7ac5c8c88fc1e9627e470d13e2e4b1558a0aad12196992859eef)
(k 7 11 0x10157af49a96533e569f17a3d93d0f7552dc3d4da9f9f850cac80af4ef67a2c3bce645cef1de95889074344fc5c45bbdea12258a3c91a0e9511e1cd6e895e90144c5eac458b143a99e2649135ae444d7a8b88f77a245464644d23839129557aac44d6e23d5615eab42d17448ab83a4622cef17b1367b2c1432b33d3e32e1a1628f08f55a2491a0e9510b15ccf45a857ac3))
(br 57
(br 165
(k 7 12 0x2dcab1e628cf519ecb8ba045099611283b2dfe6788d28465c050d4855e8b23e3fd96578c3156af0ff45e0ecba8830dfecb156af458cb30d4295095ae5e6404b92026d33d5e1b50733e3e9f22e918cb55935678f54d52185acc809665b88933d9616ea1254858fe5ba24cf79af451850bce7e0bd55cfc54d4d505565e9e5122ad662acbd0890f291a9b2d9eef)
(br 156
(k 7 11 0x5e9df414650519e598a32ce7e2cc5391ecb379243bd96164895eadc8b9de225071decf6585b99eef5191725e4bcef438df0b33d677322e9f9de579ea1663bd135920286ac68221a778cb2f6033d0e2b18c85ec64f582aac2dd7a3d4bd958f5868bd32e2e10e89216b333c19e91aca9b3d4bddf3709fcbd05599118b9192a658c057b23)
(k 7 12 0x4f52f484838859de83a1d67410cf659214bd67190b38cc144499e23c77a2e8933d96618ef798955996c798a12f58617b5322d17658a12169915a4ca5505599bc9a9de4a93f4d5172628c83ca2682ef9e8bd588ef0cf3cc664227f1982aac598b38b8f50f61fc58a3d122259ebd7985596e892cccf1126789959a1c5985ea25e611e44c459f3d0cb67c85df37)))
(br 156
(br 21
(k 7 11 0x202b32f43d53e48d362f586434bd65865ae45e9969159d4461adc45d96265051328ba6a87255661ea266024ad4479add7a671179190d45de64143fa5566af26e8b879a5f0d7a9963cc3dacd5e2029926e41d2a912222552280a257a8b)
(k 7 10 0x2ccef43477c44f504ca1d66cb101a5a0a22562bd0892650513287598890ca44ac57a6701ed22b3358f582919404c517a3cdde8958abc7a97a678b33ccd616652d9ecb0ef40a1af510248af50e2e4c517b192569fbd60a8b))
(k 7 11 0x23e5ea7c9b2ac89b2c9f8ee5e93ec31aa569325e8ad7a861a44996582b4ae4d60e4ca1d42b319677865986a11423bd129b2657a2244397a9919e2e4cf43a85666724626a869deab8987b798569fc6f1ec9ac1433d1227d022b5226b59abc21c9795f0b156ef1decf5985097a7acfc579deb31424057acf798bd3d4cb6193f27c3ce6aaf3be268b))))))))
(br 121
(br 87
(br 134
(k 7 12 0xa0cbc94a7e234c597c4c2cc9b6a84292e9b80a7f230814192e1a46d1de89162974d9212c5561153699e79254408ef36ac597331de4bd320f64b96644a34c53be024bca89fc64a34ef4088925c4f8aeb30f27b488418fe6512e449cc5b956659b4629ed634b)
(br 119
(k 6 7 0x2164d858ccd2765a7452e164566613e8b32e4eb922a4869604f41a262e454970a62da2626224449d48a94b4495e4eab)
(br 139
(k 7 10 0x16b56c62aac3d519918f546512274d522c6a962cb2ae0e1635514258bd62b332463d4ab4552336840b2ca3902ab44c9c2f49f11a814199628e8316e8916e952055615a40a251541d162e42b8b612a8137a3456a526a9fd674b)
(k 7 12 0x8b1ed0b978d583927898d52049780ae497897ae5aa405130750f70b23696b92272917217f4b80b566a1aa7f2261723ad2cf64bd1345a367eb320216f3fb08b108989cd480cfd56bd16e9789b1ab0b137238088b2cd230cf3c88b6acbe321199a8ab9ed2c55cfe2612a22d12ab02dccf45d2e7b2911956b564f21))))
(br 147
(br 69
(k 7 13 0x3d692bd13f2113a3594eef0d58b919909375e89bb0dde0a15ed248cc844fbbd2e2f5213dd3422489ae62230c9f50830cab77a249b9ab2ba48bd2867a26e6aa14a126ebd808b716b9ba7deb3f256222b977877a26b9356928c9292adeb15292aa885284cb9a8d59584aaad7b0725213d82a844bb2d72465016a85ec0453696790f52e53e27d43052028ca7a7ac866ecf)
(br 81
(k 5 6 0x40454bd65213f19405ab4b11e314b93d53e0f5be9addeab)
(k 7 13 0xb733c1ea9d3553e7b13e809de95b0c2567acdd7a77b2c779375e8bd3bccf658cb1eccf5389baf56e1ad2b42c2f4d6cf19e6a97285850ae6567b4f8952f53f18a4a9723d50129cf69f22a29d12ef559cc5493d464f55e8c619f4b17aab9f80a15ea0e6e3d8bd35d2c5cc2c588ea35aad3e1726ac553f1aa5ca7c549726ab3e5619ecb0ea53aadde97)))
(br 81
(br 165
(k 7 12 0x3fc2246580b549185f93c7f8ba0e48e7e3147522e5e09f91b14bfabc347792a44c7fbbd8a2247f9c4b18c89f2cc42a2c7fbbe032d2427785fc8c5f9de45cbe1a2024090194a3464cbcb18bbd454916252cf59a2e2e42dbfddea1)
(k 7 13 0x899364d480c84ef436b72f0284855993f019a85493701466422a431682137019aa161b2308f1fccfb990689ad63d488a3cb94a445deb0d21a4b4a19a98a7bad854c4d0122677c443be9244cef9ea0286a15573f0818b8f586939454974f888ca4d52e501434f554897778434d5429075490d464f58aa0d163544665e7fc8423cff35553170bfa48649c4b17ac34ef4d886a32854448bbd55733))
(br 75
(br 159
(k 7 11 0x12b2b2ac8b06b598f5868509ea44d7b4b162599423d50dac8a15fcacff512029688992a5fc35015e8678e2a5c0543352267a8b9358b912a50b0e561734b0e28992a5ccac2e656cf45911112bd55aa49790e0b9286568b678852f556ef)
(br 153
(k 7 11 0x11ebd13665c343550d4d98c97867c65019a838a032f196872029586832e1b2f27aff196cf90a2c4645cc066a354639088b2acbd3d61a9f22a2e85ea3d624a8bd21c889425cb0d7e12aa12e5fe0e214b38a850e8b32d9f2b0a12c490ad2a6b253624250a2d9e13240cbc4bd7a485926f21697a1c97b3d96ef)
(k 7 12 0xcf2929697a1fd0b106cf2e5429f0de4388cc2d074f86ac2c2854985cdd7e5250d4a65eb305cc4d3e1731906ada633211aa5cd242e6325491b0d97921434a77f82863226f1990826c64f5a4cbd9e8b0fe9783fa857e5467a2249521a852bef5469721429f232bd0b945aa59f2b08385a4243467c6432e1a232a15c9365e0b928516cf95850cd455cac55cb626ef)))
(br 69
(br 159
(k 7 12 0x14cb35cc22a9faf8a93fc4c869ea8389f1fe26831013d4adac888cdd2d9ea0b6b2be3fd6e4f85712a48952b719e5ca7cb613e4ac44a09114c942a8a145992167aa66f2b1727a97a778bd3f92d152f5284671525e9ea7f618c506d95a0e1b5ea952b41a5415ea256e2f4a12e53e3d44498a5c8a950cad9f4b18a809138893d2b50d40489222c5428954057aab)
(k 6 11 0x45d7b0d3bc3beb21ea869fc9f3fc2858632d72efa586a97277c6452deaab9970d97c5432d062ae855585ca7e970703cd7c42850c8553371125c8871e5434b958869de79297214192126477a8596cf))
(k 5 6 0x9f2dc8ac2c8591533e56c31069e8a15f89f91a6c33e5633ddecb))))))
(br 133
(br 87
(k 6 10 0x192ad2dc8896e732743d5015e9de8f3544f4f527a62c84a1a26ef889aaab2262dc814562e22ab722b3377b2c9b94945d722e6223255a14954d2137a65964844cab42fd33012e5aab3)
(br 147
(k 6 8 0x9f23cb7162899135ea4311354559495e83a9568b5696e6ab0c44c5bd4cab4ad174a8b74bc4f66e8f0ae6187320d6e7f0f597a5d7acb)
(k 7 14 0xb9166ad12f3fc56c7d5221d4f4bcbf2024be431f59b546a92b2f4ef618285534ae6ebd26221cb18abbd962ca855353935511098a15112f56e48477a5e6aa5aab9d4bd618b7aaf133fd56891427a9173bd492f56e6a92b88c55162b44dd8623d5711152d514f4bd7a2648777b2d2f33)))
(br 137
(br 81
(br 165
(k 7 10 0x3dae5292ac508a95583dc7e1ab723e47d5647d862cd9ecb0af32c7b678cf45d3a15e9f5c88522eaf13e54b3d570704d59f17408652b43fae53e1d45c9329f45ccf5992122e81405165b85bc7ccf102b92b552d5)
(br 147
(k 7 10 0x12e9f09f91b0ccf1726aa4235457c8e1a7b22e6196e27ebe4196b1866ad6d7e8b10d6190d67b2c1d489428d55784795e77a262227c44abe661528f21aaf1aa2b6229f3bcd657c548777793e752de3e2b454b55074459eab)
(br 171
(k 6 10 0x112d5434226326296e869deab15643596971de354bf86c549193e22b2f0ef4362a83d7c94a1abf458b93149fa3e77a2556a9)
(k 7 12 0x869aaa94546aa9c0c71733d1e869aa30c1df615ca1b2f8a87b41d114b88b90e67a3d0d13eb9355535b1073551124296d6c889ac3bcc53a96f1f222cf42858abe2a19f2d47cb9c4552ab11525d3e6190d112d50bf61a0ea90b94f96e2fca161c551630ccf45497658589950722e8933c90a1a9745445e5a8f94188aa55733))))
(br 101
(k 7 9 0xb730c4556e455868b21a5599e4acafa5e8b6195f47ccfa5a5c9199e26acf598b733c5bcbe1a16f4b8babc0bd53cbcf623f5f22eaf5588f23e97097af9fd864345ea1a7f2be3f94e8b5b8631fc9705b1ec6b4baf59f27)
(br 85
(k 7 12 0x1133327e77899939075493a41cd5449dc3895a628d54494e8513f4488983af42255211e8999865554ad17254b142f51e77a2444a9e4f1127e2e69227cc5428a95e8ef11b5f12a5c952c514e8b1212fb2b2b44495b492d9172728e2e6be67856c858b3388a5c8a99e415152834d448b93144fd535baf43150b17838952e42548958b162219f0143486ae5aaaf)
(k 7 12 0x11141c42952d520e1328b97a5c4588d464869ab571ab153d83d99f0722e3d8b94f99ed5a5abc257278896e13e1d4b754d2daa17a25a12e6f3395c452e081aba1440a4e99a843b90ab7054cfebe07119d72a9a692d948a95ec1c5053f5481449fa0e715caa65a21a44aa50ad51aa9b92e2e4d554854afc4a58a9708954cde664dcb94a4bd1730593c4516c3))))
(br 101
(br 119
(k 7 10 0xad2cc6196e898fd2c5ba2eaf06d2a6896183995d57270ab156c3186cf93cac225158b93122e97c556e23e51a4e9889bc9e9a8929697c55861fc8ea5e4bca161a2c4b65e9721a4548f1035350a8d9f33)
(k 7 12 0x33d872722e5596e67d2c19e86a8eae2cc27c34ab33c2ad665e92f47e1a9721a59abe9625caf1fccf2f64f23025cee45cbc20546cf0912c56e6788b25e9761dbc4b916d58689b2dc21c8cb0e5e9719e5b9fd7a2dccf08c8ce8167a8c324b12ad8a13a955babe2f3312143646038a063e5399f170ee1d5673fc3696ff))
(br 97
(br 119
(k 6 10 0x19d434bc36adc33e6e55c44458ab33d1e20a8b2accf56c9c3d51622d126783feaea6a256e13626dff5f09b7f91f1d48723e93d3512434b90a14dbfe2a67d2d4733)
(br 127
(k 6 12 0xcf6ad2c254a94da8c1732d2f44b52a589aa979fcac28cbd4f8519d4a14046ac84405470d2f53626a90a1aa1a8d564d4bd4346ac851623ed523e96c1e5733)
(k 7 12 0x67cd50d13e5ea1a23c9f33d572727a558a95f87117eb910a4a4ab38a54254bf2c6be1c5524a50d62d6d1f4b855ac49521a5eafc2e57ecf93cac55a5624e54c34bf0a92fe1a9b13e434a93baad4611ebd0ee3d51f38c349f93eab12a5897f2b4b84bd9c5e91155cf4cf10d2f52d4652f2f0b94350e444f526b2d94838aa59e5eafd1733)))
(k 7 11 0x2027ad2e2e90a1a54a8c9389f45d5e45c4f8a93b95e2a2a986a2f75518a32bc519ea2555f551464355e79a5c1c19f5751864a8c4a86ac04d6071869aa6b2ad2e3250d2e4cf51d2e0e3545584397e712e452d56954bc1e56b3))))))))
(br 121
(br 100
(br 134
(k 7 11 0x62abf2f07b948c5978a931445cd5219fc4c9a8924bd350ee59d04ea9fc8c3bd21898d50205468b6acd62e32c7b07b4698a4926a23456aa6827591935166752328aa2c41916a90f636b165f4b0752dcef3692e10283242cf106809de974d836a2ab755880a5ccf4551604092e9b3165e5d18a779e4408dab165ccc314ef3d89128d66404778a359d05213a96e55d4b2e501079a5bbc97c4d171b)
(br 119
(k 6 11 0x2c28b2ac58557131571b09da5a262b6ab52e361564f572b0c4c122c5284ad3d4af1b9f9ecafa5c2e62644e36b3)
(br 144
(k 5 6 0x2146aab4899565cd138d85495ab36ac649493a28cea2fd1b428cb26c8b2cdab01)
(k 7 12 0x22c4593cbf2328097e2462613a36afc52d23135c84f517138daf45c8a344daa1731944e36b311b1aa837a89a9aa8da3462af4b0a3622cba5691b62aa62648d1b1235faf489ac294a36a980cfc3d501205aa50e2a20440b546aaaccb838b9315074641168d42cd54194e65bd435455d3c589ce7e91c04da2fca59018da8d6717))))
(br 92
(br 130
(k 6 9 0x454cf48c456af0b46c42d22bd23697acc309224fd2326a915e9671325252e1627ccb1eca5a5ca6aac5ad262ac7ba396e4eef)
(k 7 11 0xef11577c9c94a4f1341c89a1a24f135491b49ddf4d26a77c2c54a2e4bca39a91712a51cd60e20cb31eccb09f62952ab898174d555aa4c51aa808ab1ed22455628d86c8c4351a0da99aad5285afc8d859d1d399185b2c4a6c5ca685696e2aef93829a6d6ac5c1d6961d6370d978808bf509b42644f176269115650a8c91a162848b32d0b97d5c44e8e13ea197c6e6a4d4ef1de4d4ef8ac2c8a8bf9aa766719))
(br 98
(k 6 11 0x969b5aa8d82548924aad7a2adde2fd1927e99a8223485a8c8e1ab12322f4ef82a4444e3646c32aae2e11355cb455cfddea11425f889c8c83ccc589ea859b556a9)
(br 94
(k 7 12 0x2163d5629d12258879a5c34548f543521254b14d93d4065a113a5a37211134091b9091b489743be367922a7aac63297065216f54e93d27ea7bd453c663705152137014e87f2a499a6e1abf1ea42890a152a5f845632829f4778b7282ef42e2682a243bcf2f516e7793e2b87944e1695489130fb2110a5fc044f913486830d17e3cbd5523d4ef11332a1a7ad4562ab)
(k 6 9 0x485173bc90a2eab46c3d442a2aab99899aac7ba5a370d119778f5255173bd562ae1acb2321214ba649990d55ac5961564da42952430d10146a324da16b30952ac9b8b89b86ac57ed5)))))
(br 133
(br 89
(k 7 10 0x2b488a3621f2f4457e9922e90887913abcdd5a26e996591706d4c9233d10b212424894232dea56c1636c903ab2513255054c90520a990913ab2596b9087a548cc4d722af1323280c85922422027b87a657ed5)
(br 101
(k 6 10 0x2029745482c8c2e6668303da84ab93c4c8988918a970c580a27234fc84508b9315563262b171055c9924191525e66ef12d8f82ad62f59185ca84c92ae2615a77a844f5558bb246296289aae66f9)
(br 73
(k 7 10 0x12ebd3248bae40918ac157222f153e59245d7ead0ef558ef1ed7245c99bbe2a254f5314b91ea9c8f55eb24a08f21852a90a26ab7cadc314b97c90f03cd4e1ef51569ba5b135e84557262aac9698a47d2d5cc3ddf110ab7c880a33210bf89be516d5)
(k 7 11 0x20a8b88f7cb148a84ca7e4622ead7cb2443cbf88897568c95b9230e6978d8b125ec9247052fd1ebd119908f57ca2ed5036ae4c51de5e8ef62932793988988f4a899a468f7aaf444df277ae489896a4713909de1ec8f7cb1622089478b9254f224499aae8989af48b8b977c543ca4252d06998b93149ba2626f95b91323222e0289c85171ea89be5aaab))))
(br 137
(br 101
(br 98
(k 6 7 0x91a0e952a697850ab6462ad17838891124dd0aa12365c9aa9167a7c10a88a255610aab10a4495b3750856a5c2848f9ea1592f9)
(k 7 14 0x1f259c8d17075254c648cfe4b87f82a7c09a9f2754898c4d53e7c9fd424bb3c4344d5229f20e953e4c6ab20a8aa1a29695285f2b71f22551523646cc6854fa2e4548545e0a10793a2a20f274a90d2548ca0ea13e50a6355ac44653223c915c8f941d2ad524226a8521a4fa2e10a9f67c9cc61b4cf4848ac3448a2a42be56ec9))
(br 85
(br 106
(k 6 12 0xb12a41b4cf4fc045b8bf4c96233d530d0b15fa541b4234b73699e83a462e16e9a9b4cf86848adc48a35f241c99a1e5144483a4552b910d26a889b4615c8955892333ca0c1d52c5)
(br 136
(k 6 9 0x77a849520a2dd2abd16e5564e12f2d1124bc15de16e9554ae48392e13e7b52490a843e66e90a24c250445e6e909f2b10bf90a850a28296ccc8dc8552c5)
(br 131
(k 6 9 0x2a52a25c612a66a8aae442850cd55227e2e7cb244cd0f9a854d2258a16321167ca1e855487cccc8baa6915baf49aa2e7c9352c45e953412e9351f24fb250ac5)
(k 7 12 0x18a891df150f67c84ea847c9f495b2a1a448952a4454fa4aa44909194f5224ce02895e80bb4144a542a6823d9d450923155cd342dca9214869de7b27a77a32973e87793e54cfc9ac554251ca0c342de82ef28f3510da3c557253454a334711286a3214144aa48ac668e85105505120fa43d128528295a6848c662ab75e890a846d25c89121a98894668e856289f13ea121ab93159f1b))))
(br 89
(k 7 10 0x8da14ad1de12f1b8ca64a59198aa225188c9dea125c4592f8da3532b9086a34a94c9292e60e21b3521b1521486aa55a434519054c9155690a9f122435154d51a54850cd50acf8db2424645afd3206140c648ca35722151922e2b451ee28bc64c2216028d648cf09356b2552d5)
(k 7 13 0x1195b83da657ed50bf4c9623d88bafd262968d8f68ac153e43ca6a0ca15bae42dcd545a3619f1b356961eccf12615d6e8b27c24c7b4593e9108994a1a5ca3648d05889aa6d9386aadc9f33cc23551b2372142b1493a2a35696215158d827e8e7b48ccf9081ad3f4b22e2e2dc45a372724e4696e629eccf17e56c561a2dd0d3545bae4ad20e5690a6ab15f2c9))))
(br 101
(br 119
(k 6 8 0x4bc9d1b062a25158f8c925e36ab0f9456668dadc8289f2dc7cb144568699ac5424154b3140c715a1ac556214912cd9317)
(k 7 12 0xa984a90ac551aac51a2e0634092353869f233d2f28d66c91178c8629aa58c3462be51755833d0633e9655904750de4186f40c5c588b12453e1fc4bcea9b40c34678c58bbe593330a39a92a12eb9264914bc956a8f94d426ab367856a153ea319e27e6693cbd921f24faad1724e4e5358d98d62284ab3249ca97171621aac948c34998aba5be58b23))
(br 141
(br 89
(k 5 7 0x12f3549f0ef4fa0abd33c4bc29cc71720282b3e1e45ddec9)
(br 81
(k 6 10 0x55b14254434c236b151555ae44062e2b4b94fb2411295628955b85c98aab25eb7868649724352356d8a6d16e62a262e18a8b18a64c359f0f16e2dd421414aa24a69b51555856d4144aad8aef)
(k 7 11 0x50b24bd12154962c5050552c9152c53ca4245c42af491a2ec558c041626320eb75e8b125c8948c87c1d8a950cf1535b398a614c5058b3d246950bd2546d6291948cc6b183ae48b8f5254910459e92ab931450435a467ac90911b44e6b70f31ac6a6ef)))
(k 7 11 0x6aa6c86a5243592264a9202c933daa5cd2c6786a9fc86a025ca0a3557e8d3d886a02c9146cf4dc3c152b93145e98af588854ae45c8b9a797f0d1524abd43152b016a8c511a1e58a54ae47aa1a80901152f52557a628d50f2c55cac4869f28bafc5ea1a7c93e26a811ae2e20254b24c5aa90d3e43561a9f2929ca5b173cd2e0eab)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [107] [105] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
