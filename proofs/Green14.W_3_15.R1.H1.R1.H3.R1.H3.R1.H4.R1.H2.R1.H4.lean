import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2.R1.H4`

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

def rootR118 : Nat := 0x2000000000000000000000000400000000000000000000000000000
def rootB118 : Nat := 0x3ffa80000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val ∈ ([105, 107, 103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 106
(br 119
(br 99
(br 100
(br 129
(br 89
(k 7 10 0x25454bd4b112f869eac111f8691b474608a966c96d6334c1aa9fb4125a474f51eacda0983290c326c67136af0af54d255a2bccd928c326d1b2bc25c7fa769b3eb061b2109b2558623691c863a7a89b25e9ba828da559b01)
(k 8 16 0x139505212c43d4cd4987b0f70761adc4861a48d078e90761939107a0cb5eaab1265784b60e60abcf555afc9083d9ff213ed065589520248e429d61ab41ac35d563604aaa4aca74f6c312a578a97aaac2adea1f55f1b13b3fcc33dc869a2bc4a95e52d2148aae461266196e578950d69155cb60ed127621e5e4356e5548ec363613a5a8b73c8f6c33fc3c952f51015bb34495394a5a2336031b434868494ad345ff1f434f721a692112d2729d272a94aa427b24a90c6c7f834d347561cbc92a02cd918123250f248bd65a7ed047e899add9b018381f64210e5490755c96b2c317e4bc97ce43ec861aff23e25f3986844a727d92bd5829b))
(br 97
(k 7 13 0x809f6a70b30a93e5a259d650e0565a29d8f8d17ace447d5659cb52a46429e82f512b0166c3c978a96689d80857a7447d23a590797aa5a2fd216869ea157314a95a1f70f42da2f71264042bd9a4e931489f54e42d0112254c3536214ab48c3cdfe80a1a7b10b6690ab34a855c8c276027fa1e7b6883cc8c9190f4343ea74f64588b23616af1667cc7d5b21)
(br 121
(k 7 13 0x5f93b5396629c5395a8b25eb38d85694e7d12a53cc44fc8b15a539ee770d13b34ace42ff1198d9014664e405194364221a8cc3c86a0211a4295230cee33215988cbf48ca02276992361b215f91b143434f60f6a959c855aaf095559625395a1ad0d54931608a9202c15992d0b3438a92cd2b391531987bd494a4a909213d5015f9211257ac3c49a62809294c5017ac6d66cd)
(br 125
(k 5 6 0x2028cb348e9fa4c5ee494938b37ec659b3b1367f88da6c439fa26cff8dacd9b1f)
(k 8 12 0x974bd4b3344cc8c988c125c4b96f31998868b598a6647210a97a99a4850719a90be55e2c4d14c52124268adc9c9f298a427520e9ba1e484cd5f8fe7626c90abc8ca62cd4ca4c579ea3d5623d5ee272af12af5a189510d3dd2148a9c90a6d261222fd5e4da4c20295a191d4c5ee909ce16242216369b090a649d5f8f94047e93abf2c4a18fd3ec85a2af91aac21a80c855e2030f669217f860bd4cd060d2e624b53f7f88cced9a152569ec932964367e752655f218588f96a42d0742880cbc86a03218ea6c404969fb199793140418eca1a4c31990bfc869fe1530d12624cc27fc650190abc4052a5895209798ac443cbd82f51527a9418089526247e029716e9b24a8ca6280a4ea60fd42e327aa0293308ff2bd070612a5fa47dfe5c55f90c64f520f3146b3636b3)))))
(br 104
(br 125
(k 8 13 0x51923183294b48da2acb558ab16e8f9962732381a8e3a9111b558c111af75b8518ab7e8fd5fc8c5fc563a9b2228e90f11240d2244552a312b94a1ebf20688bde8a13b878ab4ee07291ef11609192442ad525197f1d0a32fd570f3ce5a21655cac91c9c5b889559625fc762aa519647c5fb2e2aff1194b56e09d8aab4465119f8838aaa50e4e44e53b030f25b952fd0f2488833cd523cc91528915bcb52a48d1f11f4895b15252968c14fc9d2263f0f12748e8e48d2714d60d651d8fc0d4625b0f146529295495b1521e13743aa50611b2956c45eec3)
(br 85
(br 144
(k 7 11 0x93a62619e646c4cc8e3afd1e68d8a4c7647011ea61a46286f579c3c549821222450f39a96761d4f32466232d1152457a230f0734c923525532d8ec2c618f51323c9f4c547d2e2641646ba78358b32d39aa54a2bd1d8a87b256276927d31646294911221e4fac3035a354a535413e9232709b27491a3891a0bd58303)
(br 138
(k 6 10 0x10b30ca2c0c40ca0a627d489065682268296c0d0b8ea8c21eaf4753a4c881c743ec3d4abf08ea0c8c9f55eb1)
(k 8 13 0x20240522af3d44d8f542d2221691968f528296c74913cd52951394055eb10af8582bd1fa0a4602a311928b1f15260c445192a5fcb54a0872cc444a946304f943c7d8611f51c6ca39294e6b68fc8c9691d9cc2d5e25cc114160a5a8928aa911b9a94396be41ce86798f35192e087a191f51a75f2224911e687216a360ce5eb0f1010f291c44aa883a475530ca42bca394a44a0a3a1630748e2228e52a9a294d0afa5c8e722641ade6892529c9645798641e3a12b4d41dea791ea50c419ecf343894bd51d4a835a9435b0c3dbd546a906bb492547e4612935a560e9196846922c324a2465af50a0c95ea44447e73254a479cb6b28723e1ae4e505eaa30809ae4e7aafd830304ac8d1b2062fe471d4d92724e54c6c60c0c2724c9f5621f44c9531d4ac8d5e444a5a069d23e474d6a92324651fac891aa63a98a5586fd)))
(br 95
(k 7 10 0x4b491842a952651c844d9fe8ec54a095e40496cad4a18247501978ff33a953642d4703020d0e9d12390a2a99578132af91c84465fefd13a47533155888ecb498a3a2ce8580c8498a3b1552b2c232fd12e53c85fe13a60c85ea30494cb50f0853589d498ff42c7ac3cc13d92d10e9d65c854af3)
(k 8 14 0x26c6594679a94819fa40ccb3ce42ff090a6e0641d0394b0c489960879daa447dea152489124aca53b8eade062944ee0683aa5e62b4a928ccb10352898c84b17fbce46970a53fe16043bf5157fac4ad22a90a947fabd9607ea5d6212e6b54bfc25e42a57992b14ef342c959e6fd0f37f891aa5fa2969d2a62a8361c6447c7ad2c57c6d23046ce52d7ac2d4625a8b152539471d14390a94588a711d3daa67250e42f579845a944488943aa4a1a9650e16a32163da9c112c15183aa555e1ec4450e51a255241cf9569e42a5ea22c274f74b57a0d870f))))
(br 96
(br 122
(k 7 10 0x46c3fcb78fa43030629d5470b3cc909390f3218189cc0d2162903a089cc2c858a38f87990c0e5aab044c6c9ca5b0b3cd46485393e43cd0e41aa488a2556256c3242f3538972a485a8cb11569d94379c85670f085c06060a528cd225ca33cc85e6bf)
(br 98
(k 7 10 0x24679a8c5887d97f0143d464c428df68797f297984a60621c819de770f1214c888c8e4e25e0701206f355a945190d7990b252f38790b3cd7e10f3ccf23cd0ea5077879064a5e68d55abc5188fc04b34b8f35f9f6ff)
(k 8 14 0x4848fbf4265fa85a0eab1155889b7bbec8aafc0f788c8d1b0bf3de228abec7b855c4451cb62b0b4d891accbf3edfe21ca322a3ecab88bdd8612efd0bf96c55e68909b518af4c4c37b84394ec3878c32cc4e448a569cd2e0642c9dc0e4213998c8d037ba6d5609b8fa0649cc33fd12a31feb108596e55cc536224a39039ca6d86f77d9154ac88bec95c2c57c3c7fc0d7f251f615703579213dd8605922622ab3ec3fcb71ee81b0d6a276f77d861a06f71239da632155a6d222ac242bf559673b30e1e2472130c51a42af21e0ef3b90a9c264a59094b4edfe264529a48545662bf79c3413957bcd6a30e1e49cff186a37d844b0c7dbfd6620646e9640d2390aac10f4b8da0630c30cef4b48e42b518646d0351bed362471148455c9c2cd0aff121859e6af40d7f01)))
(br 124
(br 72
(k 7 11 0x42cc31eeab10166bec2bcc39187ba370d237015a852e1721246f709ca4293989eb1b558cd7da6c8585194390c6d5608b52d0b3cabc90888c2d0eb52ad862728ac7d117dab47d95e3fd154848abed5a0c635d2ca3454809eb21262f755866bdc7bc342250e6687f99643011217fab56acb)
(k 8 14 0x11522acd09b5a9d46291b4c485b356b3918666a1a629ea30cc53d6230f16a4462aad0ab43d3a1363fd0f1b5a8fb2164e5f70f0cb7d9660b343b2c3a90e935ac6d9b0115e29c519f6bf0ea7e8f543c8dc04c6b34e92143c908b387a1d4a21c19b3998a240cd8d9f665bfcc3af8659950f015a8f52423ecd27aa7432dfe61ad55a810ad29642202ab3ee4e25a2d67246dfa21480ad6429b98859915659f6870fd98a02a30ad8aafc15a80c6d663145ac04ad8584656aad16b0165c85fe46c5fc2c42e1f1966a6430c7db3506166cd4361e21a750f76199a8313b66a1b0f44855c6c21ca388a430f7a841aacfb121558ab57911485eb0f62859abc28e367d9231671990bfc4861ef52420f74b42e1e5a9117db0d5aa9))
(br 128
(br 76
(k 7 9 0x4d45fc753116a3ed0f197230ab91abe4e3ecb57fce43ee3e8d9490ab91abe4e40c8c97ef31e6fb207238ebf448c9b5597e2168da6d6a3cc8199609b3bad693238e85aa32f30af559650f6af1569165c8e4e2d45aa921e4a7ad5972314d5286159c65ff21)
(br 68
(k 8 11 0x564aca82910ff518ad3cbec8d9f62fcfb4ec0c7a8796187aaacc348c3c30e1e30c877d9033d5563cc65a06ab12eff588fb2ad031ea2ac91c7cf540d870f4ece426cf243465a95621e727166ff438ab30e1e24cab1622fd4a24d2f4dc744388f9f69b3cb0e06b5081aac5590eb54d88516a5f984428ab2fcfb398fb2ae071d14979c9d4afd1622dc87196838c8c3216b38787f90e26cb35b90f61c7c93859bfcb78db2c5ba47037d8fb246292a579bf50f14a2474159c0d7e5246598687a068ddc4659f687a0632cb326c938dd7c4e63e8c9394c49b1feb38da1c8d881a4f498ebcd6acd)
(k 8 12 0x2468187a9e61641c8392341d5a7961c3cac929518cb40cf20f621d2ead9c881add9afb146206ad10793b2cf229c9b254939eaad9c93f48c7aca44b8ad32d4a32e467990aac49ccd9192e32c9b2ad07294f2b51215f8cd7d866c0c799561032ca757e12645a956b21a49032fd0f24e41c51596a581ad4126bf5294d14b4991855b1479afd2f210bf32d4a17f033cd2357bf4cd3c88199691aacf307b55a46af19646d66439e6ff2167d8fb48d9659b36720f37fce4798cb2ccf37f8b33cdeb210ab14af393bf4859f63ed661e527256fd4e52165b3632b1)))
(br 88
(br 140
(k 7 12 0x859e70f578a3246cb2ccf37fce48592779821e939dc2c2d61af35288dc3c9d879a08851e61af37a8a314acb2cc4b8f252c5fd1d4952bcdff21126798cb196f39395e196ad292f37fc54276fb1268eb2c49927658979dbcd4a2cc2768741b2c5992622d96296830d659a5e76f37f841b2c93a729dbcd5efd087a4e1620df6276830878f83dc3e76fb5989923c3f51b44a4cfb242276937ea0d96cd)
(k 8 12 0x66acc244a586bcc40d0b0f2f3929030ad8ebce1a08daa676b31523cbcdeb0f10d21acb2069522a81ab5221230d25425646c557859aa4629e5eaab216798f30ff42ed29da4819679cc6d2ff21aaf4c9030cb10e3cd270352c9481b1481bd479a464b90b3cccb52c34f2bf1e642c5794af35f82fa64911e6a565ad47d8cb262fb5291b7a95e21e8194afb107418af91b2c8794ab3112485035f8484a959bd61e939d90342c59bd4b51964561681afc40e76fb438538a94c50d449314a87921b2756a4441cb354a42f513a4897e2a58a4aabd5711))
(br 84
(br 136
(k 8 12 0x25c4bacc57a5212f1d3d61614afb1ea90ace767b14610b87bd566b7059bd5198d90f2d6063d45a92e87cee169304dcecf585852cec4ec2bd1b0b87bd5667da1c16656c8d2b4688cd2d2b8788d12a7ba0df610b56ad442d5a59c3c4195a8a966fb43b0c7b8e28c9213dc8ec6e1a3dd1b7a821e878dbd56620eaf2420b396c661ea511b48e8292881abd1baa9272be5a910c1c6c9bbdd21868959f691bf6331d1072ce1e50c8cace36f54a891a0eaf0898e88987a948dbd58aab)
(k 8 13 0x334619fe4ad9afd1666189dacde630cf3978f32b479bd546810af8e8af2962a2944393624d4a892bc474a59d95e957e88dacc61966ff276fb66d043ccc38c8f330e1a25dea186859ff1909781bd40f70348c8ec6d563fd3b4756b0d4d852c2c52c3c2d32d25a978188faac9728e9d9ee1ef52823d61e26d1b156af91c341562ad871f95866c2c85b0e1e48d061ec7aa5c4ecd686a95e7194a811b3ac0e46a315e21d463d52e13f86bfc86abd192767a90d57c3cf6f311a8c96a3cc2bde70f3d94343646c35690b2170f20685a4642e1ea30a7a54772072b43d4a43c1c54b037aaad8a494a79370d31448dfe2363da1e8d57ab48590b6688d8ad3d9e68d1facd1e6a59d834ab491a3629676f37fc6428e7b8191b276f38c93f50c1ede74714f3b87bd56721))
(k 0 0 0x0))))))))
(br 102
(br 101
(br 128
(br 141
(k 7 10 0x33942b9142af1665ca5c554b35c849912b94b92150c6421d2e21d6225d6619c7fa2c975bbec5195f3ed263fc4e62e635783aa2e6f112934b88b24c7ca444b9f6895b91906d2052e59a0eb90da40a24505455c9391f74544be50eb5)
(k 8 13 0x4ba847cad48b8fe45d46252a1578a14bc8c51883578b315f4d50c64798b313136902b99184bc8d17518a3040ae52e7916e4ba328b91983a2e6647ca09078cccc2844f8f6b999c8d5efd246509f628c3cd3e4651f2303f8878ca851651bed621e7233ec4664683a848ba462aa8127de6975c848c8941d424648952a2c8b87fa828943a8c9d926102b91168979a5d6a52d231653114a4ebec2468b4f946b92aa28e2e1ec9f21d179984cd3bb4a468b1269d8e86330e0ea15f8b523252e0ea1142bf1e6970975c949464aeca494c85432357c9c06750a9450c1d7e475f62527f17294abc94a42671254f6d2a4a530727aa08a12d69294c9e4703))
(k 8 13 0x8b2669390e4bad419dfa49e3a48d3325d3ebf1468dacc7f921858ff1863dbf63a0b38da42ff266fd4fabc02bde72381d254206d5aa4c9f13e27c939385941c5bbee668b042e7289284ce4f906a311e3f52141891a7c85a667ea428350abe32b10bf8192226e91bf47996691c0c9193379c1d4225a85917116f37dc543cc4ce470745bf4284b583843ad4488a125d3f237e897225f71b20e24e2a3ee2e85bde6225648c9328e4e8d828c614acc4b12564ad2aa17e99c2627dc6d2a7524e8d933838998794aa85fa9f8cae425a8dacc7bafc9ca5a90abd2a5a827e36b31ee51a943dd1b98ad5123dc25e42af11b98ad5325045abdc5f8995a92324d2f2b0978da7d722dc46d3e46c47aab2d4b8aac6df6b908dcc425e37555cad522f9))
(br 89
(br 129
(k 8 14 0x87cb424d6f1d2769b96e2a47f43d0f2502dc875fbd58210e21c5926cbf79d25420f34da844ee1ef554833bcc3f4ca8710e5b84a99d7e12ab789c95932117213b87a24b9608879ec9330c41e7687a1c2b93733a0e525072fd3743c87a0f3b3d50ef35092130415de63794715c799fcf64985f8cb2143d1b2370743a85932905fa8642234fb2fc21d7e5260ea134828c7f4696b23085afd2343cfbb4c94a3a927dc748fa3a3ee364769248c2de771db4d051213e41d1b2316a7dc75720c12ba0e41e1e8d11aa0982bf1367a9375f8c30fe7b8387b5050f43a86521262556f3b2ae20e8111695aaa7e19c8b2bc49cfe8b252762dc674ec7ecdd37210892e44595e8d4d8570f64999d0723687a42875091b2428b4aca59301)
(br 141
(br 100
(k 8 15 0x1fa7dd04ff1fa79a2e7f95c499ea6d41c0f6672023d4da4653d90a2d2a12a4696c60a42854d84f5625499c348c2389123d48958a2d26b722e15f8f95f49a14ce21487bd44062e83a84e69f15222493338890c1449014abd43ed0ea139889a76930fb4481969a9dbf632a1101304daf545a9c509079891f4dd3111f1429dd565298a42a0a6c94a6307809312c49dc0427d430720212624e77554d52d38a342ab1f36ae6324040934580a3480a0e4a4dab97a890bfcfd40480bd424e771d157429ea55e5b079ea5c29e4209ea9c8746c8632305ea5c8b527a40ae413e7d1649b2b8974983da7a5953a36023f5250f643ca44292946c041ac5729cf64f90f192020ff4394e8d8cc8542af)
(k 8 13 0xa3202675b9193e4f34050f1f10f8c9f280a4c8793e484909418cc3cf35488793e731e68b0a7a0abd7243cf31729f6083d5468913e45ae44fb0421c93246a75cabe028d2623d50210f90bd49087187c65520898793f1958827cf344cc4988a92265a27b2187bd58247491a165b90b439270f262f318258a7d725055507146b04b110229c9346ae49c91f21ef524d1a1fe43a4c36c7e828913d4a8857e87d2249510e4f9b572485631980a5c0a798a25f25044f91d49cc5721264e55e2bc9340ae43cca721e3e0ce8749a2602b51e6475075c8f52a6422aa92a0f0f94843c2caf94e4ba0e29c9741c3eae49ba0e61a690e9f8c894bd45c92394c1c21cb294a242c827e9a9dded2a90c6602a1))
(br 135
(k 8 11 0x90a3294a9c8ca7c3e5292be7a29deb2312557854c85eaf31f24b6329094b949071295094d7aa9e46252b90ce57cf490bd43d4ce1425cd1d5e284f53fd2de67b12110649c656e4e4f94042d3018392948501539ee461eb3918255543291eb2179cec495624944bbd5827c8c915f25908932bcc910e3d5464fd2eb110e25aa30a73dabe9a27e96c743dabeaea18c92110f2513f8cc7c92d14272678ccec235234667292bd4498a74389ec8525143193dabe030b23a929253067247d2d7c93b10e25e76b10875188bcb53b33a86322331f2b2a092650c9602fb)
(br 126
(k 7 11 0x1193eec614f2380982202c14b9634289dc652920279a8c438f34bb0445d2380992225e68b50d2c91a0e8c8a13d8226031f10e4bc65f62c4c91e67d84bd3b8cb2626931197d91d14ec9898a7918c9225e6a145cfc28290b243264319898bf22ec97984054e8b1722863211ab914ec980d8e46af)
(k 8 12 0xaf0bf12e57b25e61164d8d6af27e7b058942f5a5a9e4701045cfe461eac115e48d465fa84a915ec979bfc285928c8f37a8f93d46094254bcd463048caa44f8bf3d5e6a12321ed42c957c4c8c8833cd012848c8a1649e680a5e9632412ef364cf42fd930115228d015089764c667e2a4c94949e97e9182367b4b64c0421c7b4054214e7b27b5764c655f0b09c9e6fb6085f9397db064a2a4b18c8931024e53f4b5f6a313e8e87dc7de6975c9194a48727d1d0b5839314b85ccc52951bcd4221679a5248d0b8ca8491a1679ae55f15)))))
(br 97
(br 80
(br 140
(k 7 13 0x256ff42e4224c6715c871931348dfa41c83a1e6648c52a470129ab987b29692fd123ad894d26670793a2c939274ce02a309f93915a5845a963dd348a9fb2991843bf44a47b91c0421cd621cf70799852c848aa1e16af28e9aa6614e2a55e7ba583d54e679589fa9ca0a1c4394f4d7d8af20c8aa1e170f)
(k 8 14 0x43c0c3dbcc27ef33dc944a646f51ee44887bd4959e74911a43d0e234f579aa6420f79188b9bc1caa8879593779c0ca79122a555a5a570f94b0449caf3de2621cf38184394e7319ca92bcc10af3dbd61e20e85bde620d619d163dbdc1ed5e7bc1c48c4dc1d7e2467b57c0c274c111aaf3dc3e522bcc10f679bfc2bcf60d6774ac9b60c0c8190342d83254c642c90af8f891abe3a246a321691abe422252330452a464dd2383a2c7998283a46af9385792133a94a6a53232524de42c1145929238ec1e060b26720e9d0b2c108785abc85a57210891067ba586795ca61f01))
(k 8 14 0x91c7c8fc3c5296b031268f80b69d53c7cf58790f14afb0d6294a3275f6bf20e9192341e3ab581a24243013d57e28c5fabd2a146fb1ee28e5abf12b25afba0a327a91f3d6030f10143d464dad51229c29e1efb4c50148be44b51f4a9f67a8f512b10b57cf491bd61e9590829e4e7ea1e5790f8f9f7411362bc2dd5e834ac8632a9057c95011f244952f58790303acc5018fa9df6c121e40606217317b894a441f69387a074114347e7a8cc855222490a744053aaf5f85ba14f51fc90a4683892a5290add83034d8fb09d112c12d93f498c17ac3c3ee3ea4848c4d0b989eaf71014e90146abd4ec9))
(br 95
(br 121
(k 7 12 0x2bc28e7e1ecf221e7b57a84499fa3f5473103f946a18a84d90351ae4525177ea068790f3ba865209b28d32f51460fa997a87f0f669a4a8642c1094c0c96a4a94c3c6090f3d92f2150850cb525103125879ed43290929ed432157b242e49fa863a25213f3da5caf28cd2a10a157b26422568591d4d9645c93e5194a4e921609ac41e3a10ec190a860701)
(k 8 12 0xb71727f0c93e942af182126b9306622e542f71294c57207da4942fd43cf56092724e57d1d55135499eb0f7ca8c4655e2be421322dd9321998b93e5ee43c8788ebde62b92427b88cc861ef91317b93b264a190b242861f0149919484908759692d3d61ef92430151c2c5b942264f513ea113b4389b5bca58224660a7c9b23a19e4a91982a109350ca49284db0543216485ca2c4753e475365909f339235189f839ac959233051621d36216486469b3390b519232469b83a86030311595849c551d5c8459464acb41cc937ea668e8a387a863214e51927271270f7c87b8c17ea9c9b21e7ba4c5bc0c43e4a48e3a45cf79890f8ca8592246a108b97a76931498ba8c93a668e8a4a8e2efd08549c3c4990e5bc0e02fb))
(br 125
(k 8 11 0x233150f946501518c9404f949c6c609f22c6323049328e030f04f22d3164bdc99a3610a8922b396091b40d920c98cc6df23045922c3e4c649c6c8ec0e029b11f8781469196c3df224b41464f91ef316485354619d271b089499470f0acd348eda5130380a544b6367b83e51999cb5162327d098995198da1c3186332a244a8c13a9232d51a0643d1b10f8c8a32068da2e0289454458a38d8917bcc48da1ef910e1e49131a5d26b9)
(k 8 11 0xb93e50116225e03192027a9213e5014a87d2531f5cc3c43cf923f0144ad4579ee112f95a8af1ea3d4f93392157d5f1b6485496283112b51f28c9ea484f94a9730f51c4c7b91b3dd92485010da43ac61e20d0f21e485319db252a4049732480c3d721732d11f5486d20d6240573192427ca32809214052a5cc3d462e4f9049cb66280ad4809015c91b48563192624b95e0f9aa931484b27324e36c94dc2c809295c9015a8a0a4280a2c49ae49491f80a42267018390123f290fb2160a6d9303))))))
(br 96
(br 97
(br 123
(k 8 13 0x9b04cd52870d63dabe8e1ac9b4f9313e4a393e6b26c4dca646a12222266248c226634b35a1628c4551135a7d720c6912628691540d729f4dad452c2d97228d43470ee2449f5093703a084893f039b91128c244819ea755c8a341d43471ea5cce646ab22214b88a0729222b92062de22d125244451ca4eea1a38a0943492928691f113498acc447d3755c453e52488a068925f0d22a2262286a9c2ae22b90b728e2a1465bca622d19cbec8890b0898faac88bee4a869397a855c7cf55c8af29c2bca7a59ec57892c44f543c2c23ea394beda210e55cd4297592a64b111ea087a5b44f53d9567dd047a9562b2d185c8420da253c20e96282a2a975789b44f6558d17dca5430f091869ea10af92830d4c41571340cef2121e44d0f122359312dc36960b71340c86c1d561230d7dca542c9)
(br 135
(br 81
(k 7 12 0x7d99cb721c859f68f29685816e9685a1cf33c86d559272ddf689088a5afb3383ca256e47cf505b44d2c2d6a5c7e06ab07ace53d8f93d96c2d0eb90fb338a3c4d430d1a3a2c89a86ab13a44d2c6887ba58f545ccc53d5968c2d0e4cc2250d94d2cfb42d6ea1087224449527ba58a985889285f6a7)
(br 67
(k 8 13 0x284a71124191f2a57222479b4492a4288a82f51ea835094e5b046906d12e552539294ccaaab2a7c0c40eb32b0a7689117a85720c9e2ccce14f4f3d4d157d2d427b1113d4a95c883d1c3d4d14aeb333107a3a669d0f3aca0e44d59689217a95d428b06896caf121a5bd6262e453e52a123e50b4490bd5e61676f05cdacf67991f1f11e4f4893d50759d1e06ab11229ca99e848542790af41b469e29ca92724453992d2dea14f25404f511e53952b903cc464a808f9445eaa1081a35564e94e4b5524852d50b46b30b)
(k 8 13 0xf50b741b44688a399cb715deaa11a27a891214f55587d648d11e6f54ad42a722a29c9e21aa129d923d42a506d11a25a5eaa10d13d54264a9e4227ab9156d1055cd5a2aa86586a8428642f57c8a711ab914ed125668a0ea10f602bd3cd13da855e19caf478fb2acfe155a5a854e4194c4c22d522227a9fd562067ac04a5c453e07aa0d5f3cd16a91f61ea8b2965b3ecea79a7c1e69f23cae83aada21eaf91075796f290f63ccaf458af19c68add074b03eda43ad65a2156577ac854279)))
(br 129
(br 80
(k 8 12 0x3f4753cc489e692a2a21a8706b4b64a4bd3386c4d93410874cd2f92879cbca3296879ac041dc572269f55893a574110d48a2b3713e555232d43c442acfb5188f0e6449e43ce3e51df6a3155489e62466e64a1eb24ac969f69110e21d122de1ac989ca493864a1e9e4a4809e7492562dd3653ceec93e83b929339ad4a4a40eb4192b252226c979dc5bcaca7949a38b795cb44ae4a4acf368d043385751cee12fa4a4a4acf368ddd0e525254ad6f4b1e64d85999c7b3ce963cc6795cdeb24ac871e74b06bb481d4f32dacd1c3a93779d05eb21)
(k 8 13 0x754a4798592789f15244a1d660ae9103ac7d1a28d12770b2505073a83ec85e64a4b3d052287085d65221ac8951a3da249d0728c51a3c3ca262274747d46770b60d6911d65a5a483a44898611d63ea3a0a1d72ab016537392261a23f5926e43ace0222c5749d07101af8ea44d568f12b318ea24f014455677292868918892780a1d72b5136172674f94749ca3c4d1e0ae8f9e44a68f135b92721a80867112b75c894a4f012529168d1d46fb0ce0fb2124a6b3b8ab2d50e495134342929b95cfb215b89f1123089b46a1d66c9))
(k 8 13 0x41c21d56b9222d12260b230cac83bcd0ea110d09b43ae56a3cc96a97574dc9bc1c96a0e4a5219ba1d4333089a09f609f35916b50fefb2ad723eda24ad2310e53d2c43a42ab3ec41c7cb453e2b307959e68b50c9c3cc42d0e79ae56a22296a1cd1558d111f5c89168adca709f06944bce93277d95f4cc9489e21d163ad1ca594ef350a8c8683dc8cf32469bc2c652270750891c4c90c2c7ca8e48d2c508fa226f948aada2af1f60a38fd2c64c9e021172922649ca391aac96927202a38f83b90f4b88ad45396e93bed7222688877518799de4e2452357aac3b96e28e4efb688fb0ab1ad0f4b24655c848a887999494464e8387721c572932714b57d3e52d0f3389a2c919110b61dd0749d164b52755d24a3b4626af129226f948853d24908a949e93137992380a8d42fd))))
(br 89
(br 129
(k 8 11 0x90bcc14321a39ec1961a809254a45fc85428715619caf4f83ee8e87890a6d927d5b894d549096b4727aac94b4ee530f21a9290f9487d4950d90b250f13064c367205092e5fd25e610b4b9134dc344dc95927d90bfc4f89f3cd2e2024f5e64fa5cd62dd4627c7ea847eaac194758a89eaaa7588a02b52168fa530f4392927c1ec8b5b90f0f89ae42272d0fb25b484b9ac6d14b8fa1691a8c42d0f0f9c851c8c42e4b0f80852c9695de64fa5ca0dac8790fa3c4e42f5)
(br 135
(k 8 12 0x24294942f341c32485285e621556a7053ca50a19d428fadc968a99d90d4283fafd0750a1c3d87b27c878d9e604b9f45943cf44bafe162a4970855092ebf22294a1a808a962a1e76252f327c4a5e69da1e26af0fd4a49ba0f591fa94cf67622aaf47c5794f50ca5e627af92b311406162d53d25a3ee5242e234f5193547c2a51a558671fd0750ca626b914b928af21e5a2462968710f138dcd48589742d7e43cb5f208730c9535809251f254c8e220994bc2c4bbcc79851ab28f85a1e7210f3b0c7170ce4e54e22cab28c57c6d2f230b4a7a8523e9ea5d3212e5f9c952f313a5093210e53a650a2aca154c4e42f5)
(br 141
(k 8 14 0xb53ec25e16af3fc55451cb52ef50fe898fb2632d21490a85fe22690ab2a15784da0ea123e57a1b3907f509355792f96be421d5e3f88d21ce6234812252f115c89724241d13558ff4bcb5ea9f16e838f62d6ae55d2e25c3993b515574ba34264894b94e43ad4a15c8a110eb557939485fe48490a849ea42977ac04439171428712128ebe974d8265422252f3127290c05fe10e971f6044a64b72f4f52f1f12ea15c85ca02b5242a127a975792114e43aac8093d908ff96a5deaf30ae438732156e21b5f4b8854b60e29c42ade264051309710a4ba866280c85fe264872b28992192a849ca7a21e4289c3421d459ec055e12eb14bc83cf489be44bc5390f4b9883a90b5d9ec0429cb7978ff43ce5eac9)
(k 7 10 0x3ecf31e61f621d43470a72968750bcd4713272285464f89726250a8de6ff0f3438f34b90b13f231472dcea2253efb142f351ae4434ff9185fbe4a5c844b90d5ace6162424a6270d29691ae5e6af098bcdfe3ec91c048fbcd721f4b910e4f9e6a389864a03230a98ba268abcd5efd))))
(br 95
(br 129
(k 8 15 0x90a52a5202a0a5a4ec4b9ae42f50f50d6b92ce8385ca0f01324d73b43890bd4b94f8b93d56e0f564d040a1a49f593217f8b93fc80bd6168b035ae53e0b945cccf55b9fe1217a9fe6b798ff85a8c4ed0e1656e48513242ff0339ad0e5bae6563fcf50875cc453e4950d0b789ca410e6924a7d5092f2de1b21648439334856f3b24a90bd6021eb214a4484d61fe7acce1a5f04ac57a4c85fe7aa84868abc365224648e7a25e1b670d73790cede69b125485ea938948b65ca033b20f1325a43c6d928799e4aba6642f52b857c1c43ae492a42f513e80c9cd61e6871167aade162432b0909f61a7ab25eeab)
(br 121
(k 7 10 0x90bfc94a0255abc1f43387d2e4eea1a595f1304bcc50a2e426d2e296ff2e499a6d47315087b26c591fe94c34a5ae55f151724b5ea0a10f68589b441eeae14a7b9dc343c9354f5322ac9ead27b4285b2b67b4bbd642284559462aca3509f450868a1a7b9da94a5a766291343542af1562844f454973dae6530f)
(br 125
(k 7 10 0x5ca2c444815ca8c9388b25d335ccac93850cc42e51749998b9445469f24e13ea3cc62a26251e663264f494b626051c5d7289d2e22fd026d431595826d43314f9920a5ae6629f88bdc5594a26689a2c96a8d730f)
(k 8 14 0x1114fae64e49d5efd146284b98a85ca7c5988895d160ef707f9d9072147cd15275783b916af4457214e3ba2c4f0993fc9c4c992857ac3c13ea12be2a2dc4c50a50cac1e542434a142a7dee1153dc918a1a59d4f7471115c9ea9f10d57921509ea3d53e485295bc3d464ad471fca32bc192a12228a8c9939f4b9458508b988d1d463255efd24e8a8f5435920fb5705ba3ab251ca74cbd6420a12be9642c3652043d2cfe2e47d45946a12bc90a4ef57cc3c419724d894c3cc920d5e20d0f3f8509152248792164a14fa7b2d90f51bdd57131164b5462e4d120ca3579339591328c52827c4498a15365786d2629b7aa0c529724dcac4855ec97b8af2e49290af512d5c8508f24cc952d7aa8e1f0b))))
(br 125
(k 8 11 0x20c2c489a2e2b331334b8556bf1189c6c5893b5c8549a32922e270f1728985491168a950612e8acc44c53986ccca3c4d36f71627b87921af75c88887734652911929b1110db2932536670326d329a3a668b89c0c348f71231b11f48c55364b51f12225aa0c7d125f20248a6c9494b26e2246d0f96d3d724b5314cd1b152f728f152aa1065349d3dca68f0325a7c84f51250d2c549a31f94c3e264049cc55fea3)
(br 129
(k 8 14 0x5c91268c3c10d94c3d422530f68d2d1b42c9cbfc4e63e85942284509074b42e1ef5079294f51293ec4e1e14a7a8294f32989c3d8a03cca6270f5ca2c92a523c9ee0fa77908f71e58a23c20e42a1245a221b29484629e495bdd4a2164a486873dd7204f88836a44c943c879930d948c94343ab44c590d1c2e489368b93b891689214a4d157c7ca0992f78992d047d0f44b465b4140447da2089a0c7d467bce45494262c85eaab1714a5492267ab444e9eb21252438f227643375089ca56f70b321242f5044d052313558908ff9cc35015a92524a4e61a2850d90bfc90921929291232186c4c44d3948bd5929b)
(k 8 13 0x46cf72668dcdc4c6661314f6c6738dcb4998732c9313d62ec915e7b9151ee8314286d2d6a04f21aaf8dd2d93132023fd1344913508a59ea830b94f9231b0b93a92241c2e5a2848fa7a4452da7ae4908659ca5a4b542f504469f394f51f4b572495392732d7ac2c8a9152a64247d217c9151e4434a9344f6a194c4e1ea312e579467b896ae4f515e7aa0c4952d7aa8e1e2bc5c9ea57cf422dea57c84578915c9ea32662f71ea2e4f53a89b2967bae4f548a02136af01b54f317bbd592730d15792d5c92d7aa8e36454a5abca594b8aa8c5789e95842942af64c6c244afa5850d2d92f7125a58b954a2a7c8f528c5093c62a15150f550aa6421a262abc27a8457843a8d531f21a8594c3e26ab))))))
(br 123
(br 97
(br 84
(br 85
(k 7 10 0x44438c9440cf683c349192390bd42bd224863a44485a272192941445218689cc4491c85ea9512210f0321a77a087f20e87a1c8a9f228e4683a7e22b9091a0ec9a093d4e4369f72d888f9295232467b90b145190f0eec91233bc7491bd4f64549fa8e56e82a4cb60ea1)
(k 8 14 0x4e445c842e4d11117aab51729121444f54a9214455a266791ea88a8294d2da248d13121445eb433145692a8d20ea5a0d164444f642591f29094d41b16170f11186891c8485937115692d086a2c6ba5a6e87c4572b525a1a62a49515a09414dd2d43e2208b2870b87a6f151164dc8e424dc86d05252172d7c915099c4e1e2267ad1caca270fa59ec20e8d4895a8e94b2ae5768ea5c4e1e8b2669b915a5a469b94a842534b899f22472d838ad226d1252f521af945890d1d4148c9091343682870f596a1a43d2390d3491a26b5913434f5a5ca4f61f291c8616c90c52b67244d1f48c9c87521e83156892d0da5ad773dcfc43d4351e4b15888a31930d0a1acc4443911284d1acc3c4197243da2a548c445724455a509034b4a4a5a83122a168c5652fb))
(br 90
(k 7 13 0x16e892923c88798c8144a1c48889196918690d2469f06b42ccb26cea44d0b32d0f4743d4249d114d491c552156be44855ac9127247151432d7c89f1373ed5a41cf948a1e8721e569222b4ee2b491439070d7234faae2232488a7c7ca448e891a593c41d3e6490748c9c489074fa3a61048a1cab0a35099675a38fb226750feab8ec5662b9)
(br 78
(k 8 11 0x5f9e443d6e89122454fb56a1e871072c84396512ab10720d2a48cfb2c89b9157da465956a1f2908893196a24ad558a391325242ad4c57e09b5fd1c48e2aad43d42f90359963dd1c908f94a62a91ab5422bc8ab2c509d445a7d7e4444fd253914650a722855b297d89abe529089ca5424e450ca6967b2227a9428b0f943c2c9c8a7a8e52fb87b44949fa908a4c855a22496a42bf1570b41e624e48794b4c62685be4459968590f40cf72123e1ac56a2cfb1f62be967b89a1e83ca5a2c9)
(k 8 13 0x495f6a1c3cad2524b50d44a44569222b57e3161e42c912b50f50be415aa19197e4e4fd15b157d9154e450ca494ccc8ac2c45652fb87b4468a22247110db293e447e1e21a8921a6d7dce42acd1448b0bed31369f32d4882633988bec7c8ab88c8c7dc3dfa48c89a1628646bf11d898989b65a5251f28646ab2170f23a4893e244632929f6891d525021239c99c752229f206889969136bee2ab91221378ea16924dc8720e359eaa4aacf21e4851849126e91ab50f948ad15abf12a56a4420e7527d0f22aad3c87b1d49f43d0a2962b62b2548a85f22728ad2d0b115568f94a9e47c94abf0f6ac8569153a9e692227253f491a6f1521e495232d7c8a32149694b32c7b8aa4652a1688ad1077aa4220e857ea846594241d8a41c85a264e63ef968a4592af))))
(br 101
(k 8 14 0x24e122b98daac2951d5f9390b67aa171d09321d2e12e951b556915ccb445443ce562688fd00ce6da7ce51d8b86da3c5453d2e14143b462a224d198a4572fb23a5f95a3d5311314da8488a62bf3ed6221629526bf688ab0735bc75929d0915c8916887c9454762b0b22a495f240ca4a0e0e245a28ecb54225b0b5f883a2a5922a4564224b159cac44e51d8a881c1d1548ae426f6348be55609dc861a2de06272909a3338b92185a5c122f5344c5292a196c1c246727e848b465a4f642f964abc296624761a0a5868f22bd1da4a848e922898891d2b50d4c5922b4a0c34508a5cad4a09b31926a12da8948cc5f2434868914ae2af924e81a2a21cab24d223e5454555a122ab22a938ec4442c87999172acc64544ba2b1d51896cac7eaba8ac74c949cc572b5)
(br 95
(k 8 13 0x50c7464c0c192d13d8d18a8499ee430b22620652646798ea1e454919233dc85623f45087988c5572285f2264a164aac579ea246559e63a56a1e2bd0b0c2285fa15aaf0fa4da862b137c88aa5b0b0429f4429f6a589a7c242991f729899eb0f688d14444c5568185b95747223177d8689113cd26464b53185c544448ecc6264c44749f3cc45f6fd5ca8c3d516217694d86d5583ebd4ad12649536559e444d261f4af55818cf290c7536a1888a1131528a157c2c444fa52e6224c8795eab14b95a6d43137c9214c4af6487d2470314649c2c518a352bec15e1642e569b68a7419d3642e1a0fb26c898ec3412331c749f4da8622216a32bc86895c4d429b7c84fc4503083cc5118591140d3e9b22e858fb4fa8c446764b48ec453185a4d72b5)
(br 125
(k 7 12 0x113314e546113315a82ca6c2266286897a629ba4ad44be3a4aa8d422449d9571d23aa554c442d662c914a4a5224b498bf494c562620c4b54a051ed3034b50650ca62b1354b4425b114a430cc444a63397e8a7a5c53d2f314890d524444919489f1d491989b43ea1e1e53e24d22d18a91114649a5c22ca394844a8e82a50d196a7222ca7a8c9394c5552b9)
(br 85
(k 8 13 0x2bc952268192d10396c1d5e5923a296262072d7a8a544c0f7414b54a47c594b5231d3d62244d1d3d542a9091988969233185850d2cad21a2a67b0f89be48e91d96a1e25296c1d153e52223b1522b1311f48c0d0f1163691340d2a40d232d51824606246267ca232d21a9588ea8cd64fd074ae064ad1d23a8792250c552d89d0552b915e7aa62434f54c4e64f490a730d4c5264b531486164347aca421b39488b9a0c7495c86062a4b9262911528b050cb60e7cabe26c9)
(k 8 12 0x4c5431d1729c9318ecb42863a2254f09788cf4d15c854c85397ac3c4e8a5c44f95a8a1054a863b2d22a3446892a50aa6424f5217c844aa4b92848ab46530f51c4c989920f550aa414248a6e62f90a95184da452eb914648b4468a42988eac99692124aa1c44f90f96294225b115c9ea272f568a8e1f0b1115c8f54ed2b688910f534616a322268a6d422842929b50c456a25caf97c899ea3455e832267a97247444c4cf541a2d9303))))))
(br 126
(br 87
(br 101
(br 100
(k 7 11 0x11b49cd12442e50249d1b1ac8da46798088fa36919f5a23e50748cf44cd2380891a75a22671712f2708ca16c72350afc49e3231455b445064f0111768ce49cc664626a9ec8d414660eb1206315f2285664f43b9868540c3e98a50c9e461e691c9c34636284c58ed7d2f21)
(k 8 13 0x31449d1b41c9083164e4bc84f22ad472380a4411749e73230b2bf80847c9c9388342a5632b1123486020bf93c448089d9e7278ec8692093c8d7f019489b41cbf7c899c743cdfe2948525e763ce4f218ca84509622cd0388883a44f9117599f311969110ab3e5228886b80cf44f956a327250ac6464ccf31033d1e6950a14a9026b142b18c8b13cc2848d91c057eb92462c66612ab71225ca06870911e4954fc8d2e23f591f425d07aca5427d2ab91728c9232469f20cf2b104bc8e7248d727ca45560ab8ea543a8872ca749989512aab91ac57e4452117f494645190a48be542d1))
(br 97
(k 8 11 0x64afc53a0e998a193c8c2049d6495213ac980848b258a20c41a1e91b24bf6889ac4c99c643e51989c3c99afc49e2649c44d9249c8ecce32855f880ca6475b509ec43c919e719315523159244c918c9899dc1acee43afc51e264fe4621e66246798f38995e4f191015fa27075091932483afc83c3c5fa1f030a3c65422857e14287878a949d93130ee284c90d2a9a6c8da28b22247e321614ac4491c858a648f94052220c81a4e919f448e3e9503aa2cee41891a0f1d4aaa489a2a49e467c86b83a45a22332724e4863e83c0c484ee40519938bf83c8c525a20753db4507548a940d2724f494859221f3548d277c93f1e7278cc4d42ab)
(k 8 12 0x13d27a7318a5c91f688914da4c5a95687a32a307c9a264a3333418d13e61e23f3f43c3463a489931b55c4c2c4c9808b13258a1170f22280aac58b25722264dd3b90aac58a262774990a6d424eca1089ced170f10f2465a44e3a286428faac4b6262769790b25a3030f9508889e5a25c99243e3a0ea809927793893099a39ec3fd1750a6c588a13a9238e8d18792764aae26192ff26e93a4640491b460eab8184ce32b14043b8852c91d44e4248c4bccc8aa46594d91355a85e6bf1321029754880c8c8cbcd420fa2a6268104eeca3cc928d3ec8440a42c523a4f490a7a879dc048e9233cd7e0d68510ea989a859224612f3d79a271904fa056a46d2e4ee1e27e47110879d9e628e4701232548875181ad531989a8572b3)))
(br 81
(br 91
(k 8 12 0x16a8cc7d0f0b52fd1624d1f55868cb519131315a250afe664645ccb4509f28885c98663550a19085ac466347a59193e61f13186989498c89122ac34c63e4e52d8b92d4c6264e453d7253d87294b61e46443a9a8cc4cafa531d2be4bd0ea692d94ae666fb152589a24b498bed721426289712e9b98cb4888d12e662fb48850ca48f929a7c45138788921e2851f3092eb98092925f112624c5a32d8ec6c809156891b4549789396c4480a1f295c9fe345010939fd263a293472829fc751128f21898914848e84aca61f011394068a898ab8eb463f03)
(br 97
(k 8 12 0xc52e427d72275431908f289f2d112a7c9722147940542bf1523cda217c40ad4bf25a88c3d72091ca516bf508c508f5a9f65fae479b440f68b5fa864e670ab466461f2798f8a18985ca02a51a22ad724854323818b92848fb144654268d344a9a26291350c867e0ab62aa45590124516b93445f956f91019094d2928cc84f67ca864e7718a2a5a222a794a4454d3191e6878879e7198aaa4998b52462687be54226250c5489cb47992999c649392d9889399e2a3cc50a467efb0f63462a7cc3d72871522e57e2a440922b97d94b3e443c54c767e4e9ed42a7)
(k 8 12 0x88a02fb1fe97087c44ca799118b8655384fc44808818890181a1ca75a88d9e73140427e37112367f9111ff2d9190f7996c4f90f034b90143c8ca5298bcd42b909344626127a4a96021271329249e064dc05320f3a4c6487be44762e9b0969ede6ff5084f8f333d1c7cc5c91a2e79a6da21dc88896a7e6243d431321e24d11808934453efb0ab27e224bd2380c0ca4a064fc791dc9550bcd72bf23e1dc9791a361dc55a5c94a67178e850602a5156919387d8a6c9d7e9f12d438878d88aa7c9193aac8a93e40cee12298a3aab4b84553e48aae4f230bf99a3696a9e8e8ab27c8793c5d720a158c648da32b922e8dbe5fecb)))
(br 90
(br 92
(k 8 13 0x11b40c3ce7e1264450135a5c204baa78d9110d70181cbc1fe0e46d0f33898a231b43d4f1314279864a02fb3ce7e20288893286333b87911818a1143194c498c05118da1c81a4e11e3bc0c671fc93a2e5e41c2ad16771f224ea5a2e628899e2613d52a0f0107715d57113c8839f327111899079990793a2c45623030a6a86327ca0288c3d0ec313655891a3c79927558ab45cf34b9ae7a1423f911819e43ce4e465179999c818619e71545e6625e4e8b09dcc522648a592f3b80c6d0ecb1e624e4bcbcf37d880c0d3624c4f86750a1d8628481a6c9325d9622661a8461996f90937d835a858665cc44990e1e53f1122249923659076191d81c0516bf)
(k 8 11 0x32c2dcb389c445f966659132fc8db2df331112324b14d858bed7e23a46dfec95988910ec909b29516b165865966c92a5871904bc65317d94948606232f31278cbec52acc989fe8b11999a069b5f840d27a4c4446e62485fef910e3fe36243314752e12679a94998a579a1e4f196584c50f112922932741c43c4d1687be4438f35288710f331e7274585b90ef9294fb22e1f1961a8444931116a5112977d921079225371d819661e659893d25f6a526641e069b5f85f962649122368998a6c4c4979c8792c48744a444387352e368192e1f6872fc479266725c7990e8b93a959620ecb20693907294f249e32a120e59b258701))
(br 97
(k 8 12 0x344b91a262b241dda21ad7262aac68bec48d199091546696a119234556345f67f22683879c4c3bc9c89a4f0755855b441dd571111349cee83a864611da492b629a313648438878991d91a84b31724a8873ccb9475432717248c83688939728750cce328b129222ab111438ce5bbed72242ab07790b258a23a8fa5683a472904fd250f112932150883a46a124244e7e83a46c909f9ec8fbcd0e4fd233b835d060eab03dc7d1143a468abeda3031294457252c7cc4d8a504f9254b910662c467a0f6a723e88ae410e53bee2295116a59335352d23b4189a863216e83083284a7a0c4c5b94e9525a40e7240d2da092b47d1588a1da30f)
(k 7 11 0xa14651d23a9b2068dbfca521e64a3a7f8f32ac88c3d4ac5222508ab2863a252255138ca84559174ed0f11878a11168d84ba55431979ae488844e1e8eace3240cfb1f687c4cff0fb2cd4b194a881bfc43d6624cb381c4d423ec4ac0cff2063ed1713688a143c23e1e8b10f50acc2ce364743c8e61b5232912a368f31181848a2e26ab11525d2619d660d644c44d145bed72b7)))))
(br 129
(br 90
(br 128
(k 8 12 0x25c5890e8919219297918975996917e798388920e44b2d231d09d964a13c851c7512146892641e5572765847521515427912ba492716f1db4a243c93a995fa946596612365ac479afcb21963cd7ea548c44523476d3073c8909949127e486471d4c847646cb2cd92af035a5de628c93a0e7955885c6ca541d0e25c7f12e475239e9aca323e46e8287598f313b8eda44990b519e73f0a1a2c1c4f89715c6b79c8d7eb911d156659f65fc9d21b493721d6615e7724e3b91e116b951aae464744ad7e97d160ec3)
(k 8 13 0x55d042ae82b90c39f8cb9188da1d661872f16f13b484fd0e5ba2443accb19cc34388b215e4d9232329226cb2a5658a55f9521363b92ecb09943acd9225cc32cc9187fa5c8759b255a04d95e97296b228c8dadd530d0cb2dd36474f3579232cd86106b752d25432117e6596661844afccb2a61a22a83b0d5a2a41866596ea541cf230d535525e919698e8a52a41c5675990c342b5264f92b4399644c9dc756e21c9f242b75792b28a4fa1d87495084ed0b9fa2a4ee0e93083a2e1e4bd0795a1c26cf245a7c1170742d0e0da52cef2341d56cb052e467715d07558911b495a931525b0743b0c8790715cea51d072ad3e52d2d2964dce451e5a8da7d0f43acd7311))
(br 84
(br 97
(br 100
(k 7 11 0x11d1133dcb40ad2855e7b2ce4a083c4e4aa12549186b83b465b4109b41d4241d8a0f6a17a90748da22b42cd0ea13468b2906b1dd8a21d5a27e914a8254be3bcfd2368ce44a8579a542629a21426721a7b9186726c22d6e43ab56721)
(br 144
(k 6 9 0xf64723ead31448d5a4a9668d1237aa1a4a86b10e9b1e677688a325a7b628799ea8759aac3ce5a53e1e344a7a570f0ce48a8b378a87709b3a8a2671eca391887a2ca79ea6715ab71373dabd66a1)
(k 8 12 0x21c4d90e5bbec5994b3ed0e1ad228d0ae5187b28c713b89fa0e799474120e9143aac83a462556e41cb0a1e79a571543a8423f0f28451aae8220e51d063a10e91a8441d0eab27efb948a6c7d1d08fa1cbf0f3ec46957239c87d8874a5426709510e899ca0f0f0a341d56146ab2c2fb14a50cbd0794a441ac35a1c22eb2a59dd5621caca3a7b0d70750bce5a22651aaca39394a451d050e2256efb1461a50e0fb43a451da0843d4743c4e52a18ab44aa8772ddf6247554346b0ee5bbecb34692d146b70f6af5090720f5529685acc172599f8d18a84d9e4dafb1f659a0e21f07969374bc51a1f4f12587d662aa1438358f2578ee43c91439ec43a8c5790f2450e25b474fc1d5711)))
(br 91
(br 144
(k 5 8 0x972944b89764ab452841c54a5a18932263baae3ed11fe5792e2ae2aa10ff568a38a59dc3deab3)
(k 8 14 0x47447d469111f52d2e117133cc3c569125192650566fb12b4ed1d14657c4e8227a86cfc2565b0745522ab051bd67e21eab839664ae2aa1107489397a825313a2a3b415692d20f1d15e1d4a2a4deb29508ff0b658bd566c90af5bc55c7e823ec55d063a113649f687a1c29443a25f687a8e5215e23ec97aca4879931d9c8b91e455a523ec9ca82ab8e81ed22ab24c7a95e52a0e769510f9d91f42d0f7aa1c43cfb459561f6579b49149c4c898536731f42dea4fe3aa396820e270f23e518f28e9472831f89aac7f8a32ae26a123a028a2e8f2989bee2ad11124a883688508834acb4558b14195a50d155e4b441d4228eaa9d55652e1e7d8932acfb3c8aaa7f2d51d15722555527b0f276fb0b0cb52a42d46ab8e81674733bec28c9149cb62711))
(k 7 11 0x9757c44558ff4bc844690f3cc43cf3439269712a43d454387f89aae822bc932acf31e687a1d4210ea112d3faac4b9573920e4b90725d571d07b9694641c9ecb50f0f88ae4968952ae3a28a9b08750abc21e8af59489b10ead3d67221c62abc1ed5e2d2ff43ab406a5d2b6929289786a6e42c9)))
(br 144
(k 8 14 0x10f25c4a4a79e5972324e46835d7d2e53435c8d7e9911662936454b3c8d9622b4319ccb09b4bbcd7eb10ab19ca3286f35f893a6e5992f695343fe6f1526e274799e693236586924e28c919eccba38cb9bca4918f3528ad3d4f67961856c3c970f665956a5137155ba8412232cb24caac878cb48a848595665afd4a30c8328e9b96eab21e28ecb9ba84bf8a8998c52866e3fe3eb74b82acd63db0c273373e94712e6b0fa2acb257b382bd1d3750b2e46d114b7fa4e51c99bfc5089d20ceca3a87455b8344fa9d285864dd4953c4ed27a4933869273fe3f4d4b853d4565d8432c7ba7c043d9e657c688d13e89d56d9c3cb146893aa165d243d8cb3691b585230d918c50ca80a643e98a80a1566c9)
(br 138
(k 7 10 0x2fcb7296c33cc941fca33cd2543110da3091d43cf31e54244d220bf48d37a2a1e7926e9188ae444d1623d8627294d2d0b418b72c52e21c990a3246ad1471d3cd2444d6e44d87295085c85cce4f34516ea323ab128251e531355885c3d7ed1)
(br 150
(k 8 11 0xf52543da84254cb4b947838f591a442cccb26e824887ad047aa4572226916294927e2dd078991394bd49d10789a4542c90c348883d1d0f15583ac2919485292ebf186658d63fc1c3d94a1fe0f253c92341cb0a4683a45731127242e1e10b5fa26f5648ab30c43e52bf2265f8f6c94e90b2ac28e7715d57231965ba5c4392655855c8d47a48ab24e830723a31506878b9649ecf21ec92a3e3daad2323e972764387924683ae5563d5934114a32d2e1573d91865d651383ca522d1)
(k 8 12 0x9b8bf1e6474924687ca5431107b5097f0110120e91c44f2186a114220f552cafe52d123a1ed23246d19488fa7e7b80b242e63a0a52c9250b307aca844de0e4f646b98890f083b2d5641cd187d6421d2e83ae60220eb914689b446286d41d7268c3c2ac5592ed19ec8e5249462996899367a91368ca592911624fd7227e916886198b01202b10f59fae41569123a790f2c39fb44b387830d23012c451e7ab39275586b4bae428c25d969155b46461ea62972913445c96647da28718a26cc592a1a68ac59339))))))
(k 8 13 0x58946fb121466167d94b1d2bc90a32465217cc4c15e20288a5d155ca4e16126126a185c65e629a3ce5aa10a350be5011728ec45f6bf1324654213b49c65016490b25a7ca0288bed4a20299216a110b909134861a44c89c863280b255e45c52e22fb232f32224469e0db11acc2c4b5417c94b4f62247c9ec6e028ccec8d888a7df6798809bc80896d66228785a8c15ef9a092d8cc4d72b3064c84f920e7c95711568f9868ad2228912159b2443946889264451622d66a98c8f925b19043c4c8fcad274120e2b8fb28a1b6b30b43c45724844442fe172daaa1af90ab94b4bb88a5a6a8242c8bac8f317f2b0a3a3bec2a6b30b9692b2b30b90c65421e420e795590f110fb22d0e93045c9df2919274ae8a42d2390a8408750be4b385abe02c3)))))))
(br 101
(br 123
(br 124
(br 100
(k 7 11 0xad30c1fe6d4a9314348695f2626f89b4522bb22a84843bfd2d18a848c57fc0c7f8c517f2d2075f619154b572638f91f3fc21d8af118611631b145098afd43d7c8a836a54a1909e2bf89a8c16ef189889cc55a44ca0c7c46a17315c85ca12812829a9729186ad4968ad16e4f5fab91fa78a12c526a22f334edfad18f9150a19ec8462883a1542245a33589885b4448ad426a9168c5448c261aaf)
(br 120
(k 8 13 0xff15e14f48c0d864dd2b0ada1c5456973578c55dc6dff250a12b4c54555e40d9a16f3127631e865bab4276a34495ac58484a9a25bce52b2a65a9461473b63ab5ff1f12b9986d2ec5ba44b531ec62b4c58488fcf4558b1a456e5dcc59a26a62a1ca9c6c558c52856f0325b0b578928d157a445aab5870710b3155e216af2dd2221650ad6560f248a8e6f216bf0874ae9208d26dfe2acff3f97e771365ba2e62b52163d90e4866e4867a2de52af56892a5298b443fd1a4d9218594b5ba549486f2fe8608737bfcbf98ab44388740b157713)
(br 90
(k 8 11 0x21257dfb1f14b89d1c7ea123365a47d13226ffa5cac88913a38968ff44e973195a844c63e42c5fb0c8aa5298c4e8e2173110e23cbf98c4d7623e50d2d2d21246d049692f3fe973195ae44b9294252181a2a22250c4d1f23e89cc696ad091848912b45f9ff2ba88adae82e4ffa8a462a1727522a26ec69112ea8cac109979fe834887fa3572bba0863a6c30d3616f1330d2241d1c57a1212329989317f891205862633589ab45f9febb09b84a3e1729b5f935173517fcae970d)
(k 8 13 0x8fcf45dcc495a3eb91315db441e44965a611d48aab422d0318e8a4d50b8a8ff51dfa4965a9157a8426f034555e86909334fd8f866cc48f8282c58494b1f63a249e8af31e4a4f49b86a4672212792069156816f415cc7e56ab10685a2645c8ac2d135198e44d9a514fd2ae7e9029510952d2d44cc44986d5b93155ae6560f3095690d24a86c5cad33492a1a98a5a991317e92d4cb444c5fe49892a56ffa08ff45ca189328e630b96ae576bf))))
(br 104
(br 120
(k 8 10 0x569773129b0306397e2e6872fd772b98c2c5b8ff1fd3a2ecc9242ad0d63ea455e4484d8fead136bf0bf64a8c798a72ddfe1f422d329b5faee631316e2ee2614e5fa75863246196f2510e24586254a15bca55f0717e0f691578590fa795d8b715e5b98d474ad4214344d22af12f4d895c4e1644dfebb4c8a309161a9cb72da5b53247d22af64893a1c3fd32c71867f92b9784ba4c4da4e871f6b79d93c49d3b5793149e5e26f137fa2d5b15)
(br 100
(k 8 12 0x98a0e2e62a263214aac4236427e95f1ea869b489c549741d22a7047bd65a44dfa2430d4b83b9ea61a148684bcfb36aee2e85a466244c458c64ec7dc5d0b36ae42fcc6c38aa8c0ad8fa1c49afe262173110f157f84b831a173145546bf11326a8fc550731a9d869d1212dc48bf6263f45b8b790c352e40c8ba07392769694349e97491234107926672a089dce5292769ad05230d10a26494a44f640d0e49ca0bf4b745c4e2a09396f4148c5450922245eb2d08db0d3ba0bf60eaf)
(k 8 13 0xb911f48abc2be0e45dea2e662bb1e621c97569861fb070fe4588b56861ca52315578a330cb720eaf96a8486a2a83a163d54b8b8c71869d3a858bfc90a2aa510b45d3641d1545d0b529217fa765620e9309b589272bc9b4c89924d73151315cbf4485ea4d9721e4b97fd04263174d83cac55e4c485abc4c616f54c836c5c7e8f24c4db0b5ccb57609b98ac4b912152b1c3f6629083e93652c4e529d79afc42d72638c34e8b730c8b91733ae67210e4bae444add2228a3d92f2927413c8b3f98f1556849a5c5f17e8ac4c588974890b4ebd422e974885f86d47c2e2a12f177eae576fb)))
(br 99
(k 8 12 0x18a988c543479cc66e0b78fcc49ca06f50f357e6f0d48881ab49d9e68193b50d0314a26cb72c8ab1eca538d05230d5a9072b42565b312764c5e70d5fc24a08af3d8912251f2be2220ec54c49bc344c50762c7e124ac66a0c9114a88a6214a7184c356a455313d4a523a45d4a7ac442b4bb3ce6245dea1e67f86c257e2dcab3d4cd27647d0e29e98ce62ea57dac40ff2ac55b16131f1ff25448991438f9f6ad8a879844adc57956f366c948aa4a9485bc7e12ad055c7e12c58384d89b4c8892429956c550b13b56a57092c642e562acad79c1e62f1)
(br 129
(br 131
(k 8 12 0x115142cd095969f6911863bad43d65a2e62a2ad0d5a893ad49594b2415a9d244cd2fcaf558969e4a2a742acfecd2d4439694aa45420db1515691156cd2d5731118a2831f19a7f2bd562dcc317286bcd7e1868fae4489624d6962de830d5a8b93d49ac344bb143147d4893a4aadd930910915651d6ecd222ad1e694a22a1a48a125f1115a2b493a85161565bb352b299e848b251126b0962866aecab17624f6348adc2449d56b0c618ab2ecbf668a2cbd2757bce4af1)
(k 8 12 0x1566196f3d8ebc48e848c752764894ad5721e76749d37102488ad64cbe130d0b748941264918490921a3169e9164bd410e5bbec92afe2225a5fbd4a0c36121eb210cd1429192a1b1112d7a85d9234186c26d2a52825a97e23ead137488b15f8bb2c42b4f64ba456b0d091558b15fbd61216f21212ad3142455e49c38c252f0d0af28e5a1565b95f2916f0d48848abc86a5e12f564816f295692162c4c568a316ecd44c95e34d0af2fd92569722e5f63ccfb186bf929133fc2b65e958ad6497f098687d97eb10ff5f8b58492b2fd930d28247c97a830d84845e9efb88ae4db15))
(br 134
(br 90
(k 8 14 0x475312c6931109321e0e22e31da44acffa5d4662b907faec8f17256da66225e42c909797e6345ca0cae861ed070e2979a91d2b4a6b251717e632a32b93c2493848c9e6e1228e8a5a464ea18888112b2c88726d5a79cdc439c443936b10e230cff9ba461229493c1c959e62fe821c6a21fcaf48c542ed1a2ed362464e28693aed2bae8acadb474ae2a1fc8f14761afcffa8cc4a0861c1ea3110f3a889125731107488ff38d46961229ba0c2572424ff49c24f0938972226ff17d5b312564855b150c338a5d928b11d2ec52a632158824dfe5889330cff48c9c970ff30cbb25d234122e1fe9193a3a1372f14aff95d2e125744ae132712661a5cb492ba8a13411565da0e20c5faed4a24e9330d2f4b5c8579ff272965d87b17e4f3124f0721628e4e61a5d9277)
(k 7 11 0x12eb91625cbec06194afd73150bf5891522b3750c84264b12455e3cca3102bb26217731408bba0ae479976b15fc243d55e1fe630da8f0dabb9884794ec52e4950c33cd5e774b83b8da5dcc43cc6d5792b176579dd229790815e915d9ec0f331d2d224bd7707071938951463ba458a5ba5e1209150abd2b2b44c51a5895a2c57250afe2ac9))
(br 139
(k 8 12 0x4547ea2b1114a2e4ad8f9eb0908915b1f84ad4444558bb5fcc56225c176bf4acc4c50975dbd61204bbf502899eb09227111765a88742d4617ebb89cc5732d1464b8212b97ea5d0228a244c51f45197e422fe12244bb96cc6261462ed23310a34bc25eac90b524448a545f85f9b59a23c8125a954896b315c8cd112a48b798a72b112e5d96a21d46b988939173150da5193a1025f1ea6d45522244b95acc592fb)
(k 8 14 0x5f84b47ec4d0b5fcc59ab912d4892d4eb242831f558a4cb54113b42e5b315f90b2ec5dc1c9764c247f897848296917f95d49c9b5fc4e621228499b1f1094c536252ab66afe0ef12125f913648b128451976bf05fa8c5faee26c90bb7f82fd769914e18d7e5bb2626f198824542af2ed4a3d52e454ff2642fe2aa11434ac09956abe4ef38abc44c51550814379abd421bd3756c5456a56798a1348bb1fead4ccc5e20b756c542ddff31648568c33fd43150509a5e23fd3206d17d3ac30c65b9767d64cc57f130995fbd51721)))))))
(br 129
(br 99
(br 120
(k 8 12 0x23aad2ccfb12e1353e8b52c51e62c264612309109a08999a8cd11eafa4c8e4f0119a244cd1331d97a4e2cc7cc85ff2515e26e56add0b8489b15a68868a663aaf2922c4d12b67249532ff0b18087b26d5a28cb162c24559299292980b3646344c512192ab4cd09f519392fc948c643cbc4497f5556c25f31f068ade5a091218d72f0ff2347c2c4bf4dcfe8f89f35c9d5e0bf4c8b758c042dd625f9495365ead1224f8b72ad2a2449558b16122dd292acf31294a89f4487d2acaf2ed332529a4d92948c059b07)
(br 104
(k 8 13 0x17659bfc9391f22e5996ef596a5c2829d1232d8f81ac7d47d3aa50fe23f412aa8fcb6b248e4291938911fc9c88ba0e79244f996a434f7a8a5091ce4b241cf29d246838f29509d8ea64247394a4f9a5907ac91548ca590a4e9157aac25a915b81fd565b87f14ab7aca464e46d1d49cb714f96c5deafb0f55595e2bd321129510157a656225a854554a4044054b27246838ab4d90b1129b52c74948ab83bd415192c8d15a4bfd3abf)
(br 88
(k 7 10 0x2b4c519a8a9662957f250a55f8912956b0d0b25b98a59bd491a0e3ed0e4962e24e9120eaf335571124e669fa3364614b2114afd5f82473952c9c93b35f611f2711eaf33466c1c5791e47c47d7cfb5ba956b0118a3d4c524848cf3373d457e1a62c1ea2166f56685bc1d2308f328a538c356a49c93c1c93a470121645d0b9384fc9e0ef51233fc357f09)
(k 8 13 0x5fa4648d615555a6285fab4c58384be43372a2524a48ff3790c8e1a3d50d21a8fab47aadc9b8f526e91c3642ab07b25ca6a47210529de832f86ad523091098fa0e484ad14a9089f51c249099aab918acc9c5596ecd7d9090ee2dcca424e2a525e4364266c8c2de5e66c1d6a07ea94f224f414ea12ab1274882dcf327528b766bec127a4bf54a23e7e88793a16a566885a945054acd84afc2fd4a14abf8e82cd0e91cbc43afe124a40ab27b1a1349123b4a6d9ab544853e424d45ad244be9295a9f21849272cea7a3f0951c8cfb0a8c9d4a242655791f20f3349c1955e4dc8e12bf4cc042456a2d4bf41e1241cfb62891314488ad5fbfe4a09197ad45aafc5f818c7b4da256a2d48faad22cd8088b95abf25a8499a891172421ad9b37559177da45eaf9))))
(br 87
(br 131
(br 120
(k 8 12 0x47cf2ad2c48f8f918b29a3a84991013453223499568b75098a4924e4bd2949c8fcd60250ad48f9474bc2ca5a97aeca2c7d6e1767d1ad1f2866a1024a9d492a5a9ad341ad164aca4516468fbcd8a4f52f25e6b1571f93a4450a4a4a60228f294bd2d89897ab497a6b0126ac5848559e7234a46895b4118a2649b9e55a54c94d1d23509ec8fa5e48ca3a5f13a692f48e6e43a468a10e5fcbc554c9a9aad233ce4e7f1358da4e4d63e47e52334948a17ccf646fd)
(br 100
(k 7 12 0xfe36c04ad284d10c55c8c57a91d2e468941344f2f53f84c91af5314da24ed11f268a84c548cb40dab92468268c545b98a54d4b4dc4f8a5964ad4e9332f3f89ac04b116e629b44e93e4da06662963ce5e7d21a1ac824d4faf5135a98a0add35a5aa2b921a5466a36b1523091225895a1e65590f415c893d053580ad4809a21a341588475274e942d15f93526e93a67414b626fd)
(br 90
(k 6 9 0x489630902deaa918482deab097cab42de22514b73f5f2a119a4391d2455679ae44d69e49e924d4b729ea4c9c948b2fda084bcb291264939fa5ba86aa4d69701)
(k 8 15 0x19b111227e91166be42e59b0103cae4d1a289109548b1612404d17e89512ac50b78f98ab90955bb465a970f94050a2dcc53c99a10e8bc4501247292481a3555b98a7945494ab29d202cd99888a5268d445168e3e53e8e9e72d1a31509f88a02cd3f894b4410e5988a026887f4d5f345454164628635ba562204a98652b710f276887f4d5f32d488d13e4948d15562f371f240653237ea848093709530d048e9150facda3c45015c83c92b111417ec0444dfaf950821a794d98b4709d8e8c579c24669fa3f68301588a2a973521b11137090998089b2de12137589f50d10f1f5c9b4284f2438fd35be4889f25561295488948a196d1c51430cb522b708748c9c96a3afd68aac5c9422edf249d0268880a3479a6e664048d1625c9f22ab0980cd480c9cda133090a18095a871a2ab212f33f90110e2555661b45fabf))))
(br 143
(br 124
(k 8 14 0x314a12e478abe9195c96c5c4051a24485ad4fd5ca1c19a95315025c8952e5221e45ba16910a54f9133fd6348c8427cf23fd1358d22fd5089528ea1245e33d1562acce1425cd04192915c89f5099c4894280c5c973a8a13244f992f16288d1e280a64469015aae45aa849088d2162651b24ae9b1722e4a1648cd48602bf07fcde4284884c8d2245c970c6872dd6a1213c922b709190bfca08a39cc25e2ad1e23c52d859153c437956324f130a456e1232d4e5fad1)
(k 8 14 0x62c245fc048596ed10b712ebf808b11365fc345fc04ad848fd4850924f4f28e5ba6ca594b90ab44855a9764848a944c93a7e94a10e1856e7b48aacbf12d4856e405397ea5c908a12456e7e8fd4bb25a34d0975c942284849fa13250d7c50abf85909944b88725d6aad648f312950a1c2850e4c88725de66508d4b90ead78878c2c50992fd68acc2b49b17256ade122c4912fc4890d49642a11365f93526cbfa0ae44de4218682ad6481fc919bbfca3aac558ff64a1d170f22ad72032ae6829164adc9cbf5a315202689923c5013251a4e6161a3394a5fa0ca4db249c9294e56a7ec0432bc44e5fad12b84e5625fb24a2a16325fad128af10b9192574095a858b162c266e4a4146c97eb45011395c95a808b162c262e0a12e502689093c52a9b139809e284c2c80a1278b1478a024053968bf52f23))
(br 147
(k 8 13 0xad284f1226c91423264a868912c5eaab0a143868bc4d621d7e14184ae4c9404d10d19ea4468c85ea2d42fd2faaa92a6b245aa12446421ad2285cde1a9710d4056a435014b84aa44a1122d1558434f548c24b11114f95aa109155b466e18ca12c4d10aba0c057ea50f24bd466687928cee6897e1ec1ee422aa6597dcc1ee423466767a4951484978f7492423d9233519a2345f8ee7f55d069e3f4b5244345225a9fb63122689330b07b272913e943219e9093242834f52612b114fa0a926687928e73010ab968ab9cb445253dafaa6a7846906ce2c58b217a858d25290829929ac92424b97e535930927a1ad2e51c88d554d2033d0f7493bad61b23)
(br 139
(k 8 13 0x4445c842e9e917c945475a2ab056c44d13e68a28b293e52226ef93ce42a1222455a2456422b4a2a42bb7cafc4e8a1344509a2a38a93722b45909150d6f948b245097e17e56a8622849a23f4b52122848d31642c9598909faa115ab52fc90b25f31312248e4212e8596f2d485a226d0b2e491ac43152e9184896a04d108d4cc845591a917c8f92445889b314973e5230964bd47c96628b2f29b330f34b9f34b5f8a5a5e2de676726b4f28631696424b597accf96488d26b2113659d8b092427e8b53f5219ad3e4701)
(k 8 11 0x1a3231a30b0fe3c4a16191585ab41fc8d61a1645486c25213f646c90f94687c94aad0aec99b888a16f91a286c550e1761b4ae8112180a3453e030b4b887484d10c98e8c9246130d3d44b521122d1509015aa943261a13794a848683aa4542c968c54648c980891325ea20256ad42b4d148bc4c989be56f2f064cbd6e2ccf948ece2fc48cf996b25ea212242c95985bd062b2f48e1a296a3c842cca3c568290b244b54759bc4a3a4a9a8c92fcf197be6264b523050922c98682447f97b25a3151923e4b3b09398685fbe5eb211921925fc55f27893922a9915a5f89150be4284c57c966c990c966eff)))))
(br 95
(br 102
(k 8 13 0x1fea30720ef523a1fa839e53ea109f8989f928992245596e40a54618fd4f9e6a183bc41564fc9c3c92733a9412999b0d1622c7f40c1d42216870b2b713e5dd0e5bc7ca4a524e9164ce1247c45a1333abc5c4f90291c9c5293a5248150c1d13011114062e4064e10155c9c84cdcce425118a8a8c244fc45012844f8a18089f84a060eb914a4f92b2ecc31465da052a13e22f215da65ea25a84c7c2a9032b0818b89b43aec40a7d7222ea522e2c6a594a24a09179eae602f9)
(br 90
(k 8 12 0x8345bc421c974091625c8b8e9e6a1061c1de222cff10e45b0df210e8920458483d550e9984ab429511588871fe91c844dac6130d0994588b7c90706d83c753622e5bc4c142794396f275287910b2ded248e3e5a64e892829abe440923253331ad17076185064e5ba944d92961c8c4398649cda10f2740c1e13011358091110e93a4683c04f2103112aaf996880c5c3e511569115d8f941e02404bb8b9fe8721a8390780b0d1626c38a5c889493894180a945153580a643e5323e54610f2742d4a29ea4aab0b4ba0612b9)
(k 8 14 0x3247cc5c688c98bbec0f925e5ac968c7c91822d1252ae62e2964f0106d3f53324a94a027f89a121fa3fc4c7e9292ab2756666c316e368f315ab73fc260e3fc85a132725e8fbe54647423e87568f342cb780c2420f3342d42c34bbc455d4a424344dab91724255af91f24b57284a950e1929b21b0910d84ae52e1925ca7c2e50142480a570b439092e53ea5090a12f52e53f23938b9172a512e426462742752e52c26ab01101484da4b4a1c254a1726489d4b5a367212236434f4b8a7cb5f2f52aa287093f5f3130a52e65a8a8a525a45ae5fafb8b8929fad11ea86c850904cb464a86c5422e9ba4a12a512d8b92b43be5fe55c8aa5aa2a4e436122ab3355e2e870d64d927248f92a3013c4da7ea7c4693e4d50e424fe1fc84c8c59e13334dbce0ebb)))
(br 91
(br 102
(k 7 10 0x3e420248c1cfe41c48be63eb911f23ef980ad40ff075c83ba94b31164ea26022ed0122e9793d8fa45f2fb04a4b30780889a3ef928e57d29aa93d2ab2948c1d2a47d291f241c8eacd2b3d06d255228e81fd332c8db4d4fc949793a534b34fc0512f1)
(k 8 14 0x109978559fc3fcbc92bfe26892cc094a56aa919389993c489fe2647c80852cb355569fe13070c34765e1a32f8081fd232712a97c260e3449547426c914ac263e971a224ea5226f934449d2f52a0eb17d806f48ab626f911b7ca26ff2be4be13077887ca269f0f54bc9c51c31d7d3f0704aa750e434c53452241c83a0286a5d372f2568a848a6c55636957cbfd92bb089a2de241d1f20e44bc423a84c1c8b97884a2a8b89a42c923e7f8892129189be55a3fc3fc4d422b4839dca120e46c8b52a12b107fc55074d92ec98688b83bda65e8fa942c430e8aa4cbcb307047a2c7d9567f89be602b5))
(br 127
(k 7 10 0xb9669175dbe44eb4427d9aa110e2ce2624e991eb1724e8a8aaa6df2256afa34fd59a1d76c9146669622e5f245521424484555471f5690923f354b572f94382ce72a0b2450562534b343c261ab50929324947b79ac646494b57c89d176511a24abcc4aa6566314569665dc942755a59c7d3e24aad1a25a85da17214955af90fd4b626224b511256a8e3e15aa3236bb26e7f92acd0ef1)
(k 8 14 0xc9193010b3404897d91f44c9ac0592b90b93e69e13da7c047ca1253e42f5918849724dc04849f3130b325e12f5648a7ae511172528a525d23012267abe5f6bb2024057224b11405424450940492c54b30915ca02f955b342e464c246492d5c886b26128797847d4f5ca4e84a1c26a45a1d722e4c940586445019389b49e132f5a8f31e6ad0958faac4f69e97b0c2ad2a2d443ab65f09788598fd1fd5713101559662aa439fd5b0915ac30b32b448b1612284c561a5c5c8f9123091fa84a5ab94b83cae45cbe5f61238098b09789151eb2d47445e461727ad4525afac4afc4c969e222ab9a892325e132f64aec80a220da7eac4889f2912127ca0242459c8d2d5c9fd565a5490f221cab3fc4542244a10f24c8bca3f253f5124f60224ea8a6a7f3f542b11553f48744cfeb313d40525afa46bb78b353f07))))))
(br 127
(br 99
(br 120
(br 76
(k 8 12 0x48e8b1f4548fa571d4842b50e519091f4ad5f85dcb48fc252b3105522caf2d96617f4d2ce0e2c4bf3e62a90c943ee2a3c91d4a92547e4229caf5fb448ea3e85851c76969382b4f31f9c898c8cb3908b328a9ca631f0bf9ac9c575620fa6326d472384c042cd2a1767c96e5e2cc8495e348ab53069238b32acd5620d33b4ac20e771f3ec58d063e55b4312b84a5b315f8af05957947459a496a9a9a954968bf09395a1d173113e4c55a4c576f9a59612cc6925b31908424715a9628327c389237daed9b19)
(k 8 13 0x5b8bb91919598388f359d2519839230693a9e6a7262b720eaf68a542554e12b1957841d2aaf1f2a33c84be0e91c252227c51acd12c509b5f87986766936898c893212910a9a6d7e66a2602b5091c2c3d8bb91a4498a4659b46722548ea06324bc98a044962a90a45f228c9524ebf055928b78ea336344837a8c47df210e6f20d132f1f224e7321d12bf8491942484a334d028e173980a428ca13232928c94d84c1c21c18d47398fa4a8ca42f93cab483896d0c4acad6615a9515a6f918ad212c5212598838383f4d2831ecbb91a5462a8c8c9664662a494c51771983a4e764651f4ac92a3315439492027da0e7f3f448e12c51662ce9290c65e6b1))
(br 95
(k 8 13 0x112439e6a5286a9889246529665654e6251c54ea3314abf49289348d0ba49234c82b4952757731126919e6a58cc8418d3a48d1914a9890d4c6469990c044c89d9889910db19e7195291926286a64869e43ea629d91821c9f4ea2421c834ec640fa2a936bb51ed22ec838ca662a47d2b13b311239589527663197eb4442d5a4056a15b19247014c85d95a9914ad18a85acc4d17ebe42b4399419394166c051224f4924f5515b1f0959690b49eab3105da4f2191c34077a4c9e47011e64d6469588fa0431906ad9d82a95a7106393a068627cad3cca7869184a39daee63194c943232f3079cbc98c8c56ced438cda44ece677091bf50b9892324679d0441917431773b8c9844ad3b49843ab6862649f91c9d6309)
(br 125
(k 6 10 0x5254a29ca3275130117666899a984498caea8cb1112cd808b16886310a15a8d48a8c4e602cd7cc6c20d3249d0e3cd4a19a990a386a45f20998d9164eac5a315)
(k 8 15 0x24a7e9e47ea8d21334929fa0f30d90b447ea4266862c84fd13190a65764555a14efd09d9894a2149d59c85a23e42ecb390851954ad09b9192128e76bb336129909d8a8b312a5693b3190b44276622cd9a50d3b4c5551cc5bce42767321cc24eaec35b36121324eb462a54c4ee1298c84918699d90f630953493143d2ccd7eac5071914b485077c856be448906b19889094112791c85230909da63234ca12b18695114a2b66259a4e15138cc4b35dc8438b344c921205761314cc855af908b918894985294e8b2644ae76932c97621c9d22a4c6429941893cac3888f55435e6b18c919272890a5459361f339319264c50e2cd533e65e22eaec8c43a4d620ee24d1259ce59b1b089205e6439324d53910e79d04938715dc8d62103391134166c249a88ca94f9a589ca6286a4486a62b10f29991c8602b5))))
(br 93
(br 120
(br 89
(k 7 12 0x55c9f23289abc4c8c90d191a34994fc1c28ccd4ad130a3334c71b226f346890a36c94a91b0da950faa34ca9c2be32969254c52d8984b6263e535484b52429aa36335f24a8ca0e760ad92a635f2aea7c6492a624c53b8cbe414646d7e33358da5687)
(br 124
(k 8 13 0x44d0ed12563a93e15f073189f43b14b50a721c98c4da2912465b85f95caf0f6a714b46e2616e469f3a88385799a48d8d4f230912be0e54d6e3ed4f1b31841cc6af9d895a771942d1b131a5a371343a543f88dcc5094087f48443a8cf229c85a1c49446cc6364c6267dadd22ad146242af898fb14628eaf19242ab931a5a3713438af4248ca4a959f698c6d4e0f631a9c31abc8c87191a7c3ed2613d0689a1e0e99)
(k 8 12 0x3254e7d203670ad2276743887324bf5396f310b729cbf89a36226a79587e8c93cc9990a9e46244fd83a5407b89a46c9629318c883bcd1b0a741de6335074cc8e6a10e4ccc43a8cd4cc8c36922629fb0795a7c8992b09dd5d3b1942c29e9651c7ed2c4f90f574ec4c44d4f1b9889523c4aa7c244d62452aa79189b2dc9895a4c533190795689327ca5a1d3a46443ceca9cc5331315a4cbee2a2cf254bc2647ea76cf314ac4e84f95e43d2cbf4ccd60ed1)))
(br 132
(k 7 12 0x2dc8c90748e0298a424c45391f17408b97c8991194ad0eb9599414ad3b49c53c8c4aece93a0e5b94f4b86ad41372140848d3f213d92b598b312a59c5c98967218c92d4c44f92b2b1724abe60e4ac98a832316f3b051d36472716e4ae4e2d491538b524e9183d2e1ac902049991a770d4ad4e48c52c0495a6b0d8b8f9102b50b925646fd83848d164fc0418c9f91cc483a632b0c69586391c364ebf)
(br 126
(k 8 11 0x5a895a7c8b5fae441c2268798ad498afd72f91074f94e262f92562548d98ae57ed1246599213e42ce42d1898d183b243cd3e23c9f8b9662dd2b45ca3a62bf4a82fe4f2b18a2051e10637cb55759c5d7208f40a0f1720e45e469f13e8390e2354eb364857851c8d2146d4e296832d50e810b35851a11f1721d0241c8798ae5f211e9d1622bc8f4a93a8312a4ad3a10ea8a549d98afc3489d9888f27cb35ca35a319)
(k 8 12 0x51a549f2cc4f966b104f673238b87dc5cb38dc048cc842fcb580848d1a997a88729e3240480ad4aa9665ac649aa325396efb8dbe44357e43416d212ca7c20d0eb38c84fa4443966b50b545afc469574d56622c579b44bcdb070f22fc8746d5c58c9e1b195c890a7c2c5722c5218cacc5ca6248c35922e4968919a95afb12325123388fb48d230d0aba8e999092111a545735738c65f216f211493ca3224a790aa98c653a4c5272ae93c8c2aa63194c88c8874d9b572bf16249c89c8c4c4b936c653242ca9c644392347c9d3a2273124f0d48b2491a3613e41d0f35a59230f29393beda315))))
(br 87
(br 120
(br 124
(k 7 12 0x29ee71b06327d4615c6327e461d4991ecb71223159226ea4c25215698ea64f4d111a42d0ead59c7c96a96928c91fb639193533637070a152d0630cb348d3e2655b1918a8c848b44468fa48ab62a18ac9122ad90862c844de8f19a58aacec6289528e8d2464a68d063713)
(k 8 13 0x799ec4c87f79c1c49e028c92546492a329f8a92323ef32020af3729d428b3dc8418d3a4a9570ee45c85321d44fa74912428997e93a6418d921f55a32532518a94b42c8aceca9c7c464a74de432316e8c82866f714ed231434d0ae3ba66af133d848b2493a6493d242fe4f25095286924ccd44a9fb1983b4456a124f47741c5164a1264284ab69252434c8632227450fd83b34799a4668873ceae18d3d9a88327c6990c654228d132b48098a2355b2164848e02a34f456a02495019aa162b4698cc853213d48632a12429d08c8b75735a264650b90a65a2b3))
(br 132
(k 8 12 0x45cdab128c79c842ce3e41d7211fa59631715b218c82053591c5cb38081d4f38c8773fa042468151ab44895a518b1a18a3484b191c9c22c77489620ca568ee7f02ca94ee5698d034b86ad4568f33e60e0a5569e7178c84c9631d09398d02264c2ad063a58a79dbce1a133230818ca6a93c5c9d89b49e470d80afc4096614b62cb60e2063228b3b8084ee4659c042648559c6642314ad23696c1df250c51cec9da8226cc5ae9418ac8c2460e7c87924299244f6464b7314db4b0c651a865554d91c9e1ac9)
(k 8 11 0x46d42b31431704f53991c9e2f010b55889f12791c0453523085a6a7ab3808b31ec8d4fc65432111390a32242997a846c6d720b946c6e02f918a45c59a2a8f98b216489ea049125a90a2aa109ea865b071424f51564c4df224f493e48eafc9e93d9c8b390a0e29255c91a0c5626c96889da6ea1035b343cd4b27509231394f6472758c5c09266a7c8aa4ef3508b364c844092322b3b0c99dc6d42f90855891320cbf4e92a1a51d50b4632fd)))
(br 81
(k 8 12 0x1722cc8156be42971f8b88729d6719044a9d1f8b95759c0410f1f8b94e0ee75324adab91529453c8e4f0d0b123309157848fb2fc4093f2393c062e40458c644051991841c6566a1908fb1131917e7aa028cc850916a3d51a27e331b7cb342fe1213eb9425212cd921923245c942b543850c5d7f4b7c85fa36f91f2c98982cd93210b1528c927e461924fc8e4f1717247d0e45d7e29e36f98cbf443932132bf17c4fc5426262b250120256c649953c8e4213164a9c9aa1c3b89f2b4c943d5d6627c5697e6723615b19ab9dc8d9428c862b256622613e798fd2c18e970924a8ca623168f1b56a1c314ea488c5648449227722ca9a866356a9df2f1)
(k 8 13 0xbf1623f57f2b24a27e028c8bf1325954d64ab66321043c843262a3ce0e7f568c323a539cd7ed1058a7e560c35396f3190861a9da244c2654e5bc85671b05695580c254e2965fa9c538a5499dc56a0e1e4b13b9fe1a14258c65011625f844ac4bf80c2414b195082b50153c8e63210ad3c87150d0e588ad29d7f0d4582b56e53cc439891c05171711344889a4479568931fd421e313539430de2027741e967da4c22d420ce5087f56cc5e31343be440484ab4c91fa324ad78a2c6495a7f43ace36b524221216ac38ccac2c646849431f6a52722d67b2380c5c7896a2657e264919871950c85163e423301508b5232a10b2f13ed16b30a116a46542b1458b53c4b1090c0632a159848becf108980ad5f2a7202908f14a8f15985ac047da45f2b71722e4998c89a89990c65422844cac47cadcb378a7e36cd)))))
(br 131
(br 99
(br 120
(k 8 13 0x535251632d0f32de5e4fa2c202932029f589564a56e7909fb1a5a4cd53126b55fa6c558915b8559665bc7e7649de62ccb7b384f932bb2dcb50815268a5246ba6ab65e404919e69db149a9494064e4ad4527655a4735629f4938de0959daacb78f8831bcc5979cd6225f2b1265895656cec3ea32f35fc24254910833cab56e2ce161e4b125501918b1216950792058b3579abc4f9114a56e558b72ad662bd27798425565da6494a122ed32952aa9593e79a26622523ca542ecf3a88bbb195e4ad2a991625989127d6e899293b4bc4caec9f8c859ca48125e2674d4fac494a4602cd)
(br 132
(k 8 13 0xf63793e5ba5a970e6464c243522ab1322eca51767918b2d133194b88ca1a80a4c80a3286bcc48add6b2f097202b544827d2b0fef35596b310e28f89f2ee63194cb344e8e627d9a26a911065d9e71924679c0438c356a233151233ccfe4f89f1554c66a869fd224cd233cd5f272564b5195566624f1f2be76731354e84fa56799f532cd55ac4498466c69383ea1b275da4e764649b49c2b4bb9dac49a9364bd3b8ca4e99998f91324fa5c465314ca02cd16218c9b4caec404bb3d8cd1f53f279183ea650d1312bd3335039a044cc36a2434999dc65e6bf)
(k 7 10 0x48d5e7abe4515569196b011562be5a951179688ca02af245564056ab1119093cad1d52afda215f493447985f95b3b17ef352c6563151312957e7c88ca55a24048093e8b93b57c6562fd0559fa5d9064fc65624645f956799310bf2d5134991c9c58bf6024640deab2dd224fcc45aa33013f5f2cd)))
(br 120
(br 104
(k 7 11 0x971fc91a7c21d2ead2dc22d3e0918da66ab3f88b1f57e13148adca5931488fa9f12a3eafd771308b4f895917275f92f142bf4bb0c21e7621e4e4a52d8989908756c9c50ade8a16e3249f93a8b532cc858b727d0193c4cfe2fc96c4c89a842ee76957e91542d531fa93c8cc32167e96793c4d22af)
(br 124
(k 8 12 0x56a2c1fe271b131244b71168ca7e36cd2162dd2a8489f6184248b44ad44fadd9a07962c2450b0c2d4ea2dd224653ecd8da5c5165e4f97e0f2b727c4a6ae998bfa589f8da1c52d6e4fa46260fe4bd6ead12ac58482ccfe5f8872cd3e9566aec489454c89da168727c7f102fd2452a0b7928b58cd2c4d96f095687f3f545176569e49291346b258a1ed1b55d132d4fd14b4390b46d86496269102de8f254a6261fb6391d1542af)
(k 8 12 0x25d5658c9c55a364592f09089314bf4bb0c2fcb199889464a1142c38db343cc4dc8e1248cf366aec618c92eca58b11e592ab266463151f28abb123ab8aca86967f79abc5d92f127335095590956c7d2e15643c9c970f32ae66cd09899b33859fabb5f91342455b0c3f586cd1227e8b107d22562913f59a8b05697f27316126683891262aad869724666a1215791a6cfd31626bb4fcac26b0916a4fb0c1fb354fb363613b48e1266d2457d09438b166a7d7642d193f444d1a56b244a64655e323ce167ea841430b4ecacc6d4b439094a84f9e6a166cd55eb3)))
(br 102
(k 8 13 0xfd24679c9d1b0a11b63699c642e5020faab58c241724b612978f91111f4c573095f92d17214349266b993c447ea47010bb5f8fd4bc253f2b2325891113ebb2bd722565da52b914319257017e81e6474f39aa574b12340aed729784857850c653f358dacc508b98889dace0213e79ae45cc06120b18c92380bf48e9e680c255e2e448cbf80bf45f8b32fd6b095d82ee120f32ed730940a5c176b92844d93a50c057e8b176798a120602af222808ab25e123f6329f998235769f0af91ca44a6470109f559012bd6b098dc5c4fa56578af2dc9f998bf2d5761233d296166972bc9f91ae4918ab2d66617e4fc8d77310e24f95e999315dc65fa2d4a8896adc9f48bd45d93f1912e112c316aa70de8fadd225d82dabb91a353f312625a9338cc0636f9)
(br 126
(k 8 12 0x970b94257e8b2026482034b5ca12874bacc23e59ae52e8997ef917225da22e464b4425e3689a46f93f88cae46888bbed235ca3448cf9489a25ca5c2473521293cac4dc5d622049107d2469617248cb6af178984249119abf1343b253e4ac84c5cc910b9887d247314d53e25443a2e2eb9091cc572f904e9f6262543ea7d72d15faec2e61247d1348e0246421e7691ae48091340942c9598bb3242c58a2ed730905097713ab9132c4a199c6427b338c9292af354f647018b891919177233267a89a04912462c72316627c2e7a5fa26a17c92d4649b8bb91a3a2e65a47e32950b955848ece4eea7416489da662aeb3538cac44e9222444a92327558c9464a4a331549d431304b97645d5d63919532e6660eac32ac8793afda2af)
(br 132
(br 93
(k 7 11 0x5c92f918812552f27e662e4fe1e69522ec525e4a92f2553f2348a5c4b95e48c974f8b7077869f2af14b89a661ac7b0f66391a7d22162b325e9d8b3d36461672fa5c3491be4fec90b34382047143c342c6a59c50eb34b96e48cb914b97c34b33fad4958b512a4093f338b89b102550879d9e6919fc40ad61a226919fc40ad5f2bf)
(k 8 13 0x1191169b0b1869fc979632707f7c93315af9127979630d45adc799f28b87f5985c95af912243c3443acc7ca1b331232797a5c126ad3ccfe8b9f23e42057258c3516bf12724435a36b15591b127aa88562ccd924b862a5cb52021fd02c959864c047aa02b12e464a445392d4d6af19266538b1244c93e837a063e9b16247d222e4911929f12d555229599adc588856489ab2522c58b83f98b41264c90b94b97e1fd6a137334bc9dc9c4dd2d92810bf2acb58e8ab4f8aba669f6492f1033379ac446d3349c8eaaa79d2d56059aa9e74b5a9152b297c9c20c533ccf25053531d2d92918689f16aad05ba5d5a29659aaa4426d02082f5226b948b25f2af))
(k 6 10 0x5792f45d7eb92322fc79bed195c8244e222e6d5ccc5929f04651a9f2229707197ad57210eb964962b31728c84eabc4b93eb9296916489f7d85786344d0e9d15e9909936ae57ed1))))))
(br 121
(br 99
(k 8 15 0x25e85c3416b0d529ea49c86abe2a08f5a97ea52bdfb1911d336468c84a53944b35fa0b166bec27c7f3c89f1fd3a57aac475210be90c654a242a524444b3646b593c049385fa948ccbe1a09da154abf859fad104aabe327d86695f1d1222259a4855f2780848c9ccd2be16f124216a910c2b186825d7e58a94859625353578a1e323d51915e23c47c050d5a8872bd56b133412e92a7a864344bc648cac6a24059abf8b93542c435325450b58afc50d359188a94a4ba44b186ad49abc41cd161768aa1a21d662051eb51768aafc1c61a3990e974c86d18a39977491772111e2ed7e41cec5aa2d62264b52b4b11625692e8722aaf78c665e135484f2244b55888966c8c9894991bc44c4cd2c556f51e211e449e24bd265e29a91d245784494b4947ad457aad6290c664f09)
(br 87
(k 8 13 0x2330906314a4b9de130d04657210f01226a164acc8cc85fa22a4ba7c6684059a812aea1a496390acde31f212405e24941de47013d448e027a864c24f1568f14ad0c3d4234849e53f0191992405e27d47c0c991cf626928668f13353f2380848d4d4594afd8ca864327048d421724f5432393c059a16294ae449d93130b36495727b132864e6aaa789f0f25c992819ec9e470123a4852d8984ba0440ae4b112a29d022c4a75292ea193c65fa314569355c98b23192b304da1626e66815f88125cb364bd4648a75a92225d3662c342057e21cbf296b36483c97f3524e9c82b9e4bf9aa66fd08baba669b31647011924c96217653d0c8f14e479b5020c681116b1529570c92d50e4ad2d6652ca5a5f5b4bc661317)
(k 7 11 0x48455b45154e92ef108b9384650145c9e1210150ae4425729766868992fd2325a92352ca592a9764c243f57268a321a3673d52d10943c652e1a254572fd7da7d7717020d0e284e7171317ea1207ea7e671780b34689194253ef14b90908726e03210a72949784c344e92ed10b9046ae52ed17ea2a4544f90e12a40a1e66a512a40a969784c5d76bf)))
(br 99
(k 8 12 0xa38ba9e2b48596ed18a9634dc58adc28e3f0b788518a391c0480a16f116e565560bebb06b4fa3eab51b464e9122e2727cc5d3e29717a791927cb78f85fbe456a32b123e5193b475625fb462a5251723280ac5fa23cbf22e9f1468685f947497ec0418d3e2c44fa8cbf8ab464ea512209f2ee2ea36891958bd40b3494d51e2ee2e0f2838f8f58882ccb70f548aae9e8fc6df24942263e5fc2c16e4b47955a0c21d12678fc65e22dcab46c448919e672fd29e7ec5c2c49155a1617ea38b84c53947c5c4e522ab91c9e02cd)
(k 8 14 0x16248b44869f221c9f68afc09ad2d275cd3c93b453e53d1d17268c9d7f1705c8b980c9d7e28d6644cc347c6190e99859d72ab30c1f4795ca7c5caee4ebf688202b120313479015fc9c89859c4ca526a96ae53e13eb95fa36202bf23217da2246029f93a8c4b9662c54a404d19391919243acc8ca9626236295232ce5b4f16f96c4c8cc9c969272549745afd72bb8bbf45b8bf12e5d8a12c64f1912e8d977110bfa589728c48d625b8a75fa2e4e22422566b78dc062e17eb9089989ea4663e2ec97c0418c939784498e3e915bc6df2cd166335f208da5d22d123646c915d98646c48c7d9af95b8c31465d92e8f8988c38aa749793b442ed9a8fbe57ef1)))))))
(br 99
(br 125
(br 122
(br 96
(k 8 13 0x1fe9b136a50be92893cc5394fd4e2831f45e0642c3e9164891222506c524a93854bfc54b0e72a714118a2255285ce4be4e5334b506d187a8c24ef32ce6229c4955154c3e22b11928884bcb5f22931d4b52581afc08328c8fa4c744f91f2ad06a4ccc0a999a6d56152ab61cdc2969b448a754c96221569b0ca69026d3f5d32a2442d4ec99888da7c2256e85a8c8313e2769120d460f28355b148590b61a9c2b91f6196e4f91b2568da7d1f55a6e72f7)
(br 102
(k 7 9 0x54430e7e27492a333f46d6711232106928592ee371959ac4224b3878b39c86714e58cfd270b37f9631b8c82262ea716627f1753c6c45d4ef798b248d97e4d92746d4e21eb30b387906894e91b0e32d0e3190a787c45520a9c6d565bc7c938ab3fca38da9d22f9)
(br 84
(k 8 13 0xb31464a92dad91f9fb449c8a75187b2729709592acea22cc59d4563191394388ca5a8329d46f9151275064feb220ca74953f5189fce44fe33514a82ce33515883d9cc518f9565068730c47e8a4fe72d13cc4494822f0796c753922e83a3f296888fa4a8722e8fa8df3030c38880f3332faac948eac33cda2232b309b7c9c42ae666193f28a9fc7d4759c450e30c7fa6c599e64a4d144586950f96198a47cff4d9514456687a58b32548c9f253a0429df29118a45d3f4a8c353c440df4f47d2a49d1f2534f4fd172fb454607fcb5671958c6c41e5211b47eb62770d9fce414641c5e7e30e0f2968883a0c0c39fa0ed2512724a5259fa0e7923622f7)
(k 8 14 0x102c50a31029559b2443de68593e236a30c98da54a6a62f75b88fa36a35982ccb28d236a311af752b4427c44a8c5d85d9a4895ba547b97ea50a3235561074faec41d1a4daad2a7968949224a492b1918a15679c3d49689e5632d081136619e55a5984194e81518a196651c3d7e12559a36236b396c656228cb11128885fcd45fcb5f2254858ad97d1aa39cc3c24f1da4a7217f07948a32fc5fcb5f303149968bb9484da165f216bb9cbdda29d029b394a5570316f4b02de1f414489f85bc753b42eb70f9c88fc0e52a30be107314a43288fa8cbe41ce56ef768868a8c5b93153bdc2544c5a246d12a308fa8cbe41bdd6e21f6726cf75583fe36a315685bdd4f396484cd0320d0ead04364e8faac8fadd0b45c83688ff42c835690b53a8df291))))
(br 102
(br 95
(k 7 12 0x43e32f902ee32715287546485a32a5448f31f428e3e96c645d9e640cfa3cd13254c8891462172d7990b45cf344cc453889599563a97645de749166258b1aaca32ccce4441e55643cb577194abc443c55c0c3e912157034abc64a5441c6a33b47e3242c78a1425556598f151c7e62c9149528f94085593f519671f40c81a75923f5271fa19d0f3f56645d471f40d1301)
(k 8 13 0x23227f1942aac7c91964a02465e2c31631719258a028a92545c58c65e2ff24a989f20f68f0a364a2aff1561465558c3e333b0f141818e028cac5460f14c9636499d0746d563e4a092246c83bde62c913a2448ca26370161c7c2ac85c3e02157011571958925465531122247c176ff8bcb45d8ff117889c89fc2c96c5c2dc8733c7d12f110747d1746d12f923a8ba3e8aa36c998820ce2a908316e9a99d12f121e46cf18f87f47cbb81b264a2770f12d4a91f4193b4b45b90f1f33bc45391b3091f21e9d0f6a738846e3f4144aa41c4893f50f9d8479473f10f1b8fb244fde208747cfc53c3e764fc92c3e223f4558a343cfc9d10f1b8f8a9106891965ab18c91923a4ae2efd11958c4421e162756e16e43a24c97e82dc874499c5590b43cfde219246512c32acff8dc7c26e3e2749b2266e16f1f95c0e02b3))
(br 127
(br 150
(k 7 11 0x41a249285299632b116220cbb232f378a5439966799496091914a60c95f2294176799c54b1908fa665da6d321767114633a254b2510b1e719528a5838892aa5da66629578afc29562083b0a4aa91234d89b2a94a2cc9b246a3348bb85d242ecf33489f2ec35976f352c65e2c5)
(k 8 12 0x7c99260a8c3ce326493f59ac427551648f332582bf19226691aecb320d62132bb136c95fb448583cac54b0a779c9c539633f8c880c2c9ac5c296722954d93a7f1917e64899afde71542bc43445994ec19c90d7c81f53a54d4429563398c85f993311465f88729ca558c643257e116c920d62d1098a32a7262ad519192628ca9c8cab5622c5a2698a85f95a2fda315494519625457587879a2c56a8e4e20cf3a58b39f86713258a0c59952588b33454af342859146670a35f966f30d6146b32c4ae8334c65e33b03cc05865889cc049cbe54608951b04bf1625f8aea8cb32fd93311f2ad0a72b5463257e58c645fb462a2cc315064a97e3e48add546672962b50624af9519e48089f4cd7e264b15984dc944dc04c551b05e31f))
(br 97
(br 123
(k 7 10 0x2724de3ac123ac926222b3164c7c2258254c44456627883c50794aa622ad22a17d3748e064c48788911152fd8f93113952d344e95954a1e5a17664c552d0fe9bc0c5496e4fd1b1111a96c3c246be5b8a964c7e52d1)
(br 74
(k 7 10 0x46d110f30321e81a74fd27e96a3e47c86a327ecfc51d5643c3e22a913f9c88ca63398d8a92029d81b249c9398888cce447553118d92923aa923653c1e56f1fa6a4739819070ae3f9774f47c489770327e5a53f41ece42c3c95c4ba0ebbacc3e5a0778cc6c8ca7429b2d348753cadc23e618c91d20e9f89f1d63f593caac524d24fd2dac923283078eaa5fad1)
(k 8 14 0x2229f60adc22497268f33890f41aa44e5f23e50f1259fbc6223e606ad10f3c487c05120858fa6d9243447e8a890e24651144d65523e43c93b010246b35d80880ce5f22b2f954c6c5044ecc559648917cc547cab2272f987a2a4dd3f78c448fc0d5a3c44b53f1521696a233f25b2743c515521fa794b56f1f15a21e8fa5c87a3eb310f96841c3e228fcfd535968a1c4fe2208932b0412260c5512c98f93f10193c0c7c89ac05396483ccd41e602f9488f98a8a2a2b2529d531f5682b4c98ac7c3263e5f1194545d9924f9364e13a60c544eb263f49021e9f039382da7449e72c18fc05a2a3)))
(br 82
(br 157
(br 95
(k 7 9 0x1e7158cac44461ef911d43cf34e85b53b1d2330f8ab448ea2a81868c3d461cc7bc0c3c9314cc750f55898c55e6c1232216b32584a8b343c644a90ec518a2b899225670b3388920440df24647f599c415512408551e5f3252168ca555a3148a91543c2c87c65e6f1)
(k 8 14 0xad26c23c7f788a91e6f16283161ef90c588838c3e32a91e61948fa24ce22c7f56bc5661e2ad1161528ca5b5959c3c4a51987bcda2870558674b56711548a91232d688b70738fa1eab15d52c9491f23e337539a06ad116f30f63fa5a45844c7c57061449527f33acde2950c53467e1a2f315a87478224ca3058af11a29107978ab63e3043bb4453c894658a2732742d191236d6897c252c5788f18c815d232d68a561ea314e3c51e4661e18c629a2569fc5b8ad31a3c464ad78bcc869a217c951e6a78cc3d1643c79b44ad5188ca1e798894655af159ac460853c343b93725053ce58227287d05531125a2464af1628ae9254092af1568ad43c9b12256a8da2f7))
(br 147
(k 7 11 0xf31e280afc519e6d124642cbb51885bc4c1799dc3e66245e321f2bb28e4a292c10a345cf358c644f885d251979bc58a2c4951e6ab13e4c52245cf3a48914aa8da32d15a688734a9335f86295a87101629a24895aab1f26089f24460c05a2b717e4e49cc04916895b0b51c7c78962495494054606b3cbc55a4b42465a9525aa489d80a8da245c688794b5e24cc6b60aad7f03)
(br 142
(k 8 13 0x305150bf8c83cca958c648cbc52a21eb11399ba92c16285f43c878b38b9e6b121ebf14f2170f54a55a32d0bf3dc5f844b15ef5f09b966b11e4f7afadc7bc8cc62547f3dc518b34ac3c3c8f144afd571112a45485bc57e48dee1e32d1179693ab125a8a9e2bf598a4a7c346be34652b742ca2a5a9c9017e9ee5262b17518aeaa4b1bf4b1a663cbc478cb422479304e6bf0771f489688e6a78fd17ef1b1a8c60952f755c7c03ca6e722fe92c56085ba46632ae22112b717e7bc95e253cbf1622ad175fd2478854aacb796a55a23f4b70bf94c5e0303)
(k 7 13 0x68c550b1a32d167110689e2b759c7c8f8993c56668d64969fa0a5acccf1f03fc2d193ccbb59cb5e295068c56168b844bc5010b74f922d11e2ad8fa8c2cd6e4e52d8c919166b742c59c5cf38a9fab10f35885f688f36089923e96ac4c17e90b45c838bb3ce168bcb4405198ba171f78afc2dda2182ab48c4d89b51c5c28da2b78f8bf3049cb4622f7))))
(br 77
(k 8 13 0x68bf4f122a78a1ca31e3070b79c9fa8a9394b5e21ec44add831f1e24392d4453e3c49f1822cc2b4c12ba8c8778c2c649a258de260ade3f4b0559644c9129f60992132689831f7e864a1453a4a4a96a29cb52aa5a60c7cb18992565b1778afc42d17256b51178fab5e21438b91f446469f09910a894fafd8220cbf1232faecad2924a89f41adda2f711f3d8c15b8c14f911192809a30308f957115492368bf496a2e4b52325ab38fbc52a23c8a8c930460bc616444c912ad1132c1203752026099252de30b3d9314541e4c944b056f1f5183465b172023c8a760c7c1f5821831f68c54968a72d4954b5152c696acc92b063ef124a808f1324c14f860c1d57035f8919ec9f13eab15a2770b98bc42acb7a48b72acf12d478a0725449294e451d2444c45038688fa06ab15647d6e790a227cc6225571162b05ef1d)
(k 8 12 0xa3879ee2aca38f831a7cab88843e16f120278c7c3dde280c0c28e1620c635b84563e879ee3f55c455a2462252f114044e56220641a034f51b058a1470f1466910f51898a0eb72ad2b2d0b73150b2550151c7c17d0151896c1d2b036885895651c347c9e2ad086b054678b144550d23a9551b44608a3788bb2ac98a8c5d8b7519569568cb41f2ad1e2c52170116e55a164a90b80b45471f08dc8cf9808609e280a8d8a1294752d4aaac5ba02a368c0e4e91)))))))
(br 121
(br 95
(br 122
(k 7 12 0x96c648690343686294850f6276ad9ad2e791febb8cc848598a2176910b2ee62618b838d0e4222ebb10fada164bd379da5e3309252878216491e693170f30743e5a25aa52744352e7990b445988d839434661e11ab324b0f669174640f661478791c52ead053cecab2630b36898c2d9a950f656d2e2be0e23281598bb336628d84b249a897a7685d263a87a124343ccd45293a4fd0e42c1)
(br 140
(br 87
(k 6 9 0x276954542ce43010b2424fd167213e82767b30c241ecc240c555ac924242852c86960c27d8aac450d5614a3dbfe964be1615b90c3c3d8254b68159bfc598f70b41e76f1)
(k 8 13 0x22a7e89591783d5de245e5a162fd3c478a1f2d8e8b489330c5487c844b49d90b4496a5e2ce1e5260ef19da9416321ada864d696486562628bbf41acb30b397a6a7d0934ecc6b721ab81675b97a152b45495bf416e5e95bc692163150d29894a294b324caa275921e43ba75a32112e545320e2935284197699294a3338a3242a53cbc6762cca30eeb11464c96252d3b166359272b52bc65aff095bc6ae52458932c52665950d2165dd265e9b8454f197d5e56492664bc3d263145894390c3e5a2c4872941aca707dadc3d2e166992b4b1295e22b70f5d9dc2cc9d6493218562224b325d0e2d43d92e83ac4e60e24ba64224c53c8e224271254c2b152a4c3d8b1418ad096b13984d29c2d9c44a95a4eb242ce429588986ac52e3fd490f67f9c47fa544ca9d7612eb10fa99165a4a94a4a5695789a67709))
(br 128
(k 7 12 0x5261645d0b475e20c12242fcde931d7ea948ba3a90bfc858c929285a2e897eb344ad0b2ecf15290e4ace6669214ac42d0e4bd2b3992485b3527091e284855c24195324abc66a2c4f1629237e845e6a97bc616af06294f5dcbc62cacaf8e89bc2c62924649024e91d4ad4a4bd37177234ad335184844bf42ce5e9bc2d9b03)
(k 8 14 0x8191598b04569fe66b2494a4a184851a662262a4c55257f9314959a2b494b1462c955ef10fe469491374ac969d8f11c4e612d3b1ce93030f13dabd5a1cd3b0bb9d9a6621773b0e693137258e69dc0c2c5264692aaf62c24578f21e6a21e4af85858abc3c83dd0d0b57c8592252a4846d25299d88ad2434a3662a521608d6483ea36932111a62ca676af1314854e3144ee423da3692ff60898a64264899db042b47d17699a889088330a6426495308ee29ea2b114a4ca6ac19d9fc247218195e2bf21185922072b11226852a4c7b9b8a341ced828d131309412826d26e48e9279588aea06992242bc87418a59ba3582c584c344a443d0394b0481a1f2d2062361a4c4498853d90f3b85c844ee0e47616f152881c9429e1ac1095264a592bc4fd21a16649d7cfd95c85fed1))))
(br 104
(br 122
(k 7 10 0x13711e57cd61ad67070b19b9372cc948c1a084a9bc5f96c1e062062a61b3790aac24a96aa60e4b49688792aa56621aa9152b38db242b6b3968a3608b123c589274b557073c8839672d648c52a44a94a4fd3754a3c608c5ada9c1769da374f5192543ace722a4a711a11a43d6d4354ace430f)
(k 8 13 0x1e220f0f3c67696854957078190f40d2b0ab78c0421e4b992bb9792b0793a4486a0e1394861b3b8784e6770f086a1f3b59c86320f6b121ea74ac87a5b074b849a5b2143c59c0d56206879194ad37859ee8f12735a16879eea713f85a1eb313b4593f2929da2c55cb52a4949dca5ef0778a9425efd8c919232f1858859eef18390b41d0d21a838972cdfa87c650a1671912f59c2d0f10b2ee5e2a5ef079692b0975d9570721e0ff3790821d52c997ace06c31195889340d520973494b190953f5218cd24879923f44c4d252c86333b53856c6424e4a14a8b8ccbc92845d2e32958391940c0a742b0c4ba1e32fd24a8cc3c8ca1e3f4a964ac44ad1a4961e2a5014ade25444cbf495aa592097d449d46d0b5b4ac1dcfa5282951765534d33b8cc8566ff))
(br 98
(br 120
(k 8 11 0x166af12b93c2c1e54a2952a29d032bd2208ba4c8ca2cad6309080cae4e23c23e56fd43e7649d2f0899aa4c8789b9ed2b47cec23d4a59cb6121eca7102b357852a4c58a9c5193b4b562b37fc645496212b93cb494c0c4984b24e5e12b294647f3b528a525454966690f738a6e2ecab166694acb439a7621f3b588bb4ad3597a4c80a6e23d352772d4ac0e122cc4aaeca592b1acde937f84d5257b83cc96967b1624a8933dcf28b2330b10b4aaad5f07)
(k 7 13 0xb3518bb2545dbde0f09129117073d582166af091506b65994e48c892cc9cb05073b0589e5160e2795dc1c489823054641c8358bd6130f04cbf6021035295f0141c26f3981a1ef560887a4d032bc58c046087d2247958bd45790321e732bd621cd032bdef0784aac26280c25324b41b4795586110f2bcdb3941c2441bf5621092be0e21e8759aac2bd6612d34bfcaf7e82cea261166b184a0d5319))
(br 89
(br 122
(k 8 12 0x1ff212c43f949858c354912c118254aac12f2f848ff48497c25620a8a0e5f0925e56d1b4ac53cec9720dff2154c6433502146818c855c949c8958692f4ed398cd6c3dd0e4243496a170902fd6d2e274852a507195889329d0b25a9ca42a960c3c8c89cb061a465fe8092912946b3497b048da4a94aa60611b2525a20440aa64b3915154c661e102a311953d02b110243d0e1d54e1471746506a901865f5b06b15d0220cc34f5199a8d2ba28a025490f66a5612c9)
(br 128
(k 7 12 0x4ad0e4665f0910b9f890b265ecd1e28cbfc242ff8c844a1ccd19a855a8909464992acd3fd9210e42c9366cfc90a3291bfde3570ff918ff335925aa322acb50977fc661245c66ad4c90c397c65fa2250930c1fe2ecd2424ae32ff78d247892f1413265e87848f12244ad1b979464ab259a0fe85cdc4489564cbd870311741c4652137c2de246c3c55aa333592af)
(k 8 14 0x57986c9305092324ed4a3248cc248cbc5feb10c91fc8d0695dc646195ea98489da941a61296bfc45a16af78a544c5924b52912b3112b2578b34579512be1e8d897a06c30ee296324fe56ff11a8cabe423fc455217fc656245503233210a948606c31522d4a990abd92192819398792b90bfc1de4281b0c1965e10fa7a354610f469927d90abd8221e8c98495903276819866e1531b0c31987a1c2774f468c12a61e6494f8ca8c466620839d93b8798657d05522a49ba349dcc46193b28303439c592264a926e87a35832f1fe9ba1e43cc12768195ec9a188d2545da66321567148c21e76a8cdca1c3c43ce31954c8422d92324fe1921b61e87295521fe87856e1eb7a0e766104bcee1e6d8cac6130d)))
(br 86
(k 8 14 0xc33fc0f32b4bc24619fe1872f26f3f8592349e12f10858f74378abc559062d485bc51f0319225c8caec8a8954b95283848589ee2a30d878b18c8589ee7b1cd92047c652eb11562c52e5d9e4a9a4c247b841c967e17642e4e79116ff0f2459eec326e3dce309a4bc4ee13a30d6b0107bca54a2ec2a4d6f761bc4478bb978f1324544feab589370479ce4678d25ef0981848c25011063db24254f7458f73da16f157c1c3ca324841e6431958858c1c4887949d633714e4191e25e47a5d631925e41e8229e4229c8ca0d630f84883d4429d2f211064489594f214bc655220f511065390f49d1e1073725e47cad2e0f68f25c9583c2592f5)
(k 8 11 0x25d630915664b0452852c9ca5bfd624252af11193c4b1529fe8512125ef15291b41c5a8e642cabcad2e42de32f8494353c3c4c9609f45aa44292b15a92178a964e2d4a5a56f17fa4c23691ce432c9d6a0fa1f64eb1648256862560f4b42de2af242183212c612047a5e12b101ae5e47c2486c852ea98c92112fad92a8ca42a92422a52784ac44d6122a5398690d90b061e43486aa428cb198b049c95260c3c4689130546153071279491e6d4a898c2d192a4256632758c2592f5))))))
(br 129
(br 104
(br 95
(k 8 12 0x242948ab93893aae1e182ab80a941fb074e84c92aab878435159ba4a9920e1ac3ca6e4a9d64852a82ab136505574580abc22a3160f3b49a160831f60e9d25499558c51124cc2c85acc1fcc59da169307f4c912ab528c14544a8793c4ea92c7c8f8c192c5d371d21e41cb36491717623557073e4f245cb3296422cc4ed265d92d4a5570711710e55c3e5af94e849cec4050e21e2e9b24a8ea5b0b13aab60bd4958496870b0c246cad66292495331d11b2b09957b253612e27567213d50d1363e4b34ec9576ff)
(br 85
(k 8 13 0x3dd143e61e8689d2a642f54ac48501a792110e456427f115304799092aaf9ba6c7a808d2751bafc84fec39b851c6f1927f90b0cf5a78c3152f514a7aa1cb187acc1fd0f7a84ea0d5e474f115f123273598b2d127948a0aa4fd8e848c74f530e5a6f1293e98b0f1fa5498a2a4d6af4a83e87d4e9322a52aaf58c1c51d0748cee359234d92141ca323646e4251d144958228e9a7ca0f5927296c2c3e672a2bf58650441d3a41d324a907618a325521529dc4968249448cb69a24a80d060e4b5f26b9384dc8d07246454d6a32c4505394d830d932d83a563a242a0b045489112a799c941608792444a52217d4349d929596d34a28b12565b07019d1a23616870d62fa8e7221e9d1369196be5eb1f)
(br 100
(k 8 13 0x1f2af1ea57a8c7cb0c3e56e859261527ed2d0b619dc1ed5e152f5246ff95a0c5896e5789549cf55d84a51f54a546b61c1c434ad9b854b0e9e10d48e43375787aa5686a5c61c8c92a1b15091929eaf99784bd214e976455235488aad2a8cbe87252430d2472b7f8b73fc9c9223ca24146c33f5524b4911e56e9713a1e48ea55525791d51c8c24b45475462bc92bfe43151fe245397abe63e9b0a34c9524a4872b412646cbcd647d2b43aa5862932d0759291f087a8cbe5228c879c8879ee5aa97a8990d64950ea9292b1046a5c99214a920e562349992c85fe26c25e6b49aa49290e51a655eb3)
(k 8 12 0x23d2712b9091f9c87bd7d1f94b0c4351f27290cad362572159bfc4d89b2cc83aed864adfe30c4a91d3ca6e3e49c2ed222558707117a7a5622e839b8792549120c58aee0ef51864d92a28c4aaa425536b748c7e5a971018587b42e3e2564ad3785a3d861f295a3c7a88f61c1d7620e7f9077aaed06277470a943aec21d76970f64381ed528761842e4b217f92d4941772554c85ea8d59c3c4ecbb47841c5d2323a7fd0c57987374d94b1523fd33215990b4dc57a5e15f17a7a6e9b1868eace0226cc30f73fd37230c323c8ecbcff4daa461861a3b2f3fd36a50c3879feb395835c74f90d685a8c48491c95fe16d238ea6c7face3e166a513b49abc7bb0e0ef1))))
(br 122
(br 100
(k 8 15 0x973e455c1c47df283aa44bd174ac84a1b370f216e51ce5225484aa5e124059b1fa69254bd1712f25acd8b92f334af8dcdc0e2919681c4f341246125059b1f7c8979ac244a99792f59d1f4acb4153291867997c24409294892980b360e3fc92a0249abc87044adca9aa8f32f25e8b880a263ea360a6c5893b42e122acb113b4d8ad255570913e55b360e3348bc24ad7c80fb419da16b128c3e90142aac9b60afc8d92a282952c65a2c48ba35012561223e9324a45d028d1254a6029566852e2e83494aa88728ccd26a04b15492f12fa4a5c44a8c5887d292894b885a3e8951adc28d129b2aa2c4a326aa582b3)
(br 95
(k 7 9 0x28c4ea4c2cd3a5295b3b13e80a6c80c2c1435da94b39081e64e59aac50d0793aee12b10939371da493b28c4993eab23a9b3c89f8484da7c24e76859570f7c81e66aab0aac5e66979539ba6c4be969bc2e02c1)
(k 8 13 0x25e7f91e48448be63ea91fe478838fb0428d2154909588839ac8316e9b23ea360b1429e95c855216e53d770958895a167516e8360acc107a0a760247d0720f0914b08daf907218fbe522245211073c92b47c93a3f07a0c256248483ac48fa0e41b04548af3dc52c85824256337628a526e8fa0e90923090cd8391f44c04404873342bc9f48c866e122cd838a90278f3539094166a463ef920e09190a02799b8f74f9214b424aa52c8f2a9d04405393cbe63ec14d8a90a94265ab123ec159aac419522565289d5daa5661e4a32ac55a0c4ad07210a3a0e72b36084ea24b4a0e79055b0672c527242d12b38088fce41571f41c842ad82404c19c88390b141832d17721418c180acdf30f)))
(br 98
(br 128
(k 7 11 0x13628cb34cc7428d22166a34c9630907726cf21e5238482128391a0eaf5889b2bc24ca33b8d64da9582ab156958b128cbb488ab57c3c4bd4d55d2b132474f2fd5295e10aaf12b49a95822c454549918794da6612bf1665290b3d894c1d2228c2567952aae4e0b72ad2b0712b3b9365fa945197ec126a4a9469122e55ac612f1)
(br 131
(k 7 11 0x2bcb326cab1664d91d55afc9695625cbf2cc5fa6cab6089b14a57aad53111fa60be45da464b5562aaab2ed7e176598a8cad5555c8c5492244491aacb52a136971264dafc4f8af5892b7b8ad0cf2b5faae6f092f2177799685dbe64a1ac5d922950f244afe521ec4dcf25fa6cab129569233dc9348ced5e4ed2b24aab9385faec5faac959663dcbf4dcdc5d89f2ee6a4acbb2445ba2e2fe775596a5612f1)
(k 8 11 0x5296643cab54c841e4ab8e85257eff9092794b044dd2d6089125a948839c89b2ae92c110b2ae92b191c24242bf7f81573960c8caaafe12f92122aca4bfc26e6e1d69245d2941c258252529292ff0832c2959c83aa6caba4c2646292ab26aff2aa2945690655485d25367913626d06899cc25f2f1055aa6220a52ce1e1fe512cd3711d3fd367991aa64209d9532152aac28cbfa889b1665f8794da664212a9b25e834893b2ad632384852c245591e23d662348e9e5364750941c8c4253e26489214949e63abf077529222acbf4ae521073b14aab9cc3d830d)))
(br 128
(br 95
(k 8 11 0x15f1d0a528cb37eb34439272b1663f486c9d4a204c966aec2bc83c266a20e2be3f1d335fa0d6a3089aa8731fe3e21489274d70793aac49d5621214d59a048966cbeda21ca526eab15e52a4c35a8cca09d59b34166992ae8a2ae92a6a96570b16a4c85292e60a572f24660c7c265faa894b60c1e3a3e41ad4a7c9e48fa0e5982cc8d3ac909327ea651a259a2949d166838a391a6420e59a559241c31c8d0244b36129b)
(br 89
(k 8 11 0x132f115ac91e20875acbd122b59211b43ad410e895ab0446c87a5ec14492ac9acb0c47d565a8af13657c7de22548f8b797a6c52d3651abd931d1f22c6f15887b05b9376333bc48dad51216b2b224a31129b23625f5146e3a2dc97a3e9bb1a5592cd08726e6e3348bbc466c8d1e13685cdd5e2ac66a6c2b49564855a249578adc515397894d9b858ce6470b8f8b126433426e828744932b52d62de5221d7612a4caed294db265f09)
(k 7 12 0x47d36c929497c1c1073cc3c83ad5760771acf2f120e9155c9c257219189b1234da75922bc649329b5a91f23e9b78c7442d1e2831f41c47d36915588f41c07790c7d22f92256a47c8fa6c1e536b507cc7d3683a759225e9b0f28f41de2c32428f8f144810d4396f2f4dcdc64c7d2e11e8fbc54a47c95a3e832568f256a7a1a51a5e8fa6e4612378956b10f15d8c91924b9d4b74dcbe0f09)))
(br 134
(k 8 14 0xc35ac44c904d97741978ab325ee073246beab58c2446caf0ff43c20e3aad2a856b0d1d8d95f2154962243230e25592f15b219b8a391aa455ac6122ac4be128323a7f8a9225870f6084d953210c390c6c548ad132b523aa990abc24cfa4858626c1472f4da263a25f3909726cfb217fb0458a424ecbb97860cbd212c66e242691b52a26e1cc87a0ac44a4bba0cbce30964acc0af428995a8a4a94f32158846962af15e25e51c8cf32164843a0c26cab2ed2b91c844c94116641d073b4692ac9089559762ac91aecfeb184895bfc524c9498a331857946c946cec20e1210ea5264a4a147d2264e1070946aac8e87d64c2c425064f84bc85cee92591564fa263a1f4890398c634a4e768d64a6d82bf)
(k 8 12 0x12e55c24c912b2ec45e5ac96691784bc43c54a57854b249561844bc43c51a0fef14ab259b2519288855b3455c9de226cbb176ab8485d8f93c4c155c9c4ed26304f113ac925556af04aaade2cd09d3359214b3b1562253ecd78849b2444c75829b92afc23a30d3b51187156484d986a98891113b517c830ce259d149398626d5f55061cdc619c4b3a292730c2ccfe49cd6afaac444d8f75596e1eea5a6c5bced5e9389b2ec6b1564bcd64dd2f4dbdd87257889b234b52aca0b24f10a50e27355afc0bb1ae22b5979237b8bb0e2ab5f839aad622fc93d348fa4695a5f4578d2612ad))))))
(br 123
(br 122
(k 7 12 0x445093451e53c2c5293b839624aca741d521072b41da2bb08368b0c5d9214449090788b155220ca741d624dc831391224fc443f8850f31b4fb0d0b9ba6c85a9d82ab0a4a4a47662c1045cf2bb96b4496c2616bf20e1359ca44cd152a35393113e43d52234a953cac8d896ade77075d90721a8fa0e8312a1830d4a53153c6d8611e4354f3926e23d830915a2fd4609bcbd273b45d4e55cc616c9)
(k 8 12 0x2d4f114944646bb1e2247090a526e46f13b84dc8e22ab246247092d5f224709445524c59226d0b2bca19571178b0c3259a3364a56860a3a64a166214a4d91a93223235d8ad494558f121460c45364747caec609e29b49cc6163247c824e971d609930b86afc2fcf128e162fc48e1227684c8de3075d92113695aa4132448f29b8eb050910f5194e579363e4529371123a9c8af26eae1dc8351c26471f087cedf24c52d788a9888c13c5234d8f121ef95780e2733b88ea555f2384c1d56c5086a9d921076497e9326c3c44b4f195afd37312565f9e249bfe1627c85bc485afc5fa1a4c48510a8310b2324e56ff5d9074a4538af4460e29e3f0f05dc8d0b83bc42bd4e435154a52d2173183891d6d4b0fd08d2dd7d4f1b8fb2586d1))
(br 89
(br 141
(k 7 12 0xa72ee9e0c687ad854c85f2f5090946bb4088795a21d76256a2f5549331910f24b1990b446882355295c852d7a87aa9c21d323d562bb0d1348b17aab6323d52b48c3d67247e121334d9099b1980a5c119959f28713695a3e8c9332111944b3602b504ac659a4651f2c4928428fa978fc85a250ca6c653119aaf1214292e25d9b1f8092d4e4809016091954cbc9c8b18c91980b35eac9)
(br 133
(k 8 12 0x21c37a64254a34cc8c839098f855e3f0980921425073d65a22a4fc7790ab4bb8ca5c869193344cc8602b524648483a5e7634495202a34cb2498891c05198481c57664c662a25e9dc66421f2751194c962bb232929ea4ab265abf0d18f8a1afc9f95ead0972fe7655d26bb8c89d9491329596aec8aab49889596b260e24291a8ccd256bf2428fa5687123486ae2fe3e9980bc49293b0713bcbc4ad0c5364278b1450d2f9db46321454fd39ada868703bcbeb64652f33686af808c1344f9102545631924a9cc05eb0f)
(br 149
(k 8 15 0xc91495fb444b57e2c432497aed0b514fda3192022a632649231924fd51325014391f24ca8a02874cc665e2ed3f0872de3296a5c2b52e4ab256223301668c94049d91996aeccd04ee32932331f308a89826924d1b635fc2491a5a3f468add92294d121c68d34991a254932308c9344872651a7b1a2b78c8b51a2c90a8aa5ea324511a254a1c994689d25cc90f6990f6a93bc667f210bf3d921689258389fa871927f07a48c508d4aa4b079685157f0918a3252b2d096c1cd62fd213dd8e3ef112f8489cac6322d48c96a87808932ecc5151549920ee24c7b30ac61242539608b790c34436722fd2f8c8b71ee42d19da5a04ea35a260ce42ec4bb356319097977518c860ce52f90aa4548a9538a95db25eb0f)
(k 7 13 0x19a4693a4a8b10c242afd324344661278c0507058b46322c61a0af8495790c66035b4585f8d13ac74ad02157f57adaf6c90bf8495b90c05364650d2725699287d0c56993072324861aa316341a1e0615f963093c52156883a9c0c3095fc7d927b9d86117e8d0c27b18aa30cd2c446a5613070a4bc52b2d0a30cd2c4be4ad5dfa316424552186826b19abc860283a157723))))
(br 97
(k 8 11 0x47d1943c60bc4305091274ec844eb363e57b242428b28c79788f15783e4f2b507cd2d5f90b263e0919934d848af78cbe0ead1f260890be44ae42a98c8a91f2549822a4c195a9e1e1832b0a8aa4c14d8c13354f1b64bd41f3438c9493d6563f63e4550f256f108fc559214b1915f07789190a92b60ef13cd365e1398fb2453c3c8fa1e14632fd4a92346c85a36a7262499eb2b2624b8a59ec5b94e9764c7e42d1)
(br 93
(k 8 15 0x90bd40f7193c552c524216e3dc648cbf462a1b0f428974c4fd3c5267ab4403cc853248d5319232f16288dc640be4bc851b8c89723298b248d91a1478a4da27aa6c34646153192468c91934b467646c7c9a254c3c5491b66b25eaa719220e32788c91fb193c5a2136f162a5a0838c91564b44919238cb150a3c4c5498c97ac1c26262c260e43c19c7b919472103193641c1c4c9ee4651c2441946f18c898a54c513195c665a13191c6442d199090f4cc044c532456923f4909fa8ad4c98a2a7ec8e32d11a248c919f63249e024044ac65154b662c9429010f284c3443613070a4a9b2f4ee328089da6515868f183c2c465094b89dac484a9299528d12c4a690152a64f61330983cad261a264ccdeabf)
(br 133
(br 77
(k 7 11 0x264d10ad4cc8c2458a56a0297043d2d2180ad4266027a9154847ea428ad2d2368b240f34b8c9070eb1f1570f34b3b92357ab6021314863e52e32ad4ac8ca12464a6c84f3016285b0af90c8c0ef4380846ce5318fd2da2f124649880a4e9642480bc6661e27503cc861a7ab24a5a1278c0546bf)
(k 8 14 0xf11527896280c3c8c96a52c971ade31f2321d491405e30702bcd71f101a5c1de2d10b525c68a034d266324043e4eaf5878cd202255a275265e2a70f19d897ac50e464471e28ca250d2d53241d438e8c52761c50e294f9304b5225334310e2774d4bc96d0d32591f2f5878a529a3e54d97a1c1e61a5aa324be12878a2aa71f78a6602202c115ed11824495e5abc468857b45e22be029912143e02f93aafc64a467882474956a02f16285799a4652378c0425e32264f564923304c578c7d4e2b4314ad8cbc43ab0443e3286a64869eac90a5a472149c52bc69249dea29a4ca3321424f18fc057ea3))
(k 6 8 0x4ba6d931f057b26860ae4ca5c3db263ea71921018fb253611f54c649ca624c5394663ec953bd44069e1531953880c663ec5)))))))))
(br 121
(br 95
(br 129
(br 128
(br 131
(k 7 11 0x193511564d81ae6755474359513fc8d77091455798626c3faee12f11359989dcd4555371d36b044951fa2835976811b6a21ac40943513f8b9081578f1554e7331125ca3e6d0da4a93d409fd36cd1454241ceae9f1b5364ecab88daac266ab5)
(br 139
(k 8 14 0x10b14b53ca7a6b09519094b9ac1ae9ebb15e26f094ba6c1552867f1d7e820489b4c7442d02b95a91d788811125ccf49fca59a204b3a5c28ece66a243367e97ace136d1330f5474cd60c7d3626b4f5dd5c5a9821337896aa51e33f8e82866a90b05ea0529828d25481aa91ebb15e3f94a0ff739f8852528d60aaca89121e54a6b0a8ad279528af9191f60a6d9a2aa1b58b51099a8c41a5e162ab335dd9c5da16294d64db361265)
(k 8 11 0x2cc609ac60a469b0818eaed2b0a3242cd85886a46a518a7eabd7630d4f4ec60cac66972bbab9dc196421673064265859514d4fd42e568710d1d4a14d90d5da161fabb42ece1728ea129342e569709d13ec1252a0b353627f0b14a9d1faaf095cfdfa85b342e4cd95b04ee3f46696b0b10b66bc541438b930c7896a28cb950a6c9f9e30b4bc7c5994a849094b8c313f4bae44da6a85c256a424ab26c246a190d444da42fd0b392c2d9a094b3494c24ceab0cd424ce4ba6c4ecd625c9189390ced37571726693584cad8337)))
(br 104
(k 7 10 0xfd23e9b0a59084bc751f41c294c33f9372578a748b93b7ba1a30cb98f9eaa30da59a1a4a52d29259846d2646a1c85ea0f24ebd4b983aec9084d98b0d41e5256462ca462d2425e3e8ba6e3a08d95c849bc35fe051b162e28e3b490519fe2ee2f490a1b4cdd37217a86d28c4688736a6c51aba7e89ba0c744dca572c1)
(br 122
(k 7 9 0x50551038895a0c1d7623eb348c264c22cd0750ca59ac913650d7721123838b3a6ca1a9f0b8b896d3c38892254ff075d82ac36a6e6f2322eb309b40c1d9b0925a4ec41b141b60e9ba6c1729b1c47d9ac5e1205da7e86711063fd17a486725c5b9ba6e42c1)
(k 8 14 0x4db047fbc47b85caec08d36ae682af6496a3dc4dad47b92eaf2765d93b3fd5ec990894bdc1dcc594a94a4a531d07d4d89d85192f3baf977492769ba6e42ff08d2769b36ae582304bb16a2349b609768704a9735f4da6a9705b4ecb96090e4ad2eff06b2ac9b99846b048a95f60a0c95286b99d8b90b9a0b0656f713b26e425889d9568d14ac526d833784c34929865c8c307f25542cd1415d99a2eca0a6d6ab919a17655936b936b065245c3893b3f8da136cd4a8af30d8b290c55d8c54ed5e1fc2668a206769b66c95e20feaf0febb1e2cd176788bb2d4f1a4ab4409622544a9fd76136b15a824899a0e768d099a36769b60c341c57627d3726e6d60b1449849ad65630436b35564d5435d8bb282c1334b50897b941102c1334ae6d4dae61307))))
(br 104
(br 120
(k 8 13 0x41cfb0599567d899fe28586495292771952c3c6192d4949dca496c2d4a29536f723a8b91d10e52ca61e13b3fa949b7bb041332143cfd277197f88ea1e7e895cce32a1618809f64ee1f19528fb1fe8ba84f74da5c3baae8b9ee55cabc7c4c6671724298815d33318bbdd3606babc650b18a8ca171f2ae42e5b172268fa4a4ee330f13118a3bcee26f7528ab94f1944d0b0c589bdd0f61a8c85a2e45e3a18b3f25a992744c5ee9b1073dd2627e99276767d8984c8a5a769d8ca4dfebb)
(k 8 12 0x5192e792268513250cf2f52269d821e87217aa744293a2ba4b9e426687217acb47fa3a7a97221aa53fc296d2acc4c1767910a4b976999a87f2ee86f5908a59762ed0f1303fcee1a62a94b994b04878ff10f8fae52e0c3a589b4bc6450c4c44d431f14b89973172268cc3d4622f1d2e418349aba2e87a5b1312309759cbcb6cc44ba4e32ff5dbf44ed0b26c85b0c42c8ba6d0b139081ec9b42c4dfa1317e9214b5371310d10a64cc642ff2e57630cfd25a7ecc4294c32ecb4a5a9b89ca442d4a619fe30c9b0934ca943eaee27214e90d087a173b9090708d86a0f3b94a94126bb519214a54a1265048d4297650c8537130bb989318683b91a7b2ec5251ab4a6e42ff08d2568fd061a2349b94ae582f7))
(br 89
(br 135
(k 8 12 0x3d41139099c38a5d6a4b50d1fe899eb2158c6425a90a1c96bfcf524248532af5d830cd4494f59ad052166b249a8bb629353160e4b457977350951935b57896d6d77218c846532af0c21de26bb8685dc84a0913282cd40b248cac5eb0926a14789ca5219e9132bc9a8bb1773583c258a2469692d8b94f28f139ac243fc85ea484176878996d44d5f290651763f9f49da266a2248d10b295058b0986b041f6252cd2be3f354867a11329628a32ec1fd428fa7462abe4a07d9769d7f82ecd243cec93848a161892a8430a555f350ce2953a1ff3d095abab73b57c8632f1)
(br 93
(k 8 13 0x4044a89580b24868ff435218c8fb057a35330d609194359315064c4d1913190899306930197858c646695e2beaf018bbf4a48a4c8d418084392e58d25218c8872bd3b8692310e4ba46525219dc6451e770d7f9012970d19a26b4b27f23808b116d97a464986a33494b43b8fe4d495264b1b6890a64c10feb132bd62e45d35092428c146d24a88956489b24c8d609fc80ad60f0928e44c2d66a21e43199d9131a52d4a494c948ca52928815792d4652912b2534d24274b59d9253495f35838cd2949a8812664aaf12a3249992cb62ef1)
(br 87
(k 8 11 0xf5142c90a164c044864a41c1f65264c3583150c98984ba863226b1f2172f2173f80bf4839217a81851b3b26e1a2b490c4c4ecc2958c89dc652312f8ca1642c7b46d2e022462062ef511b1943490a7666c4c1b5324293b2173f25f4b46c059241c1fc9b25e83a34c59dc344da1626d0af514b4292352d1b0160c2426a15c9390c66761fc3fa6c80a330b8b8fd464c519d4712e20440d8e2e9b2028a81def6c59fcec266b2243016492da4c2e3e08126a998095a62d149aa524d632b509a8f68aa5b0b9f925a59fe0ef1)
(k 8 11 0x60a1709186fd10b84986f111a29289285fa257018590122ef17db3440416b079da16c18488ca1cc37e8849f6425eac1324224a17ec059b4b089a86622269b8685090190b04339428087da862ac96693f13f6693264901608ff192cd50c5dfa264c921a809eac1149808c97ab3480bfc10a9930692969ea2930109523592f566c5e120d62ba431944c4dc7c426324651f4d866cd462a32928fb4959b2da5c5de2a3))))
(br 79
(br 93
(k 7 11 0x60bf4f112e9792148d0d44e7f090c12e626f720221e86a42a4c656240423490bde9284c35828523220f35464f24650922643cff8cc8562243010f7a4a130d6088cc5499a5f0908acbd0f4b90f83cd5729318220e95315e241e1226321040a95e243d63178ccb426490c661e0b15292e1c48560c5c4d57212f195887160c3e12f5)
(k 8 12 0x23eab3ec78a12435358c97222e284f19ac65f6b50fd78b34314b93d5215587acd50d484b6c105cbee322e612424b91fe7aa1243d7335609211eb094059a28461a13011fe61bec8ea1261a1f197894b172509e32b26e8b830e3aa147e570117261bedfa970c13c61e17280b343d4b99a98ac107d1862fa1f358c98af1ab9011fe87c650d0f18c9fb1f08fae5fa609e2fb4b8668cd4cc247eae42928f9f44b51240a9632292a5264a4a25fa62bc447cf55591f7db062ea31070a16697222a4296d3713172215370d6089b09b86b064223e9585b89a6cc578860947313150f0fd1125c96e62cd13642c1c2349b60c3612f7))
(br 74
(br 120
(k 7 11 0x4eaee632f3fc5195f1f085b363f3f14751976579572ee622ee7e09d3e9373127ea1a95ef13096cecff528ff25cbb98c644d93526d0b669331334fcf70b4648e99a7fbf49b4bcac558f74d87baad9a42c9b4b9092aecd1367da5ca49193165aa5084a6eae7bcc5461eecd4244b94a1b60e25cc910e3fa66632d5d90b3f494b14a5a92949fa96c648ca5c3fc1d5f17)
(k 8 14 0x2bc9d8c88cc4d932109b0bb89c2c0fabb89b2642f710a21ea0cee1a2773141d3a21b01119b3919a19234fe1b210da12e83a2f1942cc2b91ea80a322ac9b8b89b10a12f3b36c661ab1578f51ea9d1338c897a6299d2498bd62e42d43466424920e25d07a0a0241d2320f193090a3fc528f686bde433b0a1c85ea12f218c85cd04a1c845c962612161b0f5dc244645ca13010ff44d432151890c4c214978bc64214978bc055e25a57c8cf70ff8cac45c9014652d58c5d76fd0a180a12173097b87eaad311ea26ca32ed073d66309091abc47d4689285fb018b9434c426cab2ee463dbd44fcaf7ea16a10a14c54645d7622f0b80b2642cd))
(br 134
(br 96
(k 8 11 0x6497242cc50f0c92144d8fa235729398bdc1ef135784dcec43d4b1f2bd321f531648ff15e3e89b98d36f7a49eb210b95793b43d4e4ed1351844c3c8994f3b3f849a8c5d87b3e906af46899abc2e55e5da66234afd05ef3b4dc244ee7e0fe8d25c9d88962a8e964d52f26a6291b3f5d88d314948ab849fc4a4a3c25568513b84aa2970a5948a784972bb878a128ca5abc5794a20d13a590944d567f156176af648a1226ab2ee428d1465291d4ad3784b15ee77)
(k 8 12 0x5c943510f6af8cad42be3215f193243c8971b41b6cf1957ae577151316496a17650d0b57b2642f705c98e760539cc87ae69625e56931194b8fe468f729d4628c7325d733b5a89b2c4a54ec2e60e4ba4d7625c46853d053314f35319ec9aa86294fe3251abb1133f84fcf6c9468972468aa9cf714e5cc1cc73b0990dab9998539b4973dc5cc1e769b57862cec5292e43cf648d0f55825a949714e7b9ee76af04b9fd620a587c648d5caecef09))
(k 8 12 0xc10f18c9ea3c4b53d6169709d2da3ef718a4548c9ea80c244fe0262bc616af03ca852e314b93d5822e59a12364c05151722e59a19ab999c24406d226b69abbc55e4850918af17ba6c3d4295e319849ee212f521278c041ae123fd094b44b4d6a578c66960c17a901266f566c2426a4266301ab88fc0666f113178bdd3614a57936f109b2bde3011e2262f17bc4c334c184bd6162964665af17da8c808a525cc11098098a85a48730fa6298c92bc492a1290c4c43c5ccce122949778c6478c055e3243fd2e3c50f52c6478b165abb)))))))
(br 97
(br 123
(k 8 12 0x10f152c903b8d64d9532581bc450a3e2ec94a12ab26e9b818a9304c914160c7c2ae0e087a0ad5370311525d525749f0ef296096aa186ae425b1321f078491341d0308fce55284c35920929dc92cd60ea90a992c0de2c5083a1a41e52a904dca61ac107f9ed532111310b48c1d532d50830542a725a252c150c4c2865296c1d1f8782427b46d4f1f1761073f5485dc854f1341d9243d03182495522a4a4ca50a14b2121f295093f2524fd527f1529f96c4c2a4bb96845aa4bb92c1de2d1)
(br 131
(k 8 12 0x1722cc509f6b96087da859b150b54585acbc953352e0f54fcd50d5d8ad192c52cc9fa5e99c355f0905aab3274cd42284c59a84ba84459765095ead12f9a8779f8774d55ec5548cd21c66a5c45a16af599192664b9772f1771368bc460a12788509668b172ab3ecbb5487da845698aaf08d5da9c3c5167dacc5c9761eaab1eabb8487da85e29f9a8a92d457c2443b061a3ec94a2c4d45550f2949542f125a4b5eabb68c3c608a95088fa1ea9599a221ec121ea95c8b540459a02c10ad2be4af19e847d2e9b1927896b2b11e21a47936b94baee5e18a54b44245562cd93094a8a120278acd9b03)
(br 127
(k 8 12 0x21e84c34b3176d11e3032261a2f13ecee116f10d13d5167dc3c7ac0e6e12b78b1460b44285e234582fb93a7c788a1206c9305ea42481b24f16289d28495116232a13c6367759abc43d824a83892aa93064222aa147c95c0d7208cc84cd8dace0216647d93030b32069b9794626cb390b048fa02166a990b35ea47c95a3e7911f7ea55a22ec6890f97946c10a9509a2f1202cd7da5c07b25cb354c644ba1ed17e8d12bcf55d8869eb0f21afb1154850f86b258246cbb2bc6b28de2a7)
(k 8 12 0x8cc6c549a2a324e43521504a1166c93ee36c111329e02206f546486a0625cfd33566c91925092d325eac118246d66166c981c063eaf23e3c58a2ec5cb05ea0969eb3741b05a21136099b3726e3d4fe8fc6c3f8ceab598c13c45d87f49d82d17d88ca84c1314285ea2848b0a13063f1b0c17ac2d0eb3578c140c41bd430506d1103254835c9a31f23e2371f8691942c8da171f7aacc464f5548c13c519598c18692d47c4fd2a4b5eabb172474f2c13c5a2fb4b88abec84982f51829f15e78982b30b3142a960c84548b357850abc59c7c08589c266a4e52154bd5830d050bc56621aa112f1f26a5a6722d250aa642f560b454f0f))))
(br 131
(br 104
(k 7 10 0x89ca519232692144891989cb427cf2495354e84f9e58296bd41ea5c9e61e14143aa448cb5561492565af51231d2aa123234b4d7274bc0c4b9922e61ef714543c7d244ee27d262465a21c972cc8ca4dfef1)
(br 129
(k 8 12 0x24709589829715ec921280884c052e4056a424336470119b257884abd443d0e66abd92b30489632384823c7f84c8cb58085155f2903cd155f2514991c25e2ad0ab84a021227babd9221ea2abc7b9294b52b0978b149a892a3d529987d23e4e42515a1855bdc9f21c97a4e975a8af21226c5f8aa5d922cca287aa3466b253659abca888696a9b84a7c5488d66823479979ef450812552e3ca46120f2584e23dc256a8f918ac887a8ca61eb9)
(br 134
(k 7 11 0x15210e10f3b54c6573510b994b045a9921732987bdc2c566192608c958acd26182c95783ca3c3ca7c2f8f738a5c13536d05922c632af5cc544bc959187a9fc7aa45194b8a715e7aa44629722bd2b335593f18a5ca4c538915cabc48d4b488953fbd592172935a8b30e21dc854a8a6ab623497a89dd722154f3b0b34a92f21d4e2a25d1923c98572af3d61f09)
(br 139
(k 7 9 0x919564b87f17333464b5a484a922c5968549fc9109b91a5c578c529cfe96aac11e95488a9254fec97ac24a2909212a72b6964c6ae0ff252544793ec59689524a89901668549fd2ab312e91ab49aa5a2564644c9555b155ef1)
(k 8 12 0xfb25c578fec917280ad41527f919234652e48ca5cbd6b09296052c8d3f4b3b88f07f91bfcd225c324a992d2c1f4816687f4ac8d5ef116a7d8af788c909143d924b5570925a0ef3b0eeaf92bc58a2d42bc236da8f94c3cfb5c8fb2d4c91015ac2411e260fe4c58b1396a521941a50e1fd5e66a364af124a2bde24b61294c3d673f084a1484bd54e1eac110f6095709212f16283c95f150b543d264650f57889c3deb095c8ad2327dae43142355eb9948b98cc3cf71ea5c83f922c56496a54447ae5561eaad053d459255b1423479579eab987c241dcff1253c8ab4aabd8af15487d96ab9172c93041fe464b923649012e56b0905aa1d5216b1915e7ac25722265c9ea314f54661287335922e5830f0ff26d2a42425e76ff2330f4388ca4b4b43c3fa1e9557864c948795e9566bc56735)))))
(br 125
(k 7 11 0xcad10c1689dc9fbc5150c92e452c04c17e9e2a72323c58a245a32d3d478a32182c53465a32458c6445d27608b924f394bb45eb0f1728c9523c66a869196886093f599275cc548aa32f1a484abc4a3a2f1908745de2c5968cd0c19c939688b18cc3deaff)
(br 137
(br 123
(k 7 10 0x23a929dc64860a132357c5c64894aa61f0d18215eab43e124c59209b96c5de2c51fe4f8a70a948529469de1e121879dc629fa5f10f3ba9d9227e0f6a992a524fc9f989dc9f9314fa4c18a5f4fcb5e2d1)
(k 8 13 0xa0aad195c8c962aa464a327a95b2102d567091a2f1a48d196855c25ea464459822cd2310aab2d61278d2448491918a53055664bd54e2cc405fa29c9b14b4fcb6b384c8c5caac4d8b9458b9315023687aa9d822aefd48566c924648d5a294c1629294b44588127e8f1dcb72359bc55f171fa0b353b45158c9194056a4845cc548ba4229da2fd648a72429b2431925a9f853d368ccb62ec51661668749b45e2ff077908f50da3d982232af3d51e21260bd53f350a9579ea3041ecc19ac24ef0d5c8849e33f4349f62884ae4c93c45ca7c869ea948c5434f5848818c899324a9152f5909e287598598b357ae4c1182f51821dcaf3d6130d0c12a5eb21538469214cacc8c8b3968b3505ea1ecb303cbd68278b04ee9f11a4a4c1484d2428c1167217aa9da30f))
(br 89
(k 8 13 0xfd5c8a7c6613491034696a969e223afd4b442a5b098ca7c2653e4652e29f0964bd433602435014b8fd8c8809097aa1c80b35922964a87766c05e2af1a242602344f55392f034a9d470922efd1472a55e1bca93450e2a4d153c8632485015a866abc6693f47c5c486768d91b20240e1a214af8ccbcde872424bd21579eaa76488709521d0221da3191199da46243678bc05e24244d9a31b09b919e32112184c3490bd4689729e90e4a8f1424fd5887d1a453c24f590c652eff0877f8f110278c5c21c43cedfe5cb46320d148532484d15499256e32ff03ba9e770912e9da06b91725484250287648c92a6421728760abe1a0ada1ca790aa4b912d43854a1ca790b4446d194b525438c153b2456da2484b18ca5deb0f)
(k 8 12 0x81bd50d3448191924701579eb1704251557ae61a424c92124267e42646b97a9a30f21e21eb968bdc3c58a3c5a27a878b0486a027ac8d5e4b90340481c343f646649e2d17f8f1435ee9b0f18b88c909304a5bc692324a5982f10a1c8de24ba555f17808f708d5cc3c87a144ba1e45497c25210c143c3c48982f764abe1a08d25e32fd3dd0f1ee0c15cc361e770ff8ca1e8568828d214642a5464ab262f09048d230d8489cc35822735b305a2464a990c3deaa7)))))))
(br 123
(br 95
(br 104
(br 93
(k 8 14 0xc93f4991fa9307ecc5269d129264f649a8c1ed329f2463c491cb62e28c93858819bc789823c890a650a9f24e269b22e18b4591a168687ec8c45c2e0e13a48d326f1213f5327b24e26af22e1b47b89a168784cc2c4bc5d0f3c90309f1ed2a1433cd25623146d227570db434cc8e422269f1034bc5c92a864693627e92949314b4a1c8533231330b4e83ca7c9d11342e86988629372390a6582f51497e87d909150f721242c5899132af237a8649332186847a741a51e62d24788c5a2be423cc5919e299928a491564a1448646f525689a4e62ff2468b8a385881c5c81bfc5193650d034b5330b0634d93e42d3b499e62a0a3938a38592b4947fa468bcc5368114d3d6d24d892a636985a642066d4da35820fb4944427a8d88c8d2b2167d90b48e0e89cb4499fe9181b65a9985cc5fab9)
(br 81
(k 7 12 0x12d3c45050a8a85a6630b78c4c14b71264629325ca2e2630cf51153c54a4451561a24305ea991828a92d445fab97da7c4d4f9265292862156f3b898c34ec9ac5d297d8f585c3c22b0b1e2215427b8984ee261b5f64c617152267dbf5720da3dc4c3dc2dea26286a2c98bec4b5311f36b57e264c5357d98c8689511232a1a9888962a2e264345cc55f74d22616e46c4d16454f17dca586c9)
(k 8 12 0x2168278bfd170f64e833a7d834714216e8516e9313e2475733a85832b22e4592122a42b04f1958753c452a7457b25270b02ca952342cff4e8a52e4ff1217f96e9b608af13a50d5e8b64c0c3d464a4c9b4e888ae44ed0b5ccac9890324d724ad1f44c8aa232307398c5d3e9b60bec7d885a544a9d44a494a55170f1153f490b150b42b255e2bc579d4898d6459f69f1f2a0a6a92916859f694c3c4d4fd898d62aea19fa6f17c7d45a167db253ac3)))
(br 125
(br 120
(k 7 10 0x33466c3d0b13621ec39aa7c24acd26cc614a55b349da8aa1a6ce626c88a5abb12d47466c951223a64b349b98a2e2649c5da6c928c54f92aa551c5c95976949298881c5833d8e8c120e1031d60a6c3691d27d3a27cad5194351576a5060aacb78e9175db342264e9fb0e4b03)
(k 8 12 0x819b62a7e81566d81c54fd5d8509268b5a8fd22ecd1862568ea052623a5d98e2e24d0d45d3eb598ae45d8b92662d6a31d1325caee1a22a51e1a112a18ba6c4cbd40e68d5091d49ae53e43cbb0bb5288ec945b89b55ae4db0394b0427d03206b98a8fd5d9313f481b0d3a05ba4cdb0d146868a71471798bd58222b030142f545d0e2f3166b243d61e4f8bb588bb0797aa7d823349b1cc3199a8b1438796a7eaec4f9eaa35c85a982b91865cab425b1748d72bb04f9e5366296e2d562266b73158219a5a9829b19a60add731d8191314244c7423b07a8ae4318ee4ee069997644d31157334fb061b11))
(br 134
(br 96
(k 7 11 0x325151158793e7b1178ea562145a885368b74b4fa6c64927574da29735193273b89b4faac95992099499471d22aa5a0c5793251b25030b055d061242d0641cb70ab4d96f418e9092e52b12b265fe9b1365caad3e15e2a91b3b42c3eadc7f96e85a8c44842d325b9b4faab64c0c1fe9b9d89dbfcab27e262e44d98b21959431264f8f7132275705cbe6160f5a1da557899b696424b93fc62c4e1ebb)
(k 8 12 0x55a165dac44b9311314ab0cbb12eaf36b2440d72081285171342df211a45b0c36a430342d92284b90ab15e50a2e264ee0685b2546204b10b157b2436ae57715058932c9558ff474c981822d1ac9618c9042dad3e485292161e4c49dc55931311525c4bd05930351828e77410a1cee570f5dc244f852c848b11d499070b2ec88a6d6240c9089b98c4c16e8326e065dac6120a18794b143154d9771310626e6f0b1274590f4489b22d421d616c37c89593e9b222a093e7fc0c4453693aec27e8640ca14451640d36c30931bd2ba891509383d2e6288c2d72b5))
(br 122
(k 8 12 0x5d8ab878cd89b2489899176b11764db0647090cd888668cd64cc4b18489b608a14444d8c951c2432612c1898558c1418409830f26260b25470985888ae498b24a1a2643ca391c244453191b0577170a38983d84f9ee87235d91313694c8d4227457c4c2968613749213310c62653e3dd0e46bb5880a142a6d3f1318a26646bb60c845d99a2ec97293239089dd241e4a1a65369f05913f43a0aed825051748ca0b044e94a264b14bab425e4258860cee8241e46bb8491320e142ab60c74579464b9422859b29040ae54647ca3918bb8393747d2e49cb72873560c259303)
(br 137
(br 124
(br 93
(k 7 10 0x2944f902952b43793e4a526b91e22bc9a9facd4a8f1568859fa1dd8288c8c4f89f2ae4f415ca3c78849c8485936f1334fd4a95a51427d0b3b926cd10b234ee49c2426526fd5ccc41030352840b0452bc4d207b60a34950de3da055ec5)
(k 8 13 0x4ac284f19592b3ac2c4c525286ad2853a57850ad4f61427585b0c28aa586d5c98a50b04b54f8c513e33a84cd10352cf1928f19894b50a745c8b950ad6569b15a49478ab4fa4acc99888926c8795a7d508c3193312e59a1f495a1eb911a3e94ac52baa1608b931450b255eab07d9292b3c4485e2c99893119240c93789f55a1567d26c3395a87b0d4226d2b262ad13661a84425028892b5092b98ae56a192b92b440992c515a64a855e10250e8288ae42acee28aabb25273166a2c62a2a2dcc57883da85274544f5318598af13a8c518a5ca2c44972ab4f911143150c345a7655850cc6162242da7d8af15693115a4852a242952258a0c68b18542c308b205422358aaf1fa8aae5922427e8b778cf49092178b161ea3))
(br 129
(k 7 11 0x1095ca8c445723c542cd088a4ab95593549462c8536c1222908ab1128b84894c1c31546a578ab422c7897260aad6e20f1114321146f10b94963e50b053662c744d5566296e18af1305ff2b0ad24325588559fe7d608a0c9c4fd0d72276a1a6de208152bc58abb1e23c59a28c8aa7422e2a83b34c1508b72bca3568cd425155c851bc58ac9)
(br 139
(k 7 12 0x1b489294648f152abc295e2284b915736b2662cd3045c89d27d426084e96b1118b092224453ec1a59111114fb050a1314fc244fc459a315312631d29298a7de29b13e50885c9d72609310b9a4a63276484fc9442d4aad15a4f992c50859f469a390b8e9933178a8c94931848b118ac990a220c564c845c83ec852d64cc442c9b9898af1368812c498a22b924a9898af15285c98a570b988a7d82bb)
(k 8 13 0x5d9e5627d1094c992325860f2f115ec93eab42b499788289767d5885354355cb74e9f593311326497614710b23a4b255ec513626cc3136619663a87894b0d5a08557861275872313b3115f1564a843f5761fb313259a2ac9b0ab24e62cd2ee1213398c2cc515798a6de230c559922ad432314278836aacc364cc42c4a1458ab52abc508990f24ca95e20da16e31cc4c542b0d92a3156498f614a2869998c2c9b315e24941ee87490a526e5b3158855858a14f6499f592bb90a547e84b5fabb2d4c922a524a17eb066226cc578855d1c62c8e1210aa133428d86142ab2d33166b241923e912cd988a33058b099a8c92ac26d42b513264a8c10ac507b4c8f2a14db0450d362c4c9136993e8c13249962aee429f))))
(k 8 13 0xf92bc7cb045195e2bdf309109212c12bd563c460c25370312140d923f5f2c319a5d8c96182859a142cd4aaac4250a3f4f142526424934faee56142c10c95cb34af1263147114a6915631abe46bb0334b996c44af418508bb57a64ab9185a97664c9c2e65a78cad270b13645850a2e525584b4ea4f22e16c37c85aa3a9b16a4a9424255a2ec7ca745dbc436b064a30450d02b55ca4c0da5aae5165d84cb04b54da7c334b94588eced36b719a27592315762bccd21266ae516137628cd2e64e494f88ea129d266cd4a9094747c92747582335e3251760fb516691d60ae478a12c536aac8e85cc744ab25562471d4db0e0707))))))
(br 97
(br 104
(br 125
(br 148
(k 7 12 0x40c43c5f4eaec898be5ca8c87a0611f81a450f838832068fa44a327ab6c3e7ea903d4eaa9369462e4a928e724b497c0d1f4889d14695136b95d896a228faa61e97088a0c9143d4a568b943c78ab4c951888a1e9710687b0417cf586a2287cfc9fa0715549fc5485dcbd0f4b94960ace47c8fd7d2f07f5492f43d1f4bd4cc628c7f13628d452fcbc60c7e06b7)
(k 8 13 0x28c86a62273038a9fc2e4955d9922dd4a5683caec5c8f1448f37122b3911544976c94f8a30fd9c8791a4b95da5c4a84aa8c8fa6e06b728d3449d6e49d3e4563e1158fa7e6a2ec8fa7e2221f2d13e112c12456f3147ea62dc5b9fc7a91596a7d1fa680fe4fd264f151422ecc1192852456f311074555335af886a233943e5e6314947dfa272a98684fd2e2a4fe1125cc9d234fd245b92e505395253f1f1525b8ff038a9d41771343e5a1dd0f263131531f7e8a9868ad0fd97a5abb0f256a749c8fd8f90316141cfe5aa9888286be6315a20d533f0b996a3e3f4a988a7c8fc0e2a87))
(br 100
(k 8 14 0x15e7aa9c3d8a9455033584bc842a457abe91a0c5454a7e371f0f627c47d524f95e532522766213a549fb594c4913d66aa78da161314fc6c579314fc8d0f5dc1c859273f449d153191b27a854e1166f27c12a6f57d6e5f1dc37824542638a9e2a751843bf426a7b43cb4a4a831508baf87b22e9a21e7b43c848d90f3d90f45ca55207d4e86f27e5f43d52871eaa72463e49697d0e9f5d87e857d0a43bf5f33506b42e0e536472d24e4d5f22a4a121a91a0943152a723ead10aa1a4c54418a720ca18a8ab851a1a2c5d8f62a5174d91c848aa4e28441a456e46c418eebb0918aa2cac9ea0d6a120d227b54ca55f13)
(br 120
(k 8 14 0x142a1c542854f0f11b4be9f03092a5a9f918f616e5495f4710392a2aad458912b4494a748abc9f8d89f917154b6164bd0b46c1dd3f235d8af236a187c1c26ca931462d064a3165a22aac9e492a2aa924a28662f90a93b8b7508529fe0646c9ba868b52d5f29568a308b20d525193e852530313e9487b22d0b43a849ba4e18af95264a0be8b246529ac284ea7b20e421ec4887d569428b94abe8e14529257d0c48a06c53a93f3150f250439f5593c8d24553f15f2354c84a4cc42458a2868754cb4153494b5033781067b48aa55f295d8a70a992a52af03daa559908a92dc8b94a861f13)
(k 8 12 0x2370720622a29c6d3f1f089a0ebb539212893f47e5240d111fa3a9224f931314fd5dc1c3d8754dc7d2f2312520e0e41cf923e838873d626a94f8a926c511fa4dbe43d5524dca64629c8d9222458a20c9185abc4da8e0c71b26d3ec101a5163da0c4b90d4453e9b999131360eb473da37591363fc3a9ee8ef5909074343ac543dc8489913459372948aa66ea110e5789f8d87ca52af11a50aa5163157646c54a360a1a0aa6268b22648d2ebb031a5c54a7e365d94e0e52d0b1770716e838f94a696152f524294abd7713418f51eabb42c8f87ac351f8da5c888a97a891d2d1b8fa34445129484e952633d854a427c9d441d527c98c89a3f298d92585a854f0f))))
(br 125
(br 129
(k 7 10 0x55b142f848aa53ea10be2d946474a91569f50b048a8c18682faa65215154ca55a62b242fa5a2a5228e8892a5494953e4e4a947454ca42c87f4094b54c955a4dd2344c55c44225464887f245532562bc48a82345f26d3e1129b5bb06724fc4f93748d3f3faac28b2f83a7e878886d28c912d48f8a32faa40a9a897e5e8fa5c549823063eb712a5a9234fc568914da7f15549fe52b9)
(k 8 13 0x314a115a629427ab245698a4548a89183ca5427a88e93e87a84c5788c915a226c5968ad2864af12925692d20f1f5c925524ad13d4952307083a5ca79ea4b0f509eb2914e47d133d53e4f453bd450ac32d47c899eb25439071724393e53159629dd5656492a443bab43f90eb929cf594c467ea904fe22915c891649493244a4ee4f973115a864887c542f94f3f25d42545eb2913e4fd3997a4a20e9f4fd564dc9ccbd072a21fd5a12e915088d53cfe53115488da7c9ccbc1fe2212f417a8a0bd455c453eb903bc74bb27c44b26924bc55a7e221532b75f8dce5311932f7aa9c878949531d24ec93b848a1f41444ab4fa85830d))
(br 122
(k 8 13 0x12d48d0f0da3fa4620ca787c4462826d0315b4dc6d2ec5968629071329e1e44cc526c46a9e472110f2ee1221b5125a91a1f0921f1154ae45490d21aa787844c34113354fa9c1fd1f54a06224909e4429123cc8c3c8b240d13414fa6d56c113e10653c3c54c362209b44c91a5b0799946a994891ca426d3ec12262068da5c3390a40d133ab066e07b2ad831387855a533729c949571391aa642a1212334bb838cd1830989907314a107194a9c44cee15184b14a1418bb44d0b53cfd524e42a5061526d89c24859522bb4150b061a1826b092314da1246d35c1c5499a41e1260c4e06c9)
(br 98
(br 131
(k 7 11 0x2067eb2464a1a12e911762ed22c981c247ebe44dd0f4392d4b89f43d5648cfd43df21369726a4fe5a4ce82ab8493f434f92a22ecaba0881aed230964aa457844627250be3bcb496cd5521571113e87a8487abdf217613ebb2acee2ecd6711373725b1309f5492213eab5dc9606f1)
(k 8 12 0x142445215047ca42a154cdd0f0a12bd4ec92125c92343df2156776490921a81b246490346cfd50be55e28491a06c91931b0f950a6c40d239c9238e903649062471148536ab54c7c5c9032ec87a46122bc4f95e5daac878853f55ea17c88540c5393ebb04fc8e4210aa17cabd921e427d5ec924a2269a2bcbb2f9370305f43d162253e5d84fa1f3d0792067aad57be5e211641c84f91f20f6832064fa6e4227f4721caf27e22ab246157239089f2b445c3df2a105095e7b48e424853d7cb245253d888ad26c48cf6422aca114a7cabc17c9ba6c0e4a2245f29e2f9064daecc996bc55313))
(br 92
(k 8 13 0x5247747c285571118222aa917626d3ec15589f10e9b182775a99303060953412b449d234faed0f5590f0914fb0487aa54245498aed922832323e3fca426c9f13ea1a3d243f8bb4d9fb315abe450976285564b616136a12ad0f24e236fd26d0b4bad45a89b2ae3e49487cb542a9192968be2d4c94b455c8d3e87aedf23044591ab523ea91165d97c1225aa7d4248e3e9b81c1c94aba8a9154889f13e916091f1f2a12a311103488a12228d4fb0451841d3e3ba343b8a14fa6d8229f1b2670744c9cc7d53415583063655c7e1e0ef1f14648c5441e07096488592f4d90b8394313c8e9fc93a7e27491222ecaba084da267f28689a7e971111b3b89bcbd365049b83c0ca18ee506362827755897d2cd650d1b25f4b23b414dc7d6b0d)
(k 7 10 0x22a5aa4687aa41164fa46b543d530921e28449e6f0d4c56af913a425515484fcc56ac92220ef49446865088793e9304f21e8b4393ea11225a9dc49e4a9eabdf2445290592a497a6e533d152244a93b88d1bca9358914dc9606f1))))))
(br 125
(br 104
(k 8 11 0x44488a0c3692e2f93e9522a3049985834da447a8e2f4915b2f92a4f50d81c9c4a5313698209194a635f2fa1e27e879b4a3a7e5f4384c9933148cc14fc4c4c6164390f42cb621a8aa1e060f24c52d7e92d54a1c3051a44cf29f8883f52e8391160cbc17d0f0b49ae48790f2890f2444e90b48cc4379074453f232f8990a9419726f24c8b887cb53185a1c48952b736848adc9893a53c9fa9f0396c5c3789128d3f234b84f96f392471116e4ccc582f5)
(k 8 11 0x113869dc4aa1ac90fa4abc460a1a27f1354c440972963b03788f12a622ad2066484fcb5e22064fb044fd0e55aa622c509ca0e9189129e7ea9888a91313693505fa9c36720db176693954a9d9209164a7c9c992a91174784c9948b9e53e9b07986a22c560bd421e9f95854d8423cda5acc62e07ec1e5e2a6172b0c1978b54e6170d4980f2c186ce40da4bc5d0d48891a0e9154ca5ea53c91bd4519822535108797ce5222872f5456b0d12e21c54a3e9e24445ad4a95689f4d82951b254a5eb1788849cbc17e7e25ca51524d97c2d54588c1e5e8720e8a8c1499272c2a955a3c584f51173ca6e721452be913c96a9b88a7e06b9))
(br 104
(br 120
(k 7 13 0x91a571711f0b24650e0625a948838a8c592a450f0c591d160eaf08bb148d91a0623c9340e56ff0a950cc518a485314b6165f0f98b92d859bc548ef0f0c590a4a98bfd0e12681a1c485317fa6c9692618a5f81a456e17c549dc3ea4d3e24448aa4b7107548ad254915bd9c94a167d0de21e8b54e2a4a60e21c93608b70ee41aa4f7430f610ea92543da464a0f69196b155f13)
(br 100
(k 8 11 0x10b91bd42a49157923246a97aa9c4bd0e5b93f7a9213f497242b77f8ff126b910b91a1ef547843d239c90f48d52f553cac7a8af2e448d5e42c5793f2348a1ef596881a4eaf24e85ae62a246af14996ae5fb072620bf3148e522466b09f35d045b85b9ad5f294c65a15e0af94a62915ba0c5492257a9e2a0f76721c48d5e6b10ec51f44b60e8ad24488af9abe5fa13f4c5061dd3e53a444f9f4a198a3d8a929e2a27649d7e62871062d2838a89f18a7b91abe4313)
(k 8 13 0x314f52e49181c1c628ff988f52427ebfe562bc6d062a7e5a913f60e42ca727c8594eb93fc28d0b478485398dbfd4ef51727a8f540c7a9fb177fcac478b93d53f070f5378fd7f8f92223069275136994fc4d1b2321a28b2383821cda60d0d0d25223e5b2b041ced0f075c83e51e21b393e5072b7f8c127288c8c92a3691a9c91923538b94845392e438973056f3941cac91c1dea2dc9f0ee62a1c46ae41dc83579254b50ea904fa34c52dcf21597a95e7516f3b2766289d9dc83a1a1d522867fa1c9f4cc848aa6af908754883a1d1a5bca6270f)))
(br 122
(k 8 12 0x16231582425732b17218a9f60c4c5885492309628246070710781a5d732d2228484da64b1908589828f11e11e9184c1e06264b115e0da8d47ae52a18a4db0423d324d89153c2423622244a384ae53e13ec50da48a3c90a3553230a953891aa42868354b14a790823c8d20e86a98890707790c4c5492146cac23d0738854cad0627e26c524630491c1e56a784895c3486a56a922f112461833920f5110786a8662d0657095cc3c2826d8988f0b147c8c47a5e564249f2870324e85c360e20641d134fa1441d134fc240ef09819098690d2125ccac81a4684c1c96a13134fa4424683c2522a96288b27c2169598b3498a124e5514252a4c62e45c8da264c6469f9a8a5a1f2b4261a9106d1539593589a46914fb044252260aa54ec9)
(br 98
(k 8 12 0x4ac9595e81b2421460abd4e2125c94e418871f284a94b93bcee570f25615ef94ade22bc57b245c8f94ae764ee130fa18c93c44fc242bde22a49f84cd42ad1e06346957114f8ab57be646545450b946c44a2c240954ba46132d212c92222ae4a1c53551612f181c1c7f840b051e48460a42f9578b9304994f841e12b913e47841c855ea908d57941478216828f548b90d6af4fb055615ea92829aa4296c2415f35608afa08af90be61e20f0907b4f45f4f84ad0ea90be9f42840be55f4125a84cc429c2fa7d222150e1f34f1f33d57c8592152872128f11621c8f4a883a1d520bec94fcb453843cfcbe3e496c5d1e4fc444193622e5a54d7fc9483cb51e23c5f26d3f030f95262240caba8af992883c0e5a2440fd223dc8ca5282a2a7af990abde313)
(br 92
(br 134
(k 7 11 0x44d2b23689a56a91092ae7646e2244d2b1229b49884c1c4bd0e4fd0c4bd0e4f9fe4ba6e0620d4344c41d064d92f42cee9313f11a5ad44992b41c6f4f92fa58a709741d223696a7793857a0ca71de16c903bced261272b0879dd0d1a165092ac95a26109a8cee0e932bd530f)
(k 8 13 0x48d2d12347c4494885891cb5fb6184896c2c55bf448dfa9f98cac88852612772bc234b54fc464614b0911f110775588f27d6b319686d0db3164c5c478a949c8fa085062a8f5a8a1c55930313e3f45b1694d9b51e11a9888f93d05564444f89fb3a862474349d1f410de7f923478934fcc56a879154f42468a24e133164be44784b623135aa1e04a5099dc3d0e5590f2ad234f9dc4f854ca50987a4e561135a8af64895d0e1f3b088c3e8689a7c6488f87a5e9304c4ef5f89aac578af1068f96c2c23caf558ab2bc3a956774fc8df21268f0fa4192747aac10647a1d6a0a4aa68e8f55cb417caf27e86c913e24eab47c8e0707))
(k 6 10 0x292a944489be488a12445522d5f323151425f288c3c24c496273f15e21e1349548848872ad0b899dc97a1e4c50f47a4c2464aaf7c913149a2c4413b5bd35222de8b2525e91c2606f1))))))))
(br 125
(br 95
(br 120
(br 129
(k 8 12 0xb78f892b062f1d0ce182678f8a2a5b1f2ec7f8b830682ab0a38f8ad3f977173e88921ef921e56a02b509b3f65e8baed0f130ad839018b9298786725ebb09499e3e1472987adc3f9294b5255dc5e260d1256aa56ca4aac044e89d51c964e25c275572714394c5c28d12b78ea949793b93892c1c44692324bb92a032f4391f14a405827cc9c276993264b075584d577490fe1fe1e28d922544a8e2995dc942264b018b82158252c04839f264a5443c5192ac99284a96645d0602895bb342de522de4a16e8916ea510187a3a9797849ca5114960e13a2d4a3449295292e9315a528d1495014e9fe4ec3)
(br 104
(k 7 11 0x10e83ccc22c45a1d56528a124c7f61c9c285565994a61c3c2ad0709b45ade6622c731011fd26a5938ff2961ec112f3fd3627c4654b01475265982154a475432743d869723289a3a1015ba6c256ce8093ea58f8c927e2e2743049d8094d45d3ea51134f94964a02c3938a530e1ea325e44d0720eff4991d44e5abb)
(br 124
(k 8 13 0x23e47d92b71fe18a5bc7e27470a55699244d3f1705aa1e26111538895aa2d9a4653561cfc29cb5232cd458a7294e61920faad50a2e2614a9f13a5aab4c9498368fe9d1429708928692b56186f30c4e844b0ca4a94b6535268fa7c929268f87d30d42ad095a489347e62c951c9c24e0e1372d8b9174659a4444467f2f8994b23228d2b2d7faec8fa52051c7d4a61ca53562828d42c30674452acd9e8a5a4c24d87350a38589aa8cae41c9749cec6199b1104bd56761573512b3d66c7e330f)
(k 8 14 0x24f311ff071274fc99c1d164fcab87b3439a5c41e5a8893127ea541d26bb0bb7f91d49c8cbfce626c97c75272928cbfd2643cb5127a392697618284f24483c913334386328d32ff12e5184ba861ec39aa7c14a669ce1e4d8669825d24e334fe335115398c27e93d2511539cc2d429d9a893069296896c2c97a9e7f1345850d4a9fb349fc4c5292a464c514a95a9a272d12a29627115d8950fa3fccd2b466b2489a7d12404c927c816082565abb2b44665a9f52d2c8890114b199dc3c9a925405199d8cd27e5a3346694b010fa52a7c2259ac9a4c9d4717066b256e2b4c914a9f1927f8b8874ac147192665aff095464692665b175d88729450b0c8c91f8099245d76cd9f91944ccd07f24d872919a275872511192c5c30d3b3fd2610f118588cb363f2b1197f8892852514319668a161cd61eb3))))
(br 102
(br 124
(k 7 13 0x47c9f8935dae43d6266192d5251f518c324e562ac29e9229dea465268b1194c512205724c52a205eaa364919246255472d2165ca32931314a9724c982f55d851cec9347e0327093033c7cdaab5c88ba04f51275590e4552d8bae57649c3fc1d15648b747c1fca39ec5d2780c0c88850e5b41449354b5115c81c53a4cb0455cd45193d8fc45ea0955cbd461a9abac7d118c9192571147e030f)
(k 8 13 0x1928ca033323e47e3223b4912f1f808b988bf42863212f192e6221573f1fb4d80c3c14620576b9888a10a3a588b9fc040a745c067f117e88b28cbb2e422cbb28e9222cbb182a37ab246487e96a8b28d4319029d1260d25234593b0c164d25470193839947014461f17095bf63212e22493968974e8c309da3aac8733c661e4fc47d179fa248c85363f1944c3e0210144bf50f608a111747d3f80880a32a4cfd42fd1ea928950cea18c92580c3d92b30c32ae4a4550e0ab60c964e24ab345492b056e1078e92587a848ba466084aaac998fe5da6e0eb9888545872f059c465e87023592b3b692f1833d15651cfccb170da2ae4619c51a254a28c9327a92aad83271661469511f33acc8b44897a76b328c8b60ade0303))
(br 126
(br 96
(k 7 12 0x5da9420e93a849312f1f98a22b923a0e6b98891329296a22b945c5c41d174dacc22f4980894b144bd3662d2497a2e52c063a4444bd279ec062622f111265b893aacb736ca573031038ea1e2657626489a031f081d263b174d840d2f15649c9e931d11751c7b28e85a2f2b2689f2eccb2d08d49a3f3105bc7d568bc4572d1)
(br 93
(k 7 11 0x9f2cd0f2572714b1712393c0c8091d49c96c5e32b11072ce9281b241dc8b2072745c525038a92f59a1e2648c8725c4b60689c5d36d112620e9344410730cc65a88a565625425d17118b825d17110da8389345d234bcb5a2101445294bcbc91c9c292979692325d17172a268c1e06b9)
(k 8 12 0x4a887a3b178ca842554a246c3508952069b4cc0459850c0d86c909f8f31f808c927e2e08b9e53f112660c34b9b65e9aa4648d179fc0606b916e8b8891e4994fa1e25eb745d3627487a84690a1338974f9e4978a11de7e93b258621f1f0ab44932572024fa1e970a6cb5318f94d97adc4f8674a87f25d320cb0126a1b692c9448325124bd2424e93153cc9c4453e13fa4a2593175cb4408b8bc656244422ea55253e59c65420a53c8a4a95424ca7c97a2e87843c4e7eb3292079a4a9626618a4a94c38ec0e0221c43c5c22c38a5d424d60228450a3e9998881a1d1788a7d72b5)))
(br 96
(br 129
(k 7 13 0x24c87bd44fa5c26e3a0e2930b58ea6d721257ca826d15662c3deb0709b146c58f8f511631ae4a19254a4da18d469b5dc5c50556498c92661926f51d242eca392be5ea10137a8c8f901358855daac809f23468293528ab24c499651f5cc9c5186745c33c7c079b498c4bca65e8b9298fc75362671d2ac468faa352842b2487a4af97a80ce6d44a6c3e93b4cd1f44a8c8b11d4050f3c8fa22ca33aa4d72b7)
(k 8 12 0x24a22cbb28e63171172ed367facc7f8a5938ff0fa27d4b2792be414999947314f8935d93349c28e629b64c34939332edfe28c4fccc0f3498baed3625c8b9327f28d4ad10a37c9a224c970afa0e935a8b799a2e5624e47e6651b463a2349723e498935ac9c4b916498b647c9368a233308ba256ea34f911133838ff1a30b93a4d76b91723d5661727ac4452973018b852973011274996e9dca61a4a4ff2b24cbd42652951a9445893bd51f5584fc9d0b2dd46b96889716651a3c7a9728b1768a85dbd4b9968bb2268b17645a4e4e590fa7a8a325693a529352889a2c3d64ea3252935cd2c12e9328d4a4b5ea13ea325a935cc7df30f))
(br 90
(k 8 13 0xff49a22f92c424e83a05260e231c5e22b914254452a26b10b34369a45cb396886966ff30cb9a8a863214220632a530c28e2eb9888284935ccfc8ba94465124cace022051126a8ca84a889316e2b28730e6aa14468b0125a8f89aa05014987f509455452d22e22b97cc3c5088ea245289f4d9495ba8445c45c1e8645d074dae62204d96e9fa4a8421d079a826d3f2d13e8b5088b4b622b97c897a5c4d65e871455c84bed31d4f5454d8b99ac5c4990e618439965f27169529457cade0303)
(k 8 12 0x11944447a22689f2f507a917529663d4a53fd2b19588ff3d5f22329f45d722742869d7cbd425d0e55ae5a32d1f222e9b2461e62ef5688a512997a5d2345c68c1d7222e9b44c7c91768bd43d5f2282f568a03274ec0c2b450d0e8ba943fd2681a65f210d938ff49a5b195890364824dfe8722e9b099a4dfe49c8789ac42670724e83a4dfe0fb2789a75a2435173e4d104b69e9fd8525253438bc0c6890d12ed14990745e0640cd110e5469f17889e57315))))))
(br 135
(br 83
(k 7 13 0x50cf6524ae222233f8caa44fd527c888aa5eabb125465521199faa42da364ea1c7ca8d420accfd527ca1e22f10738ca021ea73648788970e64bc6ca0a9a9d26a678ca844653550b2566284f5141089af90f35043cd6e221eb2a0cfd431907aa333f43c45522324e6031f44488bd5f2cd24a9e9ea4f444c94f54a55240511152cd9589cbd61a256cd14288a3f3d3d5f2c1)
(br 75
(k 8 13 0x11944b345151223e8966c0466bc421ccd4491143424d0e66c64e24452aa90f54059ac11767c89fc44a8a2303548871527cc443cc0de2c523216b194f88c90b78a1c4d632cd598cd4a8a31598ca7af1305f22233d3d51920e788958c9d431622254c509d66a0e3246449a173d78a1c4642d4e33db6a6e1c45f20d261fa5acf4c58f92b2954a842ad030b6cfc62a3f2b1130394aa4f21122267ea91113d5569f054ca5127ac0d4609a9e65abb29e3cbf52a23f07095c4495c6552fd2028c91120e8cc7e3646449c44ceb52567ca221474f41e067aaed0eb918247d525d85dc0d1f3d4ea1827126e7a97c8f55894d1c8f94b81c04819ea16e54c0e52b95191f15223a4feb29cc7d564ebf44a4ab968f54eaed2a0be4aa6f4747d0712d40e8e5663efd28e067a3ca606f10419e5724eaed0ed1)
(br 91
(k 7 11 0x254839825daa45a8a160c343c4a9569721ec93608a12e45c976c147c0c20d523352a0f2b52ecc523ea131854cf481c4c44a8c95949274a52d18c668ad5dcac47c0d0ef90953d90e418fe12a44c0d4612d4abe44192b075d8832944ac5b41a8447cea9f0fa44a8d82d10498f13fc4c24cb63fa5424cce3c4fe875495f093338f93fc4d821fd013c4c91f2c12322258288aa59ab3)
(k 8 13 0xcd305ea345429b8689f2a19385096640e5eb53043c5667cb344a92f255a2bb83a3c11eb95d96a60848912c55185c9e481c4c81a8cce1a3152241fda2c116660a06675583caa45c9a22bb042e4ad5a9827f1e2968549d4ab2e8c12a4f2679b840de2891e268a94338a3238b52ed1ef923e47d035c87c9a26750b064e17215c933385cad48f926a9399e49502ada23d5732d4aaee0e17231456a75e217d153e481c1d522b441c7381ae454a327ca856b471f22e5667f1722226d1a31541cf9549194051117250be56b1f0957ca0e1ea6d3e51e1eaa91ea96b443ca5a889eab92faed0e9f))))
(br 127
(k 7 11 0x2a4f93444c5ea808f568cbc689f3130a4a5da28990d09f5c86350be5460f924d72a31527cc4c89b45771501cd4e4bc6e020f56489fa8e32a754864a024052f1b598464ea80a5c4648fc064e3d636a77cb3449da27c8a713e549f31b25e66a5c1dc637ca8d423342853e688a2a84a75499b270979d5a2bb062943277ca8e9212e51aa420f7154b1466ace5af1)
(br 131
(k 8 13 0x152cd048a84d13c8d1122a14391966bc47897213ea3a3ea98c8954bda2fd0a9345fa13ea1345e23e4a1668608c52e4a48c99ea855268bf45094e29c5395a8f7c9a21ac97a4c2a69250a9d3ef139c9c9a9a23e4a9789823042d53ef19e8f14641b5eaf966c6c8d8a93362a4d5193146293f56aa45698af925ed1788255734912d4a9494b65ed17eaec23e9727d52608a930435bc5227e9113c56a1764792ed144496a221774592bc44997630427972b52ed1e2a52f299789d07e9acce2442fd1c68c7d2ea91925095a5cad415286cbda251c8da4f5f53c54cfc319372f5caed0e1a32d0d196a444baa468bf52a2ec495e27ca3d9b03)
(br 91
(br 147
(k 7 10 0x12a9719254982bb0b9285830d0b903bc7d46a1608c513ea12b5e20c951c7d9af911e23c3b9526d23e47a5dfa22a7f112509134044494b493ba8c47a5de20775493e7f152bb25c5094d3b848a02778fa8d82d105a9527f0d142a3ea3448a153456bc4d15295f0a4a856b1f7c85dcbc94c7cd160856bc4b93444ea3ef910d2797268b051f03)
(k 8 13 0x446563048ca5da20a960b4576fd182ae8da5992a444f5548a6bc4519763d4fec1688f586c6c4450eaf8f12a4b51a27f1a2932ee5220278976630f12a4d13f977295288710e506529308e9eb292d9fc64b356625c6d284890ad0fe8989bc443576d121a59b269a2274d18c26e2651ca48985c9a259ca63a750a12e489a3ad1278d12e5013d427c4c508b62ccd194c74ea931294d885226913b91ebb60c0c2ccf93452e27c5492a305661e4c168a5dfa2cc5caa49513e5482a4ee599fc4fa8d82d122651859a5d9af98d82d6529c8fd4e4cd59856d062ac909c913a0c5552d12725a99b011464899a25aa15abe47e89b344f266822552a10da4fae4d1518791a2a34bb06071f))
(k 6 11 0xa312221e8a27ef951c6c5182a4c92450130546f9938a918264a0248be636cd12b8d94660843c452923648d299fc6552fd))))))
(br 58
(br 166
(k 8 14 0x16b091095485d95f137cbc46091b43c4ab259a485e30107cbf54264886c255244d6a608f9236c90c98da1f0166acc44e1e23687c4d8241d2d5dae48c9f225c89b2490be6060a98cbe446552c97e844c0c1424fc4d5e14f1351be48386741ca320e41abca789aa5e2c504b542a9152c9819130f950c0c89c3d8221e8cbe41fd66c93048caa59af512a314bb2a4f22452128290aa454bf4a5a2690b0542485131762ec8fc6d1357bf63244c4a92e26d760ee6296f1357c0c41d7647d5e3c92b47e422be26fd649272ed0328683abc3492279206538a795c842a4fe458b75da0628450c6b5498a50d144e9f455cd61dcf69157c4de2d1192324d17e8af2170f2e442e1e81be56a0b58592d44be48091916f214ab259a464a49928cc8424f07858aba8caf89be4286564e95ed10b789c0de2bf)
(br 184
(br 95
(k 6 10 0x3e4226a32bdf26493368bf49392164896a54897cb3441e564ac9d216af6890f14622d5f1308b5794296c2df2f104bd0592325a2789131371f11f2b42df303)
(k 8 12 0x7cc7c20e3225e3ed11824b8d157c0425c87be606232c5232d17e8315527cc1c4b9364750b478d6d178cf47a9a27c9071f259a0eaf8488cc1c8cb45fa9521640d364354e1faf9193038fa8c2d4f130460a860242c8cbf4bb26f033c58a0a950b05eb2111b8c8878af8dace021527cc3c242b354c6495a3225ca78db25eacd1767e9010af6888329cb354c645794ef98790f1f25bc0c2a4f97ea8c344f2485528c8fd7cabc243039b8b92a4f987b05423347aaec668f55d84d9674181adc19af58792143d1b1eb3f51976a714e598c5344b3238b3242c5344ba86abd920bb28aaf83ab414f3f41d52818bb28c92abdf2c50bba491b3054228a8eaa49123a60922a15b94e47422c83549424e9232557b45e313))
(br 175
(k 8 13 0xf534486a3c35c7c849e29b21abf0a9254d1538a314b3b966af358b341c809fabf45868bc5363d43353d7cc1d772317e3b8f13054e0d178abcd64d8d13e45fc842fdfa78d245ccb45997e3c4fd182b768abd1629cc5484579eaf90f13256ed15dc4c839198996629d1f0af47e823266313688a31ea3d50159b343c53153c4df216719404f50b37ad3c4c4b35b94f1312e538ee15ea12d4c92729759c7e431b1ea689522fc54adc242a13c552608f566a9ce64845fbf45fcb5164b41f260a9e1ef55d8c50fd9eb44951ea3449b2cd6e1a31f3d637210a178afc808b37ab352f2b136599f29090909b51b261a15e5492b78cf425c8f95a3e951362849715ec959c85a213a54982d119ac911e4bbe42cc47c9528d529b4bc85ea2cc8f182136a1688459374164860b45e2b7898f124224b15a0b2489a3e95be57f03)
(br 142
(k 7 13 0x23cb329e1e2a459abd4220eb321a81ae56a15ed1788cd3c57e48454a128ccad0317ed14b8f5404d128440d66425035cad4bf2130f0d17ec64465a2f19792143478b4419d165dc4c90c6c2856a7897e47c78a84f54bcac5aa1e78c0e8e810d1879424056a7890318aa9142b30a978b455e284f153860890a8552f52064652154b1466a42958f581acc136792a5e28cb452e2e4d13c57e51)
(br 163
(k 8 13 0x121434d110f3c519459195dc4c3c5a247e431b25a848fd8c92d78cac8490f689e303242869a20ce8b1e28caee261e2d1486364251925a50bc656424d13c606811a4909a28688b14ebb8984bb45218d92729cbf20e8da5e562cc689ea97819213450d0af458a75dc4d1b24e5f94e4650941d1b4bcac5992f03199213445dc345dc4c2bda31b0f54597646d073d52f2b1663d52f0337b24649e241a6e2ee1e0c93c55a20c6b50aa4fd1e250b155e2845da3695b2495bc54e41d032d6466c247a0f2b1398fa571b4b88b15193cad7e1070f18a59a5c44e063f55e48582a11214c55a5cad44f513688a344d8af12fd3ef9)
(k 8 13 0x34454c85014247a854c258a509732d1664257248602b51a2bf0bb305a21eaa9166d190866acc90b06022cd0d84c3c25d524ad2143425e1eb35a859aa59a20eb920e4bb4577190a1408c59084ba0ec554a062a46092ea111354a72af2262bca21771317657c2cd34924b0368bc43c58a1099fa1f0b598a71ea8b2ec3c58a809ea9795a424261a1428f95efd09757bc5a21dcb32fc4d97e30566b71ea9781b24f9))))))
(br 166
(br 49
(k 8 13 0x10d3d44356e4ba6c68a1a4aa7b3719b1f2424261a68afc2fdfa5d8a93453d2fde22fd9b070c919280c859a3e43451917ef9a5a7c998a1344c590b25fa0b76897e8b2027ca8c18a80c8696af788bf242a726e4cd6e284f5539ec7a97e8b87c4c5f919938c91a25fc4c23f4b4b8bf938a725cd15dc65fa107998d12fe4f4917e62cb5e20c1202cd53a84142a7668a760bd61f2b068a269f1e3013ba4e1825a9e2770bb305925a8d178a6c7899ab35b8d14047acac4059ab309f325fa66c7d2e3c478a5c25d66cd83828d22f113a48b2483a022a4a3254cdb2a845199a28ccd64c7c24a9cb251966bd54f1b05491360a85f211f5ba8428d829b648f911f4ad1390b249b96ef16291524a89bc44ae422be26c96881e496a2626f1424898ad8fa56f911628d3695b257f03)
(br 40
(br 95
(k 6 10 0x90b2413ad142bc48690f47df2b523212ac908b8ca864225ca33d5f2cd113080b3632a1116c9908fd10f49c5acdd030b7c864bf5a2af125789f2256f9878b53c55a1ad2b16e8b26d9303)
(br 91
(k 8 14 0x1e33d52ccd484599a2335f247e431b050b45fa3d61e66cac106fd5096a4dc68a62455f2316434b6488518a68abde228460952f587c4c9ba562d490b263e16af93c499b26270307ca432d508cd0fd68aee32254509528329c6099ab38796a434d10fd68a1a90c4c689671b039a9e1e345fa66cac3453659c0c54a1a236cd59890bf5a20778fa6e062a50d09566accd123e89c0cf75327a21e8daed2a2971f51a421a2fd2430311e4ccf645c3e2612ab366be59231454b45e269172305423345cbf6322548b2a4b38796a40cb324289b45e2a5)
(k 8 12 0x40c5c8d1508b989b043c498be626b520e2b67a274ad89868a752abb2023c58a43e1a81a8c40c3c6322d4f185be4a9568c90a16689d78c04848a9789fb075988fa32a9137878fd50be4227217ea06c91033e51e48bc58a2427ea8444e0641c4ec4dfac91061ad5247841cbd21107134ebc5a2af1194ad1f6292b689032e44652154b14629525c9075db44f21ec911a27ab24af0d13d65683aed2a43501081b258a80c7d461927a90b4ac4e9131b80acd9a9710f3257643c7ab258225646d6647df3010b33e4a987bd59a152485135991368abde2a7)))
(br 52
(k 7 13 0x7e880a84c966901325e2bf064a1f01669fa848c912b66992bf90a5443cc960c342fd92315e303087c65ea232f162aa4608c96692b7891315a80c2d5e12178c044aa5690b26363c44bb26061fc335215b8f5257014bc2e1eb32324650364844d92fd578a1608950957ec644ad075492ac95d812f3349e9281cac4849157c04bb0af4892154b25e2d1)
(br 100
(k 6 10 0x8dacc89c84609770d1fa2bde2d10f13352e5dcac629a25989b5fc0c8da2646d662a6563164215f0f4261a15efd11357bc5a281ae27b)
(br 160
(k 8 13 0xb9484849830d40c19b19509825cacc4ad0f2ee1a83aa45097e1e4892a5e2d1172909093061a818a1304b9598a13c4bf689071e2a720e4851995a5d52211093061a81889bc433632a1304b95990754895976fd40c3c91254bc5a20b9849830d40c89a1e959018dacc609032bde21e576d121a68a0ea9a98849830d40c19b19509825cacc609e25db44869a283aa4424c186a060cd8ca84c12e5663c4bf6890754dc4426f202849e260972908c12425fc261a81833632a1304b9598792847ec64bf1122bcf2f16889f9770d41c4a89790b45527b1724059a609e29090f3045c97f0986a0615ea12e56621e78b155211254bc5a2a5)
(k 8 14 0x7a9425a8a12565daa4d18c889ae44bace1e2a4257016688989acc2251989b45e228459bc4b93457e19aa10b3508bb4bc642a57225d670f2d45698a113133356623244c4da2f10897897268afc8a284b51a2f10d19b96683abc2a5e2a712a5188dacd9a90a5c19b19509e25c9a2bf10841d2f2d2d45c9670f0b55c8cd50897548fd68c64549133356644da2f1059bc55a3c60295afcde3d8c52e43458266a84b520268afc90a124ae030f0b55c8b5166cd5092b549a31920659952464bf68bc54b71))))))
(br 49
(br 184
(k 8 13 0x9b0cd485430126ed116a7ec7c202c990909869a2bf1e2668af3357f07192119509923257f2166857c645195ebf13d90a5a34666c97e8bf232a716e3d4304a9a5a854e7b1a25fa2e1e18a68a143d91651a8462cb422e6e9f92d18b21a5abde313078a854e2d57e099bc60e19a8f2fe4ea13d5162fc49e3252e3efd24249ca15fbc480853c65427ab352e2663344bb054ea1064942a766bd61e34429e1ef55dcac60833497598cd53a851f808cd3c45395ec91e266a5e0e44c464c93c626af47da221eb729c53a028cb346091966a5c44d8229d9ac97ac6c2429b9b864bd4d19585096a28d92f98f82a6424ddf2a10775796ec90a15b8b762bc62625c4959268c5492a3e95be57f03)
(k 8 13 0x45a3c2bcd71f10d23f215b91f1ea80c852e9b0af80915459a286afc405153f47cbc55e1eaa7878649e2af358f14d878cdd0710a19278b455eb745c4c53a1e0cd93a0ea120ebf25ab745829e42c11a25fbf4344c5909335fbc4cd4b88521ef55dcac8384ad42770c12d4f17c9a2262f190a6c3064266acd6e1eb2b12264c7d07101255924059ab34b921254a3202cd23289abc669931f0c9608f9143193259af553c6c2429b9b84dadc66a3e56192d116a26d92f98f87716a78a3c26d425a8c578860a6d92b78991d3244953764c5447d9295be57f03))
(br 129
(k 7 10 0x42464c842d612608b764c343263e2a44da56f19e8fd4a88d8bb5ba6c5bace42d111a48542484bb4b8cd64bd43c44db24ae338ee3c51e1a28b26cbb5bc4c44cce2d49719e563e4f15684dccd374ad92bf)
(k 8 15 0x44c3b94e50ca13167ea94342787ec4ceef90af78982d12cc17ef9434d193a661137c9a2af2dca71de966b113519093c6669b1662be0226eaf688a12bd7e2fccd8390134486afe662fc2fcc97e9e3491fa3f57ea14b45f90f152f13f478992b768abe268b1ea27a66be4d18383156e53c84579217abe4254a757b4626bb19a29e263c48ca02cd5989b23ea309cbd50159b34928f198c4df247c9503babe8298c4da246501232a73d47ad3c51cee26c775b9653d54f1314e3b8c959c7e431b1362fc66a9ce628496adcbf458f152c9518a5396647d6e1e2c5344f58dc84bf232286027ab352e34462cb423c5492aa712a9787bd5772b)))))))))))
(br 99
(br 125
(br 97
(br 122
(br 141
(k 8 14 0x5b8fe850fe9d0fe8f14a4e8f29b13f9ca343f89fce51a2ed4742aa45b894a15522dc9aa52a94488546844a744b5294e50a192a344adc8ea724a43ace50a4a4669473944aa4548ba4287b21466adc44a8e728d2fd6c19b357c85d952cd3de723de52484f90fe5d9ee3368f3913a41d5329b692d17679c845592e0bf5f5194d0bf5f48429bdd3e7fce48291f4fd4729ad9c41129d1e6420fea98287caac44aa59a2bc4e9127f25c4e99a8aa3d620be17d129f26def37136549051123fbdd4a0f6a94691128c96ac494bdd3ab90f342a221e65dcb43a8ab5d99315948972ec3d9e45dca479a264241c5dd0c4f976648a23a9e67f156518da1eca366a3447d469b075324da1444db250a66ade722ecf312d388c942ca48ea53110fe649764fde60eeb723a7b3ace55295)
(k 8 12 0x2570725a60a0e30460ade731f083ce42748d9cc46522bf390a99cb263ef710b88810f3985c463e13a7cce40ea799cb063a3e4c126a8590b9f8cd7cce44d54355c1c4de722ec5d5634742e92f396c3c4a5524fe164ad371ef431570b095214a2a98888f1ee4b52951864ca50aa98391f25ab11625494a2529cabd2d4ad2c4b52a4e49ccb552cd28ea1a6294a3ef75b93f2bf1f07513e8398bdd831513f8793714b0f1fe2568246ce56e0794d9475f089a08a21069f25ceab7055a7e6e0f27f8ea1f436083fcdc9badc2ae1f438883fcfc4f882d7c505125287960dbcff3743de721))
(br 136
(br 74
(k 8 12 0x13f94c3c48dde41caccfe1e50c8507f52a3aa98d81b50e16e8528cc5ef390bb176ef818bb16e9f53dee3ccb92951d13f5da175987cb48fa6e50d499f8a910f3dbbd43079a6ade9e8ec848f9722731f4b8b92168fd667e21d05476461e74b2363cd648fa7f0510e82bde62fd2369fa5aa592d8288396e837b8a98e85190aa1a6c2acf651bbca18b928a0afd0837b95e20c8596adc8295616e832b50ea9a7c545b9061a5762dcbb4388327ebb558691e43faa5e6cd)
(br 82
(k 7 10 0x1e6ef21e42e7e48477c563e23f1b1df150579691594c3e8ea312e4850f79ac490a2a4fcd613ea93bcb73fc144e91215a87ca50546bdc0be7b1fd1a23a79a34ee1fc46e5680c7c55c3d3646479a34798af5b9058c9951ecd)
(k 8 14 0xf73cd6e4f9295192155b0443a42a9146107297b8f948d0e9d0e248c7bb050746860a0f3748cf2ad0518f2ad7e846a8d8215e7ea076710e57d2d3a304608c13cab48f8f321e9613e63172877ba74cda29944793620d523e55a1de9fa6e1ed438787ba1d5e831de57aac318cd5592d1de5cd0d0e654ec5426c3fa5c835485b9e55a4b4fd1de5cb04358f741aa4909fa2e49f6092b27d525f296a7a6eb707ba7e8354b351b0507ba0ab74d8f34153e514a299a650ca3dc79b34872c8f36d4e84baec874144fe428d8834de5af358846890a2a5541db43dd0f41d64839663c90541d15523e4b341c4c67290a2a3dc871e68b372da15e8aef1622dd0f909ee82a0d5a85)))
(br 129
(br 126
(k 6 9 0x46c4c4c113b1577cac4065a54d4f98915256731f0a0a560e4b90560c9c41d764e63f2308796a362731fa698228ccd918a49724ac7e6213b394c62b47)
(k 8 14 0x11f08f38c9c4d9464151eef1de4566e938968a36099457b242465a244ad25642798fadc8f966484f73391e3dd0f1ee87d4457a3aef3d9471f24c4a3c55df1f08f9c4efa6a627cc9c7ba8f235183587b8fc8422b5f8f90f17d15a3a8c8f8a326ca98abdd821213fcdc56549a3c3c47c9c8ea4e12295122651f2793068e1e43a8cac114af9456bf1f5bce424282d7cfe1dd4f2bc4c54d4a52a829fc2c50518cfe12a4b5da3e4e57d310a957cdc8a9390a926e731518321afa9a82d3dee565310f9a3c9c949210792456f01a6921415827c8a2ce62b5f8fc6c91a3a948256731d14729af82569e9bc5496c8c2b52a4ae92256731d14617c6f4aca55247c3dcad375b8a6a14a488f5ca8c2ee9a536628eb349c8572ec6b94a564f07))
(br 87
(br 126
(k 6 9 0x2b456a142b5829f105569628f2464d490c8cfa29248e72f7a29232a490c563a0875691e419446d93a7447454a33278a9492b28ecb4a4c9c4752785ce60e1ee8fc64a0aa466ce64695)
(k 8 14 0x950ab528be2ad2b0b10f454ca21501588654892aef09178887c84f78a8f743cf648478a431922a909e329528808a54ac2c485662554a7c8958a9fc43cf73d9662562aa922a10a75455f24550f3dcf6ef9cab496a5249d2d4a54a4dd274a62a49d290ea4752a23a909d52952d6c4a61a52be48785b2534b9b91d8fc56720a5254f79ca5a8ac7d3715a4dc8348834913154a866cdd492554b27a6adc4dd6e455de4fd378588aa8d214164e25a2ae4e94a8c8a90a528793ac8494bde864748591577a8c3cc8491a52f79cb0420cab6684162a3fe333f10541a92534cd4ac9cd64652724eb78f9150739ba925252b2785896a73192dc752469bc144a8a79bd525bca5ef0713f49eb617c957b93f49cfe56c7f21ef796894adca91055b905afcdc93890ce5fe304ae99a9ca3ebf012325496e2dd1e4fd153fa563f1b))
(br 143
(br 126
(k 8 13 0x4fd4527e83ce43051a4e8a93a8439468d275921663dce44d56d6c5596e1ed3a1159cab4a3a72a9182b74d89cab51e1159cab546ef1824e87d08ad7d928507d4fc14828f758e6a8e9d553490b12b49d9a9454e5353a8cb0109712ea39a89d1f62a25ca3328791461ed3a6513b154384ba7c3053e8d08d1e662ad82ae42dca2829562b22ae727b15998a7251568ab0f25597c43a0a55a5d3e1a4569395b9e44feb28eaa4ea95)
(br 141
(k 8 11 0x5353148454e63154148292a28c9512aa946ca4a09393060207f15275b5d060a2ba9541652295157cc9c82a0e53ca9a9e9cbfeea4544b87748a941dc631c529ada146487e94956952bc64adab222a952e44fd6eea082a329fbad4c5153e25c9f7fd6e0e3e4cd156274913354656d6c55a54af3511a294f9454fa48451c551214d0a28c599f28aab49ba1451879609592a50a5f4d8485292a5830520a5c9394c52b150f95690560c04fe20ac1454ac87980b34455626692918359829154aa151e25425672a914654a6e4aa44548919ca6e4aab44889123d9a5490560c04ef5f)
(k 7 13 0x4c549b1c851506d2c65748cb496a328abdc4c60a809493bc4bc06422e4f95262ac122a1ecc90f65b4e8f91ecf2455ee4049d13a2168529a953cc8442a7f0f232f704d9de854e8ef325ef155185496c87a15152429880a3754ac869a215f27922af75b87522aa311a1d4f32122af760ce45192d28a9ca8c9ca544d5f254e32cd878b72bea325a9f7b8939538c897549cc9aa8e2b07)))
(br 150
(br 66
(k 7 12 0x2ec1c647071463053e588bb28c2c93c5441d274f88dd1c2f89528aee9e1c67e106b7295df19048cfcef85a2a3e61e1231542d0f5b85d93f0b1670f7ea1c0958aadd07418a7c6d074891b41d7641d1b87ca483a364f9492a656152fd46c4fc1d770526e5249ba932785a3614a4fc9d4f3be3253ca7a8f19159a3a1612e955dd261ef3)
(k 8 13 0x1074dc588cd4a94b271fa939fc3cc52c65059386b0cd4a95cf72ee0e12258995051ee3fa947987f489215da56374f04aaec9119af3859073f6333f12a3f4c15589117695518799fa951e70554866bcd4aef21e3362a4a843d76957e91521f1b1464ac1c1ad4ac19483ca7c80976a3304b114628d62cd0cd2460e33616334918ca942ee9e1c60e2c4bb7e85d9b479176915ba569a0a9959275dbf49ba9f1b2562a53e11a4aa7d7707828a510554963510b13286b5284bbf52ab72168db34295621cc8985858a54ae12e955dc3de66921e53c85cfcef27f0f9c8a78954fc9c858a527ca6a54ff373bca18f9456730f5b8a910f43a34a690f43a750513e5d90f438bb82a55fa42d1543d056094f13e3fa17370cd4ebbc85cfc9a8b13294a42cbb4ac3de65b))
(k 8 14 0xb73cc5dc1cc121629632f127e4dd275b9274fde61d4a560c848c98228e0ef7216254a93064efd1e63ccc11773f95a4e918f73f60e0a9275fb2724e27cc128c4a966254be3bbce7e28c9b7785bd35ff21858b73cd073c441656fd13983bdc2ee0e7c866aed2e52c9e323f50715258a0c52952751622de964fe0b2b0ce32a33390fd41cd24e84191e4bc1d623f50754aec3dd6e7e8a327f053de0ec98a8a3ce5073f4a39393f5075d9217bd7ca38955d89d254a97bca442d358c90b908bb94bce1e85)))))))
(br 121
(br 122
(br 144
(k 8 12 0xc121ea32548e83facd1aa915f293270f7433c8b3282894892911b3908dafa8693a253a1ecb354839a248ea8291112549f49c91d939529d60aac49cb74b85f3c82ecbf394e855087ce6b69d2dd1220c3889d41a5c43a25522dc45d132707539aa5829f03d9665050d4b52e853487b25cf22928d25a851274bb351227c4693a4aa5c4feb227e7f95692890ff9da7eb354ac49ba7e5ba860bf28d533f49c4e549468ab54bfe662a49fc5c54bfca4c9cd645d371673f1599fa2f432d2aeacb2757cfea5)
(k 7 14 0x12f4996a62b127298c2c9f8ab162a9156750a52cd5248982b70a92e4b13d96660d44cda78b127c8b27266aac5594b5199b1713e58cfcbe29f294c64e415391624acc5ff1b0a4b063a1835b2b2608448b13c983411123c9830bbad265a08596e95294a9ac883aad9b2d10714a9d8e6234bf5b518a92dc5dc1d2b1d9c89cc6c60c76230f))
(br 101
(k 8 12 0x4f97ea517ecd23a66c5c2c59a42c5b93743abf3352bbc9aa625bc5895c4f916bb9184aadc4648d35a944e92a52ac676ff216464cd8391d4645da77217fbc44dc256729ac5d722ad9afd11d465055c83cadc4eac44e92aab668778fd274c14fae427556cd27290a94ca1621e556cda08ad20e5692e4aadc3f9deab12a25c5f306429f2164f99aa54892113e19b071b533510b74c9622c435a355617c894f9e41455a4f931335621ad4a8b2024c6429d305ff27)
(br 136
(k 8 11 0xa9589de8e86505f90f2d859ec9b92a306171d878a1bbc9fa1e1eddf3b90a942dcef6094f548aa83da96ba4cc3dd1e8aa90bf1dea3a2b061e2344e4ae3593a51e8a6527e2ed1b052369f89c95cbb918a3976ef4fe62957eae49b84cd2452d0ca942e7e57d3f0b7234be47d3e3623c54956599fc46c5c2a4f62c64c616952a49955898c14c558cfdfa41ca514a62a8a51ecb371338da3a2dcc596d3c99d261ecd)
(br 150
(k 8 13 0x9fa58b72ad2a25c893053105f468bb224c14fd3d4627e0a1326515b53d46c51395ba563a9122e17cb7a786b9386b7781cc8510f3b85cfc85a768ebbe4228c9f2fc27d2a519174757e8924e28c8723a9dafd130b12a0be9dc2d7e7f20e2de2e4750b27e4e6b788a4a32a34848eafc429479cac44e5498ec2e1ea5085315224a859a0e6910f77a254625d072cd521e49ca744fd0f20f4f3ca542551a53cf6a9558a9525391de7b2ca3bcb71463d916c522e6bbb9a4524921ac7f316731d15217e77de569565124fd0f9cc2d4a41ca4c9c8ba3c8388f8da2f4f20290cfca4c3d6224216e5716ebbbb9a48ba0e2ee0a8d05f82ac44aa1e21e7783c74428bb4a8bf838ab5282da8d130b0ef8793f3bd0f859ed32cd)
(br 157
(k 8 12 0x858a312a53caec3d46b78ea4443d19788b3166b79092158bfc828b7132b1908a92c483a663acd0a4c75294661e4650b21e60c75e222cc10ef999ed1d1194eac421e7f0b90a945b9462cc2ce42b7039d25194c4599f642b17f82ce42b71278290590ac59a4641bc8794a328d2428cac44fca4c3cef9090f8cc2d4a850608c1a4c7451455548a52fd832918b19878314958c8c18eadc8ca164c63a9908b8c88b3063aa57884fd5258b3485a3a1ad050d658a5632b97e8549665ba445b90558b34598b31524ad956e2b4992149558bfc519663bca32ccaa28d8227e879fe774dc8ca165f2545b982ef45a964269)
(k 7 12 0x42de247582a508da8aea4598214b0f14b19789271565887f529533f0a9bbcce42ff1412662a4999fc164243d278eb34829e2938bf2c50513e52bc4414b74c8bb4f84fd94544ef9f95191c15620fe7b2cd5222d4b217f882a6446a945950590ac59a85))))))
(br 127
(br 101
(k 8 14 0x1194745d8572ed1723132559198390144a0c27d7e2bca515e45ac4e62ac55b34133274fafc334bf5296249d5673a184f96cb78ae8b2ec5899b399189da2c9d13acd415661330533427662b152c13a5105d2155e89a1c9d071513544a520af2ecb34299b354ed3249c48cb34caed0112a26a912555626b2349d3e0bb82d4c9f42d3211948ced2752d8e9a16255a245595ea508d55b045895e5b8b78bd4c52ade2c4a509977abcae2ae1617d772314a4c9624692347ec6b39cc845688aa0e834a80ea7966a440da66c8ec69555890c8d3e22a8727241e9650e2a952fc8c8f948e3acd28aa6a628a8af2ee4647d3b59c8532f1093a7c572983faec66a9454d32b70c129642294c182a7c2448d66aacc62aca52648d13a4c956b111b05139529354e51a55b35671b)
(br 141
(k 7 11 0x3b8d7812ac9b09f32499a67024d9335594c8299ab30c555880c850519aab31899324a0a9a9a9750127290ac44a68a2a6829ac14214b74bb35671f1055296219a90a867130556294a919aab10a6096e4e5525f0ab66a0a909c466ae4c6177214a5391565b91a2628558a0a11b3966d6c66ae566f5)
(br 131
(k 7 12 0x1234cc8ca3a8b2ec8e94d2ab3b8ca0c2bc55bd5162bcf50694f9eabb1497a95eab9987aaec335ea8b3188b15e5d87156c1455b344591242afc589763d4af55a54e654c9cc7d3b0bb8299b3f5984ab24292c98289d2ecc94ed628509d215624e59af51052b4fe16e3dd2d53358335053daa464ade66af41c549a89126442a7e3215e531cc5789dc5592834a91f214af5f88faac489065dc659af1)
(br 96
(k 7 9 0x9f1e231adc8093e2ac526669f8a91d1498ec3c428af4c887abd564fc5686bf11f5cc1442d661ac80a6d4a47caf558af14a62d253e203332cd6e294579eab716e3c91a9b1338f86b1de752955e283337aaac58e3e7a842c2d32214f55bace7321)
(k 8 13 0x14b2c4132912a49d1e4f72112a07d3d966c99083ca1e8a9ed628526691a2a26c919e5e259c7c39906918837c94a21d663c47909980906325df213dabc8a8a509552bc4418a54ac555f43119788a491f3388357cce2a08b1e4d24050b330690f6449e676832cc405122668941abe422767ac8422cee137213350a23acd48455c555f332765266643d151f4cd0fa66886a25313cced0a2b68922ef94555e22a54c84cd7aa0c7a842a2ab133676b39c939294f90f94188ea2c44a0e4ecd0a58ca762244e54b1d4a48357bc47a836a0ea24ec669624a906f5458c954c9b1ecab06b938ef526668357c5686b7)))))
(br 91
(br 89
(br 143
(k 8 13 0x1ee91214f198a943e848d15ee588549228d82ae44a52d1ef395cbd43f8652351e32d3912d2ecd096ac4a327265bdd4a2725f7a8890fe8d1528f23696a5c2ae7217c6765a459a1ec335053ea5c4b8b1334d22c4b68f1924692e415227f5cd3c2e5fa41448a8d833b085244c1828c923546234892e49687caac8d8da459a139244be8d7ba6c7a8cd4c498d944e59a4e5e2f9156c60a925d624b10a40ca93c539368c54b8fe5909ca94993299c3f98a919684b466ce562272a5a09944e4be4453925a35ee87)
(k 8 14 0x11b15c25698a3496a462e29496b366e172529230514ab112e52a5a45b367625698c5c4462a81911b1cdd0e7f045c54529eb2d46d624543fc0d1b829370ff17237476692b19a444cb40e62324837ad1dee8f22a4560e475177e9112967e8f5908f53fc5cce45c8ac147ac858218a58d1c57162668a53362282a0e17252ac4cd21c918b9fe5a20a11f114b59b470f5588b9829fe362e448cb4234bef50fecb139123314685b0b68d2c51e11b294c52d3fc5c20cb916e5a7acadef4f090b048b3f676162224c566cb49688ea76a4a24529734f5185ccb5624b59b1125a2e4a7c7546294b95884498b2d46d9b39a38306761133b96c448e8c11728b9d8cd21deb3985895d141a45ba7cb421e5acd25a26c4ae16879cbd5ef0f))
(br 81
(br 157
(k 8 14 0x8912d669c445ae46091221749529dc0fa38b052e9b22e9987ace5ee4547aa9f07172f7304de1726695cad99a459ee15cab15305070cd2ba5e1e21483a543deba474d689085456ba82ac55e831824e51983883a1e39464691ee50e1e4563e8920e7b9158f852a2a9cd761e57a0887d6c4ba3f0710f484ee43dea578c5304af8fce63a22c7b26c8fa1e770f68f97e169105cbde623d4af26c7ba562a1fb1f2b70f1397abdc8aabd123dc3dd12912e435abe0ec9)
(br 147
(k 8 13 0x14d41d39048a5483aaa93031398d982f50852f8f2608770ef5d0d7172d646d6b809225ad765f96917304a6a72608574899246d765f7ad3c1833941dea1eb6b0f5609bd063d448cb42465a52672f941c50d3996a9422d4a48b04ef0f09505da14be9110a214b6a59694d286a6c5d057aa7c294c13b832a248da949cbe452b0602648952144490aa50f2b910535879319f53e21ca69033e6723051baf931504649157cd3480ce6d64e6165f236609923c9dd231f2827e8a0a0a9f2aa913269a46d0d56c48a948eb0486a92f99c82fa0c9f8b84a88923b4f50d39506027720c50602419aed64e4ad8c9a49dc4a939809ae16af)
(br 153
(k 6 10 0x86a32f72730f0a2a3a8377c54879214551d77c0c53e1f1110545482a23455c8916689f244c998a3b1f0772234f878a6cb48aa3b0377d1c4461e4b5de4755f0b)
(br 152
(k 7 10 0x45cf5236838a53d62e9f2362c52d106f511a7b97c96a227aa7e2f4f17685bbc1327d1ea8d0fa3351246a942b91a3da56722148d2544a8f144a94448f23eae53e136952724da1592121a6a5457e367b9849cac68d9ee60a25231f)
(k 8 14 0x282f542c53d5f170cd8887bd7c29e89214d717579eb1b0af8788aab71baf84cd0d0785a8e8bc74a0a2e2543da941f4b657a2f152823d8871ed4b455c89b40418c57a09f291202af11a44889a69f28a99d9a58c4a9e41f54a62b044a9328babe3a29eab21c48833a248524487328856491b5f42deb1f0912258a3e4fa4e5152068f8438f70f52d157228f0347e3a41c7c91b170c9a28c99cc7deb29272b19ea8ea8a04f9ad5f172c67a93e3d51742d2245d0b8ec7e9641cef1ea26e3a3d51d85c3e8629b1f0ee43dde3e47ca2b395363ecd0ef2731fb1c768e13e80a3b1f252a1a930f1fa445492875d87834ae63747035ae4f52ed3e224bb8e81ad129f2ec8358c5e9f2d)))))
(br 129
(br 77
(k 7 12 0x75a39770511a224f2cd04895b3bb7bdc8a9f28b81ee76837babc4b5f2528a54a89c8793062333a58bb90844c5496be42662a4b5f3113f59b0f14a256106952265b11183219d91566890c563a105608f28ea2b4798bbc7c8f7989317e851dea8ec54a3cc443be6720853f4ef3c92b3110e4e4913252af53369b1f)
(k 8 12 0x19a9923e970978fa94244cd49c874c8875298c479de4dd5e29452922af8f9ec12f211052a4952f92f274891525c83aa5ea24e2f85f439274c495a4e5b47a659abb057a1e2bc678fce51152898a2a9112231512af182f514d8fa96422443bd227b23e77a360a11f2f8779ee3a910577787b1dc476725f19e3ea50ae8794750433ce448d363ef523a8f8aeaf4a8cb1527ca3465a4498a2a7c88a9f27f388ee9921e5363e43857378f69566aac48483a544b52a25cc190a0b274888abdc8a92f0522a3260e9512a58a0a305157ba3c4550e15d2a58c3d72244b10b18aa0ea93044e50754bddea122ab2a24ed119692b7ba0ea90899587f2245f8aa659a454f91294a95b0708741522455074accc99a2e30507123159dbdd5e83))
(br 65
(br 153
(k 7 12 0x41c8d0becb2224b5114f9de9b25a65a231d21e8a8a94562245483c3e7623af112a58a0b1565ae4a6a0a3b9079690f4554d21f079d8479df194559622a550be83855a79fc8f0bef70a93d855368a2aea7929f2d4bc3e22cd0a23a92a3e50e5888398329465ee445194759a224c1908b1484cd29a9c8be608b13e4a215b3788d7c83cecb0a0e2a49588954439624ec9ca231d4a8a966a262aaf)
(br 169
(k 7 12 0x9da5a1ad5f1703f87f66cde228c84ed9a57c760e2e458abe2efd12d2bd310b92bcff3b15ef5a592d116f52bd6227657c1c3fcdd9b150fe24444982f52be2f21097226422bcf55885788996d6d9a2c52125acd2b825e5acd3d5770f23245d0f968a9889314b4cb25a488a936cee2a465112569dc559a4a4909214b62b3b12d8ac5d5e26222aa994c1c224c190a5b0f1824a52d8a89f98c5deaf7)
(k 8 12 0x19b19475113dc60a3a1fc82b052188cdc57c8eabe77071828293b29b2d12e2fb2caf8c90513b8eb360f2711d9d8b91f291968b988898bddea1fb5b41c82b04f957c5c969820853365af91eec188896b34f783c3c8ea5a254b18392d7c9822547f23d0f10745cd6af7890f3bcaf24e3d52715e96dac7ba5a540db3b458f54752745c2dced5eb18a8af1ec4d9172b70f7a95b57a244d8751fc6b5789b22e9f2a5eac19088cc9c93c1c478fe779273bd5f151123e68e5dc3d9a43c94c1c4c5eb1710f4490f3d8a0c445b6092d8386d1625b8acedef43)))
(br 49
(k 8 12 0x1ee4490aa52446697645d974f048aac7bb19073dcef43d173b06598291296422a4b9116a55887f0a565a3d9b2708aac45dbe5323bc8aa4e7bb2d4a8722e7b87bb0466be47b99b1587a6c4e6328a8cd4754d0b93e69f1b968438ca55a948aae423e1ecd8894d0853ca6c26cf311af90f23c8ebbc4899aab2328e91d98a2a4850d4569a43d1d88a6e77330cb5c91d23f314d898a6c65a3ea51824895252bd6424544288aa1f3b45a9421e5dcb50a54bd56232cf517224596a57b88fccc4b8cb47cbf631325d8991ea65a45574f09155845a949923e7ba45973b11e4052d09196be5158792d7788945425e36918fa6d9b53)
(k 8 12 0xcd0cd858a53360f2d12a4890e1dd9a0f31d535371f19a8a919475159c92d4752133515a994d4d8954152109925672cd55abc255314d89718287aad4a2a4c121e795c8c11e4ab57857cdd1f0f24bc3cf766c449088b4b4af8a9e22551522a52c84f74884b916a51152231d3a976951768ea6477a459acb21e9388726c3357655c9e5a29466a1c1830f3ca6e222548b2ac8707ca44cd3061e9b7a878a94c141d1521f5307960a2a9b2228e8f7949ec49cae24e571aec699aad5f43))))))
(br 85
(br 122
(br 96
(k 7 11 0x27699c551b26296c5d1f13a44952282896293985c3c50512149504be894f8a0a24f9488a09750727096a4ef94e952bf1530513b12226c91278d7419c85d0e4753c88ba1f4328327222444a19474187a2ec54483fa3e879ec3cc744493a3aa7d5321)
(k 8 14 0x1531546d1f115a182ce37475484ac54cd85c3c5fa9e5784cd9a8d222a98786697caf8d93b13954a54cd819114e52d16282c6c9ca5b03152a1a06292a9588c92a57f1510fa49351232d7c90f57d0b237539cb34e30705f8da162fcafc56761159ca23332870b0ae22b3342c529f24b95e721531d486233b87890ceca2a2a8d817ebe8d2a419cf254b150b9cd6c2a466a728dafa16958f84895ca4c2c28b29506eb5f19aa2a631b09d1e4f93e9520f92bc3c4ec7e76152cd85ce64e4ed454b44b69ea1a77150fa448e253d2a2fc6c90a2b118ba8c4566619b5f8d87f1631b1631509ca74ff21048c54fecd9b9210bf46c0c85c562e1e4b3a42224832829fbaa74cd0b3d0521448a348652912ce27681a764266ce64ecb))
(br 87
(br 81
(k 8 14 0x955250732c21aaaa253a17ccb488914a9744899299122c1091938836688e9f2919d9271231faf82759b0719266c6d112ac641e4fa1f53227d0144864cec91a73450ca224c920cab2727243e4e0d6c99d835906898ec553a0f20d71d44a7d2afd14a648cb488654549c93247d0f45d12a58e87d122a5938a52743ea659a50d3f3342f9129f20e17c6b9ca452b0b23e3e48fc76be85bbc7c8833c86121d4a1e52a2174128285d24ef12745eb21ee8a1827ed7d178ea0c1ae4e24e6b6094578a7d12c5)
(k 8 13 0x7340c83112bf22b0513acd03aa7d52081bbcb28708754a254a21677c84cd4ec444d93a48c2a60e47e471d4a8b10754d88e9d512a911d9093b81a74f6fd0570fd46cef2ba3f2319a82843e3aa91364ab3637332991522a224ea52c8410b649f5fb0522a1b4897e91d2c50b83a543b90f1393e9d4be1d52acd3988a8f6ef0a983ccc918f63e63683c7c5f8f93aa0a2fd4a32466cdcef8a9fe069910127c789d442ceacd4c9224d51523abf24e2247ba291d8ac8483a2a3d91941b353a1035fa749110e4cb354a2668306d22506115484aa894f90b48c9c3f4454e633c2e72cd27248e321cd3220c39bf4ef44c752acb22a264911de54d14ea0fa9b21e0ab454f8574bb418ea258a5287d22c87a023aa242991d81a657e0ea992460ac1))
(br 102
(br 101
(k 7 12 0x12afd4844a9231b0832466625a9ca362e1d435a4446932839384e62a90a367112d83a371937d3c13b1599859c844c93b159b90322a83939fc4a91d4c880c9d3abf13227442d3a0f932d8d23469234a99e7227499234264e6958e80e32d43a948ca760223a468b358e173926446d4a8a96621d2b190759ca0696a2a8dbe5231f)
(br 136
(k 8 11 0xea9b2348a9639fa4695039cfd234a8955484a92e4b51b0f839c451c7fa797e2544ac0485a1c5f8bf470ce256023f9f88c95c8d9fa45686296334714a1cd2b0b879ec1c54a3e50b4653a17c7120d1a21c832355211a38c643d91aa94aa8c1f94f269050e6458ce8d27e9ba9f2d629474745298b0f1032698b370a587db4ee15433b14338f2750ce4de5a7f4d8c51ec454aa8293f6297d0611a750ce27f0b2faec9c88d908678595d2a99)
(k 7 12 0x11d163392544d52d476b2a2a729108e99c975492afd20e54e3699033ce50e48a8c25a9dc650b93a3e2773f1f32d1f29d8790f1471f8d896aec42d3b8c8658fce48dc7447e6a8ea5a4752d13b199dc3e0e4fd0f1472724e4667e87cec8d96651c7dfa7729e8f9f24dc5f2627cc7d3229225532264aa9c5f32d1514c9531512aa482aa0d331d83848e3a95121504ce8daa44de2a48e42246bf2c71f98a65fb03)))
(br 82
(k 8 14 0x67091968aa22b1d33a8c2550528e7e1cc87a8e5b0720a5f8a91533951b051b23e3389d8cef10e29d2a61e4fd1f56843d46f18384e91d43d532d8d90521ebf0ad93890c3e76a3609dc23a951524b4e6bf2164e885ada5f1de76a38792b2b48fa170f10b879df1d90877c1454a864fc51c3e173b1465f92b1d8ac448fa1e53cce4e86756877cb4968ef8eaa45f8ef51a762243c339225f0912a65a9508eaa65a1c53abf83890a55051de51cbea38d91f3bc49e3e77c148f893c3cee2a4c549cbe4c5dea31de475020ef0f19d1abf60c0c9088aa43192325fa7903273212c639c2c4ee43198f9155f84b8e76345448a3b0311d90c6dde27451b0435a442454617e071f13a2358248bbc4053a2648d60afe4ecb)
(k 8 15 0x12b394554620e8dab439b043063a41d4d85a8e4e152a314545546ef0ad77a544c9010e2809de2ad15052369ca9a41e3a955190746d5a60c9e061e33523e77d1477c544dd4f57d1577c848c93977a54183590c1ac8ab454d44fc55463bc224d69f4a83f86b4fa74b1aa297131515154e97c264ca8ab06432765a448891f7e881bf44e83daa65b118a9231df0304abbe462762b112228a87f45d0f62b064222a9194381bf4548f24e8c560c457e1038d8ef47dfa9511f7e8ef60afc818254754cc7dfa12b1f5691560c841e41fe06997e833c0cad60c16629b)))))
(br 79
(br 122
(k 7 12 0x8ba0a8520a589520bebb4298c3dd3a15e892947b9085f83da0def4317f0b8a9151ed5311032c55ee5fa0a4e5154161649c829cd175d882a14b922ab11157ba0aa941c1c828b131a4222f4342e2a18c8393b2c3a8a194354a0e2e115444ea4c62e837b896a4e6322e939cc4569b335f8631cc831e4b92a60ac1046d1b31a7888bdd1b223214567e4c460c868615b7cc6c90b064e22f0f22e4fd0f1549e16a3)
(br 87
(k 8 11 0x3dd05459961acb12563b5318a49e16454f9305367324e224c112a429394fd274497dfa21432a258a0bf0f41d17139ad8a50d68922e4ca0a5faa8b797c1cc5c8a915304ca9921e932785a8c305078e9078290728c93b2c839463f59689121414fe7bb062e831fa8a962233153f60a23f050b92f9434185f20d8a4dbde8a3c4fd4845892a90a663a4850520c12a994148e41862ce485bf4bea31fa0fa6520c2a9e64282b2e4f23)
(br 101
(k 8 12 0x69265463c92f275da444151a8c9370bf17909198a89d17e2fe928cc549117e1a546c193a94318a32552214ab10c68ba8d3a415821221fd3a42d1798a1c4b4650559693932a766a48e334f8a91542c4551942d471f2470778898a2a9ba0e2c4bf9198c8fa2a85a46870a38f8839b8bb91c142728aa24973044b98351a7832d2d35147392fc5dfa1822f8cd051195269a82c5446d125291b434a0c15822fe2a630fd2451551c5c6085527479305470b0fd456ce82c8e4eb9)
(br 136
(k 7 13 0x182f74543f5153dd5a2557e414f760a6c12b5f519212fc569e452aa43c932c14dc7428af74e8a528a751461d60b1b3dd5228c54c1451c3c2469ba2bdd82136c114f968419d60aa98a93145d2309d51839d1c43a2e7ba0ca348e8a650f732c54988c148d1b0505f416624e83d92e832487348c973ca55fab9)
(k 8 13 0x10749d46a5048e0ebb12a1331b4e4be234972255231582a39384da644d90625547178e8a9215070a98297ec11634e4c18588ca17178e90548c7cc5d0b93a8d4a2a4399463c6462c6bb17685a8e2f070a33293182905468830f67328d2afd20a28d0552b04879057ea360f6609cc3f64ea3858255fa8dc9d053de465b5ccb48ea623de462e6364541cd7331173237e88ba0a7c9cc7ba0b236091b3049c9831d1f28c846ce4f1859154e63a3e42da0b0b93a948a9e23c51b22e91ce63248d17414875491b93a1643c4b8ca4e92a5f2ce1349d254bf237eae5471f)))))
(br 133
(br 67
(k 7 12 0x8fcc52732c1e4fd5895a4454a29536266a56594c5895243cef2354a176b17e8511ec57a22a5568af15eb104de72cd49d5ea5659cc98896a14a93340db153354a4c9949090f969317ba362221e5691f98a65fa3dd96b30f224296ac4a53283356252994fd9388788795e8fa9672cd3d4ce24e7ac3c88cfd764c5274ecaf0cb1f24e8fbd48a8af52b2d223f49dc54908cb2be2a78a955aa3)
(br 55
(k 8 12 0x2e466ac4a54599623a93c1ccb57c8c294ad458829eea525a429967aac51e18256a941d60e9914a3dc8ecdd32cb579cc2756219a4ecf515aaf8ac1ccb528bf2e432e428eabd32b322a9699621f2d32d9a7a90f5793149c83a86a68cb2be722bccb48c5c90a5a5364f050b99c8c1568969c48ca729532d233b528b924e21676af13b8a835aa672f5648c9294910a397e5a65c744a89fce4be1232d65b34aaa6222aa5a4c9c294b99c9922e4cb48cec43e3a324919d84897c77273551934993abd32a3)
(br 43
(k 7 12 0xad28c4d9663d5471704a9ee66a2c66acca3328599d57e2cc2e6229c9152144aabd5a48a8e761829b2cc3395a48a8e2ea505692a79399761eea513b7bae4cd0879df213de86af458f10c957c841b48529afc2fe62f71535354788b35363dc4dafd66294b9334938ce6483298aaace5231f13626d8226a96bf539445730f2629d9722869d92af112a36c54854d86766afc8ea4e334f740abd4699)
(k 8 13 0x66994bf19a5fd347795e5fc147a9012b60ab120ac92226595e2bc57cdcef2924cd3788c3e3a2bca366a644595e5993f4ec5cc3cad518ad1123ac3c78a1e4156651ae45fa2a7891f4dcc42c55e778a5bf63e838b330496c561f1d10f4d8735793f43d46cd4c8578456767ac3c7acfc3d67f1f51ce478c1c5c847d473b8ebf5923f07eac4e62b48a99a7aac48299a46a95162b49195a7912354afc05399b057ea51fac94d8cb17e3d5ee2359b11598324912fa65051398f91588c7426622cd0cd278a52f95a235221365cce4fd64ced4747))))
(br 139
(br 67
(k 7 11 0x196571118792256bdc4b5fa2e4cd88996bb09b28dfac914a19a98a8e7229459946cd888b9176cd7e8cd0ad48a95968d15e3c45790b3924f1556903206cd4b4a1c562240d96f90b2254991ea669c4399668f5d90656815e834aa0a3dcaf2762ab911e5db35fa3dcaf3d47eb2488a3ead2229699a7a8cd3d51ebb5193919b270c2368f23d53a57a0c4e5158fab47ea5a2762a3e5ea1668f66aed96b1)
(br 49
(k 8 12 0x5fa0ab9176cd146658ad2ed362ec32d22f7183055c8a3136bb66a345197e2e44daed9af9166518bb2cc5da8e5a1fa8aa8e3e26c8a98aa320ebb818bf334a365c74598b328d722145fc0c455467ec7d3620ea911aa37ab248ca3a7c91a25a9ca36cd3dc234f94295a7f599053dc47b348a982bf4d860a723393b569033d51f0decb48c7433915569033d51f32d22f951a9432d3a1199dc15fa25c4792ead2762a2b48aa3ccb1398795aa352825d768522a41a3c455925da8c17d3acb7a90110f4051eb313980a8c1674f378fe25a889eb4f4baed9ab1)
(k 8 11 0x469f2a332c519971d0b328e763dd96b90912ed46cd0fd519ee3fabc568a1bf507579763d4af598b91faaf12a5491af50b312a41d1a6b8e9f33b51b243de321ee73468bf196cd5992313b329278abe42b6771d15a8d0ae1f33b35a4546a52067a866bf43d62a4b607070cd969eb1b598f52bd06176cd3d44c606176cd9690750dea1ac8357e0c5697211ebb6695f230be479fa2e5922e55a2bd073b51819a8519a8da7a8c4b480c6d39669fa8aa3c41abd96b1)))
(br 145
(br 67
(k 8 14 0x465eeaf27e7b9de8aa063de3e0ef3dc84f7578589ee9f9de3363e162c557c6477a3f0323e23ef79dc5547391724559a579394d5198f90107c96361a7c54224992c59a2e458b36c29cc0dde20c9140457ab45faec5d8af2b941528cd2b44797ebb58d343bcaf8cce64ecb15215258d1dde17257aa4ef8aa422bc8a952b90ea56a95ee23caf2665dcfd1f2863d8832ed1ef766c444055e1957220cbb6685920d0112ead2ecd219c54a0cad10393aed1a2fc57105b1c7c6695ef73d828e3e81ae48f941515ee172a32babd9228c8310151b2420cbb4a89fc653182865ced278aae4146c5808af3dd065db3562fd)
(br 55
(k 8 14 0xbb062b042fa06bb93a8c789fa455ee254bf414f7968f165ae428ccb5c95240ccb5db34405fa122a3938ad7babc8e882cb43495e3bd971512a2bccb8a84ae5b3182bf57232c2248f8a98a990a3215032bdfa65a0e7ba0c519273191b82c044fd464151e65aed9ab10a377848a8e4e304a191540e72a30b366c6c81a36cba3865ac4cd2fc4ed219f88aab4266029193a8cae2bd07276ad13b488af18b3b56a8deea5)
(k 8 12 0x46c52a7f111930715e19b3f3bcbf528839deaf648fc518fd5f8fd82c7c4651f2fcef4ed4a272779323f593455784e54a3f66bdc2fc8297ec94d83262a7ea54bf1118aa367ec147eac5720978aa542c95a12f159dac43bd1588a37051def71827bafd4a4fc8f3bcbf11e77875275520f73ac457e990be77888cec992367ec14cb47ac59b47077c0d7222a9122aa51153f63eb9192af51877ae48a9faaf5891d324648af4cbf57e2bc276b12fd4a264c957bbe421fa3f6233f16257a067ea36ef668bf1198f97e26ddea51de5fb344c9223bd5a64abdee57)))
(k 8 15 0xf92948686694b0f8ca2ab11661245717e827ca4443d194291f7a8b12762ac90ef3d91f519e27b9270f6f78684850d46546a52cc8fbe61e24e77c86062147d0f6a98a91943c4e61a8c8919090f465e2a521ef909d87883578b17bc5686ad0a19527b3a87b2cca3879064649d1e4a95690328aaa9063bd4b2d25aa1c55f20cd2a566592b43d43db3642464c596866aa62a1ec54c55ee8358c442c8b34195a2cc59964455728312e3d966adb28ad5048d22a579ec8c8f78a8af2e63ea30fe8facd92057c551e8319ab311593915879ee56992a358bf42429389d2be2ab1419194552221af123e579f31509d8aac441519246428aa955acb))))))))))
(br 121
(br 122
(br 135
(br 89
(k 7 11 0x304a1889adcb4146c948885a259a42c0f6b13351ab94ec940f63248da88bb9faa64a2165da14c12a4a3ab621e168996d24334a992c44a48b71434ea3512060a0e1a3fc8744d6cbb29d53210b72a450cba8d908529528d10ac951892a9ea1d1c90a5b5b11a96aec96a4b0b4385c9028d08d4eaad9b39)
(k 8 14 0x16743496bbc9ca23372429c89cbbcfa152a7868c527254a9c1ec4e8faab9083e98aab96bbd135b10b0a907b589cc96b0e1630c8e9ed7743478bb10b2e53e58925445527b5f861a8c4959a90ac428c83449114b9214e5113daa5df3f2a20f6a99694908955d0c54afca79094329e72a513e49ca93155629454c3455b154e1572741452a0a282859f4c551cb420c52957493e8aba1c85de42c90a5a7b2169f096a1d52ab5fb04275624752d5189691154ccc4e51a4b5de54d6ca73d8b114a4b5633318aa7458cd09514b50d1a629e6731d2b662a662827330e872d0be378a4c45419994159ccd2b94f27558aaa931108d14b5d51a799cc744fc234a94fccd1f2515b50cf2234952448564879214a9a489da8ccd9ccb57707))
(br 144
(k 8 13 0x12b32c65acc5b94aef19626e98adddf030a1a06c1938c328698879444c1869fc0ea54b06229f9b893cadfe13760c444b54a4b66251d4160c0ddeab096ac496a943bd4ac134859a744692d42a96522ac9f13e4ba743d9513bd2eb1304f24440d6735296660c0c5387b9bc342ad82ff54afc3bd4a1668d12d52bbe9225cb30cb11ab32fcef42a965227c939deab065a36be939deb10ef42b04f2027eb72f4fd7e49549778c1959ac13f5b4b8acbbd4a7d17e4fcc1418c153c34496769592b9f846d950d97acd5305)
(br 141
(k 7 10 0x2a4b147cdc959670114a2dca580bbc4748ec050b7785882fc34c53ca9c6292a58bbe6eab0a52a42227b54cdd1e0de4352ea912788a1a62b054e4bc94bfc33437aa6534f59c145884e4f7375488f435311394352ea953848aac4b9010fb393daa4b177825a8d42e5e82a44495397f925a7aa566c9)
(k 8 16 0x10725d6228c95a5d7225c359070754c14274859e46d25d964a44eaa45466a889e454c152d83aac8693192a521830b77883ce41fc9cc9e0e9d3348eb06824948ea4ab908ba6e598cb988b91965f83a36a329041ea28d94aa41074ea365241cb392b3424e3ac15f81e67241cb3a8a44949070aa21cea10f5142ace4a86aa5922a2a9262cd3060a2a2b3262325665a48f17f319b8cb93c2c778491e4a9186488ab54d8497a9655ce60e41d4f4bcbf60c742ec668de2faae0e53d660a52a6926b2aca7aed0b5f8b72528d65c5e5b03))))
(br 102
(br 131
(br 120
(k 7 10 0xb38b955948a5a4cb40b39dca61e14a559674911a529333b929dc42cbf5288b1ad0b5b83fa16a559a1430cb31667b17e6b528a31ec1ee4abb4c84cc944ccb43f90f469872955c0c0fe167257fa350b5588d26a5b91a4c5732507f1ad565cc9d3ecb)
(k 8 15 0x259872b22c5b9626b42cbb09f5b962cb09f2347fac51627cb1658318be9f23c65a5d772327642c6b262bb9685dcfc419fc95a3c359769f8885ba64a507d4c87d4c5729f65c142ecab8ca7f2630b9684b662a198a9587932cfc524ee629fc35a7e221acff10635a7ca888d26491969354e9fd96ab0b342a2232d2914a1cd3f115f832d322a693250b732d4a54ca4314b74c88d1ed5252d3f1182bdc659460f6f75997628ccb14665976995f8275328d314969bca893750d2708d889498ed7c4891d4cd3e5a7f0a8cad438e9114742f8e72946afd57030bb968474eeab25a23ce259aec968479c4b3928b38e9ee9228cb315213aa9294b39d9ec28c9d2cd1a555494baec96a06ab9481cc8311a77a19661cc7762aaca1a4aa4846a76dabb24aa48f7b689fa19ee230f))
(br 119
(k 7 10 0x28c8d5b8a554c6c32dfe808b12a48da8e07231fe7e81ee5a990a396a961610b51a469925635a1651996a581afc266620f665a9440e62b19189896e9912e0fb314cac44fcf64fd2d4baa465a621cca4b2cd6a590c142a4b1294f60f661aa48592eb72eca5968a58185b05754921475255894a7b12d4baee930f)
(br 128
(k 7 12 0x8f2cccb054c6e6e4ae4f2d04fcc588cdc53e072341840d2d3fcdc5052688a5b3f3fd6624e9127496a9596ab256658b742c7faa5662228f2ce3620c5494b2b16252b2e4f050ab418a5478b72ac85ae59613f3fd569123a8587f42e6e42e7e4adfea559bc4629664e889172fd2a4c54f82467962a54444f659aa55640d2b06981b149692b1ae06a926e7892f51d3f908a996c2d4abf)
(br 149
(k 8 13 0x40c81a0ccb2067bacc2622c4b72a51e59cb62297027d2a9298b3f88891bfe063f5031259fa9f111492472981bfd6613193a7c88d3cff65aac32dfa8594a1ff032167fb2d563fd0342d66f11320f69955825d6e62d25622c49f5c93f4447bc8d522e444572a4ac462a4ea512991892cfe22a94789f3fc98adca5292b113e4bae59611b4911a46d8b292e4485264854911b2596894a928d8193f88aa567052420b3a4c5dfa13ef7153218285992f2354b2109d498937fc7606262990872426152d649daa45453f49ae616484fd4b485a86598a7d25317ecfe22bf)
(k 8 14 0x12d43c9184ccc523558a9314f71116e48d57031e225a88a06b1088a74f6bb8791b0a582a2c82a1e88a067b9ba3c888bb3de0656c8d8f6859464453a44503149ad9ee859dd528d8780c52ca354a48ca4b911e1b5261266d4182c8da771fc36a4c9f9ad1aa98281ef03948f73fd0f44a95e210b49ce44de072907f9b8fd4467e40e9e27491878a1c0dfea955acc2c4bb2ce062cd492e45ca7c17c6d1ee629911aa582882a7cb37889f2075f0f28288d1fe074f246ff55b2c2e489519662e4549ec87a163f596894f89d2343fc7ea17314a92d40c81a358a7924621f2d444f623566a95588b93785cc465c8c2f90b44db432e46ff2223de1610f4323e1e7b4c87b3145460665a341968d81a1e2428785a243fcf18e8c53d83faaca324c7b85a648790f42e5a06b46db44b4e27b88835a34ff81aa54abf)))))
(br 97
(br 129
(k 8 12 0x4343c54b252367ea4f310869b63649d56858829e30b47cdc92864cbc87a3725a790f2a4909fc549ee5445b3fd2c495627b8649fc3faa60b1b0c94163696a4a4be630b9bacc4158249e9a41559988f125b05162524569e60a78d351e57d4f1521ed5164cbc54a424859278a0aff59cac0f14b65e9711f0f5d8a286ba8cbe561bc59c3d57071823c83ca5b3124296a94988d653b060a14e29d3b3164896a24358fa9d1214e8929ae5aa5035ce53a1ae5b0713a52ca314a51d2a4996cc42350faa9215289182b0556ef)
(br 136
(k 7 10 0x5995947cad071fa479372949741d3e1072b77c649596613f379092b7e8a518295bf5deab24e21a59c866e53c2a4b97ecfe5620e0e0da529832777c1453885478851ee55a16a95984e94ea50f74e87b94f4f42ace322868b166a1aac21495a1aee0e2aca714e8314a60d542ee7e8f10b328f64e4954b60e485821ecab52d0ddf0f)
(k 8 12 0x10520e3fd6652c64c10ef7f8ef858b34dcef82c84326164960a25c54acd278cbf4a1a6e808972cc59bfc9788b7fa9632466162acbb12e47d6c93a672524f0b83bc428d4b152f7485e2167213f4f1858294a9789fb251669b93f958a577c860a1e3072b23ea5c4692e1fe6b78a947f9e27e8ff29deeb38c8ef182a70bb838a3295de7d2165da3c29e9685ace1e41cf109ba932177a0e0e6ef98c143f53120aa525d4e4c4fd7789c9bc85bc60e4bc8dbfd6719aba1493a0a8790f10552885a15633747901153051055288558a3e5625f1916225e5f012568dc14928f19ba3a98c2c4293a2a64b0f5988cbf43e8a598c14608ab52a630b10b5488f5d8ab6094b0f779590d65dcbc35c144cd1655817d0a7d0f26489534a3d770f0b392a3222cbb87bde0f2d)))
(br 127
(br 101
(k 8 13 0x4344950d46c8c9490d4944ccc6a243582bf4142361a2360a1625c848acd1a52ce632f70a557e1a4950d0c193cac9395f1323cc351a77c8d5649531042c8cc186a345593a52bbd7e2943bcd34924611af79888d59a641767d436462b499989e427d0a4c51a528a523532c18282450b2315a4e82a93a7b4a84c9627b1325897d0b312769c89d11a5fa1497a666211a5fa145597e9d86a941551a20c156a211d174adee8d42855a953ab38cc849085721d621131d0f3235588ea432b4942e45ca763b315f94948e0a17e2cc8c2360a3068b0aa9d3dd2b31058a7572b38cbf44f898a7d765383e87ba35672b4045693331908a72b5212fc98a563a4bc5981767d2ce8b0546c8c2dd5a5394b4153e55c9e0e0b39a8b342a6421696909eead12122c5696ef798a5632f1)
(br 129
(k 8 13 0x98bf49794a32663511e2c50b155d0c5d93314b4355afc28aa8a3454b24bf97a7646cf70f13244c86b54afd76558f74163751a79693c4245575117e9d3de86b324662923548aba189d3dc64cbd051934359899214c13145d956a95fc347899248d1a325055c854d34a0a42c1242f149890a3a58c9c4854a8d558b72ac649e282cc47bc8d061fab92628d0d25893a5c8c55288d1c4a72e5829313148c48692c146aad7e243053c4649e2610a9909514857e2bf21649e25252928aa4aa60a0f6f791a347895d82ae5672b1564c5922fc3d9494e557238e8a530454982529ac183651275f3ecad2507b6495629cab91cc6421827b0f260aac2467da498298c860aef)
(br 73
(k 8 13 0x46dde86c84778972c5662a21ee96831259c8a912285a8906b37b8b92965892a62cc4a590a9727620c8724ab9978837bacdfa25c4894aa7048a152e5353b52bbc328914294ab390c648c966958b38d83dc98a9e564c5de2e567197e825cc1349224ed4aa713f5487d4b87352bbc1fa54cfcc1ada362451918254c367623656b390c1486a32494429828d3bc276b6276962149d95a77199084b90a25cf24ec651708d276321828da49515ccadfabf1210d7199781ec45a96334b3de862333b598b93143154a5cc94a58b92965e9dc657e2a4b9172bf172a71eeb32333b9594b1565f9224bd052fd4a4c4b35cc949d97e97898a546b29ab2a6a7912a8ba5c660ef1)
(br 66
(k 8 13 0x8685298b5b3c4fd3de3224698bf486a63215dafc16f3182a3614a46e628b8cbbc3c60226297bf52108dad8e2f726b1b8cacc1ef2195a0e0ef64c8464c6e622fcc91525fbc49084cc856698c164a166538a754c1454afc5397ef705da34a72fe530f8683daa4779215faec4badca71fa8d8649acbb274a790acc5997e46c45bc4d6484bf53a942cb31909312ca7d296722fc7ea42486b6b30d2830ae3da9ea2b18ccec908b1358b727cb620e9f1de4698a3147d54835c854abf21e4c642a73d890ac42330fa1a9c2c4a73f60aef41d164c43e89f6292198afc4c49790bbd075d9194148cbf4528bb176539628b8cc3c458bf529058088b8ca57211054ca560bb22cd28d8cbdd6749)
(k 8 13 0x589525397e59c841f43ed2460cc6428dbbd070a72fe5229cbf7b859aa4610c114ea959a36430d08d20a990aaad29a98a54244f645a964226459916a5788177555352aef12a62a9dfb1917e4142c4a5909fb1916e52c1c78a1f434587e8a52c4a990bbc3693a4b84ab24b954a9c789ee1530d60afcf6232a90a994a728cc3c82a32fd17e16d5220a8daa64a13a8daa633212328291990bc5662c4a92cc3c5219f9ee6b0b34c94a60859a0e8ca95e23c4fd1dec14b882a4a8cbc41f5de59c8459a330f07d52e32f7549ec3f4f1598ad294c120afd77a0e8b1828c8a74651d7e90f41d1910583a35e2266bf27eb327eef90aae9277)))))
(br 92
(br 120
(k 8 13 0x3da3c46ace1e3243da3cb383c9442d4b1905997f0b8c89916642d7ea586897cccf72ed0b83885c1c468754c8bf5653152c342652a0d68b52c64d33b0a93aa4a17f2b21a929ae2e2dc8d43483a5f191771742e622553f0a5869fb2f0fd5fd5e3a42c468ea1ef2b4bcbf52c3425ca597c6455e0a52897aa43787947a364a8cc1e762173721682cac1bc9f45898c16170793a4c166997e91a126a724e49e4b0720e538fe5e167250979ee4b07878829549599c839075b9e48692f2765da364af747885a648ea16a55fc0c56885a4f0508d92a32f712f2f2fd322470542c8282a9833586a3285cbc5f93382905a7c1c808792560e1e6160a790e0e7925cc182c9d3ecb)
(br 126
(k 8 12 0xa3166659de872545552ab124a1df039881ed624abbe228d0b38188ed24329434ac45df0f0cb8ba1e12b2b8884ac44ef0ca4ac063a40d499286593781c2c4693f124794ac4662bf21e7792f2fc87bbc8bc066a42c9340e4ac921e13aef0cb4f9e6963bd4615b599dc4b85d59a4e5e12609d499974f4ed1ab39293b0bb4788f3be7624e8f65c8c23cef9d9969708f3bcbf88a7649cf765cc52b1924a24e2ce932b8887d48c97a364accb93a5c9b88dcee5eb38c879264659de4bd1148eae4467e32c9393a544ee3227c99919f44f9164b8bb40cce32d255f8f260a366305)
(k 8 14 0x325053dc8ca1a4aa4a4950da2c3c64a0a415ee9332c43e4a0a72ce4a77b2498c168b030b325c405dec94989788850539868bf88a350b465ee3bc4e51b0d46446a0e555de2ed2707bb3c1cefa2c461e125978794e497d451e8d2aa2c68aef2461628d42d661665d8f68d86858aec7b176163513da360e77c3c24683c45294c51a24698c45de0bb92c8c4951b0709946cc6a2bf24e24a93a172f2fe6213192d460e28b2977b26069d077cee324453b8282356624d4b192fc5288d59c15ee46505494a5106599190f73952cec3beba1e452afd073be8b118788f3bc9592377c14598b31ed4b0f2fe06a9052bbe067b852c343a824d1a85cc40d69346c754b035f8b32228b0f65254610e518f74588bbc9a9395287b81c361e1eccb25288cac43d6707404a29455284ad0346d274129f2946c345ba1611aef81cc60ac1)))
(br 82
(br 120
(br 157
(k 7 11 0x10d979ee24c96c2c9541486bde6e25f0d414f705b438df0b95a3c96a323d81bcd6a341494952f74683f9ee7b1ee8b0da9321a8c9ae5e12c7b232b725a8c9be170720e878a98281fe430341c90c3eca43e3a11943cdc4acdf3f43e16b324a9083dc1e321ac3161a8ca4c83a1e314a986855436327b97886aa5198e84b11941cdea323a2a33786a327b0da97a329321a8ca1e16bf)
(k 8 13 0x11b2b4645f85f9ed4e4ad1708b53cbd270d07b22d0a4645fa247f3dc6b9692511234b148d465270707b11234b148da792b45d7e305510d64acf6c597c0c9b843cb5213de2e4dd3e0bf2d9f8a714e4b21e5e29c0f7a6a4cc13483fa4d324b07f4c91228c7b4297c24d3244a1d7f0b2162ac8b5390511f0b9584a9468b20aab25e6b2ca8288b2ac566926b96c2e0f270b32fd27b28bf1ac60c9e024fc9bd94bf8592b4dcbf0d65457f01968358aba1a9cb312554a16bf4ae071d))
(br 95
(k 8 15 0x4ed0b4ac8895996aa21df1d276a8c2d321df1d09dbbe8a21a4759659a8a36529d256a8a5a5452d9daa49491714e65cbcef0d28d22f0b989495552d0cb94a928d8eb0496a2240c3dcb51154982216b3129465114b552609ee770f232ada566583d97e16235190970b4e88d1270b32d8218296c2c4e98225a7b54c45299dbdc469de058d334aecb473dd96858c895996970ef3da5628f19126ef65a160a52ca5b04610a727c4152d4648da39ecbe1649943a16164bc8d22e21e5f0b10a60865cbca5c2d32ef81888a0665a2477a641f65a46b044451a3bd2b96aa63a08d86d4486a1e1ae07432562cc7b86aa41dc7f258852a4f61dc7f0775492d429ee8e3dcde274852a50f0b060c150b65854cb485a6639b04f6ef1520d67b10b358735386b59a14aa43c1dd970b4ec667721)
(br 85
(k 6 9 0x42d0511a8592d25a82b05df0309913303081d1d330b77c84818c12a622878a3bbd1143e4224465b05191dea98293f43e17270ef548a28a996bbd4621a88cdd3f43c4464650e1e0d6a996bbe431d)
(br 75
(k 7 10 0x3dac486a32a71058188d4652753cac4b4f657d2f358549ec8b87c1c2c516183054450321e43e5a2930f4b6431d21e21e5a1f53190cecf613b54c0c4ed53110349ce43052431935bbcafa4e5b9de2dc82c9c98a1b1906b60bbe42cb)
(k 8 13 0x121304a94ed270ef32d8254860b1490bbd1911b3dd1e77966a99d845bbc60a9e4f2f0d28c9526592d93a7c5249990982548c11074aeb2992a64e1666589977c844c84cc8662c120e77966a99dc2c2925494653bbc2a566539970d9089512554ac4cb1dea32424e952b30f6a7819111169dc1dee096a06b34892b10a93bbe423bccb60ca4839de9287b4ad0721a88a4ab33be76a9829114152f4ec95c9c85bbc24c9d214478decb9cbdc1972f14e693bd0a32e4e09d2154e41453c356665cbca494b85bbe77218c84dd11495527b08f3d8f745c1c85916484a91533b3dbbc3da9c2a5621532517d4615b9cc3454a7229e43199dace1e8d)))))
(k 8 14 0xb341cef4649091941d4699878a72cde2484f11464ac3c4861eb73b862a34809de3160ea310143d66146c520e955b9de5a4648090d9b9df2114e59bc5261deab0ad97bc59614b5bc1c5bbbc19692cbd1a77c8c28c958392377aac97bc4a1853d14c52560e50dde2970710b51ace4b0f818f14dc4652d305df0f06d09f90c666e4c4c1958974c498b05df0512e305264acef96c04459565d88b2acbb9685496f3b20a458c53ca4c5b9572d78c1c5b921416561053598aa90c182a9d2641d463bc87993075d9234c4c120aa70be9292b070ada29654b51d4aa4a4c4c182bbd57031074052e8c9072542f92ead7894b20e85a544c5014f901779832155b2e4e91)))))))
(br 129
(br 85
(br 119
(br 96
(k 8 14 0x4452d0eb313145787b61c94216a9d65414494148bd4454faa1a623588d272a0bd41b683318f92d495312634385875294928faa1c3c98a52a0c7c7a8911664b0baca1c24b1fac8c52831f2826b93a6221f0b7aa8c23423587592761d6829125b31928ff4c62a244751c47d1ac590b23e92d35aa499528af0f61ed3246a958a4ec96d1c146893e94b417ac841aca7a093b2b90f4693743d0185afc92a5a9888f8913598a8dac9470eb210833ad055218b2123e53a17314c86b14ac547c8acc65305)
(br 78
(k 8 12 0x1ae4aa312596b2c26caf0f651b0e8a23685cb52907b64a5b213e9114b5210a396c054b4d1217ea228d92125a90d24a2ca48f8b1254fb396589c9f51f51c8c90a524748ea8e72147491262be863ece4ca444950ff4c9494a596bf0c394a72a3aa88ec447a929525398ea8e5b152524e44e4bea38e84cc74a35293926e93ca41ee733b7a8358f63f578919f46f1ad8707272448fd107393c89ca54792c5219189092289222799692d64891242a54c885a8f370bf469253cc8c929294aab21e57f552168ea7251d0648cb5962a6858c317e8f2d48d4731)
(br 60
(k 7 10 0x12d1eb2115e314ada28fd4b44bc84fa23f3932deb4d1fa889553163647cc5519272429cbfd9723222488f51eb799c864c744ab0dfa474af276f512ac396c1c30e5a888c326c837e8225394da5447e4a915b841a5442e4a9165883186bb272915191b3f482a448e8950be753d87585a6d3331)
(k 8 13 0x3f47ea423f662b7242cb098a65366189c8f544992950958ea648e9322ca94da2947e81acb2a5889ec3d94a1ad87070871393ea55ea21c9552adc50e3a2248e91a449ad8652c3dd0deaa35487a8992264aa326252931929310957aa3b159cadcb0a4a9c932cb07b5d9592b9273594348d470748cb414aa32c62a3241b53264a6dfa504388aca9a25c6d9c9f56e11a44a9e5f51bd44054629e7b202a335a945295547d2a9b5484747b9c86f1ac7b96d646591f2f91d42cd6a306b52a464749998c85231b02c912a521e8e91d948b728c619ca54998a84a90f4b58a8908ad2539484fa997e83aa54399f44387720d2ab702cc450e223054d9327b54841cba20c7b10e90a264a45672b72829486b9cb2c990b0d0525449320d6959ca8d22af))))
(br 143
(br 101
(k 8 14 0x115a19397ea7444a94991365ba4448982c492d13282c85398589528ea9a8279246a99f2fd28e5550551ec62fc95416a70b4dcc4608b7216a34887887360afd3614a89216992448a8fd91a7491a555f1d042d5a9b27495225291e339122f930860ca451e167ecc47ea7323262a08a52c672f946bfc203071fb313c89b294952828ea4491a36521d46d1e49123a4890b234ea7312d85a0e8a9fd322648d40452a2a917cb345664a414ea282a520aa09d4ad25a4a68291a690b06b4aab25f89166d5492a3660d0460c1448cb6623c419b1d246bf2d15e12b5948d060f27)
(br 96
(k 8 14 0x14e750ad4c5365789b61c940f65ba6e3a7fb145498af50569223aa34777f93721725988809ddea1313ad54a53d47ca530114157cee405362356725aca1c8ba3aa08f523a7a99c43ab46194a8e9eb013b83e54b491eb012162b491afc94d6a32a69391a878a54c4f596854a95590eeff24b271129cbd6832111a3d61e3d6020cec511aa51d501136a71021d51226d1b258eafc48853937314c890a4b59505523fd274c65305)
(br 126
(k 7 10 0x13941d1548c64a0e7cc9c7c8c94e6b24e68ac3292a28aaa2a4a9f672ff059c8501549214c9f2cd096c1d2380892d0df249c8acac839f32da488aa8ca720e91c9491a2a959cc742556e48c9b4c8b707717d9a46d36993a9231ccac93a5651a9b3e4918e67f95351cb19cc53a4a4ac8d369907912a994dce4ce21c7c932730f1a3ce41dc92a6ca73cc8d5b31)
(br 91
(k 7 10 0x19248a8c939ea8e8f69511a4a922cd04aabcff3c896a945292aaf788a515e7f9ec7a8958ec1d524c50711a4cbe59a7722a8290e1223c53936cc430c552a3fcf92369c92a5152d5064b313c82464a4ccc48ec544c922f966a6c2a4912360a2636314b2d438a91f2495528d25a8da459ab3)
(k 8 13 0xf12a49394f49d7e9d24e59a443c848c2e629b121414ea234ce6490548bfca18ff2a4ee1ec954dabc98a2a91b345287c9e5054d89b579fe4c4f966c6c4aa4a31543338f948e0225a54b0c57a75920cea5112af5f8953250124e8582fc2e62017d2b2d8eaa62a42c711ea8d7cce452a3a3e60213ac36492725aa942d31153153e5232535a8c50c9899de225242cf19c9f26720b1b488476732318a3c5395164a8dcc4495e2f93c88aa36c3474f91ff4323a486630b2627cc9d3aad23a7a99a9392d3358609d87a2a669e35318b232b91d25af512d8eb34af8b89d12a9125a4e835a729548c9c50446ce4be4a5150c9a089d245f32d09112a7927682275f33938bd44e8770ef394a95a12d4e51a5f51b0c4a92252446922f93889597c774cb36bf07)))))
(br 131
(br 87
(k 6 10 0x20ccd13244afc49e028ea543b90620c7b30d52254cd5b98b3313232c995899a22a995f9fc8e90693139476a69d892a529cd4c4889d9ca3a64cecde27248be4b114f96c762e6b)
(br 95
(k 7 11 0x789535111d54cb41525f8e8991c6760e27f23a6f93a74409264746746b044a895234f252d37087d451a5f10f38cec8e945546521c5f3274e88d1c5523e4a924d82f50cb3f952474f99389d95d1d4a9454c53b3e441c75320d61c4e61ccce310e63f2560ea998eb2d1acd)
(k 8 13 0x3d55f11d7aaa527314619eaaf8529225793846b0c35a942365af554899224f562a8c2ba2eaf89d3c52d0f55dd7e4e0c396a2a505398e9f47a82ecb63a3c48ecb49a6b5498a950f94891d4c91725af94451d46896c051d5488d2658acd1431f4c54a89166b062549d294c33343047193a44d625439bd45292239c7452923274992d1063589149899272969c52a3d5632712a5287b202b107b96c75ea61aa49692a7ab14989f24b6022a44ccb63acda79bca794f0e35f7a838a75621253ca4445eaa9925680a74f123a93a2e2ed1d45e9e4accb1968d2527ca446590699afcb59a7f1065392d4a85d8bea32563a0ee53a554a11a5b8a33064f4124e96a731d22a1c65a16538946799c9833b7a87d1527ea54a72cd864a43164a79125ac8b3a48a2aa48d94a74a1a9249d433150261cb59b0f)))
(br 155
(br 95
(k 6 9 0x294af3345295e66c442466723433aa448e569966bf421f4357943528a1be4a97ab04224c1a08c1469f233656cb)
(k 8 13 0x18a670f7111213c898a4f214eab42ce22a588d10e629ed57908c52647aaa60ac11664d89399a9919ac553c6c3d95a19c7b608b38d99618258a4ebe6f20a419962172521d21197054d88895ab316e4c95a15a88acd0f211530552848505262794d89d59ab58613acb7a92b09d809331111a54932fd1153e50659adc988998a9667cb2d9a7f1662cd82315ea304c52ce4a10e9b2cc62b36227e8c13d4598a7a9a172519a42d67113f4f61397a92566a6c66a0c3f52566acd6e49c7c9152ce4acd1224188710e90a6d82f5a1c3c3c9523e53212a48913153e56e3d4c5609251ea62c8462c1480b34f6152629fa7b0c53db048a87a99b15306823d9f2b7418a1ce4296b24aa0a66d5422a90d0e8e27491306aa4552142e72f51391e53a4c90b48c3596af))
(br 149
(k 8 12 0x32c5698229a98d1c2c6be989fd974f1322959608754a9582bf123668859ec6716693c9543568c329450cb33db3622292cd7e8832cd6e2b2c33d45faa22fcb3acc2ca760c3c5f99a4a61e1fa193514dc75e215260ca5318286746d43067a487d9ca62fd1924c50659adcc128e85b2cc232d1b1e2828b712144b2e834d15a5b878d45968dcc48288e90f4332d7ec19387e9ecb732c65a74668a3aa60b1b0cb2b6529ca942a24ea65396582657f55415fa8dcc419e4a14e677e894a726765c8c494cb90865ca60a15248525a4a52675fb051aff)
(br 101
(k 7 11 0x669314dd3c5552d8eafc8eabc267555fc0425a8da795553d435788d1831d4057ef514a6694148835a947180941415ea1ea9709166cc4fe10baac950d14a8295543646651822264a2960341125436b248e4291579410f560c746094152c057f27046a9d0b91941525394c64e3e45891d5f99b413c6861224e98331123294e42454a2766224583277a94720b2748e1aff)
(br 95
(k 7 12 0x10124e7f89bab899bfcce1f31d4c487a9452a2acd22aaf22a669e2ffa1c9424ea5809013d4cd08962abca1c3c668f95790152c9e4aa324e314b31667cd0e4a98bf47a84d883a1bd4a1a62939437fc963a29f251fe282ffb491d5061a10e9d1f2817ad0e1e49e02c1)
(k 8 14 0x334af0c94e64a43696ff2424b521609218692d183218084cb343fece2659b150f23fd0ec192c3c121a1c3d828d8c119b1146e021f27f2bc3e4fead304a18414b26299c2ca1a7b99c3c4ed1b90849b060aff92d3c304569829112aa53361e43cf1304b10f14cb350d7f879274cd08b9e419de24ea943e51a93a442ed1d8ba1ecd19a4858a47523a8bfe4a991314d93161845cce22e9b3cc944d94b43789272961e4c990a6d3a0f992a3490a0b2748ab462862891a1c3c938a5869eb419089982b069ea70f53f8a5474cd1f2f5a787eb34f52472553c8e843b05ea4959b43878a0a0ac116e415830d056a74c19d8b79527b10549c6e9e152cda1c95feb3))))))))
(br 100
(br 89
(br 66
(k 8 11 0x4dd4923e5465e5fc944da1624d5226cfd2a50b9291b10ea4cbc1ec8724e5f0108fcbcf649c968aaf25a4de3625a7badcafc6ca4bf63e22ab1236f7838588d6551374be8a98a4c48d5f8f9635452d97a6c8fa0e8d95e9192b0c5457590a0a265ee8d87b95f498f8359548d94557a6c85a648d95e9192bfc524834b56e2dd2e25e7ba3eb75188392f42d5f2520d223dd3911792917a4cb51a20e97a032d11b4698610e6b11c41bde5f2925e2968d30d2f948359348595485946932505f7b90e51ce552f5)
(k 8 13 0x152b70f68e8a997a163290b82a64498bf4853223a99329212432b82bf430d5220a4ba4430d0ea95b8ff09b2dd223fd532f24a989257fc2d3230caf216495fe997e9d48d84cc75fa23e9c8e2b70f746d220df2f0ff3d8df1b2aa643fcbf4be468fbf68a1ee90adc7ba42993f4ea474f1186a907fc863696a445489110ea95b8bf21c4ee424397eff4c89b24546559289da5ea912510f3954adc7b92596897a3696c9443ce552a37aa3420536264ff30c4d932af7e92128cf721661c15e2474339053f90e1d43590f2546b0c25e3e516560aa8d92bfd52ad))
(br 77
(br 91
(k 7 11 0x10d3bc7a83dcdd5e4352b7f879485de15f48b0cff3d63f4d0671a522435253c90a4bd4b14b415213ccadfe12a2566e4e52e9125a8da149ca4ab1a36798f89723e82a424152196a36852362248dd152d929259c9e5df311ea7f8929eb2f9b88d146f514643a163ef921a98a562b42bd46851fe95a188295e912b47f9ea46e62852628da563f15)
(br 86
(k 8 14 0x24a9891d3e63e4750d4c4f90978f9de4c63721237057f98c9892323e7f8f197cc51a4c5f28721e77882abc92c3c46cfaef28a9c91d23b397ec7e464548ac744e63f3185886a3e4362a47e474528a495fa4e8612762ab922b1d0a8a87213c9517894319d3b319791509cc35313c9154ad2c534f98fa622761a3f491d164a4c51f8acbc8f9df21091c7d5e21b214c4f28dc15fe7b11fa59459b9052731f12587a3e21e5e3bccf6321e97d449bc6c19cea4351f3d8b943a76464148da145465ef1125a5a424947597a766243487cac4be633715f8dc7e2a26f1b28df2c3)
(k 8 13 0x12a572be2731f8aa46a92027783ca0a7b9ba46af07fa155e1f43cabcf64148f9fe5fd5c2e52a829ec7f8af122b93dcbc2e66e77c6e4612f78ae66241454cbcbf2548f95e98a162a9917e92a0277923338494f28d0ea618f69d538a2a143bd01919f42fcf948cea45526484793da755e4acef4dd1b47c1d4f6970ea428414f6ef3e88ec05398fc8ca290a17f454753b155483c9f3250439ec438f7239281450e7b8aa7572fd22e22e6b0d7014c4495154ec369e4c498a646321c5790b4ee1e7ba1854bd44965a8db0c3d9eaaf1fa61a341158eaa4f62172d46d869521642c7ec8cf6438fd61a763ea3)))
(br 97
(k 7 11 0x4695efd3da1628d0b22a2752d7cbf4d71f24a98a1a35a3e4c51512b47e2aa91e24a5528d0fe1ad022a4f69d5692529b2b09da6a0b1f7ea9c3f63e87929978a311f549faa78d92343c25cef2f5d82a27b97a9e561bc51d7cd70713a272a92744ed34f60f7237e8954c56e09d272b14993953cac87aee0eef)
(k 8 13 0x73a8c560e857aac406b39c1deaa90f60f69d7e8839de41d155fa7532b91de2fcef4c937286bf17f1f3bdfa52d1b1fa779321fa6b3bd0b3b83abc8f886a0f3b1ef2b0f683abd0604acb53954bd4b903b448fa41abddeb70fd5c8fd578a97a8b922aafa1857cbca19437ac5c2a5eb3b042abe870b5f82bd332f096bd62e6b1ea2474f2f9232dd5f1b09320c962e4f5286af3d85f86f54bd4af35cee0e2bc2dd722a4b77a90e57d2c578af4996f1b1315c9ea57c2e3ea325e09d91bfdfa3fd6e4bc86c9ca30f6b93d4959faff53892bfc4e88aa765eb9172a3046c95724adfefd5f8f52361f56e970b94c89924490a36975bcc5de2dc9521e2fa8c2556f272be2c5de5f896afe2e2c4a30fa955bbd45f92f3bc27676bf4984554e3f5072f3dae60ebb))))
(br 95
(br 73
(br 93
(k 6 9 0xb33e48aae4668f94553a3350b111625c8b94ebf47792b7e84dbe4b3928f92cd15a186d22b2d1e42cc5c9df15aaa765e9919a1f3435ca8c1de9d9d8f113b96a757307)
(k 8 13 0x276764d84ee2a9d26e5e9909d59a3c5788acbd1743572137157ab043055f07078c943c93b079d91785862c5d0b09d83ced463fc275158398a77cec598aa9e2ffa1c2c4b4f1368f93ca6d322e48d25e7fb147a81d53ab94698b3b22e4c5418fc2c979ea25ef98fa4a9b60c7415f2f628cd7e821499529667c86294a429ad832f4d8c14dc294d6651faa6d0617011724ec3c5154b676b98390b334ff12d52c444b67707428b1046ca53aa50cd18497abe9d8a89d83ae51e13a3cc448e89d5cc1c788651154c573554e8cd3ccbc2e65eff0ff13aa53369a4762a0b32d25f5598c2d3225e8ea6c468629a54eff18a404629d4d22c932a509d42ce24d8a54147546ae5832b))
(br 76
(k 8 13 0x4accb2ec43c92c743e63b014d84ec750165820d3ab92629b5d93b32cbb37c5c95866a6267203572031711a7ccec8786695c5ca622c9fe5680cbd362e4a54c52320c48e4f01658ab9972724b3b0b32a3311f34392c5c1b44953132a75724552b66cbd7687078aab314050e334669172ab2f98a1d762bd31475662871d4c53b0ef8ea026f5192b2871d4ec0fb15969e24b63a4beaa4be57312562ee7647d2f2ee62874dc2c9594321e161524390f474c74311d21b0f31cbc859de958a72e662315314acb4aab0b9299d364ac91cc448e5653d23988a72e61b2f0b3418670ce5465e634d94513b310aab343c957626c4dcac18d3675010b519898d364344ecc50ebb12345446aab314ea0d96ff)
(k 8 16 0x13b2672f3e50e859ff0f4750121613a96cad014384b50f2b4050b1141c80a1619d0f24a8e98dfe11a97a16b93e4505727c96419e224365ea1c3c7ac050ec1096a1e1615285a1e2283acc18292c7435c062e22f1d29b0185a8c91a2e11aa7282469f28705718d3a60a6dfe1bc3a943534b2878587fa16cd09b7f92545cc69d2161f4814d90b45d1ac18e835c9cef11f669de93c8c306aa93c5c3369a5354919b4143c2e02cb10b529fe216a9444fd4387e91eb913a54a2249531262b97ea1d7615f0b17680c5c4ea565d882cc49d41bfc48d155c88aae53a529154c48aa469d5d849e5aa580a1d96b1)))
(br 120
(br 97
(k 7 12 0x1251234be9649576297255987543c1d65f0d2961835f52e5e9193387c95374f1664850d25e29c7f5696e23c60c3d1a5553123cf3254d8ad3061737082a3453a9a59aa5fa4bc870a597d4429c8f91a622e54a5999c29c8f919e55a21c4953653cbc0d29b5286b54846a6c8f5c898ae52753c15832b25e1526b1fa236a2a714ecd9590f19b231720ee8d23d5a54cbd7707)
(br 91
(k 8 15 0x42cbb1255788f8b83dab53147447c048ec365e7f90d4961e9b20223caf419014c50f48490a5f0d4cc80a623053186a4d0b4dcdc42c92bdc90a4b0f3fe86092a9677214148792552b366eb310b4790b51866a3a296634b23a4e4c1989ff0b598ff23ac1052ce5fe8ebe42827956a7224a792b497ce66e47497ce6963052f314dc7c419663342b64a87cecf6106995dc1c4751f3a92e07cc7d9a9b2bd221ee97a3b0d19493a628e9ff25414579fe8504dcc4f282892a3e85cc5ee7511f98a0ecd4c883abc978f71ee9b8fcc44892f2725f1d3fd5a25e7f8978fcc48fc1d2acb)
(br 82
(k 8 11 0x29c4767685a568f1434794e15285c7cd63dc98cbca71fe2a4c5979ae56c1276959ee304af35c1c43e160a9a59ac478d70b8f86b06b56a1f3b83a8c4698a8588d314439ef0b27621c4c9be17435691f3dd2b23b170ad95bfc56cee4a3dccd45d3b83acc879461ff1f4dd2b47451a0b0f609170c72f3fcf92e55a22eafa4c7ca3a19dfe1fe950dab997a6442cce7ba8c43ab49ba2e23b17a791d8f89da1e1e15b3b4c51d97810f398fa56677fb04b625e3e4aaad11f43a2e7f88fab50197b052e9b)
(br 73
(k 7 11 0x21b431f31f09b5ccac3e63ea309b1ed5e2659a2ec51936b99887b91ab915ec57c83351f173fd67251f259a022e4af2cc85c066e1732f1315354eff95819d73311fe57a3af98fbf447501a183aae4af9b931314579d5010578fd53d2d0b3ac763e0ea82ae45c96653bfe56c10bb45d3b5c835ced5f07)
(k 8 12 0x2ccbb15ecb1665d9313e48ec043051a8e8f728df22ee63254dc5c2e4af20ecda893720a66d3c4aa0b1f7e8539fa49686cd0a3a19fab915165abc4a99a13d063dc98c7c569fc8e83f98a9cf29b979ec4ed662b4569314aa0ab94d886ae4af12e7cab42ba4f236592f21a45c36cbe4ab913148e4acd5da1c9391f668958e8a728c52d398fa6c51d558fb2c828a3414878face630b0a9538569828d20ab94d83dab4a1a9d96415664e47b973313e4c10c15395ecb20ab38f8a8a9ca892faa9519885b8f887cbcf7a1a6c28aaa1772349e628f8ad29cafa1b2c2347b7bace4aff)))))
(br 130
(br 149
(br 97
(k 7 10 0x2b5fb494a44a92653966a914e46d2d236a95992d9192d9884d97556967290d63993133ae435aa5828d054c44fd969291526d8d93360a5c888b74452e15b494464625b113f662262b92a447936ad26236a9d8279)
(k 8 13 0x7e9532f5da1c3bcfd2a65e0a997a9d9a0b333cbcef5c9ec3bcb1cbc6f98c2c1bcd22cc87468609668d2e4f6ff0b93fcf63f4a919a7e9528f43866a64438f6b9658cd264b919aa959ac42a4c13d8cd2b2c1468cd244a918a469526f5986f13677c8cff42d96a52628a8549edde3f4f74b44c8f554d3515418455729525c1073166a64308613792ea56587b9727b11f3dd2d98a342c972970992e51ac11824851f25b0b43662794d86092207b8da44c146ca47fa64418cd46911505495882f9fe8d3faa42a4913f8c12a4eab959adc0b35baa4999092d4847aadcfd336922becd888858a577c85112423bc8366a5ab716b4c972fd988a53347ea5e5ba16b98a89b152f50c51bd4e42d272351ea51065291f53d2f4c51ab916649d4e505315cbfd8293))
(br 119
(k 8 15 0x2dc6b15a878d67b10f7aa630b24a9312f4cd5a8788a982ad21e7b155495826ba588a88fa1e9ba3c6b60d05494c616c309195597b34f54c4933da0c3f61e2dc91988ad2e64643d8228aad0915bcc487b0418c7b3a94944587233c8304798fadd2e1ec930b251cf798add069b1214ba2a3364a334fd4545bcb42de5b653de62bb1314556e528a4a62b1418a51fe791ff153f4c15689925d1516248441b352d4ccc576cb)
(br 143
(k 7 12 0xff30d5a87c846193665c8c498ad618a926cb724e82c116e3043d8c126536b74886199626537213044d986fd56cc446d524952d2829bc6d2232c26cb34c96e9103cd2642ad0a49e55afd988cd52496c94fd32e46564549734124e505477fca434a524c9965ccc5828d0c13f4d6304c52dcfd3d861b04fd1825c8a58fdbdac7313cadd3612613659d7d8626cb35ba44ad8d85bab59697)
(k 8 15 0x4bc9d854d3496d244c84d976ff3d5535197c942a49937857cbcf646c92a6245d2f60a0d260fd3c97254a1aad43d862232312154cbd1b0a960a36f50fd5c8c51fe5cbf5325445465f4b46d3b54c956625e7fa46879ec48d314cd5a87b0c304915ca347f9264bcff3da0c28e87a66423fcc324d8224a4194a7b24cc354c35374f0fd3055a3fcb912324e97cc532cd5d8832edea1fe992944caec98a4e1e5fead15ac186b2c6088a9830b46c306168f6184ba2a60cec3d4b9978fd314b7579ed061867f18648551265292e50d3dcbc122939788d33496982b95b92d304af3dcec4c8c3549731b2624c51b0b598b71326082665f315b8b74b8949315ccbd1a910c122a11b5560a4e5e2bcf65ba0c7e898c8454d161aad10b92c3d3606f1fcaf5ba0c5297257ab59737))))
(br 135
(br 97
(k 8 11 0x1fab341c7b096a54b11629d83aec83982305522232d3056e2c4877ecac2752d428876088fa54a31462150ec19c843cae2247d2b7ea6c5d8754a54e0f723305de8381ed4e3351f2310e47b043a8cd94c1e56129908a34e92966a9447e72889fa1474b4bc94b364b232424954643b05362571f19a7512566ca447cf6305363d6168759a345d87b0c6a3051b047687778839254acf6755381624bafa472b0eb0b1f283aed1e304f924b2309cc7d2b7ea22334c192dc43bd2b2467cc7e7247cc192d7d3679)
(br 93
(k 7 14 0x454f92cd0725c24a95a0f2f2a99423a7face4a83a3451966439361ec875c99b2d083938831ec972ce42518a35c9fe3e48f439253bd0766a74919f23360e7925e1f4cd1fab99183db34f528a66a2a7ca1d1e7784e99a7acee0e24a9d13acd3d4264f6ff24a7a8cd3d65a8759ac4136f57ca567789528c51cb493a7679276f51063cb360eb7)
(k 8 16 0x11721cb71de8f841a1e8628eef16f1f29e967b28621aa19ee0f3b1de4ee870b0b73fe561620fd2da9d1a6f0fd25a1ca1a8eb79d83fd32a7172669ea48e3e25e9d9fe5553a34f61fe66cac8e8997fc9428e7250d4b92bd616b312f919f28a8cea895e6083fe5f0d25e3d9ff25b4836bf4912a4af3044be467cb36aa1ed0b31433552579725796866ae45199af91feb3146c1468af31455497c949cc34f6a718ac13e4f210ec11de8fa8c43c452f08728d0a4e9116686924a7c9728728d828d5290d3143da9643677434ac3ebbca1be43d50a484a362b044aea21fb1f968296aa8f9128760a5c1eb373bed223efd0ab2118b2d599f22242265ab33e59a3bc8fc74ff60a343fc7fa147f91f8eb15827c9e56e9b)))
(br 75
(br 150
(k 8 12 0x8dd3d3712f5bb2c16f2f65a9e137111261624ad7d871b9bc041eb5f5b91b44586196b7176c393cac58a6e3d5062c4a35ca463e41274f51c7435976b18b8499963d5775f5b8b31265ba0c419ec529ac5bb2c5b87e9951525572bb9792f46cafcac2528f97aed870713648cc53f4f628c5cb2d0e1523f5726b10eb3498c1183011369149c194a690e9580bf58628c4ad628f0c35890eb3085808c54890e314f22452a9b127488f24ab2d6f1f1724744a94723528a302bc8d72cb438a521cb92ec5494b3b4984c6428eccc7aa3b1f27695906931367aaed6eef)
(k 7 12 0x11b4acb332c90a5ebb0f25192b1d26c47cef4550e4aae45992b5dbfc4ea361ec6f3fd8211fabb043bd0147d832f4392a11d8fa6d4657c5191f43a6c97c9c21d2160bbd96a51075d883c6d2b20ebb4685ccac4e8b94ac05fa4bc7fa5f2b1397ec7c4ac05360539d4f241d1f4a9ecc128d52c3236958ff5992b1fb016192b08f61c1d76b1))
(br 97
(k 7 9 0x5d99a8f29cb31393f4be6693992a6c5c95a548f71facd538a72e43f5213cab5360afce64af71facd599d41774f4d90b5982e53659cbe5616385c941d672fd8f90b11f3dcac1e4c156a6dde87107af9fe8f892a6c66caddf29)
(k 8 14 0x6594f2f5d88329cef32d4610f1f59a441d5254ae5e272609fab30797e982ad8f9de4352b25e24ac15192b1f3be3a9b05dbf4a94a83f4a94a9ec8f8c1276628689d2464a8797945048a1d67257bae424a4aae48d9ee60ab53626d2b21acb5d86f1828719695c84959455464af759bfc9594629e97cac929fb1f2367ea4aef4d95242c7b4ac4ae5e8f9de9b32d4e20c9b11e7fb2d2b41d7659b342ecb31fa8f9de2b56626286aec9d65a1dfe1765992a166ff23e4afd1de4783bacc2ed0e8f92a7572166495971d13243cac8388f2ce4abb66ac41ee0e77a560b94e53ab1334a723a4895aa365888a724a9eeb91463e52533b04146c560ab53627442946a924acd4744a4f643a4448ab566a5)))))))))
(br 119
(br 97
(br 85
(k 7 10 0x2c53a4ac544ea2a90c8ca18f5389058ac1c255458891f446421224ec7e2aad09d96880d0c9c9f55e88a3e494a5ce43d67296d0c988914486f52c8454912989eb1585a8c85a0e51a0a444f5216a590b1eb59a1a1c8f87d50e16a34161e0faaf4447aa232b0fa50d1a8887d51c2e42c10ba254e622b1d4c6222631109d254a33eabc27345a191d51c7e46fd)
(br 100
(k 7 10 0x214579769d2863e67242dee4ad4315e9790142e872390ab48592b256ff29a98a570542e4250c9ca3cf987adc48cbb42dee42c9d2568597635aa65b072322e60a21e8524d1f4167e2c5058389d136a909d479054dc7c4853a45abe46fd)
(br 130
(k 8 13 0x41cc124260ab483aec83c3c7b8b72b456b064241e1e7914d4c5155b8912c4ad2a454aee0e2b4a960a0c4a897a354e10a46a9d462bc830794a91a41a9c7ba5b5b3d8a4907333dd5b4587e98243cfd3cc7d2d060d2d4f114dc8c43d9a96837a953190a2a23e9691f90d653160c2c4b6224b60e29454c1cb7668a523ead2622354ab7908214918c9525cadc4b485988932a6930715a54c462a126468933c906b107da4ab44454946856d2498a47113cae488896a92889e46f25a833585dcb4fa246798faa5fa29cacab43786f94a945694a46ae420d361ac8346aa5832b)
(k 8 13 0x13143a3a90c2c7b9fa96c1c1174747ca77e8a1d15ee94c44485fe48ca585896b360e2bf3111f43c8dfa4ac7ba5641e667b20e11e85444af919014443493142926fd95945071924a7ea0e608a9968a196e60d2d5e41cc17aa222bd1126c88911a1d2e4641c54cb44a90f1118288bd6562a52919a8f13695a1641d772d0fd3d90b438fd9187b0b68760c7c48d0b43a53110a992a7288a0ef5469251f2853d44591f23f254dc8c305eb2b15a839826311e1ec8b11f0b57895c1cc17a8b714e7b2168f1f29b8f9d47c89b608c1958ad11f2be8b3915257947251458fbf4aaa8b119187c92560d642a582f585a1cf30f))))
(br 101
(br 85
(k 8 11 0x1398387ace6167f88ea8c9cac6029d25aa1a464992a4049cc2ca5a72a2abef951a4480a86918f942cad40546c111b49c8e94b2380860cad238296329a989832b46c4c49c9f487237f8911cca096791bfc4e49948cc42465a59e471d85c8410595a36184793049d91cc5362c49d24e48e3a955789ca329514b8ca74a4a727c9d491a864e4f93eab5fefd1262627ad2d05a984ea4ca38583ea8e36236f53e4245ea8ec2c244c1a0bfe8613a832249149c5690625522ff4764715)
(br 95
(k 8 11 0x19a7e8758aae422a9b22a859f5760949f5763ac55729d1197f89699b0b7b8af1febb9082aaaf3ad1d2b0cd9789b859febb07fa7491a66afaa90b96c762a990891ff3113a4055f239084c526a1bfc5788ca1d3b237e87d15e9923219cbb5ca5407d5dae52620d0e9d8aac4808937f849cadee42cff07b218e627526590cd859ff1d0498f7330f723b3c064226691a6c998e6870433d8e642d272b0934ea224cc762aa5)
(k 8 15 0x2768714a9d866c6c88ced729322a4063e83a36b70cd5c88ec550719b0152846d9ab92b442e42a524221dfa1470742cfd66ac51b2320e24dfe7b89b2dc83ae4a5968a5246ff90849bfc2c4b949ced237e842c47c8cceb114a998f949adc3d9fe858fd7c8a383aed9a246a5202454fd56a1c335729312690a2a7e8296033324d9ab74b89b3fc9db3441d9a7fa64ad2bc2768757898bf5157f93519498a1441cff4ec559ab11fa2147fa0e95669313fe2ab741c642032324d625285ccac4c972bb0b70b795a16bb4c883262935894acd12b42d4ac17b85da64668214fa66aec8398851b34af91ac491ab425e021bcb15692b66a94c190849906b12b420d6e2c4b949cac6697257c8dfa126b9334ff1470b1632316e2b646970cd5885bb34ff4ca0e2b05)))
(br 133
(br 85
(k 8 11 0x139304a505292b2388851a4711968b115ea39cc74272a95b8a1cb43e98a2463e47df3395193924a968c51f672a360bd47aa462ec26d3a48ce4a94a9112bca958896c742265a21f539cbd42465a8e90f474919cabd471b087d0d4a2952646cb728c96b066216e93237237f91115e1cd4b4316e93149a08912a65aa32362bd4631623238ec8450d262bc5ba4c2fc95579371109957a8e3a0e651c444c94693988b70e649c444e52a58d4c113414894387a8deb15)
(k 8 12 0x12329490a2a99adc14c889cd325bc3c2b44e4cd87adce629466ae4ad91a3448d8224a97a23234cafc2de627c898c84e64e497c851b91b24132bf998ad2a416ecd82a644c5214c9078284cd0cf987a347ba42c939aec1f4c54c887c742ec8917c9b96b3443d9a4e5ea874684563a21e1ed772d66a657e4b51f21ef510796826d332d5dcc60aa31ee2892d13f8ca62cd14b214560a264979524be733b1eaf7485923244daeccd2862eccd97a2251c845c932334ff26d768ec557e93))
(br 93
(k 8 14 0x66cec1ee4220a4c632857ebfc136c926283a34e63fc4cb3483a328290787cec4d89966cb51122a5889dc3c83a9b0554bd506b71214548ac1c2355248addeaab242485fe16f2182a223fc5ca5c8287bc1633317e85cbf60e4b47ec6493c162a93097c15151eb07498264938ac1c8a898a664305325fe3fc4b52e292ff82c544ec3e4e32d66c3d6f330a333526094a8cd29524466a656e33415f96a8d9ab73fc3f57257d9a11dfe3fc3f4ca8aae4988facd4ba4e324ec9b1329db34f58793b07d7fa14f509d3f5724da4d922443d96e2549121e7d51bd5571b)
(k 8 15 0x1012c49906692d272be02931323351a244534af66c05271943c4b91a37c8c48849a663a1ea66d4c6289b316524ccbe0220e9119b018c84dd4c6287ccb6668fd7c4ce3a9923e62ca61eb71159290f24b0560890a94a3a3e62abe2211198a6cff13920aa93e98aaf7e90f2428aab4242a52be1ec10bf4854a57c44274950fa9957bf6864b46085892b5b7eabe0e10f88a9488a3f1d14a08e833e922314910fd4e4fa6287d58c3c41cfa62be68a13a62bf5218eabd46294af0f65b9828abd47ea2a275eab104ece5152a4c17a94a1fe90bd522484b11823fcf65357d0c538af5892d0613e87b62abd1190c8c4e4a983844c75fa3f5152bd624044755efd0a924682ff90a4c8795a49e0220249df2934891f1f29140414a839f28acb526224914b4d71d5780d75f7ca447cc04476723e63f0f7aa8e36ab)))))
(br 123
(br 97
(br 145
(k 7 13 0x3f44e45942a228d5390b4152d445373107892946a143dabd115390f0524eb393bbfd374315278856d252d19a54c451ab3088a7c2925156bfd3650c88cc54e10664cbcaf10a524af56bfd67191661e482a0cb31e3433f44b5114a68659a368a22d2f12d7e91a9f98c1c8c8c1468a77e8a7166416b68d13a5490551a0e29dfac93d8afd148c8ada4c145690560a227e8fd444ff9ca35371f)
(k 8 14 0x1050852a55ac9060ab60a2dd926b41c569822bcf6334f120a8cd6e0e830cd4454a3e506788a50918fb044350a888792a4c18fab60a4952d0f68c925a1c4441582f520a7cc7e1e9b13629c9c93e7f93a66a6d4a4b51f8395f252ad598532227a89f8fa9c7aa3e608f547cf29b0ea319164449cbd48fca4f6b3879071524da0f0d0ad4d8932444f95a9b60a0e15a16d3f5b46c7c3d88b29e8fa6ea98784d537aca14a956ace0a09f9bd6c449374989b9f50a2e495216622a5ea532624355e4e4fd2a450cfd2a4f7158f886aa5eaa70429eaa946922458a72e40fd0b3749acd931b1668393729c494f543ace1e1662dc2cca74dd0aada6c641bd0a8a8eb07788f541d924c456898a6d833721e4bd92b3049b2486a629f9b864cdd2f2633f37c1e0b0b))
(br 101
(br 95
(k 7 10 0x2bc455727aac4a50839dbfc52c2c07560bfccd4987ecc56220c7e93a8aac4609532c50b8aa4d721cc3049d09e2ba14b2464da9352cac7c97218d9a859fe3d4ff5893109ba1c2c8a9f242e6227446ae60f3b07ecc5fe6690b13b155ccad26bb)
(br 120
(k 7 11 0x1724691f7cc3450d5e0bb2b6871515a5dc350f2f10d5792f0deb99899b0b07d95856d4e3e0fb2b59859c641bc8356c5686ff095c351f4544dcbc8ac2d7247d1529c95acdfe931312bd2249515172669fe8312f8693b83a2a85a4441d9a4c5febb4c882a17311071515f074a91f0839d915a1abc83a323e63e50e2ab92768f915a1bfd5ab7)
(k 8 12 0x294b30b94aa6a244ad2168bce54b3114a9592226af941d7624a9159b344e54a3189ca95264ac5d96c22c7718c938dd7d66ff0b33e515498ad254854556e49495214f98b8954549c9fa0db2f8aae6620f624d725791558895a4d672f1318aa0e9992f95add9a3e4b31532e53315139599f31726224b391335159cadfe8313242d4a13199adc3fe628a85bcc666b14187f9369310611acd4cadc4cacc3f5fe5243fc7fa0d271966ac441d9a24e2a60966b92325b91949894a32cd3051aa59582a6737fcc452a142dcff98966fd0a346b042666251907155687a97266a3c4ad0706f23527312cd9b2f1328a885454fd4ae6259bfd7705)))
(br 93
(br 122
(k 6 10 0x23c833dd0d1508bc96168dacd0711b5991b08354ade564eca5c2e0f05276889432ce4abf08791541cad6e21eb722b0b838a71264fc1c7face36c9)
(br 127
(k 6 11 0x7b4191a64bf4b709f2354e54c8d16e2dcda4650521e8cd4cf6831072395891a5698bf57e132bf0878595791a368d1194cb25668520a4ad3620a78cad1b5997e93)
(k 8 14 0x1f22fa7c8da169192341c641272b979234fc145689f9184a94f2f85bc48891185842c2d234f80da9992c2d26bf07ecac95d3c9192528ca19365997e9985cc44fc1e5a50cbf4349888f2fc34a0e2a3f6472b41e7620e790f948e862a56642e0e8d13ba1a6245616bf8883c6868f0a7bf506414c93c51f2b216bf078a3e864c57ef914f979193c50546d0b47acc2fe1623c42d3abf9dc1d26b904cafe1621e8f2cc2cd1a850792fc539663da3687119184fd0c932cc27d364457e234bf59c2c539663f57e88c8e3220c11f2320d0e29c4be3282a1e832fcf69917e3f6469f20a8790f41adc419e220c5ca3cb38285ca32fd5fa4e562222153a17c8f58c8c29d324697f0b0478be7907347a3442afe469f2562368641ade0ecd)))
(br 89
(br 133
(k 6 10 0x2967256cc456a56ff23292a5624b118787525a91222ad9885250a95c8c495330f7f89686d5264a888879cc3dea8d2227a8ff9582929992bfcf587afc4990a7f8a925a988be8529687ce5eac9)
(br 141
(k 7 10 0x16e5f22e5b9269b0c1244a95b926b920a3a92d47d222dc92a32889ee1ecd0a9959221ecb787bd40be53a16324e4a2c163e2730f7abfc4987e89386d155e2bd1f7f83fcb79ca445b91a850f653aa5eac9)
(k 8 11 0x26c4c992af0c93d848a35371f41c2353643843e23252c7073db34325162fc838bf88b34f625e28aa5ab48bce63e8d2fd37310999c99256882a6482a364a4e47eb263e21e8d1922bd5b194582151f9ca3536ff083a14ad4697e22e97a34bf4d86920a648c922e82a365ab7106455927891718254cbe0a935c92f059469fa8722e415fa9312f41816d368d8784650a495268d82add9a22e45d1ab708354a0e60849a5290aa44899a48492d25528d5bc1410fa490d43e72a95bb25ea2342b4c98c8991528d879ec132838ca0a87adc82939918ad789921fa7b5fc7c2fc5950a2e64a838c8c1494fd2fc2e5fa83829e29317220d5260854a7241ade1e64bd5ff2b)))
(br 133
(k 8 12 0x9f9bccd4309f989ff2304cd0dfe8c8b74b53b959eb0f21a9593b0b7315689dcad8210b195bbc427e6e2e4ad1f2529829f13e7f8a524a7ad0e1eb73984465e1cd3f31132ff91a3413b60a23333d8444f73348c92c3d2b4c81d66311042b0666f54fafc3c44151553b24bf868f1324bf8390714e4d89f83c8c64afe621230710583b244551721c9ba1c3c96a4a153054f992bf7aa8c3042c66f4fc1c988a9305ea668fd262c1335155ccae0a17253a45371729dc1c2e60e2948aae5832b788a714f070f14a8f182847a642549d47cee2ab922a12f9dc560ef5649174143c57266dc4305fe41cc15293b11560bc57266cac277155c9ea7eb257e93)
(k 7 11 0x23ca716e9b20f230b783a3e569074fc14309074295207cc7eba49429e1a45e4b459c9e55e16f392a57220e850f246aa5397ac3c24650e7698c54a953886a0e2de3f155c91522a8f152a716e9dc1deac9))))))
(br 127
(br 101
(br 120
(k 8 12 0x10b989f2839e4c10bf13685a1582a72cc1e4af488830838ad0d2a05141cec41d2c9791fa5d0d5ab70de3057e0f27d262b91125c9823060a939583cae4ad3343c8fd4552a1731f669d4859315d87ea2aaeae63e8729210c9aa62bb5cc16469f24a3a8f9465253c84fa3a8594342d7e7507982a35824548fa3279091b18f32118248cf3055683c8ce930918fd8c9888ec9e2b432c641d1947d5e50c33c7c7d3cc8d2aab22a2a7158387324cb38f89897e832a64c5065faec98a4cb38c880d4ca9ab446aac83893afe628324e5ca4c82ace561bcab334485313c87560a4cb38591f2cc988f2bb0f3391762e63e598ec41879569315d9448285dc160e4d5458f9f421c799a83ecd60b019190b0af2d93115f234a8af5f8f915f2366c7493866a9e97191065795a2b50e0e6ad20d2a20d1d5fc568699)
(br 130
(k 8 12 0x264a52032310127e464652624c5da35661729315b29405831b0794a95315e8533532264a9ab4569515d89995a16620d685163959cc95a0293528a5086ad21a33486b129c334868fa794caee460ad46a94809190d28da357699126237194694acd598a523424ea58093e9960c841514caec94c6e0e17ebb12a2a7514ca0c569772310b1b8cc5446e0e13f23988ad296b195a59cae9227c9309327e628512b59a628d23e27c46aec8398a5498ab6321271f2cd491234a9232cd1a1274b49cf224e8d60cc572fd)
(br 95
(k 8 12 0x4750146427d0707027e33433184ca329d49a948c84fd54a580c8c4492b5292b608bb14d41961535272ba582c50a4e92b3120229b1f436c6a58c8b3cad010955dcc4959764289d2154b0d91c840b12664f5541845ac45551949a7576276160a5399d42542aa75071907352932133252921f533274f85c919b7cbd2509d559624cc9d07552823d6971da190d47d1913a0aa994584e9325541d551d16222d32465254eaee47150469d49f3e4224c1a49727cc953113e92a6319a19354949ac7c27e871923a234952149d2d27c9d53e2c48ca757731919274c52104ec9c39a35574915598ae49195198c6656fd)
(br 85
(k 8 12 0x29491305274b039a341e4c13ec9e5628693d9e4afd09d588b3d0e4f1511f4a4799392547d278a94345448a2b291294e922b3202f98db344ad0db191f272b1ced2b12252c6d67212625296224d222c452e62957e89d25493a4498ac62a4c5150910ee9d49a944696346d222453ab390835a56830918d8339231baa91546e3e9308d123275289120e2b430834e9254551b48acd9b1924e30a2a465012548f92b1514e274952363efda580c27d4f892ce53a4693915f194abf444906438fb15588b323b0d0c32b14b019091942d213f48ca42466367e9843ca42495198da3409faaacb3980c9d9b23)
(k 8 11 0x129475254349792a588f94a59a27ca72ce4b1b0b94a8b9668bb20d5f45c8fa4a98a1d62fd14a988fa5985d90a9986c8427cb12b4bb919662c4295262c64659ce44f89f31894be5260c691071498debb59b36362e4872aa48d2b4b13e59b35fa1cc930e649a945683da557655e1b2319a4e869335762955a45d2323692d7c9948ace420d707246162850f695988cd0cd1564a9d13249a1567210cd9294b33459a62b1428839ad2afd0992c6462dcb9132ad15e45931334b94eac6761624c9273b16266d0e4e2c46713a5124d43a5c550719)))))
(br 97
(br 143
(k 7 12 0x9c91afd1fa12256d7e36256fd10a484cd4e6022545bc8442b35224fc6d2f1922a668a927dfa45446e332156846a4f2160aac7aa8a2c6721368525ea5abc54d2a2ad631b8a9390ab9cac417339a6cbdfa2cc7b2ac95bf4b72be4aa4b1b90b248384da56b7256c1908c18a93113130696526c72b7e8b7304326422e68257652506334f14d8c94d90a6a26c56a34aba0974909358c8a71829ba0a7e3705)
(k 8 14 0x216f10f22868b78ab4c13f47e88b157331170b78c1c46d9278a0aa187d4c44ad0e320b18db2485c65662c47889f2ee32cd0d60fa975dc160e24682cc5432cc59c64788f13f43d94b432427eace3229c7d14eb3878f148490cc454acc988a959bf60b2b192324cd7893382c1e92850a6cae428aa0e145fa2cd078d8428c180c2c1d54e599832b21707788c10a92ed07072428398212e59c64539525c967497ecac83c6e0a930ad6491b8ca1a1ec879e30b1931ba189099b5b1930b24282c6d660d685962c906b8599af10834e92a2749566aac2ae662ce370583abc608a90b74a90742c559215260cac4a60e4a454c04c959c6e0a21653acc59adc3c8a782b061ef5))
(br 89
(br 141
(k 8 12 0x16e2ec644ec998ca3457901428a9264978f9eac90bb9d93291a1e4652e119549f5563d48564ac492a3e9182a5562151af5878992c48f91f9d91f4ca3449854a94918faae324051f09157c948fa022629b0f69192a15932110a215264656e1eb0f23e24d0a2165229c92a44bb9dc651a2028ca4c246331f3d556cd04995a64c644a6aa56849a357664c1e760c12169f21152334a95b8c91525da350b297a8b919a548996496c4c922548516b6b1abaa946aac244a2ca54119321a7a5e3f05)
(br 133
(k 7 12 0x11906f10a7a95e752665ec91923265e60a0ebf132335564ec992c5921554c993515fbf44bd254c957918494ad3bd04404915b95b195591d404bb5f8b711646ab4990af9d9328564c84379565b9fa3f455add9a202c15fbc433672045cbe9285908cd2b42c4cd4295f3910e14e851dcaf4ccbe3215f3913264cbe02274a90a92650e52a140654c9ed7eaf9293925e66c945fb05eb0f)
(k 8 13 0xbf10ac913f4c89927ea99282c93254a356e264a960c1421446a665e21492a2d6f19052533634fe0a11a6b2eca72a646d2458cd61ed7653d963248426692bf243050833e99a195055cc652612182a33638fbf4414f6415924fd073052613f8c9ec66a0b079d8c18fbc49792f608b706f97892aa4a8bf4f6bb08d3da9d0a49539305eb0f0a72be4a2c4cda18c114e4042a4aa66c9576852be5e4bc214af56c645897e2fd5f250af569831f8a85dc1ccd788af101abb040af4c96c266328bad8a795831a65772f9091941d2141455d324e94e494132bf92d5d075da144957e0bf9295ca764abc4c532958f93a84eac55a136af6489d9cc7dfb23)))
(br 93
(k 8 14 0x1267b20a8c93b879e32f1194e50aad23208564848d363211b3f5360a7b0c58ca0a979086d25e1eb71325494d48d314293149bf4788fd4be4613191a14938d882bf4f1010a79909fa835ba5d2395a6c4ca3623719325fa414831494c91b23429eaa704bc850f454808c5a4c8d0a485153c5262633322b231e254d338aa4e4a2632b263230589325c9ee56937eafc1926b2fe661faa7918b7262fd3c47899315418830992a62a649315260b331068d8bf20cc517e41cc5fb2342864854c557e3360b337a88a9fb0507d5cbc478a0c5893242d3a1c5722e5e21732b7eafd2707)
(br 85
(k 8 14 0x14d306427e819d4a7cce5e31f1e28aa3e17ec1455ea1dcf504abf4ef1d1eb3147c47dfab11fa3c60e5391d3f50f3bb34e7431ea3057e958324d6325eb153c60f332321e31f11f78a6d6e14f212fc5fbc58223b1f28219a6778cadfa2fc0fb1da5bf46289899d2a4057ef183a4c19b55578334a982c1dea484485013bd0490a83058f89cc04a71f31f3d48f9ea950a612b0757ac42be0e3e480c1cee1231f53b368625680d2c3063f211153e63ecd0af242a5334ce1f4a53360233523190a9808c1959072832b4690158c15271b2665f933838c13f51b41ca51cd4e2b480b041549d4a96282c1e9225449501609257eafc2c4c5254cd29949404953064e2550b78864afc7720c957ec1d5e414cd2c6ad0ee1dd5f070ee4388d82b0460c543049d4d9194e52a3e5192aea5cc44d8cd53ce51a52c2555f393bbf63f23)
(k 8 11 0xa1adc50cc539a641ce1e266468d057d2e8625f438093b959394849191d60d2e3ef111b43c98d2e8699857ab6461cc39ade76484951e3314548f92157c8d32c91e28aa66267159290f24a909258ac8c27dea95ccd8248dfabf13653a0e1334b404a70a77e9832b1315b9313e5fa23b4b60c7c9786b1153aa5480a628f8512663279a5c1de225f2145453602f123a4048aa7de3072568e901a59418a91d405e2c10b9958cd2bcea4fbf57e93))))))
(br 120
(k 8 13 0x25aab0ad3c92ab71fa27e4e2ae1642c4aaac5692ab79dabc2544a9be4612aaf28cbf8590b0bf5d8bb59ced2629e93ccc4c505998304e2b1c163f530a598c939d4f25192a49c939d4b1aee0b23105b1882a4e4f0b4f892ab4435253a9e4117335691b0506fb1a3e955bae42be4628caf8585f92797ccc3a935414fa1273acce628f91f5787d20aa6cc577230bf999470b4f89f4ac9ca567113e2bc734e4a88e7313ac2c3ca5a5d4ea910af9c9233892d46457ce616955587315e832cd0b29e97a3e24556535054fccd6ecd)
(br 126
(k 7 12 0xb11274fc14bf0a0982a34484fc9c51ce53a49d1d0739da47394aaac5192a23f3b8c86328c950bb46ac6462549312b48cfa8f84692b239886393a7d7e2dc20cbf1bc95236625da4c47e9242c85895235772398a7e0ab9037c8c37a8d1a5b9191315cc144e4fa11a6708d5d9f43a98354572bf9889cd8e3f234f84ad398fa3448e622be721ad1f8ca5556cd)
(br 138
(k 7 11 0x4bd726695f3b25e4f89513259b356e33632971262e56e2e5274f89da165c93b57ab52b378c113e2a69f2dd32cd13eaf41c149386f47c9f5186f24e8cc7d4a13e952c5ea13ab10fa44a8c5ba320e75585a555e2164d50b96ce42bc7f4e92a48ca4b4a62aa8834ae0a20e5a991224ed071966aac4ae5e27c93caea60995ca4c0c69966860a4d733525e5297255c9c5dc667613ea311d5289d5ca4e16bf)
(k 8 14 0x173052fea6859052329cd543c97e96cc47d91a7c4b827e0b2b41adc52c83a99462169f272652452b9983c9014e4fa9f20e46ab13e2773952848a4c9f5c8a59bc529729f9185ca4c95117465264fa8d2e216a309f24ea69192a27d47270c1112911bd46a513949e5aa5bd4275624a80e6168cce44fc9d46af5581e53eaf29449d1f4f97680ae442d4a24d72578f52e53ec1828a52648ca7c8f891a9ca32ccde0b929e622ecfb234fa3448c91ae53e5ba5c4a9222648d0d6911226fa78a3233538f89923a955788d24e9ca32952724d5f27d4faad9b1b))))))))))
(br 101
(br 123
(br 100
(br 87
(br 138
(k 7 12 0xa11377fa2e16743978f61515c9b47f85a6461a06599327e87b30ca99863d98d031fe97a16b3a191f3ee2e9110b81844edaa2922c3119a59431447b8fbfcc647cfb8ba74b68993f88ba75fa22d46348fd1179a9fa650f1a1c4c6196e8bbee8a0c650d0b59bc48f0b318663a1a2e654887f216a325e8591e917aa1421d722de8a13c899f68b2887f91997913618fb28a593da2c50932b3a191f3ee2ead)
(k 8 13 0x85a640f6829b5321df054bc844bd0b4cbc4829354152efd0c33e4c625cf93790d3d86f13b859ec1ee521ecc6c39a85b8f7290b786a17397aa44187072ce1a7c90b7a88fc0d131667dc5cf907b286b39c9f30da283da169912786886b0e6a91789350f93ee2e9aa45fa7512e2848b20a9d8b98ba5dfa2262de1b4524293a3e83c15e2ad1034344ba1b273bc8bbf68a44d0b30c8ca16899ec86a2e1ee2644d8697058ced0e8587521c93bbc6361c1e6a9d1213d4ef858779f7218ba3230c97922b718623cf15ba5c1df038f8fd2de268c9ee9a4647e8c71723e7e8918cbfc3f54246d130cb1948b0c618f70b5988c9eb39103276b21cc9d3e840ca52246deb2d09d3f94648bc426f4993a328dbf60e41d1747c26f1b7ec4c3fdfa48c65f285))
(br 78
(k 8 13 0x1151b4891de4790b3ccbebb08d465351f6fd4550e1157e9e68ba1e3e2167ea4d7f13232465762fd125741ee4217f2142d942fd1a21a6d0c6819e65f93d166242cfd17f192445e97658a1e2aff085cb48392f194a88925cfd1e649cbe4bc368a4bcff10e4984797f531ff412c4c72708f0c6877fc6424c87a4bf4419261d47ea4d1e24cff0b8aae442c2b4eb0d9888b1d51f3ee2a41c8f98c2632f0ff1586a268b10793c0c4c6428ca0eef4387eabe83a2b1f29a256628abfc858878aa0e4f13793c0d4e2265f22689077a4ca3969357ec1c4988b318831fc8b3ac557e10281a9c8aae52ec3)
(br 81
(k 8 12 0x78a148b8fd454f19d9bc7ea2a78a771f0be4786f8996625c8f0f9438df135ea4423e7dc5dfa232fd24e85bc60a22e6f47c4384537a44ad8a883bc51545c3f8f14557e454df0b4aae44be1a23446cc62e09397c350b9c84291b1717f0b9687f21c23cbf93c5c9386f21e872f1f65f8256631737c2e2af52360f9a1c4c53c6c28636899133ba074f3789721c6f22c252858ca1a779795f21c93c0e3e2871515f81c7d0d08598881d3e2afb3f9214547ea34a29e241d1594a157ec3)
(k 8 14 0xf310ead46c4c8a83e9fc8d4152679ae40e291868fa4290d4688d9fd66c31862e63e20a8aae4c3868b353c59c7cbf89adc2f9de4785f25c4556e8f5085f23d4e2c4990b74b9f44396e910909e27ea5cfa29ca1488a112278cc4f9af9bc7e962bf89847a7245e8a852162156e214266166d47842ac57f1516e858a7379de455170a7989670b47a45ea25c469fa454f585a3c4aac57208736c842dc871b6631512278879a3cda20d4b8aa6442842a0d6e131a2add227e90d4c47e9a4918aa840734acc4da0da992562a10b4a91b31788a1235fa0da57df31748a9c7890e28485a648d22e9153acdfebb))))
(br 120
(br 97
(k 8 12 0x66a9c8694d8ca5c4365e41c8aa0f2f318a7819bc4654eff0fa4e90e40cea5647d50cc6af0af508bf2bc7f4e83f91557a7457a84ea0d6a33fc22a92acd3a7f07c98d0a3a8b34953aaf48d1c26b1b83859a1424567358c8910973064e48cd429caf93d161a182a728c3fa7441d3aaf031ace36ff92ce47f88aa064652745cbd0e1ed15252b33f840d0e5f0989de9e979bc7c9fd4624c40a6c89a163790d13c92c0e5e870a2ca515898f98694322682a1a772ce4a7f6081f50e40a8c2ce1621d6ea11669d08caccf9438b32867b94a455ead14228486a9d8221a839732f29c49626869fc41e6a2e64abf4e897c342865e5fc649b8bfa3c4d2ef3)
(br 91
(k 8 13 0x3cc454aa415159894f47d2fa2ab457d2f818f389a6c8191543486a3f03938b347d4f89a4423515255224651f799194354523f054555ab921622d0397856a1c7ca454f8991b4644887b50c4c859424684f22c8aa455a44d5710e57cd3212452b317faec4bc5b42d3224b45508b38f644d0c42d4d86a4b0348825b0781a843e4c691429392428309790aec34a0e3ed1240d2e7ca452a0f71350ca98518992f1ee868b20e7cc0d5aaf1674892522695113b3a457644d0b799052274d0f389a0b31226f91534c92d48c1cc6464a9a6679c1c3292d38c4d161228fbe4a2895968bb3ce4b0729a82a2692a165d9e6494bb5394712597aec85bcd33318188d23e4b5294650a92a4566cd)
(br 94
(k 7 12 0x41e0651cbc22b1997a4c5197f0b107415194bbcc4d8bb4ac8a97695be50ea382da1c7f2fe1647c59cb521465e71312b8a8911453e51543ab54609b81cbc41454657153fa4c8cbcd2eb9276097959231f4665e1670544de614f2f1fc24e5679afe16cd1135d91f2931513697ca58228b1345423d7648c65f22525163e51505959fc95cd495c2c4d57648c6566ff)
(br 73
(k 8 12 0x4bcbc435154b9fc568f32b5824bc8f256bf5da6c2be7f234f942d5a2164ad36bf5d81f4914bab42368ac12ecbf79c4c85885bcd7e4651342d7644d0b59b342364a7c88f91b25838839f2758692b8292b8a9190eb0d11b057990d11695c545189128cbf191468f272959fc2b52b8aa5e5e4ac4e9468f12b979fc1fe56bf85ae41ed15569155c85c9fd6611b4652241acd9a0fe11b13a2cac5160af328a23454cb9959bcfead6082fcc4b323295a3c2844dcc62695afd76ff)
(k 8 14 0xaf12e2bcf6ad226bb089aee62608bb83a342b63e2be1a8a8ad256bb89be4668a1c0d5e20651ae42757283172910634ad065188d26e06bb11695a862ed065153149e06ad43cbc40cb31725692b21a41663035dcbd0e19aa70cd538958fb15a7aecde3349128cb92b4fe1154e92b40cb35dae51e2267740c4b626b35784cc7b20d9b2b10345662968831ee4295aed7f0b0c60eb439588aa457220c915987f42c85c4d19233391f21f4f642d6691578a1a9cb31433d9257c90b59abd5a167190df131158988f0874acc4b38c944899f5761824e8eb2b20c4865622c3ea627b89aed7eff129899fe26c3da16cd5f8cd3fc4392e45c4d7605f43aec48c1c10e3ed1626975692541433492a76628f13abf25d7247c82a168f0bf131193d84ea3c8746bfd66f3)))))
(br 95
(br 121
(k 8 13 0x2c4264b198a6c989faff2e41fa974985d963314d88c9fa4c91a46563317f8a08368bf315891124b3146d157241c9711398a0e6310b98c0d862528d11a2635985cb44b56961a164a51b2124a12e92d1d4d90c654a9d094a1a85415364c52943442c84448a134c1446a65fe0e70528a82a65720f682a6c9ba9618c81a89294c5728d2430b52b04516625064a47e0a2248f4a498a4a82ae4348b93fd1a85a656e4c411b455cc4446987294e90520e4de632526f110c34d9254692b40cff29509694144ec2c4cc4410ac35b91f41d3346ca54acd)
(br 93
(k 8 12 0x1728d19b5345446b0466be4608c1a98b9335f2630f5479214b5063341b573150b936cb43ec84de4b5213dc2c6092742e2a9088d2567b82953263138cbfc415250c7454d8af26c418deb98a8fd1732d7c88123cb91ea7b8593549d25464f909b89ac2929fb317fac446921257134d88d242b12268aa0e9d7a91544d9a2829d28d722649d2047789d3f6569b04ccb53af53347eae61625c28a8a9b52198a6c274b18a982f52165153acd0f925cc12768a3043ec55463e4977eae62e24a9593189d14524f99288d2269b42e62336326d1138a98229b1998c843e65620b2b98bf5fe93)
(k 8 12 0x8ca1b3310d4553a8384eca666c3125435194ebfc5796e2751554cf95289d58c5c5894a2954622aa560828caea530d3a2744ebbd9b0b12549cda4650b529867e8c32525c9332e43fca532b721646586af2528caae1fe9bc64da22f2946666a5668ff216af0f98b83dcce16a5608a091aff0a599c2c938b99283fae62a44d074565224afd8cb0d3a75046ca5195288a9fa8c95d72a39294c5153f498cb5198b89b04cc854a831365297293859314a5191292651952c8498bf5fe1269b10a1d54224ca74cbfc11aa0a7526b910d41e8282831926f94162e24d334861624b511f345485fea56095314e52be45c8f6295070b1f24c882a328f1ec8352bfc858f94145cc662e1b4fd7f84c5730b3fd06930f952915415194788d2274122a99c6505948f920a99295fe495051d43aa547ea341f2859fe5a8ca0a995cadd9b2b)))
(br 125
(br 93
(k 8 11 0x28c3890746c0c66acc15e6fa984b9668797897a1d7a12e59a1d1a23c87093a6315439b43f51eb358c5ca787ed4c8d479152a697778778c1a291743522b9262888918cb365e9306096651c8bd3d278aae48a94796a4ef54784b527484e6995784869e770b9a796128e2e69f1536c5c978b9a7acd0f0b15e2bc970be938d8f5126cd2bcae06d4c97cef132969179ca52af10397c1c8ba5a938af28a46a46522bccd97a5cca42c97d4c4b8db170da930cd246628ac0d1eb7)
(br 86
(k 8 11 0x529bc488ef52877a5d7293115898915289145572871038394ac303fa444552eb94984b9fc217155cbbd0e16675028c55de8761a7425d4a234899727f498948ea24e0a7f61b042ce5e25cb38b92f3d8b316715859192730b529031ec15e4254dfa515229707b48a941ec45d4e5242e73155b921243592b2a1c64598508cb454893a214950f628a74918a850bbd832904894b29328f230686246b228c9522a9d28ce586af)
(br 156
(k 8 14 0x8ba1642d1ea52162350b4390b24546234ef4bc8ac5c77c2c25e8599522a34982068bc7d0e45d0b47a748b92ec152ae4858874690b07fa7a4c875c843cbd0b7a88bd3c87216a566acc27653e2f155c885a2e8f22a3f91743ae53a44452c6485c559ab114a08d318a226b1b47d0b3aacc8191577962874e88ca948f88c9d65eb34b86f3bc77a4546c314a4c89929492294ca2a7194451545d1e514f52a7152c445c872352eb35cadc2ce5e8b8ef45cb385859c2d4a40d6e1fa952862d2491fcfd3ea758622f1910e8bc2c3bd0e3be168bac42e52a22286a328ad4cb140d1752adc1df372052a528465672f4eb0d0621c7b42c8c8b354d1785a943e8a5418978a5a9a0c7b81adc294811bc2dd4a6594881a750e4a515435193ab0d22af)
(k 8 13 0x2350b0b33f88f9dea12e4b343915484a1c6440cfe8cca55ec30ca45519479194557230c418f70394adc22a6f22a7ea1d72119479dea52c48590eb90fec34e8b908d8ba16a5252c36082dcfe1fe5f110ef6196e132b75cc544e8b35cc659a08f3be528ca943d51e3facc43ae4465de4b8fec323261972464459153fa656e12f2f16e8ca3c7f59b34264a54787eb0d2ec13a822e8f9891794a944bae43bd0b40c3698d4221c6f5188bc652ebd12d454cd43acc4b946455de2528aaccfec30992e66246cb98cadd2347))))
(br 130
(br 93
(k 8 12 0x12f102ef0798a9fa24d828f1623bc8f4c8ef90847a6582f523614e58942652065e2ddde0f34baf479926a1157516928cac4a292f3ccb645d2b24a1ee630324cf336a651ecd1538b886c0d432ce5e1be16233151070758841e528dd8c47a1b0350d6eaf056a1c938a89315e4ba659a252988ea991de2da35820df5342c37ac48d7eae44c821cb75697c8c85f4ca14508b75885b2346f4c9b48cbf6622328510e8d11a46e32cd3f56654cb38a850a4ca9a4e4bd369912b598b347a3582ff)
(br 121
(k 7 10 0x2f48f9cc86897c9c37c2d3225c7b2344bcbe52a511f23e659ba5286b0c4c8994a63e26246a64538ff2986bfc4c94a47c52c9c8fa342363efd4bae40ff11838bd11eb111e7fadc1fe7f50acc22d324d966b99285894a5996e5b08781887163509fd673714a5b9726f0b72e6561721951b4559a5e3ecd)
(br 86
(k 7 11 0x22aa511621c937eae441dfa2368b8ab0c348f212f94adc308f2c32165b8a19a49b9e586733fc42d6eb98a83493550d073cb0dfaaf0c31263c953242ef619ceb2024a965e8711a97a4c4d92646bfc3283f9943f9de7334838a1c92c39489721c43b0c4688d4ba4d72c1)
(k 8 14 0x319e4971bc42cdea525e85972b73f44650750d5e598319031cd1a85a656e2dcb352b3428543579663bd0b2166f2bc9752b042948758972454839198aa547eae4839492e5198aac416f292431942a955e119439fe85a9485accb911e5ca32438b9859feb11321644926652232a52651e22d032cd72b766885ae440cef1474397a2e05947d64b985a95828304999d4224d2e1266d41c9920c47cc441d24539fe3f51f19588093533fa843f5269728a3f9fa8d59820d0e9b0838a897a0e6259a4c49a5d72292b1294991364cae483a623f54559a349491e23cb35c9fe831324688d5ca5d6e252cd1322b294a4d9a7facc7fab2948fd0de6d49894b34486a693bfd32a711a4cae44a48bbbd2742c614795945d2e21690a65295386f0ff34c9c419729b234479730b49a95832b))))
(br 140
(br 75
(k 7 10 0x7796695a1c8a8ad529722453366a4c56926294b9334fd9586f2be27171274895e5c92954c912be2624447e6689a5447c8ba3e66a522659859a46a71566adc3a9213f55e43459886ccceb1b9c90d1dc8f95eb348b0c5c8a508d529fab92428fb0d3af3)
(br 65
(k 8 12 0x14a7f915272a53fd6229495a1a5f14a8abfd7213cef61a1c49d4a2622abf4917f897a1715217393fd664549ca9452a2ab114af35ca3c22ab12cd0e45c43c2d4a09d52a1d72a322e4361624c47ade4e1672f22aa7c2c8b84ca9f1585a3d7248498966fd242a988759c2dfebb04e9feb111598ae49789d859febb091978917facd0e16695a672f0b114a58ace86ff47859a4498966b925e95a668f256ff5bb345c93313b0b669fe4cc3fd538ad0d6e1d431a147fa54288f619b4359a74429432149d59a45862dd0d45c66893d4d6e12786a452161a2f4329a8bc2c8aa7219a4e53a4553948d0ed290bfd4aaf)
(br 80
(k 8 12 0x2f4a726c456564c5e65e88acc55a87047c9d7a9115a41cb37992253b0c1668ba16628a893af4c348a8c21697c566222a23e4e1be26b74891505ba16422662a7ecc47e86724e2a6916e45526917faec2962a7e8fd4544850aa5568859ff154847fa2eb112a45c6342add761fe85acc6f1ec3fe4a3fd0a6322ea9adc22ab3a192996b0d22af0ff478ce4557a3fc8759852a0e47af443acd22166ff296859fe7b24c133538a9bd76cd)
(k 7 12 0x529ff211867f972fd14a7f9865b9133fd665ca4411f31589721652124485a2e7fce447bcc11ef39cae4c3528b930c16e72ff1fe8f59a74379de1b4fd47a4e2449d898b31bcef1668f5c8913f4899e649a2e6d11ef908e2d8915391eb37faec488915290b45cff23c47cad625c9074e452cac9294a915b8fd11e7faea929b48d972779fe24d1ef941d7616cfd1d4bb24a9a887978878f88bc95357fa4566cd))))
(br 150
(k 8 13 0x61a7423c7f5897a59b345288f2762a3e64a4ed452049d4a60eaf282b482f4f325ac83bd865bc1e522bdf2911625e8bd2cd9b2b1660fe47ac4bd1293facd9af308a90b314d8794a42da659a4a48f1151de47a16629b2527ca456e3e43be2e16c7b1be16991f283add5ebb0a5334b95b9862dc8db0d222bcb32dcc37a851c1c24cc35185c96e59a4cc348c6c9396e1278fa45862dcc37ac0e7245c899263f48d3e62eb92cca79177787cc5e3eb7958ef2f47b1664be0689a1c3353a5c91a7e9534ac5ccedde931133d4899eb213f63641c4cbd5133287ac0d1eb75d8bb11eb707ec7d86b316e61a95e697)
(k 8 13 0x304af0632cd829315e1df1566cbd0b166ff0c17f86f4392e578af77b0c3fc818e6cd5e87f0cd3fbfd6619a2cdfebd1363188aa3ddea56086f0918abbd861f23e62ab1216a5216c31114a4a8c9582514c32962a7e9d47ca524550b3bd869157d1c899fe3fd7a59849a531566849d1e77c2c4559b2f14a3e8ce49bfd832b136528b37f98608abbd87073e4a52cd0e24e8994a3e5fe9330c4986f127454aeef618ff59a1d820933f9fa445df3b4bd2e4bcff42c77a94455f29494548494c55dec357ab414e81cc497294b3909312cdfa1fa908fd959133fd673522290a52a5609110c3818a89fd672516259bf59af3))))))))
(br 120
(br 127
(br 87
(br 91
(k 7 11 0xa11133aa4450a147e9221a489a450a6684a88366c751f46c6199a4ac86b689089509434c92f043a1c4d2208f20d22c94289f252a10fe990f6915685116748d0cab91da5c4c2eca3534ac543f52a508c344ece2656f146a7070792455a2b4c919241a450a23f032aea5c4c9cc6d2af9)
(br 97
(k 7 10 0x13e4916d0b13e7f07f4fa14232859fa754153ead10749c42a43193185b4861620f351f33d183277ea84226ae2264e4648526f3524f2590889acc50d2792c54fe2fc51e4b137ea748aa321d4859e9190ea891ec85c1e5e20292a249b9ec53a6eb3908b30b3a394f1942c1d4ee1dca79ebf62691)
(br 100
(k 7 12 0x1072cc598fb8ad0c1235551448c947f449212fd430c71f0fefb8a8912a67f83c9c456264964648cabc4cee23e911fe6e0f2ad1227553a6c909134862b0b22a7c905918855983e4c75340c9ec8c43ace3e8385153e246754dab4a190a3ea4418c9ba7d538a94392a7626fd)
(br 79
(k 7 13 0x41cc1044c9e168323e23efd2334b122a28a147dfb3d24a2563228b1f285facd1f7210d68fc14ce2ae8593d515fb1f20a415fb073e89ad2c55a6a82c9c1325547e6a4d60b5780c8cab87cd5e7a203579791f22a8283a93315414867d2334b9bc4c66a268d85b44ca3a6f214c9472c7370fd466c7234387ec8ca3c6e0ab3)
(k 8 14 0x11530453c8d072cc5d9a48a98259848a9e471d26e9da469a9134d8912ce32f9073a98ee819670b1225da323f85dc65f240cb385a1c42d533982ee8ac10bba2be445c56260ef575145697680c864647521177258192142d66570ea3287da868b14f53242b340c59a2a90a070b2a883d4c8f8ad1666f033f8774d9ec8185fd1e2640646304b31195d9a49193747d073c99a5f9eea644c48c64a9943a3919b1c5492a02c10518ca7223f354860323122a2c1e5e0fa4dceac124a334914866a1f68b2315189c563a23b1326c2463e244bb83cd42d91b52d23197c98c3e51db38918b98e9137cd9c91983270f94c9224a9414ec1cc622416d0b3aa643d92544a7442d1d91a0e42cfd7ca54ee51c7cc7c93c9606ab)))))
(br 93
(br 91
(k 6 9 0x19c8b948799e44151a64a2e634b0aa41d1522b21126b7cc4f24550745cec40d0641e9620f4b7dcbc0ea4acc6a69d931af8f945498c4d07a582fa4df71b)
(br 83
(k 7 12 0x11b2432b1fb2325e416361330513a8714248932cd9189d24a98922c90fe9989da44e92a49513464ea2560a24a98a55922432b26b0112b190f24092b315e8669ecb79e43c99a9111b40e4a89a027f4cd4c1faf94a885a265164679216919665524659c6d322559248489d157b3d1e646e061462646d03237137c889d2e0e14448c04206871bc7b18e6250dbc3499a679191341448caa87335668d)
(k 8 13 0x40cb3092a636f22a7d89a7c4c93ebf1234ac9d5e9265f885a327e8fd82c4c8d85fcc62640519081b3a0b2522690a0a1e52b3191d5d3e670fd275264c82465c9e66b57098d2e3223291d2c4988d66c6e6a911318994b4ad7e1f44aa0a6791bf43cd13a59fd3f0720659a168a882a2b69135b193b2109f8286792bf6464849dd1495a5f031214c54d4d91a485317ed2e262073111715206f93048a9e689a069d131a5a7c4c91644d82b3a3859a07252622ce77190b38cc2c828b38c90580c8c24a94be492b0523b3923454fa2b48191a9d0fa5fa7e623056713ab9132a2a2c8c9291948a2aa29237ed8c9d95f8997e0654f93afd2346093b3591d5c20a8d98898bf4b393b3591a2a2749a91a9f8cd2e0e87)))
(br 129
(k 7 10 0x29c30d4e5ba2419c875586753c8c0b78ec7d2b558a2cac911331d53be4538875085bc6d22b32424a62647e4644d21599132fc8507ea9cbf55856a9cbf64a56621235c956870fe938c324eab98a4659a9c485273f662bf92a742630511a284a70b2ab938cf25369554c51d11f4c55656c142845f90eab3a84e91aab3395b25ab93108d2b6630514e2b4a1a826755c95fac1)
(br 141
(k 8 13 0xb92ccab20e448ea4c91526b071073aa552f11283c4d722e5075e93530d2107fa0a8f13559669f05b619255592564855a44d60e624a7f485873112561a44f227cab4aa9c8aa6a3f54e14e47d2b3ed26619fe5e49413e55c94fea78990107915a7f61894c04d2a70b97e8509666926a23682b93fa7e0ac11723e5565992741c7c93d4d441e6a9127a24e6afd5c9393e57a674f821567213f4839f259a444f89f5ea2c224f9488f95e99d4e2648fa7cfb2730709194a72f908548acd6ecd)
(k 8 13 0xa8ac65094e10b21a0cf34f89f48cf330d570714e2fcb92de3a8c8415729f29e461ac7f2843fa7ca783a2c15643cac4890e4a98d4e2b48aaaca7908634ac49d4c95b0d1d5f84fab4319924c98620ecd4f90eb917aa7115474c33689f30e4227c83b0dfabf4584d52590cc421c932ae8661c542f53e55926a99e7073fa7415a491b4fd5390742d0e1faa782901474a12568eaad7e20a9f20a66a9c8e9324fafc5e95a2b4e2490bf8ea0a6d13e4389f29d9a29c91a7e0a5fbf51630ca12b443986a721679849b366ea59f69f0f3438f330e0a23b4330cf366aacfec1)))))
(br 131
(br 87
(br 91
(k 7 11 0xb93a8f2ad0ea8aa64216b2a1226506069515328e809771340d322535912d8193e85508972144f9e494a849956d1411340d533aa5d5a50881a274754d414ec66ab2754abf430d030c62eab4819d65e1458fc0d0e25aa18991325a94c0c819d52a91)
(k 8 13 0x5143ac6448e8a488918c9033f9ec8ca4e244bb3485dc647f7c91949e4628c912069a88988581c04ad93d165e872265187f44ca33b9154d466ce6a64151359c2c2a7159d83e50f3b9a8694be4e4951f49c93d04f910543c8dfa27499226910a344d3244d226f85b241f2a39d947898fd12a3d9f2639184e5fb478189112a488fe245399389523e917e9142464e49d593367244e8e9d20a264913a93ac9a984c817d4666cd53a1d52a7785aac1d6328591b3f885a46872543fc15fa4650b23285a8c9c9fc91a36fd66847d057ec8e8a4bc96c650b11b9ba5afd8985063f531019aa1a4d54535c8c898fd4193515a4ad44cd305470b93a7c1aca728c5391321a464e284568814e90aa325e2374789a46324142253ea30a13e50e27c773aa461644c9ac6c8999a82c8c21d4e0874e923551434985c9dfac3))
(br 102
(br 79
(k 8 13 0x25a8987ccb50b465359194d274b321c98c4e96a30fe85a564c52d0a6cc5e74b8992d1474b20a92a5a9ad5c46d1433a6a60a9610546cc539b1bf646bb05cbf49e26a969830b3f460a3546232bf0d625662234fa50c8d764d43acc51347cb70b6acf31918c18fbf49ac652e0b7419574f10f1f1474bd2e9b957133fccc20a5ba3297998a9adcaaaa7190cf0b48859a1455a0b0b24a82a354624a42eab317e85199c5f053a44a3acb0e6b1b26a4d5fa187354882f646799ac9ac7c808c19a8751ae0a8cccd2e16e6512399bf51642d532168296e5e95733131a9a1697c4c4e5494d57af33f95f0891326b1fe0b534bc3e9054d4d7231559ac2d4727)
(k 8 13 0xb925e79aec1fa6f919279792779af4a991b3792715393cacb38f84ae3f3349cfeab2661fa9ac6cde97b0c85895a072f42d760a349d0e46d0328cdf2342d7a1133fc9c469231b25303559030852248d26e9ca629aa4636819bc4ba072f61a9c14f2f488e614f2f45897a65761bd2f1671f4b92529c9725494a4a9910193a3e929e48089992a2c559333e47c95597c0d332d3fadc2ee5e266bb8589740cbb7990b3cd7a1fa79a8440912a361842e5610b4c93b2b999fca325a9287f94c0d5608b40d0679a656ebf))
(br 97
(k 8 13 0x819bd2f05e9732710efd45a7c979351fa8b4f8fd0b945ccc369fb035fa749983e94259d3c8a8a3c56364554d2328ad1e669f898a740c26a8a9f50d5c9422856f33978a70fd49a7c155accd5fb1b25e1c4b7234ac97264bf53f33828978b71c4a9bf52653c9c5e8ac9649aae53a10ab7232fd50ccd7e971013252e20723192979788d1318d891bf606a73783f6eeb9135439251133555a743c95737871bb87118d0aad0fa10d774d4f2455221c42f9e53a18c869f67142af41e4815693ac110b4381e4d644cd5562260a8d4f899a4e9d10abd13b011354490242b257ea3)
(br 92
(br 95
(k 7 10 0x859d4fe9927ca28931273f4fa4accd3e9707ecc52a3f5331fb133eaec4590625e8fa1689a4e9f3e8fd13f6342c858fec94aa8c998fe1fe5e28c7f24e51a672f4993379849ccca3099cad2643aee162661f62693bf493a8d3e9d)
(br 79
(k 8 12 0x1352550544c899138d8b38eb0b107539391321c89c6c2ae269790b26f5382c9d827f10e29733898568fa651e499a1c1fcea46c164e8b098d4c8ad1e2612fa2a2a8715643a545b9317ec140fa2ccc68e1665f139989a9e72f1e64be2b131339aa3e79a548f91f3087e9f48d499533fc164e9712382963978999e6790fd3ec14be3cc414fb2316655c46bf646235e73143852e46799e479898d2e468712d3f64679a569e1fa9d28a1fcfd828b392a34a59e695097a4679d1515a8923859152ce45c15fa7d89aec328fd42c3295c648ba7f0938f9c55a0f3151063cc94a3a5e9282fbec7dc9e6a654e885c5505087a291f42d23a7cd448d1b9a9474be2a1167f82ddcfa47c8dcc498c4c1e47f7d8fa12523d4d0b8fc9d2aa3)
(k 7 10 0x2ac82a4e366f10549915415567f1339a91510e499954610e64aacf34a8c91fc54d5679c9c4b592fd09da4e5659a360b1f1e617b3523666236064d49308b2b926f393cbc978ad196262b62a236ad2360a3ccfb47d2ab7)))
(br 137
(br 72
(k 7 10 0x54c439574f2362ac8d96d7c5d95b2f24e94a5e19c932ec81aae625088d59a9c40e5a24d4f8d8afcc44b606a15dadc458434cd2e0fabd2cd4622b5322a92d1e3651449c94a5c5492c6c42d32255928ccb5769f)
(k 8 13 0xad2fd3315a5fa2c55c0c3cef6a5a6617efd1591e7494fc9d1681b041aef614256d14fd458569644fcc44bd5a4652f4fa866607f94d7c98d1c5b95b2f81a5c296b34f992514a104fc54f21e50b3156a8c25e5e3f93e5f92f206a59e67f0fe2474b3cd1a9f358ad12d4fa35662975f4bc4e94b4692a9f13a11d2abf98aec28a2aab65e1661e55b4528d1a2b4bb12f56976931054555a95a4eafaac93bccfe24c37aadfa2cc3faac22b473fa6620a8aab4164f33faf64e45464c14b32adfa970bd968a4ab4bd82879224998aa8c4b44cc151a858c97eaed3e3cc9f10355b048aa744e9323f53ebb13349d0b4fa8d7e7d))
(k 6 8 0x10e79a1624c6397af410f1f4b8873faac3f9164b94612a4310a4a886a31464aa5d7a9f15340e5e47d2ab7))))))
(br 129
(br 95
(k 8 12 0x4d9fac10cd28e86475faf90fd60bcc1823f6c69b988f91827e9e73143c2c475127c855ec7314badc64a265c99a3e4535254eb25864ae161873111f42e62cd16e5c98697216c179cdc8ea62504bbc75824c4975b80fec9a6a243f94e97618044a850e55b36574d306172712e579068087c9fc7ca6d760a75d9829b798cd49c2ed4e486573185825d72f312e4e95e87648a129c9d28c42d9af913679a5d7a1464953b3114e2e49d3fa5d86224a723a9911f648758ea5d6f2f)
(k 8 14 0xc1095559235187ea4b314e92510e8560a6c7c9660ceacc9d569111d859235e8c13e556cd091c76161457ec8d923f4c10fd919f28712a1d4957ea5d56246992164b98240486b26468723a8584b9d492a7495a0885a244aa5d22ab03a90a92a45124b982c393abc98850c4d0d20a8f4b89125d5e05d8a1569ee8a2143a913429ed22af0a748932cd03791e6d10b2a97d2215479244419b536122a71228e8378f24197d769966cc42be3a9286495a4954548abca2a4abb89be430e422563a8088709193a627914798c161a2442fccc6495c3d9fc15a59194712549bb38ad1d4bebb89a5e5e1315d4ce19482a3498a165a87075214b1c166279079a6c912ab1b1723cd363cd232d98a544a52242d1d2c6f34d87f2543a8da9155896c7436a4439a5af34c855a456612d46d2aaaa45f2cd14b3350a4aabe3eb7))
(k 8 15 0x4bc650b216439564fbf4245154c91548d0b43864a828e8758593c4a89d25682775586092e4f085609dd86122ab2649a9329d2147e9d47e8a385c5480a2a454fe7e84297ca11d616890fd1ae4661a5c428fd3ab053f2711d14d4f917130cd499871b4b84ba26910ea4ab357625c89be55e1671b17212ab9166cd8da5c8d91b8aabe3e2648998644cc38aabc9790651e2628a46c8b3a90b2f1729f4983aa7d869793adc44e8a9090d17657c64b7a5851ae45bb34c10cd8c88ca7e268ea5e6613e972be3e22c2dcc38ac7425e9330d2e60c042e48730d3a4555ec906194d19d728951887126b930d2e4547560a7e4ebf1231cc974e98225c27d0542e6222c8094d898b982a7d2f275b8cd19a8e956c121a17319978cd09b9593eb98fa5c4b99214e634c89d1ecc1232974faed7ef3))))
(br 102
(br 129
(br 95
(br 121
(k 7 12 0x7f41c3c8734487319c859e523305729b1828387721c98af5729d012d44933252bcdd3611a61cdd1e1fc4950544a0ec343a84474da8b8b91e63e23446bf49d9181e4e68d129469fe0e26c8b8879bc2c3c9055c8b933a3582ab043a8a5a20c7721d8222e6b22e839214466e4b443b06533304a5132d5bc7ce6266859dc874e8779ac4a51b1f42ccea5)
(br 93
(k 6 8 0x4148ad545450e83a4f23172539de2e64f0b09b31929378b911a9d43c5c247254aea2859de48e4eff)
(br 128
(k 7 11 0x23e7cadc2157aa30b72148d94a9c939f28397a3e507094996aa24e6b92b051aab0558ae43ccd21156a3919820fe46aac253559989784994d568ac383a7419d4524e8ba3cd2282c342c398ce9688ba8d214ed4c23e735b8af97a2f454493d15151cbd2d22e97d15f207319e3e9b146214c72723e428ceb710a35bbe52a5)
(br 142
(k 7 13 0x146578a329d3b1713a5cc2c5794eff060a6c29ce65195e49c8d4e98e2e8595749c832bc46a9dfea50579d428e0f5f44875295f23bd27089235470794b0c7ca46235822354e47c7711aa77f838a3c60a16812362e2652324a252678fb064e1493393a8d0a4a76be7f83aac26351469364a9174cc46a5b1f5283e53141ea35522b2d22d32b7)
(k 8 13 0x1654a5bbbc15cb748e6e7f83fade5f1516e978a5275291f2ab91c1c9292d7c8ab2e44566e93a76630b14e13a54532593f88f99e46022b313fa750eb91362850f3785843a843e50ea5242a4a527ca9dfe22c39a1c6706747a943f8e6a7618a70b69d14e3e50b2d9e47e94e7fa6e839cc17293d047ea34f98f87fa6ef98599c8a9154b44ccddf23e60e7f558859f29520e7ca345c8b98a91f42d1247df29b1163c9121fe89338b2a70f24590720a859055565f313e4fe99096ccca747ce61fea742c7fa531f33a956f2b)))))
(br 85
(k 8 12 0x264f9488809e493a451e1fe0e3f52713a872428d13a7f0fe2930595a02790994a4f99e8671fd1a1834193a463ea709390c939e51e264b1a352d122433cc1651a4dd323c82cc59afa34a38f5afa665b073f893cb4489e68a9017c9e44c9574691b4b5227312a3e51a262b914b29236f94899c20e794688a9667ccb52221705454f92627c9e4839f28acb5327f8fadc24ef528294c7c5b9fb07a39271f21d51e3fc7c4ec1e3a1947d0ea8f26c47936b124683a745ba9602af25651e6e4940ea8f6091d4955e3f8438ff2548ae68220c48ccf2b0791fe4af32471da484a93248adcb496619e4623e8760a3426f51275660f661cde2a7f94848ca51d0675391d3fcadf2ff)
(br 125
(k 6 9 0x30cfe7eabc14b0143840562579015ca1e46294a2c9d3721c40512a32bd86ef14a0cea5488af090a94992ba2e362bc4595ea510617cf94557648a651e2544887f41a6572b7)
(br 130
(k 8 11 0x439872b2ec5290624e995dabc46a4e478bb30459a1d4245d27292236526724e0b2b33051a87528832ed5e11a93cac24b274caed4eff0c347847976a128caf2388f26ca330c908a3c8e9223cb998ac437a6e57a94ce1e69909bb0cc179a94ee182a50a3d24ceb12e4751461e562294a360858a16a557a0c1e4995256226572f343bbc1e56223d122344cc83989e57208d95a254e08d30ca4216f337839c84493fd06895285d9e66f11f7997617c8fbcce65ca348584be627f95839bbe2a7fa0d32b7)
(k 8 12 0x98a3eb12cc4c94a265625cbbc5989d588a52c4ce5d9462e4b1182a377a3c1be2e2765e544fd47a3e4749119c92aedfea71273f494a2b3716260966877f90747c4897633bfd271ff0b3f47f8c348cdd4e1174a4998fa0e91c748ba0e45d0748d32bb578af2f44a57a8710f0b1075d97af310e2bc79922874490794b0c2c4bd33a4e11e7fda419d6260d244552560ca50e4755f231290ff8aa3d7a24a8acacf35887992233a1d8657cdddea1)))))
(br 119
(br 141
(k 8 13 0x9f1264fae427e0ebb0f941c83a64a5398f949adc22e67588a324e838fd33ae53f230b922ef94640fb154c97a26632a34f9174ec57c965051d9d9012027e92319a99cd6e10b174645c97a2943ad5633013f5262e4404d6bd04cd555e4c46b22a995c9311f44c6be939ad7a9f91a5c24c91a7e3205d95e6324e4f197f93727e1624618e329f83a8425caf0c6a38b831a3caf7f8ff0a35c962454f95dc5c54cbd2e62e9749822abb588754ba4d6efb)
(br 147
(br 127
(k 7 11 0x107304509073053f053ec8ca0a5251923d4218679a858211982a7d724549dc64619e627d07053ec2b90e2853f235889f24619c6b61926a15fa2c45506799264faec284bf3190727c24a42a54185721c41949465429f918bf414509072320aa6bed86af)
(k 8 14 0xaf9c9315cc8c22a9f5cafc5791548c974788724c8aa469f5cc64798af2f4b902bcb29d13bb4a3d062f52ea58c92d0a2c5d534fa5cc10594ea957e27cb12942757a2c51a5fa8c5297eaf0aabcd725288727d7a9791c0420e764c5194a451ce5011465e972919181ac675fa335328a488a35ec8d3e4645193e57c8c28d0294894a8c35ccd3abf61827d7a5d97297252a179c1c7991749986304a514a5ec5c2758715a28c39b88ca028aa1c25e2e8aa4cf35cbec4fa3221c9315395a7cf34054120224ca0a7ea7694084fb04589e45da6427cc3608b12bc9f3cd046094a4ba8b011765789f9bc651e146c12bc93202c314af394851a1cf31155d9464ba4c25c4ccf315306820fd1a8922e9e479b050725a1ac754592b45582999888d246798ca7d7305))
(br 126
(k 7 13 0x7993ebd13eb92dc4f82e6630541c5cc54f227d8213747ac426e6eb710558919233054fae51613ebd2dc20a8ca46794fae420491a0ab94fb052f3322e1f32345d021074fc8d7227cc313eb90b94fb0666a3119958672dc2fd3f07b1883d148cae450a76ff4588ba7d82bb03053f058fa2e2de7630df60ce9f1624a97250a1e4625481232a111950b0cb7142b116e465054fae666af)
(br 138
(k 8 14 0x8354c4e8992724ca7d732321622e6f0b948a1cc310541d729fa5a8c6197e41d3e284bf3ecb9438bf173053ed6e0cab113eb91075ea84fb0875cafcfe17e9f1f6274c141a1d462f453d7b2f0a36089d5e9728724c54d3a2468bbe460c15729f25225ea6cb5f22e60a7dadd2f3317e27e0a2861630c82bfc272c39bbec8c921a1c2c1f53e27cce2b85cc152e242a0d9d4728a5193790d852512e7dce50f23b1861bec9c9d4276464dd474e5fe83082c8d7248ca1a0ca17fa7e96186bf1f739107618c31394ec2d0e4a50b3ed6e830992ddf71d1428293a25d729f99abc45d2e41d0b106ff8c83ca743eae48ba4c4ce0e2e6167fa657e1318ba3d29282989261e56245c974cae4ff8285bccc4bc5df6bb)
(k 7 11 0x8bbec5f96e588a36097657c1418214a5bbcce733246af82cdc2dcbb9698248d5e2dcbb2bc798f361b060b291e650a3209fa5a67175f8f5918579764cafd2317657c661625d371e65dc5df69d18221652a0c61bec80937b08fb9cc8d5eff)))))
(br 127
(br 141
(k 8 13 0x2ec618b35d8c333a9c83a2e2ed329f14a132f90771ad16a55b8c3162295076199c91aed4e41c5da653e2ec5b12329092a2d6e2ed4f5f59c642ee52838672ec33839966c348976a7132af166838795e9329f8ca842cd4e57849adc398c31e483a34cea79582d85b5ba94224ce3c86746a9caf8088f12146a9cb75d8224c15cd0448d332110a294b641dfa29442ace43194fc14809222ca524c9f2829012463223427b1959a456e41c4f91f2316f2909f91ae408f31a5691528631dd2b3684fa460f1912a4e4fd4688cae48d48be4ce0fa50cee4fa64464fd3a8aaa3ef94fa542031d3e4c618d868f57aac284a52acce11b398b86324cc39392757849ce47c93226673451762cd269114a59c856efb)
(br 147
(br 87
(k 7 11 0x28499304a58289f558a51831d5fd0c18d564653e1fa511b60e27d1206954e3285da42c9427dc854a8311555a0a10a16ed2a58c89caae161211d52a777db0c9093e2429f85919157391194065e464ab9c96c5f957570839783eaae73212a8a1272808858ca944760e1e4a18ca644faacc612a2ac9f50c65fb23)
(k 8 15 0x41c49b0459d1fb19867984f90e869589f30e6e8388ed048ea164ad1fa0a9693256c33cd82ab22a3ce0e1729f18679aad83051438aa0e60bec4f94e2dcb11870708758986a5058da54a2953e45435a956e838c9150f35ba6447a9448e02a724248d438ca7e0a4550541ca5849d2d3e48c935889f61c654211ebd2e479926b106324cf34c8358c7433cd4ab77d92b4749d186498938ea841a4c650d6e40526a710560a0e454c1a19213f6469f5fa2c928838c9f612b4ea1c41532b73ce0e1e69f2844f895a4a9d28526bf3ed820574c9628f04698d32a713246907405194e9628720e2928530539808a10f210ceb558ca7e46bb))
(br 93
(k 7 11 0x89a9d4319414fb2168c84fa34a1aba2e2c29ca34469058ca854f2311a7d8a72c4a12360a2bca78cacc2644ca357e829f6c1092c2d7e16f13828419265fced231434b0a399d4227c89aa6995fd5e32297357dc540cf1d0679cc1d3e50895972235f29f5f9254ac4fae60a25611a9f29e475515791a3c29d1ab314e4ac9ec8cce57a8632fd)
(k 8 12 0xa78ccbc5bcdc3ed6f451f685852942838c9b44ed3755a0a47df67f08b27e322656e11c4c98c41adcda23a4fa653908952932b7a284faac4fc148ebecff4b0fe8596e54e320ff4342d191124a972a999e722fc478feab8e92313243c6485a3230cfeab16e3fa33054fd5c5597e82a467d86720c82a7e6a3ee16106fb5b82154a4ec0450a7ca3a0e33211560eabf091ce5193e4eaab4a8a4a331d508ab0b3a1c6489c142ac835892a0ce5b5c91950c8d3e043d0d37559435fa0b2509f82c7c27d0e5383393f398fa0f2309f2156227d4220c48e7aa99d49f4ac66c6fd))))
(br 131
(br 141
(k 8 12 0xc323eab20a2463222430dfa852448d3388b9668d519bc3f5662362e45c8c9fa6f0fd464f9235671f559530ab488a7468918c9357e9bc9a947416564148097548c66a71f61a5c4b87dc747dce454d2e22c59a5ebf4512efd12e91378ab073958851d48d24566978fadc50858c64fd42cde3ec092758c9fa976189923a9515585939a98a9d568e7713328e167ec5d5612aab2a661a5d6eaf07d579132ccce19d17508519874716651c5ca126611a8599d221153ea64b915785be546ab96885a4e792341227ea3662b90aac9d561761ad2e33a444ca8d1b3912d4d6160f3314d5fa19c5f46be6464cd2d828a3cb54d07598a6755046a8e72234a12ac9799d4c12e85235461725f30d1348cd6329f)
(br 147
(br 85
(k 7 10 0xa9c7c35a3e1d47713a7d2a66b99a7c5f87d247450ce4653a20583534fa8c27e169593b42d4626aa4a7d2b8992b27e664051d0c7551550db3128507370c14fc16a64ac15d329c8328fa50cde929f799fc318c342cee2aa50a331d0592c6aa8cce6a642c919239ca33572928cc553eaf)
(k 8 12 0x2dc50afc5b88b61abc416f2526aa2bc619e68599c7ea2c7f50a7c2fd2f9da467991f12ea72fc99abd8615e832264cd8679aa697116bf5bca4799863cd0548c588c182d4c60963374f82c6768586391a1c416a69f129509397db0d5e14a95a1c528874a55e51b0ca9a8a51a7d7e8105fa34b12667dcbd0b1624e5299a9394a6cf23438bd79899a3e9725259d0e31abc459452488399946bf6185a49228cbb46c8c244a3a9c642ec9251afd3e9d12b25caf12f4ba8d0e095cb506990fb4c97e8b106af13354ca6419e6975b8404fa98c8d19133459235d87d51afc5d9533f9458094528b013ea3e48ca6c2ca2bcd2b0ce25cff5398c153eb9))
(br 126
(k 8 14 0x7b21c48972b710247d729f07c9ad19af8793063eab0bf5588297eb92ad3ea30a16186190160c7d560feab5b8c3284234feab5f8b72acb90bd2fe6e5597279123415729bb042e6a260a8c262b95660a7f10e828bf9b9055ca2d3f331234f97e20a2547d91899c14339453ec8d1a26648e627d5fa7d72bb1f63e539414fb408b720a32933465429f9b88c93382a7d7211f3aa5491a7c1d52a508812545c9f4a14fccd56af)
(k 8 13 0x5ca7cc30af27cc39ba85052fcfb2a64b53b519474753923b3b4ae9699aac10e4fa745793e5fae4a787f579314e546aba5905156fb4e52999cd45c9562ad7e2fd462fc5fae57622e999177dce55f0b16654ce65589f13e7f5c82e5f7635797613eb9137a4932948972629f5cc1422d72fb1324fafc3f95eab99adc318af598b730d2f4593e18697122a32bc85a5e94aec9f9a89f1565b93e27cc399a5c5f93ea30b7b193927eae5189f99abea719))))
(k 8 12 0x5590f1942c254975590143bf42c5fb1714a217375150e23a4193c8ea1677217175588e83a93a97306724f1824e541529dd872712e2ee5e10149a5caf1fa24e2abb8b89330c80aac4563a2657680d144390112e60a2abb4987f19d56b993afc8f8245671f3f572264ab25c8b99917579175d84e52a52abc8aa2e8f041a955e24d2eab2628a91620d155791320c934bae64e1868f186af126318a382d9d5229759c7c54d1625d8622cc60be974985e9229759cbc25d66085a7a5cbb49c5e36b7099cddfa172fd4b57625a9712d4bc7d6e0e64ec5c9bbf44de621dc8faad8230480ca488a749b91f183175cbf52f3309d172fd8baed7e2ac4e956404f55ca5c2e53e16c832e53252899295f62655612b88a2e8f47c06b229e5729f4bade4ef3)))))
(br 96
(br 129
(br 95
(k 8 12 0x14f2b1730111a4daec4d8b90b980bd5de11abb93c8c49e0218e3a10e8d11e409729b5dc5c3a94920a48487469de93cc576ff1fe7a9de21536f314e24e7faed0e23a54deb1749e5a3d4b9828b91eaf39bc2c578a7959212bc5b80853a6cef1724d9292e5de4cd0193a1e46157948c71d266a8a4f018b8a70c64da431d7f88b94e6f15c7fa4e33a028785834bbc21e6653a6c25d313fe521ad335ca342e50f0b79a9479a3a1fe4c62e83c762a3cdea49d0b15e53a243995e4790ea10da2d95e993a885a3aff23a23a8992a6c20d32f54e8a0ae47fca4f912ba0838c7e3b270ae29e3a1b5f29b0aeef1363390245d1e2b31749d0619d013cd0f0b528369fab922f1d2523abfc1d63f2728c57d2b528f2474ff7c86b47c8388793a6f3324afd5c99d1aab)
(br 119
(k 8 13 0x3fc7aa8c4151a21cf34bae43d4f6859057fabc82850a1e4e415ea21c43c15febd17224501122439461ac5790c8c438b935bcd2e12f21079c9e527fa1d424852f28df612e9b9fe9910e3ce4e7fca421cf34bae60aa511e5189d2b4aaae50e28ca5172ad828a528c9babdf628c9bc1424347949059babc5253a485699b90520b592ab2794a1d42c30f2829460eb2728f070ea9095d5e1ac48d2751a43473b89894f0fa3ad05eb2349c572631f4b9012427abcc2629791a4e6b24224259508c320a8acc527518a5115489fa7557d1c3aa4a8282832536a447e9d452a0af3988a0ae48d7f8fd48479cb494c144894690d064f1f096a4367a190510190c8e9e17298a8c8fa4296abe8e245699bc2d0eab)
(k 8 13 0x6f47c28d872f12f44d2244cc33d5475f061a8e3e3ce5f2708ec7d5653d1f61bf47ea4e216a530d424dc8f41c8e898a3b418593d7e9294e4fd4845292290d064f1f55855c4c5dbd44d9275295949cfd61c7e0aa70f54762e18e4e47505859053ec6320b0b529050917d9054b93718d43270a125e3e25ca193bf58626e43c2c89a3afd23a475fa24b594b50585c5c89a3b071fa51a0a2023a9954114a555413aa463f2755abc21b554945c9f2a5438939faa72aa92a2a7ea1c21d13948a514f6986951929fa3f62a2bca790cdd421faa71f24d9fa1fb1f46a1c7aa2a51caf29e831303b91f93d049c927a0c2c8d438339dd2753c8556294990ea56976871765b029de65dda6626d0995390e558578cea72ed3619cad2ed1b21021c6755889539b6625cbf60aff)))
(br 126
(br 127
(k 7 10 0x7caec48e2a8d97612679c9c8ac8e4220e9f0bb3489330e4ea709f98a82a4a1e96a1242256a4d043f90f3107f44c864e44d5eab0a13a8a09d5562e53e1d55e13a9311345cf34f892cc57222735495f28d5dafc568ad9889f0933cd4e4c4f3559314fc9caf448ad2ed7305)
(br 119
(k 7 11 0x1051769f236ab083d055627ca083f9149f3caaeb3271234b8fb2864e0fb48cf32756846d23449f2751f33b09f105504eb47405132755abc0874ba36467d91145d1512e939768d5f84ce628d828439233cd2f4b04bced1a7cc6c4895a2053e21c79a5c7f46c9d56b91f25ca3e48d5e4166648e0e15b05046c168afb0fb52e92a108f1dc875195e234913faac7d87f55ae64ec3)
(k 8 15 0x123089acc144f8439729f4bc5c4b97627c8d2ed72bf159485499389746cbb49d720ea9f13e9745c8f89128475618a091fa49d53f2757893aacaf22e2ac9f93ae57efb08db0e0a49d5622e5ca2682a4c3c9f2505593e52215aa311b055caac26b4916731256a7d04f9898f9235728711b48d1f51a2682b0d2e0aba0a02acc9c93a8c1952e1954228c97296f955c4c9184ea5c5092f3714b4b93352d46ab89a1c0ab3ca8e4e25b1328d054bb0c13532a1c26a98a4a87a5a364611f93a968d558a37d9592049388b17d2e5da360ab94f90526e7d959829d47d8ad82b0c21e4e4b9418a880927aca24eaab57851aac27d425da1caf05127d3a06793aac195054b9769f46ae57f07)))
(br 141
(br 119
(k 7 9 0x22e83a162bdfea122e7fbec519073d4528a37ac06469714224e637d84f52e6b24e4b86b1f73d579e48b92f21918529ea9711593a2efb51a7c1fcad404ee123234b893c048bc2e7a26e8b9cc529ea97908405f2b920eaf2164f87f7cbd4809254fc9d46ab)
(k 8 15 0x2e4f509723abb48a342ed2252d47270a32ac3fb0e4eaf048a5c7f558ab57923246b90c6af4f92551449c93b0d3e57cd45450b4d4bb49d3e45c8b93e61cd52f2d3ec379262b517122af55852d7d352bc91c9d3f4b518c31864fa844c4244d6974f95f494f545425ebe4b53f353f92728e4fcd55eab898a5146c31722ae820feb94690161a5c4055661abc2a67910a69ac959146696194a2ec46a5c99a2c52a8c468ea7f5c92d80a7e0b0708ba7d1a97a421dca744c538ef2155849e2a9f4bd13485f624f2b126bb22e93c044be025295661abc4986324e5e1fc4c98c45a4cd2404ad61a9c8395e4c9270b93fc1e8226a9990a7e0aff))
(br 119
(k 8 14 0x98d4c2e4ab7ac8c618c34397e20b4524461c84bf558870ff41686524296932191a7c2e60ac34595324248c8d2e0a13edfe415729f286416a6ab09f7d90555b0cff270b94f8f94a493bed862455624745438835f94550448e8e56ca60a2ac93c14ff42c4dec615cff2ae4f231860af37b1855a7e4efb90abc8b905858fb7f9055e8fb1055cd0d3ebb14a2e4f53d84b9f2a52bcf520b271237ca168297eb9439273d482a3c5fa7448d0e7d8754c60a2aa750eb310eb415fae53e52c21d5a4f8ad5cc1587330f55e86f529234150e2949d12724f177da0ab94f90748d053ed861414b6175722e83d2c3ed22569492e4994fc9d56a3)
(br 127
(k 7 12 0x829f67f42c908ab3ed2227c5cc14ab3ecff4b14342ca5569862430b9191348489ae55626d7e27cad82d5c5397a4f90e2e507828b91729307d4da16995f9f6bb2462429f07f1223fd2d214f9e5f6484a5843d2c94c168a488fb9098c24e6e24df67f508871fc27cff050c3b194956a3a4fc855622c559271d2ec5da7ca491d2ee52176634cd14265764fc857f27)
(k 8 13 0xa30b95d94b51c9d3f170c307f28e9290a7e4eaf08ba4c8eaac266755ca7e4ebf25e2e626227375084fd2d5628df68282ed729323aab27d7e17e82d5c8995e13eab5189327c98c14ab0932ac9f51afd734b25a4a60a1564fae57f339a8af2fc435534b8b98297f2f23e3f882a5e5e21c2653a5ccbd7e930c69584163e97226829fc22a3aaf07f95a3abfa9aac9786357b0c44ed62e50d9788986751aac5cafc5cc16a69f9383f87357cdc27d46ab13efb15628c1fd3f415cc144981fe62a0ae45d93f499989f51afe1707))))))
(br 126
(br 87
(br 127
(br 100
(k 8 14 0x1034548ac645f915a182164a8ca0ebf4851391d0492a3251492aec37a4715899252a658c660a274919675f90cec8c905486ba15a58a0b430c645aa6bf2ce90967486d227572a9d8e2a0b98fc552522a59c86073722a2e415646a191750e0767928fa1f48f4291523e59c96433909b2849c976913a92311244df221d1759d5c8c8b38f85721e476346d0b3d0859ea428292147c5f905a9a4248c662a10b3d27a908a182c6646282bf4160f27)
(k 8 14 0x2876349c919672113b50d2a42ac489a422c5638a9212c60641d494864e4f5134849a9355156228b5789a7af99189d89191c848a97713176348429ecf92cd233d8ca84b1a868985cc54f9819153e4818f98dbbc8dc1c81c4e822ce81a42892e4227153e92af912547d2149c47ccf6340d2a19c9f2749558ce6463e51544c89a7493a0e7c858ae62a958caac41d3e4855a2269f4851220c42a7cbb11f8aa0e950289e62aada48bb2c449d0641d3e41d235da5461ab6320f3150bb4ac657305081a4e7550844c752a42d1d4e875106952329d6189d25483a065051993a0c9391991aed62bf))
(br 119
(br 85
(k 7 13 0x41d4322a1ccf91f7158f83ec54a283ea246d8aa1e4763089274839f2953987cc762a2424ac8d2f1b058c6ca6c7ca09929cc8e8a0b14868f238ec0c254ae4b8a1244b3891aca742044f4959ca827d2329c9d64643bb95346c8abec9e93d2b901486b7239a89695c972428cc563e20b412744f9069509f3c9728cc556327)
(k 8 13 0x4e6069d09d5f8f950c5c2fe0222a9d41a1c2790a4ba0a4160654d23236f98b9332823da0e20df23e52f3b122478b1163274e97240d05a2c8d0ec924e45d058a8438eb0728a5cc142d8854566e455062e4909652f179982162ec925e3649c7b25c829278bc55f62669722a4bc744288525e7a82d144e9155c9399991b2e67a27642194b982c9e469f1428392e41d067d8738d84aa5ca128b051174b91b47e9a45df283b248abec4a9927d84ac660ab999887192b123f0547606b7105324fb8f9193ee4e20a10e9d5fcce0e1933d1625099282a3c9ca42839454387527290a8a8793a7646c3))
(br 131
(br 85
(k 8 12 0x9722a5264e9f0ce41945454b3c9d3eb103ca93274f992a111589a4413e79245427508ecd4ee476a62ab595151d8b9134b8a31453eac6724cd394ed1d2828c993138a8649dc85d25672ef5326eaba92a9ace54e3e9f93822683592024b68e8ed2493a3a45525a0b248f92547eb2495633981a748189a86b8aa0747899551d497456762445255999821d26168fa7e4e47c1d6673b11fb3c9e724649cc2c9ccde3a95)
(k 8 13 0x28c42a845d8812e506950bf8b88ca0c8b913a3afd0e9d10244d3a27497415721d5050ea6f859372e4829471b041ac53a4898e2e092a124448e2645c9bced629d1232c53ab943b2424ea189927829131133ad4c89a467da0b45408793ec82905a9a327ca843e90ac922648d4754e0a978d83cbec4662697127a6a2ec94e889a46972f2c910e8bbec8a9335da33055ca7c54e2682913414819034a8a2a3aa189a0b373285160aa1398fb414162837da5572b720a58905509233eca69133ad4d024b5233ec26a754aa5e362fcfb28e4f8c74d1034b9035f9f659d0391a1d3ac3))
(br 125
(k 8 13 0x1ed9225440d124792a575589cc8c4e64689c5482acd3e24661d9c919338aa7c4f986b340d0e475532a703272c32a69f4b85ca2a9f40d6f1f1412455b4ed5620d1340d6e2ac872dc5b95b559dc519069f859031573b30d2e28a4892134945a0962872429c8ea8da8ac30ee2c606ab0ab1d6022ae829090513a752f91359d214152e9f918b92dc24682ab0b19d96e8b2364e889325562ae4250632a4a7e2b27044a44de4389524e8712a8919221c8195e7315588b113942d1d329228925c9389ca42898ec555648c519671b10b5bd124ba2b274f8a9c0d6f17)
(k 7 12 0xc915621c755350530cab157014b8c32ee58aae472711d50a0a5f8a15891d558919674549d1d085a2be59248c92b26022ac972ccf989c5ca49f23e66e3e51d1f32d0eac34b89ebe5392c6462b60a30d7e4044a89596ce48e92290a73150b1476732323af955885987052724860b4d1394de4af92429ca0a9bc544b6029cc8d931f)))))
(br 93
(br 127
(br 95
(k 7 10 0x29c263190d230be53e95082cad310fa3da548d4fae47c92548d276489324653a4ec945a848291a18446a0a671b52a10b4164895214184554a90b318c898a1c2a33143a55f2b111d1542acc6321e64f92642d0e46cc57212591a0f4110e83cad929d)
(k 8 12 0x20e8729c9f04ecc50e4fae44f8b158c8b22683a624f99d0ef91074fa842548710eb1aa89ec8d1e0b644cf343a566229c87598b112b589174e96687162b7418b129c58adc3391b5ba6c308da49d0729d161d448de695339a4538935ba45431924a40e2e28626297072ce562c45ba84589544f88d5391e29c9199d426928e8388d20e4e10e8d1beaea8cc632262b127c41d3e8d5cc1423df221e460d641cfb132cc46a3a4e60f234f9390aa8d0d659a454e1fc8f2348524e4862e911f489a4e53a2c24b2144e8248e7a67509232261f6469f226a71138a848c652544e464ad1324b2383a1d3ac9))
(k 8 13 0x917dc6c4388aa7d0342d72bf0f33ee8a8d972478a11195ca5c48a3a4b49d2357244d1d127b389d2569eb94bbed3e0870fa9789a742184aac4da2548d4b87da5e5a1f7151e67da5d3ab95fc5c27d921925fa750e2dc649fc23489b253a28d138da7d2224c52d5943a0a4a843cb498c149d0fb91a552e10e829f592254874151a9f0498f643ac49f1264f90efb4a89f0b1c153f313e83ea7c931f63ea62874eafd73070977d9f2254a313e9d46e32649153e42de562dc978dcc5363242fe624bbcc25e4e25e7641cf913a978ba4c49d073190711af909d5f9464cd2a978b84bc9d177992b45d0720f2782a7d72ef))
(br 119
(k 8 12 0x276468baf4ab0972fd264f92d2751b2824693e589e48955c9c3ed1b8b93e5f96255c748b8a5a5d175e85692382ac50e25a8da5cbf12efb49899c8d072671549c21d273294745c4552332c9cbefb20e48d1741d15999152f64ebf06b4b64648e4e2468b9e443cb6663e636974f82c6467922e838917ca3b2d0958ec0c2635f45d077cc6c569221e483cb53e1498a97a9f0faad13e912fc9d56b90f9439f6454f98f8bd2ac559dc55836c54615c9192e53a87918524f25cc542e4ce2450e6d9381ae4f2313e2850e1729f5fcce0ec3)
(k 8 12 0x119247011862550517b3518685a77155cbec46d2e25d159394e2ac4bb0c8720a4158627646a781c7c899724f83265a3249f3c93ab95f849d3b130b38e91b93a44456729a8b396a068d84bd9c42cf2524fa4e97e4eb912d13f275cafdf7171565397e414bf2969392e449f2ab4f83cab47313eab19224eab3253e9d4389321cbd23eab23649d7a06499ea72755a7d222366f0c981c7c232245f264c6cde0913265b0346e3e9715945497558fb48c5e89d5592f539384b9e48fc64c93e6369f15627d1910ac94eafd861f4b33ec4c6366f0fb4987dd7d56859fc8e865809194155a275921f32d3251948c7c988f94d5314b88aaaca2c8c48e8afb2465965a82a5e661265f44ca3cc54f06713d0e0f2670fa3ca5cbf1fa588fd7d232930b2620cf058fd4e4e9f09329693a7d3a47493a7d2a10599a4e9f3eafd7307))))
(br 129
(br 87
(br 72
(br 100
(k 7 14 0x10747491a0f2513250c97a640cab749e268fd3652868b716e7b48cb33e64b4510a166812764a16635a04409567d7acb44c90745cff928ff2de2650c8588b5b9945b932b99789b10b2e90b92d053a2268fa6ea1bfd0b1506f18c8a7c8ff48d1f3d91f3bd862dcef0f992861c7d2786d650e434859ac9396e8797892c8d1541c93a15473921a48cca123a29942ce3eff428b3928c33fc8ba762b21)
(br 85
(k 8 12 0x25223e77d0d07a0c542de2a80a42505721df232a30720e7f91d77c56536112d4048ba4e5bc851245d0749c7fa0e58e4f4120e5b9ecc3949f34d0f9a29298a8f924e6b20e9d2965a3d51529642992424565249d074a48390728b3749d1f5ba241d62a83ae6824dd4116f454b5f32528a48477a8e2a1de939adea5547ca461233dae696790f645616873a849cce42d0f230ce8b90f1524e51ddf074e8871ac43c7c9091f519271233e4ab1f43c2c51d0b1131f43add4a47c8fadca1a2e3e63f0b0b721e2a4b86b83bbc49435d9eee535078fc9d2b39)
(k 7 9 0x30c9b3bc4394a4cadc216527ca164843fe52877790b10e9089bc1e52ef619253e40cb1394c542b52552832ca62b211f2254a594cb56ea109ccbcf9439de1fcef4c8294d63fc9c4de2a9cbbd860ba43a0c1d65e7b0f99792f839fc4783cae4f71f22a21b2f8391728b2f7caed6efb)))
(br 78
(br 100
(k 6 10 0x86ce52d18721243250ab1ed3693929494618f72177d144e64e8e91d92927518fb9090d49486c9c9c8bf94a42efa2c8c2ac5192999b0e4e1873977c1c17287979fe4dd07a888faacff45d364de1715)
(k 8 12 0x3fd0b12177a172325e3dbec3bd768e890c8d1585afc20d0e778ef4b82c932633bc21e92405330b5fa9448d0e8b91726449e4621e0ebb1178384ca9b2191c057e52542b10438fe659393928a797790b11da4a4248652ef5092e4a420f33779114964f015fb0c1ae8a3f92745e66859273d49492390bbc4b5df072228a889d165275a388a9411df4783ca4939de4d8fe45c77c8e428922a8394554521919273bd5196a663a535071defb243231259381258729265de42d07242ef3dcb4839455464f4180848ddf4513623eef42d0e1d52a24b2341d15589b42c62a2c60e7f2167791f3ee9a3be47211de23f4d48e4e141bbc9cef83a8e72ab))
(br 138
(k 8 14 0x32464a1ca3aac2660a0c242a84a4a7299648a155bfc6193726e96d1e0e324bf978a3aacc909950993377fd443784dcaeff0ae8ec5d4245d1d5f92f20aff45d623fc8b87b485fead22e7fa159228f1f07f1624ad1cceff2662728e9f6423d4db1755a6c49492cbd217f8f58b897864cbcfeff17e64bd66f0b0fb8ba3e106569e45691f42b265e1f664984559e464ac505176a39931323f1d9983ca643a95a18cf22a34542a848e85cc4e0a7da54fe0c2ad2ad0511d8bbec23e7dd150ac990820e6ea1113504ea3fd0647e3aab414fb13250b24dab70da90932142675882c912a393958d14b9438871eb378585a5219ba84bf7f8792fca38ad9b89b98652a16188eccc224a29e499509f6829b4829f7215b9291e43ca524a4eb4712a3ace45194790c7556ef)
(k 8 14 0x1ed92b924a7a927918f57ca0e3dac4328f62597615d0b1ed929913355841e827ca16ab4188dadd76950b1266a22c42de8a3da65763e5292c49196e858f6998092724a41ce75906321c995048f9de7b3e8b74bd231f31792d141ed32f56489b3bcb7246618fe77852c9d453d56efb28a26493a8e4a4bd0b7ab2672850c9858c92645593677842c9c4cbd56e9705bbee7245cab8090b3bc41942b717eff42a96d225c26447ccac9a292ead12e951326484caec4cb260a20cbb4a901529b48b87dadd0d938828a1294997d83dd0d1f64ade8a2b4939dec9618a5264bf22626e3ec97fa169a0bb4c992ff1ea4aaad0b0a121a991395296486ac4da1fe10e653fe725521a6342c9c515624c92a569393251b09ca0d2a529326493750aac64bfcda10e652025159257192ff42bbe4721))))
(br 127
(k 7 12 0x21a871f421d134ca72914540f299438995396f210ce539154e44cc850e9d058c551e5396ea1048cf2995389926c989668d4396e2dcef8ac1412146a649b1239390d4c51a9d4383cc844d92191a742cd234692393a454e21b2105f1ec8348cc49cbe420ea7155bb245084393723588459b44588b428f3234c89b2844d90eb125e998a94548421d32649b43684c9b68a1ea9990c8c5893243c553abf)
(k 8 13 0x7ac147a9364e86f48b240b97989146a5e5e1927da1cf33fc1c829f68ba0e2267abe527236a29132c4a196c1ebe3d44892f27479151321952e47cb496a1a47a1c416621e5053262a4c50d23d2e9b11b23d0d4b88f079a29425f0f21e68a4aa5df63ec989f71b1168dc35929197adc45d3626d2a26d422148b88793c8426e5e8ba17154c8f5132870da8aa2e9b5885893210b26e5e26e2e6d43c5572162f5162b92525c9929b09b8ba4f0b17245d36f304dd14f591a2a5449b42e6210b989b44c51a978b87ad460e4c50712f1711b2342c5152383ac64e874eafc41d155c84152da3cc5158585fcc50723a4765e15e4e97798b1a3c4bc6c3248aa430598a6c2c59282bd56eef)))
(br 127
(br 125
(k 6 8 0x29a9cc8c5b9358bd2c839228c9de26b473f8a9a9f132a6935bc6c27d3a51cf227e3621c8316e4397e4f98ec613e27eb6b3d364727)
(br 95
(k 7 13 0x51491c854b079275268991991d5c4990b64877a3285588919f42635722e2622e31abd5791a14466466d4c88c9de9323277d8d132332313e43c2d3b691253389d09b4ab242bcc69953a2e24c7ca32b112a4e936c922e99abd4c276ae26c4da2e42c91a6d0eb122691a64dab9063b189927ea61325ca2c3e972439e424a429d142589326d4989f4345cc664727)
(k 8 13 0x55c915ba2f532e45b8288fa49cbd324f9632705bd8e768d893a5a260df3b46d132274b1a89f2bc5e99c5ea9c4be96b745ea61627320c9393853c2c8ba6d190918cc9e46a1093c84919275728e4c6ae4c64e852622c4992864e6d8c91b0939727949d2c5c894d9e4e838384c93e5ba848ca626d23221c5bd5e627989c148393641d578c8af41ca78591354d6e9391324221eaf1942c89aa6b724248632a4a63272888dd4c1ec42cc697132168ca4f233395352c93c8e2ec9)))
(br 119
(k 6 9 0xf913e5bc1d0b1177aa5c98a4f190f51270b4e94720f2f0fa3cc5c4989399c2d72bf07947a5293927579074bd1742c4f93331127275cc1442e8e2bd6e2e4af8ba4efb)
(k 8 13 0x10d216b94390d2e53e2169f5789f21c4c8c958bd44791b4fa5e912bd6f2708f5b9273d49b0ea4e8f2b94f8215621632742d3af526c2c4f21626d4eae57e42c23d06b757c5c1667f0793fa4d174b846cb17d8b164bd5132456e21ab710d2750e49d0d48a5c2ce5a8c992b99783c992f51927da443ecc97a8fb25d4b44d231b0f50f2917d9929d216a58912173349c518be797d818cf29d6489d2550525a82a332f45d2eb94f882a332f45d0b10645df650ac418cb343a168bb2448a263ec9799a7c45e668d8e686add5e1928cac499133291327ac34498c627c43cbe4e8c89312641a1e169d09327c4fc2cfa4c44fbed2a2768ba16b124e85a32993689dc9c4fc644c9261b50f0b4eae57f07)))))))))
(br 119
(br 93
(br 96
(br 85
(br 129
(k 7 12 0x5917eff1494b5214e5522770f42c7b4c8596430f2a685cb5413ebd493896a82f59e8a3a82f59092122b414a6264a60a91022b212e9f48f5488787b90d64f51f54242d2122a858f67d4c9414e489ca52148abc0d69153913234ee0f251ce51ec32363a9ea1414bc4cbf8a8752360ab9)
(br 135
(k 7 13 0x14328ca1bcc79a842973927d0b414bf28b21a1abc2fd059da4e1dd4624f1179ae44952b418489753949c54cf2af0993e922630faa7a4e57a0e8654d4f42d460fa2fc8453cfb2d0fab5877a1c9de6f529225af394a427c921123413e5ea1ea5ccd4489724b5eb411eb210fa8a98b292e8909f2a12e43ba42af1412c91b50e6a485e6f54fc4c5091e2872113f132b9138389d2447aa3c4a52220c8f3ca854ec3)
(k 8 13 0x24288cac15e99908b93ce23270f37f8f9579055cc5c2e65a263051732dab8f3938b9a585093240abc9125ab94fc4c61a425f888ae4c3829312fd214144c4abd052d7aa8e1615f172d62f4afa1947277d9491f2bd242af153a08bd82c9c4b92251a4e49d315c8593e92982d5c11c839fcb73e89108eb9242949f55e2447d5e9417ad2c28c94d5cfb2d89c545c943578977a8af2f45ccb4f54887da16af3d67a3ec45e86af3d64211588ae4859f2f551892a2aa1314b917a509353b9f45c942629154d4faaf24e2bd8a2be2afb15e4887712e3bd7c2666a2c94f55de6571524c8b279adcfa5ccb6271b)))
(br 125
(k 8 13 0x5c99b2d0b94b98c19a89c54ae2bdef0b0ce2b8cd2e52ef30af267498abfc519054d8a366a1626c8da5de60634bc55febd12f18aa396851d1451a5f1b5e91b17b45798bd23646dee854d842a045665a918988bd140ca738bc6d5e48498a4e49d4799c55fe19493a72af0f34151a3dceb115ca7c454858d91e4cc83578a99e697242a10f742a2a9b1e62669a40d225799498a521aea6979e71b8987c91aa326c3e9369910681a3d9a2272913357943210a10c6851f667157fadc19a94c3c89850b3494a8ccf15a3842c550f3fc8aa1e8f5b9134bd2125e8787789ca5ee0f3a2c4ca2a530f0ff90c14a69497f9551434d94c564ec3)
(br 130
(k 8 13 0x2669f2dcc312b909e4a9262858cd4f84fcc532811ea3d85ebd61640c54a67455b8cd22a93a1f4524e5659a7ad4c7ac2c98959669eb334f90f2061be4e1e61f5961a3c11b134955280811b137e91340e2a99988a72dc9f0a15b93e46aa44c6664c5e62634d81a6642ff0f7668cd79915485032f5fe2345799a7f96c7fc856e1942da4232a844ae42733dd87291e68590b378f61ec6f3a889903414c493879c9dea44cf3889d53e1d58614387cb43ce1f1140d1ab9)
(br 95
(k 7 10 0xdf1719a98a5b0b3cc798859f5ea42cf366a748b87b26c1ee1ecd79ca41fa8aa5a638b91507d8acb61643de6b90f390935495fa44e2a818fd40c81c56aaff07bcc50a2aa96a75ea14242c5c3e65a8112d7ca759a24b33226fd1318987acc4a4a86671511326af350a83217f893bd4127a1c550f3a8fd43d1b111137ea1e7a89d8acb5729f)
(br 135
(k 8 14 0x20c3e5eaa30f96689746dea6309695cf72747b9471b7a91b669730b2229084bbd6361431313650b36523d572f307cbd54610650b344e8f747bd6161eb1b79af41dc9b3c8992349726d9a494f94862631490a5a7d25a90a85ea18a514c5454fb1302dd55153e88362b36523dc99a06cd47adc7983ca431b5794754c2866a90bce26314a19e43ce42a11468f275ea3148f274242a11e6b20f37a9e67211f2d7cc6d9a4cca31153ac4c49e22f35ca7c4f94e446863e8f729ea622220d42a74e90b3d45ea8c9c8284ae95d144f8799cd4d7acd4788f1d4f35c827506cd15e7b96e7d09d66a3c455258987b1bd9a44ca33369e7ba8652c3)
(k 7 10 0x27cb7042d7ac35190366a3c61a743360e898cd30c5bc4e072907f23e2e28d2f26d133357a4849b242af3d479c4cacb353e18b2112590abc42936488fb13242f55bc6c899135e85c98cbd8b8a122666af5e63348a98a7ac4c66a266510a7a90344d8a2bcf5334cb1b15e7a99a8f5b862c6c79c4c4863689abcf51013e636cd22a33636898329eacd8bae53e97))))))
(br 138
(br 125
(k 8 13 0x444fd0bf5c98689d0c66a3c5e9111137e97d3e44ccd17a94a8d8667129618ab15ec37ea37271365c95e668cd49d46444a31fe7f1628f0ae23d562872749abca221457c4449e922be72fd22224d9a8f15624ccea336c5c2bea6334af28d7a26c635889985893a62b108f669394b55f531730b4984c6a6fd44498a4f1b4f833bf49c94394ab4a361bdc47a360cefd1ef1b4f8830ce2c4cd8da4c6691b938cd2e69ea38b88994218d7a2c49cb35271b7fa5c30caf90845a5a5787d36d3626287137b8f74b496a44c31324850a48abcca4cd31414f70a69e457ce458bdea6b0b351e4b44b626911394a521a1a26af559314749887d0be9194c4c7ca72cd19a122f73365a1ee9328e234f15e4e59b178d9391265787d214cd1e69b332725ec6dfeb7)
(br 85
(k 8 15 0x12707d5895396bd407b264fa4aafc39a4f05889ea2fc8bc1526b9082a3e4e4154e2230583b0ca191e30c7f9eb4b8394b1eb435b8af21ea591e5bbd6a62dcc3131a5bd62218655d27075c92d02fc1e5ab930c9ca6245e5af551c2c3d6a62bcf5a18b92bc48bd52a2bcb915f195892d1f3271073e526b925224f437cbd5471b242236972dd4612ea320e243435ba8e4b28e5f7a91b7f89716307242b75788f29d07618b123695a5c5fa9c519415892b5fc1d73031035392729c912bcad28e4a25a3ea629729e3626aaf13a8d95f27172a70fa977e84a9294e929549293fd0b51d3256da5270473e8fe244794b83caf53ea30da388ae282712b4fe25af52bcf6b9838af0a124885aa66d4c896d3cf2254948a396a642ea2d527d054d05314a4ba4fca0c6c8ea172d519414a5311528ca532da9a456f13)
(br 95
(k 8 12 0x41c408f2a31ea7fa227e99a33546a11294660e3d4cd51a741f5fa2168ba7497a227951ae47f87fb34fd1ea7fa154210aff334444f2f54e89d2261ee66ff5485193a505eb073f4a98ce3da17115ca7c1ea57c1c8cbf53a2bd3340c52e2699c1dfe1263dc1c40c933ebf572b1055262794d95e285033e525668aac2c49b3449abc17dea6689357d4d3a45c4d8a14b50366cbe522229f0f74cd27172220fa9d4984ea5e072f20624e0e88c2d7225e98907a5c4c989424995e253077a87b4944fc1e933326697c0dfe99)
(br 130
(k 8 12 0x131103889fa09f8ca464e42c930af7ea7e263f49793e27e9299668a4cac282fd53633271264cd3e85cc51f532222bccd19a57c5c5091ec30a1b0d5a889e6921867354d148992741c973dd264cd434c44cb35135b8ad4445495a6f242a161ca424c8ca934d838c35689327cc388899132568f77ea4cde44d170fa56a4c3f66625b2f89a7d2eb9252aaa622964192e5cbf425c83b497307a484cd3133bf427cc326694abc93b49730726294a5e4ce9ab7899330b92dc9799bf451e5298cbe06ff)
(br 135
(k 7 13 0xaf4a9467b99a7ad4c7aaf42bcc6b107ba3cb11ee997a99a5cc2c8b83f66717a28282f547943250fa50bf4508f74acf311a9a7ca1a222b4839f4afd0cf23dc7ba147b94e7b28d42286cd478479e492c4c5095a518790fd5eb351f2715a5191ea71faf7a9823ebf072b5115c889c1d111334ac53c4e0ea194b0c4adee668a90fa959e490a847b87966a3e8a20625e267d19a8f12161a3a89a8652b7)
(br 140
(k 8 13 0xb730c41d8628d6f1342c979fa336163f5ee44d6f5327e2dcfda9a4e262b74fe26ff12f2de2619cb713b1303e99a674fc9dfa3344ec4dee12266c961644c15ec32de2707226f794866a4e898cd49c48bdea69f14d89adc2659b0b8d907107619072f07324d231b09f8387b2654e52d6f137fa847e92d2c4bd2e45887d5ec4c8999a5ca7c7e91b44d224a59a0f29d1f5729397929049d4ca38db34a0a9a1b449132cd244f794c4d6e2bc3eaf45887d2859a93142988b7264abaf4fa53d3f2524bd2950a635749c4dfe97)
(k 7 10 0x8e9ea2659a8f2224c91154889c2cf72de924745bbd5f35322e45d3e5e91d3d56e4c95217a91474f57cc6c89a2e3d4cd44d2641d8647513091296a38d86d24626f55bca48987bb357a0f5334c6998b8cd2365ca8c5ccbd2627288d4c4be26b9222244a39c913334a14c84ea644cb35727cc6d3e1323c923131226699444ed29994621471146a9a65231b0958e9ea66a3d6e97)))))))
(br 126
(br 124
(k 8 13 0x7bc5d923fc934457e2e4c30b2bfcce3dd1f2706698667a98677fd2e32111a1ae4a9b344eb0e1e254f726c4ab0c2fcca126bf25cab4aae65b2b22e1729e96317648af15e39a3c13e8faca629d09f25d2ab98c85c9862e52b2d0c32dd0650992af2920ae8f618954fa761f3315e30c937ba8a8788b3dc62abd92093469314aafcc95c8a11428b1258cabdfe14b9a83dd2e4ac906f1ec99b0c9f3594298c644d5870f4e848a749aa4eaf55c4c23d314aa4a334ff4eeaa2bc5b9fe27cb748d2c4d8a325af7489bd421469f15325662f709f4a93324c579fe9faac652e25b1726696ade1e15e42ac457972f710aa1935277255098b13648a344c2f4a71dcaf4a9cd571b)
(br 131
(k 8 14 0x9dc148eb24509522bd13828b711e27ca723d1a50b0e1e5fd14464b0b252227d5e226c9464af97b0f61a749d93b8785bd0519508994652e4ec9dbdc12e939dc4d931b21e2329327d174b81f53ab16484aa7d1713a8ba4d7e45c4692d3ec4c9dc6425a9f89cc60ab92624cc41c944b91a50c4e9212ea5c4c98a831b8c889d0539648216c74924cab9354c6971312550a62a0ccd7eff0ff25ab930e564ed2b4b42be7725262a094750eb29c94351d465f94158c76064648c9c49aa628ca744ee4a93a6aaf232122c912a3eaa43f8eeb92e9272be8bd5c8bd2d3f2d899414ed4352c5c95eb1172a30a9a095f4fc4e36ab)
(br 75
(br 123
(k 6 9 0x5ccbc2bea71713645d19668935ccac669722e6622e5460fa5cb251919a5cbed3149c6c4c97a4645ccb69a9892d4c55f5b91b2de760a69d2e62f13)
(k 8 13 0x13b156335e727232ff2223fd278cd3425ab90935ca745563264851a448cb3498aaab949c6e5e1365ca74a9a266728c5192d49c6e2e5352129a98a42992ab1912631626c95b898a429d048b1642c92262aa938dc65ff4f156464c98d9193253a13264c84899e68dc6489a36697f89ea431b22e90ccc248ff90c4d5e44d2146c958a1166371966888c149d2268da5a8c99496a557222e93a5eb91275c9197fbcc465ff1b12a5064e2bd499a8b922c8ca751b978852542ad9254d327d0c24693a4aae65b13b484464ef31272b09d8c9ff332be2e6ae132ab12ab9968992e53b1312d4c8cd256324452d5cc6e629f1196688ca22f340d727f9214648c881bfcf364a6c79a061e67724d035889f4aae53a2ac79a6c5192ab99683fe4f031fea6ccd5f39))
(br 152
(k 8 15 0xab1567f1e6619568f14249df623d56274ab5f95c46d9a4d972a388db349b2e5e62fdfe41586671724e8b95891b275262e5862e556771052fde6618912e4c355a9c829f63fd0344d563ecabb1889aae5a232a12324cbecab8dadc7da0a4ad131427dc6d6e61bdc4c94b55446cffaaa844e9fe7ba0e322e4ff1bc5ccb4f7828ff44d0327481a272d1731b55899bfd2d3dd7e7b0992c5e65588b2329d46c266a679cb53e09f3ce4efb226232912e64eab04ca153abf2b81fe5b4fa84618a1173274fbec7f9622e488a753ebf3384cd134f9565ccb43cdf655c6c499621335cafd3e55a74ee105479572d2320ea42a65f655c6d6e232a1222fb25689afc95c15ee5f)
(k 7 11 0x15e2a5fe5caacbf1865c9fec919a5c8677fc1495c447fa760ceff95c647f8ff378ff648ff55c6c2ac628f73eb2682324ab192c309d649567d2e65a204b907d285fe559728b2bc5ccb60a0de3dd06559ac55cce3b96e7b9f4578ff348fa66a863313)))))
(br 102
(br 131
(k 7 11 0x564990f3b0a8b491e661ca48b93e1471b5b9e6971fe42dee1472d11e850a3859334fa8428d6e7fa5e37191e620d863fd3e30d0b7bc143d9e62b90b3cd3a40c7bda43dcb5727f9131ff274fafca289da34999399da3c2ab194e6771b4a56e4d5392668f105085829e6922148f10a837ca7345085508a72068f4eca58608f3cac4992848eae496a3b391424eca5e70f)
(br 124
(k 7 11 0x3ec4ac64f74b48c8c345df642cfb87a8c8c93915395a66a1a3d2987adc24d224c54f9993151893264851754289f9aaaa978c84c95c6f05792e993189cd0cdf172729694353e169f15e5e89523e5a4b5eab7878bd25c4997aff049a8e5b172724c57a26448a4ca396addf71b)
(br 75
(k 7 14 0x82a2624df63fc8ca42fb09f8ca627b89f90c15332f1ee8790f4790531457bedfeb713b45dea2dca380827d2a54d2f4ed0b0127aa0aaa9aa7ea6893488af2149328642ff8c84c98ca322e9f0fa6291eb787831bfc4c95e4657ab71175191942862c8532937dc6c8991d7da0a44d050a1b1a7eff25a7da7642404fb8d91b1eab91324ec844cca43d52d9ece4969299fd261ef3)
(k 8 13 0x29c499868f1053ed0b1f667498fb4152961a8c7da1e4be0a46e16414fb7fa6437a1e485f65f8fb5891d4852950bcc7ba06419294860a252771cc94a0c8f87adc46e16818819ee99206f35f88f24ef32dc5bbde0a2e48f3dc33a8cf31eeb746df62161f7273dc7dc0e5e991f681a16a32167dc6c8d92149e0a5f9277dbcc4a60a13281c6df6b72fcc47b879d1cf781959266160835bbfc5b853a8616285ff1b11b89bde323fcf75f89497229d3229aff5bc4cf70e64fdff218289930c948b13bbcc4a5224a52a272f547ade1e7b))))
(br 123
(br 144
(k 6 9 0x12b0a361bec619133d92b16e97c0c5bc4d2f2911342d4621649986a33691943cf64452f4ba7416efb9889dc4c44d6e9dabc9da2e4c8a387bd52f1b)
(br 150
(k 8 14 0x19241d86a11925c8f67ca7c4f8af3d90761a745ba8a2bd1e5c8c344c2dcc350d150a10b30df23dc947c92e2bcc33dc453a5b0bd265138b8f52bcbd0f5479361ed5e998589b2b23e83da768aaf06f25e362a50b83bd52608557c1d8607d4292b133d4429ea25d5e4dc6c6195e651527308325d45578c921681aa5ea8f5b9b45ba8a2649f5c8b746c5bc1dea28294ade261f2b741d870f09f4e9362dd170f25493a275330b7a8fb284730f281275861523e53a930bf839f24ba7c3cb0d72a310b8d84cc6d6e126a323c87a3289adc2651e23c7aa1664c6d6f313691313282cc4f64bc3d56e3d5463890a276f54cc6d2e27698c2c2dd2a4c50a92c6df22269f1861947323d6e470a0bd53b44d6e61c3c2bcf62bd26284af61889a07295ba0c4a62623647ade7697a5e0e91)
(k 7 11 0x111465292223e5920579729749c6c61a5e30e63117d91b4a51112961c961e1872509320a81cbd2e43e0f2920a45c27d0b1b64cc44a61ef948d14514b924485bd636216b930c85cc63246ca2ae4f530e1e05cd16233116e46511978af8ba5df739)))
(br 129
(br 131
(k 8 12 0x57c952f54d3c4892554892aa56251e26471523c93a1e479a754623a80a229d58c3c274a355afc579ea49567236a34891d23655bd479ae4c32c52f648c33d51d2e4618f330eb3290b97988f61a8c4955623d8651572b187ce425d225c82152f1310abf0a125d225ccbd263d40bb2989a444b8f51ea91949942e9324755e7aa3d6e1642c8771feee505474ecbef50f6a3abc7a92ab911d23c711eeb251d4617c9724a7aaca176c33b89a455614facc744ba1e558ab5189d2ad7ef57995f08f291724eb245b8f628c7947c3c28cee47aad872d)
(br 75
(k 7 12 0xf31f71111d7991325e5bbecc98da442653ba78afaae222749b132910f6b99788dbd42a74d94c4c91236795b846d0a4ebd498a45e72d25e1ea5779896a77133d49dabd6e57d4f8d8f34e88894f8d9e67d16eaf04cd3e3691558a12624c8c54c56e1f53179b241f43eadc3ebce9298c15ff2123a90921648245e62456e954bc8e9ea5ca8e5a1732f09b97addf627ea32428e9eab725a9fbce1f39)
(k 8 13 0xa94e47f9862dd4757c8457913618b77a889abcc311354bd5572d1ea16f2d898ff1564eb0c5babe42c924a889139684955eff90c14226c92230516f0fa287f28c913241f5438ea530f9c8f52e4c323caf19c30d46489dc2452a32882a451e2bc89a4556b7968a4a028e9053ee2228325444f3a7d143d5e64ad3d8892515711156f393848a4c7db0c79aacee1741755eab4a56f2d24a1e7271dc3ba8c8eade5a475927d8559dc28d86a715694ade1f3936cfc559f68d8fb4e84468e5bbee720f27fc164211e519862ade7270ab889e7470794151e27217d329155ade5b31)))
(br 131
(k 8 11 0x11da1aac50c7aa3ab74a9633b1621eb5995b0c0f2bd215864d5722744ea8c8e9e5eaf31e67a9862bc9dbd482a7c89aac5c9257abcc4693e214f227d1657b0d5217a713d44a56e4f1eb051e68da8c9c901bc87caf4e21473927cf37a9e5221463e52989aac88bcc959463e52989b0d3b450b93d6668da269d9052fca307a9c4992c838a5c77afc4d56146f5077a0a5255c4d6e16e47c153312942c4d864a42e952ab27429f2989a4417c3cd153e47b0ca091e4e8a7c4ca4a734355bd5e72d)
(br 124
(k 6 9 0x518f53890b1b44428d0a2dc7aa8e3616e5c9864da5461a16232d09d8e85ba54a34887dd4c8b91d5bccd5e2144e90aad14ea310a94add862364f54347a54858b78da8deb39)
(k 8 14 0xf32528e9eb1b1728ea4e7ac44406364a5e614658a26b730cf3928c33cc799f649d625f8f29d88d142e4c38887a9dd1749de6494991461f60a4aaa485186899e56f2d089aae4a889291227aaac8e9ea9d798af0a95ba2ef58dc84519e69393616e792c55e50d3328c88bcd7261859d1e9516ea30f32b8ee539e5eb39047c458623de62f4898b951aac1f6267a972f33b851a266f2ac88b0d4e142f31563ec4c20e1689abc47a52c311149521a293948636f55b9b43eea699a2645d46266af3d5135b851bee2216e4a9633312d5c9177aa8c57e424b49dc856e4fc4e36237214b44fa7496a364ea6c96a3a2772d49e3209f8dc84464c94293f4ccb6269104ac4672b9149968795243ea643eaac9d9089525aa311e3ea7a799cbd5e697)))))))))
(br 97
(br 102
(br 125
(k 7 11 0x7919c81a3ca4a32f711eb12a412b394091eaf1014854a484a587bcc7b90f14b034788aa1e93a3d5ec108f819ee47539242ff23e87a3d5eb72068a92722a874e84bd393063e274c193c049693a2dd82910a97e91d978af9c99c93a268793f2729d16ec18fbce8aa3)
(br 95
(k 7 11 0x10b47462c04406d24068a405194e90f94c945490f40d4e3fd16103959ac4fa2d0a2bcf714e5791910e42ca5430f3d84a46b93d6d0b51c1c878a52a52b0a995c0ce643c9593645c0c87bde52117037fadc20ea9998a93e64611a50aa65625703103548144d6a399d428b0f6af7fbf44854609499d4241d3a8728c4dd3a9b8189b243371129d0f64dca61ef3)
(br 80
(k 8 13 0x2332741495c3c26f594a5228792995c0c4960685a3a09d4a54e7b26d0b87a8c42ed240cf722ca34488aa2c9f4749b93793a072ba487b23a8b2072b948275471307b9bccd0b8c92924a8e8a795a32555494ac579594e95325216527b87c1c8787b033c1682ff5489f4ac9aa3a41ea70fa484ad4b48d1648d5eff8cbf440d0f415159b89ba57032570f4784cd3f057f88a9ee81a0a892064de1682d66624dc8195987a744fbfe4241c4de2a7ea0e7fa7c7fa0e81cac515374388f5ec3e923dc22e0e7b8b0c5439a475581a4414e6781cac44cf64da560f61bc7b2da9c348ca8792a0f0f94b0482899cddfe7e929518838ff4a60a8b9388f297292530508785a43378188593660cdc60ca61ef3)
(br 130
(k 8 11 0x60a7c2256e60abc7988b2bd6e60a945b94e2155e518af28ca760ca49187bc8eb648cc121eb73ce9629483aa454adc43cf2a79588188d95adc95c1c95b0440d5252bce522bc3b88b15996c2d06a529a1ec8b42e0e1dc8360846a247d20c7779aa66e7306b4ae4e12b3dadc23656a7818835783ba9281a94121a4bcceea908383abc5262a818d63b90346906b745bfc458a322eb64cd030f30f4d93314f0f2332714a40d828d13e2b30353889589e6568f)
(k 8 13 0x7504ebde0e203492a6068714640d8240e0f2914628e0e7e89d7b85290b579eeb708b216af99c1c2bdfefd41c642de964d8a71fe56858c1799073cca510b398b6b7968398f70714e54b0454bcdea274fd3cc8f07f4f88f53b057a0f6a196f4b27260c2d5e21c43843c8e72a30a53991eb7246fd20629e57071022a53a47b043d9364de16f309f93b0392847a9483a9d0a296a323c4796e9b60ca51a29cc12dcf313e54d4e1375ea7cb725cac578f34e94e29c99abd1e7b10e608c1275e70b0b747a6cf30f)))))
(br 96
(br 135
(br 85
(k 8 15 0x8f1fc579470713e2f51e47c8f3a89f23dea0fef31e681d1c57943279088b116af1ea939fe26570ae298f550ca28f5516cf1f2845697a50c9c47cb65e89d7ace49e12b938bdb7cd4a2ab3010af0faa19abe482a8b110f348eaa5be6a52d4348d2ba2ce495a26285e72930851c7c51a3c32929489eaa115a3e5421847f28c5b4497343143a59078987f519f62a0b68909c9d5ea590a32caaca2a1d6825b449371f0eaa10a12bcea7a8a0d2d1328e2a7d5494b53d2b2531305742cfa3cd425255514679d663e3b1ea226b28f11e79a6e068708ac7c50c9e44e2abd11ef53f84891343112509ecb6a7)
(br 125
(k 6 9 0x90a531309f1d6aa139a5cdcb98a91f15e16d3e570ea799fe8a7928a2253994a4e113295ba8c9080d23ea862a52ca3a2c4652f7)
(br 80
(k 7 12 0xa596c12db4a92acc2cb6871ee5788190b111850e7b0938c35943a0a8b20626d0b5194108981d660a8f2b2a29ee5150e206872a41d4f354d66422f45654543aa6923dca322a9694b4de6a52d2ba2a1df29d0b722c8f0b6a7828b70f6a78985b9ec5ba6c4ed2d4640c79a2691a2c9994f79a6c339172b1e63cccb4b438872dc514a595325899ec4ea6def29)
(k 8 13 0x2068fca428d4e85a3c505598f9eab90a5a9ca5409112f454a96aabd53a2945295e8110e5e8f721d557aa74b216e9b29496aa4899ee43a74fa42c94c151e8315a528a520622696a394844a52a34088fa8a8928a41aa53a56444c1481a16a34785bca48887581a1cf723e88a07055ca3442d5e29eac8f3a596c15f5956a2d3e1414e52223e3de474929695ce447de711a2ab49b13626cf5a9a9d0212b53bd44da16a31363d4bd9593985a075922242ed242c27e57272ea96c0eb3054784d89b42d462a4a32968aa7c4169685a9c829e69b2dc7c5062a82c0ca287d8a9e682c4422a8b4f85b53bd57279))))
(br 123
(k 7 11 0x8fa229f28a328892a53a5ca1c838f6a58a484dd15f2874e82ba6e5222a819ec439070b13a9b9ba8427ca2a52ada5a16225594a4ca1418fa229f2b5730509d90852c0e521722b652a5146418af56847ccb4d2f53f458884f8b72bd07411021d5727929228a9f2448fa8e72949945489fa4a52a18a8aca6e9f127aca52652e60afb)
(br 129
(k 8 14 0x9b28c568ea51a3c928ea27552569555ca1c5652948929798b4a924e9157fcbc539ff4b1ea7fc84a5a43299185a64a52e2a79092d666645522871362de563d5e7219ba843cd52256b73cd42294ad2bcca2575947848a9c4ad4e57a243cd2ba0aa5fe2849b29c6b24e8994ead10e5b8379b54f2b2665391229ca59ace6f394899d0429e82ad2523cd291373199a3573051121ec6b4883a9ea5715e7aa4e6b28c93c151e294a393790889146a18fbccad2263ce0a51c45bce42753b851bd47abccb4a42590ca4493a194d6912b45660a5ae82919213f68e244fd47894a430579a0e754392140411e7511ead3c8479d4f33690748d043ccdb0553aac558296534751819e5e446b251d1c82c9d1e49c3dcdd5e4551314623d5f1f2428995d6efb)
(k 8 15 0x12144c4396e44cc25c8ff330ffa5a563fd172711191a168990b194ffa5abc3e53a2f443ab646a3242898f941c3fc4d219392128f135790b15f2712d89c1d46ab090d34fe245130f2b1a4e5bc855e252b717a948f915eada6c9d46fb10722c7f93a665195e2ad2b908a32bd331f763554ada0a2215b4515aff2ad110a5aa8fb3fd5b4154851c7c1a54b3115b115c850a672b15e51622266a1abab653050f9328a911f4450eb904ec54755491309d43d2df2a191810f4588c9c4450e93caca5a2a49c1f9161dd474b4fc4c41c88a2e4e21c809dd075183ebe43eaa55f23559131dd152dcaf057c4e8a2f4af292a18ac9df63cc51622ad11e47d0715a22de72755d643a91a889417f956a9051cce3e88ae60afd))))
(br 123
(br 78
(br 125
(k 7 12 0x8ca1e19c9f0afa7c3e2b391434868a4a457ce62a29b21465293dab45954d3eada988af21c7b27cad4a896c3d4a20c4383ea1caf3d9470f10e28652ad147318a857a0d0f17a9f123438f6ada2c4496a629ca8a147312f8a2c4451cc4da2a4c915b114650f3d84e4a25694c4292621d425e99c8789f2f8ad28a8c9ca8e879ee2afd)
(k 8 14 0x4e50f32420cc9284b9438bf17d3e53bf44f8a14389f21cbe10f2862a8728ab48c9925f8489921b54e57bf4a2a73070bd4fa8e461428c97e46592fda59ac1fab9468525455660e51c3c8a87d565452fab542464f908589bf59221f110a9214a3c562644646fd149465294288587c1d7e8b094ab66e29c7ea22579292534556a86462bc8348c5795b138c8a29250a49e62a7ccd450ca6276b25210f1f28aa1142bd7e94588d2e1e44c96c1c2973589889a3f4591bf5927b1119b8a3c4e325f89c99c5097afd122a3094d1542ad918a13f4142fd7cccc7a9fa8894592925446932387a6c4f9194187d3d61e325154e60e44519242c92428aa855a464a697b230bda1c3d470b))
(br 84
(k 7 9 0x10b3ec859f63ecf71115985c1c5ba86838f6324d62b452ab3117d899afc214ad509928b17e5095a9b2bca4223153d44461e56c14f24e445c3cad3f51a1fa88a7c88c3d7e1fa88a550516e88a944e5464a5395b89356c55f6b9)
(k 8 13 0x14b0f22a20523070c93ed02fd1f6253431ed0642c8aa52fb8787b0e6fb7e8c92fc96894a850fa2a727b145a3a7287a2c9cc2e0e850a6a1a0e44d431159bc1d1614315858c9105a2a52a13d849c54a1a9490a7221491949edf6ad14b50921649f614a48d2c24696a132452a2afb94adc0f2ad2444f9ae46878a3c453927288c3df62fd0f17e879ec286465f850c9491a669b878a4c54a4c45397dd1502226143154dc3c8aab446942911154e61e4555a14f8ace522fb949453d44d94385c5442c3cab4a1c3e2a246ad43dfa41d23051fa42e2a3f51587afc17d3e17c6d7e89c93994c3c226929ca7cad8a86d48bed72a3)))
(br 126
(br 87
(k 8 12 0xc9193331febf03a99c8f28d4210f6364c8c284c989883a3282ccd060a199bfd7e0ae4cd39a2a761e919ec17f0743d0344c326b723a288308589b2493a0f052fc93a0f237fa2c8a85d54a4e45448c9d462728f0879f92147d2da39ec9fa8f078194723a879924868ea110e9d27a91081245f21226b47cf2a32321b5f22f53547c9ca025e8fab13c893c64f94883eac5928f91aac47c47d779f9ed1548d0e5b82bc8c6d1232037736d164efb)
(br 81
(k 8 13 0x17a792a57e6b2c6314a71acf22a4f996d2c1e63e8790fa3a4efb04da1c3ca9e1e3e443e8a79509f6812462851648c48d0f0f4d86749d191e5f68f0a72864626c9f5f829e931541c2850e539ec8aa6e1e26aa2a2a6721df62fc2f5278a99d078c843d2c43a6c21e4623b4914f4587a844fafdf29d13524681a2315439e652d7a41d49131998f343c53ab692839e60a12645a7427cf398a544fa1e799f57e11140c87af68e6720a0be798a90f0c24550343d3a5f32a1c206799889596addf6b911d8a9f248c2432356cfc45c0c369f3273b8f352c62a7f2313e489e618b112f4a1a388aab454bce7f1328e464a94e63e44e2a7c947139a2c7e470f23e89a463cc7f9f836d1515a3c0c369f21b4f9a2c9d0e43d27035af64f2327e48d2da3c0e0eab)
(k 8 14 0x6497e7dc0d0f0338f687968671ed17230bf10e82a84fbb190f40cf20fabf10ea145c54819033c905968d63d94d17e87a1c99c1517070b720aa711a5085fc0cd6879585b94f0521cbf3d8368f6877d85f4544397e7b41d173f2561ae96414fe24233c14a497f1512ba49933f08d284ce3d937238191541cc91e71924e81c8c55cce3b9155b899d260f0545bfc47c6b4394b3e8877d97e468b75344593981a2296a1cf34a824c8b3c85fa2cfa3cd1f43d0746d260ab92068788729c20cfb43d0e11143c3d4e7b9f9270ea6721e53606a707b3e9724468a879188c913a4a230f088d150ea10873e911a28a4c0d110a2d1d0ea133afc93850a074743bee2a1ac284f70f14950a2c3d843afcd62fd170383a7491a2a1dc438ef23388771110b71f075a2a850f0f0acd2c5ae8aaccfd474388b3bc0cf622c18a8b38c0e0eab)))
(br 84
(br 131
(k 6 9 0x13aa1324bf1425fa2c10ebf358a13d8359428714ebf39887aaa8d284bf45cac43caa9433f1dc44e8e35abcf62fc1de8e8b388771bd2d1ad46ab)
(k 8 14 0x43c5f8fb39887afca13ed3a67087a1d054685c93a877d90509d15e1e875089b95c87202294c52cd1d567b2229085121e720ea82a2c4ea1ca7978284fb43c44879f7390a2a750e4854f23050c85fe3253a1e505a2d34f61728729c4394e37c14fb10ea18aab414329414d6858a3ca5397d888c1443bec52afd721bc92a727721d56a320a5f942258b93fe162fd1642c39cacda4a479252c90a325652a11727fc14f63247a92ba29cc9c9214ad425f84592a7b64bfe9a0e68d2fd4a1f48f8df0508b3eafc7f890a0a5fcace6a18a9157dadc0ba90cdd565fa1e2acb923f458282fe567310e9d1462eaae5a2acc90ab4de430543ca58ab43e8e14262c466f2d3d92b1ac438eeab20a1ea875092b5f835a1ca4a3e5154b929dd568909294594a22ab438ee7b9f85ba344b4eeab09b33afd4af3))
(k 8 13 0x1932d0fb94c544a49d508f210aa12449d64957210f655894a8443946ab32522216891e491404c99683cd2455ca62a2fca12acc990c944a62a2253a28d7e12930c543da74948a326e7b4ec8542454516022ca7422a89a3a8c8f5592309633a9642cb5210a7a7a8e2b66f153cc44b9876458d652cf62b4a32dc2b66e5b9e5f62967d9ec44922b76487d1dc952448a9228f20248a8d573909bc552d509925f8a12fd164552d4e4489ac4a51d9ca2a96d1d5707))))))
(br 95
(br 96
(br 85
(k 8 14 0xee1de965ca8c5083b9d4fa7f9732710191a26af2263ec7aa2c839fe4e27d4644d0b20d5f15049692a126c508a4cd4a145877518572d9f62644cf30f33ba8d4a1461f626799dc28e4679c457208715e8f1328683a8e454af2342d5e4b5250b6518ba4fc4c8a87715d5250d074587751c8c4b552f37ac3c106799ac5c94aa7a08b93fc839e66b4684867691a530f1727ac04485eaf32b880a1eb728c989437abce1703)
(br 121
(k 7 12 0x10ea50ffa58949ff0599a5c44932948994ea8c3fe423fe2e28e26146b988bf44453e13ef5294242a17a921529ec9b9b851937214e83dc4572152cd294294b97da8c4294a9b0fa5c8a166821cc27d19aa13ed4a7b94c3c7a9372624be772926f0b528cd3d4b942d4621ca70ff4295c948574c47d235fe5cadc87a42484d64850f4bd4e85a953703)
(k 8 12 0x1ecb71354c9295bc3c669724e89d0eeb99898a9f2564fa1e2672b27c5b93ef79890f3fc9d50a6c09f2de925cc56662e5ee1eb110fa50a74b98790f14b15334132f54fa748089aa5b4387ae5470b0692e6462e65e4cdfe0674ea1e1620443ae4ff4d89b4050b5190b0a3919019784399ca385833c85fe9b52814e29ce6cd9490b7f88accca722b0b5ca2c4ee1e2433b399fe4c5729b5bc0c5c9fe10f88ae53e22aff26687a06b95b8573dc99a06879eea51ee9f1fe3dd0f4cc44c0d72b74d85cadc1bc7b5296f011025ca7d46fb)))
(br 102
(br 121
(k 7 13 0x4a4a92943ed4a9d129968398d63dc15133ee7e24c993ed3a970a996a7e44e522247da653aa3152296791733f4b84767eb951bf44d8f64b52514a50c74e626c7b9b91d5c8892a5372e6820f67da94294a139cdc4f9329d9085b1429b27e9694a0b657295427b94c3c2dd5212c6b42d4a1e44ca849d10ea54986b42d462752d132274fe872629194a670e65cadd3703)
(k 8 11 0x3dd2f172b70f798942fd16e2dd332bc5bbdd270b21e274ff418ff3384e96c3f8ce9b1fe5a5728b9792323aff2562e65e937ea0e214992527f91d3f5722e53242d1d41c85c55528b1ee224a6a94e64c5729b5bc0c8ea0690899a2c7ba064990345ae56e08b5b95e2257a49ae5fafb0b93d845a5ab92753e3f63a204b92749693a9f12d1f572b78789308b9491d5cade06126b909d2f44ba2e2e64e9380cbc97a6643e5ab77d9170ce993e47a95e44c1c45c99132bd4fa748093e87ae616a3))
(br 126
(k 8 13 0x935c936fb1422e48ea2a50646ff17291899325fe9b8184da748a8955bae5f613713091a6e06ff2e5e6075a2a3a3e973130f348e3a0b645a852d89c3c1fe261731191c9c8a91548c7e3fd1d798b98396f0355aa44f9e62071d27c3bc3c2de9654bcd56275362f4476621ec8ac745b93e55c3cfb1311d5bc0c878952f60244493a4c3caf53efb1117d89fc7519444fa23289af51123b0398bcd72a30f919256e1e7ba29078e84d4eea3938192a17fa6c4fe3a51e1e49d92ab898a1a0e51aae0628c5c9ed1722e93aadf6af)
(k 8 14 0x90a2b4319c8a887aad3a24ca2c050b11156a31154995707045a7490bfd328394610b5ca8c455fe41c3ac55728b5b88e93aa51214e93b94bd41ae42ff2e4a30a299e462c52e19c4ecb54a9b79852d0c45686abc44a28f5474ae35852d04a0cb51522b533f9154cc1c44a465287383bcc8ea1693a0ea311a4fe3a0a54491a732b8a54848ec5616b755aa45493a42cfb27c7dc3e2224d0b83881ae56e42c1f6b95bc3c7d83ea76261154ec2dea4548ac2c96a22fb5ca7d46f7))))
(br 102
(br 125
(br 141
(k 8 12 0x1e657a068b2268191f798a99193e57a9698d03112f32b91f2bcbd44c5ebcd035ca6c3591222479c7cbd4b91a123150f335a557212a48ae4f94644690a489748c9734f2629691f23ef3a2a2457ce4caa32023163a4689cabcca4e490bcc3386557c049c8af809ee9a475452321ed724c89b3cd566211757c044299c42a45f247457ce42263a9c9e62a08ba450196d3ca7a725c8b925b4f4e4cb551f2548bd448f35cd14a6a9e24539a9c544ca727cb152e93)
(k 8 13 0x25ca3182a6a72475398a91d58dfaaf0972bd0651c3c52a625362a22ca326d82182a6c84a0a9b1547513033dc8a915458833f48e91d8accd5e115999339c9e69b0b657a0e1e47d1d23a0eb1da088b98c5606414989539cc542bd07197ba3c455134cc79c3c5ea26f7089272a69e666af1313c8c197c0d3623a8aabc8e91d8ac0c82a3225e628a9159cbdd262333323aaf12657c544ae2af723a5062b034590f4548aa3b3322a81cc48fa1e2c71f23a85a2eaf8ace48092287cb546b90f324e4220ab2a922c62a8b9989313999a0c19672899262674d41c855eff))
(br 135
(k 7 11 0x1ccb946c1123e6370b399f481894c4e3614a7cc2ce644d035cc7c235828f17226cb92964dca606858c528294c7c224c526e5a4a63e7a8c523e8939a3636a311d4844b9834111b298d8b9858529824b8c12dcec529830b4183997247a34429e48f91ea5172554ae46d2d4783cd05492373912329272b98fa5c2aa8d1f65220b1f5cb0536f3)
(k 8 15 0x1f2949228ec1cfd0a69ea62ca4bda991f3165e8bc048d9292e5371342d0320e859fe7ea060d7013f50b2629323e9891342cfa628aba7ea7c050b35a8c224992b91e5ca6e36f309f7ea0e12a42a5e022571b12eb9236a389858ce71b1ee404918da4ca320e17190af25e66122b95185195e24deeb98582e6629489b8fa5c45a5225c1ac9b4bc7d0b3988b7fc85e62166f1328d1729b0f68588b26c629ed0b37826e3e909ccff4a498ae51a911fe5042c5fb315c8b929c9305b98a6d1b2b1622525ca6c28cca4c4e721468b985bcc90844c851511a859ce6e4ed2b47895c85fe455253cc7b18279a268d067a39ef2f94a0e0705)))
(br 96
(br 125
(k 8 12 0x22b3343c485e651c6c0cf0528e3e484af0310313c5b47bdc8184bc6cd6252837b91540c6151a942ae062530515721252f74194621e8accc999ee830691ecca55a8e8aaf041c0e8e79a1e2064b95e8321e8b28e879e6a33289b08b26e530f0a50d6c551916f38d84bbcc455230304bbce5247e430f55c4c44dfa44d159992f3cd138d88a88b96c4e1e21f13578a57b88294789a2c9b8188892d4451f32d150514f879224fc548da06878809e6973e916a551ae44e43a90a8b9992f44c79c8636ff)
(br 85
(br 129
(k 8 16 0x3154b1693f50f2464a8aa1ca318b210a92a9412430b236b24a523052228f8ea8aa0ab92524b4e642e0a5256514e439ce42a522a4557224521529253f51522a7928e821471531451a965a2e4419ec4868e3ce3e8d14a0da4cd65225cc2e0b3124a8aa5a1231f4568227222683254b61e50444c2d4611f2d296c3d13418285868e7b1134190bd4948918a879a57419091548447d1b2923f4182bfc4a41d4ba0fb1544d068e48453a3f414a4a0925a991f94a261f13)
(k 8 12 0x8fae4ff2bc1e68922e7e1e68918a8b17a97a5c4c4192e579461222bcea95d2e27150e62e4ea14e7348848c2c48bf5019e885a723fe561eb2d809ce4228a6294a7acf4529eb21798225eaf31ea9151862a5d154b431682f389c6c5182a51543bd457a0c20deaa385882c7d2d11b294854f1419687d15e42f57989488992abc94984629424f1ea579294b4f53e94228e3e22caea90a35092915cfa28e3f150ae8fa5e270f))
(k 8 12 0x11b3dc5cc14479730f0b98289712f1f242a4a2aa112e8f943291053d4a54bae61f130a59ec9b23e96a52b98790543e1629639a2a9ca45011ea226c548897bd602970a55c9214a6264f52d4e48ba5deb0f8da8c7a9fe89880c6cb9518f515c8f3fc28d4ab94d9133d4ff4dc17a918d913949fe244871e4a39472bc866e9b508f544c8f146314a11166589ca48993651ae61e13641cc442dea10f47a25373707b5284dc566222c9b21e7b89ca424536ff0ea26d1ab982c0c2168728c7ac860614a7ac0c45885bd54644ca53d52f1b969133fcb9094cc4b93fd1a85c0e0a1419682b8fa8b26e42f51214e5ea44d163d5371b04d9168d1165789ca4949364152945ae61ef3)))
(br 123
(k 8 14 0x10f21f1b21eb911549a364b5155cc2c4d9422b4912528382847e533911b459072d11b12745a6a632164c0c9689c9b485909227ea2a18d0344c5169a98a2a9314a989138aa0cca26c9888529a989968a4e62a938d84bbf5154c44292222441a5d317e95351e2b45478fd4547e8a3c4e2a8b1224e53120a977e8793f4a9a82918aa4d72fb1ea5c87a97305129899297ab24829131eb1b64a2e0622b1322a52a3c4b94a8a91549ae5f6a910f89a1643c48cc487c4df642ce62267a8f5359138c82fa9432abdf69f0a7bd51326d2e8c9632725062a4a68a657da442384284b12e63af97b4110a54ca626485397ac3e3640c4f9224e4918cc6c85c141f4798d9154b6170f1314a94a8a8a525a94c561e25c4bbf4a9263154f93113196c154528ea0a171548bed72a3)
(br 126
(br 87
(k 8 12 0x28226d218ea4c4ad4c2161e2249147556a310f0abb25fe22572974d88aa6c87c7d571312e23d060afc4d92938d823e76833d8830839da5c4751b3e91b62b2516284c920d0f20a87c544551fa9a5d3611325484a0a4c87a43472428995c9f883a552144e8f1d1473daa68ec7d57032725491b42849ced3347e0643d134851d26f1b14681c7c64a029cccc8988ec6d264e48551d6d1214f4dd271b121475268fc0c49a9b334b849cdc464ca47972a9cce2afb)
(k 8 13 0x1164391e39c0cf309779a360be958190eab07da452622afb4582565a24636970573ea2d5713039c663620a890d64a91f82a5de61ec8b116c90b63d87d45c145048f49a3eab81bfc22c937d9563cc2251649bec899e64e51d81aad2a266fb12e8cbcc0f67d29679a3e8da4c0e0ab923a799f68981f4c526d2e8789b53df71d0912652f7d84cbee3a3ec9779a1f138d89fc0c49c6c46d3f8e9e647e1e28e8fc3c46bcd0e464f923e8927e9348c4d563cd0328a47d2a1ad7b1b2060f24885baa9944fa3a958dcb41e7318d88ec6d1396aac998224cb45226954563f0f14b3e897cc5222931f8791f4c60679c14a2911a6a2a45666514952c7159c90525421e5e972021853f4d9691d12e308bd3ca7ca390347e3a97a4447e36f398bed72a3))
(br 84
(br 85
(k 8 13 0x951d425a7b15d0b3e8859f5fe075414fb210eb45579391461ed2b2d7ad344a9722b2958e9fe47e2628c7d10e752168f95e7f91f8ea567228c92c4c8fc1488a4a8d0e62347b439d68b3f23a7a88ea5443c914a946f5968445253aa8246a1ca3129a3c4e8b0725288857a2457a092a8989fc7d4651d1f42e0a1228928e8fa1687122951132a91f2f91d30a8e5a0be3b9842563e570fa7314628cee50d254454d57a2642a51ea8996748496a83132429c91f44e82958e84a8ba8e8af2911f42d464ace450cfb28d218e9fe24c5789d05223fd1d25af51f4a5418f5474859fe255eb4b0f2508ff3ee83214148282babc8ba0c4ceb15)
(k 8 13 0x19caf11e5c8af2d23a7fcad1b11252a2b0b1fe4ba2a5b1eca2a4242d1b8a87a95e5ca54979684895f1b2427364890bd495bfc4467e8aae60a930398f350bd5138d90507b46e3e975ca8c399fe5ca862c85cccd0b15cfa254b14782b4a5aa8fb452ab290f547496d652a295628f23a9492b88a5a1d497236721e43cc4e2ab9878f54a488ae4ff2528992f88d147a9ff211115ca2620dff158291b1ea73242ff1fe7aa274d11d5692a44c573ea5d928b0935c88328d4a4748f22644d1d5187549ae62afb))
(br 138
(k 7 13 0x1398fa6c2c5132525cd2d161e53685c3c4d85cc4c48bfcf685c148da1626e9921e2466e892267a91334a3a2bca536a10754753227250a0c92a3e47e8650e8a89c3c89a431d448a123a2874587a240ea959cae4c220c8fa270f2229ca431d3c8892e49914b44cf32548444c7b474bb2911f4a87d145a0c7e961f51f90ce522ab222949539ca261274347c9ccce3afb)
(k 8 14 0x11d079559932510e87887535f68294d64ca423a519573f41e1e6491d535f611d3c9921ff25475573f23692a3b0748ce489ad299864c1487a28a08f685da52520b114e507878a3a1683284ab519075a53328c83c3d130b988849a8f11a9925a0d144e52a83c74f21573f132a50ba52c6c23c5a512ab326832513b42cab9fce449a8f0748cb49495f8d9fe2455625ca11254466e949fe830b24493248aad4a0c936aac2ad9313276a1a3e0f6aba3d144cd1f64bfe9b21))))))))))
(br 121
(br 93
(br 131
(br 120
(br 102
(k 7 10 0x91af4286925ccd41333f89cc408d34a7e9256c4ca729513e12a9f2dcd3498b85092a2349534d26272d13221eab3b8c5256064d4c550ca427c5253e8d2acee11a62aac9912a4cade0627c8d0672fe52c51fd4325)
(k 8 13 0x41525514a589fab9314967e46525879dc4c5259fa964c6aea2a4c5155728a77468a96295955c7f4acb498a520fe4fa864a878f7a2864933310c5498a950c967e27c2f8fe17d6e4f92f3f96a442f58a4fc9fafc98a7e0a4c449ca68a25c7f0f649a8a3f946bf0ba38932488c517d469f969f42cd322fc5991e8d5484a93b3512ab70ada5c641e4fa2cd222ccd28d14b8cbed2652c49666692528c9f44c535a59299fa45424c40c66927e4735297195ebfc495354c853d1eab12aa28b392a0a236629f26a92cecee4c44c4ff9ac5c4a89d9ac644794b4f88f5597f2549829c7ba5e8f46c9606b90f725b2f13e4bcce3220a9faae4a26292cfc4b93e25e7f2d89853a27294944bc38cd632bd28a92c0e1ec3))
(br 135
(br 102
(k 7 11 0x1574fb4925accb43c93216279235734511a4f8c14b847a7cf217a8f4c84b6865b83b93f45938779a9e55649c7b8ab27cf260a3573490792351e4b89d19492a348ea4a79a282fa7c0ca798e9dd56495113d573390a1a48a4a3450b0e6a254bf28443aad8a40c47d256f29)
(k 8 12 0x14e4aca519206a2c94819420ef0d514f2077add14c5495464a52b1d022c9f1dcfb2d558628fa792a42a4ee599053ed268a4b459a1460a5a6914296a442dd0a508b73b9f65313096a1c8b5b82752a5313a214aca76325f4b83e8e32d1493ed150d4f8a198ca2a1a9f24e97c0d4e17a25c8d3247942ce44e5195ea220f339236069d29eaa8acc0e4a216932d47b0c14e7925c8d9c92523a9ab042869545ce450e0628695234c10f6a9a4cb55624f11054a14c120a99a4cb428f674796725a28234539e6731d86bd48188d11b39545ea444234bfa885f9c45fa368b0302fc974fd44e24e42fe4b5146bd53a10e414a2a4b03444f547aac51622235ea9f5487710e9387746c443bcd50509f4592743bd582b9))
(k 8 13 0x44e525c9fe3fcb94fa5c3f85097b3f22d1e1fc5ca3cee1ea5ed14ff4faac3fd2e1568b4791140480bfd3f23159495014f91e23c80ab29f265567fa5225c8f27d730507fc7692fb064a1c469429f488c91424b5925f19a8f238cd2e45c859a34a166a3c5c9492368a9f91896d146093aa2a5ac3105a2ae48290536b345ca528ca1a914b94516729060a368ab913ecd5fbdc30e4a2dca950e3a28a4e9825f1679c925255528f93861a3c2045f12a8f619ea9719a2bf2723ab72f8c3152f52444c9253d4ba2669ecd47aae5a24b391572d6484399a5ccbc5e962508915598a2e51a234ab548c52841b434a8ea22bf25524b9a2a359a8f9181ac2a28d94a4a8754849c758224a4ea533b17ca8a868796bd412543a36a26094154ae4315464b4fe4389fa871d12950d0e8d55b357f03)))
(br 95
(br 123
(k 8 13 0x49519121869e30b48c4b478ace4b1724226a98c5c7e84f9672127a98bf50b238c8b30879a5674728b232433b92bfc3c4c13f6622746d92ae4274b998869599453fc879e4b94f86d2167b4cb342352e07d216ca46a5cae247174fcde1e266cfc4286725a573eaccf62cc264429faa13d842942571ed2e7d0fd3bae5921fa5ca5c7f9ec495669b588334b9a69356095f989dc6092f170e22e51b3f075215362043a90b313e92966acd2608d316635726a98d2c599829b25a48c7fcc5fa26c8d25e424b5e27d222445323fc62bc692cd0fd11ac198ae53f13)
(br 135
(k 8 13 0x1dc334f53f91e5722644ceeab24a49572495214b6267aa1c28626435ea2e455b3449572435eaa93b8cd152f544d0e7b0b3aa49d7f8fd275722649d13a87668a92149d4744eae61a14e7b1494fd0a870792151a4e842c35527e9de2648488a42a9172888a92869990a744c842b2682a4cb5eb2313e334ff3d51e3f89f3d4cd3b8c90ff4650ab110d3fd0a99232868ff928f13d67e96aa50eb31fe5c8ff2e6923344ebd4a4bfc7aae5f62644da9cb986838932485294349f42d45352464ea5afd89827d3a78c4c509510fa9d42bfcb98ca5c14f42a9dfe40d72156cd12eff2e5f611a9727e571667b0b334a1c4384d6928d3baac9692f4752d08d2a49ba2c86ae9f8981d454a750e4350a9f2468e9234752da483eaa451dfe9b90a65eac1)
(br 127
(k 7 10 0x264a893a4043d8ce9ac4d828d0c12cc9745d2645d3313e464f626d332150bc491a2e0c64f8b1a149759cbca08959896727543238c8c52af3112e276aeb3262265664e93160a4c52c33d5d3e8ba8626fd22e8e93329323909334ed4f09da28439b6a32310eb3928234b991d444c9372112154646a914e5cb061b03)
(k 8 13 0x55cfd1824e9e213a30532a786c0c4993e7e860a46a781c74274a93248704c4977ea1a7daba7c4f83baa50f3f78c4c3b8974988d11b513046089d4ba4dfa11a4ac747e93a36c94549e260c3606b924292a16167212429f8089f932314974fbc6262cc2650e59c9606cd036a655615746c4d01948aaa8ab918291b3448d366697225a4ea6ccd59c94a1860cc498cb69e23490ac646f5818c11821f53b130c155b3488888a752e5153560ae5fa2852d40cab9265992e60c744967e514c5ab89796c4c0ca974992581ae43c8d25c8c1558c14f9254cb35e317))))
(br 123
(br 137
(k 8 14 0x27642c904991d0e15a8d24aa93bbc4908b39696e9aa5c3b8c9598a121ac9096a42975bbc67e5f078a9c5f48c64a623c63218630cc93ea742b4992368af19085f10a7796a5ebe0ee4861ac912e314be0ad4ba34a93bbc67e6f1fa08759a151a484a7509232cc45966a115f17b47909234c5fa978c9453f4a28b72352a16e3ea1c50a5c43acd0b2164931093a2ca4a293f48c50a5d2b21152509272578bfc5392e25ac59f93f07d284c52f94f234581fa5c485296488196a1d661e3190f14b4e24a50a4b4b97eb245164296a4ab13bc3c6085c96c4b4b70f13a5c8b92dc8c5251191b051a4d49aa32464fd26b2191bfd0d5083ec842e6227ec8c8d93b2d11b2e6be3f697194b84acfc2dd0b3167ea5cc44fcf652c46d2567250ee4c53f2f88c98a5b5992f2d1528ca4a1329b314a996c8de29f)
(k 8 12 0x78a461e27b87b3436ae411f4512f2e51f313690f6084a8bf1911721dfe16d1e494de40cbef112987b069e9b08da2e81bc6624bc9f2e44297a50bfe461b50510398bc48da5e5c9ff4b25e8ba5c30cb960c3e1a1177fa5c2f448a85ff230c33fd423f623318ca9c2f92325cf147923284f14f8c93c505464206f1206889e24461f4521f4f46c957227c48d0f478b94fa34a16682a61e49a068d13ea1054c861f0d24614e8d0fa971624f94ea102da3c9f25e7abdad85b43c87a1c5097aa7a7c65feb3))
(br 127
(br 125
(k 7 11 0x2de42bd242f520a8e9398d8b3069a48a14ca5c60ade42cd10e27e952c49099aa113590af456e42f54b82156266a5c94a427aa1d661ea4e52fa4c752917a7a8b7022eca7d26cf297a4c85830f1314fd2f89a2e16f334649fc4eca0cd4bcd4c512e955085bc8425e6a9889797c657af1)
(br 137
(k 8 15 0x12f231056094e484b34b93f1b0609f4c5086a6a90a928d60a6d0e5b88b136123909828b27d42464fa5f4b8a925ec1246525828b5386f1527b085588de4fa5c235526084689b64c8448692c10dea942925485ea8759c3c304b3509238b84699228c8cc12ae6b1925f046d5e465461eb34396e0b346a14bd0693386954a2ea15388b45c265425eacc13d8c92fa497eae9f4bbf4549664b89b5b816e959889f3e98a5f10e4152eb34987e98a5f304b345c9298a2cd1a22cb39ea9c4fcda4a582b712a1fb4982a5d4227f210c33112e22d4e5b89f12a8b8ccf57af1)
(k 8 12 0x2328da2ef11624f8f1232fd40d0f233048d90322f1b988a8c3c8797a81bc446942648a145e32fd9190f3c4b91e32f6088d925909215ebc40a133d9e460bd9192e638c9198bbf42f4a1928a12f61a24b414e41e4a986c85eb0fada9c7890f3c4cd149669422c63253d5b87892b35e29f8b90346415325819fb050b3c9552465237eb248ca2e40e46f10a9ad94f81854a3492c0e1a08ba36b6858c9232a254c9446c85eb0f43846a0a24492aa5930320a648a18cbf48d90591bc44bd2143490bd4ba11b0311a850a992a42f543c3d4e40466c848e88d90a1b0f3c458a42485e3192468bbf52eb3)))
(br 135
(br 83
(k 7 10 0x8f594474e4a3a5f0d45c5ca267a8b926cf586d6ca1903a789d8e878a431d869217a8f10ee2e4f61dc5c9ed535117a7a9429d0a21e2c9292b9a19528b89c8c214a93c43b90e4fa462610e1de268d2269d5c84ca1432672912a489a75eab310e5c9862927710d3ca144daf448a862623a90d6c284c53cd3c28643130992a642236476b6799cc35eac1)
(br 75
(k 8 14 0x13b5cc64ada9223572f507127f492e446d2a5c85cd25829fd65861398dc45214b59a4cca497261d2c2fd6e3a12d94a5433583492e64e4cd1d27f214b45a68e4e4b92667f352925cc9deafb1364d5195e84dc85ea0f54fc6d292b2f150897a7e531dc78d949f91c2acf12e6b296a7df64fc78a6c5f1dc5ca529f91c389fa4d8ef230713f5192f8fd3ba7cfa4a4b920494972789a4c9234b1129428279945f0be7d4c92c1fa274f12e51a99919bc1a6525c9e28713a5c91921a7d6609b90a52b72522e491a76994a4fb5113a60cd61b13)
(k 8 13 0xf559c78d5d0e1493e98b4593c4c4388c8f1549de267b1721e4b97a84690d3ca6ca49e22acb9a19422e4a0aa61a77898a4a4296c4cc32428dbd4b91ea4d973172925cc9df6c124a8c99a7a9198988d5c8f51493c64acd0deb916266a6e2e2e4f121a789728d43acc10ecd30e4a46dea23aab24af109190c36262b70d12d0a926e42f53884cb34c326e92fb1163c445ca536484ab3c4505530d21b293bc4d82b7)))
(k 8 12 0x44c8d8ab669e2fb0cd3c5f63ecfe3c69e3c482b347899afb47878c4e7e6d13e7891e0be6322c8f27df69708da1b0529eab3c62646cf14342f8ee7f2ce46d1144d0d3bd3c9f7db04464c929ef14d8f11fdf619af10b166bed1e3c478c4e7e16266a3d134b878a6c4d89ba78f5334913fbed8246c770ef2d0cd2e4eefd2ce25491292b9334eef109fc4cb978bec9690d788669432318af14d862cb4f51018da6c7aae5f6c11724b59a13b13222b97e91d292b9202cd2629692d62a4b1378acd3e3d453e470312f8992e2e4978c91391bf45ea0640e3a49492c0d72284bd89bc54f17))))))
(br 95
(br 123
(br 102
(br 146
(k 8 14 0x13a99256a514a9330cb30fd3153e30c9f9897720c9f30d4a252a528494a75665b02de0f2b3fd3240d2b2528d528a52527fa35661c4b7166274a5998da8d3f52652d861e27fccc838c318a7388d14fd4f9ac9894259ade20c9311254ace6e4c4935cc2c4dcf13c86d4c9031b5722f49f9185bc3d03137499428d1730b21e81b0c515fa878b92da7d1211f693c4992a440d87295281fe5a21ec327c8da2a24a959a6c478891e2994a54a1a4788bd3fa25661e2994a44da5626d3e7f90f789e418b379f95b4fa56730b39b93f41d6954652595692cde27f509114dc9dca487bfd527b)
(k 7 11 0x10b28a3f90b4c885254c5a4c4c47ca4cadfe1731398bf4099a2cac5ccc6461414dcdc59830d1261235374905492e2348160d0536b98fc1429345358f61ad0b0c5ac9527b9684cd1449936b90f72309d4c9532d8985c9ac5ca1e12e60ae666264b9a2a6e3f111525b91326c8f89b2ce26b7a08818c149cac419ac2e4958f88589a6d1a41c599523c52b52c4cf6294b32a4b714a549ec4288890b7b89a6d8729))
(br 96
(k 8 14 0x1fe16b328c25d0651adc51485a0881a59e2931425484292e652045495cf14c9ec9a9113c49b94f0d428814348fbc439a360a4dd0d0894fbc58a0d28d4d487a42a294126478a7cb685131869e2c589a6c13f2b3591311b3b0c246cad26085314ee99098c4d21a4a3e4291347d8a9f1668d3d81e282a83292632142a4c4a50ab710a9f20a86a9244d05226fd9893541485908a2a150594a3536ff2564353713345888653c49b9e2414f13d9373c61699988730ca7f8f6276169921a898851edfea99092b20a44de29b0f189a228f9134aeee7b12b41eda4ed0626e6e28e268d94a9426c282a33eadc9327c88926435114da368a13624e1646cc440c9b24d1b29035d151b11528137314fa16a511fa28515334dc7e821ac4ba6e521cc9798a360ab9)
(br 84
(k 8 14 0x24af125288a3490936b112195c2c4866e949058690b789ec4b83f8ef0b599462a30d18af13d84692c7f12188a5a86896c2de28328c47c4bcec851dde27b5290d27452bc537131259d8d628e164f93b4652911b1152ae49d90d14b25486062944ae426959837a941a64ab11417ea4252a7d361544291f465e2282a6c65fa254852b677909f486957536329294d2ce42b48da22721246a0a9b19495fa6911f9491f8c93b90a94f6ff2322e63e83890c7dfe1e27f967192670da58143251472d89bc4899378c81de83218fbfc3fe3224a96bc6264461b4b3d8a1a949aa5b134cc99c7c8894221b3347e9a44c7fc7eb66327c4d52925278cb62658e6eb312d8fc0d3607f28de31348459c642b84294281967592953a5cc9616c3)
(br 78
(k 8 14 0xc9a08b35896c265663f521498f1465470b2622c4fa5987d35bfc28b112969dca51a25b4b0c25892146cae322272d04cbc6272109996840d2d2585149a65e331143969479089398c6616a51250d7114689f8c91920649cc61646449cc5fab9222868fd4d62614a9f25c3c66eb38c878c952125a7ec4499c648689f8cd2cd63c4929425ec843e96628519496b22152598cb492c0e16c316210a85a2281cc586514a510a929314953388a5a25c8510ab3909e249606c34482149352a3444ef64b4f11e28559a06c394857526b3162ff28ea69252428559b0c599622548549cc4618859090f1872596a96322632524af117a5048d1e62224b2381d15729b)
(k 8 13 0x2cc9f1ec3492b4f8f65b87b4ae32ff1264f8f65b84fcaca39ee32a52e44ce32c310a44d314a9722266929b192e57a4ec25d154d2528c9ed4a2f4a6a944646a850858cccd869b14a4a6264450b21529618618a51368589ca421646ced4a215861f49b2948589c364230c26e3e47e4a42e62b97e825ac5899ec9492959a2e10a62accb92942252a428a71ec574c8b74947b52cc63e294bd04a95e068bcc48692581b0e669b119618216cb6753c5cd1e624852d89c2c8598a2629510b98a64bd4d9255c87740c7b25a44e430b52cede2a3)))))
(br 129
(br 96
(br 85
(k 8 11 0x2e462b344853191bd40fa777f9055c85cc7d9a2e5eb41137628995290d41482cc57210f1f45c82a2296a9e98cdd9a25b177ac2c88a82484338e7290cf012034f6688322e94d241b6522949e33cdcaaa0a338da415fab998882d045763e86ca495a9224c33c7e6f2104f19e6e485172f86d19d73317fa3426454a359a24c8d5c89342c53a2e9b2dc4ad06a906b338675ca354a0ce992a44993246b348094e8ba1e9b262ff6288092da4a64a914199ae5eb1d)
(k 8 13 0x5498aa52dd07330cd2e4f59b9fe9310d529722e50d7a90d7f90d4760e6b10749857314a510699adc4dd6e4758a932d92118b0d21aff14a8ec1cd73b10e294b7172a74181cd1a14e7362a945bb343091aff20a4696e7eae5272b05c9314b5ea991727892d4c66e29d3786a95062e44c52d4cbd4a551845de29bb349bbd4505ea82ae5270b0f115d323c56e1e2b766898c850d7f853a64b72da98bfc5063e2dc939bb344c66e083297f89719d728d82839a851729c40a1a19dfe9925245cab94e9bc7e621cd0d8e846ca51d7fadd8a14e7326e4f2e41fe869a50a5cadc14f218697248490a3b497fa65ea48495a628fdec8fd3c7f9732312f0d0428e71f5b87d47c6b4b9210ce399b54e69097cec8fa6f3113395bfe520db0d47d315ca34878732058a4ae5b1d13a475e221d724bd3786c2d4a9b))
(br 102
(br 131
(k 6 9 0x20cb392d951d1334193321d872b14a4c8a92cd1a2849d2a5864748eced466b13a4c8a2c9531073a2c44174fe26287339555144ae4b5139ca51a08754c4419d5329618a9234a31fc388a94e9ce3aab)
(br 89
(k 7 10 0xfe339422dd46691465287f50ca44996e349863c6162f4a10673796e43a94fe1369dadd468914a468676183ba344dcce9b94a744ad0b9b93a7f8ff09d33cdd862568f3fd6e23aa0a5a8f0b78fa2e0865d9b9fc53e4a21d418f90b0fa274fec39b99d56a9)
(br 82
(k 7 10 0xa325a9b11aab099225e30b18613b2535a7611aa9265563c45490a24d3337859dc468851e29985a1c9b8ab07396a6c4dd3f39cae6645c55987374acfe43d3f4dcf1859375253d4c42acfe5192b39cb4518e73f8fadc4dd5653d2b15644657373f8d61325492946aac78a3a46a6e3e23eab12b4c5325a53144bc420cab112c3ac88998cde1667)
(k 8 12 0x28461aa485a8c4052b8e9053165223a5d1527318a505534f92aac27ea8a865226ea1046d263e8baacf245c951465597b2510b55cdd320f233a6c8ba16ab28d7208d55a171703c933255580bb6992aacb90ab2f6ca9985cdcbf3108b9ad462e41b4ce5195cbd4d8fd06b33aa51d05186e6b8b85c9c50e1ac7ec7cce8d0a8a34c5948c53c81b51a4a9cca35c92b4c92923f411014dd25a09b5525755c8c26279274674d8828c362d2426e0a24cc362cdc3c89d19d3626d87255084a67f2b26e9b548c355c42d324a51b1751854cac51c2c8f91f98a6d6e89))))
(br 84
(br 97
(k 7 11 0x1ff332424750b808b39285392e9d86cbc9692d5989d28b2da6c7ca8a5a294b325a5d166675589721b4d05b3face96167514b6173723a2ce4a25337868d626e51c3421dfb1f558f526f0d85cfc9fa6e12594a22a09ae670706b274fe3388899d4a2245b888cb5519b9fc90a22671113389697a689b96e7f222446b24368a870953f8ce979f9334748f95619d4e11a6735d160f2b)
(k 8 14 0x58c149725a4360a7f0ee4b90d3c52d839ac5bc2c559664b92120295923a8d5406735d464a8d10795cb45b92e5190d47c1ae969dc94eef152c74494da8392e5191d4a5410fd8e88da2a244951da8c8ca2c1d562932513342c6b92d4441e229288725cb724a6795d154ab90fe41cb75189b20e9fa3c46a8ea220f291564a5664952924a94a1a6b4154a4752f5114a4bd1759a4621aa525e6f21b684687141537a8ca42ac9d5296691c86ae0a8c1e766b26d4ef515654433a6ca88773891f3d52533aae46524a2a429d082c7e52475e29099c4851d28662c950d13655c166619cd751529692a2775991f2566b0e250549545625355152a6d2eff))
(k 8 12 0x13126225e3ec31239293f8f84ea7f1f98ae4294b930c6194a8f92d6e7e88ea94b930c2e63afd9584ad86752e45caf43896e951721a69aa512a6490d262c95e9654354a61a153610b2dd4b1f27661c1c42e5e216a54c63e8399c26d0b45c2dd371f98a0e7951828d9257146449930b1271d24a494fd98bfc4c91222498a1a958929dca7a1a663a0a745e3a4dca798a6616a512f4ad374d92b7e8a74de163264ac304ba4c38a963a262fd08ecce629b92ae53af1))))
(br 120
(br 135
(br 96
(k 6 8 0x4150d276294c589842a6c3da95f72914a0fea550c746690e2649f252a5518899dc899fc16d72875585293c5b90eb30ce9f4d8fd21c9b09f3aae494a94f71f)
(br 78
(k 6 11 0x16699216a5166334a5558669728925c5593eb3216a52dc7c3e9362cdfe66919619192770d4954a8524a0b38ca52851372561a8447e6a2664226c2ce6ac32e45949da5f5538a9632bd)
(k 8 12 0x47c8f96c7f986294e6850ee428fe5993b83d4490a4a30e0e7913e1f6850f71f528c38391f224619fd666711f23e5b1567f1563d9f62651d2f4745b90e1dc2da1cf73b529254ec4a91210e75292496e2893dc7d720fb399133ed2533a85873f2265c89b5989d97ab930e0e4a52f49447e525265e47e4a6752a8c2a8b929497a3a99259133f427dfe5c89ba5e9f52c644654a3c8a52a67f3b3d852c7c4d63efd0ff4ee32868b389a15360fdadcbc9ad1d3b11d998b94763f63132284ea22699428216332f5ed445c9873f7da5c59a0e14992a94e63ec8fa6d354b91f4742ce9283a3f290a1a94adace93250b4947a4a864a2acb326a9f8fd8cce495073c842d4a4facc50b0c528a4bf47f509ec8ea4a2948fa5462a84e6264a13faae7ecd)))
(br 81
(k 8 12 0x6097242d3b5295b619dc2e4c32949f8ca1a9710d3b8c353d2c16752c66024ec9b13ec589827632b944c9b86d5c2de6256d722dcc5182ab668b34da1a2e4cd1669b808c52ac52a62609669b898cd4145c89b66a5c5c833a6cb982cc44b96e405053393aa50cd20ab93b9492e4cd4fb06671f0c13366a2e47db365e3ec0d3497db34295263fa17139688ec2c8fae4a4a3ecd23e5ea6e664742963a6b0c597a3a9b2624d5724c6264dc36af170b93363e899199d93124a10313969192270b98a948693b9aa4a2f4aba4e62b90a4c5e5a2864acda587b2329f0bf0b25e3da173b17a2dd0b9889d30676b91358f87b9290b8b8734fb3427cd68c95685b0e6707)
(k 8 13 0x25a9da94c311785a3a1269dc2c2acef1d528bd61a7442e2e8e90d21a8ba17311f71d52b043063e47e0a143378590b08952c062e17aab83b3416eb98f85bb34498b78fa5616eb99dc760219a5cc7e0e0a9529733b18647d532b86859986a912659cec30d525b1424fa1a435527b899134d489986a97d866c7c66c5c95c742d8f623e49a7df7137e90d3fd1f13d7f91d434ff47d732b11d5291f41d9a41d1f4adfe2771d435191fe5ecac5b8a560c7d726b095bfe3a2a45cbf63e295073f6321528ca9452ae61a7b23a8690d979fe4c53d0e27e982b98f85cd152f16e5cc762e9b09f8e8cd26ab923b198f88cae4cd8391d7fbee6697)))
(br 126
(br 81
(k 7 10 0x1172dd3f43c8ba1e1134b2a67eab11e4ea6c25e3e8792544c5728a772dc7da5e7ec3112548892a63e3062e26c9fa2efb478c123f3f2228b93f3063e9955b349299a49925263134657a305334fc4baf499c462e1f48caf5118789745c1951260adc4d5830f095ae861a55521f44fa259a0e67b186fb4b955113055bcfe3eb9)
(k 8 12 0x2ae7ec33044dd424fcc1548549333f08d8fa2ec155b348892da48ff44d119181f5571320a88ae4a08f6c39f88986761aacff1869d5987f93f9ba84494f24dd12bd13623aab24a7b9f87f08fa4aab33aa567492471166826aaba4c4c4d692ff11f9aa22b911fa48559494dc7e22cd60c3c26e2643d3f14244d1987a3e9d6190f18687a7f1f0c39f91a4e92b115c92b1e49d2563c93aa12931f7f81f6264da744f92624cfa4451f22e8fa2682a4d1ab90f64d8469729314333959492e63eff6088faa48787330e7e8f0b324c7395839a269f3d937370f68f8a4d2e56ff23e888951e498a257a3048f9f73f49ae59a97))
(br 102
(br 135
(br 148
(k 7 12 0x56c4b8eea10ce26cab60b141fd5b9693a2dd82b3091ab69f8a12a56667a483dcfc619669d88c9425aa93d94528557071662835b48c4eacca0b0536075495523058a8e89fa851a6716624b4f9f9fc2555b9f9cc2354a5997b609dd571f)
(br 144
(k 7 11 0x2248f9f6a51f68f91f92aa42dd663d84da848fa949f8f6a939cdc4fd2d28a96c4459c948f8f59193ec15482267ad1d829195c9f9fd32ab07b4ca4a15df64d44cbd4fb60bfc8fa4a3d4529c489a3e7ab05255487da8c3baad329d)
(k 8 12 0x3052d898a930460ae63f050c15092d7d85ba24792a49fae455972c18fc742f53a96a4613a892a5662ae7f251829b9f62a5373d8c15592328219d3655c7c449329b8f60f69955cb60a0a52dc3baae3e711422860e4b5f68f852aacff62a642b8fe26cab8f840aacff62b063a1ec83966ab05baf47ba198b4515219d56ff92d2496a4a2931f1497ac8c3b96e83c7483cb5255587dccc3cc94c524692db42acfe2a4e69684f9ecf22058222e7122f254ed0e8a183490ab26c7b60a640f69fa19e4558f6a793e4fce6a9054a747992da43da168bcb66e09f8392e7916e0ae7b54a173f13d7a8b71568d26e8ac114326e8a92a757311)))
(k 8 13 0x1f68fa2e9d16e4a5824ca2eab08f942b2a9447ecac188898982ab82cdc8b90144c30d52fb9f9051670111f2cd6e4d9531112b82a22739b889d4489a3f2d23e2960282b048fa0a27695ade033f9491f4ac264a9a5c4c3d553010c354932fb4e92b2851f3ec2a54224df74b7fa5c1dc994e9569484dc14fb42c4ca7460a7e55d32ab28208933d6cc12933f82ca63e132f5113a582a49946cfdf74520248d4b89ca62ea3))
(br 75
(k 7 13 0x1fe5c89d7aaa49f294b714aa3226275ea7facc2ccb99a89d5493e10d41aa54a2770d21af53fcb95b96c5b8b77a9fe5297216f453d4b907fb6a9546fb22613f37435ea2a5fe5c90d1ff7b21b51529ec204a4bfd0a4e94921a48e92812748bae54a9b)
(k 8 14 0x284b6ff0ab1ec8690d27a2e9b94a948fa22b93d41567d899fe5c9294354a172a309e434eea59d862c4c2dbfca55087da94b98889d07b90a65eb4b14a216997a9fe10b4c93ef52950629c9f21a43532f53fca53d8bd8a50ae9f2dc4c4e89986bd490a520af2116e2bca4b6ff4da1414a3e9f686853c85eaff13eb93d8ff2e49d18a9f13aa54d8a3a5a8f9dc89a3aa11365cc449aa5a475354b69215c7b27e42f55584ebd43da948693a52a6c89921415eaab3f84350f133fcb929427642f50b98f8832e61a26c5ba0c8b93e877a8fc47e1a28af5889133d47aaacff1ea8fc3642551ea528872247144d567f8419d573052d87a94b0d14aab2e546a9)))))))
(br 91
(br 102
(br 135
(br 89
(k 8 13 0x1eb392921dc6f16c675c93f4ee722ad1b4dcb905b5c9574988c7ca0a221f6559fe9256d079c9412e45051a48aacf104baae7e658fc748d88d55889788c146c3fcddf61531b2bec18991b2adeb2107f25df64e61626cfb478892a5394dd138d89129e898c2a955cb45c87bbc4b94d8b9858f12728d8d83fa44468fea955c944894a4192e2a44ba248fa4a918e88fa6d860a32a477492e50715b9692da4c4cb18a9a4c951b29)
(k 8 13 0x46c2529ca963660bc51311a4a90e8982a52a4c91b1f5285c87fa494989a3582ab1032f51f25c548fe40d3f8fa95568f062aae6e4489fcdd4a4fc90b05ea3dd3f27eab89a0c5e8b911b1b7a91f4b881cdc94a5aa48ab23d7b5b44c3c52da497b1f52929484265565cbd42e6924f8f14a4b981c7d829b242519472b66345d2e4852d2362ae5a770ab96c5d4a26c631460fe8d559dc1468915c7f3bc84519371760bec589464752d7d92d44452488a52969ccee0e7114a6068d0ee81c755707))
(br 120
(br 143
(k 8 12 0x8d9ef314fcc12364485b60a7c19522819eeb3073908b32af312ae3388e88d98d5c42d04b6c1818489bc282a4a7e0a5b7ba6c52966235824fcb30c14d967033383fd1a7708d264ee294c14dc0ce64cc52a0e59c0c1e459468a52cd22216774ccfcfeab09f3588f1729f89546c5d5647446c5d3619434a2482a347ba368559a5c81966ad90b26cfb2cec62552914a42e0e599a43b92a9912e505f689968a0a16772829f2630310a44ace360ee99149349328d2be7d92e25cfb32a2582a3)
(k 8 14 0x45d051569bbfc529564d8a526e6f030f746dfe1fc3f94355bfc8dbde06b31175293642c296368f12e9b9b885c0c9bc6cff59c045184f8ee8b0575e8c549aac596630b045a94a3378a311a7f558894b88b20c974f9ae4e059c867e8b1213589759c6dfe09ba4a1498966931322ce932d13659ca5ef13126a78afd24fe8da3a8589727298a5aa314f52e5a7f8b91b23721475fefb0fb2acfe4cd27518a352c3c8d28b3ed0a169524d325080a2ca392a350b9d92713f85cc57a2344cd4a51b0c9f11a22d3e1228b61a173f1464fa17179683f846ced162528d55c960707))
(br 125
(k 7 13 0xc641916358c149bfc1567f8f8c122dff3312e1fd16224a541c9722d1e1829309960bd43051a30532529dc548773d53226582a323e47a5c23a773f91e8b55831c7c47cce47d82a322d722950708d47556c12023054d90a3a8ba5c5263a8b7fc9c3b8f52f85e9ea8b47824d1a4748d51d3c8f8b9fe4c4892727711ab32832114a5064222446a6e5650566672829ca4251e5615c44a726d59a5e3f1b)
(br 130
(br 123
(k 6 9 0x9b236b328285cac9486b11e5ca2e23070d64d898a652952427d8259ae4b61729b379412824d222711664dd244fc3891b3ed15664dae52f1f)
(br 147
(k 7 12 0x47d2e6b1dc4f93744889a8cc3949948fa0eff0b61ad2e0ef074586b25d1341d46b90244599490b4c9f4b92f8b942c2a4b99585ca4e7e8d358528b2cc5330b05b27e529827f8f8b29fe0e8d3baac27c8b44a5241c4a51a4de173f085cfd2b3fd3d562173f1169f5c92b41dfe8311205b3ccac4fd03107295532b46aacfe2252b4b83ca7d168f)
(k 8 13 0x2e4ab06b1dd5611e558ab2e4d6fd4bcfc4ba6e262975c8a0a3557330b9858948de3c88d113414a5827313160ae5362e44c8b9988b9a0c2c98a922e6822cd3f4c4c194a3557032221629327c304e6305729ba082e4e6c14fc1dc9b39cdc2e5825996d1a1124cc852913e1e4892e53651d04de2e44fe42a0c2c2a6822cd3f94a355630d410be809732b112b30d69f4bc6c92a3e282ab8192b1374592b81acc60c7e4214d8fc842cc8f0ab8f9dd524ad3347d73410305564bc7d1308b558b64bacd1b298dbfd07)))
(br 85
(br 160
(k 7 10 0x3053f05f9fa9f2b1111ea98c0cda257114ba3c3f9659f8a30fec1a7c4c25cc12cd1346d267a92b3047a8a992ace06ff27e22280a5c4b87751cfc2e4d63bb064e0954bcac85cfcb38d83c973311220ab6554acc234ea7ab06071f)
(k 8 12 0x44d0724a90c0c328b4a06953cc443c8fd1664bbfd260b323c954bcfd278f8254ae11f453a9e6231d05f20c52e7e771119fa2e4e26cb38d9254445763f3181c2c7aa7e4fe3e2cd1f7f88ba4c25e7f1f2cb117e8499ea3bd948fc7449a3e7aca4516be2973f0833fa2c47a5ecb1193885c7cf527245d3fa2c463645d254848bcc439acb111252e8e72981a3447e0689a0e0b6839e4a925683a662247c5263f0341c898599831f8190383ca481c5c44ebe57c89a5765938166ca7f83c451a2570145d1f0f21fe5640d23078e9072cc95a2683cfc12a52a46b21dcb3548a31233114b214cc7e172d))
(k 6 9 0x9b91f2b47c9591e5989b4ac9093e3d527959671b8fc04939ee948f71671f8dc4c9b88b30e5222d1f07))))))
(br 96
(br 135
(br 137
(k 7 11 0xaba0c7d2d1ea295e31d23a55d1d15fa2c7e822849714aa91f64d846d5d168594c341f625d36459a426cee56d6645a347d88545b0e52234a11eaa923e529ea978ed24538ee5e8fb2ae4e0ca8d166750cabd4b8775488b434ff025a5d663ed064d8a745d150a20cab0ee194ab419fc50a9d4a28c214a986a0c46cfe51a848d9fe2cc8b27cca2ba5c25ca98eaadeb21)
(k 8 13 0xc34ec9d8adc14adc85fe61a3ab3121a187bce529a79331e4428af214166e9b2762b6ff908c394a3aa71fe55a1a2ae5a4b459d3d464b60a1d447557432761870d4595620ca125cab0b62795d373715645952508b328eb6a790bd42e4872362e48755a8cee30c4e54ef51462ad0eb95989ca925c91d415e25b28c78972b327c8e8b97ac0d371f23a5985cd051d51830e525c9e35952c30e53054590522282c9c96bd456d471d55c1c5c9064758630e7a22c7120c459062e89e8924e528ab7a859cddfe619fc4589b2795e423d48fab7210a59d8a0ce5eb0d0c3948a578d2452ae546fb))
(br 120
(k 8 12 0x4748ea9c8ec5c26cb3a787bcc51d8bc34518418ee5ea94b993bec5ca5241452cb64f07127519ee0d6971fa8b9f8973dc2f4fd93a2c0d32d52a8d3e2ac4689f25d0ac3107a5a369f85253f2d939eea53fc4c7da2e8e84fd168d9ef314748d9457bca626ff1720b34b9366923481c2d0e1f6559fc2cc9ba294a978990308955889aad1a85a1c81a6c54a164fa944f94a2af3d4c427c779991b40cb74146ae60a236b328a5061a2cca0a8a9f82a6dee1365cc142628d4db1435936438fe3ba95471f)
(br 123
(k 6 11 0x4ac539371f1872923f1b09326e622a52961c349487129e424a446cae1a28a8d4c454d05298fbfc14f3fd1b2b4c446ca61a1ff2b8188d41e220a0a7cd625d0327d3659a363eb9)
(br 129
(k 7 10 0x107137370f515d371f043a426f9b83d537378f9217fa8449d2b2cc8ec1e7e11a8748421d4a8e9eb2d23a1728728deb418f8112f5a0c85feab10b4194e0999268d94c342cca79b8a795c85fe2ac7f9872908d559661124ccc5294dcdc939464c6164dd86a70ab2368298ae63f05)
(k 8 13 0xa744e3f053ec22e4e26c26e3f0539cdc4fe264acfb0a29fd131393841523274763eab2228f91f49df613f110b31ad2e266970d72798c7e0ab923a908a5a5e2625d2712f3112f1f1425ea3f2182bfc89889ace3e2171f44c30c9b3c8599fe27375090b2227ac748ec851323e47e272d0a7c4cff22651c7e8a0fb133fd8b41558b924e8fcf445859c7cc50d6a53d50d3fc4c3f8bd3d5fe2ccc325e3f210931fe9e2f4f5938a52448d1eb218fa8df64dc9f86b4fc4c2f94f2b0b946986173414fbec565294890b27d4a14588a429f7a8890e6a94a58628a7e92e8d5cc7c9594d8f9134ad1f30e5244cfb0932a68a489731fa0bfe0b1b)))))
(br 120
(br 75
(k 8 13 0x3de2e8791b23721414f77fd6c4145c94a9545887c0c7f92a8b41843d16874156643cff15d373724e4c52709b90cedee0d71b4f845c8424e8213f219ea771b7f8a117a2373742ace1e1671b2ac19449c1443a15668b0a5ad8ff476768d9ae7f1312145c8ba3c9086bb393324cbe9f938b1c853346dfe3fcc3294a4a8ea1242bd1173b87bec30e523fe2e13e61cccf78c88b2acb3bec6b93855916359273f43c1ad17271ee1acab22e7f2d89c1c3c85492a5cd05ee9fa361e51b11b5c91d45c5ca7cbea37d85323a28e065f20a5ca3c8ea0617c28291938918ea3e7e95558529fe695051d28a8ec5c52880a271d11b053f5733f0d2529394c53f5ca7cd608551a443487bc4d1a870f70d70546ae5661fe6917246e634112b1d28a8ec5c8e9630f33720ab92ae55e829598c0c3dd1a8286942acd371f)
(br 81
(br 131
(k 6 10 0x49cf714262c3c107312630393a4445d034693e24f498587f43c3f8d68d42c9f45846ced0b7ba9423e958ca1a51e4a828a72765ed3d1f27e62b912785835c9df6c3)
(k 8 12 0x13e837b896bdd8b13048b164efb13e7b83bc4e1e0aba08f7a2a4455a1f1d27255a1eb98fd6c14e6f17c9f89853e174917df642c46d0ba7a6d131225c9632f8b98dbee2e21717085c5e9ea70be4fc4dee4150b0cefb0fb488fb40d574dcb43f50b4a98a90a071b14e3590345d36f78fcc48ea167ba1e4c52d12d85c9c57d4f96a765ebdd0f898a7cb40ca67a489f53e5a0d69f5ec9c2391b3bc3df63ec9b0fb42e5a51e367708d4d88d27cd64b51b3bd6c859f62acfb42e5a42e361ac46a6def318fa943f9134f9314b442e631ba788da174f44dee24ab914b1d2365264a17734d26529dc4e1e295634b44dbdc505314293b4f5413ed3148885cc54a5cc6e3eb3))
(br 82
(k 7 12 0x1130869dc8323e17051194852d85a1c819063fd16953dc1cc6742d0e22d2a20dee8905b2acee254f741885c14f7478859870521c87a37133dd6621c957d9fc23e89a0f493ec839ce4e2cd1f8d8fb41c9dbfd1622683ced2d47dee6b)
(k 8 13 0x551a5454742ac8b89a444151e538ab22e268f9f6ff12a8290347c9392ae4539f6c323a439053dc45c4cfb2147da552246d133ed1f11fa0c344ac74458f71d4954988323e07255c8a70f75088b1ad0b133ed868928a928accb52a495ee2ac8b8287f43c45a46264142ae0a7f24a828871a6928b7f845d148fc144ed0345c95723dd0325a818831ad0a8b61c1c44cf792881942c38287fc84878ff133dc879868e9fe1168d89d9dc6b2abfe4246c45c3e261a46b7bc94618378d7255c83f9745b1b48d9adff054688d2b30b0d63f9a48791b3fa4415435d151a05da0c6cf74888b46cf734bfc46dfe2367f29e1e24b0f7bb0d0ab3))))
(br 84
(br 123
(k 7 9 0x46c8f1228787d2ce3643e1b13113458b38d92520ea7c161ac3041c15124650506935c4d1f4b846a15250d70559bfc4990620d664b925878b3222fd82ae42cc8f4692e41d1312989a4a86c3c4950d81a230546506a5)
(k 8 13 0x2ad2b20a1ff0555a3c7f94b42e6e2c4ff1ff0595a0c8fa6e23d1f242ff5588323c619571f08390bfe0a878a12ad2b08b82a3c5c9ea7f882bfe56839fa2412aab8f858d36563d4ff1ff2b41a5c12a5188d90a0a96aae3e11d55a54b14151e43cff20a5890585921415ff3720a7fcad06a51ea25cab58c559054b5ea870b64bb0e3e2e49da3b0d47c4852d43a3ef587892b249588b9bc8447d21544b22a87f2e94d4a4499622ed054924b512dc15feb308f0a78ea5a2e51da5c3d165048882ba568327146f51471d55c1c46cb9142ff23e56244c321eb98f8a32ac50a0c28c5d559ae2620cab3ec5192b1d122146459f49155c4c47489d05568783ed054982bfc3ed2a14946c460ab9448b9082c7d7247dfe6b26e5c9377fa0c8f4b8878918dc4cc308d82ae443e4a46481cac82a1f1345889a4b418dbfd66fd))
(k 8 13 0x59c15194dc7c48c1d1322644e7621e574d88fa6d8729131539664849f40cb38f84f9672d23264a1e43d0a0c9afc7d2f2189c6c8793b26cc31295646515d0a64c4e424648f91fa2c1489c3d230d21e8c82ccfb1f82ae4539668989743e3e7d8b322e93bec7da7e4492e5989740d364fc9761c7c3ee3e87a7e47d2e12a50992c30be599ee87a3e9132c4e3647c264c90ba5f9f92e47d0f0772825f3e9233f44c4d5643c44bec8f9f6651672509fa3f3148913050658fa268c90f47c8ba1e236599963f457d9130ab25e7e40cca48c7e0a7d0974150f8989743c819124bc163e4e446e3f317da5572fd)))))
(br 123
(br 75
(k 8 13 0x3f5432f2221dcfa3fd1150a633725e10b37879377facc2f65e25e88c6d66152c103c6b31942982bd0548feb38d81c485afc6d37034466f0d23287859dad17071e29f9214c41ed527d7f8b11f478acd0a24243d4b94dd42948590a327ed94669214e8c9429fa334fda4cd5420c1879e321078a42b31f50a7ec657a4662257d3f232a50ee458834fa7e7d13645a1e3f4a94fa7ea10cd2766a3284ecd4e22bf371173f42ace5b1314e2a4ff3b8a7096cd4a925afd466b67716b9bac6ad88d2e4469725baface36434516072d0c15cc14878b396a0b3501c692b982bf42ccb9276b27fc65371f)
(br 83
(k 8 12 0x40d9210a7740e0a6f10d56d132168da2681cc485c1cdef143c14a9f2cc83c3c83a2687bc50a14d4d6324e4b986bc57a1378694b92bc60623731217032cd429d2164353925286a161e23e6526e9891f399fe790ca40ce689206419432909b8fa06b982842943132370d78b04235664dc832066f23eff0eab98283da371f21b0364875314a5c9489892c4d072ce928524a2430d137259bc0de20f31f41c42ace1e0f1274ce39c2c599ac254d21cc9dac9ed42a9)
(br 79
(k 8 11 0x5493aa5147070b6b314a599373fd528310613788a0d4a4850d1371f60a0e2e4cd2744962285a0d670f0d68384dc7c41a948697307548b32371f10b9bc1d9a41c469522ce364dc7d83051662cdfe2144dab3252d3119b90d41d522271b4348590b234b64dcdd82a114a6088929516858c14d852e4b0f0b71b25a4d8bd4b63685cdd664942ce4226e62304b3a4a14a11378ca42bd0c5448772325f26e9fc2d4a28349275672d898831068b1332466e41c2e0ef1)
(k 8 12 0x4351f1525185ea943baa43ba8de31320a1dc86d3c458a921aa581cdc5e9163bc4de29b1520a992c453a102cd2a49491254a751a8288fc35920a98dcdc1533781c944d94a2f53a4b5531378acc858509526b8f89fa2c773c4319161fac93c67e9d142c10869e2773d8774fcd645aa6261ec414f14b67f0b0de87a2e0e3c45499a81a245c881a853a6694f78cc49a9352161e253137888fae60ac14d89b1e2a111f43d42cd09ba8450916c920d0f8688d5c87f1430f78aa56687))))
(br 135
(br 96
(k 8 14 0x4b455c8626166f525f13055d24b94dc7d0e9391f1eb0b030a6e3e3d616870854d8fb42d065710b15d3642c8995d068b10d296fb419392a485334f14d9393c4cd15687599fc10a66bd536598215ea5d10a2a4857a9e5f6679b88b3ee0e9f28e1eb4b11681a1a9b2ce6e41429966ab838bd242f508b239127d09d9a9fa28f35152f52ba849ba364a696a392d3d44d957493facc5e9517ac362622629aac4fc6c2f66a7ea36b311b59a069b8f8bd47c86a14f523f2123e5e8fd4b4ca3a90a7a9e43e97a329ea1fd4aa32222a5599089b9eb6d9c85095c55966549fc89a4b35f6971354857a41454cd5421562ad667f206a309e978f8bd24294a731f1530386827a7213a4f2cd2e42cd486a3e9b23f0b1219b91b274859a8799caa5ea12e7140e0ea7)
(k 8 11 0x20e8fa5c4bacc59a0ea708da9d661368dc7d130b9a396646d2d272a4ab31f9fbed2efd0898a99ba945eacd3e11b42842c4d3ab35392f414a30ab99a7ca78383ccdc45957071fa5087d284b34350b1314226a9095d7afb4bbc40ceab3d4fb1117d90328d570747885936a510e4dc26e6e559fc92c2cceb327288c1d3e1564dc7c286d29fc4ca3896d1cc62a48da3efd9fbec27d56475117dc1c838fd1c48d936858992d25a7f7d8fb2bf1b8facd2ecd))
(br 127
(k 8 12 0x2cc286328984ac65058fa5c64a0a958d632490cdc8da3f054d9665344352e59b24a492146e9a4dea30553c0c9091b237130750eef5a0c85567d8505458fa5c4863ea723efd0a98f89ba97212526d53c0e0ac120e4786b1825ecad4e0c153af63610599cdc99c1c8f45889a148da26bd3f89b921304a6aa656a78192b3ec83c142cd0a5ec4c14ea18e88dbf5578c91d4667a8293729cfb9087e9f650cfe26794bbc4998ab1f63c50545a964e2ae063c4ab089294cefb8d807f3bb0682ab2428d91f41e4f0523a8da2683bc53e2031b1668ecdc8dcad071fa78c4c15321505298d89a87754c6cfd0ef2755c7c2a6362031f9387a9fd1f90bed2ecd)
(k 8 12 0x274829925592f1b1462748cc6d2efd0798da061d49094693c0e8240cfd5081cd57271561414853e733a8a93f4a3508a5284754bc6c90855c864e7ec0e0ac11567d905266ab3ed1e3ed4622c2f51e3baacfb4b93711654a5cc914647d520f32d66aae0642c214a185c1485a662f64e829274cd9a27e910bd55907334fa2c2a52d89895a9e4e4666697226284bd27c979984faac524d64786b37c2c85bee4ea314628c55b34a792c0de307)))))))
(br 123
(br 97
(br 125
(br 96
(br 130
(k 6 10 0xad2a4891130d17656ca41067f569761069b84697c833cd644de82a94f9cc4c52228298a7d12122245454fcdeb247c47cfead2ee526515a0fdb8c7c7aa3f410f244897a3f4546c453eb9)
(k 8 15 0x2730d25e27846d0abb0f54ec3e832128220e921fe731512227cb7428854555a4e4b75289b274a515e4d93a5287f5c96f3913a26d0abb2b4a34d09f7a90d085a4c564e46d151ea42d7c7f0a55090a46dea9f9888687f4ea6e8dd7e421fd0f10798a6e9f8890d21f2144487bd65e632167e8a91424b95c859cc9c8f554a764226f411125492141ce44f8feb92822e53a2cc78aa52e2e3370897a973413c53e21ea93f543498a9d4329e21fa972429f3c9154441eb374fa1f214484bc3cbb1129fa4af48fa4e8794743e2621e43e22632da899dc5192226d6e2a55f0352826c7fb69730f44c0fe5b9372f87d24938915bc7c878b997a86214a123433906655bc468a2a454c3caf03e90b0fa4a06b7292889fe2b29))
(br 81
(br 79
(k 8 12 0x2a4bd5243c5524e8f15e9c4950c61f4a6b912220a7d315521dc629f57a232534a82f505299f4955ca5c2e5393291a2f4de2e45cd163e1c4a93b878c64a923e50e5aa6a2240ae57ea517247d6e3c58a28e97a4eafa15352be126b64e9155cc7cc647c774391b2928fae60a891725b844de289629354e4a28a2d05159cd7c88a5b471ea42a9b2f318a9274b94390d0c52a6b71b1234be922a4fd9fae60a3c4691e27910ba3a4697ae57a5f)
(k 8 12 0xbb17a9115a7f21e5d88fb24fe5f0fd64afc51d2f272a541d1587897a5c5f5d8bd1425ecbd0f16e4bc7d2217d0f2268793149e0ebf0be41d7ea1236f529a2733141c8da7315afc7d926305f5285292b39488952264a944509eca55683692f4b9bc435292a67e5f5d854c344e507429532910d6290af1649dc5489d2a4be26d721730d20f2916f151294a9155cce5220e2899bc2e65e4bc955b8856285ca1d525f5d93912b292a4b95688ac1c25682989312fc6c4569e9f83b8bf3f94915a3a47391053892a1fcd6254ee12ab723478b1478a1aa92fcbd9303))
(br 91
(k 8 13 0x11510a568854aaec81a448a97640d226528e334c615f41af8951124aabc4492acd23e91a68af14a970a1324be85244959489325c3da542556d818af2a53e5f09cb352eb32491315e9509cdb6063f53e5f12eb332c6c285764e49489f9caed0a22641abd03488939ea89ca4325eb3954c34899079392d8d8a140c43cb68e27c878584fcb4ad1394b95ea511381859906a521689a3234b165a91a68a4a7c41d49429426340e5e0832454b2d05b62a8554d2415a52d36270394bc422b410f5a3a1f2f111ae9118aca44f92287cb44a94a24e2a25a94da48d7ace552b9)
(br 86
(k 7 13 0x2223c606510ea5993e13651111419ec9f40d0e9d1152884ecfd0322a7f3d89b9ccf11067f59aa4a2895143450fda2c1d1528903152489dcf61434be43190f13bca44192b39529210c51fd0a4e922a283fa1491ac8a154cdc9ba46839455665e830a93f4f60af298dc4d66af)
(br 126
(k 8 12 0x2bc4199243d1f49e92a116212e49ce56625c9f5d96344c2f693451ed5e811660e23baa7190954b885254be9f5d82fa7c772cca08de495483d8ee910ee3256713059b249f4297c3b9529557c6c29a851769515f452790f598bb21e97accbf15257d6617c975da14a1318b6a149ca3298c7cb6a624be8b493a90747c5f15264c4c5793e9fd150e28b49123195ea742f53a82846a7c25f4982aa449a748aaf4ceb9)
(br 131
(k 8 13 0x13927c272c542abc29672cd0e24f89f2be729d09f4e8a118aaf27d0abb13a22a96a1d5207154d452e18a9718a42abe720878aaa4af648855d9b458d035090354812b039caa52e2a49ba72c55784d5193191a62a5c4faec9b92a4190d4658aaf21a9489f3993720de2a942896aa429632436063363e9723e5851996a7ce29110e58d3a4d44ac652e5793944488bd55227cb302ed426323478aa6924d10e21cc646454cdc5497b494f97c2ecc6548a65fa548c8af94a0d0a2744b552871ea3c57a4d52d54897a5a5f5da7c4d6324dc5ca1e5a294a994a5ce30f)
(k 8 11 0xa50759ca1e64acc879928aaa43f8b3488772325f2c4488eab39c8910c54a4bda7c857617ab387a5c2a6060a9529224ace4ee2bf0f0e63f926c959abc599317a8a90be59a2af53a8af2ecc9a682faec2faa4c982887bc52112e90a1f195ea7c0b1438fecd092438fea915262abe72087a1a32cd2329d1ea4391529652a9879450a9949fc438fe2947f668875492f57ce42f450c858a3f8bd4e9529f0972f95e18a4be425f4faec152b39b9494657a464b6a2aa994c3d0b11)))))))
(br 141
(br 89
(br 100
(k 6 9 0x7a89322e264dcfe2dc62a068f9c52e2448d53aa4549223d418d19309194167b370f62a4be31c4d0a27c1d6268b152455459ba4d5aaf)
(br 75
(k 7 11 0x1374642431997890c64eb391728f83fa428a97a8523e88b066e1e30d10b192bf130853f65a82c7c4163e888f13150b372da7c3350a4158253d3723282c7ec62334f1034b50b3725b1f9c87541460af52d1822050a38c7d369126a0634297b353d52d8989a871204b99ed4e3e47c88ca47ace4428429235f414e32da789aa0ac10bda3a166f0f)
(k 8 11 0x4a4fead27c2bd16911254d55e22c854d57b0f1222ae8544c55d2d42cdd3e1fc9f1298cabd5a4a50515aaf226a7a6ebd8796c9c816d0aa725282add22082bc4fea9568889ea42a748f9eaa91821cd52b709d2a4f6a787885232b8b34c111942919669827510a2e51160c153e8d085578b71373f49baa4f6af4890509d24632465fa0f69154abd5a0c68507898d1942b34215f2077b896d12c14f8a907354c9460a7c0c654a14e64d4fd0bea93d8852b516af054a14e63fd2f3da9e1ea1)))
(br 77
(k 8 12 0x29481c8c2b4bb5cc1418d76a115a5d8c63b8bb968869fd7a1bc569fcafc942b4de3fcdc4a55b1381bc43e4c1a788994ec112da7a6ef9319170f1ea17648a1f2d0bd8798b11222416070da787aa07392069143e6e46425b4f57e06bb12d3d4c645c3e2620a58e069143e3e970c15c82e47ab06862e63f053c882b051a44c42b3491a2aa910a2bb0542434bd157a0a9a3057b13050aa52d2f50a284bd60cdde29f)
(br 83
(k 8 16 0x15753c53d9287c4c569924bd6c3d61e2bcf5648889e33908ca2297ada86bb0af922a3578a0a6a98c548aaa63e2a5eac90b6cd5398388fca454a0e2858335898c119a789829cc1e870fa998c15e85244c12a60a24a62a6357788f50c54bc64f19c8899eb5f078a0b5b86cbc122af8692f57d42ab9ea6f5d9dc20e7cc3d193c505428f19898a334b71f28c95282a145287316cea2a50ac15087908578c34c5182a15e8a121b058885098b232270f0a94290d28583377a8c111554c64565821fb7154c1454b24a0a727c90560c3e3e9f078ce48fb24b6054c56824de9a47d3194b262703)
(br 59
(k 7 10 0x56e3297142146a525e3228cfd2a4c182a7c8c8c182ab448a3e1bd1f9c9764dc4b5599bbc4609193f4c542a5c9c844c94954895a6f578668f1578c5304fd4b92ca39354b6b61ea7cd6e46bb4fc1c46547131af8af8caed2e2bc60a7c9bab454a32bb50894ab4a39194a55aa50a1a38a1a62ad242bbafc95e313)
(k 8 13 0x51b24789fc87850a148924d92af11f4b61e5d8a2a2a7ec7c9898a8acb592970c5789761f24c652f1568afa8c2a52651abcb0a62315214294151a5d9303096bf52e3c55a3f4152a126ec54293d4a55aaf6484295aa53e61e8b1922247913a7898a85085628a950a2cc63d47aa845696cea9f15e43c4b8f58786f56abd1657d4f22ca325a262ad7892d4c593138191f105a292482a8c7c92d9ac4d3e43c5e9ea50a1e19248d4e3e63097284f6284912543d9474dd0a2452a9731abc489124291a1f2bb5085ea74c12a4a3378f132442a84919b875414bd9187d224b6a6e850f547d1a509d49b854912714de83050de3049150af61e1ea8f92d4492d4298c9b91f54e83050c5428fabd4ba7ca707)))))
(br 133
(br 130
(k 7 12 0x3d50a64a1ea9334669942460e329194c4a98aab44f95932b0441e322dca3908a960c34518a92ee0e2b448947078a85dcc5fa495033d481cc582b90a72fe9a50e424c4526631515a173314dd5b4f95164c9e0ef1)
(br 94
(k 7 10 0x7ad0c6092256a1e53892a1a16c739bb053ea122624f390a553967190af8ca4313568a349d0d60856946314f24b53550a1c51922af29a9aa5a9ba7e0ef121e27e0e2927ca74b97e8455721e53a7891942a7d46bf)
(br 67
(k 8 12 0x19428dea9d125609fab913e5989d2a4918395a166a92752d4557241c57a228386c64838c1419224655a4bd1141e1a1529f244093714fb0460aba8aab66ea10f55c8f92cc8aab427deac19bc3c22d6e10fa1be51556857ab5662bc59a074f12fb2a2a60cde1a2ec98966465317c9438aab449ca313f578ab062604f923658c859a7c9196a1a8514d8c92786a5ac526e919073515a27c48ab66e22cde41c560ef1)
(k 8 13 0x83aec58ce49ba7c0df3f4bcff539215b8ff579444552db89769c90720ebb2b52611556dc453a0f3937816c83ac9142b47d89c542d906c51669b8c189841ccc9183a153e244d2152853145b95ea50a55ba0c62aec28cee8196e167194855ead28bc44e9524ce0e275fa5b9461f8b9334a90710e25d88a753ebf02ceae850ff5b95aa18c97e11557ab42a49186adc83bf5922730d4548aab4c126a27e2b0778856a842fd5e1fe9f50841a84acabd67250c192bd61e48c578b9abc65151578ca2af12628ca2a43e4ab7041c8dea2cc488b69f15e4fc8c4188359c3e4ac10bf92a621f22ce1e5fc95317fbf4488f55c86f2fc6099a48a7c4950da8a728aabe6e23335455e307b885bc8490d24548a920e98a75fa1eaa95bafc1dd13aba0644d5e6088a9222bd4b1915f135b83153f57122af83bc69a75))))
(br 137
(br 93
(k 8 13 0x83ca42e52983927316222e5fa9726262a0e316222629d3fcb97e87e9bc3f41ae4ac15ca7cff46915334fd27e57a7426d820f633be5faff15e7fca543231fa15e4fbf5021fa6f1fa9f5c8b74944b9f283a2b4f0b748abe5249422c8d25ca19e95798bf5ff1915e4f9214b69a29e2455f4d949217f8b915f298384fc8d5309e5793e9d2e44f642ff7eb249194e4853122b293792322b295792d4a4315224a53156d356e4c4469363ba2b296088a98b3122b2913f8a87162cb60e2dcc50af5688d609471234d5b9d43ba062dd5f290c5a6a523e4c14c4c5af92d18aaf91820d52afa3a1e4af11faa18f9304fd28b079a848d5a2758343908525194e9730713583a46fd96853cfc8b0be9f0c53caf44e972788f162a1a879282dd172514217a579434745c1e530f)
(br 100
(k 8 12 0x3c49d16643cf6a922a3d845aa566af129a595e1e2949ed462fc598ff4a62aa90568da838aabd161fe78aa4a30a95fa962a491868a97f8ad21491789ec428f19f8834f8788ca8357890aa5fe12a42a8c3c50aa95fa2e9ab713a4b5e23d410a7aafcaf94cb51510a2be6a8aa7494a5a8abc4f70729a919278aa5a284b350e6a2bca3147152a41f29f4ed2cd618c27a915793347c54d352eff27e4b92d4d4a354d5e4fd3553a74f611549ea6af09fc85350fb2d2f83ea857e9d2e4456462151590bfd16fd)
(br 135
(k 8 15 0x4ed0c2866a2851a10f29ab84d5667f9fc3a97a9f21e86c11662848caf5fe5c8454f3413e5194ebf4439193f57a41e5222b250fa465294b429caf4ecd48549543070a74e9fefd14ec1318ad22a9aa52c11e25e84893a5491a5bace53250a17f87cc7c43a853a5ebf6967b123454f92f45797ab3568b31525f966b722aa392894a744b9372752942cb44a65aa908ca049d9a854a14b328653152668a8a2d2652252a192bc60e54c7c9529d17ab91f25495e275425997aff7ea2c2cc5121cbd5684396d1f10ef51f278af49088d22a5ba865357608b32524a64659aa4b722aa3166167493d44ea84c611a50a74b91430d3c50e5e81a50ea1142b394b064a3e43e50a1f3455097a9d2e44d475509195ebfdfa9b)
(br 163
(k 8 11 0x1fa5bd2c43a528d0a92753e579471905797a9f518af0bd4f95e55cfec112957ade96f1246789233c4bf519372fed60fd4e9e33f3fc5084924632495e2af1e294a227eafe967b0a956907152a124a88a342a53a5cbf6461733f17a5ca6e9f26e1471594abc908977ebfe322428aabc8195eb71463b9422dca357c944f9251232957c1de23f507152b72ae276227a94241c7893aa35ea7c7893a54a2a2a4f55b89d7e9d57e8b18227e464a4ff8c8a31425e93a5cbf57e9b)
(k 8 14 0x11b23054cdd82a10f92e5fa5b8b76694654afc3f53a9b972262fd7fc64f10c13f4a39185c9fefd28e3212d57d3525246a31278a92392b05e26b107789191e3071e2a33f4be41c78add0618cbd09307152b72628698a1c4795ea8c5cbf57e8b0b97e96e48c92bc5829b0c14d9155485c93ec12a44d88762a921314ebf5f29492127492a2b2954a86461fa9ba527fabc8895e50a741bcaf949721433f646a6945297faa6323fc9983b8be8b26e6e41d3428d3e2a49ec655f231372922a3fd4d8c943456463fc6f20ca193f50d164dc8e4a24a83a844dd4babacc2ce8b4394dc5e2ad)))))
(br 129
(k 7 11 0x11f25c24af12fe0e8b18a5b8f63597e0c997c343f85ba34f148a7325598911291933954ab459ade3f4b1e20c52fa5cc912f92bc4514ee314be18a54abcd72383aec4bc788f197c969e5f878922c11420ceff435e2ad9b85ba4448d4282ab63e9b)
(br 145
(br 131
(k 8 12 0x3d45fd142be8a7719a27d3a2bc7713a2358266a7e8a4bc93a8aaf1453a9355152d8297a9f789ac1ac8337841a04f1578fd2a4549fa755f8b91c43c4e26b20d3e3f45364ef115e78d155a8792d4d4a6a6aad04fa0d0a3b95e5ece44e5fa524b94685697a9f389393e58b45272f5ada2c4b9455384ebd5455785f21e970a1a29e2af45850e93450c5a2abcee1eab918a1c4f2509492e51b450712f862d14ee11b4535bc53ebb)
(k 8 14 0x1531120a8790544430572305ff434fa6c2a5421e25caec7ea7ca8976ff828bb2d2a2a7e221769f3fe1ea7066a34a9888ad25278a44fd8288b26e1eb30ea8a8fd22aa34f819d3a51a6c8b87afc5393e50d5e1760a2af2f67321245fe518428a32f54a62ce49ba52cd888bf20a5eae45f8599365d9d466977055081d47badacc3dafc458f743578bf137435ebfdfb190bf2869b8a89b43ca1a6305608bf17e8d172878b94f97e9b04fafece4a54243d6643caf27c879463dafe86a913966952c588bd4272a9568a913e8d6085155e549dc569929cacdfa17a5160a9f5189111a8c931515397e89154ab4519457eb24f62869f2b443d4e2cd1ac10b925d6653bf4274a95688d2a58227264a9c2a5829f7e9ac274a95698214e9d7e9ee963fca2a727712eb31523fcb960a7d371f))
(k 8 12 0x56a2c4455e7b1822b4518ff7eb24f60a586973190c10b960d2d3e2a454972c156c142a6be3f696c935c7cad84bc78b26b6973b84365e972bd06232af35850abc4e6b6970a1979714153e415373d55e8318a26ea49f4a1ac9ea41c3d1707286879927e84fb356e1075493a415469f1fa83b24d63f48cc1c579074355283286295070f12921a94aa4f1839fac93d887a3286adc2e632fd0274cd98dc53e494f587c44789526692515278ca519a382f53b5912d54bd61f0745afc2b63e7884fb057223e4fcdc27d830513ebf8892912e5fa7428e627c91f4bae4f18c84452f1917305146bf13e5697af18683d6723c64a0cd8cca4b917a9d88a94446322e63ef90a114286ade4a4dd1f4fb061e9b)))))))
(br 93
(br 137
(br 91
(br 120
(k 7 11 0x4386d48cfc28aad04fc5d8a91a6a5c9d869244afa1c5413256a1c2849383a467e2443a92a934f84c9234d7fcc456943535073a87cd0d0715b4d328872445e8ad1955e8b8a9154c54341d2b2922a2454d6282fc6c48c1d2b2d0ff4fe76819261533b45ca3a66422a41b51641a64539362f8ca2bcde0d2c541a469a4ec93106af40d0f25)
(k 8 14 0x22a60becc91927d8f9454de27d3c509f664abc83c3c8a982668fb4b4691434129b533e52254e9e324a13eca6d4d5e4961e65153193475783d9268ca5b2ba78a993e5f2423c9321f6524a46b32a5c4585f4fc6494a622a7294c4befb14e3589f40cbec9af83d4f645a9c9b87c6c5354b4893129b418a8488fb4d9088890b3124eaf2534f7d8a391b9dc85254a61f0d0cd928cd4c6ae455222bea10932be9a8323697908469064bcad317e89da6c8387898c8498d151509910a9590890a0d521ec8348d342767d4b82152e7d95bf592ff))
(br 79
(br 126
(k 8 12 0x91a5a4b4657d942990b33148d28646f90c591b248b8fb1661f45f98a8532155310a14c9f4a6966918c8911223ea659353232508628fa5f649f625cb31193a97a77050c64ea25a9719457b249898aa14c97ea71b0c9234ee25c9512eb357849a34c9489191944cafc0eb538c8a3aa6af4ca5c5792641d0ac93ea748c8ce52487264f628450a64bd8d92548c265423154902cc648d42a657f31abbfc9192d8b891cc4ca1173b9268d9287d8a8bf23451a5d2ab9)
(k 8 14 0x28454bc442afc2fe2a78be44b4c54357e42d4248de25f0852751a788f133acc19ac5508a3bfd7e789ec4697e18b2378a8c25d8a1357cc3c90a1e22aa1abc64ea2cc973c425d0b1932492be57a3ec87a9c579423edea9697d331b0bf9391a54862d143dc95270b92dc64a295711b454c8c5274f72366817e4bb35321eca33ca041ecb651a74b99690d07d5f91a4ba764311172466363148d2fe8a18b3114325788f12fe162e42fca19e4e26291b452322a64a96bc64707222455254c6ae117a4c9511263572d8b93fc4852555dfe5c9d6821c483a22c510a3b8f6bf2849081de8a7fd264a2e6228d91893c551111a2153626e2b3113a8dc85f628723081a1a373507b54936a18f512e3c97b358dc8408d5cc8c3dbfe9221cbda0c961e0b995c55311526287722e9b46c95e2c1))
(br 127
(k 8 12 0x1666990c64598f70f3c43389b1bc930b3469e28711649afeae15f19152f143c11aa1458cd9588c952789a4af59afcf69917e4b8f1438a091b5708d92bc5262fc9924a8d3db04459263d8c95984c6a67ca64c91f28d1e22ce1e649ed4e242c518af113294929132f99ac3c5792654d7b194bc6c1f285468f90f699508929ec2cc378f6a19abe541878a99533d9273d0bd24d2f2b14249cc632106379492aea107da3abcf6990973daae98a4d7e21c5099c9da7a7b10b2b03ea2c972cd0a8a87d0f69162c8592fd)
(br 73
(k 7 11 0xad15aa911a9719213183c2de246cfd4b97c3c55a1f2b97e8afbf52e6f08aa0ea97899222c78992b385864acd438babc20686444c14d85cc1c2b972c1468fd14683cec588fd1f2c141ca34e8a35cd342869d3c642519fa99859311e2f92cc42c44abb04fd0fa5ca8e2ebf)
(br 67
(k 7 12 0x78c1cc11e2ad0b98c992445f641c539672578a6442d298c8fd7d8fd6492541de25f1158c9e21469d2e462c6440df2f1928c91f2214bd0a37c9debeb7a74968eeb97e9bc48d923c50b13256c8c2b5e264accc1a18c918292bc4f625c3f646c90c591a16f183abca19fa4a60e4542e51a7898b25046d152d2a4f1598f162c1c7cbf47c8a2be53a455413e5724552578d0e470f)
(k 8 14 0x1233ed1641a64c91365187e8b351a0d32bf0bd2c50b8a8f17c85f88195ef17c88d3e450a86af1433168a4c4a136afc8ba8e4624251afe169992a36274b91258cbe4648bf2bd3a5cc2c8c9f21f4af2f457a653a17f2545457a6573237e9bc88a0e7e8cd53866a9e1e3341827ea64fa6695c66a057e4a4f12742f5924c8bd266a6264515353bb253afd1323253a1669978aa47e8f15eb155e1e2cd096a1a995084ebf5924b5e2af19a608998689978afe167b))))))
(br 125
(br 92
(k 8 13 0xfd82ac4af236f50a35f8fd1234cabc4792e60bd4df170889154e52d7aa3c598e6af4c860abcf537c2c8894649d2d7e836c44fd468a33f5621473f222819437aa3c7eabe462b4fd06d398fd17c6d41a3c39907072cc889eaa3858858c626e069515e2649b81a234528a12299669117ec165e871152554625c5f7e8a312a82bf4b63f44d9fb453055e3051520a8abf425cfa4e8f23f448d36c146d162244448d4148c1c5053993a8ca08eac17aa7c3f63612a8293f54e2b311fb2b20e7ec9e162a68f17ea3272fd12d7eacc5194f7ea5c829ea13f5f273671ea98d862ac18b883a5498c1438883995fa25cb323d1a4dd165e93)
(br 122
(k 8 13 0x996088d2c63627e5153f47c44a2c1d0f2321e57898a551e21c54a4cb109da289d90a3622106992a69360c5c11e17d3b23888a310ab32be2ce1e1524c5928528ea9a65225197e362cc59a445182f8e291a2c8e0e24432a144e5318da569397c41d0f436827160a7c24cda489316089cc8d2d107969c48aa5a83b0828e9307292456631110e12d48ec2a997c834cce53a1264f932c10834c817d3e99106873052249d473986c2c8aa0e1532f95f152b84d9c43692e952062da93a997e3624e7d1923e90e4d9c451a06a997c2f91757a1e83868304b654cda9304892e8ea9c0c858c18b8c12565fa9a0d1eb7)
(br 102
(k 7 11 0x1191fab125e8d9197ea64479320e29723d631709957c2c3c519839fa58897d14f14ca1c3c6328d9174bc479b41c65f458888551498c1485c5582059a2f499795e811668ca2e8f2324cc6dfa9312a8185f498456a68311595aa68ba4c2d2a2cbe228ac0d1e4b5e2b7)
(k 8 14 0x97a4c46d0a60a7c1d4ae78adc2fc9f42a64378f15b9110ea42a0b0397a0c8b8a313e85a5e99305024788ab06524e8c178d245b8b72f93e5fa5420cde2f481add1e4f85ea072f24c47adc3b8e24aa7d2e27c7108f5ba0d822dc8da1a9f12f9490742d2f86af49193f97a164ad6e46d3f2d25e4356f032fc9c4ba0e8a98224c8512a99126c110d4190d81adcda25e4556f290c197c364220d4946dfa0b781a544356e8348891a6460a7cb71234bd8216f1720f230fd59cbd334912646c525672f2928387e9f533234f84f9f55325f035b97c3f5262072f0978ba5f535ba0e8aaf))))
(br 149
(br 92
(k 8 13 0x49532f124a83a2b2315a4c9830513260a0e456870f21e82992fd06f2fdfa125589bd1e24a32a0afd45c5f88f37c2d32286516468f2cc48d1e59bf487c1d0e43c5b0b69941c9390598bf53f2d0f14797e495057f883b24f110b4c95a60c14979fe26ca92351f2343c0c246792c491a361e8290f8d887a74cd4a49194342e1f394c88591e87a1c91a1e9f8381e61e9f60bd45993e20a5b479073057e2fc41d7e2b5e2711f28395a45cbf415828d22a3060a3057e9ba2856a0cb31829f1193891a56a5d2222ebf1174b90b45d7f2d08f7ca4a2632f8ac641f48f8a8ff598b38c837cbd0b98c15fa93)
(br 127
(k 8 13 0x334f12dc86a0ac103351b2309966afea2545e32524a46d9230462c9646305257891b2dcf1252c182d14648834c8bd4788caf47aa653e4656e3e49192325d66bd192f58b91932491d4450a06f154882adc4bacc4655a4156e8349a445b94e2a5825991941482a32ad0929b54d8c836c943dd360ab7418f1136628835bc14348fa21482aca8349c652e13654c1454b144297a29e5ead1362a54e46b064624682b057f2112e7ca4a4e45fbe42454ec1a985e9ea8f1053ecbcad850aa6a32591847af4f52a2a988ca14c5416b617c63285532f17a7ac6cad87aa34a15497f2559c3c8299241441506c9062d4d2e23264b15f29891904f92f534cc142a8fac959d250a19c7b17e609f2732329881a633177ca0c496325143d93f4982acc152c54f93d515924cc8d4248c25d6623e47175e82ccf9b2c6454d6698c1526fd)
(br 122
(k 7 10 0x152b726445e369711e23c9f6089f83c8c4e4a9868a9d2e2a8d8479b44793e9183b242de5214e17d06b7868c120e8694564a829118286a37214f92d246cd30464a8294a44106915b9834547c14a1a2e18a4db046284f9cd1b079190720f435b91713941ade1a8d84fb0460adea70f)
(br 102
(k 8 14 0x42cb722a8394e20a831e282b04829e3074388cca56f3f232829e21062fc1519247072468dbf52e5b85b91a652329d1422870328532f153cbc8b897c1d17788fd0b141a1c469fa930b64b906b7828bd21c41adc4bd53ab841d4dfa938c85e9f52d0bd78883d14fd46a1e468f12e12f1b3f63246c53d4ca2aa65b0be97828609fb530f98ba0a28492a360f4591882a4a9920ac124a8587d4b6470778a7c515293c5322164962e9322a2660a9f6089f838694648ba32a12648ca4dfabf0a73188d3f52f25cbf29cf623d0748c5888da49f22f5e3432cd0e22e5ece4b694ef92868b860a6c92b1646a9d24839823c5662ccc1a9d653e20e7c91a7346c22a7347d4c9492da9a0d6f0f)
(k 7 11 0x20e87105869054648cc367eb710d5b84367eb7539bc648bd216c93790e20d032a65092f2d2a719283055ba3c53a0e2f8bd24d824ba7c43899126ad304de465055b8872dc934782dd42255271914929e8a7e94547c1481926f19786f25e5b2367e9828d07e9d4bea1182f14f9573f57e9b)))))
(br 131
(br 145
(k 8 12 0x5c896a65ea8f2fcaf1295157e21ea72060aa99415623f57a8f2fd9a2a478848bc592c52c2fd1624cb34326362a652f525e56cf97e98b45579eca28831e2a72cd9a26292a8b035c8bd3d47a8c95c9dc669eab311b03479050ee59d1459b340b346d1692f587862d14b911e830b959a5c9da8af11fa62a4e7ab255e871467e848cb4adcd64e1433114217d2796a450f2365cbf59a4e49cae4b49439cc6dea50d5b1ea78a65390af49cb9318b93889d334b946d2413446a14bd668a1578750d221cee8d5cbe68a9f)
(k 8 13 0x12eaf10f45adc3d6be2e4a192559b34234792ce1ef5a3a7c11abf1e2879d85ca5cc908392bc65e25c8312e4ed068f21ac924a27725a299af15bc0c2e45c9b459a451e2cc48a4d5e27c27ca7431ea578913f57293097ae4f14393e284c957ace961dc464f143cfc3c59a27e59a1d732f08ca0a78895969a4935c92d415ea8f25a4e9724661a414932dd22415faaf4187a99a7b24c27e4efd13e4b5057aa8d7f0b))
(br 95
(k 8 13 0x2e4ff262938af90c2d230a9153492e6464850b498858ff29e473148532f519a336162430b868a354cb102668a8f4a6867b11e24f4950d3a50d729f0a39384ca74a1ae6470b7ac444e9274c572214c54f417d0b317fbf43e446b06861834323d3624c4cbe46688f4d9728d28a5cac62e49c53d1f3b7f89b0a34dbe42e4d23344dbd4b9468b97c9bc669453d4b3579ec478319366d2cd1a0ae31d15f24c48b22a7ea1f672b6b33dbfc7e9455784cd15ea1b4fd23d7222c670a8c5cb32ba3c599edfeb11fa58422e69a489d4cd159a2743c933457a830623451fb31286f55c90f262514f52cd4210f2cd1b494650b577fa7e464b4af152f508f2cd5e22a2cd6196a65ea66a7436a425195f0d1473a87b9d9234cbfc8689f24d0d51891947474ec1b62a60d3d1e22a7ebe44c9b43793e1d526c1a1ae61725)
(br 89
(k 8 13 0x56c8329c8892f22b0ba7ae482a167e85ca4c5389143eb69f8db344884895217d0a99978a112f23d57ada14bd7e92f858af13e53a84bd14e2f52f4f8dbfc2f84c942829931b5789f20a9310597c0c416630b5c9037fc342468f04cc6cf191a7d1a10b2350848cfd4fa84f157885a0c264c1438fd246c14f90b1faa2c8d1e8d5c846c5d0304794542a353f23236235730b6684694f50c6c46de30313e3d8a9479454e427c87ab88d47c5c46942a9adc8dff2512d8b8971ff0513e7fb24469fe4d4f64f446ce45cd0d3f0f8d892a3705324968a113e43a364b0f858c125223cff46c9443d822a4274b987a364a23446a7446ae62215e7b0c96289946a7e364e446a7225c8d9893111b3942c6c4bb05ff5b2525c846ae4834784893a99284c911ab94f84ca84c957d0e46f5)
(br 83
(k 8 13 0x45c9395e2f5fe8790f8690543deb5316e1ea6f43e2ea3046a3d7222a88a0a6713e46c5d9a1e25cc151113f17988468637cc5c314a950a7c82942bd7f8871326345c5098a9f237270cd3f54227e233106318ac95786346d253f54213f3911e2654262cbd7aff8c8af27cff222a106491b1b7fcc44c636c57ac8c062a64b74463243dea63a987ab24788f56498c87a8e2e1e287a8c789823d9193c56e4e4fd3d5928385892bc6074f0b9222cd4688db34b9878af3342dd9b292e60a15f1740cb7788b90f6af097a44af3689128aaf2e5830517257bc50f8683684cc8d5e911373113191a164fae454d6e0de992dc6d10f8d9e27b8584fc44b49fb2791b363343)
(br 77
(k 8 12 0x11722ea32329302dd0649be488cc6330b07fc95e3030992328290378adcde42c85c1424e2ef1216b947822e17194148b8b916e47cc616f11e30f1312372550a7e2a42c6697227e371916e2dcde22f2547bc45ca1b0f7c88d92f94c948325e27d9a46ae48ba5e1262356f0392bc41730b9290b27deb0f6088f2bc21e1e7c88f2be2e2927ca34a14fd151925e21d172e51e24450bf48d88d5cb053f3102ba655e1bc712e51e2843c942c14fbd64743)
(k 8 12 0xc920c106c182c0c4fc8c5b8f660a3220c8c9e287c5487b0458a8b2392abc12960c6e0a40de28784fc50a2cf6991453dac48da8a9f9184388393c8e32cd04bd271578a1e8290b2060e246c5d26f12170f1063791a2927905b21a353e4148d58c8e4a42c858ee499bc7c8cd21e798aac632b90b78a8998590b455922164985b5ba5485a0c24b03419ec5c90345d06c18288d84fc2e4ac124b15878a90e68d0f64f88aa64a9508730f6a964836aa4cd46a545169214939c3c6d28d1a649c43c99246ae421e7e1bd168ba0e46f5)))))))))
(br 125
(k 8 12 0x45d0b0a985a2c8598283acc669ea5e8cd2a4c1529ec3d4cd13354ae454c4d1659adc7e824d3a54c1c1c526c1528a4c5485c1c8aa324aadc2551efd66845d0b52b04fd18240d16b709d839fa29482a2a7560a4d732b0a3889fa4845993a5cc44fd858a928d1325af512d599e2cd0a944d1622d46b95bc3c292853158211588a8cc12541128cd354727528fd13a788fd87a8c3c5829b1822334d13a429531151a96262647905f4c9490a32fa660e9d20e4cd2188aa499a1e9089d51b05ea12651493888bd24dfa9d20e4ce227eaa499a62469330eb3122a4c60b2b49b0448e2a3f65a9888bcb48ba233117a7ac8ec228f2d1ea499075ec9c5ec8cde5154d5049fa8b171457ec8e3ea35ca7c09936a9b155c9520b72fca4a922a28e4c61642e771551ae43d87f49abe0e24c89917a2abc2929d8aae5fac9)
(br 133
(br 81
(k 7 11 0x9d434f126caf22ab90695cadc4e9825489d2330d428a0a32852be2a4ed2d78a9492911495eb0f0854553a788bd528f1454549e28ac4c37c9d7217a4cc54c112d4ca74a924e8aae5ea9f08ac1dea3c41326d96c547892d4c62b073f572c9)
(k 8 13 0x25622a98ae59ab7111304fd2dd063f46096e838b8fd2dd1619b1112388bd4478ae4e9727fc961e484a9334b71fe5c93a66bf47f905455e25c8a140d4a2e56ec1958f5173111fe5cbf41113cadd7278b343fc9192599cc513509132673188850e4a526470f19a4150b337ab053e9b08aa0ab97e8465254c666b73f59a4952145d0519a5c9fa24acd2e66771608a517252a3c5297307172fd115508f14d8850fa757f878a64f9528a528325455055cb043c45cc15820feb95b8ff2e5facd9587eae4af64a4c4d91113252c1c4fbf6263f5fe7a83ba64789ec529e2b71fa1172b5bbfc92a5a6492587bd55227c22a78cacfa88c4c3a93e87bfc3f87fc961ef560890af43fe42990f53dc3c8a8f5968ff7eb255e17a49cac2de567f1fefd2224dcff92c3d9ab3))
(br 129
(k 7 12 0x1369d2a4cd19a8f13b072ae29642c10aba6d832319a246995480ce909f2a5234c69b20a3aa4d82ff1365c9fe3fc86a4a3fe43411367f973056088fa4b4111b0566adc1eb2d0e3154985ca8c7a890a62ff1f4b989a2d6ec9)
(br 89
(br 149
(k 8 12 0x22ec12941ed52274a983822e933ea75fa4356e2dc9313e4996e9b60c4c78850d45215490f069a6c856e2927cd1521082c84faa97e8f91ec43d0ab7087986929f085a0a0a78a4c909057ea1e8d60bfc7f8414d3494653e45d26545195e8a12a424a7e0e21f5921e8ad24f91057fa2e93608a4a327ca7c509263e57aff7e94917af920a41487d045ebe68a25b15466a68f23246a928f8615eca44168a87bfd6ecd)
(k 7 11 0x3f61e649ec0fd92a7d373106d24b0f3d8fd0fd399ec87885889827ea6d3ecd21e6484ea2aa326d3e3248aa8ccd304a93dbd443d36458a9334f60f64da7d8208fa0a7d2bcf645b25faff0c12328566840878c650acd0f152a8cf63f4c14d8b728c5ba2c304a91b47fa584650a9f13ef1519ee8e19a60a044da7c495e294adc5b916304a9132af1253f5528b3dbfe1e0ff3d55278a2c579470708b7fbf59313))
(k 8 13 0x2dc5b0b95ba2c7b27641d253f5323f57a17a9da527b21a789ea1a5728b5bc3c47cc5528f143cfa5c88692578a94789f4b9b58c529a5e9f4868fa1f57ab945a7c259163d95e3c44fc54fd22a7ea2d72c90fd1faff2dd1652c758b82b98c8b04c95cc6c13f4319161ec949f24c91a636089aa6431af5faff182252ff3c4c645ade1e3148b9727fbf43fcf649b0452d412e582b7958b73f45b8b73cae4f1222454b97eaa4788e23c4f6408ce3c449a34f22924cbfc8122ef142b053e9b)))))))
(br 97
(br 127
(br 96
(br 130
(k 8 14 0x41d250bb2b63687a067ac4d311f7211438da1e90c0440d15a09e229caf909270fe57c6d2124ef14f88da9d430fe50d4f418792140c8d91378a7c928a7a1899d06270f0af97945938ab2bcb726e6701b4a24284b31034ccd6a1967699288d91b13733a8c953580887cdc80acc46e031f12e5bcac97bec87a0228b2795a9e4249d1b2371f237251f76315e538af29cd2ad1428f89729e072b1363f83da564dc0d4f0f107509361428553aee82a905dda64a5860643d274d60255c8fc5447d1afd1fb039885dc4c8fc548393325e3f1b43c46a4e11f0f2454e2352e21e8d256755bc0e82b921e29d764dd07297133ed5e2370121e559173721e1438d9de029b11545a365dc1cb3c4eae2ba20345598b725e571b8f84994f372ae26ca72eea2a5c4c5054b48c7c2a52e538972aa26e968d5bcae0729)
(br 102
(k 8 15 0x9f1014795547d4e2031b59a5c548a9a4a524552124e81923299ba844f92e235274051e49d4e206a722a90bd47aa0693cac57a064b94e1531d11b9aa7cef1312e2a49f3b87729e4f1fa08a92662851f46c8447c0c47c7f4787f539033bc9e6eab0ab1fa5da852e157430c62acfe5dcad1e2dc8da56975985ed5543244852565ea3c8992795a5c4787f4e922ab089319522a642256632ae9294a854f0f12e1fa177494de6b0f4748ec9d1e4d55323b27538525fb354a60e142a5112468b35bca62608da287752ca60243cbb0ab878ab4f8509a577490af3195739095c3d03338a15dca64af1127579278f87c90fa4a72a523e5150fa49d63a21ea912e5993747be43d459abe6f3916e9391f49cfe49e1e49d77498a8a12dc524bd9788f9eaab9c949a6a5e42fb)
(br 137
(k 8 13 0x136970f645a16af22b0315e5389b4b8af0a23a97a977ec8c25e3e15277578af25c4b8bb25c7f4cdeab98a854a7c2353ea12bc5d92e1dd5f237e84b94f4181aac4b97623a3d4f2971eab78dbec5e8a10f2bd2b8a11f650aacce2cd5e1769b5b895a5f511eb4112f7a97b352af29176509667dd245e9562f5427d9e52e206ab1122a50aa11258197a156670b631aa54229642d24bda19e54f0f09595a4aca5a67012b69b292ae81c754a2bc50be43ccc426d7625ebba483b966af136bbabca68a176971762153e1767d284b34bd5c99a6e94af44bd37549377ca52af1164cd3e1fcaf568fd50e1e4ccabcc577498a90f142752474d2ac2861e43e06a71424ce064f88d5d8b387adc16f4d16cd62254e13e5b2acee2048559abe4af1)
(k 8 13 0x10a8aa0246c55c3dea9b0ab3b96e3f52f1f21e8ea2a454fd8f89cc0d1b43dea43c7ac6e02a711d87880d14f58d86724e54a5c4f8c6b78abec456064e61e46cbb42c770b6a7256839ade221f1d7d9153f41dd27a0a92a13ec8da2af1a68a4a8487bec85a1e9cbc429e4629e1e789f6795e895a2a839f6f194cbc4ae062f4af0bb4d96697095aa542a7918b3206a711f4ba3453c9c29d1f4de0653c52c7e36775592516f2b4dc3c842c952b50a9c29d424b89746ace1e4dd271272a66eaf1279c88f9d552a488f9eaab2f4f29708d46ebe5269a94addf721))))
(br 126
(br 87
(k 8 14 0x1490b155ce49c8f6c92464147ba1a9c7890b64a0a414c953acca49232cd5248cb3648abc8df2bf0a1916bf2cc9789a4a9deae27abf939762ed4e48cb328659a9e37191f217f49157392375f64825d2a53ce646157498284ad5c25e7b1b8cc7c5f8aba0892a3f49828c924ebf05fd264ef18583baac53632cd2a6a0a6b058d93349c8c8812c4a925672cd26a4e5195ecbc58cd64587749d5624e6b20d77672330591c1c2cc91a66f9326820ab35d054d8c89f859a9e87251568294351e1f351e2177193269a2eca9166ad292c982cbc55e0e56cbb4b93f53c8ed219c45a37072dc5d88b2ee4697a9947106b725c5967e51e0632566a79e93346cab156495e246e33470f978a3291abe2a5571d166485e22ce0a42c8b91ab455a4a2ac8b82897246913a86b42c8b42b24ef13)
(br 93
(k 8 12 0x9199c87adc8dc6491a368c92381a9c47a4e23282a462c4cd7ca3cce4c4f95b878a0b031f2bd1f2a10a191aa54e48d190d25cc1432542819f44ea4d2f2b1425e8f90ab5097cce0ce1429d19d074f12314262a7d0a0a23aa0aa13397d2e25d0f414418d6c9106788592a60a931370303ad3d2e41827d2e5f8da856e2327ca84a90675097a9f067a390f29af1a7c0d4f132322c59226749828f11064bc152632491c642ad6213e6722e26f914d9799a27c9d22e264ad3382d254246c9cc8c9ca3282c9c5095641a9c55a7c4650a10250b34b133895232b14ea5d7b07)
(br 102
(k 8 12 0x82ac4a4a32a1286838ee28483a56bd33aac0ee955582ad2b47916675086707b3b8ce8b54afc2b8ee1425497a5f3e4ce0bd8d99c508852857a8b83a7c2cd224156243d2a16641c144a916bf54adc3c4ab3e6560b60c769524cea113992a3295af61e2331f8d9130f208589a56a133d24878a4cae0aa9256f981a9c8d882a7291ccd1b8382449f8cc6e3e1427b46d2305724d1f2f636459569f89824e8da9d8a59a4c8c89099e92a1266a5a371f11b5991e2328f232a133af65697)
(br 84
(k 8 15 0x4642dc9795c1443d665f8b32fe3225c2ce36324bf458bf26cb387a162641462a5c4cd16bf83d5c5153583a260d3699290f46c21eb35b84161e675392f2b0a746cce1dd161d5052dc3aa0a674bc4c8d91646d2b4152f07a090b46c8d92f2b1161d52f139085f94453c3c8397e8b20e598b35bc6c4e98a14e7b1365f9414f4938999cea1ed2a978ca8410553cfc29e1eb310f47433c154297958338ee5ba2c19ca74e8672dd1629e7e59c3c4e8c5338c54fa5e2626695a5c8c899c4de25f92b1433382a2e0f4920a2dd6648cb35f82fd66b71e287a0a599059189ec169aa70b348549829210cf4962a5e5606b16c7b454b33a8c9a682ce574182a9c4990f3d91643c2ba2d66b7090b14ce3da5e27030fe16f1548e0611d3a9ecb74b853c9c53c0c8c8f6974e905091a6a7a2574d18b3d4bc66371f)
(k 7 12 0xb30a140ccf13227070bd338bd83a3c4acf9207319382f88b7ca84bd263033385ca668b83afc97a428997e2563199d4215598c9c3fae57a2aa6725f250cf132fe06a7256206a71728794227a90a9e062e5215ecac95a37073c8b932429d4264898c0cbd5ccae0a284b32669b2072b1425ec8c414bd8d9162f5569f8985cccc99864973334fc4c3148f232855e8670ea9d50cad7e97)))))
(br 102
(br 91
(br 130
(k 7 12 0x1039288aac692792d280880a567dcbd4d9089f43d2b1254ce267dda6821169f2670113f90cac95c3e928911f3ed2b90825e371f48c644b8af44881a9d22206579248f89181c9487a568552ca44b9065248da968fd04ba52449a068fd04e249d1b23f634047aa072ba6943206b347e4aa9)
(k 8 13 0x2731517e225e32513d4e50b1924a46ec2456962fc7921f1942d04254a957c74b4a929c857becf190a2a0b3aba151f8c83ed531b45426f574995e12aaf9c90b191e21f74154a928c8fb9cc76e27522a585490fb5851fa0aa63a2bc506371f14a858c852c648c9f7153d47aa3f419c89521e7d88b5faa47d8857897ea50b347e7297319154852515e8f90a92c6429cb3879e224caf7dce4a35f17693921578572ec930918dc7d2e4cd27243035f890922809eb1b14a273214aabdf610a81a4422681a3669929019c88509f34abe32a578d3455e362ccaf24b038790322481a445995e4069281a95e22066710354a2d7f29))
(br 131
(k 8 13 0x82aa50b1231915e5dbec236523d48d9c857854a5c8d7a88d47853a350b298293f5344b93e5dcd425d0a12e775e8ab272978fa46320979ac6457ce5f71b1f68f92912319508bb495013e5291231924624633395e8929b4949458e976516024912355a327dce55e2329cc7c232ab9caf4e24a50509713ebb48c650b2726624e99897aba9493a9d0a1772517655425cbbabd35231907b4b91655cce23d77295088f29c9a91b21632970834064e428e28b26abb5e86b42cbb12962d155ef1)
(k 8 11 0x2aeaf246bb4cd15116295565da572717629d2719e570f0bb3c9e22ac93aee9223433b1653031393b88c9f2772cd3e18b132331f0bd47e32fb10f62a724d5f247c938cacd2e43d0511f4692343d8b293e46294212e918fc654e414f10f15e880bee3e235eb3928681a5680853c15ea0b348c163f29141558f5879e21573549df6f913e8097614d80a5c5289759d5c1f5014bc7d221c4f925cb32bd5787c651f1b)))
(br 120
(br 91
(k 8 14 0x11b3ec236c5899f685133898797da36a11368dc0c4690b3ecfe49d3352d16455050d67d9d52642c41c7b5686b64a1f4319287a36b3236fb42897296859f70f09789c6d422fc8dacca69668d9171381aa45489898b133ed5a234a92b44db16064950707597bec24c7b8d8933c87b20c8d1d4cf1350aec8588aa5f0b9ba0e4dc3a90b3d29a94cbcb38a53ba6f217d8830ee9112544922a112253435c9512c510627cf25084197522ad0ee4194b35a94a58a13ec7d922c93b8c935a1626af)
(br 131
(k 7 11 0xbd1425ec9c2f53f331f69997a9713e4b9192334d4a542454c54d5195eaec49cd65d8a6c65f6456163ee8aaf1164fc9f5d862a84791c48c98a854b9251298a89faa4c592a44534ab2ce4a9498b4557c4c8d916538ada4f2b18a3890b331559a97b1b4b9573152346d5e122c515ea9145525428d5dc1444e8a257450a14590a6d93850a74284f69705eae53a54a2e66bf)
(k 8 12 0x11354a6cfb2cc770484b3a3c4ceeaf166958797d90f244c9091325674f2240fa9ea6319316ae9f89a5c43cf24ac959231381a9c5eaae819014ac5ebee5e17a57c060a24ca117293c0c2866681afc40d4e40c3e46d33a867a29e0abb1165da0623685236c59e88dd0e0a5fabe4a8f0fb2cd0a499425e8754144dc8dc4d427dc555255d2717a429e49390a50925819772f4151e21e8daa490a2631492c8d530318a54891aa656122c58997abb5391b42c90c6480a4ab324a8090559882a947b53d0c14e79414f60a27985cdc3e4a593897a43659bbec0d767338832ce6e2447f42c244f6a93b891d0cc553c4d5ead)))
(br 93
(k 8 12 0x9594f898f57da5c272512a67e919f2a72022c53a928bd216728f1572853a5781e57a57c8c95be54ead2264bd397d89ca3c2728528952a79f842ce5f2b710f46c0eb2354c9443d2356c854e20a43d2354a9c43e728f21e4860ab795843d0553ab40bf2164a0ab789c0c494ce4b88dd4d6e4848197b2f1053d6375b5387d2841530353ab44c63225e949f53182898a544fa1592535452064fda4464c93a92fa6d4d42b78987aa4e1ea854bc6c9389cbd636b77d90b44c42d3358a2642b2424627190abcd63616e54d2667050429533f82bee0f15)
(k 7 12 0x49cc526f0b10547a271b10b9b890a844eb263e284c989ab4123053263e43c22d22c989adc4154e5f864d3523454414eeb321e2468acbc3cd351b8289523592a75684bc144ba84c9045c4d927714d8288d64929414495619bc541ce5664d3542a710b22e1e4ad3709122e9b2f44cb16488b4ac95c6e0ab30979594d454b345afd6ea9))))))
(br 135
(br 96
(k 8 13 0xbb10315cce2ad76cd10337a3ea32260f2bd51851cb4524f15ecbcce2f51f17a570ea559fc2ac5742cba2ac85af4f2679b8a110631a14292a347906bd9385ea3ea383a7c4a4bd97a861fd521e4cd858fd83847c0c5091241a7e4eaf1363f9064787ac4ca30f544952cd19a518fea510b5f318a52847f0b959a7c8319a8f3a841a849b02ba15364f11a44a8e52b710625f292ae9225a8e89fa3bf45dcbe260fd5091e484f5419d44688f3a8757aaac979fabd3c865454f528eab1568f92932a3420729b690393a943e9fa1f4814daf5464ad2727296d4c96d1c505594e63e2a5ea7512f939fabd07988a4e41d11549fa2bcf59caad9a97)
(br 93
(k 8 13 0x889fa93888972a323d0e3c48f4a4509364e52a479456f1522219a96a55138da4e4450e21a78a1d295bbe44a8bd4a4fa5b91e3890d4a50a3d425af97a9c494a16361724289fcbc4a50b47819eaa31624a52a25295215f22562ab79c847a744a50b1912942b1494ade2246c11ebd349732d29e4bea6af1452e65e47a745793b157ea5c1b494cad6e0c6951354a8bd4297d3e0bea30f59a9627104ea0d7a25652854b8a1a8cb9254ad252514f22e65a7107acd4fa19a54cfc791732d38832c35294297c3895a83438bd4fd0310e2f4e246a149aa5a93a3a0e32d7aac47e8f1244789e66a3d4fd5881e4e2bd21a8710e4aca50b59093a86f95251996a722932b2333f9ab342f50625935214a610a2f66a71256fd2fcbd1f07)
(br 102
(k 8 12 0x274575e95615262d150f110ce14254d14f143bf42ae223f64e28a42e6f11166fd43abc7893f9c9391ea711195ea16363e479236293474e956a908dd1caf1913743956c588862a84789564ad1f399e4a38ab8fcfc8fabc8fc6dfa971378ea6a28c5092d2db194292d2933526a96c657a81a3c8e8859c8559c4859692d46e6a4e4f146e3297a389ad4c2333f4d6b29ca540f2bd4783c93a57a3ceb498fc1c2cd0e4b4792bd1e444f509698df2570ea31c7e3614b032bde2b7)
(br 120
(k 7 11 0x19c5fa744fa8c3f66a9740c5f91e21c8f5191b26afd4baf4438b1d2503338bf20e40cfa874e88751851cbc4ebf51b4ba145b97e46cfd4b842c9d1d4a5462fc216728d8a12f5fa971355092920f355e9274a51b42a8e8e571fa2dd2f23afd818b308756cdc8a9f3272dd5e7f12f093c5692fd5088abf57a4bd3f2cd5f0b)
(k 8 11 0x167514b572b722a568b95bce413a7b4b96e13a51a5cb73fc441c479254a32c52e5f92d4e45fca63f070b73141ccad94aa45498a57d6f398f92724ea31f2b716e9f9672f26e5bc44feaf0ce4396e2f4ab1355eae51b11955935254bd5ccfd2e2924392f3549e2a4e49513b492065eae4a0a8e9a95c9cc7e0e0ab5f99c4555622b454e91f2cc88c55728709cc5572b7042a7692818ab9682fa7c39afc9aa1e3f0711f3c9720e31f18a4acb55618b1125a88a6b1f8d91f2853a97548599fc839668da3a88883d26a71f42d5efd)))))
(br 131
(br 126
(k 8 13 0x2b6a3dec499cc4c44b6b273a3c645153156448b350539c7c2e66212f49ae6320beb1a7cc92e4988cd9cc2e3ea30a15f90513ebf549822fcb72b627e925cd144d51e5f8c14fbc5464e491d14f14bc9c5193e254b94b882a7e5a8fc6c25ec951947126a3d3c8ecbca48952e49d9cc7d2e5644ece44ed245699a9522a4aae51e2e4a93242a49da4c757f0312e1e24e97297978a49dc9ca9297cac4bc959ca924557303478a12f4852925cc9c4d52a82c6d3ebb25a9aa3a1e3356493f8c9414644bd3b392f9234bca292f335e3274188dd64a912755aa73923647ea7194a91d0b1a7e5a9cc7c8ca3b2f13aa289313a428eb0b78c9e92af)
(br 129
(k 8 14 0x23e57aa4bb01d8c63d8f29754810b292b5526b5785693a54a1d772f15e47c4b8cf2b54afc23e8f95847d263a23d76cd17e4e9824451511f1d668670b1498872fe3e97548c11929b92aa9314b7578b712aaf25e5c92a8f5d9b4a290a8f84e61a8ea5a2ee8a712e65e0e29711ebb23e4a4d6af4a88f66a44038d1447ce64f1d095aaa922fe7e3063f29af8a90f196a52c511b8fadc8fa38a2a731f1acad324314852faec9c9450bb42ce6220df298edee5e5245f9c43351e5fa345faa45d95e5fb1646a3)
(k 8 12 0x93a7c5792e11e43c2caa54cfc0bf3f51ac4516569390b13ea99fc144f92e579762ecaf4894747ca4c9c54a1642e0b3f5185565af93d496838c9e3e27cad12f2b498b95d8a2c7e53058db0451d525195e4fd762ec912629c8bba4a8c4e51d57cdc48cae8f91d4e55e245461425e8e2a4a3caf5dd164e23ea31f29f93928c2c7194a8e2918fa5c272f547c38aee8a232bd1194ac7d224e42f67f1923e7a9195ebe5468f176af8db345fa3608524e7e872364fe32cd24ebf4b92724c0a541c9e5e915793f122a2cbc9693f4b632cd5d9292472d16791d8c4c57a13ea52165a9ac6c23caf4895a10b492bd922143b9264297a7117ab94fc9d46f1)))
(br 91
(br 147
(k 8 13 0x4351b1f24b8f947824a1a9129a9ca948d9494de72f90a69f2799c9228f5795303172519765791b146b9368a6a0ab946d2efd085ce44e54a4b95f4d9b857a2457a9457be457a3e36cd0fe23e0645446cfea55491509f44b144fa06244eea519285518f90ea454ba316724a50a514cd0a34291362a469a891062455a246720928314691a68831ad0aa5578fd17e4fd346f15e50849afe065908ad250d40e8e23e72854bbc48aa1a8da824065e216724b5032844b8fea5214c628ccd063449493ec549ba3627de23e61a852725ca969a3c47e890d34fd8ad243291e5c95e4bc7c7891f033a857a444f1ac81c8432a2a2454aa39490143425ca3202af44903949944051294a3c81ae60ac1)
(br 143
(k 7 11 0x9f13e96a5ccd03abf52ec122a7eabc4899225d3e25d521dc8aa7d5e2cc5caa4829669f25c245013b93eaf1054fa8d821dc3ba4495880d4c80922b34ae9a4ae0a9708980aa6af66c6c22a7f25c4e62ab95488f10151c6d9a172fd17291122a3242519fa97609214a444a8b414e4a0a7224248a72959495ca48c94dc4051345a08c19487ed35159c9944e5224568a7ea3d5f03)
(k 8 14 0x8291d44546b97e91d23286a3a5d852c651d57d2de2535052aa9c921808c114480a32695d8a5304bb94a0b2d12b202c1334bb82c443f8a24ae0a3a93966bd6360875992ea90a9294cecd252474eac1080c6d0da6889314f130652a30b918a42bc546548789e4a92259a122890952f90d47d355e3d495c1490a3a486727560a4c8da5a668b940480c450d121af9110959c9928594d644a60313b4817cca47abccd28a294ad89bc69a15a52bc4cd989fc2f89c99450bc50d0968f4b87541432a148f60aee072f)))
(br 95
(k 7 12 0x1530132440e02cd2026489f59cce4ba064049f3241c6aa80af64ef10a981c440b95493a679783267f47518870c943cbd5e4ac5c9e29f23a475734b0b949c0c4793a202a3125731f4b88f1e257a1c5099c3254657c8c2359a549921423a99d3a28caf27419d3aa9a2972284a32a43aa2a9d789b48e8a4a849d0ea1c53aa9a29720ea7f10a9378a5e4efd)
(br 147
(k 8 12 0x103334334b181c04454fe40d22950da25d22254fe1fd1e244c51fca912b393ba1464a023e63615594a55019c89cbe44e90a44d8a8929a42a72a5789392730166a8c9094578a2a40c89a72f17c939041a26493e4d659cf951bc54aad0aa505524bccd46ef623c42a0a529dc3a95646e0a9f3f89ba02456261fc7782c6d2244d05334414cd8092f899148d91b8299b370bb89a1b4da29294e44fd2456c4c2aa170151840d13a0a0a50ca50d080dde86ab90b04275064a90140d1e106a1254ee254a13362a1dc9d272a4a028f226a4a7280d143ba031b36878d9ccd292a12545d9dc78a0c9ca144e5194aa02a4a9e254b13352fada3d2e4043c5453c9235912ea922a455e2a2d2582fd)
(k 6 9 0x4866f1b42c609460ef018db34122c12b66e0ab9ca8c9bab58b03097d253981864a8c8f9fa365849cc0c9c949406c3632b68990380d150e23c47c0c80c6d2efd)))))))
(br 126
(br 92
(br 74
(k 7 10 0x10310e4bcfc45cb781c744396e459570f0a33d8af23ebd91840d9a9b11fa38998ea5ea35b91f2065195e575599c0f70b2165b1713caf51116e9313a224c243cb73cc7d469f24e49e4649c36c5e2a27d2e24caf40e0ebb)
(k 8 14 0x5ecbd2315e55946235771713e5dcc45e93b1111a6693a2ec46a5ccd2752645c7b578a32ec1f50f5199b1f0f6af2a88f12393a0e8b0f2975ecd42de3e878bb8b90b2e301216f193893c8e3a4fcaf306224445dc9c5589f51c7e6227cab274559768d2f447d0f978bb8ba46990978b88ba5e0e91c7481a261469f8fcc45799a4e8ab27c519570f60c468a2ec4997aa31323cabc438875797a1770725d269d9a994449564988195f5510baa955323049723a4fa8c87a2f1110e5b93155c0c4c8bb55abc8e93e5da4cfa2bcb122e2be169916285a1c9f1278ba4d3a11711651c2d2336a64891514c46a48c51a472745c51d1eaa9d5ec5411aab338559f44654933a35522358223e889265ea8c25e62c14f8af6485d22e938af24e0e27d2e7d0ce8392e60a357705))
(br 102
(k 8 12 0x51a4c24e5e40d0f5b85d95f538b8bd24ce22ed2a166b72f6028f08925e5e28444c2e4e3048ea262e0ea62a2444a556e43d012843c8938ca557a1d495a1e851762ee9e2bd12954cbc44997a8895e4763e46867508c52823da170f4748d0e648c733a8879cd0333a54f249ca3c3c4392b012069f92b4d61e5251f40e4e67051e1e671ce3e4cd0f888b70d66781895579d5521368d15f0b0558e93522b272072b339075dd9493a0eb69194c5499583f9764590333d4e2a5d0bb2bcae47d0333c8d32ab)
(k 8 13 0x28cbb4c9922eca34f897a5d2640c44c3c93a1e1fc8ba3aa449d3e51e1ea310393a2ebb5590f22ebb324649764ba4c47e8e28d12ab09351d164c54745d465d87523e9945d2e9f7890319c8b2ec4592e1524ccbc42a06675da7422e2a98845d1d5245d2f51d2e4bd76f143c4c1830f5589d304ae10f55b056e1e2b74b8bb3c49d18ac108f2769281c562e2929d081cbde2959890f21ec121e17a60adc5ea5e5e8bbc42f68e8ba76269b0bd8b91d1928525493a2f0147812f64a03458b8a35164e6f12f48e8a8724d3a1ec25cc993a3a9309393c2c3797a1665d9bd322cd0e49d1d49c5de25151d10f0f28a4563b171038ec1c60912918c940562192a319e1612b41524649015253b458ec9d56af)))
(br 96
(br 135
(k 8 14 0x5dbd49b0ca3a8b34289b2a4b9435ea7b0a32bc2c26cb312ebb3185722e86ff07f98cce3fd2e18e2e26d0b45d46a513612744572bb2ccea5247f84090ac542d272fbd433a6c22ceab94c8a1aec97acca38ba7c226997a8ff25f133e87aa06755c8ff1fe25e267d07f478752252ecd5990d3d4cd252a50f63f9163e91544ae5463fc8f266f126696ae442de24a489478f55c82152e632bcbc47973114dadc5b87f1de2e4091d4b68e45d474d91751cb714628d6f1f07f8b96e54d4733a6e2251c4465693a5a2868b40e3a590fe33c7e0eab)
(br 129
(k 6 10 0x5dc9d072021bd771720283a5e4748ec562e9306f1f34d9382e5464551ebb8b84c51566972505eabb4760eab19a5c893a4ca307597a4f338e91f09b28caa2e52f2f49e02b7)
(br 120
(k 7 10 0x28f1316f1515e51862cb577171265181cd1e939591322b3328d3f2711d9990d17238c764e1272b0a31fc9357c7449aee2f4324e476665d84f862ccd6e8b0c54faee264ac296671d0fe578b749cc54bc0462aed2627c4fb148094b49d3ea551cbc0a199aac9994a0ea7f5ca4e5628c99bfcb94f88aa4ccd22aff2bd7707)
(k 8 13 0x2dd2f0995dc5c4995e116b799976ff16e5d8b7519262eca32dc8e97680a4e8a146b720242d175da4d724151d2167cd348ec1d5612699c74458a4a65762032f49c85ff2704599e663f9464b84fccca308b99bfd6e126b7242af0b94451e1c4498933fae686bb1262953ea38b89328d2b21628d5642c99a3c3ea8d26bb1ea528a4ccca35ca7c2eca37c81fd5649947490a5499c47a91749ae63a1ff491c451a9451926b94fd0e4e2dc9f2acb329657822c7338c749f93a4c4f9561c526bb16e5995604ed243e8eab9a5c75262be935d9fc1cd2b559263fc525270b5d8f529449ae53f330ab1173ea4d762e4a54fa8e0f15))))
(br 120
(br 131
(k 7 11 0x10f1fc672664ec49c9cfe2ae1e9d1274fa1e9704297b274fa8c4548aa8d276488f8bb97a1cab87abc5d8af2ee8a1165dc5666ff17a47d0f9a828d32bb969332664b532bb28e978739d8ab9ac3e32cd12d8190f40d9a57885cac9f43d164cc3f92f2b15ec949897a2f030ff99a8a935d84cc5ea3f63988bd24e4e9f13e55926bb049a74af49d318ab2546b9)
(k 8 12 0x25caf40c85a1e318ff3344bae6662670b1fe261fe068b0fe45826e423fc055e14b1d17252c052e9310e19c8736917206877c849cd52ebb147274af0de42c9d4a0aebd13aa5878a69ec3da64bd3384ba4d760f6af04ecd46f9389d255355162eb96492743c25b27329172652a3e47b25c7c92f275eae44751349e5a4645ec9d3aa54fa8c81a1e2071d43d9a49c33c3c8b93145572c95188ea1e9b2a49991d818a12648549a5c6684c90a5eccd030754c90a934ba2c474c94a90a11dbaa5a955c85e9124c99d9a2f444c0c4293233842af53f2d52a8e5e13e33a9427e267fa061725290a9f93a5c80b369ab7))
(br 102
(k 8 13 0xc617327378f7012ec2e64e3e4b9275769309d102b980af440e5628d031ff218e9193e56d4ac8c9f2ff0da989f303057a5dff215d831a06f90877c8634baec318f6a387a647f82648945516ff4be6629aab156225727f8b93fe5ea6a2c40572a39391d5344b6031f0fe80c5c809315ccbe062e4338feab28c5c8f22ccb996cbe1eb7133958b78e9761f2bb8b93f4748baee4217280a1cb7062d15f254e2a51603178192d5144ea650b12e5ca167b18a45e865ca1c28d72b70f98b91527e7328cb3a392d22a795baae1f110739f8318e68b998a4acc734cd2716e444f955c0e562dcaf28c5151651c9c4c94628d6e28c5c81fce265a4d1557038e90b28a8a91581a1c99bfc42e662173348c7aa8e4e4448ba46f947606ab5d8a312f59a1c51adc969278e9f225b478c8a3cb4a2c7e2251c338fe1c4e7539aaae1f07)
(br 129
(k 8 12 0x22e939fc9b3143f9369922e4d98b1128a96a2a0ab8ed44558ab8ecb49d91d8bc54fe62c1c4d97221c8524e44d31476a2126b92bc7c91a87a2a75214c821490a8a9d97a1c968af276422e62b178889312a872ac55ae4938b94748bbd6a22928710d45d26b9a2a747aa3a8bc560ebb080a1d2b4c8516025da1e8722a809771788828e3a649bc4be1e64891bd4b95da1c1727aa3652888c92c62a2945dae6822872d21e51d44a4973458eaae0e2268b0f559a3c439ea4b48899d4aab07f0ce895190745ae56ea9)
(k 7 12 0x57a75f210a875987fc843190a57a752e9910e2e4f58b8875989f4bc442224b5eab94f896bd5570722e938ce09d288db17a18f549ca1c5cff4287a973473fc2ce1f1749d1e49c5cc5d4623a47616af094aa4aba38a98b89321c8f266ab43616f51334f956858ab27d464a5272ad171470b7a95e45d0b27526b904e93236a4e4e4d498c2ca910a0c6799a8930be36a2e1618d534999bfe0f15)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [] [105, 107, 103] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
