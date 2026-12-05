import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2.R1.H3`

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

def rootR118 : Nat := 0x2000000000000000000000000400080000000000000000000000000
def rootB118 : Nat := 0x3ffa00000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val = 217 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val ∈ ([105, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 125
(br 123
(br 92
(br 99
(br 97
(k 6 9 0x1e3372a3314e47aa0c549e29ca6c989a22949d2562227d7afd1295e826ea3297a835a7c9b21c33a0e16a3c9a6868388ab4989ea3f4a988898994793d536c1)
(br 65
(br 87
(k 6 10 0x46ca6a28c9fa465a30723227e22103532365343091d0d3e4a51ac123a46911344f14a91d23522b7)
(k 7 11 0x1193f44cadc4f96f1111e2360ea184549594891455a2992b56f03182789a2454b5988c11830723a8aadd36262fd4555a2530d45456ce494a3a4ee2b078189f1e268a6468bf4455a2455e2b79685b87956a6c5a9a286a64568ce4796e9520e4796d456869f889a44d92544519478cd1a266a544da456e1029b039a2b4388a729f6090d495154745452a40ca44f9365b879a1c4447848ce6a645491a1c655af5))
(br 89
(k 6 9 0x48c579eb53043ad5323260e1e32d5b84cad487996226905794b88a2d3222c649fd6e244f10b5a3a6f1147c7410f1b12339c1d324ac2dc0cf5478f522c495399596d6e8d)
(br 77
(k 6 11 0x48c998e62324ee62adb29234cd2d464f10c188cc53e123113c63a6515e48e227a8ad29296a322b662650a72b3488f0b788ccc60a23238e9e496a925791b2d8ad1238aa3d07398c68d)
(k 7 11 0xcaa1c4464af53b098c8d438885f4ed3a7109d29adc345294468a989079da3a3249486588ccc444f14c53f2317a1a34557d4c7895e88c74a699222bb91d27ce61159c992691de1cdfb1d9da3c889fa222734c8a1c44f5459031fa5f439111ea3d4d253123889ea7311a258ef2dc0d1ebb)))))
(br 77
(br 149
(br 96
(k 6 9 0x20d0f054d443c53f4591836a3479244c641a846a91a3c5315253e4143f923156888aa0a529fd529304fc1672f5)
(k 7 13 0x50a3c91a64d511e56896b45aa790d596945464839ab3911f517aa445e919263452624c5198da4b15131348b3345267ace51e2848aa448793948c6428493998b62551548cc56e254d156a7422b29465394951e24d5a24ca16aaa447848a4d6e255321264aa45aa24c48bd4bd12299a3c4a97a36a6632cd17a23aa520f152a2b1c951e254bd11d96aed32f1))
(br 119
(k 7 10 0x11522b3915a46c8dc4d7616e2f4a18dd3d1348ca4609fa354fd478915b9174351d9788ecb63731272274a93349197896d34569234f8d82ec91a7a4c48af5fb191828a8bb9688eaa48a95ac13f856a745d87956b068a4c4a922a4bd1b23d531d13a548f2ad2edfa0d598d2c46e63152b32d2628cce42f6da98d152311)
(br 139
(br 151
(k 6 10 0x21e7e8fe1cc60a852213d7693023e9288d1488bf451622915d9192bb1187d0c669761b4fd15e9146942b3)
(k 7 11 0x2225ebf47ab04609524b5fad51824b5aa4b5fb4f4ec11691929fa13b48c9448982fd8e9aab72229692d1fb153491523a915097a4c5391225dcb69e152369fa48b551d9da3c25af192a6211d44523394c48ecb69f1b0bb7e860923454653918248cc53e1ea6d43c57bf4579ea9146832826d14f31119a548a948a8448bd5ab43))
(br 134
(k 7 12 0xc115188aa44bd764452f46e3af12229c827ea29c894a8666d5548829423c91a9f6093b475e36d15a4e56e125a8ab468836a667988942d5548b7265e246d2f0ada88d59c9fc9c9b4629eb0f143222235271b126a1cbd3f456093c549e2bd2720ff079887f4dd1328f0f94887a2e7715)
(br 104
(k 7 11 0x60953114644a61e8ca236d2224aa0a7a8968f3116a93c4e9e2bd15a43cad3498622daa4c53f1522a455454b6224a6264ce3212282ca49ca53151829ca0a274a9968f3111fa13d5b19a19135bd9c262fd898fd8c8c1183450794f976fd23339888d51d435646bb2469f8a8fd30446adc7acbe1f49)
(k 6 9 0x2741fd42cd22aa92642362a8f12f43d3ab726e2226597bf454a221faa94f92f153291531111197bc61ebd))))))
(br 55
(br 104
(k 7 11 0x9711ebb0fd57a0c8d8efa290519715465224c5fa9311e4590622a96a727ec5d96570ad15abb8a8b778852a0c9360893549194c5fa6905dbf65a7a8bb30491658c113a60d1482a4482bf5268d1762269354b54568932f4f54e90f24d52c3)
(br 94
(k 5 8 0x22c7e9263f55e15a9354d4c7a9964ac95a669149c648392665bc42b5524992ec3)
(br 119
(k 6 10 0x176488479869d1fabb98cb44a5aa2ec5dca5198da846695223a9d334914c8a92455a4a5aa177310be917ea4c7e9223f4918d88acc461ca582cb)
(br 84
(k 6 12 0x47aecc305453b5264b1d35556494c15d8d561a845d9160a6c12b62eaf0a69993b87892ced1d7891711e83c76321fcfd43c8e9768795b1529e9dcac5692d6aa465293)
(k 7 11 0x11949a74a1a364796e1e46d245964a42be3b197e9aa4553927450a62cd3f48d8af92bc4929aa7a85ba0d5e65a452a0cb57a3432d7657d0cc54642ed9620d5efd40c5c368a157845a4ca14e865a5caf13b4c96e4791d65a2de211b154ad830d)))))
(br 44
(br 152
(br 126
(k 5 8 0x3289d2d60f491114fa0a4ee2ad122ab08b324c88a764752761329156891132d7eef)
(br 90
(k 6 10 0x4bc50a5b1b41c86b2c2a2ad8d895a1b5183a344591549845906a124ccb8b8715253b32e1a24cbb126659fc4555d38a2e0743081a5a998d9822768b22a936a88aafd96ef)
(k 7 13 0x19b0311b8a9aaef09f1968d1034ad264ad16b723641596ef4e8b73bd8211e5bc0cef66ccc4a9033bc54d4781966b720b3910792bc43451727e8632ddf154e824d5a4eb4441a221d5429f20a2862aef6090313a50a2cab11e4456eb3669fc0ad8b94381c948e93e61c5505354fe2b30320e5699715414d54684a917173445694b194ad92a0b035b868c55de91)))
(br 120
(k 6 10 0x29f2fa4a5427c91a6b142d53b53e5e95c3432d8b2d12d4ae9e0d27f2a48d9dc542dc8d59a0619481c1d2b9dc9446cc195a1a928266a31b32d394951a24cb09828895192a3d524956f1d)
(br 136
(br 126
(k 5 9 0xa794f77db49b98a6aa0a4765a27477a44cb610d596a72d112a828f25f90f27c97c74cb49)
(k 7 13 0x4fd5d1535126e4dd53150bb898bb20e9f2d1822071d66862aa4cda892923b378a89bc4d1d9684e5ea56cbc24d52d513ac31ea4952d89a7c40cef9d9073d4791965e434ef9bc771a7f0b716f394e8d127c62c0d822ad1d2f59a4ed1d23a56a4c8e93eab54ccc668b325ad13f8d145cb35b98a4948a97f4954c3c8aa5a929ea415253d47aa7c96b562e0c53565b612736d065a8c96062736d585de91))
(br 148
(k 7 12 0xfd27e9ca4a4e5ea9122a1c56a49424e56d554a844e92245449903035a8915b89177827e652d522b306548bbcbd7e92d126b524a5a9aaa154d8411a6d8a892a34f5489fa24a7aa444c95b151665ebf55e2dcad20e24d5b1511a166b723d4325548933d47e95a44d967ac5c658fda49eab320e56aa426449ab4459c60e1c5970d5ad442bd221871527246bd53a2950523496b5552d1)
(k 5 8 0x1527789293c7aa46d21eb0d21e48c54f209181d3c95a1af582881a5a54cd59dc548abd5a339)))))
(br 165
(br 101
(br 104
(k 6 11 0x56992af09356b048c919419174651511a672228ca2a759c89310ec3569294651564a7411b2d4bcda3bc8ba268da292d4c5fabb1459488d355318982368a235ea6aca62e30e3224cc33562a91)
(br 94
(k 3 4 0x30d22465929d)
(k 7 11 0x11d0b53f99224d77131762525dc756b2f09141817e32b54985aa4c7e922834a85a9fa286f548ca45f9eb1116a488fd2d42fa463b194589d10653d2a4693afd232177199788b22a8394ad44585f2bd0639a456717036c5492a3af1578f150c44c8731916b74e86d6091d4b5294c56a272929b498a2296a4a812a221c639ca552303031a46528b9294c62a10e631cc48acc21d22c3888b330e32ef)))
(br 89
(k 7 11 0x78d24cd2329d292b523aa90834756512a44903494989111940912b513e8ea5e658897a1a3391054ed24274ca244a95ac44bd38bf41b5e2444f54887321d1a77893445fa245394bc78a355e46c6520cef106fd0f568a353a1de6706788bf495c1c459271b2623f4ef888a8a62951ea810bea79de40d26332f5aa642226324cfe458899d47d0ca8b11da7a267f4e89310e49a8552b7)
(br 65
(k 7 12 0x35507292c109d15a83ad47f2dd262dcd55085bc65ea9511940926254810fda4a335397889a4c255264fc44af081569826abd68605f57a556f1715a1831d46911628334fe9315aafa191d09338c460e2bc7899a5453948a545792e6d5bc0c3d50f97857c560e21f2f41d1a22a819ea88a7481a227ab04afa184ea648895ead8c88c93b8aa4c465174ecb43049da189d97c45fa1294b6a697abd6ed1)
(br 97
(k 6 10 0x11112f88bbc4c52f88a5ad11524b922bd026297a7e22ef5a888a244e62294a5ad154b5481888a7dde25cb89159ca4da2c1035c44bd4f8bd12949553033bd0e11b47606472fd26ad)
(br 73
(k 7 11 0x56c5c2d62e9506aa451256915244e2a92228c9314b5763548cdb46aa45159cb4487af43048d0c16897ab7a28469aad12a522464a95a853d5268ce51d7e9ac548c92928ec5c1c53a54b45fa12a689fc8b90f2457a68c648bbf5322568d2041fe56a911ad16092b256bd0c957b44236561d4718eaa56e5f24a2ec99256c12b42ed0f88b56864ec95c760e26294b250f2532b0889fa9d4ac756ebf)
(k 6 8 0x2dc5e9112f4e217cef4c9aa730bf4c93b23abf6a96f0311125ec63d468c450e1162fd3f113d4af3991125c8713ea99ae26bb))))))
(br 176
(br 22
(br 84
(k 6 9 0x6a96b2925e9f89399a569cc649ba5630cbf11e56ad6520e29330cab9cc54619564ecd59581b56a8f355772d0f18a92d285aa1fc4bbf58a354ad23d6b1d)
(br 94
(k 4 5 0x56abc4f9929d334186978aa4a91)
(br 104
(k 5 6 0x22a9115e6091535522b72729686d0ca918abbc989aa4c62afd)
(br 64
(k 6 10 0x1b4465053165a8aa448b8ef5dbf4499863293182b044b8ef5da0630cfd948ef3f6622b4648cba39849725a9faec56cae324a495c64888ef81cc62ab50fd988d24465ecd)
(br 54
(k 6 12 0x7a8af1438abd4789fb3b45c5c7e85d99b2f19a8ad1d2b25e7ecfe3223b15334bb889154952d475e2b30a194845a36a132e3247491122bb88bbc495e22ec286a31d25a91889433bc2451641ade5303)
(k 7 11 0x4e475324bb4cc4ec74544fe77857ab6327ea7c41877b2d6a7e85ba74feb31fa788a166898a3a892856a22e8c9decb2dd3a8b1424b8c911347526754e88bcec4e9d5391e26696b2b232c919a7e8a15ac75163343f9fa9d08928499418eab55987aa7450ad4c13c53f49))))))
(br 69
(k 7 14 0xca2da3b11111a2af4f52328e89f47623330fa324bf38a4c5b8fa2d4e30313f514b595acc466663d686832669c888997472d27e92f5ad263a267113c68a5745a99a819892b4cc9989d8199483131b49fa99d4c266a12667e994e293bb97c324a92456e34432add194cabc928f18b881ad6223f4f10c93c56f030fd3299a207115abbe3b3b)
(br 65
(k 7 9 0xfd09eb52bc355fabb13a608fe4b95e9f0fe3150213f43314509224badcdb030fda48b77a92f51c369fa48d4c47cfe32265072de56b313a5d878c5d110997889d2be87153f8af3056e45d3112e5dc444ecb498c55fad1)
(br 63
(k 7 10 0x2266313e27cc9369021c5530310231863779132266b14c6368b2c276922bd3e2b4c1256b5256cd408c1274f16891125288d3d130ea9b8e31d54a4c27491205de15a3aa7478a45a240c4f92256c4552c316a5492b4e8a12d4ea4f8af6483a98a5aaa42db4522b3)
(br 71
(k 6 9 0x1030815a93a4898c819032a440a5cc6ab0714e8815a952344bd204b69315232d6a2d4b6b32061c5261f475598fd688ef1df032ccda2d4a12ac935482dacc2da4d02bb)
(k 7 11 0x630d15d9866b152579192a4fd5d9f4244b5618b5599562bc4c52589aec5ab0cd6810bd344d62f45da7ca618a6b16e5b818913f45b618cb196530ef5d9865b1866340a5c244e213ab759899a74b527291779110b648c55a21929d16e915e91d4ccb5548b316e4e4bb7eb44668b748af4fa1174ad6b1911127ea7c656aef0e2fd2229495aa7aa50293))))))
(br 152
(k 6 9 0x3453a66905455222048dacc49996555ac644e99a20d22688915984e90366ccc9145adc4b48198649c5522444c13548ab2c205328ec6d6aef116525022ed6612715355a2fd)
(br 148
(k 6 13 0x22a4553a12b4192b499868122c30acd6b1922a4893a34582b713a60922ef0c3778bb245665ebf46196645899a87130915da574f47526a9)
(k 7 12 0x10f45446d17968839292f4963af109134449906f10f545926618b5122cd2a567519794d5751b9592f4fd2b0d14186722c7896d1b59987471e31d968ab1ea8ea2c788f168a0ca488f9fa3a9399c649f9490834750fa4d7430e7e8b84a94248b34a959892a4607519794343c418695988761d1d1d9690309e789a20dab747606830b5335ea8ea2c2d4a9a8a1e8ea4e6711)))))))))
(br 104
(br 97
(br 135
(k 7 11 0x1fa6acb44b4bdac91b237194e55a23296d64f5839497e9ab350acd0e429684193662d149093654d666f1105ae6b378392d6a8a9466232927a4a6da4466e0509950abb1fa38a744e9424f936c1a489ba14569fa2bd0a4a5826509f9b8a141b56b218a85111a4a744db05eb2f)
(br 93
(k 7 12 0x44490929609454862225a9d7e84b53646953296ac4c1aa953b8e61116aa7cd61dcc74d8ad27460a85061aa7ea7c9713a50a0ccf23232254832865a1dcc7948469fb310e34513a4898e8391c1c8681e53b4588a3214550c4519a386acc456d145153a6adb48ca46732f152569423b8a91264da74a12f89f1fa469527726e2640c4f936bd3887ea427718e4d89326cbe4b4fd484ef4f4c52b1b)
(br 86
(k 7 11 0x4290348ca4909e41e672c52422731b48c641e6369aa5e9cbf465a42889111de455fa51206889e6721446509e515dea1948cb1f48aa4450997318ca7498a421459ba3711486b222a799c87f234ef0ee4bd1177a6e52c123223226c9534a0c9b9e62281b1c94894bbcfa143114644466e979118dc86da48911222d531eb24d5292529d35626a9)
(br 156
(k 7 10 0x889117e8832350a7a84665e830fe8d65a742da85106d511a8cb2d3a136853558e16582a50834e8c54884abf448b150a4bd821ea464ea9d0ea952948d9438ca4596af103979194b503444ce46cd5489111212f8e31b222214a58db1c889378db56b2a9)
(k 7 11 0x48483c8c1ed5e4f531819971b242354fd0cf1141e462f49bc46361532d0d5968a93566b134dc44515609192a5fb2325a4de231bb8a7c529aa65888a254920e28622658d532d23291967ec653a2958e2229f06588a52a56088aa5b1122a8c9d48195996a455347)))))
(br 122
(br 96
(k 6 10 0x4e483528a1c85174bd5e7f27250c7b2732f57b1423cd5498994e497a568f262d531d06b72669788ba2a8398820ca11e53f434be4217679a492312f579e6729b)
(k 7 12 0xa1a14a1a45069b14ab30a1057a1a648f4d8911c48d8399625a2855394953909b44c89b44d1a44ea6852724550745ca9c4e52915b896a6494a72916aaec3162221b2f22b533144d98b1142897a6d32081a9a45964e52d0913dca44e61b2f5babc2ec96a2b4928a8a977298391508d59d1c46aed962622268d1232d94aedaa0b2448bb3ca6e2232c41e6a4d90743d1abb0cb46ace729d))
(br 137
(br 93
(k 7 13 0x252b70244ca692365208da2ca411b2981c855a4c52115e488d246ca583430d24d47d12691a991acb25a27c699084da7e8b11032a7d326492d12331a987d484a2891a9cb45253e1d51b314ebf48a848a6a934693551d3e1dcafcd412e53053a2a4e527d085194be3ba6a35a46a71b22a265fa3f52d13a54ca50e2234545498bf4a196f2d4d811b45818b796ca522d5)
(k 7 12 0x9b136bd07b21c9365ab44d8a989146ca49aa8f198d88c91a91658ad43dfab321e24d5a455211265bca52213e4a56e8324d4a2047b1214a61e4892956a3440a7c525114fb5536c1064c6d6614ab326d3a1829b6aaa42a6227e8a2c458228a792a49ac6445545a9ca448622536662a71b4666a2075394dfd5a20c26b538dace1e22a83252b70a949c6c9489d24632cb242549358abf592af))
(br 87
(br 162
(br 101
(k 5 8 0x3ca744a5424cab481a1a8da2ac9022ea7038da2a9110622c569ec329e28381adc8aa3654e2efd)
(br 65
(k 6 11 0x31507192fd26e91864a7caca42949a6863f60e565294e486b265ead121a190724690d0d3e3c49cc365ec1090b0511639157e896a5f11629ec90842cbc45ca4ca4bd17788ad05f3d8ad34a458eb7)
(k 7 13 0x3b98e415114fa6c236992b5364458a195fab31239c899304ad3c5399b9151827ea7c7e96ebb18a5d8c74d8e63f5670fa49342659203d93e50a16363c65e99305362449f324889ecc16287908ba5a732ce1e5dd24c922e314f245d93397e821b2f45d1b64a4d6e5f)))
(k 6 11 0x1151827e863a0d6e65c8443e52106ad0652447b41adccb9085f25493048992f1122c75b9fa8332e2b531268189d3c50d41881c8462c359210a8b0814358a1949d428c578a0e1f2f))
(br 82
(k 7 11 0x4bd1740d06b719613288c64cb59a744d82fadc9c95a8d59b1ca19030ff117791140d6e499110fea14d84889741bbd96c104e6da835b89b3bc65afd3a638469cccb2424445bc85321e32f3546a9667216f5325687cbc3bb56528312b4d91a9360895a4d533b)
(k 7 11 0x3041aa8360825b2b42a0d8e3c49db1c20e2ed548adc4685f4eacc8893b6388aa0ac10691e6861e4ea5ba76c74183ca76c74aab46aa8e223630c735693438b8953548f918a127485354ef2563623290d94575fb111fa90d265ebb))))))
(br 100
(br 122
(k 7 12 0x102af23ac72622142fc1d4232c46502ad040cdb29a1a855e071a88acc1d4398ab58f151315b9964c498c1ccb8a8658cb81abc5bb1e729108ad0d0214381a2ecb488234af8bb2cada8840821caf97a06a2ad2a245e9625247d465e99b2e3241c599264351543ab428715869438191510a918bb2e62b511583897c6445d67315bb34508bb1cd3e45cc70ad8aa730d3f96ec1)
(br 102
(k 6 9 0x11d3c692952845b88992622cab81add7e11b81a55661671b1568193522a7f59c1cc150cc42acbd5f871236bd2bd661670709595a6a77c6d4319)
(br 87
(br 98
(k 6 8 0xa9244fd10240cb3205233926e8989f245fa44c50d3e8356832a0c8b5b88190342a8444d0340a45972119632e1af1)
(k 7 11 0xfd1330d1227e89ac6e271922e3f56616a19522b38c8304a1c84f13283fa8af13ea643c48e964ee3ea761acb10a609153051a5b8b721455b055246c46952c10b34293d46b2c3d90654ade4226b158ca849c90d242b39b8a913e4091b205526b232549217eace26103290b713a4fbf6c3210b54d51594c3489c65061830d21a8ca045a88550acd96ad))
(k 7 10 0x5ba56628cacc54b14818bb2cc98a9f038da0e60a84316422d5de2acc581862c848ccd56620633a2eb52ed2acb0cb5b8ef40c9f568932cc86a4281b2d6a2cd5221a4852acb5d82de627ea74a90bd2a50a98b04fa5144a91b50c84c52365096616a5da54b365cc422b1b3f57a52c59c549a840a4ea6bb65c652313))))
(br 96
(br 77
(br 119
(k 7 10 0x284bd56977130f697b0c8aa7739113a4a77210a513f45494a3b562651d4b48c3dcdc929494854550cbd871124a4bd7644d6e485132730d9d93913e651aa5ba245b9221e5767d8884f9772516e3dc452f46d4331)
(br 99
(k 7 11 0x4749dcc4c308d9d9c47e93b948a1c34f28308ececbd949532513320d128ba46445250831cd1b219d892cec9dc8444907110f65ba47498eb14296622964243d2b274815a420d6e69a493312283257059c89894390995122732b107a489dc35499cc744ee722b4a5a1c84f2f5)
(br 94
(k 6 9 0x4950d1764f8bb27d434911330cca8282448ac3cf713292c350ca444eb2548990e64ba25ea1ec4fa243d4ae9150c8452a2af1)
(br 84
(k 7 9 0x94c4ca19fa44d1da8a2b2523a4950f9dcac43e7627471273371474cea3258e88a9aaa1446270d22a42911474478c34ec942761f153554244d1d62d24216929d91d24b3b5691311b8987939c758a30c9f23646d8b1d2928ea754321)
(br 79
(k 7 11 0x4e53112589a631124a97a62f5082a2aa198882ce5eb2b03f977695089b9fd337a91d7893154444933450f24ccce224751112b82899b55433cbd6730d2724cab2083a2d0ca2ab337494429771388832d156b1599b9ed2f1022ecca1942f9e4e7437ac844744ce1a92cc50a1e325454899864463a2435944486a6662851332d8fed5508908f2857a9231a488a42f514246c7490c4d8b49)
(k 7 10 0x4450625f2557ab441a9289b142b65e6abd45d9255687ac3cbb31887a34d527287cbe2e4ecf59591d30c43cf71321e99a84415ea2628ea86925912e398a15792544d5a690e64992f0d26ad0d0635626791262368543e2610aa541a64ef0d))))))
(br 98
(br 65
(k 7 11 0xcd2950d077aac4fa04c727e52c3532435172448b94586bd5122bc5b91d55a64a12260d2b57aa7e93110ab20a9f7a9170da354b3032767a93b95c354a31d0d0f2529231757ce42dcab27dea40d390ee99528a1102639e497889a7c91a1a243cce55f21)
(k 6 10 0x66c943d9aa3d53e40c44b1e3b1105091a44c7489a7d5e1e4992354b212761de0611305206639e5ea2a59a21ea92248d04d3b8d69f57ce47aa264744ece72110d81ce54a272a55591723a9cc0d5ecb))
(br 101
(k 6 11 0x1228d24afd176568a50854191d2c893569fc56841abcde8d3bc342951e4c50d15a2bcdf2122698a04a4a726d46c0c2ec91949fabd2221ce422441647741aee6215b152228a9cd86ef)
(br 86
(br 84
(k 5 7 0x90a1b3749abc43cc79c838a4e5244d5926f1d9089086b63a3490a864ac3)
(k 7 11 0xc7204399025ea4c4e5ea4e5869f1564998630d022bc8894390a72f504f45642c34f827dea57a0c8893e3d441c4686c3639fc4967290861ca4619be1a15e2ad87394f8af15e4951381ca420d5e4350361ce502107032bc9c93981b0d8e8d0aca23214f8c36391330d7afd10649448c8414a775590729899034e5290acc94ae434a11132541c4586ef))
(br 95
(k 6 10 0x2ac819de54aec549de8891d81942434a120683a87315d90d49a94928a9888bb40cef98b349090d3f96ef5)
(k 7 12 0x4a57a9312161a7c90890b0e9230e52bb10614b13106af4f9fc5d899428af2442650b211139eaa2ac841abccda49b6064c521187494fa343d52647891419135eadc8a976125898999219ba163aab5799a4a52521a9e90d456524353f92c3c2ec9f428d22aeb24dd2f8ec8586a910621b4f27c77164ab0a1a5f2141aee622429887794aee260c6bb66890a629f0839488397aed86ef))))))
(br 120
(br 98
(k 7 11 0x19e72c72dc88a4ad524a888979ed074f949106b7878cb1ec79196444f68920688a467220c3d82de2e831070348ce45bc3e76af1594f85089f44c44d532d2e1129721e81a849f5a888996b30e265af425f114859692c0d2225b1b4944de224de3690a7c6a838cf62292a450f54b0c8b859a463627307206b792863966b78c9392845b87b59a4622cd)
(br 102
(k 7 10 0x11d4444a97b190a544849c5c2de3a5dc0d3325139293114a84d61e9513583ce4919289ac1c8eadd121074f4749292a2557a88a4632b32368b91740c9a92b1b3563a0e3031763f937498892b1670f11ebb17e579668915e26d769992892a0e888bb21d329520eb30715a8bb4a907136999aaf632a1)
(k 7 12 0x8ea6303232af18698c1c5491d8cc448c87113f0761afc40d6e2065f8da222dc8da0e5b94b8ec654a10685264b7578436322451d54c448c9530761a842cd03245862cc284899ec0d0d8eb2c578bf12221ea92449a894aee8a7183a8446522cb61af44752a4954a2d503618b52dcc3658a516e24cb726d531d09123a632360624a9143d1d54b0d42d5)))
(br 84
(br 136
(br 142
(k 7 9 0xa498e9511e40d2aa112f6193d4a87956942d5142465494a847acc9318ec356897b0e1ab50f61cc9ec0cef8d83db0c4b9ce1a136976a98e14490a84998ce4f5478d93c53e665266e206633f513a39139d9ed56c5)
(k 7 11 0x43cd50a15d8b531d6d1f55a2b46aa8440e364b5aac5488bf28450ad4ad1398d838a5ce64fd3755b145692d62877a4542d5acb0c3d9aa18a7b30cd54886aa841429b409aa1f49b55b153e31448986b52665ab555a0d252922b5355771305598e7b628c3156c59c92546463b14559034785acf5aaa14891949492a6e2cc92b0d5663d261ecd))
(br 144
(k 7 10 0x21f1321b1d1427eb0c61942bd25e928af06b40a449b89a3a2869fa5e31c739b91b4bd37a781de6b1b89af586ad25e494fd15387c6e2643d39236fd0e640ab58609986cbc4ed495598efd0f22a73d27b4f8194f968ab50c6e3ac5)
(k 7 11 0x915647117a62bf48d9fa6391b4892f252978919ac6c489ccc7acab431e561672f30c9317ebd388c553cbd4889d2ad0f24a48a3d42cd09d4a55a274ab23e4a2445698a817e85d95b293bc408bd488b52448f50cd6371312a2d56624ce2314af4888f12a6288f5ac1c2ac8f66c95431d)))
(br 80
(br 140
(br 102
(k 5 7 0x2f50722283aac133355ea562eddf1b0934a9de5f892a36ef5d8545614da4449aed7a8f)
(k 7 12 0x1254849091b3c91b23d2313122c310f2ec91898b77aa742b642c52968a8b343515a3859c6cb79589353d7652cbb0bb4a94b2ed674f11e86a94af8e8832dc2dd064b9294350e57841adcbf2f15d43a2e4c52f2bb3386c45ea2b454d6ebb1535d8b3a3a3acb1314b477c744b9768fb091794c449692277a4212e5da466b1b898bd43507097d2d668692f77ab428eb3898ad4754b25e5ecb15a65c6d86b5))
(br 102
(k 5 6 0x2f48d91ebb11d818ab599fc3d8592ed7a43cd58ba6c0598eaae06c5)
(k 7 13 0x90a52f50914db0c244b726dea3bc9b61a745ba06122b72fca2922c377b5418647627214288dc84458f70348b144f522106bb52894aedea27d8615a4193ef513e45906a5106af12a216429115e25f297ad44fe1ea1ec8348a54bd5b89f226af24210a8386bd49109127e06c3628832b4b0a62911124089f474bb86a94b0a1a1e4899884299cbba4b0ddeb5)))
(k 7 12 0x242f50ad579eb2f13626e264649b7aa7c292fd16639a944dd6641a463ac52324bc832ee1a2b55e25441967472ec2468e7b0a4a1b5118a91a3a7e262cc2ed2a459666913f52e327b21e12f2156cbc5da326290a9f7a8569ea2458b2118b030c54f522ef113578b352c344492a5698ac78ead44757e157030835a91d55b1d8acd))))))))
(br 99
(br 102
(br 92
(br 136
(br 61
(k 7 10 0x4594c4d9fa8790743e8673272398752456a2446509a794dccd0309f91996a8e95274ca1164fd2b33a5462a32915aacc18b2b81a6623c793f66e13b3340e0e1368c9e4fd878c53f499c667e8303ccad07548a78cb3f3c58a4c5faf3)
(k 7 12 0x136810839fa647a8a72653941865808995d88a8cb231154590733798b758c599074f18a5b952879583cd1641ccc548835bcb42ccf3458c52dd072bbb9a426d1e0834a88b4e9a41e536419d56e1cc8aa568b0955d9fa834cc743c4b54789d0ca7aa456e16abb1e296a3262a0d32f9))
(br 121
(k 4 6 0x10f09fc055f1b07b98c551d)
(br 126
(k 6 11 0x11f2bc4ece31923e45c418cf1f9a84c88d53c0c4a93229d1a4ed0f3dabe4a48c41cee320cf1f13544865469324aabc3296144c0e3af127217b531ee4a8ec0426c83a9a3a09ba9a0d7a11aa72660731)
(br 91
(k 7 10 0x45d1d4548eccc9c98c8aa1e21ebd998a1c55391232d25a4c57b1b12211549522c95ecccc69b1151232d5e91f1e32d22abd40d322029557a0c788f196903989150d32da689dc0e4a40c80cb481cc6362344ec7c789a487bd672b3)
(k 7 11 0x81cc45e95f192060f69b57bc47a9195e9e281a3c16a468b6b38f88089164a6d7a25b014c60626c5794d034cc6c579157a83497a710835ea46324740c959abd038dcd52d7c89b11632536bd14e4785da74e22ed33039882f4af9ac645393226e9d9ed5f2515e4d8bb4ccb4266065ecc5e307)))))
(br 98
(br 124
(k 5 6 0x54c445494e4dc1c12141a6d12b724207353cfe2220c9da9e0699)
(k 7 12 0x7b8d9fb2110e8e8ab2449b25cf64fc968835acac1fab729d066914e20d563cc835a9ec53956465fa2ac8b52c7533111661ee227988dc442ccd28eaa72d40d6e4fd0312a4b9364dcf6fd3cd53010d2244f62245995e5586752d4c691edfa0ceb32acaf2327904e52a6759a2422d2d59a460e26641c649ca1e4650f3fd06890f24451627244ace5a915b911222af21e88a95e6f1))
(br 89
(br 100
(k 7 10 0x8389d9edfaa710a579257a89dbf48f1167153a349289299c4dc6e3e46d25819073cc4fe1e81c95ea910e21c6322368f80aa48a91548490a1e1df3b81c948f9ea214f545ce56e2729899c78a075183887a14f57988719c8f14f98c0e3695)
(br 84
(k 6 9 0x444798af3d85b9e6894689588c943f51b43ce2495393f6424883da369588c643cd5e9689b2555621cf33f44ac456b01)
(br 124
(k 6 8 0x7aa74406363548d9ab3120e9cbd53a892623d6724648fa3298bd62223e81cc4f583903444854049ac663691)
(k 7 13 0x12d4dce425623191fa9692d8c92d4a84b56e8c9fa9541846e32d52429b8af9ca628ebf56a89025707a8c94d5444fd1a4398fd338af3fce52a24a80ce434a3e9692525a650d29588c652241cf33544b60e255e612a676acd4203210cf49529254c445ce52d4aadc23a67528819452a1032523b0157bf49d834ced162768fb567e2565a57c6512f1))))
(br 83
(br 97
(k 5 8 0x8dcc5211ab0108cc6df28189b466229108cc452235512f107e9c6329081e5193da56223f602a9)
(br 65
(k 6 8 0x355e20f65ebf602890f983a223c5aa9107aa4498c0cf18381e4553da248ca35fac9091bc60e8892140d113c64a17a553563299)
(k 7 12 0x468bd444e2f132483a6c4889120264af4f54581e5924c5437cc1c58e1e8d9ecd54d98c242c915ef14c891232992a6224650f3c5aa2a48c93215f1d44bc41d4692f47b44953011323c52140512c97e887c44f912298b248ca4a98bc60e7304c60ef9488489c4fd64847cee1ce0f310737887364c953303)))
(k 6 9 0x9890390b2464c643548952953011927c8a9354fd2dc47cbda9a471b8c88fbf42f6471b8085ba24838d5558835ba44122b78ab25ea9b)))))
(br 144
(br 104
(br 97
(k 7 11 0xb3136a52da9baa45da54a29437a92a12a52d0ca93bd0b1123e46939429314753a4fc8093f1f4abf44e8f55989d1d4a4a14a4a55521ac9552bcc112f54e88dc7d034695e11275136850f33ba355211a9b52b048d94387a6e12a8326e879e62214f95bbe062442a8ef60a368d2025487543c3aa1e7b0eb1bac9e63ead)
(br 122
(k 6 10 0x1ec579560f6af4e94b4331406941a550a43d1722f2911b3948adc4492213950cf27b4d80e74362a24225369d55889272915b89b52b041c53a5b87b235662cd4af3)
(br 127
(k 7 11 0x1de7b47c46506af2562ce76998529334a9dc2450659a1425506af9cadc569498083baacaf0a23c8a546a6e72c115329ea991ab38fc6c4350a52a8a2cc3daa43ba945295269b28b30e61334fcee752149534aa46088b59a9692f3)
(br 142
(k 7 10 0x304f30a979cec5698214341c5c28a839dbbd6f0318212a795b8a1ab462b044a8693c966b79d8a918ab73044abf65a2544acb44a9e6229b1de25a81adcf34aa9488a360a6791224e95a831394193256a568646c1e5362dcc12b507438b83f6a6532224c8629e5823243c9928356d0c22d2a244ad1fa88a729541adc2555222e4659c6e6eaf)
(k 7 10 0x85176fd3044151a42882a2e834aadc2563ead1035698245d6e4b5e650c59adc2cd1af39da94598c12b6860d2835b84ec3cc916e62a449b906ad3d90f28691a7c62a0c4c864a6c13d92b342c6c1e58a315361d4c541b042028981906b70ca64842c04794d87913ac941ab68aaf)))))
(br 98
(br 122
(k 6 9 0x2d479137432dc2d503110817c89fa0d129989111248ad5050f6339e6722bc9692d418ca3e56a9f0f2a50ca7c8654491d43d173ca6e86c1)
(br 142
(k 7 10 0x2bc4b5038da444b503a19034b5fa2cd038d8fd244a588a64a189b9ecb54b62227696a6c1ee6eaf7e83fcee99112af2cc9ba9e3c89ba9e7b0f29996a6e36a9079528895784693744abc236a19dcf246a955623440e8688a45064dd3b5248d944429132d112a4a34a49fa8d9494b43d91aafa19e536c1)
(k 7 12 0x206c115a5b90360d4c0d70360a345b8b787823506b7488569ed521ec81d4c818919ca35821033dab5f21e4f91f23c9530113e7c84fa24a9244f71110620d1248adcad0f2548891e48b93d06444a9c7ce646e46c1a2abc26ca5788f94c8631ed221cc95a929692d48e029b6084c922830e63c49141d4c7882a9ed5223522b325656cce4a10196a6691a6c428a2a7e7b54ace36ff)))
(br 86
(br 96
(k 7 13 0x77bfcf527eaf1437a8a1a7c4fbf42536148a355e8311f44503488469e54a13739d0deaab1119b89ba1ef5a193f7e8795483dc7d03779254dc3d8778dc7d0346b0c47d37398796180d28320479a9c3c989259c91d2bc9c8f2f59bd8c548f333298a98830f2c3a5c7c61cac7a95e8e8f5a988d1e587371633bce73b252a88f277cccf62b254ccc153519ba9f2311a3cb0e3624b114ecb48533cbd6869b)
(br 100
(k 7 10 0x7797a10ab3438832ccd2ff2864e8f21e498a742028598c6e3e031a473142c6d7a9b13b879fe0f65b55946a8a8ea6566041b6a8a8ea747e945a1a7c20a350643450ce6a70fdb0853a1a0c9ba87010510e64107b2ad6676a2c9536af)
(k 7 12 0xaf474a988da4586236c38183d986912655e09ad4dfe23282a0d86915ec043d4f211941c94928bb26e86f5488988731a4558fbfc26566af16ea1841d0d02f51064f8ef44b0c818af8c88dc7ca1c0e024449b8b72ec8741d0dea915abe49d8b30878dc7cbd7f95e2361ad5e911e481814c5b4393f1b8fad586a9)))
(br 89
(k 7 9 0x8e95f0115e20296bfd0e9923a2a61a7ac448ea624e63230e02fd0a9868af8085794b3b8c9eaf31322dd1b428953f51b8e88547d3b116b70d21a676f310b1b7f8b5a3480a3242c6c8ebf49d91946bcd5ec9)
(br 83
(k 7 11 0x1eb1110157bf47f95e7abcc2a58608954b0cf5889fa15e8da6d320f2f126422586a979af446d36475fa0d2bd09dc65feaf79b24828a91c52b1fe529944ecf6152c38d8c94748ec3e869b868852947112252881a45872b116579fe6514a20d2350d0a9b808af14332a4a286650f67942a6c4c4f2c34483c9edeac1)
(k 7 14 0x79bfc79b0c3cd1f7fb245b842d8d1b2eca90951a48599add921872543430d4b0110654d432724488ba1f437cdad5611da190fa998d6e02993ec76b0c6b74e819686895e93923a4453e8b85387d0cf220b3950c29a867952bd5829b))))))
(br 130
(br 126
(k 7 11 0x324c109f54b4423ead4d91f48da33112a5684fe62ad6081a52a54cb447d5b3168b0c8f91f9f8a4ca42362e1869f8fb441494f9954a106aaa92654e841cdd5b11a29294e44b45e9865245673610838fb044dcb1c7d2da4b442cc833ce6e1e67b106c394a5a9cc469e10679c445ec1c5ea5b2340c30d3e2a74b24b3f29e56c0c2de962b6076341c7e62b9)
(br 129
(k 6 8 0x20d5a2ddeac924a9ca623bd47186314ef3dd3e22b914551e36152b9256c388b44989ea08f9cbbd86c1)
(br 138
(k 7 12 0x151569ff191192b5fe41cf398b24549297f98698b0464952446621338f95e7b0a98395a609a5fe22242a94ad10ac109583a22a961b442f4af8c8bd15aaf2362369fa457a2b5393cd5f19b091b15f076889688b5ec1c45bce624e53147c46a72af6084ade6ef2a42958254a7c489525b4b35b9de7b1225486577b0e22b9)
(br 97
(k 6 9 0x56a222f4ad80aa486a024a5392721c501a2aa55ac103ca324b54554c063e5e9374fc4e63254d3e22b91198f8a2aa6225465ad1)
(k 7 10 0xad40415a9b609222029ba6c488f6b354b444dd5e8f85ec1c245671f9491f2be0243445d236d09b3aaa486ade222a42a4c1299111232d2f4c69b27244552b3a7ae4608aaac2af5c8568f362b045797a9692d60ae6524e44a9514e9514e522c92ba9aa72a8aa6322531f6892d28a578c5969ec9c8c5969a602ff)))))
(br 74
(br 172
(br 120
(k 7 12 0x5b9e6c51e6d12223ce32d51e66288368abc6a93941cfd355373122a8c9179c88ab249683dc0caf9a9194552d4c676b383915465e646459c5c09a7b59c7dfa13e1e681d3cf72b47c96cdc20cd247d2b3dace22b911f40caf68888841add5eb915ed19b90364847d72fd1370f72b5cc4454b55671d)
(br 104
(k 7 11 0xaf61c651d445031192331161c6c8883cc44af61a3a7a9112bc88b0e362a4245562a5871b1ea619e461abe07390f530daa30e0e88861aa5e653487a3ad529a7ac1c43c4606177033cc4669a9bb0e372d2362c7114b63a47c398651e5e641c4496c0d724ec20c739bc755e25b0f14753e5b1b0c23ca5a2a66a0e2799cc7d86fd)
(br 128
(k 6 9 0xf330e36819e48892b2de062e457c74544fe8cb0e36b523e8d9378e8819371b16b1d4489ca621cc979bc444196646d871f11232c0c26e653992e30af572fd)
(br 136
(k 7 12 0x294af1fa5ac743c8733cc3996ab38e92d25c7921a8ca92b561aa42bc7a9452d8a89cd54aaa62a7cb436c65fa1866922a7e9ec236878a91b7ed547ec6420d6e1069b3d88f61cb52e1de4747b5b9231526296a6efd328a8aa49bcb41cc830f6f39bbf4f25951d0672b4f334a1c8c9fa23c8abcd069f2361070f46d5a47b0c11d1b8c8872cd523cd036291b4fc8cacf0f18659c7d377e9ed6ab9)
(k 7 10 0x11b61a44a9a3a17aad618ad2368aabc5696ef58c91d17ac30f330d0e59c65224b43097a4951b8f88dc7d671524a8d8912d5670327620cb330e3e5e8b322430c1e06fd98ae420e7340e2a236b515a22e728d8f526d0b159891b11b8f97b15172166b798c0d22c9)))))
(br 165
(br 120
(k 7 11 0xb9888a54744dae5fa29daa1724dcec5dcc45d992ff839cc26cff5b8475a2b757826e227b0d23f57a990fd4e43cc44d25e92d4e5254451d57add728307b8885cadc5c9930735676494fd27707356623547ea226a9ec4e5920cb115cade3ab317a464d59d95e2bc8ccec4ae9f115c85cc545ea5a2e4a72f51657c65fe22257ae496b463af3)
(br 104
(k 7 11 0x444579fe7aa3b392220ca8b83c541ee3a25a6944572fd40c8385bbfc4ec74f59c87aa3a96ade062e5072224655ead12dba9161a488a731d57ade2a16f1d25a54e7681ae5fa831729687a89d8ece61e09bc7622b97ebcc50e2a21f430f24e95a475527b88841c3daa0ad3dc7dfa2530f7985f15e549dc1dd527b2629687988a6e36c3)
(br 128
(k 6 10 0xd52628ec0c3bc475527b1de6296a8b7991d598569aa911193dad41e4f623a7b5aaa5871b096a6a652f4889ecc35c93746c5c9871f988c345c58cf71f10679cdc8face3afd)
(br 136
(k 7 11 0x1311671d0f32ce3a292b561aa45a8658a9431edfa8188bc5448a3b2d3f45951d4c91931433bf444aa4f6b5598aec745bc0c1ed365bc54a793e1a63afd4182a6bb1d1531b10677953152628ebf5e63f41fc794d8d6454fd41ab4779317e8832d49ba188c9de9120e5a3cd1d549ed86b9)
(br 100
(k 6 10 0x3d47ac547a91d16ef59c8f34551b8ca44819fe40e3a16eb316f03286838b35bc55eb510b716ab38187a9372550ca8a0659adc8193b072071b17a7abce2b31)
(k 7 10 0x2ccc3186911fa3f4418834dadcad16ef5a890330cf30f540cf68eadd2215e8dad49dbf446d6a7e8b741c41966af2865bbd4c35108aa0cc3568b35b887bd5e6918c92d0ad2de3e2b4f35ec548ea7620cb330e3e3ccc35ebf47e8835b95a23ab383c0e62b9))))))
(br 120
(k 7 10 0x96a729ac1c8f93591bf457bcc2dc87418671fd671105cc1e72173152671979881bf44196707a989cadcfd272b1c1c599395c95ef3468f36acec47d6e1065c967391672d8388316e1a63246468d251a8b7984ed171906959cb5aaff17288833ae44d95e81b45fa25aa18ab2a606d10ceb36a88fa7668a0c9c91f44573330bb20da3032729b9039dacd6e2e53b11659abde71d)
(br 126
(k 7 10 0x4648cc8ca1c76a2b91864dc8c937a4aa63a2074f28e91a8658d039da6f1d5cc440f661c7d720a996c7d378ec0491a3e13640d072347d7211944506b99d9510f257ce430e929cd8c3b8c357a7422a833ce929ccde3ad1)
(br 138
(k 7 11 0x2a641cf38c9539c84c8f5568b340d6f29a8ae408b7ace49d9eb19488bd40c81bd6a2c915222cf309b2deaa96a0caaa923bcb7248b748aa2650f6549deb55cc440b926d1711116af3fc8396ef52983fc741ecc98e894a72b77aaae062bc56a0e4b4af5bcec5256e9c8af83a231d3fd06d1)
(k 7 12 0x1e664ca4a89231925296b444e55a6ac05111e616679ce592688186799ca6c4ba731988bd464856c652241cf323e7a95f39688a8cccaea5a26e721ed534388c742b4f50f641c1ea21297a8b78ed4592143968c30deab1ac48a0c489524e9ee731d096c1c83ce63b2968a022945994f3dae4c3172618418f6b90f6d14e8832562e6767b59c762303))))))
(br 67
(br 172
(br 92
(br 141
(k 7 11 0x1fa54af4294f25ac448f87b27cf95e8c50da3c922650d23d9f2b58898c32c0c2d4a927c3a98a2a56a7b88bcc7ca220a9a79ee062d488aa4d211232a455eb31034b4ea24498a6afd3282f8b71f40c9caea548a936c456ac3)
(k 7 13 0x8cd45015a952ad12254adc8cbcc4896a15ab554c4447e4a1e4a915277ad6230323279826cea2dcca62cb46293e152b5314f661cac8c98a7cc7e22f1262a391f4793117a57a455a4c4f1152489ec5796681a3499be56e2a4ad3d4af7987514aa91b4528833abc4489942873f3f8c322dde14cad54ad6231527e96a0649468cb492a5ac38784f93656a0c3d91a57acca79a22949f98c0c1e55a47b0e3efd))
(k 7 12 0x324bd2a4262f14c9521530d1861228957c643e5224cc04f55a88da1487a2a799fa40636af3d592b32029882d5f29111f8ca22a96187ca44232f95a9531108c8bd9aa458701878236c37ca4457a22a908598b262a13530e3e5ec042f53254c45faad202445017e88cb54888fd4463eaf78b1414ad58c82bd660f2ad61c7dfa4445b9fb1f81856a34d52224b53b7eabc2354af52226a91f56b0e1ed1))
(br 141
(k 6 9 0x88a067989b61ab479b1488a02202b51194056aa96189932452932b598acc57e2226d7a818348f711798b52a4264a95a9ec98a345496af9598fd2d4a92229d222b30bd56a6d86b9)
(br 136
(k 7 11 0x41b44c5033acdab3b15a1aaa568cc42d5662a5a23e44e8fd3cb44912a55ac316a688d18abd42d479988834c85793a832d479568830693e532b315ac3338fd31432bbc2d5fb014b44e89b3c96a1e4911367ea7507430f25aaa4f620c5698c53eee2b6ca7b0658a9e296be56e464a916e53dde54c54fd25654bc5e6b9)
(br 138
(k 7 11 0x232132d5326627aacc9d8a1a046aa7292a86917c95109b4ecc592ad26243c9940c549164e9ec8199dfa2446199c4a6a298d0d5a40c9695e832ca7cacd6e2bc4a6a2f579ae440ccea1881ae4c37e8b32a48fa06ad295aa50d03122276694b53283262356767aacd6ed1)
(k 7 10 0x3bd25569aa262344b996acd6f030ad9485c9ec54b0e02fd13b3fdaa47cff5b85cbfde67ec640d59ad0cf31432dcf348bd420daa79cee32554a2b4501272b73541ed7261bf46295a2bd7268bce5240440d7257bc464bd64b0f)))))
(br 97
(br 141
(k 6 10 0x8926e02c109bc45294c5824dc7726e9b7c8911227729c9b80ab416c7b44a32568be2b51917a819ec5b5392946456c052d0ca52c4536b903baa52e4451f10a5f4f891274a9579194b46ac4536d1)
(k 7 9 0x14a6ac645cc4410680ae4d10eaad3dbf41de2b5fa7b8fc0c1c5521ed720c69f1ed5a1fa88aa488ae4be1e6389fab91e63453a48ab5061fa3d5e6b9202ad09cab4f58ea52c15387b0f64d5a2fd2b48f8a58891d7ab05370f))
(br 65
(br 120
(k 5 7 0xbd042a6d6e57b4453848adc8cbcd5ec50f61ed4e1ed363cd3eb9)
(k 7 12 0x10111d7c8af888918ca02ad0af809292731d60b148884cadcad8e84e55b1d57b444655113711568af6883da6c4dc7582f520e798f59ca022dcf3948b70815797a205eaf38c85a87b7ac643da6ca2ade22b90ad5b84eb443050148b155e3444b94ec17a943286c14449887188c1c4badd73030c53456e5689f0f64f96c4f8c54d9a425a9f8889f98af572fd))
(br 121
(k 6 9 0x1115cc74314a70af3d8ff45ae6322e63af12223154a23a8b1ec8ca62bd5c8bd7f95f1b0ad94888ab4c51eab91ea2a692d18e8a71162d4f53dae6330f)
(k 7 12 0x31446d077f878a94beb92227aa9c7a8ff568ad5caec6a93747d6e4e61e262b721e8f9edfa475194c60e4c480cb63614987a22b741e664748ea149ba02475732d15a474695cc4460bd6869b08ed0c7b888889a31d4660e6a84da87170d1a1c745cc444db5468853c658a4b4bb5cc1de22e4329194c4b9838a923aad15a62ae4f69b7e9cd03)))))))))
(br 102
(br 129
(br 128
(br 91
(k 7 12 0x14e5fa9487a54235565297e22d4ec106722d4e0ee2c916a71314ad3daca54f246c55a36a77ca445f845ad54e4944ee4af146d2ac91662cc7f1615aa2d1e51cbf55aa44992a515164ed7e28e7f43c5991654d1656b914e2e44be36a7498f1355660aa96accfe12a83579470d577961a38d58ba433b2bd1689)
(br 83
(k 7 13 0x892e4a2aa4468b97789ead545548c5224f942c6c2e58a2d48f54c44459213985099325549217788dd351d153251572162b0439892a633f085a295f2f458a3ced3fb08a92ac0693998691609531b28e1e4618e66916ac997bc4ee2473f08b789732f5f84bd869111b52b048d8b547aa67a2a48f0651564a2f662b9242a2a6252d4351e3af1097d2d3f51f12349922629ecbd47acc6d12fd)
(br 139
(k 7 10 0xab16662c6c2a4ab5f91b2372f59864912b342844ae4b333bf43c4c52e4bf458f12e52622c8d24556c1092ae5562845c912fd59b542e5513f85da8432aacb3468b917244acdfa4745fc94494fd37cf5528f)
(k 7 11 0x314a910aab1255090f6290f78b049d8b33c65efd14a5988d25e7f50b543c492ae5fa14a50c45aa044acc44ae478afdfa6acbc7e85c9ed5311bba1c35542478c13541ee22609fa6aae495b14469523f91b4458a775593d16b61047aa4ee33c6c4691d77b556747))))
(br 124
(br 98
(k 6 10 0x28f1b1452d63687c1c0a71fea3072aab0c6ce22ad831d23622eab29d823c495c6d6f211520a795aa485498a4ad4998af9ebc52a20c95aac4ad564193f45ad53311)
(br 92
(k 7 13 0x1155145454583aac87a8aa723a1674717f178892d6a82bc9d97d151d1eaa8cb531839fc8d91b305078e8870b3519690798a34585aa60a2207560d563a354c196aa44be8a08da22b0a1e8f2b8a89d25420e8f2b4ce3a3c4c11e26086548d5460841d1d22f5968596229523688a2f4598adc5388716a4fd4778932a78d90f46d476a90f2631d08da296d489615ac6e0f35)
(k 7 11 0x2dc64838c1cb748acc64816661c1e3735085a2add22a708b5b898adcd5599452452116ef10c32d53f50e36514a2a44852d56f3153a2483a42216222dd0712f51d6f1178887acdaa2dd073545a96f1112d839aa1c4b788bc6924442d49153c6c1c5223f96b0712251eca3c448c6d125aade62951825452d4d60e2cdaa1232d25f211638bcc56ef5)))
(br 120
(br 92
(k 7 10 0x12b1d0a745e3b1b18ac112f47d0f5388d24c9923e2f2516a4752fa2a4a45cfe1ed8b11019d2a892fd0e4745fc944497f358b92523b312622c2c99aa248ea5ebf53bf44591d14e4ecbc419271fb089322d7e22e9dc948ba3f310da4ac7512b714e4a91f46ec2247472ee624cc9194997d16221762ed3b331667f18a91969450ce3fcad0f15659b24a2aee4b07)
(br 98
(k 5 8 0x60a841b49588895c9424e1e95c46926925a790b37e8b383848c9487c856e89)
(br 80
(k 6 10 0x11b1870710f5fb542fe4a6aa9e13d266228ea2d6a1075d96a999a9c46a88eb5511a39258b859c8d1111325839fc1826aa373d41eb2304d50af41a1e5dc1e928d)
(k 7 12 0x889aa12a7f21e8d839fb4909dc1d2ac911b41c4ab566a4754724b3b5b8a4a948ea55fa891172dd49448a510f5b87e96f0f1666752a240ce715592b458715da644eb264a49449533110e23fb5443e6a2ccff0724a8e976fd24a8e843c9592b74aafc4c8991fa244e2c9928526221cdfa7915e39a642de4ac94a9211931d20e2bcc9122c392cd48e848d0e4a19c8b98adc1ee6a4968a8e94728f1d98bf512a7))))
(br 136
(br 92
(br 176
(k 6 10 0xfe54caca70a9958629531d53820a87bdcad6f2f1511fc6aaa4c55088da1c43a2d6a1faa713ab732d1ca88ca16e62a649d16e912a65a5147f0cea9315420e28b116c52a56b07)
(k 7 11 0x12d4945b9fb310b54a90e0f32b49862ad5162dcc541d243f8fd29cb745a9e125525528721e5aa9c1fe5e87ade561fcb723a8b5f85a8f67f1cc399315aa2c3f96e8383d2ca488729c594d53cade561fab32aca7147b2adcca22c3f90ebb5f9494c4316b32d11d3f92299d460e59))
(k 7 11 0x1faa71fa5fa640e2bf4c838afd532523a8d86a8bf2ccf54954a5422d7e53d762924c91b354f28b5a85988f5d88f5acbc2ae8e83c745ab54fe16b1b0c38aa0a41e4a9d1868eaac978b58ea3c4acce4ad0e174b53b8c383b5552a115646c8e9473daad420a1338f68112b5391d51cef1b23a3daad5216e53c6c958f651d078eaad32c5))
(br 144
(k 7 11 0x8db1453a3afd092aac95c6d2ab704ea9ca12542ad4e2ad7f254c9fa274a6a4a535491df254ea36955bb24548b722d3a5582a5261528e91b4355a3717508af2dc2656e8baad8a32462a6418d4243cc9929ea9d1314f63a9592564c6d4ec1)
(br 92
(k 7 11 0x1174bd7e990a7a19dec128e23a9111f41a8e8ea24bf53bf497847566911fa950bd49a748b3283fc74ab22d7e17a6712a3fa0c244fd338feb30fd8ea8e8ba2d12b70fe5b841b26a61667f2c2b716a64cd4f62443121c244ce3fa849aaed1a0fec92ee4a494a8ad335254b51664a9fe3a48c4588d2d6c69108d5992b1d13246aedfb07)
(k 7 9 0xbb2ac9991a77a84116b713261bbd222648da25faa722e2754e2ecbf29e5e156a12cca78d8a11dea7608bb2cc99a6a0e291a8850d44feab83845a9c52d22b30995f94759833a44b54aaac5f87f24a914aa756ec9)))))))
(br 135
(br 89
(br 136
(k 7 11 0x950d2c50f54e91b12a6762be41568dc067211d30ccef146e32404f506778a37197ca4446cd58ca84a28a14092d19d56285254653a28b0116a50cf5198d89513d959259fa85aaa9256256674b49a1c49b5d833d25fa14b8c9ec8cb567eb9)
(br 120
(k 7 13 0x3f4f314e3f5073987b354f39f9548e91f9c892d95491aa7ed4e6a95895354fd27b1d4667646492bccfd9f92508992b153527a9a91f52512fdb199c8e9395264a19c9cadcaac1e329d08ea6a8d11ac924a8ba043da25fa4849ac951d79abc90921928c95667a4f4f927b599a88913662abd1f9c89ad66331b)
(k 7 11 0x8d24a7e9ec7aa4433a0e2745593a675b864af51f8d89d54c9ac6c46d3a2d443912a933b554319096ae49d13a464cf0725a4bd2d4d6331b48be4648ff46d370774de4aa97991b2449ca362764aa904acf5258db256f210f9325363e58a11b3b8af46d4e54d4933cbc3391a0ee7346caf1026797c5dfa2451b07548ae4969fc2a47ca455647c95cb572675b88d96e4e5fa4ee328923eb9285ab01)))
(br 124
(br 98
(k 7 11 0xab15e5383b8ce8da0e8155a1446e4246c0e6b52e439a9d2655cfe229917218de2265560ee9599c790eeaf418f11e4af1132664288c6d26b71394689c98d2e44c2ad0a634d8990ee5ba6ca710297418b71fe78972551fe7897297242812429cc6d26c1)
(br 92
(k 6 9 0xf10f18cc6c25af54893578c1c4a9ea2563a8a90196adc25a933d52280b54a4a3a2a65ac114950d362ad192a49b3992b2ec8ccfd0612b192a4b716f1f0ca958738ba6d2711)
(k 7 11 0x41c57c44558914eadc27296aed3a22e839fc9755b048d9363d49716e60a6cc60bd4291b4ca6ce635426622bd2bc33adc6a8b77ab050613657c44d52dc6a8b77ab040cf433695e27f4d4d6331b49911085489e30712254b547ab0586a70952d4a911949a66220955593b11232f18387aa74ab1e2968f54ea4d6e3d430c9378c648cc05aa2345b93a498814dbd582bf)))
(br 94
(br 140
(k 7 12 0x2428d94b4d4245323896e8313238a6d7220c29d325ba4c4dcede32f049ae5fa0fd4b85553a0c909e29315e8da6d3223e931728315e4e89d44a6d6f532428894225ca124b01444889cd7226a5d1cc57ad5e229c4b8e69b8d9ec839fac3)
(k 7 11 0xc13cc64c6c950bf548a72369b64c9409732a2536f5097798a92364ba6d82a10955c88da64a190bc407e9ccf34925e994a85b936997a8c326c1ecc35aaa5422964da4c4da0c7e936731ed73110b9888a72a43244ba24ca78a6d8207324e2e9fc95fa19cbf25a92ae56f01))
(br 84
(br 136
(k 6 11 0xbf23a6aaac466366a8d51aab5508774ac39d14ab07729d17a2c6cf36295945caccad7293095ad4e21454ea366aa1c9fa6e97508ab2757e1cc8ca7450a32d553b0c4a98a1dc635085c9ecc395a2e9b)
(k 7 9 0x24a26c4da56935c98ac117255a5a8d819c8ea5d2625a9fd6586d550c645b9822dcf3304448e7255f83bc9479a4ac15089311d1432f49b058b2108bae52612f53a4c49c5dfa09755a6cc315645ca2cad722a72d4e5257fa4d8301))
(br 74
(br 144
(k 6 9 0x1e33918650d64c918a50c444494264bcc12631a25e218c9d46d92b70af788af55864a9ce626cbb54cf31ed2f4089b0e6579773d3142bd2639c663699)
(k 7 10 0x2ec46cd550c648cbc42e492d653929b196a8ff4b51b58d6f010b73166e8d8bb2d4c5788670fe4d9ec9cadd72464b76a9871115e5d8f1445362ec9b31858e92f11ab010b96ac44e60fd8ca4a1fb194951b8ebc429dfa5bc042baf5236789735997c452717))
(k 6 7 0x11aab26c2147ab05366317e137115c9cc315827e8c5348bf28426e22b90995a95ec597862b051a93))))))
(br 141
(br 89
(br 87
(k 6 9 0x62cdd3f41c88a42f313978889809017c88ba02a126d928509fc05124851127f015481ec4499e6af144419e7f015c84953d24a9ea9d13210899aa4a9ebc497a6e29e7e8bc0592fd)
(br 51
(br 136
(k 6 9 0xa109162ce48098af927e314b7a7882a445ab1656b929eb082468e9fa8480ad65645d4727ea3a2e8fad46aa867aa929e245f216aa79f87ca4496a9e89ad68f19)
(br 143
(k 7 11 0x7ea0e64cc42d552648c9989421fb2f147a78e75348c642d4d58c9192d4fd232d59abc43b93f3bd128c91958c5aa1e57011fa34a32649522154e4152f5bc8442893112409528f10242a556a4c5010872ea9a2ac6538c6522f9)
(k 7 9 0x224f110798ae480a7a2dd0798b24f91074892f7ec641933f20264cbd4e4bd6e3e478ae44ab257a20e633bca950d94809017c8b71f254c5e42112f92e4a1101a3a0ea95a8789f3171e27c8f18cd1c78a327cc1d232d)))
(br 93
(k 5 10 0x10742ad52af908f8c832a3c43a02857ca4424441e628c9195aa42955eb2449a22b920e464eea1)
(br 69
(k 7 10 0xb913f7fc043f50ec920e6491778a028c8f11e721136779530108590b26caa12027c9013cc44ade42262f920ea3c6411277a3c056a1f30720e5d23c1a44d96e72465012eadd232d05abf4698089116ea3c063211e9b46448adc80bf5724044d8e2917c91911e9b26e4854efd0711f5364a87f95c9093d12b764af45396e3e66e3e68e16e914062e0655cb149eaa44050e53c667f11)
(k 7 11 0xa92e45cc4490902548bd27e26daa47c45727509b7c89529c2f62e9b5c88c92aff1de7ea9c465317eaf5124b49fc45530123278a02838c31a4f94781dd1b01202f942880a327886921df28f0ef80843c05f2859687ca32b55e85ca02f93f4a913d1967ec514e7cc66229122e2b8fd439174d878a3d4ec9)))))
(br 119
(br 93
(k 6 8 0x13917ac93e45bc64489265ec045b97a21499126b77c849add929512e1329749ae48ea4224e028ca2ea1)
(br 73
(k 7 10 0x952844e65e25c96d863ac524226d2250c647984cbcdfa2545ad963a25e9aa4632b9090b14b93a85aa548eae4c5338aca3a2324da66aab948be421c98acaa73985cadcb287ca431f89a9ccec90a79f9171dc870651e4b53267ea739857d3f7fa9cce2f4a113753e8ab923e42b152f01)
(k 7 10 0xa12e4489015a98a4c4c1404b75c8113014654e6326280bcd428b10a4c913488f38099225c799232d0b796c0490a02a16086aa5cb7031a44f34052f1f10e465014ba857222e53c0453b24232917c86d262fd80a5d7a9b)))
(br 98
(br 124
(k 6 9 0x4749fa6f010672d6c24063216b019c84b94f2b18254c06431f16148446b063a24d374fc45d2661ce602af23214f2b4e5e23284b93fb0aa49c92ba6a8a8127e95a656b11)
(br 84
(k 7 9 0x16c5089948c64182af8b88ca4c7eabe7f0123230e7a9c96551602798a71865399c53d2661a5e5612bbba4c9b8bc4461861a1c619de6e2ac9b23a938b83da4ca153895b044d92b405272f1119c86395a027b2222665a50c7495a7e7eb0d2f21)
(k 6 8 0x284aca32f1097489594e56b010ce30d2e23246586971e6675ac44205365792d7889188149abe0212b404d29388c5c4052623244bc4a10e6994a91915e5ba24508b588a651721)))
(br 92
(br 124
(k 7 11 0x4ccb52ec29e634d96c4b89139848a5c3196d371f0b0ad55222d6e354538bb43ad63228a911162dcc65b4dc4429cc639955193331934512e914daf42349ba288d5a84dcde263255546666af2229f93f4ac88a2e6e4b5118b864a1c5da5c64ade6626d554d42a34f959368cc54652aa88a5ad54886a98c4ddaa8d11e6aaa56a93)
(br 94
(k 7 8 0x1014c498a22809010e6c94ae332f232989011fa99c64d2445011fb312464d4e71997a2c80a624453108b64a57190da7ec065e9b11941d1640478a034741ea62448cb247ec043f52ef39f8a719ca79269989b79a5e567b)
(k 7 10 0x8b26c5da1cb71265b99c44666445e69712e9f833cac41e5a16e938fa46323cca9a5e8ea4c36a3a9712657cfe025844e4f66ac645a879a4449ad4ce1e6b52da8cccd2f2b88aa4246912d5161265b8914dcc4f1968c111d255faf11365496e495fb01578a29372f3562317)))
(br 80
(br 84
(k 6 9 0x3548e91d4b8ceb518279c845e98629c1aaa749ad4c39588f99d0764c6423c95415224fc5792ec190a8a1e69322c79a5d6b01)
(k 7 11 0xb52349b78a221768d17a579769b90a6478a222349b8096a15e5da346317644a6e424450148430ce2b54a826467499762228f41cbb619c49ba4a80a6d7b5922e1c42462e9b5e9172f602053a2d5e5da348ba6e42c91925d847b0d2109330e565dad52a30c61a3c16aa7459767120e4ba6d7b19))
(br 94
(k 6 10 0x11923226df24648cbe5264645499d872b1f2232b51368c88b5bc8449a32fd448fd48490a7ab554c04484fd398c1232fd119a9a469a901a38b2d85fe63458459139f9ec4f60244e332f2628cbe526c9)
(k 7 11 0xb53c490b0416e8990b242160264880bf464c8582af09180a331112108b90a4c88926b5126af7888f95e89222918089364a5449582474c92bc61c7e4230c64abe3225f210da5acfc61c7c9f9174fd82af808b50f25ac051988aa42dcb530e3e16e912d6221533f16e5a8c39c93f90c7c195225ac444dabe0227e9308f48b0caf14d5ac4632f9)))))))
(br 93
(br 120
(k 7 11 0x4847996eff0953e4bd4c9fa6a96f191728c85c8f98ca5cb7978d5232bd0995cbe48cace8f112325988caf66a07f969432509bb1c465625ab9267197cc1c3989596925888fd445261268f28a92b044656a4d52a92a654208f929fb4928b2d16b1115e5165a88be44c9fa955c9111454d4af4b51b073f44ea5a88b556717)
(k 7 12 0x22e8f3ccd522f072621fe9215eb94097a284bd4e5dec11ea2dd0711a3d6c71798b245ba0e6ac641aa26d730795a7e09b5cb562f112324444db05ea4cd2d049a5e5699b04a392d8bc4572f92022cc5995e5ec642bcbd97c0592262ef608ef0815785acbe23175cbf43d53a2027ab041fe8b7aa657e1fa79a44c95992d3e47fa645bb252a4bcf31e6444994665e9712f4c855d0cef60c5d4321))
(br 87
(br 144
(k 7 11 0x3c4828fd9ea32a71fa4c96e2dc998ca5426d82f51e21ed170ce3dbe5021ed521030560b144a8c1445421faa91fec162c74599362c67b2c61ed66f1449525b88919454b14a1a4654a858301112789321fa8960878903010f153ac68959846952c150b24112f13241ddfea95993f3c427e774687754bfd42f3)
(k 7 10 0xa95cb0519166172a99fa2f110f5888b960be445d7260854b14097b0bce7e8bae62247c468b38ec5c2327b548549cd4e0f681599110ce8bc945497a598f7195ccfe02fd08ccfdfa0fd9fc7de6464fd4d60e1fb1f445195e862c448ec65f22028b58c41d164dc8c58dfa17a99095b1bf572730672f48b5c8674058a930677eace2ef1))
(br 153
(br 75
(k 7 12 0xf92f5e3191722a6421f25ec65e2b70b98a8a13c632d50b73d4a1226c59085cadca917250bbe2ac111d909e2122788f124632bd5c8ef2f52160bf45c8b9315e226e789374cb14a1142959089107b26f1d62c845c8f68e8b96acad524ac7a9425cd1d2f5e82dc9b788b58cae4558c178b15f3111fe2fc778ff90a85827889513654a86220bd3be631517e5e8952a49b95c4572f3)
(br 69
(k 7 11 0x2f537150b94dc44284c53d5822863a51d2f23c78bf6324e479cfc549361ecf362cdc78d1e22770445e6b55091916b113c58a354f3132445aa79a6d721527522a7eb257e871e2445522e511222f14657a7cc1c889e29092f3fd923e4ab2227cbc58a273112328aa22f922a88a3244af5721ff211f24e5731525a9dc65deb7)
(k 6 9 0xb93c45cc444d97e2756f210f311d509732b88892a746098b372de42a919260a42ef0c55a91122243a4d7222a316233741d56455113156ef9)))
(br 159
(br 69
(br 126
(k 7 10 0x3da9d1262c85151493264217259c94bd12553a72a3d25e258cbd2425a43bdc64b3b80c5c3c65e14ef12e57a166f1126a98a797ae45c8a959b56771903cc0582465521e319232a9599015f8789646926440956a962931247612fc59a7698c657311)
(br 138
(k 7 11 0xc917f210bf1f2b9a18177a4ad5732b256bf54c44958a1648b92fcfe29d2229c95992a190b0498911508bf0da2849ca4d2214954c45315acad7212b50ad632d50c1222b550888aa4c95986d244256a988ad572f3)
(k 7 10 0x5160262b042466280b543fa8a3152325038ad53214e59942b56ac642e56a2fcb32e4fe1662454e690b595ae453be58a244b58cc44314bf8b895132f509995a844a942a91427c873548732ad32c588882aacff22ebf14a5491741556c51de4155220a7362a9d820712a6224e9e2525fea10ff3b90e88acde721)))
(k 7 10 0xc3a4aa42a6325089320d72d51f25e8b9549dec1111508ef2a572f307c873548a91f29955b1622152a7152a114a11af9558ab1cd52c56084c952bf1de1ff4954a85e7210d510160a4e2e2e430cb25c8c12e5f2c5888bd1871116ad58cbc4156f14a8b514ec1778951e31914f015e9210c362c4435622909231912655c05521a5111de46552932f572fd))
(k 7 11 0x50841dad72d517a26df22e55277b047a8935f92a1228ea4c835cadc959def30a1315263d454a84549134cb162224c3fdf2835b8ef1de5292f54c045bbd497a8441880cbce61ccff49a26c5608202a97fafc3fd521fec177a85e721111548a7112b52f4a98089ba3e4665ebd3bc4590149c5d724041071f98bbc80af429e0262c8582fd))))))))
(br 120
(br 87
(br 74
(br 142
(k 7 9 0x26e991328d0b3a5c6486a0650adc8cbf426e6e799964dc2a4cf177e93721f0d14b499254e4fd41c5d035bae49089b9fd961273d4dc20d232f122879292642ed66434309e24c837f923395b8972864e5214cc5cb7272accddfad1)
(br 127
(k 6 9 0x7cc3d012444e523071178da0e9908dc850f4989ca44b524b0f48506b70917c98a272f95a841a45a2314d190b2c3491a11a34cf5192f642f3)
(k 7 13 0x1114544fe328aad416679c64ba2072f9c8f388a444fd374f85dcb62e9191f45d159a90397bf45b9115a8692072f7e91f45d071fad120e8cad672206b73f4979fabd8084e62eb72c6fd41c83acc4e5255ba0f0329681cbcf94891127a4689b97bf422d0311a7cacd32344c542c1c46515485168188aae526242484d35323440d2e2e4d1aecbd06b78793f43c87a42691155aa428d2425ecbde73b)))
(br 144
(br 104
(k 7 10 0xff17691926819174de3699048c065e3250158c62c0e7626e9d8ebf47e8ff26b1d4eb2c87ac619280a14c549843e8a5087b4bd22c50a187a1458d0f2490a9ca95061434ecef011265f25ecb2868b8c5214a597a0e06b7)
(br 98
(k 7 11 0x26f634e458e3ea7859d8e6e9127e1ee6e26e7b30d220c39ea46722a4a10ca891433ba1c7ccee1e4dca70a79ea02649254f522ff8da1453e5e54d2f1ee76fd1121dc4ba04a18085151aa7649374f8c326eb323ea7c0d22cb11607948af429512294f248a2d062448b49844a2c2a9dc284793bcee06b7)
(k 6 10 0x40486a02405fa276f38cad446a3621de6405fac9112465015e87fbcc23aa299602515129964a9c4dd1a23602405124648da067fa3a3fc97bce32890b38f840d327716e8b97c056acb1967996ea1)))
(br 67
(br 104
(k 6 8 0x10f20303119489153f92918641cbe1f0712643d0643d1f81adc4e9035b9153fb2c58e3e4650f9da4640c41c3e5efd)
(br 98
(k 7 11 0x2ccf94351f12586c1c1f32583859b2cb73ce3247d2f2aaf988d2c9c88327c59a44f60912e57a54c449dc65fa15311435e73f27e194779ba0e13961be47cace9e7fc6c5989f2969dacc54a767f975e622d6e06553a2c7720e236a79eacd0b0f)
(k 7 11 0x2147e9524cb248c9fabd0654c9227e84cc650126a52e327ea256a23480a1af321b0746cfd64acc8690d0992065f038088dcd480c0cf94487ca072526a81c044be8b0d64b2c7999646d665ba847c8b51534588883be67646e6a41c81881bf4ca83c7c799671b26b19ac8f32f48b20f0313e2a42f506fd81d3c3f53e1f4753cd5216e655ed165eb9)))
(br 151
(br 46
(k 7 11 0x11b0d2d48191b11b4586b244f50d87841c368a5aa842f6b21070f40c326067b0931029b87af676435250a988a722f61f370838b8b786b268ac51fa48891ac8fd2aa910a12449d41c3e7632cc94dc7e9969d1964ea6e758eb441ac911fa869ee063e50d12e3f66f358e88b8f7494d481be50da289b244799ed5224c9d0fd2de3a8ca6a652328ea6a75688fd24488a3262c3c419234f1264190f4dd157ab9)
(br 60
(k 7 10 0xbd1378da1ed10ca3d8d109d5cc0dfa1871b40d234f0d146468a2e81b15221a25cc0dfa1524657ab907521506d10932157a4e522c587cec43592295421d57213649a64498f64ca7420dfa7568c74132c9868c18090d3259620cc3509170ea46c343a91a9f2a47ea22bd5c8c119649a64a5a6a2dd368f9d48796ebd21e8090164a15a245d0f43424e1f3720687a1a126b78bb258b45)
(k 7 9 0xcb11148b14a13448b98648e36534c981d3c4650620cc99f8a6b14c981cec808a745d924444c96f17a58fd0fd6890d4058b4d0851a2998b94ec981d142de2e7c82d57317172f90ea528fe5ac36361326594ec9818c91d45ba95a31d)))
(br 158
(k 7 10 0xc39bd14868fe7eb2c549fa3e68aa721a28b0d53b248ca8abd182659fa5e88eadc8d9fb373a8fd43d0ad11394890da2891a3f037e87fc645e907819077c9872987b143f51b6898a5154e4751b7f8a1196d13263e2f450ad430d2248d3ec51f28698ac9838bd21a80aa43e50d6496acb0fe1d68a5aa847c83dcfcf988a1a8db166e6b)
(k 7 10 0xcb19660c043ccfe30d522a602a116e838b78b9171193ce0f354f88eb0449a071126af35488cc1cf312641add7ab91e6839398f89143e3624c5ba0e2e2f45bc3e32c511725a8aa3b376099622e4e63e9ba4c8ca3a835b8731224568a9325a8ca0e0ed1))))))
(br 97
(br 93
(k 7 12 0x87a4225e5ef311e4194538c1c79a0eb512543c83d167a4344daf4a997b042a447c0c81a5c5488f81c1e5e3e44b60ea90ca83c0d0eb906aaa4a1978799aa23238bcc87b04d5979e52e1dc548f3305433d17a548c15093b2fa390f3cc87b550e087549424ecbe0ed1)
(br 129
(br 131
(k 6 10 0xa727c9103ca9c9d97c3c4bd3a4f1fa25efd60862ca52d4d496a6b4f0d625e91a56713c8d12e50e29d2b5fd155267)
(br 163
(k 7 11 0xc532cb923c50871628895ca5c4446a94f2f54829e5ea93f5826b152659725591e2a4ee2e4a50d1314b9318f67114232d8b3d4b87eae44f5fac113d8db154e7909a9fab94e8cb2e4a12745cc6d6a113110d52d5425cc6d5287)
(k 7 12 0x38895c457e972929287ec457287236316226091148dfaa70a994a4a1ecc1538a4afc60a7aa74967e12ed5306570f0b91425cad45f85fbf572355a2a943854a84355527eb44c517e122a968879222bf629c4549a2628d55fc049a98acb0c56591e23afd5fae52e26a274bf7eae47e90aa9042afd523c87ec6d1120295c86b2c514b8e93d2b2657eb054f2f)))
(br 135
(br 94
(k 6 9 0x21cbf284499361267124286a154e10a2fccf112529abf50ea909bc85e69d0858892f1364fd7e68c8519799351355c9a2a2cbdfa970f2c1)
(k 7 12 0x44afc19ca754b144a4fd41d52d13045c8ff6284651262aa48cbe5aa29d82931e627a9ba4a876a88cb553a6084753a5a8a997c646a9192a56a60cf52516607543afca7548b1aa60e2a583493384fd374f95268bcc8c9f26888ccbd3d54b5454b052ea11723164246c909199599c9d598c12565fae4c57c89b18b211aa53972791f290a7e27a5aa84b9aca1ca5a8697a5629c4ad73599fafd5311))
(br 141
(br 67
(k 7 10 0x135658fd5e8917cae42857a444cb3e44d9fabd5ca74355421f4406436d142916292d5c8a12569a947b687553895c866ec525a889fab9acaa4809113f8ce0a94f92311628a5ab3115c85ca028899d4219c7ca4596b5)
(k 7 10 0x4f8ceb917ab5222339373baa486935314369225aa8552314565522d632a10913d8fab95ea5c689525a8c5538d12729f9fec508cad5420e2449558a5d4bc8480a7a0ab2629d65b44a93f8b93e4d11963898abd488b92a45398a25d72bd1725e94765b45fa1354652ea10854bb4429ecb4bb164279))
(k 6 9 0x4852f2fc2844ad72bf79c345092f4ad7a344a12fdab192325f879ded0d4f5195088c9faa2cbcbf5c8a124495871979742842caa4b929a1c95afd8b11)))))
(br 127
(br 144
(br 101
(k 4 6 0xb53141fd2254d2659adc2749524d6ebb)
(k 7 11 0x16a2cc9b1a4f95e81529353ad4809a2bd12d8b8bd2a54eb30972a8b348b150b1b2662333b4f44a9a3394961e17a92c5c92ccc8ba66d15d8c53449b17617abb4dd4c8f91f5097a629a2932ce36b71765b8b2a929554822d6e9514e5fc0425e771927e0cea922e96a6a856a1e4c912e5494d5b825e46a5a77658c9a57a25cbd2cc8d8a4a5d7ea92ec4b9768dadda2f3))
(br 95
(k 6 8 0x3cc549928b8a892aa44bb463b3320e304d50a9609ab2d8b8d14750799aeca192923b436091d1f335277196a8c12a4bb59460d264a01ed834994b443da3a6acd5e70f)
(br 158
(k 7 12 0x236d116e3e4a76ab14465e654c4aa84a78daf44766616f25878933249589b24ca7428936ab1462af4488c93550eb38daa42a5aa16ea132da223254a6a137535bc6cb29f3075eaec54919b288da7f196a879c3c87a7f191e665c741ce3219d011424caecc99891f17a65d4d220599277795ca4d28ec6d2ab5)
(br 165
(br 93
(k 6 9 0xb741c839294c56ebd01c66a8b9f30749ae4609e6524d124c9b20d6e24c9b1ac8aa6a8ca0e0ea10c641d26cb)
(k 7 12 0x5bb44689725bc7479873538734d83e4d15c982549fc3e57a910b97c8839e67f0b94e90e674aad5271b106538b730536142c111950af446cf354b144d552b91aa2ddf287236272b94e89ca528ca3b1b3cd6a9549c3c689071a2b732d7a1f2933cccb5c849996b920e8d854a4e3279a856a26cb729c6a8d15ba361d60e29de6a93c864adc475a25caa414f1979a0e65ad52a8b))
(k 5 7 0xf30b36a8a4a2de70f08cb565a32e729f8d53ce1ebb)))))
(br 92
(br 95
(br 129
(k 7 11 0x1fcb78bcc47e8b7176fd8bcb415545c3cbb9795596a571102dcea8b548459772f45e629dc942ec8f92847a5f177e8ab21e8b15198aee0e12f1f65cd41fa8b9789acbc32e9efd4b87f23cc109397a86fd8b84ea4c8ba5e1d4659da2d6f1d)
(br 135
(k 6 9 0x2ec9b25e9296a9aa2c41e7622d7a2f623330bd7e87ca2c5ecce22730fd9a97a1fb354590721ab79d91725c45ade3a9324a3da5e8e9334bc8fcd53ef3)
(br 93
(k 6 10 0x95c441fb2d21a4fb2c5492e4f90f1199d1c21d2b8ca1a4ae232f1358a89395827e6697c34f91272b98c1c47898d0d82969458892d47498cfd2717)
(k 7 12 0x222405fa43511257157992521a50e2ec122efd445173f0a98a8a98889d4acc986a3a1827e99617afd32e321ce2232d11438bd10f0d5bd1c658d25e9474465651d314fc1d16222344cf1d0937ea223f5969f0bd3d9354fa1a8c89f8884dd9d2f8ebcd2f33))))
(br 151
(br 93
(k 7 11 0x143190b595c444ac65a7c0c26d4253e2226c8f4982451f4f81c5c1f2868f24accc9ac0e9e4da5c4d87326d3e5490d3c89699465a2296a444790703a796f0f9a2a844fb2c195253249da8c0e630723649895d3e221527ed3c4d53265344a295198c1e06194494f9a89259ac1cd10f34fc659687)
(br 129
(k 7 12 0x9322c22dfab507322e3aa913b5b94f6294f7ea5c25dfa29d521956e5b14a4c54f4f94e3146b0aa35a768ea4d5227ca75a8892228e8b33b05d1e5074f4b9c441d3e53b245b9615452e224b0994d12f889398fd1225a9557e97c44951839ce62263072dc7ea5e760fe65a7c222bd7e99697a7a74328cb9a88f955889956e224d17e87e87f445974f0cb3f9fb314e888d0c8d9173512a45bf56a41ca2a4d5287)
(br 135
(k 6 8 0x870c14da8422e1abd0a93048b4dc4449936556231d20e4388322d6e117aaa74c110e8b4d8d116e7e9829b3cd2f3b)
(br 141
(k 6 10 0x16e4bb2c8b8fe404914ba6c4e9a22961a9a89332cfe554659e73548822c45bcd2ebd7e83e4ba4a90e9332d6b310b62745b4d82fa2c4ba6d4226e2252d5122e5f0ca7326d2626a972dd971d)
(k 7 13 0x23e2e14c68bcc4cc64a3c450e435194454e24c2ca6b0d27719277113cd2f3f1f221cb78691149453d3b0d8388ca1ab721ca3c1d1623b6126c26e221a24da6a9d8ec34344b3d5506489e61553192a6889d5ea0c9122265a7e9e14a7912627cba4452a9d8ec652f33)))))
(br 74
(br 172
(k 7 11 0x1194749b90e4756f1b25640d2287c1cf321e4748ec3e6e19c8b43c443d91a4d5378ebf446d660cefd12b47c6e2e46d2b9b8672568ca2c9aa6e3ce8f1b43ad447ccb9c9333cc9b8888da6c878f38db45fa1365bc448da2281bf44466681b2c9fbcd0e971198d9e626a96bf62e46d314ae0e41ccb648fd24c83a37031078db2c968f940e6695c450ebb)
(br 165
(k 7 13 0x1965ba741270f8c8b324dfa1ec87acc935b89314f4393b49912b35488eacc9307b21d6649c6d6a6712626e2224de610e7b126677e9961fa8393140d118d996b322e8390e935a89b2cd52731075990328f1111159c1cf624d3229eb35b9254c48d9a33753c98a7707659fca393551e0e232f332c9ba2e87adc496ca7cc1e761331722e26cd19bade3a8b22241de651ca7c5c98c1d3241d96bb)
(k 6 9 0xfd46a2c1560e11b074592f3340c32d033f8b722281b2d2e4b4fd3cc9aa2acb5dd3c5b83456f47458678786723eb7818f332d7640c47e06b726647e06cb0fd9bbcd2f1d)))
(br 67
(br 172
(k 7 12 0x1112224560e3cc95a33119fa2c4ade63cc4fbf412254d1dfb1917a32cf34f9f31199a5c32e328891128f2d83aec16a54cae2216acb41cfd8fc0c1ecbb3c8cea39113f4459a24fbcd2f0f0b340e8e1e6a9091599ec59a06434a92ede69f88846c1c4f91a972444593eb59a846aec3a98aa911e65ad5f31b)
(k 6 9 0x27cb512b599e6a92ec8ccd443e6a15596be62206759aa496aec92a568ba3d14838bd2328ab45030b583be68e41c79a6e83c6e6b312061a30732df33b))
(k 7 10 0x26b1b43c6592641af449996d120e29dfa6596f031365390719d174f8294a77ea2c539166d8188d26da2c107ea8aa74587ec5d1126e4dca739c747988891d6e83ced263f48bc451b13f074daa46889b8b8d122e958cb9aa7e0ebb)))))
(br 142
(br 77
(k 6 10 0xb322ebb2361fa6aa5d7e25d175d85fa9434a5424d2abb5bb441a2fd2de1e276365db2426ed56888dcdd0f9e9172368794b0d24af90bb6a94ad11118da1ea7979330d13894e92c3d7ec1)
(br 82
(k 6 8 0x46d6a60a8460b44435824ad0d539e425c8b689665da5425e661cc60a4c9dace1e3048b92ea9262fd2de0635454b0576bf)
(k 7 10 0xa110681a54bb095598bb0bb2dd2b0365b2440606599213e480c0d9646c6596f21121459214d435aa6373d5088cc450320679a2240e36b323279a3620cbb5ba842de9eaa85bc0e7a8cb2d2ab52368199632d1b5984bd1e107174c8956acb44c8957e89d2a5ab0313a4bb2d7607946d2681996753548f996418bb20c8b7995508b94a7258eb2d581a556ed1)))
(br 82
(br 152
(k 7 13 0x4343f53ebd3445e879a44993f4d55da54306060f28b176a15e85db5495599a34b08b8a786ad43f632bd9f81e70d509a2c1142b51fa3f536bd8d8b53045e90160bf434506b7819452d42661a5eb05772f119798797e8795b88baed323f4b716e59a656a166f310679adda3210d1839334b84be02fd819073f495a2ed522e86b0576bf)
(k 7 9 0x3446a92ab31aa60b14304c5869156892f2dc4ad1c3450e4ac1d173316e2dda2354c12dd8a234d52556616f015fc0c434979aaa962862cbc59a34629a246566d54387eb14d54a92f126b50b29c6329d13649b0494a32d55fc3c116b58c91930445a6681adda22a66730499a06b71035b9832f12a4cd0397b558a18a9310f8cbcd7e97))
(k 7 10 0x6489789e71192a7192955ec6c5f93d17a3f9fb2f8db041e61e71b4aadda2608fd26ef30fd809e648c6d7a9723628460af52e1271b17b0d5b94921ac11f2a4b549792abd838d1354c10d54acb45165e90af62ebb)))))))
(br 96
(br 129
(br 137
(br 75
(k 7 12 0x1a256a14419725f87d2fc8368adc52a662961e29642a921a2a271949210a590aac80a430d2968f8f987887a065ea3ca69a1f4b92430d25f298884a52d5cad494a45218db144887d252914193f53c9992948cbc24653535dbbc25b0117e6895b3127a8fc86a622aa911d5aa0a89b093f0d12b66218a5980cbc9ed1e3605b96c044be3a5455596c44aeaa216b3b9fa3ea3cc572fd)
(br 91
(k 7 12 0xb917268a441338fa1ea13babc3447a8fa772e99c4888ea853a5c87ac74c99785397255878d51aa911224494eb933844b44b957a4c528a56887d294a13147cbd487a8ed1558a5285aa294711f2f55c83ba1aa115686b441b5eab957a0c3d5061ea5d0a597a8f0d3b8931424c8d548a0da2bb)
(br 83
(k 7 13 0x1226310a286ab32d226b17246d2f62a4c7e9431032f488c53f5728305fc9529629de2032fbd894b141032941bbd224752509354ca61e0c594d2c629df3b1de6294b439083d9069d2c28faac2fc4099662b97e99c9797212940a0c40a4d8a24d52af1474fc4ecbd861263dca51b628526629d1312ab0197a8f1b097cfd4798ae5fa27e97929a3b0dde5b)
(br 139
(k 6 9 0x4e848ae4c69f23c244ee25a92bf51ebb0ee18b213f4ce3f51e0cecb1fa8f48aac7e98a5e819ce3433f4c548a4c2964213c9099d222a2914686517257a458a2acd52b457b445d89d33ae5fa83)
(k 7 9 0xad13c4cd2143c65bf4ceab27e24e5ebb1962ad527eabc4bdaa2955a6591e2787d24441922998fd9896499a1e48a15763f44e9aa474a89fb315ca7c244fd618a91eb333f57623452bf5968f2664ce3a234911a25cbf6622349194aaccf47)))))
(br 97
(k 7 10 0x25f0f0912d4e2909dc689729715a658d12e50d15b5197c1c3c8d616c2be5f213b8b90712e4f30f838d53443ca0ab94b83a90b3d48442cbc5cd654ea905296b3da38328793ecc44f68e1e4489965f01538a920e3b94752d4f2956828e9155d65491264baa5a215aa720e4b86553cbd055cbf44bcaca3c355428a99e8e4fd4b0e62dcbd4911f36905485121652122292a426d48d654eef)
(br 122
(k 7 10 0x41cbb22a671cc9ca4441e72b50f222af95fc3c2742fa917caae2f2121a5c93b176a112f86b46421925ccbe0a0be2d50f32676930b58ba5e4ee1e8b5fadc8e8a8ae5f2434b525a4356b2f10f5597225cab6a91d4be1a794167214a57c5ca7117a1aaca194997c3642c5)
(br 92
(br 95
(k 7 10 0x97d244bd072dd1641c2fadd274b0d64991641d1739d0c0e7079988b116ef5a92f1173f27e97a9cb7117077ecc41fb15398a911565bbc8aa3a9695198bf52f4f0e64990f234468673aaa4ef26687add173b)
(br 130
(k 4 5 0x22a8b92f391fa5b8972de6731)
(k 7 14 0x9ccb44992f112533b0fd4b856bf4ef5396e2d51583cc42869f388893456e4ac54a25073452614e5ba24d12925267298c1d171d09f24caf25cba19caf25cf286832a5c5a8836a974809e65a31477ad67243c2d50f538791ad2ec53bc1b5063cade762941e54afd1deb59890d49486d3c354aeb14a5116b5948aeb15f2314b59cc747e8fd5acc4e213132d544994e4bad53b2f)))
(br 87
(k 7 10 0x8d3e60e4a61f3d24a314c994862ce4c986cbc20d6e12ea9106b7688835690125e9721a87adc55c5d8a4a50d3f44a50d87840a0c652b65ec553c845392921e18a6b1ce0f3db18508a956cbd9221aa7196891521dcab20d6ea10e686ab452b442248d1e61a434ab87849c6cab8bb16431d)
(br 82
(br 157
(k 6 9 0x8e8976a8b594a1b2f086cbd4e4bd2f21086a0d6e435de2ad5a1bc20d6e49d2d8a242ab20e41e3a2427397ca4878ef90c354e791523988d31526bf)
(k 7 11 0x2d5212524c8975a886cbe42ef0655395afd16e3f4ef398be1f47165843506b72369090d97bbd42569e48b94e2b5fa25ca7778832356f050ce48576196977792925ea741dfa5bafc244b59c91bb48fd2b2a4a522d6727197886a5ca790843506b7156ad1561dd2620c5f45b1451d562f856bf4c539a9cf225c4baec4ba4c24695d254353cceab0d18a943539cd7f1d))
(k 6 9 0xc503a98a7353c6cd515a509a23556e3458a1b4d13e4e33d151928a12b4f95a8d16a9293458b2f1a227aa716ea12b56a16e5392f1b1cd8b21)))))))
(br 135
(br 95
(br 77
(k 6 11 0x16e979a2549f42dda24fa144952f8ba042052d3d4931eb438b8f983aec126f9838938b9fc3e60e5b8ff21a4e902f531a2c899294b52b4cc2930d898f97acbcc625231c341ff4931b45e697)
(k 7 10 0xa93e90d345729707aa7e2a294b954852aa50a3d489a14feab1133d4ee44cfe3f52ebb133928f9a1862ccc4286740d0dea13ed116f0d223435ca2c2dd7225cb77a92112ef9434a5116b99d85bc344bd2e5bbe6264a44ee530d24a79c8452d6ea1be5fe93))
(br 137
(br 124
(br 77
(k 7 11 0x6290b1d4851526e29b378d8c53d65f7b0f59088dcdc629eb2fbd8194c55097a7aa5cc63b9749496997a3614f2f2668d8bd524f597a5cc65144bd1ba2a1497bd4ef0d2664dcbba1a361731d0c5216d217a53a14bba4c365e9f)
(k 7 11 0x1dc55a8a2ddab3d0fe4bd6ef508ea5e7f2ddeab90ab08ea44eebba18bb4688a9aa4bdea835bb44418ce20ca94b886d54b5242f53bab425d262dc6a8ca850fa5c9ea2bcf597a5d06c509eaa63e2a416d2641b150aa7))
(br 104
(k 6 9 0x12f4f4a8a761725ba9cb49d8ab46eb32122a968a38ee9b8e84db15157e8ff4b47fc75e617a3d4f72d13b1d97d2420d6e4b89b1424dadc97318454ae9b2dc52c97d26f6972784da1455a945db54ef29)
(k 7 11 0x25a29cad24a2865e2841955a5097432a4a89a9a6e52bd08526c3b90b4514e6285298aa2995374997897136b4aa2525691e751548a8a6d7a4f0ad428a717a974d98cb4aa2545e612550da479a4b514d9de530d28a86a4a0af8dadc54a5e7a25cb77a849892a2586a95389f156a96287a9dcbd27c1ed5e61aa55a3d41a52ebd12ea911b9b94b237374b98c7a9494ecf5869dc9ba7d3721)))
(br 60
(br 97
(k 7 12 0x11115a53c84445aa5684bcad723fcb953aa420d5a4852953af44849eaa542023cdd3e7f2a55a12ea114ead12e53bd536f9054a7c25a7aa2a474f9527f13e54abe6e18c83838850ea6aaa49091b9b8f59c921474f597d4438bf52ed1)
(br 127
(k 6 7 0x8b202a49ea9b1a2f30c5949f2809ea93142538ad5d9493d47a98b2d4d91b29c8db1440a369b498ad2ca4db444dbd5e721)
(br 122
(k 6 9 0x4845095a1272f5c8909a2afa18d1799fc4bcd19c88b2ac937c8af25ca1a2ca1aac9d95e9390b144be2e0f324d732f868b96888110a4baadf24dc799dca725c4baac79a06429b)
(br 142
(k 6 9 0x369533d15626d734908dcf5425691b2a58b2109b5698af908315a7b5793615e83236933cd4e284a72e441abc94a6e5e314ad14ea52869b90c3479906116f320d7222a3a98a83578c522b212e536d1)
(k 7 11 0x4990d345064b17c889265252d4465e9b2527caa68ba4218a43552a7498d145c5eca46898af917a68972314d14094386cbc4d8f962c850648497c35e6af14209b40a0d5a45c40953213e58a13940a0da209b314a79ccbc29e2a5492f2186845c40c858b3925e2dc45a9c9790c354a2a4d121a25da22a52679cbd733b)))))
(br 144
(br 46
(k 7 13 0x9ea850d42a2a2aca762a6c6895a0814366e2054ead498ad13925e8a8eb14d10bb978bba1c3506284ad15a53c35e6af1375252d4d90d284ad3152614e4dc34a2ab44db45e6ff13612f4518b3710a9cd4d0615ec526d2615ec5284ad1165da6e862dc978b5a5e6e2dd37a1a6de6f50af22a7f2a55a26ca91fcaf6882f5ea9b4b844a14f508954a854ec3)
(k 7 12 0xad314d115a344ad8a84ba369ea84ad1430d4294362a6c2f5494b536494ad3152616e4b936d179bfc2b5e62b6861e6d129d6e0ab29d025f6283da5c4e52f31d4c40d0c9da86274ad28a5a4ed434bc9f2eccaf34dbd42a54214238d24836890d152ad25ef52854ec3))
(br 97
(k 5 6 0x1112a4a49ea80af43d6730d172285aa8e832a7ca126dead1)
(k 7 11 0x11110696cdc5698a68ca49cc345e831502838b8c5a4841b15f286d143e50611740a1a2edf2834d9e6152930a725d0268a0c7ca1a3298a9b9dae45095a5c98a54a920853155e214c54dce61a284c515ead2e44298a9b7c89b18a6aa0da31d0f3458354b962c4450be52625af907cd14d52e45cabd8b1118a5b90d57ce50608525e5af90ca5153a25d731121a2e65a64ce536f5))))))
(br 141
(br 137
(br 75
(br 124
(k 6 9 0x2228eb44a593642c04a39012ed362ec9f4050b0d2671521a8095ab513626e1a1368d2d4655c84ddec9bd44ef56d5429885359724a51d514fa18d36c5)
(k 7 12 0x2867b110a956942988ad94898a5afd80af4978a2cbe022a4c52dc1f4b9a3a6f5188c3497a6ea392f51e1a0757e98b119f91f23a5161a4a51d406a72f2229e95394d1c3162298cfcd64bd1523a9ea5b0116e1d5fb113cb443465a4749ed2d45545594fe220d13abf4b71e68095a52aa63e5652925a5493f0113eac9ff1d62c84265e6908ad2ec50bce52554a50535d9e69931622ef))
(k 7 13 0x3e468a1a7cc446889b344f91f34b050a7e1a688d12b5f2850d1284eea98890d1152153ed1155314854553ef965cdc549f2284770ee216029326ef368adc434f997a7e03ca7c7780b4426c536d2a8a14556d2a8aa6230d13e13e8514e3baa63b2127e26c4d98a574f82168b01474eef99b864a4c64d4c3ce1a7c84dc05a2775babc21aa18889b7c90d1525e90d3b886a9e9b77a847789126caf3bb456ebb))
(br 130
(br 97
(k 6 9 0x569a2549dc32d3e2b5524b511689fc1fd5a15aa93babc508fd68a5c7ea1a2032926f595e8ad2249715aaf54a9c869a307)
(br 127
(k 6 10 0x2b4b940495a724a45695f394b456d1602a90969a602bd16e4e54e25ccb17a54a9e0228abd28aa95684b94aa962c8416e891a4a99084bbcc7b23e65a3652d1)
(k 7 10 0x32c54a845ea428bab45389f22e4222ca98bc04809920ef01569961e4c922456aa54f0d0ac8a554a7cad9b8fd6587322e5ba4e02d120220288a2c88a062e22f1126e8ba57015497332c6593757c0413f3745d37118685bca44f95a2dceb11688316231725a0e71712d62a5e221d6729f1073f90745d5e5b8a14baa40ff113a88d5bb469eb9)))
(br 144
(br 97
(k 5 6 0x344ad1a2659fc468509dd52af03a9e5a250a5c569122a4a250857ab452c04f2a7)
(br 127
(k 6 12 0x9b1de62b2c77a4a62cb42a4214a580a6cef508a93bd5a1df1f688a93e477cb43e5271f62a5c7993112725509a224d8ab70a9cc53fb28f324e3ea7)
(br 87
(k 7 12 0x45ca192e8b8c92a480b154e731362dd174058a152975690d192a93154e930c954a2f233cc8096e5389b404548792d51665a24152533c94aa10ee4fab44589f11a3c87544a2ce627c44a2d26c50ea5298ad19b87324e2f1d)
(k 7 11 0x1973907f50a645b8972edde5688f9cd4e1c4a12b596792be05ec06cb379182ec7325e022ed27659792d8ba6c116cb5a8d11cc8b13ecb628ad09b9ae5a0f29749b142dd761ad2ea111618a8b88a9c1ce6ecb52911050c362229c318f337b2a145091153a9429ce65094f1599ba862296b15371d))))
(br 151
(br 97
(k 5 6 0x80aa480af43bb44468d5515430d12e888a74ad523f57a15e7725da279)
(br 142
(k 7 12 0x111222a912d4d8fd2a4e6314b91e45b9fa62964809b4aa98a80aa527170930f25b8855496cc9b487f2d6622d4c532e721dc9729c2e526b73142d345575421cc29cb72d98c933ca6e230d1963557252880cb491927114d83ca4d5ed10cb5c8c54d89b136b92b4c53982e6aa75214b52aa38b1526f9)
(k 7 13 0xf962917569113e61a809cc15a64c366e26cad0f2d1808c52b47cc0464c354e930c586bcc0fe930f2738b96e0f235a4c8889b6298d2e0bba7880cb5114d98c8f9172230d3e53673094a22818b92b549a24ac46a6df22861a9325286bce8ab91e6399322b43bce6a732cf20ef39a9c49adc398779fa9779a657218c688ae92ea1869013257b2303fc36be2f43fc3532930a186bcd3731)))
(br 158
(k 7 11 0x26f0d1119b90153cfc94a2280c5c41cb7508bd658779cd4e45cef4dcc426e9b54854abe2e0a95098aaf03dda6029b2222a55ea78691122eaf68c74808a75497a51d3768b0c9f9de4d90d8393f26f111119bc8d5e136a92229ca0e445399bc3465b463a6b)
(k 7 12 0x5d97c98a9422d4265ae44b8a745bfc889014c5427c9164ba6c2d5f23e58a1fb17222ef5c9433f47fbbca915a4dbe60226caf1227ea5da212ed13be62730bd9882a52ea1152a780854c042be022863af962880831a9cc5459031728a7eaa572222b94c49ca62ff2025c8e29bc75a293202988ff958b93fda228429c9788ae4ff77bcc809524c57a1373725c4bc05f21114f9fcaf07f2be6e7725da2c3))))))
(br 126
(br 93
(k 6 9 0x226ad2222e60a919310ef3389b4408d5fae62a2f52d25b1189bbc8885cc45de2b64220a6ac4c5c89d6ac45a32f11d68c1c48496afe3a1948886596afd055c88f32d2f0831f5a32d0b996d2e2717)
(br 87
(k 7 10 0xab88a02c51054552eb925280992a71138092956af46489f2a58a5c92956913808b9b1c5c5aa4a1cca932e0222a409532909b5e9154753e54cdd5a1cc2253e8ea5c8eaa58b2111f4de228b9014765e20299a5ca9152c54562626e5ca7cad8291d1948eaae42d1)
(br 153
(k 7 9 0x4dc5ca42a92628aa26ef0a989936474a4c549b96f115cb441059ba0e9b98854b463a41c8896e83afc344cb98a23055ca2c6897a7785eab4bf528779a22a4d15fc543cc569e5a3115c82e57ed18e8bd3bc136ab196b93cb448ec862697)
(br 159
(k 7 10 0x404c522e29c79a24d1262bf88ae41de549e5218085eab4bf98917127150935fa0b1f25e918bf4c53b79c45722b4c5156d10bd5689f62a944c5de548ab689f47795247c88bcd05455a2b98985491347d722aca9222b93cb458697)
(k 7 12 0x11d065c5c80c7d7247e6217ed132e3a7311547e623463a15aa51a2b99d8a5204ef345212f536830d58091f129b8a03175c92f096a5ebf5cc5c5cb463a930ad2e6222b4d18e868c765ef32025c91d445a23463ec30ad26d7a1f5a222490b14d1408689df314e84fcb44b4ca82a2ad13bd7313)))))
(br 153
(br 95
(k 6 10 0x27c8b5c936d129288aa45c93626e5214a8532c5ca8662ef08b08b989fe1a2e5a2222b954c1c294b968886ae516b71a2172d15b8b9173115483da84b71fe98bcc5cb2dde97)
(br 130
(k 5 9 0x13664a7c4daf4ef2a426cbd98ab4889115493177ae45145687f52cc572286839a4889ee52d1)
(k 7 12 0x2b4a196eb9172a90f55095abd1eaf90afa18ce4b8a9838524c6ff08b4db546aae56ed10b732cf35c8d12b45ba6dfeef142569964d8889eaad284cb0f29b3f89b32c2b43cb463b43578792843ca6c285feef4b85484dbfcc677a8423a833bd42d15bc842b4bd344a99f84b4a168adc97318970f59087f25df31d1ea6587cbd4ce4bd1d3e16ebb25ddf13)))
(br 93
(br 144
(k 5 7 0x1df3f14244da2b71de568ff475a23fe4a524cb988b71362657e514f250d0deb17)
(k 7 13 0x10710a7ac5c98c142e60a89cfc5ba0e222b93d62f4b088ae4f58ba0e4b4f522f315f88ba0f318293f89dec3556e196b9344f58b8d1838ef1dead1deb93460a344f925aef4fe26910a4ca62e14268add07958970ef9289b136a124e861f3437aa224a5971728624e57075f8778ef5e952ad20e263118bae49890794b460a17a689df294c498cfe2745))
(br 87
(k 7 12 0x16b4922e7cab4f522eb912245c41987373fb44475a229b377ca7f130bd2a55a2b5175c891d14569232968c1427e3e2a44d906d111a4d84dc451da19529f09b508b77a89b20da28b9b8b715a26c4fa0da22ad43438b8ff1944dbd42f4a927e6e50e2ead0ff8e8799cb469609f46952a108127e6e4dd0d2051a25d52ad29e7f21)
(k 7 12 0xf6d115af90b98b84fc4d9679d44272d12b6d679aa42fdea106bd2a5422a4f95c89b44c5ca4c8368adc398cb26d06899e6ef121469de7f9ea68833c15720ceb95f8ff3bca9538b90f9569132fd7217e5ca4c8344cc3689fc61a2652572444f3a28d12b642a92225c9fe2b6262267fa8441ab4b979bbd2f3f))))))))
(br 126
(br 87
(br 104
(br 142
(k 7 11 0x2029bc6c245454d4cab9136618652ea7440cbb4e9671493ca752e1149da5ec95b82ac931bd61a2c0e2e4444bd266f130c52751b8b93515b150b725d1254922c59bc849aa8647e722b29cc5ec62fb439093954420d6f635c9218d9514e4670738fb2d3a2bb214e42dec7490f29c8534b8ab548cb39d666e95)
(br 137
(k 7 13 0x40c3da033f2032f04faac7b9988cb24226065cc065e32459919419929d097418c9404f6b9192ab9f885464a8a9207b2265e770ca3ca7e8a25ea73587d9c81a1e3244dae65eb710a5492d4bd76193210b980cbe07170599365790846e42a94559212f354561e1ec2bdec5b46e0337)
(br 162
(k 7 10 0x1035c90f0f2549d53b39c7c47c96a1c19657569e62254c9f0b6649ae2f3d22e0f32d878459e42e6071f08581c5d0f9c83290a8720640cd71747c818c3193033cc6e021ac8310a651868f90120d0a4d9e6232f1522a454b263e25b534bcb1a7e2e2a447cfab91523cab62305)
(k 7 10 0x13f47c83c6c979214bd3a1969541e362a625c834fa549c89b8ca228da072f1921529f2b62212641937338cc15734f11943e7a27537908879159c89d8ca544895a0c555add9321a989ca6e8127242a069d09b4aae65f3b))))
(br 92
(br 128
(k 7 9 0x27d5b0f1673f23ea7c0c45c4990703a79178ea549f87320c5da4c33ace2e1459aa3e8914543aa2ad19220d0f4f81cbc25d374f85b2f429cce4d4f6a99f8a92ee2e4744fec227687a7cb445cd629d4f33835a24658f6652bcd60713)
(br 136
(k 7 10 0x43c87cbc97a7c4166e97acc25c6b10e834fa5e1ec67081338a72ead4539058a9956618a7b3ccb094c6292b19126ad54cfc05997d555a44cadb097725e9f0309bd644da3ea7c149b8bb96c4d3e4dcaaa745a86533ace5f17)
(k 7 9 0x2a7174bc15b1f41c2fd3e0a45d033cd3b53e5f2905f8291797859a2f2f9d90f4fc4b9525dc5e27190b53165e828b340ca7ab240e3a950bd2ce9f0510f5e8932ce2e2a71f81cbe521073343c4195219d673f12f87854c4d2f9fc5e3291)))
(br 100
(br 128
(k 6 9 0x45c45e372f08518aa98ec849d842b14ad97c0c1ce2e4f8474e6a7548ad11d11256d165ea7819e44fd524be061670f46c87a3e97c0e8a8727e486365d9452ad1b54855cd60713)
(k 7 10 0x45e332f25e449174a55a45d2f62d149fa2f1312f8196665a724f539448cb27e8dace324a48ccfc94a731710594c0d8a9114e40d134745ba6e8bb2c81a268ea9d122a6b1c5c92c0c99a3681c4d1d56897c5c0ee8b29e5f032062051b54c4c97a0646e269116148c758b21))
(br 128
(k 7 11 0x4fc8b45c65c0c3992ab316681c4c2ad2b1d11b4dd669909790849ab4cb8b91b598a18cb2cc5ba56b32927a9fc6e069123224cb3255138b861ca430d2f1b9091b2424aca60628aa78e640a5c476420bf2f409e490a26ab54b14949522921673f2b30394cbe76194972a497c6e26bd)
(k 6 9 0xa4a249512abd2264a81965f555eab428b110e630c6940c855a44c8da44399020f73755c448c9864f879237595684bc651b4889b8f31b26eab8ec858aa9)))))
(br 84
(br 92
(br 136
(br 75
(k 7 10 0x4fd031862fce230d0e671038e9aa0c649ccd035b8aacb61e7927e1e70f4d8a494f8ccfcaac3d8614d269d25aa289fa2f598788953d6f1b0bfa5887798f34d90f21e80cbe761e4bf13a1e6d19ba563a8b)
(k 7 12 0xb723e6711646c8b07fb3a76879173f4391b09a44a2d4e3bc619194cc8c913494391353cfc226931733ad4458ab24cce21e930a62fb0c87a6d0e12a931a244a2d6e1171b1365ac3d03539e487a063d90f61861c3c22e9703979034765a09d255a281a1c45ade661870328b0f22e7ebf))
(br 128
(k 7 11 0x4dd3f13f97c6c4be1e44c43cbe7f3b07b9f87916667879298dc7c3d8629ed2e2268ead4a52544bd139fb14ce5bcb48997e4d48ca5ac54baf425c8da1c79a58b32b4d112e46d0f4f9793b0cf3508f4b96f2d898494ce45d2d3f08b53d157f03)
(br 104
(k 7 12 0x21c9587c7c2562e8aa4c0ce569e4a223e871e5aa22d1f4ac0c5da1e0ce5dcb43cc678797681c752a177170bb96c4c4b47981c75aa13f2d12d5dc5d1f8289d0ce9523a30c933389f349e5058ad243691a4cd3f1596ac3d1b8f93346d3f12e45cec21dab2d34846c1446b545da552719)
(k 7 9 0x29212f1f2f69f0511a5a8ad41d4f438ab1869740d2a2f5034960a912069d90740d1bac97f6108ba5845bbe668d8ad2269f9f824cb33ce973b10f9f9258da5b134089721cc527e8dc7c99a2e20b719fa4c22ea6618c54baf52319))))
(br 97
(br 104
(k 6 10 0x43d1c38a5c96c1c8390f0e33f4b846c0cceab087cb4794392d83846c0d0f3388ea552ed50a4a2345438bb273038385f9c43a9f4954ba741c4ee8389b1dca7a552f1b)
(k 7 10 0x43c538a73152f3f18a1594392e53c7e7f1b16a4fdaa2ad1b12ed54a95a12f33c0c538ce87838a1e674bcfc21e9729e7f1b62c444a8674fc9d14f1b56848cfc25cf233c0d1b62c844b83dc0d0f3c8c52fcbb12f62c0c5fc3cce47c29e776295b0313653af63701))
(br 137
(k 7 12 0x62a6c43c9762cb412f43ab448b15261dc489fc6759cfc2ed0388896c0e028f2663152e122d125e063457614ac5176193334b60648b44ceab062c0cbb8890f40c1ae5abb68b544b8bd5da42888a3aec5261e4b9769b0c9a4a327d68a749684ba457a15a68a444b66f1d9084667e4f6072f25a81c760215667033accbb5aa1c16d6aa70ad2d421d264db14ea970b54a9033bd122d55a68ade231b)
(k 7 11 0x8ca02255aab32a6979aac51665f911237216291918a8cc4416a8b81a37011aad115a6884bc6d8b2116e4b8b75a91934556954883553362a5c2fcab275a30f09d4b62e83aec25e024b64229c9788c6d371d))))
(br 93
(br 92
(br 139
(k 7 10 0x9522c68a74274954994f44d0248833a0a2752a9368cb4a184a686bfb18d12a3012029525abfa789ac06270302563b4b398a5b455125abfa78a8cd468cb626cb14b2fe52297131234f968bf26d130b513a95a889748d3e5f11)
(br 131
(k 6 8 0x12f11b5994b08d98a7d973502765f1d22a8dcd5264cd232468dcd596d12524c66a10f314a9513442344a996a3319795134497cc57f03)
(br 163
(k 7 12 0x4c59688bbc1564a93a8b09d5fa1c45a5e220bf194fa1952a46a7c44d1a9d22a91a268710e91a3654d6789a5d96d1186a7a6256871275a225465262ad15a4c92a4eb44ce44417e626525e94a62ad3450f03)
(k 7 14 0x4d496a22d109aa5b014451bbbc0c4b5a259d4381c3c8084ec651346c564ca2a9263491d4585bb3cb452d1711689012b422e622a33580a22bf34606222d125f038791b0c649a0688cbc8892db3c4dde97))))
(br 104
(k 7 12 0x8aa3291d1c459194ea372f0973552a64847add323253a40c2759696c848ca55231d156354324ab4692a40d327d3386a8d2952329113e5589121e876aa665a254c91035b92e9917a9b0cb4b899464c95ba463612da49224bc8d27cd543a644aa2a24c9b21dab1925e10e3ed266ac94ec4c4691b4b88525d7a55840d1e6723283c6d5a21e25e5e83ce441d265ec653ac3)
(k 6 9 0x19445e5245e32b512f8da528caf45e9033bc97c5d5a0ce8dc4c81a2ed511b89af6029923221602077a76926591b2757b190ce8dc0626c9)))
(br 92
(br 129
(k 7 11 0x53d0729e8158420f6d488bfb0ca405721c974ad2eaa11621ca73cd2e921128327cad2269127689a06c3110571667f0ca5fa2e2e4a44acb489a1e45cd50e276a3a7e5b11d3da2d4e063164812569f2d46c8b4bc04404ad17e8b51d0e25e88cfc4aa744ecec12b1d4497e8b4b959107434bc7b10545a24bf2b54e2fca5a2e0f31)
(k 7 11 0x8995a5f96d0f80c7c25d0f80a4c8c8878884594e33c4498cd63608fa931941cce93067a4c461eb321e204952368f9488122c4ed174b1270f8c887a369332e0227689913a5a5c599ab0f06759c6e23170f36582062293053c046aa44f388a2e7e08b244814bc644b9194751625d9731999014c48a88110e953988b4bc4636ef))
(br 100
(k 4 4 0x242c5242878c54060713)
(br 128
(k 7 11 0x11b25c4c6366ac0c87a3615b1b81a644397e08bb2e425ec6c59c3c458ca1cc8b5e88eca498a7b1b53c0d12a530c4998679996354ce2cc4c98b139f913878cb2cc32e431d242c32225ea43138d88b96e7f0d5266273f04cd4eaa47513b0cb41fc9789a3a10ec3476522b4b325d331b10e5388f0595b94f6f14f3f2d9172dcfe7926252c952b2aaa25618ea2e0691)
(k 4 7 0xef8d89f204bd4b82b52f1b81c4c9092b1d)))))))
(br 129
(br 84
(br 97
(br 131
(k 7 10 0x21c489cc439455f99c4b5395452a5f9452a70f12287b567af906acf4cea784b67a730a19e99e8e514a7ab2a28b935431a76a2a1172792d65f11087256522565a4550fa4857a56721114365e872fe8ad1)
(br 106
(k 7 8 0x224970bb19e5656a1c46d0e3152e4551f44c21d7262c6e8ef90f227d4216c38967473b8ad2850e174c52e44b522954bc4455894cfc475232f167473b895c4444ccf294bd0e1c48711b21e7b8ea552ed1)
(br 86
(k 7 11 0x6b1e494c4c5454551e2251e7254462d15212be5e1e513256367704a5115fcfca2d9e4a51d25444f6405114842e529a8c4d45979451f22d603478da1c4951b1012dcbea29091b2228dd1c90cbe3a25f210f3014468aa7)
(k 6 10 0x1dc47e42a70eed114b87a9e59ca7257779f8af10f5096a870ce3ca9c62838b14ee68a5e5e1a315254b512b1dd2e358974ab168e314d115612ac53468e7714243d7e275a2870a162a9d0b11))))
(br 92
(br 136
(k 7 12 0x1592535552456d44459265454f16b553dcb45a8b5388d625ad506783a8441e5ab5438355a32d8984762a96ccc5d8a145d1423d16b55fd84448972dda25f8b52fc798382d52f4f2244bb443896aad16a5b4f307498671743da0eb559d2c4b92521c95508f25684752aa11e60e10e955f88721e52666794148eafe2a15aa7d5505107499e67221c528796ab443cc1c5bafe5a59)
(br 128
(k 5 9 0x14f21c2d6c31349492913059a54bb1d96a7225e5fc7e8ab708d1e68a237454e56aad)
(br 104
(k 6 8 0x28a96c7438c54a28bf8ac1ca8895968798ab542fe0e14a711756e2355a44c4392d4aa5ca2a268d6aca447443b56b20f71f978d50f61e5ab154769739)
(k 7 11 0xbba3cad6122f2512251c2eddd1d28a25455a8cbe565fadca8887ac8a158462a4b51978670e28b0e2bb5fc1c2c32d2d52207933adc3c92a4ecd69714b296a1a2967a8a1e5624cb32542ee8e8783b5455522234b5b0913236a223c9321d76ad26a96a4a4b6e253cb741c339154b65683b544fc954215a6ad2c53daa83cd6a21c45a8e26b23e94a4a1ab472b62a870676a95b1315a5b94583afec2f9))))
(br 137
(br 106
(k 5 7 0x8799d66a127a56a442b4bb4385acfc62cb523110935b894a2a96a1d6624576d1)
(br 136
(k 6 8 0x6895aaf294629029110e2b51d5092d0b71b5aacc284ad48843ab57a2dc9313a8768aec4fa3a314af3d922ab)
(k 7 12 0x2fcf94850107b4552d29496a44af55b444895e16b2910f215dab45097e2bd5a18b45038c753556d45f20f729435a207b29e7e1ed5f450c52ccbfa28b396857d149ad455a81048cfd2d5aa3e032f13a14f5121c91338ad57842a7e2be2f457c8770cebf2dc8693aad90c9423e97adc3f89748d1da23144a56a48ab5f207b5b94f4504390b695acf42a71f51e8b29059ade5f2d808a7c744f6529ac7e431b)))
(br 142
(k 7 11 0x11ebb2cc7108f2856a6a9a28b1426895b2108f355a227aa12b56a6487312ed5629ac5d85aa5c6499d5616b072dc5aa3c3bd6e3460eab35516950ab628b34a97e0ee4bd1b4bb164212ec5808972acd515625aab5ba5488896c1d56bf68a941ad4256917444648ab88c1cad628b72228396f4915a3cc04242ab5ba55a2af)
(k 7 10 0x2dc59c444bcab5fc0425e5e83b14888bf8384aa2d6ed1166628b368b54539a2314d18896e1f2c5122d1166629424351568b260e234c911a102a764a1b2110d43a424aacd5a29ca120253921888f983b1442a0e24d6e445072de922227b0f2435932f80b44888c99088291a86c84c95392f1e44bd926b80ab68aaf)))))
(br 90
(br 92
(br 131
(k 6 10 0x127391452232d97849aec8b5f93110e2b53b11a589cd84a5cc51a0f245d2cbf38d0c949617c88b2fc1c62b4b98cd414f393c92ac5)
(br 136
(k 7 9 0x15b154ec5ca28ad246c2a3a1c8d9065d8bf4591729e96710cb8b92f0ca7b112a7b2d2e53b144b90e45845d265698865a1c979689f88b97a769712f47a9c32d3a32d16516362646d96a1ec250c45cbd1b12f1232d4c50e4bb2e96ef)
(br 106
(k 6 8 0x22c912565fa8445a362465221e5a17e97236b0a1e6af927221e8610f3912f1d778b191717047cfc8b5fa5c44cf245a1e6b01)
(br 101
(k 7 11 0x9194a7251e861c4585f298a0244d1b3fd1e6a4c48fa370177a1c80856be63e40448be69e236b0be501a38913e4b3ce50162821e5f0177a5c4191e1c51657831c744592e4055e8d9a857a2c9ca5d8b17)
(k 7 12 0x18a15e45c066b1710da18f94c5019a9de871f211687808f562843c05de97058501a2a732f2273f538a123b61142b0be501a39358b8731fc77a8e870d643a5d331b1619a82054e2447ca050f4394877d1453a2e89a5f358088bc6c2397e478835393f46d0f43988a5a0a5394b43d0c539618b92f80cd447d1b80bbe72ad)))))
(br 100
(k 7 11 0xad4a41265b569615b9970d1214c59616f310cb27c855a9d20298c6c32c5593a8dadd2a4a46596f2162a44658992dc45e6a0cb4597b2e022344696e2de1b2123a234b7a2c055a4a42dc8558652910a76596e06b97d155b01048a9d961271729d5a2456f2162abc4e59621caf15ecba1832d2329196a3a0e53ce58a25448a628b2bd6ef5)
(br 124
(br 98
(k 6 7 0x5f50ca45b92f53d97210978d89765a0ec31398d87b909423d47b2b49794529f398bb2c9c92fa2c1d02af)
(br 91
(k 6 9 0xad143516530128f31142569554a828b0197a631b89a4456abc2f90e1974b19641d145d917439092d21c9c8ada1c851214f2111f94a1ca6a551348858686a9913a59769d2bd42f5)
(k 7 9 0x46d3142a8489ab459d5a870bf83894c5d0721d5a65bd440586354cb12243ab6262be0e285010aa98ab429d9612e46d4f1356a4432e8ec331cd44c52a46c5387765a441132f53d96af8091b090c6e2691102af568a1ab50707fa1b2dea8d)))
(br 128
(br 87
(k 6 9 0x264cb0eead13256c5c4351b4c83b964244ee9910e896586156a344a51b428911e5964a43b9e55ac511d8b9179d88715c9088ba29965eb7)
(br 97
(k 5 7 0x1128725c28421dde8965cb494a7262c6c59cee1de9aab50e79)
(k 7 11 0x11b15a6596e2de5a8d9aa892422de5a9911a5b8fe5d9e422cd645c45d0c45cbc50e2e449331b9084a686b74443d9474f56f1b4a894ab456cbcaea5ed5444a5c6cf235465932224995bcb456a5e888b72bb356a9e43f92e629475bc6e26910bb23c993548b8ee43b2c38a9e861131b23c4392ecb28ad52364bd1b90a65de0bb8d9aa872fc16cbb3b8c67922d6ea5)))
(k 7 11 0x950cb57a26ad296710d24c513978958e97e2555ab7121868872366927e268ebbc20626c503ba2f134894a32d5e1965d91691294e251d0f11b4a91713a8dd1e269106a9e5065da9441abd6e262910796a84c8bb3cc6e622ec8586a9421d3a3cb0dde12646d2ec30f64090d3489194abd8aa1)))))
(br 87
(br 91
(br 104
(k 7 10 0x11b07997c348e901a28c52555624c955c87b46c97a1e809950b2d11d4a89332c9ca0e2e4e63e1728344e1f152221dc41c368612a52aac2949555c762e101429951b05fa29592c883369010ca8342c365e2ae3f2122a4bc8dbe65a05fa9c5d1f25f1b90897a0c499064729a20d0a89156498931ecbe50d074bd065d083a1a0e8f8b90966597b2e5223e1e4c997c6c458f64752f41ae44aaae7291)
(k 7 10 0x20c2ac799088090f90aac25f0d90a0d420f24ac0522c51214c844c853a3d52211a0da9344c8489a7290a458a24c9d568911562157721121558f665905435066d50b24809072730f2844a9073cc462a21e88a4d3a075438be9310e2e925444839eb393687acb5394aa0c41d2f65a2d22b9))
(br 98
(k 7 11 0x202cb07aa343ca244051d8ba841051a0db1744b2596102cb14252a0d5b2112e839291024a4cb010819c84f8de585031790b2453d458881ae9f1741e72b9659211033912f167130d632c860244da32956a4489a220d729808cb64887b441e52f01968810f301122c904aa04f264b4672254a12448692f889018d9969712243d42a708d65864b2d0222c459271d8d8404ef1b192cb55c5e4285)
(br 70
(k 7 10 0x32d3aa11664bdea45cf56595a4be0e910ad41d2548be410ecb2b523010cb172928cb7a9f291a28811ea3d572919c8a13d4cb2b443c1e2a086cbc53a2ea7c6d66990ee4bd4e4962ecb2da8ea1a59ca70f317a2ab642c9)
(k 7 12 0x1424893acb0f54c8c94053965ae48884e96490a1a8565b4465a864841657351979394849d13ac93bab41de36599a22e424515a8b45320811949d97d44c9106b90d1418832cea3671927756c5c1950e194a14a8f217291454569425cd459221c954bc8e90e3e51d4a90f4a42b5721ed3b1d97d45a307))))
(br 92
(br 154
(k 7 11 0x5fa0eb0942285313cc541f3132fce22c3075089932cad41e629d097b2c46d2f32a6432a02d525ead438d532c4c9aa56cbc4ca5656c6d2e53c89a64d53d4ad8b8a2cc4a8be44e4f29692a4b44e6bf1b43d660e91)
(k 7 12 0x22294a63154b44bbbc25347898d5287075f853e2e4b60e514d54b88b46c3291b2d43cbc8aa3622e4b956a250cef96c4c46d5b05489132fc8d12eef4ed841b4879e62a21d223547aa0a264d596a44a389f3562ea7a262b50e186952fc4a68f13a8c54fe10787d4443d318a9e49c898a1c97c4e6687a744552d8990746d3143a451a2231512f44626a7a5dde59))
(br 104
(br 97
(k 4 7 0x95a3ab410b395689d6aa0e8d13a4e55aef)
(k 7 11 0x8da72ef0ad9092ab71aa2744c9924ed14d59789722aad32cb790d8451cef8d917659215b9432ddaa6f0ab3556e1266aadd0a16f4910f5b86725e8f298a929292ef4e8ad25e869aab72750e25ead0ad2652f1b08ad1cfe2051a4eb2c968794b54d5592f51e36b71298aa5a4b51a5bb55231308d4e84c9424a90a7f10e8d83889a4446a75aa43c9092da9c5c89832a650a4151348d1d6ef5))
(k 7 10 0xb72645b8ad4cc4cc3242226b748c046189d7a856a444893af55bbe411d44d5a9180891122c311348bd5f2d51215090732c42add2a0a7c6d0e5fa643b88d2750ecb04e9dd2a1dd42b78991717f07122cb12250addeac9))))))
(br 93
(br 135
(br 91
(k 7 10 0x90be4c90bd808bd1fe485ea13c7789a45f23fc3babd52ad1362429d7a95e4f4951e6a9c85fe107532529089ec85452d5f23e521869de26a10874189092a9b0ad418a1c852aaf8e82bea7217a9393cdfe0fe4bd2d41d4c4a4d55492990894a14d5969de26d1)
(br 131
(k 7 10 0x2a4a112a3c9513891143ae44e4e24b50ed11f225eb31432b14257a5af91f3115c9110ad2150ec310e97abda34514b5c8c99a8a1868c92b45466a4455197a5ab97c8bf0af9a92d79cbc57d2da31d1728686acae224e42e6a32b1726acb5f213b4b4cc9ccd44e5862750f2b0d59a8d5a3cb5a2f5)
(br 121
(k 7 12 0x2f42267725c4bad632a12325f911568d53baa486859a1c869de2624246a1dfe435eac908b4652e0baa9232af232f543854cfe22b904d9231313a6abd4ee1ea910f589a746184b4fa53899722049d2e536791219aa329509b2e53abf4b87fa145cc4489cb496bd50ed1)
(br 106
(k 6 9 0x3e4899ff0109597ef9103195c84ab0c8cc4da32d054b45861869728a875cc44245f244446ce49c88796896be5394ed0da2f5)
(br 86
(k 7 10 0x7ac5c579397f8a1445213e5ea61dac46448be6262a68eb455e1eb0d438f51a2475f277a3890bd62f431722a626173112a821d73112f4f2136d1595114e815d2e2cd0f6728a7757cbc8b88994c931fe634b8af20290af44868b11438d109568c74808b57c90d68c4cef1b)
(k 7 11 0xf940492a02c920264a84619217fa26d1202509ea5e95210ec31434ebd5a311029a5e8da6c474f54dd0c649728889ba18d12e636478b826d722325cd445cc04a288196b46272f0936496a1f32d445731b438b5222bf11946e262d52d4457eb917e8992f41b452e99))))))
(br 104
(br 131
(k 6 8 0x215352524a5eb330f5a18933fcf599afc548a2ae53e61c1495a62063658e2b94f86d23624dfe254795c9fc126799ca463a292ff17e27c933cae5ab4b)
(br 91
(k 6 10 0x2bc9b94a0a2735390852672ff35697170cb41522245362550549c6c578a5a55218e89cd944869abd1ab497fccc4cd1ba387929b2d2524749196c6ddf13)
(k 7 13 0x1f22e4f530d13bbd0d11226d532c65bfc8d8cb2271b7788289abe51989c6c4197ed59fa5c6aa222549d6585fa0b111334f899a7d3acb5c9867a8a13d44cd3ecb89865ae4f53fc4ce228d9aa9b30c65c4d2e30cf91ea6186723d731126689b5427e6627cb389b2d0f470d5338ef8d8a4a2345356864d5962224763665d2d2a172d512639b2d7e444ff0b988997318287ac4457b2e4317)))
(br 92
(br 131
(k 6 11 0x45ca52d4c49493144491ac9315f846cc60b17082a6d421e461c16232b0cb48935439174ae0b1b12a4d9524c61a2fc912866b33050997319a85095f49cc44a9520cf5f498c7119586ac462f4b)
(br 139
(k 5 7 0x4145fc945a86d5fa64ad35428491a5b2c599ea4d8b53d46a9e69627e0a16a65d2d7f11)
(k 7 12 0xf91f224d6a23d523d4e21fc6a9e6b52bc56bd6a215aaf3d5229885697ea988cfc7c87c95e50c6c5fb549abcd119f84cc98cfd42f332d1177a5c4c9316a8f911e799f2917a8f908ccfe268f0f92271925d331b0f54592ef3509332331326ab313398c3424a672d54221d1348be44791a508bf25662ef6582fd533f09f30cfe1e4974d94f30c4cc5ba7a1d532b0b54397ef93be2347)))
(br 100
(k 7 10 0x11723c8ca622562f1b28ef30b524663071313fd0a7991d3fe0ebf2424650d38a0e2422434b98a55fe57883a5444e8e83c6522cb24299a62214838bd5ba753645c32e36b723298c1d222dd0757a842fc9b4692a5a94b11abf0fe41d6a95988b31f3131e645e0e22d6e95488b741d42f5)
(br 124
(k 7 11 0xcb434888ff24596952222369165ab444ec248986a1117a1a221fe4ba2e916584aa269112a89a856ef50a3ab586236284ad65d2d217f8122ef99adc99b2c4894246471286531b1529091948943258989128511122ad0339c666cb11394a56b77aaf4196ad2fdfe27e8124626d5)
(k 7 11 0xf51a49f1df1d1eabd14a254b77a9861dec35e89b244f511ba9bfc46d2e4cd535bc4c83b0c838b77a86927c79a369711b77ade261a425e37537f986b58ca84ac8a3c6d3f7f87995a6aa1c77ade262b5172de4220ec328e83c7622a9))))))
(br 144
(br 121
(k 6 10 0xad3d44de3a4ddea1fe1674b8d99c4bcc69722e32a10ff8c84acf50d2267fc65662bd5ac90bf868ff8c95aa9)
(br 91
(k 6 9 0x488877a859215fe6314a21dea4e5fe12aad2855e83276264a1244877a87cd344a94f1b7f8309329557a4c324f9a683ba4e3713)
(br 86
(k 7 9 0x59cec889cc1f29312e918dc4c152674987c88754a4e36ff12e4988c99d662ac932cd222cd4312659d2d0e26ea1be4e6f50e625267b38a93d454c443d50e739bb0c2051227d421cc817c85d21c9f1124ca55260ec43a549f6187b4444dce72f26e8bc6d66af)
(k 7 10 0x59a9446566af0408e6c549966f512623a93628899fe87598a94347fc041268d808ff54a9c10ea959986a11fe2bcc3a28b330d228eb150b1b0a52bcc3508c3548474853fa8461aa67a09948c748eb0d8a2144c937215434309724cb31028b2ac734cb15eb11))))
(br 128
(br 137
(k 5 10 0x4b433867548992b52e21aaf42cbc3e4ced50859e810ab31dcaf48a8af994a5b1b)
(k 7 11 0xbf2cd11116b7272d5086ab672888214ad59ca50d978f90ad9790d3e636b318a569e68aaf232548b325e9ca548c87ca4e56872fd3215e8310e9356824d022fd164bd673b6aae47c897958a5c65664448f9cc4ae226726e869f2af5691106759a4c18d2ea16ab0c0ce3991757cd55a093a594b57ab67213b9ccac9cc65aa4a5391265e8b24a55142cf636ff))
(br 136
(br 122
(k 6 9 0xf3374649b94945e8a992965584194f2fa295106343adc5465ec59bbe445c49986a8be4b33f88b19c8b9cc499f36f8c8f90f922cb3a5cbd8ab9)
(k 7 11 0xa1464d51f228459ab47cb168aaf1190f246d2aaf7cc742ccbd46cd547632628ad0a16aa3b19315f215a21d8b3723a950f2314a1224cf4954b0c45cf34595120f493f92b2fc6d4741072fe97513d8bf79d255211b19d6695a0f4b12af3628732a42367b4aa5c7ccec7cc7632b9))
(br 124
(br 80
(k 6 8 0x3d43d516c510b1b1324298a54c1c30c919490d46eb2ad1598691330cacae632d512252d0e24433a1c86abd06b7)
(k 7 11 0xf52fc236b34ca543fd32c50b324c83abd3224daab915a619fe3151b0d257ab6262b421d32568a5cedaa9320e56abd7222a8cab5ea810ee44ea28f88dd455e22620e7f43a4c83abd722e4b72261268715f135ca640b325477a58b2afa8ab6322cd0711da89518cab44194e20d2a89addea91))
(br 140
(br 80
(k 7 12 0x1ea9f17a5ba0c3fde66a87f9734b628bd5b8d554a4c568b98388eca4b9798b944daa8dacca59073ccd552d1b5997a35552c310661966af086a1cc62fc5e953131aa87498274b9a8cbc4fbccd54182fe968d98c54b5586970b9a8a362a51d8385455954ae4a8a5a50d52ff6a84d696acc54971727faa5e68b)
(k 7 10 0xb90c3798b96abfcf515a6a9e68e91b354f37f8ad1c5860b35ebfc5998a56abc569e6f56491b0af22d662b5032f10759881498957a8ad20eb357d2c9789dafe1af35cd44798f3539073cd6629c79a0e8dacc39a3ead54897a0454ab5070b357bcd7291))
(k 7 11 0x1073cc54907598b31aa56aa52620eb357a4456a0e116a979a5a1fd1722c56a5483acc1760e6a95aa94995f510d59597e8388696707354fe3cd07628f310e83b5552a11727a8c53d52208959972236839e6b362a465223ac5149498ad57ae495bd6a2c9))))))))))))))
(br 129
(br 101
(br 120
(br 131
(br 92
(br 78
(k 6 9 0x5b9239393986927889fa951fab50fd2564649d5197c949294993a12989094c6963f43fc36b249d3130d7f35)
(k 7 13 0x2ac21e6a4698a315fa9f26a032a1c649e66a7d2343eafd3e17f35509353f41b47f4d4fd91d3d2abb09f54d2f9292f5164e515fa21e6a0f251d0f3524e8f88791d151a49c3de4e23f4743d1443cd4ea27c2ca6a916284e53d93a4493a46fd4aabc21a88cf53149dee4d452e6a992850e2657e444fd293274c52ab5))
(br 97
(k 7 12 0x911429d11a244a3139368874894727272fd4eb4450a6a7e8488f25092938cd498bf546bd13d1e53e27c8b21d4255909518a313e51942871565088951a74509561d49f40546719a8ab1594c66aa34685193e8d275fac10aaa061294851916212a1439c64e147014351a7ead4919fa1bc3cc8d2224445a856a2144a4e28d0ce4fa2427e6a3688d99c848f26f5ea4546c5)
(br 132
(k 7 12 0x4d428e6b010579d66a4d53b0d0ea4293110b0d14e51a5e7c9f45790ea19ab045b859a1a871464f9f45d9664890ea19aaf49ab5480912202af21d4226286942873884c92301262aaa7a3fa2429d0e40916710878097ea1939011c498a243d90643a856eb5064a8d0a5084fa8d121394f48a3266aaf17a11d3e37a8d22c5)
(k 7 11 0x4952a7baacb709ea5442b44a14044fb1546bd25e22e7a7bad44d54223eb73f5a24056a0f32309191acd8a1945164a912026092f688fd3449f28c9164a0c7b8c934522ab101a792f59e9253c2456b639ec8e4eaf))))
(br 143
(br 87
(br 104
(k 6 7 0x1932119255a8c5590e4ba445092a1e48725522b7082ae52e565214f52210f2d4844752e91ce53a1d4914752afd)
(br 68
(k 6 9 0x484b51210cea3649723cc5112b434056a8d2dc1d4919ea0227d82485056489f1067c93934a5572fd0fd4f87320d2a28d9249d4590966c5)
(k 7 10 0x3246096b010c6a12543f53a4689aa1d224aae4254ce52d2353b149396e2856a6089127c48a55212cd8a13e8d2544a9f2915ccf449cc6324b946880b2427e0a4aae5fa20b354858a3145cbf4495925c8b97e89162acc5a8fd5ca56c249cb72647eb04252914aad4246524f966c50b5106fd4a8fd59ae67a65)))
(br 92
(br 75
(k 7 13 0x3e94f4a8f2c512a4c53d82c9c4a927292fd968a1087acbe66a2845b8b7979b47eaf68a0e2629fa9f59ca12dc84a5a7ebe67a6516e234c53f4b73e67a3e53e18a4696e7ecb52a8909f938955b8b72fa4d5f29f7eafc82905939052549d7e9052556ed1)
(k 7 9 0x10568a34ceab08d3f50e93927314416561acca8d33a7c12aab2fe4e2fd0eb5082a7cbf9389389f7ea5427e6627dfb05098c9d3ebf3390517f3513e68a346890524a654f9315fbf50e14b33a2443afd6e9d))
(br 127
(k 7 10 0x952fcb717ed50bf98af4559315fb444385f9a27e99d560bf4e9052fd12fd53b0428453a260a1cd2a1aaa1064cc6ca26aa3cc5f26aa250e0755392a7312979a1c835fad426284a0d6a244fd0f9a3a72715e8711393891a6760892a249392295648832449886748b258aa3)
(k 7 9 0x564c92432b16a650b5316428912e5b921234d555b4429c9f6289f5e91b5a8b56acf44e8672dda216e951665bb459227a952756b1d17e6a89ec15824157a5253d5a89d24421d12132835fad56e224519f42ccbd51a458b09))))
(br 134
(br 147
(k 7 11 0x1465093ec12e45193ebd17a4256a10f0960884af44f612c10d22bd325253d84ad457b26e6650874761210950ad4c16184c9564aad42d959555069d28e3ca0a975ccac4d6120d240932a6c256a10ea4a9b09609920f29f3044cad447686a49572d72b9aa7572bf0754b95e12e4eae44eabc86172971865ca74af2c853abd0ad1)
(k 7 13 0x324d18eabc474ee415a225ca2a1e56b91355a982629a221d72c3099304234cac9344264ca264ee0f68d11a65648790eec9628b768d155e2d460cd4c56184bbcc274ee43d0c4bb146895e2fd3ab708725e5627c9728aaf274ee13b575fcd5720b511e87b99945a9dcbf2af2b10a5aadc4ad42c584cbc8e83ba7b1d8d87997641a8461a3a8499430d6a4d5433155e77172d197843c244688da3a5e8eae656f7))
(br 128
(br 147
(br 95
(k 4 7 0x2f4b51731d10a6a82f48197cf497d256b09)
(k 7 13 0x53e6b0915e23b554954908729d6a21d5e17a5d212871e52f4f328b93044795e1d48d4b90eb5448a72bda32f16a578b516a1b572689ae3a0dac10d643af44a4196cf2f43850af423e5e94a04d6b584cf4688bd3450a324d18e82d6928917a55d6b3d18206597a056a6283298cc55ed3e12a30a1112b5618d52f495b1445ad52235450e7aa7ad440b1442b455f21))
(k 7 11 0x5e8895a94f4ad8ac313d4ac6a96a5098b4f61c6c2856a2bcb54f4d6304b5324d151c746496a194244f2776289aad42bd4e1e43bc852ec5618b52dc98b15724844894657b442bd325c8af64cd4b78e8b92f415e43ad54e1437306350d3eae23c3894ea18ecd4b72463283ca5e562d4913bb16132f))
(br 146
(br 147
(k 7 9 0x2dc4c89950abcbf0f74887eabd12c50bf4e9390959cc755ed113e95a7211268ce63ac114e5b890a455625e82a4289106d15797ec906d558872fd3e18c7f25e53dee9ea44fd3455e4752f292f70b24aa6b050869aafd3ab9)
(k 7 12 0x2fe6b574eae490a8a31522af1455784e9fc8d5ca1c608af62a9c1729d2be3ab718a284d1304c561935142b707d46b063a1772f057977514696f1d5cbdc2e4d59a93da989113a609923dd22470a3609bc9eaae861ee9d2cca728c284debb1ee4751a62aae9e1934f20b57051d451a3044e93d11b394aae4c97e98b6791890d9ca71aa5c98262bde56ff))
(k 5 6 0x90b0c4163690bfc5f84bae52b1d1564f60a142c39085553abf2563b27))))))
(br 90
(br 128
(br 150
(br 147
(k 6 11 0x43aa7131fa88afc4b8875094a2928b1b53225c8740cbc0b6b921d4227a8990e6508197bd52e4f5567b17f2b1354f516113558831ad5e4725c61a1d0291091aaa7a112c34be3628d132fea6bd)
(br 131
(k 6 12 0x1722e69e8321c2dd323bc8ebf42cadd4a7314748d4b4bcbfb18a298aa1618a52850e8b10218af521cca21cc35ea8c43889aadea2ad2217e99285727f25ea5a265b94f7e8a128c1ad1340a458aaf)
(k 7 11 0x48a3457b147e8b99a85ca26485eb434d65e4441fd73232365c8ff2f77a1cb392244e6a3d4a3628b1aa621ebe8906540bf4c58f891212237214ca942465ef508d1765e2a699234815fae48d88f9b5728777a5c2fe3a2fe3e23c7b11e912267a994bd97adc55845bbc32bf54a2647b2455e294af132f55b8f50fd5794a4bd727a9ac52a8d2e223451de2263eb90fda7c6d0f47)))
(br 145
(br 147
(k 6 10 0x11b42502186815e921a3cc4aa8b94bc559ab21a7cd490aba2247a912a3aace49790e1328b11e4bb0c4251e4ba9486a1eae21c1128b31a94af53d2414244d8d47458f52950222c5ccd6814897b3d)
(br 67
(k 5 6 0x2629aae4849722e4f577cbc7a88fcc4a7cd5728d15741e6a2e5fa2e5dec3)
(k 7 13 0x20eb909153c741727f12f4f5225c8fd52a2e0e23aa523a91538bd2945291a9eae47aa12205725d2fd2f630f2242991e42acd59ac25220994bbbc98bf54a0ee8f12f2fe629aa7a7f06d4d53d3593d4c5355fa5d734f0205eb39629fa52d1d06b285ab4f9aabc28c285392f935525394f4de2ba2e0e1317e9dea514a57a44ee424b914244a8c84afd2ec3)))
(br 165
(br 87
(k 6 9 0x226978878f89ca7a1dd2253c5e868d23a8390789859a362f350489f2798d9179a8a2a7246c6c488f646ae48197947156469031747e52c5)
(br 75
(k 6 12 0xee5e9ac7e91177a9477a3e1ee9eb92628888b8e894b16122729ebbcc51df318d9358b91d2e462c263e730a1978895191f5fb0c2865e3f6223bcfd8f8ef3f636871824a462d1e3713)
(k 7 13 0x489dca70f25f94e730be52986a30a7399868b23697a1c1de991723ca3459a0e91558bd51839a454e12f47e5244daa28572791fa77c6d0943895d1c5cc5c8497307458dc1cc3bb0d1620e5f0c57a94a6195d46244458fd4491d489cd4e4bc7e98284c7c4c51a7ec6d0f570aba64913b84bd722e6631144d0946d0e15398c4c45a131d0ab8ec6e0e7f)))
(k 7 11 0x44d2146a3a4d5490ee176459950f4597a641732f3593508122e8b2f43a5c8d88da264e4c53515e7a93584c9d46263450973dc9e2615e5cda45192e1b48115e774cd165e26b1709755e6b1f0b73be8b2f17245830e529ad5c438e6a73c8872e58230cd584c9d7f55))))
(br 100
(br 152
(br 92
(k 5 8 0x20c7720e9927250c838eec53bd32b307f7b92a48aac45838d9c8b938891dd8a10538cadde97)
(br 122
(k 6 10 0x1eeab434ff45c424e72f0f245d162065a436127bb1416f4b97a2e3fd15435ef4323a2ac9791bbc4292a978592160a7b95320a7bd34a6cbe1327)
(k 7 11 0x83b1483ab422c49cb74495a9d0c520d5a44a8c4ea36459ee9534bfc16e9d12146851d9cb7b28a37cbfd1246c34a74a7a2aff4a8a5c4cf912b271093b89d4aadc89d0d5a8713a2cd5649c8f91b2acff95adc2de3aef0ab5ba4f074a84aacc8991b4269691a9c40a5d8a91)))
(br 144
(k 6 9 0xff2be3e12eaf21e2605bd15278fabe92ad08d244975785ba45de25c4ba249189b1421e5e91846a662bd0997a47613b887958629de9397c519094395f67069236beb715e8ed0d5b0d)
(br 96
(k 5 7 0x44c9cbfd1d087aac2493a868ea721174d84c3421b39939def5)
(k 7 11 0x474b93d425451a0b0d7f8874157225491a2deb390b23687321e1b0920e49e1a2730d7f90508725e3e83ca5720a3a991b297a8aaae50d3d6122e44a52d8f895ce61aff44c96a52f525a97c26c28120e1f2878f84392f1f44eaa07189ca509b084aa0e89ca49ac258a50c4acb47ba565356189893cb440abcb8ac2f7a1ca496be47ba2697c25ea91))))
(br 124
(br 150
(k 6 7 0x16e10eb783a844b8fd438975f8fd83ae45b8892fc5cc1dfb3102ae427714790a1e862244beaa98921a1a456ef5)
(br 165
(br 122
(k 5 7 0x44d2b90917a1a342668622d099882cd5445d0c45cc522b72423052145d06484c12055ac5)
(k 7 11 0x25421dfe57ab4b9098ab50e4bbf44c5fe2b4a18483549131ab55eb716e2529ca24ad578c325641ae52ec526246caf509822dc979591d28f3518b2b28f313a9352dc7eae47fa8e425ef31489551212856e62caca18a15b98b2902850e6ad568e7bcd47fa8e7bcc55b13048cd626227355c8a12dc9cb1612244b98e88708b8d9569126a7eae66307))
(k 5 7 0x60d0c47d727acbca2cac508b960cd49aa8a47dfa2de1331)))
(br 96
(br 119
(k 7 11 0xff2561650d97bd47a8ab449421dc8756b0c25d275c8a4ae50d61c442ad0d2b58610e51ab5fe1dc8b24e8f21c96ab2975c8a31464392f6712e2c286cbd328b7ace45c8d26189cbfc47912c31232fd162348f55ae4ea0a526481978d2f5418ab2b2970ee43c8c61cb5233108da5e731dcf715647d2f39a5c87a585fcbc9ec9d1f10e3488761cae0a10e83a4ec324f5329223ec2a9cbe5b09)
(br 98
(k 6 9 0x2bd0d21a9088955839aac868e6974cbd420d461d51e469b43d446ae5560e69153841d13948f59ca455e2e5132429cbd52e811552473d28c84d2e0e4852f49c9ca428109793a65ea8b)
(br 126
(k 5 7 0x113222a491f94ab4839495551d88ae47f91341d228e89d0eeab25c8b5c90714e43a055b31)
(br 70
(k 5 8 0x30d1347531090a4461cc502ad083a268122e524d44ba048b98ae4294a197eb9418b91dd5b0d)
(k 7 10 0x4762622f214e5eb4b25298a7305091899397f88744d0d84898a136f23f5961850a1c8f2ac83a2c45902975c9312e4ad12f43a844e50997887aba8e7bc34c73509c965ea424aacc4f5448730e641a5d722e441c3484a72f536884bd57a4a5090a1ce61a4e5ea2129cccc5ea0e63052624c498c25ea86c8ce24ac84d5441a565691d5fc349c916485e65949cd4c798f3246cf2f17e8b84bd4c727)))))
(br 92
(br 136
(k 7 12 0x12717624e7ba3a57052568e9275dcb4a3d2ca484892b2d1224ad2d8b071ee629395564f0d2564264e10e4797e1dd7656cbc4392e93cae0a036a5e574f2bf4312a204ea50d4f5d9232f12b2d88747968458fe439d4ad12e43a444588b439274bbce461222acea7f1228b1e64894356a1c79a5e96ef)
(br 152
(br 95
(k 6 10 0x43a84475df611065daba0ea43a2e2a294832ee127108b4266a26b2b9388b12d3f916bb0b3aaf553f9171d77a643b8f73f92e4250ead15a235760ee9d8e91d41d16fd)
(k 7 12 0x14745c7b9673dc8b4ac745252e16c0ee7f4791aab3a855d494bcac4b9dd7647d0620c46aac9756c1428f133b8529d48312256b0d0e3bdee4d4899fb1d2269aa3aab838fd122ef4bd2c22c3c92a7f8389caae83a56791165da56952b883aaf353f445bbcee1ac4195a95c143b91a408d2954b87118c83cd461bf4458c348bbd0f23))
(br 132
(k 6 9 0x2649723a97bbc5547bd264e2669ca5b537784bcbec28112f7788fbbcf7b8a44314ef2e8a4cac43d2cbf26a2fd2ba494b9ee04e217f3520e7f314aa92f47692ef4c8a9a3a264812928797bbec2a1)
(k 7 11 0x11346cf711a4c9134eacc9ca0e8b087579ee96896c4ec21ecc30d63c9ee5fa344e5eb612f85fc345fc1d168125622f4ba18af12a9725a59d5e878f82fcf447e7b2d838a595d38d8626910792463e25cb0c4cca0e23fa1c62a5cf7958710f7899fd7e0f6919fc45b160ea1))))
(br 132
(br 80
(k 7 10 0x2572f12b43c342fd86438aaabc79aaa873fc1c3d9223cc7b439552470d34923043b0d7f553892d5551d44c5691d5fc34c7270835288357895d2d0d0d2439233d5eadc5789723c8b61b145b8ae4591e4acbf4b91d25b2f4890525e959ff4b34882cac5694b959e72f438378ae8b23c525e695935aaa1d86ef)
(k 7 11 0x13115556a1a485ea4b52f1ecb3af42ec837a8e28b98c9c5692f485ea869530b2a59a439cbe62b724e3cd3125ef52b6964bd3125ef596bbc869314452139b145ba6a4b5de15396c9c49ea6a5adc96bbe623bc8f889d54b2b756840cc52129aa995340cb45865aef256939318ba5eb77a8a5a725914b98a27351fe4594b5bc858a91))
(k 7 9 0xef21aaf18a869e72707b3165a2dcc51ee971324e2de267791b6292386c7498a3a628aad15493ce4e294af30d278682b4bba2c141d63a5d9272dcc548cb46aa3a568b7315234b8982263a910d5a4a1a4bd0d2971b98a944783cab49143b0ddea1)))))))
(br 96
(br 130
(br 70
(k 7 12 0x4950d1875910d5698a30cff448ab346b33115a142bb10ead7f821da23bab5863dc6721c62a1a8b0ce2b662811fe8990d989dc21c977995a49d06d152913106568ef0d57ca47f9272bc484d2ad24e579fe899287fd0e1b3922628effab886c9c688ef139993d47d257e8fd12d2db14799fa24a5b40a1a21da333989254348696e72b9)
(br 98
(k 7 9 0xad0a344bfc5595af512544cf544abc116814b88b50ae44e51e43493bd52b458989428b06d479463ba0c459114e486c84b240a5e5ea5112212a120425e3645d2755a255e12f394254a2048b116262815599c5091240a5d729f)
(br 126
(k 5 8 0x49490840c7e52ad3448991f94ae4568894a42fd3a17e871a29756ae66628e93ae50731)
(br 119
(k 7 11 0x5593f3d2842ab2943ab45690e262908daa128cd2ff14643672274ab8484352e4fab427cab319769d90bd44c61a4c53d849319488322c41a3c4192999a5cd2485314253ea51465295a49cf712999a1d4249c9c9b556c3041ab931262a110ea51294e52ead10d94a722fd0d98a7666b9)
(br 147
(k 7 11 0x425312724f455bd6126d09d0a542aae4a14f1134341a741cd12ab7aa1b210897aa62284f584a8c4a4ca5f8852620b2839ca75ea21420e52a56884792ea51069d5c84792eab0ab36a9c425313aa8c9ea6242531485ea2fcab92a7d12552524267a9882961b39368c92272908198a7b0921b399989a8c38fca5390ad899eb095193114b0d3d64271)
(k 7 10 0x4cca3147134e4146f744d174566731055a7d397ac848484090f2f2427b272849929f7a884a73335c8975bc8999d59618f52e4af2267b1ea848a1275732f12121dea2855e21298ab3575ca7c1b51297aae7bb0cc735))))))
(br 100
(br 122
(k 6 10 0x44c449461f3133dd22ab4349893e4e531518aaa468b95189aad0d9a9c42fca3989133dca3849331ee91102a32126d558a37f8491b4a386c9c4353e27c9724556ef)
(br 127
(k 5 8 0x4a627553bc89a5677ab446a4e77cc48ac3457e421fb43243315f8a1bf437a354725)
(k 7 13 0x4bd3125e90c9498a4b1d15a4d6622aaad495014c6364bc8d9484b9475f8688d1b44352e55ccc55bf4fa4d52922a1f66b31063225461fb4b538fd49d572548c4c14675aa8a310ea115b1310721d421c4633ecc455c0422cfb0d9a88555480a1a56886cbc9123686a1d433577c24236260c73583849d467ed551f1031356851c1c10289285468d3f490c9e4a49446ca4ab80827d5b27065afa361aaf)))
(br 95
(br 70
(br 92
(k 7 10 0x24731097226671cc8ea2e520be474ae2aa94474be114ce2ac951598ccc2ae4a44d1f2965a6872520f357c843cf4abcd6026d25a27b014c54a58c98a748baae33d2c55883404da4fc7e4a4c62a23f014c48fbe66afd)
(k 7 9 0x14643c4c346b24342748fc86a6869a69221d272628120286a62899dc7986725e4240546d194a949a9431a34b9492b49456cd5f2474519a42adfa519f419cbb28e52a5a491d4a41a6422acad7e8bb51d2445a6662ff))
(br 126
(k 6 8 0x23a7caac4ea1c539564c53a56bfc5553a558891e4a4a629d4fae49ea621315ca529713e87a5894c044fae65aa5)
(br 119
(k 7 9 0x266bb2ac40646a526249e5280d4c3fe564ac3fe1327aa898a4f334847fa8e46690ad4385190d4bab5ea21a87131949275561a975284ea2c5694a975ccbc06593c354a4bc484cb2748dea45523445729f)
(k 7 10 0xff44c8ea6290bd47c840c4e535509f3c87fa1c36ae54228d014a48ea26f91f309aa89d13a2255a7314694a127c9f47fa0e13af53feae870a145cda28443a76aeb931cd49aa7a18c2aa1535868b92929ea96024d490cf41b52128cc7490f3317a909212a3969314a44593f0915780823d4b1d27e126d1fe3fcf59a8409a49f84a8eab27))))
(br 145
(br 70
(br 144
(k 5 8 0x4043494a80a56a124e7f92b5295ec526a344ef528a562cc43590e579867fa4f0d)
(k 7 11 0xaf15e4bae45298625d7214f5c9865b14a19572fd25249c975ca467a6b21a13f4f5c89ea464e4d515172a52b433aad86578af7f9e40f39ea6ab98082e66b014364e7f87fab49a8fd4d64ab90f21245716d724f652a598a1c1b5494d6024064e0e30123f398e92712952a1c19d4a19e4a41d579ab0e6215b3108756ce5fea3))
(br 80
(k 7 10 0x18729424b90af97a9e3fc87aba2e2e428e12af21e0e632eaaa92f4866a2525c98e7a2145a65e51cd61a25f350b980a533d83c9c7f8876184d5232712eb9978445314a4ce4352943b0d4610ac313e4ba9642ef09f4890d4f4979e4458794bc854a22c3ca5d72109869732f28c80c855ec5)
(br 85
(k 7 10 0x3fc7e9dec324e1ea9f24e62c74c3b49277e8579727aa7c4cce2779fac33ccf4989ea57893d4c28a5b1d529273f4ef61c8412284c9cafa983165a898e862abd3e20426267409227106d3454a8f0f27d24e77a2586a3)
(k 7 12 0x244b921cc31354f5224d5469089128ce226aa315a1f50132d9e1a2628494690c35eb270aa94b1b14b292e602fd2ce4f5212aa91938a50d74f49d72435eaef08127d221de6b1e54f12184c9d4a0ee6b0d69f5c890c050d3d55ec5))))
(br 85
(k 7 10 0x44c7ac5c488a151c1c26b13488449eb0951c9c2d8d1404f22762647c68a754649450a96428d091809a22bc4ba0e3453593a44ff44889994a55cbf42d9ea14afd12e913d4f21ea7fc9d4625e42ef02dae4ff3d4f22026d0f55ca7e261ea8eabc4b91aa59091d3fd46c5)
(br 75
(k 6 9 0x1d45ca944c5122bca5808a3295a244c4fc7d728d043a84196a6a384880d4d29529ea4d55322a529eb2f5cbbc486364f5139488dc05133d55e225461de7aa266b2c67a9e572c5)
(k 7 11 0x45d012365c93a44d4f4391b275470717244d3d848874f44ae6a4291c8348880cd5472715e49d073589f898a52be42252c3262ff245461278093183a2c3e5355ca7cd143a341730749e5e909090ceff0de809093ab0d4605b5ca7c94883cd572c30aaa032961a8d0eef11a0da8f5284f90745c6cff5789f23c8b20c4f9076316d72c5)))))))
(br 87
(br 100
(br 128
(k 7 11 0xc51ea8d92f47e8a8510e899133c9eca28838ff3526ac5a58992b4852dc4d6962b68ac597c24a2a4a07932855a5d155a5b4a3a4e97994b69474bd2732a5a287350ca8da5d150a2344288d3cab58b2126a94a4203da5d7255cd62620cab48d46fd)
(br 104
(k 7 11 0x4bc8abd44ec34245ea8ec1c4352524485a287aa465a14725434474ad51c7c92a16724352590c9c4355a25a8545447d0b214c86d11f4968a85508455420c63d9eb2d3ec4c50c9444d2155c7d22b71224ea0e1394753aa31564b52f054863e49d334b626fd)
(br 144
(k 7 10 0x8506b26a9398ebead10255818ebe852055a4756d44b1449d3a4289d5154b16e49cb7a4d7d5a2042debe6516e25cae93a242348149ebead62c7c4e8a2d2c5bd7cca1fa9396e8525aa58772dd27afa751209f2acaa890ee8d9fe916289d3fc49d2fafd155b2505bd7d1a4e8b7234c53b923097234775f50d5b0d)
(br 72
(k 7 10 0x32c4c9aa4f071faa792f4d6c2297358389ad8626b92122370983832c2626c526a40a5e18aa39c889dc5f325296a1a6a11b1312f8395389cb50231483d2c1b46b5ccbcf79c845e6a9398b4f24e9ac4c5b8b962cbe121732f0b99ac4df2f5)
(k 7 11 0x314ad17262c1c2cc945c851c551af51ea1239cbd50a10528e72a8c949cc353a15b0541c5692782c942e66b137e87aa1b351727aa1a7f84a048384ca4a8d2b483a146d8a9454e84190ac516e62c4c56c3416f33aa98a9ac1e12a1)))))
(br 130
(k 6 10 0x4392f1f7e89d50889a86121271fd3a849fb1343622b9176253138a852c34bb0d23cab64223e690f2ad11f4bae5fad1)
(br 145
(k 7 11 0x2428d56c0428c46c86029924e49c3cd3e02a107911b291393c9461e642d58083cc0453e032120252c6d434aacd60e90c2542c52227fa2a4453a31423e6541d432f848f51539ea2284c1c94c7c2728d0f59cb54f224a8d43c05224443548d48a2253e033d7eae429f212c890c050d2850a2731f1398faadfad1)
(br 104
(k 7 11 0x6d13243a44938489726ad9dea898b92563eb72264746aae448a563efd0d54c94a0897ec74834a86aa3b0711f518ff271398384ace63efd4e90722e83a3efd2aa3ea862563eb7092d9eee2c9394a63f2748aac47d2244c8ec1c48c9cfe0851e68abb2527c889ca4f96aa4448c756ea1)
(k 7 12 0x7cbd49ea4a49cb783816f1f48cf5077ca846a92946e02252910f283c042ae0e89a430950b1421d22848b73162229e9eac2918f8469fa650813cb160223448adc1b49f2348148b15ea0596a92a910809f2918fd8c8083e5014e4b3672275550d22f555848a1253e22652123e67a426c31f127489f32507926a8732c0458563a2a924bea220e9e58d1d406960da4aadcc5a3c1d42b9)))))
(br 93
(br 100
(br 92
(k 7 11 0x1133dc26a9146a1c1fd229522a455079a85b29e6b978afd44a9cb6263f57e24480bf4a2a265157e82c24fa1279ca452a9f12d4251341c83c9522a120e1a25fa2c832627b135838919298e4e08e3ba44a12aa98a1a21e4ad14684257e8b1313464e9777891345fa9d)
(br 72
(k 6 10 0xcb1313b07256838899ee8110241c774ecd4fa3bc4ec1d2b312263fc2429d23c9d2a49c32adc4ec1d43252be93a261fc6f25e361fb13408b31eea17f92721c774eb4459943518b328dfef5)
(k 7 12 0x50ca48107b5ba74fd02fd3f3128b014c94210248e6b314353b0913e27d1a28b0134515485322bf214a87d2547e91ad14e89aa649d1454cc041f4654c9275553b0d84a1c106b74c90d5182fc53cbf90a1e6295040c96a21032b2fe627d2a23de727e8fd2350ed14e8a2aa29d4244265628c5fa2e626950bfc08a9c50ea34692d4552a4547fcb448d2786c2532f5)))
(br 130
(k 6 11 0xa54245b91a7e83cab50e10ead0d2a17f9ead1222262ef3462a2844faa7270b1a5e5e99a4eef84909077a4f0d4d68a3be67311df114e825e27113444192e4684f90643afc774ecc5fab9)
(br 95
(k 7 12 0x93bd50d849274260299096bd532508990ef4c9f46a9fa5652946a1d3ad126a4cc9ad153a4cd458490111b317e8d15443be6268a227904fc9c6da89110713a93246b468a9d1de4464f091011c4614f9314ebf6aa294991de6109f889aa791b48087d3086152bf449c6da2a66445317ea765ab9)
(br 145
(k 7 10 0x1273d493b54569aa7ac2449e027a8849212429ea464f016aa644064e21b2784a84489ea509fa49c8714621d3af527a1a64243bfd1ad126a53d0d1233d12367939fa20e9503fc1e5f3512f13a9583c9d42262fd07712e939ac8748843a44ff7ecf410e9d9892d80cbd1ab9)
(k 7 10 0xa54c923010f948b543bcb749d322649d8989493b134391349c44ccab748b443d4b0c4d1a14b01344f59383469ea9c4dfa2226d1e48b59ddeb92123fd2927b091fef9488b7528991e449d13949f2916886d1279e9274192f631223facc469114964e4bdde5b088bbcf646a7572a1)))))
(br 81
(k 7 11 0x285232fc5f942bd084a44992865a82b149c8973bc8d48861ab60a292ad21c91956910254d591a4482ab4f22fdf2c37eb448492911a62c85091a262cb6263fc5e98a5697f098693925f0913184c144c51a5588d5998b2d7a9013444093aad2cc49c96c4da262a448f89162821c6956a049192bfdfac9)
(k 7 10 0x5091d88911474474ff1598ae4d112b5ca624d5430917a4c44c622bf2628885bc76c292a85721e6c3095bbd72972fda32d0f5256a11ea95c24a4a1a92c4411b331fe8693831caddf315cc143bd5a20aef5c8ff4243bc7f23662b95f849cef989f44aa455615b21292a121210943d7e430d20a17e7d45896a967b22c3f922634acc56ec9)))))))
(br 119
(br 100
(br 93
(br 92
(k 6 9 0x13928e255567b05f9fc8999a7b968cd202b54b49ac265e4a5394d44a98e5acb411e4e4b8cd63d56369924e25e36f31a2266028da26fd)
(br 102
(k 6 10 0x274b30852dd2241c63adc4eafe624751b808b72fc13e672de4b5f90a545565219e4a4252112b194f7293fd8253c3b97f21798196ab273de3602bcccaac9d072946e0ea1)
(br 72
(k 7 12 0x20c83c94f5055d865a1fe2cd8e41d56f59c883908b716e8311d5b842cb60eab98a5407bc1d0b2db0a4a6090516e608f341cba1569542cb66246cf3135aac1e122dc82b048516f2590a841765a97a0a4b62644d457b84aa4b1b02ae86b74ac76722268d80baab5ba563b2d988830f6950ab4a907311ac1065d4956e42a8642d1)
(k 7 11 0xb5989314964295125908835b90560a844c8ff31c4ace50a262955a98234bd49c97e828042a558f078ecb4c17a8214839eb2d508a4a1446d2f42d15a2266a160ca41e4b4a165a60cc6262a49928a98a1a2dd2f46d07899ee82a842634d839e64cd2f60afe127d))))
(br 85
(br 96
(k 6 8 0x2b45f95b091312fe121ee539ec7ea5e267d0fa27d134864a44c83c2441a0f3148542910992843de629ca46a62d4914f8f70db0544cf6f5)
(k 7 10 0x2de627d2445f9a2404c584883a12a1404899398eb44fa28495045add2ad148aa447686202b97e90912a910973dd32b921280a42ad8d84c5ee7f1ea98a127383898d4c041cb6629548c756eb5242414fa8e83eab61207b9692d5ba545aa12ad7a832adc7bc1c4756e4760e9507bc760ef502dc9d9ee632d4aa432509c91d96add2a828b790b4522c7))
(br 69
(br 96
(k 6 9 0x5ac050d84898d2c34c15fe48501242949558dcc44854932c959a435eaa7242848cd94850c848d7f93b50d093d61abf)
(k 7 10 0xb70c53463a0c59597f01436121fabf286a48a1afe4ad17faa43d61a2031d43572122c510e7bae462a163611d38ae5017e90d21af518a86c247a9730121b217988dcc50d1fe8d8ff3d61a9521a8db156eb517e5c890accb9405fa08990a46b37987e932b9202a72624c512b38d850cb392c842a495949722ce370112b8e8539334b8dcc56ecd))
(br 89
(br 99
(k 6 10 0x1090b73f63e29c956691f7ad2c91a3a194264b633a24ad9087aa4a914c52196a133b19a52cd6254913f89924a911ad0e21d261134353c979012a49166d544c50166d2cf71b)
(k 7 9 0x909ef1b28a48a43130c52b652868c510f558dc248d8ad3dbfc1c4995c879a9d079d8a720e39a1cf78dad433a0e798b73ccb619c33bcc94c1c5c8b6b79d925484476122dd0796cec224f594d2cf62aa4864a52d239899490839d2d239887380a24214d6263233995526b4b3dc1e36cd))
(br 73
(br 141
(k 6 8 0x5ab145499aa10c54bae431cb51a256a5e5e424b589898d3c539426f66d546898a314ad84848aa4b58988e95ab55c86396f01284948b780ae59b5f)
(k 7 12 0x49d0944ccd24e89c148491d4258e44c4a96e56c756a4245bc744c96ebf6687e95a33463c365e44d1b2919b250c52b6122859b2105112d323dd5a2a480ad60e1728698e4b5bc76be18aa92e4851722e52244d7a2463a9918e2dadc6696e5c8d1549ee5b3b152568cd94895284d11218995584ab53a16ecd23a56ad572121afb34d119a82a9c5b899afae58f2b))
(k 6 9 0x5095a86c24f5095c255a3049d2446b53b1c7f8a7405ea4acad31612b533486882cac9534552484f521b09569055c93948490c24909ea5ca12c720a41612112c77ab054e7b))))))
(br 130
(br 96
(br 93
(k 7 11 0x84bd48a861aad0d888a990899d5499cc6125550d94a849095544cff948a1a44ff07b1a686f59c92b11f3d266102671bc999ec8393d5612ad1ea23d864c5fe44cff30e52d127a21a7794a724ac47c4ebe1164799c7724e89a5e66b9)
(br 85
(k 7 12 0x4247ace484ab4424da9115a28e56c85391cdea109445129c9d4ad5c856c9cb731c7a9a26d489ec848b742494ab54a4c5392b57221283344a12e5228d18a22484a85221e5212873923e93a27097a893ce450e629c88188b15729f14e4f8d14895a18f2b2b4f649d1e14268a44478ee5398f2b4e4dac3)
(br 69
(k 7 10 0x131494555229ccbd331ea4cd7279a5cbf1274251a14b29434d2831ea3d53142542424245a21cd8a1cd0731948f5262a1345fe4f5315cd2c2428966a121422dd12cd30e520daa7242d114d90a12a17f9311398a98a5b2be62a46911392af318accc31672988c588ad5732b)
(br 61
(k 7 10 0x4e4a32aa2268e425294e6e65b15a62a5c4e8f5335022b4f586890a629cbd58e8312e1bd872b1397a912689423fcf5143095684855aff628b92b4a127236a9d86425293fc9ca62b92b461973111437a8a798c85e74b)
(k 7 11 0x893447aab443889a44874e8f32aab0a45fea109f4891231c79bfd1ac518e2e53e252a11139498ead1e6b94389f2449c9b54ec30a74e85095b093365263863cc5e6830a12ae7b8ce9f0671b522a7618a13147fa5c41902204ff30d22a71ea629a2c7519ac10f09336520d2f56380de8fab8429226b5399c5393947b1d872b)))))
(br 104
(k 7 11 0x8f4a448aac518519ad8629cb90f2ad3d861a94ad958889e556c7063ab435bcd862e416d4b56b0cf33d8c32923ce22b91e6ff4583fd8e1e74944572931727fa2c445722227963b0e562dc3d888cad215b9d431cb7929fa9155aa44a62a7e879921569a5fe143217a8952ac3cab4908ee939eea1618acc8450d13969ef294885bc4c0fb4963b0c11e691f692ff54854c4455bf4889498aab572bb)
(br 92
(br 136
(k 7 10 0x16f2b4592d0f69712b3daad8a1ecf348ca587f16e132f28e426af2ba4aa452d3e13eab11655d3e61cad1e30ca4aad5a49c459872b79ad453cad25d4b3d94f0d3492924b9eca5879a4b0e56c715a478a1cb4434b65fcbc3398f2b0ad2feab27208bf0f3290fd2c98e1ee132f2ae5a89763cae92bb)
(k 7 10 0x585390ab468f6911524e8b748ab42758e244a15485d66bcca4a7a2eccdb093d47d22fd24e958c31ecbb97828491958a12456645cbd6e0c70e2b5b0cac95a7b2779c24638bf6683289d95b1c22c2da348a9ed424fb35e630c276964b9ec91a2c4faac99aedfb31))
(br 132
(k 7 11 0x2ddeab512fb092f5bab42568f5a8ad16f2b63b14554444b7495692112e6389f55c458aa90b52f4c516a5e98b6117ebb176b70f60d2b530e5652576ad978b52aa98a92bb17623d6b2b888485ff491214a59b310c32fd9a5acade6a1)
(k 7 9 0x63b0cff1391a5fe3cd870d09f529fe4e4ad4ad86c504acceff798ff31e4a3f58acd0a505d1ee529130d7614b4927c4ea1a6921a47b0d6a0ab52b1494a56314f65d9571314228463a8aada48ab62b0d5311)))))
(br 145
(br 85
(br 81
(k 6 9 0x1398eb44286aa285aac11a24051a405aa242992a49098ed18ea946889f2029cb5582f50ad60bfc7b87616a549a260c1c60bdcd6c3)
(br 131
(k 6 10 0x1a2809454ad86164d51c572116953dd22a90e24a9ee2447b8d5a5ae6222365554b45a541c43790af59e8f5a59e602b510125a9cb452a7bb1c24e9c9c4f51727ad2cf20fdaac9d7e4c448ce5eec1)
(k 7 10 0x889aab9079808b930e22b506aa5dea939862e4f530cf2c11724887ec045cc456a9505aae62225298a94b93d582f71fe2033d16b3114a48c869e23a912e49ea42c15390134429c6b80ad453cd6c19398e122a930525183312e5ef1b)))
(br 69
(br 96
(k 7 10 0x6898b212d4bf234339e69097ed526290823ca7b1a945aae67a20ea166c6c9ea6228ece262d1262b90b997bd4ff4b8f53fc9f0b9989392e5eb2f538cd1aaf516f4e9733183d2c252cd50896a73075aa432b)
(br 90
(k 7 10 0x7ec1c58d67839fa8f12b52e0e8d9477ea64316363ccd5a48d53ce5686c843144492b3d4c522236869aaa152895a849161883b54991ee8f23627c4fa64d583d2ca591d9ebcd73111ea618a966a1a4ac79a5e1667ec1e964ae72995c8448f2a524483b3452e7a41e6a9cae5aa0a71964e83d544c54e83d2e3701)
(k 7 10 0x2ccc517ed11075997e46c41d665fb5542cd1aa6883ba56d550883c0483a85663446199aa1628619fed13357ea92365160e88850a3c12a8d9ca8af313d5551a5fbf46891a50b55523544c86541cbf7ecc411a677e8a16ac059ab9)))
(br 141
(k 7 12 0x3fccd2d466a846091d6891d568a5264809d58a344c50ad3152e3fccd4794f43b051a314ad19b015a893a448725280b35423b0ff334a1548d12857a0ea50c9cff10150b3582202cd5a9ac14b83b3602202cd31d724f51127a23c9998ae44498e52e0f015a880b3507131a5bdd42b3)
(k 7 12 0xad2e4b5202a11527a8f75c99ab3166f31ea3d4ea142c131522568f580860bd460b35063d566a30f75c952204b9354b513e53b05868383d5aac10b966acde6252c10d560bd44a4d5808d560b343054ec3182ff519ac2846ac056a29c991a48d09752b55822fc29de6b51fa6a9e6cd2225cb1c0b9969ab114056a25b0166c1d673b1015a8cd638d531d82066b1d6a8f0b1c1d525a89492290a84b5609ad872b))))
(br 150
(br 85
(br 92
(k 7 11 0x2cc4abf51124e7ba0e44dfa1eeb316e228f0f62fec622c73598b6b71074f5224744aa45a21ac8996cb388b547ea361fe0e16c58522f53d87e96c36922f547aec888470d69727688bde362ce0e50d076a883cc49ec042dc451eb528e9391b4ed2e47c2456e83d2cf241d7e25cf511b4b96e26c1)
(br 104
(k 7 11 0x525531d0b7264fd378b2bb0b23c879274839f5321e4354f2950f2519aa9d63851d06d560bd4132485aa88c742de57015490160a945484ab1ca91ea52b06024e4c1222839e41f4a398e953daa576c320e49d07609135b91b4858e4e5154868e1eaa9ce49c9fa6ad644549cbd57663a663a2867aa26b72269dc1c8a893a8deb3911520e89bd57663a6493a26c112a8998649d136088fa869563b565291)
(k 7 12 0x109187113d488a548385191639a64c32368389ec9cf541d1e5ba452b0123a4f5225085855548a5430d52a188b540a563c749f8894210963851bd56a998084f9fe3d88da64d595c8430cf6294c395c448388f28d4a1ed870154b14488bb2525ba0e918987714a7aade424244899480a24f5187072267f9eab751841cd7091467fa267d0a38fa4289bd48084bc84c795a958a49c95adc529ea9dc1d7ec1)))
(br 95
(br 93
(k 7 8 0xa13d4ff1e6425461f47fa8532cd1022653a10a990799f5329d7ab44988f52caa99f53a45445542cd142a59483cca33ea5dfec113e529110b64ecbc50cfe4ed161437a9fd27074c89d24e9f11597a5d82b9)
(k 7 12 0x4a553608aac453e0f52e52f2f41e021fe50a5c4a4ff34adc6a8d54b8d5839ade74b1821a2b715584a6268c1c2d5731122268b563a26416b2f5cb0445c1c59ade022d45a8b52a4d70779cec84952798509e7090a15ac44c1186d14e816a9945c1cc1093a2c52d17075ac45723cc90adc90b05fe173110a5688f750c85ab2b))
(br 80
(br 93
(br 92
(k 5 9 0x478489ecbb070b384880ad6360cd3f87f5a8da4783a641d4953dc4419a8f212f5238b64bd2ec1)
(br 104
(k 6 8 0x1152148ea4241d272c2a2c4e52912b27ba421ef070850f69d047b0a460f1394bd441cf328b113c9522150706f5198242c4e52c3)
(k 7 10 0xa913a47a444ca9447b0c46d230122680c243d52113248c6e024bc7abcc23ebe1a507078485b93a47a4447b0e22b52528d82e90b298383d64ef329a9d93a556530784b344a54a61a121b4586533321294a44f589880a529120f336690717a80a5284994f5518b720c3fd4a7aa5e42c1)))
(br 141
(k 6 10 0xbd30419a93a7d82334f75c895c45314056a8b1722e59a1aa912f466b1480ae55204cd3cb64ad1353d2f1116e4cc056a9322253de6286b72d63a4744a54d83b3602a3222245114c57213b66c1e02b3)
(br 149
(k 6 10 0xcd3fc25e42d50d544572485823cca297307222d55aa2c5c99a1fe47b14b72e490b55521217fbcc88a3cb7222d55aa4c3391e1526699de651c5ad7e0ec3)
(k 7 11 0x3553e2dc88b5441cd554880c1d9a7b59888a1280cbc4456707458cd424ff21241c65356229120e4450798d1c41d9a618c12d4c332c054644421cc3b0c24849ea61ca43d642d5242ff79d2c1aac12d506458b93344064a5c9076296e12e916aaa44850197897a0e9923cb78e9aab5499073540f642c250183b34474d583ad5673b))))
(br 90
(br 92
(k 7 14 0x752462280cbd0720f2b22280c6c4065e8384bced4b889552973112e43c06368b20e16e5e21e7652d1627c878dacc0b67f22cbe5989735aec499162969f25cd627d66d50404d68da5d16c10b38d8c39585b10297459070ee83cc4af92f012be4ecb64bc45768f)
(k 7 10 0x4c67628cf3a5c243551b9ec44a3a769793b4bd22f511244443a3d1b31d23011fe246224745dd4c52cd626576c711d4899b1b80a548d88ec6d325185b8c723e0e79a46122a4c308b47841cac6b63835a663691888cd30d2b1537aa641264b9ad0a1172f152cd4792f48532918088b2367fa8d82c5))
(br 92
(k 6 8 0x1131fa6b27a4069e2de271b2226a96f2b11180a3aa58afa97018da568b13a2747b7e8689f46b4c83dc4c4e94b2f608899ed1ebb)
(k 7 10 0x12b44d7644af4a916e1018da648da45460f64c9aa6b21295a2c16c932369f44a8d5212b8da947aa267f8809f4a5242918da8d82c514622c7aa268da8d8223c7b28c52b04236a3488a352b155222c831471d29695a76f511d8dc4d6e2dc7e9824ca748989544d6e91252469398ebd576d1))))))
(br 95
(br 170
(br 132
(k 7 10 0x16a1169d2059a24f0154894b348ead543070bb9982a45aa66023343fad5431d9d830d42b509350b3656f30b7252c554849d2b40a8479ae56b1107fc9d2b4a4d208babcac10241dae6b274f821b0793cec2ac9dc1e4f3517622cda51ca51ac1)
(br 96
(k 6 11 0x13baba5e3364b010d20591f4814c8b55ccbe2a13ebb2ae27310a3898a3177338a834bfc5593b49d76a517679ae61b290a33e94a2ac9d92f49dfa5aa2d7311)
(k 7 11 0x1151e6a91e66ab3445845976cd22ab54c88eb35e64bc5dc745dc4dfb311522a4264b95dbf63a1298eaa47f8fd5caee2ad11524a445a76a9668b58683f57266aec2e56a0e6a92e450b559b3b8ec045c89924eb97e96914514b97a56d5619e486a644c93a25e99458bb22c45d2cf33cae56a44c2dca31c68aa52525592745a56c3176799164ae2a22d277eae55311)))
(br 128
(k 6 7 0xc10b3252a144952cd051aad822a495ad586304b55cc44183576aa56102b5102a94a45a8f5608a166b565f21)
(k 7 11 0x44c5cc5497c2497c85111824a61230e22186a930642ad1825a9aa485091ab29668c13542d6632f4a43558213283cc56b115c9fe20e5baa4222b9426ae3fe42c15588b16a569ab5761cac094a8e62c18a8f52e43e8d6c125694a842848d5193526b2966cc6124a494c24b910e95b0e222d498b344c52b66a84a4a4aa913ad10cd4c4f541b0642f3)))
(br 136
(k 7 9 0x29e9eae4424c33567b21045ae6c2aa89cae45ca12ada48b910e63b0e032f20e22cab84854a2d720ee8b31cf361cac5991620d024a84184b48a02b314a41c71265728b9791b28c8b2ac5593d2eea3cad0745ae53e2032f28d8731)
(br 144
(k 7 10 0x14262c6c2458a50adc1dab47a95a50bcc2452a355424bc4893f1b28d8a3fc2db0c2d9fe2cce70956aa4a1863cbdea116c313e51c6c61bfcd5508519443b50d5a3d4ff62b047e8c760a86519e626aa16a8a32b456b544c8f260b1e5e14ecd14ea3112b30a54bcee3701)
(br 128
(k 6 9 0x4e430e7228e62183311470935cbc35916598c529cb32e6721326b1124ca2cb39889ca629ea0ea72ac2254e234d583ace771b)
(k 7 12 0x3d414e3b9e55614e7912e6b45ae425f157a861a367fc55426292f12f95b045587145c1c5995613583a2c5b4f92f61bf573310a153e5e0f345986a1958b741d2f9882ae6295c1e260ff9ca8c55adc30d42569722e4d72f8f841ce212f5510eb34c88b60ae459ab441d524885190745cd582c512ba29559aa846281ad3262a352f27d165184893e8528c9959cc63709)))))))))
(br 95
(br 93
(br 131
(br 92
(br 161
(k 5 7 0x1151f222b590f35188c3c8e898c751195899304d58acb4516223e66a96a62f1)
(br 168
(k 6 10 0x4bc96ccc97cf49a854c3c6d4095a7d0d21fc9dc552b969e28f13b9486d10ea927509919e30d0fe1173507f669532540a84438c211b334584ec8c92294cd0cd4ccb438bc4fe48dfb31)
(k 7 11 0x1311f280ac278a633526a98d647e98278a5a4448b0a943b0498bc6af3d083868f147909213351825aa6a84c9c31aa5024442a50e47b055a16aabcd4fd98d241a298a764e3c48f4c5fa1f4a10fe798868f54847a1a81404f1102a14c66b45)))
(br 102
(k 7 10 0x9a951ea3d5f21c4438e29588a6428c98a74fa1464fa34a5808992929a9f29d7ab042554613e990ce49d069555898a553ac90204e29992a022633326b2b2c698d0c3fced2af10a327e4e204559e28b132408d28f3889912a8f3c4ab0b597a04fe07f94b248983fc4e930915552652a2c051aa1)
(br 82
(k 6 9 0x3fa84a48a9a2c0498a12f12a2424fd80925425e2d521e292d51c50e21271519011aa78d243e94286ca4da0d678a1b494f89f21287202869ad52c1)
(k 7 10 0x8d40952c108196b4498a52c908344c9da8eaa2a48aa8e9220c7f649ab092ee18268ccede1fcb55144e982549015aa0460ab6be1926aa6486a74a906b1960249ce2b511a234f9356aaad84a1c3561214593ad6025088d4344552a42aad922acd52145594247533150d525af99395146a75a24c4998fa2b47ca750f3510e3547ca74ca0e349abc9d82f5))))
(br 137
(br 147
(k 6 13 0x2e4d543480a3c0be41935a9a8d8223dfa3e64a2e40b7555c993311f284a84518da21a4b4fb04106675c867668d52b44cad4c143c044e90ad197894ae4609fa90b2482b44f9a19941f311356bf2b)
(k 7 13 0x3544c4f98ad0c2e55a2d5322e509304b5388d12e4b52b4d53051a16a56ca45555ab91094c95a21f5560c35524c42b6aa98ae4d57ecbc888849825aae42b5727f172689828d978059a8951305f35554d732f2ab4f7ea5c15c7f97851b04d54be6a3e5113068611e81172ad54850d735119a1dd723eb05fa1a25c9fc6a983351fea91a2a9bf65a172ad304a31a26497260d0d5382c5c1a2d52a65af7))
(br 122
(k 7 11 0xc92e464bccd51f2809a2908c92e6a248484ae496a42d16a880a1290ced4f79a3411af3648f35c90119a84a02b96a8aaa4655cab9071731d3d833529210a1f46b23ce349ab84ab446897280dac68847c054960d5daa4b4344d7675ce4b2715a485aa1b4b515af95c84cb3485142f36486a90f214548790f799aa9d688484f932c9caa89abe521879c58343)
(br 128
(br 102
(k 6 10 0x21e5f6712350d5c519ab1715f4852343eae439253562e8d22e294c92e65efd24a495726a90921452b04d519229582fd17325328b90d552b04444ce2e48f60a86ae173113565727)
(br 92
(k 7 10 0x4fc6091658d2e28b3543cbc262aa9965e2a4fd306af2721221e2d65e87468ad13b43b045150ef3549fa4946555e4f670d53f8da1ab352232d5a9fa1e6a908736b048bbf4f1182a8c8eae08d97c752315a6a98317212569aa60c9c35a2efd32d3c3568a2135115a60aa6ce4d443d1ac113260bc45689aa1d82a9ab9113564f2b)
(k 6 10 0x16af310a242856095a0d632a656b2f24ed50715481ad0ea94ca22799fa13b2bc8c11a6793aac54bc41b64f0d609513f4aa86b60c9daaa5)))
(br 134
(br 92
(k 7 10 0x111212d524687bcc4e83cd828d439ef430c13c65e1e32f4b8d54c446b044c87d60bc6af350d13c511438873dc78c95114795a11e2353a7713b53de643e8653e5e44497a76f1aba1d82a9222222b5425324c51156840c25aa0c635d5d0f0d5949b58327)
(k 6 10 0x12593b04305070909d4c95264846aa5e6235826a8d53cc78cbe128713278952087928873dd07294249292f55d43236932704954997a1ca33eaa582a5))
(k 6 9 0x1aa08d60a845988547aa44c53a1a447a35528792bfc7e8c193977a188d11a8f548234aa4fd27b9a3c7ecc47e8fd43c8621de7434e860c9c23e4a8888d60a7449e2219c8f20a8760aa656b9))))))
(br 85
(br 102
(br 128
(k 7 10 0x8fa3c8fa76444c13565667087a15822273f7ea9c494a7b54fe4fdfa3f56d51c5ca2a7a25481324a9928549c6221926508d2e4c93299ca77ec9c9e925988738f93d4c64e2344692b5d1fb319f91327f319d890a8b2d43e56b703f8e33d5164e0ff510a9339174595891cf45097254d16a61163fcac51cb4214fe3e58a7ecc6961fc4294246860a4a8d549ac5452d7c92546a067707)
(br 131
(br 100
(k 5 7 0x4cbd44cae44b529495e29510a27d0254cfea107399850a043aa5546284ff31)
(k 7 11 0x304c52e4f912d4cd8a2864f110f54c982508fd5ccc492a4ef10f5609e27c87a98a50c248ba4ef122e263578fbe53f5524e1114a4bf3321249de26d458f11f228612789b47c9e3453388d3e4ff2b0e22227154845b15821c47e8ff315c82499c8b2126d212a305988a12989fd431d18206740b05f2152952e460b14a1888f914993c452508139ca5e30f))
(br 122
(k 6 9 0x1aaf916e6aae49391712d4cb141b4a3b8840c26ab274f89926a19d02f987b044c9315b85196f5324e9f3e582c9)
(k 7 11 0x424262997ebe47ebc419c33be6563e5298787316ca98e92520ca74fb0428e2e7b884c164e11182c9c828f9486beb79587e9826728c8895260972b70f788cb63a1fb311ab090714c56ef923e8ba4e3e69e1471749d3ec1aa83158321878a1085254a398adc49cce0ca4fc9d464856f253f59313))))
(br 96
(br 92
(br 126
(k 5 7 0xd58ec7c2b66a8ea630711a16d1219c8f4fc4c9e88f16e234cf1f9f8a71966a194a54d66301)
(k 7 13 0x234a924a8e87322e6271116338f18eb4445bd44fe4a8982de1b3f16f1f10d5bcaeae5b13e17c9499e562dcb608d4f9a24099c8b20a989245b38856c25eb33101949438e93f50c6b2064a19c9f4066a2a4b72d87ccd4356572949441eaf1d3889f475017a9b43886d4696e2d89f20e80a3e8d33846a0446c15170f))
(br 82
(k 7 12 0x10f0a7919079dc044a55a3d5138787910a3cca4992a6035309928679628991e4428f30d1cd6e1e5fa41c2a92938d0c7a85986adcfd3686296e996886b202852c6554f138a3d531d10d8e90d316564ae020c5ab9fb1d16e62cac4861a7aa270f16f013b841ca462a65a2d50ad988ada4a0210744e564ada26724a47d8a8694b68a0c3bab43446d1ca57019484acced111e35c055227a1c6aaa4c1c83c06128d)
(br 62
(k 7 11 0x2b6aef914f0d15a6484091a6795838d2451d554b4189398b5753c1c3395a2572987892a870d292d18e8538c5a4c7d257cbfc8e81dd331d32662848316771d4948ea3f354b527096c1d06a1c3df2f5084a346491a475fe53da4fd43cce1f2ad0cf0f0637f8a98ac754713)
(k 6 8 0xf90d1436871d10620e1a31555276a5a9caaa0e0e2248396e8520e8d80c243a906275163e5024c4b723a4766243e4227e5ac54c8810f9a1a4c20e124b5f29d25a848f264a14e6f5))))
(br 84
(br 92
(k 6 8 0x78c749f12b93c040e2a58ea031113e8ea021172b14278a7c45c3ce30721e4f846c7d0744cce80bf47c91a50c4a94a3adce3a4a4f920a94b447cc4656294951d602b7)
(k 7 12 0x23aff093a3e02a524278a02c31ee84847c754a202a361c4461911898c380bf41ce1222280c754a28a99db484a1e8ed5c3788533cad870720e3f4b711384c1cfac920a43c525fa1cd6f1d7f883a4a80d4c47cce8d13238895d5433a355112a4491ef19292d8889d5452d83c754a19c93a8c459464ac8d33c1d86d1))
(k 7 11 0x113494f5186a114a61bc42b4849e3072dcfd3eb24a1a4e30e0e7e844c752712783b0daad1089c1e123fc997e8529870f27c61c05e2264a10c380bc5aa14a7a90761c3c4c4f24c9121e58624aa578c7452c05a23d592a3))))
(br 69
(br 149
(br 131
(br 102
(k 6 9 0xf9404f105ccb622949e3330a1849f231602495e26d0f14e8b94c83a98a81548409c45c9e299509fc444f94051e23c41a0281948a1405aa0a1989c57249de2b5)
(k 7 11 0x608284e253a02c10e280ad50f090da202c50aaa86124d527789c56a444a2b44a296af11094068a4e90f18b452d5e27154b0c133319692526735788509c491a353343d8224e2f8cf4543c339546094531a042866ac35484685f2aa648f135989453c54bb09c56ab9))
(k 7 11 0x44488b5572b51094c96e2e622a915212788a5eb94c8939eeb947bc42aea78488d2a4a72ddfe49c4eaa498a128d2dd72c10b7215525a886d5c97ad5826a849d6ad56185baa45b91a4d61ec1132235824d5276aad57216b2f11e2a4c5609ab572dc889ab2766c0449449d3ad5788349055bbfc0d231a54752356eb930d520674694e49505548879a47d5bbfc53a4e4c50d4688d1d55229682d5d0f5bae582d1))
(br 131
(br 157
(k 7 11 0x182f50b76084cc95e27cb344b5f2152815cc3c235826284b1cd6a6a8d528a968a126652b57a898ad5720469bc6a92d420de8f1c552812a2204f962cc47c94e355423e5526b66c04809a21eac12a45493250b34d62d25cb044a5465cb342659a5cad6631d)
(br 165
(k 7 10 0x16b313153e071629ce3a1527380c24262f94056a1f29d35582f513a849e27c8a114ec518a7ecc478c953e2629d3563a0c550952813c450b5602cd12d476864bd354b4fa2234343d012a8a93e50943d01408c124a8a9c5352d4fd1fb0119a609fa5ac7662b9)
(k 7 11 0x92be441c2511286b92664c4b8cf64ef11525a898a6ac17a82647ea7e4af13e59a84d540a9284fe7e862a9ca12a68acd28ab5978854f47e9525acd64f0128a9a9271425ccd43168ab50e2428851c66aa961901305eb0f)))
(br 128
(br 179
(k 7 10 0x9099e5ecd2523d42d642cd4265e870a933b0c304fd2d4d59e878b350a2a32f35613270f5878609aab98bd2c5b8b5609aa16ed525eb57a855d1ac107560aa4889826aad57219d25444468a129d8a54b045c8a378adc2864e5bb559b3b)
(k 7 11 0x98c5c304b75c9ea4459a619352a486a62b743cbc868b242a1228e6a4368aaa850c24354c143c367a212b5334c11464256aa2a4a7ebc6632708711d3f4c55a9529719a849729a98a7ea9e5e3d44c8a928582b9059bf4c597b362f4b))
(br 122
(k 7 10 0xc91214f92f50c409fea325298add92cd08ea1e4bb1498a4284c9d3243c835bad45c94e29c84ae64e10e6d28d0f131b9c9c5096a4fd0ce212eb50bea127c7ca1aa7628992e4c913f96a4e4265e3251d98dcc4cd0d6ec1)
(k 7 12 0x1d4992353ab91730f14354972c905396ec12a4c3a5c742e4b53064e2e50921278c9d3e2e4a321278adc50dfec16485b9aa4a582b98786096eb91aa1e24456a9911ac135478add731d0f15cc3c3c572518a9172f15b83eadc9aa128d60b26770d)))))
(br 149
(br 97
(k 7 10 0x3cc62890a6a79c0542d51256a818e6b075c8929ab2768a7441cd57c8a52741fd4b01315e213f070d59391a2ae36a3d8a6750b3425c47c9e224d44051f276a9e62e4f117278a4e0eb502068a515e26b838971e22e52d18af18085392f1d444789ff216899de63fc9d0d6b91724e9fd5aa9)
(br 89
(k 7 11 0x3446a9a2f1038bc50152ad42ae8f344ce10f09252869e2a53fcd62944752f529dcb72daa43cd1141d3e6a8d57c8d507f83bc501448f30f13fc1c19e9246b5542214b76483f90ef32dca296a55cb72da3d52cd)
(br 73
(br 102
(k 5 8 0x29cb6c1088a3c47b564e355ee4c4989315c9fd6f13050b564e5b878a4e8f142f32dcff01)
(br 90
(k 6 10 0x1822dadc41df260a4e296f95b878b54f97f86ac9c1557ca055a7f15a80ade12870c1868d51fd422226ac9e02a50d62d8c115a609ab27319013051a07797a0e9909d88a023088184ab4feb9)
(k 7 10 0x4440f2c552b54f31924a57241e12688b93465a82884c34c93541c54ad105b1fd1e26a929fd3238ae5e29d04686d62a947b96eff0b787ae49e24e18d8aa52aeb918a87a432f3cc68add2e21cb914ec506d8486d1424cb45fe5cadcb6c1)))
(k 6 9 0x1c47f78a742de120871dccc6aa1b215290d0b7335cb044f9010da7bb154a0fe2da656ecd22229486c2582315e2294cd8093523572b5))))
(br 157
(br 81
(br 53
(br 128
(k 6 8 0x812f43491aa90a6c5d02d510254c1c60bd4838bd938b32f46d629172129711a4b8af670de5b4af0754a943562e25aa91524b50351839253545490940c1e4ecd)
(k 7 11 0xf708d648c11827bbc54a3ccad12e7ba0c306aaa784c348e9062358262854a3481568c5648409e27152454a9cfa42488aa438b048e8c179b44315e6f1528f13e478bcc4c942608891c5531d24a495e21428d94b259b070c5285e62b51d7c8f9264816084cc74f3688811fe33502713142530766a3592f5))
(br 45
(k 6 10 0x3cc2dca9aa84195262a95e30d0c95b8c92f44cacd8af5059adc4b51ea921ac552884c9d9b010b38e90d4055224b531671d62d3c3364a1827bc94d5628a714a3ea5d5313)
(br 122
(k 6 9 0x3cd01102c10d23cb44c9182404f368881305921b48184cbc689931d0c910140ad4fe324c1389454a58af91426886296ed120582d5)
(k 7 11 0x2227c8f794aa48e8f77c9aac12924184097a83868ad898812a4bd80c244358243cf368879c36124c490c352578907121789a60241d010f180c2483bce5e44c25d52c58e90d1e6d116e62c05aaa522e112508c94a97b31212788f39783fcbd9243cc97ca060e2848924ea8a54a915293a0602cd))))
(br 89
(k 6 9 0xd53443e5ea808f93c52d2743998b0983ad4839aa275f221ef1405123cc71234338fe80b554264b345b95a2af013390d0cf0108d294ff073588bacf2514b0144cb6a9)
(br 73
(br 96
(k 6 10 0x4950115a7125a90a4a9787a93cd11b63a284976aadcc514e808d14846d3887721af714b0715586a5d1a0eead2aaa725d8a6b22625ca76290d3456e5b)
(k 7 11 0x2dc6a9e65bc041731d898b93ce5a41d136483454a5c8b95bc3487c1de29d0d5445722132f475e21e2a50d65390709102b9838b924e628998390956be5ea16f31444444f910309aaab47c931445731d43e261fcc523ab724e5bb544698a6b0fe6296e5b80ad4879e63ccb76482dc750f32626444f324ed52de02cd))
(k 6 8 0x1a25c90778a745394a2951d5b8a56291ac10f55e9072353a30498bc483c054acd222609e22048d5c8b90dac13c61a212b9242c17a94f1093fc1e02b5))))
(br 53
(br 131
(k 5 8 0x5abd498b343e5095a909548a923af94059b45080c256a294992859ad511747e121fb1f4959af1)
(k 7 12 0xb9474c10f161972a90fd28d820f151c75531f0c93cd9a132f91731d0817c972ad172f35a8a30da9094735051b563ac560bd41e294d9de64a5460a961c44186a3538549cd2f1d126549823385caa50e2a454ae451bc54e1ea84b54b94bd3e5e1fa53e5eb52a47e9aacd13f6689ab5612a38b8426aeb530443986294cd30d46a90c128d4a495722a5861835719ca366bf63f01))
(br 137
(k 6 8 0x3045cbf47e9aa56b0c7bacc43e523e4c9305fe27460bfd4e494d511149502a9222929fe6ab144e8831f4896abf62ea3)
(k 7 11 0x7989d304a98ea94b913a0eeb354b0c264a12e4519315bb259a3cd6a204a7a4ca796e62a0d82f511112f1d7986ac75460c566ca430d47258787ead4abb04cd2cc94a6ab3a9ea38b8a32cc2e4c1988cd59bf459aa45a99a548b50597eb04a95c833a8c8378d3e5f01109334c33fd461fe30e4a6aa8d8a25c3c4b93fd82a72cc68b0c618c97fa8dfa16a14e6d60a0c5499a39acd6f1f))))))))
(br 89
(br 120
(br 131
(br 102
(br 146
(k 6 12 0x1451358dd5c2e4c95586ac8d76246fd326374f07f1a4b757cfda496b3f57264a6b4b1512a3294698a9acac64a52a4819ed2a4a02890d2b911ac9b294912950913352ddab3b)
(br 154
(k 7 11 0x24442b2411aa75a89f4284ae968329e7a14eb5236928908d356522930f13142a45f21fb310713f50246d25121c5929509e895356928d948469867184a84489294490f7c94e43d0938b1415646a3c52e367b2482463687be4ba2348fa36f93886745d1f43c4693e64c6dfab9)
(k 7 11 0x7cb16571107f186c5888c58f846c04fd91cf41c4469557ccee361bc1c6aaa2aae2e2ca429fcc5172fd91cc4284c92e6a220c325466aa54a290b012e51a12264a55010914aae56e12ab962cb4285aa28495a884ad250110a6acf51a2548da76895b843e92224919ea549e8d5a18d59da8b017e8958f69527aaaa2446a458b29)))
(br 97
(k 5 8 0x95aa421ed51ad5214558d172b46d6b3d29ea3855891459c646f7)
(br 132
(k 6 11 0xc51aa05aae6971b09b239a96e1bd231422d4a55c8b580d2d52871922af011766485780aa56a2471b2033b08b9a89153891236034b62a8c2e438b1646f7)
(br 92
(k 7 11 0x3f48da345491b46c944b51a7e8accd5766529448d16989314d49da473d8dad448d7619e3628f1f46cf624a4f09131e5a928731b45a9a47b8dd949696946cfd92be67648c5d9679da0cab07b19d8a3fcae62952368882ee4a8d4c646f7)
(k 7 10 0x6763a548d846c8e96a325231646f7101449328da4a2dcc518a9534894a9246eb225a8da4a69b2a8d1a49454a55ab3b06ad0d235d835603350d6a920292b16964b5253f49292ac521a8092528d9262a346898a3152a324c592be454932509014950e1fa654ab5676af)))))
(br 104
(br 149
(k 6 9 0x21ca8b1cf7082ae4c3a38a9538b93fdef1b14e7b95108d52bdd8e30c61c1422d1a61a1cf754bcc908a92958e23487aa50ed5)
(k 7 11 0x173231865c97664c6c909471d06acecc3908a5132d58e88ba433b14a6ac7687010bb918294af51c76963cc8f2dca357c2e51a7ca3afd9d824553052768dbfc828a551c5c536362ee2ef7a78f34ec9dabc2ed058ba76b90af51c74474d611b48a1ea9828837bbfe87250c5152d50a9275fa5bae45b9fb311aa274af51c76961aa5ba94415727faa49294a2dcfd82a449d559054c451e4282bfe371f))
(br 128
(br 149
(k 6 8 0x23e476ae30ccda3c6c4a90e11684a1d6a2e50930d8e1fca3a3461b159af314a21d6a6388908b2265284a359ad5)
(k 7 11 0xcd2a451e368eae4918fd8792361a3a6ad9c5a9aa4ec57d0d1f908a3c6d0f1aa799769dd9c3da371f4393f52d3b094d1e36354578e73f8ea1e8bd0c55848ca6371f669dc43d174ed5e46d175c85a94b211221ccaf53a54a38e91d23aa3c6d0f1738e91a6ac5d9a0af8ecfc94c3c57c5c16ca32bd1a2dc8bbf63a212cd6aceece23a950d5a5a3687212a30a9a5a36af08d6a85519dfa11b298db363e89))
(br 134
(k 7 13 0x3b88344cc451e76af2e4579924f5731d24a91892bcd1d9d93d41450cbd324b9316723167b470b92d9764c592f78dd3c8488eadd56426371f010653ad5e68784846ad4c523aa9528a3ad4c71e6a96182d4c741a1e8708779cf453a8e63c1428e8379bdd732b)
(k 6 9 0x294af0a78d87b5498e57c14478ab338c73d8c798864aac64c6d2b7fa5420e122bc244418ce899cc26962127f96e36a31637e8b73f5569585b94e2e4a7a396c4faae36cd)))))
(br 100
(br 131
(br 102
(br 148
(k 6 8 0x12b25a87d1c5563743112508a9488a90de3dadd2b1d17620ca3a9aa4c3cf72f050a14a35d9238d841946bb1ae762365d277252aaa4a0250c41ceec32d29280c3cf68d)
(k 7 11 0x2e6a28dcd47a9732d13550c2442863d449dc6d2a1527ed2c46dfb3b929510a38da344a946b70b518e39a54f6a996c043d9725584958e8d9ec28636a314285468f746caba97090ab5092346caaaad22519154949da5e469235511b2363d44e22761ed2ac71471b07f1f27348aad6f31))
(br 87
(k 7 10 0x4b42e52997bf41ea8da390f978a9868175228d3f572bb1028e8fd43e5e2b4d16383dc4c469fa875c887ce61b3b080d6513378f791c6c3d525468475a2489ad521134698a7b5c9252028d1a280a4aa925a9cb1492cd6374b)
(br 132
(k 6 9 0x9921c21e02732027f18a9108da84f52e522bb20243489871a5ae4a5c066a1cc89a458ab51237bb1ca7a8e91843c8e364b486a0c29d674051b239d8c540696a3)
(k 7 12 0x2ec5da54a30955da77514b4ab1a216f314ab1c0e295a5c6c3e8e21ecab4a98af71765496a1017ea8c92a02a92d6360f755aa4fa24a98c6c3de2a3dea22acd13165b2948c4c1228d43576234205014aa14256a229649676a32565a455ee916384a9472d3dc9c8c7969ee8d25a7bb156af51ee4a87112a7b8718a89996a4421d32fd5d9394c51b0ab3b8e644c87254f72d25298bdd6ab9))))
(br 122
(br 91
(k 6 8 0x14b4ed46202854a94b4eca8cac829eeab48b1c1572d27f2525e46ca60211b2931cab9882f65f290ae1751f41cc522cd)
(br 98
(k 5 9 0x20af31164c5ee07380a0a773dd5a10248a9de6b516a4a522a3)
(br 70
(k 7 11 0x4bc7b9eca190ebb262afad410e4c5ef435a98ead0a74095f94a1a52d3b638c70c7408c31525a52ea29115f9498ecd928d114b2cf3b63cb6722ec7f91f52e522bc3465f2d639ee7b10e26268cb58f3ba1a8c2534b439765a880a9d4628d4b25b0f2aa949a32f638879dc7f94347e528721287b1d9af3)
(k 6 7 0x14b4ec5dd3c3dcf65d9179dd0c4a55e639314056aad0cd28c8692394a56ae0ff66a8495a388aa558ef3))))
(br 104
(br 84
(k 6 9 0x86cbc414f608f014941f46d4cc365f4515e868af6391531642495471d13b92a3e959ee24a959ee0aff15f3dc4cabe1a21e7b7f842abc7d0931ec8e338ae918d95713)
(k 7 10 0x24410f2544d223f879a447fa151a3fcb940448897a1d33137eaec979465ba4a264af96e829ee917f8fd08acad2548836cbdfa995cb1c868ad244978a298f2f18e7ba1a164a21446e260f6a392a458a2244be8a850aa991fe8da4428e3a2e4c797c051f25e50d2f5d86b1ee768dc4dfaaf))
(br 128
(br 102
(k 7 10 0xa125263aa431cab54adc50e4a2365215e45dce5e9dbf411b2931cf346e8644c8b1733b2e6afc6d6e4fca2cbc29e97291025ccec45e862434b48d4e4be3f1b7ea241fc246872baa4c7798c70ab3f98f5f15663c3d6f2b)
(k 7 12 0x214fd5d887a365bcacad11b4355a87548fd46d6b130e65a98e31d6e799132ecc717646d6a63a1e5621d4b13543ad4c756c243f576174fd256424c53f4ee995aae45aa4a18e1ee8b2f548857993b44dfa132b518e8522647d138d91744d679dbf5121aca598e7b2268fc6d5aaf))
(br 134
(k 7 9 0x15ea14c463976236456868d3155f21132569466296f09242254e221cf71947b90e4e4a1c855e895190927343121af931a1a34c54c9391fe89c8457cd4c51317f92157d0d5ab50ff4767244c38947238483a91356c25422644c96e7705ba850f2b15e9292a89ab642a9)
(k 6 10 0xf62dae4ff1fea912d46dfea3236af16a549290f73dbfc1465b5396e7bc6d22242891fefd0f744c6c40a42ad5791542448abc84a36b524ab0adc5791b26b5148bf57313))))))
(br 90
(br 128
(br 135
(k 7 13 0x4842bcf551ce4449ea0b9959ea871dcc74c8bb56cbc5c8e2335521dd2b62c4425687978c312b43ae5139a89dd5c909ec66cae86d5094cf59a4b6760ab3bcb626fd2522527b5785cce4f5252146551765f45458bb2ad3b10e8998ea2caca3aca4eeaa2a4fdb19ee5b07)
(br 150
(br 131
(k 7 10 0x19a89d7c14aab428cd44d1e7f0a966b1c449fabd272889557e86111a7c9ad0a21c579ad321ccc71fcba9125e1ce8e2e4f518e39b368619b434ec8dd1cde276fd41839a55131726285954b35560a9669225c8dc559395c9fc2e58aaf12a66b1e967b)
(k 6 11 0x5498b1117257922fd095aa4fd8891b8f82e4f5a59ecbb46e5e1531107b54cbc5cbf6ce8709d9eb29a1a564ae3615262c4495c6cef470f346e563f63e2ec549127a9ee5ec7))
(br 145
(k 7 11 0x236764bc5ccfe3a4bd3984aa479a5ec50d59da5e4767efd1e66aa12334f39f8550ee5390e8b0d64d50f0997cac21257cbca3a5c7c5d8d65d498a92cd172335ab4b07321d727a87161ce516578a5cc47ecf636273550cda3a96266aac50d5a5cd61307)
(br 131
(k 6 9 0x2a49963c749a93188866aacd52e63a8b23a4e58a9aabc97a3a2acb9629139ac249da3a9ea6214b4718aafcee731b)
(br 143
(k 6 9 0x4742ad5a424af6a87ca7294d7e368d063d163631d5aa90c7568a715c778db141ed8e4a67e2b298ca636fd)
(k 7 12 0x111222798c55b6372b1aa2a4c58dc4c4452907b23c6d0e50c889ec476271b3b8fd2531113b475526291d4a5fb1b53cfc3d91688a3a4a4b9538445213dabd8e085264d51c50e53a2c7f236c795cbc519aa252cd475fa28e26334551225c93d3559a7aa2c2463a4a439cf59b1b1292263614e89519322455a6aabe8717))))))
(br 122
(k 6 10 0x2755a15b21878a396be40d72f41c4c92256856c861e41e5b437c8f31321ade6915ca343cca744d214892126498a42817c9294e44ca52265059ca4572c5)
(br 131
(br 136
(k 7 9 0x8929289a843da1e23c268ca2b9ee5ab91134c89ea72814c5722e61e710958e99a57c575c88ec8dee2b47344c9eae41ac73a4c8e120b0a467a950f62e8bbb0ae65aa921266854b34914a884a454e2ac55d2e264e445d150f0819e88b98d2c478953dcb572c5)
(br 124
(k 6 7 0x3f572911722bc912e66a227552e552a119a265722e5fa234c519a48bf4315327eae451e8a7e8b7d54c584c4e9731)
(k 7 10 0x476869dd8420cf61ed52a127a2647b176c2910d566c8c51549b1848a648990e71af8cdabc3c8e98a7e9570e645b14336aefd9188b18a9922a7126afda5cc42468738881131a59c5720ad2de71a5cc5222b4852de21c43ae696715086aae4ad0b9b085cd86967115a1c572911865c8489c4aea15487b99a336622e696710f79191b2e513a5a458b09)))
(k 7 13 0xcd30c2e99a414e21ec994882dbf51b98ae43d95e4c636f91058dc248d81ad231b8488dcc5f22534b2ac48a9cf788826471424f9b0a631b047d1da59de62fd096ca509b0b5418a7b46e8e2a65659cf73f4c511e2daa65a50c3f8a72dc6cbba8e7ba5c45731312f3161229c7128450cbc9594f4ad864bd572128dd3e4622e1f2114a61c45523dc6aa12a14c4314f631cf34ace291c45730d))))
(br 130
(br 104
(k 7 12 0xa52dc286f551c840a334ab4a50af97a84fe31d6e0d2c746a144c6b25c9130ad578e34318ec518e156c73dadc2371f4ad8e8d94a442bd1224572fd21a235721568dd3d0d296558c78dc7c51496d258f2b618516531f2a221f519fa8725292516432b7f82dea2ff43446e526f1728d08d5baae26a9)
(k 7 10 0xc746e3e89b143cd9aa1095c8488986ab62aa43f59a5489d2a4e22dc4be1e79aa5420c5798c75bbd41ed2f5bc4d223cc7aa26b784862b3462bcc6383f8ab48c4d9ab718e2ee26fd988a9122244c52dd9a4acab5492f7ec4e22b9))
(br 135
(br 104
(br 81
(k 6 9 0x1228fa0e57c7463bd513226bb25a6a9ea23b398685bb5453bf62657c475327c98efd28413b390fa54d463a9691394a360f3b)
(k 7 10 0xb763a445c9ea9d1faaf1727a8c761a342bcc354a844891f50c244f72b468915d89d12546a4431d22bb1fe47d2b61aa4a1abcbb211fa274d53f44e942204b94b49d46c1d761872d20e5155a929596aa845b8de3b8d514b929aa5d3da355313095a358e2441b47aa44854ca357625a2a9ec2aaec6a9727fa2c495fe1867fc95136aa855287))
(br 128
(k 7 12 0x3546380f6996aa34a157a14558469ecbb5c98e91113226896a83daecab1071dd768d5cbf408d7e82c8ba8d2860e7b226b75caa431c5196e7eca4f94892931cd54483dbf49dadd7213b83a047eca45bae44483f8e73f2bd72d5469292a4b9355422dc5c8b73f52254942670a9838915bcb556cd)
(br 124
(k 6 10 0x1aa4f5fa2a4af62c4c30d136a889aa58a1774509544ea29d11a1425da2a5aa912211b2f25b3ba8bf5721729125b1166c1c242d5a58b93158e16e914859a284265726aa3576f5)
(k 7 12 0x13a54c346ac4c514fd4747b4893b276bb4aea20f689cb4cd55889a4448b34b39494ae5e89d451a2bc912743d895354cea90f66ab3543070d5234a186c842eccd5c8a925a54b35561727f2dccd0b93d8b90f6d5186ab33aa54311))))
(br 145
(br 80
(k 7 10 0xcd0b9354cd808d52e44d5730912984929203092e6a2cd839fc2447ba7572122bb28da24246ac04546022ab3584c1d9a8d1aa3544a59a2e4cd6ac4509838950b946cab4ee0e23655c1d2acd808ad454515868525e7b8ff439472506722d8657b55a2a9)
(br 70
(br 104
(k 6 9 0x1c53a3d47bbfc874c8873f47ba7572bb087978969ab2b908a8c95eec72968da7641cc78e9eaa310a6a90141d4615735b5572354ad61829cd72f48452a8e3a257213ddfea9)
(k 7 11 0x53c28d21869ea31c0d70751a458b09152152cd4789d388f51ee66c1d22434f51ee1c59b078485dbf43de0e911ee9d05d13a459c47383b3662b903f50eb95d87eae55e0959da128f5485d92951c94f31525c912fd0aed51466a9571f1ab2b0fd15e51c6d122bc8b1aa7f1cd725545d27afd1694a6772554c1d9b01))
(k 6 9 0x8e9aa99629a2c72127b9214042560eb9242d18e8fd1ef07618619115ca55aaa90f511d3f8e30720283bf441d2ad55c901222202676190912b116ac1d52cd)))
(br 85
(k 7 12 0x80a12996289d245a2c72264a867244f721288c4d721730744c8ebfc44e2230e432b628928d55c9ac95923136892120e8ea545b8a52446783c4e02a92021ea80be52242440509839fd421aa8d22c23e0e3e480a356e6a9fc8387aa0283d8480c95113e56e915c895c4c4463a31e56445230711e257475b87f31c9183c0552cd)
(k 7 14 0x41c53d073d8855d8bb518f37b8f30d2a325e85a8b44b91292e6024249d1761bcf729047a5ae60ecd1a27a951444b93e60e2230766b544a51b8082eaec2eb34995c89d1257a89189aeda23e4cd6aa340b6b94eadc5b92b6a89514592c4488b5415c3a976473d9aab983819ca341e36950a591e0e5bae602115216271b0f761a742432b61b55a2a9))))))))
(br 131
(br 120
(br 92
(br 65
(br 152
(k 6 9 0x7f31cb714a31e8a5a863d454b9acac244fd4e96a639ec5a9fa5b83f54ecd2d4e24ea2c5a961494fd2567126a92b259aab1254d676265922d4fd4e9353f50ebb)
(br 163
(k 5 9 0x514a28ff2d4349ea5b430434bda2abe3e96adc2be8a4aa7a13a9596bf48fa1b35)
(k 7 11 0x4d45793564aac7e897d3e6abb12f25a92d2d2b4595353d1119b355593548c969fa53e6b2f5d9354b4a2a5b1122e516469794f9aa3c52c954e99b1f1ee4acbb97c37123f095b2886cbc86bde8a49cb73f67a1769516ef711a4ab364a53ccd9a90d12b2d14b1333b66c942ed2a66cd59227c9a94a7912b86bdc9ab34e21fa951fb2d0957eaa32524a5661a1ecaca3d2a66cd53a55)))
(br 85
(k 7 11 0x15743c3b91e62ce49abf43bd2c54d3b3e4f6144f947a544ed4747bdc3f67a584c13f6620917e97c7ca3e6a1f4731ec36a3c7792b349a94a6293951c5da72774adee4d43e6620ee2fc6e6a53d3b92aec3bc3c469f32b669c47b92a4d52524a910f65ba559ac9)
(br 93
(k 7 11 0x97a562864a4b52519b358dd7c4347c8fa5095986cd65692c3c19a71458991c4fe59d0d1fb3143c8c26b1baf8670a94d4fd43b043c9ee2950e719193b0873d8a138d161e7712f2772524a3366b1baf8c32622567227ca12a68a3366b7313e4c51a61cae468f)
(k 7 13 0x2be4b4b12d495358d91b0e2808af648ec9acac3d8912d63647a592f4ec254792acae1e9321e3dd3d8d89323c1c4ee48d4e3151e7913a5496a8795b0c4e466cd6363351e2bc5ba1c7117c7e93544495c959a26b254450ea7a580ca87335fa389325f23c7e871438489c4a5bf59aa7163a28c35acae4648cc30be95111a28c59e8c11c52b868719a9e61e8b))))
(br 98
(br 100
(k 5 7 0xa7236a31262a5565389129d4709296125a59ad26558a717a849ad46af)
(br 56
(br 97
(k 6 8 0x5f0ab9e9ac95a7a7911655bdc54854a028b359eeb51093e54e424f955b341170127c4699d560ee36a3)
(k 7 12 0xa935a4c4a8b51bd528b129405398da8c27c8b24d520911ce966b538a909f359cd561231b08ba5a9c5489f398a9489ad470913b29cf231c6f18f4b358a904e55594a62674a9eec75588f0beab048ca5392fc6c37875405566b51a9426a84a46a74582daf39ac24f95182ab2b9ac24338fe87be556cd))
(br 166
(k 7 12 0x8da62a323628e4694abc91a36c308b528b54f94655b340d69157891518a31e6155226b548c32bc2bc8b46c6b48a8c57b35422bc95bdca3335572515e2bd4230c4983d8d73948abcf22a4509291e46935abc8db0d4666c044895e618af30cf230c30e36915181a516a112345a459aa7)
(br 34
(k 7 11 0x1ec53a2c8da8c8d8c1988639ae764c516254f7559311e73b276224ab9897c799ad46a515622d4e15739404d60914a87cd1d465f0ea4be026b9dabc23cf214254cbcd709256494a79e9257b88dc94a751b0c4f95e29c8f618a1245462447924aa129d160d68d2027ca044a9e44f52594a8556cd)
(k 6 8 0x23695a4c29e967b10f5799a1e495334b5478cd53a2c2950914a2455f4b498246af6aa444895e66ad51620253cad866b)))))
(br 104
(br 97
(k 6 8 0x28c55a9c559ac1ad4a5594e0d6a52145dc95468d14e559464e48f272a74ebf428c6ba2a5a10f2b8686b3dc2ed2b50cbe4aa9)
(k 7 11 0x51af428e3645adc2535559464d652aab0d609dca4e241a8d7a26231cd641a4c8b152478d62767141a8d8213141a8c47a1a98a2d6e0e2c712241883244ae47cc746a8d56a52529692d10729a889512a7725292a0d6e12b294b52524a495aa6b5484a8d648d072d0d7257e88da8c8b2aca71224bcd5809ac3e5564355549676839390129c2a4d72525e7b90f17a831fa91519141f5762dcfd41a1e8aaf))
(k 7 10 0x49cd72f07945a1d82a51168da8aaf18e0e2c10e2b5324d632451296575192b26b4b43c2435a56558a35eb0c324d642529324bd192958d891c6c91cad8624b4b1fb2345929534a4a12710b74ab2556cd))))
(br 100
(br 85
(br 102
(k 6 9 0x13e28cc115e89a16a73504899ea67112520c5fa99fc4c52a3053250898b043896f514883896e9580a9c3f50220c7f508f913f31489272dd2a0f68eca4398773fcc532b9)
(br 92
(k 5 7 0xef133dc389fa7b8914aaec8084f9c66220c778992a315eeb5)
(k 7 11 0x83518837bab428e0253b141c4c57b84b5a2a9304bb899f420d46272a92a27111daa92d92c9d2a2c2bb89a442848aaa27ea4e8351850c9450c562644c93214226fd68a2496a12a162abc3054e2d58a24468aec244852dd422158aaf8992d244488f22de2a96b1c93a5ab54a91516f2d0673595e304bea12a28498213544b04bead16ac5518c72d44fb0444d5e2c28325522a1315eef5)))
(br 93
(br 92
(k 6 9 0x24e9a9ec4993f5f1324bc9d438fd4fc8c1fd3238949545472b2a8caca8ab3433dc3caf8fd1c646272a89437e9ec71879dc2c268a627b4e86d1c5423f47eb445aa544a9ee66b1d3283)
(k 7 12 0x57d232be9187ba44cd4195c84c342dcfd4c9523f53a1275193a91cc44e91d549f52a2dca907b9493b51508a1252639237aa8caf358a9122af03f442a4b513dc3e269d3b9150a3a889395d13968f5455ee57a450d0692344b64e9151b1c51a264392518f5118e86ce64e7ea7506d1))
(br 81
(br 141
(k 6 9 0x44d1d4c41fb254055e6b12a0f695548d610aad2846b57b448083464a4b6034b10135c8d5e272a915e2772d89a126b48b1466891359254d48e8c584ce462a3a3166b31a590d31423612669ae46a7)
(k 7 11 0x20c8ea62849a29d11f7a82fbd4cd98b1c2b6128993557846bd4305eaad15ed1639ac6290d31d5a17a2055ed1109868fd63ab506226d13149490f868f563ab46689d2062644e9631ca14361ea713a4a457a12a5d4d022b47ab458e1a3394261a833d898c5c6894b98c5460c943348499a8daf87aa135f9782a58a68d7e3b29182578a7316130d060bd509568af68b1cd73b))
(br 73
(k 7 14 0x1131ac63cac2bda256c6c275291732d57895638849faad0ad40b0456ad456a745ccb45cb1e762aab531e568305aae5022d55a08756972b5172c7958a918ab531cd6424b90c54896b138dd7c284b98984ad0c94c4e7654460c34b931e570f15e898af358af44c19d525a880922c5579ac609525aa9e362a3134253115ed14e89abd457b458e07f24506af14e41b1c4c42c9ed1a405fa62ad5734b)
(k 5 7 0x4bc86972538a763cac639ac5a87ad2d8e3350f15546a0c2e62a92d2d5e7b)))))
(br 135
(br 104
(br 65
(k 7 13 0x9d54d0d9d86abd51609ca456e7e91448bd49d55abc10256ced4649c3f53aaf3d556c70c743546958af15e792767aa8d163d45794a7aa8c508b31355b0412a92d444ed6494d5545938c72744ea55722744ea555e277597a86a9724ed645c93a7d13b0d04cd653a594391d4b4a89649d885a494951551949f4a29ea4ea8626bb)
(k 7 11 0x2a42bc978a1898a795aa4f6c318e1ee76a3061a1c95548a751853902af152c350816586a92bc3d55e771025ca1aa73ca2c1f46a93b554364e22a7d1aa63d550d5489510ea9274ee1ea870f7134687f13aa9145899dd42bb1455c9ea4e5438e8c50c354caca71ea774a93b4e4579ea3b519252771d4b42852244ca626ab))
(br 92
(br 65
(k 7 12 0x7f5a98f2b091285114999a1e58e44c7933433486d465280a34b72d6fd579ec16eaf0e2c13ca2c515153f48a7a95352c9544d6a1c513608489427c945809149eab27cbd41e6227166aac1c542495156089c8c1a49f4a2a5a4d60288a734318238a86be0aaa39f42ea734305d468e2a1436b24951309d97a26164c7b39f43e4b263d0c4c982204e2a113a60c36a2bb)
(br 85
(k 6 11 0x60b14a94ac450c194a2271202f523a7a89abd6021c6234b202a89ea950a92d49a8b2c13bc4c408b53d8f54f888a5b433987353849602f51c4eecd)
(br 93
(k 6 8 0x12910e4f9f4a89830d09d1c62280d0c88a029caae52501b3ad44c895274c1548cd38a84355522aea8c34e21650d5a8811c4869f35126a3ea1ac10b8ab335a1c051a1ecc1226669c54277)
(k 7 11 0x1aab5408a931c2f8c73b8ad3fad65693129a884a90e89aa4cd80880a3e86a9cf2244f90f29ec444a8f261c056a3cc4d51354b0d427b2a21351650ea9809820e2c122a4a64a6aaa49550888d2539071a2a92a12530d20288932955a8244eed516e285116a8e2a9222509014454e405aa444e2b512962a8e27d470f5a1a1a1eb3962a0495b0cbe564f53bb04f28b))))
(br 128
(k 7 11 0x2d466aac2ac8b6099ad50af31c4a8f20f34557ad4f614550ca4d51273cb1d762d428e4e4d6263e49a98deac155ab414557ad454942cd3d82868a94ad5163d51318689b04cd55a9c619462d45aa5430c7a9dd2b252a797a967928d162bc4ae72f5254529867aa8c96a531324a9694d94b3556c5)
(k 7 11 0x31cab15695c3420d7628d56ad18e5190d4591d14ef555b14226772268ea0d7628d13558a322666aac28cbe53a2d8b291860c3549e45264e0f35554ad42068a4e9aaa13d86a9e4b528576305560c394a2c35516a11524a8a966aad8b110ab608b526ac1508a1444939eb511763d426af52fa8d1355b055a4ac6aa7a618b5305ea8b0f52f94e3d460db5464a8b52bcc18991113ec166aad8af9))))
(br 145
(br 85
(br 102
(k 7 11 0x93c0480c24306120e3273f602a70a98884f8e2a784850c24a9a9b290e2a6a56a980b147e953106d59489ea63518093584823ca1314a98e85aa3ca16ac440be8d475173138850cd4a98a16aca496c05eab9)
(br 123
(k 6 9 0xc10718488d18e4f8ee7160ab41f6723044fa3aa98892b84b145a982548a1315491825acc61212e561aaa949d1e49d06b9)
(br 81
(k 6 9 0x27d82ad09f548a98484f9ad823d50911ec112a992a602c515112257ce49cbf4619ea2352948cb4d6474a52bd062347e98a54c7696d1)
(k 7 11 0x18aaf2d457aa419ce2315eac1053ad6020a7529867114e62bd58229c3fa44404c17a8b5389fa8328a59ea32b5c83d582a71095a8713d582ad1ea57b4468a122a5093d4af80b144891695838b04af41ae696790a962854b141c522579eab5808639232d1069d24e61a3aa913957bf5a2252a9262fd2d44b5225abd57295))))
(br 80
(br 93
(k 6 9 0x3b90647b04479070920220e12f50913d51a146c354b4419a71458fe304713b84a9fc8d2a466cd51e30c5f26a234a921a3e5624506b9)
(br 69
(k 7 12 0x4d59abd13580ad410ea79a92926b093891ac134430453a52cd0d55799a7fa897320e4e0a743b048486723c7198b366ab919a5a8c3689015cc409872b5caa429d82335723cc9ea44cd948af304a911ecd21a949aa9519a7129c96838b368aa8ae6221ac4c91eb925e5199aa784848aa4c126254eaab509130d098da8c988b9a88712768faa929a6b3602c5)
(k 5 7 0x95862b34a935b0c15f4b1a229e12234a919ac580c6cd6a3)))
(br 90
(br 92
(k 7 10 0x95b0c30511868a76285390ec10cd539c6621ef1b28a336af2b47a2c3fa1a13538a2c568cd4c92a7f98825f3538cc438c34ee4f4cd12258652888a3a9e9126b5798dcc9a88754cad1e1c42447e8f4349a9fa1c48746cc506bb)
(k 7 9 0x549ad4627b2713d8da52fd23a8499aa945c041ae128083493ec106b84aa54627b014ad8608348c24244d688aa427b4f4898643c0576ad2020a980c6c44552608a9809ad46073b0aa44bd22a712a53c4452d4ec12ce9799a26481a5c0516c5))
(k 7 12 0x30c34460a12c551c6c61856b0c6294b4eda2a3609ac2a4c168866c04d114657b058a27433662335069f10948a024c982af1311453f6627166a9d728b0479462a50f2909251c35824047ace509434244fd4393b3109d19cc7b68a9274f7ab94555e568f09da4f29404a4c26ce8687121c66a7662835c843aa47e922549391dcc32e53a1069d1e6b943cbc929ea27662f70f5418f535a8da2bb))))
(br 150
(br 80
(br 65
(k 6 11 0x42576cd16eb50d55bb04274d51eaab6083556eab5789d13aaf02dcba95216527ca447b9133de527cbd576d104ebdcb54586087f66bd5562344951a9d0f9a3bd576b9)
(br 85
(k 7 11 0x1091872980b34809f25bb0430c11af948c954624457851aa58606b2eca4f948aed2a15248c7426435aa6c22caee26d1066c45094fa3a0a988a12cd9584aabc7a986a3152164812a4fe51b3602c519a354f22a4b7488488f347186bb30440b35eab9)
(br 53
(k 6 8 0x949770111eb5304d508d1eaa36095e1aac354844e52651867ad7d76d118223b139495f1ab4b88a121865786f5a94d51ca44994d51c6e02c5)
(k 7 12 0x296b50912e55244d820feb95ac6c628f94046f8db0c948c54788eb44f940636a31460c35495ed1404de16eb534415f018d9aac523646d6ab9a59ec6098a2031b5797223695b450137857a34a91018d9aac516ab93b82d58ac3152629bd1e8b0fe8d87f5c8c33d45492ab947913404cd3047b8c3236474f530d1e4edcd2a1fc30e526527626d10c6203438d9860968f29ea1a8e7bb9ae48ebb))))
(br 85
(br 104
(k 7 12 0xc563bd43160241abc7aae4339222dcfd3545b86b6aa455e2aa6d172fd05daaa62910c33d527369274891d49dfb675d86aa451d2a27e9aac316ef563a544e92a494959393b09154a345493b1d528c512af90834ec755e23c93a8e6b618234bb41a745d98a7930452d6e46a45eaa30c580922314c33392b24582314a530c98a44f512a5298a7ac054609d9dc755e03ed45434c9721ad536111a6a9657713)
(k 7 11 0x7b99a91122b711e23d6a48aa444e96fd0da6689cd856a2ec3c8ba44cfeb513b51d1a40b36024e4b712a66880c4d0623d0d1f07f5a86aca4f966a3d2223d432dd82f504fb3461aa6224ad13608f7334959e44e582f55c91d17c8e9aca6a543d532294c354a8c5a89f6088f2144791461d3553130f55c92b09523c8a2569a7b54b3602c5))
(k 7 11 0x9322c4d69ea387ba1aec2031b0bf2b4983f926995d91625693081b094f50e0288aec8b47d7c8fa622a4fd2f846a6a405527b239174b11a7e88d11e7f958c7234fd3d9434c48f4583d532274f74313a8f05d46a4e7ecc576830c35492211f091293592b47c462628c95a3635986335175f0cd44e766f09515e6b4991b459474b808c322d72c5)))
(br 92
(k 7 12 0x18a7ecc44c5f29a90f1b3b97520298bf4a52f84067a9a8799c88798c6c4753580a22899e67b23a4c628fd27e624c51118ac10c584a223f535989c54e8b11195a7213ec528efd9891b44e6a23b43272c57a90911d62c443988e9dc9f3f88eb342f9e5173138aac23b31145456622c7819ea73113888ed0d1f4c51a0e3310e2a19a8f94049a9f245cc5fa83)
(br 98
(k 6 10 0x1131eb3915e2a59a2ae271123a988cd4a91d4453189be4305f254a5e19aa91eaf9a2a6a264f99891b20545244f59cc042a4e20d70129c718d835c04a71c55709)
(k 7 11 0x404712dc849390ab84cd4559028d23663bf43998ea980a9c7e8f59c895525131c46392ab72a62221c5590263bd49ca6aaf8089ac4d314749cbd5f22ac6aa026b07198889a4cab2c89f1aa80a04499aaf9358651c54335122508e255adc355265186b39aa612ad))))))))
(br 137
(br 104
(br 100
(br 93
(k 7 11 0x83978e21254ea0d1a2367d1566b54a6425c8abdd2212aa92f9251c424f2548a3506a325e2ae5a1267daf929495053dc286bf15484245572d418af1530d12aab3badc12d4ea0cb92c93b1732f1565ccb4d610a82cb4fafd)
(k 7 10 0x46d6e29c5c9ac53c6dfaaf105868a724636a908906d41a84990fa41a456e314489743d91f3156e897e82fc6c3b9223ebf44a8eeb754aac2743e53b4b13a86ced0e3dc812743594e1ee5f29d8b1b2ad222ac50906b70ab8f8ab35bf43f5124891b42b155ea3))
(br 130
(br 93
(k 7 10 0x30448a8c284955195a28cad2850a7f15a565292e5828d0ab3fd0d3c94710f2f1828d94adca48ab25c4396733a0ca4a62775cbf416c8d3388e37956524ff4346f438ff12aab434be2e446aac46c34eea9)
(k 7 9 0x44aac56a362dc5cbf4f62dc5c912fd55abc86a3625d722dc53ae65615b1b5191b0f70f2528da232b61887bf5110912f91ab755aa452c5b94848cbc94a365643487a3e43e972915b1b519292970f10e4b94f2b619291122dd227b12748912c317294a3556c1))
(br 135
(br 93
(k 6 9 0x6aa1cfa869432f3f41f4a14365e11cb3a1e864752d165fa1f4a10956a91ca89823c9330d5ba0c234fa50a1a2343daa4b79289d13ad51524ed942427b54c3686164969f5fa77)
(k 7 10 0x97a527b54a1c304fd3da9c538fd3e53a51daa86860aa453ade521fa92a74928b790b54152a12dc5498aa792ca6961aab717c2be867ea9e76a30ee5495a2dca99285ba0c2556e771213baa5aa14e14b214b4ef43495821498e86f969f42f94ec512d8ea024753d7cc7dfaab))
(k 7 11 0x1aa8dadc609865bcac608c13f58612753d8b1b1527eae4608bd25e8db1602a3358c518ac123a3d972b73f5069711a46e4e12ab97e96e1eaa32644ca144c8f594a3461851bde364eaa47a95f1de36b750aec5b98215efd1fac10a9315827ea5c3f63eb71fb178e888aa4a312a62bf44889157952b718ac1808b71fb1712a469aa3f4b7418d52fc9d76ab))))
(br 98
(br 85
(br 100
(k 4 5 0xfd5cad4a9089518f52256e225faaf)
(k 7 11 0x80a2260a8c46d729723688bdc7c85797d82b7040bf4c15ca9c8898222f214245c8bf114f844c847ab05118e9094445bb06564acf523cb72223f51132911959eb2780cb4989fa146a184866ae42253f0913e95aa6222b42a68e9595a7b0ad94a128d0fd5c8598891184a7d83051821f2cd304ce404c116a66982f95b85719a5492127d82672f9012d47c8674fb054f0f))
(br 81
(k 7 10 0x9116c97109aaa0c5b9070112d7fb24325ff050d5848a98ea024343f4deff649013e45f29e1f3b1ea44992878c150d113283da627cd0c7c992fd07b538d6c17f90f6ad2c88a3a80854c75014b898921a7c75010a953d2d6a2b42b54212ead5494744c442253e2b2549c52223ca756c260a4c44690a48512af0ca4c52144a45931b)
(br 97
(k 5 9 0xd54faa4af23c9714f0f19a445530511b7b92e2228da5d1eb5)
(k 7 12 0x479aaa922e2372b3d56ec10b91fa4caa4a79727fb04d6972121114fae59a23709256568b9256a74bc455214e811028327ca59062d92ead14e4bcad830512e3056e53c3c2e5fa3f55a242ad8d92b102ad54b24aa992879119594b8b92f172489ec3047b5c9ad2e424fd2971121e0f681a5b054e07f4191f2b0c9369ed6e17caf1016685f4896c2b54b2fadc172549426090a56d2cb6a70b924e9135a5e36b5))))
(br 92
(br 85
(br 100
(k 5 7 0x3351b12e4d54ea1ab42549166adc27c97409124885acd602fd)
(br 135
(k 5 7 0x19c57adc608a9305aa23efd7c92d26ad53f602771fa0e3433f582a7)
(k 7 11 0x26b6b4441827729cf6fd12e26b5547c7ecc4ee4c4fd53c6c3d49889e713b8c153d0c30448b55522456e405fa0a96a9fa6712e54c6c889826a8ff47dfa772227e8fdb386aca495913119391124a88d45ee8f2d866922b716ec110948982d57acb46696a84a4a2d55a2a56e2873116b29608cd2ec40b05fa1c484c9c2a4b62a4e3470fda3a7c93b0e2305)))
(br 93
(br 135
(k 5 9 0xb32f1427ea86f91fb0112550ea280811b019acbd436089ac05aa25a9ac05fa77)
(k 7 12 0x609dc548ee8f1326091e5b3d4939fa20d3210e3bd84418d7116a8d53f5173dc9891b3f60288c9d1eb509d2663660a222766b23c988d6651670d28898248d3ef24e9ddfa9709f25d1a12b2f41880a0c9aa4a4d602777eb2454848974b54252524e57d5311479090eeb516a84a3484a22a95684c49ac24ee8d0ee25e772daa582292aaa2ea39dc3b9674b8c10ee9d41cc5fb05))
(br 97
(k 6 10 0x405fa6a85092f11828fd87aa49aa4e1dd523d48f4b83b8fd53d2c27cee3f54e5b13e95a5e0a1527e9ee1ec110e12e3566a7b14b25e6a2b40e2979ab06bf1b0f68dbf4ee0964b4c149cfd3da5d1eb5)
(br 135
(k 6 8 0x2b4c11642dd9a548959dd83250b52a4c13bb545b951569aa49cb70b6a723a9a9dd8215a9ec7c2da9c2ca3e777ebe42a56e2a4b556877609aa0ef354f5fb01)
(br 100
(k 5 7 0x1c42354346d6aad07715e83668f92f522b712ea586b33496ad602fd)
(k 7 11 0x11b24e4e9ea6ab343bb0435895354ee2daa45b8b72a622295825553114b017ea5c20d01938469fa83475019d8974744bc063624f119587e9ec3dd0c7b88ebdc973b85496d4f1ba5ad48d846d22b7153110b788bf42d9fa4bc7b27c3ba3522c1aa89396e8325c4951a2d6861c4f65bd2c5561288c6d5a2a4b510946d6aad12f8488366adc5b96a49cb752c9754c44469524464e4bc8d5bb065705))))))
(br 122
(br 100
(k 7 9 0x15e92a8c86927213353e556c10868be7b518ff0db0d28e5f21a775d86d28c7c8daaf1f236b047ca4556b719a5450d0f6814954620255ad56e434939270fb0f1f2919aaad82a7102435825a909182ff0d653a054624e1f2559ab0556ad)
(k 7 11 0xbb5aa842856b2f354668ad4bd6a335ab0119a569216a821e86ad132535222534b4acbb50add6af90a33fd0d0f9409fe869ee1e8285bd252027cdae1f352dd562922929d3fca1aadf30f4155a0d587cd43e5099acac6ad2c56413e868990a127caac2870f909217ca127114723e4bcb47f9aa225574b9092d4be124aca6a7b0f7cadd42c1))
(br 86
(k 7 12 0x772369723655a9ca3b0ca18776aa36af2524253d515314a63650daa87129475458da1a6096a1527e9ad5e23694a1d463f556c91525a9762d4bba28b516ac1948b50eec15582854357c8415e7794ad5aa276af12fa2ad4154f62d976a90b4aa2872f8a953852aecab3bb061b0f)
(k 7 11 0x40a8c25d52475fa2a5471b05b7eaac5b9827ea361827ec6e962046099440cec8e91249c2a8da6f0da5e96ccb1b0814489ab0447636fd32d2d463f45a92acd55b24324b7548af5a99a7e89a99461c35823f44d61ac12d87eb345ba867eb05570f))))))
(br 143
(br 104
(br 85
(br 53
(br 126
(k 6 9 0x1925691d4ab1c98b044cab27c992910fa4991d3253248925405124752aaf0c74a8a74891d2349154b0c4a85b15c9720a6a828d8d594a99d521ab3d415824142a4ce953255eb9)
(k 7 9 0x82b047fb1c244d52b58e30cab92551c74ff172415ff4360a3463982252c1828a33543698e1c546c178c9c64927618af2e63630caf49c8e986c7928b91f43e851c751e24a6746a94495e282a4275608c7244af24ec306d16c9196ae5aaa9))
(br 83
(k 5 7 0x172fd27449d222455a0f2c37eb1c5b93d4c5fa62a422e47a9727b30e0ac1)
(k 7 10 0x242c7242c10796395e2bc80bd490bfd82c50f21e4992555e41582b71455c9860f6958e93947492b25fea9152415824151d5786092154a3454a558648495414c97fbf42e4414ceff54882ae439bd482bfd823d4ff6383da24992555f431228292a255055c8b91222e4ce950913f573055483aae494929929295cc15823c4f523a7a89193b047eb0d468f)))
(br 81
(k 6 8 0x3d4c310f6190f325ea1017eb0cf5a59ec7c94a415863c5052bcc353c6c3c5051e2a524eaf8d8f13244758261a346399261aa461bf6966b)
(br 97
(k 6 9 0x11ea52b431cd6c106b609058dc9c8db143d890c163643d0553828b295255a79c14d6a920a878639526b1053d90535a9e9641636fd)
(k 7 11 0x414f143c415727ea5c5487e8b9549ad2e2a4a58fd35abd921faa72dc94834d24a2ca5fe4fcf315b2b28b295caa42b64a4c4939ff2953848a628d5cb043d84855aa93f4d6af8282be9614f4ba19ec98ab22bc913fe871b0a521cb95498e1728eaa4548a562b054f2b07ea5d7229452a343abf5823f55e47460bfca5abca58752d92eb9549ade293))))
(br 98
(br 85
(br 65
(k 7 12 0x2e45b9cc8e8715c85aa1f397a898a52b94260a09e284733cbd4968f282a9642c10797c9058485aa5a3ca0ac17ab1c3d8b9254ce1e290a85aa27282bd48489c9e5eb216088928450a7a2964279414955babc638fa528234a560942212c744c84c957836adc7c9e2c77f8c1142609b422582c77aa8c789217ca9a928228e2b924278be5fa10f484ee4f11a4f9f26529c33cad82cd)
(br 83
(k 6 9 0xfd1e2c71e264972b51fa215422dc8f5c932cd1727a8ff3d47ea731da590f90840ae49f82873264851011d51e499f26d0f142a7d9ac1)
(br 71
(k 6 7 0xc1172f10a512eb978a547e96a3c509548a513eb960c141c612809012a49f60844a95e2a313e49e0213ec123a80aa5461530128c4a5830528695bc4cecd)
(br 102
(k 5 8 0x3c501236991f240521549724cbf40e657a34955c93148532b70f995a3a808672bd574fa1ec1)
(k 7 12 0x9cb04f14c49ca6271256a19934916e4a48ece53160ae431e36a1c041eac12f8c13c4e23547aa3ac15ccf42d43cb05ea354404f278b1ca921ec1528b56185291a3d96e3b1aa7ad0d5f21046abcb55b9317e8ff13ef5424a7ab28490f9489f4ae62b960c147f9011aa970f1485fe67548b91fac35a91d1e2ff6395e95)))))
(br 149
(k 7 13 0x192878d5305e22365ca5c8296ac7a7890aa4c12e4548a5ca4b960c14b514b609aaf17f8cd0a9848b960c1457e4e2e4cd63bc51e12ef10c14bc142e56a7899a21260ad4f17fd2c534c193c3d4e93082c24f12e58e31c79a4479ae56a1053c52e6392c5c9e2908b982c9d8205b5aa0ab730460a0278bcd9a83090b552ec3)
(br 141
(k 7 10 0x2e5010c3489820a938cf6130512651c594f99392e7128e5b51bc4414f12d49749884a43052127c97280ad58677252909461223fcafa5a8d921e6c13241c67b0915a64c860a296a1a4c326962d85b122c932a8de2a7)
(k 7 11 0xc306696aff5ba0c64a12608c132509368ad548f1304848c7355ea7f9b484a7d06a316a639461e2a32d8254ef2d12264c14f14b8b53f50916a63879578af18f093fc3fcda63bd5472d0ff5a95e262fd5c8c784857ca498ae50960c14578af518a312163abd12f1418c32023fd8284972485093060a648ff0c98495ea378a9c3c4d5848c77a8c75c87ead478a12a37f8c1484f1212809e264a434557a0e967b))))
(br 122
(br 85
(k 7 9 0x202b9122c966c94405271f280a43435aab4488cd508912127ca02cd5cb544154e5c93932484c147ca72485393c91f3514b9c9f2146f9508f95cd0ce2c118251829e12c92e42f94e5cb060a0dac929af911a36922b96692d16af909166ae466a7296b252ab7)
(k 7 10 0x30456860ce54ea30835b9272dd732d15a5c92d16f09648849c441add83050a36089394ea37c8951aaa3808c14e54710650d0e430f0b530463ab546354ad04098e6b5694ea34680dac11fec951a9c508c7649722e582284b9304b6835bd2c4a52125b015a89720aa71aa5ba0d8210f6aae482992b731c484aa485017985ca12ad4685396d6eb50b9828f932484c14e2354b921ea75bb05260c760cd5872b))
(br 128
(br 86
(k 6 9 0x424d64aa42932ac28d57232862e506958529872155c3c090aaceec10849ae36252b947686b5468a2b2484a3ab5212a308d9dcc75ab0d523051d16a55ae48795618e6b5ab0dfb4b)
(br 92
(k 7 11 0x1072d3c50f0b566866a4d921272f78c6c2d5aa1b4776087529435b0d5223b6111d5ad3c3b8b535b0dfb4b2462b2971274ba0de23248ecb41828d28aa98ea6af143d262d4a916a1527921d2ec161cac3b9526a8891ddfa3c4a92d41dd2e57bf52a49c3bc9492952c124ed50ce3bbf44a9453badd9aab)
(k 7 11 0xa3c3c60b0c474cd51982304948c98ea12a307960b0d522d460c74324d64fc78b0546cd30dfb4b1fa1454bd46a5abc1942da2546cd6484265e4a59a93109335124c4caa378c6c789923cd6a21e9360860c3d9a305872b0b73f56a186fd0c387c858246cc118264bf487add9aab)))
(k 5 8 0xb52844e61e1572782b0424e3620c97097798979553260a4e560da5ac6c4b95eb716a82b0556f1)))))
(br 149
(br 104
(br 83
(k 7 11 0x87a0b270f28289da890f9c861c3d2390a3448b14979fe49cb7314ab30e1e098b1d0661c9caca5220d72b712934b160ac112248c60c3c18e609a643057f8a4c157210d284f70f1497f8975c9455258f0561aa4638ab4c862a944e952b918a918d848b1c7fb144be1a1c4798e8a982ae5e64141a60aa50a582ae487a1d8220a1ed0b1b13a0f635d2c6f5492ef327a5660a24a8e9d48554b0586f1)
(br 65
(k 7 12 0xf3529565cbc42e5e2878fe3dc494f54c9aa43d0556a1d1a4b50f23d112b64e0a13692d43d0542bd441642ff24224eab3565a32529828ff87a456ebb17278a1e21d1a12e7ba958a41487c348ea1ef1938d51ea5cc145289cc34d57a90d165730f5bb049386aa1d1a1c4979ee8d5c90f2428aa3ac95b882a449c8d590bfc8799282ae55a182f515a23582242f56a88a92796a5496c85055ba4556c7)
(k 7 10 0x49cb721c244c35da5416ebb4aa5c49c5ca4e8eaa52aab12ef71824f52f3dd766398a3fcb90b946aec51e7aab54c8c8a85bca5225c88aab58e5647f9872914a5691ab9608ff222a4ae5530509d5d88ea55255c83dd8257d8e9312725cc782b0d4a1728b11d7f8f731d4a5ca4c91905355fe31e3abb548c33fd471826197327051d52244e2bb8ea542e4c14692761c1556f1)))
(br 122
(br 83
(k 7 13 0x10110982ae420b0979b24404c992905116c95bb3487a0a2458a20249e12c579848aac245925b084cc5928b5bad486957919098292f55d0d8783e4ce484f70f00da7b5ad270d9ca4284c164e21ac921b0f21a19c8b1b4f7055b833c3c7c9094e60b273fd8ac1)
(br 71
(k 6 7 0xf91ab0916e62b0484ae4808f79a9013344b9eec162c8c314a109ac9de6b98486293518ac75cce44e5355cc258305)
(br 65
(k 7 11 0x55b34b53ccd5109868f96ab04649095a884c34d560adc43d055d901212c96392f3cc7c87731e12b71217cd0c43d8f015a9053dc27305939ef0d0ab27ce2c760ab40b7949fe63a456a1214cadd9a49d0f21e34c343dd56d5156c760b1466862a1280ad65e31cb54343dd6a63d0d5a3dccd6a84bad42b59282b1de61224cb356e18e414f9a19c429f3982c9c339ee21f2f4b89f63b148793982add82b9)
(br 98
(k 6 10 0xb53e4c90ff31d4a8796a21e7d29556c116a1aa8b0c73fe1e9309352aad827121e43d5630d6a2d4ab638ab66c046684b863cecff87a4c82a464161e8b21e7ca129caad82b9)
(k 7 9 0x2ecb515635443e86ab38b042ecab609092ed6ab718e4861e6492f17655d0c8693a84add6a0c324dfe63882d0d567160ab424d6a6689d42440686b556905335e643c4061ecd6a855a8620b398694271608c9284639170f2ad6eb9)))))
(br 128
(br 83
(k 7 13 0x2a4c13344be12608c5888a919ac58d8b979ad4424b933408784a3b5779ad4438c95493b62b0516558c161c8c4bc7984860b154a4bc609e5723059a182a50c13cae48d982cd2f89fa2d0e1e6335831d9383c98e4bbcc3698ec161bc45b98a608b53054a15a609e454a1d72152ad24ec1618b93c4c72ac60b0d9b0f)
(br 98
(k 7 13 0x305722d592969094ede24ee1e930a5608508f2b93c5525aa2c1e2c72a4c1528955caac5a9562d4c7968a52e45292325d732f78a3c2450f0d52ad4b216089721eb749c304ee1832f4bae56a16a911e22d4f14a8f2b963a0c9091e4b4f15492d2b497a3d6ac313e0cec1558b92ad8e43d6e085304b755cb44993e61956f143cee10979a3688ad484aac9494755a12f148d1ecd)
(br 92
(k 7 12 0x304b510da7a5c5a95a7f0f2668f36482b64687aed0e8d0791172f11655b34b62844355ab53c50f43aa4559923361eb710f0b5569fcee3384bd0f5da350e15a7f4b98e26487ab443b042b31d78bce4e19b2d19b0f5ba0c63947222b59e8b520c9396eab6684a8c36396a669fc1b58255d9a55d6a8d0a125eb55d956a99191d12f2f24e31d2a668c725e5e4525e494b56696c2ecb54692354a1de28f)
(k 6 8 0xc30c131c41a1e12c910963956354c71531d086a1e5f095d8c12a41fceeb508f5ab1d872318e529870f))))
(br 92
(br 120
(br 71
(k 6 10 0x1471832718e5da1c21e8e9398e9514743a9e2342c85b9a95f63a7e4e12f2761c141dca75a9761dc9d3f8acaa443cd4b62a4c54d52e1e4c12729ac258f2f12e4952f3cd0628e9f23692c7556f7)
(k 7 12 0x9731c7b93597a643165e7b89f4398ec110e27dee4b87963bcc18f113d93226a62cbc98a9f0560a9c316ee6385b2a454b1c30cba38a5de63dd2f13a5296a7111b5aa353213b51d2f41a94ab1e663939afaa28d2a2a929e4152faf905abcd49884592f2f9d8aba7b158277))
(k 7 12 0xc788aae1115aa2de618f110c598c265f2312f608a115a5b9ab51306530f2721e6834e4a1ad66216ec70b653d2e55aa41c6b2a78c793847c9ebab5888aeca5310715592e2d96a638a7b154e2aaafbfc4bd3cee26a63c9c5a8b62358f4f41ce58305))
(k 6 9 0x84ad4a93042ad0f415524849ca430f1279cc15821528f12f27cee538f741b05e2a521225ca7789050e2f129d52c3)))))
(br 83
(br 161
(br 128
(br 135
(k 6 9 0xf125f4525e9092186cec5a93d3cae4938af3064292b343150a324c5518868fd40cbd219d860cf442a242be8a8694778b464e304875ca2c485824854a4d5724859aab)
(br 120
(k 7 11 0x938898b8af12f45b36428308b668458d7455785c95e22457b451616a64994d135cbe3a15ed115ea319a8ea2e2f4b22e0449a2938ec5e962bd270d18ec5c2d4cd324ca68a8cdf1b0958d9a225521529724a460d3c474e6a79dd9aab)
(k 7 9 0x5ca531d28a0e6718e94531e432f2b22ae523f4c15288b2b5721568528d9a304ad28d5f17020d832f2761be36a357837c740caa337c6c2563a92aad9a2a490cbc5aae422e5e4a451957258bb345a8892a4a33059a2b4a957c7696c9)))
(k 7 12 0x93a5ea91222455ea30a931d225c8a957d2c7e8649faff2e5520698d8f66f1728360c1425e8b418518c12e4732bcd71da5882b04912bc8b122a38dbc45c9fe2e4c9204789727fc15170f05cc158229443c8d90a458eab0a3688b907b93972c146c445722e582ab828459a2b946c5caade21e260aac609e2b908ece521458c155b461f0d))
(br 122
(k 6 10 0x49c2732760a430526a8aa3a30451b16473b17231d920d6c11720d6c31ed830519aa298ec99a85a99230572484b563cbc91bcd8b4b105938cd929174152320a55e46c505353f093253982c9d82ab)
(br 128
(br 120
(k 7 13 0xe29894228cb61a2a9192fd35c74358af51c865e28c798d1519ae4625e6b8bd2c182425395a8715e93164c9c6485a97b312b8b6fd212a92623448496e72c551814a792e5fa18251cf5523b61c6c324c52d442b36361e462b3582ab)
(br 145
(k 6 12 0x1ac335092130d51cec0eac1192cd2d464bf4255924756aa90cd5aa34763150918aa1152b523466b24d613d548ed871b062c6d6a49c90b15824445c9922e58b1b09f62b059aab)
(k 7 11 0x444e6445724452163cbc9795651c5c97a768e93d2771d23b317e90947449a77212125ccc53962c6c2e50d9d825d272f33457a1211a6d2f4952a59aa38d95618f210b907d54b1e5f1d099494fd359093354655c5c66952475fa2e4af62c6e96c9)))
(k 7 10 0x61aa454a342e6968dc142bca348857a8d3a52d3b46d52c9030dfa1e66b54cbd17a5861a8e36f10c56392741582ab1a230cb920c6195e5c98b1b8291b7881526b62a8c5c95251c6e463249d1a2c71115cad43ca46908b982b05570d))))
(k 7 12 0x2ac55976176f78d8b92ed2f16e3cd7663a54a38ebc424460ae5565dc143fd82305a22ac9d222b5156c110e1ee4ebb5c8f31068eb44459e61ed762ec5293ad14192716a4ac7556b978c345c91b508b918acd55855a942ae36cd08911b4767a6691556b90609473b2ad1b5291b45d2f5c84aaa4a528c52922ab8eb45e3010809733b5a85b9eea15d8a333556156d10c79d97633556b98a892a72c13460af5))))))))))
(br 121
(br 120
(br 104
(br 127
(br 142
(k 5 12 0x2fc35a965d8ca4853a528b731cbb4a97f6505dc64f24aa4225cbb5fa844bc7ccb)
(br 106
(k 6 8 0x8fa370118e5da7a2a5ee43cbb5fc948fc8443d665f92e52cc321eb354841e769332d762a422d2aa72cd8f19)
(br 97
(k 6 10 0x50d3659bdcbf50c3d1b1522a4bf5099680a6e2f4cb95c842ec53d2cbf0ea528bb210ba2749122e4af75085fa5cb2aaa3dcbf9aa757a3dd9719)
(br 70
(k 7 11 0x22c45b1c91a1ebb0bb838a929cb706b5494ec7196bb8cd2c2cccb5dcf406954d25668d8a926a930b35da845db2e32f711f5b97624b0f26b1b292f72368793f51dee9d0f721e4abb23295b1d67210b363847d372923ea5608a15d93523f3124a959764bd25722cd074acb285d9a4b9a4c948dc7d5305)
(br 61
(k 7 11 0xbf2ec4eacc5260a92a3ea923663b14316321528590d34659197b91943d7e3f4a990d1c5f8f75991943e924c48c9f45997691508bb6582fd42978fcd48f84ad52bf9293d3dcbf8c91f90863a9ca105cd264aa982895c6c5fc642fd4321a687f46459a6c42a4a23e7d8295d4aaa48d98ec594ddc12234a861e10f928b39baa6428f8c71ee43d3b4b91643d7629d8e9517659a763365)
(k 7 12 0x24a8c9745109d6591f153192e8cb214a2872422427ba74918caf48fb242367f59895d24cb459254853607f92aec90a321fa54c147bc669265a2e8e2fc95c6c95c8446cf7499164ad2e4ad8f19a687b96cbb17659937570b64d84aadcc1152b345977490978dc7ccb9484bc7c8793f5dc9454a028fc842a58a31c9daec87a428b4a835936f72424ddee8b52c66ca69))))))
(br 97
(br 131
(k 6 8 0x4b58e7b8832fe67250cb197391599acb5ee3dc4ea0cbf99c6441a561ee9d65c9c2cca1232bd459770f)
(k 7 12 0x116a7aa454cb4276aa62af65e32e4f190bb31c246975914a65c765e32e4e294c52ccbd8dc044c65e9b8cb9392724e9731e5640496cdc9393714f274bcae37052668d82ec65597b84ce332f2672b256a789d9bc6d7a12e4eae44cd3af765c3459a1a0ba2ccbf29dab190bf8ec954209aa7491389fa93c657b0f))
(br 92
(br 130
(k 6 9 0x31c4b91612ecb91843cf66588d4da5e3f451824fd3392825d968d1ee9b3f646304fd8fcc48d8978f97a23e95a5d9727)
(br 134
(k 7 11 0x63cac4bc7c4f90f5d8514d6554bcf44cd0f45832c9b2acd435a952e26d070872d9354bb2d762953b63cbc0ab35136a59989b4ee1e0ef2526a7d133659d576bf09da349ba292f2f53b5284e9533b1334eb2e4af7)
(br 128
(k 6 10 0x4d49d98f250bd459972712f5d98e1ad2b17a8b32e4f190bb31c4bd5e5e93893a2cbb17e979d92765c7432c4757e35cfd2f1f095cbcd63c92b47d2b1b)
(k 7 11 0x24b1f25e59c9d92893a5cbb31c49e6e8b46c5ea752b190a1a6cbf2ce769284b94e5989daa57e7b24a9a85fa74c112a978ea6e3f0f0c7b28c7079baaec2aa2c99a1e9d9a89313acb18e45976a5a5432d16639675dcbcbf0bb4ad2f49846a4ca99d89d65bde4b07))))
(br 142
(k 7 10 0x5d8b32ed231917612b378d865aec47d2ab70d651acd222cec1256c718e9528c51afd4b0113a46c65aecaa2ae4baecea31c5b98f2128c9da56bf52c3413a48552771461dd7ea586892acca517e528bf92a6d421ec5f8972dcf24e8a560a6e3f0f)
(br 82
(br 157
(k 7 11 0x10f2930705496f21acc344dc9ba430f41d17190c74a90d0be22cb3b04d707518518a331e1a4661eb3236878a986ade4211707435ee8d0c72cea317a8b838bf306022344b50c9cb1490aa44ec661b2f0c1808b32fe0ed5)
(k 7 10 0x28cd347243231471b0b38d86951e56f71825f91b28d7b2f29231e564cc8cd2cf745c1c8f9122fc5f8f759a8c59b1c91a3ec134c1445895cb451af495c6d1f8088d9073729d1f0c13488f54cae0a1829f31c5e843dee928b4ae0f27))
(k 7 10 0x12b46c8b08b5392b13e37c1cd663aa453859e3280a0f3b41996b713e20c9f9b84ba0ea380996bd1239991f09753cbe36079305471f05da5642f78282aecb495768dcbc6092e56495db4be2ce6e2dd062764a2dcbb65bde1a9b))))))
(br 134
(br 92
(br 123
(br 149
(k 6 8 0xb50b69d2a42cc9baba84549164baf4479164b85ac64c52350e29a9d25d36cb0975488b629395451a5463b3b)
(k 7 11 0x8b22a63cc463846b1e772524a4ee3b0f08f277074584593b3b9532512a29e7752c753611d4e9dc8ca3a8b65ccc9d91e0eebb159879068b838a798c16e9e770a9ada7c9ba868b4d8631dc314b52797a8aa2d972f11d13b469868e9dc2952654a7c88a765ea2c5e9572f4ef4f4d8a7ce53103ba6d192d9525acdd671b))
(br 99
(k 6 11 0x1371170710645cac4ee32838871e55709b92e2da1d5221d8b3f95d642354f91845c8e0e27ebd1531195c145253b2f51e1ac8b538a6a928b2ec3d879479073b838565077b28a9faf4538a749d5e572f)
(br 135
(k 7 11 0x1544597675314a29579d91b47eb2870adc6c8b538c550c3b917374d93b09b1ecf2af13e515593baec58d593ca2e0f2f1322922ec9d2bc8bacc1e5e152772ccb715e2dd3a4ba6e3a9503baec4694eab97a9b1371fa2c149d84eef64f1829f4d89f1dd76bf)
(br 93
(k 6 10 0x15e3bd3c2ccee20a77a3c8c2ae7725d361234da328709dab89d2d9dc3b9368ca5d961368c9528725c54a32775fcbc4bc284cb446669f5f93351411b4582d5e4707)
(br 87
(k 6 10 0x2cccb26e8a32d394f6ae9fc7c20e79a2aae9fc8c16cf6458751e45b4d83e93f4513e48c5b3bd5d972f09aa7aa726cb3ab96b1b)
(k 7 11 0x7729c3ba6c4d44d94ec508d62cf5053bb048f90509babd666ea914eb50770ee879594717a276875acde364ac21e5ecb27a82cdc9ea5e2ca9d18254d160b0799a2c1de3e5f847622a88c30f66192eb2a99588b32c9b16a4acf465a3e95c142769d8c8a94d8771169b13e45c65972f0f62dd9647d36222c31829b95afe6606b4594e29495414ee22c8292a774dcdc5490e6191d4bd372b47e3697))))))
(br 98
(br 97
(k 5 8 0x13f95d6516a10cb97a36af0bf44a8c9ba4a1ee9b9987ba1e9b9794f17a414f788cde3622e56a9)
(br 132
(k 7 10 0x18e87cec43a6e65ccc4fd160e2a96389b13b60a94a97bcac142b59b82850e26d83379e9471b14e26c38cee0f2314653845a9cbf54835b1cc10d65fa8c8394e9ba2d4a5242966ec1192a34d90f22c3f9464ad16a118e54ceccb438a732d5f2f)
(k 7 11 0x3dc48e0e2f65ea30f21e54625e792926960899aaeaca8c60afcf71397ba3424c8322d82518c123c6b63cbe76a50cb8fa4603b9e5929b08b3cb2e5e1032346c27e699193f8fa3765107878c741cbe76af)))
(br 101
(k 7 10 0x4e8bf4be1227586bd13620a8b50b0425e878489728586b515791a5e8e92309b5e96b2f84aec4cd2b1432f30d7a609332b2a8cac45a332f06350b0d6af713221cf75091d4a91f0fe264fa22d6a13e55cef4546cbd821671f11b2308d26d163bcbd92af)
(br 95
(k 7 10 0x1764bd1d9d854a66973de5709232549822a65e8e91d25c54a324f8c18ebde564bc97b0576a51522a4694e9ee43d334ac87cbe121e499a75096491f17631cbc9bc747bcac7b9769f60a6c25e561374be1e13aa126ea999a6c4bcad7ac3)
(k 7 14 0x47d2323e26e46af24695b1c4ba9e2aec12f4b59ba3f1b1494453b45976284f62151a2853e10f3b18e519ef1d5295b23b1b0950f68946ced5e10e63cad1b1378dbdd861467b93ea510743d467bc24425193d9194cabc8da1e27445a85eec35e85e91a21cf73ec24519365a932448549ecfa4d490947231460c72aa24a1996433b46abd92b3)))))
(br 128
(br 99
(k 7 12 0x2f448d195ecdc9388b5e95f07082aa57b2b1199b90924e84a4ca50cd2d8b941a7e562123daa445ae4a6abc499172b83b14082d2647074dd1615ea1a42304799bc7424e8b242a4a4e6ba18629e66f1917a57a9307a580f31d93a4cc30c534a12116c55298749242484d64aaf656a707f99a693544a99b1d919238388712a62b347fa12618953159b490c566cb656b3)
(br 144
(k 7 10 0xa1458ff8dad493851916697f986bd25e9389b8fabc09f50abdaa15f2f3fc29e8630c91b3c9d6a2ec12ea16193d48c9d7acb19a2ce4fcbc668794dc7d460a159d4a66cbd76bf2560ee5bd9ca4cddfe1371f5187727eff5d81a4d57fa3b231964da771f5786695f472af2b146578d52d4a3b34b71f0c34756a66cde36b3)
(br 149
(k 7 10 0x7759bfc59a1c5488eaa572971054f9960bdaca0c5ea3c4aa9ccb4b84f96aa113ebd16a6193ec517a5ab2c60a8a48887255055aa9d17270aba7d725994d18b575485c98a49d7a914584d986a92ccfe23c38916a71fe8eacd6a2f49511d26d2a8291f5aae52f1b)
(br 159
(k 6 9 0x2f45491b5ea3c2bc98b357a28b0554c7c22e128d841abe3ec505daa63a1cd3b8fafc4ec7fa128ea2c21ceebb91895414cd8f84aabc84a3e870ce2d4fd57b3636b3)
(br 154
(br 147
(k 6 11 0xa920e5e996630bd53905658a72f60e8b107b58429375e916a7011cbd284d7096288b5cc1e960e25c90ec10b93c8a29fac12e4c543abd969f)
(k 7 12 0x52e131917f1d978a79184fc8c22e122457a4fd2e0e17a9b8f8a5c1d1f59a8c2ce322ce46116a5a9c3c94b43b2e5e19723152196874f93b4952359d2e0e26c43b2c51acc26ca34148759d8e3eaf16616ab39185c97acb23abf9785e95210eb35cd2ca5c9427d7217284a34d559c8e0ebb))
(k 6 10 0x4dc6195e294c52d6132f107a59311964d98b099793118b094fc8c57c7c4650745845c658a2d45a9ad97272767f858d5783aec424cdababe461fe66cb43d8a9839124d8cdababe3eb3))))))
(br 131
(br 149
(br 99
(k 6 11 0x2542352acd24a27c932ccc32123c9ec6689f3ca2ce252459ced1a11e3c9ed52b91059390599a96424b923c9f212a73d8cd2e40cb1193a9c9b8dea54593b3fd66c5)
(k 7 11 0x13e3d9964dd36c50cd3dafc1ad3e27d972716a52d25445724dd8a142bd2d4b5ace2a68a1b6f65a8a6d7d5948ae4294a72a4b59b86b37b164e8b16a294cd1529b5f85ac2492b356609b2cc9a2cce265c2449d5325628b3166cb20a9b1274ee4a2846f8aa2d72f7))
(br 154
(br 89
(k 7 12 0x26c8f8918caf45c936990c92e576285ee8710f5d8658cd50a1cafa58bb119aba1f3b0b98ca4b4bb29ec8495e4259218eff4246589132676a5abd8a52cc721e09a87a5a2c43d0e82aed725ac63a1f3b24692d2c2972550aed9a8d19a19b4b32cbb4390f2ed3648c91d2d5e9f2120cb4c952bb439234d8892859a1194c9534b119a5a1e95142cd57b5450dee63a1ec3)
(br 79
(k 7 9 0x334c326687a6c50aec4257614b93a855e2ed7a186988af21e12a160b2c5a91230d524c6320c7ad89b2332db5cdc7132e12c507331cafa593624727091318f34b6590f196b5c9c6590fb5ccc20d9a438659f4a14c4f34b45898d2c6594232ca15fccc0be23d2d5e50c3c579094c59650c8d76b9)
(br 99
(k 6 7 0x3d916bd20a468bb97a4c1f4f6af048aa49da8cd60795ca9c3569aaf458238df4d1265e9c453cdcf6c5)
(k 7 12 0xc304d8f6af9788b26c1bd16af6a87b26c9ba2d86c520a48d255d8a5c9487c7cf626c5095e8b14243d5ebb97986b911514645c65365c8b93344cd469b2bc65c9c57a4e8b23222c9b335422bd8a49caf5cd94f618a91334284c5849767ba1e9b2bc1ed5e26caf2632745ae65e050a2d972708b509731509b1969122dee26c8b878bf17e9d99c6586bd))))
(br 89
(k 7 10 0x47c7b95e235462948d355172319a5793745dac48d5ecb11546846b358e46466a361f3b22211725466762a445ae43f91646b3431abc3585790e8d45a96474b0d598925354bf2334b9da1e08734a545096a9f0af648952bc2ba859a5ca341532d4ab5646bb)
(k 7 11 0x10f13661bdc9d9093dd363fd3b8ca8c117275096a2469b5db2c54905335161ec8b57ae412b4323cf614a7933446a55165d87b12647aec194f26692a8bb9892cbd8611e3daa4b78288d11a9f0f2a525662c7))))
(br 101
(br 149
(k 6 9 0x18625d7230cb982a13330bd12a82ae4c11554aad5161554aae5094152f271721093fd22bd12a5362a4bae45ca124d55d5454d7fad632f7)
(k 7 10 0x91aec918fd255058fabc4243f52ab92ec24e7ba8586b58caf42e60a13e970958aa0a4153eaf8f8628bb5ecbcff050cbcff13a4b8b348b0d7af78ccd42d64e284955787f97657b264a49cc30d2285865dbfc11657bf64e618a126e8b1eeb37fad457a4e142af28ebb7fb563321))
(br 98
(br 140
(k 7 13 0x1370f053bf64e87a6e8b14d4dbdc9da4ea30f22dabc7f95e213237b90911b3b87acc146c310e3dcf61ee9b619aaa923646deeb37f854afca729e355528710f6acdc7b844a8cf79c8a96aace13352127f96a30c2d52b2726693c25164bc5d0f6ff2d5ef2b13b172839b8849fe87d6c98a4e1edff4b5390943c28e76ff598a52e46a841a1e5e2949f7bc2429e967bbfe56c7)
(k 5 8 0x4da8caf0b34fd5f110cd888af8296633494bfe6a95c6c2f46aace762bc4fcd5370f))
(k 7 10 0x12b4b90f5da7c13e9b879ee23c875d8c33de56a92764ee4227d2e0ff4ac8487acd4621eb313b7fa5576d51ee2049984821d43094f8c326e8fa76ff908bb10f0f26ef759850c24849fef795ad4849fe26cc30c64d8fb09276ff5189d26e9abfc4ecec1f66b098793521212e9b7fcdc4d537332127fcadeebd)))))))
(br 135
(br 104
(br 93
(br 137
(k 7 9 0x96d250d1367ad9d3f136286322e6929f0fe1492466a949edee1ab2d046bfe923565a853d50eb313e3f4a95c83c9531b13b4d89b235eb0d09154b564226b3b13f1b13a96b563226ac123a978ada35ab3b0a160d24adcb65277)
(k 7 9 0x3d47aa748c8c17aae43d4e2928f55cc342a5110d543ced7241456cf6f712542a1dfe31c649254b52146a1deab321a2333b24b115c919143257f8c14b44d89bad8d510e9da1c85eabf1421e494a863a28b49234a1618274a8a361a28a3caa692774457212a4c983491462551a31c9d2e50d3cce5eb07))
(br 96
(br 77
(k 7 9 0x30c4ec745fa0a2fd054bae4286ce514a523e972367f83dd653a85908ad1f47fa94408a1485fe8504f9491d7fb1693130799c9214e53a13750c85fe4e49c93a975cbd4449320ae694b9455494726f5123b5747c236a33b9493b2f42e4a3468f31f146288a73cbd6730d)
(k 7 11 0x46c8fa9c538f55f8a596d1b89a8c9b850ca62624286cbc5192f1d14653b542de0ec722631e6e5b9da0c276a95397e0bf548bf4bae4c38f91f07f50afc50a768fa9dea4ec5a567a5cd45087f4292f5927696aa452e6a47d2d20a6aa85532909732850d2e6a15329429eb49899ec4ec82c9cc37a8a4a72c527254a870d538a52e51d14228ca73cbd4c30c394c160e8b))
(br 99
(k 7 9 0x3d4ad276889eab910a8891128662cee3228e1a434c57aa9c30cb9276a93d8a53d4c313ab945c1c8892128e3a46c88d2d8622dfe12f9c887296430d0912a50e0b6a590c667614e2354a85092b267291056d43909473946a75eab3)
(br 123
(k 7 12 0x235530d0bd4468a54ae422c3ea1a50aa44ed0d361ec2e55250d454ea6d7e29725464a959a0ec312913721868bd8c8494f6524a145acc46525349491e50a495429b54bfc4a5368da7617a6196625ab32f537214e892929a4a5a9d9ec3fcb9a4a5a15b353152550a6d5313)
(k 6 11 0x59c645f98a4656713276275366a9198dc7c20a5fbfe920952fd055c9ed1b11d4e895293055ca6e3e4fd2d0b32dae62625b2509b5c9864b57e951fec535632a9)))))
(br 134
(br 96
(br 95
(k 6 8 0x2a4499dc2e51a25cee15485549ec3d4c61eca49728d278348f64f18d524253e9b15525351898770a93bca5721fc9b0fa4da349f0a53f8872e4a5469dc4854a42aa692bb)
(br 98
(k 6 7 0x2269b08ed4536a91494d84fa6c43a2d0a1374954c2422e0e4183ca2d4e4147a8f5978b929e3a79126a184f5ca353739)
(br 92
(k 7 10 0x1eaa70932357645c1c829052363d65e3d63a7952857a3a9f22c7746a6d1f107152a70a19a9ea52a6e5e0ee9b7b84f9c46d15559e6a7b12e549de270918e3b95141882a26a93d8292aba34ef075d9051579ea0b07458a91b449879415524f0930f2a952957829dc82a2d3729)
(k 6 11 0x2a51d10a54c243ba3a84aec908f61dd762dd51227095087b16e8b5388ea3ea34152f1455251397c244488b25ca21094bca29732a0a1773d5087727c9bd45433cc8536f5))))
(br 144
(k 7 10 0x9b1aa5aacc1ed6a5dafc5f95e2cd76176b32fcb726e3d65e176b39dc656aa115a508c721cc32127f8872967719186144631548d9a50ead5a859843ad4f73b26c4a942bb5faa45d8509ec5a88b549a5fe152698493622a5dc649b0f74993b2ee868d12544d5aa95783dcec84aed7ec9)
(br 80
(k 7 10 0xbf05f936bb5cc54b505a98a6ad746ac545a8f76ad4572a9099a7697aee2a5455246c8b474f51763d5164be771526e10eb39dd456b1912e42889a5c85578bf23618cf631516855a856cd456b142ce361c434ab4f61c516b50c322c9b62a1552151389730716648d294bcef1322616a7b5cafd7709)
(k 7 12 0x2771913a2e4f55ab2444cf7598bb3dd722d499a76bb5fc245d8b5598c72d58a2d4bb5f8b50899c56ab313622d6ac514e48e26bf0f75998a4ed7f19548c32d42768b83966277154dbdc5a83ca6d5259852aa4ef13152bf14e0b52a677594383baed7e3fd1d7bc6446c715a9762771d4a5ee2bcb51363daa411a773daee262d4a91ea354eebb5fc257351))))
(br 122
(br 144
(k 6 9 0x4656a63acc2ed7e2d68624eb58f8bb2d5669919a2fcb35d87b14e8b13e9fb366e2d5fe6aa844d85dafc5d881275169ba18389ecd51454fa6e3e22c4b8b64f8a726d173709b45a26ff35542c1)
(br 99
(k 6 9 0x18aa72cc5550683862a9c4aa5eb38c955314a70f3072ce22b90ada932d11b251771959b249395a62862a2e0e0f67d0fb3514945b154ec1)
(k 7 10 0x1728981ed72a16682462650ae5770914e5c82e5365dc1c5dc4d3784b04488915c84db3502102b58c89d25e5a97666ae433502d58485a99ab988acc26c40acd9a8c83e9668107d316262e566912861226459a753707b66ae62220c4d845a9c9b9b9ff490a2c4d3784cd582bd)))
(br 131
(br 154
(k 7 11 0x12657a443552657d44668aca2d52a10bb5ca52c906aaa6265c82ce26c916a2bd76b94882ccf645ad45caed43190639ab19598b3324a4aa491568bd0f64585451a775d9f4549762bcbb4399ab35c8c72a429cb3459369162861ca42cc9f3f917371526689f2a55e4587727d76b950c244f89f2a5290c394aed5a2128b26d8a13e9b0ee24c772853ebb129508c54a4f282a2d72c1)
(k 7 12 0x2b4609173721222d521ec9b66ae42d4cd888cd23266ca5426482ed3b8cad4a9226c916b09054ca592cd409150f614e509c516b5136cd0af3d8a114238a22b545aa4508715a8a89b51a11a5a9ed52bb5cacc648a988a12609760f6a907b668f71e6a2609f48a83dad41ee8a7988d0d722a49da34c3192176f75cd444644ecf6a95ac4566c7))
(br 137
(br 144
(k 6 9 0x1dd3a6aaec4d9522b5831f2322eccd649252b552b324a19a7b26c6696e6e1dc5a99aa4ace5252c77176adacdfe465aaa1)
(br 89
(k 7 9 0x5a9526684bd527da8d242ce7b3555e2bccd2d47baa2a9a4ae4172b54887baec339eea5976b55081862aaf0fd3dd72bb1423dcaf0f6675cad4579ee9b85b2edfe2bcf75caa6931918a96a7a2322ceaf5ca048d972910ca4ea6e4f5195ca866a26e8126a9182daa4bb97ae69309)
(k 7 12 0xc52e426d420f64d9675dd245d936a15c8d52fd1b26e9b62c24508286967b30e5216aa18c8bf2129b6284f07b2ed1a24daa7709f0f66a9deab0915e27d43190775d9263dcfc16d264243aa2ac13d83d9dd762ecaf42551142c14dd2572a913750840943495c8b946d8a2d454bfc50a7446d52c509bbdd355489f57ae632bd)))
(k 7 10 0x19a46c9b54ca48da93111092456617264af448acd5e1115c86748acd6a3dc409feb312250cd5522e5090af4ed2288a9c7fa12184912a676b3638bb2d439a525c818dee9b2cdfea90b53561213a9b1092e4f6b5172bb50cd43558607b1cd6b37356122b656d6a5da845a9525da76b37fc857f19))))))
(br 123
(br 104
(br 140
(br 84
(k 6 11 0xbf1268d09b1be6e4b97e275421668d2fc92a1a9ba36a1a7b0c4ad1f2725a12e1f542498d852a4c90a853a3f4915cc4c3d91625c45cdd861a4970ee4793759a3526494a4c8542ff)
(k 7 11 0x28cc710d1964c62636bfd7663c847f8c71265e996ff9091396a442ce2624f0512e5fa557232c91acdfe2cd462ccc33fd8efd0950cbb2ae496a2265a966209f88845a3d7ab9172cb938cb26cbb17a5d82469683599ec96996508cb4b5668d0bf2bab352cb650d769f898cb2f4508b3659ec509254d5968d7f852e26b314a92c44bd26a9291659a8421a83284c620cb92851652c8b2968359b2d869d))
(br 130
(k 7 10 0x18e8525665b04609769b256304bb83997271115255232c65cc44fc45827eae49589b2a61a1532b90860cc44d94259859cad5321b2824e42ad2844ae92a93d8ab997295242a66e95a9265c851aff0c7909fa29250accbf548cb4dd430b94d996c12a61a30496aa60ec3)
(br 100
(k 5 7 0xb72a6424e5730d042d1652969fa2a45187b548772cd76871521ac775d8bb2caa959a464313)
(br 95
(k 7 11 0x1869d2a4948c12a57261c1c26e421aa32cd594a944dae5824ed11125294854dc85530d05c8f29b88a5218aa2a471128a2949a9aaa1a5ca58207ba5ca5522965d997317e8bb1fe4e885285aa9b0cb5295916d3a1ec9b54cde424a442b546aaec908c326ed24c8619aa9b3f6b294a7426cc34eaa65b13)
(k 7 12 0x2f4b31aa12e61996355372986a2220c6ac4ccb2b2294d54ba6e42c126a6aa4a3561a8881ee267facc7f965356269b90aa488a0e4fcb3042ca5669d26a4e89194aec4d525316364e9aaa912b3e8b7989354452950a5e272d050a9449576b9838bd222b927c7f93a4f8a36aa841aa6b519662e47ea42c1166a34d8d53fcb95242cdfe26dab2116659cef295da362723)))))
(br 134
(br 140
(k 7 11 0xc50bf26697b2e12b504be2ac34253a6292b10f2f15f1d3fc97a6e22e865fb0d6aa11fe1069baccc52fc57976a126616a872be5ecb84b248ea122849516a889433759843a8495223376282f537334ad7ea910588899c444454a62d4552151958bd32e66a518e54b16122631b4bc2a6ae63cae2a3fd0923a4095e4cd2b65d4499a5e4c95d23b5138a848ea3699c456ab9)
(br 130
(k 6 8 0x242c30ff5f862cdcbf88aa4659290bf54c85fec92626289b3fd7e25f210ef291214e5ff2b65b04197399889ca6f1b889524456a51495ce44e6573129e15e8dabca582b9)
(br 100
(k 6 8 0xc12d42861335314848ff2fe42a924222b311fe5f9972134889cc51b17e17eff65c851a08d65abc98ae65f5f)
(k 7 14 0x5ca5c734698a7756862cac94b2d4a234d54ad3614a42a229b4fb04949825462214a5ea6e42a917227c6a93162d744253e851369aa5d82172d50c530c62ae6a3110349867b26c8b62c252154a841ab3b32ea22fccb60843986cb1867f8c35faa64206361a8450b144ad7e4ac8b65a5c2fe420f645caea2a9848a530cb91865cb14545868eaa622b5))))
(br 140
(br 92
(k 7 11 0x4dd254bcfd17e4bccd3645aa41b62a4bdfa2466d25efd5d88d5491348c6585b22e97372a22ed432f5aacc1fb4b46d662ee0ec72ae4c44891ab36584952b15508912857a638b32f49316645936a1548912044549f4191659a84455422a35d1071559b2d6b2b)
(br 98
(k 6 9 0x23688accbd0b37fabc50843a8450996919591120495a4566b5050a6e6e1ec9ba6dfe16a912362267b26dfea19a909237130b559936ff95aa40bd9b9069184859ad552c7)
(br 101
(k 7 12 0x6924656a109b9ff2150a2c9589bc24ff4c85798689cd52b23a21c7b89ca537256ff50acc7f8ff5a9222262566250a744e88b50bfe421217fad47fa447fabd66c921224428516c39b90932451e4244e6a4253626c8b25d86a14e828642959a426e8b50b0dfebd)
(k 7 9 0xa92f4a5976c70af17a915a85e89196c4c41abd922272d4549bd2d4206989a3a1c4a184ad692b31522cd2b2944b93e59b0d420a154c24177234de421213daa656ff648b51374daa4285369d2564ea6f0926625ca99bb0c3e854a6c5acacd228c97136a961bfd7abf))))
(br 131
(br 149
(k 6 9 0x48d0524618f153360b310a2a6e464a53182b04244b58987b142b366820c93a5c5572c90c7629722e4cd3044daa57e16648ab465ae442996c55a85498ead31465ae5924a4b916a9a96162cdd4309)
(k 7 11 0x17e4dd43091422a49b30c6193ecd5fc446488b6690554ae42d612609920889c56a8b246bb5cb1c4dd9a19a715aa122fc94a8466a3a84ad552045a35532308d45953052524a51a23a8b54ad57244d1564acc98854afc40922b5568a5acc2cccb9b98eb52fd8a247290cd2a4862d4bd45cdd422f49b9369f31c26d3ebf1374db14cb608bd252b331d9335))
(br 137
(br 100
(k 6 8 0x2d462aa45697228d8abd25a2d4a995a6a2a49a83ecb6928d948a333662b30a95989bacc48a559721)
(k 7 11 0x17a59a8444450c257a4dc9b935a5c2566b50a4ad62216628488ad53e54cdcd584b1427d7a9084a692cd16a66af45ac85422b5311665eb145244ecd59a4dd3e07f5acdc9d5ea8612137a4a84c504dcde931115a928c326d4321548a14444d44dc554262aa582bf2562132b5a8a9122a1252152b388ad66e1372b2f42eccd2748aa44a9509115aace46b9))
(k 2 2 0x484b9))))))
(br 132
(br 119
(br 90
(br 80
(br 93
(k 6 7 0x30d2f12647adc9da664345cd251997a5c19c7f5f87fa5c1c4b69e23759536322228dc54ffaaa9327)
(br 141
(k 6 9 0x13510e21c97a426b4b9555359a5989aa9b2f4849aa9acd26aa6a1d17371219d8979a91549ca926aa6a5e5f19)
(k 7 12 0x23b2b20ccb08712c5b4988765c9c4365e8e83491cb60b73f4ce5610eac887336ab3f10e66cec4e9ff4b4192b1732752cd61732f17e43ccc9b9732765a5c3fe96a31370accdd0e2c2cd3fc875552f2b9f8958a98c99c871070725c6190f37998335ff55242439724edff19065a4aaaa6cde4e30c0cb499392f8c888d253595ae49781dc9d3e02f32a1c9aa9a5761cdc464d219c5761bfe968b)))
(br 98
(k 6 8 0x47454c6c4752d548a7a6f27b8a4419ac78e92d52c66ab337939454e4850cd49cee3701097a2d3222d4e13793a2d3e49d1b51b042a482b1e5652cc720b379389baa63711)
(br 134
(k 6 9 0x2031d2660bf97ccd03190ad9d9964bd338c93b32e6f2112f485524b8e64292f5e8539e44654e6b21e771b)
(br 89
(k 5 8 0x4dca5a8c2fd4b83aec2428ccee5ec70aba233d4069655cbd0d643cee32222873366f1b)
(br 71
(k 6 12 0x99b2c828f56688999b3b1ea9f30c21ccd4997a658cd455eb2fb0a049e8cb8c9ea9108dcdd5a7a97311095b1e3226f49564658ff9dd564e26e476ab3b2f63701)
(k 7 11 0x2fc834b96c93b2c5f897569275caec466765c849deb3765a2c3892b46d4e1944b9c5962768111b4ad5311051a062265b055a12ebb22240a4c21e4ecb5c8cb17e6693bb0a045fb045399a5fc04b3552362771b80895b1dea2969dcbd2b4dd7e4dc224f54bc9d9626e9e84f9874b95a2c27ea5a2e569788b93bd48e840cbd8e133379389da044f67701446369309793b2d726b))))))
(br 100
(br 99
(k 6 10 0x20abd4ec2448d97bd490a0a4399a7aacc9989d66811a975393a931194052e27526bd3d65eb925e08f3dcbd7a4ac829ec305014bcbdeaad)
(br 93
(k 7 11 0x11346c484cd50c9c2153627701549194e844ec27fcb53120b21509a41dd725496646c48a43130bf99c1c2e9198294f3d59b27509ec66901969551665c9075fd9676263652675517f3550850923137aa345987f50877143272d8671dd7e1f4b910598a3286a852f2f)
(k 7 11 0x4649384da1637011374a636c50975f82156f1b4d86907b1f636bd3d54e29c8da6c32eaa1ea5d17e7332cfa4d4f586a5d5a23626d7e7f22c174cb4e8b2c85fe2b49b8da1a9750b044b85956f1b4d966136731267aa2c98a0a7aa5d7222c89a5c17af54b9172710a9ac6d42cd)))
(br 95
(br 93
(k 6 8 0x4367ea3c4c3e854ca54286cbc9988d205464f93b284ff070a189a7624ccb4eca1979470938cc1c2a4f64dd9c8ca3a25e2aa199ae47a894bd53244d0720f293fd424bcfd2928eccd72cd)
(k 7 13 0x2761152a4ae9b50b045487b1372ba6d42cd04ed5a4ad427b13b978494ec2a4fa4288590a84f61432f65d2c4ec7fa84f64c4f5434318aea14d886cbd97336087b4acaaa562e47fa84f64dccc5293e1fe89a84f74b66a5c5b8a14fc28537331134be8a314b7286527fd2d823d4a127e9987b26280cbe97293fd9aa3))
(br 130
(br 96
(k 7 10 0x12e26620e4ecbaaab425d96b924e31c41c9eaa31cb935bd44e9365392731d0628c20e4ea74497331041a7e4e458ff51856a0c8d63b14998da26c8b266979b83496532cc41b4839392999d544dcf629c874dd862276197bd53a25cbb12327253335c9374adfea1)
(k 7 11 0x127949fec51274457262aa4488ff50850a5d3f51c3b9494bcbd331024894228450b2cf599c9d72bb056caca96287a9763dc9c2d916525772f05b4689ca3516274a925cf623c8b61cad72c7046a5e3d53e8115752481498975ecc572256908c32e6668b10e7fa26a3266297135ea5c4ad865e898a2d7327226262f593aed42cd))
(br 140
(k 6 9 0x91276c709d9ed2f408549aca3808cb2b4f548a5c358914ccf24cd270ce4bcbd46a112e16c7aa44972844bd2e2864e6b0a1938a1998cb3d522795d8a7a929da4cf522a7a8f5a6a929da5d8eb9)
(k 7 12 0x11b07b27d2f4b2372f0d68688b2b2977aa6b212424d4f5315123d42bd5d3e304bd2ccfe13e9a9eab926abd4bb344c5015e92f4cc4fa5ecb60897a27610a358696ff25e9088ad54c52aa659484bc4c87107b0a8d3a296a329295c85fec11825e96612b99b0c9b9fec10ce42acd16266bd4b8a5c1c4fd5725eb63d465a5ca441e96ff51883d8441eaa485eb2912751e92a783f91e0eff5db35432d))))))
(br 134
(br 95
(k 7 10 0x196a13049baa43d85ca865665889cec54902808b750cae7e1533b4ac4de5627d973360a5c4bca14d88ca0429cd2a91362275f4695713d3f54b0676a327641e6613e54a1c770a126677469ab4709f65c1e464eca38a183cce32bb)
(br 100
(br 151
(k 7 11 0x29ccb1ea659c52117a65c040ee9728d5a2a54e2b451bd53665b0432e8a166a9a6865b05019a845a9ccbaf8a148632af1962cc5a88b438eaa2b2e46bb202256f52333b4181d553010e246bd54e1c5015c9010c21c577192a566c7)
(k 7 11 0x99d3483cd432d3a4fd422433f4cc8c284b326e8ba382a4b54dd671b32e9a314c127462aa6ca6910744d5246d139a93518ab52a4c79b88720ea316b218c9ec6097629cb315307518a71474fe469bace4228c46e7eaf0b39faee268d))
(br 140
(k 6 11 0x1428b8389084c9c4a143a2d97330a15389ba1ca359c6c4f465cbd0248d1b4cc8396665cbd4232e42af16648e0e41d2f65aec48451a0cb55986162862d45215486112e469ac289e572c7)
(br 145
(br 80
(k 6 10 0x9b136908c52a50e8b13654a5c4392f0c5979528745865a1d2eb5116548458a754a1d6aa319641ccb3f91a194b94d98a2269b2cd52af22644c9b4b88da3a0ebb)
(k 7 12 0x18ead2f4539961aa771333e9aa51d9c16d9690a2d36c110e204f2182511e53689ae45caa4908b363883acd762cd5231d8a3d4c71aa2ea02af5c85d936af4ec26d5e89ae44d95e26d46c560a34196b9196c125f019a8f516653abd1a20285628c50e2b3146a710e6296646d4e852f552b5))
(k 6 10 0x2a49790e90a2c43a5e46e2690a5c2a4c521c43a5e568991d486664045e8629ad832f14e59c858e1729709750a3c4ed164ecbd398d622d0ea7050a1d0a29a9d9428754ace36b5)))))
(br 99
(br 131
(k 6 13 0x22cbb09dab49aae5071904acbab92f4f54796622d2b628d6b526ac92322ccad64a8c64847ad4c95c84cad58acd)
(br 122
(k 7 11 0x18a35a771949c4ee32b314e629199d89f23c6acee4f371271115cb352d5a8ad18a56a44a8ae632232a7030a3c9797ab5922b4912e4b7122c50a72ccb99c99b4f166445728730c20d5a2ca53d5541ce5355c87528e8b53c9e0b2b)
(k 7 13 0x2573b4ca0c5765e414795ccc4106879592320d662bb2f08f20d7b059ba4426abd56866a0d8a46d4e18b2f4dc48d374393726e8966ad491a6e1525dcd466ad65ec95985998a5ead408759ad4b90b51e4a997b15263146b4857b191725eb252d0c95984a526a962b365701)))
(br 89
(br 93
(k 7 11 0x11317f2f2320ee15e8d7fc046abd646262c94145485c9aa7746c8e2648d014665f67276a493529319132a492950afe262928d35494a429aa324851a6ac4deb470b9919235088c953235a8a12a57e2fca7c8c2d68a48ca1324328e2b55c8bf172b56ad2e6b07)
(br 87
(k 7 10 0x32e9f2314b978c98d94b46c356cea305b22ececd91c0491865c8c659726ad2e5e8dc643250548e7e1199086ac648923256a026aad66b4ba3c4c246b9142a916a204a96ac669614e808b966c8ca287b21ccd5c88d102b56ad2e6b07)
(k 7 10 0xc91231432b43ad45a942cd046a859af516a3342853b18b1133ad6260a74dcd6152a127e2af4b95a150eb514227e9599d375a992cd80c6c7fa3610e53cbdea27ed5121948b5465ab2f2469fbfc48d19aba7f1b8084496b293549aa5f1b16a6a98a514d546d0e5bcfe2614966c8c4ed2e0ea3)))
(br 94
(br 122
(k 7 10 0x1332273f1962fe62479214d48985bc4e7f6150a746492b44e0a2bc9f13e3065e9b31647450916284152f2b0974dc8c4788b50c9d9ab904d8d626d4321121a5c4d2e41418d16a1938478b722661a9b1950a5c4794d50c9d6a16eb911654656a126d9b37)
(br 128
(k 6 13 0x32cca0cb4d1965cd9535978b932d3e9686b13ea38ca5c26cc39aa4e12e6b7f8a58d890bfd7648d1b5199aa126a26aa362b24a5a568d8ff65ad42159a4d4ff4fd6a3fd46bf)
(k 7 12 0xa15a8ff51afc49d1e0bf95a5d4249d76cb13a2d66e4c41868126e7b5aa867e1433f51850ad44dd2e5ac9c93aed9628caf62905262cd0831ecfa3258aaf5cc4c5a97e49c5aa2ca31febb508c3192914c4c10c13351651976a19a89bc9c5aa2e5707)))
(br 84
(br 128
(k 7 10 0x3a95ec92aa2c90ab5095d149d95f35648811cc2ec73a4a3d6aad135579358c93741d134fc3591f2b5aae41ad5a3fcb93a829c9b2bca4c94288f2570712b4b91651a9d6aa119a5189fc6cff3492b4fe5222c7fa8c89cfc8d8a745cad6a4bd2b11f3f64b14b3a563585c8c340ad54212950ad67e4bc7fc8c44d2f948a17fd2c94cfd462cf2f41cb3cfd76bf)
(br 131
(k 6 9 0x3f9462d4bf5d8c957ab45d95eb91165f992c50b91729b578a5bfd4613ebf17eb95d85aae516a10b55698a2d45ca85172b)
(k 7 13 0xa114f2b26e26e66142c39589dbfd461732f3fd76bf0b550a6e284f6518a316a3d946a19f8ad28576415190b54984fad5422224dd42b51115ac6c4456b27958a10a136d542856b499fa5c938ee508b0927a4ad67ebb20a8c9424167eaf5c8354f72719251d3727d431b1110fea18dcac5c9aa222b5324b6a6ea18dcfd8b13)))
(br 79
(br 149
(k 7 11 0x970977a98b052fc4588b9392e4063620a8b25d72a11825f84dd4282a2c975cb347a9195f860a5d5a44d2723293a051112e93bd572093bd4bf4b8ff37296939111c52eb92031b50813327359868b23c475114164eb92ae88c6d8ab5)
(br 144
(k 6 9 0x46449d82cb16a2d54e658a3334bb4fd375fc045f857b2e5e1aacb9388b2d4cd9bbd4659366690124ef55aa36a1)
(k 7 11 0xbf32d370bfa5a6e52caf2ee3214b5acde4e32c57996d54de470109b32c65abc9bb34bb91882b2e4ef50c507b57976b93d67e3542bca15a8509764bb2cf582ae64e284b517e568f55c996979bc4c5f8c55a852cbf5d95f190cd4595e4c577235c8bb15e1eab95dc8c2e55e832fc5688b2bd72b56a8cd14b45ad66f07)))
(k 6 8 0xca64942c114b24f2b214d623b3750ad42d66e4d850ad449ca19bb054ef51921364de0af560893bd493a6e6b5a8bb1fec112724eff187378cad542cb))))))))
(br 126
(br 104
(br 140
(br 99
(k 6 9 0x2369388b0bb3b9792f92841cdc52e222aa8d9dbbd2a29f2f49d1b82ae44b9522a4b396a4e8db0c498aaa556514e59b5676ff)
(k 7 11 0x779ac3bc6491aa793a2c30d3a7f893ae4ff828ff13745ae4c34a93b1e48b30daa97172618de44d2f64955468b930d2f1b24e30c61ccd276a8a392e93a445b92e9b23ec38da8c51e2612eef938a3c4c4e9574694955d7e13aef4bcbc899de27597275c8b344c3792eef8d8b94c45cceca3c4c65c9c970b997a26bf6a9272f493b2c2dc875951a21c976acedfebb))
(br 130
(k 6 9 0x1fe5caeca4aa45cb1c5e97249cc70d698bfe422e45cc9e22ef0e60c388c6d52187592e446d865c8a69a5497faa52e1374546d471f1964fa3613f59224b94b8a4ae51b5491b5191b3fca4ae57713)
(k 7 13 0x11d32c8d84aade3aef1525bc7c5e9765491b5bc4c173318d85dc746593654976b9808a3a4ebb8985ccc425573111aa9384aae63b0113665c7c16c6b26ccb515825d93117a65cd4955cc4d2f23091c0511136658c39fc7c2e47da5c4d2e44d463fc1ff4b4ba8f135dafc4063612f1b13a07b59a4636a312d485de276ce59aee26c9)))
(br 119
(br 100
(k 7 10 0x694a42167a9298b1b44c8f94e46d6a31ccd5988dc4c8f8d2ff56c8444e3617625e371320a468d2ff18e5aae50244c2d4aa47cd2ff9087d0b327a0a25cd6bb0d64bd1e59ad52319119236c72ed720574dc6d9b01)
(br 96
(k 7 10 0x11331404cb24227ab9888d59889b1722e5ab3b296aa9972780880a62b92369b32d1b230cb5692746e0229c892b4c51234dd3d45ae622b512d898b91731388afc32c5cc7c8fb165227aad31491a3e3164eb988853c9ccd102c512e3162211b272669765ae66305)
(br 92
(br 95
(k 3 3 0x10144498a22bb)
(br 90
(k 6 9 0x22c49d1b2f84bb54b8c6e7624ccb45a044ecb34984bcf55965a44476364bc8dcee3223b276589746e3f0123e25c9d916c7918cb11ebb26e8ca2e4e29a8ecdd3b4f63711)
(k 7 14 0x31c98a028893665a5c8d86b2cd1627713255762773163861276790f22772727b1b52cd665a9448a6315354ab88ea751b2050134a3e1ec9f2771d8897a65a552f1923e22c2f696c725e99a4ebb8c897292c7196a4aee6222cc7226a4a5e2305)))
(k 7 11 0x9f314314953488dc4d3e8ead49283cced1b5685f8c34751b5aab46197ec5888889e4972fc9d98659b54122959d93b3c848a565a354ff45834bfca529659676918dad632a913631c46aa45eb364646cd58c8bb48d7e35422cd548c9c93b0ccd26e4eccb6a8cd63c744f54a2b2918e844c753d66c6d6b01))))
(br 128
(br 99
(k 6 9 0x15a444bd17a88a0d733729652e321734b3251993a464de36a711d46c2259b372332f5a89bb3592b3)
(br 144
(k 6 10 0x17e59ad51f16e4f94e2cd1647c9f89f609ac30696a7296bf26d2f372264663e2329bc7d4e2ae53a3e9bad48992f4f53766b25671b08b5a99615eb5598bb2268fb057ed5)
(k 7 11 0x609173702bd6b1d1763555f1997833592af8facc4756a6489111ecd3258a22289a3eb55c864ae57a3345ca267b172bd5f8af334bf15e0a344c6d9ac9022e468db34bf3391f44d1b43ad5673f0d515e65ae64629ccb26eb35a8b95f82e67e9728c354b9918b964abe3e2bc97166c91925997ea92e417ab94bd2c4f8b53255a2f4af5c89f65c9c6497e968ad196b993aee2735)))
(k 7 13 0x242c91465781ed6a5fc444460a64c6e7e0b94fb043256690abd971f17e25d7a2366589f5ea5c59aed7249c5a87b304a95f859ad4af14955552975ccfe2225cb5324274d59f976bf90c4c9b8a97f89722c97a26af5c8bb2aeaf598a926e599110ff49d3b4bd02a725eb35a93925f5d49c1fe81a497a88d2d06b96389d3545dbfc7fb2e4319))))
(br 102
(br 128
(br 144
(br 95
(k 5 9 0xf6a91aa29695cdd2935850aa4f73f25e1372d8fa461ed3b9f8a93be96a325e7f9debb)
(k 7 11 0x8faa52309354ad454b24305de91889176ef46e0a2beb72ed929b08b9f9fe6a8bb2be5228c7fa366aad428dfe6a8d58db048daeddea11ea449521fef520c579fe236368915e46c44bfcdea98292b25263bd41c5022b8ef63a2416d4619e360f69363aa56a5345723e95a0a91bfc778b5415531b246d512b7fa37375083d94597a6e810a957976ff1524d89ed5dde9b8575bc6c4ab1d92b3))
(br 141
(br 119
(k 7 10 0x62a8c5e89131ca318ea9182448bd54a6e5a972629485c9671d9b89495262d5ca396a84565724490a50a7a312314b323ec2a996854a5495b14b923e31d66899cad49e8b512949b1d522ec670ff96b1ca95984b96e2b96d361b542c9)
(k 7 11 0xbd314b316e6391d4448296b1347d5218e5091f4dd6aa96283daa42be0a8d1054dd52a11529e847e72a944ad444b25673f11e5998a2a443a4f0524f375085bacd9224f372cd6a18aa90b3a5ad4272a92729faf82d96aa9628a159c14ce314153114b58a222a959ad459b258e11eb50954db244d939afc152f2b))
(k 7 12 0x4dd92bd05aa7c5088b5aaa656152b563b144588b5491d4448f41d8e08f88ad4c91115a99209c8d365566229f82a2c445395a9924e60a9795ae44b51d4e56a6488d0a360a94a913954ad58a1238ea5d724c5292628b27651c7c928a5a8cbb96c1ca48b99da5612b295dc7542ef)))
(br 136
(k 7 11 0x16a8292b938998c795c1420c5aa2e572783ae49589528e9fa6ea190afc284b52e4c7958548bcc4d6b2b8db142e6565f89f91809795a7e0a25c9ba7c4e656a587b9bb1d6ab909ba7d722d3372e57aa19384cafc9b893927828bf9b9ecc394a8642f5)
(br 144
(k 6 10 0xbb02ce4ac94a8c91865f97645583495087f99228d828908b304ca948c9177254e8c92ec458ce1767b64d25fea182bbc2260a27c995f85e83d9875977a74ff0d54cc4d42f5)
(br 100
(k 6 7 0xa4acc598b928652ef0a177c1459850aed1b7792798c4c1ecbb5c9de2f52b1355d8a157acc4b52a274af5cb1e2b07)
(k 7 11 0x3d44597e2471546d42ef0ef4b97693a37130bb91c1c3dac22371f3d52224aa924eef50c145d98e176a1938bb1770713350976525334bbbc83b1c77a3e5088b20e7b0418aa8b839de9f5ec9e0b3112982905093a8552c52fe2628495c1445b1450afe0e17305455ea41c50c6c5f8b92c283851aa57e91ca5431508fae4c5948b91732798c15dec1)))))
(br 99
(br 144
(br 119
(k 7 11 0x15a2ce324661aa921a18621d66ad0b37fc64529fe61c355212b8ea148ea4c8e912f580ad45a825f31a5a56f5828b521b0556b042a4464d2bb13b34a9c434f6ad13b34acdfec92326484996535677197fa22106c33d495a4e6b14e52cc60ad1)
(br 89
(k 6 10 0xa90c33fc7f88952ced527a8912ae96bfcc30618cabc95a32f580ad411b5f464a99da022bc3d88534c05fec913b5292b7f93b30c274839dbfe3211aa51ea911497faa60a24454a1592d1)
(k 7 9 0x4dc95c145e9ea464c31fe6188ca457a465ea8395c044654a618939528cd2e862a4aba444164e49e32a517ac3958b52332b26e4dd274ae0ac17aa9c568ff3d43fe7688ab656256ff06acedff190697fb247aa468d8a53d4c39b83c917271fe21586a995c154ed1)))
(br 138
(k 7 10 0xb57783fd6ab312d4898652dfeef8caa47a877ad49592977c155ac109d9a4af07b57ab60e4ac51c1c234957f89583a5eb311a2554b93a5697a9deac9095c45de8382cc9588bbe4641d921ea3d5de871fe7a8af3d522274932f662958c8bd52420e232b1619593313b2b9884ecc57a48c1ed2f2b88bbe0ab9)
(br 119
(k 6 8 0x2325aae44be62c930406b96d2e32ff08e94ad19687b25a692e5923545ccbc49a5b1d5ac043451d5289cc657214a26e8712b45d2d72694756b11)
(br 128
(k 7 11 0x918e986b54bc488a95c98705061c45194b56a648ad0a2a3d52b924e7fb160b2b10a54888ce48518657aa4f215f394356a49c57aa59220a61aa4476962e4c382d766e2a418b4b1728ecdd26b53240e3399395262c1656a71522a5924e52f4b461a3b371867fcad6ab3)
(k 6 9 0x2bc9116ab90b554bfc415731105c9872b88830e232b4660ad12220c55cc456a14a61b444de76a9166619115cad632262b9648273372734f88ae60b0d)))))
(br 96
(br 141
(br 119
(k 7 11 0x28c356024861a5e8572645ca7e22113310af0120289b465a971279893624f31518459370126311137219b92710e51cc44854b01087518fe4b98b13226988a380895a945da973190bfe5aa121a405426283152ba58979ec45720ad2262313202ff51ad425e26143319087d44e1a14321098c850a2a485a2a6e02c9)
(br 104
(k 7 10 0x26f010405113ca6e6e1370126a52c4e5a97090cde1a126314d54d92f3789a84146a780888ae4c304bc45729b9b897069939fe4ba9e560ee9f122908dea7136b728c54ab25ca66978f8508fe1426d122c55191c2a52661937371426296c9689f88a5e2705)
(k 7 12 0x2a44a60a142a989b1489a625a8a7918a98289744488ad52313916f4588c15730d20a19282aa6262a51313e415531f03266250a2e6e27e3ea79087715220a7725d721533762c4ca892f44ed290890cde466489bc4c9c88ba2ae60a9b12f82a4625c2e68a1929b316621e63a8b9ba9e1a27cbd20aa91054f8a154b144158a314c923a4451d93cdd4e8b17a415524d8a953835ad5055ca5e5701)))
(br 119
(k 7 10 0x889fead0a79cbd44592788ae426dea127838b0d2dfe89ca5432d07fd2529568a4a52ff5084bc4572514b928c508b5a4c845c94e4bce5eb231ea13665ccc262a17f92f1727b7ad2d2e444a107ba5bd5461494bbfc52d2f13096cce524bc50a343c9325ca7e63075dafc17a69989fe2949a91731948a2c4465943295693332d390cb83a673123e95a6293c457305)
(k 7 12 0x2a57e5cc4c20ab94f8a90444b25093398c15728b9587fa84ad5ec1c65a4628650c853e44ccb29c9ca93231497fb257af513e3d52917e2632f7ad7d922fd131764d94244c22e86af3fd96293437ac86470d)))
(br 100
(k 6 9 0x7f890bfd97190ff5e97e5c86595e33d1d67130b959c1c838ff5ebd40dab93d499a5f1950a620ff8cb2c1969d7fafe430d)
(br 92
(k 7 11 0x2327ac8d131295ac1c89cfc51d66989052fe0e17e59bfca597f078ccd4918bf0cb4bcbc5fc1e330d0951ae4e4592e23629aa19392e9505b5092f2f12750c4e324cc1533350ca46584b8cea1266cb4ecc5115f8a11079ccc493c460aef)
(k 7 10 0x32cbf23cb33bdeab51237aa0e7787aa751b186978f30d0f2488ef348ef61bfc8990d528ef294697f8ef7a81036133a4eef61ad632a10b51662cd431983846e22b524e9697a3fca5c4d2750c65de226872957ea9)))))))))))
(br 123
(br 101
(br 120
(br 149
(br 89
(k 6 9 0x11926a8ca1d6a62c2450cc50b52fc66a617c2ca1c5ac151a10e8d06986a32b57c8b54663ab9172689195d95350d6aff)
(br 92
(k 7 11 0x455564d89b11aab62be4d123220d1a3e441c347cd0c369a286a34954daec49c9b869158c98a9723a1534a9a2832a66326648a4e4e1231513341c36862ae2352315436329d2628c8a6c65f223446b054d097459c420e862564e49c878ca661ab5)
(k 7 11 0x21a689f468a45431aa3fda29b0ff68c6426daa4148da32ff5d8ff1b47fb458220a8cbfc2452621c913190d4d9358c98b095ea8460884b14434c57cb053648aaca190654d4d498931426284d52757544508a141d661b094389994d41a8617aa149c6522b5)))
(br 134
(br 153
(k 6 8 0x146bd2e4275734716a6881be8e8b13d728316a0fa5fa2d731d0932fc7d8483bad45364e8ea7572c9)
(k 7 11 0xd12d5865ca0c5caecc916a688b95f8c1116b52e48ab45062bc2bda25fa2d9327172688b98e85c8793450639c9d9226d7620cc9474bb3b8bd2e5471274e572831731d08a9b5725aaeca196e62865344bf93b25173b18622d72344b90b94e946bd9c93116ab95d84ee6a7d2729e90734662b9648c313627461a14b53bb044a96a234ee1d4954dae45a92a32b263b1b))
(br 131
(k 6 11 0x30c31612618b930e92272b90c551b0c8aa3291a9af413398927b3aa69d2cd722669d122a36188b4949ca6b1b57b4408d5dae4c59292546666192c524a96ae49c91948b0c244b55dcc636f9)
(br 140
(k 7 10 0x12225a97a631b5dbe449d162edfe30cff1febb475f21357f849bfd771b59ad41231b59899ae451bfdf2c51155c8953167222a62b0d2718646d6628ea6ff0b3a998a3fe6b39488a9966ff5daf422e4e2a6918d893a729127257861abc2366ab3488b326b535dc6dfed1)
(k 6 10 0x122c511b62acc236a15797628623636bb5c846dfe772366360851c458af90af4897613546a45662ee0a12a5093a51a2cb32865c96e59a448daee2ad1)))))
(br 100
(br 137
(br 124
(k 7 12 0x2455e0919aa626351898a45568526a2543ba4662bb27659e660fafd3ba5c5095a215155a84693550890a858a8512246c555e16ac51721f5a262bf52f3709bd3502488974cdfa25c4aaec5091aaf12a9aa464215e48cdc1c523358ac6414538a45424549aa3246a455e24c9aa85822b4b91022cd231912e4ab144397248cc56b4b)
(br 89
(k 7 13 0x2348a88d42a844566e0f735a5a4423652908ab26290d7c98a421a6a337428ab10f378a9191fa424e36115a5c8c54c92a2e49531522204b94689121ce3511565c90f31a5ad40ff2f86943a16bea303f6c3539684749a90a8d94a634511b2d3f47e91b21af8992545a8652e52271033438ee8d3f696bb)
(br 104
(k 6 8 0x1fa46a4c3e88d5ca5c0f691509190ee3ebf43ba353abb10e358fd3b89d318b3bf425dfa7713a52c855098cf61fa9d2444a519a59ec90a2a26a597ea5ea6af1ea488d24689aaa6bd2fcc6a3)
(k 7 9 0x25ca31217e9143d4c58c9a47ea349392e12e4faf909484ef0d1314553a5184765b17488a9c656122ab4cc48ea5a498698bd456a28c5b88d5a97687176465561ecab156975b98a9190a544e92e518536568bc6450c84d2122a13044651e4352eb521a244a18ca74f616a4ea3c4ea4c4787d24526bb0c548972970c54652234a8ea6bd))))
(br 122
(k 7 11 0x42cc4d12440ff8ca4656b3117408a1c5d220b38aa649168abc4ce324261a68915598c508184ccd438ba8c122b38a9438ba1a2770d12f9dc5ca2922a8cae1214b2f90945a0496a9a910914cd7a1ff438b8a19c491204ff95d4632157153fc4547fc6656b308184bbc2451e559024ec51d0dff171464bc8aa350e34c3662b5131829430b528e4e818691508f93c257a2b4ab12e4cc3455c5ddec1)
(br 140
(br 87
(k 5 7 0x7c9a23fd17531224f5397facc3461a3e51762ccc245a243448c5c8a922d19390d45c48b45ff43)
(br 72
(k 7 10 0x284b384cd48ea4e2eca1a8c5dacdfe951f24c6a6121939fe8ba1847a74ab17250a4c5597283958f9424ff59c542ae6245527478bb2a28f4183e57331498a7a4e8f999273fe8653cf9474388cb091768abfd66b516649cff2cd46c5)
(k 7 12 0x8f4e838902b506949a7486ccd0f091420e7530b7319fb434e88dacc458d3435a8692427cc6d46ff0da7e88b266950da99a848a931a5b453a23ab304aea299599c4458ab59cc495aa22566112f7ca2e95d469e4ae4e54d43176b37f92b84a056ab9)))
(br 134
(k 7 10 0x1466990a6e4853995851b049491598ad686ff02b495d149795b69408ab25ce3315aae43467254e42455219b9354dc68ce4586be9bc86363051799939284c108b2ccca568ef210634dd3ad1a1abc509824d53a24d6a2fd4613a7324c3bd827d2fe6611d9a9de9d26a77b0449cef49ad45a9832b16a62cce6f09)
(k 7 10 0x9d8aae482bfc5c87e9315aae62e1335acc60a15a62cf48bcc45c942628c59e85ca74b598ccc2d57210f61508871f44153a5aae6622458b2b84bbc5c93d2bca9ae6527c8f99885a923312f498acc579312cd72d18a8bd3bcf90b92445ca4d6a2e5764ecae122d4910ab3b8b52ee5618a638dbe498898a74a15d96aef0915a83fad4af26a2d5f2918dace3b07)))))
(br 140
(br 90
(br 149
(br 92
(k 7 12 0x1c4a8a04408de3e49541a3ca68a3bfc7fa4e8128671a8c342a281558a8a26812452ec52a2778637c84353271458914a8176f9a6cb445d74a3aa69797b1f373a68f9b2d4503310814b90e4588aa4e8f21cc652d0910e38d0c7c92b61418ae86fba88720483b098d26a10e22ac8309321cea339076130841d857614f418e3618aa1218320c93a797d1312631a1e96b3)
(k 7 11 0x434a8acd21157a995397cc497a04206a6263534798a4bcbb2a621ec34b59a4446d61408ad147a8a6410e99309034b7f855acc52d325d637132862b576ff48be4a584192765a88b099d354a4b0be4ff21b0943847aa65666f092b23e6ca1ecb32f6c31314bb091da8bfd222367facc3196621c7fd0d067108f21916598ef4990d50d069911e459664350221e12106bb7f8bd206268ed854aa1))
(br 93
(k 7 9 0x10d45c7ca965762eb93d448973271421de919385e9675309159be5fe126ef2862448121e62f92be438a5be69e7facd731b1535e8777c898be4508935c83ba4d23538b94705f498ee26af943d7c234f947526274813dd2d6713)
(br 142
(k 6 9 0xb9284ef03098ab9245fa2451ef914a445720f6bf26e9350c3450827542122775cd2d664c43bccc44512445315c8931ed4248d2df313)
(br 86
(k 6 10 0x50c9526689be41fe84ae61a2971120497143b892e917c9dc41891498f9244545261eb5141ae52a14357a0c238ce9328d031712799942ef1ea7f8ff8d8509f34b45626b3)
(k 7 10 0x45cff49c2e461a851659c5430d420fd4bb0df25455d45c314caf95cccc25c7fa6498a05f2166a51f259abc21d667cbfc599de38b0d424c4869df2721a23df27792f4b5666111623c874bd2d4c567155c9d424e8b908452362e779132a23be5a909848da2715599311662ce966123622cb37fa271525df291)))))
(br 104
(br 78
(k 7 14 0x2fc495368f2cc17e41d0d7222a834e52b529432848d48c9c095454759791abb22aad4d83c8eb155c8b32fd4b311433d88a94a5952d35a989cae429441923359cacc2466abb46bfc9585da4c52a5ea62bcad2ec98a5cf62e4a5acc1de4abb46c4c50d06115438be33a84bf0ce0ce8b99a0c97a384bc6c122ff41d0e72c3)
(k 7 9 0x187390975e9669111b7e91b48ab4a194a2e4fd3a8952967249c9728659c54a19ff39489354145545426c95a1bf4509668b841acd1754e869156abc4563612a50d0ca9a464e14f36c548aa442cd1a25459a3686fd5c8b306f909fa26a9348d4d2b7f91508d7fc842fd2a3fcb946bf47c859c95354691525b35a9a4626bb))
(br 92
(k 7 11 0xf518af922b0d10611b4b3e522b30ef2f51e3f56617b3911d47966fd888478eaef12b41acc84c345fa667ea566220c84849ccc5b3a9072b2131d508833bc4191ab31069524a4ae2abd48a749596612659d2d3a44cb62849ca74b0859ac3474bd43153686310646acc2cd1a2cdea4ac5c59bbc4ad4344e2af9489310ad7cd0c2274b46acdfabb)
(k 7 10 0x5da6447a445686930c899fe586132b4e8a9c5493895c962a9d48889a6c9089344c49bfcdaa5257091539383da74a9a3e263e496a6b537fa4576a115a8e8817e92150884a6490a12a15191717a598ff8ba8d22c5))))
(br 130
(br 104
(k 7 12 0x8687fa14349ea95294b9a18fd3aabc5c8af2a64ce52a51335291ab941b04939436183cc84fd579311434c4e654cc38dd64a19433b861d0ddf2912e3be521fa8bcce62b960ab456929528ad22b315ccac4865649d5e305ea2432b7f85691ac13f572bb)
(br 96
(br 119
(k 6 10 0x4845dcc4568835dca42fc832ed3a0d2bb4e546f513947976b90a356b0c98a5227b0921b29568812f4929ea86ab4b99cccc529214e5ea5c8f52e454d073114ac526641a86132b)
(k 7 12 0x11b392e45c92b84bd4908bb2b6624c572948839ea56d4c99a867fc5e722a69a98a2a683a1ce6564cc5ccac9897294ab4989ea23572bb1269a8ad256b9a188bccc4e85da34c352d0e624cd2b7a92b7fce4ef0d09cb0e4a24f2903cd155b39868ad1769cd0c1270d50e7284cadeabd))
(k 7 13 0x93c355eb516aad236bb1dec32920d2b595c248684ce2e86cc4598ef97c448691177ab422aef1434dc36623bc8da670d88ce53a22e8acc48ac4449e1a77ab56a1eb1716b0d25e93bbd7645509142286120bb25d4ba48b24abbc9cc36629d115988ef18b2f84ad656b9)))
(br 150
(br 104
(k 6 10 0x3e45785cc953b1115e525114ec1c4e9471522a4551b83a4539090a957e5988d5ccac5091b4d8f941d5e22e4eafc8d5c9077a87b1fb5317235536bf284274d54c87b246525ca3626bb)
(br 92
(k 7 11 0x44c48bd4b30fd92be48997a44e2e16617e4bc752b319590922a17e4ba563b3104bc6e3b1177a7444498c55de3d4b33e44ee2298bbe3a3145992b1511d77c244c5def995ad45a8f511a7ec4e2e0fd98a356616b31284b3495f21315a93a7a8a9cc6364c49195a4c4c62a88d0ca791b5aacddebb)
(k 7 11 0x4c4ef24abd16ac52268b8b5186c52371d2eddea1024e77cc656b54489117648ad5ea047bbca5acd6a9162854e56ef2264dcff54d6195af47788795b154309092abd421fe26d76a15e8a11fa245de12261bbd42244c34acc56af9)))
(br 155
(br 90
(br 124
(k 7 11 0x12331444304917ec74516228a98622aad0b0a862b2b848fd575152629130e3aef0979885992f31488b9242c595848a5457922a112a5ca344a89524572fd2b2c58e84c5fa6293c469faa18ff2ba812444b922fd1228d989dc8a89e52443cc47ab356c4c2e53218d422672917f1541842abaa11265fb063a304438975cd465644c24e124248498313a8a14546269714277c555b0d)
(k 7 12 0x4563aef1153aa3a44d5b0d22616715959271431504c9a48d35656256772055b5186ca49582a33b3bca5064a41a62690951949dd5a2452b5e91510661c85dec10ad3d642869152368ad84419874b77c445991530d2f7781a527271dcb325e61bbd5a08549d4260c34245263f666ef8e88ad4d2f1824bd426a8a5acd23351512860f271162969924566c523a18d8a4d51d50bbe5709))
(br 96
(br 80
(k 7 11 0x1130b962cac4184287f2158b138e92548889a134b26b159598c4952226c935688a89318e4e7f2269795af42269b568832268aa44c624f0d0f99ac4c93c5656d112b244c626c4a62a86a22a516195c250621d86ef)
(br 95
(k 6 8 0x95a3a593e4ef0f98e9091a277c544d91b0d95ae4688737790d95a3aa503fce68d3b83fa4c977c84bbd4b9295dead)
(k 7 11 0x7b234c308d13e56832b44e4fa2948d499131f446a4e5624d0644c7330c9c8fe469f446a4d5a772be9a91a7ea5611b1d0fa4692e8acad7213c619724d913226fd3e9dd5a20cb4a72546564ad067d234194794d91aad869092b4418c71d15b130598990625d720ff133ecad8af91f23e484cad064343d4fb15a9986ef)))
(k 7 9 0x3e444d12c5102889223f446a45f2b909ac55f28488520c9110648b54ad90842ab456c5490834ca444e527cb562a9168a842f612186ef2f5095088488ac75df311df110ef888ef2c3294462a4ad1d1df1584a8572435114851507f8a9d44a62a90cac2b6224ac1e536ad2464225656d24988ad3e86a98c2e9ed23298aa85a29d)))
(br 90
(br 124
(k 7 11 0x18e5688ae4316570905cace3b072568e8476c25950ca1252b35681fec31d1672b5c84250f2b62c4c8d891176475fab9838b3cac9595ab326a7e9dc629422cf2b4482451a77156b3568f46187f5cafe2731)
(k 7 10 0x5091d59c4c8987ad9ca12cea32b113234638a913599df31055972598aa3a94b04476269797a3d62e28af510661d2418659ae6c2a4cbc2e576354c348cc5df111662f5177aa2658dde4c42dc635e95377a84c525e9a89162ace5709))
(k 7 9 0xa11de7c8a1368ef84877cc5fab91427eb445ea1224aa1143091df11142455df315c889a2b312223562a89aec948b9136d58acada29d24aa99254689b45c5ca5315287112570977823572832522e62b2b08d4e8ff50aeda22567d0fa4ad2546ae44b87f49ab42e64a3fcb99587f24a6d89a85f2c1))))))))
(br 137
(br 93
(br 104
(br 135
(k 7 10 0x1ed0d08d2a4f6b313f5196e2dc4eaa4f6a125a1f3453566a0a9234ef474ee53071361f427d524da84be26a969ed664853b4b42a5422cd1b290f64d88d464fa2cd23353bc6c4b566fd03eafc4968e9aaccf62473f54ca99f2b34192d3e43f64a2b66b191822355a234a96ac84ef43)
(br 100
(k 6 9 0x4344b4fa1f4912967b3fd2b4d2564f95327cbe24545485de1275f4b5671b0f512a7a90a9113ea3968912e5298ac1c293278a8b390a5a2cc4e8caaf166911f66afd)
(br 140
(k 7 11 0x8d4aa4a4891b51aa45196e0919ac1d1b4c8a3888b91469d92cb41f4b9368a1ab44bc6d072524fdfe20ea6b7489532a71b51c54132919284894734c95fe26a6f0919aa5e37210a4ae64a494959e89596a62fd)
(br 150
(k 7 12 0x2bf210fa5087d285de9709516e7d4b848a545b9327d0ef3da154210a4ca451b291214c826542ef0914ca340efa1bd542b7949944690a4a479518ef26d32265fa8112983a22284889e5460fabf23532106598fa992a5fa9d11a369220ce651172cd1b2517e957eae44f8ee275064d8a1a6d7ed5)
(k 7 12 0x18250daa838f76928620c7b83d149286ac4662fd2227e8354fd4ea0c971fa9f26c454faa35f881274a31fe4eaa5422a2a29eb2913a4ec48bd5ab2114554653070a4d6c19ca3a4d7e8a286a3253f51b23)))))
(br 92
(br 140
(k 7 11 0xb53e449bbc4449359893446869894922f2d0f94094a4ac44cefd142285de0a15abe50216a7ea0c871fa36a6d2a2847d0fa5326c92a22a1a366b4f83e5225a9fb430fd2d515a48fd7cc1c438d64d8f949c6d66991fa204a93e9173e6860b2a056af92229598ab424b2d3d445e4aa1444da255157e85942dd4d02930c240cb4f51f24acf98da85115a91d54c27e4aa127e7cc4427d113689f4abd5228f)
(k 7 12 0x24a24687174344d90746acc5fa5a5092246d073561e2b4d55aaa4102999692d48982ef0ca21ea96a84eec248cb5fa12d54cac4ee5aef83c2441d424eca1a0f492856a24efd649072a32b20e8dca61ef90a124e0e2771b1de20ca69ddf3075a83e43bbbd6b076486aa4b1724a7eace4625677c1d2512a4f848a356677a64d504aceddefd96cc4356461aa7ec5c4c91eef968f93bc548d58bc8c77cb52311))
(br 95
(k 7 12 0xcd166779fa4347aa7daa35424d2acd7c847bd47cb36229920e1a47b2962223c3be33070f68bc459aa12a423c779ed422a52b09387cd4ef3e8ef7a9fac91f24692544428d25a4a22ef2a4fa24a8d3e4ef11ea95694986886cc477ca5211f277c1d111f27789b4f89b54c95421369f3bdeac1)
(br 89
(k 7 10 0x2343e61e918a3484518f69d1468d92d83a463209a9ee33072331166a84236a18c94f51ca3d2c46953232a6fd848ad43ca497a50c65f248cfd3bc86aa49fa5a4fd1e94a371988ad486a322472d2628cc6c4b52b5263a2a2f55251b29839fac9)
(k 7 12 0x1094641dd42bd2132b23250c2f93d3ba861ef908f5e89b1aa9f16b114c89b6099241ca1a47211355ec244a57a5689f19a90af64b1909b91a331150bd456911508a909d3d61288a865a244bd0bd7c952950fa1ea9147ab42d535a7a964d515a392d13a47b364a26296ad6220cda9cd636a18c846e62b5094cb60e08596cc636910429ec835bc8460896a45ea12331466364b42165a2ac55d2e6a9183a8592ef)))))
(br 85
(br 100
(k 7 12 0x2bc489ea579ec52d26242c557be4a283d9f27d5f9eac1050aa41434b59b3459a466a304b910acd245f2314f9578f951c1c244cd598c156848be4af13ea4847a04917cad57208990abd8afd09f4345a9225095ef95c827ca17ca42af628b91732d122a93356630498ae44c50a49842a43654d54550a45df1b)
(br 92
(br 136
(k 6 11 0x4a9de54b544dd2db5a360c5a5b04b525c609aacd32a7c1953e25d4b21a4f5aab48ca5a2a4b5a584ba96b5334cb1d0b7669523562e13e6ad2dde465f291)
(br 96
(k 6 9 0x2370d11b50a7cef21a4ad0f549df2921a18a7ed2493bd53e22b492855277c241fd422371d28aa123a95cec8ea57499b8958ef3b2568ad261ef9)
(k 7 13 0x2773115a9dbe44c51549cc5959317794b067a5a4df30711e7791d59a121494ee3aef9891d23b317cbf425a9f256f912d46cb6ef98b5446e32465326a88dc652a354fd8b88cc6c19e9307131a4bf4b7599070958ebf4d52362631d245fa6aa4df2cd23629296cae0e7e9aa1ab33071a8c7459c3c838b35b86b6aa45260678cc6c4651e4cc9143d6f25038a4652d550aa45ba1a14248c750f21ed52ddf2af)))
(br 96
(br 122
(k 6 7 0x26cc51323beb2a149425d278692731499a6d3e28d4b77c44534a6c3e1a21e9b19a87b1499a6aa14f9df09)
(br 98
(k 6 10 0x2a487be47c99a2434d11b254dd24319522424864b494f94a424a966a8441d3e2a49f90846d079bc744dc3df2af1aa3e55a2141372150aa63a1aca5a0c32942cd090aa28533450aa66ea5a6d3f11)
(k 7 10 0x428a11f467a5be43e4fa9894d43e1a4c44fc34cd1524ad0f2b5f27da48d515286c747cab49f8884dbe42528899cfa21f2566aa42d85b4251166a7d42bf07d5f95a1fd420fb491aa4f89f56c4451a8646ef)))
(br 84
(k 6 9 0xc328448ad4494675088ca930746c8ec456ab30958888cc1d1150afc4b49b908f94646a91d43c9f8dc855e3e52112b84c1c90c6c90b554235411f37a4a7c5a52d4cd212cc7622c5)
(k 7 11 0xcd2b43159a9f08c922b33bd6a66c741469f13ecd5f95a598429ea336229f628445eab311159ab523090242854fc455e0ef4e923216a8b30b383c64a4a321ea62a7e2f1166a847783ea84a35f848acc88922ad5a88c9029889588afd9a214a1222b526e87827c7622cd0a18e8d587abd8af9)))))
(br 77
(br 135
(br 104
(k 7 12 0x22a1225493b358ca42ad22a90b048a894a850a2050d51881434b92fc8d1497fa858214c286967b28d3a0ad9487b4ea8553252863e98a5987d2cd193e53a164b35c85e95f197fbf44f9357c97a21a779d9354a65a2447ca14a326a4a4acaa3352bb04314aea90ad214c19a8915664aa2a75431b)
(k 7 10 0x51831a8636c509124a9d5e90746d9a17abf0a37fb15531906527481838c57ec242a57e515155099a5682a6372120446d52a162be44f854c954241cb759909466562dd0986854d44a1a329116ea17cae418695c95425e9515361a13f354ad0d8490d28454b14a1bd642524a1135a4a14bf21a5092b8aae457a929db15f2c1))
(br 140
(br 102
(k 6 9 0x38877c1d1b5089f476226d13254847a7d1d5c84fc1d1b5082fd1e5ca7d1d88ccc2a51e0cb1d5cbf46296622a7aa857a5b8991265eadc4ba3d7291)
(k 7 11 0x27d421ed22c513e2dd22d111d2456eb922a3fd1b909151a2977e88dc854b0bd62a5c59c5522ad0f97f8915e91515b1b68a8c4552b509154888f266b7106fd0495434b5b91e9112aad5c8a30a125e422862aad68a7423d5a6888f5c88e97afd26f1162823d3e2e48f8ec449588f4faf57e2f5152445e895c6d8a7b08aa457a4dd1b2458a8f0bd31522a31079aa4a2462a287372571b62ab542a9))
(br 95
(k 7 12 0xcd3051719a60bbc17af9344b94e8f96687c8f7114855275098b5612889f23d47a9e485088a93319b9154447ba586d13c5ba3a85822e50d23d529f096aa64a06d1fe127cb344fa527caa60e34490a8498942cd6a85b292852969313ea160cac275aa6683be62fd22250b35722845ca1b11548a122250aa4a5a7d831d)
(br 145
(k 7 10 0x2a4bd889828f1a260a8c6285253ec53bd820b6cd3f477b0483a45721254ee86c1122a368a3490911a285c9aa9f242ada18cd2a454b55091525ec448e845e225b4fb051e1096689f54854a7d826d1822f49f6689f355527f1aa1726aaa4bd21a460e35454c745e902549de59ab546a1)
(br 150
(k 5 7 0x152c51118e91d2456eb93442e4cd2969baa6222130746c48552d5958778ef8d9aab94463aa1)
(k 7 10 0x454f94840ad62aa6422e448552c57cc6c95856cd52b8489d2a5f3071212458a11b4fb150a5153a0ad20642c55499b110859093a6687ca535d45409e95d649162c8552d51f2688d12f52218af92a63a2f446b4462a2af911b17b079a9ea775687cc1c3e68a48a42d59591b425154c46ac847acd483a371d11db4aa221642344b79847ca14cda2c453ec1))))))
(br 89
(br 141
(br 100
(k 7 11 0x10ea928c5c891548afcc59a93081244857ca429490d22a66c641eea6a5abed19aabc8a9fa216420d190a528545546435195a929047cd5231966af49e8ef16a0faa15499a52ca323c9948cd6329882258a850af62aa64226a629eca9a148a8579ac3d97d0aa30f63eaa5a32d)
(k 7 12 0x2bc2e55f0f17213a54c3da32d12b5c9a227cad28ca59478aa44a395a9d0912e68e95aa448b36320d13d90a56a744d632cd10a56aa66e12d689729125a8512d68a741232568aa4cd87a848c862a1e9a8c59ba62f91229aa424861e2865719b2887c6495ae65a048a9aa2be50d9bd1c2a66ea5c7622b5))
(br 149
(k 6 9 0x4b552bf09354b2452e324659a4b4a5a1e96a34a154c943465a2848da58649f351122a8c54849f25cd2d6a14b10b5150c2487be4a58b5246a2c96694b4b55307)
(br 165
(k 7 12 0x910b954a345499aa10a95b891839fac9067476222e5fa2060eb52227e95a4b5925b192252c90998ab4464942cd1326491150ad4ca234ad24442a850f1f250b34a912987ad41099aa5aaf839fac94087e8934b51124aaf8cb448d098d1d1d83a2256a844248ea62f9839fa88ad53a7b)
(k 6 10 0x4846695251c64648fd2dd732d0a951c8c3364a28c7ab3506264a14744954288aa4949fea35f91d17eadb265a27c910a9509115aab44b60e1a32d485fac99b8fd1520b7909534768c961e7b))))
(br 81
(br 141
(k 6 9 0x1528ca1e25ca91f285649191f30f15e4d52148b253ec509f8c85f27e1e1428527c3144657b152a4d69164b442a58a509a22b632ef)
(k 7 11 0xc12a462c242b68ad1222908c58492168952d50d5629a32d1a249ca956848af51f190d1489eac923a1eabf314d1648d1106ad2fc77ca43bd5a68a74ff8c8bd0bead13e1f4d5adafca3885142869ab350fd3566a1f53ebfb5b461e7b0f52f57e25464af58a2fd0f325a2345091a224552d54b411ec57eb262f3b))
(br 141
(k 6 8 0xbd54c643bbe48c9214455213eb525c27d6aa17cb147c84456af93bae42be329682fa849727e1ed1)
(k 7 11 0x2f4274a15fbe4314a14f8b5304a156bbc568c187b448c96a1528d0a96a848d0d82a11ea629728e8a9286f956ad6966b09143da21f2c55a8c534488afd521dcef2455b464344ef888bf6ad2c3e6971d1a260852d5e54b45ab0f508b52846887f902f95a8953453a54c645fc3c548bf7c820d3b1943da277d2d5a7b)))))))
(br 97
(br 141
(br 131
(br 124
(k 6 9 0x286d13142055e2e65aab2624dc2ee632d5c9514c58a4d5314b45490b3759ad45a82fa74b3689724c49cabcbd62bc460a8a49498cd5e22e42161e5db465aa1)
(k 7 11 0x87ae421e50ae652315e22ce32bd18a2b2cd5092918f316087126c7717ca92f4928bd38acde3351392e5822f4b916aa18c89f13e87b145eae5e30d26a2624dd4335aba5a4b45dc1454976a113e5d9351c522f13b850aec87abca3054cd52d468852a5429f2989126a96a3492a8566d1))
(k 7 10 0x50ab4a31e2157113c4a791d9ba855213e8ebc4bd20a295e3115cc344f88d63905284f13b8912ec4895a5d9dcc7a783c5824ec3450a0a87d5c42cb427d43119bb445684e95246ab443e5a2450f7889d1f285122a950c95a214268a0a2d43e56b377889bbc4f93461e8516a50952152a168ab61ab3))
(br 145
(br 119
(k 7 12 0xbd5c9a2284d1518b9284d156898a849cbd5830517248519508a13d5821ad4322c524fa9b0b6458a34da85a315232272b925aa2a72d14589c952b914998a72c14d850a629cb0557070a1438c14f8a1355462841aa9f50b045c9aab513a4f9425ba58a513a27c914556ab917e8eaa41315a952d528e8e2963aa1458ad18283146bf15283946a14d89c83cd1d5ba2c1c5698a50a8d5711)
(br 131
(br 104
(k 6 8 0x27caf2a478a8c4a8e2598a2a74fd1aa38bc5063c4f55141c4c5788853d51b39ada2c4d5313c942262a2a34a13b854bc49a90a7aa3478a8aa1358ad0f59a98e9d28506bb)
(k 7 11 0x1193c5095ea2cab1e217aa10bda74e2b911d59aa5162cca9558a915a5cb1c509e2bd4d8a298ead0e2b95dd2442552788a10a131612a918af1458bd19aa10a184aa45497a7ab045ec7159bc536212a10a131612a918af10c756b0556043ca58254ab57735))
(k 7 9 0x45482cc4ffa1a6c62952274a9568b92a5fab32227e93651952bf02b5fe9b6883fda2ad598d113ebd13ea3040a7d5251956ad5fc644d98a4de122d4bb28e325c86aa86143435ea6d8226cc513687b5443d7ea30771aa9f4db05a2f5)))
(br 77
(br 131
(k 6 10 0xf921b291f288cb4608609530d88c14848ad152b930454a8692869f30f09d5c8c528c8697a71142ad54877a84509c59b190a11c49f5e8f913a54c34c15c90d3e58af1)
(k 7 12 0x153372fc305724c58e78c142e49d222c73c4a318e7bb3c3c688bd314b9345fa3147898ed1518c70f234542a956c649097212182b1d8217e82c44519830f68bd42a5aa2a55a414f16088c9e34f9789d2b4879a256b0456a3a6897ea93d9053c47ac3c3aafd470d07b2b4a38c860a7456982c72e60a274d528c35542a90a917b3982b061aef))
(br 119
(k 6 9 0xb556c645f9052fd521a260c155a435091471920c828a98cab51d509ec689722e60a1f254b14475fa6aae56a2e441d094368e8eaa57e28f07355428b)
(br 95
(k 7 11 0x15abd43542689527b0bd8882f4ceb97e890c44d52e5ea1fb1908ca74a94fc442a6227ea4a5651913af5a1c3da228cd5868d14d468c442a5e28cd1c2849d788d14d50954c3e0e8b050c1de22864286888c7552ab)
(k 6 9 0x17260bd42bc5295ed545b4450857c342855ef96291915e63ab5a27b14243d5a0c756cdeb6418b91222fcdc6297268c3c13a509c57229442abda2834587cb1539232ad060a228cb1d5a5ca0d5707))))))
(br 93
(br 149
(br 122
(k 7 10 0x6aa44778832f4ad49632a1094a860ec9036a8420d228f8c90f12a63c6447a8691569094a4a121f5183823d23096aae4918ff87a0a4b50509941c3d6e4b50525a08748a368b2316613a8309d43a3672a8c3e0e09d41c3daad1050972770a168a0c4fa6e1e2429c97343172931de68a0e0a1a3351fe50d726aa6e46c1)
(br 104
(k 7 12 0x8aa0f2d237192370508d9ab1596a4622a99304d5788b718e789229922a49ab6322348aa42ad1e2c182a6c829055b92310659c3c5ec667251459af6361451a49150bc42fd66245271907b59c3d239290f3c5aaff1159191587854c1d2516c2349b59a64d5968609ab1541c8ab243562a83cb4075b9c351b9283aa6e2af109b3c88d789525688d60c149298e2744da45321069156c6526b9)
(br 119
(k 6 10 0x1070f9508c15cc542850709098be52a20e92936f92c309508f941d732d19225298a85822b6122b4c15cc1432492a850655c4951b50d3c48a4a8dc9caba6d2719)
(br 131
(br 92
(k 7 10 0x7ca0c41c3c3c5363c553231f231c46ad66250c4dacde32d19278884c8c41ced1a4ed5225284a6223de3234d9dca5a1e9191a48cb35487ca0a8393831d2d0f0ee2f9312bc8d36a12765465e515278289b2a44256b27968324f12d5f34d2ef1d18e5acbe9626d094ee1e93)
(k 6 7 0x1251e29519284a143053652a4c528634d884c8d9aa114a1c6124246487178b350e1e242542cd4dacc5e9527c85993b41c3c356925ec8e12ad))
(k 7 11 0x2e42125aa4d72ad0930f949c944da0d826a8a1142c92f56635446b04234a560bc42b49db56a21e48d60a0a264476aead8c91b232255369909b2a6aec178a4c8c8f19290916b1911a8c936f14c915136a52530509f236a30f60a85730d)))))
(br 145
(br 131
(k 7 13 0x1ab3b172949ab2704fb248d9cbd4356120ee8d07347aa4929e29b5c8870204ae9b50b347a92931d9a78b24388789b4849cd1a3c536b90b58eaa56651449cda1c48da28f1274a963ae43549f9389d1b4a346bd5a2425192132f1a2275ea9f5ed2426d423241c53ec17a91d2526ac24bd0bd84b1d5a2970919af110e579eac95982846aa0e8aaf03cd153e4a45189948d151a2648d6abd5a335)
(k 7 11 0xcd92a85111061cd3b4681a51ab911b3b20b314d89911ab911a5088d5ccc423d1aff598fd1423f4d2ff0ee88ae57e4445fc9c4c95a236364797eff8cb44232b9444d53062e3064245498b0487b5511688c91724d4479468d68c94508b98cc456616a9f222a13244ca522750513715518992844fa7622d111e275536889b4fb0426e222845ac45662351113ac168ae41a2bf1a27988b5686f5))
(br 119
(k 7 12 0x11114259888acd7331098be52a05b90af94899b31508a13e49ec445a907478730b5299369316ab34ccc57206f4954642a849b2e5a32d107988fd68841d2a2cd43316689328411e952d60e7ecb572c912624d662849b099a9ae662064af5669115349cc4a16694f28c4997a50d4e4f19)
(k 7 12 0x464f1126509bc8c8f143e869b232648b9788b94761eb31053c4c90d2499bd72146f14643e4d578882a4d3b468f95087cbc50f869318cd0d36495310e22848d92bfc6491ab959b442bccda18af68878992cd475664ec1dd72ab0b99dc3e1a31c4b542648a157b448e99ab3053d56a5cc463a1f3b498648775a9e3314a4878b532487b8cb6861433115f98a4b2d59ae5f307))))
(br 89
(br 141
(br 104
(k 6 10 0xa112228d3ef10ad1193e55a9d5089178a6c87a0e3e66e3e64a64abc3489d245f24f84ad3a5489948cb51a232af64ae487854a847119246ae63215e592444e9527ca8478a1e2d2a88d2a950a364aff)
(br 119
(k 6 9 0x1c5222465ab9172ab07ca463a09198be59a4648c91d96cc48a8a9455228ec4572b523a24454c75724659aa12629e896ad5722533d20f3117a50c659ac9)
(br 134
(k 6 8 0x284a91115289bc44f957ad44fbc44dd5ec91428c99222aa14e90f28511548959931922b314456a16a9f325e2b9)
(k 7 12 0x324914ac88b353116a5693516d224d61e4b5920d2b92f656ff054d2a43ce2a1669194c44b6632b5c82632d2852a57c7498843a84e217b294644d50b314ab349ca6233656b96488c89690a8d3149b959319ab35e2095649431d0f16292a92abc8c885628bd38896c64245e25a87164cc52acd1378ea523c64a296b53c4a19892512655abf3196ae5f307))))
(br 149
(br 131
(k 7 11 0x78a9491062cde127b1a23442456ec96387c89184972c55a8f916eb913e4a922c96685c99a710f966a5a5eb15e24b1f245572454409734b84882a62b926a62c25e2314a121a62a14ad085525e24d192508a1789c438ae55226ea13e49b87aa54a194b244c52a54942b90954297a5453550bc59a8709119a56a866e388cd7c8cd2743b8c6912ac5499aa15c925214bd20a91ae42848546892a153e7cb35e29b)
(br 91
(k 6 11 0x84a84878a5a1e9b50ae441441c657226214b22e2a9548bd5921fe235eb0f12305325a2c70a186882a1eff68aa42a57e8798e4881565c5071948ae4988a5c550543d1948b25eacd)
(k 7 10 0x2d4bd1422a45ca12b58c850c261f0d1155cb448c93148484b1430a2b195abd408d63c657225aa97c88ca74a9688464b65498eb9335e223278ae48c9fe7ab4468b1c9095668aa5332516a3fc9328552212b50718489bc2542a9869052744e8a154bfda22d4103515ac2428731143a5a1f515ab25eaad)))
(br 131
(k 7 9 0xcd2bc849a3452124255e5245ea927166bc4a2a1243909878f5172235e28715223532afa583298e5cabe3a8b23a84972669eaab02ca32cd5091d549571c450842a859b49848a113a66953495c8a4a349108f66a7de29b)
(k 7 11 0x22c4151a9b1e2af2223c60b3109ca144ea6c8b46bfc157398889b2ac7eb24458b646937397f8c94dc9ca8c51a5ead2725ebf6122bd393fcfd091156a962c463b1919a28cfd98a3a1722e4915acc4459564dc7622ef129335426889b11166aad1e10ad13248d17268a748ca1210aa5bbe22b54c8a13252927428729a5956b5568649a21353984d6c5089168a6d46f5))))
(br 85
(br 145
(br 119
(k 7 9 0xc920f3b444a112960931508ad12256b54315531d88a9427627cd58890746d433160a6c4756a6488f273150c99cc1c9cd4c5f88f8ba7c1123cd253988b5582f514227cb1b549b963478e31d8884c5274f9316a9158ec456a22af54a441d433113d525314f898a929f245396ac4582b9)
(k 7 12 0x1112b48f4ac50a22bf0c135642354a1324989429d222445aacd0c548484cd53ec15f88cc94d50c51aa9b4fb0656f501c61264c758a32460ab44da5ac5122232849e2434da84af19a355823042ab3592f54f864b34f11aaa90c123aa921a6e56212731829b2229d8c1578c13c52b4db158f07))
(br 119
(k 6 10 0x324609926b1928f1933111ead09364a84608d50939bc76228ca942230d4c58e445829b0e64749123221b1d8892b14f9bc74c998ad526b9)
(k 7 11 0x3b8b52a47749cac4995e45cd515aa78f93c6569360878c74d554a6c3e4c72327887ca1427daac11114863aa99bc35364b45c8a94d95366a8656c509f31d8226df228454d2b9cb04c915e668a5192af868cd95bc44e51d0f138a6e8566828de339474c957be58a28454a4c5a9524ed316092b0593bd4c9f78c349d88794ca12bea6116475525326c2a25393982789532b49be57307)))
(k 7 12 0xff434879e231e329b0bd4a8bd928f1528f141519232ad43d36d1098cd50d609927c887a0ac13258e046abe72c70a950c6415e9f9aa1ac909f9a90f3249f86bc4649e24761ef96288b17a6b15327de246a94509e25693e18a5f87992af68c1c9c888b163a444d118331476462f4b52b632ef)))))))
(br 119
(br 93
(br 141
(br 100
(br 102
(k 7 11 0x18f0915f83c942457b1915f42c045ea32465217f9714645ea8657d1f6109faf97b3183890a7c4b50ab580a54262c73e50112efd49ae452e2e202856389112a23c7b48af4af89fa5a160eb3065aaa428c9174861212e36b043293659a160213e52cf6914ce0ea1)
(k 7 14 0x65ae4d11970105a93ecb8482f6964ba6cb912ecb065c24ff2f4918b85ec260eb335cf420298a6c65ae48498eb3a590d24d2f2f0997f9222122cdfe915095f21a974dc8498a3a86a027fa545c9095084ee4a9aa843e9721233550c248c97268bf60e042c24fa2127b24d22a10de9b5b90d254b9344868489d48584a852f13))
(br 140
(br 102
(k 6 8 0x51a6c8f2cc7e8e2f9049cc5214aa642aa71468d29685ac9cc71329749ae47f8a9bfd2e09347ad484a8e4e2768d27e0ea1)
(k 7 10 0x15a992442464e28dfe0faa314b83a462626aa384a8439926142f95184bbf5362844d8fafd8987925493143137fb447f8912864e1f33344d2e143138389dc9c9ac1c83cce1252c6f0eeab1133592a977e8499e49563ae465847a8c98a544a96628d1348542697f84bd32b30933c8b789a854a23c49a84389ac9515a2dd0750c4cb34893d2cc63a0e790ce4ba0e9398e31d66951119387783c4d72b5))
(br 150
(k 7 11 0x3e4c112228d8228c609469b66c04989114c5fa33602555317cae45c8992e5fa5544acc5f2d1091689074f41ddfa9520f135caac24483b35f208510af966a546698e83ace0220e11d9da55fa335f3311521dd227cc441269925e8f32ec641d67015cad4b08b998a423045652ab9135899133357228c275231368ca60e4c521042c9da224a93a8d829124a98a6c4aae5f24bd210caa329e838b55cb3602a1)
(k 6 8 0x41d224ecbd66be4888b384ab46695a2942b4c6916589dc24cd59c047ca024c4aac4c83acc2059aa384a8459859a65424053118cb36589e95a3b9cd132ce22b9))))
(br 132
(br 137
(br 136
(k 6 10 0x5fb0460bd4aaa0aad14a2a4fa428f6968a98284ea5251d2fa2c157aa115a1869d23d42b507baa8559d65a19c83d2c23d032d5a92f149a39ee0ab9)
(br 131
(k 7 12 0x48b240f641accbf23ec255c64648c94883eafd82f5232ad16a24592558b5324ab16f57e62bf4993330496a45eab90ab204fe3d89493b336481ee9f6f0f617a8f0ce2ba7433a0507339682c29d41cce32106584f69d2e4256b93f9462a49f48aae96a1)
(k 7 12 0x2669d9277ad54554f6a1075215424cdeac91277ac147a8a323cb3a4e7b5084b9fc8f0653d6ce939ed732d10560992569294fcb29f33350adc2fcb316a8f434ad17e4bae6c217eb52e45a4b54cb26624b58216e195821724d196c32d0b7b0a93051462dd275a83b96eb513b33b08b55cc65432f18227696b24b5102bd8c8b5569554653125e98d244c64e93097b39179dcb572fd)))
(br 149
(k 7 13 0x6596e9b0912856f6315b2716a60823d22b524e324fa9d16aa5658c141cb70b764b1d364148f1f55a1928ccbc5bc845b9fe93c142d60ecd50a0c4665e31c4bd42b79f8c741d2103fc1d7f552220febf83cb45bc16c6414ad17e2e60b110b55fc1e4e930c94645cb342b4b98b8ad93c167228f4b12d988c12b6aa1ff2d24ea3d5542bf83ccc828a197905608832acb5286222860ec3)
(br 153
(br 80
(k 6 9 0x1471ea828a35fc9c828f951c5c2b5fe41536b717e4c451d5451d8536414348f6bf93b2c2f65a2e60a8690d485618ccbc4d9461864657a7928caa92d8aa32cd4187f13cad936630f631a8d7f07)
(br 95
(k 6 10 0x83bd4ff4343e9eacd21aa90853d60e26286a7596c91fa26293838b0a053165ae44b5720ee65ae44ebd6aa4f4514ff8ba2b493d4fa49cff1ec3ba3432d729f9883dbd43db2e1ac1)
(k 7 11 0x7ab0466c6460c1466a0a2dc82a3d078ca1a7ab2424632829056088691e11647c64e29911e7aa456a464f543592cb2aa205210bd32cf53c946918c890d24913060aad16a41c8ba9697b2cf21eb073059a29298bf4c110212e8193b2e0ab9)))
(k 6 10 0x3d4c12e497a42a11225cc6497a4241d170ad404e65ccbe9624c3d57a5084748a0e4eb524210659d2e2e8387993b243243fd32b541893ad526bf))))
(br 126
(br 137
(k 7 11 0x103194841f692d11275cc4488898ad5f24c4992229115225522bd8c852e771920a3ba77312961ee4f115c83e91598c65a22e43eb45929d15588849d7311828bd64b045498224592464c92622fc9710ac93ea745492249c9ddbcfaab6893111a4ab44c10ca8c89716e636726223d118b93183ced732d)
(k 7 11 0xb910626288ae57f2704eb4425d2ab98c87ca329114b4aae56a1ff2164cec2b5f25c847662b912922eb965b04525fe4c572d15f85abe48bb04d10bf8bae65a17f071fed105fd552d8bae592304948cb98ae445d7222c7d7fa422e662d1828c32e43265224ccb5ca2c479732d1862e43bb44fa146913451e2d4d112ab998a763333))
(br 138
(br 137
(k 7 11 0x12d4fca39ff2516f2f09d99a970750c6409d50add6a4fc5094b4fd23251432f8cbe43d55a2842967b2966750c644e89996cc60eb920e2f448a84ff297078c9292b4524f307252b78287a89155adc5594d2657294c1e5ad103fc1cf95092124ef97a817652569a2bd8287fcc48392741d720ca911a47d68ca65ac1)
(br 149
(k 7 11 0x30c5c84c572953365a1064d92966b04d11114b4c64c526b95fc1c618a17a8cb5c82d62265926b93357e1a260bd430d42688a17ad4c12ecd60a22b9968cb30ccd0915bbd448c9e32f910a2ad820a1a98a199b0536183313451993894b059a22283a849398e4a4c712dabaae0ed12629495a68b05861a298a4c1866798a8468ab450b04b189f2d64e49d2620eab61c44609a241d3320f639893193b2d7305)
(k 7 12 0x3d47ad2c4c57305088ae56a18268bd4b95fa0b270f57c8b924e5560e26294a85fe485eac12525c83db04284f7077fb457e173311eb290a11425c97f3160bfc26d42689eaf996892be41232717eb9334e228426cc333542830cd26d42bf4ec1e3224f19232a10a18ca62b91425c8b998b04a4919939497f883a14c198b460b33)))
(k 7 12 0x4b4bf46444d1e27e0e031d06bd4ec1e62c920eb91fe8293112941b260e2669dc1e32a11461498ea853b83c04272f582894c1d010c92e66294c15424cca341c509eb135fb0413168c150d99901444ad136c925a8ca0ad195841936b7096a556ef92329907fa556ec920282933232997fa84828f55f894c141ee26ff50b059b21)))))
(br 99
(br 97
(k 7 12 0x2e44dab484a0c5c9a21069b608d123e41b044858284a6d5b050c15cad48a99a848889016a868cb583215588894b60ae448556ad5a88895aa920e2d622b91525295a22d112b62ad11ea52d4e294a96895a10a54b4488ae62a222b9272f584b060b2b10613aad1726895afd4065e1a305405464865610552b44889117eae5163f460a0c3f5a2455828d4d852e22952232141c5687ec7d1168a8d5723)
(br 141
(br 85
(k 7 10 0x528c94d9fe6319225ad13263a1fb0134488a02a9529227fa544058a6895a1ab012b54a1013e526d148a8c918d15192624a84a32c92b56648c4ed5a8d202d512d4c83c84c9d65ac5549a31d5291d20286b54c913b86c8c2a44063a8564acd3721)
(br 81
(k 6 10 0x30488b14d11a21ed1d62c0423b11868c1315112f49697a75336023451b2319a3e4cd2f5222f4cd8095b19)
(k 7 10 0x12d2e424d556695b1917235835a46424a8ff212912b4489ff01438a9262b920e7ca44969261fe8942c059ab5048a03378492a2330913642c065e1fab9a5880a6c8c95b0925a2b5524c4a2c050aff9085ac64ff093b0a4a24e32fd13904f4dcc50b0711e4d8950f6a9969263fc8941c9b42c059ac9)))
(k 6 10 0x1117ea54435014454b2112a8290b07056b04d146880a95aa444c5222d18ea8c8884ed6a8eae4334b99ca32c919a96c048e90147573117e8c91164dc0482a032d4ec8ec4642b3)))
(br 102
(br 97
(k 7 11 0xf94247ab045fc9c455aa455096086aad4bf20e6088cc05aaa1938a130460901548d512d5554980c1d43279181c60e6aaa4c10c190894b060a4ae124a44fa8f1917e27e6e4dcb541c260ea199a2c2fe4e304a1232912fe0e183052d441e328ea8454942bf08ca46aa2868f4b8991d14290aa43d60a20f2950b047e850a2d4b93c0646a3)
(br 89
(br 141
(br 100
(k 7 13 0xa92442728cc1d0138a547f823536b78089183cb412983a45219284b491d9523079885ba6e02851fe849197e89f10a7ea6c9580af45b83e6c290a32ff424ab94e4ac04d22dd262545bc050a3fd428b15f98a322d4a152c50c661211f5aa9c2d4b7571124aadc9e91285809252433d27a17aa744c044997b197e89112a48af4850913da860e67)
(k 7 12 0x489165193729cb642c043f41269dbf471aabe5074889155c6aa2ca324c5b93755e4a6a96e03191fa62883a463224483cc57231449ae6124642f51d44cc46293e81112839722f4aa99e32917c85ecdc0ce935488f355733d0f95ec1c24d723e55948c6423d7a4288524d1621d4617a7321c96a333b33a2602b52324c44fc660e848853549b0aba2ca36ac643790a245453d9aa21d4621c458f73b33c1e02a1))
(k 5 6 0x80b54fd0a913af913a94c2696355212a47f929142d5a5c0646a3))
(br 81
(k 7 10 0x5ea5a1074ea451d50c6452d7e122f5122bd8cbe45a8a117e814193f0917a7a8425ea979687ac260a5544fbd57e09b2f47b94a4542c1054c0426df218254b16032d4b8a9065255f29140480922bd8c88ea2422481465f2952124e5f2c50bd25496b15522331f4b513015a9074651d25e0bd9491d53553079684daa646494b58cc05431b)
(k 6 8 0x20eb91314a5830520ebf242488b9326662dc9799333609193244652264ae464d2dfa970918c8bd2845ebe48cbf5931b))))
(br 96
(br 141
(br 81
(k 7 10 0xc527c44897b2ca14394b011fe0e643b151f28612ad09b8084db2e0e4a53944498a7a284df01938ad062a35225688748602cb20240642a17fc8c1f23e5a2ab2525652983883d5468c9df2a10f9509a23fd8a97488d120ec54f8c541c628a143c9c2850e4b89790bfe032d)
(br 101
(k 7 11 0x1929b1275c937173235090949d929f24e838b949c90bfcc6ab080a7d7218c485074f92180c8d426496a8b25e9e82bab59215c80be44350146cf44051a7cc8556731922b297ad44bd5ac9848b2cec22c448ba595acbe022b44065ab97c92d3242d456b265e5d0a58099279a9890bf443be44dd0f0999862cf521192888a590c3426e625c93d93c064697)
(k 7 11 0x2dd22972629a8ad286aa17b4586b24508f94065a889fe4c498c44219ab0191862be468c4427dfa83cc43b8778f8f98887796c04e618c9b90196992731019d89f88c8c869317e8d52145c94b2d8089f35622799e88fab4868c94b6629b2127fb148095a6ad0c6a94227701529ff239084a60f2d13b444f95c98a15b1f6484fae4c596a5e26ab)))
(br 101
(br 147
(br 132
(k 6 10 0x556233754c5a9421428b82b0c2a6975a9925597e4352f54d073b056a8cb94dd6a15a4fa5e876489f1864fcdc5190e30cce830595688998a7a4ddea2042ea7d72978292f1ec3da7d7f33)
(k 7 12 0x11e55cacbf41c2acffa597e51a648297e83ae44c882d0d235cc444dd234cc847f9325c8b2969534866e54cf53fe9644647490a5aa92248d05292a14343fe975556ca42e56a6497e2fd5a2fc4f68e80a2d4a2e408d98c1491afd728b4f883a444fae491a96c326a404c92b9cd5652c448ad41c143c912ab2967fafc7fa6a4490194c8d46292ad10599a46b91115cd54c90b991c052efd))
(br 153
(k 7 11 0x1733117e91c1c4a4f95cc5c147075096a137174a57e284a58289f246872630513e948751169f98afd724b5232433726f07252568a1689315cc158611625ca37cad44c4b2688b94fafdeb150a52e50e1ea8127d4621caaa8d375089707ebe52f4ba1c8ba8d6a16a5089756a1d920ce26cb90cd2f570a1314ad102b94bc7c54d2e1923a95b5339c5e0a28495d9464cbc9894286a7d7f09)
(k 6 9 0x1171177e880ad42e97f172a72b84a0c7a84dcc42775588a6231602b97ec8c20aa5c5e2a3fc7fca4043d9e92ad7f9397ac5646a3)))
(br 97
(k 7 10 0x284689eb150f5415722525cc148750882a42414ce43a86132b0ad4ad6a4ac9b8288aad43c90e8392f21e12a10d1969ea4c5072570950c1517331a23d8569722b51f05958855594b2ace645452d6a55c442151182b4468a0e296f92aa549730595882cae12a145c9c56826683c552280a865a52d2724e83cce0a2b50115b291a256aa48694b5394993c5646a3)
(br 137
(br 81
(k 7 11 0x244ad424568915baac9690982848cb494a13054dccc0aaa861305109aa9eabf3d91103fd561248a8484aaaf555c9c414a13d91a7c8d12b4c54f9293e4a497a2b4d5888bf7cbf416aad408f516aad11aa98f6a14e84bab448a855709aa884c146295ab51314e95628ad14f5316a8bf2d4ab84c44bd262949f21363da74ab84a868f4b)
(k 6 9 0x14b20c28613052fc5699248a2a325fa3f56e1fa97cb47e92f84c14284f597a1a7eb26669722214f27eab0941d4222b077a87d2441729f7e8c95bd2d2eab))
(k 4 6 0x292485ea88c9c7aa8c8887fa3d2e51a4efd)))))
(br 126
(br 81
(br 141
(k 6 9 0x48b4468af444552688a980b14202bd131809013ab152f23048b456e1a280cb58aab15a404915ec644a98a3e4c58e9113e55a196a512fa5c2602b5)
(br 101
(k 6 8 0x46425cc5355222d45ea464f010b599be410f2341d8609d2f4ad3cb0c1ab3991841a74ab8ca464ed1)
(k 7 10 0x82a324857ea920a5fb448e97a31642055b15868eaa622156a530c55b1424622d514b61af6021114e4f2355523563255b0da32317a9693f4b462aac62b56422ac479aa31556a9888a5ad4c50b540ab42a58aab8486ac44bd0c524288ab696b504c696d58889d5ec65f2232bd09b5fa7426c9f4757ed51272f9f25b98647d2d48aada313)))
(br 90
(br 141
(br 101
(k 6 11 0x9090940ab44f52134a3a12b31465f29122211a6aa3b3123b1114b4abe5223e51156ae4a5921528a525d0e234d5475222634b4f573010918ca7a1733d80859c249ebfe42c9)
(k 7 12 0xf9324568a5c858b092944860224e325688ec4442be52a9120298a2231480aa42f8c99d9ae7a23e7722c62a3a974a888a5e26b902f6034b8484c95301528809744449ba97096293d808a72269d99e326b0ab7ca552241c39a9c29e3e232a94552657d2313f4b8899d724ed230b9426026495a7f0d59d9f26710a88a2d0eb3))
(k 7 11 0x475093fc19c8788ae47f9218e88f4b8851225cc464e2e448a969789aac5c8418b935d2cab9391118a1052fe62671c48f5cccd16c323e4184069e44676b991953474c33e4314ad84b2423b312451627284a053110943a452eb99993b4755330c2fd4b22d4a2acd548c04439fe31522c90c6618bf4988155880afcab1573b398932133348d2e474c92450145ae64ecb))
(br 97
(k 6 8 0x5f95617a889ac42aac1ada2345076297e8b91c9c4657235523689192e5211fe11b495cb460a4842e4ff45b457f33)
(k 7 11 0x6495a478530ee5e9ec8f998c98da5c2e47f9dc979f8b944462a164e314b918a2de969789889b4489888a552205d88b553e23a9580ae4898b0d0c39cde4244d3e1cd2180b148093d405133e87d6887d62b2636ab22240488a4248a02ab23280891226809f64a2b48ec050a21258642912128762b2636b3))))
(br 141
(br 81
(k 6 8 0x9899c9f111aaa72c52848fa227c8aaa1d42ad13d4e62e0e632d0f4597c04408e24f95a4e49ecbe021a54319)
(br 101
(k 7 10 0xb90a1555269109156a623249962aaa3251e7302849152a5d2624433a956626e8ca7a8f1235512225f4b80a94e66b2661dc7f19d26091a5d4c244c94051e244ad325015bcbc56be4e679202648bbc453b3487f14a9797824d593f848ab4e7370aa8c6ad59d2caaa5df287)
(k 7 9 0xa71dcf21731f44485359cc398d608564b14ad90a4c27688ae435a452f130ce2841a5112f4e6990fe0ce910e701a5a14d64ec0d33b3991719276214ad3f8ce45d2c1a67621450ab4fe2648545cdd0eb3)))
(br 101
(br 153
(k 7 11 0x28cbf08f97a1c1657e43ae4c90a3a9882d4cc35c953649f33111d2b537435321cd93210f59d8f5648bf5c84bc14a3a98ad3265e618a3485f28110e4bd1e4dcc323cfe18731172c523d1625e5d21d2e911165c92224282a5ca32589193856cbc56a56aabe50e49d1d067aba4e83a2d86a1)
(k 7 11 0xa5246764391f399474b0d28e89722c90c7526416a61053ad8d4b28415e6e7fa2d8621c4bd1d05fd554269b19fc3152e173015fa2ca5a7aaa8bf348a53d4914b8a52451683242979572463a25f01a99ce7727))
(k 6 8 0x88c1c975584eaab4b2ad471310547845c4507223139392b050afd17079989ca24ad2843153e56c4d46c3))))))))
(br 127
(br 101
(br 93
(br 120
(k 7 10 0x7e96f2505fc95a27c9670720e17ab7a991608d37d5d0759c645e9a241d16233471014c57a4f44acc5a2b7a9880a328715f9ac1d671b17a8c9a22e5011671912a4e96746b450e0c9469aab30b9469ab351314d4469aa8ba5a0ad183c8c52caf96a59c6e0f2b)
(br 126
(k 7 11 0x34468c14bf17e40a425e9f25989b275a2c91727ca0a345925f8b917264c5c4688d9cb46470716a047a8e76b5245f223cf920ab35c8245466b1f28ba3c48acd922635312613b4b41cec56895579314ec8c43acda319045e32b35c82ce328d2fda2166b9166d126a52e62b51a260afdf223c8caf45cbe448acc4db459313)
(br 132
(k 7 12 0x54c5fb5421592143215a97e8b2cc649535aaf449d7e17f2791c349192317a7cd2d6a244b517a7cd2c86a8d922d48ba56813e57f070d524353939051424994647ad45fa4251b562e24441d27918328e25091f172dea6b545834a84508a15aa0a142489e45ac856e4164f535e96719)
(k 7 13 0x12134483a2645e42a10f92f602898a190b2445e4a8389caf6022b49b28450a35a3050f95a8c124af9136d15f94b24a98a0ebf29693a0c8b97a7ca8cb3649570d15f8bf90a2cb38c88b9a30716654da252df3198d83062e68c941a3511a335ab890a6b6793c34284d133a4f1991864864a54a17c91910e4db24f95e8326ce4f68d2e2715))))
(br 120
(br 141
(br 144
(k 7 11 0x5a84ac657a68a3a9599c6a97a629192249923b295ac044a85bc049192661823a1d67195a88fabcb52028faddaa2bca72dda24049da8f194ad8a9114629cb798925404d13f4b75980c67951cc446a458ac9)
(br 124
(k 5 9 0x18b2518b0746450831a84192675584399d26955a91f1394d4c7075784c57a5a98a64c1d474b)
(br 104
(k 6 11 0x95c64aa9ab390fda9a2b31061a4633351721fc7511931a455e950a9a64a13a9aa4281f485a998cb330cd54887515331a452b3d129809013255f05)
(k 7 12 0x119349729333ad48c85a88d30d2b62a44c99e8b5273013260ab308b18aa3147196189113151b249aa724e4c998891324b59ec1c5a8618d26751862a8d7347c518a338cf523191070ea6290a61a9c3492267132408c54295d4701a98b50c6599a482b0e56bd))))
(br 87
(k 7 11 0x284c52e420ea346b2428e0221d2218a5cc7c21d5791c06c7350b38092546459c05aa405924058b210518b9316c725838519674724632f920a2463212b1d4664e415272ce3e47ca5c547e8b348c648c92264a02232836ac867611d9ca448ea72fd2022649d2543a92a918cd2c8ca4e7ecf50508580c8646d1)
(br 81
(k 7 10 0xbf2f4b3107465f2404a9c657a24484a0ec959cec1928091933d4c62a3280b0d7a244c959c8c10e304b5314cf1f1fa628c58cc1df218a61c8d191393488c99ea621c8c98a677cc7c9aa3245519a98fd465f24644e480cc4d35391c1d7b4b11f5a99262834afc424ca5fc0430e924048099331a9c1c2868b34a421a491a9c657b27)
(k 7 10 0x2fcc912b4066229b1950ad44ad7e6487f5c845c642ab1945cad6a95091a75214acd21729d2d483adc8c8e6a70691cd3abfa982fe3283a848ca7586bd23a3f8369fa691cd4e132469cd5623ab90b94a90f4b0fd45a568eafc5592b61c853ad1))))
(br 96
(br 141
(k 7 12 0x41d470114220e95ad441ea6c9988c92d602bd1352e4a126ac5838ab3241dcf24e41dd8b2943ad602f93445a9926887724ac97cc4c9898a0eec58083e64aa131462c065a4e4b5214c59193109b42c0418ebe7ec95932100de6923673251368391b018b892b2428cd21fd86ad1294e5864a45295b3934c057a0619fe52ad242a28c31168d94c05a305)
(br 147
(k 7 10 0x5a97e28d930d0f5a59014360a3d64240446c3495c857e8b24220f23518f5404959eb2128d6a1cc958e7211ea3d4849a646a364850d23458e641cad519a495a0256b0e0abd15628523908fd1298e9cd7e3f60ad1)
(k 7 10 0x10d4c4c54d45ece42b4c986cec2fc86c8d16284a1b25050d261c8d7b150f52127aa062e404ad2d456a0e84a84569ea849fac95e9010c57ec4c1fa4f5698b1f1fb077cd2c3d54682a1a44df20911fd434b415a221b234147cd2e127e896a8d132024061b230d189d2e42af)))
(br 126
(br 87
(k 7 11 0xad31490c6427a82ce50224566b923247d1944d6af91131392726914657a991346a062e2451b44df223eb509159c942448d59c6410a8ba063e59ab44291248b1642c92264e6461868e906958c841a5434936ad8285690a9b1193a90a90a269127592d1)
(k 7 10 0x39a048caf464c8445e96909175c89145c59c859219247cb348c6421d5a24298ab4914ad2c15b4b98c4df31b0c58c8569231918a23e98ab48f9218c98a21e62895ad2df21091a55a8123e62c8492a42b3034a04918c834a048fa4b2156890a1441ea69162af42fcbd2d6321098fa055a27b21628c5465258dbe592a3))
(br 87
(k 7 11 0x193212966aa1a7c8c990a0c6a916315f2a30c962acc838a3416328098a24451c05aa3243551701908c523321598ad325271922b64f2186c8c13662c8cc98b9f23e63e284914863218aa32769ec86031b)
(k 7 11 0xc50b30e28139c648aa73230d5284c58b8a15e9f34b06ac0546484871cc9aa76a38695348c5fc04186a14c60321083186a1326425192b5fc35164c464a57191930d284a98a361c057b271162857a4c5f212650be50e4ad3545e7a4053545c98be546464409432b82845c651f15a808c98c9cc5b8b780a16431b))))))
(br 137
(br 126
(br 104
(k 7 11 0x3393a20a64d26669fa5c8cc6c2ac50d3a9b13ab3a4c3c5588948d2e07d559374987b0491a0a23ab32ad1b8c88da9c1f4eeab0fa4758a3144b9f5f222a62cde329b2ce1e46c4baaca89478d8b725d171de669b64abc9a8bd46cd64d533464fa414bf48e6229e9dc1d66bb)
(br 124
(k 7 12 0x64c6c292c14c696ad1825788da6297122af8c855a5caf46d6a25c4d922af648ab0c12ca6c9d9358dace1e4953120e59a2e931928cabd76b915e106a317a97242af8c828e8e8ec842ce77315a897136af0792a48515e8990a8d921831d87b144d9214d4498c65ecc546878b930576bf)
(k 7 10 0x176b914657840ae57622ebb1925d8c948abd6628cbb0a362a4426d5eb95e93f0bb1ab0f5c90f5990f62a048da5a1772d8b8558c925d8b719fa4553190c94c4b35197617e5a8af8c95a5252d8eaa421421522a90ae0af1948af54613697136a957b258b21)))
(br 135
(br 96
(br 124
(k 7 12 0x242a31362c9151725fca4fa22a9ad248aae41948594a43013d5422b4a7256bf266516569b868ab12e21d46214975ba6d8b4d0ab26c55936f58ed0c55652475355c8578559376950cd5a215e9da6d8b1b)
(k 7 12 0x2fca8a6c61d345257e7ac84405295250a14380a143da5d36770a19297262895d44176853d9874d8682fd4646d36c5908931052161a7b12d51d4c4ad4e28536c350c96c6e02a90bb30c4852da99869b80af45392e4a47ad448ea4b495597628b2128b290a9508c528636a1d442dcbb5091d14315a1d2536d1))
(k 7 12 0x11948455be4518a3545f280d0c598b3908a32ce02d51193e4b9a88b39089f88555a9c549474a43bd450ab380c6c314b302d9468dacdaaa18c9f21eaa10b792a36b324a25c3e54e938db16420f63e5574d12b10a62c854e4f4892147c9dcb759c6c28df22bd1b59b5602cd1217ca0221e320a928ed13da1e4a2e4d12ce36202ad12d495eaa13456ebb))
(br 141
(k 7 10 0x8c847c644ba32a17cae44660eb30a7a463259b4464a56908ad41425d8b2d808c909b64c057a2b44754580b25f2156619772968b048c93f518f95582d6022d632a9192aaa32f912e465f2bb5c8809018caa425e5a2a633211018cbe58a40480c14538f98396ec906f518a3202d557c6566cd)
(k 7 10 0xbf17e3e556c50f962adc202a35097e59976d5033a7ebb8c859aed93250bd8c851afe421eaab355f2598ab0d117ef9a5a7e9714b6887cae4d1558f9485334dabc285527c84cd92f97a8bd3e4a956a8d823e482b444cd3f68adc2a4f95c919598bf68b5416654b2519192465a2b79fc94325195e9661199aa634b68c1d7715))))
(br 97
(br 141
(br 131
(k 7 10 0x464f123278cd462be44d6122ed2b2ccbd78cf47c98e0a148c6426b2546522f10a92adf3015992b3e58acd0b99c91927b010b93c8ad2e4b337ce57a18e5dae431e525cb042e57a59bc66a0ad9cb04152ab6694563c04172675ebc6562bd2b0916098e7887d23ca15dcd5a305)
(br 104
(k 6 11 0x10129d2b12b29de33d18e7ea54122809dde24658e538c729cb3a7a57211e231cbb8c863d3d43808c195c144b87915b216381bd5aa9252c123294b1e0b1f)
(k 7 10 0x2f4f14ba6c335f2285525ea9c5799ab319a335214bcac25e422b5f23e43b8a39dd2e53c861225648c84f966c7c7c8973e521286c74d85ebc4cd31c6099a335f263d0d4e334538c13bc84f914e41536c78f890bc482b1c2d5f22d48d285aacd5985aab44ba84c51f2305522e4ad639e42d52d63a542f5e229d8263c144b85ea3e97538c759b365701)))
(br 149
(k 7 13 0x4045dbc419e1e42576345091a32163ab425d7e0978ca024051950afe1e2fd01345e249d0f24e87c0450bd59a344f55d88796a78c04f51e290b458ed51275f87ca0327668274a92d57f277884cda2f15d8cd1a25c8b366bc58f07028602a7878a74a429cbd8089731c63a9deb390bd809a2f14260a31c5098e4ba9cf509b2861ed19085e9530f3d59ac1)
(br 145
(k 7 12 0x28468a0ef1578a3a59ac5c9a21e266b54fd1aac75984059ad53f57e0a3a4c044059a28ca12a57f0909998f055c9a2f10bd5c8af68bf60e8b11941d52688d14050728de241c689ea80a5c80a8d0f608829e3070f1a5860bc60a90c048f94ba1b458e9b0c7568cd3c468b1e0e3c44858aa92e42b58e57b45fa434548a763c04f523e4048795a46ca60a90b4582ab18e15abd434c708d9c8fd82b460ebb)
(k 7 11 0x3e426d2e3b9ab098fb148281dd8305a1821e9b82b066e15ac78fb44454cd43df268828e1e90a0a9b60bd45ca12788fd68afc4267a668d15f8bb31c9aa1ac118e5d85dd25fad182863c14c5176d10d145afde307))))
(br 93
(br 131
(br 145
(k 7 14 0xc12e4f51e2d110ac925663a1aa5192167091a2f150a0442459bc69228656690b950850bc6561530912af13f43c52a54df426d722b55e20af1509eb898b8bf8687889598ae58e4d4fd10a5097e2859b0925618e84b36925789a8e2cd50bc566142f110afd68a347e85085196aa15faa4c70a13369eb3849a31d19a11a5fb45fa3344c90259afe1218e57a5431cafa4b3420c9557b45e2d5)
(br 153
(k 7 11 0x172f119278a6c3c5154da844ad7215e7ac15a21e23d60ab91493d60ad1468a31e295335f2ab0a17c850a62b9968d164850a62b9042d25fad1828c73e47c9a47ca848a8a182b45e2830f1426562a4fd05c942812a6128d1e2d58b8a93f450bc5a24261abf)
(k 7 11 0x404f9066ae65a142b9a594b16649ad57f09057d66514b55faa6c624e96f10f1415a202d5f3315c89550d2c8b9174d5720b92451b3568c15263e5461723e4bd78942cd4142325cad4f1324a1668689e257e032b8291d671b)))
(br 95
(k 7 10 0x4e93731284909a2f54349095268880d5c2e6aea18692109babb45ea153abb44abc3e4a305191661670942c0460bd44ba2ad16a9fb2307b879336883e9727b8693349c418f70f929270b3436128508f93a4c5ccb5ab2b)
(br 89
(k 7 12 0xa308a99b25649e27ed5c3d54628c8a9e266c94fdaba34808649a31513668bc64a7e87ad9c7ad3c78a545cb347899a8f28dab1706ac064266946c7105849013461e13f68bc415a5499ac73dc3e4a4246392168bc42a4953358e43c3dab2b064b1e4282891c8491a5717085648855ab1e031b)
(k 7 11 0x638f912350c84284bd91c5cc78dc0418321232fd919192a68bcf498943218db44152938d9191ab2384882af50d0f2a116e3ca128387860cb46a936236b547a4c23e3660a8450c3572465211f2355724648c9f2b7508ad30464982b74dc3dea20ab73549b46c4e97a9289721d825b831a86362141f50a7aadd2509d7ab55070f1428d93346d1e17b05608936abc5a32b))))
(br 89
(br 141
(br 102
(br 128
(br 140
(k 6 10 0x8f24c55e7e55e9a4b68e9d9ec95a428d12229d6aab8b51be0e1524896d6e638b731d0747d47530952d65a4b68e55676f912a4f512242af2428b28d42d5)
(k 7 12 0x7891f2f56b393e45e8ab4291617b3d5198ec913d22477398424c950a151627aa121e9eb555e0898b9f3435181cca32bea31708596be60e8d105389234b50547864a0a50c1d46a90f9146912e51a23ca32156a21556c52be1cc2d9de1e43c4896de210f31e5aa90f14b67a9155845aa42d9468d14645a5451a2457d0f4aa1592b7))
(k 7 11 0x121424f93c495a1e2344796e51bc523192327c92d4157242519509e2464b93e4ea1ec2f4a1a9c644d5724953d55652494952e67254e32f13e52227a1c6728c84a9be2e7ca8c5c942af0a74485cd451a488aace5194ab1d9307))
(br 130
(k 7 9 0xb915ec90c78caa416e5b48992f10c74889cb1e32648b51256288d1ed729113d496a6c978c1c538fe8f848992f15782a51b1f63b444e55a2344894aa942826d928506f4295323f474fcf64b4969bcd2a96391f4b42f672122859ead42f4a9344c942abca1907a9a8de301)
(br 144
(k 7 10 0x31cc918e43d5f5b18f2b2326482da44c978c7c8c892a3ea96484ed1f46c64489524950ac96389114f488af64c952b1231f78b444640d59ed5d0e95c3d6a4b41d4955492b47d0ac916554a3295a5a4663eb56383b96e5e9cc3b96e8b0eeaf25b2b0a30deafa3c7de301)
(k 7 11 0x489e3190a95a942315e24eca1272711e2951fa0e29178c959307096aa5096489cc3d6a2a7391398bd0de30120246592878839a2c97e9190a384c1c0ee731659c899326a28510e51aa61f015a90f10f8ca44c90ab489930716a10a4aaa4d52d67e2d6570120221592404c95788548b45e33d))))
(br 149
(k 7 10 0x4256e425aacd19a6884659b016abc42a5aa08780b556a0a92744ea469a406725b1525bb559b0f0d5808d525b07788a94953942496bc60a25a7b20254ab41530f68843e028524a4aaa592b710f465a2344b5548c578b5642123052030f12a7ab24968692147b78c1c8090178b559ac7)
(k 7 14 0x19ad53f441d164050724264a1280901b29016aced9a7e8c509b83b24849aa425370178a8c80a0e405aa11aa321a33602d5202085356028b66c1e1215780a8c50ca355e02d51aa2a516192a34dc1de223290a0ad119248891325e268c1dfaaf0af569fa17e8b6a846a6ca751c3c7e9aa3550d40642668cda189b15264c344dc0546116f128c5c9a26485ca2de3051e255b360ec7)))
(br 141
(br 81
(br 98
(br 131
(k 6 8 0x8499240498b25e2bd0aba3a3a5e909182ad2131d63cd4848bd20aa9808a97887e9e2bd24a8e8f1424d2a964c5c788c9558f123a64a5498c0696f9)
(k 7 10 0xc92f4f90f13252a63a6c285f212266a9ea1548fd3c57a63a9c669654ec8ba6d5226d7a464bd12e9b638f126c2854e2b450a6e2ea92a6bd18266be4c7a1c0448a0264848bc5190a7202974dc8552054c852e48592fd09ba9bc57a2b45363301078a969b90b25f240484a0305090a9d2280c658f1f))
(k 7 13 0x10946484a62c9a9af460c5c273056093164b1c2d495a5be45a88391e4daf48fa0e82aa58227319232648c954c1c50d924ba6d8e304b5142c941c5aa04284c966a548fc84a1887b04c9286b59d85d15d1716a15d834f41d4254e3ea909dc659a87be49f89b15250b36a621e64a0ac108f255924650750b344147525485a9bc4d2232cd7caf447d2e23ec105b8faa60a28630662bd0989a52f1f64b1d4f01))
(br 104
(k 6 10 0x1073e4609056391d3e5e293095c8494c1582a123a1ac954160eaf2424058226a631dd2b789056384e92217248cf52ef1090cd52982b0482b1d1a31df31f)
(br 98
(k 7 11 0x484f14044056a256b923e972bde2256f109928657191194a49795a430166a544fe029592b0e28ba57078eaa490952415216082429996c7602c7256465318f871838b53060220ef123efd4a94f4ac78a971f909294850712195c64a191949c059af9)
(k 7 11 0x304c70c64e51a4263a1e2a90f133b36561e34b1e3052a2cd4762eb912a6098e5c8772bd9af905cad416b1d49aa42d52a4591d49b36560c12d69620eaf8290729d9a8d8b850a3ea7908ad638c730418f1f60c844292616a935cb35f301))))
(br 142
(k 7 10 0x2fca760bd49521215745a1ebf485830d1fa3358219a90b04fd62880b04fd5f85f99a51c260ea915e242af7e8ab9dca741c7ea1ebf0bfabc8582d115a146a921280a4299242c1628fd15a839fa95485a2c7)
(k 7 11 0x63ab4314d178c9468843cee50ab61a334a32fc2a4d182a1e66d0e02c11a2fd1e2344f5938f51e266a8546078c5d73394055e1393bb4460a12ad63c1c4a880b061a14701202bf5498e21e90b04fd68863ab4869a2c123efd1a23458f07408a32b42b61a485a221e90b4602c13f4688d163c1ca365))))))))
(br 93
(br 120
(br 92
(br 145
(br 97
(k 5 7 0xa9b1cac5098e68922446572f1367e90d09f1dc8b50cd68b05)
(br 151
(k 5 8 0x131514c7a4b44a29455799627d4298cd432e130d2968497ba28cb446c72b)
(k 7 11 0x25a32c999da6295334639a2691969e8d14351b26a869a3314393d4d450966650a12ccca95cec3296395cc52a13695a54c711eb36694910d5790db19663450d43d14b19361a26943cc60a8d12b52864d3e6aa2935989454d67a1967d2cc3b93565cc44d69e4d6633d438639fb2d4f465cd43494265cc52a2849aacc2353656e6b0d1966484aa6cfd34cc60a1a4af07f4da565366a59a859a9f)))
(br 141
(k 7 11 0xcd30ca692d21ec3acc142367612aab43eb282c348284ed67254b6971712514d5acc6964b5314a9314b59af919643d424c53b2bc66a767715e9da3466942f9a1822d2af927b092be558ababe5acae9731498468f73b41411b59af86515e65a34b5a5a1e8715e50b356621e8712650c158735)
(br 149
(k 7 12 0x20c5984a91a7cd0d5613e1fdf2935fd5c3e53653471558439527b1524da7d7f331114156610e8d18e9b4183e46e36a6ca95fd8c1dc8897c38a6ccb319310f634cb5111314db2c4da850645c7d1423ec241c66a97cc5261329b038ad6228759d2c8282fc879aa0a97a4c3055238936a1a2a1220c9310d2abe6770f12655d4244488a0b3331d062af055588717c2a4fb110f638a861ec3)
(br 153
(k 7 12 0x30d051868291598919196978a99dc9465a7697c5492c16ced11061e4955587d1c48f8ca1e2a48797e9f414c34985fa7d964bc9f2b305152c350cd42d423e769511ecd12b318c841a1c98a564af912a23d9a5f89512634afc3349588db49ac64aa16326d1f498283bb3447a54254d2bf98c5c8a932659099e9192770f979458283da4c4f88b3d8c64da848c9364589b4fb2d7f0d)
(k 5 7 0x2c62547ea75a2142b1a0c937c88d2323f47f7c9574951546a55673b)))))
(br 104
(k 6 9 0x954f9aa97c8c232f910659b569632cf9083a5b552a97cec87a5626b1b26b235182351950a0c50a1f2b0a12a68b23978a11428d23691942247493eaa60ac3)
(br 101
(k 7 11 0x2665bd5791c34f92461fc91246959591b4cd23868958918da55f2c9354a591b51a664552b0d27cccd0626aa2cbc1fd929f91af44344689aa65aab39d8c94d4a2c3646af09d9a81f53f353e44ec35924d4f92cc9d6a85187143cd4f925e1c50f0d5a8a11234f9f486a1cb705943c6491886ccd0e2366551a6d7b09)
(br 95
(k 6 10 0xcd0425aa669c6321ab3125a88b352a294cd09f334e29b50c5c3054a524a184c346a8c1136d552887a744fa94d50d250ad612166951a427cc659a859b2b)
(br 102
(k 6 10 0x48c047119295284324af4a943351314abe4808a1928af2851a6a8424714693ea19a8b51aa650b263a1257a349695ec91572ba8693230913264a234d58087caf4694a9110d284b54f9389432b)
(k 7 10 0x11b1f34b095388954cc8c4692a24a4ac6d2212a91264aac9354a48a39d88d9c4389a4994ed7a0835252b9da55aaa507d235924950107354a55aaaf17a5a90109d9ab0f80cac808e323438a12f42856a5ec8d4709))))))
(br 135
(br 104
(br 137
(br 89
(k 6 7 0x149292fd15e252774ed148ca8aac83f91aafa06932d1f24b53b94a361ec9f26454a35720f6418711ed1a11ab92e9dd3b51)
(k 7 11 0x4a52d1eb4b25a7ad4425443afd3e594a2aa2a4c7442885a4cb42a5aa4653a2755e23495275721ecc91e48348cd4ef430832f4f5b392913b4909d429eb519586a879a2cd5190a91e49d2168b494f8a2cb529152a288d94a333513e27c8d558ab1ed3b493b9f43d4fe4a49d4192d515511ea7f13a94a0e5646d3e252c11f34525ac911a1ed529d3d4eea1))
(br 97
(k 6 9 0x11a428e69f1394a90510a954fcac4ad2a4cc5556754c8c4a9594e9532b3c87a8851e6b32b4644594595aa5425f2aaa29ea244952aa216ce9d13aa1ac96741646284978c72142f50f35aca765683)
(br 122
(k 6 8 0xa14a89d43a0c6aacc60c145f87ccd4aa545354368e4b4c182ccc8085fa0b45a481c4f29d2e4ab2367323)
(k 7 11 0x1f44a66691946a1023b1e76429292757a2ac9d50a0c254ee46d431d20a4a8418f94a9dc5092a5550d41c9c18d3a8281253a8343d166622c9f079a286aa563a7725e8e9aa839190559abc4e8968828b25357d9d0d9992f2fd0523b67436465152d043cb53e6920a48d0e9d9dc41945079a2ab3353babe862768741566b9))))
(br 89
(br 149
(k 6 9 0x10d2d4395116af935676b90c94d8b93550ef5172639aa406364453acd0569ea524f55cd45f22365cd44a29732d80c4c1263d90143cd52fa595552d4522643d46cf09)
(br 137
(k 7 11 0x234d512d4891b50c643b8b91d52217256a44ca1aaf5464b93093b3887f15a7713a5c9ecaa984388b93f8f66550c241ed72425ab01040cb551948a14e8849c42bc9d4254251ea27b5cd245ca362e4d51431b9a880d141dd7351979470b527551afcee52f9)
(k 6 9 0x35494a1ac917254c442e4d59dc04868a12a4334e2b9a4c248492512a38c65924ec64abc9da4d724254227709868b928c5c9558ea542457211b3b80b35f31b)))
(br 80
(br 134
(k 6 7 0x49d1d30c99a4661ae42ab159dc6417eb9a28c32e4f560be44197217a830833dae4f218d462e57f09)
(br 124
(k 6 10 0x8d9359496a0cb552d612ad093a5689d153af517e0ee41b049d2e92b0c1424e29fa2860a13137a8c32652a17e89d343fa656ab9)
(k 7 12 0x89987292322fd490ef13848ab227458089d077899874d49422ca6499867111649b0572305093d494a36c35e90146c59e129187f109239ec7789a36b94fcd427cc3a88515524c94527d82b92b2a2c6e020b93d66a2e5523d57b4546e1205aa4d52b9335092a2545523057b130a8a8a5f54b0e532b)))
(br 92
(br 134
(k 6 9 0x932bd090f9356764cd2b1096a8b57cced261e55e1f3331f32b7ad44308e24a4f2235051e55e1b4797a88325e8d25279414eec1)
(br 62
(k 6 8 0x468f25fa2c469dc8491929309b88a4c26a244e029f11a4250117e3cc453e17e6911a7754cac808ee1c526c7)
(br 161
(k 7 12 0x49871194931dcf54fb044f923190ee25b134fc04828c17a86acec4acb43552af5808c113e97d452d20a1eb513ca5a59356232b1ea4d53b8c8f58084ea54cd12a66ad43da567988b1c6382396b3b3b89dc64a89831d18335498c7043ad526993541950ec1968d55146acb4476a296a8ab58885156b111833513ba8c744889b60cb5eaf9)
(k 6 8 0x123149404ee4053f132a280a46c710949cf59687acd626f909eb055122701968c126a9cc047cd45eb2b))))
(br 86
(k 7 10 0x63828d6a71548c748c243c98e1535142657111525e81e5867ad0d8f012261c4f54446aa3644cb291aa9392751b1aa56586898918e92b475eb51a187a9c61af913618d5e49843a268d3b88d30e562ab290c3949e57a26a2adeb431138da53557c8bd48c5e9ea4f0933f8bd418f92fcac4a4f993a3a526127a98ca2a3a7a887849de1ac1)
(k 6 8 0x3e5829d192c710560c348086abd582405520faa92229521266c065619a95404f57c8f92a4c91360cb498487d498f97ab061abf))))))
(br 132
(br 95
(br 149
(k 7 11 0xa12e516598969426340952370b92866a54d2c514b9a58a92ab2943454d142a68ab9b19fc5c8b93ea6218d4209d6498256b2c49ce22a62665a86aa4d65b330b9468b928481142b33f90d938ad1c486a94692e552b5)
(br 153
(k 6 9 0xc111eb92842e542a908d5c9421725093d3e2b449996b90c6a10735a839b2dab19408b91558aa8553171ea5087f22c9f658f528440b2eaa54549102cb286330d)
(k 7 10 0x45c4e8a15aa2c0d5af8a1a5a7c35696b39a840a0c969fe2e050a7cb398d2df31316aa287f58daa514d54b4a293e0993fd24816ad8e2e1664fcc46ac044fb2c5993ef51021829b2e4caa19a945145658cb284b9a8953630cb16b4932c9e1b23)))
(br 145
(br 80
(k 6 11 0x516569a94909f351fc54d1454ad61b2f166257452d55313166cd22e5486519c329225759a8c9395259632274a29f4cd26c8da7c40b0e6abd)
(br 92
(k 7 12 0x5aa7c6489f5a91ab30cb4f84f9aa918ba56791662628d21c79166af32e6a2d51132e5632e1b2f26aa288f26c4da3457a0daa525354f87754945545350d5418651c51b4b59c4c409310b57aa3d3e638b50ca7aa3566cd)
(k 7 12 0x915e8a93351a1c47a84299c6b8091138a64a4a1a52d4980aa56a2f51926b0126af543592b3038a1c7f12f21d66915a84d6369f13ebd02d49d3acbe9b0d64b2c5e9561ab3b0a90ef0d60d24f5468b307f898875998e91226808871a6922275588aa56aad)))
(br 100
(k 7 9 0x43499b1c998f989a8480a564ad064649aa8495c0696b31ea2cd6a21a50cce5e2bf2b4cd9a27cb31eaf98988d28424ca19aa7c408e298942f9071669f295887142cd9aace96b9151958f99d8bd3e6be24f0d0778690d5e9f33326693cad060854f9031709f2cd7227e373513550917143358daf45cbe696cb)
(br 140
(k 7 10 0x354a91430d31c48942bd09a9355a8b56ad2e26b31aa08797c34a5acc8ba456a4344d922bd50b2c6382d50e66cd6360ef0d31c8ba6aab52c8726acd9992f14252d3e11a1956b4b59cd49a84f9944f91a675a8772ac836ac5e26b9)
(br 150
(k 7 10 0x52d67010b35a982f50ee419332be66cac54c4d1e31d1719af99889a9fb4b29713598cd13e54c4d56b90b97c8f92aa5c9eb35998a29115c9e459a665ab365645cb316ebd2a459aaa2f4b38089f7acd626a1)
(k 7 9 0xbd3e45e9f2f508344c817c91b354899466b54ab444cee65844cee44c8765be662b90b74e8cb8d8712a572a11fa3e6264e5312724ee62f98d85c9fc5caa6561c481065a1e36911ab012842859a43ae66ab3))))))
(br 126
(br 104
(br 95
(k 5 6 0x26259865a74d53ec4c4a8fa4155249848e627d08d98a7596b9)
(k 7 11 0x10e10ed5898b35cd2c61a2646c59d2d730516623cb39d8b34291329e25662898959dae4ee09d4389cd9d314f966b965c8c658d2215324b4cb5c91d23aaf2cb13095a5ae44c92a44c43d2d3ad531e322274946457ae60a8323a578b31063ea762622a2764a49646870fa1f47720d3b1341572c92464c60a48c91c15861ad312e446a5a2349da49f62641482ae48bc4d264d50512d415193e89135a555eab))
(br 124
(k 7 12 0xcb1664c4b3a5ae46595a24caf32c8f1966acc432e96b35ca0c2459a23719899962362631ba5a455a2668325f2d12da191d4d52d598cb20e634b5cad4496364659644ccd13b2510248ad572c909515ecd5caaca5996bf)
(br 139
(k 6 9 0x324a5a4617e66c8e52b917e2bd132fccb648932aeaf17e7d2461dc828814ab2e96b32ae44e5a8f5cc6465a3211b64acc16ab39dae45c8b95a992cba597e3349ac4c5c93d8d89aae5196acee4701)
(k 7 11 0x8099ac931c3267640496a5e4ee9641662b914b5cb2626b315a5f81571b30e0a30cd591ca42fd0549846c14b52fd97315c8b318e46d0544ccd59ae59202ce96b95a97e2e59313252354af2f5322fd521f463c759255c5990eaf13ecb5cc8e0335))))
(br 138
(br 140
(k 7 11 0x2e45997281252a1089c6cbf32d921c43e966579969114b8d997315c85cccc5c9664fc4c618afc4d3f1b50cd42867625ea12e450afe662ae370d06aced5e063a0e9e98ccd1b1062acbf4596663ced7218e8346d861ab6711b35696b326a5195f48a7e26d1)
(br 100
(br 104
(k 6 9 0x1318d84a9971d94a4441abc5598e4cd465fa96f51224c94323d2a296cb4eae48d96725f6957e5313)
(k 7 13 0x5259a65a550d3d445c66b1caf871a5acea2b90bf32d2a86863966917a88b98e59d45724ac489ea5c9172cd9a8d0cd95a1b2f155958852a442ace931d50ca411b3346c55d63948995c8cb8dcad2a0fe5acac32e6b1b4f88db2d7a257630669c696b914b9ac6d6626d2d12a66c6c3353652d2d4abd44a99ab963a1b31))
(br 104
(k 7 11 0x2a48f46c1971d3d4c35188332e5e89ca4355723d546253270f2b7186a94a8a4cac9f89aaca4a522ad5220ccb9384ad0729524a4956a96183e8c132e627f0a2a7cad98c9ca4aa5722e549166419572989c1416699274a90f2a495f949527d8984ed2427e4e9910a4eca5ea3d43ca4c414ea444f29f0e21b65a9d2a572bf)
(br 96
(k 6 11 0x26a9f2a49489f2a572a126294820e52bd226a9568812a498c5c284cb98cd573052c62e6660e3312e5021eb49031a2f315253599ae53e8685ca845cc4552bf)
(br 92
(k 7 11 0x24c83152284e2b3038cd566cb03fad4498c6a10f236a6a4ab2e568bafc275423c9522a4798b9170be419662cce254cad6b11113b09174888da26599873523717508599392652b2b31c5fc5e620fe54a544fb34a5952b519aab0b54a952bf1531788cb450816a6750cac1a6573913aad24e44d4b9ab2e621491536d99c5cb18911e5365496593cae2305)
(k 6 7 0xbf0b55697ea910599966a10bf2b4f528667170f55a84aad57e2b4bf548669529d0c382ca48e93e61aad432b))))))
(br 141
(br 102
(k 7 10 0x1172d44656af9232a124a55e0257e562be8526296c05197c8710e29eac29897a9513e3da866ac92be558b54154214226d5f2341431e46599372d8b894a3298aac91a0a64a3259abc48e6211e9f8ca866a3242acee57c64244c76496a55cb5f2b9)
(k 7 10 0x854db247ca02ad15628c96a559282882cb586d112632459ad45a8671a5932d4a93951480cb60ab909aae62e869a245d3529689b44a5be486a6b23508a5a26b90c351a26d15590d142f90fa44ca350cd592434a122e45d0d468bd43586ad2724e55230c9f9aa2e86ae45797261b460ac1))
(k 6 11 0x64cacbd3e4c706ac450112ac9958693d5f2bf226165284b588d2c445315acb4889394460a9f958b51115a9a44b4aaf52bdf220c34c8d8eb9)))))))
(br 101
(br 120
(br 87
(br 145
(k 7 11 0x142c1105aba8ab931484b2480901609722e501649e464972fd172649294686a96b4b8c851c24c35166ab313e4243ec9d930d139a2a3225505514a28faa31019a86acb535b3a464e25427d7264c15fad1)
(br 141
(k 7 9 0xb93250918aa31424dd8ac30c9a988d3567661acc24ac99da725553b1469f122d52b2c39ab4446aa6618a34f95327c9da347d13e46d65930d28e24462b2676095aacb4235933518b3918737ac8631924e5355a86346522b31926898a84a8e96f9)
(k 6 9 0x81255631168328c649191dc8b1fb634188cad4c532546f908cac693a448aa3293ac695418c946425491324d27cbf546d1192324de1f246bf4c5b19351554056a405aa68c646492a48b1696b3)))
(br 81
(br 97
(k 6 9 0x2847d2d4c54349aa321e58a1019a99c9f93af4b3880cd48593b442465f9d45086f62a457a245a210d388fad13153f3318a869f20e33126a7d0e30d3144f4f94d52280a857a4141f53e48cd5a31b)
(k 7 10 0x4a90ab389f2366ad109f9a84e97c41a5267a9af4255927c8754048ccbc274474891b809a48dbe43a8c5278f90eb2331b257a9b09f869f2648438d2b33e56a20250a1c4f9f45090127cfb2714248c646493580a6d7a3244a4ce37a446496621c914fcd464c3464a660f27527cc98dbe58b09))
(br 141
(k 7 12 0x4c5733509b30d4224c7f5caf44f95627d72d14349a8a15e891ae61a8712326d7a136ab2dd92256691279a927434fe9f5ca544d4acc357305061a7e6a2e5f226b0907f4fae6960da7e8b93fa7e7a21ac307f4fae60ac100cf5584ace6a26a931194c52233acdf2187352f45c98664c367a1cc9ca7a7eae52a11659ae60ab5)
(br 147
(k 7 12 0x32450891098a550d9cae53abd0c94cd3a2ad22d104aa75722f45ca556a5f9572b17a26282ccc86c8d722e291a56b960a7c554955a82fe669d6485fa75a2730831950d122a15e93912a1fe0a1fd7f2b5c8bd29c9f142c3256508654d49aa0b2b434c54fae582142c30e24a9429112261cac618ea41c356a8b)
(k 7 10 0x13ec10c55e8b52fe1b090d110e9f6081f66a9f2468894298af49893192b4491a5e4ad7e82c353ab909f6085098ac1048a850eb58485e982a121a31542b56181e51a7e98a9f21a256bfb59fab50a19aa1a4d45fcac4ad7f0db59357e8c3234950fd4d586bf68a75728b)))))
(br 126
(br 87
(k 7 13 0xc118280b24809015c8a9a045ca369164acc6284aa0b39232915c8b3139236761375327ca384a2681648c948e02455831715628d135a913648c948982f908912d1ae26912269d1339ca4e955593315a4ea8c42a4f1364841957334660ad1)
(br 81
(k 7 11 0x2ba0696b35a97b0120244a124262e2d57ac10914f8c55e845d358da4566c91928c8c5304c9245562d462b263616a811315a8aaa6aad315931b122aba5be41562757e7d8989c9f2ab06fa997a5982a88b5355c6426a9dc6d66c9488ab48c8c9195f87d27d57331313ca327cc6d86d1)
(k 7 10 0x21d5a5c8872e49164a0335202bd2120b39ec2637170850955c84988759ab6622ac8b232b34c5234b8dbe4a99a27c9154f898a134b0b95fa0b15459092f482c5c55a0ad10b52ae96f98d8892b4c94250126280ae44056a64af42e60a26aab808bfa4b464ec1)))
(br 96
(br 141
(br 130
(k 5 9 0x153324618a31fd1ad11120fe9f2f55a5c98a2b430ebe2aea72786ce43fa2e5e893d15a301)
(k 7 12 0x86cf48ba1a68a8c6883c98c6b26a874f89b344f926a7c8939ba469f3f93525af926e406473d087498d14d6474b458f91275e9a32351a842bd3e689f22730d9e8689f27f898f926a62c5c96a7d46ab1024e61a5e8a331484a02bd14628d8af9a58a5be626b513151a1a4340c70957931425462be27354f84266a9f091938a9d7d36a35e9251473523a928aaab4a19ad2c1424f9ac4df2c9))
(br 138
(k 7 10 0x5ca63351555fc340b982c9c828b9939fe562ac9bab493913a590599ae66a4ce1a9f14b51894a0a9ba84b512943546c993af4578a3a592d15e5197e50d2d059a889cdc1fe2651aac2e63a4fafc568ad5cc164ed1)
(k 7 11 0x10d3e48b2bc5f8bd64a8c91845d027348d460a14f9f3132468b8c92aca13189f89a8e9644c649f442a850d10d28e7239d56673515e518f9a584fabca355828e96f95ab145552d2fcc90fe2bd565ca866a324a49932f09f64a8c4fa9222c9faaafe1a1fc3fad454d0d51b257b27)))
(br 90
(br 147
(k 5 7 0xad3245f883518a9a8d924f17f2b0e25f9065c9428b1064c5923d52222651d4e021113fcad42bd)
(br 141
(k 6 10 0x599358c8c39bcf49a97a7cc4c14643d546ac4e6a0b719c7f48d4d355e8b7116c58b8b94c4a115a50adc3b91650b15f34b)
(k 7 11 0x12b12f4992277087a5895d2e26f921a50af41f286adcc53990d314a1438c56197e8b0739a87362839d4d0d8c87f315399181ce32811421cd930d2f4f99982a6738ca0454e3262a6ab32f48998af9a5a8ca5a462b48ea8435647019a9137ca1a14240922b38c90d3e56e14b48acd0d3e58aaf)))
(k 7 11 0x21ab90f94889f44d721f28962aac80959112429014749f45c5d0d3e58aa108da154252d1b4886b2b50128489a044886d215431b4f846d22c511b9a936272912368562a7c28d36818b893a2aa1868f526a24536751ea8508550b15f2c9)))))
(br 97
(br 141
(br 102
(k 7 11 0x1e228d42bd17a63cac57956f9033a863208b5096abd80838cc501465e20a95a85719d430116a4893933bc656067488678793743c1c61e6784a844488c99d590cf0950bc66a214226918ca02b51228cbc5f2b309ba1ea119e0222d2d78827d430915e19d59508af59bc66a152ab10157ad45195657bc5f2c5)
(br 130
(k 7 11 0x31ca116a1458f9668ca458eb91454e6560b593ae451656a963c044b42cd1a850918cc541f6ae2ae3e96aa58ed10af4ac8fb1c318debd56886abc638f2bd12d63a1ab99c8bd1524e4a963cae0221e2155ab1855c7ce32968b04564accb5520a9acb1421ea922eb2b99a90127a9ca562849c9e66ac526a4e916b95e854b145eae61a287290bdaa8bd26eafaccd495cb5a2f1)
(br 137
(k 6 10 0x13526b2d5992b548a17cad45490f5e8bd7c92d68a8c10f5694262c2454c666a25aab2a70f6884d6a6142a9a3c3c84cddf2af)
(br 81
(k 7 11 0xbd02f6730f425199a8c1868556730f7cab4153099aa1a7c90129c710ab43d2d548715ecd48793f0d0ea4fa1ef978b143f632969421fb19284224a6af558fd26a4b53909523485a9cd4a614f3517b39a1d661e4a45ece448cd423c71528ab6290f4284e97ca717a719ad65e2d1)
(k 7 11 0x142af26a7ca6e4d450be61ec11352f450a1aa95989baa58a3e433a722f53e48a6e2f61f355cbc44b55687901156d157887ae48792d4e4a955b458e950c5286123f5521194e61eb9404548a96293523ea9435724d567095a887cac4a64687cd50d6092315f0d17a57a461434707159d5d5987cd410f62cd55215ec55e9e5e33d)))))
(br 149
(br 99
(k 7 11 0x2d51516a3451a4e43daa4f30f1a22237b58d72f109387954c44939530122a2367254b461e950468e3395c9a2565450adaace58258d2d20268d155230498a224c582b90ab54b462a2cc49d4a0d68524d52d111e223273892d1163cd251a17a9111e2c9e53626c5a91a3c9ed52b978c1420b2726c59aa60212d4892d44acde2cd)
(br 135
(br 69
(k 7 10 0x344b91aa525a2535595255134572bf1a21d4854d95928b055989d31462c4438af46898a855faa4354715c98a1e3050ca4a90938a1c97a0a67598286027cc9c7ca0288aa480a925c842aa438a868af10715085c9573899d53095fad42aca123451542a9078d660a836889c91a415525f5c91110ea1139828b93c8b943bd536c1)
(k 7 12 0x5997ab91355eb44a88c5848b30c542afec6a92025689f5c89f5096617278a7d8a1115684a61301508a15c9ecab54ad4354f14f9264182ca7ca95c95a5083c9e2591f4a15388a90af5083235a24f952a155b044f9523d4f91e2bd2a54e2a5660d52cc0493bc5294d509212a95089f2ad8acd))
(k 7 10 0x5b5315cc14454338e2a95fc245098a4257ecd0ab4de0a66854c15a2414cd62838a74b52a41c5525a93c9a98a5a889222b55499d7ef11554dd7e41582153052ac7ca0288ad4405095090126f1154afd9a20c5a8b535b142f51126a8f82ae44446d4e85249a38a1442d15523e4bd5242169b115aafde327)))
(br 153
(br 77
(k 7 10 0x2fc0e2a95e8913558a17ebd142889055e9c572f11521e2bf5e9f2cd26e91a0a78850af4a98790f22af11e5055cb04142a93e59a0f97ac3d8221a7c97ac578a8c415824248785f4560ac15691912a3cc3c13ce2f122a3048f21e7178c1572c7)
(br 85
(k 7 11 0x56972628af335430908562942f11423b8f1628f15faa484894c15822e4a32fde30d18a3d4a12be264a8ad21e285e2c55189f43d9af926a54905419134162a1dc27506af7e845946a178b4426b05608f522a9512a548ee11ac141c15a2c7)
(br 69
(k 7 11 0x314b90f19e88698a68bc60a3159b372127887e87978ae4849e2c50a3415e2d1adc8c0f19ad0d7214359688b562c3c8a99a2f4c718e950bd7898263c15720cf0f31c4ebf4f11fa950a1295823f55f0568a0c8493566972314b92845cc342e53a508b94faf5e20a10715eae53af16887ea1256de29f222444428719abc5095ec3d52bf)
(k 5 9 0x2f44a99af95a8932e4d12fd530f17ea31f26294220da2af10f5490f2a5721a30543d5ac7))))
(br 137
(k 6 9 0x2b5015e9f27b2ac5e9f26893e2465fc255a42454d7e7b808d155a8c2b4809f2a13455e4d8b31a2af1527c8a168a8d570f)
(br 85
(k 6 12 0xc534484a8c4050918af14fa1a3f5a32719a42457a127ac04f11725faa4549e21426766ace6a3c61a28b0568c3c2a49c952fd68857b4546304465fa7889154b460a12254acd9ac7)
(br 77
(k 5 8 0xbd17af10f110d7ab05170f1726084aa0ab97e87928e12668b308b2627982ae5e2c7)
(k 7 12 0xb51a2c13347e8d178abc869a2345fa2a450af50d8484f89127d7ac5167ab89f93b45e2a318a153015f8c5578d1315e21a2af7e84061278a850d0cd3f602202f162972bd1728086b20de2d1939355250d1725e8f186882b05a2831095a85fc255278ace1e20c20e0a4aae48292a3c59ab3638fd26a57c2462909202f150a1a1fb011e2b91e2c55e8a92bc48946284bd82bc5a32720a295e2414955cb1eb68b)))))))
(br 89
(br 141
(br 102
(br 124
(k 7 12 0x910bd48912b50713393e2ac5599c772f4b2a1522f1038a8d7a244c744c950a331eca9a9c50ac910f4b556584354fd3bcc56a4c5922d52d0ee5855f3578ae455840d44224ee42cc56a19c57a7c19e529cc3de2c513e4ee1e2f4af6487ead45352aaa9a45aaf523191394b61e11a96916b921e63aa49121556214af13940b14277393baa5195a85450b1d10b31095a695142cb59301)
(br 154
(br 100
(k 6 13 0x131212255e21e33b276c79283e89a4a8e35707d134559c5226728c38b1e62850f64f93151af44f91a4489f102789ed72af0922e4da4288727c2a70f319527b338572042b9ed46a1)
(k 7 9 0x918caa44b556122c72bd1a18e772bd6ab921e6a86798844cf6671593d83d99dab0f11333a7e322146710a9f0e242c3e12a10850f66aabc449423d878952243dae41ee1ea1338ab07355914509ec28652286321dd728d488a126c5c9cc5cabd3ef1))
(br 139
(k 7 11 0x12d142918b796cc42e56a2d4a350c24578bd4a522555422553b214af146a1a88bd11d38a1662c912d6289112a5ea8e6209564a8c11b3bb6a44fd92bc411a7326de21cc9b64891a346aa724e50ab513940aae48bc434b267611a54cecab9469b50851a6d7a1931d1429f0a142a345a9e250b555f01)
(k 7 12 0x4e42ac699da4632a909143d1a4a5394c56ab91565ac04246620958ccecd224a4acc501428b957b248087ea33015a84893b33947195088ccf448ca43393e2d5233108c9c56b39788fd092a44853894207b98a72b722a9cc652a1bc5723d36a32bd92bd1564a44dc05095082f4e2917896a3c42e56a78b144050950aa4ce16b01098a02854db258f2b))))
(br 120
(br 132
(k 6 12 0xbd3149d8e657ad418a6a9525ac65310715ad566a4346498b3518aa9ac94713e2d5930d137489922bd3e87cd67a870916282a4d242b15923149108d62b254e31498c5e02a3)
(k 7 14 0x15351c0440495a999c40525256a691192488869a30f18a9118ac9ac94612264cd50d9e862a444f5227eb264a808d510fa99aa43df267069a98877ca452aaf09f4046897a9118a4a8955e9174d4f942b2547310c927e1a11a9108d57b25315666a495350a962d6498ad5f222e1ee6a4b48ccd464c95f33b26a95cc44369e4347ed4e773d11e7e8672455257d652a4f52d4e60ab9))
(br 99
(k 6 9 0x5ac041ed6ab9034ce5152a480a62854db2468869214254d24053142a6c92a02af64a8c4049cd3d7305)
(br 90
(k 7 12 0x119a5be5012949492a2a50182ae47cc748088ca76f9a8c4c5ca628c82450a54a3b1780825a98a6a875cd2c9a8bd98c4df2fd10a549352f53917a9ba14a94893952d5e10a71404e64645466b3726b0f0b97c8ad22444a9c328ceb91c4a19ad2d0e324a92844349daa4d242942710738bc054625652e6b6508a90b653566a4c462a14a97ccee2709)
(k 7 10 0x244b940410a54cd61f1328c89a842166e808a5ab253973354390151854e1e27e6f3589b245c9a220222a914055eb909151b451a344914055610f0944c2031d20309428812148742489a457aa31728c9f24f6124d4f9488a38090526f1368abd92fd)))))
(br 135
(br 149
(br 102
(k 7 9 0x173011454097255cb426e2278a748896e428e24e51114280a14aa8a19a9c50309046a6cee10978a028891194d8cf6c71523145ccd5e21531118e55c0443ac6f182850cd427de2c5109509ec3d93e7caad0267)
(k 7 12 0x3541c5163393ab90c52a9026a97f0909d48878a1e127a88744d725584b5512a603130d53c50f0918af50e26295244caa44d6382ae4ce0f14a47182a76b907106938a050f0911a2e50162bd516b50d17a8b93c45c992f54a96326c428c99cbd60ac7))
(br 137
(k 7 12 0xf9292215f2b5292205f2cd02a4cd40d4d4617250b34b50b95ad442e4cd9ac2468a748e9375d57b11a54d9e6a92abe967b13a102c9454a913591d2d5e15ec9284275431907121543093e4425294b5030166a6c404f95a99a0f5a894a48ad4424f9a5b34ceab)
(k 7 11 0x4d4c53f484972435926894966c7419a819ab542a6222e4d53d602235051728ebf5a214335314d5434388b94685ca1ab554d26121a499234872bc5253d469ab3b1470978a2ca9a3a7aa12354bf9d94904250af19aa927366aac808c9638a4a8e12314b921a46cec51c25e2424848af425e335142649461430938d259a9b)))
(br 99
(k 7 12 0x64a6c4aa0ab9105688c94da76af0af808852bd92cd15e22d01628af648354c9a5cc464ced2a1366913948a360a122408afa993b3489146ce457936215570113621556c966bc40ea9b648811e25ca2c64a6cab66c24335525c9a23d4b9334bda969b1372d648c90b1aa56a2a48d26d92cd848a5842b24d54dcc4259369dae446896b253626c3d91b635cc1458ce22ad8a468b1a227b234d54db35e32b)
(br 87
(br 145
(k 7 12 0x6ab34325469b11a3559a8b08999a4585ac653535d4d0226d3a26d7210280a34b56ad2c8ca1226d924888d276d5277358088b68bf43351a6a94526aa4a8acd58d3643445a3455e02d59d8808a9649a49f3546698a648cd314a9202c9429016a98c62a323560219c9f10a6ac0692a50d59d8c5a2b4696f1)
(k 6 9 0x4e9726ac643245a9f281354d632450aaa80ad43d88d2d532569016ac666a0d655502206033513e6ac5e5b09))
(br 137
(k 5 7 0x284f5649350f7535a8a395ab54ec248493a2757afd)
(k 7 13 0x752b4c92a4a7406761530128440536c96687ab24a10e253a02aa89a52ad454d142856a9da5c2480992688c93450a4257afd122809920f93252aa4a032d66891325018490110184b25362f4d132440692629a222d7a2028d9da94255014094228632524852851224a8ca03170679ca03493485e99c1a4574acb5927cb348c9422859a2ca9ac657a2458a29d922f4a509ab526ac580c2696f1))))))
(br 85
(br 141
(br 104
(k 7 14 0xb944c49a8c14e936487141449a8d4a255055cbc4538ee1aa775c850c9ca551891095a3526b98291512252a852d1424fa8e26c10a39390520a6a9ad2624c49a8d0552b1c48c8ed0cee23b5b404d6474f93c49c952474a1c9ca97e9e3594a82b7354889127e8a5f14b0104ecd4be49cc13f68a891e292a845086493e5f44b144f9f295518a29832928a7b080ab2c193a8a9f8287c9dc489fb531f29aa7e26af)
(br 92
(br 102
(k 7 12 0x12b13531be47c9cc3c52d18e864b626234989e296aae9f45c8ea023c61ef9398b54cc29a6a405f33b459dc0a72744d3e2a54344e5648e2e06d29a4e9f13f1726620a6393cad16a123a234ee458a13047ebc53e2043153ec12844fbc4a2ada35647018b93547ca6a028eb15f2af)
(k 7 12 0x9142484c5cf94049a8753167a1c6b24a84989f38d660af10a952c954149aa1aa591f4aa0a73153133b90d226f91523e4ff2b27a82c5c19d2a82a2d26b510d9c90d39896cad52788771429f203171172ba58a922c8695221a5f45a3450a7e0a26aa12a4f989b040eec1469133da3a245aa4148c9e23b9367905384c4d3e4044dd833d1e2952024e52d78c162e304273053d8778793e64bc61a1fa78a55f2af))
(br 98
(br 102
(k 7 11 0x101272878f64263a63857916a114309212c114240bc53f351424eca32bd824e49f7882a5473b27291946af80c5c426ae9394344cce63cac10238bc46331c78a2c80a72304469c4999d9ccee44d0143c9cbc427ce737428a92728111a9bb055ef9)
(k 7 11 0x3e452bc4809f21019d9aaa50a30e73d38c25e2a921a7cad44762e7c838a2c739ea0a3e62614b17434f951b0420260d2d054d90112651a0ac110560a02a952b1c6084fc248e89c97d8e4fb048793e64bc66a42451c0464a12f18b909212c121e4f992f18689509527d12608f15088964a8c4dd354fc4df2af))
(k 6 9 0xf922e7cb042862e215f2cd13914a48c9d2626d0a66b1c2149f0e2809dc4a9f2915a90528c39a0a51c341fd369f22628546f96087ca447720a51a158ead))))
(br 137
(br 81
(k 6 9 0x334c515e425ea9f2022a49f14227d8b4b84c5c7a8af7e92718a56d2e1219af51ea42ab44295e305eac52861ef915e24e9ad4cf97a93e43c87c749f8a9012b4414fa35a443e49f93abdfad1)
(br 87
(k 7 10 0x84d2c87992469ab3315384b14284c5849154241ae12c5a5a7c52c99b34a10a1a5ae44cd3ec584c5c6489f628a12e4c5848c57e83eae4a13161ef913e5484fa0c92a6a77a59531429f8a8c50ee4544faa4fa62ccdfad1)
(br 63
(k 7 10 0x3049ab341435327e024450995aa47e885101a5bd59af9027e2b4b60b44668a18485ca5701548c117262ad45c98a21262a05eacd7c8448a13d696c168c3c7c9a20889dd3e42511549097cae56a2a46ab44142b9a4a2242527455ea9f12b62aaa7e89abd61ef96085098a1dcf55ca7c88942a90773d572214f562be59b33)
(k 5 9 0xb9314524a1292f5689f210af54fb042455a2a2595c8f562ad4285354f95224e9abd5f2cd))))
(br 99
(k 6 10 0x808d5889317eab420d5ed113657b14404a4c464e8e857c048eb45fa1a271325e2950a513e8eabda22144a912af62a8c54a622144a98aaf93c142a488a658acd)
(br 102
(k 6 10 0x6a98aaf19284a1ea1172212c5428849e32743d42304409820e4c978ae55e30493b244086323d8250c25ea9f0ff2b17262942214f5284fe28546324788ce80a34629092aefd5ca7c80b555f17)
(br 120
(k 6 10 0x49cd109f39916c5038b06961428b07d878a193a7c608e6458e28d829273252ab914a285a2a308d1fa9f8292a29651914d51fa9f13ec96294512d4d4919383ec168a9f355a2af)
(k 7 11 0x10525462a52a8b25114042e4af1059cbd66a26cb9548a91724197e53c9e1a2fd0528c245422fd0517e82a2c378aea37ac9c4194682abda2c10ad2e4a14f8b93155e3155211a3053ead0852bd3e54b154617239a2c39a7c4289b50aa57f09212305724055e0954155eb95493b18a5f9470920a2129f3558aaf8b893952b923a2564e82abda2fd))))))
(br 81
(br 141
(br 104
(k 7 11 0xbd30482a1e6297a3159212393a3505152c963889c3c3e64e8aa844064f056089f2dc47af5e29118228a96a769caa41c52d34b051a13ec123e9dadca993ebd78a949da3aa2a5a9a87cd151d9c8948f3458294222442ab44d54e2158a35bf59254c64be448e729aa7c48992244c97ccede2af)
(br 98
(br 124
(k 6 11 0xc12853119b010af4059b19109545fac9092a734b3a8af182cd4f89dabc2550b3114f0964bc4304a14598e78a8a8e878942a7849290af60cd6262bc4e51b013c59b0f)
(br 134
(k 5 7 0x21e509930920ac10a52729ec261e2953e2bc54c2592f1)
(k 7 11 0xc1254a9273051828d142648a524e910f2af29a9b15e4c536c978af42859a0af63a34b5152a1848a108d57b1c57a7d8242592122879930902ba44af21cf264af466a12425929f78cd49488d2d6725489cc142a59b2380813f3546c8e1214b5e89b54c25920ea64a54a9262bd1221d4aca44c94a8c95e952692129a8ac9d4c94aa3466a1257a7de317)))
(br 86
(k 7 11 0x284434a8d5519409428091713e7cd45017eb244995e246a5953098b909202af4fad454e7284853abe2e43457cd53e4148f926c9136a15481c67280c144d9154d612a115e103534db257a1250ab354e513aa93549696c92aa4dc3df2c110f4684888d57b060a262692f498a144088d2258280abd92c7)
(k 6 10 0x324325362849891ec966af4669e2828a9284c11e250af4b524ac9a58a12f464a36471719a3363219b294e61ef9))))
(k 7 10 0x19280af480992f9094a62bd64827696bd609a3151362b506192bd27d175f89f2a6bd3e64e2fc80ad42d54e32542324b556d4c4f97a7ca7697090c12d4c95688caf4c96884fb25170c56497ef918a5fa4ebd478c1324bd1925fbe464b453afd0b532450aa484a0242542bd066a057e56942f9344f62044ea5230450c26a6bd182508cd3050218acd94be5370f))
(br 87
(k 7 12 0x119324c10c5276322a47a98b173e5921028095b3510136923190812e53e0f6b9549f2a10a1315723147c98ab948b26970909d8c8a1ae4c564bf44644dd3ec99a8a1325f31b11b64901608cd3042fb25021428cb35155c864942ad3149d2e5520f531612911927ab0496a5252e6b015e8284c540a146299250aa440b35f30f)
(k 6 8 0xbf05ea85724ad7e202bd2127ca022f49f50ae61ecd09f3e66e8297e17a7ca8636172a109350aa494929568669949d50af4568655c98a2e49f7a97b1eabd2369f50be61ec1))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [103] [105, 107] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
