import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H3.R1.H1`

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

def rootR115 : Nat := 0x2000000000000000000000001080100000000000000000000000000
def rootB115 : Nat := 0x7f440000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([104, 120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 118
(br 101
(br 117
(k 9 15 0x11913e678ad9797f2b47c4f9725d51b292a0c555a598bf1725ea7c47d2f43931afab443931af97ac951894dd525233151255c97b1b4888ed15256089f192509314faf424b474facda7130ca568b92b63224a9f146cf12556cbe4627a4852db2a142cd3213e8d16699609724743ea872f56d1626085a28859c89f51b049a84298d461a7392669ccd53ebd0bf28eaaa2a4a1d49f17e9d28e6ab903cb1cc10c6a3272d3a2a4aad11a234a34866a504a0a776528669d142f6424ed47354288d34e4ab38fc044e869a7c24a994ec7d6612751a644d53b8c9329d5f827da68da1427d0a790d342922f926249e2a27e8a9914e46d2724e8fb4d3e10a9ac9c1f53e48c7d47395e89913e790f289a5c4fa269117aa305fc9d1b9a83fc4c89c9d4b92a757246c518a39dc9c28e4e8dd7c69a629295f51e36464d39183ca262e5474793a7c44c3f93ea38d8994653a50c4653ea33c84ed473969c7d5b0d04ccbd5a265274a97e26b2f48453926954963626d27064cbd5ad38a85ca4c5cc8c398c663d0c90acc4853d4f89ea7d5a59b4e3e2cc4eae46389343a7aad053b0d3abf8cbfc05fc9542756084c95451a1d5a13b250eb0d5c9292527f8b928e5f25434948b39694586d7d1a2fc4cd7a9f186a72cc3257e9793b8f89127cc98da8e6a226b31464fae425d4997ab44053a4fafe3307)
(br 127
(k 8 13 0x24b151158fa0e4665e0ff1589a431b08ccd525598bd122ad2ce2af72261544f9a4b98292f286a8a2b1313e56973053f84ad567315a36a2c979434ae0a7f939390a73f8a7a2cac24e8a17243a5282a4cfead7bb044884c6168f97cf926a9ca62c14f8914e5153e41f626c15589b9f2326629928447542475014c9a49292521444a5662143137ca456e10a454f260d142f93b4dd531f62a609fc3da455a2267b9233594256a2cab923a2a1427e429d09a9f64244dee9159b4c4ee2a989194048a9f31f50c85cc5324c420b1fa59ee9b11fa5a0a9f5c8bf25705132469153eb04122d3988d38aa555610a82882cadee99598831f260d0c4f9172322a27e4685b4c7bacd5ac7)
(br 137
(k 9 15 0x5694e4f97e8b24a49e2a7f07f5697e59bdc27d2745824d7f2b11f43ab5ee1313aa84939649f40411f82d64f2131afd2d1f949f2ad15a455567d13a1655610c85164793e55ac312624e7549446c155649d25093cc4ea4c52546c153eb93fb04569864c5720fa48ab44f92a82ae51a2863222c5ca7d6e27b0d1f295282a3aa3150b62b52b38c163626c8fadcafa3f1b7b8428ad3b9fc80856cf61b2f21a2e60a9f47e4e970b9232bd3784cc550d0bf4abe63a17a8520e599830580843c7c41cb347e968d9ee6f032b0c7d60a0e4c515263593c8c141d721c48aa1df27f5684d9722cd0f1f0c32cd1a117154da166f095225723e5154dafd9215a7f2af0b12d59a449291942c7f4aae422e4e4b4a3a82a4c56167d4fa8c2847f5584696566266f90c13f94f05121a78c1abc2d3e20aa2b04b38084951a42acd922026487f4faf491886cbd1f17a4c9fc9f8a93732662ad4d87c94648c266c31528a51e2af94faf48f9014acfe4faac09764c368a828998aab482851d3d478a8c926457a283793f45abaccfa1324bcb0a7d7b2315a428ad4aa4b310675b9655157af909f968f727c35c7e8a47c9f92acd22d3)
(k 9 14 0xb72b498c2c9199f010ab3f91e5b8a34f8acaacad455232f8da1e4d315a51c6c4ed5af74bc349da360d397ab65634c97ab40f2ad698ad51c6c2572f56bde1a2b42c6ad69c7e0a0bf27d323dd5ac785a6c46d2734cb74844ca3612e59b4e3ea3869238091516e55a544555626566a3858639465fc3491c04254a32fd8f0b4dc749390d41e36435ee13f0523f0742c8f89a9fe1647c8d13e569fe0b2703f9d4ad27e0b1b03fab60af760897c7c91a3619e4ccadef0d1354392b071338fa4e15a934ee37054b827d3b2506332c7c8d93a09b91a764b0d2324cc9dc6e6b0713a17b353293141d2b0b0b32f49f182ad8fa3692c15461d43fb043a933231f21e6462644ed1b25262757bc342cc4951ac1257318fc1427e6a48d314a8f73a92d49e0b0b63ae425c474cf92a8e0219ea386890828e4347a443fab43e497afb24cf51c345c8a16095b058d91924e1fc9d1929733e370d7b84e92f4b8cf51ccc2459e82c6e0ec3))))
(br 131
(br 117
(br 95
(k 8 13 0x112a51aea10a121a6a8f24a948a58c99285226a1a168ca644b438925107154cd44fe30cb91290aa3eb24c685112aca525c9c66a1071510659cb6162772507352901116d7559354f9c49f89fa9ab2850a51f4551ad66418b931a66329d061cd63247c216829acae1a13f4528a20cd72669f3eda41cc8b3a9924ad334fd4e2aa9099294b9968ab948730b94fcd4c592b04a18992f65e4343fa1654c543fa172da38a92930b464255565ecd6024ec4e92d12a4ecd4e2ab265ae42c8c8b3cb6169ac7d3e10b4a834cd50b2d2631549592a3)
(k 9 16 0xb912549abc47d2d49572495822f27729ca92bd8aab096a4ac15592d18b255790f2169a99c92cfc8fcb43164aaf26a2365a23e8d92b042b61a8aaa56602aca582ab08594a32af216234a9a282a5828d9a8a925b195290b5b449a17371454d63e8cc0486a1e8ca9d0ab32522b4858cb0c0c180ccd43558488ad54cfc8f048cfcc19dc7d666189fc6442ca55ec5aca1c4b5254d57242c38af454b155640c631728326a9698a9357a5440cf61927f41903359191538ca2ec549823c8ca1d5a464c557843c55524302ec64ea9490e9315a4654a192c54655e6b61cbc13b255c88aa4a6296462a530f10b968c192a7d5624a51e530f24a96a7d662325058b2514762a2aa2ca43090b5ccb55f131459491f96a1a10e4ec94a51254eae45cb2411b96a95724a52d4357a4a52d64d0cfe24ac111f96841d165252d4792acc94843c965ec3469150c98aca5524bc8fcec47e76b308597b0e320599730d8f8858cce48acc44796728e9f23d6651c35c5d5f2d8588ba7c11e4fc2d2aab08f20d1a4eb048591f27c53c3d1ab313a49485578af25a8d59b248d8a787a5ec325e15f0b1c5229ca0245d1b47d3e648b30ae59e3e539c47f87af66aa3))
(br 81
(k 9 15 0x4d65b3b11a1aecf9a9534b08f33cbf1ae117292f505478d73257e35d9f5b2322366a0e2d76784eb5d7e87aae66c3117495564b4b72e531a5929494b712a92ae486a5a92a96770310f3e9426b89f13f333590f21e3f93e5fccd16059c655e6b096c04ad3fc0c6b8fe5fccc3e9668c949828d72ce2b0f9d8928d740e5a0e2bf99d855615315166455ae64cc4359662cc6b4160227caf2fdae4c45b95e6b64cb45c8c9468afb5cc95bc96971316e16e912b676254c9578569927f20a92a6b1f4c5720ad388969c54a2730d42a0a24453c3c4788d53b266b596182eab492c3c9f24ac989838c944ece30d057a9a6a1c51e4949ca6a7167b0c86a0a1fe4a2766ab904aade4a868b950ca98b8b99ab25af1b11b8f896c057e17e9520e624651522f2d46d5e4344fcb49523698cd44c63e4c6668da5b055c93113e2969f98c542cc599f6ae1ad05808af64cb6270b)
(k 9 14 0x1053fae491116bf226af17e46d72578bf236af8985fc4c4b4873f92d89a8aaf45c0c2bd823893a2bc565ae712752a15e2a4fa489355cbfcd710f5c8a0cac5ccd5fe6b9c60a1fc43a2c4d460c14feb92668dbfc2368ab066a96abe160c14397f4b24a4a8a95f92d4950eb92523164aaf8189697e62aa487b049688927d0f6092d4953a4552d27492a362e666c12c9fc1f4fe488c52fe0607d60bfc9f07d274c2bf9983eb0443b161e8b09f35e5a2249f98915414a0a52a2a5ac52ca5c275192dc43b164a0c581c04d796abe26ab28a488ff8585cc152e24453d14628a73d896b16971322652d0544d230b57886aa457afc24c8b5f896a52c557c4e0648c549af2b08b2bd9f3b1726bc1445a561172508b629532b53c4e1eb310f08744d054bccc979254b627033d84d6b289a743d885414e6a92a2ac982629454b50d54c0c1834594a464d5153c9334390d1830f05f54cce0a9795889c3c3888f21d8244d3a10e38c1438c4d2f3317e31487a5caf89c0d5610d245533f1130cf95aa68a4bd1348c0c44e8e2b84e951515532b67c3c438a108755cd4b7608a2a2b1322687c14456a6bf26e4151938b3d524648c8cf54cbc54afc43cbf8c953134eccd1624aff43c92a5aaf116282c54d52e25c9333ca75488b2bd5a6b89fca42194f410a929ce3358796308baccdc14ea9a0955948b722eb27148c1636c3)))
(br 141
(br 107
(k 8 14 0x44d5e2429b1cca0c4d8a44c735cbac4aa4218a8989aac294cf8ca4a89b0c4a452c8626214a54d6325b4a50ad2e592eb15361b3e4aa31132e4c5558465253a956794845588aaa5164bc4d8644c9f26c529364f956c51568c92192a26c32b6929252a690c7d2a89adda6ff054b3c89ae5d64f52112e5796e62c4d5629c47a94a0a2e9f0a747aac1364793e5b1fd5ac90850ea9dab27f2455a4555244c6b52adda61522a4a7908970fea9899d4ab242cf6183b91238a942949ea6aa967b0c9a8cf9289dab62ac924a23c7f24a1ee72a0c7d4ab951c3423e9aae5132bd5611344a945b92e1c52d4954ab95185061aa52b427d4a265599fadda628d254dc4bc4c4b8894352223d475b115568b92254a7f12f4fda64bd46a721a51b3d8705)
(br 137
(k 9 16 0x2f4ad17a64a8c2b63e2447c92e60ae53eab09f52847d3e64a8d72b71a60eb42b258a2146498242bac8eaf192324c575821592c5498af2456e192ad192af206b731e99a3eaf8ea47d3382a7da61124eabc3e98aa90fa44a941d68e2de3a4f4c187a84274fe43d3320a7f4584c652f70ff0d49ab58612ec512e5491d578a3a850d47d22b723a414c52e82d9d462c3d124fb05565f082a7d7a2948294ac123a4355a41451c953e4361eb9558d318251ae43e47b6984a90a7b51a4424286c3c9f51a956e1432512548c343054b1d1052e9257b8f986ab5867721a4f84fab58a3243fcac3e4fe9f5e8455224b93aad558549fcc943c5299287a8c3dcde26ef94c4fead6183aa64ad10d8788acdd5abd3141f67a9290d8a848c953d21aad62b255e121579471d10d47d2247d46c923f0f5ba6c4f58a3153d8793d64875a449ea6e3051681c748a9f2c9075cf5170f1832b2384baacd322ceb4845ba452b16e2dd4240e871d143a08c12dcb99ec3c69a62a1b25124a48ab252b0c19ec3dee116a52e492a4497cacaf95e52c744ad31af94757a3e4f65e1a64f115699d6799bab49898a28caf92b2492895ab4851d725a08973ae7b0f86860aaceb075d05477c93d82b4d3ea7)
(k 9 14 0x87bac75a0a7bbfc4e5d61d73d3ddff19091325a619e9b5189334c2b55ea38e84e8da18d22f72722466a3266218ccf8ea8d8634c791865ea8dd70d15e4d4a541433e1e56a5433d4633d3a57c948e1fccf3fc2f4b96796e3e5470f3b855946192a3618f713a52a8d055cc345c96e20ac1559056190545d03578b920ac30af8bb254725478c90c328e1e2bc67a8e071d242eb1eeff028e6aeb878af3ddff1915a488af19ea38e8f719ea3618791864cc844d4ad5ea8dd70d53d0c33c81abd26126af7584755e75cbc7ca069569857c34794158624c4a82bcf30d8eb4c81a0a3cb0c8692a13e42eb538af17a3ad5e3dc7f6187bb0c5e972eb12175abcc70d1d63dd22216954bcf75693f194dcdc878977f856cc4eb6981e505569fd8617a5cbac3f92ec367854ae4eb21e152ff262869fe87ae67a0feb92445c982ff82aac15b82a464e75b4c87875ab4a514a2766ab9979290e29bd6438982b982b0d1e24c912e48e9722e482b05feab0ad4d8c18eb4c18b030fe48a42ff2b30f3c8549c52115a508434e33f87d660ac30f2879fe33cbd4a90d2f4879fec590bad4f2b1261370f0935497a5cc35d62442a60aa513382a424e95248bfc2a58aeb049a67054b818c9347c1552b910f9e854a94498e6b982b055606b67af4b726c4a9273887c9c47cc958227c9d9dd6ea50773888abe52a5398226d92eb27627df218c75a7d1e1f2ad1d70f3b8a53e5315bae5461470d4149b14690a1a4ee0aa52b64a9465395b4f856d6451871acaf61aeb16e294478eeab4e4ea2f43badd2225553568b76492128290c145b97a2f592954fbfda71f)))
(br 146
(br 117
(k 9 15 0x9ba76a1abc4e95e63ae4095a1c3d5f3d19e14ac71869d5c9013fd1743d0357cbc80850d3b2786818e4e18e66117271726361a75fe4ec4ec7606bf0954863e34c9b9439083ca27456481ae8ac94292a9b578af13626d8e12a9b57cbc9689f4e897d0d4757c4d724a53b2761fe6ba9a8f2113a579a6a28afa1a8f13599011368fa86ff43455c0cb32868989b81abc898ff18e863fe32554a3ae42aaae4e9d5fa6426d5e648ff40d8e18e4e95eb91a6c90c98f8fe1f33f488c34e8a757a1c43d36558a7618a1c7d8e435a61a6d729d5e79a586199259bfc34d4327f197fa0621e1eaf9e843b0c419030ba9945d361330140d1ec720640d0628a994d881a3c40d329ba19aeaf978ab2cc5c90f27d669d34c4391721c99598a1d9cd30ea49b1592132a19fca1a1a9b5cabe26ad20229cb3818559862acc343a9c8f94eb3878389670311a2bcab23eb312362a86a743c3e7a31cc311eaf9793349c2ce3f0124f035f8af15e5f94723a46f91433155659c3c47d56599f29f89b048f85cb5c27da6b38b89f1a62ace243917649042fcb38e9924fd162635c5557e6bc9c9ca4234ecf1f8085791f171a71f30c2763e2764ebf11749d3ab9868bf12f568bf64c4c2ce024899235864afcfe5382763a64afd9f438189d35c8f1aead0569c556b923e47b0427d1a479358f94eb30fe53b0e1ea3)
(br 105
(k 9 14 0x192af30cd71824ecd751c5c146a59d8d716626d5a2b5473b64864d14ad14b0c346d1592a39182bc9b64cbc1f34b5989d2b592a38bc34276a35998226c59b5e3e30c2ccc351b5c649331d91c0453966958b36b89b292a51312953b5b8852449959b5e3f051362670545c95c9c959064dced4a29d86f711e2ac9b53857cec4c55a9b9b882a76a509935a76af475661671d29423cc153b0e57030f73d8b74593b41863ab42655e56cdd36064b1d36ad07b9dadc90a66ab8f8ab18664ab4455214595641676b76b87bc8c9092182ced66ff033d2c4894a1ad0b451454f4d757193155987cc74d713228eaf528a52753eb309b1ac855789b1a49121566c9519231eca5123a48518ca52c31232884fd15572f89f2bca33db242be8a216ae324a55192926522b3568a53e43a9ec6b922ab09f528d78a8a0a96d77c9c5210f64295e1f2d73fd165188b1ed22c90856b86d20a9da8d4a47d2d48acd6e27c2b546539424eb0c4c819cd67f29c3fa0c8ba7df2a50ab4bc539fc9f95a1d8313)
(br 129
(k 8 13 0xbf31c2957e17ea567a8c28e3a274918987b7f8cf9dacc5f8bf33d4609356ae4505f29ca958263aac98847b0c4c946bf256c7528a323b2b67852afcaf17e57972a315e28d4a5c98eaba19fc25689b055628cab63860c4ca70c195a3d862e49123ca892b7bb1c15d0e3fcd67bb048ea269da8d668d18e14a9d3048b5f88997e47a2d5e0f947cad8633d1323a80992bf519131825189d10638b0486bf0c15fb1d572708f52937126c911749922b313b59a3d5e2bc7ca9582c5156276839b94e14ac15f90f1f2af21ec11f2c9898ab21e898a78ed2c2bced66b71665f9513dc61be4b35688e9ff434acb28f9b79e45ca632d14b4bcbf9885b2fc499565fa654a2fd675111e7fa5629e9da3c7f3fd5af7638c913a64be42152621532b3578b72fcad3248e992a194b89be453c8c7b96e415864051d5fa94404919d8d67bacd469b)
(k 9 15 0x57a7a5154b4544e95f0d035ceeae33d1fa5c0435ce2468cf4dc3d462bd150696295b4dc3d310ad2b70f2889ba1bfdee14e67c3c4c88d609212870f07b87b05fef723a3dd055c8bf414568934cbddfec795acc26450d32f75984493e7f14a3e48927cff27089a08899494a27c895cc3c4ad0e5c88b116872e61eb36083fd2c449f229642b710e2d94a2258ac12425b87cb149d5682b4c72316e43d0a43d5b6713a5155b0d1f256b15929b0b67ba1e3dd0f56824d0a5154a48ab58a43c10ac92668a48ab536b35789114a60a629f172ad2cc264b9528b72bc9f59b5c15e9f35d322949d5c89b23493a75930d16e3249fa287f09f599ae8d17e2bcbf64a6c2ad298e835d7dae64ade962e4c10d73fa3e4fade6635c5b95e609ac6b97e8b13e47daeab93be421a9b578af4544c88955a956e1ec9b2ad72284948aba4c7d822342754e7b14e8b0671deb68fa6d670f1222fcb351d3e116b7136b38789b09f46936b356bdd471309d1ae8b17eab7f851b5e1e304c708f4e89d20a3fa3cb329d830f95887abc8799f2f0a78790f9499f4b0b31fe87a6d5af7046d2d4e33dae3dc87ca44eb3d36a391853936919670f11659bdc50df27f1425299227a7b09159d2c2f9668b56abc13a47224fe2b55e274468fead7b855d0c43a8453ace1ec1252558f98e85094a9b8787b8af7c9ac4d9f2a11277cc355a15ef913b0d649051727c9fc4eafc559170f6ba8e26c3))))
(br 96
(k 9 15 0x5fae41c4a95fa94252c3979275fbfc6992f75c5c61956598b3166eb1064d54ec394c3c5c97e2963b0b14a61c5450531859a67f833c7f418a1d654f0f618619670f15659c2d7305082ae47bbfd661670f28649966c71724753952a8e164142662de966b97bfda6055d0d275fbfc8e94b4f4a39cc2c1dd564e5664d49a94b3951c3dd71f216829033acd320ac395885c752310f6191d75cad4e47413b93a3d4aeb5f895c3d1717f1d598538c595a3e791235988f26aa7314b3958b334e2e18b374ac95ace162cc079ac94d56234c559bae3e871663aca58fa8e723ac57c2c1d4c55584ca9cab75847c3d867905c94aacc2d563fd6661848e7a29d2b9ac3c559671f75a1c2e4af85987052166190f47dd62071d45c75c7d4a82a8e860a31ac95d654b1d21e918a2c7453c3e56c31469b8a5958a55f847cae1e2fc9328e3eeb97c042bd261d63dcf6316169f6985b0fa2bcd3509ed8613e56cc442cf621667438893fa8442c95a1f278a9f498a5a56a1e4b53ec55591d0eb1d70f94a3aa108794b144fcc54e28c528a59892b3e89f62aac3d98aeb5f8c32528eb4c2ae56568c32c9fc5b8ad47556ff12956a028eabc4b482ae496abd562954675a7cd60eb33ca480cb44f95a34cfa27d1a15b292530142d1410e57ab6529890196b1410e671ec5b7b90b57a1e1f547155988195e51c140b37bd165228c7f252af82ab50f1fe224fe28b290c68188559cb55f010b34690f2bceb3a82acff333ad0f21e5789951d3d2352c768615e5b98a8b22a8295a2963a0d72d4145291a3ed16028fa8c57882c0cf64742cc050f45a56c3103358a7458a75687d2963a0d63fa5ca795b4c51459214a910149b155e23aa55fbae5f13)
(br 151
(br 81
(k 8 14 0x101087a02a72029b5e86bc3426d4b0167c8c14a489af058f84dd6c832b6d729e1ad30b94d82754a67a0d7e50c9b53890a95230c3538a55fb3e030310f8c85fc563e1868f2fc5f972d711917b355fc7e02eb2467c92d4a91d25b011a70d528d740cd3828bd2dc868bd7c9ec99a2e2a4b42b57a34c8d648a51f57f4517f157584064e699ac3b9150d386a94ae3f90335cec5794a358a52dcee5fa2c34d7a404c95fbacde35cd33ae3e4c5295151510352a2b1d05bcb52a40d4b0125a4362ac90ae3f882c354f0f4d8bd3ac911a62077f61ab44d94e2850d5b9870f17e244a55bc048290520a715b87b3ad7ed725a3e4eb47c759f26ba28a8a8af98a8d398b250b13)
(k 9 16 0x454b6809924f4b93261eaf15e5fa2633c4e98eb92a6562bc57afd16202549015790d4c572c74dc0c12e4eae59e4648fa0617602a96389b35c50d366bc6426d92465731357818c838cbfc8ca3f0114522a9d7cc4c958cf4063a4b51d4c627035fbac81847cac54d371f2bd8e193132bc429221d72b44cfe44d5e9b5eb4c21abd11653b261e4343e517132467ca6c358fe7bb1e0643c47426d927cc56268cabc2332b1371f7fa06133191331d80b1dd6244eb1ae53936759e505123292068692735d3182a4c3de32a506b3ae3e899135791744c8fc150d4642668a264ff153ad36bd20689875cc4f78a83c9164bb5c89a969d9133dabc6288ba273148e8a4c489d162a9b86b24759374184aa6ea53ad1e1ef1546422a951c5fe4560b1f11b0d4db1da640d1312b868ff8c90344c8cb1e627b119288c5464d35ec8c869722bcc78ca9448e1a1fcaf2a4d326c87aa63261a8b89853c3e571521e11963a3e0243c8ca2a8f95bad86ad0af21a8b29e1e43d0109b4b86b578c9193331af0f45c4d8622c9b186459370d0af3d931459371381881a9c8cb5c5293b0a5a59adfe6bc7c2145392e529c4c9358911af7b40cf651d1d122c9266d745c4da6b7))
(br 156
(k 9 14 0x2ccd730ceb1ae7f88f7588fbfceb4b91f3f8eb124c942b4c93a463ae16af10b246eb578ff42ca2c8c80a1a31616eb6996509b2bc8091f86b4dd745136699566191f29c911569b75b16967907fb1c35c8d66094cfcf995a470f6188bc050d81859abc4d93159b1e160c59184bacc3cb1e3f0124e31c48ace3e15eb38bc3457c65d68723e256ff246c334c2cc6998ea57f8c798c2e3240c42d1798accc309b29676d386bdc4ed01276f707bd6ca58fbfda60af1eea590a3b0d8184d8f74895e8513657b14a1a3e49c34d7a2cd33197ba9616b71722e63e3acd323485a761a2bcc33ac91a162e4bd75a9c0a787bae1ab30eb8b8eb87b5c52d3b35da6166b9858b310d5997ad375c7cca21e0d359bae171f0eb85c6433d5b3acfa42ceb4891749c75c7e8a21675af66b0d1a648ca2acd5e6b88faf5d70142903232eb17a4ed1763c2c85a2e679014661e40d0ba7a6c87a1642e2e45d238090f48cad8b93de9f0b8cacc435018b891c051987b5c1670f3e52d75875a3a9dd6da634c8ea5a69b1c3badc145d6092eb9693a3ad3b69accb985c7d4aa3)
(k 9 13 0x10f03fa95563dd66579294b494a15050d7829ef310793dd2a3250af92c242899d44f720b2d3892d2bcf790a9482aae5461e43deeb351c4c2963a2bc55c9c4c4ea2654b1d8684a9224d83fcb4f752a8caf89c0c9f96640cf71eeb35292d474428b982acc82cc44ce3290a3a2fd1f9694f3de62a55191947c64cc42449b4a8ab1469952c748ebfd8e23a892955f0b10f5155e638c7136f76190f2547bd154640cf710d7bb1c6395e819873f18e43cf761887a1b4551c8cf621e7bb0c61b1c226d74a81fe26c342a8df23dcab30c8cabc89881c753148cce7b855c750d7c8c722691a1667216af3de32a35289d23a4ec0c232c541552f7216a59317bb1c8e82e9ef13948f721a80d2e46af28a47d190f789ca531428f78291952a8d6615f234c44c9526184d87b5489942eb295638c72bca318e9564c748795515ec52ea463fc2ce7693c3ecb19091aa49d6189d1528723d662168f47c7f136479e58e274795189e8b915c6b29e8b2357c35d6ad))))))))
(br 94
(br 78
(br 116
(k 8 11 0xb385a06af2465592143d66ff1035783cdee9b1eeaf8988fa2626e4679d96132d09190f59a6e2615421eb37b99f5957879cb4659e72f25b2327ab584885a0cf313b13641d66722269b42e82812764e6b244e827152c34658cb4a8a1b2cb37f92333c9fa4667a55361fe85acd5e2ccf30ae3dc2c0cf0f559460feab99855ce44dd0426882a385a0446d9e7f8cf8792b2ad1916655ce45195741859c54b1d2468984e52967a464e4a0c754b0b51886d651d4a428e3e5051d99a5313133948811ff1d6091d133a091d9ca054b0b5595b2b72731456e1e9b090a4f397ba531310f6790d7bcac27293a8ca0c3e3a28e530b599092670f44c878f79390f85acc8590b8eb044852f2b31d87894a0616cf19ea191d938a385c8d96f5)
(br 96
(k 8 16 0x42b0c4ac24226f35588ca16899ad0630c848e2a347a9443d86256839d70f095c3d8675db6520d347a8c809ee3dc2cd661ec3087acc87b2deeff8c8a741cef3cceb08729c8dbbe86ab11e1ee51d6d434054e4bc47a8e0e24e6b77b0c8090e61923b38a343c43cb30121eefa18f343d42cb10f405eeb384cd4405fe4bcf744d86464f95288dcf461d1c778cb2ce6b0184c544652b618b332c48e0281b0c4bd1f849f2eb9e842602b530c10b8c9c51e23e3ea55190911f7cbad2a30c3b94e34e3e46438be4d6a589c74599462ccd344cbe48d1346d862acd332d0e12e30cff138e8ef34c91cf432d0b34e83151a6899471d4c877a4e32cc397a173d065d964e30dde2468fd9617391d650d563bd862169ec6d27658a321ef759cd612f5)
(br 101
(br 122
(k 8 12 0x86d64f21372121a8da1f355c9358484787359a4509166525d1154d486d64f21d74323c59948cf10f67c7443ceb3dd9f0d5c9c40b2f786a1e1e4f7ad86993e7fc4c539ef0f1467bc2d664bc35d1c17da64a5df593fc4cd0e97a424ec4b21cc351cd60e4d50d41c24e81519ef0b0b37b94625f594d4f30f67885a1ea322633d463d053c3ccf0969f51d6c4788788799cd4d3b3cbe47391fe8da1a8a8f787893a46868a343e3ab928677b0c7b93e475295fa4477a165550d2ce4e5fad9214a48109f218f72fcb34722aff3f81dd474b20c48e3a0ee9122a87519665e99)
(k 9 17 0x2e426e266190775885a0f4748c85a0ec95c91f10764d9cef84a1433e162e60e3ad231e664a161295033e4e75ae5099ea8224ec32e42fd72ebaa88c932550596187975d6487a5e91c2412767a0c28ceb43c839fccf9d92eb228ceb1067f146879d64ba38cf91ae50a226c9273095ac3485a1e43d86264c9758eb7f9233ac75c4cbf3a8759c426d47395a92b1d11f4857247cf7868c32e61e26687a16123fcc321eb91197f90f6190f28e124cca31de8fc3d72850b9808b985d8495a321fe61a125c9aca3808a38fce64611f5cc0428d730b21693c24909a6ff23242d1f3c8912e5470f202868246330f8490111987d0c917f8a1c3d86f75988c9931d24e8dae4474b98f838b0d1d8cc3c3dc87c65861fc2fcff1b43d730d099bde72143271431b77887a148da5e7bce61b0967851ce451a6687080a45a6ff236879a61a71f4b825c3d3b51966b912b878cf8d8a31ac84a8666c38392943c5c85ca5427d2a3fa8e1f1f05ca8e1e25e85848c910ab98fc0490864c8602948a316651d6451ae63f07033e468da16122fc67d6c5f9467f5cc35d7350ff4c992292aa8b244c7fbbce32905fd95551c81d57f2938c644351f93b247fa1677886cb480a3f4125ea0a8e7f992324ff5fd564e9948889bfcc9246648979acbf4f5fe998e886d45355842c851aa3358089b64a161315))
(br 121
(k 9 16 0x2b2c324e5c8b97582cd72eb838b330c2fdd6c9063518359672148d1f7586f13651c7c91a3da6b980880a1ea32fc28e668d88f6989b0cf9dace1eb90a7cce0e4ccf753e1ec38c8519eeb349c7bc8c91c1c28c59bde7229c8f2fc7b8f787acd0b1984cd480a0e28ccf2fe3233c4658ab323e4bcf78ca02a5939072025660f19232f9618598b320e80a3e85afd4a9909b8f99e42d1f5fb24f975859bacc325464a32a510ac589895286478a559ce447a8628ceb59a16132d0f728da62cb21136f71064da8d9e464995f8bf2444dbdc7bb4d0f08fa9523a8a1ea31214b89b1664dc3cb2c859e10a9b5f8f725da60e2a517e8551ced721ee9107bcd632a343c133214e5195288da5ecf17243d665f92f43cf953bdd0a0717bc644894687ae66a1fd8b59618c921ef91f2c30994e5667ca4421eb325d0ab925a5c462be672a58985d0a34d8fe5ace44bd2db2a147b8b333d07518cf2e8cf3dc2e4c64da8c2c9fc3dc9b53c3d0b35848a31f22e66a5d1f27118a698a57c81e54e5fcd6121f234eb33d0be3797f410f25197f355ca142fcb94294a9975c345f93d86875936b5294957c81a7333aa3c4da1647da67b5c89a9e49e90b86a3e6b14b1316a19e85cdd131f25cc7d4aa39c8950a38fa273924626cc3678bf28d4b190ea9a92f26651a1e8f52ae48997e07325d65234a8bf1473352be4e222630cd647cb35191942c7f5fa95331d)
(br 131
(k 9 14 0x25e8994644c3fb4ca3ac891d9613390e2157659c9721fc8fa02d34cc848da12ba8d330c4cd7eab28c59388b322690b0c3d91ed30c3ac95b91a8e721467f1a72f4cca44ee3264899c2d3ba484c9930b1323ad92d3a08ff147133ac378d32aca3388b234d32f5426531525e0c33ae8f59908c30c3628d38fd667228ceb18675b148a8b93ae3ed30c9519ea28d7275c2e830d16607142c654640c35acc8ca16a357881a373b146b334d720a399280a8d0b0384846cefa18d6a314aab04c9926bb3b4c80a2a27caf85acc15f39388b342b16261ac819a6316665f1298c91962a2cf9618b9146c90c92e561859a65d2b25ca527125250e125c8c52fcd364a14a1a1669a65d72d26605f99bd410e66ff2bce20715597e630bf428792acbf38a0dd62569dabd0f07955bad66256af22c45a431b097ce52e4bd210babf45ccc55a421ec8b97c3c5c9092e50a252bf38bad86133acb0c9ca02f51922ebac3f8590f339175228f1863f8b975a15a60af8dc2408b91a3f016994b4e6168dbd48f8b914a57a043254a52d5e6b8589511eaf1928c8e2a52668fae6373b063358635f93e1acfe1ad5f252bf47e76458a72ce1eeb1d6aa9339c847a2e0246ceb87b0d4735)
(k 9 14 0x1133be1215e37acd7213bacae61a852167c99e29cef22648ddeaf26e3ab51de8f99e2170d17284c0485c65673510b8f89dbdd0b47e2642e322cc87a167bc6485c7e6a2171311e34cd642ec71f8e8d340c8cc2c1feb67cc4e1aa522685880c7c5051d4a6b71342d660cea19df0b67877c3d0b0f747e2650e163d0af3bd1f80a121dca70de338ee9b3be1f5b91bd42fdd63dc80ccc91a0689a1e7b22c456028691577d2c529552961a43dea8acac3d5015fbad8623e6b0d661a0c8aa3da60a567c34919232d48fa950d7c8939acbf21e9b8ac4c8a89b1371f86886be48e9931589b4c8684d91f01ad88f29c7b8f580a6e4629cef26d9e2fca726c50bbc43d43138ab0c8789b2fe022032d286a8c74508d7158986b1dc8098e3eeb51cbc435221239e974f733c81afd36192266ef91a2b3d1724ad5e272ef2565d4dcbc5c922956989143c8acac7a8f9456567926e21acf5c8cf3e4e2bf6186499e5f92d4351589a6c0c6326269b5787344d4e44c84a1a735fbac32572759133ad5e4ac7fa26c94d88f3bd134fb4c9b97e314424ea44e1f0d5390d0ff2b43d1ec34288f8f527b1547b4c45859538792fd1ec34c8a50cf84cd41c57e212bf4fc544557e273094566e3ac8bc749cc250fa1bd422b093d49cc75420a5a1c75157c91d4f61eef1f250a2b130eb9a9ea294c9276505f2918ac7c478488e2a518652b3c64a6e6e12252a3c9b2e63e1f2b95f8f919315898eb14245b3cf919e9191f9a91925c3c84972c953c35471b))))))
(br 98
(br 105
(k 8 12 0x3f8b342d22759acab9274ec4bc4d22f72263ae173d0f2276a57b83ac97acc5c98cec2c8f248d06270d12b478ff44ceb07d899d6c94b8758eb48c4d5e07f2e9ef370a2c4c6b1fe1ac94dcbc27ac989897245de3e47cc4d3e26e9b1364fc4c96a2aef56852a54939861c5eb2b21a9a90dac90d7ccdc4a6061933d7fbbd1f1b11e1228f5088f5687b1d689ce47c8309ed9244e72a51d60d72d89ab52e15a48a947588aa8a8589a5d6611f2b11e4b8ff0107f8987f438eb2829abd4f3391053cab55603cab4325d68535a5c3fa3c404d6951d68588597cf64b52146529064a166a96c8d0d05faca9e8995ba287b23deb3935a455f0711e21a82a3d4a21a8f5091f1fc1c50761a3d561ee82a953e434809ac80a5486986f72368fc1536f3)
(k 9 17 0x21d5ac31e652afc4391679887159869e55ab315629d8630d0a5853911342accb08a723e7242b0e0e44c77a0689aac8190f10ac911f43def3989a6c4e5ee3de0611a1ad0a9b1369189acd6e2269b1038283fcf28789aac3dd22414f77f87d2443de8a3de1e4b5234341e261133cc7dd6b35692d3dc4dc0c13f357f9ea26c90bfe0627c4fcb44091a3cbd626ab10f7a83de1ef53fe563fe063dd053d626b320e41c7aa9d133a9134188f294a3ab6b395b0dd2970a540d564d89ca567f43c916189b92b7f89ea2ac989a6c53b0c618bf869293e55932626eb4288191b77a26ab121455238593f4de062470f10f91ce4952729113991a2a7ca16269b5b848a8b3725a4be8b2b44c1f482a454581896b24488c9a2a1e978f74f67323193150faf989a6c5291e29522c32167ba7a0d67bcac48c2e1a15b96a7b571227b89813652c4d0b96a1b5721b4521a82c3c7b92389a0a1e61a91a1acc4be2a10b9cc4e5a14aaccac42c63ab8f7131593cd0cac95989c6e1aeb5683599f2d2862734b8994581aac23c8b5290f227455690113f1321ea7428458f6cf0f645c2c9da0252e266b48acc45853a152e17f4514f0f4795b33c5ee564592d819ad22c312d12256c36b225d92135489c45d09685948a507935a5c299662436d20296a1b5915796c4cd6919cbae0e295070cf295070b20f1312e52a0f0312b20d2e11e41c652152b0c96919a28695288988f85d5c8192d89d148c855516530f4091342c81a274510642d3e64c8490a530f42acdd2af))
(br 103
(br 81
(br 119
(k 6 13 0x7b08ad2e03231278e905187070810e535b1a728ec26663d50191b2d030a52aecb26ae926b3984935455094a491a53397a89c9d3352963b0b24e2449a87d4fc561250d373e63b1b)
(br 77
(k 8 13 0x1ee634ee1ecb12f43458e6a256a301424c623f3923b431677acbe1e4e62eeb12d426ae11701426c2474c921b0f042c26a61f50d23d17019784266b01202a50af3de1e2b73584bd6721eb0f74c8c23f094c44666a8ea9456d1f5993745bd6724744c60a4f5317ac3c98a3a55d0f7ab25d30b12f10b2343e124bd237b8465ef3745bcc9a8713ce1a0a9c7e1f354f51d4a88ea1b515290921b1d829372131f4748493186b262b1b)
(br 133
(k 9 16 0x425311314cbd43ce13050939d62cd1f32e13014288fbad2a3ae1a41e2a2453113174c260a23f3d0b2ba61f311074890780ca4b2a3e94ce5ea811273ad2a2d61a32d1b8a91511a4cd963a4f53120e74ca4b2929a9899234812ba7db8ce5eb2314e21459a3612235ea1391c887cf5294044e8d08f8095d7a9d6810cb41e2a80909308b51ca7cfa3d50521f3121e808f59ca050e3d483a0c40a9c4250a3a53940acd5e1072923e10665ce5eb712724e60232c47ce6535b2551948cd423acb262e914f4dc67748b3a1943659cdea758954741ad2b3545452e628a93b50d354259629e8f9ac8f9cbd5221ea215d21acf583acca757b2498a764c48ca2a8da5b3b14b49d1b4ac7cd620440502429ac2559279a027f5f84890e459344e52708f3b35c044d4d64d505938918e9c56611d38d443260f1526a18284a5b3b35a0b014784cd27a791d49e6ef34e4989159dc1c8eaca0d305a8ba506a5)
(k 9 15 0xf32b622b378da3c75afc79acc47421487a1c16b24050da38812451d649090fb0111f0d91b2c83880d6e462027d10980a44adb0de615e61c1c849868f09557986a78d8bf7589510242b0c4050242a1c8e93e4a44d0e61e0b52167259809f441e528a8f5216029165cd42458646c8dabcc31f2eb86886bac87b2dea2947a94a992ce8b88f81a547aa02918e91b3cc831157ca2e8690181a3c79acc3ae027491547636bf08ec7e1e4551d809538289f23c40a4664a1e1acb938a5204489513dd4a6b060cec7b9826b52bcc479015f891a675b83b0c8e886a1f457a90740442c3d86cb1155291f4364e8e90761c6c1293e922cb8f92748c0af6765c3c544c64fc7e021968fce61aeb9a9c421af345dd640d1b08b799054344153584cf5158dcdd1e203033ac64c6c81bcd7e11522b3b5295f1b8384050a4dd353e90f0921e20e4b9988ac050743e76f5042d651d4d61a8d89ad9e1eeb20287b0d967f080cd5054889ace4e920f030833983a66e59cd4faf313583882a6b374794f1b8490120279a1e137a8c3636a728a8291b9ac1c86833cd60e809074361ecb61821c6986a9c8e8c99a842c8d3586b2c86a025384facf3526b010593193f0d65c7dd62127b9ac74a728b20ec323e53bac828a2a4f2386923838918b39d9274d4fa6190c90a3a9aa461ecb7aa344ca1a2663a41ce9212cb186f3a28872bc87a02c39a8af4a8f346c9da367152848d22cb0714fc6e2b19))))
(k 9 16 0x9b135455371b12a50d1f5285fa963a2fc9b23e80a7e6af325a21e8fc066a5091d212f54548fa123cc84d6603354fb2c47dd629d8613653bac47890cad4ec38d89b10d95a0c1d636a77483dc0c466ce30c86a0a80a951f2b0486026b75c7c5c9433992b6192175a9c86852a6af74149524886b25213de7223f011ef0d1727bc150a11d87a9dd29b798912548da6a64a4685079bac8da1ec3468649431eb2387ba421491a86e987a5536a710e1076348487938eb3f905484436468720a3aba5362670977a849390f0859ec250599890ced27242eb7993949c80899214e986a34ef91a7d969704aa9cbf759662cc80c748394e47480c9d66a511e5f94e49d670913d4f8459c50b2554e5fbade60f72cc8b4889cc250e75a847a8879e68d75a9c399333ccfe20286bacf54690546c99c25de9765ad4203234d9371868c905a189b1869986a9e3614b22ca2a972b9a9218c81ae5a90d2e16b323607946ce2919a838a448aa6632c38383d593432564850fa1a0c8c8854d91d514f54c81c48386d454a26c9aa149910e4090aa585acc41e56c374abc29656838a725e475d2828e9416163a47f45a95e6286952021e66b8fa7c12b019a89cbd44acd450e46425299acf616a77583f9df090fe77bd47790e75a84849ea75a9c5084accd0f7a909405d69f658414e9419052561d636e947a9426a8b83840e56674790f3ad062331511b0512e45a1f35659dea126a21c3aa0ee926a8a9e63277a9d86c1))
(br 83
(br 87
(k 9 15 0x404c943d1b8aa648aa8648d1586ab4e911611945a0582435f21372f8a88b3bcf61ac7b22b193bc9ca6e4611382a3a7aca416b0f2b5833d0f5648ef8ec5636a30c94763620aa2a64853d93946ce9465163a4414e93dcfc97a36f912a4bd4686c8d370315143e3a95901202c141c428f243d014560f2b9a9131014f673234ae32b311d819294742d88551ce4514e277c8eb61394be1a749de850ef91a3c44e864a5de99a588f1c48522a45487cf50a52b043c90ead17e809518a8ad9ea66563a438a145688cc54b29920a7aa2a2b4752570f9ea3e36c32364158274891ab4e917e569d27b4d88f22c2aea1c3d0243d0ac1094c3d021c54a43d0ae921e9959891a148ac4c2cc4ab066a8ac244c8c943d014e502f508f28a8659a2a3a44ad0d831d51c2c8ba56899468d842a8c86c6d36202c10a386c6c4a48aa02b3434e3079a86090f48d470110389a031d14648d5a80c36864e50708383d5444e3b4311d6091583acc272815195a295234cc3616eb)
(br 96
(k 9 15 0xcb1973713eb322a8288f1fcef9a9174fc2c8110b59996852168f9e69512327280a87358590b13e80cd5964cd0f25687a0480c56268708b135808f7a1cad0b598e91d28a8ef50e0a3a66a6920a50d339aa1d561fc749cc416861e66b0f12f8a83ad0d019abdd96ff045c75e611625c8b8ac4c798859d63ae9212408e21c50b34c1556a5106808e620e74ccc47e1e99c4c4d5d27f87527ce64cd3d4e6271b55887cac1cc8b91adc1d30f4590f51c2d6646d131333a8f728e1e4acd43a93e0fe51cd61e80c2d96f51468e8971e680bdc46d2b4bc3c4a61e80a8e6a454265ee7322a850ea0f7408ca42ace6a4062a9726a2062aa38c91321e3d6275911d8991595c5c8991d99a57012368b9170e93ac6dea8091746c43c3e573510a379fe3dd01529010eb1b43e6a14a998ed0cfe455030ab1ecfe2dc3ca5a0256a8ddec310114b1312b43272f53f8a5254989398fbd6161e48ba1e8f93d85a1c0cb0f40a8c84a566aeb)
(br 81
(k 9 16 0x6591e41a8481236799d264a5446c2ce7b0b8793548d15809e6850e941e1642c87b2c4dd312173d4d59287c6c9646c4f6b30f167012164753d46b262642c879372fd931b39bd48188b8990f8588390b0920e7ca2a4151584ab44d61248deac965a1c3dd1b4c90b27a80adc4c53d4056f05087ace168dcd50ab921e89a3621f13192798b2a6b0b87c2487a2c86a6a3244cc3deb1b9888ec3cf325ea19ef1340c2151d416a2476531b7c8a2c3c8790ab528a1e909308710e2955ac7484a0287cd4778e987bd64643c6488b91b2c48d32568f54c4ad23e95265931b8aa6c8d8791431b989353d646264797c8812662a27291a2b4b0f59ca6c8a842cc4f948ececb28683a2f1b87891bd51524648dee9920a7aa36024749ea144c6a30526283cd5e6214469314752946cdf0511b408ef3cc555ac32468f8958e837c3c8d9e6bf4d89481a56b0d3d67b0f11d514f5a8c7d1a46c84a375f0f59c9e64351521ef58dd444250a2563b433f90f0f340afe1646c79d7c3ce162548b8dafc3ccf31f12a22c8fc6c7938880d0d1f1e48fa36724048ac1d1f42c3e6aeb)
(k 9 13 0x1391633fe368f1219cbcc529ea8e8b240d133d4ea2952179ba4758eba39057f8829854aad20a22a85899d60f725a149abade622691a86ff246f574acc4f5054788d1ee8288f9e88996cb21ef0d3ac6c4367a435eef3428791ee590f675bcd322473f40c99aac2167a818f37ba6c484adbd4eb1b74b0c9a85091e74ccc97bdc59c3d8609689bd49a847e1295399e6eb23646dd24d490d0dee3cb0cfe0973348ca8c4c7487a9d636414798792f20287cd5eec311baf8b38f87987bad1a237050f56491350d2387ba44be363ae3e2571f3a61e952264d68695bdd36cb04da16eb4288187189aac4b916b311a4288b4d52938bae0e3fd130e61ce362560627287a028b89aac3de262268b10a738d8469171d17f0d81a6d6e4f5393e44588b4dc4c8e9392166a9ec248f88d47445a133d8992a2157eeb79812c85b25ea0c9439fe13331294a89b272f5a8864bd4899e691a6d160e695216130f12e4588b7f88507164a54bf4d86b1f29522a7cafce71b22a26e122cdfe166c97abdc4a52a2fc954d8949f31f3fd0f46bad9641481a6c117314a61e7983aa961b1313e2530f82bfc21731879e64e61a46c750ea46bce6a0e64dc6e7b09151468c24c465ccd232584f4d230c2d1b4f885acc4f5314a51acb64bd5d2b5))))
(br 123
(br 53
(k 9 15 0x48d0b44cbf3cc43521425e63cc79ad56e48c91c0c59cad919f28ac4d5e9b05ca7e261f291ae4528a53e5235ca7e3e202a526c4e4c996939919827c91b8ac4d5e13e22af564c6c969019aa767cbcd7ea307f5184b5153f92d38ab55e3cd7e50d2f48d36c325e45de6294c93d49790d799ea9b958c91372b1369590d16e51bd6b7390adc1572f38f8868c17ace626d32264d6023d4af9590113580b042be5a25313a28579c50182ab6860927c902910adc4d0157a8c4891f40546a5146489f23e68a216af2dc4fa8d4b0d10191a16405833518244d2342d46f59c8324e3030ff9a9297ac2c21b45579fe2bc5f7acac908af95864abe5a24e95a7290a7deb1374847d2f1322680a1489a9456e3e08ba14bf4544d2e44d6b0d2568f90193c1413f0193cd5e6b30ad698992b4478de911eac9518b51868990d44d92a37c88f1867aa8d8226b0d10549c79d161ab90de5b9272d90e47d93091f28ac4c44e026496ef54b825e5b1319256922ff05b94564c4cf34bc7d66cb)
(k 9 16 0xc313e6096ed3047deaa33cda6771450e32d4d479a2686be438c5546bf1134f887135749e69f135608b5514f54d5d279a5e564b52b2122be268a8d37ac8d2910f4052b609d22470979cd4f61eab728a4adea9aba4f345879c9cff3a50d27227cb2a965a8ac4c949295b843d02a374982f585acc4355e0af8dc3d0114a166f557ce5462364a616f5143878b8ab294bd6731314389a07015b8ac9025ba1495146a50814294552c34619a70525315568849f2852546992ea525610ab98fc14414852d5f22d4854b93906f5192f2d12f4552c3440586406133579886ad4f50af4296a256b330dea5f0af42a1a2470f4adeb131354ba55d29b28a8a92a2dc455228722d422d4959a7154d8bf0f560897c351f7c9bd4612cc92045195a43d133d5668d102066771e72b37a6c44e9e2729ec365e13948c35054563ed321289a0a44e2a2cdeab74bb2c6998628cf308b52b0cee3cc8590130686a323ed3478c30a53d63680a8c11396a6aa551bcd7e14af3226237137cabc799d22023e5e7370a54d62f4351b0c21486a955a2b421a8aab6767acae5e26f0d47de6d34d89ac045cc1461c348fc248d8d395bd4485274ae0a46c95c3dea49c61c6c939eb2b86da4519098290121e80a8deac115a2131f829514f496d9461c142e657452d61af90a12b6266187f8faad698348fb131930912f64bd54715659fc14abf7983ba5caf2fd8615a799dc3d4f63ccad26ea545a3da63a49abcc8682fc84f54badc799d2c32862270d56889c34f58dabc4365e4245292b7cc35e6d34d8a12d44ad3626da71510947b0484893d95352d4326863e4fb45868c344e2a7aa5d9675))
(br 128
(br 53
(br 96
(k 7 12 0x28e32a51350c3ab8ab30e661c54719529054d48cc7509468e43bd2e04b9f613154155a1d6af2dd2a491644f956518a38290a2acc33ac9aab247d2d45692a3529a421689adcc35282dcb685a963a4b5290c334ccb2da1659c760a32cd328c57a4e51ace2a25e51d6491cf421765918d3898d32cca38fce5ea99)
(br 105
(k 8 13 0x9392984894a82b348e2628dd6854349196675cd425e261df2744d2347d46f509cbfd1f5995a5591f2432322a59c4d2e2125c9eb23091479df2707d8ac4c2153510b398fbad46cb04bae48ea6e7e28c9ea429b9192b13651c7dd6f30eb129a78afa0c4d0a1fcaf3ac7595e43993094a8ff0a5bfd22ab1224a95952ceb42abc619d6a39a9131499abac99a6aff26b098a9332674f28299a5a4ce531326a94bfe0a09cbfd32b309ca34fe48489ce522ab1212732348932af08b5f51599a6a1223d9ca8deb07)
(k 9 17 0x212f525a84cd4c31fe32cf34facc27e0e65852c2c849733579afc40d567583fc244facc84afde622d6e49d96b514aa1a0e4251349de613575c1c1d66f4293b1732782bcd662428508559a671323e4766693bcd6e4748ac4cf50ef7a8859ac24a8a1244cf3a38f39a842ae4f55b845cbc8f09189a7a90a7cef91c9c47d3e47c9f4689f3fbad96971ea4564e4bc7aa2a9ac7dd65b83ce6b1747d231872f097c4e2a91d5c5c98647d1352ccc5c94352c9c9189f2fe4e2048d1fe3e1fcc93d65eeb186294b99392f4563a42dea17f274bc8aa6b1f7599ea220e29646c322a1372f16eb925ec991c7485a2a27e4683cec47d0355cde4545ba94fe20e529fd330fa52923574fc4c132cb8a8b752852a7cbf59c9c65a0e0fe90992cb9796727c4294ab38f865276a5276855fbae5a26b2349c8984f9f491226f52964ea7ce4a7bcc30c3fc4e2a5289ab2c93afdd72f0a541515899867589ccd5eb07459352dca5197234549a91d4d54a75c2c4550a0eb9aa15964556ec90fa468b521a854563e244a52157eb31232469ac9d964d60e48c9abac16775a06a315978919d72f9cbd612a32269192d4349f88559a07654148e84796bad5a40d0b3ac52c4d0d24649e26b72068995b42d03598a51df352cef59191375a8e7208b91a2aa312b5292b91b0c9f94a91c0c4553595a8650d6789bae5e12b9aa324ec7fcd5053d616b3122c30fe90c0c2272d85921186619abac9092f48e7282a2a2325ba17132ce85bac6496681cee5a42c8aa42eb9aa8e0eaf)))
(k 9 16 0xd313e3261a8b1964295a60a5ca1a2a50c4dade1aaf13632cab5a9821e69b10a48a7da65d15e0eb9aaac57b0c4553555b4e0e34cc30eb11f339aaad8204fcd4ef99a5c27e1623c8aa6a9f99b4c47d365693eeb65a1c21297839e640cf315679c7cc15b8eb18283c2d5e20e8f057cd60f0b0f53ad2e475e71f69a544d5e65a9154d55ebf10730556132c16185595f0769841c1c9abccc30474fb2c20642627073cd5665ad46193232d3ec11964f88fb2d364553220ef520e8fbfcb9828ab26465a6c60a7e26d32e8c12b4698c161bbc2265f5587d0faab69c1c9b0969154d613334b87d2b582455076988aab5d6cb438172838385ca0e86eb2dc84a26425e623eb71d6af83b4d2a26b0732cf32d440e0eaf5f8b54d475a1315196f510349c9bbaed62fccb26e962fccb41e7622a7aa644b53575972852cd542950515e60bd626304a5859d63044bdeaeb65d0c3ba0e77875a2b1341cef578ef13575c849abd50b659f444cbf52a2a42d0f1965fc9d3775c34899477584abad7220e75d9c75a56121d71f25e9da83135284b62707226a51a69090796ae60a1e689a942e5094294aeb868979e6a51e62b686254a597bae3a32c4ce530720e60929859d6424eb30597431363059625c8175cbc858eb97a822de53397a8a8a650925eeb34c2767d4c91d64b2e2b791161edde3acf35f84365e9ba86a54d886bad1522b131d68ac3d96c310342cadbcd4a32c3494b0b60885bd4968af3ce6b3b8393b8aa3d467f))
(br 133
(br 58
(k 8 12 0xa5c7d1341c086ab22e0e435e6bf11644ce94d91b41cf3136e95f8b73cc75c1cef1e7132128690d52ba5564e4e91d2ab0e98da6d96b508344e3a7a91f41cef0a1bd51e286873d5df3d21220e3a23c87a0deae907d459d7135593d11a4cd1eab26a8e9ea9f65b0423a849224e5eaa122a8ea4222e26a55b9131d67a8f544cfe4d5ff0723e245fe21c8ac4cfecb22a41e961eac19ea3d562448318279cac489d690c7c3d5099eb2c5b91d6091565c4d3ed30eb869233ae8624652d0d6e4dc9ea3c4dbbcbf8d847cf475c4d822ac89a42485d68306b4892a47b4e0eaf)
(k 9 16 0x107071e71321a26a8b83935435e6bf1077984fd36f35f9033bc8989147add0721289bcc3ccfa1c54ae955839c3d3346d072371565ad41071d5287fc1c733cc4f5ea3a54a8315a4f8a541c4d561fea103ecd5423fd1aab10e9f65b04095a1b042af3b82a42485d7073a5061d29b127435d2a53ae06454c1297072862872d83bae26af26e2e4a52dc3ba7c45a2eaf898a53d4b93ac8babe0e2e49a9f4a51d2a1abdde3a41c63674c74838a574a1ac90e94354a75bcd7e236ef17307454c1658b74e4f31eacb2121de438ef57c260a7ab045792d41572253397ac1c2fd0a4aa3a86889ce4c97abac77931424c96587d83c54989274855527cad262f3829518689927cad22739132f317ec996a2a2b489a3f3923e9bbccadba63aa5bc89b3d4649724a55f070d2205ea0d33745c949eaef57b049aa3a47e5a4dc1c5d2bf1e655c7ea2a50c93066e77884bbd962be0f1547a8c5188da54a3478c13ce563cc9f0ff35adc14a6b3cdd6a309cbfd5651a3e3e27c1471d4354a28ceb305eb398985b8beb921c5792a52931505494a60a8ac4c57a6a2bc9aa8e1a19241a8caf8abac3262aff26a9891f44e7295851ccd3f4e6524ae2af58389aa0b1f3fc849fe27deac126a82a267a9ff07226848997a93751d3d54c9f7fc5596d3))
(k 9 15 0x2fc479365f9c4ef21a4789b23e3e83825549174737aa1ac95f8ad475dea310d2b55e8d846ddf0716a2853ec15587d434949de26c7d7cc7497a0f0f0af4a91b3ea7c4390d57ab547130ad8997e44c64afd4610d51a6c4c946bf8d85594abf21a4fa1e64a8e0eeb15e44cef519133bd5a10547cac2949995bbc3ec4d8226c28c999bafc43537138db0c419362b66b3ac54d929b8f8c326dde264b728d4725286ab6260ba9913294a1aad9583fd931f2260ba5192ac98f8555f29528e6e9b15a2949b6490d9b8f595a3c52a262b61227a9f7f9297abbe3623c5295e9511628dd68314a44d5623c9957cac94a26525297f9d60f24aa26af28e6ead15a5b89923d5e29709296f50d64188eeb51b260ed313e9a883ceceb23675d4c4d5d67aa5a3d636326133330ca896f134b864c6c84ccc4da368488ea1e9b1a6a3135a8f53fc84987351fe61bbc3d68e4266a7fc9d8227d0f10f4be268f909939df6b10d545d63bd874713e0e23cbae1e8ea1335085849d6265eac95183d47c9f68f1322675a131f23a4d5425b9921929b3ad5b2f21212a51b253628c8fa7dd6265eb1b2127a864a8dd70725e9d89b2849ba769f309371f34715b2f13e64c6e7a2b49ba3e9fa9bfda6cb))))))))
(br 130
(br 86
(br 73
(br 87
(k 7 12 0x4550721a314f72962866bd2cb384ca64b030306d72745874c553620f0125ac50e996a4f15182598f92cd6b29a5c4c86a7e7c9254352d1f33d628c11730780859c74296915997489ad6522cdee24e2a60eb330cd38acac4794e4545498aa726e6e14e9eb14f71825aca5159585aca47c936c518a4ddd3158991516b2983c6c50e7e2569bba62a1d31d11d74cdcabcac74aaf1360a0f0b)
(br 105
(k 8 15 0x8bcc4cb3bc32e2b0713e27cce454be2532f41ccb37cac3cd56959361f5971f07f4259647cc54887fb2c404f72fcacef41ca0a8a1ee7e15695bcc3e90acb988cb3fc65d160e28c3ad15831f5c84a637071458392960cad862ac1ee5e4fe3f5b11f9892547d8283d2c1fe621fe7e3160e4a5832b6b914849fe4ac5061a49c5f65c7d726b8c5528ff35c47daeb71ae17e5677b0c7b82fbcd1b8fae67e21247d36cb8a8cb05f1fd732b11b29c7f9ac99a8a5f07f95b2d731f23e95b5d820bf1f28a778dec31598fa2a94b5c4ce4a94bfe0e7111d8685c97c939ac4fd729b8f9de26d2730452982b99584feb71f40c6091f5ccadae5b1962953e4791d27e47d3f98ae4be23d1f32e4f0b)
(k 9 15 0xf324e89c2c3da0eb925646e1a4ac8b257033de62117134ac116ef93ba429e564de271b8a845c6e0ec3095cc5ee3dc3bc2c9fe6f1541d863dd075cb2c9f9077f92b3a4479ff4381848d0deeb32068da163dc7c8ef9fc0d3640c2369b4267e6d11f44e371523645c1c8991b0ce3fcfd361fd220eb1f5c893a3ef343be55608784ccc5c87d2e4ff1b24e7790e8b23e858ff2e6564ae2a2e5f2f765879cfcff2127fbdc7f8be424de4251f0359ad47b8ff4587f5590b22c7f895aa649989f2849fd964fc8fdec8f9d25d52893a261d45d859fc4c5457b91f25444c87a192b2a71f93893d06167505f8fa34fecb5c83fbcd036b846d2b939bc94a6632dee8d20e89a668da067baa41762610647cce568d9ee11b3a91c8d659fd86c108fc6d726b88fae477a5649d1b8fdec6297246e3f0d0ea2442365f8fae51ab55582ae3e2ae4ef340c35e7e7b880bcc8fa034393cad660afca6367124e77c2499a368991b0de3d8ca3e8e24cd452fc7ec62dc4360256d318f97e4eb91272268fa13333f90949dde8765a5c2d62641d1e06d1c50ec124e7cae63e40d13778939e71f13e79a06c16b845626839bc455ae7f1378da3c1d283ccd16ef618f93bc22e52849f3132527c91f3be128720e60831c7c43bbdf2b90de304f93f91577b0d96a3)))
(br 98
(k 8 14 0x2ccd3040aad0e0f234cda810f28d4dc4c46e820da9b23652ff10e479414591ac313325d5618259ba496bcd8e31cd346d361d2b31d23fb4d5e25c46d2f1309fad516f306d948f2d36b845b4caf1f27f61d643056616a810ba7f9e55640c74ad4a905bbde060eab527e2685b1c166e940830ba47946b4d36137033cc3cb4dae08d2d9e43dc7f4d87545aa58731089a6cf36392d6987927ab5599132cc31c7f74b4c899aef34f8832524b9e669b5c46c8b5a91b1fc7ca2d3e46d33167474bc4c4b98e69bfd5623c8b22a7f2bc2e87f4daa5867d10b4d91349d6646d2d136698f64b92d59d24a78b35a88fa26c730cb3226b796ba45994f9689b2cd6b2946a442a245c4c89bcd8e30d5e113a0aad8224ed31a6c111f2cd0b69cc406da4b4d0248c55d2a5)
(br 83
(k 8 13 0xf28daaca302fa5c98a8b07468974c8309fc2da154ad31a624a9885b74972d3528479d422c7f0db09409fe8710242cda42cc238a9556c11e628c45a53033cd1a27f1b0e212e711d5722871b6bd1c8186325e86ff0fe3bd0b45a0556b52367b91640dae3cca190b4a67e7cc0d365493141c4360eb910d8385b27e3e42e9e89a9440e6246e7e8ab5da6b70d3988ff92a2a2566b22ae935ef630454c0c60a8ca5a56af22e89a560b6b729666d3a784de5303131a5c3c295a660ccc579a72b2869b87f4a53d95c6c3be668da5715238a32bc97b4d1b4061a45d154348695b52e62a1c951b7bb0c7b88d9ee995488da1e8d4b8f9519316988b103093dca34387f3dcc110e46a8d86cb)
(br 123
(k 8 11 0x2dc459065bbcc31cb7819e69b23e2e536d3094a5ed32a536c3172097799a66f3fd3661b2c4ae165796e2e423cb63dc7da661881b1c92972d308fa5de681adca1a6ec34d86f3fcb730d96610832dde6518b913b2dc7da661829606c714a5cb4c435e68d87b3e4a5a1b0d360f3989a69b0974c8f925d6eb91153e54660b0d967f092a56c781946136b7798b90a55c8b95bc7c529729b699171e72f50d8612e5bae4c36584ad5e7f8cb8fd0c939278fbcc3cd1740e62244a5939fe84c95666b)
(k 9 16 0x2a2a0a94b5116b718233b2c3054a2dc4ae668f5cb4c424c1213316592b2631379b1c4d90769abc4392e30ccb31c83b4cfa18ec334d1e43449d1363bcc4595e8692b47b0c25cfacb1153ea1ad321863a6c4b98eab18e26d2ecb13651572d38f860c7434e7ab92961632c93acc698912d5673f1466995f07186c12162464e4d89b698d37f9862bd6e4918e5b9fe57915618b7266c313657a0459936489868dac9e45999626cc316691698d330cb357a64659e6698a331d4a18ef334e7e10f2723ed30af9ea5b0b60ae4d7010af35ca5518c7060b5d0252a8c338a56096e1d28726d6aab8984dc7cef2ce3ec4cd746d0711374982264e95296e5b698ef1de871d235ce9898a497474a96562944d91e5d8dcdd863fc7f9567d30c871413e53e4d8a91529b618ff43974899fe6998631d0e4b51b1fed33ea659631ca314a60a0eab16e44d8ef30c75ca2a50c95a3d82c32268389b8f860a0f593c9074c972d322a286c16188aa524cd1483d650e12d34d33151ff073e887a3e8992b47eb2c120e47d82875cb2e0241c26d31455072e9132128740ad40bb13ac8ac97572c106091383aad72d320e60abc44de6c70995593e31ca3063a3e79166b2c1159608ef51c250e4d8565414c4754f847e7a98d651ac12668dc1d72cb0f68aa0e57865cc469c1d72b7069c7d13ac95115644da74174889b4d6e25689bcd8e31ca320ed35ca96167f)))))
(br 70
(br 96
(k 9 14 0x15124c890694f9e66ba1ec52663dc59b161e8590b315019acac959ae3fcd762c6c404d643cfe44e12156599970f405fe1fc95a4d1b1ee3f850cad9f0f6190f0a1a8d9f1b6bca489852b1529958d32cc8db3c3a5fe89b153e2cc5cb2c44d563fd66c50cb61b3e1e31428e06cf6b93f4cc32dfe4cd43619af0f80c9435c6bcac405727f9af1f9a880bfcc3093619013fd0f130a32d6262dca38db5e5223689a7c24e272b40433e0618aa527da6404cf51966d792d7431cd330d4a33cc55590b0a52e6172b419092e489109309130b10985b3c34d13349d2c54f8c319e8f98aa579889b0c9392644cfea50b344d2e30d0b16f133f86b24c7f69ae602294b323669d5c1a69f5b8f91a6b9529fc2263e8089b91692c6d9ea36bcb4316b220c47e168da7cf30ab2ce1e44de68784823e934fbcc899e6b716ed310f54926404f343d2e23e971123cd9f0f2628f9fd3ecb11b6788dad493a267f11f0f8589f0e6499a72b43c49bce3eab1ee47cb627d6a12f4387acd7233cf34043f91e599ee2562866acb67c3d86126b709f79ad42d9138091f4988493734c6d9ea310135926b36bcf434d130fe63b2c89996677f8a128cb3618a36b879aac51a1eb3172cb1332a2c789893a66b935de6294a5a56d727ab9698c724e6998eb965a4e3e32c1067f618ff65d0c659a68f0f3558b96584fcb6b969c7c898b727c9728de628da6d71461e73f257273fcd649ace022cd1f10647a0254a1274a94b094b5866216e1ccbe931566989f659feb2b98591f08fbcd2624d5623693a4c93a3687d6596b925665850caeb2c316a46d46d70acc2e0242ca9a8a959f1d)
(br 90
(k 9 16 0x5b90129d47130a75bc0c628b75399e1aecf51c6c2133da390111234b3d4a2256ef319e1af1b519030c598c4d1b226f95b81fe899af298daac87acc6ba8e0e4a5492931f41c2ce531324e8098a24e8dae5093e59f6179859c0441cf9339168da4c599f2f7069165ea49cf746d0f5cb3d965d09491284c4c28c9ba19af035b840d6e9b2266ba3e18d03478d767aac6b8d767a8e361fe974cc3fcd78d9cd1321e4a516b31ea43e266ba8e0e1ae52a3a8909fc756f292c28594e6789eacdeeb914f09799072cc7ab3c5907aa5d4e21ef5679a47f9ea2571b256678ea2425d9e7bae5967111b236b92692180885a2687b2d1b0d3073ce5232c65a16256cb7bcc4899e6658cb3cd9e8085cb2c24d72f37bd148d8b979997358683cd4e598a725653a5ccf2cd96690cf65966a90d7978d78d9e7090b3798f765ae67a850c52e31f9987aa3e861077aa3d263d4a526cd75190f31c3d56eab126539aea38988f3141432dc756ea73dc51b3c28d9ed781893a068f206a359867b5c5b5ae09b49ace3b2923a5254a8912746e265863af9059b3e7e14e6bb3e362cdeeb916626c49acdee3e487acd4e29c93acc5392746d46d767c25e633cb3136591071eacf1eeb3949a47aa4e8794628cce3d6363fcf57ba248ebe433e3624cb37bae59725136518296869a90f3ccd7a8c6d5665867424839971b1133391632d078dca5261eb0f1254c52987c4c1ec8b879af032264f612f327a4a6267a94332d0f7f89b2ac8b28daf1b5384dc0c89bcc0d31b7f9ea20e9899c8b89aac8790f45acd8a4f5314a495a1e4267e3cd0f44a0e4d54aab04dc3e62cb24e40e7e458a787ace16e9)
(br 99
(k 7 12 0xcb44cab1e665aa4929e6b30a52e42cd6f13929d20e98ecc4f92cc7cae5971f1521d5725989bc749fcad1379c2c86a3e958d330cb3928a924a7cae4b3658b3186127315cc352b79bdc81895c0e4a30dd242c831532b15b87a4e8592995acde6cf14a40c2ce4b135b87ca945287959c4de61fe7a89789aac878f389acdd2c5)
(br 81
(k 7 13 0x869429295198935799ae13665cc50787a9c29de632e1ef720e43c79a0e8b4954b0121e7991b6b850bbc79a1e3a636a721ecb54879a6d073bc0e35174912d752b3c4f88f9ee85c3c9714a8f14a9f4490f21e9121e8721ed753874c2c489366b95152bcccb67acc3f8d7499311af511362cdaf3d53835ace022cc9b4b8ef1de4188b53a44224a777b0c4189f3bcd60d69f1093da16ef44a9666b7)
(br 105
(k 8 13 0x1070e9448e949aa4a51d24c88f224e93dd4aa71123cc9174886c1c35cc33f8f28f13ee95392b0f3250794b6026bc1c989866bbcc3ce662568fbd4a3c4cfee955b143cd564d84897c489c49ea14245564dc95263cc244be3a8ff0711e3fb2e1649447d36f31f24bb2dee12ecb12e26c8fa5e7ef309990a4a24e5b078087ca0e910b63fa3c244de9924a4061a1e6f99ea154eb914e47892a24a76588b90b9fa9c36922c574895a0235cda8920248a9c3c8da48b160eb320e6b89f3ccd714b41d5b3b82fae4d79f8cb4fa4e3e40d1b25f132364749135e9635d1b9fc7c44e8e47de644c9f94b1f8eccd4e4950d1e71f7b8474da3fbd43fa3a47d3141de6b913e47de68ea9498a261dca78f83fcc52d8396691858b91ea7f25c8f9af3f24ab310b44e5a4b67e99c1e02b7)
(k 9 14 0x6ba26718391b43d1374aac267073a58a1c4e91d23de8699539014245459e62ba54ac3080b0e0e214389328908587cf63622499a422ac7b87a9c43cf643d36cf10a9379842c04f708587b3c42a4d96b923e3bc47e1e9b899133be0623c7ba6d8644d070e94d93f1f79861a647793eb965adc659e612b5cbce7e26479cfd0f10f4cc7d121e6809968549879c0c749e665c3d4e21ecb1458fa56a38b74cbcdee43c388f2910e287c1c48a1ee962acc559013cd861eef35987bb0c8f877898f3839fc46cf38f850e3b0377881cc62659a0e935b859bdc3dd72931726193343c79bde622e60e7f0be8792b404f326b0f61b3d963cc3bd0b44d074987f24ca779adc3bd9e3dc7bc354ec310f838545ee45a4c7ba9de6b30b94988f17c751727f7b887b0d4e29c7a9727f838a7598b32364f64e93236798a787b0d9ecb4285599661adc2f922405867f1033dd66236f7236b761a9d321e665c7c0cb93bd67a27f318ec2c43d1253895c3d9eb323a8d88dc743bccb998ef9ecac53996f367b0dd2a9))))))
(br 98
(k 9 16 0x80aa4b71865994a1aeb5244a5798d71fec7294915bc944adfe7a8f3898f33fcd7948ff35c6ba964ac114e5996e21eb37f9ea22aa9618c344cd321f414954ae90ab34d2a30e6e15669b5cc3388ff8f9ea43cd34d48dca498a4246d3f949ec3fd13559862266baad6a578d7699742bcff252d7253135594b4fd0f59986485a67183833daf1b0529fe371318647dae1665d89d75e623669a94529a64cd571313379b0c878ff30e3677186cf23646d3389887a7eab34e3e0ff3d63e958c39bc6e6a34cc315f95a8f138a889aacaf94d75d27d01c556ff30e566b9ea2ccaf34e4a0f5449f2af1aeb55b8c335ca7013e6992cfc8d916cf6bad5e61ea59b4c4f867a6cab2ce1e3eabc30c46d56699867d3a84d9872b1a63fe369f1363fd5621d670f2eaa4368388be77aacfab5748879e6ab08da253e50bd449e168d887a06832ce5621e46d3f4b89abc24d4246d3ed7089a369321e21f2bab92b8daadea24c46de669a9dae6d60cf45988389f749e6d3305561136b93f573d48389f749f55e26c3a58eab20e5b9824ac69a269f74abd2a3cc40ba45660e27c9333d4719e8174abc929d2b74892b3d438c1c3e8e2f30499b5eac11864993ee9548d346cf30d3839e635cf30d39998e9f60d6492a0e525e6292494947d57a2495a0e227491c5e6126419a41e687559266d60aa54b2d20634df23d469a7c61c3c9114a4dc699c512d78d88790f7a8879c55e6baac578af48a1eb30a924636c3038d64a9488ab27e4491e3e4e2a56bb4e0e15e4f8c344e1e2bdae48a246ba1e8dbe56e2ac38912495f2a50f952b1c7c8896bad4618ba25b1325e9aa5ac338aa5e70d)
(br 90
(br 134
(k 8 13 0x11b11267bcccb2023cccb2ddee32cf367d148d94635de665cd4858f7102cf1ee7565cc47988f226809aea309b24bcc90add1223b1b2371332c47e3a89bcdf3611e66599e2027f0d2a70cf79996755491b4f441cea46d4b0b14af720e5999646c8725de6cf5c881aac6789619f1b6ba8c6b99e85c1c474d7518a38595189a06b711b4fcb7a0aa2f3449c42bc8b1ef032030b5b857c2e0e35c5ba6c678cf4f8cf6ba8c959227aa26938d8126f75c9d50f40596203595444b936137450a5acc85ee8dae44f6371315b4fe3e8093567b5de6851e68083a9033cd12cf404499665189b79996f75c889a4f1b24ecf075659e6f77cc940d75299679d453f156498ab28d4b1b8f91f1eb1b27f2b14a659669ec9e16e9)
(br 142
(k 9 13 0xaf11657a4d030ab0ba930ac974a555b3e5656c8a9f31351c6c59e5243d611c5127c8a781824c9b9f9ec38a24849124d946a5858a71f3138dadc348ea224449d5fe1c50209b8a9fcba22a4b9127c9cc9b5b8a322c972673123684c5477be411ea94262a5984dc4cef47df25d4983e8ea49d1bb0d1ca1a366f236519164a97493a362572746cba9367b2c4d8715389ecfe160e227c8b2ed644f64e93116a5678175272942e26197272c3635453f8f8a2aa2a5296b1aa35b10ba58accae4ecf0fa564e2166a92e4bb3f80bcc4fde6659463cc44ace023cc32cd22cd02ab143545e6a526240e7e849f2b753894d2d5146d0909b79cfc65a073116ea5929a1893936f3136cb9bbe44dacd2646c4994b030a535e36a312652bcc5c92749b2d9f250959092bd021d5fe8955889678579ae529571332cf30938d9e624d9655d0cfe1fc8fa2435de614a8f55996cf26e95a06799964ad66939394335c4ddf3130d753c0c529aef35b87ad453d22c7aa7a931664f449a5687294241fc2ea4d2a0ea9344ae616c1)
(k 9 16 0x65cad0135c226563fcd794b0426cff3d4f34986bc554ae91663cd0e2ac9b2cdfe1a50133dae21e43d02897a879ba43dde6f952c94799962e60208db5d471512b3a62a11380c1c83996a9a2651c54baab1073a46ba8e2a3ce02a53f90b1e6a50d78d9e685098a9616e94482e9de85c1c5ca02cb11b2372989bcc42d134f9e6e94986bc3c94abd0b0974261ecb3cc14679cd5af1b6791335c959ae7a8f544c67b5d471b19eb09152029333cbacb054c7c8fc0572252cf6b9011272989bcc1af414484ae82898590b24e5228c28e16af35c294a3aacfe22caf49c4e2ae9ae9f424acb3a512428519367a972893d8659e674a242c9d28090979a15260f314ed784a1435e1226274b2dea895b86ba8c87b2c6bbcc12cff44aac60867748599d3091831379a4cd20b94254ef332c6b9424b9094c536b71e65b9d25caac3a66242c2859653936f3848cb2142fcaf85b0572933a82b32b7ba12cb3cc7f9ae26cff35cd24fcb333dea1965999f0f27e24d6667bcc40cf367b5e13250f3498879a5ea24c43c3cf38488da8c3cd4eb76bb0426e1e6b9e609b659672b3cd26e9368518ab33ce233c9342c6c10acf87845a4c818088d92b93d84eacb0d78d89b212bf23ed79f89fa4e6b24d6649d0923693b5d9ef32164550b109859d55605185a7cf3109659d526e93e89b32c172f34f9292e6026b13646cf34f8425d260c2d56750d7518858d78da8cf34f93f3042a59674c55567f0b92be161138a9831b4f88ac6c5595ee915e5fb0449dd2b31fe7a9722e4eacb95860c4e0226c44d1f5cb04b379a4c5190b60828e3f09156b9146d78d828e1ef512a46d26b96588f2e43f8aca7e4ed779b3cbb3d)))
(br 82
(br 134
(k 8 12 0x24d4663a5b130b72ce1e51bcc5f8a0a25564b85f96e8951c6c0a34fa256e59875146d73cd72d320e2bdd24960612eb91aea32a23a8e928daec38d8e92e41c6a24da8cc72364588da6c8b3aaa2a979b3c2e4b730cd397893c0c95b4e4a09f5fa8c87b0e36256bf08354accb716e2a4a35fcec87a362a48997b0c2da85988b71469b34e8ab979bdc57841922895194714f1d15248946bf0ea28d3eb98d91b23695a5a90abc5c92241a8c5cb4e0e19e44a8c10675548a344adc3f88daa33744d46bf0a9266764fd378e8a8cb626c71126394627f312373542ae5e64ac5452759cd434caf28e831d74c2c51896a658630e4a28a9387f96c4d0b5b89725a45a8c5c952f72162e4a99592d89b1de701)
(br 142
(k 9 13 0x74b0c618e21c6a21d4615bb0460972d3097304c70bf31ea216f2d17e59d4512a3898a8a249712749b04a8912a3798b70b6c12e44c499c94f35c8389415c9d5829369c7c638bf31d46226b76982c28989a8c89a56996192b23e95b4c7cc4d820c12a66ec305bb5d47138d8b3236c313b3fb4c1263fcacb334ec32711b9ba2698a8dd31512552c77b1c4c9832b618b72864c863add7254b062631c93b048918e31cee166c73064e51a645192e60ae44853faa88f9673fa8aa5e7010773a9124fd5e1fc81aba124991e8ba89518b92fe3611eb70febf2ccd311f5b9035f966a326e4fe5652d5189b1de62868f9314ce27511064591f010fe4ad1f9386b20d469917e4191ea942423eb2063a3ce63fd66022c299d04eab9608c112643d66af2569fb4ca085f96741449dc5f967270934c62a2fcef57512a374c2c8d90342c9bc6d464ac95c6c38c0c479164188b20eb30b608b331c4190b45b048fa6e894244bae44589b3a8b33063e2429faa25d30602a9798779274ccef95b0ca194650caccdd871b11b153336196660bcc28e62acc2dd2cf)
(k 9 15 0x11507f8fa5eb717e35d6f1b12f16f1b8f8d31a71f42c8fa56f79091b8aa640eb1fa0b0485a3e678b330c59b4ca316661b3e2ae9156619e653d13698a3126d38f88dba45f93677c259e30c50d3b51a6ca39e6b723e59b4def25186455a61a71f22715518c31a6b92264f8cf455aea30bf8fa1690a2a998d913146549a71f79885a3e47e828914635d8715748f31e6f733c1e674c3e62242f37b8bf236b944cd32be16891ae2168da8c69acc28e6649b0c578c354b3e0e1af1b30dd3150a95993361895a7e9dc85e701b69f4608d36b9e628cd323679afc3f9a6c1308d317f1b35c69bcea246cf31ae27cbc9725bb5e362dcb379a8c09ea36b891257075988da7c44cf655a36d73cd6ed34486bc4c1dea389cbc1aea38993361825cac28d12d769c1c9582dd3ea334e3e524358fa9f8982dd4669986896bc6e2a1130722a147072cc58e82b744a446988311e5cb4cac9729360cac4acd61831f8d8b915e549729315e58d468983a7c5f92744ea22dcc72fc89a3f513f8bf304c247c47d46b313b51afd12f385885a3692d1c69a372b17e928b7152b38fbcdee1866bc6c8da3c216ef2a52246d3e1131b6ba8c42d3e2e6562e5aec12a28489b42cc32cd1222552f367859987070c72f916f322642d1351a243bd4642cef608c728d27499274ec2ec4c89b0c49e56f33fa6441d8650d0785828e0e9306196e5da18fa7f899134ede6a912b618609fcc728cb78983fb04c71824ee0ea385ae6032d)))
(br 74
(br 91
(k 9 13 0x44ba61e79a6c8f9253aa444fcc1948d38ab5c698819e6f70f3538f3358f54c512a34d91b0a3878c134de71f0fe549313e54646d1314669c7d825d5c93720685d0c85bbc5087527d0135c4d5e44d0311f46de6c122a9b927798a781828c5636a311b47cb644d1f46d1216c47ebaa32268da3e7f2e8890a2a7264dad36bcf451906658f34d89f3cc579ae14669a65ea5cc04d6216b9216af196698b951a7c47da65190b34d7301146f3098c2ca1bdc3bd4669c7cba910a3899e644d1b698a59e68da8c3d956d38fb5d1232d0b15e9f24444da7013cc8497245636818a37988dc54ad87ba5c7da6d73f8d313e9b2164f91380ae44f90b44e02af098a2b5752d4679909819030ff1f69b5d272d04dbcccb4b8c143d333cd4623ed311626d2e5786b47d4632cff138a91f0d360c4c44869b5d82f38086ba8c819e634e3f3f069b5c9b36cc43cd036b9a646d5ef90af89a37150799a71f5c95e47d1323ef340daec149879b044887926536a31523e5223e42db044c9b5aed35381de9baea8c2f9122265a264e936cc45787b1b457a24ba1366d4c8d374cfc28c9b2bdd31514344d5e06b20cbb2d5cb06171d)
(k 9 15 0x7989b4c8e93cccb3a89b04cc762acb3cc4762ae94991312b69926e933d5e11342de6751e63be4a9333d56c724a455961570b798f341c41cf32ea243dcfa3dd360ba9b3f94e991961371d79b3d520a73de0685a642171d35d365587d475271b21707578405154d95e6b9fc57a9c1031d4d8424ba9108b2e95f0b1231f5593e2371f6ba2442d1b8e8f346d360f734c2dea0d244c6daecf23a4f881a364f9e7093991b109658f98da7cf33e8f94055e49cf340dae9351afc46c4b60f0b5184dc04f742de626aa31470b658d30ef2a4d32ea8c8381763ed379c041468941cbb0b558a32bd0110b579d417546405a67f11f42e5a32dee20f0b5788fa6caf28c41a026bcb5a6894c88590b518cb5489fc7da67b10b578cb2149913265cb5a623b1f1a6d71af3117e47da72551a2434c5793f0b14669c065b070cb7b95e69be52641c55c6c4d952f30ea46cf34bb2d9eb921224dea34c809e6a7438265a6a728dae146f52e434d4ed70d751abc42cd332eae2e4d779835a3e6ba8cd38da7c35d462e5e603fa7cbab965b3c1971343843b2c8d89f8fb4dea2fc5488f974fe51b2c8fb4d7246ca1c4c4a52ba191f0b57893bcd0311f53946d36ba4e7a10b57a24809e628dae7f057972a3448af196b93fa7c5495e2bc3db5d46cf032cfe5d8591f44ccf32d5221680ae48185c9fe2669b5d461af131af0311e3d509a1c2d5e939686b224658af35d467f0a357c2c6594635da6a71e6658cb28e160e6a769a7c8590b32d3e3a89f2bc6ba8cba28ccb3ccdecf0bf40cf342cd31a65194217552cb398798cf81a8cd36b83fc2c6988f85a8c2e8eaa95c9432871318f032870b57a4e3ac1))
(k 9 14 0x9b25634d1b6b889425593a61ea728c4d92e51ae443c69b5d4e518c12173f19cd7578d759c69cfd6e16ca343d66990d72fc9fa1e6badc69acd321cca1acc61a847791b858e9265a6a7608879eec310f538c33aadc699eeb58f7a1a5e6592b8da4d526d1866794627eb7216af14687acd320fe87a6c67abc59a8d7246c6995e59a642dd86a11d2ab8cb8da7d825d15e18e931fc578d2894f89328e26e5628e025d5c8b716e7f044cac9f28a4d524ac959472de167f1222e448abc858af7bace5634dae930b32dd064f9ae8921641cc169837926b96591307fb38d39fc2d6e0bf2e8de5b9ac7b95e9359c05332d22625e3616e8d8b983a8cb3172d38f861c6c3a97221f3d1d552cb7b8bf166e916615e69a4d7307096a629131c7f2ce8eb709312675548754c8a94fb2e1642cb967c3409135d7e9330ccf518c37487ba0ebf27e83abc69a0eb34c883aac40556cb30c65986992242fd32749d5527d)))))))
(br 142
(br 82
(br 103
(br 116
(k 7 11 0x8b61947233cc1124b14628e8ed71d5871b026d4b49d46b3918bf3bc5f851a24911d587378d8c11358dafc55d4693acde70915629de628698aa4a1a744495b4ebcd670f0799fc46e2e4f9dea35f90f22c4591e4ad4341aac4794341a8d8221e9d12293a1e8b11248abc22cd698a8d670b)
(k 9 15 0x4cc42586c72124a9095fbac8492a14b4ee128ca757f032066192a42c92c0c1fceb4e96b0d5fc6c1333ac559d75181a757e25677c84818a986afe362bcbf143498ef63c0c8d895bae022bc93a2c2fe02a9a5845a3c45bbd8e31d36c397a641dc6b4990941a0610f45b5c95a0c84a066b6181c65642d17031524050b8cbad2a42ca1883ab9270320613b50d1f03398acc0d0b14381a171942506eb5fb0435c4589d7583f9173763a3d8613a63ae480b0481a56b5498ab9fd0f2e5362d45a895c05825b0936096a713582ccc785cac9d8eb9b9434fe170d0e24c85a9726b26e95a86c32ec064218e4bae4818a78592b29e02c14a8125a89fe1b1b2ce8f86b23e562a44ca761a4349a93725465378489fa0e16eb24a1cc6093b2b13a48cee3218248a0e162564264a9d2d4fe54c0d7ef310681859d0c4c859d0d4f9cc2dea1e6bf1e6b30716b9670f1063cc59ce4e3030a8a674f7994f9c87125460a0e870b8c8c32cc8da72d71924d8adce4adc6dae3cd667110b3cd665fa0e1a0de339f489139305d6859e6712563e3cc45c6c61939759194cde68dc2452d828dc2e6e24eeb40d0b22e81d0c459d62a2a5afe072f21297a6e24735206b38c732cbea235d4f187374590910359e12bf0d6b31ae5fb0676f3809031fc9b0b318e9b878d72ce07390b3c05d6436362a2bf81b244188dcd52747d1e2067f5f93549d66167574dc2448d1e598f348e0235cb3878d72fcb381c664a48d0342c5fc6ddea3))
(br 133
(k 9 14 0xad2265fb042cb19585828d91f2cb139ca8c28d7e11556d46bf15e51acd12e917e1094da26c756863a6cd35b8a92e45cc4cbf60869adcbf749d415e935f9373bcadafc6395e2af190d698a2567395189ca86a8a028aa8d5a2b29314ed30af418af49c4c8dafc1fc835f9012751ea36085194ec108f3bd46af126212505de8927546bf21e43d3a579a643c9d51acdd3170ef5b8af09b24e86c711f69add2a11659abc3fb1c639dc1fda6b98984d9271b5f887acc59b4c599dc27567277487f43c639671f1168b89d1ad66af16e2bc56e769d7490d8dafc19c419ad6eef51a6459d2b8988917e7f226b52bc225de4ce26212750d6894ab1c418d624484a0d12a322e63883518b909d41a8d7ec103fc4d8e1df090feb951ab68617222e712e63ea307f6383fc5d821123aa3ec72bd6e2bd1f51c4e7222f432fc5fc342fd2112256a8e86ef8d8c144cb3122578fed30b320d12266b73a93a7716e608c14ea342be26778833bd7ea374aac9f8c71fd0fa18acaab3f958d33044798269adca195d95b1d2a1fcb30a59ad3ec78984d91f370b3ced0fada6e27319a7acc52d3e11339a7c4c3b9a65b8892329d59c7d4626e9f23e89aacaba1ea71a623e9ba7f653f8832cac134cea28d12b710f4589da7546b3748b5244137593a67e7f1019fbac4b66e1fe7ec727e27eeb224749567f5491b21a8cc0ceb4e84ccfd8e771524e96a63ae444e9646c89d2e6e4c44c4d733a787f224849d2144394f9193a4969d9da8d7ef3)
(br 128
(k 9 15 0x4d956c712e26c7f638610c2eb57c4ca28b955859d932d51676a3081c4cea1ac9b4c91355adc819862ceeb40c818176a35b619619dc5d4631c75856cd71761c2426d8e4ed46b91169d8c328e2ec9568aca8aa8a8c4da470324649ca34ceb6959272a4af22ca3a583ba2ca36383fb1c358fea34db0c26d8e0fe35a3d8620cc328c4da4e895fbad332f103264c714b24eaf4c9ad864ec2566b61a65d604da658eeb4a899b0c578abc64ef1fd3a4796f030ab8486b2763246420cb34ec9d32eb5f8a5933231098fa4eeb0598f4599b49d4ca2e3bd570351c9448ca598f2b2569945c8ba8d8611e35caca72b251b5c478849c4d6bf818bf2ac254a3a1c242fcea28c35afe762fd571912a518755faa44a97e51a65d6146b8a334511747cd7548819d5170feab5c89d4cd4445a2e558c72dc2e9fd335989b04183192a5d64cc9316e619fc12b1fd1649a3d8e04347bac14384bad1e4d9fd872f0fe545d7132e81128f75b0c47b1c4b58e515d71316e4493f275722ccb74cc84d63041ad2e29d16b70849528f44cfe498eb4ac8cc4cd6c74a85c982d712653cd66f0939ad66276a5a4e6b1829316a60ccdae9f0ada24862d4b926cd649a3c97860d2d3b6b8b79b9fc2d4c12de662ce8aa8c7d461135b136544fe2e56a4cc7f5486b60c0c9da7e15fa8cad3f3f87f13a48c649f8fea93bbac359521126b3fb1c4ce6a47d33a893a4991740cfe47c56ea32f24a56ea28c96f332121fd833b35a8d7ef3)
(k 9 15 0x7fa12e961a5c2ad6eb503fc4ce9618bf758bf3a556c10f98992f25f253bce984b4c978952fc619825fba6124bc60afe063a61ef31133248190f27e26c122679a3677ae5461464fc4c7f87f25c77a8e26b9698748a93a626c155881a9cd7132ef1e7212961ae4360c4c7c86b778ef116494d67f6b9173cd1ea361840d1b4cb0c46d27609d2ab27646d255590393bac9283bc642aceb2e6a21de332581bcc929de89a06a35fa74212494994ea8d6615a749436096e2dd2f3313a4d86730460a75570f09b2ad6e19c54b0526c71514c8c15455622f4b1324ccc78b957511572d448f90ab7c9df331664d9570f4ea8e2613abf1662752f5fa64ad07f9cd135f83fc4d4e0d72f1531349b0430556226389514264ab312584afd124bc49df2648ab84c953aa37584ec3428d3b1310951a27250fe5c96e6090d45c31d724258275265261fe9928c7fb053b2f182304b7538c13a93ae9699333aca8a8d130b3a89465fa7e2e5a70d0a34d874b049fa241d27729d829d5589ca744ed3aa359c3de71f03faa4f9898c33ac3e582d31d6425863e477c25a66149c16a5fbae3e778989f33b2c298a6626a39786b8ef4ada661cbc93afca31f23e4c2544f951c4e361871b212d343c5558669c9c3bca28ba3e8793b5153189a8dd315))))
(br 90
(br 81
(br 103
(k 8 12 0x498ce891374796677c241665232d523051247c79accef849f443c4963679c266a1648daa43ec24ba10f9ca24a9101b3aa292c2646d714e7791a24d1232cef3e8cb0fa8d7595ef910979a3635d2a2fcb310f40eb247d0da8b5ce242c3cd43759ae8d5390943442eb2f5658711ae659fc819f229cb384a364a2364491b40d0b9ec25de6916665842cd2cb7a8a1a3c8d88934b2dd61c444a9d5e224469254a91259d1738bac2968d92c0c928891127186c6daec9)
(k 9 15 0x45432e2a44aac42460ca4f35392530442e3e77c2512b71723be1294865c548f996eb2e82deb6893ae4a4252916e85a241e6bf32e167d60a4c47c7f3bd3a2755623f2717e8fa2647d13659fc8b956ef4989b2542bc8a895bbe42cceb798b32368b9e6859df093e53a44c79b5cfe44c89c947cc6cf322645cf385b041d71f404c642e52cb1f2819d650d178590b89939454f977abd262026ba3c47abd1f0d72129f2bd3a11ed71aeaf449c4579398f89f22eaf899970b1828fa260d2f5659fc46d3944a628a9f2ef5591342d290ef8d879afca73be127322a949f211b35a25deaf2024a4f35387b22d0346cf3202ab44b5d6e811de42d965984b21eeb5388da16ef23e8591f80acc43d1f75b2ce647c8f202449f2ef0c144acc8fa1630602cb3e82ccb27ca7458c80a16cb478ef5ba2422e1e779093e4dea74d909304598711d659948713bc59a4675c961244cef44a745441ad3e3fc25e63ac3acb3c8cd63fc264a2a3233ae5e4a48960c04919d63ad1612f79c8c87bae1223d2f43cef8da9dae8d266212eb8fa2a44d3313975c7d1531897a2c8fa5f0912f40abc32e2a7f21e979398f8d745a3611340cf7012730b57a244d99648ceb6ba76762cc759218da06d721e75a3614e8aa1f67898a1d9e1643d2f81a6cb3a2a7588959abe521f2a71d68f1268914e2bd12b3206225158d89d75b5e2ec9))
(br 121
(k 9 13 0x2131b2270f40c3493e2fc694d90946bac3ace232c2ae12d72fd3a17f0395ccc24a899ad6644cb312a89be489bad4e40d2514e3fc4d563e56e05d166ad0ba56cfd370309b4aa5e2dc8da6d7f250fe5fc4d27291d62a28d8989f84991b518997eeb86860a9c468f644acc55a74608b74493a9587c7c26cb99f9d62ce424fc9f9434fdd71f4a8174b949cfcb3304eb5f8c1272eb89c2c1ae9f2acb72e83053f5bca44fceb9ec2427d8eb935849cfcc13ad7e1666bcfceb2241d73d358a735d2a4fceb5fc25021723acb3498fe5d14e1fca76ba542de7e608b21265bb051235c35e7e27cd775cf44b9172f84847c0c56982975c9ad1b01216869ae32c8094381a3cb32e822d4e4f521212714b9d40d27d9ea7c9e86bc34b9109389830132d2e25c8b0d2eb53a344064e75873203273ad1a93358a9126b9206859a44ae06f94a9591f33524d7ecf)
(br 101
(k 9 13 0x136599729d1233ae022ce166b21e43d4e85a542756642d364043dc7d2e25c8b1170f1f31b21eafbad4f1322a8086921680a351250c80ccd133e65209119e3e89404a188a9a4f98da9cc61ac8da66bf08b4890b4dc4ceab71d6898a7258b34cc4ec4cf61fca7404c6113455014ba248d8a922b01999fc23e468a87b4b86325dd69d9d89721e85cc515047c953aeb2ce52c911f8689cc7dfe1d73d848a5b04eb8083ae3e952fc306024250175d7cc6424eb42c84a6226e2a7c89ec250175cbc9b93a304ebafc4c305727cafcea24e75c0509060cad8e255d64849295a95116bf8dbfc4aa4246d7f0b07f2fe665448b0fac163860bfcf98d95f75c4e529310b99a4e3be364564221e8921e85cc449c5487a3ef94a88f8c147cff3311f126ffa88932168d60b1c3f94e1fd3b0f0454bb2b3fc6e26ab10b9990d42c458d64b97e7526a3bc7f2eaac84a4e4e15955c2c07d49cf5df0917f0d8d85d2868fa4a95878631234b94e6b0a787a543e4eabf1094065e4aa4dd6cf)
(k 9 14 0x67acc599562cd2624d9f030cf81863a6c4d8af4eb2457a4ccf97846c2433d3af93252a5fbac5799e22a75a4cd71d6cf09335d9e8aaad2f35853bac7ca4c81b3c7c8f96787d2bc6749aad2a33c98a2a7c99e935fc6c4994342dd63ae066b84fcaf81ca509216c959835e7f1b09b9fc0d561312470164a6c930af80926eb978235370314eeb0817ca4c848935c8937caad2a0d74f90b57845a354eeb27229df24689d29d929b1924eacc11729818b3454eb3e55e930eb5393a3ae162cc59c943393b570fe8ba074346e520b71b5c8931369d7caae26ad0bf35d9e4ac8d08f44d5e12d1713d46d72755fc2d2612a5fa269f0a735846be52a40d0b5fb3c4a95e2359e5390b89a4dd624e53a168122e31a4c85a062248789f75a742f93e9389a356624e8d95f0b08d5c95f0304f2bd1259d1f1264e94f433f8f922443e3eb94687f15e3fd5c8bce6171355b04808d744d4e11b94d0d1323e5797e174ad2273908f57b04eb0b4988a912c914ef94ec7510f31e3e3594e31c8a9f2af49ca45fa2617f295385fcfe03030c94e5121b5314544e51a8994889ca43891b40d7e890d689ce4eb0b4d9433bc305269989b29c951366d4c41deaf3592a89306870b136538894c5df0308b42d122968b2bece4850b98a2a40c57d9d827cc4d56b7))))
(br 86
(br 138
(k 8 13 0x95b0d0b1f3130999d73d28df213334cff3d4c877a54758ea3e4fa264f93fc4c64a8eaecb25651884bbe7a89c6c212d7698f90fe9b25689ca59645c77a5689ca41fd364c4d7459268484ec4e5275618f94ec77a27291ae61a123bd13949d56e0899fdd669b1c2c2ef7f877a568f1ae02c31de6988d93a7f25cd39ea4ecb4c832cd34e8d33fcec95a27291a615e69a6e7a93a6424dd62a301619a71764cbc2dd3189877b4c24c8b9bb0c45da6187378da4681848ab24451a6c9e8c994abe16e9)
(br 74
(k 8 11 0x1a651982d710360abccb0c1658d751832d82ff698d31a6c132dd71f1f24f834d3ed760840c244b93f1f6584da8cd311f75b2d929d0755793e34d6e23691a8cd314669a6d921fe3e5238790f8fa6c7c8ff47cea47de634d32eb65a9c699e615f4334c2de868fbce7e26ca323ed3035a5d6e63bce46608af09b1fd32c71a6c975c0447da663869adc79b1cda32cd328c3fd367986d65b1e6234cc72bc6395e9991863a7c6998e32cfe8d1433a526af608af1e62ae86c7325d70b)
(br 58
(k 8 14 0x759a7371369bc04405869d1729cc2c4d8eb9b891b4ceb0d31364cb0e465b96d4e14e40d0f0ff337c847ccd0f91869a3dd6c34e89f29c29c8f69ae441abc9b858af116514eb578c132ceb4b9c457a3e46d2309360c0d4e13ec1196972be025b0da758d33ad823ad5f0b1036199618635da73f206f9ab8b932c479fec3998cb0a78cb0dd69d35cf435d820feff658eb18275b4e3e34c48da648d865b06d305a64b869a474516d5e6b538c7304f332c0d69323d82c318e23d8665bae020c169a4c265d6cb1de538819ad82918cb2028f75b0d3b2f13343c971fec79895709b22e16c713b0f9184cd869d7c89cc2c29cb69b93acb7583ae3ec10759a69f24d82a7099b0df20fec334d8227b1975a764a2dc69c8c4f89f3fe02197332bd26c119680926eba2c4c4fda66098e12369a9d86e9)
(k 9 14 0x196c92dc75b0c65a3e998cb75a4c869f2a7081275861864a596f94990d47d92a30b34e8b385ba4599d6226b332e524fc4c9e7233ac2be7a1a72325c65bad1a4fd2324689d4474ca59255538c91d653875b0cb72cd1a4bd92791d62dcb613e8cab27959865bac6995eb34c8a1acc978afa1bad926b1463ce7e0d651b0c28d024cb2c2bca3a18a365b25d66580d141d6d31035799729978c1166af89865be464bac40d8230ccb7cca5463245787926491a35a72f06bc0da62655f3d1a657881609931313d4a502464ef23277be52630d1a3e592a3538c71e669982325d629657c8cc13ad4e79059a46d33ad92166d31322aabe7a2bcc111a4c992eb979ac648c975a8e02264618eb69b24319d6324eb698c33e4eb3f8c3186246c3819fe992acf43ad5e699964a4c148ceb61cbc167032bcd31fef62062bdf33dab8c123eb3879d60ef1fd86f913eeb99c4c30e32778931dec31561fcef61915f23e4eb64a8d3b25))))
(br 122
(br 78
(k 9 14 0x792fcb915227c85a1ecf5cb2c898bf5483fd133fa1ecb0fe87a26c3186d35cb046587f24da61a699a1f415581feab24e670b5fba41de758eb92ca539618bf069c4ca39cacd9621611f3fa16ab34e2644c55c2d473960851b04bf11785acc1fd0f27a51c2c95a26d360819e170f59aadd2811a61ac23da64bc8c87b3d963ac2e4ba35b2c3fa4675865c3d9ea361844d0b9ca8c358eb89a1e51b2c28d9e257297fa2615965b3e1e34ca32b30f85ba5668d029c8f4bca391b4c5189728e4642d0f67b2d7219675a162e5a66b1721543f9f55669c4c858d35c92742cd33ea8d8248c7fccd1b43c236879fd972115eb0cbc34d720feb92a59634d4e1a6a76bd2c1f4cb3f830515a59fd561df3d5794e1fd731319653867965de33d236ba8d862268daac8db0c44c8ac6c90c9cfecb21642d8267a8c89a8693851c6e16eb5f8399aea33ac9ca870f17e659d2a91d24f5213a6567592165c9c659239286f0fa9f2be2644dfed308797dd234ceb43d5634ceb43ca360c2d6699)
(k 9 15 0xe932ccf2cc2fd26678ab30cbf74a84518c910b5f9d59674aa428c80b4c3faa58608ab2cfea912667a8d7e216cf1a6cb5991323674c547797e749470b40475a16cf57a6451865a8d132261fe16e9558ab33c755085f946cb1d55234c69c54cf0ab2bcb39ea263ad7e1071751c2c5192b15e51c2cd3acc0532c11a62e4c98d848d0b5c9d667abd322fc44926b933c454eb33d7e99226698eb34e4a22abf8db25461528a9a6c7748a717e24d571524e2ac938da1e519a60ea44aad8f0b0ce87b3d9612651c6c63a1e48e2acb06bd2d268fa02d30c71471f25ae9448a714669c0646174a90a335ca4c906d51a6430845cdd3b51ba62b130a3448b3a7e710a3b3a7e5d94915146895581374ba188b89b1c44abcd33a8a194689146699b53222caf34d3f74c2d6e16e51c2c34d4e22f0b51ba4498cb34d7234dd27507d2be262a5962b301758eb0e6cb22e4fa8e164541f67a519730b0b7acc05a69960a545c966548c32e4b36998e0539b5a6b914e6988da9d52c310169acd32156c7099a261d63697226d353b0c34d4e6790f34e16b3748ab12e67ae4699011d71343d2e63acc43d0b74aa59634c659df1b18f130c7899a71f11689a361671369a9c48d134b9a70113f748e90a974cfda61671363c2d6e08985b1c46ca89673be7291c4c2667b0f539173bceb48e02c3044c4e3e46d1348d4e48e022368925b67132ef85adc92a26273512724ccb61627c92c7e0227b0f4e48f931879226bd2d4eb313b11696c8c7487d9c893b2e5b0b5990f61b3d468d))
(k 9 13 0xeb5f851bcce95993f0af51b3d9218646d7e9919e618cf2324cbad7ef33a42e4e924ebf678bf75b2cea1a6b930c75afc4b9a68793f3ac5d6182ebad0f5985d0baeb5fbcc21e5cb3e5e102eb5fb2c46d923accf17220d9ef92e8c3388c308d85accf916665986cf9ca8e6a1665cbcccb4bc599d6bf12740d6627c4cabd2f9192349c9975a8c2ce1e48c3191a4d9aeb3518b9325a644ca3132bf75c7c40c659fc4cbad7e748e926c9cb0c75a36f915e48c9361a6481a3657b2546cf928899dec31134d9a6c91a6146eb5f92b257130a3b0bbd8699084cf5462fe560fa9989c6c266175d6bf5499224e549dec322651acc49d8649dd646ca3859febf4cb2c44e36196951968fcbc85996bf15269c4e6617eab32cd330c99a527cc4cfe44e1e0c389be546c10bf2acb340894c4e1e4ac2be6e326bb2913328d7e21e51a05664ad5f550af2ae42b8ac33d85ba62a9d)))))
(br 134
(br 124
(br 98
(k 8 12 0xaf14af748cc31926b9eed32566bbac699d661875a9cc326e24c9f1d626af42c6c256af598bf61861cacc9156d769c1c61816ac94dc4c8db0cc61af1355adc2949dabd660f6af15ea504de3759579434bd8e9b11f2958e2961e43ca58daae2621cf743c7f2b2af618ab23e9287f43c53c7e868723e29e873d28631c52a5e728d8a52ae1e236ab3f892a72a557c4dd6ad11b3dc7f43d866b82eafcab758f73ac7ba1e759128f1125d2267b9c54a2822dd36f723e67a265fbad6a0e2ab27a979eea7698f71665f88b89a945997e89bad8ef3)
(br 78
(k 8 12 0x10af34243cc3fa8d7244c2052789ab452a8d563cc14a5d265e6eb0b98d8f375a263ad2792a8d7e09f8988d6b84898e4ea30a383852c4de70f05fa3ca39293d26b0f79bad671f1d6518b33ac8f1d689a8e4e1aea36989b34e5e0c34793653a8c18747a889b34e83130c9519194cafe37151862fc49456d4e5fcd612a38d84cafc4794725758c31254d57eeb0b52fe37092364be1e4d5d6b979b3c1228f9389156859ab45042e4c74792a8e264e4a3c958628da62fc5f8bf93a26505255ca8c4d54e5f9174db0e361253fafc4d94a5fc4c4d5665fc2442a8226cd392ae49689b34c7f9291b9ab0de6f7)
(k 9 14 0x226b32dcbf25c2fdd689b1c54626758ab8d8eb44c2fdd72d13e48c2449d135bc6d12a3093bad7e898eb44c6487f6bb4d461465bb4e5e1225b9931315e27d46bf8dc543257e0835796e3257ea38989ca8cb74ad664e445d223ac948b853936853ac6d8628cb7699432dc3f91347d3b3585fd5c3f97f51448b324abf30a8c26e2e07542d1656d310f5997e2dc0fe5ba1c9626c779bdc2e4cb3ac14b518dc4d2e085a8ae475b2d4644c54626eb28c8495e32c1d48787c4c3a90943bac759865ca12f342cf54e2bd1b1461232757c4c65bac8c96ea71466598632dd627b272dc4ee1252d46267f8a84ed9679d94798c32731346c44d8e3fbcea2a549489a1230d5e30c89a4af332d8e752266193b65c55eead056accf315a79bac2727554612cb438cb1d6f35f9390b79c87f2de831b15a26c871e6a59cd462629c8b95a798eb4254f5127246de664a254648c24e8f26cbf29d471b24aeb0bf8d9d6cb14628ccb3f92546d362ad6f138a8f312f79a1c3cdd6bf07f236362b735545e65783e9133511e539968d75a8d9e2b49d937579365cc6c56831a771b495465bc4c9584d9d44aea28d5c8649d53b848a3a34c94ec64a1ca391a649d626cb10a14a22f5146875234a54dcae8a9a88493626cb6439d489a128992bcdeeb5)))
(br 100
(br 98
(k 9 13 0x5054e579aed310ec3024676af5990325caf618a92cc43abda67b11741d5e13b57c1d6621e9d2964ae0eaf15e5fc6d8601ad4ef535c43abe97072771b69a3c6193610f4dced5e48c49986287132fd367511f42d3659ced2235c9308d1d6269b5aadc12f24e8b03579030879e52e204aca8a7928a919d55f134d88b12e3c89789a6ca527622e91a774543902514f2af5988b0fe459ee8712346cf71feb29d07fac8755283aa968aaf6186b07f9da2e792ae234469e44b9d68b1307fac8979d68aaf2461d65e5147f8bb0c1b40ff3bab9e66248d2f45c3fceeb2d712e4593b3f88b36836a5e2613b4b9172f7ba95a6ad087a3d8635c7b5383dc7facb0d5a1eeb30cf4591b4fd36d75a913226f726289afc45b5c8da1e45859a2deec3087cc53622daecf549311163fb0c3dd86a907f3dd86a50916b86d2346b936ad9887f21cf752a9da6f3)
(br 90
(k 9 13 0x113539aeb716e6787495b1785a4c5165e5b8b72b6161d448d0b454eaaf11a4490b18e6b3aade2615f0b74a6c83857d0c2be26933dd5a26b15044c5d5f0b26a85bddd2b3101598b36789731c3593543b3cf75c84bd2335c0443b3cf78489ea82f7116b71ee49916c789826e371f1218189b2de7f011521ec45c6e6acf6bbcc0e2af448af22d4e4bd233de0622a1d2f7a0d7c506027bc5c22aaf4493a7bcee26089455ae630d78acec11e3fb5e2b178d84d5eeb32369187f4be028fb5de626cb345cf320e10244cd62eaf8589dc0c59923849aef3038a4a8f5295e49c2354e44909564e3356bc6c4e54a1c53957c2d9ea3048e028a87f8f99f0913584a7546147010acc4d1626b3d84a9c89a7451b3e1e127092028b11e8a9133a4874ba7443946cf9391f42c9d9133ac5451972cf8d845451b3e77450fa8488d7a8ad5ccf45694342ceb31075389d34116684cd5eecb)
(br 82
(k 9 14 0x31c978af5688331cbf7b99f0319e3dd5a3a47b8e967d0c809ee67c9d5e54acc26d274c92792a0e132bf44e364d43fc9dd21163f95e2a5274ccbc5793b25808ad226e9135538995fc6deec309d89a3648c4dc4c548a922d369ac6e2a277454b44ca2e9dcbc4ec9d81c960222f130a989cec1727f5fc6dee0d73b26c8b0bf234a928a719dc0c0764da6a7f4957f1b67a8c3f92e5187f2a48b25c9aa8c23cd69a9522fcfec78089b2fc97a429731c4da6aa3045acc9b9094646d7ea9678a72cc30d3a1fc389ac9d9ed8f430bf9d88b17f3b9684d44c8398aa45f88b598adc5d1b61cd5eef30e245d5a23c8ba8e4a2b5131ae89a8e3648421e96a383921247454d5d223c44d2e3fab490bcc3aba43f83fd2e2e515e61fe76a38f93b095c5ca29d447cee5ead27622ea744d8645d66e923e28ab995bcdeed315e44d8e3dc26526bf8d8d38386b17e890bf4e9123f9442be76988af2fe361847f5687f9cc5c8f95e5f836afcfe992628d8b39cb3d4604eced7e67a8c8b8b39db4c4c9358b99eaf7488da722fe5a2fcb30b363946cf90cec96c4c5f9a62cc8f44c3dafd8e33c8951cc5e70b)
(k 9 14 0x166678751363fa6616af065afcea0973ab2deea92468d9236984b98eb30b389a36a31d23a4ea9db4e3e34cc71328ba8e1614ec31a6b710653a8c4d53b4bb2c43d964d5d2b37b88592765a8d9e8d1322647f658a34e48aa643d99648887b2ca384c954e23c6b88aaa5869921293a0e67b2c2772526cd76793542c85a6a9b8aa8d7e22ad319e26d0b276d3749ec1fd8621c7569a3c0faa949d869904da45098a869c54cf9288399f394966aa35794112661a7a42e82994e443de642ccf478cf6590751cd49f8a3918cb28c65946d38f887bcc4be4ecb67c95729d1ae85826c9369c7c44c699e665cbd3bb2bdc698d379826e5f0334c97b2c8fa5ef34b82be568f9ad6701a28a31a69d15e69a5e51c064a1867992f6992e91cf43e8af216c725e89b4d73410af34d0980c94858c37bcc42bcd391825d36d38f832e5e505271a72b56e2697808659a6977bd14ea514a29d48da1612f69d155e48d1b6191b146d36b91b1744592e42d8e4bd1b5784bd3745699d62741113a0a760af4d98626d961367569cbe8a27697c4d0b98d962aad))))
(br 154
(br 82
(k 9 15 0x1011a72f1d6bf3dc629152566bb3d8621e13d1753b0dee30c3ad3ab913b251d61527b9d4cf61a157f1b10f5988cabe1642da642cc57589cc2e9643c62b4e5e4ad0b1871b0832e4ba928b942bad7f070c780a16315090c7858639c58a2a2879c59ea919e33e1e33d8e69ae6b22d45c835a2d6acf0a762b4c46d0f67a02c3084c051ec79788f94e7f0ba1454fd731f2330b25701428b94264aeb0eb80896a1616c75f8d32d44244acf6a947b1c4264a274a92e8a94650942afc428695481aeb71784acc4d94e2869b87835d6c9b8b81fd4f5b8db0deef3089275d62fe364e4b32e5a6109759a70713e30cbf6bc6e2a2ccbf17e1c60e2ce7246d395ca7caca2a9ca0e1642c5fc6dee42c8f8b94264aeb8089b2cc8495301139858bf8da7c466165fa0c759371c454d6636d7678d72ccbf13a275a6b9166274d346d723ad7f0b13a449190b3b2ab7093285493685accbfabb3c4591f4be725497248e130118647d0b46d3b4957e59bdde6a3122859e61070b19e859eef351853b4c5792251c2c2a24942d5e1e64951b3c49c9f2461628a4924448c5c38952cf959e6f75981fd221fdaf1708db5cb67511b3a8adc5d1b79bdc35e3679857cacf3a2895a6e3a9af1b3f8d751b3d8646c07f6ba8e37153dc28cb37bbcca88b393c2d6ae9)
(k 9 15 0x106a30cf61a1453a0e1ee75a9de61ea45cf333e12a75187590f425eef3272929e62730b3ccd767a8d6610992bac799073cdd6851ae799068087589b136a779c250a11b679d70992a8d7e3d467c244653eeb2121e7096791975afc29e1e3f8eb5f9191e64be1f0967b0d969d02fd8675a9c699867599e17ec347abcab8d86baacb330c2456643d86af27229d222adaed3038a1d5e13a87539562757eeb8383ad0a1e556d317e599226b9d69d79b143cdd66b8ab0a7759aea31aef332eb20eb799968710185853b3c8099ef36b95123f01225d6a39c8a3067a7c26e6322aa8ab27167b5d471b10e5f8d74042b6a71598db5d9e7151bac7586b2fc91a8e027b8f73ac51c8c0e2a36b97f1b67bcc809ee49c51bac5fa029e9cc809e68767b2e12b50cb54832deea90cb5483cccb75a1d4e14ef332dee14eeb1ea891aecf51a7586147071eecb122e921e75887bacf39e87ab2c43e12f37b8eb35c43cf2f51d635de70951a75662144b9d669c1ccb1d63f88513e678fe75a1ecb06b75a1ef39e8f30d33fb2d0e11b3fa1ec308db3cfe4bb2c8fb4e5e9d5c8c30d23c91ed30f343847b4cf33cbac69869a1e0e35c4e8f2eb79aac122eb838f73ade6b36286ba14cb3cc14f0979cbc42c85bae0e25cd7272eb0eb8099f0979996870b379996f70cf1ec548b243cd2a775813a714f8b379b3d011e6a7849011d68db3c7585464709798cf8da9daea32121e628e36a76bba56a8d))
(br 160
(br 82
(k 9 15 0x28c8b8ad0fea34392144ceb0b1861d56ef71ee47d5625eb780848c1c55add8a691a643d1f2fdd635cf73147bb0c9284fa6d0abf8d8ab2cc62a16af122d31a72f0d33a90e22c7155c8462a16bf83845c4cc71aed3206599a73b18e3de0631d86485133dda6750ba5f8d3202af89aad6e10f899af1b4bc879ee80c945b9a634cb73885bc6d3e2371f6b90b16f2f41de4758b71fe262a2eb1665bc4c2ae26d38f9134edee4851f45c5996a872ae173951a2444cd38a8837b93b808819133b1068fa02ab1ee1eec31aed3979d56e30c8fc8461bdc8fa8c1d66ebf276558eb1317e8994634cab28e3e62b5e364848aa3e2ae168723681a1675afc4989f20e1627cd720e2aa383aa45985fb0c5fbac879d7138088db0dee2acb38592346c8196646d86f716e5f8b72cc8dafd2241c2ed20deeb2bcf71eec32262cdeeb7101819ee4048dc2dd60938dc2d5ebfa9863c4d1b17eeb0bf4be0643cc7898bf75c0463c2c5991b61bdcee2dc5fc2c85843e270142c89a16f75b9134050b3dd7e8313a2750f80b5d46992464953931c4ec3e2607fa8a8c8989d51c9451c1c31cea56d0dd63ac4b95624dd71313e275aea38d8898a33ad26ad0fe4852e51b5da6113a1b1d250a920687a75872f09b2a65a4ea8c918bf81a26b7808a331c3f92d51ab46992147d473913a2fd21758ad69c1c5197f1b859030ead31666191330d3685a644050f4d8d39d89f85a8c9d9134f8819a73b418d33aadc3a93e4989f5187561c6deeb905ac6d5648c9d1af1b5186ba25a6256b31132fe7622eb395a0c2de26276b769a7c5b9a6226a934d86757b91f4845996b2b0b595bd47b9a657c4e16e9)
(k 7 10 0x61996f723e8a889accc332dee9b11332e2a11259a2b1321ecb7badc5996e1f43ea0c9f5192b1d47d57c2c4b8b9758eb4f54e18e579d61648c75c94438b38988715257c4dd745808af30ceb0a9879d66395e30cb78dc4e2aad07bae64a1d6b93a8ab7a82e9133aae45c9867a85cc7dd7433f8759aeb30ba91b0c5f9f5523dc489663aabc1f57eeb0eb2eaca3aae45f96665bd6169d))
(br 98
(k 6 8 0xd61d685a450e42d1b3cdeead1ae48838a460e2acc75b87bb4cc7799a46b87127c38b5e0e0b39d9c5e6a9)
(br 128
(k 7 11 0x256ad18651c5c1fcb79d94395bcc639462dc9981917264cf6194379cbc2e56e12e63cfcf722c7b86b9fadcb979813b2361cbc4ee864fe165bbcd33210eb519e65ba4e3ccb7979133dcc31d661b1c21442a5d36f30854badc42d3a7ba8d7212e75859c9d5e6b0af59a1c8192f618c72dde6f716e4288b3dcda216b34ea8d3339)
(k 9 15 0x34c759a717051d45d68d9a6f30f346ceb5a8f32e52e2dc4bd5a79ae5a6a70f328dae698eb3cca320e28d2179b4d72146eb13b75bcd7e21f070a387bcd669d03acaf4cc1ce9b285fa653a272b70bf7585ca1da621d2128d5f073a4146bf838bf74a750620e9d1d2870bf8d84ea8e0e74c5d3e15ea71d228cd35c9fc1a6a35c9855a2d44fd2d75916b31314b51ec70b925b1363afc69a9c4856e44d8e4b57e7f0a3232eb5989693b8cbad7e28cbf146d35ca75e70b15a34d0e30d32232ad3a42fcb74195a998591340c5c90f2fe2628a968c79cc4eb6a3097ab5725bb4e7613b42e72a30c39cba4245871b0b330cd3a284db0cb31a6b930ab62e0d69108cb1ce24b0711263fc4d8e7706b36ae4428b74b91f5188722c34a158e5a8b30e289b1cbf05f42ae52623eb731c89a6ec32fcfe2566d186972d54f512629784ccc463ce6a22fcb713b8f8bf95d468a2ccbf25ca90d63f9661fd7ec71865b97e91b293408b9baccbf0a797a6ec38c91942c4ba6c4dd2f4eecad35c98417d664ed7e4e52d13653cbd869d79bdc539662160e26cb3519237485f9471b16651c1c59ba53e1d2af17ea325e48485a8c46677032568cc3e0e42dd29d41895cbc45946578459473b81c1c95a46e909725e9d618714dd471b6b8166a945d1d3b27645a3345172a1a3285984a189b17e4d9673b22d5223e9fc852d8589b24c9713238a8cc71d24ca2e336521e7b9865c97e21c95b0d2e2fc418c2b351891acd2b6392b4e56b5113f6b8b39d93b5c9474fc59ced0b277434c8a90bf2cd5285a665a12f5ca6c5cc2e7208b75cdc458c387cbc43ca35997f3b8ca75e6cf)))))))
(br 122
(br 100
(br 150
(k 9 18 0x11b48d0b519a6b716e69a16b306b46d0b5198e75abc2bd2633cf74b90142d362cd1f1ee8091f859ad46b922a83966a92161ee85a8c8086b89a16995b88ba169333c3dd6e859a69959875d0449ca48dbdc8bc2ccf0d6995791328c8dbdc4bdee51b2c30d4628d967f5491447c51b3e0e166f72fc3ad079d9078b86b67a8e1632d0780cd4638358fe9931d6e04cd0529448d6d319ec75987f08334cff0b166f7216cf57901454658cf35c1c15e6b44c4c1ac7f4c99f0b06b22a89a16b37b9153f889a17414a5124550b67d4c3f9361fc5fc6e17175197434e26858d3839133dd0b20ecf0f789841d26699fe169957885a0ecb549f432d0b678a332c93548c732c8fb4c358859ad1f44a8d7232c8aa021ac931fe0ed31ee28e3e31d2631c8a957809eea335c4c3588fa8e5234ca34cc2d6e951d25b87f22683bac3ae0e33e1611626915785fc2d130ef0754b1425d961d70118ecf4d9521470114f89bdc699470b10941c24c6b63c4d2e1131342d2341d47291467b8a3808488fed328e16995b84963e67851ce5ef0945c699d6196cf51c1c3a4b76289f7b892a8cb78fc4c489d66384f91e891ac1cd96cf51c2d668d101898639d70144e4a13b7b859cee0267c249da4697c55170d34ed1735c4c67c2d462771315e147172657f0b8d8af216b312e57a66c30c55992e3150b57bac2e53244d1543b4c45d3b8a82fcd73b80835a648d8ababcd7178584ecd70b67a8e0ea5)
(br 158
(k 9 13 0x1130db1b46b0cb92263de1e25691c3dd2b309b1eeb34290f48d1b44c85468c322acb46d1336adc8d98a3ad0129d722140d699428f729d0b46b2c85ba56610b39a6446d0b3f89936a345c91b6ba556ed303f8b326e1e9921642cfe2cc4bd9e9b879d65d4281262687a16993eabc45586698d344d0b5b8699f48d12ab71d624da66187330d7e1fc931d536852168990b9889b1b62a998d859a144c9b429cf7878b385a268d07f7b9f596a922a3ad2f48e1e47c399369933d29858f71ef1343c89a47010890d6b34cc2d1510f4d89b2be16cfa9a6a22647a3ed322a75afc9d9235c8894d91b6badc85b3d2a44c48d4f0f236899318590b40646b7075c9467cec7bc8e1e404f729e264a44da64a1b3e16b346a8c12ab73a42bc8b11a975bc4d362369b2bccf75829e1e85ba5661dc9b35cb321689acf291ee43d1f75892acc5995f538984d9af3b4a636631ee758b389a1c2128f11ad7758af85b3d461d70914387a263dca77f90121ea79198c9792e4550b4490b0bb153f884d6d31147157bcec459ee858ff8d85d1f61329126539ee1ee5d8a9533be12871278489729c91a76a3878848d2a385b3d96b5)
(k 8 13 0x14e2cccb7b8e962c3c748a34cc2d010a342e7309067cbd461a72f4c91b42dd315054c3d9642dd230cff17f0b217098d9f43ae3e89869c7d1b42d1798865a0e27eb574c2c31d6e599463a56b1322e2dccb2cc65bae2745948710c533e5e33d4632dee8511b51a16e99a8899665188da8cd353ca446d467593f52d4569c7c659d6cf0eb51859d2da70192939051c04cf918e98bcd41aca2ace261ef13059a8e1689ade8642c5b8d331ca33fd67139c8951d629cb369c4c478fe4ed9ea383917267131ee2cda633d470b74ca4898a320e89b4d4e0cb51c1c3a56651c3d9e34c4cd3b52e0e87a2ea380c96da8d)))
(br 148
(br 70
(k 8 14 0x226e932ca9089a15a635e3620ed374844c43a27333ad3a4851369c1c638cf257074eba556c510a3a52e3ad07132751330122e8db5d3a5191712f1312e21d3a0d799b3d4707107899d2ff5590714f2b0a7919fe9954b0c4d91b41dd646c1fcff89c1c85a263fd1b83ba55611e42d9f011d622d2541e36d75186b28ce90ce89a0e85cac46c8b29c75a74f7898e93dccf85a444e5251653a459ef0165ad49191f8094f0facf29e6b85a2624695bdc7bc4c8f91747e0289a8e4a0cf53e72a33dc3dd223789131cf77fc4d962428b22648b4c80a4289bac809ae2030b67a8e0e1a707122378f77fc4c4fd230b74acc838e9859071ee8da7b13a39434250716a639464b92d48c4c4896a639470b9c834e36ff6b9272269719659bdc909ee4e5578992ad320e4b96677a8e02b7)
(k 9 14 0x20e74abcb7488ab1d2af18e48835c4d0b1470780add2b2d256226a33e819eab3ad5f0b1395bc4d8a2bc22685abc91a8cd3808a36badd2a22685cac2de2632e1701236d75acf461875abc2d50989aacb326675b0c0e733559861ccc37590abf839010fed71ae1aeab839257599ebf216b312341c3be46a1c960248d0746daec35185199e75afc839d61470b67ad442d9e19e5fcccd32ab1b83aac7f8f767acd9607f33eae99aac3f922af19617d67a8c8385afc33d22519566bacdd29d16e42c89c6d5e2bcb74a8b71865bb4c5babd4232cb75487499626655636ab839d6bf09b29cbf23e361b42ace242c842a57eeb838f71de54ccc8a9fceb65b0d3a75236518519a701236d75b875404d75785fb0d0116e2dcafad87badcaf918834ac7b9a657c056713041a8cd35b841a8d661d55f0b4288085d48952bf17eaf0cf196934890742d060d32ec1e02b30832441fda7012eadc24683ade0216f076ba565a28c3f8cb7baa41fcf754849a44d751afc4992e548f733d46b321642d13226b333d22809ae0eb1342e7aaf3e8779525588f3bcce2a4ab418559ad133dc50d2389cf4ea1470746daec315551e2a678ab28ecb46caf0c38da7e8b122809aea38385d226cb75afc32e4e698eb34d561a7076bacd3a99))
(br 154
(k 9 15 0x10930419ea35f982953144f8eb33cab23683abc678a385a12c13a52a3a58b2d0cb84907284a39c88da16ab2bdd22bc32dd2ab10f44a8d827d02ce572d8398241ccb0cb87a0e1ef0f59c9415651cce0e85a1ec1a483de1ec107bc3d66cb1565988fa1eab43a5f070b333e1e21cab0b365b3c67b0e0e23ec12ce16a39c87596643ceb61c1c75891c0483a4667b5d8606bab7239ca4acf59a8c3ad7e1eecf21649d25679ef0f59b2c5f90f618cb2fc8321e7d679ae23687b2c85bbcbf558f75986b1d687acc8d9d6d753b06129d10f42d464258242dd21432ce72f7075ce63f012868fc2c2549ca02a32fe16c10bf8b9571b089166b9758b32ada634cab28cb92ccbf85857accc3172eb27647d56a380939628af216a367c1e5a21eb918675c2461a427b9095fc6c6995611775b0e5e2aca92e6421871b0835cbad7f071ee5f820d7eeb30cd35c85fbacc384b046993985877c3d0161847b3c80b0c42d1b4fa0246d22bf2ce124cc8713e878c380c5d72a34ea9443c87bad865985c96709698f7638d32ac4b83aa3da6b91ae6287943cd7539eec38d8d30699d7393caac2a49755855c7c5590175a3da6b908b2ad0e14ec521f0175b0c47da652d218794b18a52d2180a15d6b38390b091b3d076b89ea9cf709d6bb3e1e48c5599f0715667c3c83a4b1780b0c4959e1ee75c961e10f33e132580875a770133e0e4e616b35190f10f4eaac24ea385839a8ca1a56f71567987acc202a321630e1e59bdd0aa910f678d325cb31593cc3e024f616b96583dccf618ad867a449f7bc8d670918603d55922d362c1c59c2dd28d)
(br 160
(k 9 18 0x1556ed32468aabc85a2ac10b342e566b86ba9e1e8084b9a6a721eb7286af3a92b09b2dcb37bc3d151668ac2d012ea14518f74050b5791522af74050b5991342d6e09f44bdc5f96e57966609073f92b9e8af4e5130b4541aca35b849baca359c04ba20c9f35c2dda7014acb42ac44a7ab321e8a89b85adcce4883ad0751afc175235192541da6b90d32ea7ab380885a1ec1202d3574ea6d07f41a1e6b8f742c49c557e0ef80a16a3226d31a677887cf61620d0f8ab05561072fc2c978d33be0f151a677c055e44d151a689996f722a2265a9ec2c49d0b518cb41da701599f435d8643d965f95e41d0f3ad562ac52e2687b0c998c187b2c89a1e32e02eb3f8eb03ec4d82ab1258a88faae2680acc87a2acb93892acc17260966f747e7215721a38b33042e4fecb4be5632e031325a2e63e23ea325b1380c1c419826592541d67156990724e91b2d1520e41cc132cbb2d85a7428cb73a43dd6e224c574c4c8790f74c2c35d4697c56ba30c315565998621da7071ae45d6661a8c41e421eec334e4ab9121618ab21e80bac89a1e80b0cfe93a1623f0749441c55a69916628eb318aab899a634e4ae94e84c851bae3f0117260a560c75b95b4ed46f709155c7e721320ab3fd9e72a30992ad4663ade031314647dd6172eb3f9154056e7786bc54599731f698894e58b070c7559324ad822ac2ada6579468912280a6477ae60e16e2bd1f51a643f9828723e47e26ab9cc2e5aa5)
(k 7 11 0x226304b78fd7410b4cc8edb011d247c53bdccf2369c90f74c2ebb310999c8cf12fb2bdc519329d87830cb33bd3a992de025b499a3e33d722fcc32acb315659a0c549a6d74ca760f212462de3e13f1f3dc60b162630cbf35c599d669c7c518fe77b3c3ad821dd52c5838ab33c6926459c1c2cd33392721469954459a760e8320e8d8c143851afc758b951c1c51b062e14707146c167a7e172d)))))
(br 98
(br 124
(k 9 17 0x2ae564fc6c618ab2cd822751f79c3c30cab2d6360e243aacb31aed34687f9ae619f45593343de6a54ec1c2fd4240d13226f35a860cdcab3cc3ce2687528c134c3acd78b8d783d2c759a72f22e34d367fbdc558f75987bbcd8e2ac85698a52dc294879caacb335c59a7d831346830cabada6667cac55b5ca0bccff57435ceba590346d7e7b94b4e4c10c37b9d6f389db45f9134384e6266735d5649d1b3ad1f11ef78b8f72fc5fa262fdee5b1fc979ef332265fbade6a54e82adaf0745c2bdd72f11b4cc9693856e82a3c6c22c4f9fc9351e834b08124e5240cc73ac963ad1b39b689b2cc2ac8b43936c7988ab2668b08323f3955b04574ea43abd4b130a52dc43c4d36226c7798ff44c52c5d6627586f756c9435e4a27c55b04fa30c75a942fd865293e64c6c5587d899ae21eab52b053a49427e3713186f74bc186f726e2369b9da5313b6861c6d2f3e974599d63de2e558408db254bd0ea556c542bcd32466b992eb8aa0622687b0d59166619567d22621e9cc4d5640dae48d2f21e21cab89ce5d69721e61a0640d4b2535703ea4e53391372f8992575abd5a26cc310f4dc4c24c8b26cab89abd6e43d2340cd715e24c204854fabc87599a615a8124caf2ae9c9f557131ae29cb32ae1e0751755e93272ab89bad8230c29d824eb5c60bac29d830f1d621ec32acaa4e4879eead3e87f43cf7156eb60c4de73d)
(br 100
(k 9 16 0x1e62bdd30b14a59c04599862fdd62ccc33ad5e21699c85a7070e91d2d353875c1d6635c74acd6a8d07d428529d701798d32428da1ec30af42bae0e9d1663cceb0f387a362de064bdd69b0eb9f916b35a9172028991383a9c83acda63ac3ae1e83abc6193675945579e43ac819d6a55790769cbc4d9d621d6622da64a459a0f53126eb16624dd74510e22ceaa557c4d5a20e3d99f0320e4ce0687b0c83b5c2fd8641da6ff081b0c3d926af15e53b4e0f1315a282a3c4d5e5fbac20eaf3d90f41d1e911d20c3978ff41d7eeb4784ee6640d1375afde6a54ec945b8c374821e7fa951f25042a4cbf75875abca56985d17e8561c1c24d5e26e26242af295a6e94e87586b2049321e0e8dc4cf714542902e90a9988b30fe9b9497445da657a955b150b73ce261a62b5d72515e7b92569c4c13ed39d8c318669cc6531b7f82044b9f6524a54ead15e47d2eb73cc5a9255699e1372515b1357baca19135b8ff44caf15aeb928af7489b79acc4796e7981b6562749b22e272956b0e1e1a6ff23687a6ceb055e272956869ab659ca4cf74abe173d1a661859ab4b709f2bd66e916e5fbce2634c52bac2ccaf15f2f89ab42be26b71d63ae26f380845d2e57ba42fd5259bcc979d27b89da52b33ae26ad1de8995eb7818bf2bc3ada644c52ceceb57ab489adc4d8bf5283dafe262cc52afdd6f385889895c0dae57a4c4b848ceccf57acc46d5211f2b46d2e57b0c3d91335d5a25c8f0eea911ead619135995ed311e2757e4bc43b0d5a23e5f91e9125d662768757bae0f2d)
(br 82
(k 9 13 0x152f30d74ac6b095a0c9379afd1360c0c38a725696e25689d5d396084f99e5f9833708f27ccf2fe772b47c7598f1379c2c568e2226ab34ceb6088f1ec799563b9c44991655b055219e9135c9f1a6f3122710935fa26c134c1c3fd070ce878ab7fba53a12541d3a891ae838ab60aa62a0ab60c2c858bf25471156c183d642de16276559c48991375ce60e890ab1cc7b166619de0e1064fc2d82a996d0469861c3c7f9ee3ae1f194e9192349d17f0b43cf78d83b99ea9234579a6388d71c5528c8879ccb46185d2421cd7e7154875a3e329d83854863c2d7eab0a980896a545799f2f8c81ee664184ec04e7195fbac6b811f3baccae164e4d7839197bb4d8247c4ec3c4e8d3304a94e65b0725a2752d54c047b85fbad0fae93925e5fb065a2364cda6879d72f1d6bf29ef74ec65e63fd071e6608cf459a657c2c34d2260a35d335)
(br 148
(br 70
(k 8 14 0x50cff55966c105594e59c0696f30a77592a3ad0f90c1c5396a85860aacb37fba4609a640c6b98675c3e9640c7fb4c8393ac33ae5e1670f0b3958b316a4e982ab87bfdd231cd3304eb16a41cb33ad162b5a660d14609d21830f3cd1331156215660eb338eb45aacb35a982690c7136d35691b34ceb5388b5b8a39fed359a4627250ad3a52e7582d5572b2b45ab5e366984dc6c8b34c4fde6eb858b305aba4b39595aff16a899fe9b0ad898d629cd374b0c2cd8279bac7996e569823cc9b44d6ad78184d95661c6c59ba41d6a7458d73ad033cc8dc4d5616e749a5363a444d16f359ad444de674a7410f1355966c187cf435e0e41d13799d220279c4d8222644d2307226f3226e959883b0cd725c89b1c31d0e6bb048390e41cb31076998f23898b31870774a455a35c44d0774a456f2d)
(k 9 15 0x2ac609d2af17eb52362bc57982ab838af74c5440d0f44c2848f5a9764a2bc5abcc4b95ee90cf57956c13ed7423f0f405e60c33aeb287236999d6bf838f30eb79afc7fba48790328f0fa98eb40c3cc6755c3c97131662bcf691928c12267591330ceb8788997f6d6b9230724e89ba62a9d22644ceb83875afc63c4de644dd218e9b5b874b0c2fde6254bf83bac79c4d561dee944c89c2c2cd2267c1c42d033accf83c055f2d0598d8e94191b6b8e909d6195e7599c4d9d6830a7608c12d56ed709d2d5ae75bce061d32b1d73908faacbf33dd6f385843ad4e9304558673ad5e5d16a3a55e2ad827d1821feab74889aac89b0de69d87cf48d869a6caf30cd7818af859072dcf320e4f5fed330e5e3cd0b21679aac43e0e48c95c1d5ec343857b0c6093aab0af81a4c8d8599562cd376d8793181d4c24e064b1261376d2ec5463857ce457c8d07b2cb42acb35a9820fe9b30da607b9caaea1acca1c8d5f3d898c32bd0b3fd0f22630caf83cb42bcbb1574ab42ad822ade616e952067fcdc55a1e4a30c61a1c41cc143a631356852d5f133acd30eb558a9618e92b45b98c6c3ac60c4c60bcd562a4ad61c3c3a53f1d2d30c391ab68a182af152c31d2609e6ab3e8e92b4304ad3cd56618a72556e5b98c0c899fe1df1b3055e1271b3cdd62d45a982ab10f44d6ab798c2e7a75))
(k 8 14 0x1861571b3a5fe2bcc13a4f38583ae36af3061e2168089ca460e41dd2af9688cabcb5067cb55f071565abcc2169357956c11fe186699230709233d230b57ba4fa4e5594646b8ff43dd6c11667f9ae267596191975c1c30ceb878d73ae0e1076ba4f39808cf20ed714e6785d5fa1eeb8cbcd3a16675c3c6b827ac387bacff53887a5cb555c6c5584063eab21eb3759aec118675853bae32466161ee3cce475c6602f30ab6b83c9a6a726625cd390aad86232ac9014bacc496969090135eb2ab121122799ca9dd7070d355a1618e7bacc9587527cc12d636ab7fba51b35)))))
(br 138
(br 86
(br 124
(k 8 15 0x1872b0ba21c7f6185d295462955614b1949d2713095bdd663bc6bc9c99a473d28c59bdd860b2af31cab0fe49857b0cab4ea8455c7c57b5c9483de329399d3a14b2749acc35d0e558a2245266489d1fc932e89352a8e264dd3d1ff1907fa4c7f488a3226519fd4b2775c94638c92954603ab24934da32af226c775cbc5598614f3747c8494aef518c31865584d9d66ea147e271b0913ad4e3fc8cbac2a92313b28489469312225689d44ef438eb4c9fcba0c73ae3f0946484bbceacb)
(k 9 16 0x1962371f24f014943ad9659c1e9634c838c734ddec30ff13669baece1a6ff77a4ecb9786189734d967d4c67a5ecd33bd3123e9ba16b712f3fb1c34e6254d274892742cb3b4cfacb0914e926b389a642269b2ddee1a63bd46c35391b2d495874abe26f74981aeff97a0ed30a3839d30b0d75a8af2d52626caf166915bc4c7fa263a64648d137bb0eca4247fa1226e267f15e34dae44c89abd6a3dc26c5b2d626af59a4c598d33f83a62684abd26b72e8c3065cbcbaff23695bdc1eeb32de260d33f975fe226f7618d441d5e4bce9196f761865bdc2e9fe275319632dde3be27274c8217135ba6c74884b043bcffab96ec710b3ead626ab15e1aeb784b4c499ee2ac93898932547fa1f13126f74d889a5e77a4cff43b2c918879788b0fa9d21e2634dd244c45cddeec33aca4419314290e13b0f0b3579d63ada73d13b1319643d3610a6f1ae9369a8e4a1261e54f3147c9ea2651b5e3620c75a4c87186439aea3838b734c9b15f0b7486189921d963ad1769cc41a6af35d3a28c4d8a36bb4ccb3fca4ba3dd4123e7492f2bdd62272f3a5863fd2f3a5a643cff1fe8fbacf71fe3fdd6d365d147589b3ad964bc65c4cf731d873112541d1394c24ea13355e272923e35cc38393331d53898e941c899139294b838c32bdd353b695459e2647e5e13669c4dd3450f734e762a52714ed326c4dd9c7bd4e2625e839fdd685cc6ca30c5188f35d8659c9c18689cbd8e1fd469b1d30b0a344e3697898bddd24cc49bac4c9fca383b4d4ac9))
(br 78
(k 9 15 0x3a4911970917e74889c25823a474a450965aac23c4d9df0992982c3212146bf0a497ea330e12d78d8598716bdb438d2428d8628cb69aeeb5fc6410ab335dd661c260e30cd710f7f9af1916646daf09608bf2268d877a44779af0992a8c5185795713598b32ac899aea31aeeb5f877a8c84a1587070fa0ab99946830a38da26d784b046b8d742d7e35c44d27859369159ba6528107fc95075990744d86197011671d68e32e0232e1f1341cfa488f71d6cf146758eb9587bb0c5599632dd6bf3a8b31fecb879f4296ef619133acf71270b216939deff5f8e949485c1d4b59a4652992323bd2b0a35fc7cd78d875afc1c5aea30eb5f8c367aa446ca31aeeb5fc6509838559862fe668793b35d47191863ec258244c89c6d250a33fa1669c1c8386ba1f1360aa46994641d13618c349c93a16a35f851c1d6699a0a9414a4ad134cbad7e2cc3ad7e2468f618a349c9db4c93bad67470a52445fbad660a593acc2ccaa2fd4aeb24e52dd6c347cac27ccf226bf0ef89a46c351b5e4a1dea326e9592b89b0c6189330d3228f193bc8c9de1f6269f51afe36126559f43ebfc17f1b44d3f09089cad5628da6a51462267f9583ec4d2b87b0c1de3fc4d8625f336992325243c4c89a467d276a551b5d82f91368f8d3898405135fbac95a26c334d323dc3e50951c7c35d0a4cc4e362d44257e8512299658af2126588326aa309951afdd67f039afdd630d96a9146276a35784ec9951afdd70b0909d651db55e28c8f214359469952b4e0e29611eaf848a32fd4aeb1972712330d1e24448cc70929546212b565a6c14752dd70723ca3578a341cff1fec352b4e4a122cb19629616bf026f1751ced138593b44c909470769abdd2c9)
(k 9 17 0x7cc94e906ba8e3642c71838d7425821aec121707196609d65218265cac4dc4c21289a8cab8d996ef7c9f44263621e7d35c1f4b36bc258219eeb0ce21dee8497d1464d9753597b2c33e6284c6c2ec94659ee85ba5933d14626c951928f8d85fbe4c914644d86244a35f8bf64c6d321ee5f9473721c69946d7928d342dd235d0f1ee618759469f5f9af1b13e30cd3258931527f21e46cd36ba25461868daa59f0713b0feab838518d7619fc61b3d5224c3dd8685a36cf1af5d8ca12c12766797e6b956106af10627d46bf858d76989994667b5cf761ba44c828d7e9f35e363bd1320cd760d042ac713bc7f8984cbac44cd760b4e5e34d2b27e36f93e91b0ef40612c105250ed76986b9d619f199da8d7e35d8634c5fbac85a76a359c1c44dee1a675a240c354a165b9de89488892a53ea3838890fe2dd122367f54a8dae28c899d6892a43bd4693a6603411d6264b3bae021470189889bde36186599472718689889c25469b34e4a21657bac42dd6b330c598b330b4c548eb3f8b31268da971769898c5c57cee16a310b5190b59b3e0ec90eb978519eeb31eec30d649d1e3dd661fdaed3127479275f893accd747d46eb9291f3bc609274651f3bd46bf8dbe65aa5)))
(br 90
(br 100
(k 8 13 0x1d66792633d463ad2b09109679745990f3acc74d8a551913424898b384ca5261d69b2dccb08fbacd6b314a1033d9d6d72ce12a3808659fc2de53031967992635e028b08789a12424b36ba8d4e14ef31264f91eeb10943de648606b332c59a3623c87b2dd622d1b6b96729cb384a8d9e8d2262be1210f0924eeb8f8f332c47a3e15f4335bac5150935ace0226d010954dca4f332c5793145c4c3893646a8d4ead1134d8635183d9133aa6dd63ac9b20e7593352a8dae3ac53bcc23d4a0b28f84a8d9e21eeb1d683875c7dfe3ae26910a391887a3dd68399eb90ef8389791e8fa6dd649c51cd4ef67c25969d)
(br 124
(k 8 14 0x10344c89bcc898849fe9b44c51cdcb30872ce2651a9e5214e439671328d470ea9f27e8dbce3e2e4eb10e51c259e28c89b2c479964da6e32c65d3d5d43bcc4f84fc4d0979acdee8d0878988732cea23657c4c4dcc440caf4dc26522072f28c3a91b1311a51cdc84a3e99a1d4e1277990f131361fecb226849feb34696f29136659d5eead0eb2ac46acd822fc42526cf1eeb3256eb4790944c939d6144759661289a7d46136f72cc9988da4f133aca38faad5a2ccbf143849fc359094794e3dd668d2128f9097ba6c47cf759c9de69d)
(k 9 14 0x28cab448a32cccb5c9d244cfe47d011123cccb5c9d2f74d859996f74f64e9d035d46cf2cccb0d767bac2fccb35cb31eca767bce121fe75a24558f7599431acb335dd629cbf2cc99a5ed77990f59d2f4053d3dc2c9423dd66cf65c243dd6643d4649de6146eb1aef32cd722ac33d1eeb2cc979ee5f8d659bce12a54e87bb2cb31d2ab236196b935e66519d7072425192735e92274a715665966cf5cc3c2c8cb9094649c599970f25eeb5cc047b8a33dd9e4f4e904f9cd9e33daea38d828d6615c6b6bc0455a9c5392328daecf7583ac7b6798e8f26c75a9c538f61ac9d29dd61aca728d9ed70a3808a3678711ac697bacde70946cd4759665185d2b49d558ad206424ad65d947fa623cccb0ee47aaccf84974fe19f091222cc5f9eecb2ac3fcf7659e69384a766a35c7b9265d1099b9ae24d5ead5b85791b13b1313b09659fc84a6275a6c568ad38884ab50e227094eaac1033ce7f099e8af4c44dc255ab73a8f71670f0a3838b38784e94e67db606d720e1315b5ae8723e989aea314e51ace1eeb0cb28e4625679bdd0f4d90f75875a9dae48c49c1ceb10f4e849d15eeb348c4c7586bc0c3dc9363c4d3648d134dc748e948a7444dee87658870958ef43262938da06e912b8d98e81c4d5620663c4c81a1ee92268199624656f759bfc5b98e3cceb5384794ecf5188741c8f1d71f23e87a0713558ff246b721e56b1d361e675a9c9f86b819d69b1d679a26ab0fe4e8eb5396740ca767a8dae17da595a8714e49c4c3aefa56a8c3fc8f4da96f759c251b29)))
(br 100
(k 8 12 0x41d134244bd17758ff1f1072ce12af0cb8391b3accb212d38fa8c41cfe41cf221c26e47131a73d5789b34c5761e819ec30da7073e546a71e61166b6191f759660d72314335c0c13b3f9e51e35bac26cd6b35781736523f41a59e41ac839fd722cf1f75a55a62e48fc24425a7072cc0fe69d9d1e59907359678fbac30a95470120e43d07619fe1a66b21e519f34389894c3d336b8d37588b8c332e86eb1865188fb2dd7270eb80a3e9b08f1ee461fe97a27330f6a38388fbfd0175b4d72136779ec3ccc399be44dbae129d)
(k 9 15 0x21e83a643acc728cd31a67fa4c9d5c883b4cc719634d729d4cc7c50c519a71f5c8550ee93a5e911665798ea50af918eb34c69a5487478d63acd38fae533010cb31dfe20683a8d8624c919969d898b3126c13fc9b0f7608c1246f751b0c29d861437ba4d66afa28b730d23089bbd865bc1c2be265189b2ddeeb34882e9967f0c74d96ef7988c72ccd730c59abc3dc7b305867f1669b186146cb838c360bbc57ade120d331cd67bb0c305263dd86af2466598e30c7fb2d82871561258663cc4698779a6c331cda142c334caf31cf630cef186d360c24ea44cd72267fb2c91a267bb0c1270708553c8d86a307b4ec87b2e6230c8791e7fa6e46c7042b1ca321e618a5c7d0f8994f52e127fa45eeb303fbdc98a8a93619ae1eec384b051a35cc32262cdee91122245fe44cd75987bc8cff1ee9161a7430d2313665cc4b37bb1c27aa71864dbde468389d24c514e2154f6f759abd33290cb3f9d644d3d226758ef43b2d46197091966b8ef61a8c44d1b84abe523ac8991360947332125788db0c3051b89a12cb51ca440ca3206af5c93340caf11aa33ae133d53877c24eb1d651b5c89a1257913489d651acc819d620648e12872068dc4c84a8e52051bbe269124e1d45d77c2666c3075a4ca36b8eb11e7f8ff3361ae53a40c1c463946b3a39439dc4c28c59abe2632caf28d7221cf384cf44d8fe136c77f87f61895166715787f30c9b1864da8e6230c1fd8e2bd665bc4c3b91aff4889b2864d9668d2de13292863f893658c35784dd0d8e751464649b1274ca45660af1c47f358bf1306f3fc7fa1a9c378fe7fa6cb361a75eef9)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [104, 120] [102, 106] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e3
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
