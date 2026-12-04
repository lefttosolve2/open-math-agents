import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H1.R1.H4.R1.H1`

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

def rootR117 : Nat := 0x2000000000000000000000000200800000000000000000000000000
def rootB117 : Nat := 0x1ff540000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val = 217 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val ∈ ([104, 106, 102] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 118
(br 92
(br 120
(br 124
(br 151
(br 103
(k 6 9 0x5d9174313e5d9525792e6313e549254647747d3a7312e4f8fd4e95e831634b8c55788d549192332521f35152c52e8a92752a93)
(br 73
(k 7 10 0x125314aa92b1143c95c545193a4555a62d343ee224662a0af62c4c5894656c569a630af8c8af8887da2d96232fb43d46455274644f95ea9569d489a1e1c6220b74e9dc18a6e631468b8ca64446aa4665a28ca6a764a0993ac64aa8ada6c952206f23d775195852d5b254ae2b17)
(br 91
(k 6 9 0x8aa2c48d3448913465150ae35c451622c91a698c888a58c9134464a9907dc44771494b51544abcd717)
(k 7 11 0x58a8c4cabc7e996142bb32c92a32af4c9bc2b49da68af28cea1473b09588a2a465134569a63588c747c6397651ced4a15e65c950f42449e4b110d631c635da3f194c9ecb1915294e22bccb232b11965695e9a4442748b2d95ead1224592344d5ecb2329aa124d5198fa8cea09d92c4c1d49e2b8aa2bd1f4ec653244c7315e830ee3f55e2334b8fa8e2e9f))))
(br 136
(k 7 11 0x1266793e4bcac9fc7c44cbf958bf28e3e7524699856ac4bf8f825cc6b195c5449d1f5185593f271264f9565bcfe2644d1f16e67c9d7f2524e4793e8f8b72ee7e1267f0febb25d6221f231632747d2d518a92dc9f5fa948b847947174992745d6e2a59e2ec932be3aa7c48d1e3d95aab21e4364eb72d89ec7c43d264fcad6695)
(br 126
(k 6 8 0x2fca30ab509271509528e764ed5613abf67c7c454994f9310c64cd1d4d5b857cfd1f55c4c52e4a4b496c7ca5c9546524af4962717)
(k 7 10 0x21e424918faac18b31899278ca2a9685f8b12bd5b153169ab705bab4a315393afe1a15ead23ea3276bf8a8a5adca38b8ab27c4eadc2de8ea127e8ba4c5192345d3b1f147a58c546455ade7eaf89c944de2a8c88f0ee31abc8aa7e4615eb70fe5453e4955f478988aa4c4566a8ca7c57b3e3ecb))))
(br 134
(br 136
(k 7 13 0x2347f22e9f33c8cc7c9e8952c5132fea213f252a25ba545ba94f22bf1313e5bafd173309327e5625491abcc72c424aaf89bcc95a4644d233d9fea22b48b8b52949591a3c2ac9f8989f5fbcd522c6320791b4ad8997f255bcfc56a5633c9f5496e8b8b51134faa51911355ade7e0cf9ea77198fc6c5485b4f84b93913f4d45c14952c844d1aab33c46d4689a7e3e24c91a7d8e53436a942da556327)
(br 101
(k 7 13 0x23c9523247cf6992322551a23caf58bcc93863bcd1e1232713a3f8952c4df2baf83c93b3b8fa4c4a91e49ebe2550557c8f4e8f324b1357adc958799983c89ac152f532ae4653d0f2ada6c8e4e119abc8e3e5544bc4c8a9e44aa6410e46418715183b95a9396e4328e26752264ac4e9ee4f0524e4d52744d233b93547e0e47ca8c8d2756a5663a3a7c4f84fc6c2753f27828774ad2acf)
(br 87
(k 7 11 0x22e18aa38fce449a7628e2e51cacc5e3f0722e14d3b9624cd1ccf91862a6b3f2324687762ce63ef32b64f6468991f19e4f9ec44e8e8b7989f2dc8faad46265671b0fa504ea468f324ca3899a5a54a3a8c5591a24d8a5bc160e2a4a8a34a99e689add5a2ad7f25)
(br 143
(k 7 9 0x9318a31612a3049aa55b2515a3a8974c8ad0eea35599f1b162518acc5d3e1c41ed413ba8c38acd560713c93b3b2b31749c1c9c846a54bf28e6a4e53d0b159cee320eea3628349354fd3f491354fd64898ab5fd0552f3)
(br 73
(k 7 11 0x24e8c8ee7531482ab49583b9164fa8e4e2a64fa8e2f3924e41467d5e561059fa1f534ed1756c94829274aebe1473524f05a9a2e0919383face561c4ad8ad7c2ecb32752a17c7f828791fc9d58cfc939052c6570f9dc1c9fa4a19f5795847ced3f2ae4bcae0e2c62ef3)
(k 7 12 0x8f2647b28c4792b5fbcc5f9e6cf0bf458bf51adc51822d4647aac48d1e3d9469f33e4a27eab22e9f8393312b2529684a8c44e4a9391733e669d5b80d32548c9f54cfccf7986f1ecf30713d91a990a32b887c1d76ab0bf9996622de643d46b716e79b3e7677))))))
(br 99
(br 121
(k 7 11 0x4ac57cbc938ae95795a4e5f1913e9795f1709397c044bcee578b126a9f6589ac6415e79a5c951549c1c4ac57c65625f8af2324c962cb08a9f465292c58ca4e5f0909ad2d2626b0711b2b8a8a79193f93c14938bf8c83cac4829633f0b69fa7c3dafe5627d052fe4b11)
(br 73
(k 7 13 0x1051624a92549e0b0722a8c8958f92b8289522a8cac4af8df0583cec8c8a4c24fd8f89aa56a4853a594937895419553112a2be6aa4c14548b19a8a5a4a5e0f2f1054c9058886294b929e42aa5a8aa54b115b1c66b058383cd2c464ca58e572f1254560e27d2f95c15fb17)
(k 7 11 0x1770709941c7c4142661282ac59619688ac4a69332f1114967e97c14f723107a584c9a431a360a23caf979071054c91e6358c5c7e9634ce0e2d841c1c41bf63e2321ee564ce0f4d1335f907829c49186b48ce63f1059196e2248d5e24e6324e8f9074665e831621d4f23187f82c8d969f)))
(br 89
(br 139
(k 7 12 0x8ca649320e7ea2296a4a5183f95e37bf4b74a89382d4c5b92d496260de57a64488feb782a349689d2be4a15e992dd2a0ff0704acb522b78291f4c4254cb2d23f3551a7c8391a23e49c1e6a07f83cb56e444f3146a54d632b1)
(k 7 12 0xfd43c4fcae58887cd60b0709293f829fe0e26b1b28c4ae0acb063266a218e6b07a3a7c87a3e44d1f7e86f27c58c7e0eab2224460a57c44493449163b882cdcff3f8989f24a7f0ff3f839194961eb71258391b9a8888a93ba0f2516e234ee4fc6e7e1263bcfc274b59fa7e56254b12324662a7ed242349f7ecfc41c9f2352a51cd63ef3))
(br 84
(br 154
(k 6 10 0x4f927071564f820f2543cbb2f24a83a55268f12620e8d4788492a41d092ea4e5e23e9f5fbcc2ba3e47d3e1d526a3)
(br 139
(k 7 10 0x4ad2f0b589d349789f24e57552baa684465f5d25f4d5a851a5f4d629532669f16e3ed3e24e5622caf48cbeab191e613f49838ad4a94697c542ea46799462b42b527072dcf328e961265591a4fcfe261069f24c47d3e5b9154ad2655053498ee57a226b15149ab65f25)
(br 149
(k 6 9 0x83889a5e637e8a9a5e638891f445e69f27667915494fd0aa3ca1267a3c3b8ea0ea5b4f92ead9791945509445e693)
(k 7 11 0x12312ab71264be362ae462b63f0911a918752dc5b91ecf18a9397c6424d5a7996e06b9e8753ce261d4f35fa7d6a0f32ac9f1310647afd4a2ac9333cb74bc6796f3d4ac4423c3aab65e107072463895a6315a754f89f23d5623688a3d9e14b399270f0e62ad4b49c1c3190f49957135b91102baac9f3b95b131564bd134fc1c15d5647d114fafde725))))
(br 139
(br 79
(br 87
(k 5 8 0x2d5498ccbcaaa0b390b78a92b2d1134bcb23f4b72752a2b515a4c9420e630cafd5185d28de735)
(k 7 11 0x9fa9a6520a770e64148f45a841e75d4d4e21d56e931060ca7325e4aa0a41d067796a3e0e3073f4164952c4cab71fb1f08f7e95a5bd25269d097c64a4bf542106fd8f82729fc66ba44eaa20c82a2e927108322e274d88ad4275093b81fe0f151199a92a6514756cca770ca93969392932f8894b25afd4d63ea3))
(k 7 11 0x12557a1f5305b9fc6f24a96abea64b492abd1b130af558c519e578defd4989333cd21564996e595747ea0f3546c144447719e935b85295cb711987a4d460d69914944adccf135574ca8aa4d5f2f07714291558cf2643fab449a3d7624c24cca9923c49ab45596331927071079c8a5a364a2366af35784955e87d4c2b8c6455272f5188d244318af899e68b24a9695e8aa4c8790997a8d6e95))
(br 79
(br 154
(k 7 11 0x92abc578fe4eb2c98867b2e57091fa32e5e7d8f3038a760a7eb2e57150cb0afb3bcc659092bc9d79c045787527596fb97c644bdf68c8fb579231f65798c7e9f6a365c6c274b1659464fc9d799494f4a3495fb1f23e2bd2611b31d1c31cbd4625e7724ccb9983aa0a932bc518af31b2ea628caf32ca8aae9f87da68a33893a9313f4ec7de707)
(k 7 11 0xf71132c456bf0711132cc64bd134c99e799091e71516b1120e798b588896a759705afa341ec4bb2ccf23683a2265d4e0a14265c145252f1179c9c979e647e231907f13d83a4e0a0a120b113d90565c4c829cc416a632e2663a387323e630a54569a4460a939784b8b52dc4455d268fcbc8292e528cb4e9115ad35e6fd))
(k 5 8 0x7317e6310f5dc8c4bd1e3f57ef30f312e5a93acb82a22cf0cb3f9fa43ccf10f3ed1e2fcbd7693))))))))
(br 84
(br 136
(br 90
(k 7 12 0x42c4797ef307744ce2282575190b038d05469e9ee5747aac17e8b3488f97b3c4cd2f1eef31dc979e72b41c41916bf389174ad234bc318b63bc4c55853c6506f70f38c8ee6b19ebf479231f691cbc84afc3dde68b5691955c408e3411e68fc348ac5d469f)
(br 138
(k 6 9 0x41c5195a2b63e95c8c83a5628e3f0f09ca7717519497bbec08b5bd050b14199a469fa48389471f247257c89f0e6b73ce56bf)
(br 82
(br 126
(k 4 8 0x4ac11eab2fc9722e79a0c9e25c792fe5719)
(k 7 12 0x23c4f88b5b84b9066b4793f4bc9f3cd4612e711068f7bc64478f351c8c91946495ef0f09f2ad1e5b89190d464fd2b79afc465ee3ec879f655a54868c78cbdd1e43cfb2ad6e232aaa1b4151ce48792b7d97e25c7b946fb22623dee8faacbfa08f71e6b7468799ac55906f72fcb70ea34855c7cf340a8c25cf38989320c97518f34fd7e25c4fd43979e6837b9c6335d))
(k 7 13 0x3ce7e2ae371310647d56a315e28cb73cc419c67ebf14644ca32fc866392328cbf79d449ea561572389c249f83acfe0e1173cd3e8314679aae321565b99f3f4ac79d544f8755589f63846cfde7415f879038cfde6bf28c2ac8d9fbde4619e9f2b4bd27e8d0ad89849c1cad7b9643dd3ec77d88f2dcad3de1f250ad4acfb49923087c7df2a31097c91a85a3d564fd274242dbec5192b49c3d6e95))))
(br 128
(k 7 11 0x4d632932ac505358993597a7c4fd56bf09527ccf9f862c4cbf2555e1e6cf12546cfd9e97eab9d81564a5292b3d05d0f3929e6832f1fb1349a3c8ca1e0499e61f3f3e65e21f3d464a5898a13ec49c3d2a0739fa8445af57eb70d2504a1122a09f31f558bf1a4a15b81413b9d5565f8758cd353e20e89cfc84c7c2ae7f193ec4ed2fa6c3d26a3)
(br 140
(br 80
(k 6 10 0x2d48a9564953f070f25f8425263dd0946d3f2b2ebcc7b9fa8d84ec5fbce568d8a83ca4c48c5d899eeab6292f2363cc8340a7d6a8f2827c85d1d526a311b8a84f8e651c6ceab7)
(br 73
(k 7 12 0x29492a2a10d4be2af73a87925d4b0714a496a24d4859ee7dc96824942acd43cb15028f0a5388fd4248ba56791765e33c9f22a57682a8a3c84976262932528275295eef322a4551a1aceab706b4947bc55021dc679ad220f3a09232f085ce509979ac9792f35c552ead08f8a59fd05562133529448b152ea3)
(k 7 11 0xb316f0b16a3a84bd454a7108f85897c2de65588f6792b4fa041d49a9e6ab2de13411411e72f28e7241d3d16f2f1e6bf28ea24bc79b3dfa23ca31e6cf13943486c6d16b734cec27d6a2cc835289f17e7baae0e2fc3abdc55975e60b52fd029f568a09f2ab07c8833a9c6820ee75409229f51c7c1dd562048d102ab8f7a0b151e1029f56845c54489d56eaf)))
(br 132
(k 7 12 0x3dc16f15b0c4c5bcf42bcbd798ab5188d56c8c3cd5e8f97abf051aac932deaa24c56a366a41ca362c3c4bd0f147234084fa8e3eb50ea5785aa8e3e05a8eaa38f9dc1d5e6af55907113798c583aad2617ead5e889a0e5fc556f4116a3b87cc557e28cb70ba6296afd9e84bd26a38f8fd0e22365227cbfa0bcc8a92ab79591543c8ad060ea1)
(br 124
(k 6 10 0x26e48eaf612fc4f9564bd26a3087b3e6a9289317abf15e49a362aad044aac25e9bd84a186f89d0516bf2862ab71ee0f78ad854247c9284fd35298aa857efd)
(k 7 11 0x2fc50cbc24a8acbcfb498bf06f7b97f4155c1c22a86ceca167846a82af2855620f411eea109acfd2b83c3c959fa83a5efb49a3c23f415590713583c3c8ba5efb49a8c5a97e508fd23e67ad4bf9789fa848fa76509751a27e0baaf2fe1aaba0bcc11583d055641d0d5f8a5495158782c2bd89a2c5e9426328c97a1a4be2e1fd0f2552f95a4df6b7))))))
(br 90
(br 79
(br 136
(br 147
(k 5 7 0x10d2321578d96e56f311941e5e24641a9e0a1cc830810c43fa99ad7ec7)
(br 133
(k 3 4 0x798e6c72730d)
(br 126
(k 6 9 0x11b47c8fcbc20d4397b1c1072f4ce324b52f7dc5c4b4fba3abe44c59cbd3251c39a9e0a3ee2e2fde72b)
(k 7 11 0x837b9155fb1c454735f8a782cac84879cfc83cb498a7a95c24e68a8479e72b0c6424e6ad18f079c84c8c679b1c39966319e72ba19172570907395a0ec7266958f791bcea28d13f1072f4cdf64cd2f7b841ccde62fc22c9248cfc8fa5f1b266266c797d452d39899a5a18f2fa89ad2e47c35bcc8fa8c45cd646d4f054be7319))))
(br 80
(k 6 10 0x4244187bd74c63986159c6482a128b931257194cc6c45e1645519424e30712b84899c5c398b6293053dcc72b8cbcc0b3a4cbd178c859a66621e72b45d4efd)
(br 87
(k 6 11 0x2b50511f40bf4469fa20e86a643ba0e7b48c2428c9cbcd060ee35a647b4883aa0c17d16598d6990d6ad1ec1d5061d4ee35a8d03191fa25e1ad2f350b335ce5321854701)
(br 143
(k 6 9 0x14b40bf4839fa519237b88d204505e6913ac6445ee2a490da0839c1c7b265223f47540c2497919848ad46e1620c7b8e2b328c7583895cbd357ecc47e84c9d67e868799464c9d66b01)
(k 7 11 0x4e50d272859ee4ccf783c641550b40897c6451c8c7b0734ccac25e0f4138c243d9194151795bf4185418388bcac8bc1e1245c7e84ccbe667b8c7859c49aa463246c1c62e85c1ca9a8e85bf662089a4e9997a0f3501ee27357e96e032d)))))
(br 99
(br 100
(k 6 10 0xf34fc216359ec8cbcd2e3f4f3265672f10b3ba3c59c7c2ce16404828837bc65e60a6419e72f23285c14f6af)
(k 7 11 0x32c1ccbb84a032f06f828cb19683176b320a6397c5c4457e15a29a565dc1484a228fafe5e7b17e8c87b5788ca4f053dc808f78ccbd963dcbf88bcc3d8e6889310e6599dd1197a3e1ed5e12f919e64b6227b5fc2c1672f8b88f858404c72f1115fc8cf617f190f74787bc650197b2c3dd1e5fc45e6a5))
(br 89
(br 85
(k 5 6 0x1ee839fa7710b87c44799fa2352a12e3ba35ef1f)
(k 7 11 0x4265e9920e29435976424c69997c64464a5978579432f37bf42bc6f4c8455166f2bd968d0de15f2f25a9ca6241e924c450c6447e6255e033526317979bd330b2320df193493515e95bf4578c61acde32caf2bc665e25c84a7247d2f8c9be161071942c286332f08b979bd4a46422c8ca5e5ecb1461ef1942cfd4bc7c28d022332f42d3220d22af6488329caf10d9ca2a279bc9595e32d2b978638fa5d1af3))
(br 134
(br 103
(k 6 9 0x8295e811018f90157c6c578afa8a02f311347d2b49cf623c3d9029727a958718ca2ea60ee8cd45314044ae0b3946b2c1c51649cf711)
(k 7 10 0x10728cf323e273173cd1ecb0f62fc8f8588f2fc45a5de71109565857c6d113d8bb11931abca38b862a327b235e6222bf116af85a641467b15a51d067e1473b878951ee51a020c584a72a3a09de3e0f651a0442d1e1ede651ce44693985a655e42c4fd1a4e616f328285c7e22ab))
(br 139
(k 7 12 0x1762229895c775195e85a648d0ee2455e88aac3389e33d072229932c8f5d8cf3cd4e2726311e659e611acb67a0d5e2350b11a23e16af55844d3d7ea33530af8c8c72f51a045193144ca33b8cf5084be32fd1054c86347831c654615631a3cf348ce51557820a5be1252cbd1e273195798c8294a2bd92469bc7d95382b3d960c6a52accf21279a36228b)
(k 5 7 0x5d91f649ec425114797ef308d8a8ad3cc456629cb2e0a3ce22cf))))))
(br 126
(br 124
(br 140
(k 7 13 0x13b33c195231747c4e8932cc9f4899224c9f22aaf4187314a9f4b84fa4497494c52ecbca588324e9fa76ab27e2f93f4b8b849cbd1712e9f0c51892230aae3ea31428899e2963ebf08ad345195e455175f5b95122d3f2bd5624ccb26eaf4459e12650899579be5e4bcbb22292a449d08162abe2f1314a5362a2653e44451c7caf0ee62d4d56244a1a5f153159ef7)
(k 7 11 0x5ea44af04acc5224555f1323e4895ef712b4f52a0afb0c5432cc62624cab7ba844a8b72bc52aeca3a38244bb85a566210b4acc55642c2ad2a25eb385c7d2f2d1358f94b42e4a28cf78a8c52a25452335494a8c5626c922a888730cf4e92e9893f88a0c4453e55a8e3e2ac8b11f44532559315ea0e162f425e3e5e9c428f498a86152e4aa10bb95a5f1124a13e67a5cbbaacc626bf))
(br 99
(br 95
(k 5 10 0x5da64a50e247c4c8f6414e2bd98a021163cd0c97a4f5388a7c445325ec2c8a8bd95a164ae22f3)
(br 130
(k 7 9 0xa5234a986f8ba16930938ca7cb089f9292f9494984857c5c46a5ef327c5788d4fa4e32811e61be164bd7a42c3dd3b2f498cb25e93a56bd126658795e9c465a053f3125e1264ba9497a2e9fa768d8c897a4c4b9e6525269f95895a7df711)
(k 6 10 0x15380cbc499174f895bcdee0f34ba9450cc6798f341a7c888c5296ba234c540a4e5f19117106953dd3efb24a8082cc9f24e56102938c9ac2f64a9ac065e2b5eec9)))
(br 94
(br 75
(k 7 10 0x64a0a8118a8fa52a12261ee166284fafe2a28e97c4e0b3112f7d889cbe0b1110248897bec798a2bf12f27d3a55c57cc32745c166217f0b47c33e5a4b65e4bccba895f4bd171380cd4939014c6364b496c2462a0a1749f19ecbafcc62644d5528e97bec2634789c16235303dafde6151309ec41526b39790525a82c243cd7e4bc79d7d5351e0b3112f7d97e5254782c453f2b)
(br 87
(k 4 6 0x12920b111ee64841d232582ce448a2315)
(br 78
(k 7 10 0x2cc49d2ab712f4fd173290995cdc3dd9e979154bc4fc4e6244e02fb2267b8cf1fd96297254556e4053ec916e54d9e9794984893b3c67d4d0b0b31cd6f2f12641ade39a2a41c8393a7e630509f8a879cbc80a6293a930b032a0b314ca0249d1538a7d062dc1c66280a7ce6bf)
(k 6 10 0x1be0a1dd9224c97a7e7b50adc255424bd92b32964551341d01445f64e5924247dc4444933312630782a7ca984aa0a5f9f8f727e85a563e07b4aa253eab))))
(br 89
(br 130
(k 7 10 0x37a4cab03fcaebe57857bcc1fc7348ade7e2227f2be2e8d16e57c2c8d95357e565195e27f314e898a322ae233f0ab88c5d229f2528c9294644ed25424fc4993b499884fa444f89149a0ca994949a5e232f)
(k 7 12 0x3dc9548c7c94a2e858934ae5ea10ca5294b2ed2a1139aa4c319354ca7d2e26a4aa45572d156a985d95e4b93a932de5e28c3ce569725e4ba753e47c5dc5c8f9e72f06b24cbb978f37bc942de5f15468bb1173cd3ea352c644f89f2bc978986f27c932bc4e66a91979ee4549aa5c8ca4a3cd178a9139aa451ac9))
(br 139
(br 136
(k 5 8 0x4589f368ab2ed4b1912f498af4692b44d3e5589793f1341c1427d13416c22550544cb2fb)
(br 140
(k 7 11 0x1bca109e47939578aec4cde67d4c64a268d1265792250cbc489430513a495051268fa8ce25086b28d5d4ac36c950548a7c6597627d462ed5e1968fa8d4a58c4fa8c910552a68d9cabe0a25e47abc4795e97aed8a81)
(k 6 9 0x23e65a7c97a0a4bc49c1502af1223ec9f2055aa31424f492a8c24df650a56a626e64cf51a2bc4995efb12a2ea865f2912d89896a5485b15420cb45cf45799735315924d448cb44bd264fcae0b09)))
(br 79
(k 7 11 0x9918c25cc70908ca64e6464c612e40c64c949cbc8c9f62a64bebe632652f112128883dd2e5fd341b4815252f2f8cbcc5087f888610c2a12123fc44c61fc6b28e6389840a232f1035f498afa4ca4bdde613225d15a4cc53a12aa119240a4c2a6799cc93af9331148c1449cad8294612d308c91c4812452f138491f3ec4e883a2d2625c8b27597059891f44c9692732bec25e2651b2425e268fafe0335)
(k 4 6 0x2fcf31421f72f5da4c50850a0a933cd3ab7)))))))
(br 132
(br 98
(k 7 12 0x2dc2aca132546196b12dd2241ccb5d85b9924bd32cb142578c96593261097a65962455f3945c5c519395799648c498935bc3d2a234991064ba8c9c93238847cf3391c682ab3bc342ec6493d1b542a303ab2546af9784ba46a114633d2ec965be425aa15b81855649905226c948adc8299291bcd5e25e990939793d0f32b67b2d2ebd105499054c853841abccb4792620d33190cb24e568cc1483a5d62c7)
(br 138
(br 91
(k 6 8 0x26f1341cb31562fe522fe5ef90a32bd565fc34293054495a86a0f17105a383dd1d9e17ac919ea124e5e444829cc5ea4ebe24ccb095508bd2560a2f57f612b53b2b)
(br 140
(k 6 10 0x5195aaf32d070cb919e623cad13a4bb2e5f2b12b2bde61e6930913ab2c509972b97acc91a5e11f431270b1972358abe24c4eb2e0a2c48d25699a4c58b2de6c723e8399e0cba0ccd2b79a470d)
(br 133
(k 5 6 0x23c23d2f2fe62f312f2fd7a3e42fd164faf626ad)
(k 7 11 0x4bcac55993072fc5597e25c932bc9182992ad082bcc96993074990515ac965863c8cf314663b24ab26a7c94632d3a1e6bf63a7e867112b41d924ae0a18e2b4c6b10af2fcf6bd1466591f56a7e461469f0af6493750ac62e0f99bb2c9ba564f9f2ad679fc0e29f26a932ad17839174351341cafa0b2b28486abde63e483c5c91824d1e4fd7e0a5fcae2218f1f22e17f2b7cc4448abd5a8d))))
(br 130
(br 140
(k 7 10 0x44e5e931e63093aaf32cb28aba92f332d2e2dc79a4ccb4ecac4093e274ee5092f578a32bca9a2c52d3a9f65c5c5791b2de7e099499965526aa4a765eb312f06145c6cf35789b8276af355754997bcd262649f1264fa7596c7)
(br 149
(k 7 11 0x4e8fe9f025d7a49cbd322ae49a755a09f4baf5e612e9f2c433c9f38a75973512627cbb1e623d2625d3f5f88a3424d3e0ee39a35664a8990f74b07949ce4498fe735e8932f4b0acc299e63cd2f499845253e4bd665e9cd3ab7)
(k 7 10 0x1352449d5e8bf1ccbb20ccb63c8c32d11398cb5d8932dc2dd7b0b9cc5c0c2f32b55e6589f3ccbb25e2bde64bd97351e70b222a4add6627c235762debb2f32d118b86593256a7c6584bd253256cd4569e70b13a48891aeadd7b13)))
(br 74
(br 91
(k 6 8 0x2bc51c3c83a5651b24558bf324a15192b2ac89a0e5753995b248994296a230f4893c2bd2d5587ca528ba57558797e61)
(k 7 11 0x4b42be4641e5aab15e2c65abf04fb2d224bb241462b52e5d97e7b918f9142b18b86589932d43230ad32e468bb253e7f25a1ccbf889261e64f5782b64663162ab222f34b887a5b07089c8d0f3d89395c45768d25a8797e534ab45d1e31cbb4c93545de6444a5a4645eab13117aac7d5b0b))
(br 154
(br 95
(k 5 7 0x15655569e67725e31de6af12e25c9d7984b916554c8459555abd)
(br 81
(k 5 6 0x9f12648d2d4fa5c32cea2bc97a2ecb56b242ee1e2270f4995eab)
(br 88
(k 5 10 0x22e13ead97897accc70634ba7c59c3e0e9323683abc9195687af427592cb)
(k 7 12 0xaf6492f1b12ef304c52b4f8635ec8d2e15b314ad92274af2ec264f34fa5c2bccb6491a27c2aa4c634ba2c27d3a57976758c84fc642ec9d4995e8d0f34f89f2f6467ca1e972ecbc465020f32651a56abc55af4cb48879a0e9d09f4eb244997aab0ab1953256abcc220e8d20eab5d8a38cf87c6c5e99ea3bcc4fc1c658995989311932abc388aacb4b53e18c555ecbd2f13))))
(k 7 11 0x1975f264f32cc32cf38c8f346c5c798f35fb1c888f342d662c4f328ccb8b91132c57bccbf639b44885197e732268fa56978887f65be456917659e62dccb44436a1a7cabcbb9e8f332c2ccf9508aeadc8bb2d114893c1dd0d3e5325698488966bb8989f0ab4fc5c27d0655c34a1be54675))))))
(br 138
(br 124
(br 136
(k 5 7 0x2471f2662c4a3a1bec4bcac48d3350df65063e16e9512e46ac65691)
(br 101
(k 6 7 0x234a1a32a1292b0a32b10a319e9738d44465464ba4a26e8bbed19b0984448a13249795818d9efb568b709f3a95b2f0ad7bb3e3291)
(k 7 10 0x5095e24caf358a17bc644653a508ab57d8448d5ebf0bf17f618f8af27c4ba4e322fc4fa5f1992a8c4f9265882bd1acf1f62bc31a5e5e930f78faad22ad14217e5896ca58fbb091758a4c6488b5faf48b9662ccbf16639cae8ea14e858a4c4b68ea109595af45eab5224bc8ba5ea31633308b9ba4a2846f97c4d5eb7)))
(br 136
(k 7 10 0x41e4e859072dd0b579e4b323e26691a7df6a4b1c4bcb12ae0e20c4ed2f5bc1e0a2469dac48d162b77dc5c4ba468785bac5f60c691a7c9313e46bcc1f687a4d2abb3c92343c1ecb758bec5899e498f650d3e2cc9327d1a166955bc15232b)
(br 140
(br 99
(k 6 9 0x1ec3da7ca4871589ee93216294b19d8635789d49a3c416462be164fab44165ecb0a515e9126a9d8284ea3c4353a9332c97abd625f92b2bc97b2deef3)
(k 7 12 0x15af712650a92f313a24d2240a93050ad579962bccb82a3e2751b83cd44165e2756e47c2da7c27ca197a3e37a744bdee977990b2dc578a38fbce9209f4893a9328c4165ecb23e2449d122af9789f51bce6ab315a41cb732cf34f8ad33d0b09795bcdee5f845a4c8795e8faacb723e47de691a7d4620e569473b0af8394656aac28c918f95ef30c62bd5647de69f196309224ecf34eacd630d))
(br 152
(br 86
(k 6 9 0x19282a747da0a3ed054fcac13e9d649f624ccb82c5c33cfb498cf65c346493e79b1c1fd0b06393a16794b8972ad22bd)
(br 131
(k 7 11 0xab166a114238a7c1c4b7599054f85d98eb14162e196919a8bf86a344bcf32de564162e11a5b9a45da4ccb9c90d45e4a9518e31c37acd6232c8b07f50acd6e0e2b30e2c71927da55261c49322e79a0acb4fa7449d964d45fc2cf64945fa756e0ab27cf282a44418f213e835fa74e2bd)
(k 7 11 0x31c1b542235971715f82af47d9057998e3ecb73ce2e651461f657e0abd5b905658c9415e62dd0b4348591b179c87d8cb82cd47da0b17b0a243cd92272122bd4e56f5f82867abeb77dcac5b94222c4ebcd7abf)))
(br 148
(k 7 12 0x7b32c4145fa0e416c26145adc2c27b83cd430a6a0f730d260eb30f72fdf61e74983b1c7da0f17065b3cf62f65e1e69313a48a848289567b2d1a20a5fd84a1105598cb4a80df6182cbd7a915bcac20e5fd44f620e9320e7996eaf122cb4685fade830d)
(k 6 10 0x1fcb74acac26afb5691752495838f320e7ba7c63ab42dd229595d442be0e5562e10232d2b6d9592b31c63ab692b10a4c1d6604fabc8b568973c85fadd3b495e8a4c1c838bd8590779ab58f41))))))
(br 78
(br 150
(br 91
(k 7 10 0x464b3252bd24af92024ad177d9018291741c8bc2c1ec98a52935ec1445e4af9a5984809013a883d2e4a2628ba7cb5a16b30ca92af60a731318285328c9342d058b837a2c7b20a730ee95a0e935e8a32948c97e51c95f327)
(br 131
(k 6 8 0x4666a4d48cb1cbd97a4c98935809358ca7c499668297a17e58c643d89f47c066b0b20a1229fa5898a4d7717)
(br 101
(k 6 8 0x4a62e33c9f31e32fb02f65e67c4e5212b93a7c9597acf98c1447c8ccbc8ca4d8e1fd7a49d1915393af48991393cd53f01)
(k 7 12 0x31c414e69f13e202932ed8e42d19216bf7cc942f5f6829f22ccc70b11769185cd448be63224e5993f353e424e835faf4399667ca36020f6c710b8ca029f080a5d3eb38d8f718e5997a216939dd3f0517b013e47c90b8987cc2def1913e405f220d7abf92a648c88bbe526263053e44164f010fb132f9978fb8bc653ea3))))
(br 146
(k 6 11 0x10b21680c8c6789527d265791731c9f65889add7afb2030f0f22169528ce62169510b5baf6962f424e0e9528e4ec914622ecb36827cd6fb42e931921a6393e42cf32dd7abf)
(k 7 10 0x5fc2cb2c4c2be273505e9e665c8c3cd7a0654ba7d97139ac047d865a2d17246f989839bee1e2546497f3583ca4235e607993add1b1294ac1df61e51b41e1e41cf35fc3432c3ce2e9f1e685acc58a5ec71e70daa8f912f0d1493e451c34e27720e79a4c4fa0286b2d4b19)))
(br 150
(br 72
(br 124
(k 6 9 0x47c498eb190499942cd1a758ca64519624aadc194758c9190579d6332f2562ecb0b13992e4bc55a8cea15616e03270f70b2dd2b11067aed27889278b88f858933dca306f4c9266793e469ae3325)
(br 94
(k 7 10 0x20b4307182c9c4ba1f0b085d8493a17258298a990ab25c4bc066a27cab939394d6161ec9362c1c6296658888bec25e6b014fb2c8086f2634b9290742d1362888a0e6310b3d9571320e85acd2a41d1326288c5c33cf651d5f4fcae0ab7)
(br 74
(k 6 9 0x7b19631ccb3dac43db3c41e2eab20e41e6223ca38085898f2788a7c6393545d1f0b20e18ca32cc7da7cb142e2e444828fb8898c82ace56b7)
(br 99
(k 6 9 0x52cbb1f685a024065f350cb4f9621019aac4f74c9947b9f6649d41270b29a24d330158b142229327cb241c83c066b05)
(k 7 11 0xcf18a9397865c4d1afb1565bc2c23623051f6838469660a2226d42c42cdb250b3058b852d13194758387585c643291a4b94d2ac9751889a5d962c4a34149392f1383c066a9f0b7324ab2262adee8d9289f2acb742cea216468498fe8d5b9660a4bc32c85cbc58a4e33072530512625c8d9794647c9f65c066ab3)))))
(k 7 10 0x4999e5bc44888af92b1182a7c1b45ba54ca95c5c315621264bcbf889ec48d2e20e8ccbd1f49b2d4a4143aa0e829ec404ea12b49c9d0b82a3c45e0e80883a572782b2d3ec70614456e13f052630714a49885a0b274fc458e4ac85c4409f98c144fc464e62b2d2ebd))
(br 130
(br 94
(k 6 10 0x832bd430ee2cc64a7e569918a8592f216af0e29f3b9120aa38a7e56f303db150b5783d8e29326aaf98d3e1c4635984f9c5570712e55ab420e9f3c9562369f42e1a216932ce2e27c24d3e791be56b7)
(br 87
(k 6 8 0x9346c652512546d3e42c49a35e6b320283a4a4d55d8cb1c6282aa06324f51988c5c2a95f468f35b98a8588d13e8598a46956330d)
(k 7 11 0x59a6451966b720e235072de5641cf32dc27d3f7996e8d5982569f8cbcc3f8de4fc1d8e22c815762e2dd0b1bd0f25683a7c5891a378afc1cad3f92b87cee1a9310246566103198b919156b71565b91949d3e558685596f0d31d5a0ab0f6519e69f2ac9caeadd2a3cd1716e79acc5d55d8caaac70a714eab2be932f853acc935b8fe2dcf34fc351b11)))
(br 98
(k 6 9 0x64a1e2bc97962cb7d8af28c65ac633171320f35792624d971958b1c45d5e16251a4e1e28cb72642bde6658933cd8eb18cc3407b83abd92bd)
(k 7 14 0x4044be3288a035d0f341d6656a3e658650fb4f966555797a13f2343c26479a35661553f1980865a0f0115a2b52613e555793b65c656204ba7e0e7dc644fc048c8ab2ac35473515a6393e86885c1d7a2cc8f997172f67a13f174354624cb327d2b11a85c34bd7bc942f60222241d7b272dc2b63e88c2d562c4cf2ad0b2de1e444589074fb2df641c838bd85c959295)))))))))))
(br 100
(br 99
(br 86
(br 122
(br 132
(k 6 9 0x2628d21c4da0445473468979ecf33084bd364d4088f2669758cdcae9154087358a544bd364591b47c30c54f642c69cbc97bcd2e71)
(k 7 11 0x55c1c3d93f05156292d382c2c2063242e7222f1d05f9ee8f408bf3dd3e43c66a2a910b5063a1ee5260a7127e47a063215707415170f613f394bda70b98ad4699eea08af22cd31a6f740847ccd2f46c59bdd6208d34d2b3125e710c634d1e815a93909b1a69f1a68f40d455225f5111eb113e9788f79d04c315))
(br 143
(k 7 11 0x2163f50942cf6121858bf485fa84d0d56530f145509588fd4257e3f5099098c42e7278a2a22a71256132314b8588ba5efd25f0943885212971ee7755acc4f84a962494f33912a92c86164555525612584f107b27e2a9a89f92c85fad3)
(br 87
(k 6 10 0x4dc476930722e91842c848383dcbe0a1edee6122e9189a81a48859ee6f1922a456821fa7d1fb1d40869c2c4c916f309d799ec1eda69f90891c1479c1c69c5de325)
(br 94
(k 6 9 0x414a0a72fd282a4c544ac249b834e5e34c7f79c169321083afc21dfa83cbc388c2208fb3f5a69fac890a14fb2520a4150b20a799091b34e2a1e61331)
(br 157
(k 6 11 0x1fc2cc6b4b91e45cbc25d663f20a83a2e630f74797e2fe8e2fc9734e5e7b10b41d7eab097c5df24660a24a8cbccb37e9f687)
(k 7 11 0x3dd0b9b8634fcfd38c64979e6454f1828f383cc483869bc60a27e17252467c8f310e4f95669c5dfa27ef31e72f16627da7170d33f9ef2382879afd2f23c49e8290c9448e4211e97b4e7331858b318c495e2f32ae0e4bc9f93f9183d89d4dc8c7ebce5f051e70713151d275f92141452dfaf397c2cef49))))))
(br 122
(br 121
(k 7 10 0x97a348591a950f21072f2330548abc5797eab10655844cbd2e42d29425014aad423e3212c8ba344190b4052a24d1f279688d23298a92852562a23c7d1028d25612b12168c9258090b2c437939425272f2128aafce22350b11a5a877234d65450149cbc16b518cac51ea9)
(br 131
(k 7 11 0x4542448d97abc4aac4a1aa6ab12f4d94985ad422f09455622349b5a90b20c9f22e6324d528f22a454979518bc25621b44aa127913ea9a455617e7ba5f2945454ebf0915626c935e8934ace55225c3da6c8ba0a45d069f13e8faad6a7126245d0b21655d0497a1701969495062a20c85abc85acc49aa44a93b7b9533caae7285)
(k 6 9 0x10b45c8b8bf34e16a90a645cc64bc4de5ea91372565eb56990b0af699670520a7b8d32ce5e58c64699565896731082d756a54c050b1b)))
(br 128
(br 121
(k 7 10 0x952cc4aaa491a4222e322ccbfaba14598950ea4292b2f5492149d629327e2157e255415996a2552758cb454a0a2a65e2d52a24aa95faf47887741c893c851e169790b4bd233da648592f41a757e11eb52428ca1562af)
(br 126
(k 7 10 0x2434334e3e34e362d4bf2f6a69f20e8f83d93f1f4382168f1b49c5968f1f9092728f1f5faac549562bc44af52726b1f9097f0b05f9d485a15661267524a85548526524c9ec9f21d6a1264fc1c4fa241de6a90aa69b2fd7b2f)
(k 7 10 0x1211370921242acc486160759098536af23e93a16426320c33554d36b515e8f893ab9095eaa4485324850a2f53a23e5992357a65e22f48fbc497c848f54c9442d2f2bc939a64d952bd4c85892a82d7497cb44d8c659c850b1b17a49c96c7c5ed4d561cc83106bd2867b1275897a54a4e5e4742fc955488f2bd6b510934e859a5c735a8a4c14ab1d50a50c935ecb61707)))
(br 146
(br 74
(k 6 9 0xab2f42fd5659c14559661a76113721549151e7215fc2c2744e57a9121449bc5562156624c7995649bc55307)
(k 7 12 0x214b320a90abc20a7ca45662fc429229f5e883cbcbf23e91122852f552711074890a1492f60e7921627d1f7ec85051322153abf5589920a915992d3f42169182ce4216f3a5a7242c849092f4d91748e0a4bc9f2360ef1578fd3cc78c1c1e707788f315ef17ecbc839fa27de2bf1f64c9fa79c85527d))
(br 140
(br 56
(k 7 10 0x135849fa8aa3482aac1e69384ac4a91ee489263dd5625e6b2fc3e526f7548a911e47d3f23e773958a141a4917ba1625e771a69220e79ac52f0f397c2c97a2a42bde5a2170511eb1266858872a4d72f9d84f957073f63eb5)
(br 50
(k 6 9 0x2a68ba76fd0f757bcc23efd42885599621fa851fb1f5a88292f7ba3c3dd0290bf55f3713b16a42c5e0e45c57cbc5596b3b7e88f4ec49a664bd337babde683)
(k 7 10 0x4ca74839e612f3cd3b57a75fb1509a279ee24448bdc3f5ef2157883598f33f57e08b98cbf073cd62851e63f50e156fd265ee1570715ef358ad442549838af2a5e64853215e9d13957a4424672b1828798f77e966132f7579532120a2a5ee96857bce429124223c9f12620d1f3b9cac50a7d)))
(k 7 13 0xb52c60af30a994a2a2d515408a90f78ea156212642c5c3492642c55e3070fb0b342c2e360bf8ac2de63c42f4e22fc2fac50b150de4bcf63dd56b583909212b32d491855c2da659c6c3d842cf669215621a441a1441af53e1dc38af439a15560de8559842acc3893a45e1242ac437aad270727eb2a162356611e6911e931a685a4e8558bcd2b31))))))
(br 120
(br 124
(br 86
(k 7 12 0x478fd087574fa144793e97a4c1dc9f4ec7c979514fb2c3f4b731642246631d64aaf2869e855a163b0f12f579f628e3e1272748c93cac7ec7e9248d4747e4b1509ea7c938995e4bd961d44543bb165e872ae3f0904750b2551897cc5254569213649a7497a72a38f92126ea4ce5151468ac955f17)
(k 7 10 0x55a15fb1305ba16273119e3b91723eab9c8a4c4c2ca8589a2f315b8d313e8facc57d2f89add96950bf4a8a92cc7eabc21d2ab723eab898af0fab315e8f11a4aa8c469494aade2f2508724d465b91f5594d4955e2de1e15e49552fd2dc2aab6c7e729288598a8e2e2731f226b711f58b2e12c5))
(br 89
(br 128
(k 6 11 0x2a443d1f3ce6a8d23eb520e87a36131b2ced1d4949fa43358fa145a88712a93549314a50f47e9247e6b57079cd51a47c2fd533f21f354289f23e42aac8fbcd6b4127e4fe362ae3ed3)
(br 86
(k 7 10 0x10927e4f89f6595f1b0b7428cb4f84fa14939f893242f357c4c9fa2a8d8bf16a9f9585faa4af92c1c5b92b495270f1268796212542b4d3e20e7e9fd0f9d92557c5c41cfd9d8fd799091394953e8ebf62f1f)
(k 7 11 0xab4296f0f0cb8da270523689bf49a90a47d3f5a95327e0b31083c4ca32fd5228d1a264799564152626a55c1d054fa4423e57c5dfa1565d8390779aa4fb250f313ecb8989f4fe3646c4fc962e44c79cad1747e1228cb752449c961e24af309728e8e1ae764ed1724af38f9a41bc7fa99495887f4fa148f8fe1fde65b94723eafcd53ecb24e0e95)))
(br 84
(br 128
(k 7 10 0x34cb7125479137e90f44d6e44de677141559254fc1c7e9131cc839789f8387525439a156e495e6bf17e1365fa665e49c84c3d1f5191f7e84fd7f1f7989dc944f956519272727e4f9471f83cd43e8772fc8da6d0a28d8a28cb70778fbcda721)
(br 98
(k 6 10 0x15a92c5d1b14628c43926ad90890a6c579268f10e49ab434a8e4b0f0ba47c933889fa2f1f1473b92c1c928799573f8992b8d9494a62e44c57c6e42fd10749913579294f63f09)
(k 7 11 0x17e4ed57b0a928511e27ccf42913aba7620e9f8f90720f574ec4fc7d7e33c5599f0f0ab898ab2fde64fbf44fc1d5e7d0858d96e4260e21e8aadcf30ee498851a62b07a493b0b734d248dc3caba3e54d2f9dc1e4a952aa4ad1f9e849c4d2b2ab178e8b2a14959089323f170ae26693c1d3f498a91f0d6af27c83a1e27e269311f4d8f3579572bd1f4f9f49d91f8bc764aad)))
(br 79
(br 86
(k 6 9 0x6314782b4c82a4c45525838fd34e0b4920e7ec7c7e92e3f497863a3c15a6cb08fc5497c95fa32d254c60b211073f469c963e2dc97b4c928af8ac1c90ab23ebf69317)
(k 7 12 0x8da26fd25689c145591722f055bcc45f96e196872acb79e8cb48d171972b065ac5a65bc4e0a5245bb2df641482ad447996428855f91f5a9573516e2d4b7a4c5e0e950952744d49b34d2a8555849e0a8ba556e3f5051064988d89a6b0757c942be5e2c4bf938b52bd25162cb91a3e14657c960e26457bf43292734d2aa3092b4e8e978939949b58b2c82865428d34aade4301))
(br 139
(k 7 11 0x11f314b124a62aac495465763e26ca334e92ad20e4d9495687993583db5250f34d91f4962abc44d6e0eeab11aaf928496760d2b5a4a8c51847946919288989abd8a1644151d4bcbe9311e87a1492a26af21e578af24cd397d255a8b23e1bd1f4d9624ed1f12587a5e8fa6c519a693568f31e692a0f152448fb4d564949ca4afb1270720f2d22a2c52f69d256e95)
(br 74
(k 7 10 0x21e8fb3c97bcc1a70179996b1125518d326e361a73f47de6ab14628c499e67f1564e25f0f4d892c15a6ad20a28c519949fb4e0257cbf898428eea327292a4e1eb712f4b88d4bd0e0f705425e634d2625c8f1a6ad1a68524c4d97ef3082a135f3f91ecb588f323e9b25e8f9094bd1e67b2d6b2b)
(k 6 8 0x9322682bcc5797eab0ab20ab798a245b95622475578ab0cab74ec045590f16ea3c4d5e21e9151b14a4925878f389889afc2bc3d0a20a89a1e5f4985b926fb1e713578af13182cbd96ad)))))))
(br 141
(br 144
(br 84
(k 7 11 0x7da6e89a14899374288fa7c7526e27e26859eab48995a2b4ea09f2aea71342c64136bd42c0416ea147e7a34e029519e0c68b578871f67e8bd80b3d362322990f4da15561571f156a151b1479a16504d318a42a455e18a9b16ea11177da1ead1177d90a7d5e84de82fd42e763cd0b27e3f25)
(br 74
(k 7 10 0x10998a3ea30fb42e7a2dca362a444f9314f56e5594647c42d6ebd32d23390a3508792449d5e837cbccf659cc808cf47e7a47d463149f2cd962f4cb47d5a9714621f3d3ec98859c3e7af79a9252030f4d8798593d24a80a7a7d96c7da1f2b5b89b2dcab28d8a85)
(br 98
(k 6 9 0x136af0ab28d0a0f6a319e3690aab509962ac8098c55c4c2256e3d8a155a8d5e8b1560735ba45361ad61224488c242a6d5e44d0942c65d8485cc44dc052ebd)
(br 146
(k 6 8 0x1f456a8c458ad4f89b5ea742bcbd32cfa2f4b327c5997a7350a4417a4656157a44fa42d5b390fa15e8b15e9f50857a2cbd1f69f568992bd6685)
(k 7 12 0x27d96fb12f132562be6f050fb6588ebf66e3f4b789a147e89715e61568bd0c2ad3a89f226bd2261f6b74f8cb44d66912163ed139a8af7eab41f69f5ba1627dfaa142cf42666a16efb42d0a42d4242c4e90b3556cc45095e284af215662b4a9a5c15e4fbdea6858989ba5f0513e8565c642cc4b9f45b93e9d12e4eaf60a1f432adcaf27cb30fa32af50b01)))))
(br 139
(br 152
(k 6 10 0x27cb32ac9d156a31a651bec4f9565989f69c2c5aa127d90925a9117a7aad496a12854a90965cf428dea659663d47acfc559968f4a92d1224285b90a955abd469b2d3eb11a63d66e34df72f)
(k 7 10 0xa35560e95b144a84abec409630565cf42f4f21462cca340d850a20f3b5489521683cec13f0542ec2bd32d2325065b15f60a951b160e2bcbd1faa10a950a547d8b3205facb9e87d9facb928b54541cca37daa5eb2919619ecb9589ba842157a951a6cb9e93521f2b15e8acdc5184d956f39b8519cca91422dd62854a89116eb165cf5eb09))
(br 149
(k 7 11 0xd32aeb3099414bd7b87dc94fd20b09a3913105464fd4bacc3f5094c8fd5e90982b4e5e9f109a387ea0ad39fa1e21e73152b314265882a7c35a54a97a97ad397adc5e8bd47d364247aaa4bd5b8549bc3d502970f584a0a5a9527ecfc7ec7d66f320a7989d5689732c56a7d6a4144bca53115a25d8b095e9151432912f3dd1350c6487a6e89c2552cf)
(br 159
(br 84
(k 7 11 0x4a4fd11e4a943090aac4d257e89a955a093f1384ab4495664f5255b93e1433d14689c95570715e69842a7cb711ecfab97a43c5e913a0aae0f010b7358fd406761468727e3e1f44be268b23c4f9ad5e2dc2cca33a90a62a1c9f146cf50c6491901978b14bd667989bc240be7323eae5e8438d73d69c056e4249797a494a19193d69c053ef5)
(k 7 11 0x4951f22692abc84bd44e89d35882a4a18b09899ec8b4055e405052264ac248292a57913254ae3f4d3438bd5624b053f44aa27090897e88942c053ebd05b93ef5829054288092af513eaf132388951c6ba256729116e558b6858484e63e5e8d37a90a870e63090a9f5a85097a8717a7313d80d74699562da15fab3))
(br 154
(br 79
(k 6 8 0x83ab455e2b312af192262f4cb9e883b2e6232c712a46595a38c25eb512621c5ea28e97ab59646497a8e658fd425315eab6268b1523ec51c1d059c8ab2f5fb25)
(br 89
(k 7 10 0x21f0720e87a3483ac44660a262bd32e124f5fa425eb2f15e4bcf72557a1eeaf4c8fd1524aa144a8853d60a9937c2c5784895c89a344ac2d418f8a910e40a5c44e32988957a9be5ef31ee8587ecf63eab)
(k 7 11 0x11f1920e43e333b15651856a8c9b162ab31c7c89a3222c9b089bdcb155a3d8a3dd1356abc256722b48f28ea20c645cde12f513625c91255561a7374951357867c4d3121e97854c953167a6c928c589abc87aaea619e9b05787aac4287b264fa415364151356abcc633c84bd49c9fb2521e224ad57c4c3cd1397cc516bd)))
(k 7 10 0x10744c2730583a275505b99691948629531384cf41c5222be521964ad0c65cf612f515244e8221438a44a99cc9489891c265f310a1c15130975a90b3d878585315553ab79785aa5d9e4144e92542a542253a5a9053e44c9ecbd5301))))))
(br 85
(br 124
(br 126
(br 137
(k 7 9 0x2147d102c513a428f227502ad0774295a24c9d40a84216325089d56a7c1c47d4289ea151550890a15154d55a2f4a0a1454e7aa162bdc4d6c20c3330fb27a0842c65222a6acc644d50b610fa4890b3d50e4289)
(k 7 10 0x17f0b10256c5c5f84793e85518852669da1c9ea7ea5a762450aa38b8a4d4caf99e15f5f41ccdef191ee3dd2e3dd0213a671ec27d3b43908f7214af1ee5fa7542494909ef194f5221c4154918ca2422f2144b14214e240ab48ba85471f))
(br 91
(k 6 10 0x22a33d0b1319f2710a25af52a95b0f12d87c2c4c521456264852d8791944c255eb15939310856791c7a9ce2f4d11342eca42d17968ad8ac947aa4e254af859490a338922f58792512242cc62f39)
(k 7 11 0xa92462f394544c4b0a7a499352a4ef1f4a8af43c8bcc41dc95848658bc7d8a18a50c912052b0f7a8214f567c9c96a2b1f1224e6622a51940c5e4aa30e24b8849dc33d0b7aa3e973c92511692c5509085944ce47cc619f374c4598c71f3891f49cc519e8f9317b9c547394288fc85091164fc549da3e8ac953aad)))
(br 139
(br 88
(k 6 8 0x21498a122bdf6a32723d61215f3915f0932842c64f5489318ac1c22a5f8f8811eaa94789c8f59ea055ef3)
(br 79
(k 6 9 0x1eb2510a96942fd119828af7d8fb92847ccb192248fab5fa7aa8c999392147317a50aa67e1428528d5f07)
(br 133
(k 6 9 0x48458ccf390912793933bf50727a9ca42f309e9539c9e64b0f12524b135b90544e0e24b211354b6971379abc4e50298896a12912d5394a8b1ce493828912a4a8ad6268f)
(k 7 11 0x11951c1449bec33caf5191e485397d92d7ac94316421132189899a142460a23d46938c8af2464afd17a3791e4e55f0724a19f4924a90abcbd7e8f52f60e5708524ca32bdf63d53992840953132a21268f409194951f50a8c1131362c85fa2549d11ea32bc4a8af51c560f1d))))
(br 144
(br 121
(k 6 10 0x194952151713233411252c60a808b72ca44bf4a989cfc4950b5e946284bd54afc2167a29713928549dc85a2e024f5197b87e953139fabc2ce2a494929edfa0ee7b2c602254b31de171f)
(br 126
(k 7 13 0x126cf11545952af9bbec9295f0915090b5319f3b8c832c760327093a084548545ab4c58e8a34f89f6783e98a4495a5715e3bb3c44a4c42a6a28d8af7a983ea1462845a1512af0ca6291256af43d831a153ea1a3c4c4554227d5a22d8a142af27d279289f2fd2780c2c49c773d8772ce160a1548ad2d95f4328d3f1f)
(k 7 13 0x20a878fb54b148f9f6950f70c57ba8d0a4150b3ed1f3c898c150947c8991f4f8772171f4aa7686ad147899130a342b14951124a95b157d8c580a0a2bc80c3e1612a8c87b80c3ca0aa615d53b2c4e9a0934abec3cc2e72b727628c3dced478082b6a70f1463d93f278289d27caf49d1f23e5f83bc3cbf5b89f569e61725)))
(br 94
(br 169
(k 6 7 0x10f424496164a525879252172d42626b724a2032d49626fd2524e4fd938910ce9f9522447957ce64b07)
(br 159
(k 6 11 0x4253110a54c0494907988b53f602255012468309ac05313b8c59e93530c4e127b21e4c43cd7f01848fd1fa84adc276969387754bce2616e93a7492a44a983d0444d1f495fa2a60e9f)
(k 7 12 0x4550923e92820913132fe02fd0b351cae0af31d0d133d8bf8592d4e53f0724e8f885898bf44e8244cbf47cf628f1347c4eafe16f320a272d38a85fbec5f90157c4c4b525a0c3c8aa5a9c8f54c64b0b5b90545496c4c9297e4b63f0b7987b8f230c5430cb48aabc42cee4fa2a9d1133b87142d664fad48593ea98388fdb441c6295a38c4e8213b1f80d65fb49)))
(br 89
(k 7 10 0xbf44c4990a1ee854f97f0715a4ec49d4e0f0f0ad8a8f396883ac4f79c9017ec7c3088fa5dfa23e87ce48fbf4929258a90f9c91f7eb4d0a22683a7c8e8f783c3c799fa7bc7d6a44c85a0e4ddeebf03bbde0e42d6f0f1ef1f54d249c9fa24a7ec4c7ec7c5bc641cd3f07488fd3cc27cee27d0b075a8fd2dc8fbcc284e63bc1d533f)
(br 84
(br 159
(k 7 10 0x11324afd0a0ac2a344d8a47e7b091fa5b87e9f48f91f44e83091fb1d3b92523afd212f35fc044298a9285ac056e4747d9ee89d05fb1904f9f5098089f232b1077629431dab92913f252a7194885a843429c4a10ea4288f5ac04a99e689c941dca1428714985710a6347b168307)
(k 7 11 0x47c87a3e62c6487bd41f4954794628dea1eb0f42e73251133e893d0602fd15e14742d04518933d4e24ed0ab13190b504ee4cd395453e43c465ee84a143dd0987a4c479467ba12f50b17a98aafa9c1c4652249e0247c5797f672328b1de822bc89c7c279513bafe16f3))
(k 6 9 0x23f193d47aa3e8aa123ecf547e72ad1059cc9423ead898811c491929131472747e02fd15e4cd2e4b525429259c89d214f52bea707)))))))
(br 78
(br 86
(br 144
(br 146
(k 6 10 0x1fc9b127146b2d2c737c9dc28e3e43c938e73f499969510f4985fbf50ba48bf9d9968b0e64d8f3578735b8551a526a920a6795e33d1742d05a488bbf5961fa85d2e3e9f)
(k 7 11 0x34c27e871544d0b1a705054917378aa0afd105a49964d5059f95322e50d3e416a74908bb2cdc4fb2dfa1e7654544dde6a1cd6271921219e4fb2e0a34cb78990b4d44fc144593f15a188ad0c82d4c4d9a67916e69cfe5e27e9522de7310fd42c549375bc4eca3f53732c25cf669953139a90b16e4b953134a87d9a72f1972b0fe5b84ad2da73f26e95bf60b61))
(br 124
(k 6 8 0x9bc644752a44e6b5126b0923a5963244e6afd22e27c8b8985f26a97c4e325252b45c8b9bc5428d41408bf50a2b25)
(k 7 12 0x454b0aa7091f6829fa32e121ef1941482bf465c26a649d1f12582c2ca88d398c4c196abc16a27e8cb84d4ca89fb619aa7c89a3a0f389bf64a8a8fd21683a2a215157ed247ea2b371079fa2a7ec94285164aca0bf51549c4e322475522a4acac89cd612a91fa1629f2a469a06a24dd1f0818ca6acb849515741054fb4d97271970920e34e5e9bc566317)))
(br 74
(br 91
(k 7 10 0xa342e4349107a6cc4484bdbac0495a0e4aea220b2b90c94958a312b9093758d369222f379892b3e495a849bc848bcc64b1529280843e0277699494052549aa48aa4a8491310f9fa27259090b41c57e0a8595f89c847da1683a2e22d179bc54959133cca35f95383c266221e6990f44d7b2d4243cd135ec860285)
(k 6 9 0x2a498a022429f5fa8c2f5064d87b2143daf53e2f52651c1c4864a2f48bac6622fca92f602f319e1fc82b3c49e6258525424fb90a7d7a1fc8f1278292783a7d62cb))
(br 128
(k 7 11 0x39cbd0b8290ab71468296a41d625f832b2c929234be0aaf2fcb790a7c9a8bf929255bbe4aaa6a2fe4a10b0713e9abf45f884afe7ef32aa92ade8224ab7242f369aa40fd3d9e677579963cc919e63ccfd979dc97d4d361534865e87a6c92a0aa125e89a4282a256e49483913659dc938cb41c84bf506651210cb357ea253e1532f1070721620c854fbf43b8839fbcc0cb134590f39add7ebd)
(br 80
(k 7 10 0xa31155896f1722a4556e22ab72fdfa28c8badc5196ebf92be47e8f3256b78a879afcb70bf21dfa5bd250a174908839ce8eb71e6458b73cce6bf92aa48a9318288ac1cfd1fb05aa8415e647d2f7ea6c7e907414cf4db2c41cf68991744d0f41d0e1ce0ab71e65bafe4abd)
(k 7 11 0x2dc1dd6ef90af2c5064845462e90adcb165a7c428f92a444d211ad329f578855887524222e9f58a149093f055b8f927c17f2790857c85f2083214fadca08afa88b790aa64a7d1214f87ebe4829214ca0e22b217e92165a7d5e5a84153e7ca448a8cb82c856e27c34d96bd1322f60e45d96b5121828bd8a8979e72142ade6289)))))
(br 148
(br 84
(br 43
(k 7 12 0x1e70111d5a8fa4ac1c3a96a45d8afd1ee8a98a930c5499fa21269a6c97acc934c89f9eeb326de62d4849015a9c448a549f9233ccee4e526c551c7c3f64a8098aaf1368392520e41d0943cbf24e5ec54c9015baf411797a8c5fa5ef32de121c49797f511261c4915bd7e0e42602f5)
(br 71
(k 6 9 0x284de0819cb15275316a628c55095e212c5499191ee49cac2056b177acbc1ef2b6789ca54b55b85abd44aa862f1d10915f3f808f747509509094ac84a033f14240c5dea8d)
(k 7 11 0xa310f628cf8ea64b70fd41cf328d8a9312621c93519e6495155ba84426024bdfa425015baf422ea3212b7469172de3a26449a8c8bbcc45509a38d6b797bd47b8498eeb326e5e26c938389324a17a8733c2aa4d8a7acbd323149296a7a93f45d8b2f1428d7983a96b0128479843cfe5e8bbd54681)))
(br 89
(br 90
(k 6 10 0x11f51d047a8f58c83b97a7aa644ab2e563f48395e932f0f551996071979364a9be0e0a330923197ec5c28cae4889728d023d44c92a4895c8c9ea81979194049f8a340bd51af3)
(k 7 10 0x10114228d2a15f073cc25e5e8bbd51b15069cbd321427ac5d460a1255a72f6584dcbc3d5463d50157a35e6284950f54692aa35bc248091240457c95320fb2f475424951afd1ea4996e20e7ea4c7a93f23e9f95ceaf32de824d51522a7ec948f93d3de0e8bbd51a46465b4c9ea4afd2ba8d08d232455ea811f91f2bca5bd4aef30e2469158c919495fa9320a7a8e62bade5e91))
(br 94
(k 7 11 0xd384cbd0712e1f71748b2c8492548bf4659fa47d0f10e4ac4c5a71754cae4acf72f4dad41021ed22c5405fa286cf48c20f39425eb530f54053669cbd32af1fa4049526d6a21e7b13143d2242480c3d32415432f398b522649cbc4961e5aa6c89abcaeb7)
(br 74
(k 6 9 0x3cc79a8c2928093949943215183d4af531472f48adc41cf34d8f55b88acbd1f33d9641c83cb451c7c798815196ef523e21c989bcb7978fb6790947b2e2eb5)
(k 7 10 0x10128428c89b2d5e44c99226915bb143d5224ca3a32d1a3f4fb1ea929841f69162ce47ac54628c5908f58484bd8a4f7ea2a815785256e519dc4498aaf0a37da121948925ec548a62cb13197bd4224f511ec557857996650fd65a24f551a056b17)))))
(br 155
(br 71
(br 84
(k 7 13 0x34c26ca0a12bf38884ab4c5409225893f10b7ed5c5bb4d0980a147eaa21bcf322acf458f32dda6314cf18b73848cf7ba84698c6465254556eaf1153c9a68492522a8490ead0f258b14959c895a2aad7ba4c1e7011625fa5f19ae9174945897e9796b19a884bea2f98a879c5c8b9e642c93979cca6c8e124551d48cf342c8592679cbe724bdeef5)
(k 7 9 0x1631512f2c596799394556f0912a05bc259695588f51394c90940882ce42dd63094ab2d6a18c57522b71fa3d61231449c16728aa055f1708512a215a6a15b84288aa5596915886333d5a25e3a9ec932dc5b98c1626327831bd5228ac5d5ef9))
(br 64
(br 126
(k 7 11 0x972b42b52633c809e5094daa4b51ee244ce3dd2e21c9aa42978f8852f4a11151e7254167223a79c65ee932f8a9378569431742c82bccfeb31f25e819d672f498f712641c84569f254c4d9e3dc9924b0520292af61644c526422b6a32f1266727a4289b9cb2e2eaf)
(br 101
(k 6 7 0x10510557c5c31457c14f225c42abe272108bce60ab509b5895a1bd1f1fd664bc975a88bc648bbd55f09)
(k 7 12 0x242af2a25fa42a909123e89c2566137094855e2cd6a494c5213012129cbd5532f0829233e5177ac2418c939c897a6c35a4e12850c618c794d87b9851349c555e42c24cb39ca136b0b324e2a7a85fa2c85936799294c5e89b2cd0e67d0c678426469b44cb34391349cbd522bd6aad1055991926b0154901202b35a9351a654c050590837acc932849e8ad988b580af491a568bbd612f3)))
(br 50
(br 87
(k 6 9 0x91aebf4978899bc6365c2432d233928624e5e2849dab4993d831c5ccf65905405135bc8456889a45fa2b4998593911a50bf4cb8b89390acc426822265fbf60215a4bcf742a4c92a6642bd)
(k 7 11 0x242fd09565ac4254bd4dab44853245442a85f23f5215e8b1484909f27ac552ab72161f284b2c50bf50e22a8522b0b3f56eb3032e42951964990f33d3624b213f542f95b89310a5087b97c7b9fd26fd084c7d0e3fb2c9093f1fe124f49aa35faf320a859fa3f9059f90587add669117a22f314052a32c47ccb8ba5484a02bd4d8569970910efd42c848918cbcd66b5))
(br 84
(k 7 10 0x97c049324a80af497bd4858f7424bf4399e55ccf4bd26ad2166793633d7e2129b2fd7a21d422b526fd07e91784cbc7ec85366784852b50c257ef30bf808853e9212f435a42935690b17e90cfc8aa42d34254221d2f2c487a2a84afdeab7)
(br 89
(k 5 8 0x5acfd2dc5690921282a456e65899244a17ec5c5565e568915b850cbdfb0b)
(k 7 12 0x2424cadc4d9ea26d96b519632e42ad11732d623cc1be2ecb5a8b522e98c547a997091972156a5445d6218c7aa6c428da1ea6d69a856e0c667c24fd56be433e2e8787aa1e3d5a72f25f0b4c85bc546596e32cf34bc2482a1245596455091259fc8485c156e9112148a12fd50852cf74bdea98c5443d163187995c248aa12fd1fa4be2a3f64225cb743c309427f84b4d5a2247ea5c26317978b787a6d6abd))))))
(br 71
(br 169
(br 84
(k 7 13 0x9342d13226fd22e899fa0b724d2a62c1c38a92f59c85a98b3ba0c74508b74a9178393d4d62648d177ac24879ee839fa1333deda852764bdeab5388c52d497946588c5214cf7b8f769ce47bbf6922d48519ea310942a4e271924649d1343c99a171948c91b3eae213574ee8269c04508d3499235786345dea34c2562efb22f0f9c87927efb13267afdfb25)
(k 7 11 0x16f3916e67ad45895a5bc245f8cb414b7488415fa84ab5a6465010e64c672939a749212808d3829134250167a1484a0af55aa7c848815889199709103395786310232d2ab112ab7488a326248cb4a8a7298d2498a764c692850715249539946f50c6af20a7e9f612b3984b2d6b171493d61e2bc918b892abc4292ab7117428914aac65a44c45d96b112a89adc44d0aad848b722e92a26af2b5faf9))
(br 139
(k 7 10 0x4b4fd42448ccb4e4c209e817e891c2440ce50aaf13e4a84acb56213962a055e9108344e7e10707226fd998829eb3f4b66213e40bf4418955893f052926595efb9c8c5254af24699a5ef508197b2e12b50af8c9197e87d9073f50689923199f9491f69da2c4948362abe722bc99a5e9ebd612a9)
(k 7 12 0x10ab11f6859faad23225a858988cbdc56c150191ad483858c167220ab7489fa15a8516e958489515a4252a7707bc653e48ccf84a14cb5acac232f38587722caf808af8391d44c22e73197b87bc1cfd18a5062648d2b099593b3cd0914148e1216b4148e0292c4c264b721c9397a7624b33142f7918714950144d9f199faa40cf2a3239f9ef1942d135490b7e82b50b130a943c8e12f9)))
(br 126
(k 7 11 0x5e8246964bacd272f125839014961624ab328e2e7f0a94d9174bd666f09b0a693548ad51b3c3dd0a494829498ba8c82b4d5a404ad5aa7c47449c5df64d44298b2189842cbc1a6a38b8972a48597d244ce2ecb10a5465f138c8a90a949bee4aaf)
(br 101
(k 7 10 0x27c5eb3e47050794fc1c24a653155e4c4fb2630569857b152548c5c929177da023dcd32bc5798c62931569e60a33caf056cd4c567bde272122e415014659eb523295a268392344c91a6c4f9671934e5e13caf19e4886357851b3d6b1912f8ca6227caf9eb4e2f09)
(br 131
(k 7 10 0x101126c53d45794643caf4993f2515e404579eb514fad449c38c5e0a13b42acc629eaa90cb178e821ead428af5ad263228c3e98a3d4ad3150aaf0f227d0f51aa64b390bd2bd264653e15f7315f9ebd62f09)
(br 81
(k 7 11 0x54c4c4859f0f15e4fc243d6328083bc1489c648cbd47ac056a137054642fc5f994aa4d9530190854c4c89c6467c044f5198bbd6132f069c5e0a20b498c92748c67c3deb3922e2ce1e2fd0f909013d55325)
(k 7 10 0x90abc678bd5faa4465662ccaf90882a273116719167015a9250717bc64f517b01548954645ec04466c2808b398bd6132f12f1178e8f7415ea47482cc48789f82bd5a7394292f226af848b32fc9333c4f91943c7ac2484c4d272f54869abc3da7d6aad)))))))))))))
(br 88
(br 99
(br 121
(br 157
(k 7 10 0x41434e2a2b60b3124ef520a42ca95f95f0c254cfda70d15a62949838a9314a8a728d256d386bc41e33f56878ab60e4b4828896997f15988bf41485ad446bc4255e25a8955faa4d386852643052fdeb1125a93ade20c6311583a4ebe57841c1d7e0cb828cb52c849c96a214f12d60e1f4b55bd2182d265f19)
(br 47
(br 140
(k 7 11 0x3d8f731906851067a99661095a66d32668342899a0d6b110856993350cc62d49daa9052d49092da4a14f53cc9c12d42a7dee25a853d66ebf25a20e72a188b881afa0e66af20e1069f93a2e25af59b86b10665ccebe8f)
(k 7 11 0x22a2924cab60b312164cd3713a4acfda70d20af5115568ad8390515f4fd2b2d1568297e69c56622144ae0b391334ada6b586893c149594993ad5eb1104fda6ad889493160e1f457a34c52562be2ed386bc44fd1d919472733f8d89fb4d0b90844a0f394b6224e53f4844b4f14a896b4cf14296a8916a788b5a4c1c969495abd64f01))
(br 36
(br 128
(k 6 11 0x78c8417ed32a447b16468d89fa543297f053d6436916a4857e3d5522fda62fd2f0f59ba5e8f6292c918a4ccd6a41e7296c44aa8fe4b45ad55124b60e1fc25b495aa3deb27)
(k 7 12 0x243054244fd6a5fc4482869d2612ad08f24e12c52121fde2196f1568f162c1c25aaac252a2562235f4fa5ed30b642afe2a48509196ad828cb62cc45257e455a65260a15e8d246c51338ba6ed384869a1434e2e91d24629a6cb246af78825552bf10ad312b9cc144fe46544d395a66f1246526662a4d395ad6230d12782823e4eb52fd058888f2569bc14ab25e9721697afe12f5))
(br 168
(br 140
(br 71
(k 7 11 0x1113d44ba9c95a46938f10e2b515a7925e5f4910d7acdc0e2b58881f93799d7d437a9cc8891129caebde862be66832562a49d41846aa49d9ba4c528715a911414b2244f10c29c9e293ad5024ad330f24897f5a93a46cde1acb)
(k 7 11 0x32c8301e692ad7aa5c658b30f2cb38a4c4bd061eb27538a720d32295574b420e5e93bd44cca75ac44e212ef5568568e232b4c3c55a7906e8365a7c454e20792755a08330a7c99a5c8d38cbdea16a52cce22bf14e48c7b9272f4cd06af))
(k 7 11 0x22a78c445262b091093c6930711d08f659272b84b148a905658bd1b55d62cc482915132c5848ad265e24c4314b5848cb78ccc7895a5fcdefe1329cabc8eb2d1a1334ada6919e2a5247051a64cd234ace2b588c3449e0a24479292b52a622156710909c65ebf25f050ab234a4a5d5a184a913a5aa5c8d38cde12f5))
(k 7 10 0x1391394fc9c8092b86bc4404f5978973d57e57c8434cc5418d3314f61070757891b144fb4d9617f15485eb092921c53e1e49d4792713a90a2a23e132f7a86990649cbc479073357c642d4f134c20d6b19998a940531466462fcd39588f16a78841ad4f13c88369a7e4f11)))))
(br 101
(br 79
(k 7 10 0x1153d4297177ca1422e52e4e794992724e7f18d199190749d1941c148ca4e51c49d2246d2d4299446672939e4c61eb4745d06fb11f41c869128398e6a5444060a7993831a1632f12722728580842c051212b09436560989e6430521af10f309569530a5a894b7cc5c7ccbe32d3)
(br 73
(k 7 10 0x27633053c44e4f1869ea7f3dc8c9e30722a6987934de31f20e84a3e3e5094792142484a3e0a4251f69c5c83a2e9d9157c88513a42a3d061068f2124ee326f82823d0b1920a83a12c57893107984cac388a5316a27cc65a72f)
(br 67
(k 6 10 0x105918909f284d34849f3398bd7c233338ba3c78c7c568b5389054258a444f94684e95b091770516a6295a52bdd3b0ad8a9e2f98c931465a72f)
(k 7 11 0x888aed44f98c9013d519a1a0cd3088c068e1128cabe3e2028cabc8f9784660b3726229e0286a1229e335f12b11f1984a02465f32f37c8c578468f54656b534788caec3c90a84951232fb3e50908998a1a95b4e72a718a869093e5ea18c428d39ca9e32af2122a3394b5098ca3cdf17))))
(br 131
(br 73
(k 7 11 0x1c4808de57859e5f013152f2d1154aa030512d09752a0b514248591f1bc8f9dc54e257cab0f339426022a32f20b170ca82847cb50a2bcafa3e2b3b41c645791e8c88f6285451b1722a3290b1941862d8cb34a91f49e02f1)
(br 85
(k 7 12 0x93c4493bd4426b64648c9c5ee6301e47d3890a634f85f94cde4448522ef539ccc42ca9abe6f299531bc5690a9f318f11125692b1125a852a29695384bd4e7431114690a96a3e37acc939022f4859894b4ce2e434f53c44295f194c67683)
(k 7 12 0x11e6f0bb47afc9706d2063220686831065988f0af468f127719429ea8331c5c398479ccb337c2c3c6a62651712f0b17f4317e82a327890110aad20a95888416a2b5425eb5339896a2a54a12bf2d4f1414444afa8c6478a3226471a8c5d069f)))
(br 136
(br 86
(k 7 11 0x10d3e4a5414952468c9f64654982827e0a5f69a1423ef5558f71e4f55f9437d92b5260a1e4a49230569c8434d0b17e69cac7cc7eaa2cf2345d2b82885afd057ac244691f55897a6695a47095f884cae0a3ddf625c9f17ca70891ed2e42d25a7151179589fc8e8647d0d4690d93893a5e850f253a963213ea711242d25a6f1)
(br 122
(k 7 9 0xab3ed051f71517e82c2417f27a98892568649d2f41ad45f9f64ecfb8aa121ec9792f85a2e730878ba0c9d8835265e8b98d6a8f2322ac80927a498c730ab45e661e64e835a8a1bee2a24eab286fb4164285)
(br 140
(k 7 15 0x10525a7889347a947da1a1960a969e221c34c8329cf79c9e282863a9a7c4f90f0b11e82c5cbe3c427d064051e32cb5f2850914191e0afae95da19ee69a0c4793b3da9cca21c3dc2cab07b55a2e5f14e41ced1242d234bc27c8f91a5f3925e85cb455a468b97c29cd252a5b3b08f5288334d44e2b5)
(br 128
(k 6 9 0x141254429a610aab246fb091d950ad344ce44a8d310b0b0ab4497ea1c9ece2942ae86857ccb41e434e7299328d342c4cc9d7e34c69a1c34cf657a3eab057c8cbf34cf655c2d12b5)
(k 7 10 0x42646b53c45a9e282caca197e1cc8f27e7b95bec8a869a5af91f669c550a1574349c53b4c558872ae9253c2d6a4b51b12d93c145a97e46bdc2256a16a55a7e5a5fc2c42ece5fc252b3120a484f112378a3d4a2445faa421c9347923247273dbc52a20b392467da0b211125f8a4a24f2578a4a25a6f1428bf11e8926646e46a9247272470b14e5f912292893db4d6b0d)))))
(br 86
(br 120
(k 5 6 0x3ec4bdf31909dc5da70d0f2698c550d2f7c853b15434be131f)
(br 132
(k 6 9 0x2572f91a5cab06350e46bf03dcbd2e4c52b4fb4c48cab46d8a2fcab11baaa2ad3248c555450eaa8d7cc7c39859cbd0546859cbd2e1672f5f91f46d56f5)
(k 7 10 0x55a8659bd442e3e2930513f0b1f659897a5ca769ced0b392463d616097aebd65e23d2f9dc544665e1571f117919f6859c855a5ef52f47d8ab4be32858abe44fcf7428314f30513ed35e87b8f2ab07985b4e3e13eab1195fa3f0b2768cbee862147aa7c28ed385c7e3613b524f582a5c29323828b385afc42d2e4fb4e5f21)))
(br 141
(k 7 12 0x829f6c520a2cd0b0d1f682bd48f90d1a71f44a567ac24558af216464e50b69896a644b5214ca14558ab858b525cab628b527e8569ce4215a655aa6c23ec9388f85ad442aac2bd6a42b4d122d4ab415eb011ea18d5e9d93b2771f0533d8c629da6af4c869c8c54da70b1a647d3f59ced0b19)
(k 7 10 0x10920a7c8bf0f649cae12c505fc8616828b509369cac20d7abf84cc425e5a0e2b5a88b39d8448e241ad48f897a491f41926c5848329a6af2421c4b320ea29316aa48b31768390cee0a19485315f3191065fa4624c839386299493a248598a4b64ebf249192fdf301)))))))
(br 94
(br 136
(br 85
(k 7 12 0x44ad43d52e224aaab43e9124a906f548827ea738a256b271672ce8243ea60e22bc7f4117e57974579ee8e07ac8e1f6710ab3438850b539974255224256a7b4fc2c1ea809ed5e109a0bd487c1443e0a96a552223e87a256a9b0892b60a4c62a0f6895a8ad1135793e8942b4c3d4e21f49ea250aa9)
(k 7 12 0x131424f6b50bf2bc485094bcbcf648469c25270516a54bd4152fb29caf3c94243caf12a4c53d24f2b132f53da7c7d8af918631ee1e9b5a8f5113404f616665224ad4fd4c979e72b4b856d5427e2627d973d22a5acc4214b54f89f9fc05a71b10a1264fb4c49d2e4192b49d1769a460a1273cbd42a32734cf248c16423d5524fc9f216af136d30f638d456b0d))
(br 132
(br 141
(k 7 12 0x314a740457cdc26c634489b9bad49aa9aa1a1a80a63232562b67a4f5eb0504acf4868971cc4b95e4fa167a8927b01248314ad97cc6a2d309b5a90b3152e4048f895a5e5f3118a5acf5a6a12468b8a1a6f357a92f2cd3f2161bc42aae87538083291742d2a45d0b44a146990b4bab67b0f)
(k 7 11 0xcb50cc49ac04f523ea193545e0e44d23485174fde6ab0d32ad5a2ac26a62a4e5f0f838b525ed365d4c26c31afe6209731afd8a54e02292989e4637a833aac8f8c50c6629ce5e9703d8e69797b4d5a0df1716a69cbd964bc698ad314f5a8897275427f0fe18d3f91a424f656bf79cdc879a611741ad45690a5a9574143e0e1174fb4d964dc6294d9b91521682bf2d42969f1fe2ed312e34c92a8c8de70d))
(br 124
(k 5 7 0x1214b47aa742ae2a5d89710f9caad0a4348f92145686ab48ab4435a6cb)
(br 128
(br 84
(k 4 7 0x34cab2d50b1b1565ac1c34cb59ca42f3)
(br 156
(k 7 11 0x57977052369692327e4fc9d1b829560c659c6c55c1e1e21af321e4faa69fc6da6850c58d88dc1e1e4fc8143449c9b3152f1b828f31664faa69fc6da641c9fbcd569121ea993d2249b31883aaca79f8f341c859a6538e24dc6d3eb5)
(k 6 8 0x23e93bcc4cc6c658cb41e4e4fe376911b4284292692244aa8ca9d25e4fc6d332d1122748f93ed3658853d5051224b431c150a89798f343432cca3cd7e7aa7469c6d3321)))
(br 121
(k 6 8 0x42d0d2c29885fd049197e47da67986c540ad93aac31a5e93cde620af3c93a4b132a49861b0513a3c923548790994ec9e0af5)
(k 7 11 0xf50e29d1561e61e25c7921a918286320a9111f4b93e79698448f2ab07955aee8624c34d2f3797ab47a98a6989b10e9723e87aad2210f1c4f30b156c54284be0a315f7614c482c343c92ef54c855c3455b14f554c6c13ef525e276627aa1abb828bb4bc4ea7df613efb09f95a63052be4fc35a6cb))))))
(br 101
(br 79
(br 120
(br 105
(k 6 10 0x8dc0490c4c8a87f88a0b2b13d8984150a6351c9395850a14ad8ccbc9ea324066a95856d3431d7d0586c9ca38adaf9324850127a9cc35e71f)
(k 7 10 0x434f9454319333505b10c86a326332a14109aecf4c679a5443535839122133526b0111b9aa4f0d329230f3275683cab632a311f4d86357e6a23f194290d0c679cf441cc7354aabc2570d12b86c1ea2404418ca829330d292ad9390d5b8ad12ba896e654d6329d))
(br 78
(k 6 9 0x98ab4f53cc850903cab4f590bec4865e939518b85bab4829c4f25f42432f45d2738d45071921a2630556a020f6ad11741526711338b8f39390597a0e32d3)
(k 7 10 0x86a2e4be431b10986a0c4863648c9ca2b272728ac661a79127232a9c5d1e2332115331947178d8654648a9e61a912320c67da0b211f7178d8fb2430586abc80837c5e1248509829174848cc15010954f51997a2f098d814a919cbcc4a8ca3e50a8a83cc5456994950f28ca1613171153c90a48c9e1ad3)))
(br 89
(k 6 11 0x2022de129d25e5d92f2367b97c86a5e834882fa34834ec644357616e7f4ec144ee3624296c4c9c949968df07af819c5563246a1d224ecec8c9194ebce3ef107f5ba2e1098da1e5ed3)
(br 124
(k 7 11 0x1174b450d1e2be1b1526e9090d25e638ac64918af8ba1245509478819ba843f847c566e232912427911927cb65e081488f296cbc96a2a8f8b91757bec15f21424c61bc8cabe2e2dc8a9fc84a2eaf9b8af2135f13957c5e1ad30f625f135b9234bd0e48c18b197dcbd1f279472ec991a68710e49c7c2b4955d9a72f95891abc486261fcaf91d7c2557647632465f634caf89cbc4994657c7cc6f1)
(br 74
(br 139
(k 6 8 0x2442651e2dd5eb50af7d8af82c8410a8f274c550847b142bea29b21a4e86347add6a21a6f47c0ca6f86abda709)
(k 7 11 0x93a3e57ad4798af23e7648c9dc7d271a6579a69249c34d6f1b15e69c7e7211f1b2bd32f11e62d456bc51f91c243cd5f3fa5e8f8f357879abcbb2781fd6ef111f3fb4cbb1093c67a23ef14d9eaaf31c846986f4be0a23e49d1eb58881fcb74ea848f89b2dc91a6e8f97ad421c6f97b4e1220e9312631bcc9192d2750979a3c69a0a84a0e6f136275271f1763784ec142458b0947cbde32b))
(k 7 13 0x9bc16425a86378847de2638c88784c8c1e4d39096a2b5077881e4fea334c829e23c9a6939c851c7c8f2be333b2324e96a13c5f69862b4cfe2d51e2769c98d5ef30af23d271274793b518c89ea1ab50f223c47b144356f1f66547ad6a247da620ca99bc9daa66357c66720de57bec3d431c655f059083795f051121c632b50a9ad4858ca848f8de4649b224a157b4e1317)))))
(br 98
(br 84
(br 121
(k 6 9 0x1414e45a63a17f3ba09079ccfc46cab0e30da8c2447e7220e660f5a8a3e6e18e7611ebf9588f2bc3d51e57d462f190872564b28e1af1)
(k 7 10 0x119293097a9268f09316a8cc5e1a2328f24c8b92e2fc7d5623e485262928fc662ef197a8c3c62e0b54d9a69910f69a148f89fc8dea1e30d27f019d890bd62ea34384cbd4852bc80a3240463579017aa3d571b05f823c93a0ce5573f808930af3d6a68baae122bc95a2e931178f926a30a39da15e307))
(br 124
(k 6 9 0x51c3c57bec22e6351aac43546d306995f2f2de6e27236a8d572124621e2ae3ea334caf9c90f0932652e57cde5f0911f1272f21e8b9199785f8f92f8998d4649c84cbc44cc68babd6ef1)
(br 74
(k 7 9 0x47e72b5055a16365bc843cd5345d1e41d5609795a851f1568babe361e6af23e57a0e5b9494f4af79ad61b0915695889428932ac24e7242a1d1783857c6c57c8457927175b850c2484c5c46eb284857c8c57c7e924ec69c7c2163eaf9cc35e6f1)
(k 7 9 0x49956d308f2be1612e854388ca15571b057a4de30709123d518c842b4c47d4eb50838cabe722329127e4ee3ed3246277398fabde2f323e578a74285388f55bcd6a34d1b9081e70d8fce4839e7190af79d25e317))))
(br 95
(br 121
(br 134
(k 7 11 0x13227e991035188830ccc579eb518cad427e66958b39dc543c83ca949569895579192653a167472dc9bc650b2126621469c46564644a8959db4e3ef108d5b92312a31ccd5e093237ac244a84ccee3e4eca50839da555e0999bc65217a9210d631d048d428a0c845754a2256a2474942955256f14acfc5a88c9a74952949465ea4fcf14acce22a9)
(k 7 10 0x4b63ef11e2a912d476121e27ac443c63b0154cfc44d3a5484aad4a98880c3494f52a54c266e2a48a8a184984256133d4646996654843a12a94ac45e32b16669956464af12ad378884cfc44d0910a41c66ca2869bc65eeb323e2ddea9f4e8f114a42c6469c048abd55321))
(br 136
(br 134
(k 7 11 0x7b96ea50838c9a67b912852545b91a21cb75292b5113e27d3213e31cfcf7479273d96e4cc44d326516e24e693da56a2b510a4c90b1e4f62a56f211523c9a62a47934d3e49c9515e8555869ccc69c9d6ef1)
(k 7 12 0xb53e49592b10e7ac8e7ea90f509fa4a1642414a8a556a214298e623280d34f531a3d53530f6234957c8f95784791af511e9513d3d642405199fa1552ab09756844d3b4396e63528871565ba255241d270e72b0ad534aba4ccc8ca0c2147d54c4c3e95a42b4d3e1a6ad11f699528ca15660854ed528716a9f152ab2dd2af1))
(br 131
(k 7 10 0x850858aaa42849ac552d4eacc5a95e0b39da162b0d04eace5b0116e59935558852acb786c244ed0e13a42cd53e10a8fcf5150859ac649e893aa6859ac055221493855a1667490c639a548f86310ea99da0e1a10b2b2771f10a5bcb566f1)
(k 7 12 0x2ccf92125a884bd5528f1013d5524f842a7d669d089a7e3226a9f2a602f10f94783cbe55678895156b31661c4e69f4e92112a699670910521682accd34fa743e4c6227194f882a7da6f197ab44153e2149da0a277214b52ba69fd664250d5a85993e2752b2d13a1fde2a10f1598f14261a850b3484f94e850be5e32f6981ce428486b8c81e26389a4f3f4860286a1429b2739bd552b7))))
(br 93
(br 134
(br 136
(k 6 10 0x45cf14147896a2d44296aa93c9ee8f246478fb4145292af13f89cc1447ad64e3ed2312aab548712468316a2d5528f1ea428835a97e32414b505b4abc56f3f0b21565baa4fa41483bc52aaf)
(k 7 10 0x23c8bcfc466768bc3c1f61e8b842c3c7897c78a555a932bc49d1e2d4f19f9271f32b87933579094fc9f91541484a561e9310f3ed2aaf9cadc47a1e43e1243c54cfc4ee3295a2ef14252645d0f7a841a171923278c5d5f07))
(br 120
(k 7 12 0xb309e478a326511549667d2324545ba95f241d66a10932be5e4d60e59c04296922920fea1319272b293190ff137c89345d66ad0087a8c8d2f43cf72b8888d1173f8b25b08f8b88d97a4d5a21e97a2efb2428bc4d6e167494d4167119d92f3d90f4bd272b2aa0e63fa3cb7a4c5e0e95)
(br 85
(k 6 8 0x2b456a331123257c1c43d5a44457c1e2e9505091947a147aa56222468ca3c8ca2618e870f56be411e858c85ac6445d1ef5888632028ccfc47c5e0ea9)
(k 7 11 0x21f19404a11422854a4a8931ee0a5ac44468f21e442a864228612ad082c24a4c54b58b9173e49c9222569316ea125e122dd6b534a8b52465ac04234b5889117d88791bd48a89c8df534291a4448b96ef55ac65528f1662424dc047c966256a90853789720d26b34cc645092a25d66ad9788c9eaa9095a4c7b5096a955b88caa449acc23caf8cc5e0e9d))))
(br 91
(br 134
(br 136
(k 6 8 0xb5a9ce42d6bf3322e0c6892b6be4e60b270918289115a44bc444aa54a20b39112f14289f2256b3f)
(k 7 13 0xf13facc3da54998f19393f7984cd3e3fc5c9ecfd0f49e7246449d2a59ce4224fef19d89c8a778cfc9c9374ae130f29a79a0a465393c50593a7eae8502e73978c5d2b4a8a90f1429523fa567e454a9242958859ca561e20a23305a6c9c4e5f7174fa4c54a2a428912a48ca16723cc4de731744842ce43f86542cf435a252aaf))
(br 120
(k 6 10 0x27cb31670116644d3d465f2a12269089ea1552035c5d4b192925553d88c4df244c9fc6d66891f689966ad1498b8438f72f8991b4749c8af44c860295)
(k 7 11 0x57c84b3095534fe4552650887d9480a332d4550af90b584a0210b42c65015492d4544662a857c9cc98879c448cc1509958a590850c241ce0a912624fe322a72b84a0285598af2430115f094a84295f11017d0a57a267f010895a89dcfd0b1954c6c4ad2a27d5a22b2b4c5f2808a912642a0a2155a9f13f42ace329d)))
(k 7 10 0x2122be32f313d42512224a18ca8c888af7989ca1e8713944abd470d050a3e57c263615f0179a5412a4054e858d84395719405464650179821a874d9c45390d519568988aa42029b21295212a18d8418e29591f869431912347e1b017982ad1ba89c5010f327a29e63178da8446441ce4ca4ac9c9518ca0c4ad33a8a729b38c36229f))))))))
(br 94
(br 124
(br 80
(br 78
(k 6 9 0x80cb45365b3145443e424565ef5266969374b433e564d97e1b5eb15a3c9484a2a17f0b9884d9ecb723e9797e89cc64afd)
(k 7 10 0x1259b9b4196979bcb4629962b462b2e6f0918a8b92142430a273121625ec584a5e6efd2123151545dfa2128acbc7e9a71765869c5d0f5b8316122a62aad0c584a2acb1ea1eb09549253d51569adc255224be6223ec584bf66e730f25d885a7d2207b89d7427e1689cc5fa2ec4fe62911377aa4aa95b819e3e48515878f53f5152fa455aab))
(br 72
(br 85
(k 7 10 0x10143450d2a9b2824065b3d12a47dea4c5124d9ec55512fd1ea1370d24ef52a88ba544acfe62b71553891349533298be1e55513d216afc85138891393d063e2869bc548fce416e5d93b54caf437ac861ead)
(k 7 9 0x11121ab70b786ab42b66e32e1a2031132c97ab58e971ea928c78895a6591322a791124aa7444e2b0d5bbec21d665b8fd32c529ea4aade52404f50b74a92d38c953a4044dc9465bd58e27298adc4fb2e1ad3))
(br 84
(k 7 14 0x22692a02ab43421641d057e1c485afd8afd2020fa4db4c90afe4a1a65fc944d887cad612fd214065234c80afd8f2f6283ccbdea990a73990d31df60f588c3497b1d2e1434f9cd7ead07186844a75f644c38a747aa1e735f8710e28b0459ae1a7d10a5051186a027aa25a622c7d0f5aea2556b7)
(br 76
(k 7 11 0x90b14978f55bb4c4250f5990f5b8795f87ecc47ec85014b9943d6423d61222ed37eca484c3484a5a1258bc85f64c490a63252430169842e4b214249291197892b4e16fd5fb1c86896a960212738afe4a0b734e5ea1c85ea9d)
(k 7 12 0xc72bcab156127699f6f5639e434d8e07d4fc9d0b12a7ba6c89b4d568514155898aad09088a867dbd58f2121a55c54f2ad21a1e5f64851355889a86fb2ac8aafd3a4546d22a7913155a1a852629d69adc3ed8e16e7f0792154a1bc972156663cbc97a2e9f69b2c4a5094b462c851128313558286c590a231f13b135f848557136992d11f85a275511355b1662fd)))))
(br 128
(br 84
(br 95
(k 6 10 0x1c5295aa4a18e84ad65e9909f8f8ab8989b94e161069d31c849ce5efd0a9c95297ea130721a5a88507785a2d5613a8721a8b698216a70f39adc4fc91cce22426822132347e6a3f53f9287aa8642f3)
(k 7 11 0x1e65bc8441cbc7ea0e9e82ec3c8dbee5e1dc5b9e75d156fd89d542ad1b1a655ade7a3ec97978fd10d42a0c97084a256ed31fa0de3b975e62956e1123bc250aab89d048387ac84558e73f5b8fd49484b14baa120e0d6b79e8559e64fd0f5bd050b1569f89816e8ba98b79fca48113e26ea71b1064251b4db1e5eb5))
(br 76
(br 90
(br 151
(k 7 11 0x2bd094b48b2cc5791696ca45b8b749d1620d3e59a747ea4e2fe16212a8c8d36c70bb968bf18e8da7e4e49cc73ed4b252bf7e8bf43d6f3f08b1cc4492d5f9ea63938b32250707b88afdfa0bf88a36879ec9f4d887a369b10f4b64e42a2c879cd6f531662fc2fcca55176598459053e714e9514b467c266e2ed1f49d8f35)
(k 7 10 0x31adc8dbcc871e6bf15e1ae0a4a88fa1f234387112afd678fd26a96bcc968d39faa7115f9ec8fa4e9192717f231065fa471f639232732786896c4c9cc16369f09ba1a875998e46e1e0ee35c143bc4d5e21b1324e83d2c4e64e8dc153e24efd3cc63c457f0b))
(br 95
(k 7 10 0x24a24b1c16647cc697979e64dd0d063979e6c742c844b90b4595e15e65948f3127aaa5a9f63bf418a979792f94a1a2466163c2459821516b7a9879bf48988559ade5e2cc8b12d4bd661dd0610a84add164185844cd3459514250665109554ca42a4b2d0b7246d39f8d320e8393c153e9d)
(br 130
(k 7 11 0x1f4c518ea9a1a6f25e85a0c8593ed324a42d37938c791a3646da68509139848a7e36216932ec3e98a9163cb49185798c6f79879a46af2370f3d869abd0f858c746d3e176584f54b89757a045d92e25dea7315e16f614299430b1e5f2115d3291b0e32f0a52c9dc1ed3e24e7b538ee4bc93a7d0665a88772242164fd0d1bb993f27c4f96f2f42ec26510f3da5e4fbd6429d)
(k 7 13 0x10926e86a442ee5e9d0959091b7e9272a70f0e68d93b2f968fd09f4ecb50626b1304fc4d2f2dd3b2d0af89bf4578af9199e5b93e97c84cafb18a424fd216629f687c84ca3d4c527488bf6aa224639f427dfa85994c596a5c8591326e7f4fc898f590c3d6e48d0b24685c4c1de16955789091b898c74acb49092325430c858e44c929eb214e9953ed30bb12ad37e88b21c948bb90bd45da5612a1))))
(br 68
(br 126
(br 95
(k 6 11 0x2949ac249f966849cc97a7ea988b9a9358f8b7938a394b754d6429d10a90a3e9385757aac42e4234e3e54e4ec70f6678a9ad65e2d56f29)
(br 74
(k 6 9 0xb327c44cde8f95e4fd1f2bc849229f96aac978af2762651d2f54e36fb13f8da2628e9f8f8a3abc9f28e4fc7e16d311f11f55ce4a9ca52210e5bcbd0b9890b0f65bcbe12b5)
(k 7 10 0x8dbec5995e52d364b92983ad432966509f65d07d996ca9a8fb34cd7210578af849966e15efb2d4d30cfa9a5e365543d96eb507d9a69f3296b354e88b47c2d4bf3f2bc4892e429755713052cfd56294734e91f46cfb639354b93f1d5356983da171f0f69d96e67cfc19d1b59a7e63cbd6a87)))
(br 66
(br 95
(k 5 9 0x24f690b73cd3a63911988c752cb44dcc779c848396f09)
(k 7 11 0x27442e5aab34c2dd0b55ad48790f16eab34e125944f91643e6a659091b242c727479a26ab969742ddf644da625c31a6c63a956a6b0ab46eca21e2dd1b69ce469a1f093285ba744b9a71b13ec723e4f86f13ea9c45223ccb784aae5a1bccf2dc8d99e5b91b7995c7b0c65bcbc57c2d6a950af25e363995654d372ad1b96888aac34d6f0d2a62acd39fc6e72217434bccb26ef313f20c6e4305))
(br 90
(k 7 12 0x5392b5d4b41ce1e9b0bf63c9c8fa1e5797f0b06b5789b5fb4c4d855c9c42d664d895415573938c1c49cae8587352c35c9c96c44f63884dcbd0b1c49f94e4d9ec4b9366b9cbcc8f82229ab1d0e9b9799ecb13f8d84fe3711ae896c3ca9cbce625e389bc9fbce4e4fc3d87b1bc8b185569514a6b0d39fa1e72b7)
(k 7 11 0x3d455c14cb04b9a6f5256724d469b2cdb090c79794a3cc55adc55c452a2ae0a49d0714acb095a9ade5246cab1572720a730ba416b2f314acb908f50b796a543cd2e5d84821da616e8755bd455a9434c444f63896eab96a544b87b57869c6d3e3983d93f1155c16729112738a121ea82a6b217987b21d1f4bc4ba0a69a7d96484829cc798f390c9d6e9d))))
(br 80
(k 7 12 0x6d8d87aa4ab717ef34ec8417f372adfa1fb375a92732d073f42dd074aa0a694ed245b86593d26e235348833ea6cb1074464e4d9a67b13f9782ed2a5fd4d3f3dadd6a0ba399a4398f54ecbccb908ad9f6a593683cbc3d8b59794a34afdfb290cb94a362dea616a6998acb3cc3992f5dadcba1e65ba54799295bbd69a41c7718b210a9a6d6b2f18a4fd6a8713f47d2f3ba0e950c52d66e94afdfb09)
(br 132
(k 7 10 0x1e64f90787a5a970b742843cb789a14fa7a92320f2d4aaac8991325a955b996485e626c777eb4c21f534d87743867a0c429de2613e67bcccb21452e5e8599e12e4fc4ea6fd3589ebcc839ec5dadc3b96e87a152ab5)
(br 148
(k 7 10 0xa19a70528669cb469ad4558a9c3d0527ea9aae721ed6b07242a99f6699562a69520ea9cbd6afd25a25e67a95f66992f33d6acb0bba992182882cfc9f89587d4d5621eb3255a60f73f1361dc6f1767b4ad4d6ab7)
(br 156
(br 130
(k 6 10 0x4f47726c9e9364f8d31dc2aea663bd49b3dc443087d2ce7a56cc713e85c34ee13f1b15e4fb1cab7a91b4dd2f4dbcc0d33bcfe365048da7c69c2e1a4fc4aabd56b71664fc45a7f535591163a3707)
(k 7 10 0x59a5cd32ac27d6654d36b523646cc796846e4685abda646d2342c9b93f8d98f2f5a9ac2cd2e2369f698715a87a8444e33f83acd568721e2dda60de853f55646c69b1c4d93583aae5a2dc87a6cf521f0716e3f4919a71b2dcee575ea4d553839256a95))
(k 4 5 0x5b9fafb0953b936d304dc85e705))))))))
(br 132
(br 80
(br 122
(k 6 12 0x3cd2354e227b2650b1e6d31564eadc8393279a0c549238d92b5b9e6a704a4c249b4e5e4bd315054d12131a7f5d4555a45d290e73f12f8d98d6e0bf9098ca69e45fcfde737)
(br 98
(k 6 14 0x4bc5fbcccb12f6592f7ea5c2fc31831d752e5fcbd5a5b88fcbd9679885c7dfa730972edfa19e97a5d962dc4ae3f2f39ca42dce66995211f3dcbd0b10595913a9b3d2f1b1075d952ab)
(br 152
(k 7 13 0x1fea64f89f47e1634e5e1848596e9d5f879933230998db4eca95137274659ce5e5f8998592f2fda60972fcf65dcbd0b7e89ea5e5f9cd6eb51e64bc369225a93a5dc8c5dc5d362756e4be1613e9789f2aea71328e97c2dfb0528e9792f8b8732ae224bc8146c89aad5b15)
(k 7 11 0x4b9771345452cbf28f2f5a8ad8a8b73f60a21e67cac3f60a5acbc8acdd0216133cfecb12b8aa0a22b13a6adc82bf53a34cfd3cc8797eb72b47e95b1f22a96c1d57490cb3cd0b196d31225dadd2a42c5dadc2446d4d8bb5bcae0a32c79cdc34d965bca442d2e54c6d6b3d))))
(br 72
(br 134
(k 6 9 0x8f93ecb3cc839e65693744d6eab044d0aab8da0e44c4a9e56f0f2261e5135689f6590f45d6e504578954f9e5e6d312a899320f69b83869cf5e647d96226890f64f939214bba9a556eb5)
(br 122
(k 7 12 0x2369756c144cad49489f8d95a46de6d3069abcfa2d53625c97a6cab33de619f05156829f455a256e121a0b4cab414679e55b37087ad4ab888b534cab0ab27e0a4f56a5d0f29f9ede656855c1446e728a976b55ba544fe222432f45c2acba8b799054dc9d4ca0c16f2f33d6a1fc9f0de4fcbda6cb)
(br 98
(k 5 9 0x9912b25e634bab44ad0b82ade6e730679cd2e25caf69c6c2bde66593220a972628fb4d5ac7)
(br 86
(k 5 8 0x4bd1f63a5c25f3144e6a4ab4c899138788ad063eab19e12e67cdcc72ae6212f1b2ae2705)
(k 7 10 0x2268569a0a25c575ac6c659cc3cc82add110c6444ea8784f5ba1626ab10b8789b27cf627d9646de60855aa0a69c6d6e2171141c89a7ef307b1be26b755a540b742c4d562145b65e89bf48b8d39799ecb0ab89add6a274ab2de0a20a69acc216163d88b37ad454cde42e3eab10a9f03195d6a69889d4d3f55add2b31)))))
(br 84
(k 7 10 0x112484bf4bd32f531446d114295a0858d9e7218689925e10b3d8dc858a34c40d24a72433709bcbc53c4692997a9e45ba1a265eab5055c456a21e69c6c83a3613f1b89aad0a2ad0710af322a2256ab78689b24c8b21a34e362370f22d56856283998e9729212e799b897a8e86a7e26d321a2168b9bafd5b41)
(br 152
(k 7 11 0xf525ec518b2d21a26f35329ea1958a0cb3516ef54e865254c563afc22cca3d4f2085b4cbd660ca1e52ac74f8f55bb4c33c9f42cb7a590b2dc5bb3c9f899232dc63a6f0b5f93752c412bea58bf918b32dc9b2fe6e950bf918a9b4cb7a6bd65eb522e799233d8b73d48ba46c74f89f18e5466ebf8589b9cc0c6895a8ad5da042ddea9d0bb2a96a628bf0e69718a859767956b1e5f05)
(k 7 12 0x414bf34cb50b540cdc69a0a444bb5ab1c9a840879bf51163ac32b82ab42de6e25f374ac9798f4912f82a3f6190b145a882ca6c20651e65f0f1e625e5ebf12f3cc5bd866e13b2fa483d9845ba74bba1c144dd29153a49e65e79a36d3908a1c1485ad42a73995a92d388bd49a98a1e43292a62d452187891a42f35f96b0d)))))
(br 136
(br 84
(br 122
(k 6 10 0x1a6932ac27e87b4e425fadc938732acc77d8c72649f97ef32dc38c6da615a4c9ccab91a7c48d0f7b93349d235fc2c1a71b03ca7da6c75689316b291a62d497136d3aac6d3246d6f2f)
(k 7 10 0x55a9485ad444d56851561574925e918a84f5138da456aa10c78aab45f87116ea19481a74148d36bf2b58e26cbf2841ee7995e8222ca0a1f2154e1651d3e7d55c94929413ecbf216d3428af2431f48c4fbec4296ed3242bf5290b216b72267b9c56b0d))
(br 76
(br 133
(k 5 7 0xb55fc8d0f0b57aa631b1554b57e17f3115b2569b1c2d6470d)
(br 79
(k 6 9 0x4bda63ed6b31121699395abd47da0a24e9720e724e55149d6b0d121262fd7d892cb4fd5f89b262fd0f2a712e7f246838295149c20c7b25e7398a556a4c496c95a6c7)
(k 7 11 0x16e7ea4d5efb0b73c96b0f1ea7bb4c5aafc11b7dd0cfd678972fcd3798bf27e2fe867f2869ca6c899497ab4e4643c29e7e8797e3d5ee21a928d37aabc428f55aafe8f23a99ec43cfb20a7ab4d261c49b3f43d662d33d8293057ac852d0fb8290598bf4aa9273f6627aad65255531039ad56e2bb210b5aeada2d6ab3969bd6360f6bf0bf34dfb3109712efd8297e4141eeaafd69ab469c958f2f)))
(br 148
(k 7 10 0x24c20a698fb41527317e8971f69110eb50f743926d365839a4487aec3187343ad56f2f079414698daf590a2a3ec82cc5fa2dc26e4612e9b1ead39790f5b9cc9faa6ab4888f97e1265ea50e69117e3ccc4a8aa69fbd56a7b)
(k 6 9 0x699e45290598bf4224f6b51153c83da16795d94727f4142d5316e47c7b42cbe891129f48aac4b88ad64cb20b13488b729c21e5ecb16f135a890bd47aa863cd3193839ad56e2d51569d64f31b))))
(br 80
(k 6 9 0x24a7a84dd0c678c649cbe6e19e31a6c7aa7e36ad0bf4de4a7abcc0fb498a87f24c87a167317eab9288dc3deab7)
(br 60
(k 7 11 0x42cb72167d9321ccab5b8bf7988593e31cab52afce32503890b44a16363ecd3224859c56e4ac52a244cafde70d14e7d9564bd0b4c9fac508a9ce6e214c51f669c96364958e42c34c7392adc48df669c6c69bce1aad13913a49c3e5e8d91b4bc91a7d5a34d3b48de6f5)
(k 7 11 0x17e56c9448e365b8bf79c3443d6ef51fa4bdf63de1e2fe162dd1246c85adc85bce1a4955a50d1b21e8badc5fa46f31f6126992de1f2f7a8bf2b424aad97bec42e365b86942de70d1237990f2fd6ef5b49441c486a24c5558ab216bf15685a36c57e8d30fabf077559256997f0d7983e8715fc9455889699255fc356e4bcf346c16f0d45afc9792544e1624b0d79b4d5b41)))))))
(br 98
(br 84
(br 85
(br 160
(br 81
(k 7 11 0x3e5014849fa4e87d2484a321dc9d95e1e4042898c849c51e4252124687a76575fa14ac9218e889a0f3f84a844e5258790f41d139fa4c38a1224c97318f14048d94b46de29c87584c3486a13213e4ee3cc8ca03390e3094867f1f)
(k 7 10 0x226285138dcfc50afc25e3e5088744d27071f62fe4e2fe1622cbf2bcabcfe2627f014260e18e404ef1f1213dcef0f0ee18c2bc4d16af8da142fe1e85a267b8f742c7ba7f137e93d3dd138d8af26649c3449a273f83a3cb39161ef1f2fcee15f6715e8b0f757a3e5f9de1a2bd8e23f0d24b070bf92c4c5fc04509073bc267ef3))
(br 105
(k 6 10 0xef21090c3dea8f9c493a1e8fc04909e2a3c941ea89214992028f2b9018e92185c6c78a022329bc25018e8a5c0616f3)
(br 171
(k 6 9 0xa110950c647e89383bc44dde6839fa8985861a214932860e7184c741ccf324a537ba2650a130b08f9283894278c7c7bc6492a7a2863278c4dfaf9)
(k 7 12 0x13f519e68dc04518f249490a7f1b42bc427ea32fd13809e23f43c50b1b1ea24b0f3ba8e4353084cd60246e430b050c951e1e31f214f528546f9085a3d1b3f4a5aa25354b85bcd025083ba3e54dea7113f8da8612286fd0f54c83c9431d42d0b1b23247542a39087e9e62148f5788528e3e577884788f5784ccfd4b27e84d0e3efd0f1429ea50a8df24f))))
(br 103
(br 120
(k 6 9 0xd2732bc55e46a992f31a6c2fe1a1a52f8da3c9fa3212f218d8938bbf48f9091494a97f0d3489a919a4c265ef31099790921d0a405093e54223317434d22132f45d26a3)
(k 7 11 0xaf28454d2f408934cbecf3122fd1464b97e5094312639cbd1b7d88dbeca9a37197ec8497a361cc8f4b8f311e4ccbd7e2456a24624e6f2f27f1b50c2425c933b897c3c97beca14d83c94e4b9269912e89a3c4b942a38c884cbc8fbf49fbcc2a694cfe5e7e93f79d5d7f0109712ead12ea3879f61471f5f884a3d42f9))
(br 73
(br 120
(k 7 11 0x56c34fd14624b0da0c1c23df254cf97e95383c5c4f62684856c3d0727f1322709a08852b4a34890f4252521437bf44bab487a3e560ad8cbec8fc25a72f27e93a3e4ad3f23e89d94d20df072568fc350925713a086f232fd27f010ee51c265ef3)
(k 7 11 0x3cc80a128f1fa44e0e256c797831e5e993cc8f41879a043c8fd9f853c5d2f84a3d43190809e54642e4a212a10f2810af4251f3704bcad3251ca65e4260f0f040c5e4a45dfa51a0e4a457a065efb1012830d3ec86c5d4631c90ab486a8c8f92863c2c40bec9b84ba64737da17212568c9ea5191ef90e66391f0997897b1c8fc348fc0497c25e6d3))
(br 76
(br 122
(k 6 12 0x9b2fca71a65397f5d0a33de468b9e685a5e912329cbe45f9a64bd6a252b546523091a628c9734e3224679a5e7cce4f24257e2532f0aef35ac0448d46a18d325e361cc34e6e8dc665f21)
(br 143
(k 6 8 0x29e324bcf35fa0c3cc6f5392ed306390901484c22170f2d4d33ba6c1e4bf2d4d32b9218690f34e36a3)
(k 7 12 0x34d5110e17663a1ca348c64465063c86f23da65fc040fb3dd032f438abbdcd38588cb1c2fde70d8491721e31e327dcbd0b9084265f2342cf30bf79b4e0221679afc43d198d8873ce1aa31f243d0b8c879afe02d39d9dc0f337a9e320de28e77194894921f392168ead4858a72fe6e8d8bf63c66020c78ca0c4351b879e485afe4285)))
(k 6 8 0x79afc7eaec246324b8f35f87bbccf969857c5c5fa5ef378a3c23686c7c48df24a51b97bd48fbc50e4351927697bc5e6a3)))))
(br 124
(br 120
(br 91
(k 6 8 0x2549332c8992f87a2ea110f4bc87a5e89498879e50a44c98c5d0f11397c2542a31214be1e1e49ba262e464ad07f31a8490a2626af)
(br 103
(k 4 6 0x8b996af0858688498e3e4e61e15e892862ea3)
(k 7 11 0x11345c8b939494ee57a8c0c6af3ca5e18e51c7ca143890a721e64a638bab45265e8993b47c5da8437abe2efd1fa2b61a112a3878a521e84a8425e268490987ab487856a048989abe5e15efd15ead139328af69a8e2e9322e2fc3b90f1f698c5c8bc7d1339519230a32fe1b2727f1311f172429cc3c2fc84a1a92a86796387751c7d5a2fca307b28e771f0f247d5340857d4d1313129465121471f9cc5dfaab)))
(br 126
(br 80
(k 6 9 0xaf24cd31a614a5b927538ca3c24e798c8d38bca4216bf698418c69722685a2ed3529265bcdc44dee1ef1345c8cc7d462ec9ba155e42c2be6e9fc4c57c5da6ab)
(k 7 12 0xa5090b1d4e9912f4c881498992059e97089898909ef1f63889a055e15f0b04fc9e852bd1313a08a344c98bdc5363f210f74295e2f8f728caf418852be26890cf3c8af8b8870f6a1c863e2be262151f2bdee818caac85826556c728e3e2ad5ebf15e10a49a9d3231c57a054a42c57c5c47a7e57c4d56d3))
(br 132
(k 7 10 0xbf67ab4435465fadc47d464281dcf27b9c4b722e5063ea39caac43d6e2acd316e610f2498a38f8a37a9c6724c49b98f4947c51bd65e25ec722ed365a642ec85558a35b856cdc5b9cc4b848e62992146daea3e5e33c979cc91a3d96a1)
(k 7 12 0xb71179890da0aac52cf75590b69863a9c4a87751aae02991a65795a21c95262f755a045da3232c286f55595eb74482054acb14657add4217667a8457cdc4cb1c28543568af33d462870f4fcaf5baad0a2ec67ab44c926678d38bb2c4bcaf25ea1b3d5a2bd965bcdc3d51f518af5b82ed4b7d9a71765ca4398f547cb721e45e3ea39c842ab443dea33d0a1de3ea3a18f792aac2959647c29632cb4cb1cf321))))
(br 120
(br 99
(k 7 10 0x24e49d1ef311779846d2e0eaf22e247052470d56824e5f1909397c7c499534bda7177e8630f2448e293838579ec97c5c2fe4b07126438af24e5e5fc644acf64e4d30d79a941e5098f91915f170f71f7e93f49d17798950f33b92a7912a890f34d23e5f9c60eab)
(br 134
(br 64
(k 6 8 0x4fd1948ab445e0e47c46c5de6af0f332d6a246cb2369fbcd5ecf0f341c9ca24aa2d47919e478f29321662ab24a1ec718389147caf568469052fd133dabde6a5)
(br 68
(k 7 9 0x11f45c5594657c6c49c1c5586957bcc1ec694292657adc505563d8a5276b73490714789c6cf3578a30e3073cd268b0f35596e3cc49d6d5a2369cdb45596f5b518f328c93a3690add2a15652bcd0626a9ca9243d1fa0aaca4a82b710fa988dc3d1fa0a8ce277)
(k 7 11 0xaeab0bb23ed35595e8d16e7994151a940ae85558215473b19ecb26eaf468931e6af52a2c2dc9b136cb0d23dbce9241c95a77750d285ac85b85b9467755d4c36a342bd6e518933da945796e699ca54273171ec9cbcd5e28c84ab46587f43d5a28d073cd5e8b498424a0a2e1e29e7e931164a9473b0f24a91e14d89a4e8bafb2c28d378d8791a64a28c8dd4d1390abd6e91)))
(br 139
(br 64
(k 6 10 0xaf14e57c6434c937e9e749087a2682a4d5a0678cabc6795f497e8af83d4c3cd07a5a2682a3452456a4d765e469c6469d255f2f)
(k 7 11 0xa5052bf4a367857ab4af9a687a8d2627687ab5071254659e1e489a255ea355893112af0af899a56f5315e146b56789c94944abd4a4ec7dd2444d12651333b9269d92544c6f57a456f2f0ad4ed6a15a5bc1457a8e724e53b1472d3c9134149da8cae975428d0a3348b73ccf22ada6272a52627dadd22126a72ee560d2b7156794d8af2852b16e918381a522b71a6ab2da84851b3cb7488a33f4f369abd1295))
(br 144
(br 69
(k 7 11 0x578a387a4c938ad11215e89a3bf62610144e8eaf8d8ad0aea0a8e1eab0f6568af52857c4c9da830f4480f2cb899fc6f23651e26af1535786f9dc3d22b708dbf48dc05050915b9470fa9901257053ecf6cf21e14cfb578ac8cb28d22af678a320a87ab54a15e2bd4a7910f498791bd5e65a456f2f)
(k 6 10 0xa32dccb12632c93a1ea367889a3669bf493a2687a8d564fc4497f1311b94c3d6f5302accf8dd1d3b7e8772fe024fccf2fe0a7b14624493578890773c91f44a8d4a28c7b0893193651a456f2f))
(k 4 5 0x87aec32d6a87b3c79a4a3ccfd94a72a5)))))
(br 128
(br 99
(k 7 9 0xaf12f9088f246cb3ce72a525e3f57e24679a14cb23e93538854fc3ccf242afc1e4854a896a330b908855fc7d5617f0b12a2167ba4cbc9f8f35f92d97a144aa4620ebf858774d65f1f0810773890f4910f3597b2d6a99)
(br 134
(k 7 12 0x10f11632c9518c65a2c43d1f519dcf32117e4585196f0f3bc240bf9fc751b11739117094290b47c9da3f1b3b88b1dd96b50b74587992365a9ca32dcaf0af2de3691cfd1fb08829f654e1eb74d879abcb511b49e0a7d93b87adcee91)
(k 6 9 0x15310f42a6428e528d850c6d6e1ecd3559dc1cd4269afc33d4646c49df60e72f82ca56e32c93127658a38db3c8d91d42dfaab50815c733c97e0ee42c3cbf32adc309093c90f33cbf42aad328b)))
(br 132
(br 99
(k 6 10 0x2bc12b315d8d321697afc9193185ad4ab3b8bf0f69710e4bd2eb5216a7242ab8f8f32ad2645c8fc8c9092f4b84592f2f69ab44b91e8f9512442ee6b3197ad59699)
(br 74
(k 7 11 0x11b23d0d414958f30c75386ad45d93743c5d8bb95a3d6e10b28bf469a1e3bc6c2e9e68da0f1755a8483a3e414ab11eb534e6247d075088d2ec3b99632c4bd972946e62b517e1cd6a54c39ca576a19585d9cc69c6c2fd1f7ea36ab9090f2fc49996bb0ee658cb98ad61a99)
(k 7 12 0x2dc919218797ea319616e47d474b38ad44996e9126e898b534d961eaab388ab3089b99689ad4bf1842a667b2d6a879c61a4bc4bd96ad2dc8ca269ba3643e86ab908cb08d579975d0b728caf969534bd973913265a528d8b739c8434d0f4989ea26b5121a9a270f5bc35222143cc67b2e6f5d13767c6c8f15944cc211b3d44d0aab07b8d873498bf4c857bf51b55c85428b)))
(k 6 9 0x21e9311b4387b4c9272f2370b10228e36cf10a7e8fd21682226f733cf685aac3f4f332e6e18c9933d1e215213f5560bb216a6cb0cb67ad42ecd28ebf50317))))))
(br 120
(br 103
(br 134
(k 7 10 0x9595a7b3913d5197f0917e1967151c64798659c5461c48eadc5b9dc79cad2a146b75fa6422caf518b74144593b4153da9a8e362729ea344fd2b1d798939ec51879a66b74ac7622890d2214872b29527a8fa76a38d8952fde609538c7622a9)
(k 7 11 0x47c42499918998fc048fc64232f350849e226598ca499649e22f34acac216127ea223f434a7a264f395c452a22279cad422232f28c23e7e4ed1145afc5b9e6519fa4fe22890f345946a18c8a33f4f311f7e8858d839a47571233ba465e2fde73f80aa42dd12958a92dca35092f25f0916f05989331cc831124452f5091f2851138a8e3317))
(br 99
(br 79
(k 5 11 0x79a2c58dfa4be0e25ead84c7c2b93354cf33594e4bcca20a71868a721349569494ac443cd2aaf)
(k 7 10 0x152fd25e5fa245fa5e7110e8297ef30f6839052fde70d14947e5e2bde7010718ca02404919e70d828af32c20323979ec4790d378f62bbcd2a23f3111f38c650111141919444f6f35f91927ef327f232231710945e62444cb8ca032f2ca4050997c7d0e9927e112fd2b63e10788cfc475fa83c7c79abd2a24f0d41e0aab))
(br 101
(k 6 8 0x1772f47c4265e8f23e79acc21d0511e57a56464647b08b2bd2a8d475e70d15e26698c4c47a5532b7)
(br 95
(k 7 12 0x22c88c24e29920e10f31d0d1327e9593f4054aa997a1c445199591f167199a89fc761a13f80aa43da3b0d52bcc8892f15d1d479411a53b08e9c627114583cd134914679cec93c461ab708684815e327110942ab48c88b839e681a486102927ba3bf5073ce56435091349c2329ea92735689986ccc264a9a3a668493f79cae224444c532fd1019acbc4e8a99fbce3e9f)
(k 7 11 0x2129faa443d0eb322e464ad41cfd2a67643d1727e7eaa55621e97a12255139faa56e771174253f549660875496f3f8688112f43847cbd6ea9569092648ba1ab74ac444bc8f1be2e2cd4a0a4a62774ac5d6ea1)))))
(br 128
(br 99
(br 76
(br 151
(k 7 10 0x254a916196a1427d065f9555854391c44af02fcf66d2565a12e4a97e7b8887b65d4c82a128e848e12cb166afb685d966bf4644fa6eae42c3ba1c4d9e40e25326e4679afc4da54f74911652d05464b3c8c849232d3b8919dd5e2665dc8d2765a3f35)
(k 6 9 0x8315e4fa6c3d91b48d1f4f91f85a1c8f91f27cd34292342cee26d0b0ded357a54a391b41d3e26c7728e9babe170523e23ed38590b83869ccc34d3e4fcf7230d399c2e224fd332bc96a15e6bf))
(k 7 10 0x9b21e867b02fd13113d86f4bc4665e87415972317e5250e82c2c3d90e828a908722c359ed13499792f1ed7ef311f3890a47dfa2bde62233f10b8890b7ec7d0e4446f47c42abd2a4444aabe0aab119429058388cbd5e641c399e482a5e23d031988847848cbce31125e4cd2f47bd43ca361e6bf69a15529f))
(br 134
(k 7 13 0x6796f0f42c1cd0a224856988551c9d1f1524f95e8f8892a482ce6762149dadc578ee9913b9eaa59f1b0cf9f80aebf549a73f293099193b8d8bf11a5b9a73f5789f932bf1a7398fbcc548992dd7e2fc9199e4757ea90a989adc5593e3cc852dd122269147552d39f89fafc4fb4e3e16e4fb4d1f14942afe4f1110e799275b891abc8db3d1f49d32cb)
(br 89
(k 6 9 0x2051b42cf3081979e73f11b469494d65e13a2bafde64dc3f5075fd4d1b85a641a6994e939266369f21e47dfa26443a1636ab)
(br 84
(k 7 12 0x2fcab0f369a7c43d164bc87d5e12cf1563f59e43da67704fbcda71f2528d894c451b91884ca4bb9789b8a594afde628c918f5a9a3c23e227981d50b3d8db4d3e0e635afc89b4c899138ecdc2127a9cc235ea6b5f95d87ca47aa2647511252f59ec6d6e41c48a3b111e647622d3558952fc88a24a112f438bf4f91b3b851c8d1f570b6319163588b3b91f444e69102a71b475239ea14e651a9d9f3f)
(k 5 7 0x91a3f39273190cfa9c24274cf11f7eb4cee34cab4290b2755e99)))))
(br 132
(br 80
(k 6 9 0x9bc2c34cbb4093b2f27c2dc5194e2371947b3d533f05fbcd665d8bb14e47aa56e46d3e46c47aa59f2b1362bc876986f23d762ec5391ea95b91b4f8a32ec40b2cb7116518a347aa59f17)
(br 84
(br 122
(k 6 9 0x23c599465727e86afca9a1648a22bb0ae43d76ab15a4bd235f91146d2347d2f0e253cada69f26e958bf147539488f9793d4bc69a55220a769cae22b7)
(k 7 12 0xb733c95cf42dce2479562b5031911d48ec22de830d1124356e04b4793386adcab33c4c84ca8319559236388bcd43493f3348c5bd061a773881d53e5599e771e683c345199e89216978774f95327d2f67ab503490cf44907868815688daaccf87c7c28d13678a744d6e18f2343cab21eb74a88983bd86568f0cf95a271b12b47eaa48c389029fa4b1d5b11))
(br 72
(k 7 12 0x1113d44bd6ecb0a9b2e322ddeacf196444cb568cb7aa04388679c47991ea77aa7c9aa2e859e647ccb5688332dea558714facc47caf0bb97b2e3247c246bb97b2cab5684794e9f7ab1c42e2e6391b0d37a87388b1d3e4bc42b4cbb1a618d772b5ba548b827d0ad38da0e1a6af3d5e62bc256d34abd56e0f753077a09130c695a9add970d)
(br 136
(k 6 11 0x525a6b31ee5fb1c4f9664bcbf25705638d308bd36622ee927144c2bda6cb40ab46388595ac20e6c7a484bc9e39b1cbf9885bcc44bc8f9187b5fa1e5bcad76950b734e562de2ef5)
(br 152
(k 7 12 0xb331c952dea984a8975bce32f63a1a4ac69c5cc7969dc2fd662cd122fc5fb4cb74aa1a8525e8589f33d2f9592f8b88b877a48eb2f63c7c2ca959584aaee2e2de1af522e5b8a99c4b7678bb1372785769c5c38a321bda6b31234d891ab4c62a69ac645dc8ce269b1e5ecb)
(br 64
(k 7 12 0xaf11f69b2c5782ce96399c4d33b863226d3658d31ccaf1a639b2c69a1495996bb4ad24a49496982792e33c97c3ce7493890a0c669c4d5e0f77981c5775197b1c11334ede9bcbea22665d9bccfa9c5d97190718c94b18c47e963cdef1965c3425ecf25e8bb2e328584fcada6f5)
(k 7 12 0x6392b4922e5998e19f532cc97b1d97193d44747b2468f0eecf65c3423e9f2b65647c3695acb176f58b865c658e34c569ea9f13a55acc4b97647d5ac7a48cb23e3b9ea0af2f47cc723d97390a891f2f659cc7a996bb4a88ba5699c6465c8e1b61)))))))
(br 136
(br 84
(br 122
(k 7 11 0x94a1cb743c4390b48dee5b92745d568f048ec28f16f299f9274fd3324699a4e4cc9fc8d2726d249196e9586afc2dcaaa3e9f388f30a18da7c21c6b8dadeb646cb75388da7c46d0eb710ea7958872ac56ca79fadc3cd06538accfd3938a7e1a4bcbf10e8f11e99127868bf4bd1eb711e49e1a9f2ae92d308f1a68738895558a4a3c20692ad083979334557e20dee266bf3dd2f699c53ec7)
(br 134
(k 7 11 0x17eb71a69f33c5f13e67a9c11ed34f88f5b99f1311320d7e28c85a268f5588d42d6e29d9e8924642d7e47c8f5596e67a544387ba27414755634d6e0d35596f1d0f78ca4621da70b4790b0a355b4e3e106f712747d46899eed34f853a569f2267bc759e71)
(br 140
(br 86
(k 5 7 0x27c0c7139f89f0f2b7a9a3c67c6c2168f21e925245f29d3ec7)
(k 7 15 0xcf97ca4ab46d5331c34949528d4949568d98e4d1ee85a7227ccf7e8a9ca4ab2571b17e7bb1c9b4d01ad3e5b99e690bf4bc868d9417b9a6a51a897ca4ab2571b2165f90b97847907334bdeec726d751d09f2dc48a3a991a6a54788fa8d1355852afc4390b4fcbd8e4bc9fc4e37552364788f5f83190b439c58e216d355885b4d1b5b851cbd1d67a2429d1e8d88f2271b5b848a3a8f46d9ea1))
(k 7 12 0x11eab1facf10ab711e33d565856e11ebf069438ae8eb1c8eb3c47adc3ed158eaae929511d479134f63612b34a1c911a68f27b1b5b91d4a43ee7b1b67a8427c5f9f669adc2473f898fd95d851e47d2b4f51322e95b3e3625e7127c3de3e7dd848fa56919a61a695d651d4fd258ead))))
(br 76
(br 134
(k 7 11 0x8ca1733023b232faee325bcfca68bf25433d7e8b27dea8589f42d8f27276466662fcc714689c6c678635fa3ef7938bf2dc91c9c48ccf4189f4747ba4c667f5d2764ad2311a31ce2612b2730f646a3abb9f82792ef744cbf9990b93d44419960af4da54a37d8f31575327e0b39)
(br 99
(br 74
(k 5 9 0x959f75524e858fdac8b342e3b492564d83dbdc3d8ae4fbee864164e2ac9f4bdfa2fcb3c8e1731)
(k 7 10 0x42c69cbc34ebaf715d3f50ba4afc4bd0b26297bdeba3dc6995d41cbcbf2b885afc40a923dd962fe772f5d90b1972f10227e61aebdcca42ca4a172f2ba9f88588b97d7692f710249d5da4afd13192ba1a6aecbd9612e91cbc9787b26cbb91bdcaeaa24bd2b7ea4ebf2a27ec1485830d75275f92b8281dcc35d7bb4e92ad))
(k 7 14 0x44c69d4c415a689c6c2dd9e4a57e54c7e937295da542322ec972fcd343e56a4cbc5fbce5225e859134fb4e3611f7bd249fc4d56b320a6994916e69cc542204a99562ada7495686d5242bb2ccf17655acc9f0d3ae93e2eea6818c94916e93cc52a49c9524e4bd538cd75eb17)))
(k 6 10 0x94a36b707b2de5249cb78db3c33e32a99271e6d30cf3cd4f198da7c8da167991b4facca98879788f1772f5b88d91e11e4594641c65032f678798a78db4d3f17)))
(br 80
(k 7 13 0x2929ba2654d5b2f2dccb14e89a0af307bd4d294dcb240bf4898f3539134159f1b1a6a9a364fc69a3d1b5b851bdcf367aa44ac5fa95e60fd8f8a4b2def2f42d0e25e85c6d3eb311e3cca992797b2cbb409330af21dfa79a16d30de47aed3211f1d4bd0b5b8fd3cd3e20acb116205061068151cbd9f17)
(br 122
(k 7 11 0x3cc4794656a7cab17eb726446cf33495610e459a56e3ccb725f1b5293246d2f3cc21d8e692ac4790b43adc4bd0e3cd063dc7986b97a36d347a96a2711322652931e5e4bdee911ee5184fa8d1b3cc389064c93f2f6992f2a28abcd7e81)
(br 143
(k 6 11 0xad18e31d324f9566790d31c83946a51ee51aae827112f156799a6f72fca333ce205f4fc755a812363cd9e699ee91)
(br 157
(k 6 10 0x264851a541204910a39c9fa42a240d28748852546cf40ab45b99e439465f88f31c59c6c99236b733e5e055c752f5dc1c8797e97c2c67bf4ee43c87a8c8d90263cbc63afc3f50d51b3cd271)
(k 7 11 0x11d56a047ba264495a912167993221ad331d3e2ed565b99e710ad3b8ada08a52648687ba7d8e695441758e3f54a42d0d5b9073f557411415b8c79792f8584798f2f7b88ea5f515060e2accf7e9dce23f455c1c5fbcccf22434d1d4f99ead1ee518cf7ea0e23ca3448cf569dd0349))))))))))))))
(br 100
(br 122
(br 120
(br 139
(br 88
(k 7 12 0x2a4fb4d11559c6c1f4b320e9a96c1c4569239a665352d2360e2a24a8aeccd52779f4a6a36228f22a9498a2ce5a8e840d6c88c7c8dcdd1aa322a94859a165a2163a0a994a5b5b047d350254cdd1a4752d4aadc095a8a6cb3888889f69a2144d9f4959687d10254cdc54a0c95a563ac11273bd6612b514d89f2ccab63823661a4c549bc7d46ad)
(br 98
(k 6 11 0x1070ad3f55241c99bf5565ba1c56c1441856902af49cbc4ed4b839fa234a4a6f1b2829bbf47d906454a0aa28ad75359b87ea447de0e932f458ad3f44a7068aa3e49cbd52a3)
(br 103
(k 7 11 0x444fd1114bd1e7ead420dfaaf12f13f0523aa8a554a1272f57b0424e5e2351d4aadc4d4fd5796e1360aba4bf5128b1514ed069f528b709da7d064492940bf56a26e811377ead449502b7468b522a94adc3aa528aaa3254452aa3)
(k 7 12 0x31ca97ed2c9516e57cbc444fd44a8c54982568ad518304ada8cbca34f88d252fd0af418af4986096b5152d472f44c7c254ad14b51a360e2362228c1b48125546b797841cbc9d8819ba8215f4127e92a37e859a1c41d665ba54ada6e11f46ab42a51a872dc7eade8fa7e762a42251a4aade96a33f856a1c5791d3f48d5495b2f08d11640bf5123f493a5e7ea2ca91f69f56a8c2360e8894b15b5197a552715))))
(br 103
(k 7 10 0x11d2c44bad492a4684a0a4bd271322bcfb1f8890516a58a4649c46569f18224e9fad63a18325055adc4fb0646b5828b713245aacb109ea0e3e2c4959393f91ad6220b52c6231f84bbc16afd28e3e32c4aadc8f9315aa1292a8e4625693a6294ad5090fb258285fb04b72bc65ac46596e58ad42964a5aa8c5189327ca3608b522ca35ba563b03)
(br 145
(br 119
(k 6 9 0x5a92faec444f6229982dcc19ec14a3a3f115aac482b14588c199852b0446abc4394a468ab3eaa64a26c9f0f2ab152b707d82abd321561ad364fcf49ea3a6519697d056b01)
(k 7 11 0x3ecb54dac48a884cd56226684b0457c96029f087c953321e97c241824c9ad3e5bcfe0215a8715a51cbd8a16f3f13f9ea2a8ebec5bc244451e609967d58aa43155a47caf27d8224b012ae4e525a5c7d462bc4fac4c565929314519254ac056f03))
(br 130
(k 6 9 0x1ed2f24b1d095a4eef9e842982958e89325f0f13d4ac6e12b1069accef4c91d5a869acc83b1c87bbe4b011dec5)
(br 136
(br 88
(k 7 12 0x3fa4c9393613d4a9975f3183199632d5e7d9aa7c2151d12b4fd265ba35f616f495a84184ed0733479969f0e647aacfaa924e8f98247d2b84acc848474e69511a835a855ccdf6c715d8f813f2b9ea3e6320d6a4bc51d272b0959ec7e12ef)
(k 6 10 0x2545abbc2653e2d58e34ddf2f1274ecfe2fd2f6389f4be5715133a494621e2163eb323eef09fa3e6b28d1aa915260916959e89da7cef08d57b1c4f551849322132b8a8fd94aa65e93))
(k 7 11 0xa381a4c4be57150b5778cb2de0640df6b111b4f8852556e2646091e4ca7c2fd325aadd522cc5f9629f2ac979663f4a34bd3f1f9a85893e55c9c54cf649cbd8e16b1b0ab8d96e95236b116e5896b2f778c13f4a30bf4ca769f03fd0d254a87f5fade0701))))))
(br 99
(br 88
(br 86
(k 6 7 0x59957170f93e9e43ddf645cc31511e13339bed3ec111a4a8399c4954f885a664a9cd1e4bd0b0fe97bcc8f9e4ae90b9a9852f09)
(br 96
(k 6 10 0x25488a7c85a121072729493a562e46447c9c47c2d6b2d22e999261f3334791210a8f5289f23d6a45c8bbecb54ac747c8832ce2e1ee164b5e640479c65092323dbe5267d)
(br 121
(k 6 10 0x2a2a6c551a10a4ac9c1c4f242a365b17099d76323e42ea4493a165a7d119184fa4fd370a11c6528cdb47ccb48cd351b0915611a8357899a167d26685cb42bf2b8aa6685a351eb5)
(k 7 11 0xbf9994c5089f3e98c4150b5aa127b2cc1f47194a3a4748d4ccfb0a9428ba20cb324d1b178a89da14428853ec2d330b310a9346c5e5a23c38a7c82a167b0a98ba0c4492a2872d38906ab5a88325a24d1a7184c1c84877a556a22afb0a918d1e4aad63a1f65362f1506324d1e3e4953dc244aad51b11))))
(br 123
(br 133
(k 6 10 0x2b5165f2624bc55cce32ad873a19c425f09166b5988b3a1a540d347ab4af3d8fd558a0a12fd49cdc558fd3e89f24cab999112b4fd4584fb4cb35ad2455966889394255a2cd82ef)
(k 7 10 0xc618df608360c066630495bf5a69f05ed05fa4cd82932368389bd4ca0a4dfaab1821511675d5a8ad84cbe323ecb38dc1434d262bca94192f233334591f20a284952b6bf2f848d30d397a1c2bb3315230ced069f2669daad6a2360e2631cc8399a7c9d95f99aadf711))
(br 128
(br 90
(k 6 8 0x1051534f8f72f0de3d91e5e92f46e0b0b27e9790b47bcc1de958589579837bf4bd2525e9ec870c293bce5e89)
(k 7 11 0x79a942ae161a71b828af2ce5e2acaf2fde68520e7ca2297845a54bf14b2f79c544291e0fa5e9cde6214799f45faf64aa904a4ab85a9422c4f9865ebda08bd25e2f57f0b0a52857e97bce4afd09f93a1647c82a7c828a5dd4fd5ecbc5f8b313e8524ea5828955ec2e4a0bd49cbc5ec2c21cbf50897a2d4a57bcc5f8bf5292a2bf2f5ea7e66c109697ac14a82857ebd1565994d54a55e709))
(br 133
(br 95
(k 6 10 0x495090b38397a57107599bc4968e51c52cdcf6f31fa4b488a0e79c545265e9ba4efda090315a5789155bcc8a82ae92912865a143417eace4a2ae6675)
(br 130
(k 6 12 0x2bcad05ea448592ce434e4a8bb042be6f0924a04dd5e7d488614297b259c8bd848af25449672a52129caf5829314245d25488ab2bc36ab61215b254c58275)
(br 74
(k 6 10 0x60d1d0715a5a8751ec6f34d82b38c197cb44e509568479bd525a9821e647c26ce2365f3702f526c13e88f2acb312659b04de4a51f3bd6b4b)
(k 7 11 0x8bc1c92bcc5696a8f0c18e917969071755792abc3e96a7ca2f1f0bd1d64aef1a6598fd3be522ce2e1cc4fb4d7a08b38ccc2bce341117177985308f569cc505094b91657bcc2b52e24aa4ab51e57b4c494ee6992e3f485304deb33a888a9423d528d1e6888717e982bd1522964d3bd665e9e5272f))))
(br 138
(k 7 11 0x1f6ad444f31e67e8a0bf697171f63ee2246c54a970723e2e2628d23c3d917469fde6950d313e3da0c958887b2b5f2282f97982b6a2f38b85ed442128f549668d2aa17a71afc44549115ea1c8b88f84a229549cbc8d8b3888f927699c1de6bf)
(k 7 9 0x83cb44451747aa41ee0a2f438aa65f09047c5e961173895e50af48ba12a997bf43e96a08388ccc575663dad65e41d1125288bf62e22ec1117839fb4b117839514e6220bda0c44548c2c1848a593f177ecbd271f))))))
(br 85
(br 139
(br 88
(k 7 12 0x42515212a310249d3e13e7d2171513f2d57a1420cb32368996849d0b3bd0b1b08596c1cf34a91125b0715e47bccfa9113e4a8ef22a31a3ca38d862a0439a560e127a6a7a8179ad423c858d847c6e2210a47c6e3a21447c45073ccfaa9)
(br 103
(k 6 10 0x2542528aaa2955a88f1065ba5523250957cc448892940bf44a9f2102b54564a425153e6220e3532769f08923ea64fa05faa3)
(k 7 10 0x911fa4291f3d1e654a5448c144288541cf3488839e70b5a9112834b21ca37e8f33f5110b73f56a8720e79a229511e4f96e205faa38aa243f546414a342451bf5221cd522a4445127916e47a542f95e47a8e2a93040bce96828713bc3cd534cd0b47a056a425514c4838f9799fa87548852b6b542457bf44dd431522af90f9474fd388fd50aa546c5)))
(br 119
(br 132
(k 5 9 0xf944427aaeac6231f12662a86244a952ca19268f1e64a1e4f72c6230b2166289ec2d631b)
(br 126
(k 5 8 0x11f46c13b54e4f0113780c6e3a2a7412729ea771f46e22f7)
(k 7 11 0xf7918f72c53d85c6c9e8997b963110851e61647c3cc2d262224960a916793d42d0562823a8547e22216ba99047e6a8942d05ef3914246e0242d22a0812a913ac2d0120acf92cb41ef1b808c52c42a6f78dc063a12748cd39cb142de46cf2c60a2032508f828f2414796798b390853167a4c5ee0a68f58c6e1649c4ac2d1f2baf724e7bb3c254c6418630c71b1ef2747ac622b5)))
(br 124
(k 7 11 0xf31a6446a3272230f105938f328e3e20b2747d123ec829f48e90f42d119ea159e0fb51c3d0562ce447de63ccfa42c8599f0f4581d5223cc2c42c064b2d2168f92667867c94de27ccf2fc42ccfa1c3c2dd259ecdd160b1a1a4b270b79e96251cddf71510b33e4a18a5897f0b918a1c2d2387820c9542cf49eac462962ad152272ad62a8e3f09)
(br 154
(k 7 11 0x6993e79c0412b114498b391664a8f73e89320ef75e883c2c4cace5a9121e48cb14f8ad5ec2423ecf5182cd230b122cf5f883057a3e5344af48facdeefd1113ceba848bf7e85187dafea7117b883bdc46cf3aeafc117014457efd85834d09839e69523ea307dc760e1f71d47bdd2611ef710a4cafc1c5017bc1c8488b3ee3aa3216f362847622fb42483884a14999ee8f889f562a9)
(k 7 12 0x9f152bf1622fdef1b1622c53e2c57f2708b24e929eea95fc2c2d51180926589ee264a550437ad45492249c96170f1ee22279a2c379f63cd16790bf22e16888bf79a462a122bf0714591148bddfa2fc7dbdc5fadd52444fd06d88adc87a163f5ee715a849c2cf70bf5baa442d6e26e22b52167b92662c241170b3157e24f1108b5fca42bd131d7bbf6a6bd)))))
(br 141
(br 139
(br 88
(k 7 11 0x18c488e6b72bc2d67a2d6ba24456abac140837b2cb70e6b50e6c14aa6c4cc4dcf4a4c564627a8ac8cc6214b716eb51514a95ac139a7c4f8b72161e2569524582b309ec2491a6f15409154fa8c246478e749888a32cc47b2c48e527da68444fab707d60a6cb315b26a8c1f43e9bd362127d4f8a30e7534cd1ecb9e85b9364f9cc87acc87a8e3aa9)
(k 7 9 0x12f1669f11e44493d253ea31faa8abc5993e578b9accaf9e93b4dd467f13627a9b7986f2dc9f3989f3bc97a0a8a9bc56e630f59c2c3cd5e0c68f658f3524cb204bd25e4bd0ea94d8658af9b93d42c249bc5427b0f439374791d195153faa546c5))
(br 119
(k 7 10 0x2d497cb4d34f839ad4a95bc044be020c6b5589ef11099ad56216a9f7b87baa4928b13debac12ba13e43d74ca698f713e4b9ad7ab580c8c4d82f6669b2185ecf4b1298ad2d4bd1ee5ea7c97adce643c4ca5c608c13289927ac1ab9bd670b)
(br 94
(br 123
(k 5 8 0x1233dabcb30318e6711f65aa543ece74988a029f)
(br 98
(k 6 9 0x2a4fd131488bf5490542c82a5e57bcd175d0af2fde643ccc5796efb09b7990515b359ba024bd9709)
(k 7 11 0x12f3cc255e697888a469f24679afe93150bf4589925525599252553e264398feb315e97a1e5fa2c39a7e922bd0f13f05152bfa9c2c4bdfa4bc9793e7360848e672f2fd5242caf4bc91a7d6a27a97a0a1fc8b938b714248d2a9f39b04599054bc734d86b5793eb52461ad6e978f35faa67e0de2bb3d13292c14fe25e82984508991bd2a734fb042dc9b9e8b7378734fad443a5e2648b16e735faa6a701)))
(br 89
(k 7 9 0x234b117e69a1e34e0b2f0998087bad47ba66223de0a9f16223ac123aa94542667ed380adc4a9498a854cfe024fd62f304d4ca12264a1a7b094a887a550518248afe4a1fa4be5a2fc4fa5c938c26faea642bcae4f8264854aa24deb507f69a1e0fa915fc96930b)
(br 84
(k 7 12 0x212b13de46873cc2bda60fd4cafc399bd36254af2fd170b0458612faa2fb7b88511e429967d58a7c475622c56e978c52c5e72b13d28cbf4f87d2d56e2fc51ade3a4f4b517f090871d67b5d9192f2ba469fabf7981acb55b93f3d6990109aab6127ebcd8a18c5b9cc7da8c4cd015a9f62669ec445ac06ba26e80d3613230b58894d84bcd633f)
(k 6 9 0x58bccb71150569cd0e28efb31ac62228eb527b093de0a182399a70b0ad9c8bf489fa60bdc6085790a7d2a2ad84ac66a9f))))))
(br 148
(br 84
(br 126
(k 6 12 0xf345c27e6b2968d27f2f79c0429651b2e2e22f2f79b142449716e73979165782f6122134b3ee7f2f4387322ecb3c88bb15469329608f2de134b358b723d7f0b08d196bd498a9cdca5d2616f7)
(br 91
(k 6 10 0x125426068ba3483a130108b8e97a34d3752c4aa2b1722a9cbec479464ac251a9327a45cef4a881a2d7f0b0cb4551a3e8af7d93f5a84792a8d1f612b1)
(br 121
(k 6 7 0x2d62f2f08bb165e11765d45627d15e127179788f1fd4642484933034fd7e16a84cfc32c8fa88cba6c5d628d)
(k 7 11 0x12f1371722f0b0fb8e97a931ee25f111de4bcf75ec2e7220f170bd49cbc92c2e12991094ed627b8959df2f498b19193d212ef85858ad4af8ba3c36891cfd0346892c752f4982c4e65ad443691b0911a97c562ea308d1df1d07dc45154265e2667d9c5eebd498794bca305ecbea22f612930499bc84a3ea21f48d57ac62ecb))))
(br 90
(br 129
(k 6 10 0x32d0742cf3146fd099798af65879abd1f518af5b88728dfa890b7828af47c57a3f0151b142bde6519960de955bac420de66593220c733f493b2d2e2556e2026d202950d65891a7ea0546cf)
(k 7 11 0x2dcf70f34d9155bac45b92ecf0893de5e0fd4088b2ba25e6102fd12f3ddfa9985acc2de7e2bc85acdee41c4d89b3dc4415e7b97bf457aa70b0d397a7e57add123f499256970734c92ab767af44ca222ccbd0b797a7a6b1028728dfa102af26ca3628b70cb41abc9512a3f502a3678a6a0ca896ea32a24d89b5ba556317))
(br 126
(br 94
(k 6 10 0x2dc2b92685acc5b94b59cbc59bdc20d4a4d8a5c2d6639afc42d665bb4c59885a84e6972564de724b84cc2d7e22c77aa6932cdeeaf)
(k 7 12 0xa10ae67a8c21cbf48867a042c8fb369030351adc978a3408f77786b22e7da0479afe06af0812652e29697a4cf71ee5f9350731765e5f9ef49a5c2d223dca30612b96477a123be2e6d1ee658f345d47350f2359ee3cc3fc5d468146917122a088915ecb8b9ac8bbbd4ab3))
(br 132
(k 7 11 0x4688d67a8c40cef205221028d08146c0d4628c85a452ab719632d0217e7d081518f35fa360645d0b126b777abc41cf316e5790751c5cef1f50222227aa6a6de61bc8f3bd9640d6e914aac49690b36877a16991decb1625fadcfa42cf71074bde61fe2ea312a77add1ab320e578971ee49a16b326e77a4a3de02af4c9176587f08aa6d02af0fa5989333d364a8bf254ae45c82c2cd339a456ebd)
(k 7 10 0x77a06b720a88a16b320e4ce2241c829ee991deb785af44890742e8232cb7778af28c2dc734ca0a91818b1206af14b798cb818b340e0e918bcb4578cb2dd1621725598b30af7daf6562c45b9e6bf1e665a5c8b0f383abc459f6a381897adc97acc4a91a2569ab109514b46a056e1fc8158a8c9788d5989ba8c9bcbcda24a83a35025eabe2f15)))))
(br 155
(br 71
(br 139
(k 7 11 0x7cb052d4247c9e6254a90ef60952f965ccc3ce127e865c24b5102fd196a9a88cb16a57952fd99b14284a3848b1232c13f66628c928a37e9845a95a589cea2cf049a04a97e8a8aa5e70b18a588b15496e504f99282a526a397851a05fb15)
(br 124
(k 7 8 0x30497c2533212c523228d3384b3c9283ec95524150f48d830115e116f354892c149995acf608c12b53316e5695f2596849c1482c8c7999e3ac96130b21232cb77d8b711aa929aaf928a32a55a17f0b33c67cbd1715)
(k 7 10 0x45458c243de765b8589ef094051591862c2469c05e60bf3deba7ea6445bce16a9033d6a19ef77ec063a33cf74b47b99ec113967ad5098287ba6492ad4679ee1270557ce499a4a2e3015acb48c8b520aaf92c24419054d8735b89990c7367b0616ef)))
(br 64
(br 126
(k 6 9 0x25e519153bcbd7ba4cb71038c9038fbcc7b92f19e4995ef75ea070b0a94d8875b849d052f57813ea289093578ff15027d453d84b3d4717)
(br 138
(k 6 9 0x4385f95f233190967be45495e92c5c459234be5681824ccf5194c97a2df22bca34be2ead2125362e3e517b587f33c95c745799e5f8d348e7af921292c5cc6b7)
(br 132
(k 7 11 0x4bd17060abc3fadc3fab49a2b4f30b25e1d6463bcbd85bdc568b7146ad2f4ea2dc8d2d4ad1e65b996bda884d99630506af28c42a867acf16e16f032f646246bd08d2f57f0379c0419f35608b7282f346885304f39e92312717a683fa6c932068ba8d5ab1)
(k 7 12 0x1171015e8af818a32be2e63117518cf4056f3f0629633f8b897996c547cf78792f2b4b73ce1621e475239fadc9fbce02a922e45e164cd1f42e060757cc2d17b588fc0d051624659f179fb04569965b92579a163ccb7162a3162cb8b919414494f30b1355892a5e95a51c5d824150b05898d6e51c5d6b510f9878c5818ef3e4bd0995ab147797af782849bbc5b87baf5052655e4d1e65e96a5789b569e61739))))
(br 50
(br 84
(k 6 10 0x1625784255eb1658589fd47170c12655e304978de994dc2c978f77e8f90ff17518b13dc7f65a4c4d94b2c484a8cfe2032513391c257ef30f912f98c5e2a24af948c48e7f1d8089322e16b7)
(br 94
(k 6 8 0x3f4b712380885d05017eabc48e028599e262cf1370b5b8991129b57b0480a1627299578919e697c0536b5)
(br 124
(k 5 8 0x2c48483cd8a67c257ea3105858319518ba8cd308551a2e2ab709eb3d42528cf51842cf562c1)
(k 7 12 0x15f093f45b8cb2d497b04b728d9e32cf328d0916e4bd5e4f546fd62d743f46d51c5445d465f90942e0a2dc1830b82abcbf10147de68ba8cdb032022bac1588b142d6a3f52307b60c2c609967ec5d5e1fa42d2220285a6d6a404cf0f64d9170b60d756eef08bc556e45c519b42c6133d60880a168b909405e73d474a316267a1680add6a95))))
(br 84
(k 6 11 0x4c97b2f202b71253ed0917a939782f64b0111684c556ef91465f83fc056f2308cac61225f2517e69c6602f321e978fe28ccb2dd63170571826f4d96f0b)
(br 94
(k 6 9 0x3cc979ee5fbf47bb048a867c8c85a5f158490942d156988bb3c2559e9b60ab48a9054248ba12cf10982c2c4da131548848d1767a6c8e92f85a8582b721626c4dade0225d9eb5)
(k 7 12 0x67adc8297e20ab70f3809178aa8c79afcdb03109305463044251a42a8c3698aa15b83ce2f2d0e23ec2432c933eb056242484858aa309679178aa8c97a2c24d9ec156be432d9e4d90b10b84bdc62982cf5690533d0b21625e82a6e02b52162659ec15bbbc678a35f95142445c5445d9e85b055a42c77c04cf5a9092d485a128bb056295))))))
(br 71
(br 169
(br 84
(k 7 11 0x4450f45c888a5b2e2f0922e83917849233ee23332128ea4641cfd212cb8bb146993f34e3a162499bcbf34e4e24e1e0d343cce47011322fcd33ed3e3ecd313b7da7c69a1e223ed095349921e46f71a61a6f72fc1bce649bbd3243e2f0b)
(br 119
(k 7 11 0x33d0b222b10f7878859ef3991abc3e867984679f491ccd362bc6792345e669b2993313391c0441646cf3dcc619ead39b0485a0242ca626667a027bc8d0f3184fc044fc2c8ba16cf39ad448c9f808ad2d5eed3)
(k 7 10 0xb53dccf2129999e3f50548c3060ad37b8d31fabf09121612b10da4250a4946f22d4a4248b06167c955ac19aa7c425023052a2049532e663f4cb628b520ac1146fd13d65c259e1bd0f85c5c859330918bb3d0122e56a4b0b968af216ad12a27b1765ac61221f09197171973326693a1f01092c164e1465895a7332e2ecf24e8bc2d82f9)))
(br 139
(k 7 11 0x24c1e439a7a9528d820e652d475107349d3e51cf56acf15e0e67d07d99b2ea216f3f1e633e4f510952baa6996a988ccd6a0fb3d42c7cccd8242c9596ac47e909918a320c41d444dccd6a3f509036a8ca99d8a9a5d44205095a90954ccd96c5)
(br 119
(k 7 9 0x8ea232f1622a526314b124e5e2c4c12028294388ad59f2719e0d3aead5ee162678d37bad60a2a4c123a4744f9b6ba3dd0596ad6032308c95b33608b7304c5125a592e91ab6722bc9e8c267b065a19f3350e130b)
(k 7 12 0x2b41967d48ac4203338e8aec0646414b1116ad85b0415f119998a41c27e76699e72748e024752f48dee34c5fbcc3deba99859012125750980c8c20e919ae0213baea9a9ec8def119faa485832e6711079d764f011e70b549331338ca4ecf2660db0593c04678ad93c2d8220b0b48e12f9))))
(br 126
(k 5 8 0x4bca325e51c041fcaf3bd26524ef4053ef70cb8c91967c5c7b84db3e970b)
(br 132
(k 7 12 0x1de95bdc21e81abe4a2b4cb95b3c09fabdf72567be4269397781e5df4b1263cc3e4b0b0f23a89f0bcb057a9b28ccb679ee53499db44f96e95266cb588a90a95baf60323082cc59e5053113199d356210b072dc7790b24d2ac110a2e8fa26d4b67b2e7b17)
(br 156
(k 7 10 0x2ce1e3ee0f1d25e878c1ae8af7dc1421e83996a94d882cbd23578b55bb144d94628cf715a5ac163220b0324abd3e61ecf0af8299e414f75e899132d3107579665ba44a919e4a8b37b89982b049a48c24d7a134953bcc54cc742b5322bcb52b60a5ec94f30b)
(br 96
(k 7 10 0x1194143ed0f31a0b1d099d052b8e91d4c67b170829f7318b83e6ba7d24a8b8a31cd3e49936ad8cb3c13f418e877c1632f712549cf6399364991d27699c6483cc42a2ad8292a5fc949a4c445cbda8c94f30b)
(k 7 9 0x1251463ed963ed3e5bc7492c2c4bd5a2c56e5187923ab165c5c7b865be465ac62e87925858a321eb7246cb80d746590b988cf196f742e3228c9f18c91a4b3f80858a02b72029f1664fc150b0b3568635b99651c5ea2b5))))))))))))
(br 126
(br 98
(br 124
(br 120
(k 7 9 0x11f15e6586f16526116b72ae67130a5a38a5978b94acad9d857ceccb82a062e457cac28e9655ab454916bf89c9447e422b49b9283ba56af23ea30a98fa6cba155898a38fc85120faaf12647d46ad11f5191f57a967317)
(br 160
(br 85
(k 6 9 0xaf2fe172513f5197e10a8928c934ce2e15f99a0d377bc649386f24d0b9b8ad9c842c844795f330932151727448849091f50a37cdc90d4def13)
(k 7 13 0x65aa4b72261a6cb8babc3de32858cb2bca38b892c2d17a9a3c28c499968b56884a2e6317e8b5095e212735e8a30de930af32c6f8b93b438cb799268f126465e6859cd5211765aa489a1654c32d533d8babd033714a1526926e4f627095083cceeb71e6bf13644d6e3cc89add7ebd308ad22e79adc4951379abd029d))
(br 144
(br 92
(k 6 9 0x2ac0e6bd40c35a4d6e9d0898a849cde060de55a850aaf25e32c859b92f19e6732e6619f3d4ad2f84a5c9292f84889214509124298c4490aab11242a4e2ea3)
(k 7 10 0x498cf65aa489a4aaf2be8c93d227198b877d848b8a1afcf6122b2b2d2c8ca965f9a753206938a329681adcba42d0339d864a9d22e0af44c5e2645dde09fd4e4f650a65195b3b929334ec4199c7b50c0ee898ba8e3eab20619ccb20657ade662f4cb4ed1f40e4a152af2f4cb2a6a3a5ea18489315e6720624c8b57adc2b489284be10e499653a2142fa4c2fa84caa3152518a940b2e2f37))
(br 80
(k 7 11 0x25f190ab8984bd164acdf138aa3a3dc871565b9847b9bc2e6932f8cccc274615863a0c3491471f8c869984a99e851a2c4dd5e8106357a3c28e3e47c52cf626ab9cc5c4f4bf9b90ba98d327439a72ab0a330ae6e2156699473923aa922e8291751d1f519475f986c32523e22f1f9e8519944f62e8f0a38faae724bd5323e85d864b09)
(k 7 10 0x12eab23e23eab8ba8c2ae660fe47d56a38ba9410f199985ea262e9d22e22ea310e7b946ab8f882a4c8f0a38faae3a17ea92bc43a0a42ce6ab0ab8fa8e4a4bd3315f2b1262acb9425464bc7ea27111d12e19e7993d5f1999895a321374793e7aaf11540d129d8b88cccc9c8a94e50e4dd2b829059ec5c42a0a32c8713f479974b5485796e5d20a85a06734ec96c281)))))
(br 139
(br 81
(br 84
(k 6 9 0x11f32d1b142658838fa3632c4997c7f9b994659062333b24c49b2ca19ba3ca99499793ba0bc4508a12f91d1dd3b284934788f67850c763eab)
(k 7 13 0x27f514a51f26e1264a51248916a66d0ae69843558ab184ada16822ae3a292772428528494c0c9e4e48ebecfe18c570d23c50a50aad1e0ca9310aab28409e2fcdcc625265499372ba444dd6e17d264dcae5c88555c84898ad9bbc55e1ac9b9f75b17214de23ec19673373c4be939793d26c54e4248c659e8b))
(br 101
(k 7 10 0x23c9eabc284a94584f4ce937784e9529309e9b678a924d1e0de6334d131030514a408812b8a91365737c855f530815793a24c8f8983b89377a7449aa4274ee285161bd523ec54cdd02af90c745488106324e7a4ce26a9478a11528f15293778452a44295281032aa4de2a48540c84a98854093354c4d5f41)
(br 85
(k 7 11 0x21c409415e974899027791347cef5ea249f88520e339e6818f91b77b4c4e50223685126b790869c750b08f9c9e353828a128290a24f12d73989abc23cf341d3d2828720f211165095e216a147c4e7220e4787129ccca5bcc439162bc85a851f132eaa478a8215b13226f1458419e68744d5223a8f1a6771199990669cec44d1eaf47d02b5)
(br 87
(br 46
(k 5 8 0x274a10813c53a1bd428308f3cd521bd428b11b1034eade4222ca9508d33ed3720d024bde29b)
(br 90
(k 5 7 0x3bc1bc8f2dd2224b0544de28b1064e8f320d1e81)
(br 156
(k 7 10 0x670de2f5272f0bd49916b70389ae5e26eb790ca48986324e6e41a3c2dc97af4de5082dd2f4892f90a2c82a5e908338a6791ad22bd49ae454d263b9134852f45bc44bd264d8b7458a9a4cd31264f6b2a9c4c8211e79a2c92a6e9b11e8327847a2c47a4c9b3c83ed27071365253d49cbc10b4149adc498b641a3cd681)
(k 7 9 0x1054bd090919e84dd024fa8c645751b9ed044de067888325e9342c844565e44c40d169110581a06322f4811e513a088334c9b97315089a2c9b5bc0c17293978ea8590890d4c4a69240cbc3be4289d05e289))))
(k 7 10 0x12f294ad2329caa40be5c8cb394c93a07748a648a921429414bd1378885c151381a7516b71a69c867a042064f40a4481a2d6e3c5035a84e6a621cc27f2149111248497d04ba9d5e92b47ca58de7dd244e52679a0725236979e647cdc439e6252409e24f97a0d529b)))))
(br 119
(k 7 11 0x14b2133d0f72109d2a6132f05b8ad51d574189825e02cf050cde1210b13a081dce75334e02ab7b857a4c1952625d5acf126126851cc59e67034eadc4edf68da26ab90c742bca15c95628f25789291167d8932aca10937da0673618e92b16e9125689a5ea18494733cab2dc2bcd315efb3de7640d9e34caf42525a39ec2b5265bcbe4305)
(br 129
(k 7 13 0x4897f1914628cf71f0a3bed4624237bed47578b54941fe6efb5b82056b2744c94bec4a67f2567c145788b3ed4609b2855e264a151ca450892c151340a0224efb90880cfd335fa756e12144abcb528c80a42a92429d67c742fe3224aa32fd0534892a8cf6f32024863e08394c7c1228316e8b94cdd7f0b)
(br 94
(br 133
(k 6 9 0x4d97f251368f89726d9e2757e991134dd5e6789ba4eab5fa2c5f93344d1f1064dc949e47c9994784c04a3873b79565cc94ee25f0144d172111345839cdc976784da644dc948092789a2d7f53)
(br 121
(k 6 8 0x95c55132368a8bf92c049282bcbf92d1e564965f091378992f22695abc405259f87b2127395afe3741)
(br 130
(k 7 10 0x12f2dc948bf90a6439a0e34ccf12640922af9c869d1c1e4815584ec9d9f534be4325039926a14e95e25e73489530de57cec2bcad9bb3c418e626da649c4d9cd272f90bec4866e2b439cbc39a6e9fc6e4a2432f9592d4e62709)
(k 7 14 0x11b17e909ec3ee429fcbc152fb8dd4c57480c252e4247bbed5e48441cfb0e6928e32b94a6e2bd01a9cbc22e6e102afa9c4d2654415e4dcddf7211ee8d94a26ca186539a2c9354c059e224811123c902931019793390901069809cd7e22e269d5b91f20e7dc84908619f86fa9c4c899f654ca6404eef707dd4c3b877a9a750a448afaa733242399134713380a6e1be26f745afd571d))))
(br 84
(k 7 12 0x47c24e7f2f0cb84a375322628d1313751c067e4bd070e6a332e4246439c1c50c4c5253ba0c043dca68385f9f8a15f91b41d5f215587344c32a8c9323646e1289865a2c937dc859f1d236496121e32515a5fd06261eecb2267babc4be3284a5246d0926e82bf95bcc2fd254e92f8484cc6c93a0e8faaeaa2fc83abe830b)
(k 7 11 0x26e97bec172cb6792749857cac6595f3742449d9ea3c94499ee1273767becf63c4b90f6a1037ae5f69325684a4a7dabe5f0517e57897a26af498af24ccb196fb0654cc0424d33135b8a508557bed9e49d1b0af9bbec2157e2255f1355c744e899509275599e2dd1b57a5f0b)))))))
(br 128
(br 133
(br 95
(k 7 13 0x679568511613a8495e45cd4ca2ae82a92662ac9d41a7ca0acc7987b505255288b06fa0acca092f4de4af342b1c9388322d419bc0c25d1220d3e2a4850834e9864a1dc7f15e639ec419744e98e8918e4ea7d322144e98e4968e9bcd6125245bd04a0a932f0a641a27471664d62681cdd16bd)
(br 53
(k 7 10 0xb716a1dd034c9135ea7c8987b34e42af0b331d5e4fc1c1e6c74793d578bd67cdc496068990928e9d8c72e6972590c7c52a665a8a50ae40ad5661673717ab99a9554944dc26420b5a4ca49296af309b27e964baf58f2f)
(k 7 10 0x54c248b1536508b5e9415988b5058e8905599c6f5986f0778faad8e20c679dd7ab512d50533a489f1169b2825ab1c5a97a4a4c712f1ba0ace5e2142f4ea47d2f42c2497855a14a54fccc2ae8e2f696698652f5522847713e8326d3b2590974528428ee6f27caf5a88f27c3e855a968249c8fd2d2f5ad258e2bc52a7c47d0b090c7978c72ce3e57865294854fc964209b549721331f5989f5ad2e0679)))
(br 121
(br 129
(k 6 8 0xb58fa1c51d374591f4c8af33d1f5aa8c93a6e4cc9ba7725348af26f253dc84445299fa6e4fd379288d99a82bf)
(br 99
(k 6 10 0x1ee13a42d057f471411ed7f37054c257f3f27e3489fcb535a0c4c504ba4945ad04f32710916b498c85297b254257f2f)
(br 94
(k 7 10 0x32cb5282892820fe4bd1c9fa769bd96420de3b99e9b979749f89b2ce3e26b095062612e9ba6e5e6b0ab2428b329613b8b526e55cd49aa2b4144bdc46d0a1ee84cdd1b5487326ab94b83bcbc47cef351328487392cfd3abf)
(k 7 12 0xaf15e51d4b65172214f157cbc117133dca33292f4d9131ef1f3b88fc957e084d94ca690ee92a132f908a54a4f15042acfa2d525528ab2be126516590a5e9b14a2368549612bf9faa41131f9aa7e4a48fa3694d5c8faae8acd51a0a32bd732526a126b94296b09978ab3c42fe7f1b2129aa3446d5e9789b9fad682b3))))
(br 136
(br 90
(k 7 12 0x8f1de5185e9533f15f4747e2618e476935f18eaf23c54e4e8dbbdeeab17a77adc1dce223a833289aaacfa0995cd1c99d4c479733b35a7c5c8b727dde2e56625d8e13b35a7cb75489b08752a257b2f11d12f2f7788f26a7d26ab94f84799423ccb1d11e44d567d548894a57acf)
(br 125
(k 6 8 0x13b2533f46c3dcbf5e93f08f55bdd52236a551c9a90af74fccc236855e819e499954b3f2b6a4aa6aac6d532f)
(k 7 11 0xaf10ab32ac8d8f755aa423cc72ad4a294ab9a84294b1b23611ea593aad5225b1349c7b97f1b4bd7a46c678ab156657b9471566510acf5fc9eba8b0a9aa8b99a92f0bf32973355e91f1ee5f8fb2723e4b626938bf97b1c3dd560b3aac757f1b2e50a172830bd40d9ebf10a93952ab18e2a5574152a645c8af97e55cd44f8f755a95522fe062e4ab1732f13e1dc5355bdc4f96e55afd7b33)))
(br 142
(br 103
(k 7 14 0x12581a8caf22a28cbf32aa43c51b45a065b95627d035789fa6a4dc519ef3b4d6c265097bede2559dc97a6c89892d5ea64fe06bf54a144ec8b90852ccb35549de818ef40c5faa64aa50a332851916650ef3f549de08332912a381ad42273712e89c6cd61f65aa25ee116116712a68539aa57ebd)
(br 85
(k 7 12 0x17a50a143b96647a94599de5e8ca27cfab50f72853e598f717e7ba858e3ddde3bc309497d949a0b1d4a13b22d0af75e87bb1c14deebd053a9bbd6a89047995523ddde518c74851328c6386554bdc23deeef5283890af75ea4c47d8e42493bee422bca3a7c54a663c56b3f27f1f89844a7d461dc41a7cc726a50b4c3b906214a6a97b89f31c5091f32aa45b89faa66542af57e276fb3ddde9d)
(br 91
(k 7 10 0x5fc0c32a2aa90995490392a2a9d2265f93f1df374cc4dcbf5498e9a24cb3484a39d8b33bc359666f12648546fb099c0cb3a9afcd34ca14778a381ad44e8651662d4852a6a72f12f4fcaf42c4cd622681892d4d0339a757ebd)
(br 79
(br 157
(k 6 8 0x2cc499662e8fb35cbc448cb211164c8f17d86b0d6655aa8c16a9da4847a94bd13a8393532ad6c2f7)
(k 7 11 0x12d15e5fccc9fa675317e848a5215f72f0af4e8fb0893cabcb34293318efb5286393af720e6b5a8a52149d5fd7c2a4bf928ca0caa90cabf146af4e851abcb30a34eafd0a1dc7110354cee4295e655aa643d98e8d90712e45c4ea631d1b113539786513a44cfb63a25ee08544b1c418691445939873a98834ca757ebd))
(k 7 11 0xbf3bcc71365faf440c92b1d4a26ca514a42b1d5244d3b11644d8f2f20e4d9e4a312f7da067798e8913745832cedde63bdd5e4841ee92a6492a158f2f59831caf8995331e5e6b0a183863a94ee2bcc74489dd853732bdd7a93)))))
(k 6 10 0x47d3507324d52ef24b0308dbec47e7f255484592e54b2c9377890bec5fc9606a50ee65852ccaa381ad48485faa64a236fb4954a2256abd)))))
(br 92
(br 103
(br 90
(k 6 9 0x1052c2a8871196231315e23d5611acb4bc3c6a705458832264553d41c448f4fc5c13f2527f1982905446270315642549207193c60a08b97a5cab2ca9ea7e22ef)
(br 78
(k 7 12 0x20620d7abf08b8b81cd2749c15de414890e641afd7a23305116bf81892c145d07392afdf2910fb8184f4ca93779170e72507b4bbbc4ca4a8bc0cee3ec1ee061ec735b8534252e082652267749d842652541afd7a24c928ca8324e8bb2c41a127d9ed3e20c0ef2f498cb348fb3d904849157dbdc4957a4292581afd1721125819f226ecb3e50327e0a24a8322a7912692c162ef1)
(br 87
(k 7 10 0x78a2b1740c92a2af903dbed3e40cf94852e0d67da7c8149ab4225f627a8b8b8833ee0620cb0c842e8d73d048cf6122ac8324e6713495f2851264191742449a664210a14c6f49c5d092aa9989890a530322285455f62464abd)
(k 7 10 0x81afc7324c4497e4f44f7793d7caac8c97e65845cfb82a243d8e6bf5ea7c8d8a588a322425fc7d131de8197aa5222854c8bf04f5697b1315b15206778f77ca144f9198197a77a96660cb5697b131137797b052268f848be4ef9ea161297))))
(br 123
(br 121
(k 6 10 0x13f4bc42abc24d099794a4651a12f2b21697d256ab32568888b26f3390a12bd11b454b5426564ad370a54994284cbe32c725e44452c66664ae12f9)
(k 7 11 0x4f47798f1f44d191de5ebec7785997a7795ea6ab1167da2a5748ad256a9f042bbdf62575d424fba98fb2f4ef1277797a13737bee4353558ae9f719424a4c448c885958aecae1254df72197848656bd25e88ad44863295c24889194ae722232fa48ad25e9da8e42fb4fc148c842c442955719998ab41612f925a9082cd6b494860f0b))
(br 78
(br 120
(k 5 7 0x2dc8aa269f99be447e06495f2f3052c85354f89328c4d5469f8f88b15e49a7e2b17)
(br 144
(k 7 11 0x2664bd4792af419697a4ca4addf627e2b0508b978bf1de3e8485e91615f0322caf651172f16e57be666f317a4fa0e1749f47e1225eb72bc45afc2b4b64197e9f92c2c22a6f579461cca30d237a2d6e22c770d33b9de5e9cccb4987dc550519620e3e2dca38ad7d3f17)
(k 7 13 0x26af313e45cf3639f225c9f2dd7b2f22e2ddf33d0936393e27cb75e9e427e2e7ca8c24b032f5e6bf1266588fa8c85c14bf17e8b1e65b9b60626a93415de12639947174153e0e72525e5f92582ca57a17f251465fc542fe4a8ac15f2912065ea161065d28e2e42d090f68ba17490931ee52bd828a3415151475197e584bf82c95f2a1)))
(br 73
(br 81
(k 5 7 0x4d509103250fb4f9274dc9bcbd17151097c82bdf3171374bd5e8b8aa1447df21f68bc553ea5)
(br 130
(k 6 9 0xc74bc9d92b41cfb496a65252597af4958854665e4bcf941e2e17aaf27df71515e2be2e4f6122c69eac25264317838ad11e578614fd844bc9f30c864b0b)
(br 60
(k 6 9 0xf345d2922f152224a64a079abca7212567dc462abd0af49509908af4562e12f8bd547dc562222290abe168524a40c1c6a3494861627cfb8892927a77b4e2ea5)
(k 7 12 0x9724aaf1094b846ce55f0b078a3490af55f150914f92112144d222bccb3515f2515f155e81563e25e8b8aa5c7c89f97a2e22d0345d25858fb25e8b45e2aaf56832d1f3bc65a7e66975289942469bcc31c9e912af97c5c8ba1245d5ef91166984968ef94bc2465f1757c549788bb1e3e22f134853d57c2d0a6b))))
(br 68
(br 133
(k 6 9 0x2fc89c443e55610a7717e8b099419169f5ea0f331a65788a94a7918e4595557c4ea22ac4faf52215f072ab1f90c5c819661498f95eb3226c7a88c744e22b5)
(k 7 10 0x4153f2b4bc40c57cade61e6af2adf248465bc5114fccc40de697ad45593efb11a5253e13f49839050af35cbe56545214467b1726a2ac25cf19aa7d325a8ab7c897a062bdf33312f59ad5e61f2830852d5320cf2f3e54ab31f2ab135197155791548a7c3b85a94b5197831a95f24fa8e2f1f))
(k 6 10 0x414f92be7d835cadf215afb82a7c4f51a7c907294b72b4a34fc5c818bd6998e2856622f3d578730deb320d3e3e50331c20ecabd5f84fa0cd32ce3e14b172fc31c9f2ce4a34e2f052668bc860f0b))))))
(br 86
(br 103
(br 155
(k 7 12 0x4b926ef2f47c97a8921682a6a11f32e1228d5e4ec95f22d449abc9d212a38ba0457857c254623f0920a8ac5df224c975ed442789ac25527797a23f0920b171364994626c9328d9624ccb2f4e7257cb04476662a457c1424d825793af9928af15e4d9271d7d91f26a8eaa6cb2f6120af3195339a6c2a4be1955e3fa4c4490247ccb329638aa8e2f21)
(br 85
(k 6 10 0xd2a324a2d4a34262611ea38b8a3084a8e27358889724aa390a7c89824e328fa8e2e23f1384840a8e4af926a9294324c739084fc456a484a1c452eef)
(br 141
(k 6 8 0x2a44dbbc1e4cb99a269f0e65191f445525eafc4f97a07539c45de971255e9176587794c9fa7a63136554ef4f9ce22fb)
(k 7 11 0x136cb2269328c92a42979251973d8bbec40889a4cbf3ed82183132168e93f88aa43064af921282a3a89a22ef0795498251c5ec28f17e819151099ea4a21e325b3ed024f535153251de476068bc648ba121474b2fe4af9608ef32d150899969328e97171264d93e658995b6965fc9496a3e47d1765c2414d2f455263d91765bee429d))))
(br 123
(br 140
(k 6 10 0x16b110ef7dc149fa4e9b9de31ca9bbe3a31c2d5de63d4e224cdf2ab12627c93af9114c8c73e50e1f33d2427cd4459d260b2f25650d338889bc84f91099bacca4b1e5ef3)
(k 7 13 0x2ae42859f28890b4452126ef93bd4a44cef0ab89d7e6b330a9898ab77ad44ae0b09024ddf3b908ef44c5ea7693139899deab8e93b0a989cd622fb0f39085596b1313e21c9354bec8d8b555bbe221135590b9bccdf22228722244df277aac4d626f3416133d22a0c72268faae2335223054c8854d66623c475deab31d6b49))
(br 133
(br 95
(k 6 10 0x8f1ec8b1256382864a4cb1d5611b25265664cc55acd030c74dceb1345d94638ab265662ad1689226819669f)
(br 137
(k 6 9 0x1174992f3731c4992e16ab312ec745d571f08b638934e8849164e62e931ee6eaf0ab7c98e2ac57952938ba3c22d8e22d5622e90b4d3a2965b25cd69f)
(br 130
(k 5 8 0x9369c5c34e932109d5b8b34989d31e5e31c60be51e2724e55181cdcd35784996cab34d3f25)
(br 60
(k 7 11 0x1a7170ab34e2e1cc55accd3a0d242ae6627cab34e2e525332102ae7290d562e3e521849495ac7c4d95e0c73facc9b1f263a3e9645d030fe3cd1e57be66e292c70993fa5ebd18e4e917216988f5594b2ac5e89da489d90b4d3f25)
(k 6 9 0x45c34e2f3d2664be82274c734e2f4913227e66274c7292d38bc8445c9f4e8d363c7c27e4223c5b85b4fa744793ec7a58b325ec769c94599e647c24cd340abe2e17c9eabc5ea2ed33ce5f37)))))
(br 138
(br 139
(k 7 12 0xd307332d5217d251f28ed25024953e9d09f2ad123587f8290e47d2ba4840d3b4b48469cbe4ac713d7d93d3ec5793e3fc96831b1f22da52be6a20af4f54af94764224a7f15f214f52fa0cdc979f2828af24c51c7e3a47e4a08b28d4af927e92f1)
(k 7 12 0x24c7f25ca940c4ad1d78a7c3c4ab9d8bd9789d46c52bc4a387b97b1c31e8e97985e7251e29989ac6c99bc6269288ca275f1e288a0a8ea7cbf9382a8af52be48995649c766e465134dc1ed429d12b78a4e5e8b055b1cd251d3e4f62240c55a6f218ebec2ad664bd8e40ca0b1d3ab5))
(br 143
(k 7 13 0x12ef327c27d2eab1027892f6389755a641471d55878956b379ad411a8727d8e14ab31a69f26e69a8de234c3b93ea355c5c9a8a3928d322eaf1510812a4a630ce4cb8ba8cca1f2971f2a35593b4bc99226518f9a4844be451a7c2265e4ed471daac5c79a5e28cd34e49f8b8a89571328e3b2578a4c638cb4993b4f8ef559090ab4fc95f2243033e5e621c69a4cab2242a526cb1e2b51a651a7e2e9d)
(k 7 11 0x994ec7792140cef4cadc26a6b89a4a40d32495199da7c4faac92a3208bb2c94cb9092517f1981bcc5585b957493bce64b53b40caf5a9350e669bbc559a7134f8af135214b669a7d971722e8c9de2ae264ec873ccb29e6b72ac55a7e4af9))))))
(br 80
(br 78
(br 146
(k 7 13 0xaf0bd3dadcab22ecb02126f97a6d7a20c819ec419a62a4def3578f942d130e669cbd6e50477a0445aa447e2e85c85565d2828f8e62f596204ab25ea0aa5e651d1f1474bd6e55ccdf28717a23abd3991d8187c97a81adcab2be170503fc548b8b91f8191f7ca8c485163ccab638c722df242c8eaac1ce8ef35490b13337956f30ee40d3623b3339add7abf)
(br 130
(k 5 11 0x73a4c2c1f4f61cd4b40e3a0af978f7211271d7b87b17f1d8a8f78ca7afb27b09)
(k 7 11 0x22699c2c0af89c25f33d0579df337cc64267197c844e67218590b2dcab8e8a93bc89be6128502accaa9484bd99941425e61165497a870ef3b9165e909475525d2063b98e5e85d32d531f8b845e3f210ab639522825f5ec4c89863aac8ba0a12bf85d54839072fe928ca061e72b0ba5f85b9bcbf30c0e6625ebd2ac55a16bf4585eadc5797eab7d89bc845b95e504f9439411571d3e547492827ccf62f15)))
(br 123
(br 158
(k 5 10 0xb34544f9f23cd7e20b0959841a269f3cc506430b41484be5568513e22d660de45a3c89aadf2a5)
(k 7 11 0x1333ec4591d7dc5405549b1d32156917dc145f9024784860a7d0bf4fc758e1f6911f234cfa48a2a236fb8282787e7741e3a610fb82a25568512252a3a292bf224938291d3e48e9f24fd3782d4c44d8e2bb3f52d4177933505f2a55585789f59a1422c9f24d66a5978af11aa911ab30a59789bd751ac726615e85a0be5e719))
(br 73
(k 6 9 0x8f31c17c655490247a8c11665aa8c792a2a24a8acbc32a2af9438c720e1964b0b1167d8c12446592ca60abd0879b97a478379de9155892c5497c7c92c14496168ac4d8ea5)
(br 133
(br 58
(k 7 9 0x16583c84a0a668ac4c2be2f05093aae4215663c860e156c789d5497a0a18f13414639572183c942bcab7c857aad5247c1f2a49be6e8dcbd673d26644e822ce7a31c31ca9a0a66aba4833af4a908555b1c5783e9bd8e2149155ace4abf)
(k 6 9 0xa514b1f14a1957b250655e841af41be4ab383c144586f598929bd8ebf1559085fa14a522f05a4863a43550abaac5e3e17a8b2048ba3c96827a15a6578a54548545aaca0a2a2ac8baab1e2689))
(k 7 11 0x1f2b331c8290563a7c9292b8d895be66eb723e0bd31e8ebf92bcc21d0511aa39b8aac158e1468d136bd3991b4fc5c2958e5790a488ab2f457c0c8da7e6613e55c746391355a9431eaabd45855d7c5e95663cec5598e9ed1df6475052944faf46384faacc72f60f5511a2ad4b3d8b863a1431d0b1918ea51564758f550f955ccc4d9469490227c8763827a14a355c5e3e89)))))
(br 140
(br 103
(br 90
(k 6 10 0xef290e65594638a27110e64f47365a662049f4182753e83102ab899514a489116548cb40995471710510e51a0ac12053a0b79fc14448caa394c0c89a3a32d038293b226ab46e22ef)
(br 82
(k 6 9 0x579964f9949c88344899a4e656593f1717e28c6532d82484bf0fac14ec0c13d224b881a664cce2cb60bbc4d8c14451e11d4bd36c13e8f71d515182579967bca4e2a9)
(k 7 10 0x40c7ca06c11361f277a6d8251adc44e067cabcab9822bd223a865a4447996c132aa448a06206918b8439035fc9424d6e578b781c14fa0daa341460bbc2456e28d830312251881a456e60be48193b5590322ecb5b84ce2f0357c844593690aa4ca9d)))
(br 123
(br 121
(k 6 7 0xaf1413e8bf95aa4a0929469215265eb32362166e282bf958af294a4ad65ec704ec54599375595e85a0847aac42abe66f9)
(br 151
(k 6 9 0x7149a945193e18ea519526a90f63e54631d063e41c6a6c749abc549de13e45b4c27ea245a0d8eb516a14a5a9c4833b89b994714293e0713bd4b290af32cdc414e277b1d26b3)
(k 7 11 0x1c48513a30ad47798e18489428c75ac442250a4e9275ac14639de2ccc73be22089a166f41085418a7337c899be4828857ccdca08a9889f31328249e22ef08113d54c44f98994124f117799431d6a31e228293344df22d50516b113e5de890fb31cb32a4f952844c7463953115a9c6a6ab)))
(br 78
(br 143
(k 5 7 0x4acef28cbf13e55be47c8b581bcc579565486113ec15289f28c51c0d6b17)
(br 153
(k 7 13 0x27627d971702d507174f95f030cb60bbc2bcd660aa45793e27d964bcaf79c844793e77be49795e778b7399033bc3bd6e57a056a0735b9ad3e7d20677857c0de613ecb40c8515ea5116778b732caf40ad62e3cc2bd038aadcab7ca2440de6bf)
(k 6 9 0x93b1cef20a5fc0c51c5c4098e15687778af32d5215ea32fe065725e5b9e6206b52be2e6b077adcaf2a4d651857c0c81a7e93bbe0a9309f7d92b24aa0b1d037992712737495f315)))
(k 7 10 0x3ecb515e558a545857aae66f90ab1f2af9996af306395711428ab31d4a2bc7caae66146ab12215d5e6389128d56a58b88ba1c4a51b2056621d8f2f206194ab2062ea35ac7c5198e558af2462a12931d664248b549ac4491ea3468af2ac4be2ec70b33e5561c52563c5418491448a965ca54a93))))
(br 146
(br 62
(br 103
(k 7 11 0x2d4ab152810af82a4420729a5b0482bc48190315e9f2a45493af9898b51f281a760b610f197848adc4eabe0a9b0b74e89d27d6a22665d85522ac9cabcef27cf92a522196a9152f96090578cf42368547de28184fa75f20e6c13c552bf)
(br 78
(k 7 12 0x2dc850ef558ef5bd2c55c9c3cd5e42d6f0313655aa43bd563bc3f94b779ac69a07055b9cc2dd027791f49d8e2167b2de06b516a548f3578af20a90bbd6ecb0b77c8a5be48b956f18f8832ac6b85a7c42cf3639162830b3cd52818a93991f10681c2d3ebf)
(k 7 12 0x1174bd8eb325e9b93d78abc2ccc742aac5b95e1e482abcc152ca42155e2cc3797e69b1d4a4848f93757cf44c9e6bf548d331d3e2cc8faac54abc2ad8e122772bd662bd530715648952579051492bd6663d45415aa6c458912bd662958e30552bf3a82463eb30b39eabc7327d270b)))
(br 103
(k 6 8 0x14a5ac142d60af10af4689f5289f54454a07295a89f5ed8428c855792f0af94c157a9b085549f23c60607394aa57abf)
(k 7 11 0x1e631cbf7c8f13e53ea514a4d93e5faf427c4fc157a27d0552863a943d8aebd5f8af2ac48acc829412ea6c419660ab5ea44babf3ac2c5990b282789231554840cf14562651abc488f2b34683c946f142c63c542bd5244d056394b44d0559ce442cc23c62a9f5291d156f91419789f898af27e0b0b0874dc544fd1fa5a5e42c7382ca57a93)))
(br 90
(k 6 11 0x55abd1e5b8cf65a44c1444505965588aabd1f32d468115e97857bcc79cbdee3c4ab15640bcd178f8409571f0de2b902af85acc2ac55bdc3c52e55b3e22ef)
(br 82
(k 6 11 0x12111f179c9174851b8a90a8b04eedea9c5d968da7c8bbbc7cafc45d067788fc5d964bd0b19694a37172bacc899139088559882c4df23e43091f0af1b42c4447c5ddeab)
(k 7 11 0x818bb041118ac5d46b712e6094634cc13e8c109f65a8e2eb318240840c5e2a3ede2af0ef1e29f578859f7210e717226f93bd6e0f788bed1704f45e26f91057d88d93e2eef5589f2dc27aac55c5d6685216485054f9de0ab42c4c45c548995e5bccdf241432e2a42adc47e6a82a2a4850aab09f1a641946818aabe2e9d))))))))))
(br 130
(br 90
(br 103
(br 94
(k 5 7 0x27e027d23a950cb4ba043ce024f9cc1ce6232cc11033dadd2a9d)
(br 119
(k 6 9 0x4b45c8b127d5612ab127a95a7d1f1109e9cd2ac113e2af6113f1155ab41cd3a272a1aaf0b55adc4e83994b2f14b1d119418c6b1479274ad032ce3ac8d2ecb)
(br 129
(k 6 10 0xcb28c51ab48c84b9f50329129b0a920953d8b73bca64a2bb274fe322b451b144492ab798a7427489988929ec4ab2cc595bc43ccf64e87b3cc1ee568cb2c87a4ead4b8a19273dab53eb9)
(k 7 12 0x78a163679a2263116b71e64588f31b2c2bd113181ee27113b8af237118c830a2a7122a9191555e364464e63569192227111e7888f24ead5c98e569f11b4fa1622ca35b855adcee23cad11e6095a9f18aa30ab4aadc479465bcc65a20c20632a35785896e950fa568ad38a4e8ca7e2209558a3c568818ca8d9717))))
(br 133
(br 119
(k 6 8 0x46480a624f5824b55b430bd84a5b2f14750e122069d46582988ab97b2d80c9416ebd989822aeab6296339)
(br 79
(k 5 8 0x46d2f8ca026b1822dc47c94ee4060e304c745d038c898b4d5a9d10798a022725b90a7d23e32b1)
(k 7 10 0x34c8326c4d96ebd117574409734937acc8c95a4586f1dd6609da4c8d36c71564d89b11740512b75e88b1cc92a6e060ee99304ad2028959c3c418531cc2b692f30f646497d24ded363a3c6285cacc9cc5e7a3ccad0b9598b18bc1e922749ea0e9113a308e256d44c1928812e4245514e962c7272304b7aec0c2de4a978892049118e40b4e73178c8448d6bd292aeb1e02af)))
(br 123
(k 7 12 0x5e88095b230ad25e88a3e471911997b4d8e7b08cb2dde17a815993125f0107d97c6477ab58e8717a2e4409728ccbd6634c88c1c9aa0f0115e2a2af5265f1963bcc41e1e1378cabd8e41c839e7015e8ad2c5deab0ad2e65615a5cd2477cf6222c469a74b91a6ad9891d23b2f1565cc4493a367791169cf45e88338c1e0223695a4f531824d63688c8c106c7a8cbe329f)
(br 53
(br 98
(k 6 9 0x2dc518789dd6e2628e9628f658f11e24891e8157c5c3d9462bd9679c0c1a71765891a3c9d3c56eef)
(k 7 11 0xf679a6c9f9e62f65ed317ab720e4c56e4d97213163a2f2f27d5a2dcf323c3d96eaf111958a8cc62f2f44c544f9a64ad6e3ccb74d8658f34d9a616c69c5d6e950cb23e72444cb849131972378bbe7a40cef11e23a9b608d38399634d6e9598857c0cef27c3eb1e32b11e28a89f5983dcbc3d91997bcd8e16eaf0f67989d1cd6f3f07b3cd365bcbc638b78da7d7a05e9e2b79f8b996c8ddf01))
(br 163
(br 98
(k 6 8 0x26ccb2dc5b9466586320c8ea2d5f171467991d5b88eadcde1295856e4a4f12e5e72b57c0c1e2ad5599620678a2cab1cd6eef)
(k 7 12 0x9eabc95cbc0d34fcc55a125579ec0de955bc7434d8e0f65ba557b2f94a741ecb79f91d57815e7b4db1c399365b8379253da6cb74eaf65e1235bc745bcbdde2dc6092349e4a7741d3f01103156ef448f34443ccb67125a8d9a68532cb725a2160e18e9f6096e65cc427e221e234e369f2ad0a09b34e3678a7d826586326c7b5bcf52a41d1131c93bbe02b1))
(br 173
(k 7 13 0xf32dc2b4cb4461e97acc5b956bd2624be231726231c9f568b71a6c71a655834d2b2f5baf6529d20e3bc77ade3a136bd3bcf32de5e1a6772f53f01117838d39592b22e77a266208f3c4ab77a243bd1e1bc88a7d82084c6da69f1a677aad0a5b8f345c77a3c77add96959e8c724e69bbe02b10b70eea332e2e32ddec5)
(k 7 11 0x2f45bc0ca4a7a5ca3240d5a4bc21eb798af5032631744c5483889988639f63244c448b732d2b17196ef9eac48991b444bd2369fa9877c3e76798b322ac72f65f012760c68f5792f2c5962b4cb2ddde1163dade06c5)))))))
(br 132
(br 98
(br 94
(k 7 11 0x9508d956794bab446d2e99073184f31374c59e77b2ec220640cf227e8b30adc1e43d9856ecb928bf16f614c5329d06d5692925630ae5968d8818e67983d90ecf1fd97610bf1fe8e9783b9ee7e5b87b21c7f65c953aa11374be4a15f1b0af92a742c32557ae4f64c849a1612330c94f69d10b4d89b2472f42e4a42dde731261ce1614c773dae56e91)
(br 129
(k 7 9 0x2bca309342d16ad0f332d624dc36a456e12685a5d5a730f3578955b96225c7b24c4992f4756bc43cc9724d5e28eb713f51cf67796ae41fc731163d9313f9756e0feb733d9610b5fcdde62522bcbf85cdc5b87722c7b67cfe4a9d)
(br 119
(k 6 9 0x216af26434e5a4bd393c52624c85a5f2d4b878a4d5ead1421ccf14991324ca19cd3a4e4a3a174307d1b6729357adc9599e0f156a5c4995a5ba765e2762ecb)
(br 124
(k 6 9 0xdab10f192a747893aad06127247a6e6d518b7226ad12b9faaf254ea8489a7a08f36a84ad9c93d4ade62b478a764aaf04f4da8f5086d2bc8f3c5625c86d09397bc55acb)
(k 7 10 0x15a5c86d5085195b372e51357ce48e95197857a7b5d15a4999f39a9b2ca1a4a16e51ae525498a1a6e97a8c92ab5422b55e2a73745ca9a872f65c8455895c956e5191712f2b25692a75423cca309d95ade5a1ec276572f2c495add9695)))))
(br 86
(br 103
(k 7 12 0x23618e27354ac85a1e95a26f9031a150b5caf5032564be26ef0859b902495134653e10e7119681c64daa303194689a7e3627c935c89f2329ba8c11e6e9324a12631a166e9b40abc5193649842a7e3620665a7c9ba32930929853d57a6d024d51713685be4ef47b048a9962e53744d257c8cb1967f4f8cb4960612e932ae7340dde9d)
(br 123
(k 6 11 0x34c43c9f7c88532d119a86393f233f863cbda62a72d85cc44d4e223c9327da72b0c7ab890ae44e6569a9c55e4bd971925a4b4a1a3a9db09119e90b09365cbe32ef)
(br 133
(k 7 10 0x5ea073716663cbcadaa215349af64b0f1151ee5a5ea06bf12d16f577c8938ba3ca1a264b64a8ba5e13b251f313aba7c44cc255d624b521a18939793963847a7d824b452e4b0323a8c8818e7615c64b574ebbca39de2067b9b845adc5c98e7b3a81de81d8502799ed3a4bcef494ab925a3a5f131163881acc3394088f60cdd26af)
(br 138
(k 6 9 0x9ac4c2757e5791b4fcac55857abf0309357be56e1fe473711e4f8889fc88a4d5e4e48f28e9f98c5c7c8f95189527da6464d363879a6c8badd3a4ac5bc4d272f)
(k 7 10 0x11b1a72f21e34e5eb31e65b8a9cbd661a72f4fcac55d2d32e1e89be454e5612e9397bbc52d533052627c1fea6936987f3beb71709321cb79792327aaacac959034e62e91cc4fe0e6952743da5d7e5553d0859aa06fb22e54cb922cc42d88190b353196e69c4d3e24c43926472aa55e7a9f4e5df47)))))
(br 78
(br 140
(k 6 10 0x18e81c548b85cb2d3e2a6cb7793f81b3c0af26c851731e5e11ec740e6e4bddf0b0f3638c7418c727d72778126b997bbd96f7)
(br 92
(k 7 9 0xcb67c9432d3f430832bde64c5322f47313f4b2150392c2c27c97a2ecf65bbc32d164957a44c67a17251e3313b92548439af5035f91524a4cca4b093292d1e56254bd13142ac35f17aaf11377bc67ab7)
(br 80
(k 7 11 0xf332d251034ade7430c124681bcd063045ebce6e27a67af59640ccf92a6c0ba42cc5e64c58231c39af50392c2c4a85fa543b8735f9b662226f90f979cad179e8f927ebd4ac85c0e4ab714390a522de5632cb798a4aef)
(k 7 10 0x2ae81c2c40ccf4d9de1dcef31c9f40e16af13e2bdf2485de1519fb3d0b81adc5e94679877ac59632d153c43cc95a4d6278a156e1e68ba6d0b13eef0f34297a4ad26b760885bcc58b2c536064550a78adc429e2206b14d89f778f15ba16c198878a06b716e2fc39a7d7a81c2e4a95))))
(br 94
(k 7 11 0x4c9e65ba448513e4c8992149badd270b09b16e912368557b3c3dc8da63153f8ab31c85a7a94b05269504d494799833d4a4f727b153f84d22265983292231516e7783b9366185c94799965b90b60cf5261e626cef65a5c9e8cac167a849e8b72661616e7b04ba85de5bcbc27d2f9ec5452d474f56e2bde70b49819729b0cdc34d9679cad3d7b83dadc77a5c65a7c42a160fa935babd9eb9)
(br 88
(k 7 10 0x42cac2146d476575517e54e5b31077c452e2dc3bcf61fcef478599e65b5bc45222fcb71e6970b93c5967990f8db4d0a3c42dc9b1113e5f8f15ba144287336a4c10f37b4cef978779375b24e2e79b2d833d)
(k 7 10 0x4fcef43c7b1034ad6f1d166484ef4ad6f2f11e4f93d97827e232b1466596f3745cff1505ba6e5a9e86090a4faccb927ab73f8f32ccb92dc27e7ac149c2c5752d95911172559dcbf1725597f2d988f313eb91e665accab14659b067af7))))))
(br 125
(br 138
(br 86
(k 6 10 0x45c7ca4298a744d6329c935889394ed439091798ae44462f1b1314e60622c79275f214249be51e32d9e204a1c849cbe55f37232698d37b93a12b4eda7554c4fec7)
(br 78
(k 6 9 0x4c57a819744c60685127b788e922f99b849cac8b27d734d11e579196789ea334d4fb2c959476393e8bc6c0af49cad7a4c62e639314653f07)
(k 7 11 0xf90cf559728b22e5ca7c57a9226cd388a0ec70b7a4a020915b9631b0cf48aae7a46c7c93eb709f7b99e49aac41d8e46da6b136865b4c8dafc49aac214fe498cb24da6b78ea540934089145abd6e22c57c5cf91729bc0d4613745abd96c519e658cf10b018d8d315e93838f72bccf26a5597263a7e22bd)))
(br 96
(br 103
(k 7 11 0x5092681adc36a0665ac44e48cc6d3e4aa4211ecb77a06a5039873a8a331b4f8ef47919499534dc4ac6d36ad256509213bd961073f3bc45ade069d1de11649a756e444918e729296428e72110a39c6d36bd)
(br 123
(k 6 9 0x1de254ad6397a7b17a9327a31c638e269ab4699de9d98898b1c90a7446e7abd808a14f4ad276329f)
(k 7 11 0x26d427b1de81adc4e9034a85bcbcaf5ea4c4e863a4281c741be069d09f4e51b8883fa7d96444398db390da3f8e72749cf52a1f277a8e7b2763e59624f1d44465a7b3908b31a3a7c34d3a45d213f8f947a4d5ab108f7c83dc8d8e908358fe7b0fe9f23693adc90a4d2a1274f89f2de422ddde69cec27ddecb4e89f1cc24a51e36d34f9275ba74578734f96e6b1274ea4d7b01)))
(br 144
(br 103
(k 6 8 0x499b431516a516ebd0b94493649ab42f6025c95a850f74286d5b88525eb75ea4414c730c5c0a4d035692324d035b91710618485498e72f0bd11665b087b56cdd969d)
(br 123
(k 6 10 0xa30569fcef65a4c21539579472324e54e3228caf6291177aac888319a6bd2753205098ea70746d0a1729527546254b93bcd356a7c779a65183db155e0af4e97a5c95456b4d3f2f)
(br 128
(k 6 9 0x39d344bd462556f1d146659b434d5e34d7a49893a7c49cbd46127374bc49c9d6e16e4ed3f271274f9275b9272f65a7428caf2dcd627cb73f9374bd262ac3fa7cb724c28cfe499ed3a16e6b24d7a85)
(k 7 10 0x6d4a8af5ea4c25e7b0d33be5e9316222c9397add729d15e4be369b87b2dd3a06351c5c9da369badcfe4ed3f24b3724e39cbd2641c579472f2dc4756e7f13a9391d9ca0e1a6518994e8f4659467397a4e5214265a8c4bcda4bda62dd2241ccb0a32b65e734ea4eb6c5))))
(br 156
(k 7 9 0xb7156285035bb3c4782dc6d0334d6eb10f92ae7a2249558a94518518ef49cbc2bc6d81ac56ec50fa8e8f931cd35687946caf12a40b4e7a2373d1025cabd9e31c448ef5592b2628ec1d62952561ccd3638d377ab5ee85)
(k 6 11 0x56be4cb1a69f2f48393256a4a31c32e4a4caf6366124a4c95a6597a73080a7d465b8d35694215a9f49917658c513ecb2dd7b270c507b92b3d5a24f1d23233e634d26f255b89f2628bb3d9703)))))
(br 139
(br 138
(br 131
(k 7 10 0x18e2f55e10b0b4ea0c5e89f4e8ad31442d7a4fae55e25a4ea544eae58e930b93f87f638ad2e55eb3081588af23e3a24e5e2741fd5a614fa8c8e88524d621e263972933f93d2e462a7a5cd1d2b578639e26b15f0b17263a4e5ed3)
(k 6 9 0x32d2f16e24d5e8d8ad638a115ab15cce45792f56bc469869ab5e2254ad638b727c87a4cd35cc4469996518a36285cb4ccb5e8c713e8b5682b5169f888b193a3c4c7275a75517a4eccb56d465f31))
(br 133
(br 96
(k 7 11 0x939cc4c6992a8e9390a629537515e8cf24d5a294f94ec9492869ab449a5424e6ea9af6733d27681a7a23e5a25a8549c8940ca14e84f994d35689f56c4e8c74999e31d3f5154d7b310934789f24cd35693b40d3b19)
(br 156
(k 7 9 0x10715a4844c927615e8ad638bd13ead699e42bc9e2b4b12bcca2b4b94f4895e856a249ea04498ab44cc4499074a93eb169a143164a8c92516e83a545c91ec59691b15657a3c599a662ade7a0ee22e7a44936b70b931d2655c1d7a91)
(k 7 10 0x23292adc990e6819a6ad047a464a0995e98a910b781a7456a150798cb41329d2b6621329d1a6ad8ca360c59697a2bcab27d3a9918a3157a13e9340c93a96d34eadc8190a16f034e9a6ad9282765f4b15a27d3a7313e20d5e13a2cc8324d734b97a160f21)))
(br 103
(br 96
(k 6 9 0x1dea106d47c649291d9892d32d119ea54958b7819964487cadd4224ecb40e329d09f39898c9c40c654611e40ce5361274e91f2b49ab45788324c569ce6e8d9252064756e4fcc53abd)
(k 7 13 0x2e4a315a0ca55b1436ab547212622b73d51e222dcb12acb926a4dd5ead2f45b9df3d9c892a6e57ab6428504756e9524ac551bc45c9568d8b12ad1e464953154628c78a4cf92c56e46c399262e5f2b75ea44479194954612632d455a1749305d48a561ce4af90e6b11464f531498bd39cbd6e13ebd12f4dcca5ed4498a4a46537329255ec85969d))
(br 98
(k 7 11 0x2a25897aaf236558ab2b4cba390732c92a0f47578ab2e456a3624d0f2bd566d51c840b19ca3d5e25a81a725898c1dd72935185ca4c8194620526b15ba4416e7c98448d6f2716f031a65eb2ea241d25126cb156379078e9f347093b2d261dc92c9c6151d6e429d2062b55e28caf32857a8c49ab5a62ac49adc9692f495073b897a2d26a3ad857ab44953a58adc588f957a8e8ef1)
(br 158
(k 7 10 0x11ea524e5b851ade365785c9562e47d65a54a569a142dd0a11e2cd6e954884a895558b30de955ca15a72d16e658cb34c65c9d5a3e44295ad396a744482d9a72d24c23e62cb4a888a5a6598c3fa7c49e5669a4d5ac1)
(k 7 9 0xc706f20e9342946b91e24445b488d332d1b41d0a18f2d18f1d60a5420f21508cb10790add7210b073044fb2e629d16e28c4f34e0e13cb734e6224e9c88b31146598f14989369c1cfe4d53909f071e32b13a32d83314f8f11a7214e5dead))))))
(br 146
(br 78
(br 120
(k 7 11 0x17e5bc0c65bbc658cb3d9a62a7272dcd34f89193eaf2acb777c044ad26658b732c7b4ad2a15e7b2de062b4b7778919dc4ae269324640abd037cb1424f655c92a659274f9277c84fae4af09f5cb2e560b79f9dc16e8b28e86bf4ae062dddecf)
(br 144
(br 133
(k 7 12 0xf637a6c56a4c31de642a06af126419a69f04f97a730af3d97a85a38bd107770af7992641a1473978bd93a07551361dcef558a1dbd03206ef5b95e1a6ad4f9e43bcee639272151620c9b2fc775e90f49e0641d3ea5)
(k 7 11 0x1575324e55895addf20e72b1df273dd1c5192628cb71ec5e8f76f308b7cc4e616e65a4e4f2f2a641e8e6992709f8da4f4713f5316f2f5e893a7c5eade93cbd9613f1b17eb0c9e77011361ec45cbc7354e1e4fc428e665a2c9f8d89315ef3958830adad85cbccb795a4c2dcf39597e41af479aa641b2e4e49e06cf))
(br 168
(k 7 11 0xaf32c50a028589f93b1c32cee4d843eb252a3b0127e4d97ec5308c127ef32dc87b2ce6106650cb809dcbf93af44756e0f6f317a3dadd8a2bcb715e4fab422c839bafe160a320d7f270ee8c97e56cfd9f03)
(k 7 11 0x1430b12740d9e13e77d2c2fea7270bf488f30385cc414b237787726df22bcb93bc93be5a64bd530c33f29620e4ea55ec0477a0616993c75f28c92d1de5ed2d272d7033e481c66162543bebaa111d5b93f67a17039484997e5bc9c5bbbc91b1c9390a24ef95767665a5a9f12621c6f4d8ef4fd6e254834faf602c1))))
(br 98
(k 7 10 0x2f42b5562072d2b5462acb957c84242b71de2de42af3e85cc0cef10b40d72206b739c865a07b8da6c2e5e6af1393eaba4d893022ce55e7b5c8a119e4a65e4a6169b39add7a910479deab25aa34a903206a32062dddeaf4884588b579f4458a34acb54a09357bbc3c95ef9077d1cf6127219783d7ca2d5af1)
(br 103
(k 7 11 0xab2fc90ab45c881256a19c8bd2b642af27a2ac81adcfa16eb910b3bc4d41aae5a2ad4a15e814a45797e215371b06124d6e4f9294f55eb95ea44135565b8bf519033bc77cbd1d1462be029f52bc49692b40e3a1e32d4754a27caf10a2bd023984890aaf10b1d8da6c32a857a49c49af4ef08ca055e8e9855ac1)
(br 133
(br 96
(k 6 9 0xe6478b363cb449a071d0934a9162545f8de49cb58e18e9311e614fa9426c50adc9f3f87312f4db1d26bd08b31d7e4d86140d5e4f84fd4c7323d26ad)
(k 7 11 0xad2a2bd0ad2f66229602c70993e9474bc49c1d7a13ec734c2648b579d55b2106393475988ef28e58507a5b1e022b4b32bc83b4c17a61b08ad98a4e7213e27d4a7f0fa27d7a931d42b4eaaf90a1427c5ba0e753e890a842e4de4f96e525073aa565a09528496ae57e4d9ecb727a83a7c298a8935294d850973399e8639732113f3983a4d7a91))
(k 7 11 0xa516e2dd8231c34cef4abc54b1d0b32bde27d0f623a399c582bd063c9e5a1ec83b4c3ea7696c850a4b435863c9d271d6083d9a72d1de4756e48da66b1a627c7b969fc41e5a3ea3a937885598e93cb47c93b4b6428524648df24f8ca24d2363b04909de31c41d269fab8ef0f72196bc54a2e44d93ec7132528c74d9ac83a4c9393657c84228ca4c94a26d0a2dc9f4a8952948da14d624ec749b057b01)))))
(br 76
(br 174
(br 128
(k 7 11 0xab2222fe36c72e421669c6d7a46c799434de36bd42c84f1039c84c78e85b95e4fc8d0b46c0e669a7c6f8d89b63c757ac110f3b92643d962869aa7f2346c4d597274f91b216f315ed36382467b27d72cb21691addde18b2115427e42b912765a3650cd30e7235bc757a9d)
(k 7 10 0x4bd3ab912f4ed2450e4227692f72930b0b74892f2ac659263b922b790b143d8579f4bd978c18e8699df2f4e84ac849d2721a72f27e42b97b89116e4bc3d92f49b2cbf17e77a5eb74ec858b2b065b053a13b0362890a1424d8ec109f268cb529829d7b92130431cef979039ba761719))
(br 133
(k 6 8 0x1032f421f31122ef5ece48193a16f315eb045c90154c245723153b495e85fcc4524ba39c058e43e072d)
(k 7 12 0x12f256272d081b052b1d25a40c638e73160af48197a5ca329d17a4b49caf5221495b9315ed453ac511b17f275e863c743d8b320c7324e9397a3abd60834d0a1764e39b1c4e89da38f33f89d25e879cd26bd96824e3ac71268ebbde301111167499688ece5de26a8eb0434d8e34c9d5ecb6023be32f7)))
(br 128
(k 7 12 0x4dd43276cb08596c447989522279af62a24ccf13ebd4750a2f411232af53e5bb2c175f2f34e8bd1a44292b1d60c9c1df1d4e82be8f21799210cf9ec9d830b18233d0a5998e1ed8a1ecc74e85b93e4dd9e79c5479a744fcaf27ccfa18bf938cf27e168513e578cf214958eb057b1b)
(br 140
(k 6 9 0x32cb942ccf1ee85c84225225097233c50cbd971506567b04284da16e295966d908b71377996f0348b142163625e67ae5e62149fa6f035b867c8490add9632c5099681b3c9bc2d829d)
(k 7 12 0x67b04b718278b2c608c132c97bcd660cf90a756e9505ec462a49dee196275e6bd13d93b059ea10cf3e8f710acf09f88c557a34c90add3ab9087a5e14b6167837cbd7233d5f2115ef1659e6272911372e55e5351b4bc97d853b215bb14508f15c996608c12e42ac918890b609e33d4a84ad9f211e290adcc14e9213c47892229a42e87214eadd8aef)))))))))
(br 120
(br 98
(br 124
(br 146
(k 7 11 0x40e62a914654cf440c8f0777999ecb5490342513136cb2268f579f4519173cc8b947799e438a8ea312695c4d5e8d25e47e2e22c8fc2477c4e7a2471728e33e5e47e7b093b879abe5647d034d8b723e81bcd7e9d08b52a0628c3ea7417d26819968b25e5b897bed2624c7b22d3f52de6af89855a747993649abc0c71f9887952a8e2e2ac8fc8c3d90e498938fd1c32d0e79cbe12ad)
(k 7 11 0x5693118d6e65d0465beca68ab22d214295a2de667dc4c658ab2dc97a4c79a5eaf06b10ead97b2e264bc3be5ead10e67b2e3f0919679897bec67b2e1e48e133523e45a2e55caf5b897c24fb15e8b5692f17e57cac524ad8bc7de60bb3d1f64bd168d1167da574d1f643d2f45ab59715))
(br 139
(k 7 11 0x214f312a34d561acb157c1c81a3e4bdf62748d83a8c274ee226af9592328cfb4d852a8c51a4d5a28cad41e762acd328e3e147072a628d1a9b11aad81c9447e5e15efb8d84ea3e9b929e652497a4d1f24a2051a97abd5a0ad2353651c7c5b502af83c542dca39c913798f3136b71255799e234b18fa8e0626c9d91fa5a8c4d9566992f51a560f2d)
(k 7 13 0x24b0119651c3c4f59632cb777c242c4a34b59692c0c2dca332df616acb9587da12a312f8aab47da12cb10a8f946109479969b28d9e28c8f55c95521566596a23eab92c3c2de5a92c05de49447d2d4955e24aaf67b2c4b6127da4aa309528e4ab781c8c5a8b511e5fac6124250712f84cac979631523e13b258388549492cbe133554884a8cbf0bf2c66684cb44a94b5189129a695fc9606f3)))
(br 138
(br 86
(br 139
(k 7 12 0x839f20feb30fea313ed39d89f43c92be6928512f83a561a75511e95d25624ac95a775520f4928e9dc94ff110a5234fe558d34f89d1fd360fe4d13a52e1227caca967f69a15471f13e34d1234cf31e7210c6525254fa8cfeaf1494961e0a9519a72f1470f2f95f04a91eaa9888d14a4a946f992dec519ccfe0fe46a8c84aa51e5784be3e98c2457c1c9dbed3e93)
(k 7 14 0x4edf72114a49c55ccd3b4bd8e16247cafa3a4c22cc6599262c5a69da7c22d272f95849c948b276fb90c4427caf7d8b52a49f959253ed8f2316222cb50afa3a5f099592522e421624ed334ad7f110feaf63bcc9196e798af4993a48c4bde72b12657997131263192f439571f84829527271269795f79cac5799643c43d972f49c4d1613b92a4c499464f53e5fa1f110939babc4f95e87b2df6f9))
(br 90
(k 6 11 0x1e627a8508933e7b114a89f5c8f3196839e68580cd48390779b1c4f87344e5e444cb9189567859ae46793a9579cac16e9d4a9722bc8516e46c451317)
(k 7 13 0x8bbcd07117111074284593f2b41e220958bc1e5a22e67cacf322f0746ae4838c779c042a60e5f89f67a0218e4f9c4b92568ba544d8f35fbe65a12b0712a5ccad1b251e66592a32c12a80c756e659e72145891c052f49507236424fb65a0f354f820efb58a544f89579ae6562149516e47d2b79ae45b97e22c9f4ac5bafd73257c88510ab729242a4a9520e41e4a16e9542ae62e9d)))
(br 90
(br 142
(k 7 11 0x10311f8b9de18251c7ccb4a8ad13e24b295ba56069d156304b713e3bd6e3bd571116ecb4aac45189f27aa93e9120ef9ec444fe7b0f1961ed6e2764b034ab3c5b89f598ab24e8f88f9ae4a97a7e6a4bd8e46c4ccbc1de7657adc27ab735962cb7792513692a7c4d8b128d1344ade064952f0b128d964f4779faa43b93f55d1b42848e7a8f2649ea5cb165bbc4a88951c0d9f01)
(k 7 11 0x13d07726d0746a7a6b23e9f98e2968d81bcc404b74f89b2de06405de23f037987740d1f8ba748190940e4688a2e2a5173be5e2069d4a87787d54cbca3256c221e84cbc9595888a7c8787d888cb84aa488bbe7acf))
(br 86
(br 146
(k 7 10 0x3e51711735abc9d9e68b9179892f848a8c5e3aa91097ca06226a5d462ea32228bb4c4250379877c243bcbf5b9134fc0e3a2dc5ba3c9f3bdf23bd031de21e072314181bcc55a063be26f92464fc5e3e9d)
(k 7 12 0x1031173be12226b781d549da2e55a54215038b89332c3bc9f7c8c73bc77a7e66857d917065ccddf09146639de32d3e1a6b72ad2a3e493a7cef49a66fbaa8424fb499b47da548485b93ef91a6ef7da167ab11553e849c0d322ad55848a515549cbe2f1f))
(k 7 10 0x11328cbf2265197e7122e950ef87a0729055aa6265197e9d1035f8a3256c14ab3c136c73bc91aa532116a91f72110a57bbe3609b4fccc81bed8209f1329333d532f26aa315632a5427ccf9a8cf81afe4b01)))))
(br 124
(br 98
(br 138
(br 155
(br 86
(k 6 9 0x28e97a2ea0a847109d499174ec31952cb3f89d6787b28c44d029357bec25e9332cca5590251d172774349449cbe424ed0b2431711e5faac44d0e49cbd428b)
(k 7 11 0x4ac91afc69cec33d161962e27b09156fb0a940ca132c5e72484478c6a119f19142bf92a8cab9174248b49942536061174d11345d5c3992689af42fe9b034e849cac559034d82f8d71749a045592b49936bd1424991e1e4854d98c479362f5128b57adc91a8e11f234bd0e4bcb7a69253ec5ca2e7609e47a8c47aa406b9e98d1eaf8b884a8caf2128eaa59e19ea926d7acb))
(br 92
(k 6 10 0x45c518af25657af65e4652ba6adc294da4688d2f4e222f3d06358a34bd428fb22c95c5c459f64ae2e6da6b2c2151e0e26d095a2dee58a155e45d095188ca3ea34ebcc468b723c9528d3b25)
(k 7 9 0x22e44d16ad103a1a324ce02b72828ca264cc8ca2e02f311f4d97e21c7b1371740c4d97e8b2e847a2d0339c948b9274cd6e3ec89a2d5a22647c9c8bc7de62741c57ebd13a45ab64a272b71199389ca7b178fbcc8fc96faab)))
(br 132
(br 146
(k 7 12 0x28c4d94633d962f57ea92468599e98854b3d428f00ba859ea855e51ae448cadaba3eab27ea3a3e8186b5e88fa065ea6c5eafe622f4a33092f51ca38bd0f641946cf0f6f32e85faf4ab25ef339d2c5682eaf536958819cd7f3710e559e61fc735fc8d429d)
(br 142
(k 6 10 0x33c24d7a8b99ead2dc2dd7a678cf24c67a8ccacb0c64e49ea6695b2e2e0b15850b2b67a3c1dea15ba74879de8f88fa8e72ab)
(k 7 11 0x47c2ae3f174bc47e5e2c5de10aa32ae55d428f27428672ab89ab45caa690a2e1573989adc274af14b98a1626f3033d26a904f8b99ea3328978cfa9c4c0daa15786f24c5d54c5d1e25ca122e979b4a9a5e11e45a849328e2e855cb2c18c8733cab56857c4de61e667aa49199eb11464b8b142ae4439e667ab59735)))
(br 144
(br 146
(k 5 8 0x9332c1f55a45d96af10345d5b3715aab14251ae46790e4995644d033d9132f5035b91f33d469d)
(k 7 11 0x2bd371de50626ab12e21c7b4e8bd47c504fb9da3e9d55d0c4753a9bcbc4dcb987a0644e8223eab13a55c762e207370af55ce449cbdf6a30da4e889a76ca5e89c9f442ae55e40c8522e20289a1556af103226bd9985ed0d2f7d91317b2f8ba763ab70fb9788b34c9eabe2e3ec850cf7dab45291345e733d2662bdf62162f1d9b8679b4898858bcf572cb))
(br 84
(k 7 10 0x2731726e2a71398ab4116cf8c9514e62ecb085a268b25e67bed5a2164dd018cd75e621e933cc7d9133eb3d97351567d95111e47d57398b8cf2a226f173ee7293568aec5c2bc8f8bd4c8b8cf15f179ccdd971d051cfe2e23cbf858a311ebf80844d968122e8f1369eaae7325)
(k 7 9 0x27a45e3aaf23ab72267dab487a162be2e8f05797a9b22ead9282f55e69c5e3b370d38b9139a8bd2b64a13d2b54298c4c1954669c5e3aab0af24c877d91d8b9174648b92f80881a6c756e23f174d5e60abc3ce681a055a9d)))))
(br 94
(br 146
(br 78
(k 6 10 0x5c9063bb1cab2bc508d64aa6c40d3f4d88597506bf27e1951d5f89fa268710e558e6bf5089fa267b1ac45afd722124ce434b24327137030d7154aadc50852a6cd62dc4f9275bd1c20c7384bbd2ac1)
(br 103
(k 6 10 0x734d87356b041e67f215364985d32d162b490a6cbf39aa4af0578d72b15e2bd5d5bcf44fafd22b9)
(k 7 12 0x152ab09b60b1c5f9561e6bf2b58e256d30d69595a5f9fd73151365796ea5a7a5f9210f6bf6389f1ec2fd22b75c83eb1cb925513079a5855c7e4289d9456c543bd56215733d4989b2bcbf17e2455eb915a485361367b5fb1c5495e425de26ef32b57eab3ac2c5293d18e9b17231d37154850a45465c844191a5bafd5219439a6c26e46778a527c85a5e9b35b1d8301)))
(br 138
(k 7 12 0xa132cad10a5252a534a6cf5422249b2fe0226614b3d45c05e69d23e29602254894056e2668bc7c5fc05e64255aab0bf2665fbce0222cfb5255ac725e53435a167a10a9525e6b958fb44c9d5f89f09595adc46a5cd36591f09799e8b24899c050b3d19e34cb72ccde4252e57cac84afde64f4bf2131f22e84cac5fbee2209742c24fb2221b53d9091338a2d5ab9)
(br 142
(k 6 8 0x33c67b2c4595e10aa980adc25602c11ee4050a5696eab15a609ee2141ad4a4db0602c70545f7014a89b28434d3e10b3d1dd6e4da55829d)
(k 7 13 0x216a121233d82ad02dd12569e4bf22e84a56163bdeeab131428c15089bcc44c62e4c612b7212c14aa749884bcbf3bceb0b3dd5ac712142a1224481a744be16855b89710acf212f7658f74ad310f733d0b3d88ae44e887c84f725e7ba7b410b790a3e31e23334289d31d8301))))
(br 138
(br 86
(br 69
(k 7 10 0x44489a2489a4c23e4a40c8110e2fa86269d0939796e55a2e1eeaf799412a20c68190c649993b50e42fb06390c4edeb917e0b9a19e72f3de3250df60c64ea8497abe26c70505272f3dc6595e2bd271338884a14931135ba5eaf4090324a97a4c45e4a24e5eaf0939da2ecb908ab10e7f1569d21e97a4d4337)
(br 125
(k 6 11 0x2862071792a742aa1250d254e95eb912647849a06b714221c8498e0640d1749a8c54b2cfe1269d678b722e93126cf57cdc3384fd1e12207254e95ec7)
(k 7 12 0x49492a562363eb922692b1c31c9397a160fe6325e938b9561cc932a449946812266367cdc5253a63a5632cb198e5495f391272f9b82be56b9065ac4a0a867a24ccf0a6a1cfe4999ea11434292665ac6ab378489333caf15e5c612a91422673740a74478873f87b4eb1e4a53)))
(br 78
(br 146
(k 6 9 0x8f0b72bd1e40d3610331de64d5fc04207015b85b5fa5433d5621c67a048ba56955b89b232a3578f344c8f5fa8422eb73588b4649f518a32dc57a3d7eb9)
(k 7 12 0x855ca2d1710e2e59e8b8952844399f032021cc81a5681509124f5494a97285a187d8cb0127a8c9174255226f0345d2b40a8411737a48fb80a5495a2e4ad174a9174f89321516b9a6adc45d1f10995a2e45cf57217289b1c5cccc899728b8c893b1d331191733d93a2697a2e02f3))
(k 6 10 0x8babe4a8f27627b394962ecb13345de64043ee1e8fa2f3d8892d92aac3ee0226c2bd1ebf9281c6671917f2579b1c28e4a2328d1116988d45cf50a09f9da2ecb22e23d16f313e45a569ec44dab9)))
(br 86
(br 146
(br 78
(k 7 10 0x4397ea11432d19e48e3e81a622bc3bd0f3350c2414c8bbed9e2172d226799471f2b8a32a48fc0d5e09367c4d3b47c8f93e67c0c24d9f2b99c84498fb4f89345d2327e3e27cbf8587da54bf24e81a8d9ec1)
(k 7 10 0xa98ba13372ac4f62e424a979854983173ccab4987910a57c848195f0926e63aa42fe6e63b04eb0b1092e45593784a8d0a2134b15efb15784a3c9f9215791f102cb84cdd520fb4b15efb0a31f6965f9657da3c595366595e45c814994624ccb39cdd82cf))
(k 7 12 0x4ea7c3ea4c13a9f5889d49bec0f227d82fb0c125c859b98f095898c24e6631c478c74fb0440d3e49a75f73b113999f6042d563e77ac6122664263f434eaac498954e90913a9518ea508f5196e584c74f8651832b499568558c5c2ae262a43066e55a145493a60a562e2a447b048992639a069d7d888cd455860cf4b19bd5612cf))
(k 6 11 0xa332cc10574cb8cac501548809ef3b60a3c459f69290160b1c15260a3cc7589253053b1724a40499bde22ab)))))
(br 94
(br 138
(br 121
(k 6 10 0xbf25e8b17f031ee57a3e2cd7eab13a2151f4bccf4b8f757857a34b75fae45a8af33d171b0fe5789aa4e5e2746125f332d51251c3dcd441aa57ec7)
(k 7 11 0x19e2fe774913b8d98e216122ac715ac1c4fa5e67b2c978d3838d68997e2fd5644e6e44cbf8dadc2fd8e4f8952e45a89f42a24212734eafc9b5b84b93eb965c8c9788b5f87b97e2bcb522cf6a50897b97f1d5585fa1572246f7133a389f1ee46bf4bd8f11))
(br 142
(br 95
(k 7 9 0x8d844a2d8e16f33236fb90a1425d325b91b42c248492742e3605541a7d3248d270ca449370318a4250a40e4a735ba74213070e627ccf45c6d0a48c41c20c95066386b8da7d3210a40e4a7309d207652067332a2d6ea9)
(br 74
(k 7 11 0x992dc27c6f3bd562ad8e46d333ee4220eab2de12851de4953e24a42c260e22cfb42434cde7da4b271163ec8b26cdf035ba746789f2ac2ad12679ee222cc978de9b27ccf4c8428e2ab27e0e1accf0c669c9c6787b4ec0d6eb510b59867c0d6e33c9f24e7f8d8b31233ed3f4bd369f3983f90337adc8186f428e69f4e83f8de931123f86f428fb39a7d8ec1)
(br 123
(k 7 12 0x9b98f2314c4f9cc77952932cc5a98a5986514c890ef579acb342c6c55855a155227cb331c4b912ab5ac44498c515685a08b35a84bea68584c1c21442a52a92752667b2c5993718e8513a63a95262253ec1)
(br 53
(k 7 11 0x9f95154ca4bbd3f8dad47da6646d234ccb59fb041965bc953a2dd6a54c8d98c8dcfd0b0909d65a3631c6596e9d16e83ad65a2dcfb15e5b91b31d3f3360c4c194c55b933659552aa91d853d19f374fe3683c8492854d4c5b893549234dc85f604baa5969313a12e9d236a965873136a960a7c608735a8ef54d0a54ade662d4c52462dea6850a9152b7a9ca491cfe132f)
(k 5 8 0x4fa644bb2cb71965bad4a91965b9f72113e27c8b5288b27d6ac1)))))
(br 146
(br 95
(k 7 10 0x8d2644cb1c14a712e58e3ce4218af342e1285206264b7918770c53088d81a0c4dd3f81a6c4de067379a743ccd23cc1cde72110b48d3248d6e4fde75d9889d2154a2070b07f20d325bc8c9fa969bbce12a9)
(br 144
(k 6 10 0x43c60d2c136b741d3a41ca3aca5d20e6b42d548d8a5a14c135a944284d96f7715f0b4bd3a0ee8b23e9fa6e1fccf4de8e85a5e9b0fa839374d9ad52f3)
(br 74
(k 6 9 0xf342c4f972c713e859e7092168396e27f0979a743ceb23e879a6cb727e12206b74e89f67ad4398c7888818e69f10a3993a3f87367a6e4641c39a6c2534b4dcc452d363bc9f4a67b0918e4fa9616c1)
(br 67
(k 6 11 0x9b0c281a84a5212a92d410a54d4e1e31e5f1113a6384eaac3f88494a654ea7ec230452ad49d16ea99e852b042ba81d64a530ad4184cba5a069d0ab274c79689d31d8284a14638c19e8c797aa53723)
(k 7 11 0x4dcfc4ecb4246a95b93e3bc5864679cfd370918226d074e84eb04a8ad42953f4ecb5093084f936b5274e64fc9fb046390b5c90b3bd4b2d1234dc250a5a55120f3f2a62c3239fc255213eb52742958227ca55a93f4e98427484a6e7e3054a8505793e5bcfcfa32c855290b84aa67a6b)))))
(br 150
(br 90
(k 7 10 0x65c8c156898888933e4626e94c2c77c6cd73d13e33d2e4e87331c9d4d8971cd0e42c8518e972127335cbc12e8963897216895584bd3e609e68316e85a253b1302adde93a951212f1b31c27e2279aacfaf711b3cce63cd8e1df0b44881adcc13cd3a1cd9e95)
(br 132
(k 6 8 0x1613996e13a8513e4a5369560c2c5793a6389d5b862a759631c9d26c4da5583230af2fd3f558a12558ef3)
(br 96
(k 6 9 0x4289b52cbc4294b1307f8d87f6390b46ce6950ea27a6b21d0a2168b18e5b96642cb74d9f52b5d26a25e9b27463a46af11243a7d0a13a81adc9f4a92332c63a7d4b33)
(br 78
(k 6 9 0x4d4c52940d70b8d9964bcef2fc2fd0b235b92131c1857f034fde73312f2fd6e4fd2f79a2c5c81ae262172f5fae66a3cd0b52879b2c48cd6b72fd8a99)
(k 7 12 0x264658ab79ccc216b31a69f09724297a6cd65fabca58d91b0952fe3683c2c224bf459131a677bdcfb113cd562acb716f3305f9ed5e5ba6424c3da5c924bc9519ef72fd162fd33112265f8af2fe661743dafd330b5c8799f44bd11b3a643dd2f26685afe2215e8979a2d8e85)))))
(br 154
(br 96
(k 6 8 0x89a46af2463ce429b0af91832abc87a6d9e2ae6b0ae5999e9585ca416a87c8c77a1f0b4d83b9124ccb5b0c8d3e9d25e4f8933e899a7d1248488a472f4d8b522291a7d2ac7)
(k 7 13 0x11342ccb2262657ef30bfb58773dc919ac9b0831ae46bf9786b2fde6274f76584cafcf332ebaa907b4a87b7b9236591f7989f26d0b0a563c44cb0974491f44cd6f3a8ad48382753f23658570af4c9ec4cc2c4d8bf85ccde72117e8989bafc9ba6e468384d93f236593f42c5c8b9a5cbc97cdc2fe6f2312e5494b0d64aa5c921166f2bc9715e4e9524bafd3219e6b254bf42c4de709))
(k 0 0 0x0))))))
(br 98
(br 119
(k 6 10 0x484548b5469234ec942964685cb411e33d2eb5212a997855c6ccb7b8d390c7410a2428557c6c5a8cf24d52cb045a7642b78e994242ab928548a9909ef1d6582467b2de4bec31d4ec856e77)
(br 129
(k 7 11 0x21296b2c54c944260e08b54b2d9e13296a122556b2915e9f84da56be4fd334ed7e9d5bc7447c9533d4612594abc51b3d960fb4ed344a8952757f255bc8c4b45fc956f0b0b542546275095f90913a26d6a7b9285a8e64e9ee5a4d53b4cc57ae62af3)
(br 84
(k 7 11 0x25e7d27410a9b1364ed9e8f3e8bf2ad3b230af3e93af3485151097988f4bd0711f55845bdd5ef31e63dcb167b2cfa13b85a3c2fe169932c7b88f9dd7e2bccb97a16f34ecd46795642532254a3212bf9284ed1fa8a12ab838931eeb0b3d964bd071132fe36494992d50983aac9292f1944cafe36cf9f855c6c7da8c3b8fb41d2699084cbd261951b67b2e431d)
(k 6 8 0x2ae3b072dc2acf648d1d4556e9d23a25f1d7d891cb4236bf3dc7532a320ed30f697897cb44ec96160ab4295f1b32c4c8bf4eade3a8b))))
(br 90
(br 142
(br 103
(k 7 10 0x2568689c44c128c8c927b0a3c4451e0ca855187bd4d962aca32dc32a228ca3c559de7ea9096adc9d92b2525a91c451e4455616cab92a29912276ab04acf4e69f32a16362127b8c75309e9951e4f52f1b65bbc518ee448a5a8ccb03)
(br 85
(k 6 10 0x3e87d58c444e88558c1c23e2241c6988317c8f9fc4562a911b4f91f44acc2144dabe362543da262247cafd253f54e0ec702992354d1ef708f93ac6225b89527642ac45751232bde36ef)
(k 7 12 0x293294ec9915e4447ba658f2318e2bac757a062ccaf9d8b331c3ba3cef226af4cc2c136b11ad1e274c76084dc0c858388f1dc650ee579ac34cee9d4c83ecefb0a0e16f7b9df61359628f0ef359631b13292877608d31069977a069d9da7c478ee11e851dcd612a518af58ca4899475195f4aa76062c481a54298c681cec4aa65deb7)))
(br 150
(br 129
(k 5 8 0xc7129a399ea319e2249b41e8e7b0c788a17672321decb9192585851abccf79d2c4459f13)
(k 7 11 0x13ac1173070d354cfa1a6f712f13558899ad73110b94f90f27d5615c4fe82ab7989497244d574112ad385acc4f87b978770e63d9568911b44b4c97a6e4613683a7caf47c4b8974ccbe1623c93cfc8c90b2f0b18aabde6c719692a5e8d8b732d1ba091b69835a7c8db3c2adef410ab7bb4e2227667873282853ccf44b8a4d5d414c89f25d9f2f08367a5616ef))
(k 7 12 0x529365493e8706b9a8f333d532f136950ef2cc5baa50e2cd03519090f3598f354cfcaea12ef1365193f03358ef1dc81c659e8d10f28d664249f678a918257a7c27d9e79c24d62ba54c467e1ad3b32c9dc2c52c444250a888a965b3ddf3d27649e3e2bb0b25f1f6391f32c4fd74308e70b7789f13e46a8c5186131c953da6cb7212f342e069d2066384688d97acc57b1c6393b03798892e48d17259cf62315)))
(br 138
(k 7 10 0x458889e68eaad53351727da4b2140c1ed2da3a5e236fb496461171109b7dd342249b2fd0aab8e845cb52579b1c27d2f2de9a2369f40e7641c45add5627c17f3792c0c3ed0a92b1e462a490a2c4d53b16e578731757f33b7c0c3f91e2e4a9978b15787f5fb1de69d)
(br 96
(k 6 10 0x1277dc8490aaea91f692c0d1b0d68d86b46c2769f48e6633d2392cfd528f0a326cbf8193e9d13e27d363dca6aaf334952654d4348d033ec4ac94f6c7)
(k 7 12 0x33cb309318d1e42932c73bc83a4b0309f24c7e18e9f18f233180eebf2bcaf0b19631dee934c99e11e839473526648e4b3f1ef4155aa44eaae24681b1cf63bc42b1d039988f2069d20e3c90a4cb1c14285639deaba0cb44c9960a957a6457952cb328f610b1b15e54b2df721)))))))))))
(br 120
(br 103
(br 98
(br 124
(br 126
(k 7 11 0xee2a52657c6414e51c350a3bc55d5329a33252b677a7ea749c9c548ab2bca31529b2fe4a0ca9ed1d4f1f14e928a928ca6a9c5493b3f8c8a92bca310224265a3a9e3f0310353840a0d5e26caf40d6e20d3355983137151724bd526520aa749919224b71194dcca930899daad4717)
(br 134
(k 6 9 0x8fa2e92a8c8789ca8e2e28c939393d99adc578e62bca7418a72dcb1998a711f84cf48bc152624c93a3e6951b0499a1e958934cc84a8e3ecb10954957538a3c255e49495a9e3ef3)
(br 146
(k 7 13 0x9fc0c81b2c12ba5c552af303d115459b4d29885fcbe12a3051e128292aa728c414bf3796e28d0549a84da12aaf29ca33e8b726c82abc4267a4da32a346b044fc8bb049797e24c8f28ccb9ec24da28c819cccb3e903093a5bcc81a12cb28c425e651afcbaa916e518bf8188fc245197f03b29490a384c7c2057f033983d902af09b1ed42b714b2fde6a90ee57877478775bae4ba9d)
(k 7 12 0x1834753c7c534c1539f71916e304cb262b75389332cb77dc3c948939792f04ea0c43a8e8e1b47749b0425ca3b5ab20baa949b2e3f09025d9651a9e3e304cb3ee3229cc11461636b538af7db2e1e32e133514e256a787855d2665cae124c50327227662a33062f0522e0ef9ec7e1250d571f6af5b9270bb2b14f1f7988d2e4a311a8f9f695abc368fa2667da126d2125d49aa59715))))
(br 130
(br 139
(k 6 9 0x125093a486926e4afd13a4881e69a52d4d97a4d1a58adc29d06434f556d3629c97cad26c121a778ca2bca14d89796234d250d4c512212a4cbdeaa3)
(br 119
(k 6 9 0x60cac3f4c193a561427ab0646a718265a2a1129cadc28e064e5eac12726093acb91ad49c8478a72334a7a95c945ba5709)
(br 129
(k 6 12 0x14765cac32a1a2dc24f4d4e502cb246c17a84e916cb30656a709cc364e29b3d1833116e2248f6093d4a596f5918f328e94b2e56b525698c2487a4e2bc91adc5bc3cee2ef29958529a57f25)
(k 7 10 0x3cc305e6a71e62368798d96b516a1268d578b229c53a74b52bcd22bc935cc9497897bd61e958a332cfd5387ece495ae64b211474fc79cde363ce561967ac9c65c6c162a99e59723182659e72b538cb4fc4e59679cac11640d4cb165c9c18d5e2c446ae46965c6d6a05fd25026914749ae64b0d))))
(br 88
(br 139
(k 5 6 0x9557adc4b50d3d536c1232549de7a93915e7ad361aa3)
(br 121
(k 5 8 0x143a6a9e3284a5b0309ba7b235389fc8e122a491a569ba9c4fd1e4aad6b24dc57cac54ad69b0d)
(k 7 10 0x549df010cb9aa7b031963d5830d18265860cd6028a840bd46588523e375986ad4658b732c3d54e3d536c186ccc5b8a6c35822bc81a9d96fb1965184fd378dc342bd8226c8f65cd5530925621e849099eb04202c19a90fa68fb4267acb54865bec9e9eb097793d1ea25451a9e7ab71393e9ea9685a97490ce67a2d4912a69acb28695a32a6a5a254a79eb060729)))
(br 148
(br 70
(k 6 10 0x24d830f09792a935b849a55823d547172021ea9eadc4491f9e9eaa384bbc968c14b5254a898a241b69b1923ea1bd54614ef313a4596a2555ecb2dc5355e4eb0414e6d22d3a7aa8e7b03)
(br 82
(k 6 10 0xbf0f590a96fd0f58ba4aa30ef40d6e1074b2fd03608ef2368bd4ca1a3f037e87ac5d465716e798ef45dfa4952d3f52a13752dfb175192b40d7e6924a1defd12b92c3d161de48bf5f60ca41bf62f2f)
(k 7 11 0x1e69a8bf928c132c81bcc81afd2f3ed74819e660a2a32dea4ac874bc20e06bf92a74a5a421e6a13d45b9e7035f90f454f597d34152c1256cb8784bad4609b4659829d0de5a94e4598265d4e073d1f68ca3e25efb90849aa4ab1eaa77793d14f1f15e5b94f218194b0654993655d4c498af41cbe2efd)))
(k 7 12 0x15247917608b529d967995c7b0f345d5e405532f081ad51e2bd9612aaf798af60884c0cef08ba2e3240e12c12124e62e89518a74bc45ccb116f357a55728d24a9790d5b90d12554a1a9b608a95189526e9ca8c4656e464b7908791954627260cb451c345190d34bf6b3530acb052a29b19565468d1154e5fa26c831fa93152a3a6a6b2f8b8fd08d8cc0c29eb246c35e6a5)))))
(br 90
(br 134
(br 130
(k 7 12 0x12b2568d1467b0ee95a7cb10cb256f54096227c7b0b732e468dac692592563d4cba88cb18258ce64e14ec11eaa324693b2dde690f61f475256714f87b2229f9391132dde0cb3ce8f2b1824ad2379837cad973d46ae40e641a9c8f28e4e9587a88b306072745d2b9c8af0c65bd26364ad037989ac6d234ac9cc9e2289)
(br 88
(br 136
(k 6 11 0x13b09f60ccd270f73f149449391eb490f5a4a264e4cc28c8f3e9134932e3263065225024aadc29c870e68f9f83ed3439a1c6596e36a908393842932832468f9f89ea8e36ef)
(k 7 12 0x4a98c4266a0fb35b0b2c214fa52a1212a8511ecbacc6c2a4ef4294e478519064798c51bbd820e68f5b8a71de8304377a3d974d14e4794623d6e1ccb72762e76344a8e724ecaf8dc5c4784fc65821467d254899c88303ec25528f2c29ca55960a6519794244ad66ae852bc318ef18d1ecb8dc7427b235ba3226f1b0cb54c8d2b19719a6852a6f1927ea92de3af3))
(br 142
(k 7 13 0x79a241a5115b87523596a91123cccb06344adcd211132ea36740422d6e894ca5434877a0c7aa55321d480d851908532e3688cf5524e40d24f4a9168f91722eb73b2728da23471e62dca59c94788d9c48cb734a233d44a8c29434add114484464e8320651add324945b9e65b4dd52bf)
(k 7 12 0x13ef30870834ca8e4628cbf79d3446857a7d4623c47b04438994ac6c2652a2551acb2029e93d4648946884a14af4fa8e4617e811468d17e29454a04998fa7de73514e4ad2e5446596f3d4a92b117335f89524ea324ebf2573d3d91f0e3511593d6a29508ccecca7aa8c525591d63e3cea20ea8b24e8ca0e66bf028e36ef035a3c7b28ccb19408a3548755ccf53f11))))
(br 129
(br 142
(br 74
(k 6 10 0xc12dd1294cc44ca53010af2dd337905bcc4bf1e692cae5211699234b74483b95e99809c45199627327608a391f0963dd0eb2997e8a31128b162349ed6ef50fdac9273f44f4d258ade529d)
(br 84
(k 5 8 0xa717e4650158a3c4951e5b9e655d4b6589ea4b4b51c2423cb75f9468b)
(k 7 12 0x5f9192de7aa12aa9ea248c91a778ef404265fa46bd6b208b1ee86f54944ecf56e5925650dea2969ca87190d222d32f5116895184fd3f193d5622743cd073f2865ba2d7f5d1124f525404f5938bf13a65ac484a8e320f6a114e895b93b12992a329d0bf478bf799253d5195bcfc92a027a89fafcb18cb06ba6d09d3e8bf4c89d4056223f1904e9172540532bf38880a629ea8c40532bf2c51335)))
(br 130
(k 7 11 0x5196e65cf432e7b2727a4f64e94bd449e7a55c7b24ecb2dd3a246b9102f510f6587b5ba251a7ecc423484a0432ca377a4e697a9720d27a97f3f94846c3c7e847ae51a3f53e3dcfd279ec94235e611eb127a43e528d6584f61f35092ca61e8d49cf72b)
(k 7 12 0x264f311e3d99679cd43b93f8cca44ae5288a54889354a632a321254855cb66b5c8a9b2ca3212f3408519949554c3e8b24aa36522e49f88cf447e6a47c22d6e699493f29a9e9a49ea4e9f88afc28d3da68a6c65628b89928c93b2c52e4a1465fa069a9e8954694353562b794bd42fe6a8c8a32fc5fcfc40844d94d2204f652d3d46c7e522729aa52a38b8fb4f4304bf938a4afd3d99c6622fd)))
(br 119
(br 130
(k 6 8 0x1973d27a88a249cbd498a9252512425eb170c665cac5b89ca8d4227f49494429633d8889e99d2716f3f0a333a7e29c9f60ce5ea14613e728ad8c0d2f527a8951b04938b98aa759723)
(br 136
(k 7 12 0x26a95c544a939518951f44f9748c912a52665e58bd48a8f55189f8819388195bd5634d24a8c88aa2c2652a58cfdeb1d08fbd52a4e47ac9d465251912e50d4941bd65efd07aa5454a1c7aac68627244d0c7a92a44d8c4fcbd061eac10a93ec251b5187d224952729fbd6473d)
(k 7 13 0x197150f5588cb9ac044262a7a88c9eb4d12a51cd5fb1715229491aa491a6447c84b2e32809ea2768f20284b2d5220d425d978f532c7e9a4224f57e88380a652a2027aa0c4050b1b2dc20c6347b2d6222c9bc6c46d967abf432ca18dc25471d)))
(br 139
(br 81
(k 6 10 0x1314948908fc263a20454494a066eaf4442a481a5c7dfb19053a056e2631d4164a2b241c3ca6c2484c565e4ee22069a8a2b3b22b3727c94a229522a4569a2932f888a8cdd4b94a05faf5)
(k 7 10 0x284f5458d6632227a9cc9aa3213f197e8889329f7aa0c4692b94a2a888fb8e888d243992f41c7c3bc95fa2dcac92f2dca4a3e52fd097d25fb117aa548c829a818cb044648ca069b112ddeab1091a49722dc8998a562ddeb05))
(br 84
(br 126
(k 6 8 0x4548aa232708997925518a322d7e4467b1b17e494bf7993b8c8f38f844a548fafe3a2fcfb12a8fcf49793d99c66233f)
(k 7 11 0x10f0cb28e1e4fe0232e12425e73502fe3f3f808b732c65a8e1e17f3f4ae132917e87887a472f2fe7e24e95afe9a10b3f1170f08799947099ec44428b91733d8888d14e47ac59611f1132c84bce571511b24b094288c9c6222c47112e87c6c4789bac513092329e92a43d468b6583cd171111e798b165c265622c2de7a8c91f284bf92c248c879afc9592c44928bf8d94348e5e10abf79c067f1d))
(k 7 12 0x11b43c9a8892e67a0f338a663b110a495f1b2bb1130449d1e57b2cc64d492c9c22d968d79c1491884c7505444c623311415e606382c6cabc8c7e8a4c960a18323809011c6128510517238c264a0e323808f395880a8cf38cabc4be462bd464648eafde6264b97ec7c10938a664a4ccf38c96317e9eccc5fa7af35cc466a9f))))))
(br 96
(br 122
(br 139
(k 7 11 0x2334d4741f4fd4096e0ef2e89e8352cbc7e92f9a8991fb598e92f88a542847ea0e76476961d48112a99132a50eaa12783692b1d5392d11952d341fa47a049997cd49dc44caa316e29449a9cb71099b8899aa8eb61e489a8c1486885136519f69a44426e22106a786d2420c9d97cd4518a4a327d4dd350223ca326c5390d88877a765e834f92ab1)
(br 130
(k 5 9 0x4e52b14b251de12a254a586c9cef3c82c61b272732344a9c2de062ca9d4addf09)
(br 136
(k 6 8 0x1331f1263ecc629d4a137230fb3ca4c9989b7d98d2b2b0bf2c6664f533918a527c5fa647ea32a78f8a3266bf266b193c344f53949d464f4a32c458c9d2f4184dc949fa9e46ef)
(k 7 10 0xa329c53a129f21a4048693b6527d2f9aa6424aef8088308392a8e0686a948089f3be325344ea7e1251d271099ad5c26cef3e8a72650942d361ab12029585f96333232264a52c61e9cbee1a14a790a52664aa31594e8835289f20d014cafc7d94eb1079ac8acbf4b74ca56071d))))
(br 130
(br 139
(k 5 8 0x1367c881a75732509f4d4814e8a74acc429495a8a5a162a588c349193551d272b)
(k 7 10 0x10305c94b3786c6c43495579294354a435115ccac2e5012725cc354a3bcb94f53120665c353a1fa8ea1a792628ea24f94aa9c2851a24f0d40d4a27450a345093a52bbc77891a351d81a56520ee9d13a46c0c46865cd53a9f21a7e86f468659453a955c8428952e526595432740df3250f940e4a2844fae656256a177892cd4f925692c0c81bbd3b09))
(br 126
(br 82
(k 6 8 0x1358ba22b949428dde153258fa3b010a4c0c3bbbc3e8caa92e836a0ca693b4ce3a7122e889953f190a38b88fa4e99c457f0d)
(k 7 11 0x20c8b99449652435f2870f9929353e4caa325224b038e881c95f2bf2028c8b94050d45e6a2a51d206f91527ca1c3bd1740e524663a52c7d195f2a392a3413e5f9d63e8d86529c46ae62e3bc46c0c32ddf1b45e521dc53cf4bf17e93c348689b92c5df21f6bf10647d7e87889030f94d9035fc9481c063a95))
(br 134
(br 82
(k 6 8 0x9f94999a3e9b0ef3e94e41c64ab89b8ea22475e646491a6c9da229a9954626a7d12d4dd244dce4419032bd4e10e47cccfb1958d9c20cfa4a88fa8d0313641cce2212a41ccde6bf)
(k 7 11 0x81065848faf924a3e4caa3051906998e88fa4f257cafc48c84d34f90a93e4fa40ccb84cd4cab10a927ab91179c91744a0448cf3b39335fa648bac66a2a4b117e2fe6e998e85bafc2c5061627d5fa1e221dc8b9374fe3e99a6c2c4c643cfb499e72b10249dde4754e7dcf43bafdf295))
(k 5 8 0x2570304da54bf878bf81c944f95218ca9284519c6071917e9a85fc960701)))))
(br 130
(br 78
(k 7 11 0x32cf3959c44f8fd46cf340d16a725646cf39a96e126cb77c241f25265e935b9497ec5c798bf47996a19fa40c8bbe56e2dd4940d0d0937e9035bd944987b1956ecb2fd1612b49c9c3d996fd0de195263dadd2a2068f32c5fa067992b19597271065fbf53f25)
(k 7 11 0x1de40d177ca9c45a943f8cb7796e7e88089f2be7b3505597543270f957adc3b97e9ebf64a23c92a6efd1f258ade2e95236454cb9589f24e95a368b538f9057cd5e72b3be12262b73f62e40cf927c8ba067e996bb256436021969f40cf99eabe4a8d))
(br 126
(br 124
(k 6 9 0x25c9f29c5592e5391444a32990af4289accd1727a8cc953a5d10392a2a2073d1039ec94418df17429ac8191f40e4abf11f44427c349ec566628f159291f4948f89d92a1a772262e95)
(k 7 12 0x9f24a4fcbc5495e952c297c5c4a9035fa2e992064f90327d3a54824b474fd37b293f212332f4584bd271525f3526e8fa1a8cd662ea507b7d915224bf14f3d3492f2fd3226499a2e4c81ee6a8926697afdf6454a84592f5da244f8fb5fc554b11))
(k 7 10 0x8b8f31f6cb4f92377ac4254bf5b892a54bf79be445d1e48d6e7987d8fb6113ebf2464fcae22a517e9a8f37c820d3ecb16ef3589173cc48e3649596235e73524a4cde6f90b74489795a7a5f85bafd2b1ee43114a91b4951711b2de4240c5dccd7e58c44a8925548834e85b93f2145bcd4b0d))))))
(br 121
(br 98
(br 88
(br 134
(k 7 11 0x9b2ac48d8e8f182639f287246958cb40c4652b3ca368f9b89ea5747257418fa9c27695a4705534d211e5357f1b2824ad23a6abd224fc9f8a72ac9b28e3f1b2568fabeb2b52564ad8e1fca8cfe462064ad267f2fc419234acb6afa3c24498a6a151e24cfe5665a28f414e44d85b49cad2d57889a042a4f2136499fda657947590afa4841abca39cbe63f17)
(k 7 10 0x5dacc2414657cbd2b84be43054e2d4579238fa9e3284c0c5485b21c83d358e29b078b92747d2b1a7332570915e8fc5df3150bf2bd6a24e1215e126a3abe57097c90981894a8e91ad42b6262b66e57e56a715a15b4724e570963c1451e1241e2e3045192b170fe5f92b0981889d0406b49c1d1946c5c09256a851946c258f2d))
(br 82
(br 124
(k 7 11 0x28e3e898af0a38bc7e52089a4c5ca723e97cce32fd053ca62705133979274be262fcaf959178fc5447d4e52e6647c304a38fce49ba7299d262f0d1365692745d1e31c89aa49d13c5b9fe7e22b3b978a38f92f09397d2c9595b3f0a69587956d1d5e0d68acbc2be274727e8ac7d7f25)
(br 151
(k 6 10 0x49c65131019a90763ccc5787ea0e7747c93126af5488b0f6af15e9b9355252b3789ac1da69363c944d63e5251923e57ca48fd65fb17)
(br 70
(k 6 9 0x52e4ac701ae272da6a6b172969a8518d74b92c0c45d2506b15ea73cd36962be270d22651cb9868c743503538a3abc1e55f0d07957b1c94c0e4b05)
(k 7 11 0x272fd11328c958bcb42bd1f8bc342fe4a40d17968951378ba8cbf7eca43b8459fc92a2e8f8994621b255fd3495a6e4352b53851d5f0d40e4b0511363853c7c9994f192965197f25818a70835fccca5a26123492a57f2586d944fd378685cc362631d0315e8fc354e20e27f2382b1c82c0c414bf34947534f25cc364a7b))))
(br 91
(k 7 13 0xfd1122fc954889528c4acf4bf34c0c9fa261de370525a44c790539f9dc46e7a57d3f89a2c0ee57a467227e8b5cc161a2ba5392b3d1374fe4b0581a3491884a84899b850cdd7e0ee9fa2ea117f5722e5f93d2fe32079478df4d52c3ccfcbf92c0d3a4f4bf17f192470d60892c4c23256d2e4b170fea3c8d5ef9)
(k 7 11 0x892548397ec70bf92a9a45dfaa918e3f62e8685fcd4f641cfd20f35226c745c24a9d5fc368281094a560e2bd418990727f1363849a273f0933ca26af47c9f8408e29557a3f3586a3408b89abe8e16a45d1c2e64a939f94748d2714249cfd8f0521a24e26266929471941449c4e4e09351d2492abe2e504772821861b3f12a4e53f8993951c5e3ef9))))
(br 90
(br 88
(k 7 11 0x10aa915e54b2d1720253632c718e11184a546589d4ac0e7a31c9ea662763e4f54e65c0e3226ec727e464994ec0e031d16e2349b27c53c0e7a80c141655e4ca1215ec7448579972323e99aa3114d881a228f32c4cd1f5451b88afd521039bcf488ccc9d89d13ec18e9394cc65cee231f8c89b2bc42a7c44666bf21257b2d6f0d)
(br 83
(k 6 7 0x23d1147c65a2e20b3781adc31c8fc36262be0aa509522313081ae67b0593888c4c4451d9eb063e9f)
(br 78
(k 7 11 0x5985face3e0deb3578a323280a661be3ebf8190310f0d65a6423e34afd6623abf81a9432e1a0bf40d051d17f2909b5fcce06b724a8ca1a4143d907355788ecfd270b62fd064f4acc64bf14ab935cce0626a3f6b2475355fc6486886a368216c5fa648d9aae63e9f)
(br 128
(k 7 12 0xa321c8cafcb92bc519725fc7c4757ea9050c757ec7146504fd2ceaaa7a8fc757f031469e9362e48da065791d5063e995fc3427e47e072912f8fcd5fa17e8fd061a23491c360a414a32549a96e4cd4abf8ea24475522cd0d17f030b33790d4757e8520686b2d322cc8e9666391d86a1427ebf8ec0d4a11ac128249c60c7e6a17f3f8ec0d3e6b)
(k 6 8 0x63abcb70b9959199aa922fe1aa50959fa2e5985facd031554abf4898a8c757f0d4c88e91d86afd4b1f)))))
(br 96
(br 130
(k 6 9 0x1314c93f4bcaf84a542cd0398a740f95692b4acf612b121a94832caf4aac456889be6f29f9ea9c8d8aeb1d351378da470d4c88dc354f01)
(br 126
(k 7 11 0x2644f9327c8ad132539f31920701b29d41469ec7d125c832a660223ea320286afc47e1a4cc5197f1f5c85fc745f8bf99c7e029f4ecd47c9018e93f222275f33327aa74f93126aac829cbf3acd6631f11f81ca4ae83bc7e6a17f378ec0532952322a47717245e9286a549f8f88fa67190bf99c353a056c7d1999a7d0d5391d20686a6aa72064748fcd53e86cce02a5)
(br 134
(br 82
(k 6 8 0x14b172bf1513e6271f09b538bf99c0431cfe2553e4448c9857e24c49ab49523e9b1a6196a24ce32838b85691f1367f99d244d8cb394654eb1)
(k 7 11 0x8fa7aa704f94f1913ed342ac4153472dd623e48716f130b716f414cafc17c849fd662a4b75f93eb1428a728c548febf0a72e67a5184cc7d335fa7e6a9d22e8493342502405322729929e2245ca742453adc80a663a4f49d2669ea9df21477c9f412d524fe5f95f477cc2499a7a9cc756295))
(k 6 8 0x1033e53b3322e53c7c46429e32f94292ab112b53829e3ef95691729c81a2f1f25e4f97f338c8bf29c2329f2fe0627c9b254bf9acce02a5))))
(br 130
(k 6 9 0xb313a9f18e838972bca7958af2de1a0d395c24a79eac43f52695849df31326a90c1e8226a7ccbd2b84849df31313f2b53c548da4e9298e2348aa4e91a7e6a16e69a76422349294f2315e69c6e1b01)
(br 126
(br 82
(k 7 10 0x27c484de979254652b4f97e9d0d33089713ea3a894e2a48ba8d1226653a772117f2513e979464949f5fcd53b1f27627e3e5248f8f9a4c5d1212f8c92f3e6566f22e8f0f23295135a7d2644d2b23d1f27d4f15266a69154945492e4f9465fc7e6b01)
(k 7 11 0x23e8ba7d2f08b499129521a2428913b2b13abf8f9211131f2062763ebf80a6445c90a6a4aa663e1f49923f15498991664fa268d53c448b956544a32bd322229f2dca4c5e2a24a8d15e8508957a5427cd6116851f54634c8b2bd2b154989aa65150ab9ac955b91f435254545d0a22ea553f334e88f93f210854793e579478a89f8fc4c4d5474ca8d4ef9))
(br 134
(k 7 11 0x9f24c4fa9c539564996e27cb715269a4d2a1259ac7c8aa66b74ebe44a93517eb74ea64808af27e2a215154444fd3a0ba9d4f9ae7a2150110a92c7c15b1fa0c56261dc578f937932890af22e6a934aa346989f4e849ab62a2666305f23cafafa34b734d0a12257adc84a2ed34aac417f25809354ee2a13f4b13f2111e4fac44f962bf998a728c4ee3246a747c93e564f937aa45fb4e3ea5)
(br 138
(k 7 12 0x4d44795e5f895a26932bc51c7d3ef92567c91f8bac445d5617ea94f91146824e325ba7c658b632e1269b1d6229c8fa5693c441f69a3aa4c8faac45adca893a84ac43ea1244d1624c9557a35f2ad2b20de4793e93a689d45e6a5342fd0b358092b41c4b94f1f2fc8f88b8388b95a7e2223c8b23e47d192feba7d2344bd16ad16d23c9f95a328f97e92a75f2a5)
(k 5 7 0x103264a527b113e42468fa7c5faddf29d2064f95e3e63ea7))))))))
(br 124
(br 98
(br 91
(br 87
(k 7 11 0x44c909059ba5e8194711256a33371fa5762a82cbe268b13d89831cf65e436470909ec3e529189eca66e4265efb1370de90c4d197ea1a4dd2f48e2b17052d47818b93f093a9cde0651d2f27f1920a8b92f7dab626525292da5ccf429a7a56d1e4725)
(br 78
(k 7 12 0x12743c8690f2ad47171174264a4950982c8c4d9234389b8b9564550914f0f398ef518ab212731dea3aba144fe2684899c4dfa2e491c2455c4e4a15aef8a91327b230ad2fe2691c942ae3dcbd2589a470982853a2b498ba8422697c3d1643d2f84899933a6bbc84cbdf65343f91e77a1f498ba4c3eca7a6a5245dfa23cbf27e55d7f291371792884a2f314960b03)
(br 96
(k 7 10 0x1165097f13082915422850352834a869a14d99c0d1b2510f44d094291343d2643c31c4d05021cba6389c254224a496466324b4d2132924b0581cf4206061762e89bf44a88745d4a26d0a49d1743d270d)
(br 93
(k 7 10 0x10d24aa51964f49e94d92c16068d19681ab43f54a15a4dc5cfb49886c8d1314f0f658929faa514aad13d879259fa6e068121a7e9093ed262133d3f6062b5968925e3ec8bd353d3c9174bcefb19174f48988f15a7f8bc967e22aad21e97cf612a1)
(k 7 10 0x892124a94a7925e2728927a952361e22c790da46c25de931de21eef4590d4f612851257d884cf6be4c47d87953cf61e1fa895fc0c455f63bd2f929158b89322e7d974929477dcf4fd3c87f22a8d4f612a1)))))
(br 85
(br 126
(k 6 9 0x5394a49cfc274bf37886a3c6f3be762670d44ebf27086c96771f051c6499c4d12267139c9274ce1a31c4f44c4ee4289dfc408af5299c9ca8e3f17)
(k 7 11 0x4344f67f2345c91a4e21a894f61e4c449c362e425178f857c5c9ebbc29a7a5fc7e4aa32269192744d2345e0a277272671786828e2f0d8f854e26a14ed054542962b1f14e8291f8ac8e8623e7723f2322693a768b91f91a8424e26919238f91f8ba064aad))
(br 88
(br 101
(k 6 9 0x2be7b0908f848af538436668f26c84842cf5053ea9cdf232667d90d47c28e7b2f84a1c3bd0f7d8ef47e8e3ec414879ec265e93)
(k 7 12 0x21c9327691bec91c2486c5c4995e1275d23e18c6d3bd273d84817cdaa6a4e2f2f1f627323077cf63e49cbe1224cfb12618c93436731722e4e64627a8522a82a4e5f09518fb2127b63ab447e1241457a1afb21b0910d0fb3d4154e57929415366f919092150e14aa6c362e3ec89a1a8fd1c7d8a4a3f3d84cbc1e50986c5d26c1))
(br 126
(k 7 13 0x24a86c9c8aa1a82cac7795e1ecdf1324b1f11e579de4acde8f91f43cec2be2a8f852527414e6264ce320a693126578bfa4aba5d92cbc20cee34d4223ea311f5191f032bca116c4da0c5195ed331852451c7e96530d629aa651abc14d0619da6ef1422d9068f4983babcc10a72ecafa49056094c4d8af47e7213b5054977aecaf4499c31e2681a3cdf17)
(br 86
(k 6 8 0x21e89d0449857c4e731708b508a1918a11169322eaf97c544ec3052651c5e730d102508f2284af978a14987924c22d8ea118e44d8251c7d0e28c28e76818a38f98c2da3e50a4e2f25)
(k 7 11 0x57afe272f13a57c8c40d8e4e89357c5c7da2e44e0a45c932be2a3ed05436721de932bc8bc7c0ef8bc7cf2770934795f1926cbf92a8c1df4187891c0c4991f43c4c11f4d9a68709e69a8ebb179292312b9cc5c9da064ac9b4693b25828874143190f2324a379264cc8fc950f3b2928f90544c8722699a3ca39cc5e1ac1))))))
(br 96
(br 82
(br 134
(k 7 11 0x13931bec499071713b879579185b16e519dc932be2e1272b0b757c8c52cb13f8de579df17a3aec498bba588bd2443c46264ec5b93e47c4423cc644d0f5758ccc2fd0e44d2614b91a26871269197e89a64f621c9928232c5d471f)
(k 7 10 0x49c7c8b90ebb12989a3e0b17d98c546c3175688bc7cbb14238ca49d9291711e4fccc4ca2f1f2cb298cc7492832a7e3224a8ca269f538a597e0fa932ec665244c2ec5d7626692a7687132929194967697a4c2ec5c28e2e53a7e3efd11729d5a48d7216c8727491ca64b05))
(br 88
(k 7 10 0x11d25689844cbfabde65f0910910a5ad267d4e82fe7691a2e7d2667da2f1d08211f43cf52b2feaf094ac347d94e18d260cb97a8efb29d3e2149f24e2e22e499969504fbec49c5e3a3be12858691712f9ec260aad)
(k 7 10 0x24a45d2afd2b41370d3f47e92382cf52a11d4ad450524a4966675226819266585b32e473d56a9c8191911f0d254255fab911db288148c9392ab66649421c99abc342e66a45d2a525572c34b2fe4afd8fa7441427aa182aed1a425253f48684996b48e07059ea9c9e88bd2d23929fa4cd3d86aed2a22651e2f2524a968879e81950f250ee9599c341dd2992a1a21295284b99ec153ab7)))
(br 126
(br 139
(k 6 9 0x215212941754a9d106545492572d37956bb1460899da8d562252f15632a8d4b1f1061fda64ec82d24de52d59525514988fa2533559495b828e3e892b447cad3f15)
(k 7 11 0x92aec28e764965e227474bca8a8e97c7d324560a9312f8ca06898cb25e9d4944a85fd1d354ea663e11f4ad26254a34ec9432d162b48f4ecce2a13b0553a7c938266269d9994714f3749d2f09da6cce2ab727e998a79389aa6659a24a70894a92551cee3eab))
(br 130
(k 6 10 0x7b4bca32b4cb1214b5325692d5b996b11255584be12ad5881ec8589cbd2748c4e92511a37c9d2342a9d6f3d14a2bd3e1df134990945ca51deab27c77a4d5a27d9648c918659ac9397c4d6f15)
(br 138
(br 86
(k 7 12 0x3bdf684c8d1718e5388b97a2ea525e1f66322e7628c2ed1ab18ba4c5391628d5e07dc9d474d0fa7dcec49547171134bcbd264bd2326689a5f4d1173b65a7c5787b24e9a44c57d7d162bc58d34c6214af11a938badc8f8a716253a4477aec8b2d91f29a8f28691bbd0a1173b23e77c5d26ab)
(k 6 9 0x4942fc24dde8ca4aa34f8af2325fd35175ba74429268b8ab45d6e2764ee5f194acbf9292b4ed17117b0851bed1f4497f5d1f69297e27cbf95cb622a5))
(k 7 12 0x13d1d43a889aae7aa71268b91747d56bb113a3a464653b51d232d97e265175ba7498a4e2c6662124255ab16588fa4e51916ab23f551628512d7da2e2de669525a8b895a468bcfd760d32de931311e5b8b769ac66628e3ea588851a744fcac9396ead2fe4b0d))))))
(br 130
(br 88
(br 90
(br 134
(k 6 8 0x1417ab0493c4446e3a80aa29909ecfc2de7f111ea4db2e460d27ab16374911b558ef26d3e0b31d5b87795e83d1e2f39)
(k 7 13 0x2dcb6a564ae2aef1365ba545f8bb32cbf43857b04cb91884b04b72853e09b29d8265c8c4da4e9f06f18d12b7818cb12f609964bd6f09091add96276872dd828977cf4608a751d968b823e56cb0f655c1d8e1ec37b2d172de06146c12dc91b2ddec50c549d8e27a32e929cc8ddf010853063a4450318219c6388bbe7a5053209f95cf61245d1b1df230ef9ec469231e52f5))
(br 98
(k 7 11 0x4e4c116e07f69a4d5a60bbc55926659822ad5ac718255877a8ccb21ac10f53cab43bd4631d9660d76464349ca4291a5303246ef5ba9c15f2324d824e494adc0f647b04cb95c8e060a3cad825255b2315b2f6386d32cc112a36add2b0ad49cbddf090935798e1023be7293126af5b87a9493d69a52672ef518d328c425221b5469356849877a8c29a2683a4e8f39272adc258317)
(br 92
(br 139
(k 6 9 0x10d10d29a14958b32ad0b1b13e77a8c3f93e0fe4298c9377ab4445392b61ab70855796e2dc3f9bd6609396add3f070ada48d312647c4449ab6565349a9352565b6113a4b56e12a4e9fc9369d260f15)
(k 7 12 0xbb3bcab222658d35683fc44ad2c8cb5998e931014f64e77a7c24c49b1c4ea7e0e3bcc7658ef5b9bc8992b44c4ecd68248c4be82236731325a48d1a2cc9f4ecaeba1de9d2b64248496a36aece47791b5bd061a48cb31662dcef2fd074fa749691baea56029906392b498ef55c442073d4364e77add1a2acb724cc727d5aa70d310f4fe7ab75998e07ba392b2325e9327e5651c32c4fc444f92a939ecbddf09))
(k 7 11 0xf50958e8694760225459a75ea9920212344cf50d26e224b71d4a8b724f0d2571d0799ec8dea2729192b699df4756a9c8e8474a59cd1e1a25693a5a4aed3477ac5c4f92f779112374722687a4c21e6f9591132ddf2f20677add2a069a4c9f95a0677cf55a505354b4978958dcf5eb09))))
(br 91
(br 98
(br 70
(k 7 10 0x8b07945a8c579962bd171324b231154d8a6116af8983f87f4aabd4643498a82891233916145ae50949c5c92a52498f522a9ca12938b8bb28c5dabc2b53d84a4e2645c9cad44e9466b1eaa791bbc48d295393128f391eb295a8a6cc62e48c9ec4e12424849733d0b24dca64b03)
(br 151
(k 6 10 0xb91462fe8613a56d05ea6595e2bd268b26e4aa2a1313d61e77ada2615e4a9149ca928149c5c1dcf5ada262d64645c89c2526ef)
(k 7 11 0x3d4ada87071ea57844975262be2607922a4e9340c5c8783c9dcb98b8adc5c4ee0e8b91b9ba1e8b5188ba4c499968b89c344f4ada19464ec5696509498912242b68e9d8fdada4e2e0b284a4e26ef057d1ca1c9ca1c1d1649d1b15e65c4c2d43b973259fc8e1a44c48e7ea713d91a4e94ad49b9239fc944a51256a4a4de470981853c8525129af92915e56c968f1313f53c8dde7b)))
(br 92
(k 7 9 0x444850eb032cc91bbc48d3a9f22224711869de2cca3a2e068d1079084fa5f078b91326f170d62131349cbd2377c5446d254685d25e48d3e9d909210d653c8dde17e46a64a72465fc94898892fc778dd061b01)
(br 96
(k 7 10 0x3c89344c3491bbc93a3a4768e91c0c4953a12725469314944687b4aa4c26e622567aa781891c949ea9ddf2908d4752a4f44692b3114a48ca1c3d2b251253692af5818a51128d12353932958688789d899ec92a1e426268ba352f77aec92932538ae87ad74d653c8dde2244c51a8ea661b01)
(k 7 9 0xa3b2c225df151159181ad32cb86c0443e06a724a4be9249622475427a923196272893bc3c88889266473f8694743c9e84dc9436bd6533f8188922a8d0a3c249946c94409324fc18e07434ed131d4bddebb))))
(br 98
(br 139
(k 7 10 0x2eca70de3b9135b1ea28d5f471fa83a4c7ea3683a0424d722ec969ea57d1c7ea0e9344833a36ad41c8f40d0457857c95073bdfa51cd311341518a329ca0ab68aaed1e6907724e1a1273151a3623c9b2b4b99285da3c8a871a3abe0e8d)
(k 7 10 0xf515f25a3c6c92c9c9295b0f2a62bc9317347a0c1c93a1e15a792e64a51ca78d95b51ca3a2cb509351cf251d732583c349f9137e81bd275383b1c11292d1d0f49d235183c97250513137e884a4d2d43ca98891e68f2748d5aef))
(k 7 12 0x222a7088c8d079f87aa361e6392541cfd5248791f113d62e2231345ddebb1078b857a2cb327cef12377c468e2cd1722eef4989fb4cef11a699df4720e9380842bbc77a347ea228913e0d287a1566445df3d28e8b93e48488c8ddead53841e6a7e9158ba544b62628d158bbbd76b9))))
(br 90
(k 7 12 0x9ebbc7aa1a4a9468988993f91c3448e7e87c0c9286991bbe7aa71237793d20677c663a45c4f646ef7a88d9499fc8c538349ed2a1cc7b2468744d1c254b62fce73386ac420e5690f9ea2709928949621ae7b237a8fd246f525f258b88c93f9ec749fa1f2581848e7a1c56123a5853d91a26261121b52b2358cfe1a44c44cf53b0912067b254bddebb)
(k 7 12 0x176a1224529494f52afd09929cb14a8952ec8b94e4aac54b0d21a77a2e439465f94a4a891c34539094acf56222e4f646955dbd443d039e85290aad07556c8499a464cd2342cf61a484a54f5fa214a5255621fa14e49aa49f1073aa2d5b210b17d88b1fc318e63f92658ab60f1725a97856beca791bbe2ab9))))))
(br 98
(br 124
(br 96
(br 91
(br 95
(k 6 9 0x252a528249d2b48e329d2462664f0d0fb949234783ba8d3a20b25424e6a10739789b9019fd764620a8f22c1dd469993bd46781f652cf51892cfc85cdd364dc50d3f4ad3acf2869bc2d1703)
(br 80
(br 92
(k 6 8 0x84a272b0cf36c643982e9dd3a49d0324c7346c149283d8e72b9b9338cbf4818478992522682d76461fd461dd2642519414e73d)
(k 7 10 0x14f3d232fd1361b5461fc8531cdc465099fa5e7786f1fc378fe6d216ef9b9cc7e8fd4389ba4c638989ccf44267b0f23b234a86d24c8e91a1ec22a4c6336ce429e0614616732120de3188a6daec8e0a8f10e1fc849ec3d9743fa8cda484a321e8713f4a6421cedf053b83d9272b21e175f6919dd2a9d))
(br 70
(k 7 11 0x9921223ccf8c90987a4c87a329190917222e2719ab88f22e79a063a2e481465239289322691a3cb98295d3cc3ee3a26ca324e2e24e573911328e2e4e59e4fc85d2e0a79e047994646484c3d275786abc95a322265cc642052a9bbee7a28c9489326e2e67a064a24b61113849f692ca492a7ab912685cde0b03)
(br 125
(k 6 9 0xaf1324e94c205ea6311909a36c1502255054ec0c8189312b039e9038e82ecf4215331d4084da14215398799e93272af869e44e99e4dc9d9e882a5e9d04298e4337435ea65)
(k 7 11 0x12945c45d1e40c74578bb4990a45e7224d41abc34408e6265174784da048f579171022651f258182ba8123d0d5285d2829cc35321cca1a7b233cd3af51474d9324a93912b3d47895a5292d0c5392b3d4e87b51c1cd1e4dc2ca79bc0cdf05)))))
(br 103
(br 95
(k 6 8 0x9b2644251ead1091e69b8fa06a9084a34999a8997a886a649790394c24a3c94d2a321290a5228c51a068b4e8819bd1ea1)
(br 125
(k 6 10 0x22c5ca0c8107ad0d2f25e2be6e7b2e92b4cd431ecde13926906f540a6c28e7b28e8b8187a9092a72165cdc65ccce64649b3d48141a9c0f586a14a940865cdd2f398a94e882a1b2b27e97c657293)
(br 130
(k 7 13 0x4dd5e8d27481a4ea12062e48157881a8c40abd06274b924e81a4d42206af37c945888b12f4dd3d5ca1a83578834d88f27a9b995464fd3d4e52b49c5c147032bd1a4a48f27ab950844d2581a8c8990395a4d3b0909d21c37a3c933682768e9b90e2e926a1458a112639a066f4a8cb1a449ae49593d93a429cbd502a7)
(k 7 11 0x45c28eaea9c45c267a4849d7a97426e3a7a917117093ce7a6f2268ba124253a2273d5ca4c12681538aea6c40a9d6228ca72e53210e40a9c4ca8d3a1969b13649ab49a90365926a321a2ba7d40abc57ae51a3d4b29967ba3c28c8b29cba379269d0f7ae86f29c8b24e7ab950c644190db589b32c32d1aa39a89d2e5261434d9bc2133d5ca4caa4d44ea4d5a27a86c5c7a881a733d434f541a9d030f))))
(br 88
(br 73
(k 7 10 0x45c478a74091757453bd4ae9f58e8321a29d0927a8ea1b174783c91b1740c3c204529b54e0e68d1b4c784840a9c93a732b8bc144a431c34ae1fe8e1970d2062e204379ce5efb13d548da4bce621f2b11d87c650222f0f8698ed3)
(br 134
(k 6 10 0xa74cc3bcde0f537ccd5d252a495d46c26af2314a4cdeb0b15e4d883478af51852a8f39272870d39990534e726f65c5c4255e106af8ca0a32da64257ef3)
(br 99
(k 5 8 0x37c663a40d7e9915e8d1095f88ea2e91cdd138295d4cc65c5e328f)
(br 71
(k 6 9 0x196998bf84cbc20e1e40e0a29d034cc579ea81d76330b27a3d4cb20aa7ae840cde31c66662068d2b505474f584c8c8c9059ca461bc8298d9717)
(k 7 12 0x29c4bd5e45d057a91765a6c3d87abed053787f798cb518f35392f3cd7e10ea7013e2e8765a8c0ce6f1ecf38183ed75ea232f30879e8df1765a6cca06f418f6af1f604f438de69b2cf38ba6c379053d90e79a9d033713d2ba8d4d9465f842c7b50cde9b10537a9c212f34dafe060fa9b1363da3446882bcd3681578a310e4aa9c415e623f5d426468791d8ba6d9729)))))
(br 82
(br 121
(k 7 11 0x3f41962e53cf51d22e2e4c750c8c28ca78f897926c725e4cdee9b1eea7378aea968325e46a0446b1d5f192322be261bc7f9b8831fc26f196390d4d9bd32284f5272818c720c93939bcaf53c1445c82bd44999719434de2668bc34fed309d9a93f40e5247d1326f1d26f1923e81ca4439063bc36babf)
(br 139
(br 126
(k 6 9 0xaf1470d29621e66cb1726394110f5d4f4979766e57421ebb370df4b65a84438933790627681cf4ba23c8724c41926819bd9705146499423bd96d3)
(br 156
(k 7 10 0x48cfb18e47c14d3ae8438c6c723d5b2509e43cfb4154e26da71d09e1e54e6990347c3790ecb329032bc34cde43b2d0209365c14498a73790ea147cf449996195460decb28df61068f28caf10e23d2637b2e0a13d37b2da70d)
(k 7 11 0xd31e46f0d386a1caea3a34e7b2115d90a3a9e87aa0a9323841d74a0c1434ebb1d13a3ec6f26e8334ebb3d2e95d2a3051a71d4f5972f031c8cd39fa4e21ca310319719419034686f21d424f06f8290ea734eba20cd32844715a9eb2e4325)))
(br 133
(br 130
(k 6 8 0x45abc509ea22d5f2f0c75791e22e5e9308f116c7509ea871066992320d424e5ea21a835786d22c8cb1d264645fc96066f)
(k 7 12 0x57a0ca134cbf0bf419a65721e8c97e699bc1ead32fd199a8bf2b64a54c92cde7a34cbf7e9d46993d4991934d0f2b88b9792f11f43e0677cf4de13781c957f2923e97a1a274f5878f5699421bc69a3c27a068321a7b5fa6443d1934dea43c63b4d261fa8b23c2b64a1a7257eb1d4287))
(br 145
(k 7 12 0xaf27428486afeba9915e8286d50a9c47e2651d3b829764ed291424357e4ea6497c169611b3f47e062bcc71298f95e732520a93a0631c63abe72fb04ebd49cc944e98f1d8093d8789498ecb23c5fd5d25818bf8687f1769d27281c943fa8e4bd76fb063d7542579ea23e0643d96a7829bc4d9766390f414aea4b0d3b90f4144cebb0d7a94252c29e0b392ec4f31c5dc359687)
(k 7 11 0x95c35192331f27a4e61b0f27e2bc6f818829be4e4663e10586ce61e34c1470d3fbec49cfe57c168e931f60af7d9745095ef732e324ecaf3d4cb1a623c9d4c8def71ea6595efb828af32e264150f21ef51a647889b4d8ea10f782a26cb4381bcba65c64d309d8c95efb2824753d7dc3c13b0f45869c9cde7dc15272f)))))
(k 6 10 0x1461fb2f418b929cdf191fa4dcc78ea8449841849bd66e5f1ea7f5184e49bb1ebe6f53c148e90595a32275ead31034d8fd4748f9eb0d419420ba91a07292748f9ea51d1f3bc3546bf)))))
(br 126
(br 80
(br 91
(k 7 13 0x1292ac9495763157090efa597e185195c89fc5c4997f275594756c7f28232a649fa9e6ea30ab298b9266ab0ab89a073737abc898939139fa56a72929ec5c8193f5595749d0337823cba3994c1cd1e61a5c948b8933ce5689c260a44d09146818a9c9d2b40ce7255f897c948e9731711340ccc2067ea78c9133cc4dc0c3be660ec59849cc398b2610f340ce651a9e6e9d)
(br 85
(br 82
(k 5 7 0x89a3cef0de5f9de14c678fb1c47cce44deebb22a898da3d91f4dd3309f133791347ca6af)
(k 7 12 0x22f1f24e4263ebf22f052722751313125859374cebe4dd27a091944ea6f71058b94b254bf8f829c9d1f7b8a726f1f2a654cefa0bde276b2a60df0511e415213795f54def1993857c96164854115a9ece445a244de3aa9893aa7194f682f7898a72644cc663e47d3d11f899e647a2444cce44d1e799a7398ba042a62e13951c5c8bbcc5190954a3e7e09bd6d471744dde19ca313253c663e93))
(br 82
(k 7 12 0xef32cbb1ded31ee32d2625cbf29da7370414de553dd760de67139484decb1ecf3579a681117232f35792f4651308b92c2da68f06f1847bc65761fc85a5da6b926e69846627173788f0fed32268c9274e66e8b798a9c951732c3ce6e8ca268b21689a2ed34392f415131972112582a726d28292853539e526c7)
(k 7 13 0x8cae45fb4c3de325687bc654e5fb1c2fcc61365fcbcf62fc5f98c9b8972fcd339972424a74e9ec25f37698bf34ce612d3a1171310b98c951726ea4a4a25c258e87a38b9131505e68b9764da7498a4a89b1c22d8e538a92a68b8f779a75373709ba75e6bf3792f194b927e979dec725e77a744852f84845a12a9329724e84ca128926d8f371de97b4d26bd))))
(br 105
(k 7 13 0x42926a72628cae42266f24e2e8489712690abd72bd17a1bd1757857c5d9624abd4c92f3bc4baf477b2d7210b4bd2b4b897d05255f936bd11e77b2cc22931722f0d17f25097afd7a65c4c5395e455264bcace212b79a2ecb105859e619ccb8babd02a523215f37858af27a44d7e264fc3cca344abcef10a2bde633a062eab)
(br 95
(k 7 12 0xab2dc858ab5789d16e8b16e529857b41037c7d565b8f320c4e92f135ec24a09371471f5590940d9e4c420c871039ba2ce325263090ad9ef13558538586f26de7415eaa485a5642e4e0655193a5598f310ab30a424d0ab41946aaa32778f88b0f3a085d43662a92421070ba0a94b75e894a6e98bcc28e62cf2de0699)
(br 85
(br 160
(k 7 13 0x22e89854cc7137ba143887bc4d12bd0938991328c22c81428ee499e64e424a34ee2e2153b7ba3c1ef19938add2d214141525f49a8e2e0a93ccbe9389cfc8a8f72dc7ba04bd24e2623cb728e2eef242233337b9198990b2428295b51c5c99837adca390c4d120f282c5c9ba66f723254d379ec4d02af)
(br 140
(k 6 10 0x1322e54b1f1333c9ee3dc9389a761ee998fcc493a764fd3345d5e0a551c5e3f2114e26333678cf828cf90823d0a57ccdee3dc9324a99abe26484f71eeb5a9c4ee7f338f88947c8f99486a9e2e81)
(k 7 11 0x8b88728e3e650838b8ac8df1f84a24f70ca0af9cc5cf27ba042be2e22e89146ad14a611e68ba063f511333ca3e21c8f9e61623a8547dee1175d4244e9eea715f5ae3e5ac45a1353498b75ea244593240ab627312767ba3e15e42527538982255eb70895786549a8e2f211319b93d4c44086f9d97b259385397b318982bd03392929ea4289a262f05)))
(br 130
(br 64
(k 6 10 0x2e4a70835d837906bb3b88f1766f8187b0ce44cf66f0de49506f35783795ef30af37c5d96a503d92665a5d4e40d131072557b3c498738195e12544d2b4dd3b032569babcdeb7)
(k 7 10 0x28c5e96e7316e8f14a40caf5b95124298c24578de44d6f415ea74195462eca306f5b9ce524790324c525311bd6e7712ba0aa212f37aec1dcdeb798af53a1dd0314e9322624c6f98af58e9922e294939586794c4e9be4a1269d0714992e1bd4ebd2dc799263796e99988af294cf0cf4e95e9314a1034e9ed9e213374ad269705ba74975e95e1764b92f45a94af1254ace29d499be42b9))
(k 6 9 0x282a929c5394154a045d917659173cd5ea50815394609d81a055ecf23e24caf9783a8de29d26a92e43b87722d2149a643dd964cd5e266af3dd7247d031971353a059e97))))))
(br 132
(br 91
(br 80
(br 78
(k 7 11 0x2db29121aec1481a5677c5487cf47d85d829565ec742b62642d159193614d1348d7621c7751843d768a9752621c7a9df290ee77c142eaf4e72f11798a264fcbf958a0a532b44d31919292530511239cf51d9bbcc85a261ce5642c5697f1317f2f2065d94739cae0a1659989395d1d2f7d87d91595a4ca33cc85a52a9c0c2fd7a739b88f0eeaf1619f9fc3fafe4725)
(k 6 9 0x3ba6c41529369ec429373fa666311a1b4859eae44f4da4cd1aab1253bcaa3687f29e6e43c36b3d560da42cf572a30bd2a90527a95479313ec8bbbd134944853d879239fd0d56bb))
(br 88
(k 4 7 0x10d2344d8499370d23cf20f386a7a4d9b51aaf)
(br 92
(k 5 8 0xaf022cc2bd0c2774ec1444d2557aac49a06388829c55e8d)
(k 7 11 0x2bc9787182a74478bd4e87315e8f10a9d4361e4345e8af2f65e9d7d9e44348f578713bc3d5032bcdd0d518714ea344de0640cbd4eafc28e721265e90b314a90d4c4fb1eb43388bd27ef355c1855f398993117685d0ddeab07aa35560a2858690506b5e91e43e1a791ea8d1eaab5d85fa0a3d6828b1de9286140c73389dc2260a2246b4686b1dcf20fe6b289255faf53a99))))
(br 121
(br 80
(br 145
(k 5 7 0xbf28c478fe5fb1c1b6525c93163ac429d3a6389d31cfe5faf44c5374fdee23caf4fe66ab)
(k 7 11 0x2ad1e23a895f89d22d9f371136395e275376789d31d7f47162578a328e631ec875f8a32745c881cfc92d1c41d2d3b0515229d1737679749f87327265dbe6e24a8ea2f3713a54cfca59a72f478a5a742971d54cdd9e9322e13b2b4bd7e44c55d3b2b089af58e4ecbe0a45d1d49473215030bd92a3aa91ea5fb1e6e6f))
(br 88
(k 6 8 0x40cf531c5761a7aabc23c7aabe46ab1262ad5e3d58f051ea3d58e4bc26c7b94d1d5ebf27a4f457ca4b99592b15f1748e1ad3)
(k 7 11 0x147033d4538b957af42755e28e9b92356b1c13137af54e9d4c8af05d67898af4de9d5cc14475525c81732f37aa4af5eb4c5489d434ad1254daa57a1ea81a8c92a6e24a86a0d7a21b297aaa532bf24648caa45c850de5faf489a4aaf308448ee5697f4908989abc11e57d2e2ef5389130f58ba3c49cfc91afe62ab)))
(br 101
(br 103
(k 6 9 0x12e6f1722a53258cd451865435525ca4c9988b2bc486a697152939b8549729797bec579625cc145ea7a45449c74499173d9b84f51d54cdd1e12ebd08f25cba49cf572a1)
(k 7 11 0x9ea8431d4287153194b931d426f0791cc8ea7a6531d52505724f5370de23d4c8e89721e7a652e4c750a4c34c63a84de1525cc3c27b3148552d323a9e97263a8527171325489709737aa61a2a48fa5e99639722e437b1d432315e414fb34cc74390f1b47daa44f4b937b4cc74988289b699bc638a987a0a21a54ccaef25643d379ecbda6938b843536a91294350ea317286abc54a3c47b1e46b1))
(br 146
(k 7 12 0x831bd8e24c979bd3a7d9a626d2f91885a46a92757e991765c90b48d2f26cbf63848d0ec756a8447c56cde1647c8fcc48fa7e23d3647c8f568a1cdc478f643cfd7ea191aac3ecbf4c8ab146aaafd5228cb913f4bd3751a3c28c8e7b881c14fb147372ea7542cf)
(br 151
(br 76
(k 7 11 0x13b492561239b9bc2866e935e81ddf69d1c49b98eb111e63a86922fc4e98f238fc74638a325cc74986393a870bf3d889b1c9d43c8c4b913639762ed3a6f0e65c98e4ea4d7b05162548a9568b6aba1565297262a95e93af5)
(k 7 10 0xa917e24e6e4793aa109382a3a2bd361b49babc9ba14468fa4295236a4e7a3ec7d10a8d7aac410e7318d521cd4249890c8c4152343a858e484499c44e91e1ec872748f5188f0a91de772ea7526a167833d1f319273710a11a55cca850ca47a84194c6939ba8c2851e23e7b4bb1d62ad))
(br 156
(k 7 10 0x235234143d646ab024e6e8f9cd2e47c91bd48515789a0a93559c43998e6791324c63c8d56a110e319264359e3bd5623e3d91f2323eab63ac47da0a3be6e21c5095e6391834d0a579426320a69a4e2e2a4499e49a9268d4149ba859e22e236831f4d44de2654e1e8f97320b138ba4c4c4ee509ea3dd5e2b446bd41e4af1d8fc8d56a3)
(k 5 7 0x31ca3af428c8f98e6e63831a5cc75ec8c9b8898f8892c66a21f0b4548ec7e46ab)))))))
(br 138
(br 91
(br 78
(br 64
(k 6 10 0x7da4d133cc499374ae2699877aaca12fe4a1e49587377a86874919e5797e4590f77892c8c933ce57571269187da1cbfa18bf79bd4a6890a84ba2852a1cc5f26cf222d7f03)
(k 7 10 0x79c0c79abc81a547aa068b20a5f9f60f38b8fb4dd1671a8a421565fa2e82bd17a1ac9528df61015e9ad1ab905527af52e8fb5692311e5d2364a0473c9a4b9a69230f649cacbf4a8871fc4d9271728644d259e9255854d9bc0c33c7f2fe8f2b0e6499127abbd7aa1))
(br 87
(k 7 13 0x10d12a4da04b907da4d024e44ad378b9f75120a24c9b9ca042e62e1734d103397dac4da30a34283054789523cad266465e64cd233ce9218e069b409e43ecf61bd360a71712326737319851e047b2e9a6d0299b5968d5ca848b91757d5791a66204a146499a469b146f51de44d168ba266eab)
(k 6 8 0x2ac43e0642a045583bd57632aa8445e0a2348ea84bd94a1a22f0f07322686ef559e42c4779173ed6279498ab12a7922d0a2acb91e445d565cd8d42a3)))
(br 121
(br 85
(k 6 9 0x12514163c8c89857d17490a93c94645bd51f2715e246204a3a0abe1a0813cd05eb172824cd3d0f251d062f1f)
(br 95
(k 4 6 0xc727440d525097a4041ed5e8107f63a854b25)
(br 105
(k 6 9 0x8ba4a2be567a9c47a87b1c55e811163f8c757a8450863cbd260ff0d4d90d112c72e55ebd12b45cfe28f33266434b995c5d5eb1)
(k 7 11 0x17a9d071a8a825c8539ed024f431ccc4d8f531c5d62af13a0c68f11747972b157858abd8ea1041abd0231d4205d3dc2ea0d5e8111e408f75c852e4a53974f74ea859e106af11a0f6af918c713b2eabc8541a9d631909d185425ca8224ec717244d1963984949e44ad7a67a754f05))))
(br 101
(br 103
(k 6 8 0x1193ee1aaf0a322e6e47a8411665498459bc4ad16938788b8c89722c9ba4df6a917a25c1bcdaa12a28c8f72c50a8d5785ea4d52b9)
(br 88
(k 6 10 0x63c8c4be3231c87918ef69ccc266d377a762be46fb05ca1a6da8843bbc8f3c82b91e795488f63823d4b0f4144f48d9cc8c8698e5c9bd5e43cef08d2f4f32906349ae4c706d2151a3cc35a717)
(k 7 12 0x82bbc22c931be0b2f1211e4de828af15e479bcc72311e31d5e0ae5cc3c8f49823d525d95e631255ca2c97b1cdf3b142871524a4f25c86f234790893790ed3308a92bc2b66e869e411aafb0b4ce22e443b1d43171de978a9949230f29386824da6a907ba24de34d2648d2f43a858e0f6970851a67154a4d72bd)))
(br 86
(k 7 11 0xbf08b4798ea121a79093548469c61a2a4a163af4499f60639ba1e77bec1e66e86c5d4629cfb1ed8eb110e3ed263eca35883d8fb49a75422fca1126af10e29cf25fa7502cf2260a73c9471fa0a6609358942a38b89ba8467cedf63bcc721e679defb079428c758a9c529423d5028ba187799e8524c91a831f0f24e8aa31c8b52a864aab)
(k 7 11 0x57a34d3102bf1a645d5e25e6345cdaa1137508a15fb3c548bf246f7508bf3dc91a2eaf408872c27977aac1c62e5788b45c7d8718bce469c95261235095e1df4749bec43cd30fb37498284c61f66549cdd0d9cc5d622869ba849ba9c589374e543171375097f25678879de3bebefb162508bb24c57c7d12434a147ccb1724615e612867a142cf8c97e77c9556a3)))))
(br 144
(br 91
(br 78
(k 7 11 0x43d051f71d0790f6a18e839dd55d82af4879f643e3a2bea8bed5d82c0ca093726e8948df6f517a45d42073ba893aeaf60a252fb102bf0fb94a85eb2f1274ae0a879f63ec379f6bb5797a3ec51a1445c408bafb8eaec3bd0f539cd423ed1922e538938965d155f6a1416074d0f242d13509414ad5e262a107350ae57a2fd174de0725)
(k 7 12 0x2ac879e49ea869b937296a1a6efb494f25fc0c27a859b97e10b4326556f51724fe3a5345ca9ca6a7afb1732536a847d93d4748ea14929b5423eca114a8e9e65209ea62bd3cc3cef12524aad475424957b3f55aec23a797d86d08b569e4568da1ec6342a850227a3ed3724b3d36a85721f4509ea829b4bd0fa3687da273d42d344dcda5ec9556af))
(br 101
(br 103
(k 6 7 0x4149ea0a7915a45d461ef1d549943d57a43c9abed53290ba3693d1426d5794d4f5521e450abd5a810fb2652e1425d2322053d509b55eb9)
(br 94
(k 6 9 0x25e9325e731233790f49aa487b4c3ee0a3ed0345dea1a6919bc3ecd38b85587a4d5329105378a949ae44168e918f58ba3e45c92c165ec7)
(k 7 11 0xd30699fcc720aaf43e46a708724d2f8c88724da733069bbd263bc20b619babe460b949a8cd32be5efb1264a4b9518936384d94e6f5791d10e3790249cf5a71702ed024bd8f0512f2071763c955a21c52d3994903179e82ecf51d0d38ea649792f87a4c3c95e50445994de137b0c753d69c5d5220b5d4f44bab443a76828d38b93945caf0972bcd382cbea68127a929258bae4daa5)))
(br 81
(k 7 11 0x9310e49a9c2bc7ad0e462bc5ca4e5efb272949720a92fa72652e527170549df2f4995d246fb23b171ea3ecf52be3b2f948935c88fa4caf3d46997f254ea9453a2e92a5226424d43254eb3c3d4a147e8248df643d13294991ea56d045790f9d8a5afbec24e7a2963f179c8cf1ef3b45c809418bc7e4aab)
(br 86
(k 7 11 0xc711648ca50da813c88142aac414fb63847d4a1b50279102855599c50956a09f67b03db1d4a31c63a944eb3d4221c7b33d7e4cd3b54c4997e67a3e672267b55c9482a1e4ecf518ebd9190f116bf8589b0e631a5c4d8fb3da759e33cef47c4ecd4929ea368fb22c8ea9d0a10543dea734ea0443d1f224f2a50f23d53b2355d0c638bb2bc8ba4ac75287312582a46c75e8af0f639a759e12e57cdc7da75272f)
(k 7 12 0x77a15567d172126a3c158e6997ebd09382a326983c9ee775591f40cbd5fa742854a152638a969c742a52b2ea7526464bf8f834e3aa917e9d7a837c1408382a7576639253d5a65fa94274de8e85fa75eb231a643c4ebee3a2a49d7a87331c7aa569d82a4d7b2f)))))
(br 84
(br 156
(br 85
(k 7 12 0xf70f78fa6c919a642dee42d173dd369ea3c5e8f737844e3aa13d51e24b1744d5e4fd17504a09de3ef32824f6261f4f54f61e24c92a843d6bb0f3ee3a13b09f1f1dcf5b5a65253ed418693d4ec1dccaa0c7e2ea3)
(k 7 12 0xb12f48ea64798f76591d24a8167a8408b3290d3d4f29949832ca33cc359e132832164999467a86ba436821973d03ca4d961e5470d8bc3c4354610145a826f6588188b99526a30de49b2d62142ad07986902cb67bec3d525478f524d4643d0d13d434df176584751743526a310d43d260f30d8bb2d621eb2f22e18f171630f49b2d7a24b0b24b1711e0813cc5d5e2971737c35e6d3))
(br 168
(br 121
(k 6 10 0x12faea9a56c645f865504bf89cd42753222e9993319558f75f89f97e2f5ef0169c745888f47d32141579ea8f0f799a827123e9955845a2f3f256f76981a4778f8835ea657f0d)
(k 7 10 0x1028eb3c8b9626790f34cfb4987db3d5a47c8f84ec8d7a3ed191f67349c75332f10d388fb23a23e1a715889b25c715e91d23e87c353211eb10e222d7a0929b23d623ed19435326f8b8699f72f1628b83caf47dac65f0f4987512686a6481093206bab588bc34f30f26a1c63a86bed9ecb))
(br 121
(k 7 13 0x3dc8eb3c7b90d4967e13c7b9bc9f9ee8f9b90b44c47a7e57a3f0da0aac1568f7b9258593f143258b849902529633f86b4c8e8a1928555414cc7c9aa4b13065505330d9fafc50996578a0b4ca123e6792f69a1c31d5f3791e698d35291f5599ef711e419a6b1999253d64f19)
(k 7 10 0x4b97e50b3c47e821a6931a717588a1679312624dcfb47542cf568b0c74878bd5f8932f4f569cc489a3e7ac65332f156808ab136d32feaa11eaf1575719f018c81bc37c8dee1266d51aac4989b974bf0a631a26f7478ab51b3d432528234d7a34d6243c9e886ac666d38b897a2ed311645c94a7b2f69c3d261337bc6489bec22cf74b92950c3d9ecb))))
(br 78
(br 121
(k 6 10 0x2648b932bd21a1e62e82846c3505388794d4519565fc35054c9848684f5567928cbf8f9cc3d632698266031d4f4f21dcf55194129c5ea660b270f251829e7a7909941a8e32264a78297f03)
(br 91
(k 7 10 0x33c998187dafc7d9e57b1d12748d7a51c94a636b81c14818897d88987bd44995e5e8bf1f67924caf21e264797d97ebd8e8bf3ec39c3dea0a2f524689af47a95e49a044988b1cc935ea660b2f17a43455d2b87917256fb57a05764145ec3ce628cbf07798c1443cfb3c93714f31828735fa06074d)
(k 6 9 0x20b2321e89a0643d2740e0a8110540b3c6785fa055a44d1f0ee498fb43c37c8cbf5ec7421c5d9bc935ec15332f)))
(br 85
(k 7 11 0x474bd17a44e662f62f31051c7e1b410f521e899237bc7487c366244cf75350d80a644c49b468f75691f21e89a2f319e90b43dea16e4f28cf712a51a267ba663aa127a21e8bcf49f95f0d15f1d44d6e21a8bb4c9e9eaaf79853cf48fa1e8ba1c3eca79f917133dd5a8108790f8fa26ad3e9179e9172668bcc61a44d0f12334e2687d7489cccfb15e69c5e3ab1)
(k 7 10 0xb72f48687bb1c2de1b0f17ad3988c716f0d80a6409344df6af678434f25055f0f09357bed6e81057cdc8f6791743cfb2bc8f08157cdd6ea10fb226d33ea7a4cc50a2f3714e8bc3cfb22626f3d8bb4e3a575170f3538a7126cb28e2ed30cb6995e8ebee1ab1)))))))))
(br 128
(br 121
(br 129
(br 95
(k 7 10 0x2f425291274c1469bc2f5360a59b9bd22294bd54c942dd1a21b3f08d91a6b375e93f25b3758c244d5294693f1228325a8ea929b58ad48f86b9faae8693a15e6e4353747c4b6462046f86a447e86f8684b33c6f8ed5c55552bd419330af3f11a5ecdd3699)
(k 7 9 0xf6af2645ab3c25b29475075096a9519e264679331d5088e99e995a84a59e4ad2d1aa315e2bcc1ae86d26cf584854a3ccf2bc40a363222aa72528ec25421cc1eb2953b3c3d83d653471ea8141abc86a5a41d3f8ea3d6ab1))
(br 99
(br 95
(k 6 10 0x8120a8e8a3a7e8721682a10f6205422149124a8354af44a94224496a54a15aac492a9450891aa57a1254bd317e9850a3f4c12ba6114755a1423b234bd0655aa4ee99)
(br 88
(k 6 10 0x11912254d04699575d055c367234cab19519ae847c9e5a9908334d824367246d332bf2349e2aa71a60db5d50c242852d21a8cb2c57502f54788eda4215494e54b4792d5eb5)
(k 7 10 0x34d0511e23a8f69aa424e8f4989d24ed365a9c5cc8ea5f197ea84214de47447632cb47ad43786f5392d9288ea2d4950a9437891275721bd322a44aabda65051d1fd3f4bd42bd11d7b83cd051d25a50a667e4fc95282f72264a9417baa55eab)))
(br 134
(br 95
(k 7 10 0x4297b2314a05ad1d2b09588bd146854c84c9a51d266b1133415498c294c1308b12056a2c448af6121a4bd2b24097a854c83cc95092524a51d3ca6458ad44085d5e9095886128d334154cfc5b94a11b096083cc950917b41548a0a8c51d2c84a969688dbf45bc2682850f24750ba5884a6685d9d1fa0aa53277)
(k 7 12 0x6995e34d52630b15e8ab54cfc2adee1571b82a2c15f2347cc611e6996aa99f92d414a382833982a5b139f85ece467a1467aa66f7345994264b15aa0a46d3319f37458a91625bad458b4c4c9622c55323273059fa6c28c79266f70a991cfc2a6831f558475533f47c47deebd698aea72af3dc45891274c14ccfe0a77))
(br 94
(k 7 10 0xf512254afc698a95fc6c116f72c4bf54aac4e89d4c822deeab0c62aceebf548ab34c8ac15733509b2fc26e0b1b15eb9488d31224cafdfa22c57ae4994e858aac26c83106ab92932bf548af2dc2c5365ba844a962ab1255853a48e6e1ea92a44a98dafe133f)
(k 7 11 0x2c4a597e679414c94b250bf948aba0bf46988d9dd7e11eb55899e528d349823749a09dc5897e7ba049ba4d23295571d0777b946212519ef1d275321bc7ba3da623acf5a820cee9d2a28aa9485a3acf5f84cd7444e3e47d3b411ea8f95e4257f0b15e23caf45a7e47d3f3bc755735)))))
(br 103
(br 94
(k 7 10 0x2e45cb2cfd11b1ea9acbe120733de3afb2fdfa990fd5cabc4a61e1cdf632cb79193982909265ea16f37073828b72149991c6c0e7055b933294d84d8e6b71ee91a657e9112332884c8d961dc9b12f9a91b1264bd16cb0f745926fd8e995f626d4222c4bd16fd2657ea9)
(br 84
(br 142
(k 7 11 0x21265136a1075658cb1dd325089949557231461968dd856211ecb156919dd32b504595efd30686195964de361cc45936499965efb0992c51e32c65a64fd32851a26931628f53c6445891c6d0a22d822951e0855a9d4a55182167e55c8c4d52342a8c51c0d32bf)
(k 7 9 0x425212af310794c8bf2864a0f240d2132a329985d345199621451c0ccba98972fcb59785596aa3304cb58886a12993061735065608fb2c4b56594b4bc1b67e81afe4a1f61957ec11f65ab2e1a103a5ad497beca5a5f190a581afdfb29))
(br 119
(k 7 11 0x28d569910a8a8a33054f2312f4bbec60c144c91558865a663a32e0ab520a8e845c7460cd6b226f1d4d61228d093f43994641516c194860a0aa70a396a64659fa4b4fd48982fb21a46a3b09045a663ab5b0994528fb4156e558990f74cc75055a9dc82885d752d48d321830553850ca61212d4e6470509bbf55d4cc756af5)
(br 129
(k 7 10 0xa517286a64659475317e435468d1461224e56a8165ac4264a59092a5f9630b02d532bf4584c96abf4a8fb15760afe1b1d16e4c8fb908991eaa1848cb242f54946596e4ccb5221471927efb7e88d22c2be96909dc146a52c4db19608992049544ca31eab15a82656b250a54191622d4616a8328c8babb041173f4cbf57f29)
(k 7 10 0x82ae499236fb14e2dc39b05f62ac794b5329b0ab46d297d932bf0fd4b5324b54a03b9cd332d1f6fd948fb5745ccb60a29452a8446d7e46d5646df6998ea2c4148ebed8230428d0a995f853b2cfd2bc3297eb54081a57f2717f0f1827dc749bc2c1368d2958305459234147da1e919ee529294744bc8d6a9921e8e91b8282fd335d91b04ef0d)))))
(br 130
(br 94
(k 7 13 0x1150639727b48ce42449d2e5262e5a725050b1cb98a88724c4952f49ae53acb12924ab94e92d0e63ee432909b468bb1cd0d37ce45087337ae522b70e663849c973bb1d4a41d7217f1b41c2fdf72f9083ba0ec72ec37a6e7257d2f12d39a34bf5b88d8a51be5e83a5cbf24648d06bb19683a4c5851a1ccde5fadc29cbb918cb246bb978918e68d1bd6e5fd440deb78e9233d8bf8585d97efb97c853a99)
(br 91
(k 7 10 0x932bc489dc91a74939f62663a2e42bd4649bee5e1dc932be168b0af4893f4e96a12331abcbf4a88d42c1fd27271cd1624ea30b513fb0a664e3ecb55dc8cef0d1439085d9665a1630f24296c2d239c8934bc4e95e4e5270b1226595f23b080e74396a730b2870f28e9f8c12d4919cc8cee265392430f09f9cd329cc8deaef)
(k 7 11 0x39b04658af2fd830d18224d9628c8ab2c4e61ac1328c17abbc32d3232c32ea67b5a8d31ce160f250a6457b0453b2e4632c4cc1c41c37c9d32c149b1cae87786893d1c7bc8dde142a30ef9d96a4853a0ef0d31c52bbcbf96a664a22cb12645c84fd6a4e9dd330d17ec78d95331e0eab)))
(br 94
(k 7 12 0x1fa84952ab12542556d340c4c887508fd2c492aa50955884aac90a4da6c71762dcbb22c43b1d421fb4103b8e6c796a647a8937ea6b094bcbc1627b4b8952c5562430769abc55897a5d324bd6eef054a6cf54c9215bc3c83845a456e4a417516a17e90710628e5d45bf55228efd042d250348ade1243497c8c434c73d93aa52dc86a47210975296efd11b9188b5bc244d4fd1fb4143aa532bf)
(k 7 11 0x2bd0f2fc8797e8b0b557845c9d7f0d21e43d2a26d7f0315621f2132887c852f3b9094e52f7abbc2fe3a54e5a2ac2fd827a8bf8ed4d5246c2a57ec18690f29c43d528f26e47a1aaf2fc5f839ad502b78188e8c18699447552f5778399272d2465a97e14d561ecaf2fda71b16a1325ccd65b070f53d97e69b058eb1)))))
(br 122
(br 88
(br 94
(k 7 9 0x22e7d8fb65c5425cab8289731c5492e999789945e362ac3ca4c498a955c5e0e25e9324487aa5972112318e5d798916584191a9b106bf21e5faa41cd2997a36974c8bf1568d91b8591b91a5c5589aa830b4bb1d5b09)
(br 84
(k 6 8 0x5aa3c9929a4291b4cc65092122068ba1a838cb04276a8ad6522521d6470d84828c8f81d3460aa31d1519b95e2d5092657e4dd3b8fc3632f3)
(br 99
(k 7 10 0x7908ba4d962455b2120e65ad424d964bd5b0911e54d0e4650949b0448a2a0e7075a829e2aad8c825cbf3d956ad8490311e7324d830b117245150ba474a8a3502b594842c5d150a74197ec12baa68a10ba869028facad63215a8f156a4aba2448d86d1c0795057ead4791a5d24e12f3)
(k 7 13 0x8cc2c29e32f31e641cf394c0c3cd5f1719615ef332e06214b72a2cb15e236a2f3868cb22af30ab8ac5c5b95f0394ad45fa0a5a882a9cb5819052d62e0a6a1c9bc16bb0b2ba39b3c99bcc42a4e0c36f49ea224c938c283aec5c8b9055354e20a8bc2c20d1ecf3ceba13b53c15173cea3038cb048ba32a1a5e32c9117ead11b2b632c182c84415824dd0d2aca189728e5e60c16424bc4b91e55c1612ef))))
(br 96
(br 103
(br 134
(k 6 8 0x36903191ee48d195fa642657f350fb5285fad532242fb2d457499d5d32bf45c7444a424d4a8cdc1ed033f8c86f29422d4a1e502a7102b526e95bee7305)
(k 7 10 0x9b9f698cbc879099ba8c84c1452a3a0e652a760b2114a9a8294998cafe3a26b194e5098285188b5fa642fe32a512b84a321a4ee424a51a517054ec0c4c56a5292111f3912f4ec260aef0bf2d6629091740c278bf81d34ae93a5fcd6320ad276df174848b89f9ed0b81c641bc79539f65ace60a81))
(k 7 11 0x2d4a320a5fc0c2751d6989d2331d5faa4518831bd3f828a4a6aa95fc3486845c35a60de4dd1653c349b87b42d1d53b1e0a13357a3e107335fc752f037b1e5e296835790331d7f0b8ca944756a2949940d7e08b5fc3445c0cef8587dcdc53a6e40c5c85a3a102a74e88ca725290947c2e6f0314a8c86f2d5121bc1beb7411170b4cc34425214e9094e53d28e6e86bbe0ab7))
(br 132
(br 94
(br 80
(k 6 10 0x839fa20e5e41cfda0c5c48e7217e77ab45dadcfda09532645fade530b2361b4ef568732ec539de9d5bc14639234dc67a9cf28297ef3)
(k 7 11 0x85ab429cb7434c222e91aec7e9e648d765f85fc8d6e614e90b1963cc8c48d2e2a5a72f123358ca3cd23a4906bf091b2cf311ab74ec16624bd1723697c16429911742dfa4148da46bf7999610f41a75321a65f8c70f631c6e0b3521a0634b97f3739c8c86a0a935681cd5a8d06f2653a11b373bce7052462469b15a739bafd6e91))
(k 7 11 0x12122eef18e77a84818994a5de2644a54246845cde1703252274ab9092f11e39c2d2948885ca542ef82adc40d425485197f0d17f292851a4a494c2cc78290528cbf15651d7f0d14682a5e8b1a65597e4bcbf94aa532f30f32dca1948ad20677adcf31e6819294e5dea1828cb26290c3494bbc28d2f2fc25dfb2194a2d32cf))
(k 7 11 0x8ba06cf22e81bcc2dcfd1faf38b82d60b0b20a518b55fbce063cd8f3719e79a0a20a8bbcd0233d1620af363a9c4bdf65f8938392334c6324d5a4c89343d961465fc748ea165fa049797e45d4665a9411d3c9a74b47a3e9790d3f5035fa65e6a9))))
(br 103
(br 96
(k 7 12 0x81a42bf4647da32a525e8b87b8184bd028328c9ec342063214e81a5c0d6a1324f14e730d29792f49aa4a586f0dea59ea43037d89394b0d2a48f90651847e168352c0d7f2908b7d8fb2d62e23252e52b5252fb1325288b4e898a335747afe060e6a724c22c8f81afd531d26e49a5a4dd27658cb425198b88bb2dde50c40a7a4767f1913a5c90331040ad49ea86a79385a88153c645f96b259fca60705)
(br 92
(k 7 11 0x1214647da1645e32a512a5288bcf497a7a45c4bc0e96b5117a5a5efb2068b90d40ca9c5e7a97c65020f696aac13745d9665408a544bee432921624c8312d097909e5122c32132ca5f6bd1de2169d5e8ef2071940893232811f61bc932de12bd4891314f031138489d53af6621033ba749507d9ed0bb0af44b92685a943ec819968b4b8fb2072557a064305)
(k 7 12 0xb70e69377c142ddf642d295f8ad13a39ade0abd121458ab2d448557297789092294becbf5ea645f9f63a8b52fcfb8e97a47447d034c89bc752f51d7a52afc32e5217a52927299784598c9b9d440ce6992ac5593665a946586597a4e3afb9082accb8ba9497893196a548865cf4799974b4bd0329037926a781c7632a9)))
(br 121
(br 96
(k 7 12 0xaf40ad4bf0955a97f1d207050ee49a1a63a062550312f8cb1d4243426c8fa8e530311993b1d6a4c52906f958938cb1d038284a63f172628cb1da60ef0d31ca908fa8e53035fa645fa3eb2996266bf8689b927a691f94d74548f74093745d8f1d093639498bcbe32a5)
(br 132
(k 7 10 0x2a445d3f54c7451c9bd753f50c148ea0ab712a8684b638558de54d050a414d327eab1522a58e1074186afcee2ac4bd8ed30ab2e58f0549828e3a4ac5c398fe15661216959ccde5fb1d429906f34cbf4c86f34cbf17ea9a090514154afc6997f2f988af216b715ed30de2569b9cd6ebf488932dc1ed4189a2e4ad378e9bc4dd264dcc737cbc2e8de274735bafd42bd)
(br 92
(k 6 10 0x10b4bda6bd25f0512b4c8a322eab049cbe2e85a866e45c4088b31d42a522e9969829656c740e0b2911755a5e8292f207054c89b9ee8ba3c51c7cafa3e7b0a163cbd4b19)
(k 7 9 0x264a505d0e6793de3a8120a414f6414a32fe3b0310229c8ebdd324752f498478dea73dc5797e7bc74459272f52b1c5052f408579ee818e91f2fd2f1ee47cf798c740f2934788b1269d0eef7378775fd053215e7b97f1d15e9792f5fa454aa9))))
(br 94
(br 132
(br 133
(k 6 8 0x20c9ba84899269734c90922af1564dd4b0ee93508af2aca10ee9369c7ca08a1a4863c95131568313250b4e8e44d6ebf)
(k 7 12 0x3dcac2449d2e4f71303dd1d42ab2568d846cb93dd1e26b70a12e85fa84f626463a8425cbb17f37275422bd727b3783ee523ec774e91363a8457ae526173135bcbc24e6e2dc54e6e938e841a266f2dc4e9134bd8e93a088ea8477a2741559394bd372832b142a88c72ae8313828ab264578b949a446395649a85a717))
(k 7 12 0x1bc93057c1e82ab15e4fcafa08af8e81955e9397becbf0a557825a64a55fc2ca983c942932dcaba58d305d50a4e5e0672bd26fb126d30de0de9524d5eab1a615efb34d272f90829e3ea12ac45e3e57b4e162ad0b14e7d9253ca040c72ec94f2a107da16932a6979bd5e3ed2f42d6e910af4993b0fbafadc578de839071a73f2be4b473da1625caf15e63a4cb797c845ba161a655c1e4a53cc60ab9))
(br 91
(k 7 14 0x8b4350360ad44262690931484a5a6f2981a846093245a1a26e8b81afc5c92f848c1285260ee5095f774752f42c5ca4c0df2f5ca2e424748cb0449a16b90a8cbd0b89c262e45c49cbc1ce42c122e1429395c245cc4dde26ebbca414f3f94c748e93785a42475378c8a72d4fb26229e5692c750b94b042054e25290bbdf685ae60705)
(k 6 10 0x2a68b0b5478bb42d5f17039d4d475fb1cef13f63913778ef2be2e15f4722c54e6e2fe8e9fb1c89bbc57a262834777c5d430915e216af45834a168f102af8b9272631345ddeb9))))))))
(br 96
(br 124
(br 122
(br 78
(br 95
(k 7 14 0x11f2cca90ee818c708f20e7682c9441a6616207410c785a0725439e6a52068590e27b0979ac4979f6a389909991c960222d2d48c45cbc81c94265172785adc849f6277271195864e99069d867681a4725809254bc4ca8292c9e16504a09bc998fa7c47cae9f719147253088313292a8e4e2a725424fb3991f149458a99cc8392c9c93a3e8c8b792cfe06093d4cea4cc9576cf)
(br 105
(k 6 9 0x3cc27c37ade4f0543c3ce1b3313f23d6e254a34649dc153e2f49fadc9f91a1f0111e4f84952a9f9390587847a2cc70deb324a8ca7e5f0b)
(br 80
(k 7 10 0x24c3d93348d0e2a52749cfc918f649aec97a1e77897a1d1e4144954f019f91712abd12648d274fec3055dadc4747da0b254645dc86ca16e2552651cfc4aaec8e4b4938b729e3a2de5a2152790a333f2ecbacf)
(br 65
(k 7 11 0x9f45d2f12a58b3c9799e33e1b0f05da1c8fa8d4a3ec5d14a9fc848723ea34f87798e0ca612653f3325efb0ca48c5d6221cbb28c409572bb3f49d3eb167c6421e77a7ea72ed7a42c3ce4e5655155e06a71debb52891c25173ec165765998e6f58858cf4918a74964f012ae93c2d3e45d2f49c92a333f434518f353cdd9f05)
(k 7 10 0x29c9b16e58acc4f96e40cb14d901598cf2d73d539349392779a0640d36a5123808a52dc998590350d9e12a7324d628f0ee4786d1dcb3328b31de8f2caec4aa0a11e4dac44f99e9517667c16861cc93978bd2c4a39ec81897d1ce651a7c29a0651adc8194739b3ccafb)))))
(br 99
(k 7 12 0x10b12782a9c8c9a682c0453ab48b9e625e932fe3e4652d1e64946d435270524abf20a8c92f3ea1a24b052fc929d65ad385849cb4bf092c764f0580a948094e47d214bd267d90b69927127250a129e4f0182af424e2e223173ce6645c97a4cfa10637c9d0912d85c5e0a1f57e25a1974799a7df6b1)
(br 134
(br 88
(k 7 10 0x26633e7f5d23e77d2c30717aea944f9e6858526ba9f99a1419e8353a1247d2b1072722e84a169b0f0a88b320ca5aec9d4e12742d362f0525a25a4fae879c8e12bf2324aca8ccc4994727a688ccce22fb)
(k 7 13 0x10f09f6991724e9382852c9d7f0b0439e73369946272a52dc26d274a94a2a57a28d6efb246938ef4a84fd2a5124657e4e815b8f352b4e7a27234c8347c9c878fb4ae722548529448cd34a94b6193cf60aa71178792345df621d7e24685d5c85ce60a21d1748cfb2829eaa29cc157a1394abed6ebb13d2d641a8e1e0954d96f3d7d87dab4958399be4e5362e7da544d6f23ec8ea4ea79ea160a1f6952b57ecf))
(br 155
(br 103
(k 7 10 0xae8c29b136a10bd41893c151979a9c284c679adc4b55d2e96ea327a27afb4150a3ec84afcaec64fa56a04419175191d4648ca0b27b28fb65885a844295b059ca3c5882f62eb10bd9393917a36c9e16a72b60a2128ba6df64257e73)
(br 88
(k 6 10 0x31a148b890d75365194e7d22e42485c5d070f1215e85ed754e2a33d8b84d9947342d3d84c144f64626c5198e2e24f4d4bd2628f031956efb039cf4859033ce7a7d2b612bf)
(br 128
(k 6 9 0x2fc90a0aa72baa31de48e0a105928873cd4e6d17f2d32a9496896a3b254a8a72849eb4d0a0fe8791ed33eadc24cb727ea7508929fc92adc82a9ccabd)
(k 7 12 0x17aa122e4650e246bd3ce42142bd17a285e7218f8f304fd0f369960a9b34c399e62953654af4818657d90f6990527e7323d42b79ea9c5397e0956997e4d1059e893125a6932d34a8fa8f5b882dac8295e795e841c6447a84ae97ad324e8ca4abf0c293a7249d17a8c14308eb2d22e23caf15e53a0e0a23d424957e24abf69cf54b0b))))
(br 71
(br 176
(k 7 12 0x2672334c93a2f0520a8ba9414efb588d32722c4aba9e4f059e89f4145bb4e028527a4161680845d2748d4f3d2468c93950c9789529e4f3d82c2d6e23a8b86f93c1445e0a956784162f3d20b012468c93982c2d4a6d0d39e84bd6ed32fe16808bf6788bbec7d90225e93a667326723aec65627d19e3ed62ad)
(k 7 10 0x34ca12fc87923828a18bcf4126539be0a5fc0424d4249d7e69c2c8788791a2e5d8954f4d32fe160d6d32fe02b71092a3174767a3c83c8a732ccb3d7d8fb5fac4254de22e29cb1939be0a4642c6332f2a3177d90b0ad92c9d7ecf))
(k 6 9 0xfb13991c14d31a6b709b2be0a6997e5bc2c5393d29c269be0a14e4d9e4657d92f5fac4568579be0a4151914e65232797d9254657ecf))))))
(br 130
(br 92
(br 103
(k 7 9 0x4a449ab49d27ca70a13f52a1269f4689f27a93569044793e32c94c0df611aa12751653d7c1f69f4a853176279bc8b1169f4685d9dc4d54781a7c3ba32934ea0c1fa830ee959bd2a4dd131261bd074b10b9686322e7a8506f4189549aec9488b9ec0d1aaf)
(br 91
(k 6 8 0xd316657a34a714a27a57a4d1a15f3d42c2c96896c9d2a0df2d4692129b194f52d42c0497a7e48c59a849ea1445c0ebe0ca8524c308ba809dd329d)
(br 79
(k 6 10 0x1432740c55d2d3993d464275066123299a590d1272593a070b27a8684693b418c83f6af2f15e49d4b49c2c2750651ced2392bdc48d0b9689d07f91a172d3092d254264ee49a7496a364f01)
(k 7 9 0xfd1ee858d68d1064050d464de5fa745381fd06bb318a725ebb0bfa38bf2ee5f0118e25a615f94f0b3d885a2c7bb2c41afc5090d4f50aa724645d0b27506bb3792f45c97a2e8f0a6969fa8b9fc93927b793d4ac65c665e879bd26a5))))
(br 134
(br 82
(k 7 12 0xf74a5019f84ecee4e40420e830b96c948790b459013dc43aec4191949cde9342c5dadd3224f0124ebb3dc56c2e4a12646506215a73f43c464de6990649c9d4f5715d4c94ef30b734e261a6872de1e093539c64e49c49e8e9f2ddf627a43c831bea2bb0319272d1a6cb9e88724c96996631be8eb18b831d17499a641a3c7988f499a645d069f2be1739)
(br 94
(k 6 8 0x4754ea0d5c96bcc858ef34c919a6b79f8a39ecb79390b2a6cf1370196c945b85bc754e12329a08d3226b742c85c064a1626f24c5d99e071a8c7526cb05da442c8e31da8ade2f39)
(br 86
(k 5 7 0x12d32c938b88532c937dac44b5f68ba4a29c939392724e3acf)
(k 7 11 0x5f8eeaf16e9927c51e1687a469b1ee2bc85a029f4984ad262bdf71d5889fa72af679c42c49f9d90b2c4cf2ee5a2c451b3d96650bf069ced4e2af275fa7ccf34893a7c1bde64f8bb1dd6f2d0b238a4d2234c6793e5b92757045cbe935881c51f2746453d453f3b8ea742a8fb15e53a7c2c47f2ee5a57add221174995f3f15749c9c5b9f60ef3b8bd448b9f633c67adcee4dce63a95))))
(br 128
(br 125
(k 7 11 0x6796e8d25aa51763bd3f539275b99ebd14e67845af56f3719e498cf27d1a4bd2314f375e9cc4de7a969278e891ce493a6e91cb51a4e52d52a3c9c97a28f234fb1c50d765389b5e8a312d528a75ec8cf61372f499434bd2d047c7449e4a90a96c33b4f84f57b274b56e9d)
(br 146
(k 7 11 0x4854b17a909bc29ca1678a127c46adc4f926a54798e24c49a8e34c475a7619da7cb74e8499612c33b4bd3e5ba74c75ec9c9c89f36a5a15eb727d1a2325fa7d3a24c4793a4fa0d4a2dc48a4c27d06a55ec2c4b496a349d5b8bb06f4798e4ed2d3913a63cb54a13e52ce441cfd3d18e4b65e9b88727cb79fa6d7b23)
(k 7 11 0x15e8ccdc4fa73130a1328abadd3a27ca15ec9c4785bc4c9488a9bc8c4593f0b3285f934349953a226919dc9b2268596e26cef27e46655e88ebdcbb2744649b97a4cf307350d394fe5249c32cb5391ce6eb715d948bd9c89b2fe5b0bb5a649ea3a44c47c9d1d5292324690a3b37045cf64e908a5949949ca7e1be6ec75e9194753d0854fcec9ea8494a3a2bb279eaf53aa7)))
(br 140
(br 86
(k 5 7 0x93a3aa711d24e2e27c937dac44dd4e21d7631d03859eea50918b9375392f4fdf6cf)
(br 78
(k 6 8 0x494852173b1e6498a54756e2fe164fd9f0310a1bc52a3c9f0a720d22cf8199442d228e820cda45d6481a4e90a447d8f79294e4fcee45c759ea1)
(k 7 11 0x126859ee32c51c0caf6790b3dcbb14628d96cf32894aed0b1414cbdc1bd1ecf50a3465853a1c196ae9fa6553cde7a29c5d93f2bc36a854f2332e5202ed766f03858932bccb0af32e961a72f42e826f0418c649a3cc750a64658438de499b49f4790263a9deea5)))
(br 146
(br 103
(k 7 11 0x20657a3494af45e893206b747a841bcbf1fb61478498caa117a49a9c3292665a8caf9b94b4fc8ece4fd94a5416c77bec81afd1e19657cd457a047ea4e939bab48193e2857a0de932126106f24d42bb17a7327a4d67e0de39afe4f0336881bf44dd423797f278e8bd206710ee4da85069d)
(br 133
(k 7 14 0x9d18e4e8a547a844f8a15291a28ea70ef43a941fd4ab727d7a294b727d3a6510324d4a2466992681a3cef5b93e57891adc3796e59cbcaf27d433d1de57846b1d3e23cc72744fc0d4a2bc4fa849b93a835ea6c2dd3a4b4af40d4a40caf4a88d11e63a949d50afc4998e29c3a94d032064091e639ec93528398eac72753ead)
(br 123
(k 6 12 0x4ac63a7c4ad262de9d31d3f3b18e4e851871699846f52869a944e9a6931a66f5ecbc3bcaf2fcc24e98e9790e55cde1849d136c74f89b0ef538a5bbd3657ca4779a61bd369d12f4db1d7b23)
(k 7 9 0x10e810de34d0e8f274939273bd3abd1a64ea7c9ca4e44eae1be061948f27542b706d91877c8d7a27f03246bd5b8870ef5ec8c50a06b74e8d31bd472dd2f49ca49090e2351e2f44749edbd42b74e92f17a8724c89a0691adc919264bd235ba8652bb))))
(br 86
(k 7 11 0x2949fa0a9c294b19c9398ea5623ab123acf9b88eac49ca6ecfaa8818ef65ce4fd13e679268f2745894e32cc64999f379ec5c0e73767ac20cfa98b124c2352679b3e6f2b04fa3c67cdd1b139ec24a8a5a9c9761394bd627b0ef4ea7c8b84b51e8d9789f4be4e939e845d1d13649a767b532568e89d90d845395e49cdd9efb)
(br 80
(k 7 11 0x11d5291a1debb1dea75eca457509949174751ecf0bb1faa7528a75b99e15d3f54a57452bf56ea724ecf9b8b721224df624ca79baf4e612742d9e24d6e9510967a347ba1642c5ba1693d74fd53a951e2275d0de3fc2444eba40d0b84b3c3eca74889b94f2b0772ec4e128eadd3b3d)
(k 7 12 0x34d379c8bd24e4f132463f449a964f790a59c8a57e8cf21d0b083858ca2eccf24e5624c6f53d851e4bcfd5853a14afd12624d62678931bd4f399bc5c85a5e8b879ac49f11e27c8113e8f469a6930d324d1e40cbf4eade5613b2b16f291632f09f41a4e27090cf24e9a25e4996e5b9489b2bc81adc40cde5ba9c45cb79ca5e93272cf9b91d4253afb))))))))
(br 134
(br 82
(br 95
(k 6 10 0x21cb747c4a5fb0b27631bdcbb088aee464056e3f52d85a64fb10e4b5278089d8d330cb420d33278593b42dee10620cf70b21d772514b4b4fe3debaf3)
(br 105
(k 7 12 0xb98bcf49ea263cd13106899de8799a7445d29898aea1c8b93927757439e68524c1946f8ba1ecb9ea9c93a7249eba4ed297d89cb2c4288725a7f8892643d973d8b8cb085799fc185e665a7cef99ac421d1e45d3f0b047a1cbd8586f1f4a74ac53996762be379194fccde6f7)
(br 125
(k 6 9 0x4985dcb449d2d2a4a5015193389c949e8b7998b12ee5b1111e1475898d3e4a43597616d62635b84fac53d4a62f39)
(k 7 12 0x5893e2ed0e32c532b6ae8884f9ac9d2c5e73309d1fde62ee23171295d89489b43d2e024ec943de820efa59ef291ee631de65a1e660659853e52c65bdcdf3379865ac431946bb27a9b8cba5a4e2e1e63cd1749879d7527539175dcf41e75d5384fd3388d762eb110e42d323f62e2bde74b2ae52de6f741c645ba3224cbb568b79c8ad1bc89aded60cb24e972914649cf62f0f))))
(br 74
(br 95
(k 5 7 0x49467a5afb09f3d9e71f0fb4f879cb56e5b152296f74f89d5b896c94fb679dc2c5e6af)
(br 105
(k 6 12 0x21493040d7cfe8791777b2c59af4308ef928b142e2e24df6256f78489332d4e9f09d2c48123b5722f2d4293f43c27c5fb9c5d274986b2757a266852f45d61e93958bd3284b6669d06b99c04eeb7)
(k 7 11 0x13692c042be12b10b792a2e84aec09bb995acf12689aded627ab784841ac4a8a4ccf0835899e2cd6e27ab729d2b49d362f0f0a73d88bb2c7b588ad51d172f526136a724e7795a4d8cb32ac4a392377a4f014f88510a3b927392224fd268f08ed455a4767acb6782f4ca3bc4c1764dcccb62ecee6309d3ba8c958ee4d91128f2b1dc9b46a4d6efb)))
(br 66
(k 7 9 0x4042dcd643a748ea12b11622ba48ac4575e6f746c648b89d49a46425175896e11b130f29312755d3a8367c3c1965baf484a3acf9e87b24c80a7cb726692b3e2624e77af44799e1cd3e49ab562fb1ee439131133ea1d6e58835a270113ef723a9d1264fac57ad3)
(k 7 11 0x17ecf1172af233cc84b2d624b47dd1d1167ab4136539f67a1769927c7da9e2658af433c679dc4ce329313ed30994253e6789f0a93ba65e6bf4e89d0af32e6684ac44049d32cca9f058d5e664b612cf46cd48084d95abd5d85da1ca34e89fa4e7785baf53a56c4ca37d8518a327e875ba742469d77af5a624614669cedee85a3e9d042d332d4eadc8f91f3eca3cb53a1029d56b3d7f25))))
(br 126
(br 105
(k 6 10 0x32d4a4ac5c4f5258b89f898e69d22614265a544a6ba32e7aa58ba9c27cbd95a2627d3b4be4a27c9303e9729309b30a865e4cde6a58cbdc4f5422ca39adcbd0b0d2d4732a7c26f5d1334750afe4b0b)
(br 95
(k 6 10 0x3dc9d12526576798b950463a264189b20ca1a6e8781c9616a5092b1c92ae5ee24b1f4ea7c81a16b704aae53247c9aab6120ad27e172d13f1f09d2a8d656c0e4acf)
(br 140
(k 7 9 0x46b3c4e93e679d4277334e8991bdee1334e9768d5b8812064f937658af32dee8d67c942bcba6584cae63e13e834e93d4a4ef23e9ea5222e79ae53e835381bc838bb2d7612618c6397293508af163949bc49a65072f14e2bc9f99bcdeea5)
(k 7 9 0x22ebb14a17649a957263c7c294b75dbbc2dd3a173175d84fae4c72b617251495552a14f47147539ee6f0ad929654953a1372563a4d7a13a950e6539174e87385c956e1d447c9b6391347a4c90a2651e7aa73dd4b37))))
(br 94
(br 146
(k 7 13 0x16e57ca4c71369d0de779011370b6394723e7303d9954e4dbbc5b93626dde9d15a13ef74db1e4616e4da7a85a1c91a5e678cf85bdc2de2e48c8fa4ccf2de1247d2f85d1c8592667ab4216f74dbbe6ea10539267367867a5f0950cb70cf84bbe524058e3bc9f2dc4d96e16f0977a553afb1268092f8591316f3f1ef2f3be52294931ee80a7c0f7232232f7ba6d8e26c8709f4ad1c859ac89bbd3ad3)
(br 150
(k 7 9 0x25226d3afb14713aef8b8ef34e1233d2f4dc9d7dcf423e95a752a22e77ca4c7aa89512a659943a8cb3712a9d9ea845899e4998ead0952e66510f328652966e63a6d320ca31d4a3bd2aa134e6621e97ca44bccf4dcdc4fb1df701)
(k 6 10 0x8d554d31279e99639bec7d8d33ece7371497da743ed8ead1274dd2f2549789b9b98f5526e4aa35f60de9f93e8527e4fd549569c049b9371552a1264da958e0d32de7a2ecb73ba553aa1)))
(br 86
(k 7 10 0xf323cc71090938cc5d1a22e7f23c18d1e937d8fb5fac44594e29c58b1c9d7da7c7d850cdcbf04aa4e2e9bbed1e2fd3acf0af859ee3dcbb9187ba3c3ab1d4222ebb7d90b5f8a148c4eafc51d3b4f54efb4f824cfb4b4dca5849d2d3a24e6ea109b11e7520665a0431a0639a7cca15e81a049346bec898b927489a068f5d911103035190944440a6a93a3f0339afd9f25)
(br 128
(k 6 9 0x3f95e97becbf2667d88d26e48d1a5fc9493becd68f1327993e4689b29c9f7d97e9d13e26d4224a7d9ed7ec7)
(k 7 11 0x13345c9e89ccf66e52652fb0bb24ea71469d7d8a73dc9d69891bdc9d5fc94538f37b84994e7bca4539eec72d844ebaa72ba933de6e29cb128cf720c7bb4c5b9e6bf4e8f754432d627ba3c4993e4cd1f8b9e69d13a3ec479262ec93a5c5d967bca4e31904e653134f54e24669c9494c65ee464d3232a73dd8ea1))))))))
(br 122
(br 103
(br 134
(br 130
(k 6 9 0x16a694849fa4f111063bcb75a9e69084f8d33f16a1169f29d072788a242056a9a9519b881d467f1914a4192743d6b26e879bc87a16835390f0834faa72742d6a09ba9cddf739)
(br 95
(k 6 10 0xf316a12aaec8d3284816c7340ac409a6d91a66334d162409194ca13350b53ee924853223caea0cb113f4ceba998cc744663e28e4e2333f24eb59193f7d85da65492aea889fa4c666711)
(k 7 11 0x4750b3dc8ea744cdeea513628dde5754a2769f4eac41367998a128e846506b18bc3c11958d36461e521464a396e4f54b398e89c9e43f4f33d4849fa668cac43c8ca27e32f788bec918992725ed444e52a48d3e52cf43bd272de4684851a044ed0291a7e32b1a684c962b70a558c649e947398e91f3dc9387327e66b1058c6666fb0ef4667e0c61cebab193c8e22b5)))
(br 155
(br 94
(k 6 10 0xe6b75ac2c4bd0649c3d0509930a4e14eb539c047d917878f3574348f27382c840a739ad6162175d49442d4e7382ce44bcb77d84493a48d626f15e5890b4ea0e0a2167ea9d6a0c29b2754309)
(k 7 10 0x484652427e9e4b509e3c93515d460e6575074d58c648c8af20e13051194265e4650951816e4f97a1709828bf13b1d14e5796e4253f4ec145762e8e9194e60aa590a2c2060a416424745ba1699106b1414978a518d6e7ec862e950992945aac62e08b20e32a58583dc84a58369069daec645696b391363990651c260aef))
(br 78
(br 140
(k 7 12 0x2fe069f0ef30cbd0b10345d654084bd3bb7984bf20639ad41cc8391d953eb10b1162b52fd3e284830a54191655d32bf2c6071d2422648151976243035288113284a7d622129f24aa189f2c509abc0d7f35097bbc81a592124b03a192516aef1f620e2e13f2581d467f05)
(k 7 11 0xbf21687a2eb10d24c887a8c4c96ebf458bf132b54f92b1d21640e467d858a0c9322ebb1970387af481a2e7790240cbb5e91d23a8bdbd130523a5f83f63b177d8215f72f4961e3bc45d0c798fba1a260b210bf9a90f3ec3993620e7e5dc8d7a48492adc45e7b0b25e0e64fe066d25e8392bbc92a5ea9cd60b09))
(br 71
(k 7 10 0x3bc9a963032070925a3de32919035fc2c528fb29b1958c5c95a2e254a314a58ad4fb1258c81ad6b01466aebf81c74568b52563a12d1b646ef809233ec919f6a1127529bcb59c8a51514054a6d26aad8c93d2d4ad16a284de6d84c1415b195f90b091ce491a4f19424db05778992c41f53258c2c5a97e8cc749189ec8d199f83696a56ce51993c16064749942451c6410319a8a7b050ad8cac62f61)
(k 6 10 0x242bf07ec862efb10b9891748e12b522e97a16569fa589033dd1717f0ba6a6b192429ca322d6121e53924a18e7b094655e2243c9133909b3796b0916a2d69a56c64db05)))))
(br 121
(br 88
(br 95
(k 7 9 0x1034342760686c644661b1128246e224455220663cce327d18e31e2226f031069ba66c78cad407d21ebab38d8b34e90b0c28fc8d472dc2164251d334febb1186a6440ca99b9196389b8685053d40a744dd1b4353685a54924351b136548674acdd6f09)
(k 7 9 0x53aa445d3e9d04ea7e66c72669b85f4ee3f0d21a8c8bd435213c90d216bd13a86a0d324dcc784c148490981919146b7868af4448695e5bc252a2133729caf5e88ca0c91c6c48e9284841ccd1f8cc353e2bc2671941a7d8eb5))
(br 128
(k 7 11 0x4595281a6481a949ea5e90a0a0fe84c856e254b51170553af40995faa67e34cb74145f9a65760a992964226e9527a48e5eb50954fb4c4e49fa66bb055ec6c90828d3ed313ebf09f5fa966a27c5f96aa516a485a613ed35fa663a132b32429fa7e0a4bc9523ab509990b4c4485764f214cc157a9d1a65f96a2fe222d60a29d052fc3d916b55289097497ad44a93ed30a79cc157ac7)
(br 133
(k 7 11 0x27c25e9f4ea1aa50a540c97af66e2728ca958ea111926ebd5396631e5e294895788ca753eb509792b354353e25e9f63b4c52a060a59bce5094658e4661b0521a9b8c72129d4f84d9069d4454a09f3a89f4ecd49bc0c4ec3532bf)
(k 7 12 0x4bd360de9b5a907435a6bd23a97a32a514a3f4204a541c656a435a69f054a0d324350327c3b93f1952afc2562e638d33f9195791934d3e34d0505ac363a829171173fc354a2570520a7f5ed7c4157aaf24693a7e7aa7040c662e1214654ea52f606485190a769c46361a6bd17e990995f9a7211fa28cbf3f53240c9f52c653a4e42d490d057a0a79ccf5214fb4cbf13b5450216aa32fd3252c661b1f))))
(br 94
(br 130
(br 132
(k 6 9 0x3be829a924409538d93746d6243c7f3bcb74ecf477aec54e5627c9b98e9b166ef18ed3978a72744dcde46f70f64bcef439064e48dcf5310f66993741c949a495770b)
(br 156
(k 7 11 0x9f2dd232825baec91853c8ce615f5d34c979ce3613f2746d2f63c04509374489ba4c69cec21c6f4d93f23928579bcd31273bd427312f4d9665793e654c89326e1e5023bc9f39c8d4ef716b294af29c81adc81a4e6e54e3627d1b49e1a40c29cf2930954fb4d8f0b)
(k 7 13 0x39bdc4953e48d4f012ec7b97624e77aec93bdd0b46c499ee85b1ed27904f94e651cc4dad56220f0d5d9511274eda61634c2ee7e93c351b88837c9d3727e2233faec6e0245c8da9d0114e27c9334c9ba6df6f721abb90a241cd279897990832cc52116e77a75764351b2469b8e65d89327c6f9389d69c85ee26f0f2d3278587324e24b27ae8831fcb734e429d46e0299)))
(br 133
(br 105
(k 5 6 0x9543c45cbc9792f5b90f4bd0eb312f49b1c49c84c7e7a5065e24ac7435ee9f)
(k 7 14 0x195636b29484a749c841a9c939b8b38d9e47793a1ee43a6cb3282506129d8782948914a612753663a1c3992f63a4c77a5eb79ba848fa4e2bcef4bcb6435060a78693963c7c4d90d31c792950e5bbbc63a1aafa5843884a736b3f4ba52a6c81a9c41abc97ade6e21c77a9c1cddeb71033dabc869094ea7e4614e7b22c41cdc22e731b06149e9284a761eb5))
(br 139
(k 7 11 0xb125e9d137434cb46d4e7921abb07e9cd4e1cd3d8d87ea5e93638a0a1d2f10e5484da1cb72ecd3214253aa1106499361e5525b87320c236b59bea29b0a92d8e62a27349cf2935890d5dbec445362544d8e681a1c9ec253a224779e47ea4e21d13111de5b94b7e8b79ec254e11177a0c37a468487388a6d62b5)
(k 7 12 0x2c453bdc5b8f2fb0b753962b51365bb4c538b749c9e9eeef5a909272b5879470632a297a8e734fac418c9ea92734fbddf60b50da3f8e6994f50f0169c6c7ba462a454cfcbb13e27d52b10734fbddf624c4fbdda70d1ee588874482c553333ddf624d010a1498fb4fbdda6c7))))
(br 91
(br 133
(br 134
(k 6 9 0x464264a724e9559ce44389f588af27cef9189509cd5d13052c606b511d4a91143a0ad30b15aa8254a322cd32bf)
(k 7 12 0x11b2544ca74444b125a998d89924f414eafc11e954c90f254535373d8e6b15a893a1e9d14a2649c830d76325654d849b51f378284ea6ca9a2c275172720a589321fa9945cdd7f0309d4de062128ca756621c84a544de322549d84c154211e9b20a11e9f589cd6b172225285293323117031cd6a0818e68f969099ecdc25a999892d133258494b8ca760aef))
(k 7 10 0x2fcb558cf42d57e6990f77c0410b0f6996a2fcb558a042d61e7d8a927da6166bf12a77ad562132bf34c7ead6031b2467d923699761327dafc51e461ce361ce4eb558c348888ea067213f1722f1b8490d1bcb513746d2b090de1cd6a4349d4c91b0b51bd2a9d84d1d620da4a9de9d1033bcdf0d5d89909d4c94f1b23629c4fa653b210ae9329d91bbe0305))
(br 130
(br 132
(k 6 9 0x13746c811179ba36950958585f95f4742e6e63cb442d2a147399c53ead16620d214f8710de38a0d024c454e172d0df3522e8dcf52a9d)
(k 7 13 0x96b1c29d5a2b58f2108f1f637c353e026d4d0d989bcb5a9c88a4246d0da8bed2a29d5a45d033bc4da1677c356a8911e8d820d3f271fd0b3bc98936859deb52561a17e41a7c37acd3a9907796a9d80877c9c6395a1f7211675d4ecbc5753f237b89ada440d024de1b510ef9a8bf126af3bc24d1ec79b8ef31cb397d761719))
(k 7 11 0x1033bd1722ea5152599de7d1521f5df37117549662ccbb1845dcd5de5255150c9d933574fa74534994eeaf0d1025496610317085a6bbd0310977a2e9d41c3c8193e6396610f0d0df0331c13a86985069f9989f13ab313a27d1f0314126f19aea5b0d4c88dacd0331e12bf15e4452a2062e5ac37a3c5f95e4251e818184ca9a43a6dde20c41bbc8cc0c48e92267511073b8cc353e11fa6c0c4f86f479cd8eb5))))))
(br 103
(br 130
(br 92
(k 6 9 0x89c251114a1069f4e86595e49bed2b211262ed5e4651141c5c4b6262ecb729c82ef16a29cb5a5889a3292cfcb613eb522d7e2533f7d87b14a4a9194ea7c206328d42d0703)
(k 7 12 0x1034840e69b5ea07294242d66210b5e91d81cc42d4651bc835ea072594a542d62210317226ef8492114e44506ef13753902216a73996f1f6bb107274eaf44ea3a4193f7d90b4756b0398a24204937da22484bd23b0398844e8e3eea632e969f2269bbbc4951abd84ab4658a9cf440997378b893a6ecb7791709d9ec9c29d0629cdf430a5a9953408592053a224b594cfe0719))
(br 90
(br 129
(k 7 10 0x4fd574ec7486a162fe3b010b954d4d8b8992949d8ec640f74796a320f7134f493afd731108fa06320a52669228d0319ac90d2545291a13a7b23503193ee7a073408895ea9c47d2aa3a5851a544693293a2d7f29)
(k 7 13 0x101297092965f839afe22b909f1cccb28e96147251473d94a221475d0276b28328d4a88a7c1cc4fa0cf222283898cb44546818cc5c28cf38c8659cd279a91923ebf14e518af28d1a1173749d4b3d0a32bd023bbde5222c89a3e939ed0b11328c83309311f7333991f93a7e230d0cb9a94d8c85b20cfb88bbc3de1a20ca7809014c529296774a8439cc39a74af08e9cd2a23a831ee2623b3122f29a5a9d12bd))
(br 95
(k 7 11 0x23a9509d8e9d489a1a7da32a512a5293e14b2986cb44a5350f33ba961a11b255491d133354fc7c5493e2667dc354a17286a65330734dbed2b1111f9a84ca0d278588c93f80d5c55e6222c83294fb496329d8e852cfc52ae62249422d7292a3428d321f6a928d1a951252e6ca86a965303)
(br 125
(br 136
(k 6 7 0x1528189baa9949788b2e496a7b0d2c9012670d4da944490620639a7d2f3292f4341526531c6d3695)
(k 7 11 0xe725acaf440d5952c642a4af26c54cf51a21a77a3419536bd7b85797a40cf624a9ec5d1a6f1265790d5ea6d2a2a44d98c32ddf192321275365c5c53a427bc34a5a428c8a722e6f9ec0d4b29029ce647d55122763226e935684793b133de4a20647c05195284793a6f13a2c84dd4e73274de892b449a2e274735ea6d2b1d))
(k 6 10 0x1252227513b81a2279a2e3be5e8e90d2e423d598ba3a88a9d3ea511d3a917196ef40c819531d9284cc99b2dde1945d13332b2e0686ca51d1220e359c18aca52a332c5d4a8d)))))
(br 121
(br 90
(br 128
(k 6 9 0x2528ec0c5998e1be0640c8eb1d4257a641be0622d8ea505fb1e3a4348cae62242447d7eb99aa7c84909b08f74bd3647caf4bc97863cd5038e9bd12bd)
(k 7 10 0x13d14e7b8bd44d24c714e0bfa4a25324fae434d4e1cd0344c348689f53a1627cbd17b0da5c249e9722cc4b692958f89bbdd4b2a2aea06a5afc5fadc7ba96a586ca4aca22206a340847e06810bf94c353a23ea521a446662233d8fa7d4e2cc579374bd4ac70c7206929591186a7def19))
(br 130
(k 6 9 0x1034e9729f084a4ca75c92f49c4c97f03988932bb2b40e332904faf50398c2c90a8284893a9d090a5db52a99988a0a7c4fc8497837a4e6e1432fa5b1e32f7)
(br 95
(k 7 10 0x4ac444a941469bc468f788c2415281a74ea2344dccd2ab710380901aa8329130d21a40ccb012e66a4d4a92aa2e5019ac0d3a0a198a1b0b2229abdc0f6c78e8b92be6b01103809034494b8694b7bca52a9918e5ca3231d038087b2970b868869848caa480886a32834ec0e66a5)
(br 105
(k 7 9 0x202bd1175b98e222ad4f9015e9d4808a728d7229689146ad4f9012247bab57b35094cae3a4c5010eb0923e80c753e47529217312531f2368fc05322173111b4cc0427e03095ea54888949863e4449f8a78fca61a45d2f1ee53a7e32a5)
(k 7 9 0xbd0bd8d98e7517a8491b4c91f94a5463a941b4a94692a252954c9552557a18f011168ba064ad8f2952cdc4c91f4051a20cb727c27eba2375554a34ea29cf71eeaf2068e91746c7c8b8934058e7bcbc21a4ea0e662762e2424ea1a8353a7d4b19)))))
(br 94
(br 130
(k 7 12 0x4248925f51084cbe629d21234d3b1332f0c72765f0992bdc2641a641a7cafa3a6e97c264a15b092648918f2f11224d8e9f98c2c9791d22440d8e1ec7dc74e6a1073509132f4987323a95206895b9074be1625683a4cb71ef2f25f0b0f7979264be16710bb97a1640c819cd6e0e73f0e72f49a864b29)
(br 133
(k 7 11 0x25263d2d2f27ca5a267b88494e4c8a69344e3e2ccb724e5f3715e978839689b08759cbcaf9b843acc539371f13683a7e96b50955b917425668f94b1265b9352d662892b65e2650912a25612ad12a4350125f319aa253ed3)
(k 7 10 0x99c04bb10d7b92925e8980ad427caaa1a938f90d7b832a644fad602d3081a26ef5b81ce3631e27014f88da7dee12af7252bb1370197bec5a8a14e8254e70934e1a3bc4ea1afb5d93714b84ad42753e48486c2526d38f82765eb5037a4df61cda613b2f4756a950b534d0e29653ad449bec5b8de49b4d2b251262dd6a2dc9369c365317)))
(br 130
(k 7 10 0x10313ea113a8922284a5452ae449c7349a424752f23a951268d598b3779471252e51a4aa4c8c8509b4f64663aa781ca44494227444ca6061429d0a12260729779294aaec496129893113a27573259094b2fc5fcdc938bf9bcc6070b)
(k 7 10 0x3eddebb2aa4dc045f9012eca3c242fe8e978938ba6df6951f627d0d6990d5d886bee02a52322067a94881136449a61a0bf256530308981a4f0d80ad427d4a195074a8a924ab3166959b8732270d11212b374dc0d6a20e97c844a64b1712952a230d6991309e4593ed343413b2550acc5993614145a641d52a59917299bc0d7f0b)))))))
(br 94
(br 124
(br 126
(br 130
(br 92
(k 7 9 0x37c5c42e2f2d257290f784c844889f2fc698bf48bdccf308c722c9194848d2d2709f7bcaca495e33d07612060e2cf2dce6bf4ec9413e27d0620d7e9d1134ea9c52e27096786793e27d7e9d29c4bd264bcbf5b93e990bf1069fa3c261731)
(br 80
(k 7 10 0x1273dc858ef49ca4848ef14130cbe4abb21612f471e66f24dee3dcbb1de97a4d0b24a4acef5dade52731267b8b75daac21c9f454f73f93f1954e1bd7642c27e167ba532522b1325eef49b1c424a7a3a16256a71ee89a170905bbbce717a482dd77470fe49d7f0b1661bde626d2629bde4a9d)
(k 6 10 0x63bdc2fe1648ca49589f5f837afd229d1319494945c33c399ef494ec9522951ee294f72ed8e24c77976ab48ab4244ab56885a132910994a167316e4bcb75d82dc4d03227096794785a7485aae6289)))
(br 95
(br 146
(k 7 11 0xa3bcc8aa3e0e29f2dcf3a3a7413e9d98897d2c54ec33715b415289d4bc265a64ecdd6e0a1638a15cd9448c34869d49b9279682593e71286829da3c2c2961644c298639eda70b10d4dd36f3a3bdc2068b20d722349b22d522b4468839b91327f03456aa96ae522cf)
(k 6 8 0x28ea19bc5485cc4435ee436162b50d8ad048f8b94359e4a50d4a84a6174910b96a52a0c354a990972763e23e94d2d378592d4a51151def09))
(br 105
(k 7 11 0x14912e4950a2156f130a67996f0d04acad0d0b709b9799693a5c962f2909b4be4a898929fc9d9591316e12ab73f92f49cad724aca3a5f130b9959511df4186c5d131510945c994aa261dc86a253e28e9bc4d5e2e431eab3197c2c8a92a06f55c4d7222a894242452a428cb52cce1a1663b9369116649956b913e9784dcbdde26c9fa3a864af7)
(br 85
(br 123
(k 5 6 0x455733710a4a9418ad241bd220a733968a5456830d0e2509de2455b25)
(k 7 11 0x12671126a12b4858ad8b9de45c42c263e8902456f0d4962e2252d109448a550d2e3e8710b9288928679955338f6a1112b922e8494ead8fc8421b291debb8ba1622433a42ac98442517449be3e2749329c47e668b91f84a266e9509d5084b93b1f3289329d5a42c2754e848ad8bc7d121c47793ea10852de6685a2a8922a5dab68313))
(br 80
(k 7 12 0x12627c937bae44c52b4a8bb256b72969b92a7498849c5d098f8569d424d369d92b1c29d0baa84da4ca79292a8a8b711398a3a84a4c4263e47d2f85a5cca2dc97a4289a4c89a9d724544bca543c2c1be26a70f247e4245433a6e5e47d1589a4d8e2569505bc4e93151265b96629a561de5d4dc953a2545ca944594f1509b2baa0a4e5e8582449d378fe9ba3c95ef37)
(k 6 8 0xc713a4c612951328498ead085298953dde624cf3294f74c884a544abdd230d1ee47c7bc351142e6625612b9))))))
(br 91
(br 78
(br 146
(br 84
(k 5 7 0x7d8af69ae41e5263f93f12f4fca73343a84424e628ea1439033f90947516bf)
(br 80
(k 7 10 0xef2347f1233d84748cee9525289a1c5250e3f92f49c90a134739afc414e645cb3978f510539a467f9f85d20687678b34cd2377859c9c39c0c81c2d7e5b06797f4b2ee120febf8a86797f0919f218284cce709455df2b)
(k 7 9 0x329a72107190cac4860238afc164718282c8e3054d90121642e42257478a9c57e1441ee567915669859d1d7f2d109a4c152a9106b0d72b7d90949c90d853d12167cae0a2436122a90cf48acada61033f9cc455a68989981a2d7eb9)))
(br 122
(k 7 11 0x1418087dd0e428911637a447d9a62552f12b0534cbf488949173eca790dd5425d17e1fc8722a4fe425d50d84255052fea25047da54459f6bf8a850c5d41252fb3cca08cf2edf743909c4234bf849051437d994d325280afe4299)
(br 130
(k 7 13 0x425512443ec99a8a133108996761849099894948a54a4839c26c2a1057696a3c8515b092da4839a2b612167ab9037c56262466f2fd321772344df7010fb4a90120298a934112380931a8a42a7131818bb29bec9e90b0944847642a72429391d8aa065dbed095083f9ec8aa2c7322b495c8b907332c0533430939278a9be8248c80a629ec9d375381848589cf442cc61224696a4234c6f93c0532f3)
(br 138
(k 7 13 0x113091116715fc0455a564d97e95109141428d33ecbf3bec2610fba39de919e9478688b2ac8d0bfa3bcd2f80a247d92b4f4f34bda608b44a56d34a8730d646897b4d1337a2d7eb9136b08849225d9e9093ed7e1095f9fc4a513a6a1caa29a67cac7dafc5fc044de9b3d16621cbf7d867c5cfb4265761a3843d244ad85dea1)
(k 6 11 0x43cf33140435ae45c8ab206bf80a943bc77cc61612740cbba6c3df64f54d3ce2e2854d21612950799894208997becbf80880cb41bc7b90a12a14ac7449d094a842cb5e70d)))))
(br 92
(br 138
(k 7 14 0x92a84ab09320a7f50cac222ef55a248988b24d56ad0ab24c8b8988b2468d35aa43ce0a22c338e2934688955abc0a195a54fe2546b15f2b49895cbc256af35c4512d3142109398d68d549092ac91909899ed222061bc7f89a4418c6f448d612f49d47318de3590d3fd0495a4e510d68dafaa516bf)
(k 7 11 0xc2d333c35905255a70108b92882c04ab42c8449830a54fe2548599f05578ab34d0b0905d0fe2acfb8086367a565a12aa113d4ad2ad3202bf0ab28642931f61cd7ecf92852e132f21e1fe4650cfb4964301112949259083994b3ba4ca19fe130b25a84909499095695ecf82a441ac4de12a12ac6795e29d0133d16fb0af49b4c8088b67afe4aa9))
(br 85
(k 7 12 0x4b4f328339445331eaa92145f8fb45ca1a2e1e57943444a92bddf1508b45c829eb098792d0e654c25de1ec4de268b57c2c8295222a82a447aaa61e10e3ccdd3f0f289aa5de0a5c960a7d254226ef2b882c5cbe8957a4ca7037a255e21a92c8c56e1a92c5c495529090584c4e7e1ea404fb9ed4d23153a6c4c539f620a8927a9512af584d0e1e25b430494f273a1c2d17117496728a84aca52584c4ddebb)
(br 134
(k 7 13 0x88a028a885c5d339ca12d344a1443cd3448712ee5a1129292abb8487d94a718a9e44e60a3d5a65f93d2fe020fa46ab4a6a4a56afe2a445091a739455121e48abec57b4c45e7249517264e70549815b17424993cc3c8ba4b051de1bd5efb5da441cc6b8a8093a59c6a298a2a792d6296a28488b8ac4e1e44d234cc52e1325445f624c80a2a8969832c0480c557ea9)
(br 148
(k 7 11 0x29c1e5f6969947dabc5791552b4c1a63ee0af59092517e1851af584a6424b151ea92c24fe0f3210f590905455253c9053d525849cd76a10932549b225f6698f549459c557e17ea112525eef50c544fc9b9df0950909699095fbd4a0a124264a4e52542542404f54cc14e69108b24ce24053252a2a091c2542285a64557e731a65f9964a13784a84fb112d32fdeaa9)
(k 7 9 0x5097f2514233d7ef5112494998088ba12ad67c148297e19e79212bf5692d0ff0950c548a88aab4894693f1ea8ac25424044592384c557ea90a97a90f484bf808931ea890bf3fa862ad32428093d08b90b3c459a701202f519e34e1634cbf80c955265))))))
(br 121
(br 134
(br 105
(k 5 8 0x2c4bf2673f24a2fca090a38a7e561369f99bdc0d74b858950fe6b8a8858af27e7a854556317)
(k 7 12 0x2c4f742a0b2d1237ac245f8de14e8bcf647150b14b8b18490a28ea0c5484ac53a2ac8d1ee254b13debf2d22abf415229b0494b895afd2384856932970ad1c5238aa34f20bf96a945fbd44ad7e96a47154152242448e0a9920a714ed444167228ebf8a93723eab23e9724a4cafe5b0b115898a8c251558913282f7212448fab11ea11f449e4f72c6720f3418a9c55614a992831524a8ac257ea9))
(br 99
(br 122
(k 6 9 0x7921212799a02a190cdc406424565ed3127808a3a6e8493b2585c14496021253091b2f8a88ac9616bf)
(br 146
(k 6 11 0x2853a80cbc4dc50b4e121a70b09369942f754824da6a9808a18a8529c442e0ab90dea10af5cb4d3b611052ae1628455c2ca97b8a12ae2aad041a768e1239fa0cd3809ee0a5489ee16bf)
(k 7 11 0x224ad9197f15139859278ac14284ad908ad5890b08513f174251227d5a5fac65a4242fe8f0b82cc4908a1549a65f8f72c4770ee93a2289132bf968d326644d27a093369a24bf8a89d04f94f274284c94f274e99493a5e771214cafe0b01)))
(br 92
(k 7 11 0x7bc8cd31134467e41afc5495613b0b2a57e2acaf2fda7211528585faa50b9b8f7918bf3dda70919e575ee24af740453b3e4e13b25859256993d48d251eed3093979479092f15f4792c2e130523e47dee29c9788d18e3e970e24b93a2b5529f1110a7589ef5146abe460859ec9c5064f132132b8289189d37c4c489524ec7c1ee570913a20d53255f9274cc5797f2512f4b97e0e29357cada715)
(br 85
(k 7 12 0x1212750911f42e6280cb445e421e612f527a47d27a092e56c541be824de13050794f83c9254167e5f136389bc37afd3aa11154453e53937848f534c7aabe2eb124a1127aa7e4e8b9259f8a1c552d079498df418f93d4043ca4e8fbd52524f05b791f1054997c6f10b92afe6e911338085fc062a1e49fa6ef713faea2abf9288a9e4b12fdeaa9)
(br 78
(br 155
(k 6 12 0x4a97f314049889550a031d19e4267a17e9929e030516619ea15381bcbaa14d82b90337a6c1c552835fc9419e44a652e0d3286429ea0a7f20a6f33d3648467c154e2432512141a6491c257ef5)
(k 7 11 0x3d451e83252021431592b4c909154752180880a167a1425b24e6f34cbf92c147a8f584915a081c506a95064a4049528211a892867b151179088b94e798aa12f51532591885bd45fa4325133808a192c55a65042a33138a9c9889b50c24809ea990e2859a628f0b50c960b61))
(k 7 11 0x10b1ea82c842fccf8290b33deb090f54b895137253d5421fc6f15acf8292524b095fa443dcfe5f90958b4c8083794ea134c80afe4a4844b94e792c4bf7aaa48090b4065a08b80c741e49981bd48099f0590858a162b59f05162f58492142d1717e58c25a6285311a65fc0406f7ba6ca7509a6424835fc94978a790962265095fbd55265))))))
(br 101
(br 105
(k 7 11 0x3dc2c61aef18e5c82456621c6f4dc95ee20a8aa1d632f172778ef809011524ce1ab14dc8c5990e21a8758c5c22ab11eaa931c82905496128aae454905257155c97e5e21a8accd2b05cbdd2984a2b2f272244a9948734342c50ab98ac5dde43442952b908586a6e2e50d8aa531713d4c6524151522b2b4f5732f87a4c9185490a8a86599ac62e113449eb151614964689c058e9f)
(br 84
(k 7 12 0x3dc4990967c942e4ef4999f152064a415cf2455ef0d2e4949732f0a8c34f3174992917315097899270d67c3c4593324a4ce2ab9079a3b1d3e51d2f43c8a9e499972878f597d440ca5cc94f597c25261172522a929cc4852e4991692ae48aaa22c51199c359efb05c9acbb2c42e62a86d444b98e7918e2c61a5cc24de22b5142411a6b8aae486a4a8ab1d3f23)
(br 99
(k 6 9 0x45450a0a47c2b60b5f919fc8288925e8f93ead969234bc9f1eb518aa3424a8aa1c96a12809238aa7d4227c5d9272f82a6c9784bd432d415260fe44cb4142874dc5646ef)
(br 72
(k 7 10 0xcf1f74711513677c5d426f1429310e454b137a2e678a11eb5112550bbd273701bc9f4692f2daf91f22a88c8cfb058c5d270fa8891c55091664f53e4d891a1cbb24d5b2d77c3406f8aa5ca13f849ac47b89f1173ed26ada8c551a10a2cd2b2d0cf4b9234f8b13dd2f49c55deb9)
(k 7 10 0x4392667a2433d5a33d36455dea10f224893598f54c88aa12ef50ca4848fe4b50977c341bd518a8cf8491a40467a471508acbd264550567c25deb9082a5a8ad0c7ad44ef3c8a726c7aa6424d234a9eab10499553624ddea18481fcf35125a8490958bbe1abb)))))
(br 86
(br 85
(br 72
(k 6 8 0x29aec3bca6a190911f84d0d6250d772321a7a8ef8a8afa5d761df153d43be2a7a9f563110388cf0b45e3e0e23694c8b9f66787939495de93)
(k 7 10 0x12122b1124c3bca647c8f8f247e1323a18953d4b0c547a9b477a162289115779f60c71f27cef84ac48a9152944b61684a2b432162152d529217aa2b114488ba1221315a1c8c425ea5253314f438ac4562c7123a18be848530f291a9d098f9092a71112384d0e1e2c449a87150f32d1623d911a1c25debb))
(br 99
(k 7 11 0x414bf859230bf85c94919f65fc44ce0bb91c7c8fa2abfab83be5a5fc2c778bb928fb8ac8e864544bcb42ee4a8ac8c58c14bf97a1c9185f9f6264b1858f72c64673a18631ee589cd130e72397a7c5d96242d254be0a3dc48c5492a5a2462b0b5f8a1c55f6264a73ed252625889192c24928918494e7dc56467b)
(br 92
(k 7 10 0x91a7c7da4d5222a7b25a92a2a82a4d5e8d0f70f70b24c84ac424d0acf96891287211de85a87098289f0e6cf063919f71108b4f8f667842c247d49cbe2a9722a0f667a169722e121238a845c56167b33d2221292b3c85a2d52bf)
(k 7 12 0x4bb3c58a2e2848aa5e160999691584a5d9e5d0ef4b8fe3194e11a54c257f2312e25d9e12ecf97a4c4999e24ccf5083ee0b212167dcb44f55182c256224c26d9e3ed2725549945797629d0a848bb42c93488bf54825d628510e25d1167867a5e1679117234ef2fd0e15cbf859513bc77a5d26910cf7d97ea92988516292a2249646790972fe164992591a44f70d))))
(br 136
(br 61
(br 92
(k 6 11 0x3ecd31623ec95495221f74712a58a5f0133c3e86795f3d225162c5330b42cb442cd392c244f52b9688b29e1e0ff0929e4651cef7d9234ec57d1d2f6987d90991845d0d23aaa457f15)
(k 7 11 0xf217f0117f0b3dd2228efb58cb43bdee1e4afc25760ef57c549894e7d87acc48a9eaef849e4859a62167bcb51577a15123bcfb22a7ac25624f47bc050d1de47d2780c5491a4e4263ef50bb3dddf2548aac1eebf48852a46bf8a83ed632d8689917e91808216032d0fb96c347dc551247c42d2284afcd33edeac7))
(br 76
(k 5 8 0x4bcf72fe022628510b42d55632d2024c44beab019687b97f0192b1c52a722fc5f94e5b0d)
(br 85
(k 7 11 0xb11dc86a240faa9af91343da685cf44e5210f315283098f91f4044dc5425501439312bcf61e4047da5a8aa247da5ab14f896a2457e133d77d0c495ee21c971124f08927c8e3e2025ccf61e4053d27a4bd7cd35782ba2e8921c9cc4c84a2ab11238aa5a92bddde531314f501878b12e63e2c55e67)
(k 6 10 0x8b94c2c5a66790b33cf719eb129cb469896ac61a13efb162d3808fb10196a2ad344b1c318ef2124195e8ac3c455defb16227a95c565ed34984bc3c54bed9eb9))))
(br 146
(br 78
(k 6 10 0x5139a7cbb0e23f8f74f86f27e4e1961677c1419f21389097789799f2154bec4ae5a2567acbe42d30fe40ce251c41b3e4e0e2b38590b69848509a392f37a2c27e8e2961691a0d52bf)
(br 128
(k 6 9 0x34c829a691106698f7415229b0d35cafc69a0a48cd37bce40df2742e0a7d97e42da7210f7485a60c791d757ea9)
(k 7 13 0x6997ea9434574849b4a94d8f75fb1c699ee1ee859a65fae47b8bb8297f0d968cf27cf712f7ba94399ee69a4c18ef75f82e6baf769d1e420b982a1b3b0828a95f9a6f74f877c14fb34d2747037a6ca95d869ae5ef230a97d97ecf09f419422bc9f6994b4855d1732d5fc2eca6120a698d3216bf548a92625ca4491a164dd26126fb48d761fc9369a861329)))
(br 122
(k 6 9 0x4e480c844487358c2412717414d3908af34c1f74d589bc859de549a69384ca409f2fce3272a4d39096d42cef2a6129d)
(k 7 10 0x950ef4dcc750d544a94a25442d54a54490b5fae44a88f8c791bbc8d26d0a2249b0634bafd4b0118e4e9012a44b60285254de2543bcd32a4e75549824d8ea10fb25cbf96c054b1d2167b898a5c98aec37877a8526739491310b84cc58e1bd3a4b52113a3bc84a56d349ca40de49c2656f714a48d3e0ef0949c2d725ac3997263cb45d9264dc8432a4211a7713e6511a890debfa8a760305)))))))))
(br 132
(br 121
(br 155
(k 7 10 0x82a426f07b42c8590b9e9e54242e0a51ca8c1463932a6a85627f12e4988b142c7808930f231a5d632f0a9123509527f8091b4bd234cc20cbb0b4e9514fd2104f1fe8f2358afc5a9225089a9fa979088b162509fc90a5e5626a8d14d4bac646cf)
(k 7 13 0x1174ad254bc1e45793eb18b8a721a4fac65645446b1e5e4843f48d3cc5d574125e4be4221697a764a2ce50ccc58c848acbe82bf08d5797e959018d8af18ebf858c797b4c2361a28298a4a9d1415361ab199829cfe5793e792fc95a92a1ac52f8a8632373f80858c359f23123151a4a7b1b589230a19fc959e17e50b1d2f24a2466a1634997c6e1705))
(br 130
(br 76
(k 6 9 0x578e72f2751b2ec3be5e49449cbc5fc8e6e4bc77c953af715d4e8aea723ccde462c29d92925163498dc2c1fcaf2fe463dc9b34cef1de93978ef12f2f858399272f0e68d0a177c2d6f29)
(k 7 12 0x156f733c55aec6789794976a11566392394825e8f498dac431cda0c73d9374bd2655bdc2a33739b3c91a4a8dc2d2218e4bcd42fc979b98f5f28697a374924697a377558ab47787b27e8e3f897c94ef4988ddac52ddf2985892a745693673678378f692a7487a2e45ddeab5d90b33c67ad41ccba2fe4a9d0a1bbd563bd254eaed42b70925a8936393acb))
(br 133
(br 91
(k 6 9 0x9bc3ccf16a2d64a94bbc879a73d26e9191b15f37698bb87a541cca91de9d5087348d6a69cbc3f96a4e94b51c48cb34ecbd37488d354a06bf)
(br 76
(k 7 11 0x1423cc3cd302fedf419792343c20e96b0afe4a9d24a11aa6a832f13b25268f245dfb372464d61e29aa4c3c579364fc8e5e152b52ca889e42761f355fc6c205115a91f2a6cf9193726f035f8bf54da729)
(k 7 11 0x25c8323eab2fc50e3627b1ba9c3c2ed569489f2bea72310650b4c6992f15e5fcdc33d6a55d2d221272f2fd4252c489433710650afc5f89f44942d33dbf4639a65597e2ed62137979ac92a6ef72fc43923495377b84d40d7e911561352263877d0d76b14682ae46910fe679528126e91ac4a994954e1f1111231c29aad63413c845956793f49797f4117e88c944de9aa0bbd42ad)))
(br 139
(k 7 11 0x126ad14d4bce6b704e9bd3620d4e5b894cbd26fd2965049f3bd5a1de57d056eab129a592f4dc5d99e5060e274b133e5f4b4c8549fa6f1625dbbccf6585399e35a373d4bd035bad433e5255915266366581ad1aa0ca56f231620f2936591132d7616f2f4459f0f)
(br 136
(k 7 12 0x97b1c4560e8faac77a5e4ac77a832f8a95f18e3d8a0b1d272f8f89f47c5258e4fa832f7bb4c94a2a95a664cdee0f6c703d98d631b13358afe8e0e6538f763a7e7e678af2c439854a7c9731c6c95a7e24cb72bea72997bec3bcaf29dee8d88fd7c485775355c3c999ee52533456360af3d9632b1253d96f3f0fe57d4e5254c4494e9f14750e42a994747cad4fac55723)
(k 6 10 0xfd32cb71fa5bafc508ef3f52f4c9965bcdc2fcf7469534da5e65897cc52126e97a45fa4bd6efb13626e5e11548a342bd1a814355a25c58cd59613abf06b4c8bf48ad426d7e2ecd68d2856f23))))))
(br 128
(br 76
(br 126
(k 6 9 0x4a65e7b8cfa5841c74f315e97c2e6eb508b859e62970b206cf9490b2cc9bbce361674b0b78ea6b550b3a5a4f4112541bcd3abf23617e90c6de652c2972930afe16d3)
(br 144
(k 6 9 0x12326e8d9421531b2757e0fe5fcdca3a7f1b69bcc28f1bae85792e8125e799cc28e9bd75371b236d3369431cc7f1e69284fb2cf3aec9c27cdeb734d3b05)
(k 7 10 0x1e71d20a85c9511087a7f059290f49e235323a42e4a475e737216988bf3dc829ee618e8398bf3dcc34988c6c6997e43cd33dc79afcca1e73708b5fc6d6aa91a62a68d99f0f979ee2165bca4a98f685a04b5897aec6e0a11a873dd5226e8d9ac4be1621f1b88a1c2471b79a1633e5288a543593f5d857a166b40834e7e6b8dc156b39)))
(br 84
(k 6 9 0xb55fbf434dee58858ad57f111ee58b2c8791a9790f4be1609ecfe46b527ed335869a4725116b55fadc6996a09fa4ad56224620e9626c831fe6f2510241ad57ef3)
(br 68
(br 90
(k 7 12 0x67b2c9e93f8ebcc4164e97a52b710f49d1b8291597894a37056590b8389fa071d455e6710b7858957991b82ce41ef378e85263a957994b296a0cbe16fd12387a3e77891a5eaf1630f0d33d9e64bd6f3f246ef8d89ecfe520bb4395643cf63bc91c3d2f5b90c53956b11de21d234be1e9ba98f70f72f34d8f11)
(k 6 10 0x32c9ba0a69bcc69956638d379c544451b82863cbcf7037c9d57051e715a0869c446392155bce669125e1965ba2ca782834e433320a8ad05e69d10e7b88b3cc7bd05563dc48666f342da6fd))
(br 72
(k 7 12 0xf3445051fa79a23331e642dfb4111b3f61646d157991b82ad45049ab4c8fa5efd16a48d0f4de4a97ade16284b5504950c75056a6b798505eeab16b1b1a6c7888c746c2ae4e2acc754e4b071365590b2bab5c9d8e0de4f9ae36f3067a6ce62ed568dade0b392166791133cb79fa062d45bc2c54d035ab3c4960e495413bd6f059ca423dc42e66bf15385a845fd042bcbf40d538594b67ad5fb29)
(k 6 11 0x1a6f345479a74b53f47991118ef38a89525f0b445fa444f3414bb33d6b3924204ea6cd39fa067b12f9ca069fadd6a0b540d7f0b7eca412e4dbcc9fa06888cf65ca56ab1)))))
(br 136
(br 84
(br 125
(k 6 11 0x8d13363a7c57865d453f2be5e8aa4c27e366596ea715ebb11a54d265588da6c90a7e17cafa9a4e5e1cc31912ab31c8698ead2653ef713e439260933287d194e7214c887a4c8d88363a7d96b1)
(k 7 12 0xb12644191b3896e79ad44bd1f5a82b4cb4fd7e664a4569973322c2ab2f94a652623663cbc31ebabf8584f926ad2529924a97b2deed314e4d9965b85a97e8732c85ade5213f21868bf34c2c5365bad45f95e4f93345cb54d9c4589eeef32c1cd3e9f89f9cddea78d8b1216b755c8c859ee5884dbdc459a629cb739c2e362dd570f))
(br 76
(k 7 10 0x11b43482ca434dee1e448d2e558684b9a68912eb18d83d963232fc5da6a4d96efb0f63ee5ed394c841861a948931ee679cc25f1b7ba5c7baedf63dc44c6c3bd1f1f72f499ee85ca5a6fd1ee2ec85ccd271274cd7e7bbf5398687ba241eeba9392e1424aa7ce6b18d94334ca9c2c5fc6d2712726cb75d94349d633f1768599f3909b7dbf652b5)
(br 88
(br 90
(k 7 11 0x5444fc4552a4553749a1927a9927919eccb0939ecf35387d48863a0d42127419c4939ed3e7913655839a9c972369b2ade618e8dd7494a3663c5453c9c4d8c7418bb4a8af2ac9ba4841c9c7353d44f624ea726d9689)
(k 6 9 0x117136fb15632c9b7da24399173ed7629d2e4cc5d92efba18526473345c4ba9e4e791f62ec3ed22c7a091248c2459e1233dd0d5efb9488bbec7dc6c27e927788d3be2e7d8ef53aacf315))
(k 7 12 0x63d4431d2e93977213f45d8ef29e3663c547b87b538a71a64994f152ed563dd0b63da45a8a8a426d22c779a67904fc85532f9de915585abbe362d447d0677b4cfb63a2429d6a244bb22ca755891ccc27cef5aa9e364147b838907333096ad363ce422e7dcbe424be2a5a8b525efb7e8a73ec829f6bb1f6d325eb55b9234948abec678bb9f8bba9ad4f729))))
(br 88
(k 7 11 0x12382c6c8ba162d4fb45e2b07049aa4cf7da0a45cfb8a8a8cbca1aa2939275454ecf5ab2c918ab3ee0a31c8b9290e29d82a665e26a91a8eaea644c953178d897a4ca992f54d26f709d4cd1c18dee2bd26fb0937d8a955c5e0e13a24641a7c93548bb67bec07193a4d8e3ec3fa653b0565882a449d2248285f95733a193345ca7939e42fd054893a990ab918995faa5e721)
(k 7 13 0x46d2f28424e528a9767bbecbf0bb3dc5793e937da1e69c1c29cbb3ddf66997e9924640926ad0a72ecca558a72ac94a4cbb509a65fadc474499ef2f13a9f7d8f7879a6cb1a65f84749f86c8c4760ed310738932bf4e83bafcd38f9552aca11e4d314b92afe2af3))))))
(k 0 0 0x0)))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [107] [104, 106, 102] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
