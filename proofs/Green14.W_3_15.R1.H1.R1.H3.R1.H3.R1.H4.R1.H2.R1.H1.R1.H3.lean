import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2.R1.H1.R1.H3`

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

def rootR118 : Nat := 0x2000000000000000000000000400200000000000000000000000000
def rootB118 : Nat := 0xbff100000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val = 217 ∨ x.val ∈ ([105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val ∈ ([104, 119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 107
(br 100
(br 121
(br 99
(br 122
(k 7 9 0x1054c50b1565790a4e5015a88ca029754c6c415222455e5a91942d0154cb45585692a9cc6c98c9cf61fc8da568f0715495b2f4bc245489723d5a2354e25e47aa50e102af21a40ab427697a04979c6a2a9519490ff5595956cc4429495ad052b15)
(br 86
(k 7 12 0x10512ea93c4fd0fd8c8f186a16464fd03da54895187b4bc844b8309ed1e1ed471534cec25c8f8aa4a544fd08fa4c56322931522ef198a14848fd42515459154253147857d2fac8fa54c852ebd0a782946484f1868891edf63c44291b15242789ee4aaf)
(br 68
(k 7 10 0x8510b597dc543ee2e8585ece458a162b312427e8a32c52d3f50a1217dd356a14eb52f490962af8ac6425457a74b59c851a545e95eb59085aac4bd162af24e2a276b113b9792f8babde30d0858b1939474b9691b45dfa788bd1d44ea5457ad64301)
(br 140
(k 6 7 0x2772f2969dbfc24c32a762aaf12657a9c0f6af4e88a9eea95e9230e3155aa3c27491578af589054b8ab29c3dabe467d)
(br 128
(k 6 8 0x25c47c8c4fd5e4857a12790cfc5e90b31b999425562254c32c4da49d2311e57c6cf74f2162aca7d6e4677)
(k 7 11 0x7712d162f14860a2a4b11635f53e2b2b14f0eeff55921093094548aa15633120a17b312f8bd2bc53d564855e093909f4909e29558c150b3d895a562b2512a5496a4541fd62651155891f2b4988f1f44fe42235e265578af2a44bcf68311554a3c3d96a955e825d3a4ac8491c2448d62f109591aa4ef0d))))))
(br 94
(br 61
(k 7 12 0x48c92a623de3249cfd80a7491a4e3f63eab101969ee49e127ecdc98a4a4a866abcc71b2462d4fd9b91522b2313185c9c7ec7d57492369b87ea6c4ea5c3baae3e23eab24b1b57c842d67212b2316b2f8491f04b9364f97abe420fe5ad3c7ba431f16a484c32f8ac348a95a0ad1f64b1b22a1f6430d13a46d9b0157892a630522a566430d11f486b63591b66c05573f)
(br 133
(k 6 8 0x12d2573915f210ee3d50db4a5c4b94f19a90c7d6e53c48a431f55cc445e3612e579272f53e1a2bd5715)
(br 151
(k 6 9 0x47abc23e2a9b1366587395a5c5a461242894d84dc555e1fa9b32c8b4ad2e6f1423ec73579194c461263690618a89e66a253657232b08fd12f099b92142484c561a93)
(br 160
(k 6 8 0xad156f52328690d2ae2a5f12b465fa2d4fd336023ecf58a93948449c561a891099b909405564063615a612461a46561213372031b2427bc34d297)
(k 7 11 0x243010911e64266cc43ca422031b66a247b898a859a22643150508894ec844eb344ea556e4849511f23242894d880c6c90c355e2bc56bfc508cd80a3c255429d4b890a6c8b8fb9fabc1fb214153665a5c4553645d3f5795c3f895c7c5095b3f4b90d4055e4b09bc851b4568e22a95202cd13f86a364fdff21a6adeee69)))))
(br 84
(br 75
(k 6 8 0x11521684cac15b099a890ab62b1908f9dd2a48ca6c7e6a9fc04174711e290ab4ea17471242ad8a856c7c9f9fe3c5218f9dd2b0d2128090995a7e4e5092461af5)
(br 54
(k 7 9 0x4043bc351921af523e25f097aa9c8f87758aac23ccd2c602af078a5692286563c44a8e32b8687124295a86321423352f47cadeb151217d895d262a0714991f2b1e22564277868669de020e3154348dc05eb3f)
(k 7 10 0x464f52327aaac96a429b0c58c9eb0923e254ee4ecf5438f147c344a95a1c5293c47fc864a28d218c8f10b14a95a9347e1a1495ad45ea1270d14649c7c4ecc62bcffb3c644994e47cac28ea250bd48715)))
(br 134
(br 138
(k 7 10 0x3d4ab0ba23546af15e1ec7149ac429cd223d5e076a37aad451a3e28c7f4990957849876a37aab4448815a89fa5ead4993b4fc5acbdea2744be4238ad47f9550f3691848d97ab5968b15a22d6e519215049fd656a2dd6d16e4b9466906951d663e07fa7adcab1e24c53aad498b14ac9b0de4cd2e7f9598f91f3fab596156791b4022a8c8671a0ad5ea95)
(br 120
(k 7 11 0x25ca32dc9f89f916ad9789fab656224ad8ba4c3189e2c4ad4ba461224baacb79fc7c3696e47d560ff2358862cc49192e9509797a2d5acb09fab49fac6564fe462c4a38b93916256a5c4956255c8c095ac9b5573f8f9dc8fa461ec3d9942ea24ad9f8898b9170ab9fc7ceeaf)
(br 132
(k 6 8 0x2ac65ad4b11165596e255622ac58b2c97abe466d04f2bc8b978af8d88f1fccb2be467b15a196ad3a88d25ead7a897bd52a97)
(k 7 14 0x2bcf52969fbdc2bc9722c773e8af6287b22458a5d2a4148b1dc5b93f58a553a2767aa556b390579162bcee7d4884be9632e720fa4b9dcb72be761dc57a0e7f054953a1968b0cb458cb494ee9d0659de0a975691f4fc5b91f4fd3a0ee65d2cda4f07b659cc2c4ab28e3e2c4ee6595956a5d2a52c4491f32d2b4d11f2bd1339116acab56b21))))
(br 139
(br 74
(k 6 10 0x10115a8d92f93a7e3c478a16b72ac3fe12b136cc4538b54687fa3eab58c8c788a4bed0b908cd3c51f80a2426d2b1e2fba483fac5213c64a42cab292ad0fb2ac9b7fac66315)
(k 7 11 0xad0c5989b4484f11e2fd97a1689142524cb56c540f153957010c553957312f86594f01119579f4588ab2bd9aa11fac536885c843ed0157996b50af7da02f11015796acd16a1f6af979012ac7dabe7e202af66bf5120ab98858956cda4a848f931a4ab62a81))
(br 144
(k 7 11 0x1870515a50c544dd6a17ca11293c60a8ab2d5b2f15a508a4a4aad82a033f0cb44956465015a8a132d5aff0b178a6e30cde07956cc5254ae5e24e16f31788b1292ab2b52f051122523caacef011e3158f898a7a948fb4f4f24f2623ee2a8b0c3225155b95a630979990191855bc4cd156978f9ddfe4c4fb0b0aac55bc66223eab15af1a48ab156f192c1496a4a3ba7a28df6ff11f5596e25cb758c067e95)
(k 6 9 0x46d632d12248d6b3925e25a9ec8d62f12630b0b72acb1a7a5e1232f4b8b123d2f91c2425f318da5207fa4ac5e315)))))))
(br 126
(br 124
(br 137
(k 7 11 0x7fa444fa742ac4fabcfaf10559fe751942acffb2a15221849110a7d4ec64484f16595e428559ff210ea42a463289090aacaf44b144294b4549716e859b83dabcc30f6b74e82453f4b4544fd1e27d0e475354f5ee4249e85559254f43a98b4b25c8cc543e92548a15fea1)
(k 6 10 0x43c4f61e19647aadeea121687b145094e2ad2b4ed0e1c48a98a42ced4666897acc97af443ea6ab7b8bd1573b7fc642349d14e5995e558e2910af2acff90a861725))
(br 89
(br 133
(k 6 10 0x16b210819e83ecae72a083aa5c4163e95d253d90ab444ccdaa9133366a4ae2aa115a46932484cd508bd4d52148c9452e3e2971f4de2643e7a1573b0858bcf59b01)
(br 137
(k 7 10 0x3dcbd171963da7c9793b45e321ec9f909949d93d4665f1b27e4ee1e25c918f8ad32d174faac097216ae9dcfe3245456a5c1eead8e8fa85142cda4844942cd45642ff13248a0220b3d448b7292ff1494863f3b45d5af1)
(k 7 9 0xa099a82add2f0de6696e495018ba5f1b27a4dc51d251f142a78c8a32142ad6acd80cec409564665e4be56f713f0a1669233d123219289120b5b122509fc526831914997a0a234a16686f0fa7b90c7e76ff)))
(br 94
(br 138
(k 6 8 0x2329f24a9b2367d9133ecff90a2422741484d22aa92bec1c53e55c4eb2ad2829088f1ed194944988fa3a3623d164b8d59aa1)
(br 75
(k 6 7 0x18b1f20a62c6413f216293b54e32ff1394863e242cd80c2c488898087b509214652b629410891d5567fc855b13)
(k 7 10 0x314388a1aa88562c644851b10b134f89f66c044be422d4e244d4221e8da42fb10b138088dbed1362892a3280c3c8da424be32fb0b727e962b50a4059b139f9ec243052155a2448fce487a3689d047da26b6923216285b56b2104d5a90a1b48562a4426d6acd2721ce424859a1ac773ed233f8c88dc3c85c8427cc242c4c579364fb360289)))
(br 99
(k 7 12 0x2ad1512e5790a2049c9ee4495e53cfc57c553a1c4408e3151ee19c9990a256b190a35788525d3a2256b0106b3de323de3e7d9413c5190af29d6b2144890c7c8fc2d2e4ac7b946464d33b1f6af0812767b90c7e2aad)
(br 79
(k 7 12 0x28e284ad9ac4c8987bc6478c4e564044ad13052d47da267fb16424d5051019aa1440a36789213c48555b162f4d232257197b842a254b0b7b09e32b0c6224b71b14ba3a3e7b9ec3b891335423dc4495d0a1ee3e232628611c55a97142629b47e3351f53aae262b41ed5aa116b4920a101429e2898babdf73f09d8c871204f12b249c8478a423c6931756855b354315)
(k 7 11 0x5b95a55c4c28dee1e2c32ac44ade273f1ee24ca17dcbc3e85596b19449155092544ca113b8ab2d5aff19a4288da85565b98a32c4056e6916f2f0fb274ff2ad464056f3f0a35a8af196b5a9849abe5e121404d266a8e7e8144845a84a488ed24cb45ab62b17))))))
(br 101
(br 127
(br 89
(br 120
(k 5 8 0x454414953f8ad25547230da254ad51c4c2564689be4828991f55a54c4fa8c8d95789cf52b21)
(k 7 14 0x11b232929ea42ce6131b7c5d6a42c45d1d7c9347aa32b391b9e931829ee632931342cb40e648a544a95a202612628095d32b5aec841d4c2262244959ec6ce64dc4a89a56cc47ca373d42c2456932518a34a88d96c3d53d4a9fc17cc643a8d0a2328516232c9492a1a9ea548dbd5224b454edf175ace42c50a4852a1313990e855086d1627f2d51a51d1b2c723082508b143ced4715))
(br 124
(k 7 10 0x1150958593184a2a1fc79246429f03fcdc3092290cbd7a8b9214251550adc45d2a2767f2453610b170ee875192f0ff231394568f174fac448e128a9319ca4a27a959089f13921296d5e465b1099ba7a96a626d4294b1ef3b518712328522e89d35252468bce522ab)
(br 94
(k 6 10 0x9114256c845a871284c5968a1848c5909b44d95625a84a426d4fc8c8d91b45e722329109f429225acc65a24698c144fb1426e9a9c932b590a242247f2d46d9886d0c27f508952848c93998a264315)
(br 134
(k 6 11 0x4e41dd3a4a8915595a5a8c50ee4dad44e8f2ad2566228c3ba6c9516256a7e47211225a931368b12b41dd6a56d2e47091564c47aa556a5887f0fe9f26e1d65e9da2e28a2d5b15)
(k 7 11 0x670692791f44cf74d2cea98e67882acf267adcc4558ab78c8c7d9471514b4e81fe629540444e9a9c92f4ca256a20a891ec3dc555a8b0ad9889ca62ad8289d27a6d262f14a86d2458a8aa7c96862a7e424849dce49da9f1b98856962a32ac9f918ad1125095a9f262469467da562b17)))))
(br 123
(k 7 12 0x7cc4c989eb151314556a58c3415b31908ad2f62a1f28aac478a2aad86a4c7c897868773e6264251522af99588ca268aaf50d226f9478971614e676436a61159d9be5695084d4e9a8aaf4a9ace3eab03c92b3e5566fa78868917caacb50ab4b9f28aaf51f0b0a725e1a2c5f20909ed42975e85897a5aa1c254829b5625ea4e560f6484dead22a3dad48c9212d61a8aaf51614b43c3486a563dca5672f)
(br 125
(k 7 11 0xb516b0d056cbe1af111949e5f2122e45e727890542c27e3627e4e97897ca62f4d90a248ba364bc97c351722f1b5a9052d45f1171ed6b0d9c856c35e245c3c56e274f14fd3c498f15ba2e1e2891e2b09b53f5f15a2b52a5a882a24ad3ccbe433114e3155e494c544e6e4bca3a5f1378be447894ade9e15f377c850a3d7a51d164dca7a6f0b0f17c91b5ed1d3e46d0d4dcaf09d4fd3e2f15)
(br 133
(br 144
(k 6 11 0x97156892645a98a911054553e9d23e9c8af47d561325589537acc9f25e362548fa461a4d2af132ae8f91f14f98ce4569f325a992512e4953f318d882a7d1f15a95cbe1a79)
(br 138
(k 6 9 0x589562772f86a561566f8ba543f895262411c4a147898a74a197af4979373f88d25e955aacc4a8f226636cbd135e956829372750d414429253daad629f)
(br 132
(k 7 11 0x2ac971566d0da2ad2e15724556974fcac156854fc5ca98ab27ca136847aac284da9f9184aa84a9a56369228faac185569f4baf458a7a828b12551312a2d55b559b8914e489d5d564d49aa2f3d55636b313e58a5e55e260a142cf462cc62ef9)
(k 7 11 0x24b3124698ad45e8ad8b86d45c398fe37acd6b1b1054fa2e263055e8914c61a45c951564b95347af486a2e9f086ac5221ac7f1bd6ab38dce48b84c53b0545c55e265887d224954e89548aad3e2027d2442748f82a27315e92f1ea2556a48c6c488b52463eab5985ea3c4a88558aadf32d))))
(br 124
(k 6 8 0x13715e4f8858b82167b6f97c241b66e97c545b95e5353e2dc8f1255896f31a7c62abe8e2bc4387d4fac44aade5ef1)
(k 7 10 0x2beb723f3b296abc8c4f95e274955b8a6a7d620f69522c9f56cbc262b59385593b31969318a851c7c2c4b34f89f4bd4f2b29614f3193c35e30516a1618fcd65a2ac4cabd1f27d2718a979084693b0d78c044b96e11e4fd5e4615eb11272169a0ef4b59a7e2e2cc56a7c1b53f1b167172af2b2b24f6ae2c4368ca952d44592eada6c365f09))))))
(br 141
(br 89
(br 127
(br 144
(k 5 9 0x13116b130998296b0123e56e022b49928e624747b23e9f1e254adc992b67a951e2668992b55325)
(k 7 12 0x46451bd45190b0113146501414d2152a37a84f1bc8298d0a4643696b31095488955acf5053357b532020ca56c94226269ecc4aba4b1927a44c050a21498c54cd5084899b252269ecc42159b015e9294c494a7a98a544292228d5215d9b2510a10f3d548a32159b017acfc1e34f04a9fde33b2f64a13d4c50a66af43fcee0317))
(br 133
(k 7 12 0xa74044bd320a12f69e7f5b85789ecc65a254cd5e932734f83353e4892abd25e993ddac4e61a808a9c5c15b21336a71f09946cbc66a434f988a913982a4a911525a92299152ad26213f018ba167a43ca5aa6606b6a7a450929e92d44a7a5f31405ea4d0a9368fe45d0d489092a44aad55a1b4a920a9112ab523ec70b598cbd3355)
(k 7 11 0x1192b5214ad3e2be0a48603470a79f9213c63f3b0509ee7a16a7b56a322f65608584cf44d547198290986cbc4888fab721868913364a2dc1eeb653cbd1716e2555a38c35198489fc5c9ed4c5494d669194f50b3b808a9ce4a983dd6e5e54d3584a329114e84a849d8a70f75b97d449d8b79fc05eb0f)))
(br 94
(br 61
(k 7 11 0x434668959cbd5250954299b011534864a8685bd4d2308fa9b3602113397ad6c4be122be422dd2f8689116a2bc8f66c067e21b2f20290d1d3f1316e2255e478b723e9724292abc3c9225a8f5465094060a8fa9856a5caf10d97a3d8e29e7ace5191ea8ca7b09484b792196cc42d5094aa4266c053f0b089cfd215782822467b5b8795f535b8b54844a96a494a18ad1d3efb)
(br 75
(k 5 7 0x27c9892a898850a931d4c9f80bfc558569cd3f0b)
(br 68
(k 6 12 0x1152d5211414c56e4cb3422e5b93f31485f62ac8f27e1737136415564b53e26d9a71085558ab5b8cd4fa542446b4795e55915335214fc4c23d3a216995a84f98f2d428af13ab711e42a7d9b01)
(k 7 11 0x4fab49b18eb48c793a3c5790b5588548d36216ab0f5a89594be6315479444c91910b014f98a0feb750909314f5035cbd05334e216a16d3f3f89c649e9371c65e668ab1fe9f89cc4414cda987aad43d67aa90575593ecd9fc051e6d))))
(br 99
(br 122
(k 6 10 0x25eaf25ea90f651d0e97a0ab506b4a8914055e23ca8a629b1370110b9891d80a556a12b1554a145594e4684c5397faad2a1014abfd52a313942515408b525c2561715a892f56662ad)
(k 7 11 0x14f19434928a980cb42424bab42ad3331858ab1124aa8cae9214c49aad7fc7c15a7b454548e2256b14a95b399284a91256c2c5692d4abfe624fd3715a54963258c84acb4b109523c9b98ad436aa602852320913da3c22642ad86858c5482a1a909ee4a1ed2316a42a2602af))
(br 79
(k 7 11 0x509ea8f15e7ac352114247e6256d31668c523e7990a6456dea929398695b90c149295b4649ec05ea16e4cc05250b62b466a4a9926c7c0da994aa4aa190bfc21e2a1b4a9908994155e1533f1479f8fe245133916b31095d1eb3157abec78885808af2163228496c1656414568429326d232569ed43099a84ba034714d8f8a950bfe424bcaf86c4c2162a90885809250853691301579313fe5b17)
(br 84
(k 7 12 0xc5061a85f67fcf478c342be7b011567d9ff1914e388ff8ca02f5042cf49b808af1568f8584aa8c8f26c9fc6451a2f257f88f43d0d0a37fcfdeb2315a147174ae4a28cad4ac7fcfe3247caf8692b0a37fcfdeb1513b868569575385850b14ad2333f2b680bd5fe97)
(br 74
(k 7 12 0x80adc4bab42256f2d0ffa9a6215a5b92f5328eb630cb79fc7c1b497335462626d5ba8416a6f5693f4556e4bc90ab2849e2ad153a6a7e8a9e2b78f885c5418d3f5a815add2339425eb0d16a588b5162851eaad6190f558989b47aa5a891f7155bcac3f94e559462153628c454893c53142aac98ade5a13136a2ab721695aad4317)
(k 6 9 0xa30dead15b1f0915394656847a9ca35abd44bd3b4150b2ad1e1ed5aaf1564d94e808a3202ab29d424dc42c055f17)))))))
(br 146
(br 138
(br 86
(k 6 9 0x8b898c5e6e5043ccc521868af2f58f0b10bb290b2c676434c718f3b21e4de4263af4f6fb09dc84d211b1f2845198e8ba14bd98bfc558ab8587b7d84ac2d8e4bc54a8dfef5)
(k 7 11 0xf54aaacaf1eaa90e22ac9b9889b50af47d8bd1ea9585b1c2ac5893b3b7f89da2e952f4b3858a143c50c863243c4ac844a84aa4e1ab116242a86562167f9fc5492b0f7aadc09098e7b4a9673b7f84ed8efb10a51d42ff8c854898ced66ff4d84a9f254bfdeaa3))
(br 89
(k 7 11 0x2c482a4442d5a2c672a912b5bb344c61644c82c3d566387317a4ace451e76858770d71989a1485a5e42d6e276913d546a92164ed46cd7fcb44362625eff42c7fa8c5087fa1b133e92ab727685ab5521224aadc4886b4a946ff66c841f4ee4fd1f2bc853291f2bc85568abab4a30ca56c4c12aa33f89fa427f56cedfef1)
(br 124
(k 6 9 0x13111e914a9630b1468c89d13abd2ac488bd97842aaca94aa3e172d18e899fe0af85aac858af89a742c49528552ff5bc849d8b78b891aac9d96f177f85b9dc5b86551a143eabe26f1)
(br 61
(k 7 9 0xfb42c5e98e1eac77dce442d7acd05ec8e724159b0f13185a1e162ff42d8f2d056bfd8e27f2f27e3b8a30ef5756c4e1af105b95af1335fe43cff0f32f12f578ff18f3b519654ed5b3f7d85e93e569e61624eab4345bbfc25455ceead7fbc62721)
(k 7 10 0x19a955bc848692af11fe7d87fcb4f112a44d3b215b9dc85bd444c859e64243521242ff78ab42b4be292ad22e9515abd146588a2a99c8bd6688f08f878429528f85aac85b1c6397a0f5559ac9b54bfe5a4ac9f15e4f91e1dd470d055a554628c4fceeab26d5215a9b63bfde323)))))
(br 151
(br 86
(br 120
(k 5 8 0x8f89395c1495a771514b4ed2b49c3413b3db1e3eff2568b84149f3dabe1b1321a484f6fb)
(br 144
(k 6 10 0x9dc3449cacad8639ee7617a9f20a8aa4e56f712e4d8f622d4226c4dc61a5aa68b5e88b1427b9dbfc5266213e4bbfc9a47c7fcc45789f25c955ec34f30b14e4a8f6fb)
(br 132
(k 6 9 0x1d6b6a5c3447b1d2b0758691343d7a2f51f17a4d55f0b639ec44d1695838a270d9984fc354642d8e9704ccc463bd49a949574a4abc3626b3)
(br 138
(k 6 9 0xff09db1e167b9ff192b22f4af24d59a0c349484adee85b1ea206185b1c0f70f42cf2093adc3c63c2cc30da0bd43fc9dc3546252f521b3b45d6a4ecff42d8f31)
(k 7 10 0x1665ea0a42c91c158ef71ea2ce330f1f68790b11963c3d1712a535179ac347d8c79587d8690d24d1798c16729d0f73fe321d61a21a51bdd2e0df0f59aa482a1a8c88683dc35eb0fa08206326947443d66f5a890d3ed3b1664f9174b105a8a147ac9e62b5)))))
(br 91
(br 122
(k 5 7 0x454245f28f22b0d09186bec599f22d49da8e2aff17a7c9493e5fe4acf947884a461b0f)
(br 134
(k 6 10 0x4a96b390a72a56b2126315112f124278a2b1f2424ee2a484328911b512f17d8954151587a4c414fa27d12af09d13ab59885653a5aa244553a9590844ad493a549090b9cc1522bd)
(k 7 11 0x48c14f10225f7214e90f1f7217f9137881f28558bfc7cbc67a9510f9490b3e65a1fe959090b4ae123fe2aa11177da16788bd416421ff212766d09f7faf62a10a5ec55424248ba42fb1274ec2c127177dbc48a87d99419d7a8990bfd2b311f23e61e4547ca3c455f29d85887af5214c4f97d88327c8aaa4525219da16b33e49d9214f6167daf5ff19)))
(br 76
(br 89
(k 6 9 0x1091059ea327ac3c2532b84a1e4f931464f53dbdc849314658f0b24227e89c6531428b54245ac857a42521509394b5eaff)
(k 7 11 0x12f210858c897628977aaa44d98e4f87fa6c3dd8a9f262c7429eab509f508a91f69f31e322a5eaaf12343dea44c5098b0f9487d9ed230717b9f7612847b8ff44cfb9fa47518c848e33511064aa27610da4ba86120c75aa544fb1442c4dbfe4620e7f19908fb42c7d8c57fc8431e1689c2662bd))
(br 125
(k 6 11 0x2544364e78a421eb2916a66953192c2143618cc867e6d1593d531127393c61a30c4aa4c9f9090f48457bc62e891e22564224cf516a788daaf869ec4e9fe3d46295e7ace61a31462abde2f9)
(k 7 11 0x27749063be6771907bad8b11362cd8e58a1c639627b9dc343d6b61ea86a2c21e1a7ab1e76f723e152f5998a10a9428a950c650d3d44a9524f98f1fa588b31c7aa32a929245acc7c8836396a599ee76ff21a2cc5092cc3458adc14b33e457c34f615259a1a455f2871fe86886c54f17c9ee7713)))))
(br 156
(br 91
(br 125
(k 7 10 0x7aa7c9090d3c52b4f62e950b193a1e2b449a56427b21e2c5318b824e62a4a564227649a543b95eb53d61a890ad2262e224ad256424ecaf3d46f12657ac61b1522a4284293a0ff1778d252a45442c3deaf9)
(br 133
(k 7 12 0x1230d21b211175a88f3fd1621b054f8868bf1729e8f9ff214a89f23c3f895909225f13a4299a48a423fc8f5aa257b312428ba5617b4f45e1b1512a25662868cd12a33522ab7abe433482a7c953f8b187a422628ca1447cbd9ea550527a2ad9a82bd522b3)
(k 7 10 0x4142cc82a26573d4645aa2a2c60b0d14955a1a19a48a24488a7a9ace56f5021a774f4d6957c842a2cab4488ba2b494b490a3298af445552f50775589f3dc7e9622a1ecb3455630d4648fbd490917486a645d1a0f69510ab358cc676ff)))
(br 81
(br 125
(k 6 9 0x4651510da493f87b0c31498a56424551d1523bac61a7c82c61b0f43cec0f6ad2c4f92a6767abfc2f857a7c204c79d8b5214cda4ac51222495315f317)
(k 7 11 0x3e43e5570d1ea3d51fadc8c4c463bd62a1527723c9321e1b3b10d45d1207155bd5f23d6463143e4ee56d268b8486b6b13e50f0d46424c8786844aac8763bd6770f12d91a2e1627cc5c58c56762932311740a92909533b8c82a52a5a9171631534cee1a335232aa5a9174352a45e2b4b21a2c62b3b8f8869f3331667ccec671f21672347d2b2d11a5692352cae1f32335aa5eaff))
(br 135
(k 7 11 0x454792158e30c93548ab59bdca48931c5ea950e224d591123d9c5eb41246436763ec7da24b348cce2ad0b48c5aaceae0f29b274aca54933dc841267b45d02156850f6a4a752a01f6927b4eaad8e13d4aa1566b1)
(br 127
(k 7 10 0x1214148c8c7a4a2e851211a61a153218c9154842ad631798cec1ac8ad2c8abdd8e4561a26e2e1663dad426e763dc56431f059c250220aa5c5662262792a642bd1523ed2a09735966a908b4ed0a54b1deef5)
(br 125
(k 5 7 0x22c932bc31e1661a3c45d5e2168b7a88b31d1724e76890b54ee1a42c8aced8e42c4acee427b)
(k 7 13 0x116ab30c78abe3c5273b07aaae663d96627cbd13ef547e470909327e5630c9f9ec95a7e4705276b493b90854c8d8f15058c34b531e4e31e3e21a799092b1624ac7cf711f26c856617aa926eaf47e46293171ee3d8ff6f20a5e9ea9dd3c5a98e2d47990c7e624dc59d3c2df49a3a9e8b8bd45e6e9f20a43642af8a90d1ee31e0b231054e90a4356a20b6f63cc48284dedec77bc551f0b))))))
(br 125
(k 6 7 0x119253174345a91966c3c49e1af10b186937143337c9298b8a12c657150f28990f277278687b2d515949e22553b06ba5af48aa85ff21)
(br 127
(k 7 11 0x13f47c8a844d132d2f49888980a151612a8a90a22b494b45a21442a24c64c44b52a6b28be55733119969194c57a7a85d2664c4a2f95590d3e4bd22a7aaa44b6624f50d4c64295359213dd2cb2aa622478cc5164551f4348fc84f73b)
(k 7 10 0x3daac61ca455c143364301109157214a931156cd4250a1432b4662af915723f4b8492193a2b0d1529089d86849d2d829dc4fabc8b9f2854490d4855af121a2260225286a2c869f2ab899014344057a54e424861a7b21ab19d833682f510d3d4aa12a50c54f522a8561be6570f))))))))))
(br 88
(br 121
(br 99
(br 146
(br 138
(k 5 9 0x8d0b643bc5390a5388a54a81fe5b96a7657bc4faa913a42854d54fa24c4983f1c57e65a1d4b19)
(k 7 10 0x14a88aa491a33392221394392242a963248c4292616cbf43a22a554cb44e89d3c83e92a56a443ca7e9d3d89d15e464bf499e42fd0ea952c844e488a65491524c84f9267da49b67e2349924442a9ca4a8e1464fd260a7d2929fa543c87da4ab64621410a7d10aada49e44a89f0d6872bcfaa910a1f46b4387f9ad2653c654af1))
(br 140
(br 47
(k 6 9 0x1170cb2154e44667270f742d0a0f71152cdc53896d2d338babc4cd2b7b885274971114392ea59bafc91a76ff)
(br 157
(k 6 8 0x41a5c31a9c4992e294974554e3f0fa3ed121dd965394745506af10e3d92e4990541afc518cb3d94721c9895d062433145526ff)
(k 7 13 0x216959155e92788a7c25d7a4552629622bf07791bfc97abc93a6e59e5e1274e8db0509924cf2488dac521a85988851f44f90aad13e5fcdc1b49d8296a429c457a9c4f94ecb9192f15a3693b052152e48d1b1393e95a53d474bce3558a8c51f44f92ead15a2b5115fcdc4f9fe21695a4d115f9c4a713e27cff4983c96a7143b2d4b51)))
(br 128
(k 7 11 0xff156424f627d97231394453f2712d2367b12a32d4f23a790912b214b4435213d92f393289712a3689d214f6af23632e46ff3b8973c44fd2b2126e91cb57e25a8521aaaa5a9503dabe7296ad512492422d43e92a42bc6921e27708578afcf245d2722e888ef3f2369f89d24647619c8969e29525a8522293ad5125f)
(br 134
(k 7 13 0x11b2244dd3f22636a94e4274a99f81c52657a92659e54a5049d07da0aa62a15b49828a50ca5f9ec4a94a711595353b7da22895ac84444cb958cb978779188bccc429972b0ee568fa54c8ea24bd2310b2b246af26e29e571126697a474932c92117a4ccc4fe93230a5224bf4fe2265cacbe4851d13f2fd272b07da4953232428ea2b2f9dbc4978cb918cb958c52d495c56a2123aaa5498a46c52d465c549309)
(k 7 12 0x1050874552182bc50920a0a525e930590813f492254af1097a48f144c56224545fa5e12ad0890fe5fa94ac8f1a4cfe220ee4f8793f90f2384b1421e2a2953f9088abc5215683c51225739529372b252d267f1162bec42842a265a15f4fcda898a8cb4b465ab42765a950ca56913151325243b9965fa655b059091520a8aab4a49960cb36d56ce9527227e4e17f2346eba13f1136b161331)))))
(br 134
(br 132
(k 7 11 0x32c98a46c519715272b52622152e31438ad46294e6597e8591898c5d234ae2b5116a4c5236288b89f2fe468524677a492346d5e0f68aa4c1dd1246cf69f12a8aa5d7a13e53c8c4fc5596490b2a1662197334ae2ab7)
(br 120
(br 84
(k 5 8 0x4bc1dd2a55c3ec6b43ccd0abf05f8ef3f3691252b141dd2a29512b7)
(k 7 11 0x1467d294224a562ce497a462b62a4289b6291723e99afd4b4918a4bd3b8a8af10abf52c648a8b72fe7e45456cfc10b3f5f9a6922953f9c88510abf2368badd12950b78f899d3d17a68cb918c32dc3e8da42d24628694ad667e7707bd365624d1f9083ed0b499992f2248dc8c46cf6564da2149144cfc349220ca7b09ba49fcc236a958a26efb12a44c6d6e0f32315997c55969f))
(br 144
(br 90
(k 6 10 0x5f2bc4f13b8f89527cbf978732a5134d17e8e92254c8c4e53b8fa5e1e44ee3e1473b9798cd31502c8e3592fd3e21c8354a94548ca27ca95f871152b74a82dd2a51d645baa5133f)
(k 7 9 0x9d13a7b0f2549b4488b75485498c4ecfe82952724e46d269391b4c62b4911f44e8da5ecc4f21b44892a4e8fb399fc14a08a0c7c54cbcc62f45e92f2b53e7d3c8549f4a4ab4950f2bd9fc54488ca525398285f8ad195969f3c8bf0a5aae5f6596e9f8c8790835bc6552a5))
(br 138
(k 6 8 0x14e38ceccb2829d85f2ab3b32e5e10f3b2de9f33038a7cd213f2fac92b4cd2f0a740ced4ab513b25e8faa49e3188fa0d3ea3)
(k 7 12 0x4dc113598892b0be4dea29f8cad44dd3f466a2a9099a9632465521533313199a5719a8bdc8893125c316033f2948942827d0a8925ca59987711262a1452aa546224954942be9f0515ea5112528468f3013db15222229f2b68913e57a944a85f202af44cfd6a14b1f20a628cb52c65ef39)))))
(br 139
(br 82
(k 7 9 0x1964fc7f7dc8447c4953f2d32e329d142578af2a49994e484cd2a66e9f88c6c6590e4a94b5253e5494b10f47177a7a962dd2554cb632ff09b8c899a6e9b13e5fcae222fcaf29c9516ea914e9f149408894a9fdf6f1)
(br 138
(k 5 7 0x959f7551fe15b2b0fa4abede3491fe888a978c944e9112f6361b4bd254cb485ff31)
(br 68
(k 6 10 0x80c6c53552f10399532d9085bcb61278a548c92142455af466a12819e90915719a6ad42acff9682457a54cb6221ff318494d78b1424e8dc456a668444ff3715f1b3fe1231488cfde355)
(k 7 11 0x92bec495f6f11f6628ab92c4446d9a0999ead642495e3011394ea6e7f89513ec58d90933496a428dc9432e423fe129519a46cff84b14db3109b92a428c91b19a578775ea3eab24a46d9a334a29b32e022ad1b14962bc48d85a91a2d5035f5597e2212b4d12a5258a96a9a196ffaa9b61323))))
(br 144
(br 74
(k 7 12 0x11f4dc2d4a925e3e5793f1b202f12929e8a4a3e9d9dd2e1de461dc9f25e62ff0bf2b691c14a4c55e24bd1f8d98c41636415e21f69ece5492a5fea51f64c45a9e349828ab4dc2d9531b17ef180882a022a64a774f49c952a4bedff3f)
(br 79
(br 82
(k 6 9 0x20b250e265c644949ea06233711f85a0a88c6c568a12b64a8cbc44951f3487b14d421ed262248ca7aa4a4aa124aa49c4b61272f47d96ff)
(k 7 10 0x2745f95a792228d855a370b989b497a4e1568dc2cff989119f9ec4ae92535238c92780927928ab0bfada46a5bfe6213a1ecfb251567da3701292ad9fc149f892c9d1f4fd5622256d2519119524fa56c95e20ada4a4a791f73f7fc543d96e1c4be27aff46d422845f91b50cfe02b5))
(k 7 10 0x23e579f444ad45b9fe47cbf3fce2a51129fc044b4f13e97e2744e9367d8a8ff13a789f54b250b580a6246c8abfe4a4dc4d92e57c6c2784bc14eeff268a6c6450cf48c849bfe63051ff152623fe2b253c91b318a12922b663150ab2b6630509982c0446d5e2b49155c967ebd)))
(br 149
(br 120
(k 6 10 0x5f15a491125b1b4a48db252128291192b3452b1444a220fe89828a69e488a4e6d1fe2acb0bf928529131162aa41f67f21e92264368b64fc65c8d153fd253982827c7f6597e4922a4ba861295)
(k 7 11 0x47c5f2fc8da2a8f8f74557ea911b429312953a548a94b4da3ed22236a55a855a366d2d62a9f1392d4cd4f86d1399faf44b912a99695947ca907d6696a25d272b692cfe5a4ccb58aa7d5626c7f25c9faa42d4c5ad8a0d6e3e0b5acd6e7e9f8dc441c4da4492e17f552245758a27eab239b82f52f2f13d44a6249d118aa7e3709))
(k 7 12 0x4540da777fc94789f64ecab1e2772fe4b11033637254445a8f15fc74da16b110b59cc6d13012022d62227e1214791a4eaf080cccef1f22a4de1247d3349e02224ae424f74dc8596b2716b1f3da7d564640d22da7e470909e4fc55fe0851cd3efb0cda4a729395bac9154b6622a64aab0e24f5559bc6c2ae228fa4e15266a5c66877112539cabc494b59c99a9f8dc067ebd))))))
(br 101
(br 127
(br 124
(br 156
(k 6 9 0x11d4bc2e28722a96a7e8e97c2c8094792a1a137258acec1f64a266032313e24293a9a461dc93106762550d4069717)
(k 7 11 0x4d5374ee32f113191c244d6322842658b1998862a64739ec8491a024ee332d119788cd31489a548ba76a5909131132950a2f4ff378ad8431cf631cae3788ccb50918b21232f74c84d9bc4558e93242232851e62a9f5e92145448bdc96a2a4b4b61f52d1c8ae9f0da4c6425193c84a1a25aa58cb1d0f2f0a3919a9a2e6d5d9e23c43ea62852442457642a965a2ab374ec21d4a26ca33ed1e2b25))
(br 132
(k 7 9 0x2f49f8f8bd0da9f97cc428d3f150aaace3e18e870b3438791b53ebd97c2c80a2a465012b6a9cf56625f2106d50cd4598b35ed4d1798c6c8c8b2d3e621366f17a9f21e5e254bd21a7731caaacc2f49980a5a9fab9311370115598ab45997a63c667323)
(br 144
(br 82
(k 7 9 0x4fab5251254d95a21c9b2b4b255d252b4f34915a2d6c2890bb8b838a1c9363849c1492c5d3e1ec13e76830da48a1d6719079274fa1128cb1d261274b2624c525b48812ce333b48c4d8d62ed06254c749d4e2f39)
(br 89
(k 6 8 0x2553915a3292a99202891e266892bc53228c919c93445495b094729266d7e4a496af1313a21d2a13d32a1d32bb)
(k 7 12 0xc52d48093462a0a7924a274952d67215ac727c1cd2a6d4c8c50e66d09939a72b5448990ee4fd2e261b4abab5250e24c8899cad431ce645c99aeb14f22b4b50a15aaf436a5577311224a89e8b861638aba729d3b8794d9464e444933810c5abc4c794f91710ebd13145d0e955dc8c4d926177394a889639131e53f15)))
(br 120
(k 5 8 0x15503ece64a80a321195dc8c8aa5a4b64aabc4e92b313b8a9491323cc949cc043cc6646c7)
(k 7 11 0x22654c772ae9f91af41133991b1c16672244854c889a1512b31129c92d29ea9ce58e4f53111254d67398bc6c4f9660b32967298d758e31d393366a0e236a945a98abd13b21d4ac71222459a21d4a2ed132950ab39682168752b1c26a919c93751d1354e5ab37b89b21c1b6d22dea7a8e8751acc4d4933688751a7c24c53d474ece28752b1e2b19)))))
(br 123
(br 151
(k 7 11 0x10d4d9ec5d97a3c5f21b4a5079255e2f986a1c5e9157c845672849f2654661a6308acdc455f2f10da528f11b4917cc350e484989b5151e23c4bef949cac244f61b49110a369464e5230d43acc1324e93cf61094a91952acd0e24a6507152c6498a4a4ae1a1f2a58c9bd26c7)
(k 6 10 0x126c73c4849f28aaae56156f98587cc342243bbe55713af9bc1f27898f15a79313e515498929e6167f242988c78a890a129522abd262af87b9db1ca9acd571f))
(br 125
(br 124
(k 7 9 0x4442453e57c5c85892a162ec70af8b81e53e57c5e6e18a52d4b1763c845094f4a8c65793e8691722ea3a7d8f150899fc88a269fa384492ab72bc4a9130fb15a3a7e6e0a31bede630f64450e4f2de4653243a7e5ef1)
(br 138
(k 5 8 0x45cbd11757b1c4de16089465e33511249632c7a39374462e9f)
(br 82
(k 6 8 0x2752713f1b23224f2f2bc48a7e730d04fc5e7213e43c665ac70af8b86f2bd2a1e51925e8bd2c8bce45361b274f8af21617d258ba7d8f21)
(k 7 9 0x2f48cb1c63bc431e332725f2109f5e91b8b91b45d1124e2769196c658e29f1b22e4ee9ec726e4be3663d6e4212b21222c778a244debe9784be42935e92f8691b10f212366f24e8d927af97e2e09d2f90586ce44ecb42b4f236871254ad4ec853e08ca1672254899688990a7d8f31))))
(br 133
(br 79
(br 138
(k 6 9 0x2324cdf28745d1b2d2828930bd9ba0c878ca748c927428895788c9136949d113caac99a428cc34388fa32a561fc8556836cc5124dcacd1e32c7)
(br 102
(k 6 8 0x11942462be46290e4de2e4060a811214e6020cb218ca743c8da4d5213d90959935315f2ab1318ba6a2244151243a96431b)
(br 132
(k 6 11 0x167170fe36c14438858b93518a536326d0a1aea2442aaab33e4cb370a116d1220b3d555671b142544a136966484b7cdc9cd3c314c357243273d94f0f7377caac98a32464f657527449f2c7)
(k 7 9 0x828c73ca327c8892cca549d224653b39236464f9559193e58e3e51b0659ca4ec72028c9f2ab4889c933271669894b194ecb4aca2e529194e88ba94f23148289d31d0ea53088c8ca4d29452a744c60a929e6722ac4968232a444353182886c154a792464166252a764f21))))
(br 87
(k 6 9 0x1dc8c92a3bc345586f52a2b171094ca2e40a1a49537139a7aa6254de485333bc5d56f924a86a023e50d404ee16a4b50b014483da444c8993d95652a2632c7)
(br 143
(k 6 9 0x52c8454e43171538b91329642951222f88b8ff090f32149af4112730489e642849ed5614b2142526c718e2446d66852c665a5547f55c2aeaa9131e12244cd49496a543693a66c1441a9642b3)
(k 7 10 0xc73e47c98e10f0959cdc8b8bb908b33e52112b1555880a63172ce364844851549af44ae12b326ef93fd3c2950e4992b257214a8870be935e836addf24653906d7cc542549e24e57218692d4251b13b2125a8aa1248dbc96a42434df575984493c1e6421e6121126d8aa9c4a9192446d52a1c0c32111936c550937a4d8f2f))))
(br 124
(k 7 9 0x2bc574c266a7c55d3e5799aab2668683099a42a7e6e2bb0d97c2407da6a7e6e2670d97c544396e5793e4944ad0e5b9fc255253b8c6af22a4552a6296f92915494fa9fa387b1bcaba1ca69322547d43a7e5ef1)
(k 7 9 0x4356b274b48d89f8ac6445e4e669272f4b39682bf6191ad4c590c04455234fa42088a26931f598b325f1524e1f6468a9674986bc413f4d448afc356e4449b9e286d5e4652d3315e4fcdc5ac362e2bc4299a8aa7c95c6cf113e13e43d5c9216a955bc365f09))))))
(br 136
(br 135
(br 99
(k 7 11 0x15908752aa413f48a250a0ab1ed22895a885a56931ec8589c9c6768752c64113390ab24ea72d4296b010a888ca469aa49b449a92893e50a46cab1499dbed46c514e3ed462248524a915593710b49494f6ad)
(br 85
(k 6 9 0x4551b28c3b9362f8406b6a344aa43b91245448a255a11256a44426a69b3daf4256858c866a160209ca14cd9599ca362be44652566871134a71dc9fa1d0ab3)
(k 7 12 0xa1186a72cc0cac57ca4c2962e59ab4a30f99da0a465015e9ec2dcda448619366d224859ed7a16e4658685315f242d661ec404aab730c3d96e56acc2bcb34c8f9225264d93f495553daf4ca28443a2ea72fc43acc3c922429498aab4599155e9ed033712baa8bd09b44aa4b317a54d6c08544add6654a9e7a1123daf4b38c9552f482acc2f4b52a6aa9ec5e031b)))
(br 123
(br 134
(k 7 11 0x15f266bf1338ccfc4ddf64cd564cd3785a765311f5587f2fe7626e9f85d5c22552266fb788c71231927682a26732f0be4284f9e6424ec8f93eab78ab405f2250521e7f2f7d83b8a9152b59f98e879d88c9124bc7d56a320a5658a2b42fc650a14a79416424dd534bc18c776298e5fcede20e227cca3b93644d644fafd6a7b)
(br 99
(k 6 9 0x92a7e4629d258faac0f6839883da0e4b3b05a94d3e2657e5765e1ec49afc7ccbe324b456c545f95b2192c2c43856cdd3e518bf4ec25a8aa24ad4fcdcf6fb)
(k 7 11 0x11f1f33120a5ec6413ec55e84fc2df213ec5166315255e90b26df2654c8b322abd56821d9ab3136598c54f9155fbe42b62a2a69fcb58a4864abd3dcdc2267b6289fc944db155217723598c5177191862ee8e9dc95f2f10b3988f92cc264eea9928c50ce4b8f6bd2ce3e07da4c8c2a64648e7e48df3191f3310a6989f245456c84f92427b85854d24f991c94244cd9296a224972427b62c4d3eab)))
(br 125
(br 159
(k 7 13 0x2f4a931c6395b1510d32a321b5322952556bc41e2bf31d0e26678d1c639252b62a78dad3e21d6b6194c1527c8498d653b14da871214fab43e64a90a65e32f0a914f1717a54a650e18c62a9a8b97b5922e5ecc48ba0a5eab462912414b536a653e2f4a92b5871b22e21d1754887152c345c5ac861a115484ae3594f1730d8ea30b53c49d927218682fde33b7c8c34544beb649c844b95e51d3f1b5e98e7b)
(br 151
(k 6 10 0xbd24af90a59b889152a586c84909214b91711721d465baa49090e4e62e9f52827cbf3190ea526725013c9f42a1e66c57cbc48b89941498c5d3e21ca52255215e8919a90a5d7b1b)
(k 7 13 0x971ec639e2f91156385bbe4c778afc1f27120c3d9f28915b15638a4a4a315257cccd2b78896af52b8da7c0c67b139454f131addf263854add5e0ad6397a2f5f2456165346c3e69a3e5214c92d485155e9ec225e24862a4b45290d3e50a5ace5153c69a242893e532b74fcdc2bc7cadc51ca9529257cbc4628e244946c79693b0a55bcde424ec4495ac715a27d6f378a89ea954709f52cdc16b534fcc63717)))
(br 133
(br 85
(k 7 11 0x10d9bd4cc71323dd1c669525a8aecc58e16b5d4363616a89af4b331e1290c7c4868e3e64e2b4598fc5a90d4252162a4a5dab839d4d21436364245ac842df493e61296a2b3712d425495e8892b58e49643472722d4ee454c54490931d2156c9cf69f)
(br 99
(k 7 10 0x268935fa144b92d21b39484f6c50851e53ead0568fc48accf73b0629154257e7b4b83f18a10b49555132f498989c4215153da2484a2aad4faf44f880a4a7b0a58acdd7e314449556293462967250f217e85529c65e87202426aa2256a25e932927ca427b62859cb496c864a99)
(k 7 12 0x49d3b098a03273daf48a97e21c994f85fcb4424da2fe93155985284fb16124962a8718a0c584a7cca997c8668e6194f69f1122ae6562c246690a5aa26aa9534ad5539cb444a5624c9727d5b155ecdc57880a6273262809ed3e316431b13e5b8a53163610ea504f9ed22c513b2f48727d8a859c89f0775b8bd4fc9d6a087528a962d0417e9f3dad6430d)))
(br 120
(k 7 11 0x28c3691252a42212449fc82a648595a7ca910a46d1f45c569133f82acc4282fcad3ca7d4a6286910a7d07b5f95aa5a48b72145290b4944844b14b718a44a15530d07b2ad0a45c18cb33dced4a13e6d15485928872ac55a7c3193ea315628f3f4bcc64f9ed8af9)
(k 7 10 0x242f9155316570917a2dc2da5e9f54859a629f08725e5e4b53f0595a431b0aea373f5aa5a4ac8b84cb353f2711744cb60a484b345c90a2eaf1122247b6289756a7e1228c428852258aaf1094858a9f7caac46ca5ae8a9292a6aa3275aa430d))))))
(br 141
(br 128
(br 66
(k 7 11 0x25c7da7c7fa1eb30b3879febb087416167f94f8785f2732525a9cc3ea6c709ea561e255e24659a17d0f21e7fce58e2248cb342d8b387ce57a0b59ea326d0469dd6e4ed0eb31565b93e8954cfc989125053b5494d112b77888fc2c534ee59877224b387cee7243e130d13d549254f6465ce621dc849533d5985ea774f4c45097a828571bc635acf51317)
(br 76
(k 6 11 0x6d1315aa542856a6284fce6b50fe57aed2b2120a4aacca79fe8783b89727c773dc2ca9bfe3e1ec939b49516a8957b1c628af1fe9b27d6a2a6912d45ac2482bd0ee5e895578952d67e1dd2e25566a9)
(k 7 10 0x2d42d4ef0d078a44976288966a7c82acc938919c93a2449762b1c46846cfcda5984ecee8b91f9fa256a27e870ee9762aa44f9521214fe72849e27b4a89f0af5a89178a544fd6aa94493d46446aa42259a4ec1454a5566b7)))
(br 132
(k 7 10 0x87c6459cac56e46535670d23259931908b3958438fe7fcc62ea118e1ec8986abc4d662868a12bac52b4449670f9b8b303d966bb42c34214ca2656a2d543314aaf4a09664f69a2cd6e618c7263218595309598c85ff1f10f47d860eeaf13d3bc84b34ac8c95a4f5199091595a7e8e12ebd17ab31192b57a2b5429f2625089927c975ecac2b57a43cb72cc9fa6c365f13)
(br 120
(k 7 11 0x12b10a0ef3bac93b25ea30af21512b754c344f89f2dd5e16ea918a9f968214a352912af18a92cb62efb0bb07792a333f5482b4b24ca6a54c942a53592a271959889b142a58a2652b3d22719152136a9528992a5672590815a4cacca99dc962eff)
(br 140
(br 127
(k 7 11 0x89b3496c844ed4a6296e4ca6a0ef3b9faa4668a3548cd2a6424853f53e4a55d2d2433b89acc2a50a2d5152a51f13b54a144ed4b2d3892d27e9a86b54a164ac713e5995a2cd320db23454b392816d3e851b44d93e59a64e2bd)
(k 7 12 0x57a7c13f519fa2abd2a63b85592e53d4c775485792f531dd7a2d448d314cb344156f0d08752c8492ada98af53e4c44c6ba792ba47d574ee1aa50713da644b93ead6392d47c5289aa7a855390427cbb2950a6d11f63a429959c2c9096a2dd5e21c97a8e9f125a3b1e5a1ec36a2a51e261ed1592a7c4bb0d7afb))
(k 7 11 0x15b9cc35250a12f65e25462a84bda785990557adc2f55b2f869052543c89f62ab49e86292b2d98a663e14a54d3cb30a93695f5b2644ea724cab64b0b10f5b92d2f586284bd978891424f65aa516a4a97a53e5b318bbec8992d47c2b53f136295b05ba25522d533131522a532959e8ad0a25762e2d65a894e45a8b54a8bd2852d62a66621668f97b390bb59a642ccee4daa64aff)))))
(br 91
(br 127
(br 146
(k 6 11 0x4e44fde22ec9f8d23bce49990a54829329f13b90ab62ed3b9f8bf4662aa90f63c49c9528c96e7619a1dd532185acc8b8bb50845e9295285e28a8a9beca9c2e5af9)
(k 7 10 0x41444ad48b90af922e82a7c4654a4548ca94fa2d5151263bbec8b9ad12a921a297158b845d4b1f1769fa4c779091d0a9a4df635c5df29510146676b307b20e4220d524848c9ed6627f2121a9faa44a84aa14a127be42928585acd0e1314ac8448616b312a42be5321267dc847d9213da7c9dace0b2f))
(br 120
(k 7 10 0x25ab345d210858c942f90859987b93c34254af176a17c84a9a44aabc55cf68586cbc598692a61a2bc5da85f32514a8a88aced4d08531a9a214af52cbe1a2429c8a99287fa6a942a64b158b89384f97ea1a3c94999159b8892864f4d24a2be1a29444a16332f090a24a129295978959c852d252d92c5df2fb)
(br 134
(k 7 11 0xf94552111f2be965d8af97c24989177c879504276829523e57a944c4a59c8891948f8ee71a6ad41b52657a4e2ecef059084ce9b3749d171528ccec8babe2b0b14d5a90516b4d4c457be67217eb52a42ee9a939dc5364e9314a25489a6abe4224e9ba2f4922eaf16a54cee2afb126495521134d3b9390ef2b828216934d8c9391dc4ecfb9ca249dace022ce125754910a2ed3384895a4caf8ad3461ce5f30f)
(br 78
(k 7 10 0x8ac2c8bbec43a2a455f6a910f85acc2a4b322a549769512a2a64b53858ad2a498a55f7211394a834a54f642c9dc3d67010854541f62b4d8ca0229b1550890a5a8ac2c2be428ac4ca6a7280c3c5093196c5d2a464214a1a3c5490c4c4ae9257a5a4ac774392d4cc2ca488c96c3bbec9f8af52cdc54a575396c5e4af9)
(k 7 11 0x4650142be445e2a225524556609196c95157cc2c295152562e4b51559917255f6809213351513987aae850da5362aa12562149127d3304fa464a429b448a661613e5b1174fa1e852029294f4c69a7f7dcb5f265)))))
(br 86
(br 120
(k 7 9 0x13f052770d2469da3eff276fb10a17d2624e2e1f6932ed2a44cfb14242b153e1ff194351f63cbc3d9492652a17c7b10a3ca953e3fc1ed15558ab7fc7c296728ca928563891bdc45e724ee7e0ef3b9087da4bfd6725)
(br 132
(k 7 10 0x12b434c72f491c7c8b9665e89baf53e45cab8f81e53ebd18b1f63c2c5998eaba3e2ccab8cf232323cc557aff18e9192b17b5b4492b48d670f22a8b8a72fcbb23e974a957434ff12e42b153e09287d251f10aa15990b63816d3e8909f9b90f8698e7b02da7d0a48acc85a2644e1a285fe0f70b63a5d7b2f)
(br 144
(br 151
(k 6 9 0x4bb1c5d85f498858f6c78f89b2ccbb21a7fa5d7a9113e6393224ca19f9052547f87b50acd769d1378b8fb4f829c9f528f64bc7d8e1f67fa5d7a79)
(k 7 10 0x9dc549d89f95c1486966434fe274794f831cf2c58fc2cfb27a0f24ec169242d3b8c82ed273b86c3c3d976414ee1f5178f89724498a2a795e841522bd12abb49bfc284fe5189f26cf22945e91f639ec2ae164e4bb7facd2228c3feae5197c3fe7e89976b30bb348f24c9ed3b25))
(k 7 13 0xfb43c8698e17c3fcbe7727cb312242c1a693050f29faad0ac718e494859fe5f48af5ee2f4276a342b1c63a2428d8ea523a4893b42ace1f392665185b4f90f28d6643d335e89d12b48d0f3fcfb4ed254be7e5253b52a158f15))))
(br 81
(br 146
(br 99
(k 6 10 0x11f186fb07d549e2ff1530f11591878a73059d82427799aac78cedfe1217fcec9695f177dd844061e246ab4edff4f0f791a9622b479d896a7c51e5b173fc22b477fcedf719)
(k 7 11 0x8598ce491bc43e9fe3fc42aac3e8ee295238cbc58a9f1216187d1dd015589f8eeab03baacfacd03bc849dc667e26e46c57f87da267f9f427df6899fe8b8ff91b15e2a91e2015e8f193dcedfeb313f1dca1898772adfe1478b91989bc58af9))
(br 151
(k 7 11 0x5cd8f3b2b626c890c59ca2af99dc3431d8a31e628c83189c9f2652258f3b86bdc2a4f92cd363e4a113e3e58f194344f98e4cc7e9624331292549f30d149205f25482ba0d8e15d67199dbfc7c8f97f90986862be45358b0d78c4c4f9f22324fc843e91262be5fe45c7cc6427643be63227e4253490be62ec5788a48a99dce42bd8a5ac8427d8af108ea167278be61afb)
(br 125
(k 6 9 0x63c648090d31e1ec307721e878688cc3d8f3b0a91dc4861a0894294a578cb1e76ff1312f87d09f8c9c463b154a4044750a639e2c57c8f90c6b5081a492d5abfc1f25f62bc49695e27c6342b1d1317)
(k 7 12 0x31d8b314641c55603f8fb1e770d2324ec59a74c71f2112a93e6b6ab808ab1013e6ba4084494a59893adc860b3b86c3c294852d6620669c557492ae968cda4a3f4b0cd5483d9312ba0d8e1c48309d214cd388fb4959cee32292f923f4b16621c7b419315acee1a3e44dc8c91882b362e8fd2c3b844ad55259cee02ff))))
(br 151
(br 120
(k 5 8 0x7ca8444d9a548857c98f19136509213d9523fd8e0af5f9f4a17cc947c8875d98e95)
(br 99
(k 6 9 0x43c90a4a8f93b8c91987882a1331495197b9ec24e1e84cac3e58a0955e89549c245a8f3219883cc864a1c47d16696d56330b)
(br 127
(k 7 11 0x27c979faa49f8bb26dee87af444d3b969222169da1c6f87acc46491a17315e90b2ed67091315d8a10911da7ec54b82fe62bb4a93f18a97549230e70b12efb23e2d4cd509ed3e42c4b9533b23217a32a1c6f92aed67211664f89f9ef1949426d8aa917e5da55264254225490b1490c957af9)
(k 6 8 0x1670f3dc7b866b161ef91f721098af4ca44d2a2f4bf2bc3dcf69f5a89f43c5493f0b13e25d7b1362c242ecbf176b317ef99284b97ebd07b8587b7da7c5fbe4859ee87ace329d))))
(br 61
(k 7 11 0x3ed0b3e42fe16c710b5e88cbfc8cc2d8e3fc4f98e7f97f0b7ccb47fa164e6030f226878c7858bb335ff210ff908ff7cbc45989d5e90b48d8e0ee63c2c2fe172d7c8ff0ff31e0b3b1477f98f0b9089facc8293b7fb1ca3a77213e5e2f7)
(br 124
(k 7 10 0x44c31d5e18f474fc2c398ab2ecde24cd6ff09d2ae852f61645cff42c7fcec2ae26859ff57908fb26e63c5c31d3e5fc2c2acb32ed0aff9682bd3b5f9f4a17894c8b837aacc7858abbc42ee762acbbabc84559762ecbf85cb5fe67)
(k 7 10 0x1ee879fea9156c7273010ff63bc43fd9a968ff20aa39fef79f83fd533f808ab3fc87a262edff571ee7da161364aaedff319093b4ad1322efb0ab2eeaeff18e898c77fc8de26d1fe31e7220b398790b122ff1ff019691313a63c2c2a44b46543aeeaeff9091f44c9d86babbfde2b3)))))))))))
(br 94
(br 124
(br 101
(br 127
(k 7 10 0x11540424685849137ecc419c938a91927a7952839aac3fa7d8a3352f4e5eb211013365a84898a32a549424cf2c50da3cbd642991fa4c6122544a937253d64214a20d2b314044ac965a4f52f334f7132929374ed2f495eb210eefd8ca448ca4a2ec5854a1b58b4b9092d316122168ca274713b90919a5a27317e84f90e3fd1e2aa1)
(br 123
(k 6 9 0x4bc44d0d9d848a3e16494888e248c650d97a94af9112451eab1114549342cfe97849616fd42451cdb1547956a1)
(k 7 12 0x132509fc7ea5a8a848a15099ea3c7ea5a8a9099e8c79083aaad9a9f0a1848284db1513e2851f099ba1a23c488f54c5129f63cbc9495612fa0a5455b1423c7f4a89f1fc8f62a861208524666ab0aea964c6de8918a908798c9953e4451f377e8ab11ea18ac4c2659a25e88a168f4898e27c1e51ea18a92f0974fcdc4fb1e42fb)))
(br 126
(br 137
(k 7 11 0x4c43164246430afe6213ec588cdc92a6213f313bbfc4a8778ca444447fc858a1574113a559ff2124455c463225eb32dc88a7c8f14a9d08b5fbfc314a2ab98a244788f558971fc777f85594d2f13a7b2c22ae328fb78309229f4bc55976b78b83c8c33123c52d16ff24a98a757ea1)
(k 7 11 0x156c54552509f2ae6644490a2289244a99c44f92ea197c6430d422858a4bc55bdccd1872b4ee330f2665849da6d179292d038a6ee72f142a9cdc4c4910934ba865e18a4b9769918a4b99e421668966cee32ff097d5515508ab2229ca3d8a255550c797a42c5988a784e98f4b5fcc43b92a911768a8612fca3bdd21b084dd3f6113b4f13abfa5a864b0b))
(br 91
(br 135
(k 6 13 0x1b4cd14a4a9e4a929a9ca7480a1490a22508a12141f685a254a1c4a18a90b2f157118c866a160217f274844ea6e2929d7dcbdeb5d1222461a2729525a90a64a98092124297aa44265e90a45ea55)
(br 127
(k 6 8 0x49497891a5c642465e92c2c4cce250c5498c248c92f8a8cd4e501177314a92f7a86d1ea3eaa64b21)
(br 125
(k 6 9 0x1ea86a4aa929acd12a4650a45c4894319978a5a5e5fa764a88cb4a0a224cd1144836a3c7aa7543151253ca522547acbca9a969bc953b21)
(k 7 11 0x119434466baa91119b88994b34123412852b0912a2ae4b212320a33349d214bd1213b331b47f50c54434f5495524be722cb314044e976f56688ca0292a7457aac2451e528cd2fe63379687d0e31943436bd40e230ccec288a240da8f07f7aa768ea18a889454509569504ac9d56244a1152489428f9bbd6124052523229512508ca4aa4b6108957aae430b))))
(br 136
(br 71
(k 7 14 0x10907acde2a31e4ebf10957891509614349321d524542af377ac253e244af1229f0f59ba4aa963cbc31e8e1c65e2a4cd9b8bf3362afb085ae8c584c4c9797e2fccd17e66d4c579322ab193143cbd55250cbd2642c155eb2f3d92b4ed0b1223d5012171954b1d0e27691a5687335562fc8761c3cb6a6e6289118aa98688c99aa5316264564af7)
(k 7 11 0x44c4fbdd0f09f8684fbdd8e13344d3ef72030f5594c578c70c58ca02ab8799c5793e27cca8684fbdc27d130b63cbc97a1e1e57e424854f9091f72133492bdc3c8fb31aab2f3990124af70a54497f0b242fb63a6442542213133ec6690a3d6130b4f857891212a14fc2c96a2a90bece625ef786892a7c49d374fc2c84a431327648d0f0f55892bdc2fd3225a5fa9497abc5265ea3a7d130b25a90bed8e7b))
(k 7 11 0x25a84a1e22709628548ff6693aa58cd442cd4a465ea910f584a843d522638c53d613310378aeff31e324a87fa329bd758a14baebfd0f7ac84122f785848becff0c70d698965230b9689998e711f627c9b99986a18a8979ee4edfe4c62e244c71fe6b17f3185cb48b85f9953a6390b2ec6b1361bd76530d6672172f7fc853325)))))
(br 128
(br 68
(br 126
(br 133
(k 6 10 0x84a5431e122d48518f1f98afc08faad3730cc692296ab0c33784c4c1966a144654a91f2bcbf5ac845aa6e25caf27e36cd)
(k 7 11 0x27c4eafc4fc84cd13f170b5596431b08f8c857adc9092a9f8d8af4fc9ba6a9f8bbec1673b5a93f45e362051b4a9175f8a9c6ca9cec8dc5d9b0f1668b85966e8da144ab356e10a66a2c7b3ec4d50a9d10a8f28f1b4f81ee3e17e7e4d61e2553e6111e970af4fcd6209414aa155713))
(br 121
(k 7 11 0x6b27e9512a82c9c5a89fc6e0a18e8da1493a749fa4eb54ace44fd2a21442cc57e48c91d2447d567fcfe0b2d22e5b96a4b431ad52a0d64dc8c85c5d7f091233a96a0f46d2d49a1fe5fa84b517ea926e9f318b71ec2752a27e0a1ed6b770af27e36f59fc841fe9f91a3e47d1b9f8b52ca6917e579ed0b1ea4fe0a9f90824cafa6c2c8da7e2ecd)
(br 101
(k 7 10 0x45c82a263fd0f5d10544d1f2705ac5d0e274b582ce47f885bfd0e42d31828b5246272d1fe3fc5ac5d0e1568515647ad6270913a2760a48c4e93f1b7a8a9bfc7fc2d6b2123689a2e276162429ca269d2fb1b4f92d4e4a1105968853d5059ca7dfecd)
(br 141
(k 7 12 0x244a90ea850af23e16b515254d174fd6ab70ea13a54cfdea21f0d45c31d39aca973f5aa1c4b5224e85b424106a72d428631ec6f26420add6a950850f6b59fc4c4a4c221457c452227eb724e8f216d221448a3c999689fab70f264a7a16af9cc145a9364f8b52089c8e69120a7aa749cad45aaa56f211665793e0f69d22e9faa48ba7eaf0f69f5b87b3ec1adfe7dd4d1ecd)
(k 7 10 0x2a421e48c4e5a21b1384a1448509899f647d13425218587b10afb22f0b87b34829563582d50e9087b66cec3dc161e4c46b4845ab34335ea5aaa435a0a8f85ce42d6262469cad4bf15b559239cc161e3ed0f2fca9956ad9f70544e5b11)))))
(br 84
(k 6 9 0x8f19a4fc445590e4f827e33131564fb351f1b04fc959a2bcbf2369f90bcc21c9f2168f88835cf5213363626c66a7de72311e3148f8d89a9acf51eacd25a90afde697)
(br 76
(br 89
(k 7 10 0x27509484fd13f1b13a1bc878d84e84ebd577233dc3c8d84a8bb7ac85052fc5f95ea610acb039ad48520c6d3eff20a9e8b5909214b5394e9217f91b1fa27e0a5fd4c46d6a82c872e55cb54b47fc8488c3c5fbf6930b)
(br 75
(k 6 8 0x3fcf32467d8bf799ec2751b57862bf5430b1fe8d93a9090b3fd1b4387f93b2d4851b8284de16fd1063dbcd7e9f)
(br 61
(k 7 11 0x12727f1b27efd7dd1c87cec5f95e639194b4a11953e18e7f26e8da4e63a3c23cc74456abf127a98bf9ba362fd8e9f98c2c46d3e47c9bc84121acc153f1b9fbcc047c16a70f4d90924e79ad57e43d7618c8d93a770b5889e6bf578af1e6bf6388da4f05255212fc4a97ef344d3f23)
(k 6 10 0x79abd0b1e6485fe3f4f35f8bf59479ad67e17eaf17ea1348a120a8f1fa79afc43c8e161c42627a95d16a123696a4305136479968da1c90832a15fa79afd3e6d))))
(br 80
(br 132
(k 6 9 0xcd0bba6adc46cff2ea9acb0cd2fe4626aa0c8cba254bf08f3f9eacda6bcc6288f97f0b19b0f44cf63cc8f91ba797f0b4b87525566fd)
(k 7 11 0x3cd1b10e4657f25092adcf33483d9671b4451948cb42548710f198d9e621c96a4ebf88ad44a9ea928f54953a5a84f9237fc65296584eafc4b97f1979c842544eafcd221c87a5425d317dafe524fc970c589a4632fd21e246a0ca436c6494a33538d88f4a43dad487bd62224a5ac643dca5fa0ff8cc948da524a5feb56585ad25e6cd))
(br 140
(k 7 11 0xfb1099e99a90c2d1315f0f15623d3e4ec5b9274fc4c314934fbecf73f11e3fd36444f315338b2ca9a7e8f5591b3cc9399acb4453e46d113cd5f230fa478f399891c4d0b3cd5e1e67d3153e9715e274574f87744488a7caf85833aac872de1e1062badc3baa69eb2dfeb3)
(br 132
(k 6 11 0xf309f6585d799fa6d2462a690c6ccb3f61613f3d14d579de2624e95485e67b11e42dfa42d960eab3a55e69710f4aa2644c85a36955b91f11b9ebfd9642d1754dfab3)
(br 148
(k 6 9 0x3f455b2cb719a7e9b49710e6594154d6eb315e4862619a1667a8f123579dc1667ab3111829051fab566a6c8d8777e9535ba561e7b)
(k 7 12 0x1c4c5254b316e65905314958d84ac6de6314957e9dc90a6c4786f30d3623d563cd5e4f479a16f50f54789f7989f65c8cbe23c47aac4158a9f0c735abc53e3693a3e918ab27caf9fbcc9d8f5256362ac3b9eb3b9f8af91c3cf623caf1fa335969f3fc9f8ab42d5e20af51dc7aa553ef34b8774f4f51562ad0e1eb0b4ed2321cf6236f55bc3c4148dcf48dbd56e3d53d65bfd6739))))))))
(br 132
(br 80
(br 137
(k 7 11 0xfeb545422c9797897a5d5a1fb353d89727d96650f69792f6596f2911599a462d65e1ecc54566e584b0cc523456562df2f3f66a8f21e2b48a922cb4f836d253547aac27c9ba3d861dc971fc95a3c3da824669a59a2a9fa38972628aa3c8707d4f836b0d1e2a4b325d0e4644b8b54f9673d3dcd65f1b)
(br 101
(k 7 12 0x4ac66cdc8d87955a7c45cb34393e13c9755c4f92e799bcbc242c5594a9cf45ad34f27ec7c586564652b978b50e6939b67a8f1561fc9799a8f18a9f9bbcc454b354e5e54c4852e8acbe562ae3ef72929e8cd2a6b348c9ac56321669514b4494b36b148592fa997621e96b545662ff)
(br 74
(k 6 9 0x21e7b2cc263537aa560f6bb2cd331b1318d861599313d52b8aadc4b9662a6b3958b31fe2cc778d832afe3f0b98bf48da469084b984792447f3f6622c31526e8da5e56f3)
(br 65
(k 6 10 0x30cb716a5b825e32316634b7ebfc5a88f3fc2d5157f91f4d5b8f50f3371ea8f888c511223d8b317ec2c4f92f3351e485fef3)
(br 155
(k 7 14 0x8f11f1b11ef3262fd0f32dc8f369351ef530bf859e7493d84bd3213c87335fa9b2227e9e6bf10e5f92761a3c98add12264a587b66bf566b52367e93d888799ec889fa2fde66d988a923679d76463dd0b4451b25e7f83b4ae16fd4bb141ee9a445ee0a0aa32b889e42566d97a3e1617e6319a8f13e959e5e6f511b2572f5b92f569493de2315)
(k 6 9 0x2831f21e889e68dcf42cc9727e36479e631497a3735455ff3116a3cc79a5f0b4c4669ee42ec32b478795587988fa5c8fcc5fac513179c55ff49))))))
(br 72
(br 89
(k 7 10 0x3f421f1b7aa643fe0aad0f7568895acdc16f193d6168325e21e7a4bdea21dfe10f2f3fdeecb27a4361e214559fe615b85acbb9ec2cff659fa2ac3d96e55c3d0556a541962156e951965b84faad0a899e851d2f8dcf63232cb786897cd455c155b13)
(br 75
(k 7 12 0x12f27dea27d8b371fa95156cb06b629fa18f2f26f53568958dbfc23c8532d124c52a2bc4aa7d8a13147ea6b39194bd1f639ec32e3282a4d5a13f1b15a4bd9647b1c4bd5a27b37889972b7ac2c56a620eb35416322161a1d46b09f9b89f65906797a9374c43ac341cc634fcad2af30ad436ce2ad2f9591911232d2aab4353f13)
(br 68
(k 7 13 0x3f457bcc2d61a98a3c7aab44285bc344448a42cf56a2bc9f2b58a3ccad2ddea2227996e5755af508754ad49b370af7e8a92bde65ba0c7e8af0f642a7de62acaf5691b3fc4acdeab5ba541fe932dd5a0f7a0aa66f23d5631cab3fc638c57fcc51b4fb2c5b8b727e3615ead03da14b5a6ade1a13e852a51e13f3109f98c9c27e3665cf482c455713)
(k 7 12 0x8f11e379869b1eaaf1ea3cd2aab03cd363dd1f3720c4fb2dea21489b2d31629b448626569132b63212b1b1612b65f13236f386823ce62bc9f1e48f939770b08323e4ef37a8c52271915e4f92a53d963de6ef525e2b62679c36463149523e3f90547ab449956314954fbcc6296f56c4e627b))))
(br 84
(br 138
(k 5 8 0x17f4979a04545417996f0d05251e8179bd48c94944e8263ab426f2b525eb11)
(k 7 10 0x9b3cc5a9eb0b16aa08a9bd6233710b5b90d3d5e68309f568852ad6e15685ad51f1311388889d0444d8b114784d61627c8f89d055a44490bd4a0a430d79d6c63a2211985bd49098ec54c87fc84c75688c98e4de42f579a5c47a3e205ea868c53d431d2ead08f7ac444b84d4d92f3dccd4793ef3a48f3035a5d8a990c74bab43d5023d6228f9b888a3e2723))
(br 152
(k 7 11 0x8f45cb71fa176651768f5acbc47a369f166196895a98a22cb32dc4595a5996f5334882adc82acc4a8b722d12b59793eff12e4bc9bafcf65956e196c70c7828ca4ac84f515b9aa5b374fbcc4592e8c8c53d4973c8fd31e0a1fc975448b3353e1b42d2654b52a82bf56641423cdaf55b859cbc23cf659a542dc9f23ea6f51fe638fd18f2f5f91e3fc8f5ba256b0b)
(br 136
(k 6 8 0x414a9a5e85ad495a26ad0f64b84590a8913d4b61689a5d3ec513e9187b27ea64bc5b92f3dd4e1e27de62a73d53448d373c9375ad2616f5)
(k 7 12 0x20aad11391b1448e163d9052d5660bb5aacc82895a272f45d6a899e895089c8e1659c155a247132b444ad43fcae32e16414a9ad43687bd4d6b6197ace322365ac2cf31e623e17617aa043cd1b5a9494a8a4a57055689f216226cb46d3e9722723629132ec89996f712f5983fcd65dcbccb91c140cb97aed661fe4f49ccd1cd12b5246c58c856ea626f237bcbc97a471b25e9bbcdeb21))))))
(br 136
(br 84
(br 122
(k 7 12 0x90838a7b478da7cc32b69f82245b5b4fe432f1562fccd5b85291e9b31c294898dadc6698e939789361c3c4592f4990d31d3e1372f27d321234d9f649cbc558714da464bdf69f47bdc9ba7e1c4993c9335f8ab46d376691f4fcbf61bcc9b99a9790d31cb496a63afccd938792a2ae98f2f10647a46bf3361e54d0d31c5a44393f23a4a6e92a3dee4ac4788f11ec75fd262b0b)
(br 121
(k 6 11 0x27d4b0d1568a89f26d4b250ab8f92521b0b4784cd23a4a6f192662966f0d0da52c953ef709ba7e4acd1194ad259991913f2b4958e4861a12f5148444cb66ebf)
(br 133
(k 7 11 0x2b4ada26c5096d6d134288f0793988f44d569f91896b152e17f254ae2a7d11f49e1a9ba263153d5545ac36b608fada26c54b886d6d374951391a44cd18e478f74e52d2aa96913ae9c6324b55d0899ad1f3d4491b31cbf25a8f6292f49d1b0bf4390649cd6b70f749cd638a3e1aa5)
(k 7 11 0x16f0f04798d6e6193f1b1472432f62a5c08947cbd0e21b2f23d264351b23cc74f831e5a8da15873f08727e36868c327d8e4341ad6e8924c9f47a944996e5653e61c54499135588aa4a2bced234784651eaba984fd1efb434435254db1c45536295f693978a549443d567d18e55a2455b1497c34ad6190d44c52836a3e469b11244c62c8d1eab22a869376391547bed3ef7))))
(br 76
(br 133
(k 7 12 0x15e4863e1ea47e7a7b8786724e909ed7e21e93afc7a8b58cbdd1f5305a9ea8f27dee3f57e295253d59a3f497ce6562627aad4528398d6972fd8afda4cdc66a431b04bbf491628ad928fd1fa5aafe6218a44a1c92c8423e3292bdc3892d485273dafd4ac7)
(br 79
(k 7 12 0xf319aa9bdc5ac668f5496425d1ec4495de60c27b22497262fd15b7ac85f612e3f4913db1411f329ec9b90bd5ef3719615e56042a268f2d4844492f337d9193ec4b4f7257bb1c4be6227f473d9121fb471fa90cbd2e1c49099b3779890a33470c63dcbe271b)
(br 151
(k 7 12 0x899ee3dcfb44e521ac52966f79b89b18abb2ce3624af763a1c3ed1b438e616a7ec4cfb47adc7b873335f69316a50a4a7aa6222caf314f52147da621f68daddeab5449490e31944c8dbd44d90a2d57624a7166bec92a7e63892b1d3f54d26f7529665724a56d3746dea46c55636fd8991f4dc8f31c23ea69b98f237b8879fa96d4c92a932115e5acfdf67b)
(k 6 8 0x21efb0cb52bdc5f8fd43d217dc5c335ea2fd3710644c3df6b704fd1e63bde46243372429ba7f1b798f715b7bc8ea67b))))
(br 102
(k 7 10 0x3dd0f47c943cd3f150aba491b9e879cf56a2fc9bd262a47c9bbce4a54c43ea67b3cdea790ca23cda244e224cab13f1b3c93f2162c33f7bd1e4a1ec42e6e32e36575a91b1ee1ee1e8f7ac6432dee0cb7ba1c9397889bdcf729)
(br 60
(k 7 13 0x13d49421a3e48d3743d1b3ec8dc7cf646de6f50f55d8b71ed55525313d6ba3dc41976f52188dd763e46de6b51313288997f315a9491164f9564cd134c4cb5d25d4afd2362acfa4dc8faad55157255292f2fe6226e4f20c8d9571f3cdeb15)
(k 7 12 0x1eea53d4890893d642524f57b8a4a62891ee26ef77aca4c31508a8bf62986621ef290494b977190899fcc28952bf4908fd575275291b23d8a4ddea44c62bdc62bf63225efb44c9ea4a4ddeaf794a44295317d9ee7a843cfd4b65e5f9cd271eebb8c8f511f13057524f661bdc3de7e8b8899ecb725ecb46c8fae87dd6485cc4f58aa1c5b9373d92744d1e3ceb20f66198afd12b5)))))
(br 84
(br 144
(br 121
(k 7 11 0x11522aad16a083a69f426dfe7d9c54a106c7083978839dbfe2b191fe2acc70fa66bfe2a20c4f97e45632969f54b2525e27f252764bd3b52a471903cd26665454b978ad1c52f9da7f157fbd4116ad26c7d1367107acfce2838a8ad4b8acc54b512fa4827c4f38cbeb2f5448830c3378794f9c54b0d)
(br 91
(k 6 8 0xa513b2546c58493a9f0d8a8ab46c17d1238c354b0b24a236b54487d284892b62a24a1ae328325a1326b8c9f48da254aff035a965e46c86a372f8784492f43d06a5277151061ac35cbe968dcfdfef5)
(br 86
(k 7 11 0x1e616c50ff42eff150c327e2a48e1e25c9f1864d8d65d8f2677fbd43fd1649c943fd0b3ed8a2b68b43cff3edea26c9f918fb0a5c64d67dbfc63a1b0b4b9591fef58acbc18a3fdea9f4487abfd0b44d2f1b)
(k 7 11 0x11b2d40aeff4d82edfe8324c54dfe7da6c7d97a943ec4193620cbf21e9b97bfd0b52c948589b3ed0b17e4d835a5c4d906a58cbfe5e26c9f216978db1427dfe4fc48d367dbfc1fea54dc3e5e1764dc3c48d364b89b4fbfe36f5))))
(br 121
(k 6 12 0x282af27cff25a20c6b8a8ad224834549112e7fa86d293835a95f72f0ff3ed4a5088f204c71030d29626e76ff10a4cce292bee2abf2468a89714d40a95239b9159292325686a945256a63c54e2f7)
(br 141
(k 6 8 0x12f1ac4f51e1434f4f98f0b2961b4a59e852a44a166c944fdf613efb3fe9606ba9bfc27c879fbee5e2ac11ea5a9a7eb7669c427e7e454ae82da7ea21ac9a96a77b0cfdff13)
(k 7 12 0xff42cfb3dc7dcfd23216939f7151237b9f654c9fa45fe18f15859ac4f8ff42d4a42c9f9189710638a94628a9a94e21c6161c5f61f72514a717bd840f735bfcfb628cd48cb504dd4dfe13e16a538d465e990f743c91d465e1224b8ff91bde723dc7ba16949fe6391f254be2aad10b87887bfe7e0cd41885b3512911fe5de167d83fd064791355d761e71528ad3ec12e167d9c485a4a97a862ab7))))
(br 126
(br 102
(k 6 9 0x32cff44c49967252267d93e43e760d65e25e357fc543dd179489f8d8a995c9f24d1e5589f93b52e932f27c3c91615d1fa689392d4dfea50f746cfb0bf7d9ee5e4f89f8b8bb2768d95dfeb5)
(br 82
(k 6 10 0x65bdd1b0f3130f7a982f97f2913f1b7d8ff1e47fa2c9f4b0931b51617f133cc8dbecf31517e7984863e7524dfe10e2632c97aa65f7ba5c898ff4bdeebb)
(k 7 13 0x4bd213985b97e3dad43cb16965d8b50f77d9cc09da3c4cf73d9174b9f87f9d52e484486776912ca3a76fb8a9a49287b2ed3f2cd6a21d2144c3992f3f62a4497a26484bf4bc90bfc9097efb2de5fc4e2a484bf4bc9091f196598be572eea6ff0899993b2df474bc865dc4d6a26e65d4cf344d8b31)))
(br 102
(k 7 10 0x3ec87a42ff1f60dabb7fad4c0a42f50ff528fb3fd1e2427308322d4aff1157b9fe1edf68fa3c9415dfe3ec9711ebb27d331b04ea372f25a90c7c8da7e1616154d3597a3df64d42a671529672d13e5866b1510e45526a3c844793ea9c6dfecb)
(br 90
(k 7 11 0x1ee7b21cbf0b34c6160f67120df61c48b20c599cdfe5704195dfebb2161e4873885da3e271b27e8a889c5662296fb2a64566f0b2960f2835dbfe9a44e36b711e24e7b45c8b89eb72ee5e48443cbc97a3e1642dee26af72a72d4545d96351c26d77530cf4b2bc85fecb17e7b91b2472139a4e26aff17e7bd862af3)
(br 138
(k 6 9 0x44c5da3725226b725e7d9217f8accbdeecb2425f9257bbcc7d8ff65a5e1b5338d87dd2e4a1219dbfde6790ff89898c2cfb5b8fb3dcff658cb79851def599291b3cc47a3661c95ea9d)
(k 7 13 0x55479bd43ce4e44c878dc94659e63ceb244e624fcb39287549497a7a32dfe495f68719642cbb5bc4c7995365bdd232d13714d595f6ff978f73ecff23e7fb15963fc32d0e3fd2ec53d636928a58834bbfde61e6ab11f27e167da1f1b05298acba58b75d92eff488529eb370bb7fc951b07dd2cbb929eab71764b9ee7d88f8ae49d2c4d926bb7fb2c4f97e52c977fbccda06965cd497a1e59a7f253d53b21))))))))))
(br 102
(br 124
(br 91
(br 122
(k 6 8 0x13337274ab0a98abfc4865e93a223fca98a95353490cbd1187bec2a4ff2750e2455643d2707fa0c7d48cb5330b)
(k 7 13 0x11345d2278a144888b9fecb90a9421452b2e264b4cb276173125a3c5333f5961e289428a98a8889c445cfd4295e891f685a2e48445d12fd7fb2d4b1921e1fe55a450b01099898fb44ce244de21295465eb09fa610772a556132cb7fc8489a441292666e4868e97b2e26f19e9212172d21e2ad1785ce60245c7896542819ebe97bc5971313a55c2e6295))
(br 101
(k 7 11 0x242991f689a168b88ba0462838c845552d38a4632ff52aec7891345d023fcf1489292049e9121fa918cbfd4ab31e24a5210c5226268ba054a484f12168bbed19216f54cabc5793e204409229f22a90d3e163143150140abe2e23dee1ea8ca44484fd409214cb15feab)
(br 126
(k 7 10 0xb32bc9d90fa48409e255d24af89a5427c4faae2685cc43fc854c8157117b9c457a254b1922625689aac8895ea540893226af448465567712b46489a173155a14859fe931569b93711e8793eab8cc4532c5)
(br 136
(k 6 10 0xab0bf38bc54b1908555953010bb4c848d19aea6449a055617643d569985840a42997dbd445d5e3dd0f55887a3d4a10e1030f55a3d520935493f371197ba1e8f11e42d134f88187aad32c5)
(k 7 11 0xe240aad013fc57bec4ee32214933d5fe2143dabe26314af0952257e3c58a937d849a9495078cd444a963228c44a9451a5526242fb42d0f7aafc4290f0ff8cc85261ff2143deac50909e2fb4a9213c6327aabd332f)))))
(br 84
(br 91
(br 128
(k 6 7 0x2d54d2171714d236767987711af50d6af8dcfc1bd1f8789d9a51189a1643c1de823d6321dcf546cfe36b3)
(k 7 11 0x126ff4245352d7f82bd4a8dc2c8f8ee49bfe7a2ce1295096d84ab46e161273d0e234afc599ddfe45455acc558f3479c6232511242d6609127616b3928a6a256a06b96a3eff1070b15e89529412247fa16711ff218ac649781ae373f7f9f685a1243c8f21eb311579a373f8882ce76ff11b7fca416644c6e1e0d71b7fcfe42f5))
(br 121
(k 6 9 0xff22a2fd4b253d45f98a1434d1432309f5acac17e9927e47217ac245a8a114abf928bf27c4fcac2b9264691b4fcfdea21c256ab27e7e6d047cae5aa562c448b899a6d3e0eeab0538da7e7e4492f01)
(br 81
(k 6 9 0x8da7c8f89f84aac9487aa02878d83d64652b15570f1178dbec22e3213f49c85f6404f52ce72284f511e44c649fc04b32268fa128c89fa7e02c58d8a513e52a46c52ce4aff)
(k 7 10 0x1ee7fa7c7faaca521f0105abfd094053e3fc509eb0915f0155c6c498f74f909052b16570f18af755c444bc8dad4e214a3ec85c6d2ec54887ac8e121fea51237aa16295f61ea49b1445afdff2f04fc8dea3d55e1ea3ba5d8b1b9085f91e42d56b54942acf742e462fd2ef50bf4390b52855c7455a269f2430b4bb162299))))
(br 89
(br 80
(k 7 10 0x43bdc4a65e8bbf51b0878d8832928765bfc0898cbfdfaf125e8b9e27ba17110a394f138ca123dc8bc24f146c3f9ee859ee2222f2b42c84a331b2167b7e897c24a3bc48ca1243c2d172364650e8bbfd969f1357fa1e85887d4d4e8487bcfd0f1ee4263e0a78cbde7e4254987a16223fcf722a5290b1912a29d0b097e885c7c2163284a7c2be8790a924ebfd96ab)
(br 120
(k 7 11 0x7ea542229f8ca4432d3e12b0113f9da2efd27ea4c156e8903dc652265bdc8d9fa6591b32e024e48b94f4f4778da53251212553d9cc045b94a46c6b42997194881ee76b711f4ee26fd12a8ca031b12a21d054fb2d12ff)
(k 6 10 0x3f4cb117bec6c2770f4851b8290b43c9fc6dea21635bfd1b4aadc2a73f8ca2243d1f7e99643c7fc6c3d4452322360a59256373f0d22ba17215b9130891646d8cc6d171fa65c853e91)))
(br 79
(br 120
(k 7 10 0xa12268ba14cb272212909ec8c9b542ab0a11fa65a2499909053f44cc94226430179abc8ca4a7e9117b92b05b52a3c45a6425b4d44a42a328e7b8988e9254de427b22e9b2120f2a588cade6bf22e0f69180899237174a84068f1323665bfd052268dc5d12b7)
(br 128
(k 6 8 0xb50f6b707fb15962d5e6a11e63cd5e29aff0eb1b4156e8919646c5a97ef332d422362ade665a84da236af1968dadd1317)
(br 132
(k 7 11 0x17ef54c42fe623fc8cc2c62c4e427b1ea4cc1f5572162a5c4084155f1b16eff90a244846d5589932cfd4845355b8d87b90c4cf322a44c5d5e3fc45e6f1110b45e6e7fbf41362d9b4909ec979bbcd7e2228d92b799b479913909ed6aa1)
(k 7 10 0x2ae4af71562ad962ac5aa64cb14b218dc2c5aa422fe4a658b58dbfc979562adee2fcab7f8ab32e2efd11b2ae0a929ea2ac1dd5697628bf2ac6593255c2c26f595256a4dd7ef305aa66162d51b2ade72115646c6296a46d4b3779c5d4311))))
(br 139
(br 64
(k 6 9 0x314528a57d862a35e6a1057996b5448bf48d1522543091125282bdfa15efd4aa969214679afe620a9a5f4952bf455bcd8af10f35f95e2bd1227a438de579b42d5e66597d5701)
(k 7 9 0x1222ad42285322644c956a19f9b455c546292f444fd3cccb50a943fc97afd323c54a3fd0120297bc56e890f346c8d9191b2ae623fc8dc8c3ce62931e665aad422dc7e9e646c9f95ef355a841948da348d93b0b5ba26021e731224519fa15e8d79aac15efb7993949444d25faa51365789fc9497cc57e990fd495019f8849e47d97e99988236033f11b3144adde295))
(br 144
(br 69
(k 7 10 0x20222444cfc7e932bf78adc2951923252bc43c57e999784497e4665ef15bbec97c2c5593f5bbcc2ac82adca5488465057893f20b4d80add122fc65a94ab5092516a2dcb5449971914a9297e4656aa13d532ff)
(k 7 11 0x32c4a57e57bccfd0ff659e63fd1f7eaacb70ff5189fa84af798a327ef35587b2767da363da16895bc042de022ddf609dbf512b78984957ea52ac4fd12b77fbc47a8ab9883daae5a257231765f9ed422167f9575b1ec7ac8c46e173124655cad6a2bd133fde299))
(k 5 8 0x32c4a57ef323e87aacb71025091b17ef316b2f42e623ccab91a645f91319679c2556f1)))))))
(br 98
(br 124
(br 126
(br 137
(k 7 13 0x45a1c7b29c45c4bafd4257996a50cb428a15f88557a7c5282649e8baec4b97613e7ba5afd42ff15e52c95a5d964287f8de2793e854c8bb15d9ba57090877f93f4b2122baafa7eb7a3cff27e628550884d744dd96971974b119a0a22146628544aac22d7e22422d7ea14f84ee62a113f3e9338ba25562336514b50a7c8892157a254af1)
(k 7 9 0x55cac63a671112b4f98655c645d8f74dd5610a5da0676102a7176a5142c30859e9eeab95c3c508aba649ba66a18ea4a524509573727a13e6ecb08955cee32ff07fa864254cab8999ccdc1ef3987aae561fe9317f310ff2ad763990aa5a864b0b))
(br 101
(k 7 12 0x1570b0ca8c88caad123fc579feab5090b14a57c5c57cdc296272910b4c90b45d4ac714f85a268baac45d4a29b4b13d56ff3cc844dcf73fc98c5c4fa23135587fa7c3c931369312571342aad424ad2f1764855663c2c27d57132465dbfd330921a8ca5625e9f7d890a8489242a711eab89889aadfef1)
(br 136
(br 120
(k 6 9 0x11730c9f5dc565425913d5083da7cab44c244cca71532b1ed3e4cc23e673f55a144ed0e1fcbf618a9137230f7134f899a469f0a991a3d56f713389933979374bcf64cc52cbd46fb)
(k 7 11 0x27a439470f14e55a1af70ab50c84868a312f4658e87146c38784f887a158655c65ee12618f2f438ab51c3cf79c863a8e42a912b4988728d5610eab6185da64ab7b854a1c4f93d3dd1eab1525593d5566e63a661610aa1264a91463d91e57aae2709))
(br 146
(k 6 9 0x22e7baa43fd262ad422ac31e1609b2aaa5fe9328533212767f84ad1955a16261474be32fb3fc24d477da77170afa591942c4d46f1)
(k 7 11 0x2770d3ec90849abde31709330cab7a8872771730df61264d9eaa980c3c84a421ff095087fbd47aa7c7f890bfdf693548ff06927ca58c8439a4a586bec5790b13788c745d0f26e639fe4a5373fd4243cff7ac847f9267a88f3fcbb26ea4a7a989e48550c248c90a2a31d4648cc867621e465ff217aaa5332f)))))
(br 84
(br 82
(br 136
(k 7 10 0x12e4da044b9371b2167baac4db1c4098ebf09b9797e89887cb50d31e162c2ab31c859570d7ba3c5258e898f11869dc349db1c8f98eab7b90d25e8bbc44f90ec77da8c4f88da7d1f1eb3f518789378cc35ee08f27cc399bc44788763cb57ef3)
(br 120
(k 6 9 0x11346c47c4da371923615d37257f9257d91f86a8c2eefb8b88bbee5292852e92a3133a4a4afb8c838d244ecd26189397d3447d3b36c961af3)
(k 7 10 0x3fcf724a89c6c3d50220c7f9ad22991257f8ff7a9254e68211e63c948348a8c9b88f868f740835a3c47c948348bcc7fa161370f12e4dbfc26e1e7fc6dea42c3edff2f4991b2669da36ff1562ac9b20c5b7fc7c92844a4aff7da4c0f30d1f615d32ff9785f25a718dbd54721)))
(br 75
(br 136
(k 6 10 0x8da7cab04364278cbd2628c9ba3651d8e994f92f4fd86fb0a9a5efb4f8f1618898778fa8c8f55bdc485264b48dc849797ec74c91f0b)
(k 7 10 0x51c34fb126485330b1293c5f64f9194ec869e2fb49863c2450c847dbc4486161f61d4d7217fa4d5a1fe931f67fbd463c247da1606b8ca4c7dbd5ff214ccbc03bc069b1f1fef5519193ec535fea11ff1f1297fbd586425013fd1311f7f9eaa355890c042329f7f92185c7c8088e93eff90bd5331b))
(br 145
(br 76
(k 6 8 0x10b3d4a895197a370912f7ac842fcd629ce62acee23626d8f6518f2f42d0e42c7b91d79cfc96cad1f11)
(k 7 10 0xf744c4b61610f0b88a3c44ab4a32027a9013d6b64848785c6c21b2f28e36424bf21288bdd36f31364f90d4389f21e361bc1de429b27d5a2267f9ac1ddfe9b1fe9490f1b51b0c4fdee27e262233d8d8f146c426267bc451e4e4404f13ea3b2510f3b9134391e43d1344c4490a029ca22f55184fd2c4351f3d6b635a8c8493f88bdde6ab))
(br 68
(br 136
(k 7 10 0x4bc979ac47a1c79ab67da8c7ba2646cf73cd132b88f85aac4bcbe4ae1e5f85597c79a1e7ec30bf799ee23777898f77a90d2ac47c2cfb44c8691390c6c2fe56f3ad88d957133cc7b88745df646de7771f679bd67e9f)
(k 7 9 0x1e2fb1e2c31fe1ff213c5f6930c3276486b6ab879f7391e28492f9090f44ca31e290a7d861f685c849b8fb7890b3ee4284cbd26ad0a0c3c8ca26ff519093c44268313478ab0ee2fa8c9fa1d861fef14243ee7f2110d78a4284c4d3f1b12d49d0645d1908fa37414f9870d7883bcac9491ba0c3612f3))
(k 7 12 0x7fa1b211f64f9864055627cab47c94808ff086a328589bc5211465362690c053e3d4f161c6c979467d8a31ee8f55889aad1b1ee9793d8d8c751bed3e3dd1310f1b23655a8d871122e2aca4906389f63ba7cc3868ab1f68da7e024ac969eaa315955bde22f3)))))
(br 120
(br 79
(br 68
(k 7 12 0x2bc7f9ee56d1b2ae3e7d97c90c4c7f9f62aca6c8626cb1132328fbcd5e425114148c8cb3f63eff1e688bdc47d3f7ea231355cb414719445f62550521aa379a4c898a37d83da57137e823ca3458f7133ee2228c86895d363288a15e6bf12f46d0a2925362222e5f135688725442afde64351f23731222222aba4a962ae9b130a4a4d47a6bed4717)
(k 7 11 0x79996889fa7d08bbf48297ef3529a43d8f74b8f345e62222f345d4b3926210e8b9e7111e6af52c643883694a47c449287dc64be8511391b2d4e047eb6775192af344d5e911014448b8bf88d24d211b36cfc32df6971a41972353a443cccb7f9217ecc4569e6a58c8cb26a8bbcc7999688c8c7b25e12a1))
(br 99
(k 7 10 0x1122332f5388957bcc658fd32c4bab492a35fe0f69508bbfe628d7987ebfc22f3146bcd024649fc3488bdc8cbfd12ab23e4ee1a225198883495a51c5df60933cc94ad2324ee3efd7f9254ac7d91a97c5c103493d823d7f4929cd31925e0f72f578489134d2568b88b4ee5f3934c34204f64652b2fcd23dcbf44c45e6a5)
(br 134
(k 7 9 0x7b32c44ab41a65ea315a256a736856cfcf622eaf44bcc799461ec811268956b0c32cad196f724653e625667ef33c842946f324c51c5d12ab17e4584be22f74788b96c89a2eaf22d5a2733b48d2f45c8b5193b4945f9134925f391398f8f72fe224e4418f72f57a048893f0d32f49a2de6a5)
(k 7 10 0xcb4445694a1648914656c64a597bec55850bf42857f1161c4c1fefd528928773dbfc32cfd44c4d5610579a9406d46bce0a848cb3f626ab95a540a15f95af3988a3146ad1fa4aabd1214b79898a25468d558ad28c97bcc24ea624e5e224ce3ec97bf5e626c98afc8951a5482911a9a5e54ca4cbdfa2342bdfb2f79a054b17))))
(br 132
(br 68
(k 7 10 0x8b8bf498ad444f36190f55a2c0ff98a656a5792116a6f55a54799961373109765ab44c52a48596ab242095859de628887bcc596b54cb1c44c7f98ecb568cb222855588dc4d22444fd20c90b2c65935479113f5568dc4d429f)
(br 76
(k 7 10 0xcb46c8f10aab236bb14655b1c50a021ff2f3cc7ac6e622fc4f5febb2ac8b2163f4cb7fa3646e269f908cb17e65c051f2728886165a36524cb255e60ee5fad40ee8ba4996ad85cc58e7b10b9787acd489a367fc84909febf2667ea6a3f489b2e42ab4f91b23e888796588fc855653c2d8e97)
(k 7 10 0x9f21a639114f9ec4a91118e4456a7b4fc8c65a568698e2553e9712e0ff7ea3646cf395b0c8d9177992b7e92b91aad2a45cfd156cb11b2fcd2f31138bc446582e9a5e688c8c8d8f724e8dcc5e61fe872ae427b12b8892b7e9967f9218da5d3ea1)))
(br 128
(k 7 11 0x3cc8cad47ec5c2ac9f6584fa5c85cc5fb210fd063c2d9721538f31e6c75790d31d4647ca31470d6188ba1a8590b32e462d4f64bce423e0a1ec9fa9d0e51c653e9112d638c72ec63b2e422d44b4fd55885c14872547eafd6ac7236659f618f1f2fc5aa7e162acb6aba65ad4bb7fc84f627c3f47929cbf85b1d2e99)
(br 136
(k 7 11 0x5f9f62fde72d0bf4bbf427ca517ef39693f176a57ec5c27d2744824c7b7da2e532105f956fd4b8ab0ab7ea94969fa9f1fa818b8f729d2d052ce5ee910bf9b9063dd96131b7bde92b512e5288925ca510b7bcc5022636f4e4799f6859ec9ca9497a4bf58e4bc499568594a2fd2f4b87dcbcbf3da2c3d94a4b8a525c7b42d221ed6ac70fb44c911f689ad4f626efb44c914ba7e4299)
(k 6 9 0x10f1f685cbc87cdc87aac264a52ae5a1032f2167fb2e424fc2ed02a57ec5c3dd13558f35f9223cc89c6d6a0f6ad1f67fb2e4244cf72fca9a5e236977fc842ae7e52c5dfa9f)))))))
(br 128
(br 89
(k 7 13 0x46482afa930f10eff2264aaa41bc87879fe8923e4161f1109587889c7c8dc3d12fd0a3c6d397f843bfd12cb09bc2dfa1c42fa148ba86369f03d53b3da170f888af0df1f1139aa12177534eca9ce4858f75790bfd9613a47d571304ac7d0f2fea613e57cf4bf9b87726e1de96bf63c2dfa2bc4e6171f17685c3ca9a8e4f53b2a4bbabbfc98865a76ff27c858d6af9ec5c15cee3d90f3f20a4a90b43b1e3699)
(br 68
(br 99
(k 6 10 0xbf091bcd7e439ec458485317ea227b5f87732d0f0b087a3f0b7e87b2644aa1636242ff6585f1bc6b0de2fa5488a1de6ab1e6c3)
(br 139
(k 5 9 0xa332cab0ab1ae7eb713206f3ba3f395b9970b0af27e775ba36425e67e931889968d)
(k 7 11 0x1fa2663679aac1fe779c9e6c327e57830aaceeb70659edfe858f3559393d4cb5b8f361a2c8da224848b7990f46d113cd563d56e3cc899fe47d217988d15e36b79faa46193b47dfe4e487a1442c7c42ceeaf30e3642cc38886322de62145494154d0a632228b11f2be829d93b46c9da0b5b3fc9dbec93a3f0b9c927889dd6f0d)))
(br 145
(k 7 12 0x27c4252a6393e8521a6393f1112a6384ac6c47d2aab26c7b4fbcc0f72163b2c1218dbcd3ea11567f89f23c2fa8e3628cbf25b13888f51564da7de6a91963fc4d95e3fd0f4fd768bc6c5fa7e50a3a8bbcd2a23c4797e4dbcc4da124fdeb1b5488bc444d850c84f6f30a190c6d3e4b4af09557bcc42d7f1110b8287f9dc9b90b2d8e99)
(k 7 10 0x2ac7aa3a9907aaa53e1ff1d3d5331b08e9ea9f5489f5642b93ef51463592a4797f1d4cbcc5593e4a88d91b79a7d42236ff17e57bcc8daa67d9fe49d1f1431b79a7c46d117d9fe23c952fde6c74c9ec659865b84790b1b3f5114f8833d8b708745e369f50890bfd0b45c8593e8b88763c6d1110b3fc859fe4fc6e42236ff0ee4457f0b639ed3331))))
(br 84
(br 136
(br 122
(br 123
(k 6 8 0x40a1a6393b48d0b47a1c458a58689fbed1e42d8e9f13f949374fc43cbe1a2669b63b0c4dc9f47c8f2693756d1548ce2ab)
(k 7 11 0x4ed232464fcb397c6c99a76c70a38dadc2fca3a689fc6cc743b0c908a3484e228d2144aac4bd2143d4a4bc6394e9f25243b0e7e17e9f2dc9b8a39fb0e2afb13e46e3e878710c79ba3c9598f0f43859a648aa92869152cc891c58e879790d13e1c50ec75fc2c95a6e4f91b9f8a4cfd4647c528a19fa7e42247214547dcfd7ef3))
(br 134
(k 6 9 0xf38ea465988ca0c8d885d45ee95a3c909ee9b529c45191e28d865b885adeb22dc47a1d2205fada26a32dc7ba3d4a89)
(k 7 11 0xf748c438f33dc3dd8e874d93f418fb42c9797f2b1f73f47a944395623663a1cab85acc3dd13558915b8859e65b0fb5188f898c75f8ab31dee4d52847aac5b986fb10a47c2c28c8f5596f099ea247991e424f38d8a313e5fa7ef36190b4a48f1552450944c6d6ea11864f88b0e64251eb744909474959f7610f35fa3f498a88fc2d66ad)))
(br 132
(k 7 12 0x4bcad1538f9ea50c6c7abcc899462553744e363fd0d3d5e6c310d44cf5458f544d565043bc85178d8773d51785adc113318eb2f568f5256a18d8f57987ac6cf355d6c2b4137217aa665e3d6364650d13ef5285e7231135b90d798b74665a2564ae3655ade3e42c9f216b70bf4bde6817a8f34ac49e369f12923d1b95add43151127a92a46d2f254ad11b85bd532b3)
(br 140
(br 121
(k 7 9 0x3d4a109f508a134841a9253a7dea0834f9a42ad1e1c4a143897a7d02f521c5447e8285890c2d6e23e7a9bcff2fd868910e4d8f5478f541840a4337102834486193f710fb9692f8a9ef6108f859fe3de1b510ff968812ae3e4bc9f7ac84e2a5)
(br 141
(k 7 13 0x38a949fa8423d4a27c63a3e6e53c2c284ae1e4871464ccfc5291fb6c84e2285211429dcfe26ff047d44f214a7129ca121627e95ac2a53ee5e8f2569fadc99438508b727c87264e253cfd464ec51aac5396e8726642f5)
(k 7 9 0xc31fe9909f30df6224811128313ba3a3e1329b2b9c5fea31122430b3ecff5289d841c849fc4d76ff142564a58792b8a88fc348985741bfe430ba6adc61a267b8a57d8c31123ece2a57f9150be3d4a344b0d5a4ac8a92186c2c47bec8aa4244e7eff5b87109b7fa3e48490bfdeaa52167f8ff7aacd332f)))
(br 122
(k 7 12 0x166ff30c9f21a878812245747dfea314b4ed1f7fadc5b93228cb7868a57d8b72661e0835293e20d0253d0ea31f6b71f6997fcbc112b72b45d8ae998785747c44adc4fab42cd2a997fc6c2251f7f89da5f1548c4188321c9f38a9421d8615d6e4fcfe1af3)
(k 6 9 0xa54e4535feb711f559e60ef2323eb34c8ff5ba543fc9f8d9e63fd6ea10fb44d493b88b2dc40a7d42216b38fab427e3e4ec1dd865593f1f5191f27d5a216892942b85734cec4890b44c7d6f0d)))))
(br 80
(br 132
(k 7 11 0x2ecc322ab70f3116ffa590b3ce4e1167b5d83fcbf44a2cbb6196f211964d9165d90b2ee6254e465bc5c45e5e7992b889178d94720531256b72568bc44f322f1b3691b3cc8dc4c7fa9693c84f69f0bb8991346d0e52cbb918cb46c8715cbb8b82fcae1fa2b89b2f43cdd1b85885a1c65a36572edfe1ee8995a45c3993132c2dfa45623371327ebfc8bc6d3eb3)
(br 136
(k 7 11 0x1769921d0b3cc899e6c31e63cd4a2a621e5e79a95031710e979155f9157d8fd899138d81b6368ad64bf7988abecf30fbac89998c6e2e22b371ea89c6e429f26e1ee7b94885a1e3644d173d491bdc9ba370b4c84566f0b46d3eb3)
(br 89
(k 6 10 0x11b2048da1e5e4be2e21d1b177137fbf421e167b8877fb2c087978af177e843cbdee25b2f46e164bc834dc5dc4c90b2dfe991ee7f9173fdfa44e369f)
(k 7 10 0x1fe8923617f4b2edfe7b09ba665e79832d2f4caedfea507b295fa455e6c32dc3cc40cbccb4496e3cccb0bb7e8a7798bb22c8765a054b17216485fe22b0b2a6fb25a26642ff979133ec1ee96ff0b79b9ff177e84854a295fb3722e52e42ff7987926a871f685885db4a7a5c84485fa7fc4e369f))))
(br 132
(br 76
(br 89
(k 7 12 0x20a9092b1f3fc88c3c3fe172f25e19687262958ddbc4be26658ab0de7f97f314488599697a37314a92b46dea8513e559534dd2f23e7ac6e1642ccb25227d032f7bd2c8ba461ea44a1ca78af9ba366b15122e62958593523e65c5dff3917e1eb1b87913197311971997853d538cb2dfebb)
(br 68
(k 6 10 0x20497a17310e62dc5baae4e3fd0f25e4c4cb7fd2c4a65e5fc9d172122619681256a697881858959185b91b55c2ca9a5e2ae16cb98c5c2ad239585799681486323dc5591145c2c7bb2e62c7)
(k 7 10 0x113568bb8cc845255a3de32c70774448bb2ce227d0b7a92f11f1b1968d9fd2a1fe1fe97aedef2111f17f1132e16c73dcc42fcf52b53e32c5fab58e0e74b22e95ce42ad967a95e2ae568b9ac45d134ad96237217aaed2b23)))
(k 6 9 0x6193e5ba547996e65c3413f2712abb908ad3d58e16f1f1e6f532caf869ec43e568b91624ecb6385692b42a5488b1d864347f818d0a6f55a556e890cbba8ae4443390e85879fe3f4255138da153eb3))
(br 122
(k 4 9 0x3ed1b5b9233d9567987b4fc847ba1e32e36b3)
(br 86
(k 6 9 0x1e68917e7b097a2d131713744e429f10b3de92464cb4dc7ba16273238fd248593f575ef313d8cb3dc3dafd12c70ab27dfa1ecab8791b17f0f486164c53732d0b157132edeeb3)
(k 7 13 0x40c5c9f081484f6414f73687ba6c97a427bb2cbf52b1c879ee46cc785acc8b92f2fcf76390b3dd6632d1725e32deec72ba575eeb336a426507da176349d1352ab28ca6254d2f2b33d4c497a062e156fd23f0f15d91956f710f2fea68dc2d6625e32eb2871e685afc4293b32ebaf711f4be165f92d276859975d7bcc58e89))))))))))))
(br 125
(br 96
(br 122
(br 124
(br 103
(k 7 9 0x9093797a7c43d2f5b897add3a4bd6abf1475da6c4d8d627d8622a89a3cce4b49bc84ee4551326e97c852e4ad3729f2f25f135ba848e92b4fd378a91d87a4216a4ec7420d3e45902205370f0794dc865ea7)
(br 99
(k 6 10 0x9b1864ee1e29265cb533495fe14a4fb164ea317a29d862756e26ca74fc844ed4a21f2d4fc92c9d3ebf)
(br 127
(k 7 11 0x1372b89b338a193cbc4548da6725a39159bc4c2849b9ba4f211254dd27979250cf151528acde2666a3c4942661e92cb68e5245d8994fc964ebf292968b31fc585433313ea38a85997e509d4a4a663a1427144c50cde429724250521978486731b10a2724b95cfa214ff2f59892c9c87cbd7eb7)
(br 95
(k 6 8 0xd5a396f2d13e4b5218e8591329b87cbc8ea4a42c932dca6a4a9fa2887cbe1a1770b4344b5412cc3dab27)
(k 7 10 0x14711349c5f97b14479aa4863624e5797a84a3a6e1032bcbd7a9b0de2772f1bc9b49893d1d1b0436b66f939372f4f9214ac958859bc6d86a70bb89946908854853e282a3c4d1e21428c51c36be6f53889a14a7a26b3093d3626a18784894442d3432a644c8bd2fa9e0f63fc6e26b311ea7a4e21f4589a865eb7)))))
(br 144
(br 99
(k 7 13 0x97348aead12e65bcca495225ccb26e722fc93a1ea779a94548a9226e20a95397e5f3a8790ce892a57a1e49fce4a98288917e752f49cc15fe225592a493b2c99afc1ce6e1e4a993a9de69f1fe13b0f31adc448812823ca244dde6834f90f0f31f17b374d81e53f372569bc3d1f0a3a08a982cfd4ec305650669224791123c937aca5d5a0f2ad0f2a54d93f07922430d13599bbcc8f99d4ecf)
(br 127
(k 7 9 0xf313f390ad3cd2622c774d9150ea79ce44d9422b4f2a94fcdc515494c84960b4129241499adcbc50996f34fc9c56966798618ad4fbce821533349c1e4ea4d8ad285e7378e8a90bf2ceb69923aa197a5c3ccbb27d321ad132ed522949923e35aa57e2248b13e4b95ca4a267f47d66b7)
(br 103
(k 7 11 0x12f1364b9054444dcbdee444f34bd4e812768e91f888f72dea63dcb708945a9e5e9d2765267e12f3f7987b94e5ba4e7225ca752449ce65f0d0f38e8539374909b284ad3d96e26c5395a7379a4c6689f4b88b27ce75988949565392730d43e5f37)
(br 91
(k 6 11 0x46c879e643e26892369907d8689323a974eaa420c892665e2370f3b852cbd161d4f3224994f8894344492f45a7552a710d9784e6770f0bf2f3190f89acc54e1e7992f27d0f3ce1abf)
(br 79
(k 6 10 0x82cbc3cbcc7989b30d2f152f39b92f9383a9324dcbc9ba5e5164ef353c3c8f91f7989721b2797afc5ae7e0b24ddae6e4149b8a98fc46a60e64099c4d942931024eaa65ef7)
(k 7 12 0xa92065e1372f87813ca91e5024c94b0f7987520aa93cc4bd521e50279c3d86a71662f4a92852e0eead26c40a9ccb02a50239a9cda2f42f94ea950cbd2614f3f097b5cdc4b8a906f31a054f2f61bdc4c91d43c40d0d8ea1f2f49899435e6bf))))))
(br 136
(br 123
(k 7 11 0x4ed1e9330c3c94247d2582a7c47a1e9f94954e5e24b3f47d2f25e8fd4d3e5bacc28e8f13e51d1f3f92811e9b87d265e27c1cd3e47d4e3ebd04fccc67a73378e8a4c745b8a75e4a99dce65f0d21e3ca7699829ca49d53e67c766e30cb727c56b3e620f2448c327d53499286297cb730e3ec7)
(k 6 9 0xa28b7a9c7c66cdc8f89f5fb1c1398697a44d672f5b8c328c30e3f0563c6c3b89f30d4e25e9f2dd664bc26e5f3726ecf19ab75e84d99e33cee25e8146d4e7916ecd9591f49499d249289fa4afd8f0f))
(br 156
(br 99
(k 7 10 0x33c7fc6c43d869d90f0912961ec57985265b3f24a868a53269327859491ab3b2cc92ab452b2dfea3115a389d5b91f11f4dd4e4dc75864ac8ea4a7505f5194e3247b2dd1f3b8584750d47ab45291d3ca6d9ef70b727dee928afa7c4f9962a54e27d8b0b938ff2dc7f99617d8a4d93f53a7c53b0e3705)
(br 134
(k 7 11 0xa324f2f0c35189da4cc33ce5ea726e4b882a7c4fb2e4eff20a07987a9e5ecf0c3978a3878a320a8593828a0b2f59adc37879428549672f25ec32dca230cb721e5bcbcc624cb725e4bd3e5bc9e0a14ec91364799653952a5196244a343d4e932de7626c9b840ced0f41ab59ef7)
(k 6 9 0x12f0992b4c585bdd050b72d8f73fd4614f3f87aa4276a7878770a3a4a5dfe1aa8dc7cff07fb36930f5b90b10595a3e87a7c4eaddeeb3082adc8fb3c8e91d6a902f7488b714ecf5a88f4be1f03)))
(br 152
(k 7 10 0x4bd0525ef722a4557e5b9057f92f13f27e734cc2deeb31057f8cd28e2a3fe36bd02d59f2f8e925159326bb2f8f829e5eb78dc0c27cf333c29e5679adc9392b97bdd1224ebf4bc97bde9212f4fc9c53b3c8a92f2864eb70d50e693d165ef764c34569363cccf5390b3fcf317a56912c910b9fd6546294534d249d253ca7c8abcd7e5349da0685c95ee24a7920693b260ac7)
(k 6 10 0x11340c4f8cd354ff5998e49ccd31d7b0f206638c79dc741ff25598f72dd7a15aa363c543ce1e256509f450b55ee0da5ebde5f0d))))))
(br 127
(br 86
(br 144
(br 101
(k 5 6 0x127499dc8b1259b9455364e22f3952a7c27d122965224415d16a527e72c7)
(br 94
(k 5 6 0x2443b8ce9312644a7c9293e40525458c94a536c714544a525155297)
(k 7 10 0x6919e5f9053ccee22d2e891e68299e4baa44c5274f8a2aa492c9cee0d2a90ea5351534a7ca54b8cf0f34fc9c939dc4999e52a5ecaa10935f849aa52e0ce7b63849672b114679a4c1a4f63cd26315254db3cef3b01dd36cf0f634926975496622ec90eb390e6a9136494ee509e51322ea54f861ca4a6a724d14d3c8a394a730115226d9257d419cc958f1f)))
(br 99
(k 6 8 0xf14e48acc48aa1b2917e3bc949c9394a4e24e6021644faa64b1f20208151b266226ca3146c394af422a78a26622f6520aea314649d1745ac482a2e34a7e72cb)
(k 7 12 0x25ca12724de5220a694e60220a519de4aa920222499946c9988c324a4bcbe52bd1292a5391132bc566e4e489ca52e04f8ee71a694d92997314053993c342a64a5160224e8a9e2890cb4fb266228d131963494abf9484950151c7c0aea551b2e7317)))
(br 98
(br 99
(k 7 11 0x1294cc4f9472721f212522464a90cec27c3cc064212280c6e531f1219284daa49f2c45483ba447d90a66021524f88126c9752afc0d2994f9e6b104cc7c8d528993e899234d21a512a3a4cb496a42224915193ecb)
(k 7 10 0x12d43c6721ef9242879dc49886a4cef2708d519363cd27171f223a87a36799dd523e446e2e484eea94db3c12277869292429959852ca4286371d12629543217c92d07790c744dc0552970a14b5524b692152294519a693172925262f2578849c9748a245f9123b936a90ee284a92ed3647ccb48a66424bd2724e5249997c742c4ee4d849c9d7f25052a5d4265c85f29f))
(br 80
(br 134
(k 6 10 0x1294bc94a5f7330c4c62e296bb27cc9262f35b8f34bc541dd4619289979014c4809764fd257f270f34f8892fe4e494b53b893976651766493e4cd3b79c5493a52b52956e4545fa952f21)
(br 146
(k 7 11 0xcd2ba6e2264ebd28e93be43352144b3c7c8d519c9fc5e2626e14e7e8f9371790a7c3357a7c99e28f134f9dc7c8bb9091328c5dc86c244d213b899c4c2a63eb0c853e1a50f2f5171532144adca396e2a498a8e9f8b9012ec266629f9091749c8aa5a93d1df2bf)
(br 128
(k 6 7 0x11d22ef30f9948bd21ef996d344f8a33b85ea8d2e28af98999b1b13e25c9f8d88fa5c4bc6cea49d6b21)
(k 7 13 0x2fc5dc4c51c5c8ba1ef928a2f51752ca46a8a57c92f87a4f1d05e9664fa6ca33342dd664fafe9a28d1d266bb25a9997e9fb08a9146bd79c545d9924f8c323a973a826d766493f4d12e45834a5d7a4fbce2a1e69722c1e6bf4ba7d4b212264569246c96c4d155e91549c96c4e2e2244da64a48b5295331d29244d15116a54caec4f97e5262af324e45d768ab264331))))
(br 101
(k 7 9 0x49e9249e02bd202f924f0d101938405268b8b85dc9e1a43496c05f2bf1370cb278691b22f3925a45e72910b1244ee5fc9e02262bd115988a39cc5c9888bce52792c8424e9cc962e24f2590a45129f044a64915894a4149c89cc053248ac5661127524a86a445e86f4cc054617e96a4e7c8912954f9c9c49ca624952148a253ec7)
(br 95
(br 128
(k 6 9 0x45d219892199a4f4926693866d3454c96431f22e878869f32593927116b71524e9274c9dc5b873334ee9329a9790cec0a966adc27cca3ccea97908799a479ac4a69369963899495f32d)
(k 7 12 0x484a69ab4922ef318e3ce2e126bb18ef3909f44493227d521125dcc529276a3a52a98b90f28e93a7c2ed479689f2ee2a87acc8ea1e4fb1e92524931129f2ee424ec908a52c64e93176a3cb431e5a8e9f5f32509f449f244cf39d899a2e9f09393aec9d8c79993b4be42f314a42899a77270fab7498f3494853bc3e930d))
(br 128
(k 7 12 0x19a9cc7d1b27f2d16e6392f2127649487cb496c6e8e46c9da272d1628999a90cfcc72b96b4fd471f35308d669634916e58cecfe4e4a9cb52128ea9c6e3e7724247e0a20b2da3887a5b1312f219b8979da6c25e8a3551b8992d23e96d1c47d6e4bced4616942a73252629cb556247c5bcb496a3f1b8292d4dc5265a9cadc5265a90a5d9a89)
(k 7 12 0x1054848ba6c415138a88fc5e42c911f2f64296a442245dd24c9898c92ed15909f4479222c4c93e53e4750f3249127cee244a90b1429229fb089f11ac74d8cd4dc77132265461949d9dd62c7132549f26491b9cadcfa13f472dc2658e5bc8496a7290c14a4a2e3b91f5b887d1d0b47d2163a8c64922214bd4fac45e8913256ecd44c948985bc4d2f87a4216e910b15b98ec99d90f4857b0d)))))))
(br 97
(br 86
(br 99
(k 7 12 0x4949ba02418f254913210f2495133121e43d4627f0547ca44f92743ccf5391f03041cae1e257554c5259f87f23c909ee9f1ee90b3e6f11252107592a622445299c8564a99fa6f2111d3ace451a0b29b0a624a5391929c96494af43d93e51aa451c864a28ac92d4a2c16031f)
(br 103
(k 7 10 0x878a74de375921f3925e8e9420e7598fa232114229d2f2433725ef788c345384454f1ba28f7126a78791d14f1f44642a92424c44d91f29a39114542bc3c548f3219b897c8449ca5eebd11e474ee4852544dee2a5750a9978a9a3c754f03)
(k 6 11 0x21b271032f4f2898f390cdc88929476062061d5053ce429f20294a0a9f94628e1e24b4113ac941642a98fa9c888ee4be0643d3f2072f5497a4850d1398191f909d44c53a4be1b0524278af53ef7)))
(br 80
(br 103
(k 7 12 0x1213dc479252254e494d52d4ef0313123687c04f24948927a989e6068690d4dc3c6228a9e4f7a48a725c44c36429f12e4366e11e8dc04f1a3886c865e43c95937988b59e9e424d6aa2a26224050f19c5a9dc9713643d26f794af4868a725d3a23a92da49ba5f457893f2574543daaa9090a5c8da9e7e4f513a38792365262b130754bc866ef9)
(br 123
(k 6 8 0x23b2f538ef0322a21b0f6a92f13ab792aa451e4a88911475aa4365e20725484ea9f24294a3e97849913254bd3ebd)
(k 7 11 0x8f3a9b48d9461d642a90ea79a429f11e4dd2123679cf4ae1e48f13d7cb54ce2569e90af927a44aa43e5213a9e69f53c3c2d51f29c5a9123ca3c494d52d63e778183291e6a9e449c3c9132f31c0c87a5f0d08986c853e115496429d3c43e894cbd0f42c348f895ca65e4361ed55489ec34b529642a7c2ed21a7a5610b4d9ec3df2b7)))
(br 68
(k 7 12 0x8aa22429e45164f0513b2110120b218f92933d05404678c725888cf3cc812752935428e8af1a4aa44159e2c4a3a482eb3c4fbde230d0b1428a316290c6e3e43525564589ef3188b1c54d4d1e32f9290f8a8f725e48a1e859491343d212530145489ab244e5f253a89797488a4280a62793359e245211219393dac921989b60b03)
(br 134
(k 7 11 0x2a42161f2b23697a6c770a524e5352f3ce1e859e84293f2f4d93f4dd273bd2444d216784acca2cb3e7e194a2a42cf979370cb3f0cb2f7bc449ba4e9f92987887cfd9e4741b54a2a50b3d26ca48c9369965f03)
(k 7 11 0x47c9798ccf22a33e3e33e06c713f549f210a9f42d0fa4890aa44db1e3e43d3f21f5327ecf2424a4da54cbe062b2a49b4aca932f272cf3e467aa43b8a51d63e534cf81b1cfb252368190309354b3e6e24d039392b1529324a3ac0e1e1b44ea7c82a424153a58b1c4e8773a9553eaa63f01)))))
(br 102
(br 103
(br 80
(k 6 9 0x12f4dca4a2a9088978c5c458f719c7749836bdd1e46c36a432f53c0c538c54b93a479aaa909790a224854a08ba6caf318a8893de4abd)
(k 7 11 0x9949422cf94eadca508f80aa48182c92339484528d24c993030faa992815e07310c99293182c85123f5210f142913030ca6a91b42be4224938d91ea980a9c4d9372731745a06272f14844ad2f78c0c788938d932f9538a710196a5c1267729c978d8974de42732224ad0f90a0552c5))
(br 91
(br 95
(k 6 8 0x1ab49264f31033c93254c94819e23ce428904e8d544c5d162349d1aa8fa1e89599f224a8924a82a3d5301)
(br 89
(k 7 10 0x329aa5932427443d3a59a491722f6323f3b9c832a459220a9da3d53251393f921276771aa47cac9dce63e3548f2569d87c0487887a162e43c78c5e5a0c637c5c356030f9d84166290cbc6ac3e063c4356027513a405aa4953978c5c9891b80c163e23f3140480a757a89)
(k 6 10 0x22b0322e0d349264c91225f8183ba748f54c942761e49d161aa42c9df227482a3d530107f8b905405215489786d479e2931314865e6322e0689)))
(br 95
(k 6 11 0x14940c22e8188be425d8aa90a4a271125f216291e2253a24b173e5e29908985a0613325445311255d9e7494062e7cb544e84caee5e1329d17651bc462a062e23c78a4e53cbe061e32f405f293)
(br 83
(k 7 12 0x89549f26f166458165167ca943f87f2ca641cd274891211644c95e20ef49445aab1318c92aaf92022664a989dc65a366acf48fa069b0f15891b649394c47ea5f496aa24df1705244d9e49932490a0a8936cbe061aa4048947cec4494262cbd527c8909fa6732c2865e65d14404c93690118b557c8891cd531b089458ee7cbc62e93)
(k 5 9 0x5e8494da932a42967a8a92f92af54226d032a58a23d0b0c93fc5d66f7)))))
(br 82
(br 86
(br 148
(k 6 8 0x2fc29e7629e06cf19e5397f1703cc5d4e8b09dd4c478834bcbd9ebd14f658cb318cb7989b9ac9b1257ba3c3ca9d9ec7)
(br 156
(k 7 9 0x81bdc4b8911fc4dc3c15cf28b53c5c3de76cf21e1e59e4951d7b8cb207250813c60665c762e4cca348486c3d1793a7c8199622265d6493c168e24e754146591f3b8593b20628e3f2513e0a69f58cdc7b9624ecf2a714f3793ecb8b92508f7b8f31d11e3cced9ec7)
(k 7 11 0x10d4ec86c4c4f98f2514e6399e44d3f3720633e1a49d0346e2e45c45d4781a76a70578bb2d8e45cc71ee32d038ba7c9db3e6f310cb46d533cd4e5f84baf59e4dd134f8bd4ed0332d8f210f332d4e21f112231709749c739b87325e37214f851a422273746cf13ca7c3f44f9e66212e7990b3d7a22ecb24a25d97110cf24a9f98af4888575e89765c8422abd5766209765a7761909a58f59)))
(br 98
(br 99
(k 6 8 0x47c35d3c33cd633d4f2b13e45d2ebf19e9b1464f97e42e3e8194f27d97270a332837a3e6565865c847999f2b538f3264975f9373b)
(br 95
(k 6 9 0x1214a64e930938b840e432f0f14992f1731be425e1640d9e1fc31a5ca4a6e2e45de6811174d90319e3dc452ea91e220478a4e69a48815492f49c40c5df29f)
(k 7 12 0x12181996445529721e22cf9859e626c1fd6224c9d98cf2f90b13289d9bc7f4da0411d0d27693ce65e79832c9d968b8ba9c9c88ea4e79ac493a8e1e2b222c7f7cc4c4e65a4b492a5af14862620e4eb1236788f124e6541a8e2e10648536a911f93ce5ee9f21a81825ca781ce4f24dc819e6421369f7b93922e9bc8429e7229e430d12b4dbde7625c9b15290a7e26cf)))
(br 80
(br 95
(k 7 10 0x2b94e47a4c47b3cb724ea38938b9175b85392f2f21eb70cb498fe4852f1731be46a897a2e93cc44cd2f13869253c481a2f31486b212786a1493a3c22e7346927479a48b9aa49d3144525788b745c97a5d27869e6924bd4712e751264bc5df29f)
(br 123
(k 5 8 0x2dc575265ba3c47b3c27b11485294b844e8e87a572947af49e9362432519e8bcc6b29f)
(br 60
(k 7 11 0x10f8b9e60f93191f43caf173ce7a3ce56a703fc5c4bcbe3f98df21e28325d7ab714f8193d12f315e9290a749c849da9e4dcbd1386b3c4965e5152525e79d264e45e6226f211f24be92a0a430d21a32cc69e22e46eb32526e789ab4921a2f91b4354f319588dc4c8d91786cc4444f39ba3646e2f211aa878869ab274862ef99e892a7a28e67a492146cf198c5d369f)
(k 6 9 0x5eb3c0fe637c88f5eadc98a424c44566e6ad1c879373c68e69a488dc3c92a0693a43177ca7c49c9398c47d064b91ebd5b853a9f0310397a26bd25e40d2194c359e6b))))
(br 134
(k 7 11 0x40d3e71121a49f249d1140e7259206938588f2839d93b9493b7ccacb08f74ae2227c8785997b3e066519e8b90f8d90f79887be443e2e81a0467a2c7b88587a06591f29f97a6c49cca3e51549d3e29c8f7b89f63b2c5d863cede644481cc48ba269392f12f4bc4c65c9cf3493e53e0f34089dbcd8f4912e5d9e6a921ef93e897b2c9fa5e99c442ab1388aa479a1e8b90f16e4bc865e93d248789393be4b2bf)
(br 146
(k 7 11 0x1e2b11e4979395bc8446e2e4c51b5b99f0321667b1c1fe2e63be44996e6790323e81c8454e0640c9390ce4588f13cd253e0cf9dcac9b639177c9c43e54e47c8f63b2cac8f1a4a6245ca398df245c98a64f96389d3c44db1c67a3d524a4908f11e317242789a6929f13ec713633c9f47aa4a383193e939388d1fc9f146938bbe4e2bf)
(k 6 7 0x11722e5b99f030f78b99e33de6c7037c5cf363b2c164f3196bba491719e810daf181865a6465c5c8bbcd8ebf))))))
(br 77
(br 137
(k 7 11 0x878f75e9318188dc3df21f30f206a79787e9e29087f96dac3153752de24c52d6a99c2ee8a96a062932d24a1a58b512df4578cbe2e9f12f15337868909ec86cbd7a4850f26f7b7c8484f6bd2366a8bb14f3dc75ee4ee1f0d21e24aa18dbe4ee35498a049691a7c9ab6b0817ecbe2e484f9137888c5909f2810c57cc6c7b9f28f1119b8a4c3e5e29a88cdcf799c344c65a2231b4ce1a7cb553ecf)
(br 152
(br 103
(k 7 13 0x1213dc56890cbd4e276ad8ba044de1a48490cbe2e8b0718b82fd2132c5cf71ee853554224478a3685538f72367bc5c979ef0d0798fc855a9f2361373da4b112427bced5ac709bc6cfd9785dc5c5dc95159088fa66c745e0abd)
(k 7 11 0x1251e64864a9f12529d3e48427d4f0397afc9097e82b1c4bc29e5f034992b40c4960682cbd3ef711f11f40d3b409bc0af0336902935398e3550324cf35f85fdad1b0f788a932f10380863c0d5b5117e908a9c0e5e79a2c8d8f27b9052fcb11e60210aa74497c4297a58848ac4bf59c9440c3cc6e5e11b5a9cc659088915d7e51d2f7ba853f17))
(br 103
(k 7 15 0x10f484568f6f714253a2c45c971dd4246d4ef90855387ba143cb554229d8a4e4c91e43cc855a9f11714f2f8d897a9c4365e3e5494050d3ccdc97a3717a292f4dd174b51b3693725e668793343dee274c590aa47ba4253847a22f74855ac7)
(k 7 12 0x3dc47d0f21a7c8869b6072f5384792b97c342d4a797c0dee930f7508bf43cc712fa4a42f762a7c5f85254f0d87bcc5397e20292a96819eebf0c55899247daaa73781cd52434da13d02a721a79902bf49846e02868852d5424e521569cc3ca72d511f40e026295ac713d8091b434d524af1508f962e044356a25a816290356ac53f17))))
(br 72
(br 137
(br 103
(k 6 9 0x13e5a89f6ac0c5aa4abd1aa484ca9288f3567af9314908857c84c68e9f1028328e9f894d865e63236479026b81a9c2528181881a3d7aad)
(k 7 11 0x2cdef0b0fe47c1fd326a903434d55898d4f17242142f909ea85f3478791140d21435ee13a8943481a9c409254ea1acb21a324f96aa84242654c90d48512c58ba7c4461a7c88321e8b8183a90d328bd44a5c43e1a85112434ca4360a3de4b0359894c348f8ca13e658b888cf5f2324f91f28586d145ea1a23e067cad42762e27c9dabe8f8192f43d17869f32510f27e1a0c69f8190f09f2bc9d037cb5542b7))
(br 147
(br 83
(k 7 11 0x4ea526a9214a4ad4c503171923565215a2b5022dceeb19c89365c3462a4a86a3e65b1c868932dd42f90c53799246d6246c5ad0d46e7b2f4993d41482d548d93b2515597c356f0311b8093d7ca423551b202731e7218f94713d8da1b2f81898a03170ef0d485969f)
(k 7 11 0x25c80a1a21ab53551f3c90d495ee9f2522d642194d57ca623e52128e023dc6a8d53ca7e4a297252d41e53e3bb548586adc40d1f28aaaa4a3ce0abd63ab41174bac42254f96a3ea36391f404639ee22e77588c72431f51ce53ec521a4788f63890a249290d9c863a8c32ac60290c5d3ecb))
(br 86
(k 5 7 0x272a718a42ab29cb1c43d4e1252d62e777ba4c3dc81c858ecf)
(br 98
(k 6 9 0x1628f9031de1ea71394861e484a7ce62e9f0a7408b08e69959881a2f394fbdc4854e4fb3c87a3e6788fce4a34849cbdec22cc9f13ea3a78cf27e56c7)
(k 7 13 0x81c062e9f162c70b19291f80858a161ab711740e4a86bdc6a81ccf73bc5d2b1ee8ba5e678e303206f992903243371fa4f607172071f8086acec819ef2b1ee879de1aa7086a7e2e1624fd854f639251930d7bb2c2ed037b84853e794a424b174f99ef93a8c921a35be4f742819f2990cf44f96f0d5a9171ef0322e8789f7bc35aaa1)))))
(br 103
(k 6 8 0x29c5694253c345095a2771d4bd4f0312e22a9756af429c3da5c5fa3e22a90a95f892a8a8aadc80a2a97509034543bc6d4ef9)
(br 91
(k 7 10 0x10f47c4e9ab172764be223bc3443d0af91170312d3f9317b91b1927ec0e5e1317ec0c6aa5a3de8b494863e495012770d87acc64a0287a2a524c924ab0aa44569ef94e8f98d94f1932f10b0f8690d07f44a1a45692b325e3fa1ef96aa842a48ea1f493e53a45d033e5aa152f725e9dc3e1abf)
(k 6 12 0x12743df2bf13f3c5215985d95a47af42928f4c97ab37b8047a663af7a4acd2143493be57f0b17e32441a654e0a38e95abf0bf3e52f4c89fbc5276a8f124ed558a9cc717))))))))))
(br 100
(br 103
(br 86
(br 87
(br 144
(k 7 12 0xb72a697a9c8cac2c709db1cb74193b80bfca6c4c81a2e9484eadea63f52f9b84e8827b24a8d638b745d374a6261366916f5318e4e5527b1e6106728d7fdb42a66e4be1a21a92a358e2a627591024684f499014c8992053e45c8b9dc8ba7c4962a8189ec74e88994e9bc3427c833d207013c89313729e361dde697a048d54d144ed4f4dca60f254c6e7a4bd431d)
(k 6 10 0x4953722e45e531327a82917978fd27a89d148abd52f94897bd48bc4e32810819de268a83bca552a109ea2682d1636129a2a3b1b5a89dc5c0af379ac4dfb01))
(k 7 10 0x103202a93f44e48992a1fc83909a56e4951b4553915218f3b39c8566ff0c781a1e18e7b8f33109ba0487a5447b1dee738a93923263d442550d9c90397cc481a1e979cd6af50954e952274a8a02a987854a9c98c5e2a2cd0145cbd7e827e3e3b9e424d2a474ee2562e9d0791cc818b9253ccee4ed4ea99091b22a4c6728da5499a72989eb0524a988a95e87e89d929527b9dc858e9b))
(br 91
(br 80
(k 6 10 0xbd26303262f922e5e9258183e6273143481c968a9d11b4a90a46e8a3fc4e91e86d164aa915222640e629d43892aa55e29a4f6ea952267fc952321131a789d2147cbfd0e2a55e23e799b47ca15eb15)
(k 7 11 0x10a3d51a872327aa443d47ace50a0da428feff7887f9e27f6692526292a421ee36cd20623ac77ace44f63640e4af148a544292a4347ba3e264e49cc7d3b7f88fbfc8fa3d9aa91392a5219da064e53b40d2a485150eea940e261fa479214e9e34922a8789d90cecaea4246cf14852a4044ec85531f0f19291f51d2f98c0d9a10d40ce2b5245eaa7))
(br 121
(k 5 6 0x5488757b1454a2a2be4226f2166a8447c54cbd5e31c63c55eaa7)
(br 126
(k 7 11 0xf144c8db3419a7146913335124851d44d323345e9c42ea264399a8948c944d890abd322f4af4ed231913b4391b23e264dd9b0109159a062d63a11a46522b366840cec3c5132f2024f481c051a8e88197a655ea716a12189a4444d2242a6d6612148c754e2045664245de289092c5de28526e2529cc0c8bbc4ce17a40c5c8742a455ec5)
(br 141
(k 7 12 0x44d3eb5226499363fd0ea90f99b9018babc63878a444a833a5522cd5e8c722643c0c4396a0af1321d22bd2324de4a21e02af4c825523293c44aa2643b149c99a31ea245cff78c948b90e63cc426caf8289b4a8ff4c50e26d9b0142acc4899a2cc42abe6e33466a162e13a4888f66af44c480b350ab326eaf43a84142a98991f2cd9a07d24607131431d33449501a2a26404a18eabd32a7)
(k 7 13 0x89a2c4cf5818a13161f290f55261e3d4c52843d4e6a781c7444d1da88cd7bc64f112a335422bccd8c98b2126e166771e2a731d1a4c4f544d3e22f1517a54ccc8a93a5499b0f22f2131ca645d0f11a8eca4ff166f131cce26ccd2a4af1fe3c68e1ff219b89d9fe871fe9563accf6153452a30f1455799b213c65e3d51f0f9a3a7f130a15e966cd0b366bc51f25))))))
(br 89
(br 127
(br 141
(k 6 9 0x122bd16a2f489bd52266a3c5e913255257a87ace5f28713d4c57a24596454bd28ecb4388757c5c488f9428ae8f87892165d3c58878a452b533fadc415ea27254c863ec7)
(br 144
(k 7 10 0x27c87216c72168f9ec2ed0f2f24a4388fa249513b3fa3f258b91f63a8c22e7f8f83f8af3745d5e15e3487b1de4b3b2731f63ab44bd0e2bc57c7c3e9fe6e8bb2c2b93b8584495a4acec4ab2ca13f89cb1c31a52454cdb19fe3eb7)
(br 138
(k 7 12 0x45c2c4951ea4c4989eb4942a8d8e4c4b147d6e3350d19731162ad8b90d464ad3d553391174fc15cd2284a943d1d4628e8723eb7898c70d298c5c875888f2dd9b25043a864a988b70899ca6317262875889ba3cb7262878991f2859ad5)
(k 7 14 0x57a3a8c9eb39054ca45d9515768f194388542c7f5bcbc5892a488b710eaf0c721cb723d398c93644ca32c4ef49147a8bd55217a17580a72a0d1d0e57cfd1714258d259b251136584fe2731475aa12b1d9c85195b1707f9d8cd8fd1489cfe4af1))))
(br 91
(br 102
(k 7 10 0xd525e8b08f354f13fa34496064c51920a8cd74494cb218f9ea911ea8f8891131f7887aa34879498fa25aaa31ea21f3b20b1f122f5479193d5aaa9262908f743d1e29c28263afc7e3623f390898fc95e247d1b40c9287f80c3daa95)
(k 7 10 0x8fa0628cb19daaa6514658c9458a148fa0629e7f9488322ca723e819fe2e3c5254e6769525e12554d1e1e4c5ee3f4818a1a4a144861a47e36a93e87bd14fd23f2111211f98d14ca86c0c7b89512b258fbc523130f93088f9ee6123e3dc8742a862a21c46d0f2f3dc10f0f6aa52a15490d113a2a731f0fe2725f44e3f1b081ca68a23ec743672f708f428f763c3d22f5))
(br 139
(br 87
(k 7 11 0xcb264a31124289b5688d65853c6c90b2c0fa81549fa4652590cbd322029920262a342062a2768d7890aad519bc92a364dd963f521978894060a1032ec5740bf4f1898ad2250d46c9cbc5469f2024dd1b1428d10210a65489432f7e88d15d2546c53cbd3212f2ba9d460895a922a713248aed9687)
(k 7 12 0x484f14bc78ab4d51771b0fec709da8ccb5389928c9b63823ead3fbc41427f58bf4b512a850f123278bf63e3f5258192119d96914fc744846abc421c91408bb6a9e2fd5386596b0309ba969165c842448510b454093f465aafd0ce51bc53f1308d88d789c4a128c9f87f43e76254898f88d0fe8750b554ecd))
(br 123
(k 5 8 0xfd04ccfd4f7a88f658cd7ec2c4793e0a9479ec48a7dea6684e5298c8a986bd50f2f)
(k 7 11 0xfd28a9c9fa908788cd2bbf61648497c4d3f371e22449c9e2af335fa0f189a453ea70cd8589923cd553929434fd1ea51b545d903096af146478a16ab344c91e544cd6abd54f2f4385da1c3e636928bb29e5f1302454f214cc744090e8a91b2056a46c47c9429d2a5190f3948bd53f0f0d54968e3f85691f4fd328291f0de7ecfd46af146276a387bd616c7)))))
(br 124
(br 101
(k 7 10 0xf51e2458f581a1c7aaf4439222d4915389bc4c4c60690a453e434314a1a79131b0b50aec590a055f1705dade629296a224953d6722f4a31469526ea1092c5d0eb18a8af17628f1546d0e5ea7ca390ea378812b175d8a5c5d2f4dd7a9f0a19ba2eaf07d4f8915094b10eb14aade42ff)
(br 91
(k 7 14 0x43c439864bd272730f66d241229f8b9018789549444d131721e5f031373551b2359a5a92f5855221b5f43c43cbd22f51ea6a8d54941253564f7321a8dbd497c0e96910f59285d6aaa487863898638d87ac4e9a2be2e1fc6b43a168a15f271aa26ef5a6bfc92ac45790e26f4d11e877aa162a254b092b1b0ff32861a4e9d13a3f976ff4ad34244ca2bd3a2eca97fc9642a1)
(br 106
(k 6 10 0x4bd0ea1051d2f43b1552f545c10ea962942ff31c28c43ceca18b8244a961a8466cec10236cd55266bd61ea7)
(br 81
(k 7 12 0x11703bbc485986a19393946c4d945448eef12862eaf02b8ee8babc515254e90a51d1b8a9528750841a7c909528710f1b0af1dde32562bfc4cdfec71860f59c8f1186c792abe4e4349dbd51b878336734926286a4b3b24a494c59cabe2e036abe9a9da4c7a90d3d61e870cd499421130d16a8157c5e5ea7)
(k 6 9 0x8ba6c142877a8bd7fa2e9f049c9c8724b17629270a68724b1750abcc708aa85fe63889986a126e53bd414e43bd65eaf101245152a542ff31e368f)))))
(br 68
(br 83
(br 102
(k 6 10 0x6a86324d471712f8badc47d0f09d35676499158fc5c3b9268fc856e951321e32523f212431511746c4a8da90d363e24c8b97cc56f03)
(br 122
(k 5 7 0x10d31d03079c356e63ce48d8c7798f3150f39c88698f394890b4bc8691f81ade62b5)
(br 97
(k 7 11 0x51b1d0312563a1a81a441aac78fa0631c63abc5bc0d3b390c72e8951398fa7e93b1d460da572069d5b8c70b65793181a755b2112a16e6ac7ca14f8b7818d51e66a9b58f1529257828e4eaf6391b4952f2de06f1)
(br 87
(k 6 11 0x12f23c97a8cf31151629fa2afd13a78a2a28ccb2b56b271e27ec4c9c893cfd15908a378d15031715a658cb438ad49c0c47d3f49d4646cde5253b0e637c9de6c7)
(k 7 12 0xf322e8193ecb22e1e33d11f56d3a78c964214590a0b311e32581a1ab708bce4f19293986b5422b3b40e2e3ce3e9b0b7869278b90d488b745d6a45dfa4fccb47c5356e65c9e4243cd542cb727e2a22f1f216cb78845d3ecb1fa78cbc4890643d2f45ade0713)))))
(br 91
(br 101
(k 6 11 0x1164fc4c82abc3e9324894545493a3f4d265054f8339a4a6a452aff0ff8a96a7e92213a3696a48bfe42bd2421ab31489155784fc546b7fc5c9392512329485158991f1e32f24662245eb03)
(k 7 12 0x3f44ec84274bd9089d12ab5484d2ff0c74296af522a4aa1a13e4ec7e42575394543bc84f5638789de06c30b53f60220686d14c77889f28b010f32513f1326e27e2692c541ec831ac7963d6e42af06d8197a45c92af41072f3dd1398c0d0d489137e8a693a27d0348d1413e5ec9d034884c4ef2740d3b25908830da45d0a9f2f62aa1))
(br 87
(br 99
(k 6 9 0x3fc8093946492d048bbc449c853c68b015196116a86ac35b1873726aa2c0413e55ac855a2c9642ad)
(br 139
(k 6 10 0x8da2a66a6440a8c2050e4fbf440bcc9291b3c42b9027899dfa3f4f17989ca4224de29f51b1489833d15065e8834f84fa8ca2bcceead09d1452bad4a2bf5024e4fd2431f4f890a7e2acb)
(k 7 11 0x9f3cd0f0a3272ad3cccb90bfc4f98a284cb7fa1c1dd5a0db2f8187eb1490ab57a03cc855abd1457892f28aff90a653f370775187756890ab57a28ca12829ca027892f0ff3c9e24ec9642ad22a809e256c3ba647fc1642cb4f848526ad32e0727)))
(k 7 12 0xa332c65ad4bd16a454cb5ea3c3d51e22e873d546354ad61bdc354cb9386ac548d9176abf4f18984562ecb7f8f10cb8bc8447bf420aa2c85964148f9971734bfc8abd4519252864214280a434d87a0ac35688d996911ea7f996262ff8dc540f24053a48bfd972110e48bf57a9f16a1f445521519a44a89598a2a5abd44068a43d254a67220292a8e424962a818b5147157ab0d5ac7))))
(br 61
(br 99
(k 7 12 0x2d5310ff8d9471511f51e620fa77262909a44e5052ba90d34d245498a9b214dc7dfe273310ea82c544d89b23d074d1474dc0d8608a9e2ff418f192a8c99a4e8fa4b0513249c99cfd1f41a6e1324e8f34d2761ad52a286b3ecfe4b211e67f89bb0c4ce42ffa6c055e2c3351444aa042373f948959c91b98ad41ee8f308d6a909b3095208f54ce5ee2d4a94ac55eaad)
(br 91
(k 7 12 0x7d20a9f13a7888fa74b17fa547894b455fe7b85793a3fcaf5a922b193c34435227aaf44bd5e7ac0c1531b25e92927a6a74939528abfd2a4f893d3449d2a9d121a5a44a914d3695315868a9262911528abd57a30caf21e8fa62770f798a2af581a8424f314e498ad4a91fe2a58657963153c61a04ad34d2ff12ac317a4153eaf9086abd44a8eec3077a6abe06ad)
(br 123
(k 5 9 0xd53f41172f3c4d55191d44c6abd53ec501ce726aa7dea25586ad0912f51ecb)
(br 87
(k 7 9 0x3f490bcc4a50d79c3c52c56cfe42ff0ee197217fa1c86a2a46cfd5085ebf58a43503658a92523bc3489a5f0328a879fa97af47f9258ac855b370f33b8519dc9fa6881c6c5493f253cd4227d036590317a5712128e4a27486ad4f113b21a69dd5b27)
(k 6 9 0x1364397aa114d2f536505eaad1152d4509963d4cb5aa1e1a1424da1d520faad12156d3447ca132e42990a94858a56921242b165c1446d25a396a242cb58a1d3eff)))))
(br 54
(br 101
(k 7 11 0x12724e9117721048c9e2ea716a45d2f5dbdc49e1a81aa22564224286d7c78a072f43878a54d548893c35037aadc8b917939e22ec589769f1422ec994aade42ff0ff49e92868a14c69e2bc9388798bfe323fdeb15)
(br 98
(k 6 11 0x8ca7c0d6878ca02af15e21cc33d4af869fe1ea8729e36a313e539861018ba155efd1294055ef31463dd524653e21ac33d54ed5)
(br 80
(k 7 10 0xaf3dc4352161a9c29d9a9910154d7a2645ea3d174f8c313f2745d5e27e4351ec319a57c5d4f1b14e4f8a73dd8645c8ba7d5efd1159fa1a22ac33d54e45d5ef310d1eef5a289944c9111b43493976ffa6a56421fa86841c8656c3232af24e9ba569487f2151f8d9314ed2b79bd62ab7)
(k 7 15 0xcb0d09957c648fa1a2bccd808af8cc6c668cd8cbf430cb586854b3632d5186798d58686ab3633152565264e27cb18b8c322f6f81866c0d218f90d2548ba1a66a4e7889590adc9914d0c321e1b61328b74cc0e5e049cbd6f030915b8b76686561c7e3630de610d7ba4c66a2b3b1228a9e266c7dab310c30a9979512653f198d8cd6a88691f4be06b712f8d96eb505bc6e06cd9882dc9998c6c63bce2af5))))
(br 47
(br 138
(k 7 11 0x3fc51b1c549031aa51a6e1a3cd2b11f79a6d2a18666a4c4792a40c7caf8c8a946ca3038ad52a54adc63bcdeaa70ff868bd27e322f5eacb10e49cbd21d174f85ea32fd7b823cd54e952c31868bb3479bd54e3f4f32a442a7d5e2a4bd1530d4c47e8ff90c652b15242bd56ea1)
(br 83
(br 90
(k 6 8 0x772562ea310397a2ecb0f78693b47ccb8bb544f9274851b23645e4e90d348fce52a21c773d606b7)
(k 7 12 0x32c9b24a8d16e9503bc0d0d5b886ce5ea22e63bcc3d545868a2a0a9f90adcfa23ef32dc47c8ec0c81bd56f394a88690d31deb396aa44242354f39cc7d03619174652b27c23e91939dc318ef035ba740eeb732cf34d45ba2e63c94d54683badca33553a03bc0d22b74abc4458d511f90890d360640d1f8badd2acd))
(k 7 9 0x16ac705ed1451c85fe7b8819038697a2ee429121a5ea062541775f3bc96429d5ba844889d5e90d45cbd24249d7613a42c9d7a9f7f87aad5ee22e9d13abd13a27642435211e2bd13a429ab1748a7d6ecb)))
(br 86
(k 6 8 0x78a62bd3dc3ce3e42cf37a8f540c909531f61a9c4789523dfe24c216629561adc34847a55ea4d8a326c850b78fa0c7aa3d86c71e2908f15e9020c341c858eaf)
(k 7 11 0xff11ec71ea0d2bd0b14aa1dfe0909a5fe953d56e57b2c5488ba1e9b868cd30c2dd1b6688f61cac79a6d2a1869523e6595e9d12acd8c8b50b73cea2a90b7a88b59898e957aa9c2a517439ee11f519e6478d554b0c6ab354e45c79aa55e0d554a1c21c8321552c32bc42bd56ea1)))))))))
(br 88
(br 124
(br 101
(br 127
(k 7 11 0x25f191331d18e97a6ea3a3a10f2f8c85acc53d091a9c962f2d0c79d82d5254cade5e131315331d9b85a94a92a729329ea5aee2f2110e51e6e9c93b4dc1f53e07d4f9fd0e2958f4792c5429e54cee995b84cc049127d8e15392ce5318b83ba2f4b1274f51d0f1b)
(k 6 11 0xaf14a1f63a9f11d7891d262334918cc6d0d125555228e99af15bcbc4882f85f13e9f1b4356e5f9394848a90a48c75134f86f29e9f13e48c758e2424765a814349b8839db1c4e5378e8bba7c6d5f17))
(br 91
(br 95
(k 4 6 0x21ec324aa512f87c342963af124e43e5eff)
(br 80
(k 7 14 0x52c842953e87c544454a61ad44ad0193a3a98a9e29ea59088ba7e2a564a5474294fe4fcc56b1b21e5364e27d1743e2b0d21e439864755e9d15e6188ba7d4a26410a6352c5e3af112d9885aa665e54c8ad264aff)
(k 7 10 0x43c87a2b4922b1124e899870309ba72c38784e50a5ad264f0d043cbc8cc3e2281c6c8e99a9c89f9391308544b351d97bc49690a81911265171118785f1bc9698e2ea58e878c0c81cbc97c3e261e27f25a8da072f2364ec3d9a45497c3c254b6a988b9fd0f4966e8d88797cb5feb3)))
(br 81
(k 7 10 0x31c18f254e67631c6390e852367725a8da4abda3bfc80a2e405fe87a848d9e214a8d92778a7e2e2bc8715e61ce51b87851d0e8310e4857a9f1194fa031b1e3257f8a5276af24aff63b149c9e28d857a7ec36384395e8324a918b8c318697c344659a61c6e1ea7)
(br 76
(k 7 13 0x3c4af04fc5de2bf15ec72d62d72da38c737845d474f97e63dacae31c9143bfc2fd8e18a5fb1dfe7b090a629f18e2e18f0f3dc444852d4f85794f1d878494fabf4e83e89b0b6909f63abf7889f2fc4b53e5f95c5098a971252ab2d168a2554bb8ca263355156c9699b5587a1dff2f11d0574c537174f95e27c62a5c45d3659a1c26296ad542629ddfe638c710f62b354f1b)
(k 7 11 0xf110e5fc3c43d7e62b1c489134f8c557857986a123ac529e1e3158e18643a2eaf0ff43a2e9f024e2f015792e44c43bfd3ec521e25c877f86f21cff63acc43d862330f438cd13e4dd271d0875a99b318ba9e3685)))))
(br 140
(br 99
(br 127
(k 7 14 0x5251f07d419233b12252adc0f60ae4d4192a911463d9a42ba9676ad09f20e5a4ed1f0699dab672d51394b515a3891272296428aab676276a39fc94359013d9662f55b1b24e53c96d2e2ea09490975fcb68e51c1ed324b98a5695e76f309c89196acc8d9539ccc515aa89ccc4f21474395a79c54489410de22caf3b569e72108521d3e799232d28e829e60d7538b82bab490a5a919dce54acb)
(br 97
(k 4 5 0x10542a8cf30bd878a72de3ead)
(br 87
(k 5 9 0x45ca693329de7271e63cc4e52548906a36288a9bcf353848a247b0f3398f6a547c41c5d973b)
(k 7 11 0x494a72dc5ec5c5194d5bcec6294ef323e45d3ecb19623ead222c54b896a731f1255bc3d671d09fa9c79afe2229f17659170be9f042b2d3e4bade3e32c4e63e2de5a4e5971725a87bce3a4e51b25b252dc2735d4fb2c9694b65c5c0c699a7d96f393887acc88afc37ab410e5f8785f43d661bd5aa323e8791f43d5ab70bf29e1ef317e22a9ca427b8fb2e76a5))))
(br 127
(br 91
(k 7 10 0xa51e62943dcbe0a9f15a091adc9ca565a2c9d8fa489398a8611b436a666222d4a950ad21d0597a2a4e52f87832e0b2f2733b93c34359394b848b2d2149e63170da4bc5267280ced464889d9a47d3349da451311f4eec69ca964242e1eb3)
(br 75
(k 6 9 0x2cd1b0874f84acb57666b548b952f31662ce367995a9117a5689f152d546d8a33566a32369c8bf11b48b15322853b5685da549da95e721)
(br 67
(k 7 10 0x33428e9f8d90d27daa45de6b503da648da4aa33567e28c78b554ac512d4548ac3daa45de6bf1154d53e1164fc850d9393b51ca3a4f318bb2c4ee4a4844c90b0f9790f6aa2e354cb46c96a3620e2a2a67ea32724e49fc965a8da449ca5e8dc3e8eb3)
(k 7 11 0x2cc59896cbc96a2b250b71b5ea7c9f886a424864a8b5f856e42cb242993cc2253197af53f2702964293659e62955e494d518a4953959a8ca5a62f30518daa50de2fa465a52c98d4e42cb4fc5c87a4293865c5d2146c46d393cccb4fc9e621aa9f1462f6366ab14ad9f828daa65a429ca36878bd9fa7d6677))))
(br 139
(br 106
(k 7 12 0xa329c9f3f44fde27ea5a87131968b325dfa9b1462fca75a93f49c9d89f9fa4e6d13ea3788a32d45aafc2850a548da315462856a9f9692d4744a93953cedfa4b4bf08316e8eb70859ca9e1ea5087acd6e27f0127654c3d4ecd)
(br 120
(k 7 12 0xa72269f14e990a32dd5e29a9f28cad2de260a389a7caf2dd222dd9a8904f9772d15a5dcbe263f55e8e8569274ed46c54899a9713e23a9f518913356eb30f35f8a7276bf27d5a24e9f51911525394ec4fd3420c9f9691f9cacd6ea5)
(k 7 12 0x3dd0f4ecaf12e57bf4599213f54aad090a9c9f5282ba955ecb05f49d4a29432d2f96c4d665784a97ca5276b35b852bf52e19632cbf310ad909fa971134f83ba456eb316e3ccb75f84f9c596a5b0887a14992b42953e57b2c598b3668b332d4a57adea69d19632e3a052d356ab70579225254b396295a272af53a8c52b2e4e0af4ee72a3166b73ce1f0d)))
(br 123
(k 7 14 0x32d1d17ac32166196e116b75f8bf4745f95b134f8598a132e43314765e44c44d3f3f19abdb7856cbc4a8a533566b732ea69d22232d1d8591d49d6e49d0f618c324e52ab298a1c88aa488843a45973915a508ad5e92765c865f0d09f0b329e7e914cc44e7e9923e5f9134f9ee2229a5ea7cc35689f51996435215b8bd33486a7e488bd5693f274765ef1)
(br 135
(k 7 10 0x3542f6366ad1d1d0ad869ab2723628cf386abc21d273cd3a3ce1a21c2569f9392b4350ea56aafc335138d89dab461a8c8e8a52b676f38688a953132944ed0e54b35aaa7027d4abf1224ed4a66acd3a10645ceccd6a94f49d1d0a556cee1ab7)
(br 147
(k 6 11 0x5785aa9e571b1967982fcb6992b4919fa562fc4a94ab73cc6594e569e72f90bc417e53ad656d5065abe762b427d4665abe5e1222ec9143a0b2f14a48ced6f0d)
(k 7 11 0x970978ea744391d4bb5415a974e8ad86c84484bd2552e4adaafd2b214a979d82f53f3f8984aa5e3af105992ad51665392b1b9584895b3b14265cc45992a538cd6595f1b14af19088e89c95b3b52bc49d98657c861ab71fa3b8c33cd5e13b485fac52661e2f39091d30dfabf4b879b54fd0b54f9e66199b1b3c43ccc33363678c854e122953f44ed9a489fab312e578c32be3678c856f1f)))))))
(br 128
(br 89
(k 7 9 0x12d3f63e236f14849dbf62f1d09f242b78f89abf478c862e3f51b87c4c146f127f1b112d58b843b561e1123c6727f12e788a94e53a277396ac7c4e89d6ac3d6ecd276969aa43ca9a7f210992a6a6264a99fcb64a4f496d1c1dd7b3f8d83bc5c2de433b21e8dcb4486768d863d4e2ecb47e72ff)
(br 75
(k 7 12 0x22261b1c57863d1e362bde727081adcc75698a4d90b13ef32dd5e4e4255e7213f58666c7c888bf225fa3cd362dd5e08fa556ead29a9cb15223159b1713b0692458f1f9c91d45cada0b21798c727298c5c62c8636ff)
(br 68
(br 152
(k 6 10 0x1fd6a46cd56688dc84fd3363ea710a47e0621a45daa919399ab71aabf05fa165a10e7349e420773c90ab709f8bb2e72ff15a17c9f6592d0f25ac84354852d597397f890a9d86c7)
(k 7 10 0x7740c78c5c2dcd58184dd6f2d429e31323e28cb787939272a7639e2c30cb8b96e24a45c5d4ecd0ff4f87727ccb578f115245bfc878912864f0d5b83cd2590bfc789ab275f94742cc324a908cb9cbfd8f5b14e29cbf89831d7e7b18ea33cd5e7f88da9d9b3f))
(br 61
(k 7 11 0x12721e27cc59b9253cc4ee72929e6c593abc4348b2a50e4fc6591c2b4cb93c149ba4ef30a96292765a1d3eff0ee43878b564ebf24e49e1a81881c7c8199b0fa6adc939397f8f34748da4aff6285bc9c4ca72ff0f2c356879abc90bfd7ec7)
(k 7 12 0x35463a4231dfa691178d99a3ccb724e639fecb908c77e9e44f96e2dc48a7e2e13a48d3d8e4ac82c9c66c5cc753ce432e4246c49cee24f214fb2dfe49d21334669fa46e431f538ff32cd5242f33f57e0fda7b2cbf638ff1e64cabc5491311b3cd52ff4f892a14d5146ff638a921a63a8d5ec51138d8c72a54646cd52a59aa72fe7e6d)))))
(br 120
(br 68
(br 102
(k 4 7 0x1ee4852524a917facc7b9255bc0c489e717)
(br 127
(k 6 9 0x9fc4d1b083245aa8dc5c525558bbcc4f8cb9c8a518b5d18b3d568a579c84549664fd5351d3e48443cfe262728dacd3f8bc94928b0b2d1b28e4ca2f254f863c955a4948bd5421d8e0b32590d25e715)
(br 137
(k 6 9 0x495555ba949290d45eaa910de45d4e294915b87d1173fa957ead0a5afa5e27f25a387eafca3354cb43892c0d214c9210a32deab2d296a6a7ea3c962e9f)
(k 7 11 0x206f731c23eb30dead5b837ab58e494f35f8a514665a4422b1f90a1a63bcd5f3b051b14cb4f862a4b174848ab1de60c779abcbf61822ea3628a4a4ad55f88553a7c5389f31d8af310331e4a90a1aad52845e72c527b2109fa68a78bc94314a79cc352327))))
(br 86
(k 6 11 0x27cc721a8ea264da5c61c54444a186a944ed4d63829b03938959da44ff4b8c745c9d91f8bbfd664349da1b611e54b3918e1aa914b892c844d9231d09fb1e4a0bb47ea72590bfd6627cff26e2a99)
(br 98
(br 121
(k 5 7 0x7fa7cbf1fec70af2fe7e86927639ec5fa568692d2a5494e62e45d0d4458ea5)
(k 7 11 0x12757866c2c9f92b97a1cc37b98e2bca58b8d5495fe8314d32cd53f431cf79685988a1a69ac842c6c7f947250be57c44495ee639fed55481ee06af21a4350e1bc9fa1e1661bdc88865cee16c7167179ca4486a164ba7e20d2522ed5528cb11736b5488a1a44492d1e92690bd21d17889aaa98991b32cd54843567e8bc95fe9f))
(br 80
(k 7 10 0x214a317ecb1768eadc8bbce1b591fe668f63352e3fd662fc9f0f74f9ec8e89f2edfeb392a6430dee1aa877f96e958d509398d1752adc2f5fecb4f8f711752add761fe7b0d266a5c2de428ba1aa50af939177fc55e749)
(br 74
(k 7 9 0x2fc9716e4e5feb316e6589bc75e62dc5fbcd5232e730d1174ecff598d517eb707721c7b5fbcd5245428ebf8992131dfeb34cc94528692964a29ea59c8ff44c939fe2ee27256a890bfd156590d45452a2b270bf8abfde749)
(k 7 9 0x99187152944f89f0997fb1e2acb0c70da9f4c8f31fe89a7e922644f9ec4ee2a9fbcd52bf0f744d3e29cc72fc9f8b863a645daa5feb30f3639465b851cec51bdc4ed4717272b75987b23ab70a5978c39fbcd7e44d271eeb326e93c55970d))))))
(br 136
(br 152
(br 99
(k 5 9 0xf72b453865a44f307965a7d120f2fd1175b8d59dce55a1e4659e6895fa944488aa731f4fd5ac3)
(k 7 11 0x915a99a3362a1431b1365ace45094765cb4ac937154fc5c9786abf48aa731f598aea76064b51514256a748ab542bb5f2fc6e2e1130345c6aa0a5aa2f3986adc9f94d26505a989f09b66aba416732f818a99965093656a74aea929cb562e136792246aa0b3986bdc3562e0cba49329d3562a27cbb22427cbb3c9130d5a859b55fabf))
(br 137
(k 6 10 0x2d5424495b032070d1aa86afc27dfa90c7c5a89f6295a243254e9aa26e9fc861af72aa244484ca9f6295a2cca12b53a868fd2933f4b5ab17)
(br 142
(k 7 12 0x2728aa9cf731d3e1425f5ba947b9221063fa9456a1a915bacc0a387a4d4e2428fa5d470f6a95f84b87b54b1503435ee63859a848198e90ab42ce5e7bc356f3b0ad23e6399ac54b9251214fb144fa6d66990ad52a3e31e1ef3)
(br 102
(k 6 7 0x2dcaf1526aa9c538d51ab0f5bacc45d5e45c21d66a78786a964bd1762ce1f497ba84236913ce2e294b387821d6681cddeec5)
(k 7 16 0x22479a843da2e40d213f50f9bb150d0488919f9ed8a494c544b1c8786aa9cb7048b54cb2b54e5f949224c543a062e2bc56a9cb715abf8184293abf13a4b4fd4e50f6aadd661ef3915a5f9ef218690f15ec521e79afd5214e5fc344888779a2428e1e196894884967f2d79b14449aaad63a949b90e236f35489f93997bde1a3dcaf2fd7a3cc5291544ab58ec3)))))
(br 86
(br 68
(k 6 8 0xc71ee5b98f3b44c1f5fe31d862dcff1969f196c7529e44b88db2d4e5b837cec2de1e2dcdf2729aaf97a81b0d8e1dc9295d8f97a22f5d65b1c62a5dfe91)
(br 76
(k 5 7 0x2743151b4b8b30b78fa5d8e9126c5b98e23e65b1cf60c765a745ba456618a791a462a452eff)
(br 60
(k 6 8 0x1fe8b13e5f96e4c465bfcc3639ec5e91f6393645cf32f505315fe9714e5f8b7284cb3fd161065fc0c5fa84cb4f853c0c379fe62b2d8ea5)
(k 7 11 0x25e3663bf4528bd4b8b75993f4d465a958e9108bb1cff2cd2261863d65171318bc0c3fd8e22d6e4fb2c4fa4d4a0ff6396e515345396e63cec3fca5b091598c5c61a2e244c3638cb7fc14d230cff0b7af8c7619fe8bc7c9796e1ed862a663a962f030c7116b727d4a31d050b727d4a59c5dfecb12e538a55b837a958e31cb77fcecb339))))
(br 101
(br 68
(k 6 11 0x3345a99aff23624f250b5afcc58e4944f5255b90e63a2f397fa448b91763a2624a49522c7938a4c9d150f3392735d7fa7c09192a632763866d24afa973156ca4c55fef3)
(br 95
(k 6 8 0x1173fd7679a3b1513a4383ca7c3cbcc93aedff310c681a2e638a5c5cc77988ba1d7631c9d24e639e53ea5)
(br 59
(k 5 7 0x4fc9c7ba2e45cbea7cc48b8c5a7acc16a998e927798b59c966ff)
(br 50
(k 7 10 0x24e9f12a272ff639174dc92a1b272929cbfd3f152727f820d22955b89ca454e40c4092b175791708745e929cbfca68c59cc9d3e13e79d24938ffb0a9f3963a945b98e2ee263dc4fc5d2f8e8b76689f2ec5da644e90d48ce5feb3)
(k 7 11 0x14262c5c6289f52966ff11b49c97a6e8ba4eff4f893a2e9f579251053e943611313e942177492629ece52aff2628e83ece5fe93c356e21c59a45ee2735f26f1d0a5a5bfc528b722e7fa566262d3d8e53)))))
(br 121
(k 7 10 0x44ad4c323a98c6c4ee1f0d10f9d88957b1c49434a2f316390f12f2f868954344ccc44a895295153885da553349063cee2a5d9151135b1ed53257fafc14b1d33452c3e6e263178d92f23b0f86852c94b08cd92a248a92a5aa642ed2a21c9713eb75288725cb727f1722ebf8a88bc54a566d25fea1)
(br 91
(k 7 13 0x1312633919b252064491f98c6c5a897c0cda8a90f30c81a451225e87c0d4b0d14a25f1d27e6227e4a27d1d29b0f86892a7dfebf11d43e264e4a925a24b37434c743e76692628d92b2258e4bc9da275f86c0d4a10f4ec9443e3689668107399d9a443e4a7713e296731f7facc1e61a8d93a4389f2ed1d5791521ab506d8693a956190f1329f0954caedfe585251131b10f24b5936c345d9664fbfd4aa1)
(br 81
(k 7 10 0x1ef0d31c9cbfc47d8e225257f8c74354e45c7bc3447e1653c898bb1c2ccc72264aff62a447b98e31c4bd6a61c354e49497c351b5088ecbc16687a4a4aff46c3fd12c762c3c3e9fe15f2f46cc725e92bfd8a9f)
(k 7 11 0x629178d98f5922e315ee314c363ce46297e284bf315ee2fcc5639ec4f8af3362e2cd3a2bd8e063acc7e4fdadfe27cc717e2458e56c63d4d3eff3d89f45c9d31dfa4750f2745f8bf13ec52b8adc3c5dacd0e3152eff9786684da7ca798c5c31e3e27c4fa1c975089762bfe3699)))))))))))
(br 124
(br 106
(br 95
(br 120
(k 7 9 0xcb0fa4659a61a8c1fd0e7f986a10992948ba868b2b096bfd1197850c9449c664e29c14b4796bfc3b943318b8a5a7f3114729e8a51e7f2f49e269f0cd4a896c5c81a8a2068740cbd4a117669ff2d2270332d32bb)
(k 7 12 0x4951940480a844f976f50a192a0303081a2345809eb0f2220c394d75421870181849cc49a94d8ca1a98a84285870193ad48b9314649da0701939114d61ecd262494b588828d2b1743c42d1728d2a43dea9d232b54095124e2d4bb858cb8bcc5324ad0f186658cb98893c5e92b550cb43fd2743d2665a1a1174fa949992849cf2293275aa7c3c83396ec32956b2b43d4315))
(br 91
(br 80
(k 7 12 0x4bccf0a91e68a30d6b2b16aaf87ad35fe9784a8f2a58ba7c262a2a1d6b0108ba5f313d6ba405253d68a19f13818899ff252268bcc5e233cff26317968859274f22eff22686a3c80a1a898a78ba7e4e910b3438912d4a941894a5a3ca0c7d21c913b89d2d440e8a96a44b211f3d2948ca7aff21a9ea331327ac328a33c8796bd50b0f)
(k 7 10 0x10f49c5aa2a294cd78d2446e2610f80a459b1111121d5221c6f48894a8e4bc5185a1a91938cd222a92461ef50697f90f7a8852267fbc54a404a322e7f1ea4650a80c3d9a3fccd02250f1187bd552b30428f29998ea50cd98a02b5448669ea3c6272f1124aa260df3166c5c8dbfd22cb))
(br 99
(k 6 9 0xc532c27646deac5548b50b544a1ea52647f90f7aaa5668714e1068789921e89a3bfd6629c53bd55221e889117aaa47fbc58aa3)
(br 103
(k 7 12 0x2568da4b452369143c8a8cd87842a84951531333636a709f26c87bfc44e061b488d163629c8787b0d52c52ec449222259a43c99a5e4066a8ca629f26a98a44ff08d9de264dc2991f3f43ca7a8ea58631deb31b43b0d42b502161e957f8a10bba288787aa408098d431b43ad411b438cf4750c562609caa32f4ec3dea45d1b43c4e91743d2a8121e8caa59ab3)
(br 127
(k 7 12 0x41c3c97142465ea9f11b5498a1529f1469750b0c8d8873c58a45c438a512a918ba7d96bb09ccc5014491e4bd1325e89a7c8ca024b6628750ad489a324665a8a866c566e1de1e142226574cd1c89cdc4a947174f89528c46d02cd4b91945c46513a3a163f976f1176428996594750c541ee8f1b25a4351913301428a9205ea50c3d0eb3)
(k 7 11 0x3c4b516a78a76a512f5ac9c5a8bb78c4c9da2265b3429465a45765a8c59385aa845ac0c97a62464a2c458af189a7c97919898f55985282850f2f7aaa58a10ea914743a85862d450a764aa94232875a8b59dc4c28c2335197a1d522328746d76f508980888a1cbb7ab3427491236a950895a1e222729d1374e5358daa4cd7ab0d4f0f))))))
(br 98
(br 101
(k 6 8 0x21ca53349f09c93e8190abc4f82255f218bb1c4999a0c74cc0497a6e8ba7c9793d8baee4224cbb24a8c92f4de4226b478da7de2ff)
(br 81
(k 7 11 0x9ca431710e57a730f13e80a7215261ce61f0d09f12661a9e1e136a727caf8bc6c27c57054a86ce8787a42153219284c9431d43c909529f14225c8754c0636ff125908ff27c42c9f7ace52513e43c4552c70af8b8928eeff11152986bf044c5d5f393a892bfd0614a30d1b57c9c97a36ff17a88aa53ef1)
(br 76
(br 141
(k 6 10 0x89a1e1e13643c4d9e7f98ea912a19e266798e19f133fc7fbd50eb513e63a2e4759e2f453d2ef57fc842229726c43ad59e08788c3c4662290b3d4ecd)
(k 7 12 0x7f98ea918e28a4faa4bb7fc84486266697e45c66cdd9e121a2a1c5aafc40b361e4758f1110f599115393328a06f4d90e813fea30f5486797e53c459a3fc66b3c81a4ebf1294de1e7fa1d6a29429d371d081498cf29e06cd26e476c243e8af526e8e8bd5dbfe432f))
(br 136
(k 7 12 0xa3bc44b854a5e5e3345a99b1b3c68e22478a8444942b50cd3b9124daa66ecf0a3bc54a21c9f33d52c711b3c55e6698e4bcc709ccdd01a2a3a8999b1b1374ad8666bc59e26f1d3d4060503677acbe8a873361e85)
(k 7 11 0x31c2728757c5c4e5868eb3c4048e94580c5d5e232bb4744396b017f8c33fd1d678a927d8f4b09bd1450c755e465fe2bc40a9c142a943a7deb2f0bb152a394e9bc3d3e21c977f826d53512530167c4c2248ba0487b0d5e58457c059ecd)))))
(br 102
(br 101
(k 7 11 0x889e21e2955d8998e8476068f1195d889167193d5231b1120998ca27551194cc752af15bcbc44a022be6e294af4088953c57c06371710e5b841a255e112b52f5464848aa364e64289043c6d2319529174848ba2a8d9e290a548b90e4bd6f190918d8bb90bd532ff)
(br 91
(br 95
(k 4 5 0x24287c044062e4ae1f112428e8889661f2f)
(br 89
(k 7 10 0x81a432f19e454fe33e432b1eb3914546e2e4b51b7fc045253a46496a369cc050b0f23233e0246e068890f7aaa498903aa93112f5ea2319528cf16ca683d90ecf8daf4a6c0d2a23c67c6c8bbc4479fe78cf46791e7fc047f853c6e1f194291311e8dcbc8dc3c8dbfdea91)
(k 6 11 0x43c80a2a4061e465e3492428091798a3616a95043d554d4890690a265f0310f8c85ab3d0f80c441228f9391b20c81a420c66f8da465e4bd1b2161ef5)))
(k 7 12 0x10f078a550157c5cff1663c4815790f5f90f5e878976a70f14854a1d4fa2432b43d1224e90bfc476624767aaabc52a7aafd332f04bd7aff16a40503232bd488910b54a92d48c050acf5984fd0167c0c30ccf80abc61bd54f1b19e0f54e847a37013d52246552cf5989921c9330c49933170f54887aa4448ad51e4cb3d4e4641494ccbe1ef525a87c057f11)))
(br 94
(br 101
(k 7 11 0x11322648446d22245e31311b48522f597adc3c49f97afc2252227deac70932ee629283d52280ca4808875dcc56a2ed0116a890e643a8431e1652d2f8c88c887aad2e3691968b09c452d7623c9f0b5b0a1e8ea18a863a6e97a969f404438509234b5baee4227c4c9231914648a544553746cce2456e1674743a85e2ff)
(br 95
(k 7 11 0x43c4b531a5bfc87bd48988cc9c465ff2d484529214a82bd1626f14f8f116f21958908a12cadc5aaa23d6429987cbc54871285010e67f98ea99681524cb1e8e7105b91f4528e8ea18a828cb74e9fe63a7c9398e4ed277fc0643251867a901638f12432b979018b892a94c324a7ac549598689bc68e31cc30a99ea93450a997bd61f11)
(br 80
(br 91
(k 7 10 0x14d236a6ad423cb32513e484aea8af19790d46d2593a944f9768092129545222a6ad5254888ca42a2c6e1f1322a9091b4865e0b29f16a4bd2548a3e4e4f45987bd4879458d92d11b4b8911e577453c4b24844cd06bbb0848d35630be41aee96ff)
(k 7 11 0x1e28a96a9b04ddeb458888ca4313242f58dc3c2b90e21e1e25ab53c42d51e2952ebb0b54853e43c3d3207726cda3ca7ca325a8aa3e4a15c3c9dc8725ca5a8e4ba8c4c65e25c94a4b4789a3e36ff1452d62620287cdc5ad1d862428acddea1fe7a937211fe8dc54f111b43ad5324944dd86899eb11092d1d37619fe1e443aa49189c6d1ecf))
(br 89
(br 72
(k 7 9 0x10f7fa148995e4dd9e87c443fe5a3fe43251254655e12f197f87ab3e0633cbb908ff4650d087a3bd61f2f147438bb2be2e21f135b889cc443cbc96a4b477f89b4bc8716a8cc4c1ec8e4b50e33a559f1b)
(k 7 10 0x8511b4453a46d1142c3c33e22b5052a756f2105a898bc6269f17680abe2e22678d1489a5e44e36b515e7ac859e40451a2a90c952f12da38875d896d1e031b7f8f5226852432f1eb1122644e027ac6e1e99))
(k 6 8 0x22acf242ff24267847aa4a326f2187c444dd21878a9ccd477fc6c67899126671324895c54a1e1f2f)))))
(br 101
(k 7 11 0x8910e10e915bbd490a0610e57c6441bd48923aa11161fc3fa3cc6915bcbc14ab72f863a957e1394ee0287089284d6b757c5c0997acbe3a8b93b45c5bcbe3228ea18a84a89ba65eb1d06724deb3922e254a15baec45d3b4ca73019084c95c48a025d8f528501a3a1c5092a11247a6495176a131adc0ee995b8878ba4e36ff)
(br 136
(br 80
(k 7 10 0x29c4bd01a29198e8a2a1d8628a90cddeb0f13144d3e4c53251c5c9fa5e244c321e8e584a5bd66e46caf3d53226ec30989ea6119ec287478a3a6ec32264b6628726e8abd50acf1134890e293334ae1e4c62e44d4b23b49262a48f589d165e474c32431322a90bd66eb7)
(k 7 11 0xa72fc8791d46d4f190915390f09b2bd332d5fc048b89890f21e6723e7687639374bc4bd4743c4d9e4bc51cec97cc45b88567c4d4e13661cad01276a2c3d7e890c78792f6789ba7c9ba1c43b1d361462368543c3c43a1eb704de5f0f42b3d4e09b97c3d7ef5))
(br 141
(br 80
(k 7 10 0x80b0c9f07ad1d3e28e8761c3c4c53e519331720245c44c953ba653e3d480c9d1e45d0f1eb4710a4cc050eff1fe2634d898b0c4d376190113e33d850e15e4b54543c0443cc50a26280a1d32cf0ee12d0e1e4912c83b90ef519e43cc6962068727c5d9dc4653e24e775d8c33d6574ba68259dc90a8a5952d3226f2128c2663aa3c4c87b0896a52f517695a3b6125aa2cc4579470ef4543c050ab7)
(k 6 9 0x1ff311ff0118e4059f0321a4de02af19e33d5e33c67a3c1269144adc27c8733d0a5bc0606a70994f89f7f937638a3a1cc718eff5982450e9327c48add4ef5))
(br 91
(k 7 11 0x80a24a53d425f319c842cc69a2274d4bdea912627a90f44903132f597afc96a8a5754552dea9891d10e5d1ea2be3b03b08a4cb47a92740e63454c8a4a528793181d7440e63451ea23cff8ccb50a1e46b21c5da1e770bb879194364e8190f24f1996a0c899338a8ff90d84434ff41898bfd3e3d47fb0d76464f548d2c21a8cc3d5e61823c9f93b0e6240d152564f9772743dea4351929697a273148a169aa1)
(k 7 11 0x22eaf0af80bfca71fef50a78c92a242af4489f21e8729dea14f1d43d4233cff0af40d0e5fa248c8b38e8ff9092740e629512143d0e4844f8ae43a42ff4d9215fbd444d4a4755e4c5fe13f2743d217a8af3fc7a99e7fa0c90a1f372b896c652b28b0f43a85332f)))))))))
(br 120
(br 102
(br 89
(br 68
(k 7 9 0x42cff1fb1717e2fe2e21c837fb542032146dfe4e49cc044e50190cee3e2766f1ab1f1254e4fe234694ac0485a462eb711f27246c5d6e47c46c5dfa23e95c642de023f4a111f9ca94cf176a87fc043d8a3a72ff34a4636cf)
(k 7 10 0x11133c7f99ed51177e9171aa62b3e228118a4860223e67c448baec8b99f2b40692691018b9ee7f8468956ac5d1b4459e14f173fc12a7f53e2eb705bc5e762dd1d8fa22cf48ce429d4a3fcf74399e23f173dc5e90eff22e4edfe272a5272958fadc8d8ce27e694782568f1b3d8a5194955bb3d2319))
(br 94
(k 6 7 0x4ac45d2af31470116e2fcb74bb2c5291b242f34b9117b9110cefd4042963e294a4a5e2ef35f84cc6d1123688bcd9ea1)
(br 129
(k 7 10 0x22e2958a61a9c659121fa9552abc284da0bb98cbca14c88bc05123dcc345c4c63a1424aa65772f52afc529962957e1e412d7e9917ea54a92548429d23311214e9175392b0144adc2964b4a93a23a955298a2bc888f78ea02bf132bb508959a48888fcf5317e9e45fa6451dfa4c62e8d92f90a254ecf)
(br 139
(k 7 13 0x14a294994b92567a8479a02097a73194c94679a9424b214c8997eb3d2aaf1195299e354692631f44adc4b9122bc57bcca3528af08157bf59ec5112146935085dc95322651114280b5498889294d5a493f35602f34082ed1d98aaa9917725131524fe202a1b4946d51495299e9fbf44b54a988a5354999fbcd2abf)
(k 7 11 0x33c4499e49532bf1965f8cb44adc14679a944654a99578fd11252bcc5d9e6995f8bf14e57bf48c9765fa659e09312528b2e724ed538090b79a24177539883fafd4a67a656e2162659ebb24a265fa10f1942daa295e6354929ab1967afe5695)))))
(br 98
(br 103
(k 7 11 0x674bc63bcc525398b8f72fe222a4b331e32d512147c4f9233f4be8a46d0a1025ecbc484f6254bd97cedfa79abc1525e87eaf4a9accbe3228b2f86853a8f2b0bd2a4f613f54a1de7370bd4192148889113394f92b2425ea4448a56a9accbe2224243a9c2154f3f0875e9522a50353d1c8697a54a433715e549033c8a92f50f4f8db0c80880acca96a919232a931de6ff)
(br 82
(br 121
(k 6 8 0xa724e494a314643d162eaf23228c9521c9294b8ca7e2eff27e86a2ebf06b2fe5a15e5fcb6168684fc9c93a76ff8ca22c7)
(br 81
(k 7 11 0x2cc7fa3e93a7c11b495529f7f88b24a9f9393925e8fa7def2109f939112733b7bc34246522f457c2cd50579274b44a7e9a21649d2c4fd2488a9e8f89fa4d16ef171258b9172730b938750ca2bd128ca4437ab676276a3a668fc95fec7)
(br 106
(k 6 9 0x1529288727e32ff2324a96681afc24b0388bdc8c9397b88cc4d4e102bb5f854a4b494e450c64a4c453f1722e858872fe76465fec7)
(k 7 11 0x9fa3afc3f97e4fbdc21cbf9db1c2cc9f33913538225395788cc4d3e678b8bb1ec27d0309721cf2bd9799d7e08733ced8efd1037b9173fcc744cbf948af27cbf17a638bd7ba4445d5e7b97e818c89ba2e2cc6745e26af13ef71eec715e0af3dc958ebf448bf0838babc8b019e5e8325d5e5faf446a167fb1cf2ad))))
(br 89
(k 6 9 0x8fcec7e9464887ea1ca34fc5c47cf785a2e26ea3a4af725a928489132d33947174fc4c8b8a3a6e9f6589721c43a8e21d1744a7e3646443851c5d3e56a2443aa5aaff)
(br 75
(k 7 13 0x4bd5abd2168bb54232bd51a7c404ad5f919224a91122f51b11f5ec45527d2453f1303caf450a7d5a6582f61a90cbc17a9f8fa5e15a9f8bc44cba288744406f35cbd7aad32d220f248af43c9224993f177eabc2a490af55a27c2429356aa42463294890ab552bd8d8a90fb196abfc17a958a928aa12f53f2f5f92f35427e6e1ee7e2f65f117b848af45ec6c54b55fec3)
(br 68
(k 7 11 0xc718644cc322618e42ff3cc9298e7b9138b8999eed5439e73f54a7c0ce21cf651a7e2627c4fb5449ab424c9f8bbcdfe1aa9f2b4f325e1dc9f93a8d86bf054cde8a7f82a55a79cfd03938f35362e3cc77094ab64f03137569e6a961889cdc4855a659472723e85b1c3fcfe85a1c63a4ef30fd9788351a2612af39fc5d3eaf)
(k 7 11 0x8ca445fa846aa26214d561a9c10e9f8d843a7cbf798f731c61a9c29d0e7ba269f6aaa44f9fe2b58e2b4619fe27e4ea15f93709315a5e8ee918193f2724ec757861afc5f98ead17e63aa4439e65e88728ef78983550e79aa5fe9f12117a3ba464e2169f2a50e10e9f63abe7e7b))))))
(br 106
(br 99
(k 7 10 0x4a9363ebfc20d017facc0898fa8c4b5030cf9cc7cce95598859fe670f24651145d129f2322265a1fc899dbcd7ea512544833e3a7fc95194aaa47f89b099859398ba944e49aff8f8224799da94c388888a3a2564aa530e0623e93bfd96ad)
(br 89
(k 7 11 0xcea527d7e224bf06744a8c54889a76893fa556f1f052add2a09f44a954604f89f2b4fe8952ade2607f2650f1307f27d424ca6c2253e5197626294ab4fea55fc5c4066e8b93b033c5d199da548fa2e9dafd4a46c7f3f4bf8eb3c8d87f4a85d89f2ee5a404bba2d253f8991f2852d0ad449354cd157e4ec20cd243d1c44e8e4067657d3b8fd243fa8e404ad9dc5d46ff)
(br 95
(br 129
(k 5 10 0x8088991161a7d01508c356a2423aa161a5c47586cf25227cbba48792542d2f74c9b64aa5)
(k 7 12 0x19e9b1fa0f29385a944bcf333e323c8ff44811285266939e6931547499c654221c97a3e9b4c850b0ca4a2225ea3bf632a595a7c4a949464a34087fa7d1211f7fa255a1469d9f4870a39899e9b4c94910229d3f310a33cd022148b26d3e8908123ea4d15fe1e680a053697080a049f4db3d424c4b49471952447e3294a62a483fbccbb96a544fcb650893d24f224e7996ca344a7d4b17))
(k 7 10 0x111538cb2544b90352ab5ee678cb7faec33d4213ead818972b42454256bdc8c91d081cf63b4522221cf792a4542cf54b0c2628933d2212a89528871124b8a7a559e910f20f3494652aa55084aa955a0c329a914493d678a4a254aa10954b9862529552ab606b7))))
(br 86
(br 82
(k 7 11 0xf33f45797e4fc452112f5797e44d3e4dd270ae428debbcbd6f0d18e5f8530a6572ec459ac3fd1f2ba0d6f312265f98eb088fa5f4544e225149babcb731cf70f6bf908a2c848f0d64bcf2b712ac72fe629908f9e5134bd6e4bd135f88f97f1108f5bc6c39cbeab291323dcc7409222dc9f10a49afce225caf2dca30ff5b85dcbd5e4f9e50652d474ecfd1ff1b2ba2eeca246ab2f4a89724eb713f173de2719)
(k 7 14 0x3ebfc7b98e9b26e8cabc23e4e7b98e9bb0c549ee2dd224d847b1d8616f1f4bc31e9b3725e8a848c669b27579ec25f1985827aa461242574f88ac8545232909f5fe4d88a93254c844dd133cc899072f3a86507b909553249c79c852f22297cdcf3455781d8aeaf3fd130f72f1e489bdc97a166b1ee8ca1497a163da55229709b16e9189885c7c244af1757894c6dfeb3))
(br 80
(br 82
(k 7 9 0xa2cac67aec47c6c6789f5f9197bc442569745c44d2f475fbf420cf220c4c57e419e53e53c53cf7b1a8f19488971fe3fd17a794f97a0d76b70ac8f3174f826642ff4b890a5d9e29e8323c8c8833ca7d6e2dc4ee32989111217f924fda4a5d7ef3)
(k 7 11 0x9f2dc46c8abcd9e4bca322af38ba6c888874057e404a2a456e10e9725ebb0fd30a5429aa39ec97a29d4a3c553f1311128e4c52efd3cd7e444465219a9478abcd9ec30d24885b9b490a32979789ea444aa7c5b91ebb1654ac06360b7348bf1510b43acd9612e67a545f9314f9192f91748456e43194b8c367cd44fa32464d213e9998c55e6ff))
(br 101
(k 6 8 0x2dc86a329f17e5b8991f53e1662cd2ab748c4c4e93e4c84d52242a7cbe2546397e21c698ca662a176808874fa648ca4566ff)
(k 7 13 0xff44e3280a64868a5256329122e23e915b92112a9167894a54255225dc649e8a3c652b017fc6c44e33112165b8af2329f8b8874049da559efd15219471528fd4a8a544452986fd958256321c49d4355212b194ccbcfd07d29627114f8ff3f602097d9d2b31e324be1a45c8bc6431d172f9175b9e463a2e9998a9497a3e8babca384bc665ec32622562a405318b898c5d3b12f2f8cbfde6bf)))))))
(br 128
(br 102
(br 84
(k 7 10 0x27e28e7faf51f2522e314b37fc6c1ecb387a2f11125224c57f8970977fc85174fd7ef3018dff214452e24a23e228dc3c85bfc88a7257e371f59adc46e8e9f862cfe6e2071108ea444467f4559843acc46a3aa75ac6d1e11b452cc96a3e9d97eff11f81a3d6e515114744b85790ec59fc6c5fc85e6cf)
(br 68
(br 89
(k 6 10 0x10b1971723665bfc29c4dcf6858d88f11b177eb3c2b8bd47837c5d1f27689c3d3a0599da6e1fc978fc8442c3ca9c6dfeb70cf8f89fc65398ba06142cf3fe362771911f9dce61ed5)
(k 7 9 0x29c8d8694e90f6aadc5f99e3cd864dcff13a8d9fe955bc843559e3cccb146d55f95e274d52164694947daa955bc5c236cf30d4e32cd55f8cf5786aa7445ccf45a9c4e9aa955bc0c4851779818c8b99a1e9d5b8bf33ca999e7fa3c7ead5422849d11f4eadc23cb550bfd96bd))
(br 80
(k 7 10 0x2071132cf315f1b166d5062a5cd58b87b819e41670f88825e3ec3127177e88b97aff798818978bafc3f62e7facdab490ff49897618d58b96624aff5ec648183dcdc8f888850bb2d6065ea3c47c663617b1b26e7fc85e62cc59c3c5253d5ac0daacf)
(k 6 10 0x3d92eb70955b8da4b9212366aa5447d3f4791727b474fe370367a9c32dfe12146e329cc7c4391e4653b0f0cb90a3e4ee32ff5b895c6c4688bceea7392769f9538d93f47c659eb3))))
(br 106
(br 72
(k 7 11 0x16a9f043a256aff0c34a889878c52ec89912b58ba9c22693a24978b88744e061272150344ad61a47ca140d2ab703dab43dadd2a2b47f93561ce54621ec3888ad818439472765b1c4458e21c9da551387862c5dfa11d227454d48dcf56aa127a4a8b789ab606cf)
(br 126
(k 6 10 0x1314f9e6bf8f8c726eb367a2e9b19e47d0f0cf43cfd66112b7132cf81827e9f4cacc5f96e890bb26d32cf8bc4c262954ba1ec3)
(k 7 11 0x166990bb2dc32d5ac7146b37f81465b9ca22c740d8645d030b781ace2631c44c944edfe61c3c4d987035fa745f9fe46e6246c94c0c43a1e21e06c36784fa6c8ca1d662626790f3fd66871669b4c893a1e7745c87acc67c0c6397e45c46e62c72cd0eff26c9398e81b0d12b5)))
(br 98
(br 103
(br 84
(k 6 9 0xc31868e92d485ff2523a4b62711242515860c3a2ca4a9cb5fe2d47926f218e92d11186cdd3f89c6c7fa6e6391d4ad3f13f7fc1636f3)
(k 7 11 0xc321d6b110f25a89b2bd0b1b25af312a899132067b8891b2368510e3b8afa79394ee32671035796a4dd667b7e88141440d025ec4c8da722f4c7206323cc855a13961cacbd23ac779a44255fa46e4208725e6efd24225ca781c6e262ccb51665acb452c978dc85fe99))
(br 89
(k 5 8 0x85abc28d178ea269f2a46397e2369f2fe269912d485324b5522644cc859628f192a496a6636ff)
(k 7 11 0x15e16543aa5fe89c6c4f89327d5efd13e13ea97f8a921cbf57bcc18ebd27d2231c42d0e1dd3eff54a8c9b90b17a54bce4e2a5275f893c34485224ca7c10f1b3cd3ea97f91d1e7270ad5492d53532ff639ec31cc351a2212763a448babd962a69f30c57a3b170bd48891252ad1229990894cfc54e669fc8552ff8d85e93e285871f31c27d5e8ec5dfa97)))
(br 94
(br 84
(k 6 9 0x3fcb72b4bf22628d1b3cdfe18eaf15e895683d9e6af5fcfc20b270bf9d9057fc85e6243058da5c0b790c95fe8991341492a0b2156879bfd7ecf)
(br 72
(k 7 11 0x8c847a1d129f16a928b589adc90a36465e61b48992bfc928b588921798ff25447ad636cf079c9cc363882adcaf448954152e2552527f056788912ab712a97232cf7eab43f6161fa25636cf9890f45c4b5218f88587adc4b6227e93f4dd478db3e2648451d53968bb90c9427e7e2324ca7e8e12f05a9c6dfeb309f8b890c7c8f10e51b1c4c92e44a7e4e46c22616166994fcb45364a5ac85fecb)
(br 68
(k 7 10 0x2d28f46cb73cc5f925415fe63cc443ccf31d362dccb0ee4b96eb37f90b33cff2fd5e85236798ff658b732c92cc53b2113646cf35798617e9b30c30d9e7f96f1b98ad446d9e31e3e5791725c3093a4ba1c23d1bacabe26fd)
(k 7 11 0x7fc941fecb3ccb71ff2534a7489898a5d0f61bf498ad47f8970c743cc57e5983fd671b1ff315a8cf31c59abc5b843ad59f13079afd2e67846e8e9f24b0b17f5359bfe5a284cb09f7fc145f95e2edff2512e659669d0ff8d8cf79ad64231c678cf25d1b43c4c8ba6e9dabdfa99))))
(br 103
(br 97
(k 5 7 0x4aa1a81823e8f038892110f1b79a844ad03a392121a47e43392a66e2449f23d8ead)
(k 7 11 0x47e728dab490a1e4fe06132b327e819474fa8636265fa46dfe871fa40e3614e1dd671b4690321499132fd14247c453e3cc2a5424b51f59c6dfe40cf3166569034abf440cf29092144d5245c5bcb5034ac6e3a9108918f110cefd4887e93f4dcff8da1c954c8855389ca355911b450774683c8d6c73da443b98e4f5134087726e9f31e42237592371d4aa655a2528ec0cf312222e8540e8a53d378ec6d42af))
(br 89
(k 6 9 0x10ebf0a2c5cc72273785abc90865b1caf216879c8c721e36ff1fa21f473fd173f5114888bc7488a371305746e2eaf25a8f9478dbfd329f)
(br 152
(k 6 10 0x27c45d1f53adc5b8cb639ec5b9fe0be9f8b9178884fc7dfaa117e7f88522c47a3f0331c3da5463a1d6e12a2fc9cc7e06b731d868909b5f836a2e9b63865c8463c6dfe99)
(k 7 10 0x87a4e9123ec312761afc5b8b73b849d6e7786abc2dcf3868af2fccb0f34e52a2855245ade42ff16e42c85add5e2fcb7196877f84a672af61b1c7ea2e538fd5f9221e68da54812061b62e1130b1ed8e990f350a7d5e21c913cc31d5e126af44ab5ff3f))))))))
(br 84
(br 136
(br 102
(br 98
(k 6 8 0x25c27e774992ecf1224b9264c8af2fd4a40c79cfc29e7f1b27f37679cc5787b3cd7e1227b3cd9e81)
(k 7 10 0x2dcbf2cc43cf34e8f347b3c13ab733d6621c9d10e5b9e667a3d7e71266878cf29e3621c93166b712295a3acf4790f6ac642571516a61cfd4e3cc1ee7f0f5f88f9aa4e8f743d1eb759bd45f8f54b83dd1eb54984baf487a1c5fbcd86043ace1ea7043d0f3f61bddaa43cf32067ba3c525e647c54408f347ad44090e47549618a5a3f3d5ab559ea1))
(br 98
(br 103
(k 7 14 0x1210c73d8f39fa1e8726e4395b2f0735690e52833a1dab3b28e53a6e07725c873894f3f0f721d6a90cde1a2432f47c978a79fa8f1b25a90cdce61ee916a829ce32f10338afc3551b07129c3c5fbce7e8713756c868ac326e1ab0314e4bc365e40d0d5f8d52670d136c77b90d46cc7132294e23dcde431d1374f94e4852e10b1d868910b64d8f74dcf69f13e538cead408529229f29c9b0919fa1dab13)
(br 99
(k 6 9 0x799ec9f4741ed7a42cd54380a67120d0e4150b2fcfd3ef51e628ebf3d89b1ea894f842e7e90bd47b8bf17e166aced0ea5)
(br 123
(k 6 9 0x4fc7490bd443b0c17ea58e817e7e9f7a8bd61890c749fbd66e8110e1ec51a1cbf5281f90f3f1394b90f2f61890c4c97bd51d4fc34474f54b94a10ec33d67ed5)
(k 7 10 0x1aa877a843bd5121aa87528813562e9f04f987218f851bd443ace1ea709f3ce7e30c979ec50a0a9f90849c8479a1e1e0ad9fa4c89a7e2eaf18651d1f0909ed2e5390f2fa290f0f694c848ea272d186439e68f88725ca79792f3cc9f8bd150214f2145e1abf))))
(br 106
(k 7 9 0x18e8786743d9e871ee2b58e5b895a84359eead18e9b67c742b4bb7b8a525e8facd6e4fc4896ea10bb43936b30b748ab59f1313f3892921e874491f1228ebdc9fc3d42225155690d21f19256a4885256798ea8449ab59ec30b347d6e4fd8e16e5392b59a1ca38834493f51b1e1e1872f0a1146a761cfc1eca79fb1deef5)
(br 90
(br 122
(k 7 10 0x13f4548aa7c47e368aadc8aafc126799b90e1dc875f88f5b89f2dcf313f4566e4fe368753c3c5da3a2fca74091509f2f8855850f3f47bdc4f8f61ed5a1334fd257e598bf4fcd63ccc32dc2ce1e874494ec7)
(k 7 9 0x8e93f96a944754ecf23a2fcc75291d67acc23acf59c34217495f852d1c6791e91898a2d25868917e4f9194f59e4d8b727c9eb3d2233e3a3dca2a3abf21ab710249879d250ecf61a845993729d9e2dccf8988933d86ad))
(br 122
(k 7 10 0x90ab49792f90a2ab704799c774f90e2856f0f13e618859862253f3f4555ac725e6193e25c4f94613e5f47cfc27e6f15508c7224974555af725e27e3e2674712131e7e99a7dee18ea587892c3d3308f92c7e2abf)
(k 7 12 0x45cc7399ee714644390f28ec73da250d0893d9e6224cf4543d8754b9129287b0ea972164fa5e890f24f85d1e4731ae5ecf9bd155aaf1456786381ad9f454566eaf5690d21e8fa5ea3d157ec316e4f88f11f2567847a1a9f5f85751e8925c47a6623e8a90b3d5b13))))))
(br 144
(br 121
(br 102
(k 5 7 0x3d52e4fd5e236186777fc959ea1067a55fe12f1f7a8a2a744396e8bbfe4abf)
(k 7 10 0xc71ff194347f8b733e7616ec33fe3ead0b76195b4fdfe3fd9ea10ad2853e5f852912ff5b90f21e8fc554e07143afca763bd44b9273d4ff2dc454f57fa5c7fb3d422dcc7035cfd8e7b1865b98e4945b98f5b57a247a95e3d58e296ada0d377fa5c31e4a31d37619fecf568c715a1ed12af30c12f458fa5ef514999a7697bfd7ebd))
(br 141
(k 7 12 0x3152eff0c549c5c6690f61a9c27d8ac70cf5994e23aa731c25e3aff15b1ff1f4ba7c4d8f64f9034b63acf62a644b87fad59e10347d9acf5391f272f559adc3fd8e44c27d8e2456eff18e53b0c1eaa2adc619fea2b1d7a31e7eaf449664bcb745c499135ebfd2e26c4dc4c31e3e1a57aff09b6389124d4ec326e2de265164a24c44eb22868a892448162abd9ead)
(br 146
(k 7 12 0x13e67b144bd7e9d09f5f87b27d8aff04fbfd8ac71ee878b32fc4fd8a9f7f89f23ea504fa958abd63a8c1065947dfe22443a8451437d4e1ecd4e98eb715e5b98e27ec30ff4f89bd6d3f5796e15e619ea9f63af5120eeaf1febf2dc5e90b4ee2a3fe7ec73d9664354514597b0d130779b98e5ba8a19c639ecb7a9bfd9ead)
(br 151
(k 7 12 0x29e8b0f464f511d27dee3dca787c345f8c52cd0e09362c752eff232294b37a859c6459bd5fe1ea5faf61ab709d17659bfe320a787afcb37a8b317ea523a669457aa5c66b3c538f74b91d679cc4f90e3d52eff62a6417e5bbfc4dd3e5b94ec314e5bbd42f6b6af44886abc86bd4adbfc27d5e2649f3985e93ea17fb152e1fe972bcb75989b98a86abc53b0d9ead)
(k 6 9 0xaf13e19d868913e971feb315e6393e1dc8fb1dfe7b2761dc3ba4dfe4dd0347d862448157b3c27d0f869fe2949f63a8c23ecd3d62a6794947cf51ea8fbfd661eac70d2ff13747d87150777fb3d5ab7)))))
(br 106
(br 80
(k 6 10 0x45c5983cd869721d4623c875abfc083a3acd0e10ec34f8b353c3c4b451d0f0f5988fb0cff8aadc4568e4d61e4d90f7fa3a4fc4fca4d1d0eb514e43c3d864cc43a3ab512643c3d9acf)
(k 7 11 0x3fcc3334ad18618eaca1e76c504195a4ab1e7e10eff2dc43b1d66f512747d6e166a37f88718aa50b78f94ec313b59b361e14a43cec6194a8ac7d8f4121e18eb3968ff27f13166cd8a831deb3f4549db3c4bdfe66acea2712266191325a8714a89598679a55a4f49392d7fa1c4b820e1eff4399e4752753cbd13628ff13e5454f0f0a787b0c9d8871fef3a5b1dea81))
(br 141
(k 7 11 0x12d0c77f9871f0cf618874fdfea107728e877f92f06d9fa7d4e4ad6e16e9521c53c158ef528e638af31c7aa247aa5c57626cf24e4b96e63c555a0ee93a7c8725c4f5fe7aa26b714b7f843cd626cf50af489879c9d5e1ea9327cc353895123590a79fc4d9e08725e8f350ee7aa1f3f7f8f33d4aeaa6b0947a8a82ff63b1457861a9e1e12ebd314b37f85e9c4a117a9110e53a659e19e59cad6ecd)
(br 121
(k 6 9 0xff1fe7ac3c93a5c18e2c27140cb57e3fc9ca042065a2be72c762a942563e979fe6391d3fc9aa1a63cee1ecf0c394a1a3d58e143357f8869fe63ab452dfea107ad8692388ff92afd7b15)
(br 146
(k 7 11 0xf743c56850ccd0f5ba742669fc4d9e51cf5879474fc4be7ef57ba4e43d3f03d5665ebde5f6112f43d6f5366a3c8b823ca3b8d1e7e0b351d1d3f8a84f95a3351e51cfe4e19f5114633ea2c514221cb7a0b361eff07facd325287b678968ff15af58a9c496a457ac7)
(br 151
(k 7 10 0xbd19a5ea3c7b8f721ca787c3433896b14bd4b8b343bfc16a7196a1e5390f59823d9eb550adc5994e14f2906b4bbfd8a33427e715f9661ea813fd8b2db08af334a717e9733cb31022cdfec5a8a64434bd1862457a579eb3f448ff266488f5a8af52e2dd660e6508c32bc9ba8c3d9ead)
(k 6 10 0x629870d166ff13e2769152b1c3362a4759e43c9d23eff59adc7f95e7b8b8bd53b638f5448c74b966102f58a8ff4759ead))))))))
(br 80
(br 140
(br 102
(k 7 11 0x176ff1fe19eb56ac5c6793a05dc5ce72522e43b2dfe14e8724cff0bb4b94e43b0c5d8b526656cf8d90f33c67a1e2949733e56bf6aa5428e877f8a39ec29e1e876a820d6a1ec8787b559eb31466592f0c3a9c3c54c5dd865ef7115a392f445eecf4788792e2641b4d6318b633a3e8ecf8d8bf2eca323c0b54195e5a5d844a3c8787cbc4c93547c6c49d1e43b2dfebd)
(br 90
(br 103
(k 7 11 0x2bc30e5230e1b1125e5790eb71ee8686acb62e15eb32dc4a5664fd3386c444393ef30956194789c6eba6125256a224bcbd5b9213fde6106c321daa3cd2b2dc3fcc33b87743d1ca78dd2c5b8a58e9ea46c8f898f346dfe51cf761aec4ed7a296f59588729d5944e3617e3ca9452cb0d1d668689f28f319aa1daa30ca3bd490bfde715)
(br 89
(k 6 10 0x2942bcbd1710f6abfc8babc52a9c4acf743e5e4be1a8d889c3daa21e26ad58ad1dfe871fa10eff44daa3d50d3fc43d0e53b565e29e369f)
(br 82
(k 7 12 0x3dc4bde6a721c438f357893b2c93bcc87a4ed553c5c3dd1e24e90a7f1710a6a91e4352179c3d4e8b24e888f7a99fe46e8e23a90bf5113a8538835b9e43554e9388f5bafe9a28e53c6ca39fed543893a9cbf1fe93a1de644cfd3ccb725a93b562e9f1fe196f747879236873dd3e444fd32c8bbcd7e46cff21e23e564fc5497a364bd3247c571e66ba6c9c4bcff41aed6ebd)
(br 68
(k 6 8 0x1ee538f71dd863fdaa43d6f0d1fe4c8876a96f171967f8cb44c7abdd1e444fd3cccb5f8ff226f52456ebd)
(br 61
(k 6 10 0xbf1dc8d9aa51dfe873dc3dcb7a9a3604fc7c93a6c9c4faddff2110e3543bb0c21e5e9f9381d53f2743d6e4bdef0d061d1c8749d7e3d47ea22c37b893a4487a4e97bd56ebd)
(k 7 10 0x27c7bb0cff13e5791f5b8b77f9a42dcbd30c9f79bd47b92f439867f8d58b92721a47d2f95a2e95176bd5b8a725f273dc43521a68ff5eadc5b9ab174fcc45f95e25e79afd7a1ee23cf353bd46591eff498ff4449394f1b24ef34f841cc420cd2f52bd6e6d))))))
(br 106
(k 7 11 0xb733d1719e87acc4ac43c9f52c5d7e29495a556e2dca343d6610f1710e95adc15d7e6796eb34ecb44acf343d7e11387b0cb7127998ff14d42b0ca587afd3e3fc10f477fa8c2ddfe89c3d671518614b14b1f4ba556e47531012d871f4ba557e4bcb759859c4c598975b8975fa962efd)
(br 94
(br 126
(k 5 6 0x9725e0f2a55fcc47b96e8bc4c1e49d23e975f9534a5eec3)
(br 138
(k 6 10 0x23ccb0a3c4ca3a6d1f253cc67c6c4f94623cae27e4e4b9215bbfc44cff5ba4a0a5ace579d8979abfde647c89b3c9abfe367926216e4bbcc7b90e5bc95ea9d)
(k 7 11 0x196868cf2de36224a51e6cf132568419335b525e6977f8f532c44d6f1b11b3ce962cab727e4e4b89712e49906b75dbfcdb2102b52f2f7b96e1134bb3cb78d91749ccb33c8714d93976b716e5688379a5dfe19e5bc6c1ef1152867d352a49e4a8f0a6a0d2a19ef332d8a4fd5392bfe5a910ff2451b3cc33d234d4a87fc6c4bbcccb9a85b99ebb30c2dd76ff0b748c9e4a19e5bc3c25de65bc85ea9d)))
(k 5 7 0x1fe9f45c33d2a3fd3e911ea65a1a2b44393ecb7f8cf3fe37210bf5298630e4246d3e2062efd)))))
(br 102
(br 76
(k 6 8 0x26ecf0972bc65afc4da5687cbd03171765395e5f92f1765aa3c53c6d9f031ee3d4a51e68f5f8b51ea7b8875acbd9ebd)
(k 7 11 0x6d19e7ac843ba565f99f0322e9ba3621daa67acc6a90217661bdcaf14abf08198b3e0612e24d1ef707b879e6bf08f5aa7a18695cdcf77ab3d7a790f312e819665ecbd7e24cc321cb328e5aaf61e3ccb51e6cb3562e1769330c8745cb311e24a97964f65daf5ee43c1ecf39b93740d1e25f036aad46a847aee061ed665ebdd9f49))
(br 94
(br 122
(k 6 10 0x11523f2122abf10e4b96e2dc94a5e3e25e5e13c4398618679aca5e6e47c90cde2acf0894e91f4ad375a84396e892ee4221cb74de2b0f13a09fa2c7d295aa2a0f2ad2a69bc3c39a7c4caee42f7)
(br 97
(k 6 9 0x4dc8722a3cd2e97898bf515a38792d49293f51d0f4587afc4c5454e8529215158a894888723c4391e33a256a5143ce7a98ad498a6f153cb3ca48cf9483cc9492ca44f97749a28792d439a46b2f7)
(k 7 11 0x1225a84bc7d0f3cadc5a90d3cb3c2dd0f2f89147bdc3c90f3cd475aafc8a96a4559e274b55f85a8cf48a1c8a87ea2b1f4bd6e679e45a9150e697bf4f2bf52cc4a29fa1ee67a2e5fa1d6a2068f2063db3d220b724297529e42dd1e5148f67a455a2dccf5d82254afd0bfa28fa46cfd529e43b91b23d129109b4cad53f13)))
(br 90
(br 134
(k 6 10 0x1e68729c1e50b3710e27c42b3d4e5649f5bcbd1709126cc35696312f21c8526e62794f93127f2913661cbd761372f4ec97a6e9db3c499374bd69528a5679e63af7)
(br 144
(k 6 11 0x13e67c4c22b376796e4fabcc313244b144c8cf30c89986a594cf42fd023cc264b74fd155e8998616e5397e4dcbc8acde3b4914e97a1e177137b89f8f8acb3c4fc566ef5)
(br 129
(k 7 9 0x33c89d849799e102a59d98689a3b3d0c33683c9329f8b88f27c6193e6d13e43986817b84fc5c40cbd7e0839f88397d7420d4a61a059f3116e6797e4bd5e4ad2f61897aee264ac9b2ec3dd174da7e6214e354bf5bcbc4dbde3b49)
(k 7 11 0x8733c455ea9899e791ea9922a19e5fc563a98d245261e19f3d5253e043d2502a59da264b5150bb52a042665a26e2a26e369f98c5c8b9ee0cfa5976a515d89a24578af40a667a21c8ba7c8a90e4562ebf10e21c9f8bbdc2d2a540abacf9884fc6c8da570f252f77a8cf09f8ba1ca3a2ebf15efd0bf52a3b0f3de92b3))))
(k 7 11 0x9f1b48104fd162e19f1313e67bde063de1a9115e5297630ccf15e6793e8948c847b87b902a58b85fa949330e064744de93134fbf46196e14998bf57e67827d7ea525a295fb138b88e87f33e26b703ca94cf8e93f33e26bf17e21e1e27c917b8a4a14792749167b0e06868475155f89ecb59e87a14899ea9d12b988a594843adcbfa4bf566d5)))))
(br 94
(br 79
(k 6 9 0x2b44b51546e2e5f98f3115a6289b9ef03478cb2fd3a16a8c95a25d8acf2de37130f71eebb25e8a27ebb25e97908bf26c8f9e62af5)
(br 133
(k 6 9 0x2568f97a1eb70bb2b65e8791322af547bdc8792156abc90a5e7b8af22af53361ebf21e478875f95ec7)
(k 7 11 0x5f8bf2b55e930bf43e763dd0f7a8bf6695eb717e7ba1e43a8e2fc57b1de62b5313342456a3f55b131159f91f4fc4d95b3790bd59e7b17e578bb0bf529670f438af166875b89b11b33cac1cd370f2ec478e6ad67847887bd50ef7043a961e56afc56abc43d4a485ea569038995eb70e64d859a1caf0cd3d64295a6ed6244fd40d2b1370f1faad9db3cae19e7ba447ba422bcf77eab45799a7ac3cf72f)))
(br 102
(k 5 8 0x9d97afc2057e14a67a058b1717e1313699ea719ebf3e8a72fc53b3d8b03)
(br 98
(k 7 12 0x21eb331c4f99e47c8ba7d0f12d46d0ecf3dd6619e52bdd8e9118e31e3a12eb327c81c6e26fd18e33cc75a91d44c2963ac77ed24968873ddfa29442c9f7b97eb38e8b351459ad5ea16a429233f0cf7e8fd5153f170914f89167c0e268123633c9f9b98e3dc4f89b67cde3a33c4da7d1b898b311f59a9c2ce5e8fa5c8eb1c4b8f544d669f15a3d65e2ccc78e8a74fb3d222fc3d5669f31c52c737ab3d6b21)
(k 7 12 0xc714abf23a3dc43b3e2657acc3dd216397e0f797a1c57c5c2bd8f0b0f789a7c8ea26cf5999431c815f887acc79b2d5e2ccbf0bf63a6e6240d5589a244d945474cb22f135789b23ab08b365abc33ec31390ab433c67afc4d97e9f9083b90f0f21e90b3c4be9290bdd66f5))))))))))))
(br 101
(br 127
(br 124
(br 137
(br 123
(k 7 12 0xc12d4b30fe43a8492a94598b33f9194951e17b2534a440fe47a85825a87d146bf529170de3da656216a48d3c2cd22304fa7f5594f5bc74354c1408992c4a14585fd1d3b2f4d54788b5b85a93158c650d132304fd52b14629aa4c562465315aa550ebb05dcf6422c28ca1e6e4843b912b514655bc662c9)
(br 91
(k 6 10 0x335321f57a7f262909e2485254c48d8d578d54fe9116a265631d0853354f8dc04142fd454f1358abaae16c908a944d597835a548f0f6a1a793d11a9ecc696bb)
(br 67
(br 93
(k 7 11 0x242c54043f66a9d8f19799453d3b52c6b90bd43c52112afd2d49e81a6c2d94b3d8f1484255625aafd1625290bd6062425116a90b556747058a55fa262f124a2fe62fd263214f8f127a98bf44c5e22329e9ea6190b55015982c51a2c67a9525290bd6075711931462cf4abcc4a3c9642137194f43168e35c95fb17)
(br 100
(k 6 9 0x4bc59942558a11ea91579ac92898a7a79909210b12850b257ea06254c516259c945196731788a1464a2c945abd62b47)
(br 128
(k 5 7 0x2eb475a90ab34c45095651850b54c50995867698ad4c321)
(k 7 13 0x18430bf4354ff031aaf120640d820c162d3c98d5d4b7e92f4de2a4dcb7aaf2f7887e8fdabcc4909e25362b37b8a7c5998a1faa13c57a166a15a881a95823f41e54315116f112a1ecfa50abcb30a1224b378b14509fa9093d18a42cc5e2bd05a0fdb88b4f6454fd3c466b12422fe6a629217a8f192b053e2848f11b3c4c6b316a609175e9a52347))))
(br 59
(k 7 12 0x78abd32cd2f4b5304255320fe995a85abd4ab6085958c74304cd94a6217a5a984cd90c0457a443f451e4af112246c855ec9182668c18186116260c0caba6ea3b364215e55b24c110a4aa4a55ac421662bd7e9190b13068f250955ecc5e29f)
(br 51
(k 7 11 0xc10c6b5115a387a98d82a52ae81aac2548946490bd53dab9291219ea530345c489422859263a38a51aa911e2235fb1d2428ab266eaf14218d4a58afc2ee9e989254f45897731ab8c53047ea43170c19a9d68e157210c12c4c58b8cd304c53a90b55bf4314c13abc4608c13a87f55c566e9f)
(k 7 13 0x244c93c464c543c4c6af2428aa9642c5897a7f3e8af1fdaa9f16210a4dabd923f42c4fa6a87d5e9fd3e1926099a4cacc51af4a52fc80992318485aa64bd44db1436a8606192f108952b3566af07d294c618a31a841a542c1a687d45521314b13043eb3532465370851f5e3312433d5ea7e8e571314f8af1315d89ea62929e68e9f90837abc2c68e51cae9ba7dfb17))))))
(br 128
(br 141
(br 102
(k 5 9 0x1dcab18aa317a55a3c58adc58912af024457aba8f5508fbad3e5a56caad3e729f)
(k 7 12 0x18ec10ee63ad44e62e4e44c56a61638bd156c118a126afb1e62b53ba1c42a7216a6098a7731e96a308518e3bad6624c4608c71dd6b5553e5a2a7550aa8ca91214b53b8b52158f5b2ab4f9cac45a843ced8a55c4c6aea3d6c5bd3ce627d1731c4c4ee16b3163d6c5162e4f86163d3e961e42ce4a8d19446b043d522bd354a78ada1d66b59c8870f598a7c27e9f172dd7721))
(k 7 11 0x2fcb133466d5d6748c21d7a2f4875899a19ab355c42d9e761622d5ea66d5e470b055324cd142d59e850862b353e8713ebd25a31caf39a72998582b8cea10c659848933573b85891a4c95e2eaf051d5cee4595719aabc6566354b5314314b54c95c9296a3358a93296bb8ba1e764f42ee6a184bb98d5c5ace64721))
(br 122
(br 141
(k 7 9 0x3252d102b50e2cd1772112f4856a1dc872dd9a9103ba334790c945b9766285b93963a457a2dd921925da1c3badc48b1d6b310cd4f8a399a9f3b8b332497a7c4b59a90aec0a6bd4f8909fd67474382ed6a66a64c904c9fe5e1f4b39087719d9a915b8b53045a982911474393947443cbd2149a945e98262a7d8f4f)
(br 129
(k 7 10 0x5793e51ca7c549caab0b4384890ea50c56097a9f6385aa6485a444a922c95bcbc2f53e324c12d4ee272262b52f4c15d9936743c8c9c8c93064a264bd2d45a92ac93062a20c5b95e9126218ca562a7e4337)
(k 7 10 0x14b55b249bb04244b59b85db24649225dad4cd9dc6413755a459225f195a827cb348c659a21c35a8f254dd830b0cd4f8992946697a9127e8e28f3b5d82664617e993166eb526ec18ec84448c23c921166995a89f25e9b9474de42996693716e43cbc5a92b416485f93f3716a3094b51a1c27e5e28ea59db1d8315)))
(br 134
(k 7 13 0x32402fa4c9b21ee72f17e6acde96b509dc5d76649378eb04588d526d22214a526d833917e3045e96a6097f299b89ccde2e0775a983299d8ab2c44bd6245cbf60a7c910874d8a5a1ec2c90648a56096b6143aee47090d629445e9631e5e2347f9ba7d824bd3725e9f0a2a1e5e8baed620a143cbc97a6f1907f9ba6d9315)
(br 140
(br 141
(k 7 10 0x77a5ad45b98eb10b3439535bb34638853c49ab36ae4c42f8ef55a58bd3145966297ac496b369e9f0b13353e1aa62a7c4c96248acd0e10a47a7c162a1498cd47d4d6ebb1314f8a3439312a6915bb24318ee14652932cd478bd2c58e2f4c91dcc710a5b56a9099a53d22b34386acbc588489627766cd466cb53f47)
(br 165
(k 7 10 0xc70c227c913f4f13bd5c31c9f629213c4f75091518ef13dcc32f091638c712263a7c4f97e5e0c59ec84204b10b235a46aa17d432d8bdcc4396e12f5da1cb74f89f2dcf73b8aacc46b13ec5638fd0c59ec84488a5244d6245432d8bd3c648af4887eac43dd7e8ead4c927e623c44f86d64c843c57a911925f96e24d474fbf40c6afa38fd8ead5421e2af19a5ade27ea7d8b37)
(br 145
(k 6 7 0x63d3d3726e988bb5f9414dd9b570c99b98f1518e58c7899b574f8c54559215e4c53e254c543d5d7721)
(br 157
(k 7 11 0x8151c58cc46299229491177315885d9228f66d5c10ac90a1256aebb9888317e1fab143aed4a21cc718ebd32459ac52251cf12c49166cb417e28d1e8b2ce8e63c545098a9894a2cd9a17af133522143152bd9214a5aa84a3a2eaf1575294755d2a133176289128ea50c29559a1d7721)
(k 7 11 0x11512a4894a4f833a7d7a31c5fa7d320bb6aacc284c533a7d0f21087988bd528b12f522122b366cb42442ed0e5bc845bc544391ef759849af48728f15157438915bcb53e0da3c90abd3145a97a9163cbc3345899a2f4e252a465a10eb332466a7e2b37)))))
(br 141
(k 6 9 0x31431d5b55d532f93951cee10e5910e3baccc52869eb105bb24bbaf817cf144b24bbab84893e77a389f10e5bb243e967390a15b8c543aee9f21)
(br 129
(k 7 11 0x2ec13e43ac4aa2ac873585d99258cb6634f17e1ad318b98e2829ea6243aeca0a62c913110e6b58ce6cf231829092d3c464977215b8bb1831d7b89118248d558e18e6b123551625baec43b26ce554c92ec8e976f731e9f2f121a7aae1627f0af35a46c61e2489832f2feaa2449889b48af4c10af3588d1e662b19c843cbc2bcd627ca12ac9b3fc84a9a9e0fa79a2ac59337)
(br 133
(k 7 11 0x244bb162314c9192a3ac50a1eea15d8731622c5928512a58aeeaefd098a1592184bb2156210a3dcb139a245dcf5222fd832d13113f475dc84a3a9e1fab13de6f3902ca857a2859213e5e90f2f1767b98f3b19253d554fcdc4f89f43d1d6221c9f10e4fd1c28cb3a39f58315)
(k 7 12 0x648915dcb45e982588b14896f648a12c576fd1695dc84f10c91eeb198ce42857621d9210e4ab24aa0b2598fab11ee21d625fa84aaa8e8f150bfab8b17881656298dbc6b18248aec4e5626497635bf62e09f2eca5254b229e9ba7cfab11929b9ae2b23)))))))))
(br 96
(br 99
(br 128
(k 7 10 0x2ce5fcb4a5c5c9c8b128cbf968f14a41d5472d4e6971f21228d054d5e24144dbc4a7a3f4b96858a0b6126c3c962ad9cc8c4150a0b54c9533ccc48eca69628e1a434bd60b5d13a4889d16a911e47b219cc6c5688b58858a24bf21d322241e4b5449255fac5262f49924c48d6285a1d461627d2961633952d225f0895887985a1d563d442932bf0bfaa8bf1e6628fa2434ab53f27)
(br 122
(k 7 10 0x11b0f327e4f2125a93a2a8d8f327e428922a2ac5fa7cf393879cec5693e3c91d27cf352c9e434907b947150f2528fa1f4b50faa549c86761121c96743c551d97852a4c3592682aac82a7c85a8e4e1275b1564f92f0ea6927d1d49d3e3739)
(br 134
(k 7 11 0x136ab12f4da9481955316524ee12162651469b9ca444e81665e9d90ebf52956f3139329095f921425030d23ca734b4da7c25f4b9086922e79a3481a4e7914a07346a94d24bd2322c9b3cc869211a49d22ab1461ec794d916a59493b14a8b24e55562918491f42c234a38fd2c5e88b116575287f1465746846922ab0dea30591e4ae8b58cee72ad)
(br 146
(k 7 12 0x1e47b8ea48a6426cce2167b9d5320ca5291ba7ac4b339132485494a69e2448ea64ee27d36c5059d46759c8bd242ab242214659cac52225e5fcc49898b214fa249082ae83213c440e43694488d24e8aac4f1486921d451114590a246c844daf49f29290845c84f72ca941e4fa1bd2227d4ab19c8f7414a52f652ad)
(k 7 9 0x136670f29112651893488b12fcfd1e5554fa242aca3132b326e3a24d221123c56290d244852f44c253ec50528d68d5187b946a52353627682a6cf626c7307d469fc489464a5394699c52c46c8692554799c851d051d1024c48a8d9497d560ea7b13148692506129c99c52d21a495522f4b9c97d3ead)))))
(br 79
(br 134
(k 7 11 0x9883bd257f574dd1514b1772f439493266f2126e8bce4216ce404bf0ca0c2655fcbd0e54c9ad2e2e45c4855a3ba4c3bafe6f09242808a516240a1c8097e7a8a6c854a79242809a6924154b4850164851ab45290ebf84a7327)
(br 128
(k 7 12 0xabc8d132362ae43c8caac7d1b9c91348c488650ae891dd9b5396af48fa260a39cc7d237885f95b5784cd42b4f211a0ca8d43d5d76424526aea3a2447d133966c8417f5753e6266a36314854d61223e652972146e73172724166224454e0b312af494e57a17e691eab9a1c79a734524491a96a39a865414a1314496e6adad62b4f25dcc43cc7e4327)
(br 122
(k 6 10 0x40c0f33526b05938a38a8c98d90526e16479264dabf81cc42b92d4391b5191546d9a1fc4cc6e0b3924689891a3689b3419e468daeeae44e8e45481cc466b166e2ec793ce4f21)
(br 146
(k 7 12 0x15b0308958a0a226fd2271549e9246cb4c9e6a44d1549d1b8b8b4d3d270995fcdc569058b864c14ce264ad2257f5781cc451e2624f1b9a8bf0c98f99c8fc9d3781bc4236bd589176690345e0a45d0517a9a91f8ba8d5b3922a93833c7e0641482c7c8bacd9a19a9945c5d99b691173499217e8b9a5328d23f27508790f2a520645e72939a55a08b9b45566a243ba658b21)
(br 137
(k 7 12 0xf1121a3d247894990ab45265a21ca5a0645d9a8926642c50bb15d214d430af490c5d3611a30d2421d0a995f8aa95455e070508719e6e19e8f150ce3ba151225a81a429910e51d5733a2e89628bd1dc7ea069099c90c5d5b31)
(k 7 9 0xd22b8bd33d9c93a2e5f0cda4a4217b2f22a52c844291752afe62a1051a425f93893bccbd484ae2629c9bc5f8b851ce45f8a551c24506130510598bf47e88d52c84cead24228ccd22e4cc86920c33749c918989bc67a9c5e12c5))))))
(br 95
(k 7 11 0x3d526ad29644e8e669494c52593c04939ea92a26bb23e2ecf3116ad988ad2ee4a24c55e62bb12549c9d0980c5c26d4a284f54c8a13d5e608722d6224f314c89950c9424f314cbd57656c0c4857679a0228ca1242484d2ad0bb438f7485154986516536b104bd768781a4ea5a48a107734ab456a96522844094b4ecfa1dcd2ad0fa4dac4438f310ebb40a96130d)
(br 67
(br 134
(k 7 10 0x1272740c4bcca62ca42c4ca3bc2497a2e217277ace4589230fb37819674dd164dc9da46b13ba2ef309c9f51752855e625264e9ca95ea424a096722d0397da48d4daeca59392eeae48ca5c5e121de4f0111a4e45891b3b4bc45e6e2c67640c9dace5f73328a3127808fa9d3b94b1dc3e93cbb0bb3e96b0922f15177034d828e5e98a82b51f5eac9)
(br 128
(k 6 9 0xa12c4b3c8d271771317626c7d58c5c2864293a468d89b2468da26770fa416622251baac5d6285af44b509918abcb6261773b51c89d5e4215cb12ed098b8a2aaab128e334bbabc8636b3)
(k 7 12 0x12278d544b515a4a42c911240c8b2f5762148ba247d64cc42ed66c50bb8985d992b18b92148c90c6c90cbc26d215d8bb22672b12730b5e851ce48d8b18ba429ca44bb0fd8987d908b18bb2566162890ce90923390d6c916212f90a7299328a7c8d36bb81c948a91546d0b9c88dce428e2b49598799762649b64cc4b49224b56b3981828ca533ce452bcc282aba8e93a94994597a59aee42f5)))
(br 71
(k 7 10 0x4c9466695c668406af49899dc8e8a4ce64a11d2ecc93ed2626f72928990544e624e449e174925e82a73539291520b270a38aa37397a8cd19a42d4667226336367720a1435366c9e02bd1ee448992acbd5092919c9162894b14a3aae4897731898949494cbdc914e49c932bb9284cbdc5a48ea45ef397ac0c326263b8770a39c992f59383baac29b0384a72912ec3eb25ef0d)
(k 5 7 0x56a4c51956499dc56a267a885ce64a1367d1295687779a4e1abd1ea8980eb49a3c4cfab3))))))
(br 100
(br 89
(br 67
(br 129
(k 5 8 0x52531242789220c27f245123bc9429373978779bc34309414c50a11b315a92f21522f5)
(k 7 11 0x1ab150bb6a8bb58c5c8a8917e848995761626ad1c355324aaee321aa613c4bb80c843f97626e7f2ee12284b18ac348a8abc06422ed154261a2ec42a345dac62f2305acf6022ecad8d59ec0455eb6a39575dc66431b0bb23285969577e8f528c458abcb4da51cf751bc4369471526efda4a1a53c55cd6584af24b57a39617bbc41f49d995324884f4aaee4313))
(br 91
(k 6 10 0x1053ea7c8d137818b10c31f8aa84951324aa2c4bd053dcb139858a7c953487f202899dcf5424929eb39142fd3ea14909033c6264650d3d5ee589193c40ff2178cf52a91)
(br 123
(k 4 4 0x9bc344891b1f2328687d436268f)
(k 7 13 0x44c9e8d23c522950388ff2d48a7c9093eaf051af489a427d4f9133c5031124a51a1b54247c5ac051949533215785ea7c94a7a3c6262843d8e69990abe6e5706d3e9464291b44d221069f11a449bc2248d90a265195d5f1712d0f53c486c26af2310b37ced4658917828a4a1421692fd0850d325abbc626217474dc488b5232d5495324e4494d589bc53f579090513792ac44894757c4e0677))))
(br 134
(br 138
(k 6 8 0x13f2106d508b70a2874ac644689f21cb71452af50ae12a513546acdd0e4c62e9b08b5b86acdd2745d3ead)
(br 145
(k 6 8 0x21c772441450eb507723c58a1d6b2726e368d507956c9d3e55c30a4f670d5b3abcee2f48292abb18a5ac045a9625143c84478ab1b53e28cb114658a443fa54ee1f4552962d69a511b50f09)
(br 152
(k 7 11 0x4a95a791625b8fa2dc93aed2a2edaa62a443e9218c93627c7f56a742556e49d1e2550eb513e4d89f5692524ef53547ba4e8b89f90b152224f2528a3e89f56c153a296f725f03297275a97c40d27488356972740d6a0ab28d0e5b93f4d05dadc5dbde7697d843b8875193ed590862aac6aac44aad6126d)
(k 6 9 0x40427cab2dcaf48ce44bd3794a3e465ee93ad450827e3e7f568911b52a244955ac2415e77176b73de762de3e3dcb797856b564f21))))
(br 129
(br 152
(k 7 13 0x1565d85aa6c4e9622256a778989b0f6ab7aa1c9789097e4e2ed17a7a6e09144936bd136b113a3f88d08d33a2e939e49d90ab63e2ec79214910abb491a890f133ab451d62569de262f5057aa7c4aa2616797a6e7f242911ef1316a3f9231f4487921422c7790a74b526e8f9fd5a1321fd2a8510521d324aad41fe5e7ba45eab7)
(k 7 12 0x242a13148489f2bcb790ab494836942af1429f2de42891425688bac5054fc8c5b94226f2113e5bd055b1508996a42254b54bc3b9ee5206b51e92a1282a4ab62b131e260d1f9089524e8fc84f62730545d371673babc3e9422ec4eac4b24bd7a4aa1e462c495242ad0874868a484d2a18ac942d44896b2d89857cb457a44b59184696a30d062af5))
(br 139
(k 7 12 0x3dd6f5335424632808a5c7e429f16a232bb6a889a369d9b45f5884ac849d23e7bad47ba445f0d644dee8f8a9c65766d5b8bb4845dc6d3f3106b0da4aaed62089968ef134dc1fa891ac9b2bc7d5e465012024f5390f3315889cbf55a5710a9ca1246458ce5fb1f12180a32bb4fc8c52d3e262a30594f92ab14864b15)
(br 94
(br 169
(k 7 10 0x939a5462d49d829157b8f737851cc5152ba3c246328091f90820e3f4b0f18fcf42d6332f16a4ac866226289243192b44abd62ab71768f8ee4664e464f58a91f2321e485569eb27988274833112319404f536848c64246724165a1e46d8acc50120247cc5aec85129f)
(k 7 11 0x12d3f489a1642e4e1471f1573bc4de331055e029f9687d1a480a1c8292708762a0b5780a7de3230ad10ea3284d21ea8f226b78590b28e9bc4c43c8d3f150a11f5010894d95c3ecbd0e47d011f42ba3e97d351515a2b8778588b1f65f315b87d4048f98b4d0fa4e92244d0b4bd272f8c536cc4449431523280c8d3f21))
(br 79
(k 7 10 0x4147d24f0118a808c58d9478985595a6749c829053dade3f4d0ad316ae8c9673153d80c8c929191163fab5428fc5444e8e91a0a0fb1f1aa4ad343ea65055b83c93a7d1e24593a3ca644e8f3055684899ca3a1c789dc0c69d1e4fb2755848e964126d4709d3e8209f4da1f4c52fd5c8cc9d7731)
(k 6 9 0x24a899dd5611b31227675da1c44d1fa691f8a87f10e4f24e6312718cf75324e7798adc22aa1254b52624c52a3eaed0e44d01036c652a27497a65124dc3cd6c7d568f70fabb89cc56e8b)))))))
(br 88
(br 140
(br 89
(k 7 10 0xaf3726e17a91336ae7709cd5e471708327cda274cd106a59093b0ad9dc5dfa2543b9950d2649dc5d22b714a4ed462ae15e8ea34f8551b485808991fa0c27190a94909fa9ea557624b4720357177352730d28e17eaf1721a9aa26f748a1c20cad849e24e832ce4f148856cedfa11642ab41ce760d62f8cb3943a454ac7)
(br 99
(br 82
(k 7 10 0x12f15b9ca8f1b0914e65e4868f0b1229cc8c0da95126714f88522d5b0511f9ca4717146204594492a24b2127295488a32127e94790a2a436b68b56cec4e6461ac714948b9787b22c86a4e7651c6b2969da4e4ef3)
(k 7 11 0x9ca424ede247d3b7edb4556770918a4e6aa911222450924e246727e9644f922c52122464f0dad844922a31ee3f2309cc26ab151aa425514c834a767221462a42ad15a4e9534150d42844a0d6b393c843c8c9dc841164f9a45f5e8ad9dd4dfb31))
(br 79
(br 45
(k 7 13 0xf1335090c54899b211390f13ba9e8fcd6ae3566e4e5379389cd4d578bc8c31642244854492d424fd21290a367ed74909fabb0954c9ab273692d177213f46ace5272fcc450a62236a19a91f12b3190a1b15085d1cb28291f7990526ef3869213f4f354c9c957b891f2ed39a9c8e2ea5)
(k 7 11 0x18b534c48acd44c65a84c5c84c344d4a59898a4561aa313545d8a4261a91212488cd2464220a7927490bf44a98a911093f547a5a4e25490b55766d98845c24849e2a32263c89d1aa6d5dc842ee424e62efd12a45d8a919182baae5a68e9396451d272cc1443a4693bcc368f321e4293c3489977a59374e6a652cbb49d3991c5d4b79))
(br 139
(k 6 10 0x4195e3cd3b2850e8115f77176849610db57908772541e491448be879c9218984488b368be872dde7310570aebb4d8484de811dd5e2ae6b0909fb7fab9311fa6ba7aed0f23)
(k 7 10 0x2ed0ef71765796f5318a918f324662772b614a8791879a1d420994abcc4aaec2557656afc55e769ba264eeb6b798a2c24531203233b85097d162a6fd11709455231e63f55b315faf4579ee4dd0e455052fcb7a983492252adc9da4e919e648a1d16273572427ba733749c55de6488f38489193c8cef0d)))))
(br 128
(br 89
(k 7 11 0x11f091a1c91a2677246c74c863c7d1344cb41b4cdb08d5316ae16eabcec9da7af12ed3220a27caaf124acd44c847890a4b4f110e3c4ef214cc6cb4a4a8f92105541642b79d95719a17a554890a8710a4e88548b1e46484aac5c4e90ac78dce446d8e2dcc727317a9842ade7619a552144fb5446ee677236216773d0e64293b78ab6af09)
(br 145
(k 7 10 0x49c4e4a15a95b82a1c9387784c342725f0853c6ae4e64e7743af44d88926a9ea72571dd5e425391acb08415332136aed0f171e29ca424b5094e49cc850e425218b89ac843c66b0915310b495ea6b2d1e647c798b8653c57a4c60b39ab9490ae859776710590a6a9e8bd243059cd6e4e9f12d42822eae9ad6e4e0ee44cd456d05e2244429f48911f3cab672c7)
(br 152
(k 7 12 0x2fa4eae84a4e2725f2250f171264490949e1a770734e42feaebb0d5439e7271771390905424f344e2e8b09d2d6422161249d1321689a364948917e4e772371743af445d053c91b5d88dc250a20b210f24890a89139429214e4f25f17e48a5a2850590885356126d93a7c485398f939858b4c95393cc86a3f4b9394f2b46a8875a87942a2636c7)
(k 5 6 0x49c1229f93af44253993a36c711626b1f20b274f9352d58f21))))
(br 132
(br 134
(k 7 9 0x13b4bd271e66d10e8b8912ec63ab67618e43cbc52e6f1779a940ee912b66e272912b4bb9dacc4c53e45d2f49d762a67f28cc75693b04398e61a0cbde7150c21b57e979225d821d7e610f24890a77798bf1fc571dc4586f48b1d5b23)
(k 7 10 0x4d9124ace47e84ac5cbd2ccc79ca0c598c76284a966b731e62910b74a97a0a13f922b7598a50e63facc4c949556767b63ab4a09414e517aa8abc8c939ec89146b3296922945994a45d1256a8d27099449362f50556d4e6245d531ec6d2948bace7a9f))
(br 120
(br 146
(k 7 10 0x489164fc84c723655e0a1dd3713e488571acb259d76878184a8fb0528a9ca92ad63c8c2b4f34593e14590a642d93b48d0f4963c541f55a2ac772dc874890526ea3a1d3e26abb122b726a9f276c74c93509fb0c84b0a54298ee4aa9e5913e48a249186392323818448b27d90ab6721772328e5d8f756c4e92b3)
(k 6 8 0x9f31c3f53e2b58f230f3a4c5490a0a2dcc74c89f2428aab6924f4aa8c77eab672b327a22a990b34c9133d043a7d12c59085d95b214b45d95b2308b2cc2f66e9fb0c569313))
(br 134
(k 7 11 0x3cc2ae3a295e62953148d275d9b49194a9d13e2755a0ee6d799a45f83ec8d1513e63a955a48c5b92f49d5743a95761365f8a556cc51508d638d53bc8de67905927a56add164153e57d052b58e598b5aa6adcbd3b52d5f15b3798863a969bab62b39)
(br 137
(k 7 10 0x24abb0a550a7c52942628c51175f98ab453cb0d2c929033358b57262316d3474f8c54555a89043a953181855da59a2d29f8a866c5c508b73dd676116691a2e55d5e3a1a4a3c95575dd244592a628b7116bf988c5488b71dd5a0fe5b88b2550e3dcc422c95abc8cb35d89ba9eabc74abc8c45542454c5b4d1d3e99)
(br 143
(k 7 11 0x13ecd24492d6c57d051e491569054f90379cc48a8bf2dc56b1c1ecf29f988ad27c9159a643c8af5288a9e4a54f834c14a513e98a2a795689f0bf13ead98a2a7916e5793ea579d2418e8d598a5089a0c94a0a96ad8a94b16e63a34294ad638ad4f9e463ad66339)
(br 156
(k 7 11 0x8d9ac6393e7d0d63e98e46d054f89f20ac7ada940b33bb38599bc541224eb1e9e46ebe9b94f2f45a69e7d2768babe9bab4f213645d5a8b2544495f56b1d1a49c56c837e8aa0bead4ecee0b31236a3941ab88288d56ceece0b731e763de2f6913b2cd04669174ec169e5066eb3)
(k 7 11 0x15aa109b2b4b227d42a529e4f8bf53d7679cc481947669272a703989271e64fb36b60d70322a18eab0af172aab49393753e064159a9f2b6f3b4a2427d9a0ee63d6d271e70313e27c43a6c1ec874aafcdabb9889ba77698a84eab49f24443aed669919a49d034f92745503568872770545c7ba83150b2348f2274c236cc422e9d9950eb35d93119a8acec81cbcb1c9de749)))))))))
(br 120
(br 94
(br 89
(k 6 7 0x3dc4f93d4889156adc439224f95b13216568875d88748848cb53f1908dd1c4fd5cee5b8a3a7c4d68e24735abc2d0f01)
(k 7 10 0x1f4216124cc04a1042d8e91519194f844d376740c34a7d42c509f07956adc4d93ec78f89f2b52989831ea6c518f358c97c9390b338ee42cbb14285c050e46442d47010918ca3ead63863c7d010a19a834a458b1914280a32465014c9b53f230995252a0d3495084f9e463a655a2ec286929f292ad898952b4a31e62dd762553e31d5a9909f3484393e692fa863315))
(br 98
(k 7 11 0xbb212284918c83363292d5443aad121231920a568a3a1d2755a26429f07b5782263ef32b556424989274de4a51e26894fc0c488f647d1211979a02791e64647ec7d3e89559191021029b05f3ca35564fcc44d89b3c923230ab27e3e27e328956b1c568874653e156ad19a414ee44d0e9f4489aa1d22b3)
(br 102
(k 7 10 0x17e8924646cbf44c942bd1246d431904ca329f5089f0a156d3eaf0d68fadd1227c224a14fabe4721028f214f976a18985796e891675dc8e4b0322644e7a44d3b808d51215bc045ba8e4392582a7d12232af2028711943a7d4244c4f8895bc950116e4fc6522b3)
(br 89
(k 6 10 0x4644fa2423284ced5e63912ad08ca048d2b8af4f83f9a56e28e9f2330143a8413f2128cae10157c84a315a484fa34c4cee464bb42d1b40c51e324ee0246577211195dc4d0e49491c0451c7d8e99)
(k 7 12 0x509ec2147950afc21d32bb0bf2de629289f809318c807b98a1d3ebb1253e92aaf4c82ba7cb709f3dafd42262a496420663192462dc9f8a9e44592528e3fa3e7b4fa655b210ad16e56a264a24aaf13e1de4aad91c0c1f66245519247015784cc5491c0448663191064f8aecec999884d9e43ca8e468ac7d5ac7)))))
(br 128
(br 89
(br 102
(k 6 8 0x236b71299ec5c6293e5bc84848878ca848489f96a724269224a7aa0a9f13b47d3ab7908b70579ca7e2e89)
(k 7 11 0x89a0a9d04ec157b3918e1ab1743ad444d0e6383b842d9d574398e99628489dcb715785a1d7b2d08bad50e314d5122265aa5ace427eae42d0e8551c24315223554221d2d10f1b15e3550f3b18e5bc7d322d45a98a9123621e763146390e9dad4d530a66ba1ea910ee4f98ed51326384ed232ba169927685a250eb59c89f06a96b574ca1d7721))
(br 68
(k 7 10 0x4244f94d2855e27d6e5ac844257e5b86a93ea10a1a6abcb76688d10ed55ac5c28d5a15b095f91b21c4e63e10f3926663211618f842d0e9998afd6ac70b53354228539143212cb093485bc850525a24a9d2d642bf08f50b36a623c90921336a6b715a4853a485564c443a3d6a7716a5fb1e162124e92148c9c929ea8298489a0a851ea8492593a365248da8f4d96885d1d1b11f059cb353ebd)
(br 145
(k 7 10 0x8784c346ac5c6690962a7c62847e72792ad5a242ab5ab1c18e878583698aa334831632694faf48688b2bc878b89388762c8435642cd4f8a9b3466afc66a7c93a1d7aa124e2d49398a9f90848477578bf4fb5443ad62e49c7721d0b2428486393a7d7a42c96a7c5197ed515651b143166a26e620eeaf26c879cad58e99)
(k 7 10 0x109434c70c74c9422645da458a31451d3ea166c849095a4854227cad06d90afcc74c8771211b6129f1361332156b1d8a4e43d887938bb89a649c8878490b93c3484a728dc5c4391f42d1b4cb1d6a07a9a6729104790e8517ea1848bf212690ee63c2c50a0a9f4c9b57b31))))
(br 132
(br 134
(k 7 12 0x2ac21d06a507728a32b302ee9aad2ac933d8651c54a3dc2ee5e8759ad44f88722e9f5987b98e43d8463ab54ac504ed4d9094d7bab4f62dcc726e9da726524e8b86f6396ead52b542b9ee4797e15d0e23c569e6bf21d2623a799b56e1566d27c4fa958a25ef311e4f90e2fe9a2fc9f56a9456acd7aa1)
(br 140
(br 72
(k 6 10 0x54d131711f44b1c22ebb43acc368952b54a1b40ba4ad4d6e63a0d121ee854e4bb59af421d7a23c771769aa2e875992f4f45dcd493c84a5c5d3e0ad9dc9d8ec5)
(k 7 11 0x518815a8876aacc13f574589f2dea614a5742c5da1d02bd09f8f8712054a15c57b5436a7e464e4bb4ed66176d5246a9a7e63171aa15b3b8f8d51eead5998a2aab518a9f1aaf31eead98b1c5b9ee47cb3354c53353e27cd5798a53544396eb522e4fb147bacd772119a335660f745bccad27c4f90f3516e3353f535e8bf1ee5baec45bcc9f908f31555bd4c59c74a58cd91a7e2ea1))
(br 80
(k 5 10 0x10256a3b170bf2bd4a5596e56c0c5796eb324245d9a9f27a4f84f922a54555abd)
(k 7 11 0xaf2ccbd242cd1034856a5e857ad5664fcf431d7a4e56a1e4d54fcc463842947314fb14579053f85254b2116e4f89b1ed8f313c85998f3115e810e62fcaf31cf659c856aad0955a8892544a9133d5e91715e2947b5bc0cbd14a2d66228eaac72cd5a40c2951ebd2cc45d2796a822971751a7c5189f28eaa5549f98b1d8a91))))
(br 144
(k 6 9 0x19ab3166913cc45d2622d9a354bd798499a4a556afc529231e6418d542d0ea54a841b3456b5566af1aa45c48907535e966b722a5da4e0c2454f2a56a84d6b64d566264ab8ad1d9a9f)
(br 139
(k 6 9 0x4c54b052cf5315a88727d9b270c52d4204bed59885717f1d17e668815ab5489a8e40a7d4a21c9f59cb44dc9bc4d534ec4393f4b5293b598af21c9ea7e46fd)
(k 7 11 0x12d06d66c543de2a7e887668d527c4b56a66a1cf79aacc27e3613f1b6684face5a0d227d9b6928e2a06936947150d24fbf45d93ecda491549d3d0ae33b34f714a56afc296798a91f0f248cddfa11b3c95c1b6366766a7c52e2a7e8835a93d12641d2cf748adea6bd26ea88919699894ab5938a3354939ee43a6256ad62b0d))))))))))
(br 123
(br 143
(br 121
(k 6 10 0x14b31242c1182f13246094552860c74cd8b8a51223c63a66b0464962628ab2c59a52cc606811622c4c94894a66a544454a3c59abd)
(br 139
(br 100
(k 5 6 0x7944cfd4bc2440e624ec59d2d0353862a048eaac55b552e91)
(k 7 11 0x31425e26ad11d8ca84629aa2d459a045a96731958812ce3a1193ca94b325d5a1264d8bd3992f2b22a59c75421aa8912620d6e3554ea516eb307356a1a8c98a0b796a55aa9748c24568951122fa0439922c79894b3344a8c74195b098a863d6486882ab6630910228c9363ce499a9617ccda9c654a29c39add66b11398e9394244098e9b99a264252b12263ce44e51b1da58a533462873102a556c260ac1))
(br 91
(k 7 12 0xf114244c2498b241e28ac4d922961a294cd0c94791d558a0a5b316ac265629454d1e559ab0923af10a9cc522c981a5412f09212ad509e2056c0e9b093c52212e9164af42643e9124aac448ab61207b1cd23091399dac54ac70a104b1ccf1a9a46121cc4cc744ac86a44ada9c2513588a9c248684ad4e1289a4592122f11e24eac59ab3)
(br 85
(br 157
(k 7 9 0x324245934d2945286f95b044c5157884895b0d0de3552f2b849214e4a6a729164a543352b6084d8faad8a8f14e4913251e13954d5ac13252ebd131455e2475824882b49e33846ab4aec15289c9f4950ae89244488a530489398fe0f2f13dab612c7)
(br 175
(k 6 8 0x44c5292f0d1822b4c94baf4868a49331d32626b321233566324c1182245934d4bc0c444f115a4db063a15a48a94891d612c7)
(k 7 10 0x89254609d4a11324a8c150c7431cf27e8f1304ea50ab4828b128450b063a23c599fc97648fd569f444460ca486b2459c663a1946a9f4891faad0bd8ca1a7528612912224449913756ca5820ca4495a91122609d4a184a948c862c14285664ac244792f19958256128cace3acd)))
(k 7 11 0x25c588c125d4b0d2721928f25e12bd0b1a9ec1528a52b52e2d4c12c4bd4dc0c4891eb308f4884f12260a3d4a474a50792d519246122f5e260ab536c708ea132b6082955a64cec193098a8b152c343c52f456122d59a52cad2a32463193530a160a2b2b10946656cd091324ad84852ab42b60b2b608c92b62b3b5e860c743ac248497a5a94a21a2466309272a5588849f5250b30d60ced8e93)))))
(br 95
(br 121
(k 6 10 0x2544aac4bd063c8562a51e2cd0a158845d42bd4d91711e58b1d4b1903ccc56216281608b52624cd378cac494b054a0a54557aa107d28439a549b9892b4cca6cdd4ab114226d622853b52b06130d)
(br 91
(k 6 10 0x262b12132b078b3532109869f5628b142424a5589e295021a9756a32a522a95c254278af411699163178e86ac2423c835a92ea52323549998b3656f9)
(br 139
(k 7 11 0x31a8429456d15024e87c9bdab310bb4445153a6a98f31588c76089b11d18f473e94298a95f32509918e7ca944e8a563ac66226ccd29543191090b549a954222af92aea6c256226c536129326247652536124752b7ca95830d)
(k 7 10 0x1e27cc548ec450924260bd4788a529b095891d4a495c25823c5574ddf30d07cb54b115abd8988198ec17a9033e4bd6681bd6260c34424df030839592b3a86acad32f90849f29395af424e56a3b1d4b0b))))
(br 151
(br 122
(br 100
(k 6 10 0x11eb523225cc184895a3e2abd097568b74882549e49d17315a8bd2d4ad8a856cacbd60c344c56e262b721d4f031290e68f3d851184a9a061ce1a915b881c54848a59256a6094b48c350eb3)
(k 7 11 0x11556af4b30b316b31958408d545cc4b35684c50d52adc52b148698e29606b518e6283595aa58688cd351ebd08f3d96e4ad0eb348c2443a122b4634ad262d4908ad4ac758490936a960653c48a9c43656b522290898c850d9c8914ae12a56388723d6621288a4463ab424d5b0d0f643acd7ac1))
(br 134
(br 132
(br 149
(k 7 12 0x6f025a9d9225d7a29d6225c6f23d4af309bac62a2c5f22b4a1608a5638a52425eab52e2a64f27a6f538b5294c147a4cb72b6ae8a5a28b512260a942ccf9acac4963047c982b11414e58aa5282b3308508b348af47c86d59b24b52baadaae56d577cb067a87)
(br 155
(k 6 9 0x6092e8ca944bab418ead5ea6c32a3231d361fc9722d5a930f61928b2f52e31d8213c60a5c50a3c8cb1d4af3206304b19c88b40cb364852ad4b10c752b05e687)
(k 7 13 0x2dc2467216295284b3649e687048af4c12c6722de3a24c52add5a12f3b64915304a525de6470ca4d90e26c659d850a95e68f08f3e96e11952ce445b250e0915ecf43c57aad0bd56ade060ad25c8ca94ea4f5436379dfc5e89b638c92324daf51e11e6311ec7798c72cc58923390b348aec3198ef31422ed1659b250f5b)))
(br 82
(k 7 12 0x4d95b21176b512b49d1d5ac643cc63cec1fa62872b69b9949b2b64227423506568ca9113631d3756a562b49b989e67210a4ece45da7293c85158cac4515228a8a2aeca2cac26e9345e8b1d5abe415a8131e6249c958878b97a5f10e47863ad98e95cee72194ad17656a4ebd31e522ed39139a0cac498978bc75f2c1)
(k 6 11 0x23278939465621ed171aab716e972cd9245ca2ac4b57c89c92b7ca4c2a96ac9608538872dcbe47cc42b6069720631b064e9112b31d823e5aa3e4439e4bb58850be44ad177c98ec11177cac63a9b)))
(br 140
(br 102
(k 5 9 0x4c4a12d5268ba5447853ac58af92562568f17648a5d42bd12221d4227562b3)
(k 7 11 0x1435352af452c5c18eb50954eac53622e90a84276428b8ad116f363ac490be54b3118e3c423d3231e2eb57cc745e94e484b324248af490966a716a62895a84c55e895a9566879b8b116e09e95a84c54baf5e212262992b309b408f322b2b50953488f34ade2bd4783cc9147af45292a45d5a59ac42cd3222d6218445ac42f6729152b158f09))
(k 7 11 0x2ccc73345d95abd206525663357aa11454dcbd818cda4881a6c4551635537819662258ea590ac44a98e81bc433531474a5478ad2563fa842460695a3d7a45c21d7acd59856a56a54758ec10f15d88acac6aa433152903284f108f5292631d8a59b063af9))))
(br 71
(br 167
(br 140
(k 6 10 0x2d4424da5a89748b2462a948a96e192b795848ad45453948b2616b331c167134ae8e42450ccea62664565709798f122af50f12866a3c49395c2616bd2660f1acade262d49129616f9)
(k 7 11 0x1692ccbd85b0485be42f62a4c4b49b4b324abd8585e9670b1665ec55922dd3b2065e9032cc60af62b0b84bd45057a42cbb8484b682848f560a2abd22a8592d5bacd921922ad8ab322a62af5e2142c118ab52ec2d4de4950f0b24a62a3a1e27d24592ab25295a7a92addf313))
(br 183
(k 6 9 0x11198a4a8cbd4798849ea8785cdc928c77acec1230942dea8c90b3cc42d82f5818789823c4c164cec789930b86c9c167376487cb26763c5192d2649e2454f18cacc6093178c0c232b385be68f13)
(k 7 11 0x93a5640cb331e630b2168ab241036ac9e170909bb1e171123a998f11397ab24f91e7099581465ece58264c2e4f0d0c75b83c68e7caac7c9095e8913d5096499ab79592b0915ec9de6454a5434f9073959157aaf43d57a122875ab1e1719192958bd3e46497a7c9dc64acc214f155cae1640d111668a92b45662c913181bc4585353c5155ec64599311928ad8498bc4d55bbe68f13)))
(br 63
(br 167
(k 7 11 0x17a2dd0b59a06cd242489094550b608819671564bd41827ca84c59584388778ace165b90918af1050ab61231515788909f4ad0fa50cad82bd22a122ad45562336524951d244ad78848ab612b318a284c58ebe55713)
(k 7 10 0xf940c2a6bd88a06f51ea8e9664247ab246a9620ee9764cc41927d559261093eaac4d9ea9363b041f48ea6d56f999c342ccf9262598cd7cc7445966ad5b87740c24652a4acc19b493d5662449b18a21a77609f5f31d103448bd6087d59ab55713))
(br 55
(br 167
(br 98
(k 6 9 0x10949463c650311d464a9c255614b1979cac29656819197cc2c23ac7609f2136668f952aac3e54ac78cc5c25d9245df232429a7d64be55648455be5aa5345392b55be5e313)
(k 7 11 0xab909e2ad1e27c9832512e5b99231d82f5066c5e323e4c91f2d53c43e522ab89855c4d0b7a9ac354ab64864aadf22acad7884758ec10c75888bb1cab60be489bc64a4852b17a122ab81b244ae1281a16c17a9f4559aa78a1642df2182a54258e81885b544a4d54ab242958ec114a5a82459258aacf14a855891296a6b163c66560c752ac42958ec110b324b13e55614ab5408b163c662f31))
(k 7 10 0x2068bc943247d3549ca4a79294528f526ca59c8a579d9e66304a5a67098bc3414a98b555a21aa5424354ab8ba1b315884a521a3d346aa1b3178886d842ad12484fa62a1b4d08112eab3562e15af125e1b3164886b245e96a27ac5408c9868bb6ac5c9ea4a356623261ab716a6293112e7d2629164aadf313))
(k 7 10 0x5ec2c63bcc639e6274d5226f185a1c3e43e4d5508d562b250e354c71264398ec11aa2958ef9928c916af92f44888752a045e99258a7458b1e33170d58ba261eac923289a8450bc57a13b190c92c4e64ecad135987ca32a53d58eb7)))))))
(br 121
(br 139
(br 132
(br 134
(k 6 9 0xd529630443ac58f2f052d2b36ac4628ca50b050e9f08a92e735e915126a526c98a2a91a1d6221c528a543924a160afc3252e456664ce46af)
(k 7 11 0x295622958a9f16a50afc858a1314b1578c54faac4894a5a93126235a95621319790e910a51b50e0da9f45ac58ac71219198a2a2bf9884a9b4af64807e814393ea514e3153e8b58b546a8c7a78c52f498ac4215622c5aa66a244399a9710e21d8ec14f8cd19a970ad6aa9f23578cd2d43696a60d14c71314c93144b557f01))
(br 102
(k 6 10 0xca50a7c44abc57c7c4c4c52853ec10c526ea14f8a2a6e9f92c4427512142d55f84b912815793927227355494f2ab1623c92e2aa62a3e656088144d141e5625254229ab144b553f01)
(br 87
(k 5 10 0x3ed2d2790ac4c90816482248191ac6231f43493c6410f4517ed54b81deced518a872c64701)
(k 7 11 0x64963034848698a405aa4b5214556212180aad0d60a7c509016a8869b479087368be9d5890143582bf2428892123eb7206bf13a6aa1a9f10e9783ca32875fa9ec7589211114a502bf27d0d60a941aa58a9e0231d1997852994a113148c45191622c5aa2c58a28a65284c560c053f271fa484978092d4845f45449c5f93e63bf632a55890d4848685f4050d4f90163ac494a0286afd831d))))
(br 143
(br 79
(k 7 10 0x2c4306423162280c9c5e962608b135462bc478b054e2c4c18ea6c3f6329090d445210d52749190c9d624dc9d43582a50f1405aa21ab72432758abc44982305310b798983030b74498b057884dd432188890a24579828d14948512b70a2a255e9749e02cd)
(k 7 13 0xa506093e42a71e2af0b75899224ea7788789fa938b152a9cb72bccd90858a95153c51d86a547e9e212f11529013c59a40521222a5089809e2cd5baf4589822f4b19894a284a5668b10b11fc9c25592588b13063a9b1311b582a553858cc4a508978b356e1ed15162668cd91c0466a8af1246224da93b255f03))
(br 147
(br 99
(k 7 12 0x4154a0f2a52168aa0a7d4f95e24444a94af88ac488a2af1043916512424fa4d4a2d49f2bc4b54a57ac6224c4c50d59886d2458a9f18aaf0a562852cbd055e8915aa3e131916a5793e9094f15a5ecc65e0a4a9f09538975e90904f21e134952cbc4c6168aa1224e4253c848d23ccc60a9f60bd45391e2b4c520abd091a783ca4662b109ca6a698287948931554c543b053e15558d3d5f01)
(k 7 10 0x4044559240444b360612266d04669a4849e29e9013c60b0b5ea3c8c82454ab1336223351e33466c0448662b14e88caf425c8980b35e29f1e28088ac951919a3d501a29e2247016aa7e422434d12264bd46489ea4443ad52191c0606af))
(br 151
(br 99
(br 132
(k 7 10 0xb12945e8d5569155744a9b54b3114a122a55e96a8f1624c8a8d75222bc614494908b58d754ac50c5528bd294c227c90a9582f50b515abd10325c962334d30a72a54884893ead09724c8b358935f8651ad0ea56086a9f49526279057a449321c962568ca1c8b30a95630d)
(k 6 10 0x8aa06a515e27446a4438ad49da627952c340f73b4148ac354b191294e4538fa5687d292595fcc429e721c6533b5290d2731504392d4b217ab0446458c355ef1))
(k 7 11 0x4de12632132b1e2464f5908f112198b54f584a7c8c9e284af47892119b3126ec17ac0c27c1852ebd8482852f097880f3314d9155782ca1c234da3ca9d4b213c40f242a9425a7a6d5389527c6d43c256229c529ea84a1c48503a4a5229c9710e4ba9612810b21a5424da3a7a8a510ea184a7d830d))
(k 7 11 0x1832113eb1098c6562a5242f510e4f88ca44f116a60a1eb2304d50c143a7e42305230616288786a7d630923a464f18585299a7aaf4c719a7ac86224c4a514ab114a7ab04f186892ac4588874a582a51e2cd242f581850cac9f16a39895a854abd14ac72421ab23818a531c9f60bd42d5420c242c8d622d4b127c4fa844b98e4f90ea560c3612bf)))))
(br 129
(br 143
(br 91
(br 100
(k 5 7 0x3f44493a4bc845992e0ea30a5d5b0916649d122548d49c8998a441b51248490c555aaf)
(br 88
(k 7 11 0xc71cc66c04318e70915e89a022b6127b18e399093344a9129120c849227336863213053dcc46688957854e62892b6131509118e894f8e649d062b5053d87d13ea11229518e891aa4a98ead84a944c94a0e6896689158c569ce121ee26b3)
(k 7 12 0x27b211064f8835a88327d9b311618296aad21a2bf634ad2a294a088352cf5120959ea256a6a9412d4a6b555a91052cf52257d41959155683990648cc4ad5aa842d612578505475ea24ad8997e2cc2f435496a9d353e263554b45ed05668966c042b444c4292b3156a457a2fc27d32890bbca50544acd9af1)))
(br 79
(br 132
(k 7 12 0x589b497294649626295aaf06a9f465588b162a4456890a658a5e830acd92224b3305223148ba0ab1105abb054a13d8bacc3291256c8d5e492023c4795689ea457a2458a4f4ad245827506719256abe6e4b93d539572174d938ad25c4d92257aac5794a818ba849e9419ba2e27aa73f8c1909410b1828b162cc44f69a1630531662891aa2850aa51179eacc23c9ea14b62148118aaaa0a8933b06aecd)
(br 100
(k 7 9 0x4b4f109d25e2f21090c5d1256bf44a96219430a26263064e910ab2c4f24c52207955c95822462b4be79244c153a6c44d211fa9095d424bc44ac44be2b211218ac4e6e2c5011668ac862e28413b4590ab52e4864eaf)
(br 96
(k 7 10 0x404a3c848b917509370da3cc5e4a45c428da2b4f32563cc42acc7a4a724cc7450a4a628b18e8a9c864e40462c8626910c52866245c44e2f21a483cb1e72a50ab3c98a45d120ce2fcb757112fd7888b93733a264211798a5a93d2602cd)
(k 7 12 0x45d4726c4b66291112494a18aabc45c55e93052483ca5b4d57d174164a2bd1750a9450a6220d4a1956645d12cd24251d178997e24454cda9b246af123275883ccc4b31623a97a8ba259b0115e28f492259a3146390544ac44c89958c7414f4520b57a4b3646137052f43c9120dabf4cb3662f1))))
(br 85
(br 99
(k 6 8 0x98c8426cc598bc44155a4142f9e5362b42fa464e8eb04938652255eb10ad4c8ad48856a4562414eb09)
(k 7 12 0xb13044aab458982648c92c4609d4a1849f4588b13067a22f3d8488d898b10dac193a442858a568246168ecf52b2b4849b582a50ea324be11d2f91d92b044764ab136848ac419c5ba9b252a9b109166f106d42b063a246a13c42c966b10dac1958f112b29488929e44dc2439ace02cd13914291849e233466c8e021949b09736a2592af))
(br 139
(k 7 10 0x2c4c15291d1315ac0536bf0de970b1132469932918252d2309b84d4d621229b64a04de122a522639ac44e85f22522c931a9c15a9ea454a1431d244908c6ad4c89cc2562166d515a8118a5095a6312144936576494b296b348e02af)
(br 133
(k 6 10 0x599621326aa5d5b092941cd8a648c53054a2659a192488e7090f14cb346093d0ca48b144892aad84a94dea70536c637c254abf2124049ebc4c93a8c98292114256c241ed5af10b1a3c0532af)
(k 7 10 0xb122aa6b242b5929709b475822f51d2446297a3054a751365784c9d4faad84b1c404f104abc5aa975784db048489b6099a992128290986905265e2b1538a529e56c244a479265e24151d6082655a7584a6c2c5e280858a0b4564897162c784abcf723))))))
(br 139
(br 128
(br 95
(k 6 10 0x132d52c55e1aa998499a6b13a5e99a3e56a21c63a7d83550b72f652474cd6a92925cf9a2a84a28c12d44fb36a631e9f31)
(br 87
(k 7 10 0x48c8ea4e0892cc44be65345b389aa534d13a949aab30cd0eeb594be6274713d8483e67a2cc3b912f9948f992d16ce29b3512e35566334b57cca6274b0a15899a10e2646d35b552e1ab3d918cd12150b54359622c58a5ace5f34f)
(br 79
(k 7 12 0x48c9c98a6c2ed36285234f13d60936356127929e125354ee448c532c9d22424488da3ccc536b10c12846097a58cc4aa8bd2166250c269e871aa938555134752c2149d24696b31fa48848d553ac19a95798c4c3e5550d544a8450ace7a28aaa9dcab881a9a6ca2a2440925315564ed3e62cd)
(k 6 11 0x10e3143e52243b04b51827cb3556a70cd5998e2c458a72334b598c6c3b89a9f55516b31314daab1924c56a4c58a81156588b153b1e9e6f))))
(br 146
(br 100
(k 6 11 0x1232f0f92c5313c88760890cc53a1bd223049d0de93a465ea710a6a93a12f4ecc50e3e52123ac107955cc53649c12aa75593b3148a7c044d15f2b17e850912f948818a892468af92ce42af)
(br 96
(k 6 11 0x7caac5291d559bc1bc37a6487aa9298ecbc2c52f98a3ac71295d95abf044dc69e1233993a3a2ae2616f2f93753031c9c8718e9b53a275716f4dcdcac8911128718acd5593a0f2a763d3e629f)
(k 7 11 0xaf0cd559aa9f17e2ee5e314cd4fa642957e2626d13753a94b3169a794f4dd4e894f91513e5797ea529eb35d8c724e9f22aaf9ca22b1142899135e89b136a72429f0ab48542af629372634f08d57ce4bb1227ec7562f9)))
(br 152
(k 6 9 0x2444db24ad408c124ec94ea9c416aea3882d5c60a24ad4e884a9c82d1d562c27c94588dbc90d1e6e9f11d2b4bbaba6ebf)
(br 124
(k 6 9 0x52d3ec52ac5d8a148b54194a5254a3b553e2ba7ea7d8b37062d15022ab116acbc177212d4914a8b72bcbf50846abd8b29)
(k 7 12 0x2ac6aa944f4ad4facc1aaaf2fcaa9375293d525476aa7d4216248932245129f629274a448cbd5b110558a5225aac54f92f18ad55d853a94972cd5b0914e315299089d4a48eaad2e4bc559aa2be6f21122314ad57ca566c908e98e5e2b57e166ad26aaa9552433555a84909360ea449031111238903219bb153ec1)))))
(br 147
(br 95
(k 7 11 0xc15d888c06461072b16260aec6a97a60c06168718263901919093c448e126d0869e4c6a51014e93178b34416ae9090d0daf1274c731b054e14ab12023d6a629443d250986b057642452ac4809e2cd24248506c185a7c98ad61015a8f166cc44347358a954e53466cc420d6284a9616b7)
(br 87
(k 7 11 0x3c5012ac7a8a180b5480a1a7ab242455a4bc50c342734142d2f48bd612355114950d58a9484a922ac7b628b54867a1ed5a1424c91321112f1242c992858cf4509e264ab61a06b5aa445a92f48b25eb4d27a0913dc24f13255a24291325ea5244c86b5a99a58cf567282668b59ed3e0323)
(br 91
(k 7 11 0x42c3a95a64a9c5e95a2f4ad788f56497c488c97a8b124a7ab2448a8464962325230da68929214161ab121b095284893752d349909d31d4b0509d82899489eac918e9b8c73c4bebd0892653a20a4ca25e2cd98a7c449226a96a6685a9aa262b550c345a941216d50f6b548bd61235424512cd78844d6a66cc6028f)
(k 6 9 0x15a92843b05eb2f080a1d6a08748c241ee0a434f543b054a8f13129562295823c43d86552ac4c18682f465488c12b4f32110eb18090125a9092d82b05ea9f))))
(br 151
(br 99
(k 7 10 0x2b44498ab10b130460a6d3e26d223041e27f3da6d5b310f9488f9589e260c745b96a535aa2f4d530884af5e215a43cc51d12a438ad48c256213ebf09fa4ab49b4745e88f2454a4f90f0960c3435435a94961945ed04c22444fb1421d22b513e2aa6148af5f223c3a936479ec30a1c4d8a543af42b4bf258bd4d85297e6143a7d82f5)
(br 91
(br 122
(k 7 10 0x4841ce0a2b56b3128207b2251f4d4c56a6aa444c59a505215e96a484989314ae42cd08398ad5320e73123c30883264febd242899558db34aa9123fb5522f92624c50a09998c544cc24da1293552e4caccc213221c8d53cc56a3e4899f27d2cca6c342488739cc522c9)
(k 7 12 0x324ad17e5895b311f23e5e31d044acd31589e2cd0655886d2b59220a43ac6624a63a2c443cac58afc3987f2ed5ead84c342d44899a5aa6428f4598966b1888a72ec2c457a461a6aab61246c27a8f48af44a898a7d1223c47cc522cd08947848a84cab51424f522d57c895284434a12469a1aa917c9948eafc3553e262cd35522890bd35522ad788599bc870ca488fa8b2a27889d3c512569ed9313))
(k 7 11 0x1093e45794e354bd4bc2c14a6326c8522c8682fcc50d7a93143536c1060c944ccc5e2cd538c1425133d52e9f0f13e59a8490986889af4b522a6a99a5abe444d7a66bc444c44d0db4a9d3ec1aa8f1424cd2d4b142c5898266a9e562c45898278cc44c4f160c945885905925c4d0960c357687)))
(k 7 9 0xf93c491a16b11630d085a1d1e30443ac454e4a7ca6d3f31035523212c647090b727e4221c5b8b53155e4fc85f221651e429f60bd44454a7a99a25ca51eaf954d6e3e4c12c44d911668c17a8c117aa6c36129f91866c9427df260bd616bf)))))
(br 99
(br 122
(k 7 11 0x9fb3c9c5e931276c50c598a32bdae8872f6572f17a44c045a97e212c52d4bd057a1d6a27ca35ea465ef90a088996d9d3e12b529d5010871e45be62699c87584a7e0a51c9321c21e9284a7d7e13e43afe6e14e911461eca356af417a829ee4e2fc3da3d0e9f0912b6763e496d24ea5e92b4260a25b493e52b21a3e9494ad1e3166f3943a965ec1)
(br 132
(br 143
(br 57
(k 6 9 0x101122c525482962808574bd8a25f314acac23d1d40532294992556231523190752465e2dc914064258a244b8af978992b85998244ac521133055588caaa5360a992456ead)
(k 7 12 0x3144c9394c5e2bd12ead0615bac49694578b043a92f4c4c22b482a5ac14b87928c51b04b19ca9418a8c95a4b4b897cc5e225e5bd767219495224ad46498a326da6a445e867589824ac8962897569192b46723a569ed4a232aa984f10f1556627f15556a327b48cec628992257a25d5a1ed62608892b522112c50bf3d8d6ad1224f90556cc54b271194c96a13e80a25622444fa258a2dc9f1224c9ed5aaf))
(k 6 10 0x5698aaf2fc8f13e3c55e18a9f588a55357f3705a9cc30a95325888f2c4c54f8a325d634ecaf13273568b527295a949db146297a8f48cbc5797e1626295a9f2b6af2fe4f01))
(br 87
(k 7 10 0x22456c440754fa258a414b32249956bc45242464e9cc8562115aa89f3eac44e512c57cc9478893c844f922f114a8ace4f958c341e55512aa55884cbc55a484c50a59cac42cd8af1488b1162f18ec64089a6ab7458f8486b647c9296b5558a264f01)
(br 82
(k 7 12 0x4ee332f2fc90c7c22a93cbe42272871054f93b15a4fc1448a1e5f218693924e27d8b218f90545c5f91597a1d1d091438f62b52b3797e8fcee32b125e5fa1a2fe321628ba7d2f2fe62f92565f9214e449d3f2b629314845064e49e4349243395689c9952b1f2bf23e5f893a153ead929172929ccbc4893956ced1d0ada492f9cc9e1ac1)
(k 6 10 0x2c65656cc4225315885590e1ed3e892b583252aa91ad2909319c897ce58216ead78c342b4895890e3052b0875897a894f8992f51f010c14f86095a8ca8c3c5323c478ab6728cac63f1d)))))
(br 139
(br 87
(br 124
(k 6 10 0x9128490b1448b541428714345398914dc556728ad3d56b119a2aca7b56431928b0d14f9c94f668629ab3b1aa62d3e43010c54f6122aea7aac5db564313)
(k 7 11 0xa5454356d3131054fc7c8a90d48566c91aa408ab4b8ad2869a06b64d3c64cdcd5598aaa54a12b44e52a23b3d142b0d54ad40a944c881649aab38fc244884ed02a5588cd11fabc74598a540c4d4233497142a51926aace42554a125c4e4ab162d54a91f1aa58d54a140a949ea72648b510e52a466e254ad484c96aace131909f66899284c5334669054853d64da52e0a3648b515d3243ced6701))
(br 95
(k 7 11 0x3e4409ab0904f977315892725e027c89f6084bcdc80b56128713e434938ad90a05822d4b113a6ac863212e9b856b06c2811063792e4392ad58490d21b150876aa1abb10d609aa977ca941429f262d58488160931243197c8bd2047cb5602cd)
(br 79
(br 102
(k 6 10 0x4c4c52848924250a4a4e58a0f2a10c540a2662c109e98a98cde270924298be426255d3e4aa293129f391f244ccc113253166327aa859ce43c8cac11274ea368982c042c53a2c4912855719)
(br 82
(k 6 9 0x10921a3f50962be44242061319a790d275094389d212851424ea1abb89a4eb1040c155a2058a21d1b50843834c164f393e61ac1)
(br 72
(k 7 13 0x465090fa4a91229b274e496c94852fcc48c86719612b310d89be48ca4e466620ceab849f2bd24a8688da134f17642c4c92c9e621fb137cb2480a3224e8143662c523e47d4298855cf4658084c51250c9e4a49e1a27284cb58ac1)
(k 7 9 0x5f0bf5105f4ecb4fd1fb01484f90892d29780858da64e12f37266a788518a97abaae27091213f6023f5f23f52162896a43312cc7ebe56224f014849985313a8993cc58222501284989127c8ab4dd1b59ac4989f2c51424dd8a80b061287))))
(br 91
(k 7 8 0x25c559316aa5446562648b166acc58891648c9263015e880b35f25f242122b35887312ad584849e629116709648cd44df32f0cd988cd529093252e19b0142439cc57a3f5210de25daa2c55739c25671f)
(k 7 11 0x405193e44d52e2967266c851b09180c9c425560daf96a9193f49cc2502294cd3f480c254513984b56ae3e509103018d9bc7ca422545da06124ba3623309ab864c364f2f0cd80866c6642294c114a60a043552a4649ea9b5540d5e131f)))))
(br 143
(br 79
(br 87
(k 5 8 0x12d8c92780923112c931444a32cd78cd464a72415e30d08923299ad85ba4eb11124cb369b21)
(k 7 11 0xfd3c44b9e3210853c49749e5690898bc4b75ec244c56e49d561669562927264898be93aad624e44f52531683276084c4f32744d7a9110924284b060a3f521424c15ea9478a0284a324244e4fda7bc44c501a2860a627978c9e5646d274e519127988b3142bfaca728cbc66a464bd11958902274f144c1460aac274f1449824ba6642cd))
(br 89
(k 7 12 0x284a512237b241fa78a42ad22592971122928cb554244d92424f119256c85325715e8499a4694a212909e2af6484b8e7093c5214c8224958488d2259ab10556af4984a4278a643f5213c55ec937889a44a52929094a4883a93c5739c2490a128cb3556a71fa9083c64313489114849c8734e642b1529390de47a143252a9714258a945e962730ab23cf14a962918484694a4eac422602789218ca459ab7)
(k 7 11 0x93a94256c94652248458ce54aa70f1326a6af1e214e2ad4d5ba44c913e4214b213c455ea6123556a87524de214a7349d570914a66afc9394a668a52ac98b5612b795a544ae123f51912f21257095290913b0112ef166891424cd2026484a99b5348cc448a94908ab20a738489966893c4424e831cd1f0952cad6ebd)))
(br 147
(br 79
(br 134
(k 6 10 0x17b214042457af11e226e7922af1439561950145443c8459d6fa695ef1a4832a0aa59cac4828595250ec1122828770ad91c155ec9)
(k 7 9 0x4050921282b24295314eac48493a7899a3c54560afc7aa4a4dc66bd61278878d5c58d6e023c4cd19a27451a3deac15fcd4668f5648cd809e220248a3cf18487aa743d53a66c050916fa4a02f15faf4808324fb251052fd633120b014e82c5132540556314a6a7a62ac482a6a62c05e321))
(k 7 10 0xaf2fd25192356123c57f2b19213e5e2c4f13242ac97649dd5e294873c4438873bac42969243b057f0d192405e23244f9784cc4c488917ab244e8895a91348c0448bc42d498b24917aa030947856a56588f52b52b4cc450921af11ea66c057ebd))
(br 151
(br 91
(k 7 11 0x464589e23d5930d192908d584cac509222452b4a84356266891285ab2b438cd13c9bcad32f90c98aa42849e21322950950aec849eac9278c92c31148428b6355d1f0995af4335091195799b2115e12af166be53221ab11ea57b260a1e2cd424f521278c4d7a9f0da90864c56262648ab25ea264a12c458b547a8e6c98487f484908733549d95ac59a3d50d1eb2d42452c8522b3)
(k 7 10 0x2f4909e30d33456bd421c4ba94cd7c85ed14cd78886a5ccd9083550e950594392ebd84cac25e421827cc545e9623e4a49f2bd3ebc62644c9b9e25e9828784886b05ea26260a74609f23e65a84cdc2244852ea18cbc59a9f))
(k 7 12 0x4248994a454f11e242c250e07ecd542929ea876091910f091e33566a7c608c178c348a99a3f427deb15132cd8882852e9f15a25d3e7d335e2464f51133e94aad4ae12bd22a928af334969de8e22aa5424cd95878a1c78a121fb133d5094baf421a87529eac1131465e27eb353ef9))))))))))
(br 122
(br 96
(br 123
(br 89
(br 137
(k 6 7 0x1f42ad2b4d647091234f8a92756e27d1d2af415593508955d05ff21149928bb909492649f919254744fa3f2155a1b11)
(br 149
(k 6 9 0x14e4793d31c64c365e23d0d31e168708f8288297ea642447c3d4141439d4cce9f2124be0a23e162743269a7d29aa98689d6394108325c3ea6b713e4550fa48204ce9f1cc8753a4aab)
(k 7 9 0x27e4c6a6b7064c34c75b91153c4cc7cf72f0ff9289cbfe3e5ac3dd2e5f0313210f7f8b72ae9f398e8994351153e5e51c52d0fa4cbc2f4992ae934f92c2c9088123c26e1eab1925497effa489f13e8f8e647aac8753847af44da7c87043a649f9cbfc09fa4bfcc61374947aae4b23)))
(br 95
(k 7 12 0x10f2b4d533c67c244ed260f713679dc24d021b44dd5c16f139dc863a08352926136ff127214c9b5770321a436229087b2230b3fd3221b11277215baa424b0b5293b109526770f49b1c24337494d248467c36260ea4ca0a679643fd32a120a7fa4635626c5ad923123818811e6429924621666cf4d84290d3d91f1310a3d91f235d83c9334d11f090ea4cc46169f)
(br 83
(br 99
(k 6 10 0x23e88d2c434961b60b2b21e8f91e53c9c9931f4ae5f3b017c7382d4e569f047c9688cbe96c30c587a3e22a8493987d4e56ab13b8ea4a9792f10d618e69f9b8ab0e687d4c4f92e570b)
(br 79
(k 7 12 0x2ad371099a884a435b339216a97609932810e62795599ca93553723047c8d764d54149cb5cdc90c8c9ab25571312f4fd279aa2624a98a1303093a3e121e53f98cd66e86c2ca98c52848785a4648c50cdc87d4c87a12d54c8c54c487a62a0c369a0e7570e77f54c10672194a14c850d5e126721242646d5558aba3e4f52747d1454c3411f4598a5e426ae21e8f43433952c59cd4e0b2b)
(br 84
(k 6 10 0x24cc35093f5d847b26126d11e6a9393261aa310b24cc3a991e20b394e884cd484cadaa4bc95ce61b0f09d979261769d5b89b1234fd3abb61969285ab21)
(k 7 10 0x6acec26e769312fa5b0c8ea1eab29228282cfe730b082cbd266a887a4cd59c825cbe132b0879592f21e7644d2b23b3b43d564e482cbe16c910f6a92643cc954c9c9931d112d5559867710e5598632447d1d9c91f23c4ccbe129125f210c95592f49ad50247491aec95a3b511764ee3b691868f92b97c8424cb797886cbe570906f47eae4dd0d97b24db03))))
(br 77
(br 149
(k 7 10 0xd514148e1e6aa1c9317f3383bce51e8e91f6aaac2a49eaf46385920e1a6aa950e20a81242a921abd0a9a69495e90982b1d272f20a9b913425aa4dcab242a9132d59189926e47d8e86af44958e86c165e9f21a27cd555d2f90897c348698e5653e97c167227c296d6abb5423cd54f97a2b4a563cbe12cf)
(br 137
(k 6 8 0x43c21e8790aa4568a3c861ebd1095e8bb1fea99085599f0f15667c761a7713b55dff0311e86923848ab354a904f559aa549ec35532152c55599e429f)
(br 143
(k 7 9 0xa914a47af45e8791399da3e1a77122265094e51f0321e28d862f505978ad95ba085fa5ce5fe1094e54a7b0f25291e932ae76c721e2d4a5222869e6be4e4cd272bda095d334a98293927b054dcbdd06065049ccd6469f)
(k 7 10 0x2b421e42a912156a1ebd12319e47c450f5e93915667c761a7721a5aca521a790f2a9909351432191a7c436224744990e67cbe7611d8682acf2a988a7ca3c3c88939272798eb3e66c727231c87979154792545421d4a3cc853f03))))
(br 98
(k 7 11 0x7b42c88a169f0c79d82d8a941a7e162730355a3c2a4a331cf6505234153e1521e6724d13981a3d571f0a0a3a6a8a92649aab0e66a87326a7cee09f84d24a489f20aa99c863a94cf21a54aac2d8e69f849c51e10f42daa8733c2a663c15526aa7d072b047aae0621a559fe143216aa1c88a3d52246a08836ac24908a986c453f13)
(br 80
(br 137
(k 6 12 0xd50ee2643a95a5d957595e9594f84caac419329f6a8919ecb70ff3d976c310eab10ed517655a7d53210ee434fe2ad3e5051f0913e5d937146d5548ad2ec6aaa46a9569f9086aa7c8e9764faa61b11)
(k 7 10 0x10325e42d86a92169f2762f44362213541a1e129f85888a12bd2130d2130355a3c08f9d9ecab5483baac4455a649ad7a1412451eab81847aad3f1f21a4be620cf81a1e771aa33e5e8390819e6d479c44fa0e132b))
(k 7 10 0xc333cc710b86a7c88a121067b9d864b1c3ca7e162f49f40d568f12e4f87b24e9623cc79d828ebea9b1c27cf27724a8f55c7c2f51e20c774bc8f4989d204c713986a128f6788e9dc92a3d561cc4365e8314d2f4cf414be8f4fcac28d9e0f6bd4b8819ed0b19e5483d9e57b114787b2ac55c7c54c3488a3d3f13)))))))
(br 127
(br 95
(br 124
(k 7 11 0x49c4de1f2d26e33cbb13f4789c8487a3a2ecada6f1d0bba4c364e4ed01277131163599f379094f525372770f96d5c43e6e8693742c51e92a78a92849b9bc3e5b4d22640d1325b0b4f8c7242a4a663a2a3372a31313b52885cb5334987cbc4f976455271f4b32a92740493aecd613e63c552108727cc785cb68f25)
(br 144
(br 76
(k 7 12 0x2cc8b07b22c9ba2a6a22c9b1ecadcbe930f08b9b90322cb3a487b22e271d0d24b88726c3dc147954c042cf23358fa1ecee1374981bcc4395221d665250144d2535516bb142629164d95351c92c9d769f)
(k 7 13 0x43927030a54b90e49b1c67a2c4dde69f13e19f574bd3a27c24ea693b1c96a054a4ec4ed6e4f99f6b19f132aebb126ad0974f849bcd3b6393b3cccf40a94d209b4093b3cd8e4fa94f3490b4c74f34b87b4bd0e0d68722d6e1d4315365da1c5dc145dbcd3ea9))
(k 7 10 0x40c2071daba5e18ea51769f7988192763a944391579a7cf242c85c9c5697648de70334d2485915598bb4dc55d761366d4fc96069904ecb4d23c85dd245dc3c55d77274c9270ea2eeae79cb48294921c9b96a655224749292990aba1e6b0f59893d2496aa58f01)))
(br 89
(br 137
(k 7 10 0x1472ec92c0d1510e5252f2d05b971ab8c9b0cfc25e7e5b8bb42d23abd265b0124a5051d4d443cbe1e4944b87d5b8a91f50f2f8a88ecbd2508727e8f358dbe451ccd3b8a317757054c3cee356824d6d3474389928c4f8bb5a5357c8a3da52d4cc6d2e23f414ed6f21)
(br 128
(k 6 10 0x11f0b3ce50e9690527ecd92c3c9c9399f8c7a992d15382a3f3966c6c2de762dc21eaf2327e0774b90f5f266731bada3f21)
(br 146
(k 7 11 0x13ecd24266887b348dc168e43c66c0ece7721e43d03132bb908f94150b20a7ca431ba38bb0a3649771507f2ee1e8ac8c2a4995dc0d0bb3a1c3267621f2f859218d9314e5218fadc43882a7443aa47ca456e504f9415564144894944a8d92c7)
(k 7 11 0x1398da3a21c7f2eca990d3c46c51a433b9cc7c97863cbe2a16e6390f394c4cd4163608dda52e7d3544890ef910e5baa4224992376909f3551d8d9dd2e4e53b3558e4d90d6c96a769199a4752d43e5e0336af5b4b90f2328e5692f87cec2652e43aee4349))))
(br 77
(br 137
(k 7 12 0xb4892d5cef0308b27e6b0120654a0211654b55762d30317a8b1565e9dd2e6784c95c6726e506ae15369a3a1c774fc844f99e17a9f2b8ab27cce0bd9796492a428daec4be2a8db24a3a2c4552146e8e9f26a46e4292c0d0e2428b40d2e4844fc6ceef9)
(k 7 11 0x10331c5ea0620a518f2c963cc42a4bd40c17cce9f276c79789da4ac751ce428d0563c0427e8231d124c952296a0ce54a1dc1dd529727280b1cf3211f21f3153c88691d16ac927df315272116877cc3c33893264f24f92e2d50f43c0e5e33c9f17a458ee4382bbcd3e13d9f6b09e13de64f88112e8b6790f152f327d0ea510f206f34385490e1fccef34f82b5564393f5715256bccee55cf3679e64337))
(br 137
(br 98
(k 6 7 0x4389aa3d3ea906aaa50e2a52e2a4894fc8423a6747880a8c54aed0e4d521243034b88126a90a1c5d9478e91b9aa3d3ef9)
(k 7 11 0x92da4771b50d0a6cb5522a66b011764b89f4489f25d5212ea333cd625c4f94b4d6d2892066692e4fa64438ea4faa4ef2113e27d1b4392129a97c6d6e22c6128d2e4753540c2dd4792a6b1b153154789710e4556e6112ea3242cf35892c0c9ac6c2c945a591b9ac84eef92068089f0a94f9dc559164fa921169f54a5e42ad))
(k 7 11 0x4ec40d0f21cc30b22a819ac55a2acd10182892a02ab2731b518559e64228c5e8c954a5c908a39c93924297ada4a1e602c7359031155ea073117b010970d24ca82773cc854240d21242a96284557a81cc451ce48293e46d395ec051f1f)))))
(br 135
(br 95
(br 124
(br 64
(k 6 11 0x24ea6d1c4d89f2b68789cbc21d1621d3723136cf0fe264ae0b244ef2a4a646393655d2f2da943150d97a9d0e2d52621aa72d59f3b0adcbe7624f494c89927e9a19c2cece24c5badcbc41a3d0f0b)
(k 7 11 0x2bcbc31d267d19e18aa71325727e5e5ba0c6a893639ec5367642d572935b97a1c33d3e0ea9f5492f27cb726ecf292ab94956e5e874e8b31f444e5e2ee4e8f09f93b5413e27d1f2785937374c95450a22979530a94550e9dcdc2ed0e5296e22c9b2ed3f1347847cdca4a275708b89cbd3a2958e33c8991e5da1c31d0ea525a2b689a2e4ea125a6688b939135da65ab47))
(br 132
(k 6 10 0x12f0bba7a2625e79843a3e169f9b85da648993240a7dab350a99b8bb6ac8413ba4a964e10f4908785a7d52c71139784db3c87918bb798a91aa97a9b7314aad0ee2a50e25f4953a06770d)
(br 144
(k 7 10 0x48d3b13a2d502cf1362053ef319a1269b19e8b818f3355766919e9d88b1e69f8a89322c79a6e0633cf313ed55d9e497a4e6689b0fa4dde49da4e4dd26a622c79aed3a277039b845c0ccd10e2ce8ebb6aa6448c53ab72f4388b4356e22c9b2ed3e47cc74dca4c35e6a9)
(k 7 12 0x2644396f4926e508b31669d2768fa4aa414a593c826e6685a7d5221cf3075938c52cd0f0b14b3ba4b1c23c9d34856a3cd53c8bb4c8b72645ba749ab55662dc137534f8554c95a8f24a9d132d581893a264d90b4395382a7cb72161175720a8f4f9255ba755209b54a069f13e498a943c2d8f01))))
(br 83
(br 144
(br 35
(k 7 12 0x19ec713e6796f5313e3790f2319e33d864250f2f0b7a38b73a856d3f27828ad95309439e68b26e868a2cbd5328ea9c0d2382932454cd678819533709fad9530d79a6c6190d5b9e6bb1663e8c321cc62cc43a7d761124c9bc9b0ea3ca4c3e94248d8a875489f24c9913f5493e59a1d9b1b)
(br 178
(br 62
(k 7 12 0x63a36931398db0c335398d9099dadc10263cbd1b4993b46c8dc256e0df2b6198c409aa8d9262568fa751b5ba6491a5626e6e20654cbe1a4e4bb25f2b6a83c87aa9166bb8da1c18e79334ce5ad475b859b3636ab1522a63e2a6b6f3)
(k 7 12 0x224933544e893102c356aa45286199f2b4ecabaac27d56f346cf31f091225052653e0cb3b5b8cd558ab1950eb319a5d9520ce8107933aac3cb1e72204abab8994e4bb2a5aa56c4dcdc334961953643cae5e27c408e23ca4c406721e47154a1e36c509d14ad514a43aae8e0f2548ab36cad861fccd12643aa636a1))
(br 191
(k 7 12 0x26d0299354205f2919374365e1165dcedaa87033ce58e6a8c5354c718f0d97a4ca99aa166869ab2b2a90d82adc2044e496c7959164db3c4d976668799c8cd0c53cce68210d3cce63a265aa272c51f5f2ab26e5095b86a3ef31e626cbb122cd558b50f4a31e44d51f2f936a933526152d529e314b32868a9abe50f1b)
(k 7 12 0x14a8715648d0e79d044d86943ad495959adc142accf24d8a31cfa79049a94870fab59e67955913424c73cd17272d6a9a464ae5e79c54978379f479a1d564bd370313a4d899558a18db34264878d8a15b9e6bb))))
(br 124
(br 141
(k 6 10 0x4ae2223d552ce7204fa1543379aa1c4466e2648795cbc9793b4be1a4ec97d463a284c94bd472bec32ac3ba7e6b1303b93f37a2879534c905b548f248d56724de6acd)
(br 97
(k 5 8 0x44d231564795733e2633c678859ece51108514d565dd5d0e13a7d23d9b2b)
(k 7 13 0x5bc4c4eb34a313a4ec5bcadaa870c7355061aa9f24c6f428b71bc9326cfa3550f2f11e4382ed1f236680b645cdd0f0b26e5e2ec9d4dc9ab5627471361ab2b48c2a6575708524e168f4382aa8b67ced0b0962fcac4995567a6ca486f33d367909bad89b12e5659c9bd6e16879786787d859375b5189d8651f4714584b325372f14d4592f4da7c4db3c93909abaae2681)))
(br 134
(k 7 11 0x89a5f152363ce3a0d540ced1b5188dcdc61a761e59e33d0f2b102938f333d362051b43d6e5e18a27d2fadc6c1022ea244bd0e791a526315532b82ce44ee360d59dc9d1b51851c8d27145506469dd5c9dc6e2606310a54a1eae2366327ebf132724e6be4393d4e59f2b19e4993e379273194a33e262051b43d6e5f09)
(br 84
(k 7 11 0x4d463d34668c782c944ae7b1b20a21d0531c9dc7e7e14479a4a571120a97a922373d10e8291397d165642c43cac95a272f113409ab23066d566e30c9f89c6e6b0908d9aa3daa87d64861b1d1b3543d15ac95189da560d23a8f637550ea4391e23cfac96691f4d48f98a810939d92b43a3cc73c8c725e91a742dd3a63acc46d0ba7a3c349028d8408ea9f63b160b39)
(br 99
(k 6 11 0x3149f889864259f2b18a369e4858c98a8a789aa93732067693276cf30e72a30f264895d0448cd61253d2b0479a44798a7995cd418a9395a067305)
(br 129
(k 5 7 0x89aac82a6f3911e95aae9c885a1c30cdacd9293d44e6b01)
(br 89
(k 7 9 0x139324335124c9926d20464a722650910ebb11264a12cd3690945417e0a1f4d543ce5032b16e6493243866a26b7226994e90b21697a1d024ad2344ccd55d24237138488da1d760896aa37096684c9bc82a7c2f99aab1234ad564adaa8da1e7335)
(k 7 10 0x4451520b39142c91054f6022ec85132cd8892711b9eb36126d2124e8ab62884c4c80a1c348f261b351f49046d27059c84da2a42cbc236939cc16222371f20a43a3e1281024e8f3160b2b2371f9c9232373711b629422af2747cac49d1e97a37138487909cc9d1f05127b5c4e0335))))))))
(br 89
(br 91
(k 7 10 0x42c8290685cac8d905106cd85d3c56e724fe4231c90a374f1524fe731f5188540e0a23c9ca929d66cec8da1606147c2e562031b0d531e173fada1c4bd3a51d562b72f868552127ca43476a909434f9121a3a3ea92427cb363713)
(k 7 10 0x28d1323e85855c4d02cd08f4d8ab89d1c669052ec47aae8db36a620a9b157429575dc4e4623705236cd28a559aa8dc4e8e7711b9792b11555c4cfe35489aac89c6e8e48c266366535576125406ae406ce8f85a1c5189da8c3dcbd9256cadced0b4384d93919d230521d56c7))
(br 77
(br 99
(k 7 10 0x8f4943ea6b1b12624e765e91b2a2614449db150e67cbc5587da383caad8a0cec54999f2119e445014260a0e2a51e6431f27644586678ab27cc30c533a369333e4221c316a6ab030aa49988f49ce6a69f0404c33999926c30711e672cf828870f22126d27879338c52d438a950e9315a0f33952b3e5f2b)
(br 103
(k 6 10 0xa189be53a2132f25eabcae1a871214e4f94e895b34f9559393cd57869dc2b915909352f50d3e4455f32f898811dcf222b1309caf50d978f34fa950e27c408f27c9dcaa91350af59b37)
(br 155
(k 7 13 0x2853540d0d3143ccbc1e58626a8698515b5c4ccd22666a4297921336a6990899039795cba1dc15c674499454cee44a3d9abd16b89854cfe770fe26ac94295d9aab02162657b588f2236b99886dbc5710d8d9fe5e3e47ca431b2371340e8e8721a8490e25f0d3c8b5cd59a081b5a4e42f3)
(k 7 10 0x11b28a3e5218dc4c95a264ac3cc7c48627475599c24b053351e1fc5ea0abbab9052427911e8d9e6cd8f84868a3e63747899dc29257e028f22292d9e6659cfe46c8f5d92f1517ca431b0bb95a0690a1b570a6c36461530d97d9c99a6a92921a28a93e5218dd1e2687))))
(br 71
(br 137
(k 6 10 0xbd043d366b010bb28f1b2372f9aa1b09236a38ab3a8ab10b1b2b91b5dbe49196b9a85595d332ed477c9231172f12f46e6b4784b142f8d219c7725655c9e124d602ad206869471fc8daedf2b7)
(k 7 12 0x2ad1b18693c2d3b31461a772f31c7ca064cd1b15980a1206196a37597cc2d3e13f1b10663c2cab62a1c9d89a9f29f8d90331556cd093c2d1b0a6a7e16c7519114245490b63c060a0c34fc6c9aa06ab66c7c33a4e3b95a6384e64a80c9c7713e61b1c93852a4c54a7d8ec5828671dc3397655c9cb7668a93e5331870b2024990131e165db150f2b))
(br 98
(k 6 9 0x1371dca30cd3baac132cd55855b345da1e5610f2b1e697cdd0611b44c848d91642902f902ba2e5e8389a7c4155615b54d3b44aad4620a97aa49f28d06c7)
(br 80
(k 7 9 0x11b3cc848db3456a372b25e25e79cdc97cadaa8306726687618f99792f12f9b87ba3b55063544868eab066c849abe68f1b3bc4c27e6a9088730df212b43c34d50c37c9163cd2f3553f37418335571f06956cac869aa5d903435213e557133bb3c51849a1e560f9485ab4706d474bb908bb4851d7cc6e263e4f32132f206226857c88554b5506b7)
(k 6 9 0x4342ad053bcac5193a2b81e5565f3bc7c22cab2f8ce1524269b0d46cab3bc4c2050d097c353f3741855a065dc844fc4ceecf04ec7c7d5589db3c9587b8fa7c95b0d06c7))))))))
(br 121
(br 95
(k 7 11 0x10909b978a126e6e26e3f2124228b218f90911f808a188c866ea909b94b25c9f97d249baa6420a74093b3193f2f84c344746d2d46a94b86c865e27a9b8f85aa6d1f276294979aa4f9e537219bc0c4c65a42e6e4ed1513b86c849d95b2433b52c265ec7)
(br 83
(br 143
(k 6 10 0x7941480a0b3511b9caa48a8b38ee549ac791523ba8e730d202a08409e417d02b59cc0c4093e56451e3624e1a7720461aa4445355055955a7cf321)
(k 7 11 0x40c90a7c8d8ab21a9f90909484a0c1451a0b4f0848f254cae0a9f939151ab211170922a43636296564b2126a931435156488961a8c8dc9e5ec72123551520b27958829096acac2862222e13379091508ec04a4c46969dc9c486228a852c86121a493c24348f32182cad8e48418e21c6babcae122b7492927990cbe1a31c90aae24e9330c2f9866b63cae06cf))
(k 7 12 0x90a1acf0c333c9f9089f62b1c3246f30c93a5e49e0a9f1053499247556619dc4fd2f54956528874153ec56390935484c34638871dd3ec509f4092e2750d3b86b0f29f63ab59f2b13e4043ca0a9bc855a4dcd54354215286a8c5494b215bc7c86825e430d8f85e866a04d59592f86c24b58813c87921c9752c866e9b)))
(br 129
(br 99
(br 95
(k 4 5 0x4dcbc475273b23e21c9f9ba5f0b)
(br 143
(k 6 10 0x598cf539373942424a9b3d89b498a76199e6b2024be6233c678eb2f9c9e44f8a0a9c9b528ad1475599ea726cf3212421e4c9988ad23c9b0eaa720e1305)
(k 7 11 0x13e6784993f056284f99e46e9f0553c9ca9a4e4f91b6186b678c92dc875989b24229e730511e2ce934d9666115a478214d6c353b3e572f057e368f43853a7e420d6c320c4993ec506b5297a4f86b6188f5353b212418dabd4985a9e492a950e9b13ba9a9e5f37)))
(br 103
(k 7 11 0x19a82a3c4792f41c3442521528f948542d512e5b939484d5958908ad1e6ae77202406129ca3d571f12721b2f848b5274ab122d57c84f96ed59087725d5a25ca3a9aab62c4c3591d44d2b22d1e2565b22d3a0da89cec849059ccae1a44c8e9f24fa561f34d89c9c84a4227c8142521aba731f55a9c6a88314eb3a265b9d86d484b54fc5acbd1610f572424044fd24f9abc9d76bf)
(br 95
(k 7 11 0x14a4fa1a6a8d5908ad27d6b2720249823d0f0185848e9a9b29b0b4fcdc2466ac050e2a647d239ba6c90aed3f5714e9da168f880ced0b9badc26cad0b77cc76ae2169f212ad1617cc756a126ad476432f)
(br 91
(k 7 10 0x355072f043a432f4188347cdc1dc84a3e8e0f641d1e5f1317a90811e6d3dc6cab89c7c1bd224156a116912126d20ab547847b35134153e0d53d20c46d0d9ecac4dd0d45c4e5e0ee484da5d0b65490936a42cd01ccdb1b84a43052263352142498a82c936aae3ea713a6a89ea9e561b49ea46264c5412264c54166d5c9c9098299a42626914863eb3)
(k 7 11 0x136990de4250552927272809924146d489bd330b282a599a23d1b8289ea044ca0aa0a12909b65e93153243058d83a9327929a4cb3455d2784c161620b2520a4cb35369f0ee1dc9caa4b6404c91021ad1f093691b41642c313948a42335014253947864a02849b4a3c86360f213e993259b310f33919b092a6a3c86aeab)))))
(br 99
(br 95
(k 5 7 0x4044eb5449d0956a3aa52122f88b17ca48c57c9d453613059392d0ca38cbc8acdc29c9d0e9f)
(k 7 10 0x2449724cb74bc96a8d0526e09f80c9c80a131f8292f09f80c145190982c7c202a92569ca950f3762a3c19d1b8f8750f264a831f51911424272c351a4f4d14a64cee5e03ab0d3b8fc24558adce5014992b1e50911e3caa53e1c48123e989046d64c9e0aa71394ad6e4ed924388f8f81d5472d0a49d501518a982adc4ed4682b2480a1e7eb3))
(br 95
(k 7 12 0x13702750ea69a69228d014cc9c49c06d34d35431321e6f0904ec9d3e0a14fcde1209d4fcb491ad29bc467ea9047cbc4cb5612b30a6a7c438932dc87459522e2874fc464f0d09f97843a7c4593f378a8d527c4fcde5a274a911e4ea1a27e4a405aa24b4724abb4068a6d28c808874fad64ef9)
(br 91
(k 7 13 0x4fc97a3c13747c265f2b13f28d5249c47c257b1f13f54901454a0a8b095e854c9e1a4241b4be1b4b54793f277cc4c1933f4be4e53466a644ca130520b0d4f91b21c9911e282649f497a850d10e8f3693f277c8a1132c94144fed20877cda50536864c3547272028499282c7d52a70874151e6a820e82509927f28e2a56e365265a4e501202c941447a270927e89cb63eb3)
(k 6 10 0x13919a4060a20b014e66a4e61a9f2cca2a229caa452e724e5524e50120ac95989fb35054fc6c409053353e4155309)))))))))
(br 100
(br 89
(br 123
(k 7 12 0x47c3fe5a5065313262a09194a4436634521f5123289cb5232b063c54c21844a895b3c87a7cbe81428c75490b51811948bfe7e4769f0b19a288c730886dac87d4c63c2d232b5bce419e135293dd2d0ba787fcfc3fcd6132ff858ff31cf64dad83ea7c8496a23d0acf11ea2a529919a31cc2063a549942cc4a210b29508a15494531d290839cc34a298e4e61a7d252a948ade572f)
(br 135
(br 128
(k 6 8 0x47c23cab66cac9589ec8d2b66b5431d2a176a8c155240d3f4ad9b2524a28e872265499ab731e5a4ae7b1b)
(br 160
(k 6 9 0x334a2c4e8e9121a21dfe21c9ca9d0215b9ca4b0b63a8c23cab3392f63ab44288728cc24f4adcbd2223292a568fa459a434ff122ab89adc439468992a44d4244c958485790e53a859ad5)
(br 80
(k 6 10 0x46c5396e67a5446e7ea314f2f0cf2de5a4be2b130a78d88729daacd043a16365b88994ea96abe489a5e16e43c4c4ca9e3709)
(br 72
(k 7 10 0x4bc9593589c6c44e5e146a72544394e5bc4e3709256898ad94ecd25a9ac4e362b647a275197a4b1910e638c710ea719a53e0a48d0f2547853cbd322167711bada1c46d0ea711f9da16c75188710eab3fd0d10d51b1c63c948fa9c4ae124290d8f88f21c6763a556f39)
(k 7 9 0xea479499d86396f5b8da8c35676959258da1c0f94295b495528708754ade371327685853a270915b438a3638a353ce63615266ce44ad9a89c25aa414a30c7ada5689cbc56d474398e28d4f1b1464a91b14f2b43b56a281)))))
(br 127
(br 141
(k 7 13 0x80cf4cd1423099a5487ca3d231304c65e85356b68985f2a4cd80a064bd137ca1c4c46d246b6336028984292313819137ca5c669f28f86d28c7f2451f4a8cd12f7ca46b63e6262a47ca7ecd80adc1538ca565e25492953ada4454d3f54c060ac7)
(k 7 11 0x82ace8fc8c12ad518f25b3c2c6a96ea0a0212ea3102d506136ade93132824b62618e16e4c58f3bb3a8ccd9c8285468710a28cc2b731e4a13251a1c51a5c30843a1542b708115a5498676c797c5448aae21e5e25c1865ec756821d532f44c92b35aa4552509167c4ca0c7d6f03))
(br 129
(k 7 10 0x35459d13308a91b47f5090d44d228d24a978cd12f2f6a9012025725e362bc91538244969512948c144a9521572948b344baae3691b2ad23135bc7c8596e254911ec48adc3a92547cb79496743a365ec72ae48842522a744cb38ae103134394f299789799c4e4b54ab1d5a0a197c249f8c797a3e89a144a956cd0c72ae3e89a456ecf)
(k 7 12 0x5e9b46aa8c511aa610f9968852f4998aa12a11134251e86a369128a9c99a4e41aca39ca44b50dacd538cd0a348ce5015784ca3615d1e4e5aaaf96855d6e6acae131f16e6aa3605f8aa373b51a0a2369cc24af8f857c1428ca7254daa4cee5ec7)))))
(br 83
(br 121
(k 7 10 0x47d0f16a848b58a88fc55532b0959172f4559e4e428c95a0c563e4249ca44a1272424b5919234be2b4187c3448c86c561e415391239caa491ad4a0c563e22c82a5e12236cbe5286cad9f0321a436724356a25f1b49c93886d6e5f094b882c9c1b65f0998886a1eb5129ada760972f95c259e127a0a62950469ad521c4da56e8298cbe2ac7)
(br 123
(k 7 12 0x25c206ab27c4fc34c7989e48790b63aa4434c79d8489530d31e16a310b30d8e2a53222a810978488b2049f31d6b3156cbc94882d148a893948891b5569506d94aa6564a4ab44d1f8194d071234a136c2497849424e2b511550aa42731d2126d98a461ab725663855a5e1a4352954854c4d0f6690d14b97cac98a5723051cee1a95a5e12d5)
(br 135
(br 106
(k 6 9 0x2562768dc351339272f92565061a1762ee26917cc249197123262d44a17caa4424da2453e5489112280a3df2cd)
(k 7 13 0x21b2721b2b2069d905336571f18e5599e17c5147a1a82825522cf3e47ca3d1f10548c356e3e4c743547392568c88a9134adf28fa88c52568f11ec71221035b5191556c368212b22e270950cbc5193531c959ca2a11e9f11e55a559a40450c55532519aa8a0291816e9f31d2339335124e443cdd2b4bc54c4ccd15244e126687d43672b7139ada8df31b))
(br 129
(k 7 13 0x122809431b1155588299b0b8d849abe5f1f25ecf04bc2440a02a92361268197ad63e23f4b4144a62b2f638204c797c241ae5eb567ab454898c356a6690d09998b3498c153e22b554a40618bea1434db2946cad13978911b4ab43448c4d9e3341c4dab522aa91398d9564a5399f83bb346d12755a566212aab67a463eb7)
(k 7 12 0x36c350915286c54f920a4a95220b318686f06d47c25f24fc415230d0cd6abe55f2727227d0d09f9c96a669194e5533f8d8d584c7c568a9518a96a82329bcfd1f4b9f2a92d6363548da720db0597a5cf98493f23ca34be2ac7)))))
(br 77
(br 127
(k 7 11 0x115434214792a491339313b8914bc0c4c636263039c8d528e5a4bc548c2a38ab1c2245eb3cf98783f96b2f8a86ad2c2bd0a3c8af4895215c875acbe073721a13f1b09f8d8a192c55f21ec974546abe60713)
(br 135
(k 7 11 0x2a40cd3dcbe6ebd3e44be6f03125919e67726e40448976548915ea3e4a44d2325e89c555a26a869ec488cd8ca02892b6a38c52ac8f9bbe6369f0ad408929dd5625ebd3cc899013cab66e142f32b61acf23e454cf568cf518a928d0511595cbd1ec7)
(k 6 10 0x4344257a1424ac7d0986b3c2ea0a3c8d53cd9a5a8d53cc79a4b2348925454d546c56854b54434f6989318aab66f2f26225f3125f155684895295202796ac7d8f03)))
(br 86
(br 137
(k 6 10 0x24e87abcf721a9fadd2316e7ba8a970895b92f67ad4534773de1a818b73dca34b8bd1032f67c24518f70ae7b97d3e08927d7a8695d5e282ff46d2e17a6b434a15b93f1ef2b142a0c351f15)
(br 143
(k 7 12 0x3fd0f3dd0120628d0525e034505f40903a0a021fe7bb1c5bc0e6210b63a073123701a2ad44f85acc58e7f863a8e1e4ac6b0cf2dc9899ec72d52b4b1375792e638cf2dc67b1d072f81855c0c56d234eec2a97bce47b8f7869316386b20e063dc20c9220d8f034b897c0d9f0914623dee425423ccbd16e55c0c3fd4640e5ec7a087faf44b9070312f7bb1e6315)
(br 149
(k 7 10 0xb5217050bd8a8b581cbc27e5e404b525f0908f97c55e622a8f22a82cfd2f85b1c8283eb1e5e0978688f63c54348c797c25e6cf20a48c97c551f0f1564f99e6a8cf2dc27e8a102cf5a98f2f4188a99f5109542cc4679f450a627310231d0f54882cc56a2632f18f398a97d1ef7)
(k 6 8 0x33cff0ff3ce1a42d0f1fe456164561f6747a547fa124543f96ab72763db1e0631d1b3fc8a98f0b2368ac3d1f2f0ff4bd2e6790b4f98e22cab2133b2464e62a2d4c798c2d1ef7))))
(br 98
(k 7 13 0x40cd53cc4bdfe46c55be47ccbe1e152d57ba3c4151e678a912225d5243c8f55b55ef2b16a2aca910b3cd039c8f32f68280abcf246c23d52f38290f0913bc341c5014f92ea908da468a42d0f9ca12bd51855a8c10647ce552d57bc7c4253e212f9212bd2a54622426a38aa51e26a9b97d0af920623c9395197a15f2af206465f2ff8d848a129f2067cabc438f94f8912527ca855e7baa5ab13)
(br 137
(br 91
(k 7 11 0x67a5417cdb0307fd2d1f23f2f11f1b3690f27c2fc0ca0a8a4beb2f942c5467a063dc571accf8681b51f2f7cc245ea1a94867a543692b039694d33e124948dc25f29112f17e062074d4b94543c2fc0c36c362a2c2a6bfd1b3541465f8dc067e0da42c5451e4e9797635d15f2a9)
(k 6 8 0x33d46bd0f685abc559033e55e678a940c2162af97fc9415d525d90d17642be435c0d5e12f03043a162af97fc6c4899a5490d1230314781b348caa42147554be55ed5))
(br 143
(k 7 11 0x186852064fa444ad3e81b3428cf33561a1ac41b3606af10b43c91425154a9094561a1b4f725606b725e8da4a40e629485197c618a83e94d48ade123cca31e68da3d9abd21a3553e4b88da14d51e66ab355e355ee1fe87a074d21e7ba5280cfc8cc556ea9)
(k 7 10 0x4bc549eed521a4259ef325a8a9e64fe162532f81adc5b85eb3de610b2d0d6a925f1517acd7f8bd3e455a1c548b7237097ca2a9517a45556cd87886b55ee8f0950ae3bb348747886bcd9e355ee2132f19e4a46790f4597c0c4359ef321a9491e6abdc4389522515186f947c3d6f2b))))))))
(br 84
(br 136
(br 123
(br 137
(k 6 9 0xc523c4e91e9f2cc4dd7e35491cdd3f211762bf334dd3b8ec343d85da84cd4e8bb13e5bc761a2ed3b0b5b484cca3aed86330b478bb186ad3142dcc33da85ab3f)
(br 143
(k 6 8 0xc32729f9ec91a6c54e9a91aac1571d16a63ab58631e5e434b34fcc75bd2c23d5611ec5106c72fcf6284bf29d6f3b)
(br 155
(k 7 10 0x13f61a844865e638876193ec50c590a1a638c7878a50792d643234fa6c8698a24d8e4bd0f6189b21a63c2d3ea7045ab58648c9b21a63c2d3e21ac31218ea1e570c39098f470994098e9f3dafc4d89b5589b9190d31e76212c514a43ad44e5152ca12bd0bd39a7643b1e168f)
(k 6 9 0x9d3544f89f938b727e5f0d08f9189d4365eb310f4767618e7b26c4ea5286b0e6656d3349486c9e161293d92961ab50f11e4da7c518f64ed6e46bf))))
(br 135
(br 95
(k 7 14 0x999ec8514e9b14615cf71f0573d8a54f96e8f23e918be2461cc47a3eb59f88fced5b23eb51cd7a573d8872dd662172f48d017cd1447e8aa487123c45add7a9d0b79da16525212173f1d43988f5a95cf61cc9f13647ad4c552823e12872130b7ccdc5284dd9d1f3d9e61ec598f962a1e761ec59a1c2f8753da7e16c7)
(br 89
(k 6 8 0xa7216c714782aac42d8e25f5b14f2b6aa1c518a710a484b35b438274b35b0732ad221dd1a47c7d9ab7)
(br 83
(k 7 10 0xc510eb531c51a4246d3b1ab0b66c7c909462848f4399b1518a19b0b8f89f30cd595c8c4392f3cca147c8f10eb75aa2423ca1438b728443a3d6a28c85a764bc8146cd5ad92f46c8f35656876288f3159af9)
(k 7 12 0x79a7cf21e73f4389f66a8442d0e66b145b98e334d506aa0d0eb75093710ed51aa8299a7731d8b2b09f3c84093a9f2dcc78287731d4624266a7cb75085199a9f146c762c7c7c97a6385abe48d93d85956c54387cb159a41442d8ea327ecd8f8c709f62c145a884cf50562a1c1b58acd95a3c1dd9a4843b90f2b0933c87ca42c514ab54388f1ec15d1ef966cdd3e1272f48452a2b2b0f251c7d8e9b))))
(br 121
(k 6 9 0x4aca711e23e6e2368f04fa1e7f2b6294ec703d937219bafca29465f85fcfd9a13f50adc13737ada76bf29e431f)
(br 95
(k 6 9 0x8f47c7ccdcc7091af42da7c3588747ad44393ec79bc54a28a75a880d150e4f93a17a43c8c9f09f9b94ab54788715a8eadca697a9f8682aac53da7d8f27)
(k 7 10 0xcd19b3721a10e8f2d27b9f8c54fc4c5199a2b45793ea106b5aa3e26226a117a56a3c46e7e8a9f2a719ab397adc5e99a226b32f4b527e59a8ccd5b82cc9f8dc344e5460ea4893f1b66cfd4f1f05ecbcd649546272aca1c97cad1f6292f28d4e47c43cbd66c7)))))
(br 128
(br 121
(k 6 9 0x47a5caf29c3591e1ed8a53b1c12ea190936ff1463152b4fe0a4fe422bc5796e892429766c7c485fe1ac9b9b843cdcc79f91f4dd0926f2125242e6f3f216c73d8ff10991a433713f90c7d2ebf)
(br 141
(br 127
(k 6 8 0x284c54b91d4ed297c85ba84438994bb167f130b70ee979083cc85050f2a9d358f1f18e1dc3e56a871f2974c95b47d6eb3)
(k 7 12 0x11312b47a26b729e7c83e56ecd81a9c2de5244c5bb369a19b030a39ccfe171f2421464fe0b1f85b1c4f98a27d1e10a9f2654e28e2de9a56c4c89a3c9b3d91f16f1326c3357a44d053367e8f09f0c62bade7ea74482b49990a9e463144794e23d36cd04f90ec5a689990c4df207c91b39afadd670f))
(k 7 11 0x91c7c8f82ac9faf54d8fa8d8f0b1232ccc790844cacb3828c751c3c2431f56966ff094a771f90a0a21ef95389da3e95c3d6618e96c7c4fe268fbfc3363f0311f4488f4b51f3d90b1848947d2b59c3e9ab71217f836a8d05878f91ec4c90b479b57e166ff12b87a068f10f47d1242c9fbfc95a170f59add9b25)))
(br 144
(br 121
(k 7 11 0x16e4f92f0d13e5ba8427d8f2b16e579478a8bd3552e9f8af22ab707fa0d7a9756c7c12ebd10eb57f915294af17a978fa6c0a32361b5b87a3e21ac748daaa71252529dd9d5b9785729cbb494c78789ad6c1ed9a48cd617635c8ecf4913b8a86b286b7257f887a5e9fab61a48c26e461ec6b5ad9c91a7ea14366e20a23477515ff5b12f1ec8d8a94a9fcee3ebf)
(br 106
(br 127
(k 7 11 0x6193f5ba84a5a76978af21c9fb5b142731b4ecee31cd652c7c5b83b8f64fb0c7cadd421069f0d68762c4c47d2e0f35b0f9b5881528873ccdc43c4d8a1f2875d8a52767963a6c8995a468f646c7b3b92e1ec4094f4692a53ceb1b05746902254f73b6395f23ead9d42b50fada3f3b5b95b2068da27472261eeb70f13bab837a34526768da26512068da2661a3aed0eb3)
(br 135
(k 7 9 0x4f96f132771f10d89c8c438933e5233b84ed0ea513e63be506c5089c8c62be53e44d1f5789dc4d1f3e56ea1062cd632464a17c8c3314a191a9c12aab6388d2569da1d4e27a4969f1313b21c2cc4c5f5b12a272959dc7c4590e9da9d6eb3)
(k 6 9 0x11f1428f84ac7d66b718a4bd368f8a7a56871571f59b1c4dc95cb58a4bd3b8f8a7316464ac9b47e064eca514f3f5a61a18a4faecc3142b718aa50de314a14fc8e26f7)))
(br 91
(k 7 11 0x89879ef2b21e94a2a9fc7d132064bcf743e56455294fe3e3fd1f1ac5f0d6ad1ff2589a843e65e8f9ee46ca122b0d2768dc7e1ea715a8791f8190f274ff92afc92a568f95b47cada3f397f8ff274ab09dad94e8fce61eb3)
(br 86
(k 7 10 0x23eaf11f29e5ebf186c70bf31cf6498bf29cc761826d4f232245e98e7b29e3d9131b4fc3c5e9266189b4ad3e13ec79284daf4a70c52f6564550d4da7c3d93659b1e5ef707b26e6e277158f96622c2fc9b33947159289f25c508d71f17a2862a1175b1ae46bf0a18aa469b2ce5e04fb152f130ee4f98e2f52f1f2ce36ff)
(k 7 13 0x14e5f9670f3dc7c93e3e47b27d7e59bfc598c55391d5f89b95e62a6cb3137adafc62a9e1e26ec57b89f1ac4fa3e47d6a27d8a9b16a314ea3163a56e1e18a9b4fafc4389721d8ab37fcbc47cc52cc0a2f92cd8aa78791f09727e26c510e4bacdff1b2528689b2cd8e92886b16722cd1d46d25167397f93b18f5b16631d4f394942cd8e24cc353c6e1ea3)))))
(br 124
(br 135
(k 7 11 0xa717e5385721ca7898a74ccbc23cb34889ba562ee265ed3542b714e59843a14bd5086298e9b2cc23cb3a895162a9e5e14e2dd66916684f94e59a445e88723c17d3e8562d445e9465b9093894542a86271b05450335464da205194788da77518684ae7a4dc29d0f2b97d458a4bc42ca743a056627c872dc96a1443843c4ca761cd542d5)
(k 7 11 0x28448823dab3d24a6ac4d422cc849669110e212835ea865eb712f5389159b1c4364e115b0a0c409422f4e24ca7e5e92afc28626334b327a4dd2b97947155476372f89a856e53c13e878da5e5388dcbd8b376389f47525216b75fc0c16b154e4d52271b031ca35fc563271b08b708eb16271b166d5a89130cd8dacd22147250bb11ebd2d6271b0835d91346d6ab72365c62696b5542ff))
(br 132
(br 80
(k 6 10 0x2ce1b0f17e224b38789f23deead02c2835ac0c2b56b2b8a844e1b0f17e89a3f03a6adc13ea78f92b5b84dc86c4cf74d10d53c8cb387c6c4361e25f0d09b0d6bd91cdd7ef3)
(br 72
(k 7 11 0xf76aa0c4be6e89a3c578a78792f25a5db55ee42c296730f2b453bcc47e168784dcb5eed563d6c5b88f3dc6396f1f15e5bc4cf64b8979aa4fbdc4aa0a878d57bb1d3611eb553d345a9135788da9e1e3145eab4b0a3cd57bc8c7ba1e31c999796eb3)
(br 64
(k 7 11 0x15e5ec3c47daaf71aac7081c7c5ec4d0f578b57b87bcdc41c7c8925e7bc558ead21e4bcf76382b65e79c5436a7d6aa710b639ee25e66b561eb30b356a1e464466cf6143459d0d8c96191cdc2b94a91c3de6bf)
(k 7 9 0x4e5ee2ce1ea3166b704795b63cbd375fbcc3d885b1d2e59ab4315064791912b97c3d66d505a96f038f91f3cc5acbd7e09b23e5eb57b90342c8ca2af727681a171f6388f44cbf14640d0b63a5c7b98e21e832368f6297ea5047ad56e5f88f3ccf763c56a271))))
(br 80
(br 135
(k 7 11 0xcd8dcfc0f7132ce3679a142271b9f92f05ecde5f152cea2ad1154fd7b2519a5181ec9f47b3636798bd2fd135b897a6cf30bd479467996e6d10e2b9265e9530af374357e899ecb3a8d342bc8761821d133f5baa210e53b0d9a21c43add66d5)
(k 6 9 0x11f2fc8a8f327e86cbd7e4bccd16e6acb63f0b092a3cb0ade2a54515868798b36acb66a52ccd2cca38a38a8bb96c4e7eff12b4392b948715e844e7e8aaf64af7))
(br 72
(k 7 11 0x5196a2653f66a9e371f028e771f8db1c47e0a8688f29d8ef30f36292544d6647e4e0cdad92b1f28e9fc4c336b689ace36ff10b518a70c543ace5e13f1b2aca888db14bb9abfcb78989f23ca72dcb366c3c8597a11e7fa646391ebd5681372342d1ebd9292b0ff434c79cd6c62a1a265676116695d465e44d2b29c85a56a9acd6ef7)
(br 64
(k 7 12 0x43c51bfc99a1e63946f7056ccca35f98e0c7518c756c55fe16a63ab44d90653b142d532b37b85eafcb318e18e7b2ce1e11f152cdeeada8cbc538b327c8fa6ead638629d49f16a63ab5fe18e9b2cca715a4fd8a5994f1387c6c5798e3fd0f4d836c548953893bfd0f31ca7628c742c31d4b0f21a4ed0b63c557ef321689889aa2c525ab37f853a26c510eb38788f29cb3166ff0b397c3d8ed5)
(br 56
(k 7 9 0x11f2fc5397e63c2c8a88aaf4b531d362a65198f155fbfc3fc8f5a845afc8f5e8ff42d8e1373986bdc879ee95a2625ef72267b92f63c3c3cca35e98eff4d85ac54c711e86bdc6a8b78ac3d4e3dd0f31c8588b23dee49463cbe1ebd047a94bd63bcd7f51)
(k 6 10 0x3dcff42c7f926226c54fc6c7b8bf10eb37f8ff63a8c7f88f5f93713747a958af3216879e63dd66b710f3dcb51e6bf31d3e6196ead25631cff18e2dd2a25f5b4ac42d8e9543c3d66d5))))))))))
(br 124
(br 127
(br 106
(k 7 10 0x12110b96a42b70a157b142855e9b0b75098a668bb09d5799e5ba84206a157976c590c4c8d89913e41a865a28d2f19e50933210b790c4d3a2770f4048783bc4e42406368166acc2030b40c9d8832ee172d0546172f9a94f1433796c3d3a43c9966880d7c2b9273b146cf22618c8728f3b09780b3cf2a107b22e1e48c91c9c978093e2464fc9c4967687a274712e4589f2ccf64ed0f575da6642bf)
(br 98
(k 5 8 0x113093a0e626689b2cc204633c96abf90a64484cd40566202873344cc86271b)
(br 102
(k 5 8 0x13e879471f64299242b7044d3e80a0427cee56d0e4ba463613980c6c978556735b8da456eb3)
(br 90
(k 7 12 0x678988344c4993e11e5d2b8a1438a2a86269b0832450eb30ae818615095b51e4249d0398afd332f2964be162ee2621c87d344592f85a657eb702429943d6c5da549cc0566202992028f2522ec9114794c050eb3129133213b901438bb5ba86271b)
(k 6 10 0x1b4798aa848da442fc90a2b1350a8c236b348a72161a3a5e8da862a4bd13081a452f9ba6c15cfa80acc4f90f27e5ebf90a644053a4857e2ec5d8bba594b30c545da754244c44d2f8dacd22b7)))))
(br 135
(br 106
(k 7 11 0x90cdc3c93a8f243130a3c862625e95a3d134e8834ad1342adc2429f958a120d0989b144ca42264a1428b723c618632de42a14e890a731b31c47a36bb48895b0c8da641f63623d769166a9c254c2409214c88126412b4f5ba850a2dca52ec95cbca325490c4d3a4ac95c044f99e42d0e8166acc10eb34a82ce1285a1d4a42d3b4e8498aedcd0f3b10e4ecae9d508cd424a3a4633c879d95d97c8532bf)
(br 98
(k 7 10 0x246b3226909420a7a2a6f214ccbc28c9ba8423cbf2aa6612102bf28c959219b88124f375fa656a2cc4ca9c23e7a8728d0a1568f0815f9475384f9568f9ba659b11043cac88aa2445514dcdc2856a24ca2a64a142a9e5e14e47d444d543098981dd6a24c5da1d4e999088111e4484856b374ca7c9ba3290a9d9b1b)
(br 102
(k 7 11 0x15f2f0579f66f111472ab374fc6c48932222446369930c61888a661655890a644853937a4636b73ea9c103114cafc9792b5b853a449b83193e9ba573953c063617a2ad5f37256a7246bf88a3c4ad6e2dc5bc063621653d13a38ab5395b29c8753c97c4d6f1b48843c6c67c4502b3)
(br 94
(k 7 11 0x10d508a2a6f214ccbc26497a456642489a56426172f50adc176b7899194251e28f131224bd214ccdcc74d877122485014ca1c2465e40672b759c6c2128aa3e6e1554c9424551e908a12428a96a9913a8f43cdd3648d2f4ac12287adc6d662742bcdc8a8a2c9d159b9454ea657f11)
(br 136
(k 6 9 0x99146a704ccbe6e21d2b53a3c46e5628b2f2caacc866ea112346d469088dd6e5e21e56b31664ed1e2cc4bd234ee928f22b374c95b10985cdd42bf)
(k 7 10 0xb3087212bf11685a9d02276436b689b3d422cc5156721106a2a6ea14ccbc8690d4897e42d2b047c2e6e2ee2695d3542b7080a653e6388128c4a90a51c341568540a028f5386327c4e49f40939215228710aab0c23b9214050e99598852dc308611e50a874bca344c5d8bb4cc85431b))))))
(br 129
(br 106
(k 6 10 0x41cdd2b44c97c8542b7053d2b97c856620521242c51472de42a189b3c2aca54d92f59b1c4fa0240419d769ba5f214c84ed3780c8542bf)
(k 7 10 0x16a89913314b55994ecf16a42d3e8eafc67880a657e63c94156c52d62623cbd0852d4794866ec563c6c4890648447c26561fc5d9b480a742fa5e67a462611b309134e92546c8dc4d232f599012857e40490a5e89a4420e5e25642d072f9b893c6e26a121623a4c5072f4cafd6a22c9bc2d1b12197acc98a425fa6490a264de362272f59a459ab7))
(br 95
(k 6 10 0x16f2f08f8ac949b92f848bd3344f90e40ad64f11111849254462a4948493a669452ec9f14ba2c056b119389d3145193acd2d44e98a66893d148acdd6a9f97a645d840943458099a264a196a12d5)
(k 7 10 0x3146a9113558b131014398a66891285aaa717a5a8cd2d532226b50b24c4de4fb34bd489132751509147c240eeaf48b545352aa594511f4d89ad5420b366a44a10cd599421aaa72cd22871454195566a645a89f20e2a23e1206150c5450c249159af65eb714a4f96a18a245ab2f5388124566c7)))))
(br 128
(br 94
(br 76
(k 7 12 0x10f3cc989671b0b3438b351859c3c27d66ff8290f4e8ff19e46e1e7facd6b3916e5f99e2dc9f99f371426293628e9f2dd671b878cf2ccbf2362eca32ccbf2dea66909b28eb38da7dfe0a126d3e67cdc27cc69fc7c7fafde72105fa3e9bc0d0b5b859adca6a4627cb72568759c3e3626ecf1239bafde709)
(br 68
(k 7 13 0x21eb308787ad412b59c3e0a4153a2d221e731b5a8a6c4e121370f09f54e1e7fc6d9a8f0af31cab8f96643cff828af31c63b3caebfe4242c4ac3d1384ab44a887cae0a2851f44c4a63eb39091f4ac8f2cc8f91e59c0c9e91f0b29b138492509cbfe4287acd3a227115a885c7c1ce364e53b0f1398dbfd9ab713a5a895848c733c33c5d50cdc7fa6c31a7f1f90867a6d9af3)
(br 80
(k 6 10 0x1fe87c644fcb37f96e7990f88ad4819fe43cff8d9371fe5f893a965dbfd9f1979c847f90f478ff8d8aec3e2279b3444c898e71f818a6c7cb32462dd670f8d823e46bf0c647b3de709)
(br 89
(k 6 9 0x1138489cd554181adc5bb3c15a51d4c4fc6cee2131b4382ca3f3925689c256f0f0a3334872de4a12e6910e4ba8cb79088725c8f242ad02d9deb68fade36ff)
(k 7 10 0x139444f311e9f08f07b23e16c79ca26a318ea5a129085f23c79a16c743c425e687b3e5633c5596f4118e42e7ea0a8c4fe3294c840ee47c2d2e67c263e89ab463890cdd9e31c8f13f230ad9b98ecf8781e6cf25c9f8c86b0a34b99f1f34c85fe9b)))))
(br 102
(br 129
(k 6 9 0x2ac225870f21244a5247c8957c6c4fc898f99e0c327cdb375fbcc67894c8c47e52cf5784952128eabca542cf598b308b94b3d7ed511f5994d42c8b46c3561e46d0b8facd12b7)
(k 7 13 0x2dc5ab3c8d8c36a99e5b91b11191a3c50976d52dd3f0f2728d96e285aa285fe23ea12fde7211566a84e9568da456e08f958ada1ca78da7ccf2369089520a5995adca999e5b9562aca3aa69dade371922227e3633c4f99e4ad0f196aa8492a3627485aa69dabf1b5b91b19e438732556f2b6aa261e47c87a43252268fa1e4ee420ada3f399dc8522b7242d513e4392e4856e508d515b47e42b744c6dfeb3))
(br 90
(br 121
(k 6 11 0x10e8292acf08b5397e2fcff1fe14e8b30e6ecf1372fe7e9f5089ca7695b3d3f27e3f211238f821d33235f894cad1f67c0c23a23d3f2b67912c7)
(br 141
(k 7 9 0x9fc7c8fbfd2b12309b4cbfe429f14e898a78f89544c4ac7d6f0308f26cf607b4db0cb707fcc52a1fead90aac8744b1c8589127d4e63863a244251948a7c44c90abcee2175b43a661e112485327709990a1c42b1dfeb3)
(k 7 11 0xb72cc82b1c20a816788fb3d239085b95643a24cf63857a6495c146799cc7102a359c3c1569dc7c9b908449461dc874cc8566ff14e638816790f0ab1eecf1f4a8a7252c711f3b83ca05295392963b3e4247c4a63f2108fa5512a75bc0c6385091e4cc8ccf31c26539918892648795ace1f11)))
(br 98
(k 7 10 0x79c2484c0c15967c0dab21079b3e120ee40a26cf0d584afe062fd0f3fc116796ab3e421396aa370f21e8559a64679051ab130cf3fd136ac853e29c53a3ecf0af6a8810ee8fb559f2103dabd9f13818f329ca315e53a423cd46d527c878d58193715b2b79b3d8e0a34fc7c13982a431b4fc3c48532ff33d6691)
(br 80
(k 6 11 0x10f5984aadc94afe069d0ff4b89723e89c0d9e19f035b8ae9e72311f7f88193f3747de69724e7f9e681b3c3ce464ba757e2dd0f3fd6721)
(br 76
(k 6 10 0x67a549b21ea71094859e0ee4392f217f87711384a42a712b8490a8787acc42cf325cb38190f21eb323e1b64703848b348c137234593e59bfc439764fbcc1acb3918b367c0e42bf)
(k 7 11 0x10f206cf2dc678a344e1eb31463cb1c87a0611359c3d035b88724ea3256478ab8f93642cf3538ff59ce58e9d04bbfc4ab3d5a43d4e40c56c84878ff908a0c7e06955b8a721e1ecab8f91f5181e63f0b112f33fc81b3e9621eab3fc9bbcc1e6561e63ecf90ab58e91)))))))
(br 132
(br 80
(br 121
(k 7 11 0x13e23d7ab726e4de4214a5bcdc9184fc6d235aa9e1b0f0834365640d0d24211635cbe1ab55385a99b2b09f5ac844296b0d0c64794b25d2735840a0c8f3c88f66af66ecf1039485dc3c97a9e1a0ff2324687a7c12e3998c775e89b4fc842d69a2dc9f2967725d5a13ec542c34296420ae9b91c0e6ebf)
(br 141
(k 6 9 0x5ac0c12b47226ad818315566194d2653f0353c7c4ac4ac7c4fa9c1ed1e3fc4e0647d2b20695cdd135eadc2de1a224a5242b50f6cd4f84494b3711e3bc4c89add7a2269f226872dc66a9d670f)
(br 136
(k 6 7 0x2acb726e5999b0f28a29d569b9132269f2d5ef2112b9b97e19b378784da5d537b8ad27cbb4ae26bd)
(br 151
(br 135
(k 6 7 0x19f2b0a723e57530cf95a42294a9a274d1214cb3d7b372262cca7ad9134ad6e19f3719e5bc4c5353e67d6d5b0d)
(k 7 10 0x13756afc28abd5bcac2557a51d664dd5b4f88b26e9f2cd5a2f433d064fad48688f5eadc388b727ccf41ab656f70a744d9e47d3744d3e17a20c9f5abdccf9589ba27470fe39cac41a26912264dc9bd1d062b28323ccf95ad56e0b7958cf25cf72de3e8309f23dee20d6e0d6a50d6975fcdc5bc4d5b03))
(k 4 6 0x43d0d0bf0b55dc4e4e1229544c85ad63f03)))))
(br 72
(br 98
(br 123
(k 6 10 0x18e47c2c7b1664ad8ecf21aa310627c2b58ecf4d8c727cbd4790d132835989f53cbc9b9379098f1118e256c76789f5d8c727d4ed5)
(k 7 10 0x9f2270317a46cd510b97a36a781c7c569aa47d05137479662954f2f8583555a3554f3110553a95e6c7063a0ca744e5e47d136a853a7c9bb1d0313e0d6ad6389f35482b1d4f2b79b3c28d8e4f889a7ca79189f14ec752853a7cbd116d514e272a34da56c76788989953a7ccf1329ca2244ca78da1d670f))
(br 94
(br 89
(k 6 8 0x1132162544ac0c82a97135bc7c89b3c4f99e28d133b88d91e674390d0c29544d6f0f19e39a1a4bd2a44626f7)
(k 7 12 0x23c85cbc4788397b1d0f3dc3cd0f41b3c6792f31caf43ccf4181ed8e5b92e67cbc67bdd1f3712e579261e46b12655bde6e1ecab2dd2a31d0316f0b41c7c8592e7b83ea334d5b888a3d2f67c4c918ad639376795b44cbb246770899b92a89a7c44b1c15e6e63b3e1e26e23e4627eb667cbdee9b))
(br 106
(k 6 11 0x11333c21aa553c3c5389f2551ef71034a81de3e47a243dc34a533e2614a67c84529ef0d53adc4a9ee2ac2964297c0c2ad4a40cf6f742c14b2f9592f9bbcc4863e2ae564dd2b7991f8192b7bb3d5ac7)
(k 7 10 0x10d40cc7095a3e9544d6e8923e898f33dd0363b3c879ee224f740d8e9b11e7985bc848d9e6498955bc35121e72116e4bde70d528f308b79c84798f390c0d9ea714e6399e23686a1429e564350e23d2b39236bb87903445eeb3))))
(br 144
(k 7 12 0xa714e19ec52d56626c8dacd3e2dc53b3e56414679e4b556cbc48d7e29e89a3ebf14789a92b367b5422cb35697644d374f89b2d44f96ab308b27e6ec5978cf22c4b8c29f13ebf13ebb6abdc6a893af4bb246cd3e8a5222cf8f89f2948d9ab23045cde5e6ab3d8a15f1b08730b545a8d5529cc8daed670f0cf958cf4d94e4bcb54a46693e40d6b3711913f3197a1e26c9f9bb557ef3)
(br 129
(k 7 9 0x6d1ee5f99ec516e5f99ecd1ee4bd235f91347d9eb512d8999a5e89bbcc93a3e91b557e1eeb31e6bf5aa0427cf35f897b3caea5ef71e6bf6284193e5da9c79afd9a20cad2ec9f0b397b3cb70ad97afd6b31)
(k 7 13 0x2fccd3147b8f35fcc45a96e16ecd12e3dd1167b144c4da67ad53f2b16a354b58f92f24697c444092f88ad5ee35497a571187acc5f8ad7b859c6e1e21697afde625ebf137678a2cbd375fbce622ccbf21e3dc859769588723c7397c3d6621e7992785a3d7f4918a19ead4789799b0f3dd3625f0f3cc3c96b0b5fcdc2fe1623f532b22dea72b87a0c93a5e95c4e22bd)))))
(br 136
(br 76
(br 94
(br 133
(k 6 9 0x19ab7066ade1f2b44c9cc7c4ae5e8989f44dee8f23e27cb721e1e44deeb312e43c20ed211e7b29693275a99a4942a679478714ed242d479a4cde2abf)
(k 7 10 0x48e6ebf26e46c7b19a9b8f97e9f0bf5b89ba6cb309b9bb3c918f39b866a4f23a9afcf623c46d0eb311654d373dafc4dcf643895cdd9e9b9788fa568f27426cb3adc6c1ed061ed1e454cd4d87b5fcdd3f0f2662fe462feb68f88f33e2617e7b23eb7a988fa3c45a6cadace5e2cc93afc9b11e4ec4d3ef7))
(k 7 10 0x10f06d8799eb519e0bb4d87d2854e6d156cf87b3416acf508cf628f744d7e26cbf26e89a845397e2ecbf3cd1350b34679ee89b153f2121e7b8a2c3ca2bdd2221cf7908a48833b91b43c3c48d2f43e9241847cfd2189bdd6ab3))
(br 144
(k 7 10 0x23e9bad427ccf59b34276bf6a91f26ebf5e9e42dca7a9a369ba24454bb5a89f33c678cf5fb54898978faf4f227655c7c56cdc4f8ab56c4d120bf89d1c17a974566e89ab4bb94bdc1279bb3d164dc9b9e53e2fd29668bf16e2b33767a257af3)
(br 94
(k 7 9 0x16b27454454f2bf17ef311e33e3e454cf959692d33714a334f7535f8b54551218697b3cbf26e4bcbfaead433ebacd8cc3c9288cc3c33632714957e56c4fa32949c5258f89fa744893eb527ecd03fab653159b89109fa3d76b533626f7)
(k 6 11 0x4de1e798873ce36b50679e61e43e32cd0cd8fa2a33c8da1cd506acfe32cd879290f6cd7bacc29cb717f275a84893730cb7119a88ee59b3d5a19e794653e253135dad5ef0d))))
(br 144
(br 121
(k 6 9 0x33cc695a5467a2c456829f23e9589da831f5b92f5053e434ff0ff4bcdd9e4547325d7ebd19e4b84b9e57ed5)
(k 7 11 0x44c4ad7a5681372b67ab61b2f2a613233d1556cdc4dc5b93659d6d5b0d978b71473ba7c66a9c15b474bd3eb38d92709f6788321d66cd6ac3c4ecbd5b9320bfa5af45b97f3b5686d26d35226cd92825d3f1f26aa393f1319a5dace3619ec307527d2e4d59ebf17e6789759a744f97e21c43a0c9f59b35aaff))
(br 94
(k 7 12 0x11b3cc798cf92c3c879ee29a4bebb0f5b8a8c3c89bfe3643d2779ad41ff8187847bdc54ed30f9289f967813fe36cd21e898ff1ff135a8a32dc2dd6a51bfc51bdc868b2545370f9784aa26ff8d81369f28e8f2dcda51bfc5852b36946f712b4dc3e4a47d2f23e974ade715)
(k 7 12 0xf73fd1343c791e66d244d51378785599f0f928579570f6a829e7f0f8db342de1625267ad5257b9252b4b719b1b3561f2b12d7f8ff878ad1fe4aa26997b84f90f0f10eff8d90f10f4fc6d9a1137fcb416f2d428ab27ccf29c95a1d9b0f6aacc23e95c2d0f095b3dee43c4fadc5b8cf7bab62b2f46c5345fa94cf878bf2dc33e5ea78abcd6b0d))))))))))
(br 98
(br 137
(br 123
(br 106
(br 124
(k 7 12 0xa943cbb4ac7ecc498bc43c54a5488493d51de28914ac12a53e234812a577111474d88f26d564945f93d4dd474fc854a1b52154c0c23c33e569b55884d0511549312ed0f182789313c6af2b53a14146a92aca74390f29ccf27c45afd8622c9f0fef117e7913ec1528a919f2b10a54a7d36a1)
(br 136
(k 6 10 0x2ee931708bbc692849128b1565f91e67c0c7e9e210a9b60947244525314db0612297795250d25b0344a7c18c4daac8747878a5a8528455a24ad0da286429b4f8519ac96a3c90a6d9ea9)
(br 120
(k 6 10 0x14d8ba24bb09f2fd132b27a5d89f23e56a91524785f4fb244797e4f891d15494c62e4b607091928f8a58184d90e5f93e7b29543212d2162508d22fd128b176951820aa5b44a7e92284b49a55325)
(k 7 10 0x23e55cfd50a7c969fac924e8184d89126d3f036089b294c15082ecbe9f29d9226ca510e26c4d9ed3e67a8553211494a9494f8a927d178f8b10c998a54a93487b22455cc998a546099ea92ae2c4c1a4a7d0a4844fb0447b3e0709))))
(br 136
(br 120
(br 79
(k 7 12 0x15153484d149e9127f4841ec8f91aec294857c82fd9a4da14b219a52c645154af95088bb35194092242c8ca9284922531334d94a4897c3d92259548c31d4872ac4d8ab26e8a2ac9ba6c5d13710fa90a4a1ee6e28c9b9ed0642cab4251e27b19494f924e92a674924b174857f47)
(k 6 10 0x9727a449fc55a3c45d4a61afc52859a9448a1225cb254af4f629c849127f16640a3d56116bf61ab48c8ad4652e5397e10f232ad1ebb))
(br 134
(k 5 7 0x569121371d7cad444a444f90e3488ba7d12234a52ec67c75f2c109f23d7611eab27c47b3e3aa9)
(br 85
(k 7 12 0x2128f232448fa3059a10ec1539091f4a3b351e1494c9334ddf28522e4c4cec10679baa5474da7c8c8c116a60a6ccda4a423044da660623c26cff5f33c668fa57d374da7df247ccf27c8f54c745393e4651ebb13e2d498c2606292fd2d423cfac15997a13ec12d44bcde42ad)
(k 7 12 0x9908527d1a508bb98be43053e42cc327e3a2fd7749292276cf819095e8bb42c26d768733c91a7df28f0f92f57e438a71f25eafe163e4bd618f92cd9e0b5a6e8e8599c3e616484f9b594b2436ba39ed3e2166790b4f8fc6190b4f99c26cad3f8908cd7c9531d24254ab57e152ad6783357e4da64b5b3d3e7b408bd2a4871f25ec2c7cb3c4d8f9b587cc247ca14a985a7d1f37))))
(br 126
(br 127
(k 7 11 0x96b242c50a0ab40922509632d8b9374b57b190c9192bd0f635936a14b84b93ea11664fb2577211762822c66f194944197655d3f314284793c4f88727cbf6f0c626d3e670a3a4a7b1722e319570f74b4fafd421925dc857af9)
(br 85
(k 7 9 0x9790b0429c8f19a9f50c645d89f8f859ac50a2544da7d4211ea15ec244f9662cc8f5e8853e986c913e538cd1f51e21f3d23c40a6e761373122447b24619314393681a489b23d7a3249f13ec311ea511e8794b4fa6d42f9)
(k 6 10 0x2ccc91665ec2433e622f443a851ef911e5f829e76f919219df28117a7ca3d0e2ccbd17e4acc947be616325193e46498251e42284bd7c9943e4bd91830c248585a3d3e242bd17a47be59f37)))
(br 146
(br 120
(k 7 9 0x28cb323c52986bf1564392328219df2ab47cac4690e47aec55a2e0feab5985154ab4428c3a08852ad4d7f8a90fa54d24f915747cae464c495d2426e92ad28e2e07d1a51e16c7b5fd24294695fa868e9f)
(k 7 11 0x15b0315a19e4fab4a37faa411ecd508bb2144fb3458922908bd569474fd46285354fd1ea97fc64176ff90be43fc992ad66136ab0bba4a06ff1130d4f854c345489f81bfe42136a113e8514a4399e2853f0d11e14a4da850335aac5d88f27d7e28e9f4dbfdf2c1))
(k 7 13 0x524569764fbc45593e3fe072114942a06f907f23dfe29c8f318599528f0c63fd66bf3d8b348495be495c350e3e423a854dacc9596687256878818e9f2a721a4acb340e121454f6132b475f28f5584dd324dd491433d7cc7445e620ab23d1b2b3e498a56f1a294745e7b090a15493781c845f8a1157415493d4ad318bc353f57)))))
(br 127
(br 75
(br 126
(k 7 10 0x1794489f4c84f91303285832103da7e9240cab21655a7d12f10b327cb1578bb1769f1771750850922a333d7b192322b478a26924657a23b198ba06166af11303284bd90b242fc89578895e96d13f3d50858cf4cf28e64976852f45da863240c8913240d42bb0ab2ecbe1ecbd5fa7e6226c4da14af29e8c97e4da863af9)
(k 7 12 0x3241ad0b51c647cc0c5688caf67e7c9315252981bc41372d5989f07b4fd5e422ccf13e50a29466aa45d9213da7d422fc7d0f60d63d8fb6923a8dabc849499e9181b044c6022d251aa6324a42cd9b199a81926b26d42a92f450a7c609322f4af56ace42242788a527d82a1132bd262857c8c911260ca4f925a4f4a524652136bb2b4c998bc42245da6d82324358bea956c86071b))
(br 67
(br 126
(k 7 11 0x3243250b190897890b49098d25e233ca38caf44d8a3a486728c78942d50811ad47a893f48eaaaeac6331712a5e88c912f14f891304995d89f2ccbd64c845e93e2f45ed2c9e28c4c53ea1262bd308af28c57947471825e88314d5e9f0895797ac978840abcbd5d93d1e250a6c348fb1909f5dcc50af9)
(br 96
(k 7 12 0x529323c5129f17687a02a91f226d521770f176f15982ee2e9f0c27889b5dacc5253f80aa65a690f94f809e8f7caaca921e96acc92a024065a4b453a4a7e9e2a4869014c65a404f143e929f5f91711b4b602b325a2032d43e929f4da145f8bf17e4dc3d015482f8f91f2f129d3c890f64d4852dafc3384c9f2613f8f92a4f134a6d3ea1)
(br 106
(k 7 9 0x5049ac3df28caa414a87aa6332d0f91f264d2d5e122af5d89b10635835906a58cabc5199e33d36a154c8415ec94f84fd35318b88c936136a38bd345dcfd524653117664cb454abc64a15662bc51883579674715e42a7c57b244d91957aedf2f1)
(k 7 10 0x7cad4852a48c9f2bb04295227cb348a6632166a94fd932d1f2f11290ab9fc655224487aa42f51742952c996843d46a99089facc2ee8a99be45489b5989b7ca8de325232809e214db4abb195485a553199a82faa45893e999085d8ba28532b51124d8998caa451bc478a029895d21e80da4a32d4f18ca15f31b))))
(br 139
(k 7 10 0x324f909f42a332d13e569472113e3e49f51bc43f890b3d362ec10a61234ce9b4fb0433d462bcd627d7613e64867aa6332d14633d5d2a6d61bc9fabc8446946f14db542153e1469fa489f1474fa244fa646786728d3ec990851abccf0674d9565da7e3215e1853d4f94c9fa6620cc99da8c2ad9e27a9b4f99df2fd)
(br 51
(br 129
(k 7 12 0xbf3c8fd4493213ed533d53211314f8fd67b242b4a91369f4482fc9f6a94956c85254a54a2acbf11264a7e62f113633cab4784ccc537137474fb044f935478af44827e42d515e559475dbf67a1216a98227dfb474d89b2ed7ef9)
(k 7 10 0x264fd35444abccf10f4069a6099e1324db04cf09b6aabe42a925a8092d60937132549922a4b71f2bc182893a8fd305564ca86429f1368ca1e277197e99e494d50c99d99efd5785f99ea1055bf66eaf278789fa55a368f2fcc61e24cc5f93626d57377ed2442cbb2ad0a214be1ecbb5fd5d3ef9))
(br 43
(br 155
(k 6 9 0x1034b4f1087afcad478bf33d3626d3ec1033d5319968af0fe4d93f57908912cc48a6c41936bf152819f28f27de2d508f5788f2648c99291598af13cbd2cc9dc0d3617a7cc2c5ea6d3efd)
(k 7 11 0x245527b29446be49fa06892427c83f4f6f981a6c484f144854c84f1568f16aacc0c14d8ad44d5e42bf0899f8af27e6d18ca97c892aa51b1f2fd3c57a4d454be48f97af15986a9fa2a5e33d1f29b0c194a26068f23640444bc451aa4a4952c129297925b8be4ea2428910af90b631936c14c88caa5213c4908aabe47cbc51998bf57a9f))
(k 6 8 0x40c8c9f29f1566792d1563d99454a5a891329b4fb045987b5495e0ea9b1323c69a7b4f8b32a59ed5))))))
(br 135
(br 103
(br 141
(k 6 9 0x23f210b33f8c115a3e4a9609011f3514295d3737060a84854f8855987928cc10791a53260aa4849517ca02854da1c42501484f96689f26a8495e9da1c9b548959664fc250113695be50aa7)
(k 7 11 0x12f26efd0a959b544de5e27ca756886a6e9f0ce7ca5ea76089f0bf5096654a1c244a9509014250aa76acac7e8f949495850b05f32f9487c85e95257569832f1f2fd9b853a8c2049f4288754b061a9b0ae26a9f2ccce0f94299d4eab))
(br 79
(br 124
(k 7 10 0x10351c20646a3d5c48d5623e6efd054b0ca5509218195ed517aab854b54a8a166ea3c6c8ea1a9e858b3632136c11164dcdd0da491b3555e264c13560626c6326e990d54593626e3687508a096250c257b2f)
(k 7 9 0xbb1ab210bb4acbd97a8f191fa6a947598d591c046a94735486cbc7e9ab234488f43456c6cfd11f86a42d5529473f51b17a2153243522215632f59c24338d5a3843693230ab26e6b47809054bc486371f12f9e854d061a50643571fa4dd0d97d2612c1))
(br 83
(k 7 13 0x4cbe5251f2fd0a95db54929fa2ec04b58acc22d0da4b0612204a4b044ac9645ac5f2850851f260aa6561f2d545a865e264fd30460b544c8a16091b425aaa91166086aa37091626ac656609940cbcfd46c59916518d2d57ca16768706690b1b3f484b552a819211ab2354895a14fd0812850ad57cb0c8186d08dc2562b3428fd424cd29542166853549da46fd7c884a148ec0c8dbe582ab)
(k 6 10 0x4787ca3d76c304291954cfcb38d8b35da1c9290326ef97e850be44251947aa5aaab0bd2ce12285f29288f3e5fa2a44b5526915285152a160859c2450be42ce122edf33b6a87ea6c425128b3e586bf))))
(br 129
(br 103
(br 141
(br 83
(k 6 8 0x13d192ad9f891978c12128f2b68e6310a1f33f53c8086d849527cd1d1e5b1113e5019f91d1232b2b4c9979212ab2b2433d2b68e6b)
(k 7 11 0x2047b13250952ab1124c99a548cd296421ed22b314288a021426d3e4a984a3c3e8be28484a02404be9157901192a79ed3e1d47ca122d4f63e5092da7c8882da7e12911825485b84ab4a792956c051f270ad3d8849f2809f4a5558ad2a44495aaf18256a945e909548a956a44d697))
(k 7 12 0x7cbf49786ba59273dc44849253f5f24ee228f14e4b91e3d91792895a9c23e8ec308fa39ee22554ad3253b035a452e53cae5f2909756853ad425cf6a9889830d13e7c8f9484c1928408a29f53228e56d15694299c4c5214a68e939ec66a128f8884fa7a56a649fbe4c9225faab13bb49fa142aac4495c068a1acb3a58b320e4223c579ec15a7b3591eab938af27c4869e56aae2ed5))
(br 95
(k 6 9 0x1828b26c7c9524ca1a6a8a725de2bb0ad27e222b66e55c265772f94856ac45da7de222c27eae9b1e24faedab17137889fa3c493be5aa4ae5ec3)
(k 7 14 0x4868f1b26c16cad8d8ad4db0c24294c6e8eab1093c4485298dd1cf619280d3556015d1f478d92f27af908fa3d36d67b06b4292192a2223daaab93abc569fa949e24f499304409e2ad318992b4a799d56156fd25e31ab45d9564db555e4bc0a77ccf4892b5162cd7622210b457ccbd368102fab5164b4c15d9570972f4dbc417d161f33d5d897aae4b4db542cdaa608c110a66acc5f9e842acd5a4daad3f17)))
(br 95
(br 106
(k 6 11 0x28d32909e2b3166671f22ccaf3727e45a9c3c4f9378f6958c345c9c4a8af7c878a04959589529c60a02a1458f1484889019bbf566870af59902294a32bcde0f1aacbc57dad0f17)
(br 120
(k 7 11 0xcd4fa149899a52a841a4a91471749d3f2d1762a4439b54a19a8509236a853e4245eccd5a45cbd10a5ea7d472f04baa4810ea7b528a922d86256a922cb34394724e1ed2f5b1f251d557a4352149c4dd4a669d44cc9f96e6e5250d484a2be64e871420f64b9f47154af53f110a513f172f4d22f4f210e8bac48290e4862e9f4484397b2f45df2fd)
(k 7 12 0x3da5e48480be64f1107c9115ecbe1240454c4460be64e8f0b528aad8489f09f3696b5d4b496d35823e44f847a2c304f647a7df34517a548a9479551535995cb45993e556565145a91f557cc2622132b314288884a1c998092d06143d251160a7c52d3250be498a0255622bd1663053e5e8992f49f7ca3dfb3720210ea98889f222876081ee2260c9e430d)))
(br 87
(k 7 10 0x242485fa1e2a988cfc90911789fa41a7c80a12484fd6484f59244bf41125ed1cf64fc45e2b31f2808bd2a55a484f96a8592b6221e289107110f12fab53f271563e5e2424f91e2a37e90948497a9af1568465e2a5121549e2b30d69e8f18cbe5ab17)
(k 7 10 0x8cbc47c90959a6417ca578ab490c944263e2aeab4dd4217d31425370892faae5a0a51a61b4929b3115744cb5e2c11090cf019b87c97d5625644cb5e2fd1093c65e0d5abc24519fa43519abbc50a1576a9fb3f212555e32f1fa4dc84a62f160a7d4240509156869ab211aa7ea5ef11213c56624ec13f5114f994254a99f9098b891334f1215662af1126e78bf49791dabb053f3d22e548a54fab63ea7)))))))
(br 143
(br 133
(br 83
(br 82
(k 7 10 0xcd16266c648c84f98ead35562465332118e569aa13efd5082ad1b3ca54398933cb1d321e4b12366ac84479aa9548c244f81a662fd8289cbf48ca129cb562e0f29c99cad559494644ace424cf33179bc4a493d8484ba823c9e3491623cce50217e9363931504f14143cd625fd2445d6266ce48b93d82c253ec1)
(br 96
(k 6 9 0x18e4fd64a096a9f94631cf3391523698e3e84fa44285054f98e737e90547c24498ab59893548264e6910732a65e831399fa153ecd)
(br 89
(k 6 10 0x6a9fa3f454a3e9e214c92c4a99d8fd23d2211b3f60a4aa644c86f7eac4e709046b548f122a364abc27c27cfd42aad62cd)
(br 75
(k 6 12 0x11b4444a96231d47390b128e72255fb1d1624186a9fa812a526af0258aec74c992548a31bc3ca4d2257890aa50331ce709152cd1097e8d59081d67291868fd81890909233213ab5552c3)
(k 7 11 0x51586a933466bc4254a947c248e8a9618a96692112a2c53ecd0c745e728c992919897c35511549922c449aa4799216a9fac95782630380bf43cc84909fac913f88a42a96189fc04f123651c64a9668fd15682a3c8da226a8c77ecc6126d)))))
(br 95
(br 132
(k 7 10 0x51a642647b598931ed8f3b2564f89ba656630c9751d375ea2e294af1849763bf411ea51ed661ed8e23cc74c86194b490f641d84a2d6d7b1120620e2e6389f132b32f43db1e8e18e931bc671454ba0e572f)
(br 120
(k 6 11 0x63cbcfd1466a9fa6917a5498e15290c44d53f52e3cd1259abc7993ecd2428b8c1184262838b98ea3979310f245d13497e8bd17a5998e15d533b888499471719de6a5)
(k 7 11 0x1e4d53f42bcce1ecaf30d2f2f0d515ef31aa79ac65a15a4cbfcc712ed590c64a498630e422bcc37e99b11031cf6b15786d25d8666c049686199af380866986a31eca514a3fcc751cbe420af6391f450f72719a52c8622a91322b64227c63a4f013492109327d8f5908f25d0245c9bbcd3e27c9723c4c9ec47a4d8f4912e41a22a95289f2a59ac1)))
(br 99
(br 89
(k 6 9 0x2c44e4f61ed222c49539c243d91e2c4e6a50829ed4aaf242265460fd589dd561524ca8c849e280922952022149956922b1202234995689948c84f6ff)
(k 7 11 0x162932761ee4ea31622c5264ec6a9fa73559314ec9151c2429aa90929aa9198ac52612192a64ad3f556099225565351bfc20a53428d6d62913d88d2548955abc294ea15252a54849098cc152217b091e284c155a2d4a92bca549844a32a317a4660aa513228d7a4c498a82c182c253e8f))
(br 87
(br 89
(k 6 8 0x243194e44e4ce4153e892728c89ca8de21ec5293e6715e1291121255aaa91fa3544f92ead9084bab48f828571bc672f4244ce424912f4af471aa78c5d46c9)
(br 65
(k 7 10 0x485531e70315a799471712a5487b3b8a33cd3e0ee7b27d7b5b1aa22ed5548cd43c14aa96ac8632435212429f8890325e034d1461213c6227e93b12150952756a9dc973d81dd6266c443bc048bbc5e73f)
(br 71
(k 6 9 0x192b51933920a4a8eef112f414f654d3f4152612564cf50555aa45049164a1288a021d4774fde2bd0f3244fd78a0303)
(k 7 11 0xf328c7b1aa225e61faab3cc7ec14f63b292448912b55219ab119a87aa451a446ac86322f45899a9f24266aa62225c7b23627254ac4f77380d35231465899a3cde22c4cd2364ecf6405e73f54880c6c3c962225473915a519e6f18683f4f6b112a3c522a35e84bb54ad09f2ad12a309a25c912367e7e9ee435b))))
(br 79
(k 7 9 0x304599831d18223d52a50c947b0c4788f44882a3d4a608b119d67091e65987996289162b33bb34599824bcb3306123ccad13178a8c25d6251b054a28c78bf478bcc609e2b366c5c46e32848cd28d52167090b351d25821671b30451a3c64bf556242ad15248a3c8ca1254842cc49164a8c2c4a184992fd5e89111ec123701237192928d8835265f0914984bf43b92559897304b3268777ec8532ff)
(k 7 11 0x2f4a91672f16a7ea125291b3f55659a54246bd3b8a52f47755d66a312a284835491b21290bf57a3c49792b091aa7ea0e0612b1942456c842a6430104ca4562424399232154b5490bf4ee2f4269fb2128ccd1e2404c9969571932f8484d9099a2c499325fa6f1218d8c97eaad6697))))))
(br 121
(br 77
(br 129
(k 6 10 0xff91b24252cd91c0419294a92ff292cd91bc42c4cd2fe0229c4693e5b0811b54a5e93f377882fbc593310f7988993c50166855e6349405375f8794754ec1)
(br 139
(k 6 8 0x3347e99a549e2a51017f89f3dc4fc059ac10cd102c17b89f3fcf778cc4889e22035d2a44ce92a2bc5fe4e4f1988b12025162278a7d9b23)
(k 7 11 0x8793c3dd059198233461c159e7712d5f9ee3dd0f33d526082dc15e2414bf80a7c406721ff1928b1119f0154901325fa3dc989497fcdc4c5fe1dd9ec978af4515394f8c93051b538a2aa42a59f39304ee4e42a67311046a7e72c17b8c90cf3bcede30d1e20f14a97a677e84aa0a44501669dd9e0c1a6992fd538f1465ef2b)))
(br 149
(k 7 10 0xf75298620d110b6f14059a9f0cd3b86199a771e3274f8c320a8889127254b36032747b3c27d82548259c53b78854c047eca44f888d252f27d4af16683f4eea10713baa586bf0c112a82b3e4e142fd03cce52251552cf61888ce48ca22fd09f39a0693a72c112738bc54aa7)
(br 85
(k 7 10 0x78952608a96184c952c166a7c8684aaa67e27c9519aa116289142449014aaa69a22592af0c914aa926a8194af17f84a97af11393c57ac920aa95790322252aa59a206f111954a94cd7ba3c7e8f13054aa7)
(k 7 11 0x26f013c44055e7faa430c64abdfa2bde2bd4341fea95f9192942a5e2ff4fbdc2fca73dcc6354ee0b1324eeaf2fcf79f8324cf579dca713952bde1a146cf2fc3f562549454e4fd6493f0773db25e2af5ecec67a7e4fd7a8183cb0c4f952cd9b888a02a920288a6a9f2030393856952cf0a9619357f880aa59a9f21a46481a1b01a6abcee41452c34618c9304a514b3116254992c31dc0d4f1b))))
(br 127
(br 141
(br 128
(k 6 10 0x4b5194c42a526519364156629a389669121228e52751414a5525faeb1c4f8a91e5296389dc24608914ba644b52e6089f33c4f9869731aa4989e42a4973d987293b9470ee18d2f3b09746ca56721)
(br 100
(k 5 8 0x5189548c65311314bacc9b21226e5298c0c4956627cce2cc5f2552f21)
(k 7 13 0x1832912a38c25190af25eb62bca94a89924a2952aa94dc8415c389dc6aa5d524252960acc18329426066389709584b1d6633c7b242484549ed2a38a5c90982a310981a3c0f695496429b099908cd4949594871256128cace8e9112d2a64240d2184866cd44cc84488977e9e263a6a29642958ca7c5e98e464be4a64a20729207093892915d2a4e309465660714bd042ae83192322cce292d1e42ad)))
(br 77
(br 126
(k 7 10 0x4844fa420f2ad182448d29f78d2456a3a78ca49ba7613748af4c7a58a115b3b90c6412258cdd7a276c1639371233b598ae92f3b1652568e4fd2e43091574093b525661e2a306748c157a4a60613e892cccf17a59a5e42c9)
(br 146
(k 6 7 0x20745103648a980cb44f8c780880aa66e4b4a4d156645d0364bc4609e24c8cf18279295521e59321)
(br 106
(k 7 9 0x2332d13e54a028c9032631764bc4678a38b881a644c64717122cfb3880a8323146cf12ab33a84be8ab331e77090c9788b1369824ec5999f8154909182992a54a18f5b3043bb3c54a32649171dcc780d34f321)
(k 7 11 0xf12a4bd2cc2f55278b1c2f4b34bb242f4c712258ace120f2b113ea112ec912e59aa6421532109781b25e2ad23226264c0c51922b331e1227c3aa76c790a642c5214f82a49f50d5c485094ca529dcbe6e09f508994ee5f090f1638ad9092f4866f291090f32156909484a14fd249a15b211214fa3b4912131e9652e07292f8c70c73cc844a696126a9033a657e9f50d5e02c1))))
(br 85
(k 7 11 0x27c66c0c4dd213e8be2071d27d9a771627b89f66acc4a55a8093f4d081952c99699a525296089f45cc72cc5699303788a919a9932460932b390c94304c740e3a2f5032969d8fa61c855a52453531a5c6430697094f8b12f44493b4bc8494a4303649034786093258ab491a7c4bb2566fd)
(br 61
(br 157
(k 7 11 0x202bf232848d5305098099212ec93192109184b5442602c13bc344784864b015f8bf12ed5318788af90c94848af90b54eea917e35525488b12bca30991c6b692afd5a0d590aa46aa6267bc42a5aa7ec2506c71471fa7712a2b65e7eb1e1251c48abc489dc465aa488a956b1e42b3)
(k 7 10 0x82b04f713e598c13558ef10bf6396631daa1661d55a52532c797c2463bf42fc9714a9f82863ab683210a19098e2a4c741841b1d4631c90afd32425214c451e429918e54b3c8ca020eec90eea990d35aa2a49f132949013ab1c4caaa28e52776089f1dc4b89741c0ca4a3294b1dfb4b))
(k 6 9 0xa56aafc33daaaf2cc648c135552424fd59a3c19e833244252159c0490d35aa15264bc45499321928b331dfaa3)))))
(br 123
(br 85
(br 77
(k 6 11 0x7ecac4c62e27e461fa9f29d5c84a222cc4c95250a943354e92b04528f3318ba76672469d89d9355a2ccc78e8fd4f9ec4f8c13c48eaa64a265192a49a2f487aa6768f)
(k 7 10 0xfd1fab31323c9fa60a9ca98bd9da3c599aa354f2254a7256a9acdfa730f63f87f222509e26099d4e49c78a1254ced1ea5027d62b38884b9dcb37e8a927c4fa9c408fd4b91ab36091122284952c148c445533b47b348e851aa53e568a3212d53f5921faa13254ec3))
(br 97
(k 5 6 0x418772feb67b222445022227b28e1a22290aa5aa9b)
(br 61
(k 7 11 0x2228f2cc54a32a50a5419670913e6384658f1d11f09ad85287f84d2d6627c84982a6b1c4458e4261b4b182788bd1d613034dcbc245393c5661662658ead088a0ac13f5329f4d91140c548ea44532b31114ca6e3a0c739d6c2584a9d4e6b30fd5e8a49ab03292c7292bd268789d52a9b84c8c4e54a1dc5f89109aad47906c7848294bd97b1d373b)
(br 77
(k 7 10 0x425830d15a60bc498b54304a92f51e1328b8eb096a825612d578c8c9886aa5731296c129a52d82fd29892b0460bc484a62d533911304f1474265662650560c2431cf1828b3142c14ccc65e18e6ac2426692c12948c94b51612fd20a182998e813582999885e9343049b4984a3e469f)
(k 7 13 0xa553cac40d4e5b0335094c982529922da9c4888352a8e7612e3f566244cd122609e2a55392e571706a8d547c8c60949465097ed4c52891c24a6a2ea56a89133453906a56091d14b0e34591aa709335fa0c15387359c24305063054ea51e2cd9792e569f)))))
(br 129
(br 141
(br 103
(k 7 10 0x15a7980b0c609e24a602cd129908619e4cd27b0538c246684aa94cd788c3336020a93c99a4f60a7184a3c9c8799899a30c61a5453652cd808cd20a6696de251c284f28299a718490509966adb4b909092bd92a715e416123c5094059ab3)
(k 6 10 0x648b384abc63860b3417e62335829b53a4c52936404c91929b1294250166d1d4e404c926d5eab242808f14064e26d2f988f14850166860a9c266629b25eb384a7c42521404ee32484a3c852b54ec3))
(br 77
(br 96
(k 7 10 0x1574bc4fa5e2ac4ca7e4aa71292660a24a8ba4c338f6ab3cb1c8084cc953ebf055a9cc73c9624944ccc5295fc744bcbf50c241b5262641532f949e29306d166aeab5388122e89242a9137ab9fa90a6448537abc253ecd)
(k 7 11 0x334f109f15663c5e6219a4898f319184de1290afc52a9c4c612c797a64558f6618c39096227278c8c13ef15387963cc64a26321099638ea50c244e5498487932662f197ab40b1a2922af6493980859cbcc3909e21221e2953ac8e12d52621ecb328f310cd94a732380859a46cd13e91863a4c9f2f65f317892f25e4e6471d30d92fd))
(br 85
(k 7 11 0x7714f2b084a654a66acc33daa6098605f53c7360b3d9a294cd59830d920f2a578962ad0b166986fd0fa1e54a24d9ac153d5c618b13f55e31ca5599ec8485495ef14252a4260a3f43686d3f59e878a94fb059a8f)
(k 7 12 0x6aabc4259e51ccf4bd5e8325e5790967acc7e9aa0f1528d58499a9f0f152a1266a3e4629c11aa56387353a4c8489f609663c4cd182304d52652e24d8f095f92e5e48509063cbe12ad12618e832586394ea513e5391ecd2db04489213c54ad567894afca72b45fb541aaa180a3d872b))))
(br 141
(k 7 9 0x202a32c454c842958e4fca55592167cec4799e33d4ec316630d4e1525993960c053e16654c059ecd0c75589b4f89f18e8f13ea752854a4c48526c724233505485369f6084daef474eca72b612a53cf6a69f598336529ed4c82cad0d0891e565a2854d5c53d967a4a43566e9ed1d3baec859f09)
(br 85
(k 7 11 0xcf04692b093b884c8484c1536c7182398fd304f23350a3342548584a7266ceccea71093b94e182cd0cd3bb3c8499aa795d5c66864c8c84a255ea312a0bd57b24c12a546405112a4c122260c260a2cc88aa442539103494fb059a8f)
(br 77
(k 6 9 0x424c140451a9c3058e930c13f4829113059a8fa988299a8f91a7c4f866a0a9f2f51e1472353b0c4aeae434305219db1d46cf)
(k 7 11 0x54939444fd35566a731c9b8ee5f8a53054e22447a9452b058e9306a9dc7e9216aaccc73386a8d553acc90b1d46cf10584852a9c3061252b1d26304a513d8888f18efd3060a2c4bf416470908f10947b04a4bf6a6cd4f882a9ca50c7608c7888bf6ac24cd678444d523e4667a9d872b)))))))))
(br 128
(br 127
(br 95
(br 121
(k 6 9 0x12d304c32128eb3c1430991a7c48e12bd0cf252c19b93713e8791c343da46c70872ecab8da9b9189b6084db05e317)
(br 106
(k 6 9 0x142f931c9f26a9d9770f039a858218e302a17cd142f323abc74f32109f8ba32f109dacc856094b26c59cec1ed2a4fdad6231cb327d23247570850d32359ced3309)
(br 146
(k 6 9 0x2ed2d2524c84db05232435b54ccc6099a78a5a3e458aa44da66433b010ea14f98ec193a5a1e443aa454a66430b)
(k 7 11 0x13f1724694c3c21d422652721042accc74c84f90f0f42d532d21290909484d6214a14d8b326296a7d761624f835a1c9363d6c214a94f8932158e9b13ebb9987c98f1d12621d432125243c345194228ca17c831a1d52639ac45d3ebb08745d3e63a6e9613226d62a912d48562b321e90be67757))))
(br 89
(k 7 9 0x94c3d2110b4ccb49d87790885cb59a42c4d90f3b58d5c27f3b7885193256cee420a9859dc28e77194de5b2513714658c8c2154658cee1245c84c8c58c65e212f0b12f3b1e264abe42d50f966856c855e4142449756c857b1b)
(br 155
(k 6 9 0x1532d3c4b10f933d5233d5b2119e55b341dd5221a8bd2c4f92d284ab9e553214db0427c3ca6e4242478d2c86ad64dc855e25cf112e4851778a6d62d509fa583d9369f588679567745d9af3)
(k 7 12 0x1830548460a374712599a468d92d48582872363047c982a93c4975890d3551ba5815260cd6aef11830f46e0a0bd8d953471aa1e5298da5c1e55a33d321e4a9608ad152c182d5e42770f3276d584a1e52d058d87c94b2a59e990a96792ead152c10f150b56431720a909aa4b48283caa6433325b4b60867aa4988bd94a5b4b1825ea5b0504caa65a1f2a95ec8636c7))))
(br 135
(br 102
(k 7 11 0x36a7c4d8cf5fa042ad6240acc4f95626d02f914e678cf2c56615e9b13eb329ea77cc6c5f94e4f9562fc8da9e466784fac566fd09f2530313e4951155aa4da5993b2a49b97e4da562ad53117ca3c5599e4f89b14e5f9b4cf549f259a8c21e3609b4ad4f7cc6d2646c932847ca15563e57e156f9136a96788326c3e53695a3c4dd3629c92a6e9e95aac26e6e1dc87958871f277a7c6d3ec1)
(br 132
(k 7 13 0x31cfd1fa48636a71fa6acac639aabf0ce6388690b63d6d4610e2153221563576a8992469da8c85a46bf042d1539506564e6469dac5fa256b121c4f90f218dacc4dd326a88dacd463557ecf0a7ab9525d84f9534f518772cc9b1233bb1c49d2b28e724ed2baba36a758842d5c4ad3baba1d7ec1)
(k 7 13 0x16222f2b2ecee4592b42d8e20aa708f82cad3ec112b53b3c355f267821636569fa6ad3c90cdc6aa0ab32fe76236cf35424566a3053e36f953936b10d59d8f985afe8aaf12b538a95f8a3142d57c86acad9ec3)))
(br 121
(br 95
(k 7 11 0xa984cac57881aa59b3f1034d90361826c8795a06c10c321eaecf0d639850a7c2bc0d372384867840c450b30e06a1069425424ad829f19e9fa06a966cdc0bb4386d4dc264627cd50d54d8db0910913ef150b3662284234854f9529b0f14fb358317)
(br 103
(k 7 10 0x10d11d35c0e36a709f21aa72a50e14f1d30c9b4a99b3712647527538a761884986b504fbc61261aa50e26cc31e2a71868eaa461ad52a0a73493f2730e0a10947a7c16d3e4d9474dc4153f2747aa59b2b)
(k 7 11 0x329564e5e2cd60887418426626d16208d9cd3d3766b05363355e0d52c4fe4f95f091221b6121224da544da8de33114f4387f58893a1d3ec153c5c23c9f9b8b120aa913ec19592b12a4449fcb563378e92713eb111e53c8c518831fd62c18495ec7)))
(br 129
(br 95
(k 7 10 0x1832719e6a891a7c98c5d3633c67bf42153e4991ac1668ad142d561d5c4f9864ec6acad9e0fd85a7c6ab0e6e6712e4ecd52bc1ad254459ecd0cf959452d616c39389f0af0b0b5888f1424b585b0e6e8f)
(br 103
(k 6 9 0x2bc9db3430ccd558cd52cd64841f331b9b34a58af9093f1f331669ae374f11b2366aa552148853c8455b548f61853c6c30e8e2d4a9938a9928a124ea988a3c4795646c50aacf153b059b2b)
(k 7 12 0x2226a9dcad0a74288f9295a6ad3c3e466962c116266a37374d84d87f27d9b370978d9823c51b488f12ac0be7955c6d36162fd078a153e49956c166d3d4e0ce1dc9b0f94dd3e368514f4d966d5242ad57c5c13ec19591b2ac244af8d91b24c4aa7d3717a789f26c2adaa8d91e484b14fc243c92a58abe6ec7)))
(k 7 11 0x14f2b456a7c494909f2d5a788f2b4d59b9dc608913352e334be276911e255b35379f83054e59a4459983090fd142c153966cd4f8fd354973e47e8f96a95b3719ab357c5c17a8f95893a5a90a65178e84c9375e93743a3e12043a46b258cdd5ec70c77e8b1285aa2a454a5b110c758bf431d173c9fa8492149de2d5578d50f96ac9d862047ebc59abf)))))
(br 134
(br 95
(br 96
(br 82
(k 7 11 0x21e79a6c8f06d939e21e6f754a0c0e69f21e79b1cd2256879e6c73c8f11f327176ff1770f212f336a4c9d90e22ef97b9e71121e1e6734f893aed0f0f69f3ccdaa113e14939b1d1a4182ee4e5391d2ed2f494a50212e4d9275709320c2f9069729e4226d8f2f1376394ef33c89f1368d18e9b93729cf2932568f176858f37b85da1e95cbcf353a0cdb03)
(k 7 13 0x678cf19ead27d2b979ee1ef2b0939d89f50cdde62932f14f5713e5494e29d42f343c2418e9327e5e13f171374fa56cf7b869292216af098793722e27dee4de073126e33d5243ca14fc25e69b10f27cbb908f32ee5225e9b0cf24c874dc3c27685a4cd2ad2964da169f1174ed264f90e3dd36f30811e68d4d90ebba4849ab49f08ba6d1a43aee4a26c40d370f126ad13685a7c1de964f90e2a5034dbce6eff))
(br 121
(br 120
(k 7 9 0x11906d34a844ac95679e44fa244967eaf07b509124ec42cad9f090a129e5e7b88913e539428512b67a7ea99bb0c9b9372969db1e5e4bd374c62e26f4d4445166e53ab65631c63d2d3307998a766d0f24dc8754d164aa5)
(k 6 10 0x444b112b14b3714fa69769dc3e3223af788aa4506466792b0fe354da3c87321d0b3107321e563d8d64dc8d623dc5690b1721c3b9ee43a5443a9c1ec2a4d2cf0fea5568c32568713e9b42cdd4309))
(br 106
(k 5 8 0x3fc23a8795a40d06a53cac48784fd2d3b276f713b97c0c9dc3d6309)
(k 7 13 0x10b43c5487fac429d8657aa6424ec459770f1375083f8c635cdc52a0ca758c0e1251531112c31123ca9429d861e5095254b0378ab41863fd0f51aa64229499b0c4f8896184bd12c356c0de3251127c9695484ee5e1ee4ea99089da9497b0c30ca55695995c9de2112f108961aa414f2f61a14225e227d528f81847552a5044bc4a9568a98eb0def11))))
(br 149
(br 123
(k 7 11 0x276f106f488cf4d850c848b91797c248b8a12f65ef152ab414acf8488729c92a6c43d4f3b2862e47423d5667c2423e06a554b043c4cf3053620619e9b1528f9dbc54a08f27eb68914e142a738881a44aca84a947a944d8a521d4e4fb042a51e438a94db3e12f305299ea19089b20650a95821f260a9c1dc5590ea78784e54160a62874789baa59f3b40e12d5)
(br 135
(k 7 10 0xb135463882ce54ec1045d4e4fce582034a4d8339464f952c9c3e51e40d4ec325e2cc2c5f2a733d0a31ca712f508a990b3d5a09b6798e0ba9353cbc3b8936394eb115f29d5b9787129e3629eae87609414bc4999e484b153d5c2c4a5305266792f53cedab09)
(k 7 11 0x12329443b061221c9b295e288bcc60843bc429eaf0979a7c5593e1369f1363c4d5528a50e6358f29b60a4e5e25e47a444f8d53065e2b282837cee5ef147a961614e2a4b136824e5e7321d124bd830909b8e2b184982445e23c48c9e288aa51ea579b1c5489f18f2f7888320aa760877152a7618a90c1284f1aba9c638a94389cb043cbc54ea50a713d60cde120a7abcbde29b111548a710ea978b0de6cf)))
(br 155
(br 121
(br 77
(k 7 9 0x111222525e284a7c8494a4244267aa760c3c5498216260d743baa61281bfc10aa1848a4c2551445521393cc75092132f608564a92553f1b2772f78b3c8c93133cd584925465e22244451ea51e288b3d520a94fc7582f7)
(k 7 11 0x10ef714acf0932a4ad84b1c2c56a1ef11548a5608f730de240e129f18664846e062b57a911fe679eea1848a11eead12f639115ad0b4edeea57888ca9456d1b4ed8e7b92f3dd9f0925e7bbfd528f2464e58210398a529cb048c95af15285299ef12a58648c43b0450a9421e36cf297492468dc0c918ad3554a2c4876088767cee12a7))
(br 71
(k 7 10 0xf9444acbc45498278b1c4ec48c2de22226089342d3b78cbd8f03152608d506b5ea069dcbe12ff232276d53051b9e828636f90a18dc242131b43b065f0f15626d9e24aa9355fe3fe062f4c92729f2951d15260bfe1626c889e284ab50f060b56131d32676f7)
(br 141
(k 6 8 0x43b1caf1929c89f1e2af56a9c216166af26e5f3963c0c1829b9793b10a4ed829b0af9795110f5d9dace130f)
(br 106
(k 7 11 0x3e529111819ee87d4412254c45ee09153bdcc72be1681ce48789c906a523a9b7b89b7fb04578438a541cec33cf2475529b7b88cac4c913b3daa454acc19e3bc74f25487964a6dff21090a832f9d89dacc4ee5e3251daba6dfe55c97cedee13e26dff5714a60966484c14dcbe0709)
(br 96
(k 6 9 0xff42cf72167fa1e7bd5c678ab21c54a7c4db3dee121152f78ea6dfe7b2122b481a169f33d4a2129121c85a7d664f48490324d4aad53843a76f71fe538936393f03063a4c87152cf9dc3d372f)
(k 7 10 0x2bc97c0c4d9864e63a0a94dce65ef702949b9793ec7818c3152a523ab311d4e4a99799e9b7b9ec3fe162cdee0f157c2c9d99f0f3fc3fc9b1e2a54f89b67bdeae162c742cff13e7f8c9136a967bdcf63fc9dbdc7f95e52c0c9cc2c7ba060be52ce616a7090a7291589521acf722eb184acc2bc9790850b3e1e444a12f53b7b8849e2a518f2981a6e5ead))))))
(br 89
(br 167
(k 7 9 0xf13259f0313e578af78c5c14aab5398e11b84c8c46d82243096aced0e1833b13d84c6e2f0f0c18b84799f0397bdc90a1254921282a8a42a9928f715a4f9774921f3b21254c0d8227697c24548c981c85aaff)
(k 6 11 0x4752f0871aa60a32a71826aa5ec79d9232471b2765798e23c7121429d0ac13550f2f84c3c608d50d54393b63cbe1215ea93044b95213ba088764aa55ed590bfc474ff30511858bd2728ec465ef7))
(br 83
(br 167
(br 129
(k 6 8 0x1e28f2124259218f234bde227c97242cf54ab4849e2f3126478631bc9f24d22424489076f24d4a4bd36c1)
(k 7 10 0x162f90a9568a96ac84f1051abde3170abb062e9782a5874924a609aaa185884c5e76f709bab8f91098b90943b5424d365290ec19d89cc253d4141aa879dc86370f09f8d9e23c4589831b63863cbdee32421d2250963090a12c612a521231e76c1879093c484c8c2ac9b84b0478cc46089b14aaf789313052384d262ef3))
(br 135
(k 6 9 0x236305e71d49c9c852c65e648452c65aa324b15689126c9ca95833b15a14160ab676162ad9c9191829b19ead978305372f0c12c53723799392a73d15e24d3643cbe3709)
(k 7 10 0x182245ab2123b1b27661cbc28cd53067a2941d5e2af56c9c988ab98f317886310e9f31e12f31191aa88c767e11685a1c4394aab222c30c1a48ad466229f9389b09126d3e4650943986850ca304f14267a8ca8412339439861b4a53050b4fc465ef7)))
(br 123
(k 6 11 0x63cbc929827987f9e6771fe67b1c8ea3d526accc152c1356429281ee42a93c49ca1e8eb058f3b11d3d9e6484f10f6494dec197c0c608ad354978438df3992b0676305e717)
(k 7 12 0x484f125c789824f892b0526c71e64f92e064d5e46d5095abbccee638a92b463863ccd3b2fa4ac112e6393b3bb564205dc85aa97182c781bfc58992485527c90516282a7d824948528c4fbcc2a53ec143890aa455926c163c3c247576aa4a2b458a8cc1878849e29f10991abde717)))))))
(br 127
(br 155
(br 121
(k 6 11 0x424f113643d2d4783db0d7e15b47bdd3e4250f3dd4b3b99ea91093c4fdb38f12a48f24c54a6d7e20c8f26d9e30cee4faf455a9717)
(br 126
(k 6 11 0x3249f2adf35708f55936bd15e4b887be51e05797a4225d62bd21ef945d3615ccf59cec1ecad2f52e3dd3e22e295f227c4b922675ed1c285f31d4d89f09f47542f90ce568854daf57f4b)
(k 7 11 0xb50915e9672d10b26d3e06b4ba457a06b5ea4567091f22ce170f17a9d93e5995d1ad7e27d372121e2cc48af61213691788a5936bd1673b90ab42169196867aa4ad90854afc9f1528f668ad78c9442d6612eb13245954a79908af1629f0c92c50ab3848a514ab30afa5a7cad7884fa3b2d14af10cf96aaf092170f136968831369f52c8552d5)))
(br 95
(br 173
(k 7 12 0xb52170f17a5993b42d8f0906327d421e441aa57b2116a2ccc78485eb1de225c9f2649328424c9735af642ad12743d9a7888924c4ed522a59a9990c944c93b5894248431e76b18489098f2f49c598b3908ad63cede2d521e036a7d433524697a76c78484f97a6d4ec9db1de2f30f92a6bd2cc3c5124c8499ad62c7978f92846392e98af646fd)
(br 167
(k 7 11 0x242ad12f4ede2f33544494b50bf47ca424853e6390918ef16a9fa0c77893b54a952333de64d0f318f2fa592f85884a42484c778b5463bce7683051c86165d8bb45c5dc8dfa4ec429e29b2430b1f278aedaa22e589532d11750bf4918bb98c242ee6267bc5e69511796a4619b218585d8a556c867725)
(k 7 12 0x2ed3b25a908532ce1f0b0bb908b184897c2c2edf2679673b78b544c92950a1e97bf49aa96979099d85498e43c2646f312d4be1649cfd3ce9619f094b42c4996ac8676830c7858675d8ab977237e83dd2c78cec909e30b13278aedaa3f44ee6226cbb91c249dbc5e69525e9192d152668a93365f21858cd28f2d059a657656c867725)))
(br 89
(br 173
(k 7 10 0x489630917b21212908a8bdd09428914857a9919a879e22a4911529990c944bd7a506ae4fd5719a428c9265768725c56b1e76fd063cbc31e76b1848b17884a9633b7e8a913b7899225ca525552af90b543b95d4d4f927aa943848c8447a555e10a4ba557b1b)
(br 167
(k 7 10 0x12154b54485aa5e83490ad5176fd9da0c2f447a161290a5a21451d0a9710ac78d831c874c9628510e4baf5fa2eca93c443d0e63a15aa950610c2b12edfa3247eac50a3dd174848dcb5226690f46c48c848dcb55246c67890b1e8e5dcede325)
(k 7 9 0x12f14db1cec5198e2ed3b7e831e5a692bc43a15aa951124c9921e3232122a6433b6a8216169da1cc797d24668bb7e8bb7892d858649222459e21d76fd13264a8e788c758cb46683dabd52132875dc867725)))
(k 7 11 0x3dc48d525e9f287090c6cfd5ea5c67a46878d519ea91aa793f6420ad90c6c879ee67bcc348b7d4d2258bf57a46c5abf5f277121a5a1e28f218d9233b8b514aa90995eaed0e9f2463e419c977cced237e8f1147091e24b9525dc84fd6a93148de7171223f4b57c8ad78890a64ad24291c9490b544968e87c6d52c7))))
(br 123
(br 155
(br 121
(k 6 9 0x23aa93c48ecb4678913c4ad93641a853f090bf6184fa3cbf0f124536cf84af4294cf8e8a50a94f97f2317a3c4914fb3e132b0a58e89888f5299f2d17e2451e67af612c7)
(br 126
(k 6 10 0x284909117ca6c137234c83e5234da653e26d564449167c744ad234f90f16250a7d56679471672f33c478735fc8d7b090a14f8a155855ac566264b11634cc45f2cd)
(k 7 15 0x14e47b34638a727c31acd0a11e539369f508b319e9b5ec2427ca9668cd47c944745497ac385949058b1e46bd1326783da4667a6d7b2f84ab47893f5484fa15f225ac73e66230ccf0a578847a95525a9229f9392d07b4f99e27ccf63a44639f2b519e559864d81068b4f9866795633cab4784f99e9131cf73f9c83d91e27cab33cc3accfe5aa98e8ab1ec9199e55a3c2ad6254acc548ab23a8f4cbe59b11)))
(br 149
(k 7 12 0x33412b0912acd5097aa984daf58e2acc792a6450a4e8e85e9bcab1629f33c5099e33d7b2f84ab412abd9188f047a548339a7ea64e5311845290eb163819efe87a6c4a89b8ea12770ee50a9ca3aa68f55bf48e8bd14a67aa61213652a3c84a7d560a9369125289120d9f096392d09f9189f4494a67c25e2f3)
(k 7 11 0x12f3cc79a1e770879793367b1c7c99e79c5c91a4e4249faa4c73e50a494fd3cd42047a7e4697be6223cc2ae2e639f2851e6a1a7a9c4f8ad3f511678a7b1e5e23d314248891198867c463a3f52f84d6e46156cd24a264ab88c7417a8f97c243c48f4297b4f85acc1067b6184db3c7e91166a13232130b266f34784453e9b0a979c7479c258e24f1114a2944fb0c9b999318bbcde2bf)))
(br 135
(br 132
(br 103
(k 5 7 0x13720c2b66e2650e51a44798a78da844ad329b84ccdc4ed32a78d853aa5ab21)
(k 7 9 0x3baf4418f34d891284bd47a7c6aafc5f8f328cad4891b9091b4bcf325e79a0c79afd62c715a4858e3550619b2b0c228c9548b1d1e256fd1327e856ac5e6c7242d55f86a95ab111b9098e91236a153a946389f31d4623c4ed32c79785ecbc488c758cedfa10f3b5044c96555d532121629c42a1e76b16a89f26a870af0cebd4f8fd264853550e951564bd3b43a9e36b3))
(br 102
(k 6 8 0x27c4c94aa72fc51acc4394e4fa2e2ad66fd13b156b17e8852c52126e53cee3628c2ad3e53a145351ea926e9e88f46c9391f37a6a6622f9)
(k 7 10 0x5faa4ce53a9429dfaf917e7e8bf4dd12678245fac9598a928c8da1448552d510a5dbf5f231cf31633918e355f3210f9638f92854e272a758bf45f8c751897b1d1e31daa79aa54b3b0c79b8bf0fa5296b1114a90b55f32712229cbf7e83f57eb1638bf549372fd9e324b116288c2d66136b50abad96b1113797bf5f31d)))
(br 121
(br 139
(k 6 10 0x1fa285231e24898e50a9612a70f198841aa453a22f13f54a4dc4d94e6d1372313653a96129f2164dabc26de27e858b544190e224a198bc612bf)
(br 99
(k 7 9 0xbf58bf49592f85bc47894e13785bc57f3b2bc52a2225e95ac5fb1d0a533e562445299f2b82c9c528bd24c839794921c56a0d9e122589b44892b93a94cf5386112b918b152aa44ad4a4d54944bc57e29452d6458a7c24ca553893152bd47cbc5492d2f53b97b3c5ea5a0c2a595a162a4a59dafe6f09)
(k 7 10 0x212425e21fa85bc57a06d78c2478bf6562d44454aa9095a9616f117afd14a4f923295522a4509ccf15ec266ebf1099b87ea133778829de2244a10ad48af478aa66f099a893aa41535961bc478afc93c144bd5251c54a9e3616a23d52a12466e2a5aa12f48af42e853a1daaa978c2656cf)))
(br 95
(k 7 12 0x23aa9334b58895a84cdc618b52a66e264a184a3c8ea4214943a769984b1c2855e618f2142af30e4245cc748443a768ba5eb184b5457a1227d9a6185ea9490a12af17ac356831d4b3b8888745c4a9f259a6e8b98f3b24263abc2ccc7438a58bc247cb0daaf1)
(k 7 11 0x10923c569aa47cac88a768e99a46cd584acc3c55a6a91e4850914648bc566af0569475346cd590851b35e226e78cbd1b2ae9795ed584a9c958f19b82bd662cd232d48426eaf5994ef152878a9c969e33798859ac63a08747cdc3c4b1a492a4e52d1335d9b88f2bd6624caf53cbe12c7))))))))))
(br 95
(br 128
(br 121
(br 102
(br 84
(k 6 10 0x11f23e4de173f0abc7e8a2848f9bcac2d6568bc241edfe26f2d1febd358b5495424dc60a74ff161535124b94d4ed9e8116b298fc842dd1713e514b528a9dc94ae51617374498223d9f03)
(br 139
(k 6 9 0x9f204bd27e3547998a549296a4a97a1b4973fc42bc53e1214093f231214093e976aa840ca514b28510a6aa853ec1040a6d1a1452dcac42a6d3e4ac50a069b6a881da509514d53c61689)
(k 7 12 0x8910b44c7c12e91bfd1f3191f3ba7ea116a354475e290b3d432b0ac8f13f63aa19b8893f4f18fa1218244c7c9b94d7f91f6aa86429f0698f87ec7c90a4a694254247c42e6efd1fe9bc244966e1adff2144af4508505aa859dc44982b78f85a90b4fa244fb044ed0b3552626c6a96a932b8c33550b4385654d8fa6d0b4fa866f03)))
(br 127
(k 7 14 0xcf27c4fb048faf4c723e6095226e9da6b195e98e2ec60d2e2ef107750923b38a14dd234f9354dc214d7235e82147760cdc214ee5aca443a6e21ecf2386923638d52f4214b550a6cbb8bc241a57a608609dd626a857aa44b897284b54a85aa8552631325096260929549dc99a3e9f266c73d84b85e98c9ba66775498f5b152639625e8274eea16ad2cd625c1aa792a4c1aba7d3627c57a776745d7721)
(br 132
(k 7 10 0xc35a97b2b1425e8b11ce764d8c78588f2845e942971ab2314b2a56acf0d655e1a2a49f2d542c195889095909215e9aa9704da34d594b04358bd2c4b5355372381cdc1cc85589aa18e26e1ab115e4db564612a5a9aa872bc5a90a9b4490b2ec9b136bd0b126d0a8195ed54b88d2dc95a165da1c9b13e4690e4da858317)
(k 7 11 0xc11fa78a43318f850c7c608b12a52e33cc12a66f1d958bd0f2b112e608b1306631f818b123e868a927d42c1182304d590834932bd142d578cc62e9b06aa5d0d2422247b0f73fa2aa44fde2bd40e3e264b135497112b3a3f458babc788b52f4a917af111d67c84a28f148458d152e2c663039b8bd058a5e565ebf44ace62f43ba62d54bc8485896a24515626aa5ccf95c0c121ada2495a5ccfa2aa63ec3))))
(br 127
(br 106
(br 132
(k 7 10 0x12e93d6c22d5a51d2c4cc2c4393748d664cc99d5e2e49d234ce1a8510dab9214364e8588694d90d5e669310d45d2e598177679aa6e9991abc132a69ed8e4d94d0c1a6c345193717a58b329ac785c7c5d9621623ba9a16269abcc51633c97132592af3147e2e2b43bac43bb061a26b1904cd342bd5cd323141aea8a30499a6c7c5d96225cbb4cc85673b)
(br 144
(br 80
(k 7 9 0x3c5369910b9392e0e76b55e96f90abad433a6d322cb572be9d7ccc41e29b4c826d2e6099f573cc749199e515f218c859dc8b4b83b917270ea97608957889524e4bbe44bacc4392e8b4e9a4678cfb585999f6b534d22552513b4ad3632cd)
(k 7 9 0x274b493a1a5e2b110d2cd1ac115a48d6260845d626b436d279163191570b3299473b4e8935a859ced82f90b39da62498638a378c7d362cc63d3c12eb39dc8cd20871de76b32d4204d625cbb59c8d5e99))
(k 7 11 0x99050b34d614d7717069284349774960c34225315a8a2a636952582c726242e8a4c56a434a2a85824659af91f226a99464a2be56a177350bb9a9a5822ecf966c3c52566177310a39ad2c21cbba6ad20d2a12659e98cec1368998cce2e24f0b1824d5314cc7d8ef1)))
(br 146
(k 7 12 0x1f2a9054a65f32d0f94c64e0aa34add520db312ccad5dc8416e56c8566f10991a4f996898c9e423e50f4cc7c896ced9e6954af49398e86a4245d0d485124d5214ca5247c45d0d9da1745474486764ec9b8f9542cc6b468e25691f26d426954850cec9d9432706b51cd32d7cb0416f694488323eb721e8f54a2e1462cd1f5ba24859425990b8faa642cd)
(br 96
(br 171
(br 77
(k 5 8 0x42c5c21d9e8b11a5a90ab326a4350e82a2e2656a1a490a65174151a9f12347d0a4f926c7)
(br 93
(k 6 9 0x131434f92264b521436761564f4512650827d1a652b4d33506927d3254c1445d0d9385716686a1e1e85)
(br 69
(k 6 12 0x48467963310cfa5c74498ca4296b090a18e82c64735848cf24ca190d6c2c4de8713e0d6ada26aaa6a9d32913828a30d6a925ab33a91731c96acc6521e99a270d429a47c94541642cd)
(k 7 12 0x43acaa92cc59ac42850e33526f926a638f9242b39185190ea9146f931e966b276a58d2234509d5352b442c35521326924c3a96a772963993534a85f221a851428fa6a285f27511f90a6a42a649a83aa864286a1c90c153e28a5a90b1312d484af3b598adc8c34ccc1327534c7d8e7b))))
(k 7 10 0x34ab48f8ad9a9544c96e242a113a21d3250cb51f4f9945b9664f91f1a5521a533050a12a4cd878509a4a92a685acc42cd2c73e65a276b347ca1909d49692d424da45d0d9991716eb32669dc361e4b58e85))
(k 5 8 0x23f2d484a93c41a65a85276216170910b22c59a3e9521e99af5122669dc148fa5552cd))))
(br 135
(br 102
(br 106
(k 6 10 0x4841f33b40eaa40d1e27d038f92b10f0b0daa6ced66891034ad213e53e27566c124240c43ace7640d172ce1648c9eb3c2b2cf4f902574ce56a1)
(k 7 12 0x8f09f2f494a565685c7c42d3ab3166478cf27685a263ea90b78f9635984daf51e09b5ea3d4211e9b54c9416eb31663da3d5217a7b1454facc1ee521e48fad49493ba4a1502cf50c44a2a5216e9527cbd8f9662f51e27c3daf44f9668bd144fa2e27c84a4d0b1ed7b3707b5e92b61ca542fd11f1363da853e284a92ce522dc1d54da989ba38a982a7d1e08f549f252566b7065a2aaa4460a92a7d3ac1))
(br 132
(k 7 11 0x434bd13545c4f8a143c350a2a4b50ca47a1a85095a469f45c4fc350a9babb0460a4695860a862e42c7359847a147316a448c350ca57a1622257b2363bf495867caeae4342ec854cace76276ad11f9191f29b0d2ce76b1399860c74cc8c858a6d76765dacd5ed5)
(br 97
(k 6 11 0x1469d3f456493d15f27ead45689d3e56e7eac4206b54492312b22d6acf0b74a93a2162067919c7395d156af950b5448ccf9287cd1622a9)
(k 7 12 0x86ac447a1a4a50d5154223d0d2853a284b313e50c350a23c59a067cca491a770dabb044e91efd0184854f96645a868e2d695a859e1f255ebab5304265661a50350c8676d5103439474f886a7d9e48ccf7ea6c5890b13a5496b3b16649df21527b58d162218eb17e923246bb0da3d8870f643a65661422ca7424cb2b57ccec918f62656626490a8aa17cc2daaaf))))
(br 129
(br 91
(k 7 10 0x276b55349db5467a7629d162569dad54d24e9590b9bb5612872568587ccac3c9096a96b0b9b8449534d090a24a9a6c2e3ec309b9418fcac4ee6e939318ba2c7e9e26a9454853b0b44845a24429129f11f2da429d60842e6eb319e8f29a85c7d52cd)
(br 71
(k 7 12 0x2f489496624c52d6085e96a60cc66e9b24a3e466b064e4444996ac124a59a4ed52ed0f3b1366681858e0af314266e9b4f8bb43c8c49c1ad0e2bcdd5f0b0d55095a3f56a858d54b92b16b0b938cd19a224f95ac4456942424a2be56ad59bb0c4451321d9a16ac38f8cd0a966c945499a5ac443354256895b0c50b34875ab564ecf)
(br 51
(k 7 10 0x19b110678d75778b0457aaa42c6188b66b3d42d50cd88982284b36a909336463344c537234f86aabc27dfa6ab361604bbc491b3542d561cdc1fb31262c14d8d52bccd0c7608bd335fa425aa9b91a1604ad3ea16ab359f1f)
(k 7 12 0x334b34c46698ec1183270a917a852628e9364cad467b36221624c6469b30c2f453b3c9f44942cd7e85399ec35689f9f2870f92cd768fc5c4d89f66c8c91a4e8fb0c849861129f095c450e3ba859acf6a845cc358bf416ab34da6433d86ad23e91847e965da77175999ed5056a4e7633d164ec22e96958b135677094389327d1f0b259a3e3c4c718eb598c5d3629c6a9e29f2342489f2ca74a966b047f57))))
(br 102
(k 7 10 0x5ebf44a9f25eadc2f5faa111f2853ec111f549f281096a3e9f608c113e893e54625cb31527cb045ea424864a895ba7414317608897ebc45088ca864242416f3b90c7c8c9133f598c111f51a2443a862e49df2d5)
(br 97
(k 6 9 0xf14945ac44d50b735642162972f5fb1f112549f21122750d23df2b516abd8888913a10ea15abe5ab27)
(br 87
(k 6 10 0xc724293af45e9527c98e0775abe486aa4bd1325897ac793c445888926e993c5095ebf44861a0a13bc9df20aea11e24ba642049978a1337598812c44266e424f127e578fa4e996387ca8e2ed5)
(k 7 13 0xf12424fde2bd49431e5a5e823d525e9457c96b14244d661b275ac441673731d6a0a4dbd5d98cdc4cbc57afd047a7d3a7885ac461a43486bc62e07b4fd14b54947c95259cb4f109aa853e59bf66e63b044ec4ba862e4dd177e8484fd50accc70b750c5de20c13e516a10b57cc464ed517a6082d6921957b3731dfa31c42acd2714d9dc5dab09))))))))
(br 134
(br 96
(br 132
(br 121
(k 7 12 0x5d8ff35ccd2f1265b9674b897638ef3b11d4cdee8ba6c9d93b2ece645d4a4d8ec26e66a587bc0e5614a54a5c49b1d0f0a93e8a94d94af79da0c2161e10f4f5d92fa58818c663cbe764ec26c67ceca197c848ba1e56a707f90e5b9dc21e53031294394aa10ee295427ba587321c55cb7398a529d0f031573990ea195843c0c5493ea14d8a514a7b26c9a8ad1268da2945428a76a9743d9626a9de7737)
(br 137
(k 6 11 0x4387b8fe4b0a781942635b99f2b2563d90e4da7c27d4aad22e97aec142bb5ad3ba688548c5289b22c7b42cbc2b50a54ceeaf0f)
(br 129
(k 6 9 0x27627cbba6a3ca5a7695adc679aa48cb733c5b93b67a9e3a24c9bbfccf5689b4ad3f5713718e83276a75694b14f3b8e84a53d9ba4ccf27a67a9e561aa32c85772f)
(k 7 11 0x16e52d2c45c87a5a7ca592f9dab48ba4e25c8797aeca589791daba3f4b4f84f92e45d2c58a5f3b56cdc19e9f4d93313f372af172de9645c26b579bb3e5612bab95b3716ea714e5194aa6a0e76f71499789b2ee9a2ec4d977499192f0cf29cdb579595510aa4cbc5a90a5285a90a52d25069b889146812b54f4d0b2568a9214ad53d5e770f))))
(br 127
(br 124
(k 5 7 0x9bc9c509ee42e4e9f093a9542bb0a18992f126551493e97626ca52ca06770f)
(br 148
(k 6 10 0xa111345a76692ae49a6c1de762846545450a14a5a4865214b5152a59bbcc52d260ee679ecd231d4aad15a5085265e652854abb)
(br 144
(k 7 10 0x27cad3ce965da8492a262b4f39bc0c9d92544d5a4153e4ed334dde68908d1f62a828bb2b64a10e5952aa46793b878874f88b14b4d14b3b0f6cf568a508d7ba4f3b14a46902cf03565f033e8ca875d86511b15142d50c74996b52cd65da95e749)
(k 6 10 0x2ae21cf750a7c55e6ead2ecf313e568875d9e703034ad52544d5a79a2452d1729699a16874f867d1515092639cc2c98ea5216695692f19f57534588fa8725e33c81a1eae595d90327699c55e749))))
(br 137
(br 82
(k 7 13 0x2847b8a59365dbdd3f1125f0321e43c0b6651b65ebb2dc21c975db3e0625e3daed0b4fd24568cf10655d766d81ca44b90b45d06878cf1ec88878ad32f81a1d761ee1e643112caa47ba1e0bb8bbde224ad0f2ec3d90e9f25d42f9)
(k 7 10 0x1427b0f6b10632a4f99587c952f740e3a142f987adc40a061ee221edf2cf054c450310b548a17c966562572f2230b4f893c440fb572626d97c0d7613a44943291579d942f987a1c05493136d5d772f43d0e256f76790f11167bdd3e9b))
(br 82
(br 124
(k 5 7 0x515e32b126438bb9dc9c859534a5179588bc752b9dbdc4be770f)
(br 84
(k 6 9 0xf740d0f13b45dee8191d85a0c7b88781aec46a2226e47e933b78bcc8f87d21c25c8727693a0e932f8193b798f30cf97c0c9bbdc7bcec859559b90b41c9e2259)
(br 148
(k 6 10 0x18ef71368e8cf2dd2f4189dd5c4c52729cda50cbd7656c0c4dca79d846cde6225e9bc0c25ca797cec9b94ead40835a353729d8ef3)
(br 164
(k 7 11 0x4dd274be7643a2e22ead638874fc2c42e6e090a4b7343aee5e18ccf8e810e5997aee4e2dc87a6c4792197897a9cb736a0e770312f4de4225e8fa6e242594394e8131e760ca50a7c55d2142e6f03206c70c7978c79b8499070b7888594f2f0b63696590cdcc7819a450a2a10e53cbc4da7685cdcc78196662f3)
(k 6 9 0x85c9c93a8422f577b84194b42e6e9326ea179cc426f1d49def1125e242bb93897a164bd7687106cf10b9bbce6303)))))
(k 6 11 0x27c3c8b2bb9792b7b8a74dcb1106a4a6e25f6745c94cad0353a04449494dd429f7984ed2997c0c2ca527c95728e2e4ccabcad9ef714e409370b3494f88554bce3a9b)))))
(br 88
(br 121
(br 132
(k 7 12 0x98cec26e2e4554da7ccc2e9aa2854fa584a90681a5c0969741b1c59cc663898a2a5d4da9e7625c1fd2e955dcbc538bb3b90e1ec8710e950d6a70d65d9decf2307f4a85ab54855389e94e5e9cc9b10a878b88a9cca526def2b20614aad0774ecdad521662085abcac2b8ef3b9185d5ac3dd2c6396a91cee9b37)
(br 120
(k 6 10 0x2173f09731e5e8fced1d09797a6e0854bd24a99fb0c8195e20c639ee764fc8ecdd2f24aa687956cec9611f21d3731e928ccecc2474526669bd149fcee22a5)
(br 144
(k 7 12 0xa52d4284da27e9b9ed6a14b4dcf6b54492b4eca712f98c9452cdcf3590a556869095619fe52adc3bb54da1ec8913f8e94a34b556a1aa9b18e25daaaf22a6abfc5b88729d023fc614453e2967b63a94f34906d8a94d5a86d4a8c7528a55b8a556836a9436cc498bfdab1913f295069b8899292a0779fb0cff0f747e5623e839da956ea9)
(k 6 9 0x28b371522a4b54d8b52a54af72622d6a22a2a587857cec2d51f43cc79d92c4bdfe9882b54ac79d9862b19))))
(br 106
(k 7 11 0x48d311ee81a94894644be765793b7fc542956a1ee42cb5bde771d2ec5085dcecb2b5a493726e9dbdd0b27685c4c5687fa957648d3b8ed24f24ecaf03cab4bb9dbfe33212464ed6e47495a7c25cf2ad2ee5e0f65bcecabc5dee2ae43a7c22e76ad05992a8797aedfe4ac95a76b327723113459761271dcf693232950832b4ee899dd361f09)
(br 91
(k 7 12 0x2d51511152bc45aa12ff2061f47b8985569b0944cffa59213fc82a96169f08b89a328a8691fe529e6420f2a578831c0c0a53c9e33b81d3612ad2964c4a581a2e484a94245aac212ea989a96771d2228a91f49e4229ac324aa6a94909525ac460623292a95ee57e132b0c329a54a96562b452d36768c92b7c92b4ec93916998a51677307b2cd0aad9dd36130f)
(k 7 12 0x61a171d27c819eebb0bb476765e827c835a852cbd2778d550e475ee7b1868ca2a095414d28ca744f898c95fe113a6a7d4a79908891594662e85882a7cc7276a4c0e5ea508b7b90329e5ec37889731cbd0f6919661732dced2b2ed4b0f24e1744f8c2a51a49d8e6634b98e4ed4f0305787c4e12ad))))
(br 106
(k 7 10 0x10f21eaf40c245da2a4adee2ee12878932bcb222b2b1419dc3d12b50f3474f63fd1d4b89b6784fa275d5292b13e87bfc4ac9f4b94ef3095a767987be62a10f2713e8ebdc938b3294cf899138ec0c07793a2b377f9152428aa7de71912b7b92b29aacabb3b87be56aa1)
(br 94
(br 120
(k 7 11 0x9f0a54fadc294f2059a29470b54881a172707d294f254c4d3e21689a3e57110a55b81ad4b099783ca94c37b8af4641ed5e4445b89f31cf72f529e44b8ae25d5e61aa616ad1420a1a690a6910a4bd0b569e447cd22a47910aa69a6160f69731e5f3b5291f4bc3c9530b090a5e5f3b5792b2572f3dc25d4a275421eca2a5d5337619334bc25d37171154acac4d8f62159e0f2329434d52cde12f3)
(br 84
(k 7 11 0x3fd1356c845a8eaa10ff8a91543df24ad0f1030af13a0942ad8490f2dc7f94985ab6432f087adc4487545ab643250892d25941841a26b7818819eec328a90c4d5a40c217135bc8657110f7a89334ec40a0e2a2bcc38883dabc7ba6ec33fe424ecad2148aa422772f4ce9a8329a5292167cde12f3)
(k 6 11 0x8f212b714629a92c549d29ab521f095b89f2744c5134fad62229497c5428a25d4a8acbe6e30d150fe4ba96270956839a22b5079a4c54619ff2103dcdcf2529754a9172562a454735ac25e6a1)))
(br 136
(k 6 10 0x112f70a744e466796621d032b52b3cd12a908713ea59384fcbc61ab493a6e8f13761ade0627cbb26c33d5ac37b93b14e4866f1d7985293e3a90f2715a33d1e5bc0c13ea530ccf8e8a55dbde26a1)
(k 7 12 0x15e812a487a847f9860811a6133744d42ad10f2b4a68c31a55b2154895c244ae12850be89ab485a563fc40d1334c255a44c84ced2b87d3542b70c3294894088514e44a06124ed4d1fe61ab6420f6c326c870679a5fe33c95c55868e94d0c34fa154b1926e8b96e619373da4645c53cbe2a14e9bd349ea154a29d3710b2b67c2542f3))))))
(br 140
(br 121
(br 94
(br 127
(k 6 9 0x15b24ccf2b6571213192659cae63cbc49ac4426ae7e89325e423f5213b98e18f2f26a45d4b37a59ac338a921490a2b3b2b89db3cada765730cada469dac49e1ee9bd6c4f5ef234f85748e2e9b)
(br 132
(k 7 10 0x91bdd2f0b554cac39887a42a92866a112810a69b52ea15288f15227d174ace6a15acdc454fa25f3b9888a9f46b2823ba255222a7d58b1c529155692b25e95c5450cd49a2ce9592b4b83ec558f2f45d0625a5a4c7a6a966e45d2f2c52af1)
(k 6 12 0x3f4f12426382596e4991f908939598f0b7889ba849592b2865e53c9d24e16f198a944e90f639e2af16a142973dd3a5484792e9d296b510a5a92eb121ea99b88592f2f13185cdde2c3)))
(br 88
(br 99
(k 7 10 0x96a569da9444abc9dbfc57897a5a7b2ab3b7f83da5aff0ad8aced4a590a58494b7f9ac43c96c2d2b8494125f4925e35d2dfe3c5092134d48caac543089325a96767d1519595112b7ea16ae13a42d465a296224241e45b7fc867731)
(k 7 13 0x12f2771f276f1262849094f90987a3ed5095356626184f902a52d4d584cdc266ce19c0f649ceece98a3e4f4a8953b8a582d92ea1adcbd2347d3eff0a58f9ee30c90a94fd1fa5a8a12054b099b88ebf44ac25aa12e354da8ac24ab9fa111339f44fa866e8f9eea578cac444959882856b090a184a1e4e90940a966e12b09050a14abab612a57889f1fa974c41de9296c25aa4c52326291aec4dd2d35d2dff17))
(br 106
(k 7 11 0x12b0b3aed2b21102214af9192e98c5c4ad3b8a849cac1dd4f3b4bb1c176ff4e95a47c44cb54a294990a58bc249a8bb8bbfd3e2622771f277317fc847e8a584cac47d4a4b55798c5d2a424ff2bc7f95ead049cae121273b45d65276898594b1273b7fa958ef115e42d860f6f125dfe186fd958b543c25dff2123a47e632b4f93112e4dbfe2ea1)
(k 7 11 0x9090247a549f15e52b1c42e56638a58e8204d64799f3731e126193b23c1a49b4ee431f7faa49b83d8edfe0ff43b3c3d8c6c35488490990cdc3d8be4de42ff4f894a6ec319e294cf9bc265648c1ac959ccbb40a962ea1))))
(br 127
(br 106
(br 124
(br 80
(k 5 8 0x484f1296fd4b41e64244c899262bd2dfa26e89d2d6a9f11633c8715c819d8a6c56170f)
(k 7 11 0xa3a549da947890f2ed5e2ee5a25a8327c3e91685c3c4992abb4e96a8122a262937ea5a13bb18a5a5a0c9f78a241e27b15e76254cd9690b15c7b57890ced2d0a30a378d8e5a8913196ad5064f87889d2ce433b2964d93ba7cb455de212731909317ea54263219d8fd26a9ec8424e62f1ab9213c53196965761474de5b0b02b9267d9087d40cee1e99))
(br 80
(k 6 9 0x4550f13e5689f969fa19f3b42e1eb314b1d49f9682dd5c56a8de248c4fd2dfa87c5c598a3d6c409673b22c66c2e1e1324bacc8b568a3c4c47c3ad1cf64bd2d3f21)
(br 88
(k 7 9 0x8aa5a87a64968bbab8456765ba4acc2ed164f96622c9f12e5dacd32177310bb98a2c5684baae695dace772108b23e1a5174b25b0b4c95543c425153c4f6ad9db1c4ee8e35a3e4ed2d2264d64698d5d7717)
(k 7 13 0x5dcec55e7698cd485a76c70bb9182b99e832b4bb9dc5c8793e1f4b3a6259a557656c8408351976818b8bb4f8518bbaba05664ecbb13b44976b322e9f13ec7528a5276cf0c723e59d8d4b4193e8909d5999e26259c8576814a81f54717067a8d2a5998e45cc744a0c63a2f1d057d1c44d67579092d2af3b8baec8fa7d3245c4c69623ea49ee76c70fa528a540857926a54cc855af1))))
(br 126
(br 88
(k 6 9 0x17b4717af928f1709b4f85ea2d5a5dc8c4f932093adcbd1f63877265f20532ddf32d8b9474b4aacbc54d2faa93e56cc57b4b)
(k 7 11 0x1214c44995ecd24255662bd11252d2a0ad35d2d7af1096cc5f225b312cd1f9084995e55de2f90bb3ea3f216689b16a4c6aa4f95b4b5ea645b8b34a91513f4b2ee424c4a3c4cbb09b4c94a439862ee634b7c85d93f1729627c9313e97a65772166884a2c3aa46a9a6c4d93e2948b56d2d7aa1))
(br 146
(k 7 10 0x1212c69694743ea208327d32569f642a926a21e9d2a536a11064fa1e27e4227cb37890f0993da1661a7c48532bb50b3448451cfac74193e25ab325a6d0fb215d889976b32a71587896c2d3b5b88a94a1849d59c855ab1)
(br 151
(br 86
(k 6 10 0x45509212b30a12c61228de2bd0b32f55217a9dc25620d6bd78b1c579422ec31cf65d87b57ad5328282be9a99116638bb59ac67628c28e1612e6331e966b1320fb1578a2d7b21)
(br 76
(br 94
(k 6 10 0x4842bad4c70c78a96a28cc778d541a4554c4a119a894586d2d52115cc74d8338b68719a3e95c848b325e5a909a6169f1f259a2a3188a95e7614c8aa0ca8a9aaaa7b5b2ce170f)
(k 7 10 0x22ab322af90b35d898a265b4f9b421d670f0fa2a416d0e2853133aed2b210fa12b1512af1aab1c878439ecb35085890f30a542ce5a8f9c58e22a87cecaf4b45d9154b68e98a85f247c57a3e50d1c5995b50c3c2ba6259942bb90ad44b9e207196d443a86352857d1d2af17c94712abb1f44fc7c458974fa8642cd))
(k 6 9 0x29a9f3e4479668faa461a84598957c8c350ad420c3ea7de21371f1ac788d67d5489743d42bd09347ca14150f90885926cd2d5f23c4a5a169f43d7ab7)))
(k 6 9 0x3e4bd2d40e250ad4bda591f142b526e98af6169f1322cd5250c3c7896a2268fd2c8fc2c54cee42ad)))))
(br 123
(br 136
(k 7 9 0x3ebc47c9669d2928b9868541463a0a2ee2ea52667889d3c45689fada964e25a7e89f2b5e2a589af45da3a52c4fd6cbb9384489f50a048f898c713f2345d3633d292f49bbe586b50bd16af94c89d21e7d16e679054fa3d522cc61aa4bd0a522e85788bd17b1347a7d42cd)
(k 7 11 0x12acd2d416af966a646691319a715eaa461a26b119a5e95af1059ab450966b74e98e0b3132a189d1c2b62717788143152a51e26d3b1330d7a13ab716e4f99e5ea3c13f2333d1ea122ef166c9424d4a5e8932f59a26cbd038be51ecd4c89f11ea5252c31864fa2ecd14a8498630c48d5347a7d9abd5084296e4d9178e9230c24295b172de262f5869d12b498f614b2b84b1d62fd))
(br 133
(br 106
(br 120
(k 7 10 0x12d4cc33516294cd8fc8495a3a28d218facc368a12bc4ad0e4ad559da944b53244b365ef90da52887b588322c9717650a1c4aabe5e33456a956e0952254a8319a752b547171665894a2963a222a507b4cabd5ac7)
(br 124
(k 6 12 0x11718f3b2bcc3112cd1265783ec4cc34ad431515e5a92f45d4a25a4bd6131c599da9497a5acd19a5dabd3250c8440942529864459b0f)
(k 7 11 0x10ebb25e8f9374be922d65687acc29d023892e2bcc2c703790e815292e52c9ba57515994d47c4acb6631727657a5a2ec9712e5d95eb39785d9f430ace1e3363f2116a2ccaf18e0b2878ba965a294af8a88f8971ec8718e939da94af908bb09745a1e8fc845292f170bb908bb2161eb309797b1e12b1043ad56623aaf294cd8b8a38a8529868545421d66cd878b50a559abc4b916c344c87b3642a1)))
(br 136
(k 6 10 0x4eccd44cf9095a957a6685ea94b3256890cd95a3aa15acdc4ad4a8eb1c5a89d102b52d2a916a54b1d4a618b331e3a66c3c5e99a2cc43a7cbd15a8eb1d4af1)
(br 146
(k 5 9 0x9dcdc2dd9a5091358cb43362f2119b0f22a87a3c56a3ac7)
(br 151
(br 120
(k 7 11 0xa52261b49531e12990c39098ead0b4a7d4a13e7d1559989f3ec4caf106a54c88321261a269f5191518eaf22ac308151a955abd08927d2a11250a2cbd28e5d93f21e56950bd3e94247d2a9f4c844a7d46cd)
(k 7 9 0x10943c5790f52a12b521ead0a18a91354899a5c2b502a914aa1848af4b495c2484c3d6a8f14a57942294991436928d7a2bc44d3e87adc61ab56224287aa4a32de43e6e9966a742b67657822a7d2557a5aa6412ea59d97a57ab612c7))
(k 5 8 0x13747c1c4b14fcb44f95b2119b0f0a54256a2a4c34261e8f14a2957a276896695af1)))))
(br 124
(k 7 12 0x44c2d676454b1142b58999a9925245a56b704788f2c66e63aa49d5288f66847ceca99599ba856b110589433789bf44099a61a260a39f6429910e1f55e52a067610e4094b3b1213f515a3c4c95b0d42d5)
(k 7 11 0xa116640ac43e840af51e2d48933c95a95424ad672f0b54c87b56b1c9d9514ee2e11f5299e59cee422b2aaaa2a0a94b32a2cf95863a2e959f4892762ee2e95a942550a5dacd62d522209b66af46ac4c8489f668bd455872b50895a74426562ee2ed531d62fd))))))
(br 86
(br 120
(br 97
(k 4 8 0x9881edaa8b50c84a90f745c0c2b9eebd)
(k 7 11 0x7b459092248ba12a113a9959ac47f8898b93726517292ff598b381b543f450c8497d2616112a14447bc0d163da7c4f890d1cf652493d56162571525c25e927b97af44243ba65663d8485330b1524c9ed7aaf05b20c7f216a38b842e2e81c7d2a05b81a174910a51a2416e2e81c253e4dcff07ecde166745c3fadcf75984cc2c2648bc2616216794f95c1fd3242cf2b73dd7aa5))
(br 132
(k 7 13 0x47d0f14b17186f712b45d4ac12ae51cae15e2e53cbc27d4a27d6667935484f645454d150343cb59784fa958225cb31ec4bb3cb507f25d7aa114aaa84fa947b25cb397ac452b04cb3712f0fe4ba84c152845a858729102308b588857cbd115483c94abd50881a95828f05aace768f8aab3e060c2b35789f22c4fa9562d5)
(k 7 13 0x9b8265672508b59adc45b0d3a13ef740ca56a8971ec59aec1ab493ea2dfe3fd2554c8445dee81833d87035a90b2d42966e6a85bacd3ab10f740e8a9288b6a8d54e844a2caf5aa86422f4b117a2f51e4ea65fa5152140c5abdd531122e81a5213e4b9ee4207f9dc8ba4a7481b3cfa3dd0308fac885cdc85a3cffa4a7d4ac1)))
(br 80
(br 106
(br 124
(k 7 11 0x5b0af0fe7d2b9862cd0f0b051bc4c12d4ee599ec9b0c63a861bf461bc4439367930493ad4cf2b0f73094726c43a948b6094514592bc51528e7bbf43e94a51e4b213c92b555315aa7c7e87e9f4a5608aeca4c13f6ab0f)
(k 7 10 0x7eacc1ed364d444d25fe9f08f21e8726c8b81ca495a921169f7b8305ee9f12795b3e07111153fd66166b71ee6795845bfcf71ee67c0e3a1868b4961e22c26d6a45a64476d219c7b2de923fe4a794fc841fe0f68b7bc846196f03252b4a63178e82cc33a2d0f0b08945b0e564ad492069591145d474ae92850614c91744a2cac91751d1510e3aa2f11a4851e92a51fe7b909e53ef1))
(br 96
(br 79
(k 7 12 0x10e5b19a8b1ee7c9ec7ba669b09a9ec5322a5b43c2c8188aa6e93a1cf725eb5c0e621b55f33d0316b9b99a438d3358490b26c1ec5b31a95f28f0f60b70b4293625f550db25125b8a9285668794242d9365da17490ea4b90ef952bc481947454a3c9692294a3c964225e52a2a1d66b4914555e8f257c917224818b590881cbe6a990874c84ca6c8b2ed1a234bb22e6152d2662ff)
(k 7 11 0x5987d4bdf27b16666c2c1e30b599f22c9033e61e870bba491d2ee2e2ee064744b9d4bb9083e95c3d9d43daedf2ff0929edee7f84796cbb8186523c4394792a7490a4aff7cb3c4ac3e4f70f4383e4969d0f6ff3eadc33d1e3fcb71ee9b83c68e999f9ec25c8f8e815ee67b8788f9598df2a5))
(br 136
(br 90
(k 6 9 0x335452ec754ac4fa5613ef719f038e9943e51e27cbb4091d28a9ba7ccb3109b7b88bb348f5d9290cf8489f66cde56242f740e3b3d0bd3e4a99b8bd9384ccbc67a3c61ade0755)
(k 7 10 0x27e42792142570942a045d9f29d2aa928a4a7d0a2045dacc4b87b2dcf242a7d4af113652885adc26dee295fa1eea578d1cea3f41ee8a295fa791528f0ea186791d47daa8309ec7952bc53ebd0cf33899206cf8e85988f81b3d7633c99067a0433e8b4942833a147b52cdc40d9e8f10a5283dd252192bc53ecd))
(br 126
(k 7 11 0x22cce21cbd22a994f976ff19a3353e5e89f21e4faf51f0921e15d3e1ed76096b74e931216aaac298a3c5b88798a748e94b2ee62ff5a9254845b91f2b262478a38af317fa7ca4a130f5ebe44294ab4885255322553d22ea3c95f222ea50c68ba7c1ed2a495310f6954fa659a22e97cac186921f26198a7d7af1)
(k 7 13 0x909f30b0f1484b585a7c48427563157ccac7c87b84c3c4d43faae2f68a19d6a5bcac5aaec5d86790299958214cd4ccde930f8491513ab715227d0f848b728e2abd07f9ed6e4dc5790e8121e8ea12aa927426628f22aff4cad5f212a7ca6440d322553ecd09742531454b74faf5e32f051e1e5dbfe422748f27c51e2a4eac5f21fe9930c29a6d485329f0b34aa4251df25bac5e325)))))
(br 146
(br 96
(br 62
(k 7 11 0xff17614a4ea0c43a6c438874caecda2251703292788f79887b9fe78d1d0f44878d1c3de3a0f6f75dcc532b32164790f2edfe2565dcbc58c5c5dbfde2a90f7bca3a40c4399e5bcac679ff552a8f73c4a49dc78c468ef9)
(k 7 11 0x40dab210a5818b12953e22c3c51e9f09f4e84f9773146accd34908d5989b29607290f74165208f47cd29f23ea578aa410e774793b59826ca54795606f90992c443916a713143a6e063c48f47d5226c3d8a95bb3454936875988fbfca29036ac449588b26e062565551e92f110b40d9a4d82169290a07570789a693477fcc53e89))
(br 88
(k 7 12 0x43cbb2165da7cfa42c9f59a6422d3eb7262484a9528a3bdcb759c4427cbb9884193e7d4c89f5bbe4548b3879474f855d66995d903177214548188d5dbf5f2ff027e3e27cbb9890b176ff1ff0f59a6422c9f3e9e642d50951369f8f92b1771740c4547b4caa4225aa2ed323da7ca38f612d2b20c9f2f3474cbe4fa51c45d3b51d323f22ea39f4a3a2566f1)
(k 7 11 0x67c0d2113ebd103388b34c6422662a1ff2113247c549891efd5ebe427d2a2554a2dcc322e82949a38b753a7d121764fc0d2123a959764853e954c87d3e47c91f4fa947ca549585b274a74fa244f8599771725e9f8192d13e5dd5cb4c0c55d762cc9fa3c8455d3b5da8ef97fa65aaf11612c2b728e59a3eff9081ee90c7cb338a741eccf1c59a8f889e2a9)))
(br 152
(br 96
(k 7 11 0xb310e678cd5bd542cd034399e0ee4a606cd5bcac45eaa82903438854d8414da851dc8ba5f0366a7c7f91d20c1e361525aa7fa2c97aaebb8b89d0bb7fb546a9fe4adeeb710b3de3a958f75da656645cb733c5b99f2b1fe5b99f1d25e55dfe67aee067d)
(br 88
(k 6 9 0x274ff0f94e9feb70aacde122056a3e53b110b74a9f22244aa64f97fbf47b9fa1dc3e8ee9912a1fe955d9a6422cd17041a550a45cac3ea7c4aaee12d5)
(br 120
(k 7 9 0x10a2ec255769f81a645549f44adc16f034cbf422ea3979fa3f6563f47e87d97a653ebd0f94e87f2ec95a2f0913af94a8f945c7c89d8bd549f13a2154b2b448fd55c5d93f2125a9dcac8f8b32eca39d92b27cbbabc5caaa565dbe532d5)
(br 124
(k 7 10 0x2aa1328b5b9377ec0d1110315581cbd321ff037e911207550fd4bd32479035bcad12b52125a9214244a94acd2d56e28b2b12a9f55449e5e5552b44ad5320c2ff1554f93a478b751c9f7fa25fabd0bb8487e93a20d6a898889d1fa20c9f669554ad6a890fa4ac9f66a64eed5)
(k 6 10 0x59a2eaaa56892ec7ea5ecd1fa0b32f9588f4faf459a2e214b5958955d87d4fb542cc9fa490b27c8740882a7d9a4acaaa570b27d7b11)))))
(br 74
(br 106
(k 6 9 0x19a8148440cbb1ee919669da4859a1612b128249d0f409fa1c4818482bd02cd90be41330b3fd6615ecd7c866a433f2564f976a5252f913e95976a3ace92f1)
(k 7 13 0xff4244250366887ca5215ebe43e53ab10294b5a4966994a44086696b2b2eca947d84b184820532af1554096f03109408814cad466a128aaf45bac5f23e4aaadc2ecaf7ca643e532b1216958a3aaaf5e32f0525fe47b34bd7c8f95889913ebd1127cac5e2fd))
(br 135
(k 5 7 0x48458cbcfd1f2d513b33c215672f849572072f949aac1)
(br 149
(k 6 10 0x7ec4466b04d519a6abc4609112dcfd0cf40b066e1fab110ec1789aa7d2122d6227e9214a56e42d2925e816084fb05e23c5aab30cd17b093f5f22f4a92d6227888733c31adc66a7d828f)
(k 7 10 0x7f9f2d5242789aa242a2a6d83112123f5f2788b73064221511242bd4f88897a9f478f1117848ff909e30b8f85ac442f4b5889830922260c846abc5674711740e12424fd7c87ecfc8b8b79ba5f0388897be427d826ac0de355)))))))))))
(br 128
(br 89
(br 127
(br 141
(br 143
(k 6 10 0x2830525a4b496b1e0a66d4c12f5311aadca68a466722beb79d8ad27c6a93e3f95e1e254c14aec655a771326089b465aa1aa46d7d192530556a5c94b1e8f21)
(br 137
(k 7 10 0x4c8f12d456a1593310c94b552324a9112cd3a8970b19da7aadadd2a2a4cd1525da1d6a021d924cd5d5f3d4edab2128a2d4aa8cd244875aaf68e9885496a42a1c5aa4216eae77146609314650a4ca5e76f9)
(k 7 11 0x8ca5216b299e92966cfc66be42d4d54388713943ad4ad19227a874cb56422143b992d566abc5a85aa1d0a10e4a4ee85668cd589f216a6a962669dc3559a8712a6aa5c5153d2c962b790a849c9294e59a0162ad48e04ee25ea739828b54949f0ea971054ca1cb71393364a5a947829de421e22456a4648f66d1c5b8b78796b530875a897568915bc867abd)))
(br 106
(br 144
(k 7 11 0x2af5b09f66c4c4e9330b0bb9189eb34f18984bab44f64685a35923c4bb10e3da2656e7f0b0f65195b2eeaf234cabc4b91342de210b64cf455e7aa6c659aa11e24da171f0f6284992b8a10ee99678632ec2b49b15a4d9a477add5ca34b8c90f65da644e532770a3589194a9194c8f12ed36691e266a850e0b14e9dc5893a25c8cbc52a569a478a856f3b)
(k 7 13 0x4e52518e3ba7b2327b3b44c4ee32cd0a30892b54739b399a254b128c50962cd8c866ce63e55ca331c5dc5c5193b66c7d3f918669332318e9b86d162c79fc64334999cc7e16524438892b51921c774796e224ad4f45dc66af3f89bc4368c242885c8d1f0adae887428ad78ced46077abc8c85c7c4650e214973bced624e53712e113398f8958cced9b09))
(br 146
(k 7 10 0x33cbb2ae63d6c55d379fbc4b398f2d08728c5bac4a9b363202dadd6282cfc23546829196683fa7eb758c5de22bc58a1c5499a5db044399e1de3ea315ead272165527886966a3e47cabd6cadcfd62b790cec4796e2c58e2ec63aa44398e8527a58cddf216ebd4d61e55c5698f4747e430b)
(br 96
(br 156
(k 6 11 0x2ae6399a82c8c8288926d0e5b882a5c872dd7a0b5ab96f3b3bc849082b8fe3588f21e0a21d6a890ee63ab64767096b36173710b1e33b5556242c85ad6422ab3b42d9b1f)
(k 7 12 0x91a3e75094c7ceb211213b8859d496a1512cd10a90844a1c9a90a772de1e1127516e27cee8596c4c9091396a3f052160ad9dc252d26a96aa4f1b3887a5a1130b4ede226cad5dcd42764d84a1e1dc9d9365a8558844ca48593747d0b2d668235524dd2f3b4d42851f85a6a7510eb59093b10ba296a8911a43d2d4296a9b0972c49fa2ab62757))
(br 156
(k 7 12 0x2262e8ccec33547858b5334b19dc7c46521b2a0a4651f4861647c90a3e8cced622333747c486b6b0a3e8cced9ab70b19b85797b3f16b0f90855cee55d2e5bc848b8b72c643679d8772b6af0bb42ac41a50b2c51948a1212e957888f56e0abd91885a8ca29e2b116a85c863ead)
(k 7 10 0x614aa272d0974ac84216614ac24f113b8488911313969e28513f9692d429e223ea93c4851527890a2152a699db2494a424648996a3e484549120eea910a899bcb51f858950694ab24414ee8faa4484f685a2676cd))))))
(br 135
(br 102
(br 91
(k 7 11 0xa4ca42b74d89aac4e8d543896cfc2463244c7c2a48941cdce70b1221067a216324dca9c7d121dd374393f13dbad1c44d7e271b27a355558c890d6c236431f4f44ea26be089a6aa48f1124ab55062242263e9bd3482c448cce6933b252a2895495454e88527c95275aa13a8502ca34c942d1416d3a55a54275621cd92d5ae855a1c539ce3621c7312254a3cadac64a6bea4a74a4aae0b2b)
(br 103
(k 7 13 0x4ec1ed22515021ed5711122448c95583d91b2940bf49b88d16a4aa249493b8ca45fa0f6954f48fa242273d3390e81518204ee4da57390f629cb24aca421c77468f64f612a11533390e95936c92249c94595a6ef942c6c2565646ca32369da551227616455a36859e88795ca495a369287b21e52892569dc6542d5)
(br 83
(k 7 10 0xb1354216366490b6a9bc4de360539bc2c8d91f3b276508a142cadaa8710b4adfa4e822485286af2b6a8a9cad1e21d138da7c4ad0a2543e6227ea44ce2227ca4442b051e2bf111194f67689a14214daafa8636ab)
(k 7 13 0x10b7ea368911742dfa42d1721e36c919227685a1d42d5067a987cc2e8a2475b4dcf64ac3250985cdc9186795a04ab7e88902ca6c77a393982aad8215b47e8a4ec2d4651d230bb3bd4d1e1139ea32ab246bb23e45d772b6a85063e21e175709f914ee898909de3f4710b170f908957d650985cde369f))))
(br 137
(br 106
(k 6 9 0x5da9c4c9facf27a8ca5648606b72564f51919f2b4292b8190314ebb0412667a95a32859da1c9184c942879d84dcf68da659e48d76af)
(k 7 11 0x9f2dc558a3c0c21d5686a14bb4f8c12a43ea7404bafa16569dc345495f42886a14a93e83e4c2bd48aad6f4d12b558ab6788f0b140a1ccf10ab79d853aae46fd27e063549294b50ab7252abaf8304b594be415a915a88d1d4b295a952d55321a3853a1c4850db28857cb3c57c992b5522bf0d42ade771b))
(br 132
(br 88
(k 6 10 0x4287308539c2d6f4d12a2a90a5392b10a735b89563ce455d3729c95adce663bf41ce3e1ccbd4ec39c7d2a1755b94e732568742c6c8f85bcac5bcecada567321d0ad5)
(k 7 12 0x12b1234ed5b4ad6a5ebf43a90a5e92b21a95cf5215ac6c4f6164e5579592b4f5218db049b890cde36486764ee56d515e6390d42c5d523395b90b2af1731c63d4cbd7e8a110a2ee429eb2421eb69b8999e96ebd09f21d175eabe3647c64a148cabdaa9510e18f5b4d88f31c9cb561623d0d10ad59d93b06ad1d5e1aaaf638c743d6e36a3))
(k 6 10 0x23e6483dad44c942d510aa34159e8bc6c82a6eb986aa1eb70b0a33d9f220b1f2167ca435b4c91b414a30fd9ba1d7a15d9eab651bf5924e4850fd67a542d67a90a1dab3b))))
(br 129
(br 103
(br 102
(k 7 10 0x24a8d15365222f906750b54a5a7e44454c6cd5a3c4c2d67e3f51149450b56764ec6ad1c5b91e8d9ab3f8991b2ae3e7708b4ed6e45d1f7e8a3c4e362268fa548fa85aa890a71567721e3651d114951e46c8f0f948aad6e1e2950429deae33a85ab2b)
(k 7 11 0x9d91b8fabc6a91b3550f0910a44496aab1b488897e85488742c6c9d843a167efd64847a44873f44ec879f84286b4c9dcad06b1ecee910f687a3c6d6a0af908897ea64a10774c88f1424f53244c6d3f43ad5ab13))
(br 143
(k 7 10 0x4d895adc9b58c7446c2ad8ed5122b74a8c146c63b54b18e6b758c2452e164aabc8d9568b82468f1b5bc4c6a91b42c608c97e8eeab53867112abb04d523c85c6d3e29b0b152ab2244294d2ae8a2ad2a6acad6ecd)
(k 6 11 0x47c2443abc0fe9db356e3555e2dc66842ce644b356e7f0a5b54b712b1b848772249b66a7c10a1ad326aa1c4289b6ab3636af9b93f2bc4d856982ab26e52e6ad533a7c3c4d59d87f55ade2717)))
(br 143
(br 87
(k 7 10 0x14551a2231dfa2733f2729dc8636990ae3f6264845aa8c9584af44ed464ee0a928215e31328dfac9119508ad4843c55aa364884a7278a32a32545a9e23c55a8cc8532d511219d1b428a132445d3e89518a1325aacd)
(k 7 11 0x162fd1aa5b8a70a996a42b74495a2f45ba247ea42ad48c4c28daa12a51b556e1622452ab79d8d51fa23cf1609aa891575bab6262542347ea14d55bac4e70906aa347891b649392333f6a9bc9f13f8daad4e4fc4693a235922ba90ce52224552770a94e53a3f53f559ab2b13a4292a20a4acfd5548c644e8738d9aa45d0578a256ecd))
(k 7 11 0x96a2243cfd090996a8879babc42444b356e1576a9577e8abbc4fd5bc4e7e284588abad47eaf49eb050f09092b05423c51b26f095eb345e8872f5faabc4d3e4853516ad50f1569096a8677e88710acd8dcdd5f17)))))
(br 83
(br 135
(br 102
(br 124
(k 6 11 0x42d2ba290ac1222abb54195824edaa1dc932be37551460ab93a5745555824ad6e15e9bc2d3b1872b6a89cd94a789f1de6e95d142be73558d9f46092344d76559654ed3744e3624d1130e568f)
(br 84
(k 6 9 0xb123caa881c2d2b8fadc95a162c4af1b6373f23647c8c4ad6e47c2363e4ecaeb78db3c27cc32dd3a4ad1e163551131f23c9328636c1)
(br 74
(k 6 10 0x10b4ad6f1f055a84c98d9aa12b42e3eb73551b44cfc256c3928ab7ea362bca1277174adab232564d8b755842cad3b44e364ec9da271b4adaacf)
(k 7 10 0x42c85adc28556cf13a26e5255b042525599dfa187292ad82112c312b61b051e6d23644cc96a91e46c8da1458992d51928f12b47a366aa864611342c6c30e56d514d95a16b74488512b48942d5678a4c7c8f1494863e4ad1e8912b888a2a0b2b8f89bc9606524479568d9e505429645586ab0e568da85829f))))
(br 137
(k 7 12 0x1930d117032a4f9152cf05aa1427cdaa99f84aeca4f96aa9678b516aa909dc356a857cc6c33d6a5da06fd0b56785ba449d2d5f248c43be44261a156a17cadc3e56acf42843cec84c8c5788da1e76f95db544585b9dc9f5d8a68b7aba36f9095a850d47e9a3e50dab8f9436369f4285ba74828b742c348f09f30e8a82d5c0ef1f2868a27d0a4360b1b548ab13e61a3cb716e4a587573f606c1)
(br 132
(k 7 10 0x11f42c434c78fa6f1b0c331d464a962d50fd648a33f51b588af4ed1f1632b6ac8c7e8a98d8a33f43990f1b5a88da568728daacf1525d895cd457e370d0ceabc9c4daa48558885c9ca9518435626acec9bc2c9093786c6c479578691b50cad0ec1)
(br 97
(k 7 11 0x2b481a467ca747caa4fd11b4a98e95a06548fd918b7255f2b12722552191848cad9e14f90a56910a1a7a569d7cb54223051e53e162518f31f0a36aa4d8e1054f98f0b0d25098e24c9aa85f32b938a15d88298f0b23e4dca9c7e8b1b12621d432b54811f5985cdc5590f4f26c9aa9eaccae06c1)
(k 7 11 0x1aaf92560f95a96f2b6ab3c40d5640d769d88b11f32a7a9f31cf985850a1a870aa569e4b13e463a3e1a51e86c1656c1058913178d87eb248dac48fb54588fd64a267623ca33543f59263a26160a3648a7a15631b0879d843d3e16d57c823687649626ad3e4618e9bc6c3f5926aced9eaf)))))
(br 129
(br 143
(br 102
(k 7 10 0x2258624d0b2ad0a2159f1b246142c32c4c93692345d0b448ab67bf464891324ee95854cb9cfe5254e9b1b22e1dc952a69b0b449470eeab4ad9eb7252368cfb28ab1569f0db291d6aa484aca526d2a64ac1)
(k 7 14 0x2bc2ad0b8d9fa2422ad2a915bcc479c8c3f4f346d2246d5ecf186246fd4d8cf8d8f14252a09b30d5a5b8c379cc4cf90867c6c9a99efd89b247e87eb0de61368ba1661c94fd26230d53a6c6c5363685adc98bcd12186fd1871b3cd2e494fd3ce46b113e26e3a1d492c6d8622e7995392a6d09252494753cb0e4221442e4e48d362ad872507748936b5588c313e3baae26c1))
(br 103
(br 137
(k 6 8 0x21b6b16a8f0fd306d6479ac4d5fa5a8c316a27c6daaa458210ac1122b766aac16a2d9931d4ee7e1ac18c5b1ad6b691fa244fd6683699582252635ad568f1b)
(k 7 11 0x90b04cd0ad8b9e66b07ca3a9124ec324292b3582ab0871ad5e1e442a1c8e9ad8213d0e256c863a910d68710aaf5a84f5314756a8f1451433d1127ccc56a8513d0da65aa8c92a64ac166c6c23ab5488c11f46949c6096a878498646d112dc42a4a78b059b2b))
(br 139
(br 137
(k 5 7 0xb519219d129fbf42aa9d3c424556674fb042ae7eb7)
(k 7 13 0x18258a7c3cd1b588f3224c14fc245b9590beb79f91b2dcaab04fd26d3ecd0c910ab133636af24e98a125788910e4252a90c6c9891d425214c636ad16225e3afd0b198bcd9227b310324bf1b98ab4fd3cd6a224f9078ac4da4dc58bc490c6d12fd66827d22b512617d564f85a9bc9f4d9e4262b5489253e8b549536b12364da12870f947432a7eaa2acb1324989429f11b3993aa992b35834f))
(k 7 14 0x4452948ad44a52264b344f8cd10b3792566a444451b42c572c52266ad67e89048a7d624dc4fc459a1572b5abe444eaa2d3252275548a4223c48a7d6ac1222324215f2cd0934295ab58d9e6af035ac6363065623627d82c313e3cd9295186579233e430cf2c14fc8461879a37094f91b57ac66ec7))))
(br 121
(br 143
(k 6 9 0x608b1255232b14d58860b0e0a30ccf3061b1b0af64982f113e19eb509795b0d2afd19e608c14d8a9276cf578153574fc6c4a86aa5cee414d59898267cad8721)
(br 103
(k 7 10 0x18f2715e86c6c93a1216b1b8688d9874b6382b4d62449b8da4c1a5163bcec1aab5488d561a8643370b5304a93c450937218e8f1242285e2c1618a12426b1e42d4d5aba1e1231c6a8a15aa1c35542c30d6429420f282b1d822144a9a4a16aa464f2b)
(k 7 11 0x1113c52112709222c304fb065648c4252a9099222284a7d63311868e8619be9e1e50520a3ccc5554fb04af63c9c3c59222c90a7d821822f9434f2621e465285829f9393110a1e656a4942c18e8d50d5919834f1825250a324b5305427f112292b1085a49428760a7e122c44dc8d5f17)))
(br 143
(br 96
(k 6 9 0x11f090ea82b0c92a0acd16244c82c9d220ea794158620c91214a11e23aa0a89121939959a9f0ab26505938758483ab2449cea7941586c7)
(k 7 11 0x2c4a91624f92a4255289131938958495e13f4cc9c4a963092bdaac712325e1225dfa3f4548f16a8f17ecfd5ec911291831d5649a25223548948d5eb50b7488fd4a8ad3f58e424fd648909fa95122c76a94d54b0c5b92b10b3f7ea42192fd368fd242b7448fd4fc2ddaa7ecac2256e4fdaa1e2897ec5d2a4853f28d52cd))
(br 139
(k 7 11 0x66a2466be454b04649821fa609ab5766a5c449f23252e6099a7f2261dc89a14a16a99244ca960846cd57c983576697c8d8cd2f8c933512335f221b5724c3ca26213574392566a85829f0a12d33b489552848d9ab3b66a6e2aec129250aaed510a336aa1aa78d5d4950bf6273f132335fa19b55435aa19c5550d21c93a7c6ca3448fd19a4ab552e16266cdc9928c9099a9b92189b55f2af)
(k 6 12 0x9fa54a927c4793e4467e890b4a0b3f54921434a126442c153ec104896a85a78de2d51e4f8cd55932f924286899226d57c84ca9f1b2271129e89b567eaf04a9629f9b89324f119f8952c55ec7))))))
(br 137
(br 103
(k 7 12 0x177594c32965db5425d3f1428f9de431b1525e8d51361de36bd1fa6aa369f236a98f89ba7cb70b53bc6c5ab55422144daa5271364f9aa8d9dc3b952b786c3c2acee252869567721a24556973d827d82ab338a6c34ab5b85e92a9717c51d6a778d827cf24cc245b8eeb516e2ec8fadcee916a92916c30e534d11d9d9314a68e4a4b3a931193da51f03)
(br 91
(k 7 12 0x42895489a44a93e791034e90a5ab24878ff5a8772bc3bcc44f9531f0d55353ea190887aa4464a99fa457a223273fc1dc3ba142baa69b0f86894c3ca6c7e067b1175a9aa27c9506384c3484af50a93848c5d0d788bd2833f4454d549312628f262879fc54a524a4ee1ed1e1dc9117d571f81a244f9524257a17a4a93f0b5791f12a82af5220be8fc8490c6dfe97)
(k 7 11 0x17a4d85490a5e9f44297a61a24425ab2312740d1e26b1f23d0d4db061e9f015d7a77859036193e0776ac2e4e236869aa7b176c304f9ecbb6ac8e1e8babc5e8a92f42c6af214b8f1484988a990d5d3e0f64f9772113e8bbc5aa1dc972f451d3e23ea93b89f23e954bc8636ff)))
(br 143
(br 127
(br 144
(br 77
(k 6 10 0x799525ea5cab8d5a5b3c252bd105515e66ab252e46caf15248a523cd5d9e771573c8773d9829f1821ecc13c9390d59c9e529a584b8999899e609e49cca636c7)
(br 53
(k 6 9 0x33c4c52e2459e25cc1296cf3c94b46e527709c9534d13a3fcc56e0d5234d2c92f52e1aa9712e79236a92459e632be828c355879858a2ce46792ed5a5864cc4354f3394a636c7)
(k 7 11 0x51a245e9aa970794f8973186792e60974b149c6c98a9a2bc50a76972985d13a548a96195e16e952c5238112b29ad9ec2d4f2236b5a285ac6e121844a9e5861124b982793eaac798b71de762533918f4da589ca9b4b262a6a7e1683)))
(k 7 11 0x33c82b0460a7c9c99e20a9f6085ba54ab1ac55a7c519622ae9716a7b306967784c341ad1b60a722561226365415e2bd19e7889ca8a97266a5a8a5f304a5c255605751b3c9192e60bc5371720a414d612558a0b3355849667054d855ac4a30d525612789ae16304a28891edaa26d82f1a58a9424c10489ad624c42d58729a5d7636c7))
(br 135
(k 7 14 0x21677216c73049da5655b3c4f839d358e04a9633b1cceeb71564fa4646cab42c73a6b1d126082d6367328d9f09063a8c548ef3b3d89f1ec299aa8292acf8d863a8ca68a99fc8463c1616af21695a4615682a7d8241b0c30d8e41482b1e4610561b1d8212a829dc2a58684b1d9e9b)
(br 121
(k 7 10 0x15912a3c5215ec9c28a4acae4e81a42cf03b93f2167a6c8185493e3bc85120732a4ef2140d2767b0c5149b5493e2164dd14d53b8a917af11274f8ef218283c5927727c489e2bd518fd27ef11ab21048a0d2f0b067d64ef1b26d2aaf)
(br 129
(k 7 11 0x2bc3063a98860a6d1b1ed86c71094c6363d906236af35b3c3c4835ba1257895adccf61861cc47ec744bc2696950af2de1261826d564f986c7106b7988425564f89f61b1d8220c2be366b1aa292776195f4b67c844d87b2ac1ed1b4bc24c3639091ecc312148a0d6eb1)
(k 7 12 0x3f44a97a17a95414ef2705ea8c0fcf2ab2dc8296e8f93b1c484a92f4a6a556e25c2dd121cd2e6b07b4aa3d8f090829dc9f448b7182a312228d127711260a0a8f63b0c4a97a0a33aa0b0d12e9d932a688cade7f210a39c9e24fe427ea12bd3b93f17a2556e978b851d6c4156e49c8951a0d3e0649127551d6c8f29a30cb7449ad8eaf)))))
(br 149
(br 103
(k 6 10 0x9526c54b0c4d8a961c8447888b1c4652a82a3d23271362a4c72f4d630c9b3cc2435527296356431d4885a9aa792546b16aab0813c92a8f61c0c3547784986304792a4c7425370f)
(k 7 10 0xc12622c5829b2629f85f098a452a8f8188f20b3179884cc62eb71054789f8bd47c9c11e955ec2411f274489f60b0de61830904b9acde4f91f2781b1c5b905479820ab3bb1cb723c58b06122dc8f18f231278288f63b05870f))
(br 155
(br 71
(k 6 10 0x10f3fc494b57faa4579e616f3b878c92d5ff0d16f03152215095e9e68196e67884af5fe6b12257857d645ebcc61c0d8e0e7098799e0915ece4f112eb3c25fe95)
(br 77
(k 7 9 0x3c962c12bc61a621f50d4c642c718e4850d31d830f0979e87b25cc1a58af1e25a8f3311423cb045483b942f36497a9790bfc2a4bda582f4a1b5c5c494a1436ae779090d25446cf250c861e27c4b90d548a94fc85e6cf)
(k 7 10 0x1092bcc302f59f095b95f3b0f629a98ced6f0315e2a45e9ac86a544352284ac56f0b18227c6197d6e30c7f27d8e2f49f31d9ef3079a457a2a44e56f0d16b4b3c85ece42f662f116e4b90d3dc252a10986adc79a7c78af5622765eadc6b1aa4a5265092933d5e496767b2b69d93e678bd4bbce42ff)))
(k 7 11 0x2a49086f8daf52e2f41827950c853e4ed232128daf42c6470d19e4cd3b46d2e1e4c117a9726286942cfabc84ee48c91a36852464c636bd63bfc284479fb233053e058a7d4227e1b2310d4fb04ee2072317a559864fb058f0f063cc4be23aab142414b123679a067998a7d821925597a5da36ff4b86a9434b046a3a6ad5d43212765e8a950c6d9f17)))))))
(br 127
(br 96
(br 137
(k 7 10 0x893e44850f40e5243df291121449157ca7c438f932897be536bb11e1acb14388f20658a1cca23c9f2068722a97449031526ac84ee10e3bc3d1505d953574392f214db248a834d248ab266255d0f1ee4bc56522ae8aa5e42ad)
(br 155
(k 6 10 0x5ad572ae9ca1c85adc32481a452e0ca44b24915b93e21281b250f43cbc49606244ad12ec93e84db24ad54850936c927dab21156272ad3252547616f7)
(k 7 11 0x12f42d3b13e648875d9213dd2f8e92317685cbc859773bbf9c482a2a908c7819037bc942af2324775589234ec43c2cbb2164f976d59090b0fa1aa54c0d0ebb9782ed0f2f1930b7bd24908bd97817ab1848d590d5e4610f0f0c78aa1eb1414324bb4390f324ad3b88d1626a8f677638913256f219dd6c7b957948adcbd3b8493b19329908ab42c5894657d92525172aac756cee731f)))
(br 106
(k 7 12 0xa17c992b5232678875daa49cc0c9794231c9da1d622d450676a921ea17c941136a10d2b11433164c545a88c9b5622b4a111f40d2a6d13e6390eb56493b44c6396e4d92f1f21e7129a9c95b9f88fb246396ead9d9a443d6e5da9425cc72debe22d9f1d54c842b65dd348708795a5dd055221d933b978adcecaecdc81a54978cf9b8bb176950ee578d2ad9daa64207b2aab74195a1ecada1d925dced6309)
(br 91
(k 7 11 0x9d425212840af3b84a4422e068590f2a487c6509042a0cb63fa16486b68fce676b1142588b12865e0e6a129a819f6420a1254db3b8493b2169711f5ea773940d220d28599e58cec4a939484fa4252148c7c22d5b030a2a2b1f424ea425154aa8552c9)
(k 7 11 0x8ab245489da3ea99c848c24f95e8f7276c71f3250c79da3f395884da169710b22b3b8fb1cf7063c85528ac9445cc742c63b3e7645d0b8fce592a3097af47b92ea1849522243ece42f53b9cc642b68fb1e7631cbd97c25622764ee5f0913b34863cbe0644d5eb52127b84ed2963cbd13a089718e4b9a455e76929dc184413d9364bd2eaf9086792e7550aa592ad))))
(br 123
(br 137
(k 7 11 0x244a93c495ac4369e25490348b24858bd47e2e256649f487a156e4a41f285af8429f616424f92ecf18bd14b5abb042dcad588b72aea7c2c9889f56c5d832517619ef916e67aa63a19e8b9a42acb74894a892a55b11)
(k 7 11 0x9f60cbd1713788911081ce61640e56b758a9413e67a847ca4467aa6222b455c449590b4ae2eb758840caa4aadd9245c5bca450be42acfa2067d2a96ac90a955a6d831d10f27c4fc5c64b3d5a23f4b15323f175897b2b5b847c3c9f04297a3ed4e56b7053d5e5717608cf2c4c147c2d4e2428cf56982a112abd13e47ca113ebd6094f5bd2c9497a4f99e27c32942876092b5bc0e5f09))
(br 135
(br 132
(br 141
(k 7 12 0x21d7a9112229d0ab114e4396ea11133f97656cbb5ea3e6389d9427f47d6e3249daa442a859e411824a96229c1ce6eb733d421624a946a714e67cde771d0d53046aaa54e67867ad453a26b110e4ee26c1428b7048912b12556f3b8f8cf182a703f8ef3b89842ac4e6b7509b42ed0e518a108745d22bd4289556856d0ec90874aaa5aaaf)
(k 7 11 0x255922a454a940e75d8fa15633b1622ed0e21d219da2608758a268514ea9abb042dd2a2dd622528f8c9306eaa305292b1f5bac67739256898ab4ae3e5791733c5498214b5d2b562b712a23290d34da28c69418a92055e879db545b8b1304d5438568ad356bab73f8b1112d53054e67857a9c57b1c639826aa1eb633cc729c9d94e67adc10b5b608856aa1e5613b2bdaa87182225aaa72de272f))
(k 7 10 0x1aaa913923ea95ba32b11aaf9028d6b1b043c5542d57c84e4bb48c6c569ab3b64abc2dd924bc488a35a88558c6c2c50a4db05f31d054b542b552b7908a72dd8229c48adc8aca44ed6f2164895a5eb708729cb797885abb0491a5e5aa2a55d82d526a678af2f65e29ccf9dc6df313))
(br 129
(k 7 11 0xd512f485aac909f2ad82a7098cad62325298e82b8da890fead0912d94f2b848a718229d926d1fc6099215e1291898c12c509109326364a4c9a5c4e3eb7162859563551b23d0b438589927f42d095b85691d425aaa93048485ba44ad52ac40f7299b87ba7b265e4142bd932f23b0b212ab2de3ec70b789843ad65e2f4ad2de1278821e271124284b5484ab55231c89add92cf)
(br 87
(k 6 8 0x22ef90ad2445195b1778af45092154b548a9e231c4e5e317518c72d5151524152e63c848bbc55a4549dc85aac9)
(k 7 14 0x305e31324278a94305e215af13053f17095992a12f6428a9e23c62e8f8c145458982548a98fc849c9392731f4891f56bc4c99d812a32ac4ab78a429118278c5e3a2c4c1122c91252459256aa45097b150918fbc626b72228f8589829091178a44525626091f78ab4c99d854888c65233f052ac4959dc7e3ac7)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [105] [104, 119] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3) h3 h15
