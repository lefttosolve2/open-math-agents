import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H4.R1.H2`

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

def rootR115 : Nat := 0x2000000000000000000000000080200000000000000000000000000
def rootB115 : Nat := 0x7f550000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 106, 104, 100] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 116
(br 90
(br 118
(br 107
(k 9 16 0x4050b25255c3c3993a27e894c89d52957171154e86149cbb2362ee46859cd326193f1eb15558579cc1cd129911557936b1084cc5124c5098aaae2e3f42ae0a87cb482cfd2320a8591b7ecc4ac88f2ae627ac565695131456169592345c98a2b0b32895c5495a17214e90b20a20b478aa172b4791f1ec4ae2238963155587f3f452c141b61282cd42669696c8404936a9e7a4f4ad9ba57178da7c95915858a5213234551e14a9f22213d43933119fa42f522b098d9354fc90a9423d4a84911485eb1555aa48495e4f84c90f0910c4c8cc89cc4a524e87c8c95a6f1547880cb452c844ae2e2c60b154e8fd0cb8f8a5c26264ad5b87a24a5098d1e2623e571555921454a507755a661365dced33312aa54c4c90e319562ad535b44855d2e2b098dbbc91a5622a9f8589e93f0907b4fc2cca48d0f15c89a424adfa0ca37aee1e999489cc5c4067240480a36530f16f4162e87a272d12b389431510b8b93e4050b4cc853a44c3dc2cada529090b95c3d56b3046d0a27d061221e93a2e7223f0f117278088b24e8d95c8f236ab548558f71f0b72c4891ecee48c9c8f89595c3c5194e5b40e25777d6556578f6564db1b9f91f4aca09394f86f26c8f54c6c22d122451f2708b28297a76efc285726d532152897c5c97a570f21e89a1721599415444790b4fc9d0f1277795226d86404a94fc844be9213f012c66a1d487a0c2646276f50fe4787e48d173589f8d9c41de8b254a24ed2f54c842148d539094ad2a12a46cd52f4ed365853944ac62b0d)
(br 122
(k 9 15 0x22a8da9c2a4bb2369f8489f32c4fc7e224ecab04f94f3f8dc7e1e1569f23655c3e272127252a460a254a9e7e5053f48d15568cb5d891a9c90a72a0c7c153219da8313878a0c4c9f9119bc6c43c8d3f0d1360ab27cbead1564fa5461a768f095988ab4ee2a9b8f8436369165b1c2ec9f8aa1a2ec98a7c5d89186b2c4452210ea74fcde362468da9e1e24f294848da4293a7ca0897d462a2ae430f89be44b48698f218788f4fe1624499099a4a3c4ca752912256a1e4fc36462128a8a0c3e1b2f22b290ab87cb44a68f2189acc4153e558f931c5b9562dcab8fa54d61564c8ab4fd25370f94fc6c98a4660ab486821e1a9f9b89f89a84638ab3390b4353121ef95b896be5318da54ee1f31b1ee57e2a3e6369f1313e6367b8a524caf944872662b2f0998a89f31eb64552b1f0c79c89f2a54a9184c9565546df20a231d0e4ccbc63c4450a22ad8ac3d361bc8695663a1c4c91b4921e21dee5f0de31d0d4390d4fa548693a55c4d6641482b1ca943448cf986cdc859113061f491667c90b98a5448cf91ef4186a52888c196c4c27ce251d5f16e52cec9921e4e1365116f3b16e498a161ca40d75f3393e8726299309371f21b5523c8c738d26231547889a0a9797c8d9ee498c7a79bc4c926156f9af9fc7c926305565285594b410b385cc452b04b243493c452d48a3d972b)
(br 137
(br 85
(k 8 12 0x4b44dcc496a1215e6b1f27f81a44819de4c4af4f8b33bc98c0d2148d1c2ce6220677a24c1618b33bc98c0d22ad0b307f27d2257d2ca99088ba1a852a61227c8f2bc5b9f27f81c0426e42998c1454a0a76b39689b1f26095459a069194c3c8a867ad8d627dee45477be4fe1367f2068aa3d864852d1f23dd0f598f72150360a2b590a97c966215834509f62abe77cc50e3dc7f1f25455d98984609f259a34989f259c452221e77a1c7f26288a3d4b2b)
(k 9 15 0x12b26aef15e18d4f0315e4f89151d0f53be45996e5395e46d3e215030ee44c9e021ec3e4b39da36772261e48d152cd5a21c8295a8da7e564ac45ab4a51424a95a1bc7b44abc2bc95a7c58c3eb68f891a56b1256a53fa6c770d10e40c4cbe56e5995e1dc858f6b34f82450f59a1c10f7ba3e6137a6caf0af26e0628df2c32421de067cade524844d6aaef13657898c448ad1d3f030af8ff2b51d0f4d8c526d3ef98d92b2b493c045790f5187721d36b112a48adc21c7f9592f4ee1ea52562ce6e10ea110e4dac4919aa7e1a650a7808954f83790f2b2a30f4044b52f4ae2ab14d89b1ec59a7c1ed670107b598a18aab55e21a59887d75f22cd4581ca47c9328bc844d92a27d672d4889127c4dc3c59cad4a9d0f64561624e7552936222a921b272229da5303488f91de7ca943ba2a4556677a069b20a4c5369f1de445294c6064c45ba4e3bca5f291a39154244fcd4304b384bbc60a2a1876f2ae5126663030896187b578b748c355a1154a6067c94951541869ec8b25e5465a3e652a0a6e1e4b4a921293cd448e1e93c349487b22e4ef91296084dca5f298c0e024148d27c658b32a4598ee54bdd3616cf742d3e871667c885c153e1828b5ba4493a1a3043fc56065149b7c9153060ac32624550d262a0c164e88a96568f))
(br 132
(k 9 16 0x10e9f04f9328b4ee468db1c406470d20249d1b4c456c56e6247012b476244ad404d703097c5606879154c62e2068f10e478ee2b53f0d31e469b206919234792145d5646eb648c3046d4fc6c2b62a0e643a768f9188f1fc9f2be370315280c8413e369fcaf8dc5e6e0bb2b62b2f45c18c9fadc6c878ada494f26cdb2386a9c4895229c9b4f8ab8b9412944fc54a28c326c9fa0c8e1a254399868f262405490eaa94e646444718aa6d8f1f1768b8a514b2386844a6d0111748e7247e4e9163b2c61899399174d88da6d3e0c75891b445569113b8f89993a2f0109b8f8a9a3cc74364e0a0a6c873ace49cc3e375b4484fcdc2c62e97c348faac32d8e47ccc888ad2ec1d61a9b97c0c9a89b2ee622c6731b8a846ca6a724219633a2e92a1132488a1244ca8f28e87a2433a7a9088da1abb9788da7e629b528539ccc70a524ec345a768f32c5290f439614f4ad4fc6c4ee3e8b9370b33d10f5f8daad82ef0ab2433b0ca9ea6e8689b244ad46888a44ad2ed332f818478cf4f486163bc2a4bb9dc852f878ef0e6438ceaf2169f0579db1c15e914bd1a4fa770d13e77aae2e2064ca022a480a66928f31c4e50e29480a1d1e42d3f3721e21f0125e914689129cbb4fc3646b3)
(br 97
(k 8 11 0x22af94351b1562b6370310d31e469b16e4c42ed2b3f8d898c6c868bf4f2068698f2f4d9150c72560a2bf277cc6c2931198939445f2918614462b0347cac18ead888ad2444d95ac77e9152b4912a44893145447b055ac78292b2442f92aad86893a4648662952a41ed2a4793112d3ac8d36c780c7c2ac8f9583ac8c49d1f2b7c855cae2212b43c9c4ad1e1d53655c7e02254ad26c3989b63cbc98830a232b8aa3e062632f25b2b257270c723e571518e55893a2b2b47c7e0a1461dd172711e22a9b2ee5f0314643c8e1aef)
(k 9 15 0x2dc85a7c2dd1213e957c862a7d824c420b0b4fb044fbe51f2b10d3b88f11e7b63885b0421b593b9ed3f1f1114150d458c53053e09f50be576ef08fb1c49932ef80a1acb0369f31115623cab31e0a23d7f18f2f7bc56561f32d918ab2027ea424d48f829569f20228a8aa3e0a55bbc9d865d2e22265fa4b438c560a27c2faac7ea429980b1e3e5bc65b1cf92032118f1527625e65c5656f78b92f038d1d1e4a48f31e5f2b05f5585f6391f4f0c79791547bbe064ac978ad8fb1c8fa7c244ae4cbbd030959592f45d962655f2731777be6369b11f1662830f47cae0a0e25986f6591f2b8a92b47c8ba9c4adf2cb1fa1be0685a1eb30a72369b81bbe4246d1f11e65838a3cb32b0e256c714d88b538a759854c85df0f14e3bd960e2875990f21e5f1bc7f3bd36bb0ef32d1654939485669186846d0d4fbbc7c8508e29f2461a3e48b0e2a910d444ea2447182a7e564150d77a3c27a8f435decb93853c0c539964ad1e8b0735391e40d1626c609228f95871237215dbbc8d91b4d895c151e9f25691855c851181843a7c95a3e162ae2eb398a947c88dbe515818f94851740d3629f0310f45e768dbe54e1373dc0d0b24229e1e2025729e2e2452185ced6606d2961a7cc6c2ae0225ab33e62e14c67908f98dcec2d848c34f98d87cc04912028935c9ddeaf))))))
(br 124
(br 134
(k 8 14 0x48c87cac958f5839971b09f59c9c619ea5c8693d4b924e43d275c9ea933087aadc87a4e935096249c35987230a744d0732d62619bc89a4eb71fa87a4e9348ca489889c3cf3136579872bac92b1bc937a83cd6e30cf54991446d3e61cd41ee2623d867509f4388f27c8ba4eb33a8931fc8b79a95421fc6b11ba29464a851ce512ef15e89a9c4ad0f89b2c1f4c24692f43cef658ef3cd0f51a6d631513645d0f65a5613652cec8789b23de74f2821aea32b5c84facc5b89147cae4e6188f27c95c3e26f7079d165629f2306f23e56f724610549d16570f5c896c8c47cad8628b2b4a407f82953450ff3995a470f26aaca47158987b86f2bcd7130d62e4a6ef0de0de3da255e2453eb30f71ac93a5a762a42e49135d3c28d865788b3e8b748a26b6414c311a6b3dc9395a3e4f01)
(br 126
(k 7 10 0x24cf71293de2e81cac5455d24e530f043c860e4a61ebb20677929252bb8385dae656c316651e6e46dde51e56156a73dd0f18a7bcac3bd32bb5c8659de59c940a69fa3cdc7b8a4aa3378acad4b3b20648d29252bb83862cac9f13e998631dc9f43aee3646c9598e8d92320658e569394a6c7b8b35d8bb24e522644ad0e93308931669962ae61f31)
(br 150
(k 9 15 0x1769f2dcef095ade027ba3c4ae027b89f5dacc10f1b5d8c721eab7b95341448d0e8f246c7222ab80a6c95a0e9488dcac95c462a16e8f2cc9b0a2cad07479664da6440d1a558ef2ce4e898089b58abc8d915405de2470125255a36bb83895c54838a2927a9a64ab95c051e45c3791f071564551f2b202ef4db0c56e0e41ca79362644d9d60f4710383c3d2b4e91143c8ba1f2b7b90f24687b2caabbc3bc77cc49dd6e1e9b056d033a93a9b2ac9387d3c4c8cb43956499272ac49c3ea62228f4e849ca9a0a4e0b2b1261674b1535b3d89329691db424e9e9d4d853e0a77a4d1155c1e0213aef12f43d9677a6c21e1f4f13609d87c1526558b390f659de7f0b3879bd332b1562476324690a6d3205d8294f3aa4cab3b94f13188cfd0f075dae487861838185e646d2324d2307948a89362656646c4cae5970f1662444e9852a2ac871564c9fd73075d92b27d0f3cc2ad9659b062af5)
(br 78
(k 8 12 0x11b0181abc4d826de717a7a56b908f9591759911405df27252234c64c8774f87726cea4a5339c8c11f5172527bdf65713083ca43045dc068b2b8783ec1e362824ce724068b2b938ac8fb472b35113395b049ca5291136b1252244accae7216e8928b2b93c06270516644512959372b62ce770108fa2cad5e2ac2eac4509629588d2c6033b4d92b28e9b29421c8926e1e95d6428f21878b7959f4266894aeb22dd5e48d363ec06271512b888c74a49f20b2b8985dc1c95a8f13909213049c89394a44f31829f25683aee3650491272c1133a4a5711176a3c861e2dc7d0f3ae90f27c873cea2611669ba571110e5d9e6a112314f1b4fa1e79b062af5)
(k 9 13 0x1374950530d131964542e64f01779019b88ac3c5cc0627731136194a0a59da9ccb3991332d8e4044550580c4d0f47811e9980c95734f12180a623cc79c5c80c0c659df1b92862b1c94a0b0f26a4a60b0189a6c196bb8da26196bb1214c526c5878cb3cc9bc6c29e7687c4e2af5083c064241e3640539898c53dc81c064a236c54060a32c4fcdca7a6e46ddeaf047c8ddec309b27c459364b6394f4ed0f4e557138a91b202276c72ad3f1326644e8e314f74f917445e640c2ec5e032508dac64a314b18981128f89c9e03050ab87898c3d1362bd480847d3c79bd54e12187bd59630c3cd8e47a37277788f24e7aa7e6e48490c3c638b749d1e0973555c062715ae9f44860627e3641d1146d5e41d11243015c8809828f136c72562075d486023be72ab2e626256f724f110a7936f34adef0320640d5e23e4e09b81d74a79362be07215cc0431d6246d3351d8a40d39949ef1392894c3c51e271b127808913141dd8eb112329172244b994c06275d828b34dd0116280db44dd62a5112224a5598f34ac95c04a547c9c4d94e4f852b044ad5e4d90551d373ec051e23c7d10e57a2490a6d8e2249b0899da6695a1c2de42609a45b8bed3c4fc052b9a9f4a555c4e2a0a748ca4c50f3358f32231bbec55ea8d)))))
(br 130
(br 134
(k 8 14 0xd74ac3f9ea2ddaf1f23e5886f2ae8f1fe03132267a9af1b16e2c4b76b88fd45417ac3c899ae778d730c5ba451f271de0b78faadae35d361625bb5ca7af8b142d015791f23e2457643e02d73d85b858a55871f186ef202569eaa723e1e71f43ea230c8fbd6228088fd15629b0e229e225649f8095d4a54954562d736cfc48a220df0f5397644c37c3c3786f358bb4fc9e020de1c4914fc9e16b324e0714fc6c8d84fc6e22bb0cb95a36116cb93ac67a11f2b1af1b16248c9e1629c8f1629b2a427ca9a089b2a6a30f11e0e248a3d3f278fa949f8a0cfe3e1af1fa586bac4a0c7e5647ca08b1a2cae1e4d44fc77a8bd45da1638951488af58d163707)
(br 99
(k 8 15 0x12b202ef13630cb93d49aa229b3dc7c256659366d8f818624d366d4ccb4ad8088fa7c4f93656a342b52d3f63e7b10f40d366d629132267705b97e5a7ecac89b143e90ecb58cc43cc89c052a1e6b107d89b1438a620823ec4e028f10e84b2e9e2c47f097c4caf589ac22d8657bbc3e95ec510ecb0fa5787561a3e5616c9d568750da9326232cef8893180a641feb24c49da391380a22714dc547784d52b35a1e2644dea47d7210e9d0ee93658c512212b3aa4d727aa751e113809dc9aab2489722dc9361cac4ebd52a27c89a3e48aac22677a2c227353aa3e02c356b04938ad898d62570f11a55c4d1509989a4f014e889a6493a561be268d10f9da2644eb643056c4d2b469ad8ab3)
(br 78
(k 8 14 0x5f1749315e48adc5bb040fab78a85bc4e0e60ac40f58db04ee236c12c28dc55ae1ae489eac10da4885b38a951e9f10147dae13e2ec4c5653ed760837b5e0e0de27eb2d78a8a735c4f54e9f52c5c4d8a514a5cb045249557c56564f4a512b2570b928a79eb05156b8a3b0435c9b5884ad65831589c0c889114492b08f95c9d13162d78a888d1455c4e0e1bc5893e55d1c5191335d3e55d65825248f895d26672503686f2ca6d620cb36d658288cf54aef21e4f8771aca724a93a570b468d730443ca70e2af468694f92e8e20285a3c404da1ae89a1e1dc8f93c06ba8d0ef6baac4949fabb273da7cba2e4a48955260ed7304564b9468d74cc04de4b52f3d5132025d91a4fc9e2227b1717685c9442e2f2b2169ec9d4ab3)
(br 92
(k 8 12 0x314f73114ec10bb31495a2e24c55926bb8f97e6226c7ea5ac520230a4c4c956438770a25f49aec62a031783895a4d829517680887b15564cc4b556c5093a289596c04bb838a329c8088d62aad824f54aef08d26e3e10ebb24cc518a7b1762b5265114e8d9892b0ea07556cad274546c4398a3bd17101468eb2b4987527e875dcb60e24c20e879eaed4aa927a4f52726a54cb4939ae0223c81a1e873f44a6724f5ae808ab42e1e8d5388f2547ea6495875404919687b1ad0b938259dc6f1cd1187a358a1314467a8705d4390f37a6576b3)
(br 85
(k 8 13 0x41c44c5f83a9cd715e24cbb23e49ac4be4fd1f2b30f25a8aabd1220e1ae98c1e2a5f0be8f92b8790735d5e898ba548a8c529d821af1588835e231518ac19587b2264d95e1ae35d132f9f563150c589b066a9f22a14a9ec954e27c770c5608a7d262a8f95860d1c87a8f1589c0c2951e4053626ca565883a4c83aee5a11f61a26c513e2f9d44393e44cbeb105f44976a53e91347d0732c43e628892680a3d1aa914a83898a0e7d3f5624ac92849ac6570f20e53c5e7a22ec325b13629070af95c3e0223c35d134c65a4c612890c52ea6ac12963e152b08d744e6b1f2b26ba1289cb451e2683cc435de66588894b0f4788711e56d14a3c4e0e57cae2aef0d744c3ac3e0211e89084b04919a93d529d61645d0f10f133d58a1ae5d29441e2a819314a61e8d1176bbf54eb3)
(k 9 16 0xaf36a6c57c4cd71861dd6241d26256bb20e934392b41d5e9519624cb14d92b1ea89c1cee1265da6d0ea90c126e3e898b16ba7c456562c4c18f9278092b49c9889b9fa0f1f196778b195a0e1c433a22b14dc54fa3bc3be5e3bd011c4b113149c3e562a449bbe3e9b2063bd0397852926ef8fa9c3a871529014cace7a25683a6ccb1de958ef254b383aec87c042c5075d99641d3f4dc7e5a11b150af33926fd0934d8af26ca76bc0c43d3657a1615e5d2026f21f114cace522a4538c15252a49422a7d58842ac436b054f3d4fb5c454c16b83d53653cfd531f060a54cba289f254cb938589769522a9f6b8a5305eb2b153078d9cc2b6124693d2254a1af1b22a4551b5398b132764d8c1296371f2267ea4e2266bcc62a5288d3f41d5ae52cf4ad60c2d3e12da4c4c406268908d89b1487a9c2962a4264a94a1e224529227593c2d6625a6d2026290118527070a2abcc380a6315304608a58584f51552b052645448b058a9f09b244a522b474494762959294448a53ac9e16b311a5291524eb327d8a3d456ccb9ea9526a995888a1e4c64e89b144c4b39393b093a2cae1f011861130924495b0c7ea1e9b9889f30d8252c7c93a2651d5929656a59131d4c32944da564ad5293a2849cea809accb26c578756189b1ac7152caea7157791b4a444e62c50d792a562456614a14e529b5af3d4ad824acd798c2c2b3130af9d48d9ec24a56082949ba7a7c8993661ab4d71370f988d7525312632b88c56068f))))))
(br 136
(br 134
(k 8 13 0x44c77c6c89bdc77c9c2ee568f9de2c44d9d68a1464fc7cef9385bab52b3cc9f25679a35ea1567ac6c1131b58bcc26e020f69b94c0daf3f15a799ae6190b4f9033bc96bcd6210b4fb5d1309f809df273a901206d744c56e0285c9cf546c8c44cea1eaf70f7898f72ed0b939d53e29c89913818438f62bd6c6b93c040ea9f2be4f0b2264bdeaf746acc5891f09b79ac48f91f559d68a7ac1c9193f27f3d5da161e69f1aea98f8d72ec1de876b91ea90b16ba264fd370a179cf5ea9f8d8799075dd14d71376bc2e061de1d53f1f10f0b93889a7c8faeca2bcdeea5)
(br 150
(k 8 15 0x226f7131809ae89a7c4499689b1c80972404b96ba27030b92622664e898088d2662aef1134e8b95d9034ac469332744e0244deeb31e64bc7f35c9f8b8d7264bb17301172f759901262cb4dc80c4c79cad8e2b415e99808bb5cc1d2b02e5773da99012e68ed72ab131012e6562e5ae40480d2e275d8189f18e3aa4c4e901449728d262848d72e5762e53180a65de6d06b967033cc425124262a59ab66e22a59c9e561eeb3898aa9b489a2c84a26ef2ce0f351134e91313289c0d8a7b9070b9839df090b94c956d75dc848392b09b4c956771664d972870bb55b5e1e24c8d2f887404c52ec449473b90e9377877a6d1335d3e0b959996f70b3a29315590f6bc048498a2626ba6495aae02236ab5dbbea61aef30b99ba26f71866b9722e5770727889a12cb23c478bb55b5d6ea9)
(br 122
(k 8 13 0x20ebb35c5d93af309d489af2f13a55c3c2ee3646cab071526369b2924e9268f8a85d98a3cd1b539ccab14e9d90a7c4784d91e6d9e88f5682ad127d10f5588da3c47c3c9f498d732cab256b95dcf54a3dc46e7ea711f958a79fa24658934794f1511e659ae35d4f3d46aa4a98f75c8871965c9b44484fd0ebb5c956a512bae899909767a13ef72570f4e823e922752989a6443e56ab56887a2b2b10f4a4b99e9b48ad25211ee53aa51ab31364993e24cba4fcbec542cd15ae9753a575151755a4ac4dcfc7bacc4ad1e0e32b4d96665c551ac7)
(k 9 13 0x44c5793f27059a464e2067bcc6d230c91a2ab43bc24ceaa92cc58abc41e0648d2177b0e8a206a998cf42172b26e061668f31e4e5253584a4224281a6c7ba0713256294b33bd2ba4a43274e8515162753ea51de4d8d74ae4f3f20613f3b9124dc0d0e40e173104c8b946c9e022eca2c0495c2e062e49b44deeb3ae8819de20656e1e992bc7ba06a559d1440d67099ec9440477a2447cae4e2b33f6b83be028f0c78793f52d3e9b09b41e7ed79893726e3ce0f3584879c950749d3a3bc819de95854e570108f265df034dcc42032b479965984ad424ac4ea951ef377c9c31e027988f91f01958938368fa8f95c0447bcddec31e603da6e7e2dc8f95c0e5240c9fbbe361de89256a3a7e7d55b5eba0e23cbbcb31668b859a9e0e29e062ed0343dde23c77c6c43cba599013bc714faad37311074dcf34785f26c79a3d1626d523cc9b20247de68f77b0c819de549039b8b109fa9eb3032b2ef8d82cd1254a94458b14f9527d55b5c4bd6635e2e41d3735e064bcf309f2ee3f4b0d73ccda3ac6ddf099e8a713e46956ef04ca2c9f2a6c61a56629c2665e9abbe129b1322cc49bbe4e22e4ccdcef84abc23d1654880c7c47cdd8e23ca297c4798e9ba2ddec32522349f8d8a4a8e9bc0c468eaef4789f2cc9aa92ef55b5d5b15))))
(br 88
(br 134
(k 9 16 0x10949c4f682949418d88d49ca66f0d735adc35ca78d8406128d49ca635d473509abbd5e47cef618959de3cd875923e8d947354d9011e7291de81cd44a6064a5e6b76bcfc24c9b3e93b4484d9766ba1c49bcc6bc2c659ae4d8a732c4f92ad726c7e206d78dceefa1af1b1972b1af0b1966b86f4d8a726cd78dcec899de4a996539ae1fc8722d372f2284d996958cb26e77011964ed2f4dc3c819ded746853abc4aa6c4ab5c658879bc934d9ae6994814ca38093f13087b09464abbc8985322612a72268d91b7788fc05469b13610e4dbbe12cb2768f89f8991b8189b25452ca651a242990a519567d77b5e6b1504fbcd096b85da0279c243b8a726cb74ab5cd609f26c3f93f43a8eb2d777851a6c77a1c35d47174a587230f3246bb0879ad158648c8dcf4879771f1221fc875dcd61210e4daa447d354a6da47d0b26e92770ab4b509a08872ae6a956bc1c538fe6b93e1766bc54f704f93f6bc55df231966bc2d0e26ca9136539968b14e4da7c2ed239ebbe7632ca72444da7c8ab5e2e32c6b21648c779972f4ae2a4b0898a87f4da8c2467d458712127d4f9234bc779970f2470346c8dc24db3d7989f13ed720ea71fa35c9daedde530ef6ba8c10ed777b2e6a13665cac22d4e28d3622d970f1163fa7643aec7793d5385346d369f1de81b5e82a5)
(br 126
(k 7 12 0x9b4acc7236ef1371526e4f93577a944f9de21d030bb9e93243bbc4d63e9f0e641e07292064d5de4d53eab4dcc441c83a6e0605f55cac39957074a92b6391f45c8ab1ddec31350c12266e26b0183a562e45d1f135429355dc6dde32d8f09)
(k 9 16 0x60a0f0349c9ca3449c919881f58f1360d7426c81b5e1e4d455a6c5498ec335e3e2dd235043050755cd41567f8396f030c19484fb066a1dccb91b1e26103608c141e6b3718240d1783aac26260d3c47e4e8965b1e132d21e85a021af0b46c7b8ab84a37354f893c0426d3a26e52f78b8255355741f6ba6189bdc8f99701197096384e92387c04203359893b0fa9ecd58309778c344c9898279a7aef29e46a7a4f54a2948957a26a726a2528d9b66246c9d9188d93b3d52a6c1b4af858566466089f52cf6363053a09b989b4c194b5e072512a4ad034d8c78486ba56a90956b94e22d3703156ef196c7468af26c3bd36a54e880a6cd71ee839e64e8af558f34f8f33dd532b1075396313a27e36714d9372771b6bc0c15c9d97899ce54991bbc8992f48dde42596c73e820679a6ccb9ecac4bd3d7791329c79bbc4ae8e4f67ed781c6c2553d2e9033bd1a1e685cac4ad3d2ec5c79a2653c0c27a5d8bbbcfaab12a32cd78b913095adcfe43b5e062bc9b0fa27af33f92343b5dde9d06b8984e9273ebcdde10124ef33ec2596c7ac89d2628d09b7ba0f170cb7bb1c2be262bd4e2748d21ea3c4d074d88926c9512a5388795e6d4da35af039484252a1fc29d3e851568b9e974257071464993e35ccb439966e9487794e5744d9de53cf5af0314e95976255af078d92b19701639b453936316722bc9b2965612aab80846d4e4dc0c2249b84956ef212956ba347785d9aeef819033bc212ef519262c2d74fcdcca1378db5c9bc0507398a313f1347c4fbdc8dc0c81a36ef12a3bd170755812cab80c4c12d2780bbc84a02cb639f66b15)))
(br 82
(br 154
(k 8 13 0x1e73d13f0b093a3d3e59a122cd56f70b9a794e6b92b2251e2ac8f7b895976798a76ba846b8f72125629daec19ec0c23dee81a4245cf3508bb27c22d57211de4587326e85c6d3ea112b1e66bc1d16c13e854a3c47a7c83b5d210fac146887152511de35d523bca74fc6c32d5277aac4f9ae2ecf320ed755c8422cb3959ae5ad3e2c29f47847de69f8da8423cf307547b5d164fb067b150a38f92646d4e2e5761af370bb5391742daeab459153dca7a0e4ed31959af0b2ed662cca719435d42143494d93d53c6c538a123ec13aa3d3efd11f3de564f8b95d9033f5ae3dc751075386b2ecf759d448f8a92cea2894888abcc3faec85853c553d799768b2167b89153976b311b3be2a24cbb93824cda8f17ca79ea7d430d)
(k 9 14 0x11b2370f4243ce1623dee42cf78b88789d8bbdd66425de27411e959aec14e9130b0da43c4ea7cef29cd760cf607251318583064a98c2c5ca3635d833d8181ae9d60c948d91f44cc5de47c32cb326c8fb5d3a44c944f8d760cf62efd0f311b53c5d3e4c460a62a70e23048d47cac3693f1309d1426d8db5e060ab9e93a4c5fa71285662be23d328bcc48d88f46cdaa11163f8d73cd3ac17787b9de4ae068f0fabb043a3cfa8913d5d9c553150b3879ae2a5e65d87f2ec3d49b8da9d3e116599df150931de7f8a88da9e7a9f09f3e87f36aec27697a566d8a89f23e6d9ebcd421274799615e47c2cf759a748588b15eb392a25230d089a1f2b09f4ec5d217b895a7495bdc4ac8db5ed24ad0f1724eb5e433d8189d2ac4ea7c4867a4eacdea196539af17176ef10b48d2b4793d4ae369f1767b895d26163dd0b8bacc8d8a71deb35581be2ed727cb34ec85fa48c8da7c4850328b5c9584dbbe1e2a5ae57446d36ef4fc7c47881cacea46d3e46c448e2fd11b3ac0daf0b0b732c8f3a92b44c85226a9878b326c8f4fbdc242d74267a26c935c87d2a4892e45993e35d5271438f7247512b646e473d0fe136a90be38acd0eb99d883a246baa4ef55aee1b41))
(br 76
(k 9 16 0xb91137b8b3818d71af1b12b8fd14818953bcb35dae60e18e8918e5c966f71563bcb35caee12226b348d072e4839072cd732b0932dd5641c89a4683c0c91bbc4ad1337a46b35c9844d9866baa42a527639312cd077785bc4d2381c26032d0809238785d81acd721235c92b89bdc4adef0325620659ae4c301968af07b63ae4d70d7818af35e02b34ec9493a2683a1e9291341e5a3dc98c3c3de260c2f7172398b937aee1f2d425661724ec4c2e49d918f728e91aed670f18a2cd3a2e5770790bd46b84aa6c57a12ef2024aa42d7448c323cef23612b0163a6e4622e90a2c988bb84bbc2130147857a4cb71755695838f5575210d74e98e6f039c04bb849eb2359bf48392d899962266f1fd366b844d3665c8c4dc547a89b8a8f55dc1e42404f515a4c4f546c5448cb726cd7989ea48d722bcd73d512fd09b35e1e7ba5a263078a8b935dfb171e6839ea227230b95dc1e5a47c95a3e9b0b95dc1cd77ec852a0abc8e4a4c5fa11a9b8acac21ea3a6cad8ac4c26e6220323969317eb5c4044dae43fb5d13969454c62a4c5fb0781848d3689bdc5761f0140c226659134dc8e032d15e61996234ad44c23d1a56bdd3715098cad8648d722471f0f6b93b880926c3246b923e87927314dbf58e21f25454f5226246067a8bb35d0f7e90f8082ba8f89bdd0111f0315707a39746b8671fa929dc859ee41d7687878fd0e70f49d1510143d723f52d48c0d1f230ad899256b91583915485ea1ea5ccac5cc3c5caec5da16d77e8514d787c948395b1ae272d172989aefd809bd6729)
(br 70
(br 148
(k 9 15 0x139869fb0120210b35acdaec10c344d121ae4dc8d072cc1cd2a8189b2268f0e63dabd66898085692ac309d819fad760954838cb26d8e598c722af741c6bbf46b9ee79a0f0d38859a0eaf136c322a1571583c4e4243cc335d8269043d670121e43d366bc0e4a30c95a6c6ba564ad1635d670704ec9351d1e9b8795a16e47a9daf038a88924cad112539270f16681c0447d075690380b0c2ad1229e0643d0b59b5dfb312061fc937e90318e35d66fd0f759a0e0d69d29e470d28e29e7ba6ca791a0e51d6721389230f62269b36a0f031fa48d0790a5481a1e4edfa40d279084794e57cd43791e29e1e579644d94e5794672b38089aaac9515ac718a4050f558819fa808cb879dd074eacd82b92262269b3d96e3f60e16e4d90353c8d0786826e4a96c04fd14e4dc0c26ca791c3444e7244e0707458196c14b626f7137032470d639033dd0720645d238090349d137b97c43883b1465a0e9d3b87741d4f0f10b43883b150b3dabd669110b41dfa2dd7d12641efb518a85690b6b98485a2691598988e3150b34565648c4d8e11e6592a599bc9310b41dae799c45ba4649a461a16629e470d12b4e54759c4c25e9b339e71516624d1612b2b12af38ac1e42f5)
(k 9 16 0x41c6bbf44acd78a8ad35e1a7ed64818c31ee9b09b28aac4da7c3dd3661ab423e062ae0ed78a8569af151ae8927a455ae51848ad23655b5c559864550b47cab6b9843dd365c885a3e896b945fb3113e425134e49f3ce3644d093bc41e273909b8a9669f3cd561e62bcce891ee9b639073cd73210fd41e3e27c3b9ed070e63b8a657ace162cc89a12c7056d45670d7b82ce170320683c858a9104f98f137b86bc2e06314c318a63c4c85ae64218a4aa7c31c8b559f44a88f31d5ac309f8d89f47b5e2a23e77ab4b908f8a89f85b5dfa35cb30755993e8f3dc27d1e598694dc63c4cef5688941d2b1584b044f95e8f91320e2562a7d0a331051a9c24565312b3093690706321e6221eb31515b93c25de26caf59a247792a3dd6f425660e70935d3ec110e197156b844cee12a94790745c90c7c77abc83a2a9891747eb2c30898b89f2a4898f88fa262ad70456df3113e459f49128915acc4c3bd123bd6626c898a8b322eef60933454578ff1744c579de5183c25561132d1864dc545496d9fa4644cb8a24a98a9f43dd27a88adbbc899ae57ace7211e24bbc57ace2b5911e53936918ef2bd6648cb35488986d91a3c819fc5c64eef22aadabd130904d94e5191884a4eef0d75959a461a29c55cfc41ce6950da48c6d30455c1ce6ef036a9e461ec84a3e62608870573b8da7529e5f83c0c53aa426cde20f0949d1e22e9b77847c0c57c9d8a3bcd642d130ee47c0d0753acd7301))
(k 7 11 0xb70c12466a4356f131165984791241c799a5161dd230d1123051e29cad45923035bb5c6090d8388f10341e8f2d4356625ac721b0749ae4838226ad26e5b016392d1074dd138aab60605dc1d156ba2c4db1dfa1265b8be47a245b926a1087509266924683a449aa461dc9383ae61ac3)))))))))
(br 98
(br 118
(br 126
(k 8 14 0x55cac5899e4fc8c2ae43032571b1052ad3e908530be80ab58f1f1165986588f95a2cb39c88b3e455cac87bbc85a1eb339890bbd370fe47cae0640cb34ac90bbd76296b1bbc91855d7657190ab908659bd1f27c8f95c2c4dcab90c0c3bd76506571b98a9423e955588bab48faac4facd024c4f918e45e02cf484b34c867bbc236ef67a9c679769f13e48d9eb3489213bc8dd7c5d936599173b45c609174acef40aac779662cca23e52b2ccef3aa2e47cef5592c4a91b4f8a5a45662c31b77b3d4b1d23640c81a6e9e15a47c6d0b0a59dc0e6e20685a049baa667a4566156224a52c6770f45c9b93b9ec6ddeaf0a52ae3e08f52a56564ac1dc8f95c6df211b3b91f2b8185894a55c7d2340ddec3)
(br 96
(k 8 14 0x414ef32c4f88bb1e0246c4e656c782ac441501639012730577ab42cc9188f95a7e0227e171d14e11f0312d47aa487a2ca39f287bbd562cca712b4091ea91454091e8da7c9094f808429fc99a428d95854d3d2b87aad0e2b4a711ab311e3292740e6e8da7d23132268b8a90810a740d763b1709732ca740a3625c8b2a55646c654fc861611f4f1572b22646cab7794f2181853c8477a570f24e236a7236cb8ec5c92a3a47446cad57137c8a0c9c8bcc42a616879de81a3c95a1eab25689c6e0aa511e5992746d3e2ac8f11e2a58e8312623d1b4f9571f242a711e55ace1e484cf242969214b66e10f358da7c9591b9a89f2a65a2a4cf90aae261969f47d130b39c91e55c3c9592b14e65a27354fc6c4e6568d8ab8fb1e0af5)
(br 84
(k 9 17 0x137031670b13b80bbc3e49387a1621ef92ce032b04db3e0285c7c146969591f48d2b8089f2bc95c460629cb385cdc4b5194848c89b90a967620a2465aef9390b27226e4296c3c52a7e59c15ea404f723b390af9d8cf27e5622719458af27ccf3dc844adde44d66419273ba3a7acb66e49c7ac4c8f92b48627011063b8579e6430b2264edde4bd669592f48d2b4d94f4ac9ba08a533c7c99e9b3c91123f2126ca30f2220ee4dc84f24849bc44a30322619f2b23e9b8087726e072da2a048887b22d2b8091f82a162a313445ee4460612327475133d495a3a89b3e5a06f47d199da94598529674995bd61e40cf916644df244d9f011de7c92744c9b81c468a8f1ea8188f40c8ba272dab87ac4c4ae2703a291322680a3e6633c95a6c2959eb347c9592b80a06ef0cf4f96633e8b139092147caf1668f9df1d12b7c92b59bd433e5a2ccf933e8b1387aac2230123f053d8b320737242ef5789b9ec9b3e424667c7e5b018e9110892ce570f7ab1c7a91d09f7cbd48189f7ca3e6e41487be4cf26c8e9ea8f9582464e61c14b0a4288bd63e48447656f9778369229f3d5211054799f2b3bc90c0c26c8f959218e88f28a9b879374fbe6271b)
(k 9 14 0x89202b116440d6280cd4166f585a0614f8babe02811378189b2be2e2bcf587be420281a6c2549f40d371311381b0c89bd5562055e43c89a0643d1380a6c81abc89bd5662571322703405632d0f54689b2bc4fa1ef540894a6e8d84fc4deaaf4493746c8189716667176cba98819773b8d8cb4dd53ae85d9968a81528c304dc74f59491d3d6368d10e7a85d99e9b408f539a641f23bd2e7d89881a03310fe44e1ef933d3629e77c0c4adde8fc05863e4cf1137cc3deaab0a2c0d369b826d1a55be4469024ab3e262029722414d1a43d12f977abc49df23be1e858a7246ef0f697a6e064ad1f216cba994b32c95c4c5595e53c0e6e23f0b22695be495c0c81a1eef8da94f321047a7cb385859a3c5793b4ad66c787895c143991e63c96060af172cc87bbc828c32ce53030cf5788bc0d664050558b1eba27cb31de81ca4474f54f9df1b19e3bd5e20282c9d6259b1e6a22f0b40c9592b2ceb646d17539df051869884bac4af19ead93c050232c77c6c8292744d3e8b92b12f1326e0647ccb63ac49b91740e26225deaf12340d17989234ac95c063a43dea33c23c9f81cde26b39690b19f1310b405765299f2b067bd62627e95c2c296cf9ac4dee40496a032b87acc7ba1e80b1c33d1193a3e87bbc3690b26313809132ce520b13b95aef0ee0a28156cdc4d88156c4e2303a29531df1b0cb3bd76a511b33e261eddeaf12633d2346cae2ec8ba02531015d9174bb2d0219e791de51464e6a710f7aa168090342d130cf4c90fa9cb68a44e520cf95c0457c0e6e43c4ad9f0113b3d9330363ace4291))))
(br 142
(br 144
(br 131
(k 8 12 0x24c2fa2685aac49976558a92ac3c8de33a959e8b15e136755489726c953bc8b5584b916379d477916ab52d04122b32bd1a2bc4daa5261361e4c146cd481272858afa5a4d5606b9b9734b0cf1fd56408cf45c545052e45c2d4b171220ea45d2c77c6d261e44da541371352d029d55822d824ed041d5172ae7a2cd7222d9e795293d53c55a3685ce43ad2ca59299ca444087955c54809391174b8ba751aa71025c8b9308bb12aaf136b914746aac8d9723bd5622d9ea53c8539767522d2226c8b0cf2acba39cac22d9f2315e1264dd1d9f1b54b0c3c9223bc29d22b3398ab2cd2e254ef5d93d0e64f548a3c6c275661fd574b0a52acf21cd131574f4ea5c3d9564daa45c94e778febb7c8ab2ec54a6e1e33cbb24467a9467b0c80a2694a6d1699)
(k 9 15 0x10b1f287a16274b9809eb574bc80a52409172a57245d015594c15652bdc276034b8b8a53e61e18f0191a6c529fa3f50f9da46294b93f616b327645d1b7c84686f52ced1b879231f31b2629eceefe052bde771718f0f04f933014e86f202995c81bd330163c8c2acb35c9172ad4b0ba7b2c65a3615e81296930ca9ea962e2951b13f237e86716723809234edee13ecb2468da9deb370ab22c26e76990cf5cc2dee2769f18645aac751565c9669926e5ca95fa4cc8b30c27e46598b967a66024cc3986f529721e4a94da648db0df32b145afa8e31e9e22ca92cc9f2bc60d3ed62a4b353caf18e9fab89f19f2b28a9b26e26c8b63d3dee27ca28af106a9aacac4a42fd7e960f231d529929e8e9b0af27e6e2955626c5591a7d63d3df24ac4c93a631568b14e94acc53a369f0af4693e55b1c878de57853d1d3ea97ac4c558388ee8d0bb5c9953a4f491933898cf2ae568dd55522ac958534ad1a55abc54956c31328b93d55a94f22a527115b0ccc264b965c8c1564ca5d72578ab61cae024ed23053a4c995c95e52c6c5797252cadfaef))
(br 126
(k 9 14 0x61932b92bc4795e17461a052eab10539a36558829cc57a04ab2593106f82b0572a522a2452e60828a0a4b52a7c5754f87a0e1726f29e8108b24662a585867d3e460993785cd3d4152c3c3a9324ed3f4dd4f4084ea0471172679e49152c2e9224a9f1224d89186137cc5015ca64244b933a9656b311f12f2b5589722c9f2829d6089b46c3064a935c891a57411568b40830ab4b326248d2b80ae532c70951829f3489f28299202a0982952e89f14e4d97299379010b94ac1c29c9b41e968db3c52c975cb05261825993e9d2ac4b93f1b12241d3760b3c60ae54a42c59a151525c21497598976091f4dc4dd3e2a5054b4e60e4b139539565998246cab2cd2e7707ba02b34d9866114a4ad66217398382fa9e9760ae503170e215e55a54996184aaacc320293059c3cc257602995c82ccf3310f2a09c54a24c9f13e29d9e6908db3d4e599d4398b937a469913b39a364ed1b67a952229cb32bca792e8a891d3d2bb4a944ee9e2cc978b8a599ae445439a965626646c340bbc17252cac91a56b32564ae0e9d1722ad1752cdd0208155b0c214cf166614da645592ea50921054db0cab2929930ae66214e9312b40aac5395632d074ac965ca9582f9)
(br 96
(k 8 13 0x63b3c8b88b205f2117013e58eab022d5246d4ef94988121ef913343d0243d66a711399a1e8b5591510b1b14e7f14f7cc3d3e15656a2c4990f14f4b91667c4d567d63bd408b46b1d5a53863a2c7bc5d662cc205177ba36a74fa4412f175989729d9e20a87b1c82be43e52b998cb8baa48b91b7ca9d261fc4295d468f711f3310b0f40be44cc7d4b91ea921eb355ae4459079f829de60e647a9def354f8930de971ee82a3c33d2e4788323cdea924a9f0cf23e164ce2a8b958559f465a0e6f27c8a89d2ac8f99a2c22d5627c9ea2a8b7989ea730f4cc4fc6e0aa77c91b12641d2eb914e4189f65a74458feab2169985b2adef5d23629ccb41d3a116a755c562ea5)
(br 138
(k 9 15 0x2bdf28d12a2ccef0ab958c39bbe62280a646395631d665384fa2c3f93e9929d3641cb311aa7578ef14ef961a048088ba7cb30b2ef2542be02f9388ef15ac716626d4543c4db1e9e8b0fa52a647c8f9959df330f57c8ad41ddea720e579554f4c743d371740a742bd3e2bd1a2355626c8bacc1e6f97a936a71668b87353d8e3e50f77abc31e9e0feaf8b94e9f14e22d5ac30a74d95e3bd8630d160fe87a6cef79aad022cc1f27f5387c9fd56598ad1f280acd8e9b11613f4dcfea77cb0d32610ab156951861fd0f5590f52bbc8992b7ba1eb3988c30a79b88f2be56f90b644ca70cf4f87acc998a7a795e3e586ef29241e9699853853bcd374f87c5d024acef04da062e4ddf251caf779fcb0ccc5595e0c395abca77c840b0dde59d1602790f399a8a22e77d3ca2d261e1f5276390b20e10677cadf3450a73bdf3331367cb1ec229f2b3bc7a9df330934c88f4094b0f1367ab1e623e461a04b0ccc44d1f1e7274088fb3d334507d7c83eaac9b40932c78089f0f94fd2b3bcb663a1e991de4dd1f41cefa2b0c95cce22a9)
(br 150
(k 9 13 0x25444556639175992ab90c75c8ef445564050f22280b1d669911730cb97b8af808c77a861bbc3fc5e0e3dc7bb1c77a2f0f59a045797222f0733c45a2eb334859bd420a80cec88c3d66b94c82fa7c9b08ba6d2e45e0e77aacbb22e7791783abc459323de2eb340a744c8c745d362562034f77a7d7641c0f68b6192e30c9920576ef1164b8974c9172659ec75691731c61bbc8ba7d5e2bacf22244d0f256aea3c8092b44dee9f3bd029945d6691049b1e62136619276118e558ab9992341ccf4acef61c0420345398935c89355849c058f4122677a5644d2b99c44ea04ae034515e4dd6e821e7014169e3de2e9f11e3de2e4589f9ec5791e2fa1f0709217e663d58e973eaac3be027a8a29249183b0d0230c8393f33e034520a33e025b09f9ba3648c8fa2237cac9dbbd1e910779ec88b2d2219f014db1c3993648d115991f44d0767c3d32a9)
(k 9 13 0x2824894163c144dd0247d3748c2c2cd024c9f30111e19e8b23e6e5c87c9dc8f558811134dbe58ef70a732e1644d2b5060a7cc6c29522296821f29315b3dd0b18e55bd4be59a0467972a598c3c3dd07959de7c852bdd073e502524c73bc99916539194cbe62220499166265f2f78086794b0b41c41cefa0c3c4f88da26f94c883cfcefa08ef1377cc6d864dcf999c44408ea679324acef61c055212b1968da7e163be1ef30994b8ef6789959c0477a1f07052a9d3e33cad63867a2c23d3ea7080a06564952313e87a06929959bdd234505593e46d7455cd4c2388717c91321eb30f589b1c30e0eef15e2acf353be43dd4e4f90b4b8f7599f283c5d0227c711418787ac4c59a2705639077c8af77887accf941c8389727d0f65a962e814e827c932ac46cab99b0df227e32e2e7d1c54b310ab20e713a94b4122e82852c2c61c6cb63e68a26e89a63173bcf99987b9eb134158e226a7ab645d264cd1f56d565f2cc7ca7e8ba961e815488da9d1319e89a0e26e819faa427c8d294818787524acf7bacc136cf7b8cf102b38791382b1c21e815394a2cd1382840acca50b340ae444d66c77ba0f1711b83899ab66f24c8182bbd2339))))))
(br 126
(br 82
(k 9 13 0x1254649c853c0e333b13f49616918a7a0f1549413653d3e77198191b4942ed1b9898233de291c55de2b4f14949dc644093747c8178ce62f59246304f121e8da169f156478514fa4e5626e9193783bd485a373b9084ed7695c6c2373d3988dcc5770f7788141cef4ac9c8b33bde33b8bd0422e819c9033bd8629f030a7495666588127e3f1723e92bbc9c88fd25e245ec242e832b9d90b43c478de21f414f90b4552b2b045cae2a256718f8b987bbc599de539864550ba7a4b0398c1454d41958a78d95611f4f3bc4857648d219cc1c3888ba048fa7cad86485251771945c8b8f79595b0de47cacef87859996779bd7753117506561e4712c4c19289b2cc4f976cb10260a9e324b2061031540d174f91740e5620465a06c12c61e1c445b052114f819de675dcf676414ab40c55aec4cd1b43a0a43d564b119a29573d11b3be564650341865c651b5dd4e622426524a98c1572f9)
(k 9 14 0x30a7cc721eb32169081cd030f48d2159bd48b9dec318e59877254ab246ad6188b29c2428bb3d4eaf0ad4594ef510f29f0145d4eb91077797d95873558bb11b3b99e915390345c1e6025f1de81a2f7d5c92340cf556b0d0240c56b1cb310b48d66f515a3a916778ab2b4ee1de91404ab2b59ec3083c0c90922ef1215d9222461eb3329472ed0f29f0196ae5332920e0da30d065646d2981853c0c838fa29cac8dbbc8b895246564ad365388977ced5e236ef2470324a9ca5b174a48d94f83d957241c83a472914140845c1c4193980976b3170919de56203590de57ca60f0323e297598b88720e8b91bbd86b110f6391f09363c3e5612653d3e064acef454b35788bacc47c4e617174884aac485a0485accc1958c187d3c4ce3e1df3310349d3e1e31ca7c0e4b315c94f2b3170b94da57031722c6622971747eb2ef61c1429d02558ab448a72a630aed3243d1b1451941562107a09c4a0a048d87d95ac4485122566f3884dc5ca7408ef26ca758ced5e132838994c6368bcac4ca0e1de998daeca7842a9c2050a30a66630f25253e4a43e63055c91b1235dd3cef1629c91b48d77070ef5589292a7726c83156ef5891b45d055ccad86f9))
(br 150
(br 130
(k 9 16 0x2acf12a507152264a95052563c7c5484caa58f0f29f030a9559577892b47ccb63c5c92a0223eb60a93da574f4963e494a7aa4ad77895a9e9945c95c95672722e45dde2cd1595833e4b2b938b35642053a2c552789f48ba469eaf152929338f854cce1e32e2e18f1f1de8bb2c56cde408c14991f24ce6305972b9388bcc4c122eb39d854898b2c9963c7d1720e51d6624cab60c3e9eb91525998e45d4f4f95731c58a44d612335122ef0fa2ccb12acd64db1eb626aab05341e6ab11168ba04fe07d63d3d9e2449d2e4c715ba4a9e818783e9225ccd4204458cf3ecd69ec780878a2a7f0c7548975895e53d573309f7898e27d1b31d525989b0d631a5cb35c8888ef409fd575b0ab2ccce4795fa49013069ecf95878d0478d3c78c5c1bd0219e9d34abc504c75485b7885599e814e9f431e6619ec78b92916240bc4408de1bd9ec7a7a455b1325687a3689889d3c8791655ccc995486f060d4cdf0f598cb19f1310244de22bd2217f8fbc531549f4306268b63bd4458ab4a8ad2c4da2b50315656bbde206d89c0c5897295047a2d5aef4891f41c95c4c3aae44886f4492641d2b44d6220f1b44ceaf10ea9985b3eaad52c3)
(br 136
(k 8 11 0x1de7d18e41e42496069910724aef3eabc22e9b4291748846cc72e62e9b3690743c4ad37414cc4ad0732d371754cc44fd259b93545d964050319e33c8f57bce562971777c9c4c84dc5e0e4cca8951aac5d5a0af1fe2e4c8459fd335593367c1e562a53340ca099f2b80c4c3cc33d5633d17078b8908af488bb26cdb070af799572b2568086d56c4e06112910919a88524502ad2422ecad40aadde07327c1c83cbc89a0eaf099cd60e4062626c7795b3c4dcab4cbbd52c3)
(k 9 14 0x13b63a562362f132561234e5e28d8bc1c9298655932918c11b4b39d93753d077987f15ec72444d86f2bd2226d134f8af26de66d22891cac89a2e8322683a451b030f38792b83895a273b0c7a79872380892a272f18259cec61c8e076512b7a85ca26b3166f5878a2a264e973218389d18461a26a980878cad0f11395a2f070b95998e25d2341cc72cde21871f18f1341d530158d0441d62226c7172ef9990f0569669146c4c23626f5458c73bd0340420683a1f21405729d093a27016390777a0653d2359a453227283c4e2e0f140a423689b48c5c4695a44d5648e02ef14583a270361ca4558f1244b96190120283abc2ee0e121a7c1c55c7e02b91331fccf839ee4ec20e7d548b930aac14d52cf80c4c5599e19e8b83bd48186d2544fe061ae0e91578f12155640c8fc0433e03130ee2ecbe1d4672459f07549070f333d521decf48c04f556b0d0211580a0eaf1034881f557076087d2460313102808cf488ef227011214092307578ac984839def155b0c838609f4c380ae490857b1c9f2cd2283bd51a0c322ccb9b95610a549f49163c4c172b39b8579734f30e5653c61a9f1589c0c30e3e2e4a08ab31e9f7f0c72ad8230d9f6b13e4d966cb89c041f54f5c86d4cc459369112256d649b90e202a967d158612e5f1bc4d8d6af1fc54966cf89c1d6335)))
(br 158
(br 122
(k 8 13 0x558a5265762ed4f072230f20a4c90fa0846e0a88a2446e0ac19a84c91b53c46429f0f104fa048d789b61624695bc6224462a41e425061eb31338a82ee43079a92130d330ea99986f18891f23f27053cfcb69984fd3ea730cdb1b11f46e7e576570f82aa48889994f390ab2a4af9b8932a5732b1724eaee0e19653a7c958ab659450da3fdeca7c8d3353bce2a2bc9b2cc4cd14959155998254a3c265662ee0e9d07195aac484de4cae422c9b97a424ec9b4c43cd368191a9c549211f532559215cb2e1ef9)
(br 97
(k 8 13 0x8bbe43cc99c1d02444b126e4dcbe53a048893717ca7408a7589b6061079aa05050da22cc3111021fd56b177911222810ce2ade6b17cc5429e9b29c52bbe06156529e45c9b5f2272958b91f5767912b529722e5766d83c8415656a3c48d21a7a6c91a9c2be422b43aa9cb136c1e06094ab4da2ae43071565895b0577bc429cef8193729d450789b66b1526b21839334842ecbe57895aaddf0326690bdc838be4ae5e579de67bc6222e4a74dc5799f2b242888678abbc3685ccaca2aee43077c93324eb90bea8a4f1b24e1b6560eb2b8dbc60aa9)
(k 9 15 0x1671548440d0282bc4a2a4246e1ea920a7c8f987d6c58903549e28320a7c9323e442a7d56588f721ef941552cb11740e2a7887ca074546cf1548f990a9c40a6a1e68bc6cda1e4a99328b956f99084bb2c4ba9c90a2c43d1782a7c4192153d4f0320a90bbd821bc559e49956c4491ecb2669091b87bbc4f9c41371b8b9b4479072f845df282cad0645cf94159646d21778f946c659deab879f5522075111743df223e58aa30f46e0aa920a7b8ef3e423e0aa98784fa0c92a3c2b51e8793741a9e06c110f2eca97b9373be0613e53c0c779970f7cc8445c6594f357b89ba0ca7a6c516b2b32fea7ab2a781899a1f532ac65c6e0a13a53a2f511365399643d52b12fe539972111e27d961f45d27c29a054ec17cc56762049ba36b11f27926f211ee81887a3c87a2eef4ddf232e0aa923e27e6e1f282a7dde43d05658ef40d053e51ec11194090b40d82a08f34dc8f1328bacc79a1e8bbbdf232cb3106599de3bd1765a0437b060a9d93a948282c61e8dc1552414f926a79a049b93653ac62a07d4694b030ab27cfa40d1752be64240d057884960af11527ca3c7c92181cdc3e505ac86f52acc45517ac887c5521528f9414faef93829d5223278a9d031122a928a788a9441d521f4879e6a7818a72227d77ac4588de2770f0f2428814ebcd4e23321444faf9a2abc0f94cc453a10e559270f28b112828da1e21f319cc15520a752c0c549334b887a9d262cd1a3bcb310f52aa53b0522e87be5822c4779660758dd5c1d6573354c14538ef3ec45e242c23652132bba0c1c528a7468a724683a66530344424cfa25c8722e9312e7d548a909b8b90f45d0732d0ea53692b1ed074e9172069d21e32e2ec146be642b9)))
(br 86
(br 122
(k 7 11 0x20a88a751511e82b04a0a2282bc42271b60cd48c89f9d453ccca2a6424c8b17caf40b0e2223c9d14e61c6c98bc60aa90a5415e22948187878a9487aad161234521f154cacc4d44699f29898a90cf89ce495a3e89b043e860ce54189bc60a33c99a2e22c7)
(k 9 16 0x11341c09163ce54589bdc30d6218745548af44cc32c42f94e47a952227689a958303081b0c2bde63cccf61aa68b110814d8815786790320ec333e8a810619968ab10b340e528d4883ad1448848c9eba44c678cf61c9e8a815488d1231360c042ac85a7c55a2c22d0b4fac48da6e3dd8e8d9a894917888f322ef740e6b631172f89945e02b30f140e529ac4d3619ea722e53889c06ce40d019dcd429d024fc443c9e28887f4ccc79aa355e3bc2360729206515de1755223cef45c441fc491365b26e8b4088b5884907f55892ef22d1b3561883c5cef0458fe4940bc442d023cd172c5e26d2d245ccf5882354e3cd164ce2e813c89f22e3bd5679a2d83350f114e61a2e78a04db1152c549383da449b63a36123270d248c4d3a46c1f59ec718621e8b8cf22eb3166ef93d4d0230ca547a362c4a7a2ecf2cd8e91080cacef0b33bd9e919388127c48902cf89a767233c8d2068111624e2f2714e3bd03478ef22d568da958223ea5256778599df394895b47cef52c9c2946d95a0e77b0c95a6630e522ccaf30c4fada7d09f1b61659a968215e812fa7d1622cd029110345d0227e1624566a59cc4c1172d966a522e45d669123e47e2e59a6d0224cc35489f30c85966a536cc5e22751b3c4a7b1c45cb659840c5c9963878d3e269b13e3c9591f55231cef2771729c2758eb69f502af098c5d0222c54d16816091707f408f3497888b29e8f46c5262ef136a9447879292f11b5de2ac77bc48f45845926f154b0e2b05))
(br 78
(br 122
(k 8 10 0x95a67151666385dc1c3ea1e83a96434114e0cf59a051648533290fa2a455d051621e99aa487c85324fca94854f111e21bc8b9c82667f191033954845933272570f598c1117391134e5822e88d8c189ce5035d63c14266224ac9f89844e229920e799374e53ea78d81ed064fc4c29c995dc1e4229c133474187b4fc4c2729ba7d4f1b133a7a56f38a81748d30d448cb04a2c4446d4e4cc84b6a0a11f13aed061ef9)
(k 9 15 0xb9207130cf202b35c8cf2ce26990cf132b310145d668d93890bdd033c6271111111b0157890d0460a35724649b1662355e55cac8d95e3ea7e26f90f18b9173c488bcd3e3c56677951305118191113e49a2f21232c17ca9426c54a02205014d8a72acfaf9898f122e1e6cf53a05110691f4f2184818c92b0ba388a7479a51af95784692b40e328128a99b049da568ba66f107b4088953c45ea32b3888999479c6582f94454b151257884994b398784051a9b11ab33bc2ce7222eb378a2b2b14e37932b910b9c8c1246323c64a22b2b0f1a4a831f11778c96baa59d895d04ad996778879f26f14a8b95ce45986f578775c878cad4b2522e4a69e1bca53c64a3bc65a4a306032b2562ce1665d3e737d2567782e8f949c0424d8ec15c91f232cb0419971936b054a08b917390de47c95832b24a9cbbc3d932b348d764e544a8c948d9074ade341096378872e4ba21cb954855202697c8a720c959128723667a6c91408f945d4b390f1a490f40cf1257159d89f0e23dbe4438877c9746f0fa8b90f244cf53a0478881378f9123175390b49d16a59cdf495a0243ca3a7c32a564dc04d2112a7ce454cad011e280a6c4fa02afac9013c49ca04fa3c47cc04c15c87b07b679bc59982814894109f4e52b45b0481a728da444488dce52b4f922f152d762705))
(br 70
(br 138
(k 9 14 0x1391eb374ec77a067cd3c24ab1262a74d8819deb16193b4dd5e4acf3529b445d039d95e3bd034d4a5a6ef98992b25703101a5ab2ef619ea7f04dcc6530f159a78fa184f12cd361849bc5c789f55e3e5eac724a1e62e58881c3d215390f5993345c8921e9b1e687c1c4d8c13c69f3b529371664dd3d5e3c4c715e3e4ef485567894c558fa528793c55e890ab45a022ae1f071e227d013692987a422658e9b8988fa9e404f383c5c404f236c0c529621ed5e1e2b145956ef618ab27c87a42b331c2054e3cbe5eb6d098cae6a06155caeb21573580878a9c30a0251e1e0f23bcc722d833541656ab3e903484c71e70f13e4850f949210f30f558b3485e243cab63c4d362048283ccd60279aac26ca7819deb161880d3c4fc4c95a0359102808c7789a463905102f913b95a03353089abbc80be4f27d57895a9e46cf1589b4878f1799e432cef7988f204779968b9587f4fb054b5d)
(k 9 15 0x41d132265797222e6195e538a745d672916648d072ce06b948c0483933898b315713166b980b0483a2654e022e5136090129e22e9646e730720e898f742e9f0348885a034b253033683ebe50b04fa466e46c7b1366789c0c2ccaf0fa53c9b98aacf260894a6eb3488b3166679e46d3057301aec844eca8cc62e12995c0d0141d861230b2462bcb98b92229cb936c069e4051722f3b0778dab980d3c242ef4de060cfa7c5e024dc80c860ec3b6857c2c85877ae63e156579373b19e60d3c95a9e4dcc62f01aebc4173012c66a2bc58c4df20c740ebab124631cef679672920229463ace073548826d23031565cc051120215eb936be64213e29e95cd49a9f27d55c4c9590f0ef03256f955ae48793e21681a1e8f11e8da7cab95a958226c4ac9b15e5585353887485374f9ac5c26d2b14e2429b2cdef4f9aa530344c59a271178c9426e9e296567791b31e2659881c942cc92a964e24a9cc5d72173254e52913f1b89d75821074062e22e99cee3f351872923e89a2f31089a7c81bcd124ed3f4d935a7c94257173bd862cc59abc8f8b392a96764ad4728f2910b4b98222c9f5289159ce6275d78c143e50f2444ba966d90827e1683cd4948c723e8da7e6a13f1190db5e2f5))
(br 62
(br 174
(k 9 16 0x609e21372b257031e301136bea324ade2f32270b8aac425703609e2232a91e287c85ea20679ac41066258aa44acb63fb0447e2e778833bc419decf95bc62aa520679a025395e484da0af3299f012071948813e5599f138cbdc55a2644e32f51e66191555893c7d9e49e8301549033d5823ccbb245030b690a2e8fc04af26e45e0281b0c67bd5e212b8a84fa046793eab13ec789bdc1b444d3e618a983030a6988912a59e1b4a98a9824548593b8ba3ecf78c05621765cc84798f740cef909e422719485ee4c5137aaa48c91715633cab47cadee44dea2434f4ad1981b047988323e5627c7988395b3e1651d0b81bc54b3509f9ba368c846c58b1d0e5599f39406261732114ac1929212433915290c3dea4bd3b4dc3ce5e2a7019bdf4579014855246446ccb4fcdd625d19e44d3e79a033503ce32a9588812ae4224ef360a962af912e678cf58885a3e8f2029ca8248ae49d9f2c72b64499e2c54a2245ca96830f09cc4d6221f1f4ac4fa562261f13a0c6d5244c6399646cab226c73389dcae92b1256152c79ac062a47d2515b4cc45c5656c30b99fa2a47d2b52cec29d418fbd412ca59590113352cae829289713ea59cc4de305)
(k 8 13 0x9cc048983ce83474e63646c808ab33e731360be49985c94518236ae5770718254c4e822ac40d075da94f32110b2668f91f4cd77075288b95f4f22e8fa6c6195f0723e29ecf41e2eb18091f41e22f12721033ca945597280be6421de81a958244c81cd4a5445e3250c7b49e226299bc54a1e244cc3588559e4a79de83bc54a4b0f341de213683bc5020a64da0ef158b3e6a5a443d5644d9e797c8c31073bd86f188c5463a5e998c30c758853d52c780c4e6a23c9994787aac4db1e6250441e83332368b917a788bd3e0e8fcd49fa6b251338fa26137018bcc5e305))
(k 9 13 0x27c89a6cc37b88ba7cc3232a781890a7ccf2767999f0b7a93b08f5488f5788f32c5c94d4f4f15e54cac8ba3e899969b80cd43d54e1023d642af4484da057226eaf44cc3126f523640423d1b53a7e273554be4609e227c932529b0ef3ce9e958f38c8f9618f33e5294d9762a09f89be4196c7959864dbdc6192260c0cf10a245c48952c33288bb0de3019aac40a778d3e1622f4f819f242c89bdd173cc89b3e32173211177b9177c9194ae06c129ef19289da2f0323295bdc46502f329e67879d3d1922f2b7bbc4256f346d624091353c6791f2b11e4da56f778d6411e814388179be62a42d191022cc41cade3151e22e4f143e434111b9084399ef185cd48d88f879e6f97aa944094a4a495c6c57b1d6249cf521e8f13389941939eac718629cc389853987517ac6d52102b323627ca748c4c93a36a51666598e040a7e6aa78dbd5821371f22e92cac2a4a595b0c2568726c92a456211ba0cad254f92524b2b52c4c29d418fbd5e305))))))))))
(br 86
(br 118
(br 96
(k 8 13 0x40d1718f1f22e23e0626a4ed9e8f63cdc2ad1ba289daac63c9d1b9a88fa6693d25378abbc4dc33e131b206ab9a867956efa28cf40ca4a8aef8ac4c7e9031071726e77ce6124c52916663c750a2ac84b1c4be12efa292728b1324e899643be4e47d1798931516268182859c2d0120233e6e46ddf092028f8c79b90517645c05df271660fe82a051b5899e1df09166f740d57139aa4495a0a24e89a370510f67a0b2b23613982cae1e5f4f92326b1310587cac0752f8ef2b87aad6608317e3f051418fa56a4c3d8ef526e116a74091311f3711e4dd1353a06062133720b1323a7e99e44c8382cac9594e3f66e8dc5d3e05593f1fa2a7a2ae929bc25dea50cf849094163644c8da9c26b13489fa8f81881a3c405034151f2b1221ad464ad1b47c7d8e404fd2270514f48dfa31c8f82c54116c74de4e52cab8f8ab89c25dec3)
(br 99
(k 9 14 0x276489872340c3193e40d321d58613548c24c367c6c9da06831ee22c6b33e4e2acf743c87b3c1fc6b4699e2a454a0507157a881a252311f1533d872b20208d8a99f3b41855a033912780a0b4528b0948847cdc48a5412e569da0c33d2215646a450f9c91154854a362a5f7a9150f6a92444a922ab2462034b35a8c488d69587b8da3d871f0cf8ba1e818fd0eb090997ea13011017e90184b3e463dcfd1ee405fb231ea55a5c4e854a05eb15139879ee274f58ab3e5627217dfa84cc42549cc05fa2561323131405fa84b3c232f527503158fa6c87897a1e12c7b67cee123dc8f4bc84c3c3dcfd98a1280b3d361228acac33e570f7a93b43c1bc7b46c0d5eb30be9d8ab878679ec8b9389733d0f1024b91b1332330bf5154d882ce4fd4548aa655e153014150319e4052933e46fd206889631561935236972cc5995288963150919d8918db3e12ef)
(br 97
(k 8 12 0x3d4a792991bf420636139515ea810a37a92a24697bd516618a91f2b69bc6c4566a22e5f1314a44c8c40b3e1222445a952348c3429c8f8a891246fd456560afa2a4446d1f090424c27f47c566e20aa525e226630904599c7d3f897a2cb71589c0c86a0a81867c050540e722c422279a2c0c28d6250c362a1d4ab414558ab9ba9493a5e99855a04b622cab9bc54206664d44d5025b89b3e1222b2b10233d159cc7c16d0267a53237ebbc95a2284a061de0a27f412828ad7c9fc161a0f58a98c26ca39185b146f58a9d5021334dd2f77c249ba0b1b23624c9ba291b51c359ea9)
(k 9 15 0x204a524689bd44ec4c53540a6cc30909d93191a0536fd10243537849faaf11744e6288a021ea57c3444e1b095084468a3f6629ca948abd48ba460df4589c2489abd02851ee7ea3a43c97c4d5e10250c4c50bdc97a4695c3dea9d097a468184884a061e10d879ed5ea904295313a292b878466771723b237e9373bc559232cf134ed033584a446b81ae9d2a6930f262274a92463b0b12987c4d662cc59a7459848acd4a2cc4c51d30a55aefd11335d3a22c9d59879184b14ac544b96611ed78aaa65610b938458f2a52be2b370ab52cac98966548ab8483fcde2a4ec4e0622a79059a85ea579ae9d0ea82a2a7a913579aea91279c92e08f93a2d4a4ac859458fa6e83206a735e7e5150908f17d3a2b9ec7759a461ab721a48e06091558811169152c3426647035389705b42e625f33c868ee2559e254a92fbd428a9186a943f662918a92562a20495528952a59e9b959153f4a909ca463648e128a854d048127294a44b187c35ae122991068096248d2b67a745083d906915290935d630d12f43ca5378489faa52470967837c3dae40c2027b94a5f0f57a05662952909d3dccc8aa530314a455af2b0cf84a2a0cf80a468a19e91948cf2943d94a918691533c6b9227b4ec9c67a2a122a50812849184b3c8a2722be8b0d4ec6ddebb))))
(br 130
(br 97
(k 9 16 0x7e89531e2a611de638b14a92720e67cb54531e1a852068698e6d1de47d8ec124e3057233d8e41c3b98f1f8daa44354f5894e1aeadc6c8f122ab1de29e7ef144911272b11565d9518da44a917653d62fd2362ed0195822c932faa4ef99bc60e42444917a8a4501256244852ad0d09b244ef1b146c79aac448a1254c459e49d1b4ac4ad762ec7f544898fa03590f1272b923e569323646c44d8eb199a3e47ea211f2780cd5823bd392a5093c42c65a2c5fa28b0d3bde23c5530707798eb17e863877aacc79aac5114290154b3c2574b969099c88fbbc479272ba29192370709323e8b2b0a931e9f1f9ab06f24519e09b3f977036b8bb45d0d8390319f1722a17c7f6787f5dcbc5dc9c7897733778a5c349b21abb0771fdde3f4914aaac55936c78f863a0c4dc7c2dd063bd164cd1f20eef3baec1b49531d062a4c745536cf0671525f5c8454ceef2bde2930955ca1a3bd5633cc1639fc588b14fcda2c49c9522c5e29308b78aee0e1225591f2d15e47bc51223e8f1567f17247a4d8215663cb59e4595d8c81827ea986c6d03538a78bb29e7f036b91549c8ac0c5c9e333778869568ad6cad85b94f5b549573303aa9d5226d8f1b8f83fc34ef15663cc4a52064cdde4cc63d3e6ac10f12adde26b2f53d8f1511b4349b548ab7784d6b62ae9e8d29e9b63b3e265b11b6092d3c61a46c4457278ccc8d9731f5488fc2489b058ef5)
(br 132
(k 8 15 0x6795e479571985a36a7236d707d8d95622a67a169f609731323644d56276830aba7a9c55c4c78a36d76090b47c44e168fa941fe162ae3ec11368589b54b3d731702da16c15391b08f2e617310a79e88f85b05156b8c1456270322613e6092f1f5881568d23ca7861ada6cb60eaa8cd5eb1367b1c49d2f45d0f0c79792f2daa4a6a67a3c4d6230444d1e78a244fa1eb18590f3c57622e93c2c9aa5e15248d251e245562449ca6d8f1367acc47d625298e47c47de2892c6a55d86b94b3d2669eac48caec3d97655c7d822acf11aec113658b1e2a26c55c5ca59371f0f62e5772709b29ea3aacb713678b11e2bb09189b3d66ef)
(br 139
(k 8 13 0x2ad2713b1322a7ea1e204ab454fd52889a055e274ab48acc2c4934ea36404678ff135589309f8599e47de28309f8595713156ef05f2626d16de222d56a7528294fea32368fa169f24c4e9e28da9daec119e1fc3fc053309cc055e4db3e5607f78c0499b3e26156912620eaa93f59e8aa6e3ec7262609fa4e4fd5890744c789073be72b19994b4fc41cc149cb4a7bf63e20e60ce424c8af1808ab12226d521acab26d0b39296b1cb4fd6784c8359bc9358a5cc110646d264db3d3a12224ca342a0467926a90972bc989fd2a24d52f127a4f535a7895a0e819cbf616b9)
(br 153
(k 8 13 0xf111b49b045596e9122a7e88f608b124c8faede2a5048d156eaf12210f46cc2936091d788cf2ecb1214f106f49b0433d265b85d37a765a53dfab9083932bb7a8a73c429e3678aed221770744c5bcad5e20e930a73ab3c6796e0f6b7838b753cfc11ec112e2be0e609bd260ee9323d9f2b5caa4229272bcb94e8cf7a8b133c9d16e1ee7e9898267ae467bd63e3d45882fac4af8a9824ac17cfaab67a7626c718e304cf17667c742c58267c4d2224c8aa0e8131d5e5284b16c4c893d6d26244c16789924d3a7b0f61bc931ee1e33ca58eaed72ef)
(br 83
(k 7 11 0x23e898d78db048590f4e97223b0b788b98d81d5731b9aaa42528fcfca59d8cf8989ece449aa45c9ae4894abb226cf8d86ba271b1454fd731f14b5163f2f78c3435e5e1af4b8f92987860c3e7629494b04f145626ef276a78c12771b1832914f43e17316b9294562703)
(k 9 15 0x78a2a43caf1fd7624c37aed532b08f5295e1dd722549ea62b96ba27031221bc78902af5dacc13f5dc75e249e2aef03bcfeaf26e2a07f7887f8acad2780b1c4d84ec4d3e163451629d1014eaa44e90b489622a49780c356e0973bc9d3909733d073bcb4f1217030ab25c93808ab25d9eef19ea95c889c5435a4e8f9158988a8f69d87c0489ac493a3e20258cb44d93b159593913b152032d89b3d8e22b0b0a52446b42d673f10193901969fa202af2962b2b2063f4f177ae48a84ae2b138096226e3ec74c863c5493a26b10c789c0435d829321e1e248ace7e123393f4529616bc565624493bc61a49c9111ea512a4f91ed760c2d174f24e7884ae16fd0fef11667a889a2c829d6b86bcfc868fd2a6570757885a3ef15294528a9d28aa91ae89c0c548b12a65b0d3e8812649fc7c2a4f18fa1e49d2b578b389c04b16381de6f4996212e83ac67285030c1cb71453792eb186a061624ca5d8e9d0972170786895c0495c2c2c4931fca386c7d2a778b163bc44e8752570f49aa57217c4bae4af1629892e9b1fa78a944b45c9ea52bc61a2629b54c7c26caf309722e5520775cd150f10f7aa2e1b070897e85cce44e89d5ccb48fbc61a3c44c4a578d24952e606d71ae3f4f1528af1ae57a7457bc532b30ab2a67215e812e4ab968d74746baadfa4ad1d47de2ef5d8c709f8f9531272714595bc6165f2165883f50f4acad0349b5c54ae442d1b08f85cad3e819de0ab23e570b45a958341))))))
(br 122
(k 9 15 0x1295d90767a4c3059e0814eade826f078a9576295828b0612edfa4c62a0fe57aede2991139685c87560a46bb7e830903298ab0c0c31540885d05114e83c63b0b03fa961741084b3d4a55846d4f131161fcfd53c2c899af0940cd5829f17647c4ca9e1614e813c62a18660a04b93c4ea0a75ba0478a653a454c346cb91333ab046191a4c8eaf1958b90538ee41a663eb7083246a70daf74cb0c1e2bb4c84caee6612644ccd1561cae2214eb914e17c2fa4d823cd86811826189f23e7bb0d02176c3212a75c9d66aa92265d8a511d7e9d52985852c2cbb102750915bca43de1eab4591313b1521e8a8617e9e30b10ba794989bdc505114e8af78aec102879e4409b62a4e83ccc5fa3f52d48b3d321ee5d847cbd9f111562ac91a4e898c28167cd612b3089a066a1029d050a763aa09f478a225490b4548a9f47ba2aa54092948a2c8aa83091e23c452a2c8aa7278a7502445524a522a75b8a7093a08a7889d4a08f14488b508a748a95763c4a0c24948f1888f146893235523f4f7222426831f33d2940a9d7225a8491154850cd5fb1f055cd626f74545089ccd50288b3c2065a28448d135188d3fa062a093958cf29e46817eca5870d2221bc8b9488e90fa0889306267d42489a1288b0e3e1033308189b0c5087f45895aae6611a8161c744de124583fcad1f61c462a2570d16660c4c5b9562ac7545a6647d3344d871d26644d872918699a27117b861c341832d40c4c93861127b8a0627092264544b51589a05872922a4562609655c4e6622aa1226c161c743d9864cd1384c459ec7)
(br 142
(br 119
(k 8 13 0x2135b4a4234ab429392a4f13a8f152a9c3c5329d14e2553241d26214f12569755c045589b4c84d9d44dc5495aae0222a994eb1c3f4f120eab538a91fa78c8e0211683cdd11081a28969d58e4ad561024c9fc3fa2c548f2469d66f011564592344cb64ae6ef128a49a862ac323646c30cedfa4ee1222ac31374f6370988896a2b23152264c3968a298ec38acac8ba1212a610d2852a5733b809151564d96709133848ab8ab0d42cf087acd32678fd0ea9ec254a23efd0f15299f0913301998cf12e264ab67cb4f1099b5c542e54afd1868a9fb0795833e022961f450574890141d025593306f80d3d3b2d25e99c244d9569489b4ec55e61f434b3cab2642660e245116793d529142bd265386f4ca7636bb)
(br 99
(k 8 14 0x1e31f44d37045e571547dfa9d1351d61218711958424c38fb05facf017e769ba7835909264f655a442d8d6b929655b0c274f61854b98a2a266469b8f89dc5484a44b9106c39b840984b91e30d0b34699e2cd331595923132b3026a8561ce51a4cb3c598c36088567ca44289b548c3609e2750a3679829d04cd74259574f3e94f4dd871589bdc91923a7847bcc30d17239b8c31ec61aac424c326537230ab358a30d68f618fd4b4969fa45275374b8f855b0467d142a6920eacf9acb4599323abc43a813a5fa79f5566789ba058633d33158991519e2d9362143ec555628a974556e691fa2acf39fa465984acc5232cde23ccab30e2a81166678cf4a8a18aa648a9826788f5c854cb448cc24bbf44cc54f14d91511ec122acf619d65701)
(br 89
(k 7 11 0x6bbf445dfa4ae0e8a8559ae8b2651785a7423d2257c042656e4d8212813aa2c9952bdc8692b7890141c1be5235d3b4915e3f50137cad32bb1fa3f48995e48c06ba20e7ea029b24448a962e2844694a9115686c0612cf)
(k 9 14 0x23e1724dc7e1e8abcc8f94f0b085a9de229c9b5c9159bbdc246f15389b28ab98f8af0beb79bc04116f35b8a2a36bb4c987070ee458c611b83ae4ea1aec1798d714eb9469012367ba02751075d94e41d013abcd8626c8f24c04961c1e36213015ca34183078d883a4c80a6d727567867a3c33d1e8da9c7e8fd85b5d3f350fd5b8c10bb609e2b9202489151aefd30ade662ec216f152b051615f15176fd0af5dbc53207596aec9bc5448d768abf423d8241d237e8ab15e2dcff378ac058633c679828a8af78c2c57a3e67a3626ec38ac1c6091a1d4a28ea5f5b88f9d58630d3267c040eb335c936f7548a2a2b013dc8088b2662afd1161fb0b6bb053f2b1019888da9c7ec060e2641fe3655cd494a3678a4c6b87f9ba062a405094a51b2ad9e23f093f41ae7f4dd03151ee4dc818abc54a3c4859b49733c9ea3e424fd8599e19f093f603350f1988fd2352e47d0142e0e3f59e95085849fa78a95721524066a0f14fb5e2a35c49ae52a8d09f3789727ca72e4ab9a88db0c54ae495a9685b5d267514b3a8fd41cd79491f4f47eca54e2ac95a265b7b89f0ea4a88b42a9e1613ed74e817d2642d3e42c8b53b5e2a810ab8f9ee09ca9d030b2129ccde7a28c53c6c9b94ef114eab8aa9583171ee80901678a72830f091539865061f0719e48bdc4599e618539169733def01a285d99e61c6c618914b99e176a730d172849152bde7220e8120ebb47c26ea152bdc9bb3c26b3b6793747ccf91c06122dcc31863cc6b986755b9b42551a5d96e9714e5d8539d49113f53b5d6e61c8c4dd0b4582557653d1429e5b4de8af71722e54f0b3aa95e30d))))
(br 126
(br 82
(k 8 13 0x13d21a434cf91d149c833a06321be1b3b25e85a4633d0b1e28ca36163090bb24632a78fcec0dab167c8e1a264435768db3c4263e8ccec4559f237789dc6447d0d4dd63390a74293b2e4c3589833d10d236c35891b2ad8278c562f59055c0cc322ec19e8435867512b46c36c367b3b1869ec5d6221b2346c918ef55a362772b48e1b3d5d90d48c4191e4c90f55cad1785d04236ef5d916204a123e8db050925691a3e2c4a186a36c33a89f236a714eb923e5ca1a8daee7612b619df150be5392a77c6c77c7d5641cef1094093e5989b77c8c7793f1f1624f89bc25df1b67842cec9121a9b90d4de76b120e77a6e22a9f3bc2ad373ca9e7629c8da7daec1256a587f55a36c310253ea210a8d58ae62f35)
(k 9 15 0x1debb6b98675176236bb6b95e61a5481966083d05df4513b2561a515de9111b77a1a9b84891bbc4ed4f0d12b171de8d93b8689cbbcc72050d91d957223667c3477886a359f2312a24640c551b170a29e3157798e8689e8efa29d42161acf91d948d8850ea9591891d3c1d646ef2dd0586b118e5988d19e8aa644cd155e404b12664350b41e9e8114e4cd144c88b9e48bb051a955c8c12dc1d460a351245e1a952ca24cb73a895116b746c55ae04abbe4686d6463a1a45d2a1a62b4f0ef41cc11e258c8c8a1df07304639de4ac8ceb4507f91880c7d8e1ee4ae46954562e48e0622a9320e67a2a8120e4794f2386d8d872914f0ef60d15862cc809373bcc72ecfa202cf4dc245d91b45d0967abc42d1f4553e4a4ab5db5c9494f3062e47c3f8be60c5d0d5588f26c47d0ba790b8b97c8da168bced9eb90c18b909304ea4c5073055645c4c5365dc8d1b6788db5c8b8cf91bbc26e468dc7cb6c3408cf2cc20248c5d9eaf23e27e2a2cc9f8588927e2ed71234895e204f76389bc5d1b35d830922e14f48aa3074c4c149835d3d0918242d2f17808639df0913626e9e26e771767840a030d20e91c0c4ee02ef53ae43de62404a71d5179192909b91a36a7091a56ef22e7281c060e2050d0c7509034f565318a823e03233dd822ad4b46c125030d23ec72962029b91bbd9ec3468cf11b77891956b3236ef678a741c5593b8dbbcfa435230ef67c6d370911a819de9990b042a354f0da7867c35238489b09b918ab26d9f3b2163586d4dd3e2eb923e29e36434c708350d15093a8a7c1c8fd8e5252d1b4243b8be4097263d3e2e3bd1f1de2fc1d562e54b2ad1b1762ed36256370d31c1463fa6e46ef67b0d6335))
(br 138
(br 136
(k 8 11 0x5d9b47922eb316677c9c4f9766391759a6c267374c94e2668789963cac4cbbe4eaf13e8b9378192726caf5991b0fe2daedde4dc77a6d8f090ef789562cc22de72b2524266f035bb5c6b9de4bca5c7d8e20e95c0c15b99c1d2b78aa42567f5584c9b5e248e8aefb1881b5d1f27e9787f56d16ef2d88b0fe1fd1617c651328f36c0c06740a8c6d508849fd16ef106424cf0db01478ef3dd16c714e29c9322e2e29d3267aa66ec3)
(br 148
(k 7 11 0x2ecc710341cf74ca2eb3067a656713077984f16391729d02284813c532af0b30518ff3546a2c4cd1a1fca758a54538a745e621271729cd28160823606a70c3335bb5c468ea4094f2dca118e40b04d241e8a1e70d40c86a0695c1ec618ef7040a628d3f87f2628f63c0c779164d4da51c1e6ec3)
(br 154
(k 9 12 0xaf294578ef44d012bd0248d3b4c4a152c24156ef51841c253e1f44b93b51c5ca714e7793e59c254a1de1bd66a32127f4dac445855a2d4226c86956d716646ddf09588549f43bd4a6ba2c579aea716619eb335cef2dc2502bb07f9b8810feab778a922cb107f77aac33cef51a062645c8b94e9520e81a2c44e1253a7c9bbbd4a1de4253e9990751c6daec1060a548daa51a2068f20622ca32567f77aac4295247cef51847a84da11ab13fc36c6153011763f94645ac44da071b11677aac378f70ff018f8cf2ae2640dae1e69b2ac8b119a2a127577a04b615e479dea30c14a9167f0679b5420fe9522d82a50da5191b15c652acfe45ac44795e539013f8369468f2068085b22e127f3a85f2bca59fe2e23c479167f5588f1fc8097c479463f9d42bc8f3688f51a859e819bb0c4ed1e0eb1b22c8daadde29e519168d2ac2adee27ccf2ae9e11f3b33cab84cde262021d47f33e1242566814d884b3c8186184a355e3bc2ae267793658853def1316260bbd1a5b0c23dd09508f76083f91f0325a50c0467bdd0222c8358cdd86c7)
(k 8 13 0x1172cc20d137b8bb8586d59a0430c45c2e1a19e5d9b5de17620d9e6d59a84598a71867f08b1fe76959de59aed0245cef176b34cbc433c3fbcd2a0fa930f16b9fc830fe9507f78a9e2e33cbb2c67f77b0431cef4362627cb30fe814d89f22eb30feef6b90d31c2dbbd132122748b9de7f67a6c4251729d023e8ef45cfed70da4590d3f87f22d0d31c45bbcb6c32e8a322c45a26ef226c726c599ded70818b8ab3c5de1fe1a63b0d1a2ccef09f2ccef67883c2e2f532171b1de59851d262ef1116518fe27c8b0cf37acd0a11653a1222d3d61bcd1708ba0e56aa88350a32cf36c354a2dc51a6ec718e3bd9e9d13a98a6c33e26435032ce76a52064f9de53a66d718e3bc32903030acbc4ff0d1133bd16c7978991decf91b0ecab1))))
(k 9 15 0x101488f733c67c050a1722a5867519f01a28f733c33d870196861c1cbb3dc214eacf24648d13678cf59c061224467867b0dee19ec380ce430cb967a032d1ee085a8a859e18723246cf2ce030946cd424e0619e57867a0572144a119e83a0586850b39a8c325cb341d1a919c845d02af35c1a502c30ea8b88161ae48b90724683a35869196ca48b85dcb45dbc5ae13e55b1ca0adc96b3e2627e83cd47b88167a142059ea93c58642c8faec96c0489a2c0eb1b246f15ca9c3bd075da3e23ef37ba02126a967b0e8b1119e9c91733d070a3919174b99e53e0f2d5c90708bc1d732d6b851cfd2333c51c1c6399e83ce44d52d839354b59f45618cf26c8b89728b2341e82b920e594fa8bb5d3a0c725cb318707428b341c8b986650d7186ef9fa0e59a166b391654d42fa2c80a526fa784ac1cf78b8951e73f48c37c1d872d26a49d165388fc1d2361d15221223ec4c5db5c2dc9b29c979f94f11f53d160e09537d0442a8aa745e46b91459f895d160e5151791b0de20cf91d1448d076188d26ea2b0d9e8512e59a0e23f4591a5423e6da29010db1f4a8255ae61c1c5d987232cd0b4124e89a3646d2e14e3f93f01919662373d8388d2e43bcfe9b0fe519f49392e6d0a728d8629ca31569f3ea159f3584ac485a2e30d423dc8b986a19aa8222cb340c61c1d623dc6ba4ebb2065da9c515eec345d2206d7bcd4369768fd043bd760db372cc36cd59ea11194d5129122e16c20c926f1a453913459666b428753cd1710a4bb3cdab1848458fe53cdb230a7a28a7369090fe2d956a75b853a549d9b5771f0b19c92f18711a2bdc53d1644d4e2ac95cee828bc2de2a5)))))))
(br 96
(br 118
(br 122
(k 8 15 0x42c8591b87cac43d562ad3f1f11d548ab27e6a0ea156752faa49f9091b274a793eab7cc4c46c3ac2c2ad0b134f8559ee67c4d0b145938938dc148d95614b414e60b0f0ab858b727cab89a1e13f1b28b0f4e60aa9958519533b13e9bc6c8290f2730554cad8e4ac525570f09f43e3a49e6a33ca328e9f8ac4df28f137426161ee858991356e3646d0f14715237052122ec9f212899d6373554891a370910255a370f09f54c4e4223ca326f1b06322c9f8a89aa7e371329e9188589a370f7ca9c12213c8f52c4df2236ab6383ac244d61205f42cd436cae0b1b2361d64e49e570b122428a7529214e848a1557134fb2c4790f6389da570f12287c4d3a44c8721f052561971326b0b4ad1e20b0b409d49192b87a164b6264ae0a9d4f90b25a95a4248c4c3d9131532b3a92b42c3d56b3)
(br 82
(k 8 14 0x8b1069f0a4c54a4c244fc84ca1cd1b2ae56ef22a49d1d09e585164fc562624a84a2b4f0da7ea133d125a7c4e0642499c551b28a49e922268dc244fc56c26520a51c9f848ab87cf5de08abe64e8e9d427cc321df24c51d7ed7d3b21e19ca94690343e7aab073779532b30b24e934f9414e49354c142369f4e60acf95a3c778f9236ef2628ea7317b489dbbc829fb17678ab13181a3c7c8812ae2e2adde53a788da7c46d3e3f55746d031722ef921e9095620c9f9bc0c45dfa84a0623e1e43e36ef9ea9c27447c829fa5f4b84f612653791d4e48ecf54e818b895bf50910649d1e564938dc14938659b8bfcf5378d92b1953b174f9150be3785f1bc9f8ec5c9589e479154fc4df2095c6e62fd22e8a84ad074523e4f0524e8d94525f493292727cbb9ec25decb)
(br 97
(k 7 10 0x3bc89a2d1b226455137789181aac44c8fc2489a3f015492b11e23c4890aab67c4df246d131254d52236a3e060ca95c54fd091559770308f8fc04a09414d4ee2273532c25dea109a9d5058d810b4f55c4c89c6df248c24557137789fa26ab2271b2ee06a7)
(br 132
(k 9 14 0x8347cef13e27e9e77acca78a79d8b319ea70a19ea9e9f369170a79d942ef3fa1432c4861681a468ba9e9e32c42d3eb308f27e9e4492146d179e99ea79b8a927cc78f88da9c8d2369f0cb8ba3e8daadde751565988f8b30ab59a8642414a177d1489850db69f3509cc5d270ab47c0e6e1573589d54ea14f1740c4f9424ed1b53956ef0879dd0247956b34283be6aa10c73bd56075a7cd53ecb13e77a6e12e8d89accca9113577887aa48d93585a7d1e10f9daacc713eaaa2b3759881a3c8790320287c5e7aa709f8bb2c4050f36acc4fa022373d53e1eef4289dc049da7a8da9c5998e4f54953e2ecb11765885a7d664f445e375553cdca0949879458088ad25453293540d17aac4c31c8fb587bad996284a79d95b556362ab1b22e8dced56ef3aa1c878b733cab1028da9c44d1a8f5488aa9c58956cb8b84553d97a9c5391355a3e061379daa41fd561379aa4562cb63853942cf23646d4eb11374f6361d53b8f853e6a914062e89896a7a8527aa7a734587aadde7d)
(k 9 14 0x3bd2b27c7ca069589f85adc7791f90847c066a08f4fcad1f1764fbbe4aa118e3bc9f8b89a87545e4a9f85b2c9b8c78f84f98e8f18e45d0b4fb2c43d177c90b4fa9c7ba768788d85ace9e4dd0f0e65d8b32a95553d613abf4599968f8c758647013b8ab13e0e28d55b2c2adf2214559d53ea113e27cee13f0b46ace571d2064d43a91b1526305236a2c9493a369ba624168a6514e46d157c9314d60b554f89d14547aa43293e47acc495314b6ae90a663dd7fa2aae5652459ca51b27624a85a092b4ce0aab02cccaf91672b42d161e25355414329214cd5649d3347cd44e8755492b0caf942d160224296a7ccf13ef711711ef93bd465b8959f29aa3c85b2d3f271055987cd142ad1232cd4ea97112988759694b9283aa7c1aca146aaca79a89d2ac8f29e0b0308123d661dccf53853a7cef2cc659668d13e7c9decf55a152213a6591ea310f67a9c40cf94e8f947adc3e5039290346ca7a97214b66a19e8792b4bbe4ef1de47aa68a3bd1d1de67caca4a8b0f8aaacfb13)))))
(br 122
(br 124
(k 8 11 0x21e873cc83c1435cfa23d16a52ac1f62621eab4e9132aaa7c3e3a3ccab1e69d99655c3e7aa70a713ecb8d85293b2113390a365f14e7f8384f54ab914eab0b33790545879d1d0510f1b53a761ebb01732d99c3c29d3b218383ac747d0813e94e9d89b3c29cba2a4ab2ce5a15733142c327e3fa1ea78e93746ca7a664dc51c6d871d4a88f32c91a1ea71571d5292b32cf31970f14a32d567f11350b3c23dae8e855c76268d8ab8791b79a9cfa19f3310f6b9666f1424191b44c52cad1e3cdae7d10633d1e59899bcdae8b1233a8ba48c51a5e99bcd0f8ca9d3b15)
(k 9 17 0x1d467cb484cf46786ba8cb32468d8f18fa9dfa9512667952558a9539f44558e0a78aa7d0a2accf4cc4794e9f13e55acc32e1e15699a2e26c74e8ab2cc9ea7ea714e7d0c37b8a3498b321e8ac854e950d72ccde085bce826badcab3e8cb2cd1643c9dcfc799572153a75022048a9ee1fb4185adcab1137b8c38ab1c35c409e2a75b9862831f6386f2169f2e4c759cfc67a3633ca58c79cbde262cc0bea778a7e1621667a3e957ecd4859558c91542c639567d09f2aca27ec9454b0e9227cf720f2d3c41bc7d4ebf6832b1ee35e6619e95458a126e44d8eb718eab3e87ba2a67a558613d798ab33e970744c4fc6d4f213ac7433ccb2ec0db3d8da9d3e43c37a1244a7cbb13f85a1ea75988911e1bd96931965caec27f1b9e89f8ea9d5246cf131c7898e5d16e31d2b4990f47cb323e95a7d7628d9f2d19e29ccf9f8b93c50b13ebb33e571d4a8a712785acc21f414996e4f95225ab71769f2cca9378659573308f7888f87c2c2f91ecf45cac11e9399829e935ccccde45b1d3b050a18a8cb5d8a9ccd1521f3d538a76795d0bb8da82fd236999ee28e2a2e59f1d19e85a0a8a885ae45ca36789d478b3c67c563a2373545454e6a757ecad2a1fb351fcbb1e247b3c1d493275ae0f14550f3f49d9d89d24e0b2b4787ed04932ed966f26e3dccf478932ed9709216678f15089a9d495b3d1e8b23647484a373d08f3c6168dbf66aa74f93d1163c4fb1d04accb82cf4da22cc38ea4c419ae65aec4191e4642ae571d3e87d32c8f45a7552a5))
(br 126
(br 82
(k 9 14 0x13c9e9177b9cc29e3243e7a12643cf60e95aec8588329ed75d88d8d79bcf54f0311e6b8bb65865c650710f2ee473d5386b9f4c3055c1e7aa7818d709d4bb2c8393b32e329ea9e2e810be3f97645495c2ccf4788b9e29bc5420d3a78aeca787547c2dae23b07246f927b031074cd158e8f16bc5d4e14f1743d968b29e8f88ecdc78c7e2e1fccf23ebb08335cfe678cf5dc547c88fdcc8f9af4f9a9d4ca33d1f23645d9ea710f7c90f8bb2e3224ca722ecf172bb1aea2a128e91f33d0b23667aee6a7514781a2eb123a8189bc6cd78bc560e10e9d9fcbb10e9314f49c5c9ba362ede246cf1258bb1773b176c3a99d430cd630cfe498619fc93468bb11e93a9c5439a0a2051b61a76b195a5429829c5e762061fccf8bcec45e3b0b9b89dc9429a3b179583ac2cf733d1f1272b4791b13d4acfe49c5c78a368bc7c4dd164ac9320a8d9d432a764a46e2f0b6b840c5c9311f4f502b12744e8878daed963c445e176923678b3c9d99f19123b0a8a42caca2f3b9b86d8dcf54e9f20a61895a7dae2e422acb9288b1f5174167ad74e8b947c55a37150e6274d735916558d78dcf54e0d6813c48a92e8d9e2a713ecb5887327614e369f14e48cd655d1d9e20c8b1219a93da09d446d4eab17241d1b9ab3c4a89518683b193b051161c5213a96222e7a2327d4eced76ef)
(k 9 14 0xea73156cb1177b89f80acc22e8dbbe6a1cc8fb1cef478438ef39c044bd17a5bdc8791e23e9e9bc2d670907cc941f527355087c9672523b1710177c2556b91de55880bbd721de2e69f3547542c321624c59c7459cd4f95089311f46dde8bb2c4d5de4a477cd4818ba25461fc9340482a6b1f42d3ed70a77c925598acc95558b883be41be4b2b5d82cd1b1d0bb9994e2ec5bcae4af92b24cc31d03a7c9517b892b4f495c948ea1e95d3df3055c822cb35b837acc2ce9e6d4688bc55032912b929074fc83c843ecacea24c8aa7e2f1d20e40d179293326e9dc0c3ecad178abe4819667c92b42d163bc53cdf033e64a3e50324a9ea7d4e1bca310b4f6b29f24e2f056ba741ccea0ba40c5d3a13a409dd7623c9d5b81cceaa767842d3e3dd0146cd414e818b8f74058e102479d52214e5991f4f9d4e71d11222f0b4391f39c1420a8ca444de2e77a1d0246d0723e8da6f1739865a02871cd8eb1848b720e95a4c7b92b41c509774f4999ef9252810fe4252659a35720bebb0bb7ca848ba8c78a9c8f9058594e9f06f2e9071772b10b83915959d63a1072eca5f214e92c0c12d37c753a5ccae0ab709f2ce164743b8b383cd6024a4a327d2645d0944a35ae3dc7ca4c31e3a949d43aaec244ea9aa0a52e3a46e0e122cf07594c05de53daea30754791d4a4bb4091f4648e977078da9c3bd7621e5617707083cc65241e8b2b3985dc1c21e632b8d91b3bc41491a1e6220a6d20e8b2b63ac58695))
(br 130
(br 78
(k 9 14 0x145096309162665d53d648b92a1528bce50f53a045b9762dd1e45d661765bcac51976ef16e8f16e42e2eb3938a32cc4088f5ba2e263e51722e81c4d4e9109f2a65677899a1667cac9ea76ef21713458ef45d9646c99c1d3d40c43e7aef2324e62641ccf8e840c767b1753a941dd261de7b21c8b82fcce5647c41cae4e41d2ba7a4c959f23e447cae66b73088345cb305dcf666ef08f2ce3a09263c9c54c3d0624c8321cb5a732711f4f998832ccca1a48b843c6c93dae665d22e49e67390f3499335bd3cef2b01765a87cad2a2a6664ad178ea9f073781d67aa9206b72954eb91763bd464f92b40d2640cf95b83fa1e9540cf909dc6487cf54f8188f23687d652d24e5725378b32ec25656930a5a26f922b2b8e889d7437c9522b722a85a7a47a951621ef921eef14f92852ab26d43e7b0353827e16b310e8f8fea32360fe36cf54aa704f4ee9f17d0f65a4e2ed7)
(br 70
(k 8 13 0x63a8ca92ac911f2959de4a91b65a9433c9392b32d0ba7a4d52b909f9a9222cc8791f78926a3126b16b87c99eab5c83e67a9333cb11de4a93e5352c944ad4a2959642d6612b789fc78a4d0b6ba2c8590b48895a0f152c44fb3c93126cb5287888952d1b3fa8c936b8ab1fc4e54f0ee4555b3c2629aa72a9808a99ea4d73172629a9139c88599f1327631d2b1fb0835de263ac4498ef67ae48598e81a3c4ecaba389a9d616b3a78ef216b31de8f9cc3c51b8aa168fb5d1210e5cbbc5191b42d3ed70d743d6227d0f85ace7b091561deb128c63a3c0eacf55ae66a28ca53692d0778fa4c46cbe404753bb3d5211641eb73520e8fcfc448c73be9e83ccc2e6021b5ae8ed2c6ba0f1b2524563a46cc716eb196cad2ac3)
(k 9 14 0x24cb70a74f90f1335c9498e8192b8db0c44a3f0911f46461cace624cb72cd8e5d11b515864a5ae30c7346c37b1d224d51918f2513ea7c2c63c7e12b11621665b8b358c95172026788b58c4d2218eb123e7311358976878489f11e78adc0e66f4894f84ac5ae4044999f2b2ec95c6c4ad9e4ad26c71072371f798a5c7d1341e0246daea31035b9074ace64ae3646d130da2de6248cad8eb16188fb0c5e65680a4c8388f21c37a4e56cf1074392b41d86bb1f241d8649a8cb35ccb427e262dc9330e3e598b316e59a0eb935c8d98ec39f8cf29cd729e92ae4999079fb0df222a8087585a7ccf26685a9e47d07a5a4e2e10b37916931762e51b31d26c3216b31ae9f95c74a2847d1e324954f0a78dc66a2514f11194ae3678a5478a32a75888f10347a2c5751e9f1724556316cea27ce2f914e2066f22ca7b78b913e85b2c87a9e2e81045d16ab53849aa5725d084d151b6594522e819cc81c6d4e1df2714f0f10f85c0c29d3e81c6d1e6d9e90714f998a79e85391f3d8abe42ec4ac2e8221667a3d1b9e833e8a61a66958acac24d9642d154a8cf1524ac2d724ccb0c2c83c54369033d53c5e3aa5)))
(br 82
(k 9 17 0x6590f4aa348188b5147f43ca3779f41e2d71e233d532b2562067b170a755c0c838a31feba204a94667aef3e86bbc43bc833fa7c779176ba04146d733cfaa91de8187f40d0f95a0e95469033bc779163bcfa20e2ed70f78b9decb27a3c62e77a9d3b5914e27d420fe659947793e8f19e3f8849fd3ea10feb08f3a78c34ce5633c7f1e66ba4e0e9546823c47b3cf79596d83a5458895a3d9e21d76a90cb4ade629c2eca7909464f26629ca7a96bb9097c8f266cf262899ae7f83a2c2ec83976a735e9f030fea78a38c9339ea060ff2b3cc9eaee0eef3ecd45150f147479aea38c8d70ef8cbceba24e51b5c3cd3b6b95353c653a22ea343c45dae2ae276111e659af4f12545efb2b4686187d4ae768f09f58976cb117409470a6819da9c1948f29c8c9f53a22cc329c7d0a791a1c53cec1fe77179bb5e7af90fa7b8cb84a0e2ec41d1ecf458cf29c4f54ef314ef70f3465064648dcf54e65c253e43c53c2c4e977079f832e133d1968993ef71766783ac2c85976a99f8a114f9194f4fe96a722629d5679c550b14253b3d1707908ab08b47a6613e8faeb3c126953e8d745bcc5c9964788f11eab11e798b923d9e953ebdc908bb454cf61c1e5641c1ef458c9f525089c3e667b86591f2b8aaac9e93d53887a9e0e53cd732c1fe672b8abcdf244d374ad1f20e4ac53d3de30b10653996f71564ac67c1d726b89f24cf765883c850b20e41d568b2369f2669dbe54f3d0fe1267f28d2a19e51cdd0613e7f24dae2ad9633c459033d53c546b89f3dd964f4879ee4f5f31923617d56455170753a762f1d)
(k 7 10 0x9532d161d54f290954594ef91960ab5b99487a8f197c9f43a95631cf95b9031d116498f146502146812cd1a25477ccc32cb328eb3171de3fa1e3bd467d588484eb013cc4f88d2067b174ac90a2f078e8a70eaa11f45093346cac1465ba2cd23e9942a93b3ec65f2d7))))))
(br 92
(br 122
(br 78
(k 8 12 0xd31d16e67c144852d21e0bb2d83a4e66f91056798e484f1599f24144863a82aa489a0ac7091486261474ad232d12f2183be66631cb33cc9598e59c1495be425646839667518e2560e43490c1c5d90595c3df293166a5a09bc1d59e3c51110687d651a0ea48adc90a94a492944491246f186a428d5991d26cbb46d217c878a2290a3552a7094cb5228892342d0725b2b78841ca50728294cb6424151120e21f2b41d272121e1227b106bb83cb5f299)
(k 9 14 0x142c329c8391167aac1770725323619054459e7518627a94c1c489e697538a129d0967a0421f3d539094143c5871d14f113aaa449913186a10ea44d869b67b1c8492b7b90f53896aecf71fb0b0fd5d90b3f50f7bcad32415112230920a8eab2a7212475e23c5fa96a659eb321a256c3236a754821e61a0861c1d0fa8aeca8b3e5af91fa21f4186a3a0c395bf6527c93f4343c532fd858435fb29186256835b8c3918c34b9671d7b9070c27ca4c3f656475058f9094b4fd27e8fc860ec32127e848d073fcade22cc51d1f87a0e6d90a657610f7ca0b2d3f51d25a909e27ec9444d07909fac31fa474fd909e29967a546190f53a427e836bdccf849f223a2ecdb212264ae3a4261af10cf2ee6afd4a821532f71093c4fd2162ae7b0f42a9c438ce539093c4fd42b3c43e1229c538de6d9086d7892b48dfabb5991d0932ee7a86c247b976c354a9478a1a2229ac2566167095486594a2a60e7c9bc3f60ec349861a6c54c8c86a569712a54a944f61221443e92914cacdee484f1242489e220eaf999bc8798e226c710648a5ab39ac243c494a4566123217ca6490909484fd3c61a12d486269b63b0d9e43c9142494bf449c8479883d2c9fa96f13f8f14892341c87d650a3c4f32452e770812461e25e91cd61241d0f2530b48dfa48de24ee42b33e487a424e51d21f0d13f3aa1f3d8d91d24491c3c8e9b6162cc879113ac8cf92daa54e8d))
(br 126
(br 82
(k 8 14 0x435094845dbbc7b8875dacc495355d8f1126678a15dcd52a3dc87b3c9286d2166abb59887a56f72edf35110f35d4e5d86ba1e8ba9c50aedf210f2ece331485de35c8bbdc3e477a070545e1e4851b45daea711787b3c959de4854240cef4ae0abb40887b3c42d2322f3b879aea724650a0abb59cf4599f23bc45ccaf99091d23a92a2eb378a741071704299e2eb39c92510345d4e7788bc2d6645d973d41c8ba069b878cf4ec82be50308792acc9ea3eef5d87f14f378fa870fb3b29e378bb2dcfa61c144d935a7c5e56b1)
(br 74
(k 9 16 0x11714b809ae48d769587b41ccf17c8ac30598bb67986fa177214065a177230d65dacd0750a6433d4f908509fccf3694f1fc932630f35c1bc932debb013ca342f99e41d1711b41ca15d883aed9ec39485f2ec4cd0945e0e9323e8ba4683b0c48d864ee2ecf808af12983a4ccf0be53cf249857bc49767839abcff0146cd4859ee5d8f167883a4c41d767baac91a0e59a64558f148532cf3087f33c67a4ca4aba45ec25098445dee5da442ed66678bb83c8652256909e2b71e2cf4e84c9df1f09b25cb333e962cccf9dc5c33c8fa5e2f0b099242cf4d96630c9977c8c8b89991917a5c1c3f907498975b85ba5c932ec8f9de479855652cbb25d861b4b34ccae031d10a4754f284c245c50ccd3a284ab494309219483f986a29920e3f9dec35d82ee9f0f14f54657177b91b15548a3b1743c8b98653d17a585d99c1d9ef925611f4b9337ca0ebb20f0b20e4db3cc20f2810bb33d0b989844959e61a46522c25d24af14ec148b8b340485aee9e2365bc7c55a364d5294c576ef24646d1743df2cb3b837c3c3e61e8bb2c9491b48e62ef21e43c9ac062e43c35c044cd1c43932bb2022ee1acf91d3c65899779238bc7d364a51715d94ad3252a282a4a22e42d0e45d2f232ccf99a95d0871dd4225d1b5194d3c61859a464c89748d86a1948c32ce0a32c949750d2664a5330f415f34510e1b485acd324166661cc65653c123a8be57684ab282cb48294f1de95c8eeb31061d442ea9f474cdf24cc22b0e521cd4f82d1443a2e21d864043e90ebba78bb84cd60eb1)
(br 66
(br 124
(k 8 13 0x15125a4c54f829842be56a7a0e5154f77a44309429d0d743c818b94f45d079990f21f298191741c9b4750f91898c3c83a5282a4636a70de2668da9d5641c6f1fcef6189e92d958b398c3c95895d1531839df1b16683c8d32bb12595a2e262204a195a661ef70914762e2ce1e2ed4b83848cdc98bbc2468a8ea63078db3c8da1a82917a790646d7619731166779973d17665d3e1e14587c6c4c92361aee0e15e98a1f330b324e1f4f236c329f2545e56b1)
(k 9 15 0x2847796686a450109b29e46679234c6064c4a1638a12450159c949586d8392b19e9b639de48d0b59a64999074ad862ed2b20f01a7859a648190177a9c83b0e8a810f14c4c74989129e839af031aeef1ae9489135e16b3538f116691678cf19e91a9c2466d41d4f0313b8ba1252d234ed4eef21215f0b425176794eb38082fa4c23683ca51a6ba9c46cb345d22cf0a781a1a59942bb12347d4e33e12137232cc9db3c9fa0e29c9b6795e2f0140cd44ba0e4050b3dc9a8de1be2ecf21680a0e8b8acc2d019aa9c2ad4e8121641d238093b0df0b8b8af1be569959898a4d1f3dd0116640536cf638989333328b1f0bb4093149ca44cac2989e2cf1322ac99958999183792353a3481266770177c7443d8e29c92acd07818534b44ed673d4962e32ca72cc495674f23e5991747d0b46d9e28ccb919dd078685988183a46a121a4ad8e1c56648d43259491b40c8d90191bbcb3246187034ad030719e41d2b9492b176cf9d92b202f141e470db28a714f310cb3bc9120d4645c8ba1698a470120d4e6d08bd3e1642e3e4c43bd3e5623695a1dde970978f88345d4e1ac972acbb77b3c29c838185f1dc8310e50aee1a12cab2eddf0721683a4642e4a84842d2241c362eb39aac433c95a528ec1d3125258d74a390725699cc526592668bcd5de47cb123ecf63843e52a72ec378f19ac2c85a2ecf12bae9179aac566067c263e41e1eef40c29e1e4752b85acc4ad629ec5d0305))
(k 9 15 0x1de81c04123177cb3c678a5c8ccf949234c429c57a6cdab18184d9272933c95ac58e40414e712850136901202a73c8cf206a748ca49590b4ec9b2172b1232dcef4f48ac566207214a424ccf39a069122e81a5646d0348ac5f3250ef45d034d9664b883a16af0772130780aacfe03b9f556971225094f424d78691730e0630c99c05df073e5261fc5791448c5593707206f92cc8a91136229b425e02276f140c972cd2248cf925d0733955621de6720c4d9665783caace63bcb37888bbbd2f011367c883aac849869b7791759a459e2165326c1370336878a07013c880bc44d95183c0d224511740d6225d039490b2073b419072cc85bc49711e23e7703808a79b4972cdae5553cd44090b137311df073e5261668109ea52b3408ef21f03989e442d66f10ef24b0394a454e4c48ebc441cb33be5291678b33bd2b41c8593195a3e839cccb0af21697958819ce1e3bcb8be44096eb348d3d630509333e2e26680bbd323bc48942f9266b1083639667c841df253d6691404ca99a28b32466798e284aca450135d66166d781a3440cc7918c76781dc6fa7a349da0d66b10f120278a65671d0a7d2e566b97635e06f99287b2dc25c5dc1ccfa48cf2cbbc5899ec711a5253242e4a0df0b8bacc41d4f4ac959ae1cd4fb8c95224952b51495a1f4f58be60a9d))))
(br 130
(br 78
(k 9 14 0x256b705da094187c051121a7c952257278090d41d623bc80d3c58a032b1530799852cac4ae1b0720633ca510195be64f4f0b729552639017794f7ccccfa0cb4bb1c87a4e80acc48a02f94c8cf3e4ef25eb32a4549f31b1f294c0d4f4512e22eb18399e8181bd6297133498f707176cf77880837cad62971224ad62cf63845d6243d07809bc48a1ea7598b72950154ce47c9331338bc1c35e8280be52640c4ce56f95b8ef3e4b167907202f920eb7222cf095a4cb77c99eb13e82a60e7c92b5b84a9530720e95be4c3410479363da559e41c99cadf29112b44d2e598a0cacef83895c3c8ea9f077cc0467a0e12eb74a867cad8e2365bcacd741df22568341d66b1378ef101445de1072b32d8e9741c808a343e7a1bd76b32562365bcad0758861a08a7c3d2b41e02f94ccb425c8fa568ba9f0733e1a16e9711796c1c26e2e25aac97656cf4a8cf25a25d079ea648fa9d171965d8f616cbb1ed9e52a0f337787d29c174b74b94a4f54f11f2b67a0f33548495329124a9686f93a8d66f1)
(br 70
(k 9 14 0x9e9c41fc87b3e2e04b4c67b0f53a04ae92645e6a27b17408932171786ac477853c3d6619e29d670f86c04638a7599de14f290a745d66b11362c656cf053c3d6701ae883a9c3b9670b12e29d670186a442059e2660220467b1c6590732ed2f9132b3589291f277966cf12b26c53b18c71dd0e45c9959ac47c84cd3d3330dde265670148cb41872d80853d9701107858cb80c5c9892241e02c34990f24443e7b310c396a1f016790146c4c67a80ce54ea91de4f66225cb35393d2942a67b3121eb385826ece5ba5c3bd2287acd622a44bd2287acca7936c7162b389aa44b13abbd9f09212989338390d4cc7795259cf54e21a4a9664d0a7549673d1d6161dc8742ca512d4a9df07122b35882da6625d073fa5441d2653aa44991f3d92e83bbc778de3594eb3808ef47d074ac4da574f12d4d531a5a923be721fd339e89396c8fb1c37a447798f33a797c4ccc78f9394ac9cc062f6718e59c94548548ab29c4f4f9a82da9c9b37877c251d24f0d499d59ef1)
(k 9 13 0x404bb33cb10b13eccc16e7d58a02c31315d8c247d0b244ea08761aec930cf3798649e1a752675d80aa44b8b38ec2426b075890124acfae89f9ec5d93f5ba5c5dacc184ba378ef4ad26514eacf8e84ae025d9629710b58976b31179594106f3a963458fc1c49e6a257259fa8acf86bc4839079490902d9d586a912b7c91f43e6208798cce0e6120e1f2839d58691256839264cbc57609b21e8730cc420441cba8730a52584ea91087308ab26c873abc59e04da469e4ce56f92268f94f6b91f4ce56972561773343c1c9592bb19131e21ac4b42cad0ecf28e67acd62136a7c3c4fec24dc7c4b84898f4f679671316b998b7a09862a44ced22a6830f7c899aac872dcc34b855c7455bc4af49454b0d9e1bc9959cac4cdf277839d06562832b257134394159c1e032d0a78690b19e8584dc3d4f3d8b867c3c9e9bc87a9d661661773b4cddf1d23a87a0621f111c48790a43a05de2151d59cf61230c6f21299a1ecf2ec678516b67111b43d1f4d90743aec4f52b41cdf0ba0a2275548650ff2b1de95a1a752c4958504df1f28acf86aa45d88558acde2a5)))
(br 134
(br 82
(k 8 14 0x588a0c7ccf3dceac320ea709b7ba0f1710753853bde2eb311753843d398ba356228aa78888bace829d22235d0f1ae81c2c41d0e37aec9e88e9bd3621e6f95bde82a906f5d99e3bd263e89b0933ac1c779673d538972ec3a9e6a733c3cc879e9f4da504a7282779f53a2165d92b7b8f737d047b99ec354c8467867aa429cbba0962ef24e8bacc2c5de539e897a1e77aed1f0b345e82f71429ab3cb14d91721f1b2c426cea8b9571f2465591d8db3c4f63a9a87f21caba0aee0f091762ed521766f598f31d423cea79b3cbb2984ec7c5492a7523e83117a799e29e3ef3123a79de46cf38faed3630c0fecf2eca69511e1366f8f9417b86f5d91723d9ea90cf378f733e2eb39592b1178589b4ad9ef30fa8bb5c9588fd064229c1f5523ca1c97a28fe29cc336aee0ef1)
(k 9 19 0x379417999ef9222444a0be526202889e24061ea746878acd071414b6ca7d246678879dc6f59c5d628523a7c8b71f248cf93b91f2dcb183d1446d2b7c8b341d6e48cb328b07589be821e323227111e27c8f188b3c1e235c8cee59a0eb753858c8c58acc88b3e2e751622ec7b26d2b8883d9dd2b5b895c0cf125a2027778a34959035152d3c4ee236774dac6462220df3994a344d85196f3f43cee3c4deb1598a11664dac51129ea28419272b63bcc1de3af167895bdc6b93611e5bbdccf95cb5f325055bbc52d5b48dde31e266b8083a962f18588f216b37b9210eaf1227013cd9e12eef5d8808ef5d9ee282619ecb78fcfc87a3645de2cf1868b90f3de8af91010b72ae023c5e71f3dc79c2c40aec4bac67e2c44e9626b07578c2cbb9192d23a79976f14859e123809772d3dc5dc3df34f3b8c31ee94962b70a95b9865d9030db2d3c563231214091a5148bcb48bbc5629706b80903484f1859762dd177bacc7b92d809299095129e234559d4a71d28a28a10717a894e6ab178b3c7b8f743e0245c33e36c3a8830c92298c3a8b3ca0bdc126559f4679bd1e1bd6e33c6b5a525504a661c065af995842484a3603351e230cb325dee2432b256b348d3f80c7445c5da02c396891b0e432925a30d762572d7b8a7cb602f90a8d053a1fcaf32c7ba026f25ec31ee539688fc8e120de29cfcb32ae5d8f38f9013fc8de2b12424d51d789514b44ad019aa3af18b92d2532161b3d363c52109d8f9213c6165d843d2b37cb41be8af158d04968b178c5c33e362c4cf24658a524a50ebb96894aec54b3e42c311d282b18fc260e95))
(k 8 12 0x27af741c45deeb30a38593d7b9074a87bc5d664f5de33d0b3dd072167b92b41d76751763dd6620ebb778839f34b20e7ca5e2f3d36c8429ef747d0720e8fa562e2ecf708d3c850c5d0acf5991b4ed332669eaec4293b26cdacf2671f77c241872b3bd174988bcac95936757b84ac9b3a9bd7621f312131112e18637c1d272167aa48984d9d62e0fe4b87547c2e562eccf22e4d89b959d5521371f7791759bc41bd523bca98884b89b41cde8baa43794e3dd0b8bacc9e99e19666ef908998fb2b45cef2cde29d)))))
(br 118
(br 101
(k 9 14 0x45cf746d150ab8f82b8daef8dbf480a1a10263c050b988ef27e47270b382a024e891cad172cc59c34f94888b1fc53d0e2acf926b053ea7e2b1311b829f28690d1de46df286d152245cf712743c344f8ef1069f93c153a2cc95c5c23f2b36c3425e87256439be76f912b43bbc27616217278ba0a9f8a847ce68dcac8dbbc47e562eddf3b7ea9482927868f943445d3e59a0282a1a7ca144354a59a76722cc275670522ef99688d95645d3a9f13e558ef0ff2b4ec143f956f91de4dd3b3f9470d8ab5c638ef27cc70d77793e852562a1568510a4a88da153f170914a89daac489af1b42bbc2452ac74490511382a04454cb1b037a05ae26e8146d3f170854089ea6ad78dbbc4d52f6b89127e470d095489234fb1cda2ec8b9de97a449791348c6bc5d3e35c8777a156648c40906555224f432cdd1b4fc5c93a6e2ee36ef13e2771948c354b09)
(k 9 15 0x9da0aa51dc4561a8d94a57a124347cc6d093ba5424b2f13b3b8193b266468d9452744565f0d46c1c61a8dc3c4568a57e373195a6c455275787ea1b3b4154a21b274bd1b8491529452c25421fa8acad0f4349d13213af99dc6d36ef033c1485a4686a1c48dfa818206332f8791508597c3e1a43d0d43ced4a48d0f21f2f21687a4697d1497c3612b310f416728490f5590124f0542c598f997c3d3a42d234bd0910548c9c95a462ba8aa0c84a1d0597c3e1a1153e9154252b0d22a84bbe36d714e4ad661f3251ae35cfb1522a849fa7ca06a51f281903489966e44cd721e5d9af3b10f9dc2435e560daaea2a9510f599aea59d859a960aa912f0d79ccaebe4fcb39d893ce459d160a918687c9dc27e2a50c4c0ee9189acc3e53243487ace0ad74eadc819f24ad0326e8989b95be63646d2b2568dd046b9232f869132571523e89895cde2a812b6a589195c3453c6c84a2aa29033e50916f159b8f94561a40c53be6377131891a569b11640d1595cdc4ae7e35e2a2990951515979470d10d40d3f3e54e4d97626e566bc6d0e07ea2b2b4a92b54c6c3bd454892b49c95c6d530d82830a5444c95c6d1f4aa5c40cef4891f46d5247c8fbbe128907f3be563bdaf151ae7e9523bd2246d2a44cef226d742be556c31159d8819fa82b0e56414808fd4560a55b0c20e768dc263e236af30d3112361bf461c548a90120c914492f0977887cec9da5566c7))
(br 126
(br 97
(k 8 13 0x14f06b1dce256d2b14f7caecbe4ad0680c1c10b0d3b86b4048363c7c848439ac8b1074599c832ec3c4fa4bc6710f07a2cad0a52bbc245de1c69647c99c1d5615583ab6918da9c455020df0753e062ac8a95991bc5de20f0928c970de4ba461a0cf22f2b36c34f111f2da2e48cef45d9e8152a6c48a0212f86d3d362971748dde156c713655a450114b86aed1b8f8832365590eb1a4481c048da467792381867c8e1abb839290fa1b54a2bd230d1153eb1c31e0a9490d1755647c55bbc4ba6c39a2a47d2f07a984ba2a7522a91a0f291156391f39c144baac9613f8da5c8dbe5230b19debb27882c7d2f073bd148f8ba31e4641d1f39cc65695)
(k 9 15 0x11b7c90748d1b77b3c46cab77b2c82a2a2ae4ab320a6599e20ecf32e5233d0221c9933c43932bb8d883a4556950b341c91a568aa16cb439034acbb21695b2c65d4e0a246b3246ef678cb2564fd034ae1623ecba9c1442d66cf3983bd968733e3640d1721a8bc7c5bcac20d76ef10fa089d434f1a790327e4a4351b3c49d778a7a4b0d45c78bbd9e9b091868ef4359ea7246958378cebb2570b33d1626f1543c67c648cc354e2ed034ad0b9290d4f525464f11e3358bacc4ea3e116f945d0d879de14c46e7a85a3e4f62e810da41c349d4f84163e4f62e4ad0f45c914e6328104fcf62e7c9df1b11620d0a48941464db0d37b2e76a512b23695bbd073e829cac8d8a7c54bb958c746ca6ef10d959761073367c1d2a1329533d363e54e45c42d2a42cfa42e4a8bcac4ad038a9f22759e9b1063e4a55dbbc46e1a8ba9e76af067956b385a0e1969ba7c4d89ba028159b3e464de3616646d4e9ba048da6ea511f40c148da6f3509f2556646d3752b2e2e0cb9dc3c9bc5c32d4a67865cc54582c7c52d3d8ba3eab26a4ed1227d4a27d9e102a5077a0a6a955dc6dde45c77877aed4a2b70f599351d41cd668509b46a32a567cec4f9075d93527c97a6a9b67c6c6588fb2d075d8cb808a7a0e851071cd0a52acc46a6d9f23868ef246b311f32c7344966224978d8cb91a558f09))
(br 130
(br 78
(k 7 13 0x264ef0cf3e9330726c77936092c2d0345d0f37acc2d30f257153eb2d4b3b0ee488f95ba3e778a32dc28cdea5598959de0ca8317d3e7d65c9c2f92e27c832ad9e1ac8b5b89cc95174d85ba44a5598c72dcb310e4f916a565c4c2ddf2166b737837acd322962e43c991de13f3952b2c529f241cf99692b8aadcfad7)
(br 70
(k 8 12 0x55c4cd726c194735bacc29d6e14eb759c342050d53845a9596244d710f86a9566851964354f35d6621a67a6c5b99eb348cb45999632d5625b312cccb638a714acb8d8a516665c9c33e5a29e731314ec386aa44d89b14eaf35c819dec39484ae26c335c8ba566bb2e3630cd71ae4d58731196549f5562cca78facb63c5481a2e959034ad174d88fa9676122b332e4e167492ba96859b2e932b197470ef5994b3989852a7f031119fa2a52bbcb722acb2cdaef1136599de8f9ae21ea3a6acf558cf8d8d7112ef22e77b3c67acde2091a7acd8f09)
(br 82
(k 8 15 0x2cc9b29c84b2c44d2b5994e425962168acac54c7ce7451ae5393621d971b2266b94e599251471f4d84a9371f10f25a788b30c4a9665395bc48a8a722e8fb2e121de59c24599096594e42484acccb29ce66da2865c2427d4e27d966d196a98dcf40b75399673a287327ccb8d94546c4f9de9eb2e1227ccb42885a4ecb08b17d0f6796e43d2747d0b6589b32ce74502db3c28a84d4d5d43cde4fc7d3623e9585f9ea7d971b5493323e6bcd52512b3bd76256ef6789b338ef47cd751d75e27d14e27d9628c4593b3793b8bc3d6616653c2c5994f45488850cb44e3632e4f5115b47d13878cb93d74458cf47c9b61843e3e9b32cfb455488da5693b3ca2848cfc53d14b71f20e49ca649d6653c2de30d)
(k 9 15 0xe663c9c33a2e49c6c2eccb938cb0b665c9d8e32e36a912b619ae898d744e3630cd746c61d14e610f1363c54256cb2de262dc69245aef1156454b37891556e3625e9dc551f63c247ca0e49d9e33cab31d5204b36931679ccab14789b1e2a31c3cd4763c561226a4dc550733de2196732acc718e8daa5093c49590935c55b0c78956cb9a8ef24f1926c2dcbe36cae8a3bd1f25e9ac4d271e7194ad8f152361ce4e4d55226ac349c63c4e2a78b3eba7d0c3a28c79892247e1235d1316e914c5093088bcc4245ae6190f245371f28a4891f98caea647c35e268fd8422659b1cd62cd974f11f638c7988c3a288fd85232b939274c51310a37b0d9e43cc719e579874519e6b98731107579aef111259c24a788b30e56838ce29e8fc9ca62cd2b41c839666723e83a565994c964245340881166f125659916c75ba449a1dc9b4acf941c3b8913c4c32dc489528ab1e562dcc38397c30e0e4d8a93c454b1ca60831ad8f2b44c55c1d0acf3e8c318689b3c59a56b732c8fa0e1871f95907949cc899495065630e0f1b19635d6e678cf59bc46591321eb309f84b2e9e266ad96b67c4c67abca7a028aa3e67b0e56c736cb43e50733e362ce062ec61d6cf92cccf1c463966678c7379025332c932de4e4ed1349c89a764d4b793d4447d2b8790729c8fa56c38d85da56c393d155230c619ae59a0e679a47c99e839f44d95e23e67cac79a5707618f941c808decf3eaa48f8811beb67c96630e0e2c32716683a3e4b2046f2987c96cb35ba465a112d749c6396f3f24eb341c93b3de30d))))
(br 134
(br 82
(k 9 16 0x67a9c5394629e1ecb1969f20e538f765a2c7babe83acc30c8b4188b6588d538a745d6642c6199459996618f34ed4f19a2a44504bb3e93b272cf4d875116cf45d66087d05197ba2d1765a7427b033de7626c8794741065c2e834510f276f7a0d74fa1195d99f0f141aebdc7bc4c33c67d756665c9d164e49f43c3dd133790f6bb2e2e1b436a6c8db5d391ee79d74678f333d374561aa4619ae33d4e658cb4f8cb28d0f458cf10767d6487c5d6614e61a2e49464539868bd4441ccb438b335ca7196f79d89b2cc5dbbd07678831969f43c83b5e2e35c928cb458cf53cec33d3d97b0de7590ea4392f4ede60a36bb2e2ef9368b326c599194da2c8c9f45988727d97174e88ca6c4d8bb1d5664ecf3aea2c659271268d28daf1713657ccf3cc67a6e8a35d46c354c540e2cf4d8bb5999619e9b2cccb196f32d88327cf351844d9e9b0b6b31164f8decb879571767f43c27c79a2c5b43d9ea727683acc79a32cb4293b077cec9b46d9e65a7c97a76a0c3c65a769b94646c8b26d3714e4d9df3b678509972f9ebccda41c4bd6646596f71de91a768bc7d230905b22d0b3a89ba3e832ccd79d9231af3b7983f8ef51b5c97bcc4dbdd863cd3b11f798d73bcb39d92c46cb79dd4c6bc45760f34dcec425065dcd43bd378489b3be767f22e9289b9de832ce4e0b33be768da7c9dbce135711622d2a22c5b4d9662ecf34ac5992a3eaa44f976254a779959959b4a641d2b21622e0ea72cd0b452729d89f59a8d9ef1)
(k 9 16 0x5147d1de53ab67ca0e5d8a741d9eaf35c799ae3f8f36388f9de83aecf3a2b0ca292b465073e8cf43c5664a8bb1d5e43dae31c33e5641d7679d158611729d5e6bd6457d14ac935a2b0c21ccf9a9f4da2566b9e6c31fc65c3c4acf361b1c1ccfe197595261e257594d58e7d30c544d8a7579ae6186b8732ad872d0cf96d5cb2ab2a4a830f246235198a8ab67b1cfa0fb130bb42ccf3e94eaf2563e4ef41d763e60222b2f7992b0bbaccbc41d7680cd45dc8d9ec3a2aa40b7a298f1541c25717ac907a2b3d5e2cc4beb31516e95a03238985b9fd571a4455967d6bbc446dae1ee8dcd5860cb3516ef993894cfeba30c405f35524e3e52361c668a10722d765bd3d251ef1724e14d2e3ccf79fa464adf21acbb47e0ec3968811bc45a169dadc8ba4b231178f949516175908da7f1f6ba4f3578a44a0897a36bb9a92f0c793a2e97a37354b897bdc9da5f5b598accbc6396e1fc8fd1459b1eb33b1016392f49d7626d1965cd62a3c43793e3fc54878b73fc045b9964dc7e4648d2f14597c549797135d0fa0c7e0f090cf2dd2a45d6609f8bacd15659070d641c5c5b9f47794183a542572545d9e9b579233e4a333c9532c33d2a33d06af12b43d395159e9b136659e27c92545d66911e27c92f48ccb0eab78a94f575454b53928d9e7d898499233e4b3ac8df2524625a46d662b17246839f21965bc3ca38a9f5ae9d))
(k 9 15 0x119549f454a3426d1941eda26c679e7194aeba22f0714f0320f351866ba13113e67a6d04d966659cd5228525254848f36199477a06286227ccf44d9668f8f9659033e4f395a0e3cc5994f03196f99e9ccda4ad033e467976ef32c83a56659cc53996850cb3982da6ccaa93ed145486b996106a332aa4fa21432d0630c519f5aea946897c0c95996f72570704fc24d79ec446b96e3bd96f936cdc45d0930d523bd194ad071869529c9b1f2cb2126190327d42658ef27d4f3d36835e462ece64f9966d0cb35d4626e32a93e8659872b3cc3cd86d746c6c538c395861a6d5229c95a6cd78b88321dde20ecf4a885a0e95b3d6619e888cf1371133947490875d9074ad9f350ef5d92b8891f29c9b3bc298833bc9533cad9e51d74fa10661cacf311783b5d1af108b9decf27620ecf4593b8bacc27de677a2ecb52899a2e950bb50bbc7788bcbc63bce5683a0c256f940cef928f98ba6d5e32c50906af2949b16e65a06778cb4bd23639f483a021f501639de4be0621e1f58f4f1ef254cc4d99691cb45b99685863c0e5f5d95d646596620d5e3bc8b4dca44a9665794a25ecf232a32dcfa1c4a31467d4dbe6261de81d64f9095959de7cccc87a665b9bc3ce56818cb7792b7c9f480c5dae9d))))))))))
(br 98
(br 124
(br 126
(br 131
(k 9 14 0x12b19655c3c82933558614c88129695a66612650ebb0c281887429254ac49ad6a7a8f0f338bd21c438fe995da6c4f65633c679bc9e99ea7408ab21ca75090f236434539cc8b91749ce656559c4958de26cfa6758abc5787f2bd62495174395197857a5f253393328eb59893d4a4999195893348e7a97d14659564d84ad456a5453d42cc61e4ccab24ca589ba3aa29929699a1c18c7b4c917498a5cbd314cd0f4f12a438870bb2f4cd1576b901c68b2958878c8e7a9093326c99aac82ab21e4af22e475b9c90d2521c55e77ac440923555620ceaf509231747578cf5319584dca52346c9e8a758cac2154e24c878d9562c51619d37318788292b1372343c3c274d62152a48442a5542af0a71dc8599bbd76c3094ac63625c9326e4246c25d8626c4bacd33230d63185553249c85df335dbfc9f9179ba464acaaa844fcd645976c11365c84da664609b4c926b995d465e4a49fd4428427a66f206761a84b5b08a728499aad1e422e4af48494cfc25e7f1b82855a6455ad42627f9dc7f984cf4c95b50a6c92a9425e95a644a902b5a8ac22a299095a8ad66212ac14c64ab9a5c749e89b9fa8e4c44ed3ca0c84508593054a55c945c9562e4ab9ec5e9643c30d7649a844c61eab1561bc7d49abc56cc25055b26286a54cb496a621a9532e7aa512949a96a8849c968e1822ade32521e43d1ec345e7ab9958931feaca1c23c9d45996204933fd76a1102af09d3fc43bc64a65a948795e0fe9922e9321d7621c9365ae48789cabeb27faae66d7)
(br 119
(k 9 14 0x13311d4a8f35287fd2d3b4fc8c242955d857a5452a1de68ec6c254d72e6969da67170ff474f24be1a4e46ba3a794866e30c46e62a52463ce364cd298ba1c142ed8d8ff35cb91da45a966f21416c26512948490c743ccbb8da1f315c98652d3343dae46c8dd2c9989fa3c85fe7721a8a92926715475fe27c8abcd1d9193132d05262b18794b0d797aeccb12140bb42e697298bd3c51cbb928bb9091b0c30f989294343c52a58a0b251772157929484415e64161f315c89485c9e333a48f313ecb9bc5dae29252d2fa0c5497c6c97c446b8bb92a63217fa248a857a7c5c95ef39185ca77290af7991e45997238790f20abb0bb9d9e6af0ce52de6c3156659e6415215dae413a90aec859da964ccab52de627c20576608f2a565b5e2e1335d88732d624c956176992ad4b15445ff3d09ec1490a0b1d1563b4e64f5334b871415215d9e3315294513b33c848ec148b8b13c68b3d57894cc51d43c5396b1117624c4b94f4999e42102bb8ec1452e529ec5d7210255972952642e4f15894a4a45dae53252d215099c9e9154469682bcca591d82a3d864a45594b151e654e1e504f1888a5db62f3d12625c338f137a4d762228bbc54f2f10232d265594a4f44cd55471e34188c844c8bb27ca73789927e8e29cbb27c3ea2eab4094745432ea73d528ab1565da64578995d94e8126251e42b922ef149c15af2b)
(br 107
(k 9 12 0x1e31513b5389d57c6424cf1578a553c342666e8689b27d0d12e4f9565dc66764449ec9666ff23a8c93d52c9b92853c842e69e27c8f53c644c93d5293e3fd37259d84857a8b2649da9c2967a8c8992a694a8537259bc0c32e660ed439552ecee5e8685295653ced3398c3c52ca60a6a5274b9a78a526497a853630452a84a585d50ae67a17278ced3313757a9e6727a9ba66f308524d5e214f14d94f172895dcbc9da66cb8c89ba96f3102cb0b9498a09c54b2f86c5c4f8af33857d294ee2a9527688cf4528c324d7222b4f53c151e2d31521a2ac9f8ed2c528a52e61a88cf41574b8e8c314f40a9e2b0503ea4d5e5448ca1b5753cbde6172932eca70a7799fc4aa7a82a7c3ce7a82abc2e44393d7658d4e081a8a4d5f2f8b9414c45c9da538a72e51e2aca565cf44d840abcb94985c9bc5ca1d764a440c354f2f2a62045794e939493d5cc161f2b)
(br 134
(k 8 14 0x4bd1748c47c3c2c498a54b9918f7978b98bbcc2944dbce5e26cbb14af391897bccbb8d8579724651752cec4f88b1029b7992f5dc8e9ea71762ee5e276a52e62e04a9734f3da5ebb91813197aeeb72387acc3da721628b0f242a9c27c7f4d91e22c30ced4ea509b8b96a11b27a154eb907f33d3633d4e2d4a747bade73712343c2ec971853e8da1e284b143e2f3b5290f5c8f3758a5177252765dad5fecb0a229d260a74392f79a4c5d92e5994e43d97175288ba9424cde24d4e1433d8bd155e2d451085539515aa4c1ef3b2974fa8c5d721443fc5c0fe499de971b15e2c4fef310f289268f618539bc21ca553a362c4a7799967f2a228a5ca9d6214a5308153bce7aaf14b4f54a7ba3dd72b)
(br 140
(k 9 16 0x4333cbb23a679771743c8e93e5dc8c9d8f647c0c58a522bd02294af47857a04a14e9174bde243c9dc0c2767b175cbcc28e97bccbb8d8216629d9761e21e47ccc5ccbdee0ea8f2be464cd3b17278cbc9184fc8eb28b94c21d0217717949e226c43aec13d0e855c88b8c3aca04a12145da645286b5cb053af32768fa7a9ca784c95b0995cd3cf6bb9183c4815797252d3cad84a972bba7c8ca78cf2eccf1703da5576ff11e58c3e760997f8995caec2a2b95d8ed87828aedff3b11dadbae5eb31fe9d8ff14eaf2062bdfe830a79d95e7f84c8c240a54f72c5369fa392f14e479362166629c8f2accf75bde3a276a72067ba6c4d94f2f04cac5362645c9d65d53b3c22c83528f74da7c22d4a40ca74cd721eea775a3de737075c6d4e2cc8e821ea2855ca9e5e29c4d94e530674d8b1618609634554c33bc54a214f30cef12ed734f14a2c5365994e2949b2a2b329224ea2a75ccbcde56ca73dc19d362ed454194ea510653b0c438de588bb29e5e2a7457bae61e0bb4a899538a8bde3a9b14e2ccce29d82a54f9453c499a9eb91269b10e4ea9c25ea3c94c3bfa6e20435bc43eae69e670fa538f12c4a62c49b162a77986f2827d29e5e85578af30c61944ada8e999f491bac296761735198a3a24dd72f14f408b93ad830514a1cc9b8e94f5c8a575bdd1f2b13618f2345c48cf345d02639bd4a48d1709b25e4630495967514862e6f5c91b14a2e4a53ae56f714e5c94af34782857a5391b5d9629b13729e9bd656f9188131e2e8da953e2c428ef398863ac676a511e4993b8bae61e276a509f51cbb9da6f251565293e5889da94a15dbb5fecb)
(k 6 9 0x1e68f17252d7c10f1b5296f4da7c1828f31d051ef175292b06f2ed4a49c5d734f0bb0c29ea7e762ee468ea36ff))))))
(br 96
(br 118
(k 8 12 0x8ba36a53ac48636ff1217f90f75c0490a22879feef12f20337a28a72ae5225c9ba7e424be6a13eff51443d0f2913e47c74514ff9aa3b2f11e55881bfcab3c53f25a784955678a7c2aa5f0f14e55bac2a4a7a29e240d454850f559f44b91e23d3e0f665a7e6e43d56a59e88f11e2cd2e33d4e26b45559f47891b4b87547878a369725878c5d3e23c7f55a944866e4be8a27e364dd4513f1b4089f49c2daa51e4a5254446593f1b55899a3c5594e7f0fe99a4a9f78a1e57132427f821e6f2b0add15df27888509d49ca429f24243cae3623ca79532ad1b95c8404b40cad1b5388759cbe1e26488a7c539274fcdc4fbfc4863a49e22ab14e4ad5623b3751d452b7354fc6e26f5)
(br 142
(k 9 16 0x3fceb1325594a7fbdc7f8ff65891bdc3fdeecb0ab13e52d56ff7b855bdcf375cdcee0ab7ba9c91855ccdeecb1ee65bfe9e33c47d2d050a73786f264ab4799ef71573799f210f74151eeb95c0412f4dd6665a64ab7b90312667a5487cbc81a67050a28b72b08153aec4792ecb4c887a1499a3d56f75c89f4dc828ab7b8f79ba3c28af323dee87a9c95a663dd2f87b2d4a1339ba3c4cd2622c82a3d4acb11e26ef74bd32b310f9ea0a23deea775c643fd2b479660f3586671543e7a18e456568f0c722d4a5ab2c75acc79a3646e1ea79787fd3c2649f6594f372372b9090f29c87a36cb0a8bcc53ce61f4f0b54ce372b82bd43ad0f4154a116a512aa94987f1033fe9e95c847fa57334b89328481a1e4ae42b91214cbfc3fcf697a757613a40c5c81a570512f4153af325e43e0a4ae42991e6818b923e569353879c5440c8acad3b051ff214fb5c9fa969e96a495172d449917529fe9509d294fe5ac16364153d0814595682d3e1e414a52ac5c837cfce67fa641fe67d2d034987fd2d56b514b9ba7a2973d528936bc5c5584ba648b5d83bbfc5a9165f13a5c9bd26678b92ae060de9991d3e430705aa3c4f44b3ea5d6631d0f12e539fc2e502888c617281446960fb1963a3c2a4b34786b1ed2eff4c9052648b116485331fd3217c7f8ba5c0fe6b4ca0a4a8971fe2e23c82a7516a70d617d1647b1d4a1d49911b5ca5c8d91e4ca9d9e12f352048191663a9453c3c4cd2eff07d9a87d88b3c32e564e4cb2d5ea22e0e7f2727f945257331fceb07d88902b5a585aae49996b113fd0a4ac8b21e7596ab39aa3d560852054e2056a214711d4819986396b3914f1b11bac8a9a895b4de733334bd48ca6e7fb5c3094e4598e31d1b828c78ba953f13)
(br 158
(k 9 15 0x11122a78cac88a473914e459570f14e9d93941e2e22ccb9787543c9f9193914bb8933afa7e23451274cc47d5e56176722664e88da2c943fa67391251e30595d5d3f5911e679624bcef0928f11f0f598811e2b12654e32c4cd170fe5988ce44e5030f559f48a8819e65ce1ea722e87b2e322ec5dc3dde07d13b337989f2ec79aae2e82855bce1eef938779f49f29c3e87527e968f25625e45c3d2b5387b4fa743a88311547cad4e4e45b22ca74fcdc45c8f1fe724ed414d61eab89a944862e29ccb27665a0c9796665aeca796665c3c6585dd3d3b53bce3245c2ecabab8ab658ab79c3dde1cc7892c87aac79a1ecb14e4c8a743aec21e1e1270f65825d1a632ac9321e875dd3e0e4bc2656653d1c3f87f33c35bbd2e196559f4a5a651e4bd233dd4f2b14e659570f89ae414e4bd970f10f6594ef38c847acc45c7d9caac43eae33e72a789bac2a45da74de43d322c449d394cd258984ecce2a8ba7c2a4a72e8789753e254539e285588b146906b232c8ba1eb11e68b93719679bc5621accb4ca9cfa48443a3c1ec8b4f88bd753906d479e70322f1553cdc485194c92f44c97c3d07439078b9197988323c879d6a782a754a43c90a1e930fe998439f4839969990a5c21cc28b91743cde40c43c3c40eae8393b214caec574bb40cda1ac97aed3221f2b49a9d72d708b267391de67cacd7132bb8384c94e1fcef3ec1c29dde4fc8e2224e33e434714e4c99e55cac1d6a79b93a55ce436a429f898b31529c90aa2a9c8f16625f6f539769d093378bb538cb2ed32b9139959164c8a949d393eaae1e3cd7d081102f35392b43d663cd567d25e3ccca1de87a6465a1c87aacf33ea9429e6e10f97a9d021ae3fa1f2f4e89992f4acfe2061ea7799762af5)
(br 78
(k 9 13 0x4450f2430121e3ae026bcac46d4e202875a827cf6874be9e4e52f1562d53e12c630faab53c6e57131d66b8ff14eeba281ee26cf1fe89aacfa1f4879e6cf5c8ab3cd4b192365d8bb7f88713343aedae12c6314e8733c8790135aae2707080bfdde4ddae1ec879af2f46e260a521e5e21c9f8dc4c979e6d79587d3fcd710e9d9138d9e6a58cc54878779390f242b9a79294d5398991335c9aa94a091b9aae561173019588788780c4c5db5e0e237590f3acbacd712623c4ce823aeba6f4cae49993353e6a13f1325e75b5ebaa58cc148d9fe759ae44c9f0b33d8ff3ad1f010b959aec1b54a10ea54fb5e3214e5c8a7898b375890a9daf2f0f71ef015c88727e26415d64544fc4d056ba3c939d621c9f89c6e5610f13404a790e7faec43b5e0f2512b8a877984b52565d9e6a78d895c451b1e66b91f15a590f21e95c45191de43d4e6b90695863a94d63bcd72cc8792b79a9cbb1597820cd79b9ec6b82d62b6d95cbc95c6c3e94a1f50e4c895d444393301b6c1e4233c871567f19e438a5a38a59ca0c67932559152a33543c3c8385d4cc044e5353d887264b508515b9aa1cb621c96a78da7e262732b12f9aa73132569f9332274193c6477a1e97a5683c844c96a09f9aa735b2732b53c6e0af5)
(k 9 13 0x9ba2f0126b131ff25117486024be2613eff162d72e41166789a2ea592d3c4f9fe2a4a12aca7758b1155ae29cab5c892a1cab45cf32266b8d747c154b191273cd2f8c9271564fc8453cbe2620a9f2d428e97a7f1982a9e36f51238087bc3e5621d2153cff14a5890e90b5e0e29c8f25ca511bad9ee8729e56cf795aac53b3e263fc4ad4ed712f4592e52897d3d0e5592b25f4f67c4e2a1ae44d9ea70ff47aac759fe6ba4c8d8eb35e969ca2a9910309713a7877aae5683a964a4047f9d66bc648084399e55ce69e8cc4c31d0189879a95af15162558cb1d6a72c4d74983ad4e599bca79d66ba4c809aeff4c86595645cef10f1363d3ca39af1952c94759234bc97bce2a8d92f19f47404528a7a4f355599f3989bd6ba7d10f7790f486024bc4f83ea3d560fa1f51eab27d6b2b0ab294559f6734f8991343d2110e6b9fe2ae27330338be35aae262adfeb583887accd714f90ae43ae432b41c2d66a1a4a59cc4e0a1332ed017fbbca7a021e73345d6d95b5c156ac94a25cab3ece69e564d7156a5166559f421d6b6d95c4e2a3fc759fecb1214f89f52bbcd71de2e4ff6582d9969f8989f6b882c9d2327699bfc5cc5c3fc7f9e2a54fc4ca74f11746d9627d017f87fb2dd627dae7722622ad744dde8d881a36b93ac2951e12c7d295571322289a068ab5edb2b28e5d8bba789caae2606b43aedfe1febb6bc1e4a8d)))))
(br 101
(br 120
(k 8 16 0x4aebe3ccbb97c3479977070a7378b110e3ea9c76aacfe136b12563e87f76aacce28a7f1625ece495a1c589527d3a8ed1169292b225da7f15f1633d3f8abc8ced42a9c768ed3f8af9fc852a54e9b0a95384167ab13f91b0abcace3054941c60a9ece49ec466618c752f505a39f53f1308da269f3e8b11565083f926a39b4ada8e7d58a7c5089b21d1abb9282ee371907f4fc4ddaff058cbe3214ef30769febf2b868671522728b5894e75899feeb11a21a8acac88ccc8a88a9fd3f2309ccac37843cc50b3d46c4d4e4f479c343e93d89a7d521df2b14f1309f89a0f335591513e55cf4b6c942268d436b2a7042a7e26ed01fd372583a261db214ce220ef99a15111264f937258a9f562d71134857a2370520e89a233d3e905049956d72ee0e898a91ae9788cf66626cab0fa930fe1fcfa37a364ab9)
(br 90
(k 9 16 0xf52264062a7aa14759fe5589b58c948d91b44e8a908b18a855ae43fe2ab192829e2675ac67226c80a4c98a02851057a89b102ab89ce43fd6325ae9f45d8f78090587847a9c23c7f9ca22ab25680a1c4798e9b8990f2ec58c048dc9480c55fe43c98a3d2512344d1e7f93987c05d646c4aa270f4452104cc04bb90c14809011febb90c957221f31445152722571511340ce6024e41ac7f8086f1fd769990db5ea8d12a47895bdd0f5c87ba1e8f40887ae487bd4ff1fe2730587bad263d4eb21e26c98aa32b7bae51a4acff1164ad2643bac3f9fe4e49cd161e9b58c3452d0107f8da6e2646dfe264408bb4cc6dea44d0d405d6ed1390f775a14bb538215ee90a6d7221e7321487a42b92422045d829214aaa42a4ba4a85d90a85263dc9524c8f222879117ba42b90ef359ee4e5214992a415131614ad72f747a05560fe3b926ff07f90a1e1fc8f8d92f26f4b7f9cc2ccde3b8f51cd1eeb0933f91e44e1e1fc186028f7b83b8deb311b4ace6932ee42b910f3b9134143abdd1e2630f1265dc847fbdcde24c909ef013fa6d331d)
(br 84
(k 9 15 0x1e7152270510126a2e66697c65313d4de35d133d54e85226405139c8f790a0a1af2b09f58c4c53e6a95c062a09990a0af513390a2e133212c6470120a2c50a4c8ab09f90a02f523680c167313ae9f427e428793721e8f5290f13e87a65fe4841bd270f5c81268f97c3dd61294c65f0f454205619da522949f2a6932e44fa062e204731dd33216b8851564793e2e4df331ea6ba9c3acd7409565cc5c2adae35d4e106a5156b9242d78bc44da45c9cbdc98a5e2652f1e68a22eab9c933516230f0f5b091313ed72acff588f5156d788c548b86ba9d6220c4b9fed74c8d75586bcdcab3fd3f213ecf4999160954451f333dde60fa4d91ec782897172639be2e45c43c959f51f3355829e524cde6204759c62e45e425d24229c6f38a54a88719c91b2ec152627635e2e5d11b44539999155151b53c4c63a37054f93144441ea298a329511ba8a722a30f9ea23131de4f8de3b92a2947d1cc97b5c9e1ae51b4c8410f4cceb47933639ff518cbdc94899c65136390748637054cc747b89f42887d1515388851d47ba5682a96723ccf73ac9e8859d93d978f54ee72296830f45837a6cab12e4e4bb0e2f737a947590f1d67137a4c31d0f4d9ae9f8b91b3ac759ae7ac3c878a2c3dd643daeb120a2730f4d9ae9f53c344293e4b90f4786f25c8da7c7fa268d93d87a3d3209723e4697c544fc6c4ad2f8a9418dd6c8611f132530f22627b478788f7f8979ff15484a2c3ed69923608f97cf61e908d721ea511f4789d043ad214b90f4dc5cae4bcff46c1be5e2629b3d60b0f0d794a367fc85760ff86cbc4790d87cac899fe82a7b210854d92e4590f47c75ee22c0eaa5174be31c35cbab9379de970c7529ae44c63a37057aa7c4157243d057a9ae89a3e66bd)
(k 9 15 0xed2f43ac8bc4c25bdc7bbcd4e35cf722e53c4d56811d683a1e31c6f206263b6029915621b13439ae235d6a125e3f93e18e9f3e9ae4f4ed12643d4f0d75ac443cd7559325889b25c3ba6602136b11133d67253d4735e4aa51ae80a66ba2527bcac9cc3c4d8ff25d66538f53fd570114a53dea7faec2ee4a809fe43d0189d751a1af1345c45d139c9766bd3c35e2eef14e8b9323acd79493955c3c6b976ff9e837a94832ec55b5c639570f1564ca4a49576ff5e81debb529d64dd292adaf1714e55a9f132025dbfdda494a712b92c04ed14e20273589721ccff2acb992d747f90135d361fd0135d5646cff4fd2ca2a3635c7113e6bc45562026f1c455a2f115ca5c529176b852a068a0ed98a94f58d88dc94ed7f92545c4962ea55caecdb211257f88f0fa236617ab1cff5e89712ebd1fe9f598710eb31d0e8b8ff10f27e82c75e9854a0a5215af17133445ae7f8c752984294ff3084fa1e77ce52590a227d5587acf4bd0bda98ff46c0429506282f579887bd4ff5d8479567fa3602790f352859bac9da6eff166f5468eb13eff3d46392ea55e88d98e47bacef0a275bd4559ff018e985322944cbfcd713e0968d24dd627c1fe6e47a35ae22c799b49ea1a7952a9c9a9ae277257f8791b54a1367fa163aab1163acd705745a94ff9290f44c5591ed73ac4cbfcf21fc4d95c7314aab23a7583fa6c43d3e26c724aff30af54218f2513e87c3463a5e3787d25e9b3f87d8789aa1ca518e8d9f53f13119978aeca50d87bac43c9f405320851fe76a3a7e4aff07f9b64a538fa24c21e1aa51fe3fd567d3c84be1b5913e7f9567d42b5d6315))))
(br 121
(br 120
(k 9 14 0x4de8a1727da7c949b9742e94f9a893a674f92a742bcc395af4818eb2154e0a742ae66f3d1451ae462ecf78b92f2b64bc851262e1374591d3d4e3ad1714a4f5d68b1360f7a2a6d1b5c9194f5d6a711e2c4fec39b94529c3793e3f9254794553a9423c299c4a7a2abc3799e28a835791e0db510f72c48742d154eb911e27f5967a8a564b13fb0c2c4fe30d9e5051726d5e30d1e55c2c6735f53bae570d1174464a15d20d3c97a6c3ac9d97c6452d510d74f1636d469515656d4ecae2a29e0a163190c329e561561fd627d92c541fd579583fac4b999c467a494a7047b0eb6498af2c4fe53d3d27b3953cac29cdb2f0b13f9d64ad2f8ac5e1ad71175793d5389a94b92a62b906f9fb0c61a4ad73692545c9b11757b5cfe27a82ae4828aca84a724a8ca767ac30ab9eb5e6629c792a42667946a941f517256a7494e2af067a6c8758b0c5d9365892a0cebb21aa92145593617d766d43ae68b07)
(br 138
(k 9 14 0x48d2f43c61c348ba47012469793b0da4ea7b453ae3208191cf44dcbdea30d3d081a2a74619338ec044ed4a61c34475239e88b97bd69ea70cf618f54f87f0e22ea043ad0a3acf52ea74a2ab28b8b161c355e19e57a74a7a4a618a142c348ea9e4ea1a162f7a2c0497bd5362f42d5d661c344d9d62ac87102954155e2844c9423cd2d0561c04204a14193338a02f5479453ac559053de3a53d3a564f7a2c0453d862729ed7dd60ba174b4a3285438e2812c68b0d0a19e81fcb540d465ef553cac5389557846a9cbd3c85b2563ebad524bd192324dc9493a670125645d2b3f88b09538cae6629c24d2a4acbaaf75d853a22e7aa4a8d1424e850cacf546a9c8c9ea61aa4b194875c9c29d251c52936cac47833cad2a0e229cfd0e1f56223cd733558388a74087f58cac2972b3f92b52dd7172b32f86b5c267610da6393b25524409633d12f41656205119ec754a0f293ac43d8b129d3c2d6c2aca9289133408ab58cf45a93d4163a4044f54e5656a811562d8469f4a738ac68b2b5793d02d4d6871fe9717112a489d2ae9e2c67b271564a48a4394b4f45a8b51fcbb595153b2b6192b129a7a7a44529959b48b9474fe567f0b6476522c32b4f53b336b891a676140455d0494a824cd2baca1c274ab4c8a08f2af24699a56a724eab40cf42a45a916a16388b2d5412c67f53cbdeaef)
(br 90
(k 7 15 0x14e29e5627ea2bdd3725414a59d63adee1ef4f5383ae6e4e8f34b414f720a7ba9e5613fa793f95a6ef74dc745c858ce48096345758b9a793f27c8d92a979117ba15362972b1423acb9a0a224dea31b43c5145cd4656f747c342564366f118d888a032ba5a5e236a74ae0af509d434b130c4052a2065eb9a29ea2a32f40e3b072468e91d222f58d90112b23e6a2848992a744066a92a0b5d25e82c764eef)
(k 9 15 0xf2af08f3bc40cf4f2439017baac75887bd65e202eb7b8f53dc43d172ae623d4d788cf532a71ea41c88a1ef59e8a7ab69bcbc9bcf4f78e8f731ca7ab70f12b53bae1aa122e8390f1119bb5c6b987079e8d714eeb142c386ac441d25504e214e61a1cf78882ea1c29d1a47bde0241c71047bdc93bd66e83c44464538df1d0a79bc45ef014c85da6c879d645d2b7ba9c29e1a88bd4ef10a445761e6070720e2bcbb4d9061ee759cd0326488a154f1904913f194a8af29cf226e95a9def014087bc3487bd48b8d641d0d3c9ee494c329e0a35c87a0af5a09c49e9ea4f50d13343bd5131120e21cf7869ea29c539acf746887bd48389ea9cef8bd84f24acd741cef256a782a04829ef01087579254f50f619ae26626e2e53986791acf78e845b1d0f7aa86724347aa3b01046d2b61c45ea1750f1864ac4291f3753c6e1a870538d687c760e206327acbc8b8ab3d4a53582ea958620ec335d3210357a0c8ca6c3f9365798687c1c5595ed720e4ee327a83fa1f1d35d19819d6a740887a228710d465d6819ad733d08dbd47a9c4995388cc9dae4760f05a8a7483a8a40497887d3d377bc66ba2231928a87c1ca59ef014e84c97a4cd1b49ebb1982843d194453a8711b9cc15ea0679dcd723e02187014ad2c1de83ce55b4cec243d399891935c75cad07a8cbc2034f41ea24c673051364aea211f370eb95d4602f78e84db0c5882c66f510b1a2d6cdaa72362a2d78b88ba4c58a8a57e72a70952c68a61b3e56eb10a4bcb1a28a7416a253c1372f2c54f5b9cc3c4e61e4e53b4bd4e9b8539b4eb95bde1aa9))))
(br 131
(br 120
(k 8 13 0x22e5591a5eabc86a0a2be8ac3097778de3f855c955f130ef4387d29d5e28b3d618af0fa7f0fe1750f2589a144684693361c4e7a2342be4a61cf4e6294558a2c955e8d0ab89854e8b25578b12ad873d186bd9c99c7f8a7578a3aa46d6189cc4c54d14fa2bc9189b29e272b5c825c8b23e8e2a646c31f4b95e830c8723c45d5e619c65745869d43fcb9998af19c939282e5253be673d4144ea7b21618b92bcff22e7fa74538875c9337f85155e77cac88ccc4397b2361cf4578875c94561c34e2bb10e9088f1748ca153a2ac58d1c2be8e2ae628d22e4393355a764a4952124a8d22644e4a9d829332546193355c4c588fb251054998630cf65d93348556b99e8a59b4928718b9fe1ad7)
(br 144
(k 9 15 0x5da02b51527d0ab9aa0a928ff30ca510eb9414f5173255d8f5415256ba745097230d522949d25230ceaa92ae72296ab2e5ae1ea7f973335dcf444cc39c8c35d9292e5ae4cd1b2e60a1769d202a12e4a3a662ee46404dea97a8559e480a764abd1521de2faeccf458308cf2ea842e4954de36898bb91aa45091b48ec21dea19c9e5862e44a93626d26a90754999ea15ac74494f546824cba4694b2b2ac529febb9e8932ae3a2ccaf0fe35e66ab0af8d9567fa8abb5e89752cbb1565daf44990315e97338ab878f50c32bd434508d21e2eb9266ff5dcf4da0cf45af4498f630cf545867cad0f5592914e48d87453fd773d14e5588db0cab4b861aeccf4593929629e36416565d49c755214a6795713156f515667a0ac31ea1868b2ae7b0f1ea82c0433d1622c9314aab8b893126af1166f25d861866b22c4b2ad4f1d20a4b97a619174152624b3355b5c55846a9e8a2e4a52f64a28aa514a46926b918655bd4ff9e8d7156a7057caec2c30afa5c5e3abb4e9c47a9fe2acfa1866735cbb5e8ff30cf5294528f6958ff4d8ff5599c4d9570f1fe55b5c9490f1fe8a48dfebb9e8a5236a70e67facc6193d528e6bb0778ff3d5283bd2dfeab1fe29ce6818204ffb59fd769b8e826eaaa2af43d9365586ba2c6b8ce9b2ecba22c9b2ed7b3d1561ecb322e8e6797635c618e677498bb538ff1266f33d371d549233fc919febb1de1fcab808ab7f893126ab2ed7222c931267761888a8e7f1bc3bbfd371d5a81fe7b1312e558779cd26f51262cd16558a530cd71d14e49852a4d1655c3c92a3a1ccc31746b21e8b01126358f6295163fd56d70631ed7229435b0c8e9cd4e28aa72026b43aed3a99)
(k 9 17 0x44d1d18657963451631b17b33113558995391321d421571335d627f26648d334395b29e5e35c9ea1ac358853d1453a2c40a6ca3c6c9aaae270f03c942af52d1342932818a10a7409424f52588c0e3a30c15ea730d0250a143c9c497a657615623d869529e2e86f1fd33138084ae5e89a14978f24bce24caec43c4489c061e4354b44c3890a8b881619331d10a1868bc74e24c89982aec80845c9930d72bb22e4cb5e7a30ca72e489a649ea275722e35d327f8ec0c24cc326d7222cab27b0325ebb3886f19e43956a711340a2c48d2b9e96f89b0d0a2e48b2ac4154543aed330fa88d744c88a03450a18e8a1929fc1fd423d4c344c899c489a64b25dc6ca091d44d41265021ea878885dcbd131568da83053889350935416030f9ca74369131766d9e88f11e67a563a14e94cf438c7446461ca52b9e9138e99c898a7c4e3b0115ebba2939272bd1514e61a7515189a0b1d11d0afa8c352a4cc4c90d53d150e1ea8ed460abb8d89b10f1113d44d164f66619e8b3790d589c49e86f26e3a990f54c67a246c3869234bc4d917138ea147aa3a48d2b53d339e9623d5314760a13d94a2c9b26aab141ada8f1b89ce45049b1f4c3266560994d9772312948d872b4ce7a29c8b10ebb282b5a6e5e0c71b26aab14e8b13233a6e274587aa446e6a28f1b43e8a2030392843a04b119f139c84dcc4ff02ad0b0fa8a7313263252224090f5894b44e034528af5092d1e965d84ccc61e49480d16062bd133d6736d4690112921d0580a3c203397a901a2a653a215392a23f9debb11b9c9232c52f42c3e1a11713117a899e26f614c5514a854d46262729fd460b1b145808cf28a579372997894d1c27603452cb3989c0e3ab5)))
(br 136
(br 76
(k 8 15 0xce5d9ebd453a024bd3d77c746b9138e8d709f1fe6e4dd57266ab9f557139e897bb4a99573d27b137a829cef9ebd4539378093d77c762a8504b90e4f94e4793713242d721e485de48545899ae8c9f67a35c6b89ea8f6177c848d94b90a6713226f78e890b5c1450ef544c6b91b89c65daa91314d91577a264bd137a87acdc97cac30e561ae5eef11e30e5613f397a88f1fd37138e8a4a0227c90a6e6e21ddef5047a7d01439371376ad44be3a14e9b8f647bde8a01ec8f9bd163af7809252431d2427fcf5de1664ad072f14e52d1b7788f4bd3d95a1c27e6e46e57217a92b272a2bd44e5060f67d4fcf49595128a9cdcc99aa2a2a433d329397a9458cc76269d)
(br 71
(k 8 12 0x3d52b579ae631e25a9d47a936cf1ae52876bc426cb98ead4ea2d59e1de22499aadaf151867f8b96bbc67a6b0ea6784f4f599a355618c61b3d3a18c76b3cab54831a7c752561edeacf0894692b4e4678d7277aaad6a27c4cca74f852e57253b51a630b94694e7527229e563b446cf666ab78c4c3491a3c4b53a85ac4d9e26e99bfc172b59bc9c3e9e25496b1355bdc31c851ae959126d8a842cac5c9b4c77888921e54602b94e85b43c8da9c8da5644cd74ae7b3324e2266ba6e46226ab9993943d138d889c6d274cd0f95bb552224127a2ae6029d1279592b4f8adc9d2b80c34998f53be368993995bb56a87)
(k 9 14 0x81a9c7b96243d0eb3162d70af33d6243d0f2b1562ad5f1304d9d48697287ad8172ab9eb5e6622e4048793bbe9627a8697278a1c86a2a1ded778ac6562d433e023d53f4528af71566392786ce4558694f857a3495a7c9e8af27e56ab3883fa672b43bc6265309eccdae49dde52c7fa073d055bfe7a40ddab13de6e3b46b8d776ac42ad379c8d73d62a78cf6564f4ed09b8ea4eb508b9e91a27e6e6391d22e99cf5573903fcac4fcce7a2bc9f76bc626670c62e45d8b54d9446b9725798ebe44c89abc53b5c89a6e2e22cb529c4ad5e4d90f4cdaf17498af35c7515e6bc5d623d4d72266ba2c9b0f58aa1f2b1aebb4383c55e454f125cac21ea77aa2c89a6d9f2f0c326eb623ab51dd7221cc30ea8b99e2730d1daf543a6e6e27d192730d1da3c4b54e61b2b09b56e1a7a895bd50f2f2c54e16a9329c869da871dab1778a70a74fa7453a730d1564f8cf272ab27d4e618a726c9f5ac748e8a733c6321c5f4fbb6271b27a7ba06202a924640607251013f90e67b0c7891d514f554bb43d52340cd67b90127d0eb54d92f26f0315e4fc8d661014ea1a2a5db27076c84f13a8ada7d0143c8c10ea976c6dde48443bc5036b84f9aea12e457942142c34cd56850af21c3eb3d0615667bd4a8a72894f8f580a744d94a5992530c6bbb55e15e5094a3e93b2515752d3343bb53e3b5334e4d755bc427d014e9214e49ccce7a4e61a13ef176849e8a90bb455901438afa6a5f4fccdeaa91122349f4d89b21c80aac4eb3c4d939509029f7aad6267b)))
(br 141
(k 9 15 0x21e5e58a144f89d4c89f43d0b1903acbd0af52327a93210e9f21b4b2724363b2f13e994d897bd44e61a7527d1f3709f438c33d69658855abc40a7c78b3c4f99e870b5578b93f8af7ad2c8b9da5acbd3621b313ac2be2e55830c9f22a4bafc350e2c48767d6421e628e9eb2f5390548482a74ed07f43c9f26c4da9e42f54c8454b543a7c2d61b4b0ed868a73b4a8ad5eb2f28278c151f2b16a54852aa672186a52ac61a8476a72f11414e4fa2addaa918e102c313940aae56b5339254e49cd44a10864dbc4ea23a273413e94e475414d5daa90fa21cf54089b50ad53e26cf509799ec74d8a17ace4538c331c63a85ea4c4a131d371d14e15250a3cc623c9b63c3c5887d2d4cf558b52ad5e156af1562e57a7f07f619dacf4d8308fa5a9da6311d308fa2056a1e4f1545daab16a1d9361e2ed55b0d1e0cf29b0c8788a9e27faf8a14c443d459e4b21a5a93767a1eab53cac1525b438ab3e9392727894325142b53b5362322d4a17accc769124db3cbe0afc550e4b1ea5b1529b53a7d0a19e7faac10eff638c767915214b53fa6c3f8ed6786387a9c4e8769366754876cac9b5a90f4758e8f0c75496a538a0a72851fe469dab517a8e9daa94da7d33132722845797a9cbc4a919eb53394158489ce486bc4ea2a4b52542856a102456833954c4d3e2252b2e4ff1daf51725496a096f5538b95dcbc9d92ba29727fac44e5122d4a71f4ed958ed7ac4d0a4c4768ff92898c4e3ab506b206273915d7a81cd6b558e89dd5c5dd2ddb211fe52dea4e54189c5532ef)
(k 9 15 0x2570f166eb04dd463a9392b878aabb49bc75d6a917a29d3a4dc4d966ff76c844ed4a2edfe275d7151217f8b319c838a8a71d6b32b6484b922b4595a6e1ef51d623a7a8bb162a0a629b9eaa49e9ea4752ba8a761e27453bd498a6e95c748ca6e4ae1e2edfeed90b5c829612d63a13776c5c4ae53059084aec31d0ce41a56f50f65dbfe2aef1ea598eb9b9026387ace45c88798ea5828b929459bae3b514e859a2c8e8f59c9ec21c6f5991eeb08ed4433d8f5d2634587a6d5211e0d6b93acde43acc769312863a9b5a85386f13a813fd0e1fd0f3ad4b51106879d7410fab111975b1c878fe63863a147f2c941284b133a6e2b130eb0d73addaab31e2e2ac33d36c789889d143bddaab113a3a02c72264ee022adae26d76ff908eb14a3bd86759ccab1664d9de26ca51f626c70b14d8eb598599de854f8ef2cc46a6e023bd76ff8a86b94e4f9ff0113e678d77fc8444e823bc4fc4cd7908d72cc3fe4277809ec4acbb35e824ac779fe5caecd790cbd3a172b33bc43973130b9379017fa6c80a74405663bcee14f4dc379ff457bc05371d5a89f13e712564add6a105d8183ca327fa65ef010468baeb50871285014ece489a1a1371327e621d67b93f0d5091d2067ba6c7b8f78ecac93835cae062564da35eeb90eb41475936f78ea6602b512b939fe759ae1d68327cd7a0875d2c48dd62cdfef78091311a5ecac3698e4add68316a9f23230cacbae5621cf74dc045290a2ae964d8bd3f843d75d6d750c542ac30ca5a3dbc7d13d91956529daeb899131565392656dd72b8685794b1311a52ce40ed55a36272b33852c4c89913a3c643ad4252846c4c7bc35732b4185594f134f89325675a9c769feab1563f895a7b1375a848292b89836b0e06b96bbc51f25))))))))
(br 120
(br 118
(br 101
(k 8 12 0x6397aad2c44657a9f0ab2f63e8083f6c690c7e0a4ad232564fc6e1a9b2422b61a2b52329244b04589572112b2c4d30d4f83cab42b49fabc8d7a2169f0ada494913f21449f4479194fa45671308faacb1828ab2c6420ab90c6c2c64689c044b91f44d13054f89114e5595b311632386b5c42d1b41458c648c8ab44c853e1fa464daa12b434a7c2ed364fc8d7a13e56c7c26e470116256c658e2b45da5485a3e89a329f0a9cb44fc86329159bfc82a422575f12b1f868afa3f0d5684ac7d664643fe32fd18f012270509cc6ebe57d3b8fc35620d24351f9ca6c8facc4050d488f2ad22680891a567f86a857aeb)
(br 96
(k 7 10 0x13920a9f20ac7222a913e63966ff0b37ea16eb0b375c04459564454e15652a9e060ad2fa5c55a3ca7548892b447c447f8ad47d5d66032d24a92262e22cabc2c892234913388aa6568708bd265654a953f13)
(br 126
(k 8 12 0x45c67cdc8bacc33d36478952c566a52562f4cf17a67a6d3d91cc45eb0c2b62e59858cbe56eb2762f66e177231773b59bfc619d630e063ae1633e2f0113e63889598695e8890918ca545e9e444ab3051361e57a525194a8ad19c8f63867245673b5284f9564daf441936c713e48acdfe2db395241d4cf5390155a5419d2a56962c7121418955593748536bd0912252a4e46758acdd71f13e2ac55bfc1e489558894fc6e422369f11f44aaca4a3222c52ca62acce819c84093ead9fa944bd5a16d40ce54a4651f55bae2ed7)
(k 9 15 0x80a0b3520a2ce272b0b322627030d23c89127d130d13e415ae2f49ca7ca995a064e42f6729127c57879538ab4ed52d7868489d70d0913ae1b371fe86c7d1311330c98a269108f5496233d4eeb86cac2bca90b62b33f3ad0eb10adcfcb64fd1f75aae1ad742c6cada6e26f0d27e67cad861ef190cf4151f2b14b1f93823d130305791e8981d1c48d4e3f848acc55aa51f2b12e45cab4491922566244890879184da1d4aa9478a9434a3c0c2bd1210552a2490a6d53493da7e2615b44a4622491237599f81535152889adc6d23478ab226a53dc35af11040bdcb14ecaf11f58bae328288bc146187f1665ec7dd6b18093b1866b83cd654a75cac29447bae566bc9c0f2a59d87f0f6479e5d71f16626cd79887ba04791549d93b7bd75455283ba9c95c1414cfe47cbeb175c5e1a207132628f8549c627054645286195e4915e22d4a7915e61aa68a2bc98a6cc328b133f8564f331227414644588fd657a2f53f8bce5222bca526d8f0d9791317b1913e2a63e4a50389c14415ae3ad1f12e4fb5ce24bd3d2c4528b175d666e1222acf33120aeb53847d64489d6a989c363621ac32562a4c72963f271231fc9186b5c4890a266a5a251646415692894f894d14a2a456628a9f54c4e2244d031ef3710331d2231d03207134491427eff20aeb44d1224562b3038c4d3e8191f638b159d242c672126913ad12514911224dac4ab26e63a9452956eb3cc364aad))))
(br 136
(br 97
(k 9 15 0x83cbc83b3c1e6a56ba262ed3f33e0e44c2566b5799f0740c5c47a5623cff1728283fab5633f6b86d0bba2cbc9795e67ac467c860e08956a9457a5ea3c1e270315b3ccee176b98392b21440ab54e29ca514e976b82054ead28a83bcc5389bd66a246eb6d72f88ba5ca717687978568f679cdc95a272f09bd66722b5e627aa8d66560a62b6363d8a579d65af3f3f87b3cc546563ceb7075790720f511567989182d6d1e08336842966b621cb1a8cac5166e95bcd9f0d0f33b94e17677176a783836a1d216b84ce0ebb20aad10a56b5cbe4ac2ed0f0710ea710ed720e2b54e21dae4f1075d95a22cbb6b97e5e44c94956d77f8559770710a56a9d5e13d5461b2b0ba339220bb2b79c1d9ea90852b4359ee7e4a4ab83835a459e2b467d6e460d615f0521cf6912ec0fe8982833a2d62ada595703fab5574752c415220ab96a25ae1427b0893fa2d5b5b899254b44e9533d14b7a85c9526d9ea1422cab3f8a52e4ab368969ad0548a3c14e6d1127f89962164a90da5b4f53fa260aad22a5289ca84a57abf656ef)
(br 139
(k 7 12 0x79aac2ce3e77aec8fa6c9b9de296bb3cc54ab60eaf19e77c9c9687f86a5e41d1507f8aab426d524cd3f2d27e1fea30d5881fc9144ab4c1828ab9089f2ac50882d2513153049ca82a896da490d466b2a57eb5c95957919514145792e459362bc55e727f4cd572d8384fa744e53b0512b4b9564fcb58209b8392e599648908b5392e598b34dac43e9369f13627c8b44a946087f83aad5b13)
(br 83
(k 8 13 0x8740c8faccef1225d92347de70d20648d0b868b3234ad4360e48ddeaf1234acef439150fa36cf4429970d58877a1c65c84496062161ab111b4863e2bea3da55795c16da08d1b657051333e91a55d3336cf481bf49591b11a58cad2e10efd1b54a21e470dacb5c166f7468869fa6b3dd0224ca1035d5dde90a66819487ea1a870ad4fa1af78c88d257053dc7bacc8292b43bbc979519588335c91a0c34d221410b0d27a439b4eaef10ab35c856c147ba0a9f115306360db3d9592b99a1d52f5065cad33828f5257254692b2329f14a488a49a4a94fbd48189f13ecb95c153a41492c0c494b2ef2a55a256b320f031ae5687d9c83ea2d1a1f56235c755cbbc5987560a7c3aa4621c7d58aa67a2b65994b3908f4bd5faccacad2a61b13)
(k 9 14 0x2c4691962fa24515628288990c7c4850595bd441522224fe1568990c4c83a3e49d2b47d5623e89a7c89c148711e3d5134faaece415130d2f52facc4f51313eb1558cb2268faaece2c427e7a8727a89a3f05113ada7a2b489112f58faacbe524489fa8912648ae4eaef087839de3fc79a56d725b13b385da1c89a3eab23e47e27052f895cb490cf4eaa907f15a4f9564b98252bbc54bcdae21c97a4e15aef95c1428eef95aadea2b41fd02ab136488fab120a969de416922961a690a527cea256969fe0a49c93a427d2b6afcb55689055a7e167baa6268b052d25fe25a9eac5216b852c16262ecad7a8415eaad638ff0bb8f8879588741596f524258b5c4b94a90c4c4391e1ed2e1ff0732d134ac4b90ed723d560631ee0a55bfca2a7a9b88795996f527ad70eb134faa4fa19683bd42955a90882a7e571312183a26d745ccc3be463bcfa2cc245667d5c9ae162771632b162ad0b315a65ac52231cb3256ef52a247bc644ad66b9938c725e9b8d79fc0dfe256ab20e528f63041665656a2556ef13623ca5a8eef55a2c608c1112ad52b1c2468e2be5607da4a34b1112a556acc488fa26cd23dd3315a4e8fb478c9334f490d0448895a354b4918ea4a43470cb1ec4eab6927d44a7e2725))))
(br 130
(br 146
(k 9 15 0x15a7d1623fcb33ad5a9114e27d5e598b33b8b34d9626909d3492d1c483a749f528679667d10641d16468d2a55888391aaf2b4b3166a51fa56ac41dd072290714a8f869a453966588b15696523391314695d1ae9d348952342b4b26d0ff7e9a56223457962fd0cf478f69d20eb30b236ab5232920e75a064c499c1dde2b58e3fd133ad66126d73fc7facc3cd562acee2353656cc4559221dcb34e95aeba48405d68d27444d66759f456966838b32b5d69111a56cc6724352131c83acc1cd4f2993621a6394c9b7988b13646b1cb356d254a792620c1778adc6d969f7f89f21a77b0d5a1d65d06d4a51b312827d0ef61a2675881a7dfe69558779972719660c4c6595a30460b2d3eff58838c1cf327d5e2ed474c52706d37a8e48c4c32d3e5d95a48865a7cbb292ad3ebfc56956eb59896bcc77bf41ec8f4e90790a2c478ff13b3b8f8ad23c7b778ad89a7c19d5a3ae0e3f4eb2451eb352a2411a4887b3accf4ecd4988cb939274fc9d75a4e1a1d67eaac24dd667a0eaf136818c13ac47a96565b27e608c1998cb3f9227ea1c559367e8b165c8445c2e91f2b3fc65c9d269d4a895abc21b2b47a945291a9b6381bd1ac1106339228f12a4eb2c809769592b7e8a751dd62347b48c1d66b9)
(br 126
(k 8 12 0x2360a553a549f8aa2f2b2764ee064c6661733f28f3114e33a66a59584f977331120a5459e586124408894994952a2daf2b8a895c562eef25211661ca44a55b3f5e87f987337788abac2262b31958b1126a7a4429cef48ce452ac24acd7b686ba72a529e62790ebaa8b342e9e2966616252bad1689216a396799ae6421ae8925ab90a72e5d6aca9f398bc1c1e699cc429e9e45e7749528529564fccdfe2561a53e77a9c9d8a5a4c5dae14ab314a90852aedde256972ad7b33166a70ce2ad4f96c5d731f)
(br 96
(k 8 12 0x1d7070b93fc7c7aa5625675996a983907295de12f54bd441d52a51de54ae63e2e444eae8d9139ca7c56b1c7a97227cbb52bbcc3331ea8383be670735e2a3bca7a066387f31ddf394bc77a5e31e72a589a2c3d446deb35227290eb35e520818d926f554cf4da23e13f5995b5c2a636f513e3d5024e54b13256eb4e8f5126d72955aa725a236622748d9c8ef17656c1c839522663fa7cc79cc4d4a2cca707f9cc4dd62b244d019c9fceb6b859ce449a721fe6a9d2668fcb57317)
(br 86
(k 9 15 0xeb0d779c546b96675a743f916b1096a5ceb9790d8da4424c839bc45a961a2666198ca522e56e2644d17839bd7a1bc13e831fc8b86a956214a59c4c89a5a8b4cc4acd709f85c4d4a2bc9b838c7599490ff1375c5d0220ed73ac8389d899f4999162cd3af50a7868759fc6f95853c35178385f1fc839be261663dc4dde912cce426cd74586d538c358859ac4bd4cc58845c1d7b4f20ec348ca4294938a58f8a595a0489933958f58faf44fe570da0883bbc579d661af67a22e810ba4694b0d1138388b1f596bd9892b4cc4ce3ef311a4354a4e9eb2f17a86c6e92122bd4cc97a0e8b29c779075eb0e520bd3e88d2f5220debd7aa5c3d6560f691938911bc7d8987d2462eb311a3e922226bd435eb0710d4687d22691226c35e89135c9b40cc40febd2349645cbd2e826e631729d02eb1ea95a0e2eb498986f29e1aa59c9e448827e56cb2724e52fa4c4cef3e90b1aecb3cd1b226658eb83acc7a830cb54b0d02dc4cfa1fc6d7a94a294b148bbe8244ca5226489ea5254aef9991315b9588f1fe270d045d250d4565e4ce0eef618a0cacef2661f4a5a0c1c83cc4419666ba0e14a7f13f3313f0b899df3926644dd623f313ae5e35e37498ba24077cecf67d4b82d8f67d4782d8f67d1ea6f4d848c1ceb4592b49d313cc227333e94f1b4f8911233322c75c5c4352f46dea4add6a74987b174ff0ef44e5e26c8b839bc7792b8d88da1b3d2367783a4d86a9)
(k 9 17 0x4fa1a81c4c435224cd3f1f21ad718617ac324852c4cf53aceb2b1166192122d3310d9fb0c920eb8aa361530199cd45e899aed0154cfd0d176548ea1ae891d6a945c84ba0b95ec8430d730d09127626ef9c90d0f25c9132b21a61a6649099c04d79aa1a3ad1b30c5e95333959749588177867226915e85cbacd72169186ce51e08b448b215e892e4a93acac4a53a5e89d2f430cef2d54c0490853e428db68af2cc49aa65a504c3166579174f5e94123e1875b47e575986a441269557857c5c8fc3556d70eb5990222e4229c529d4adb5c52a169186845aac9d122a55ece4e307216938348f21c44d975531595844892172a53ae7214a75a2c5c952c32e852ab2c31414e5d6a738cae1a0a78acac5c85d14e71ada370d6b830caf26ca99fc541ae75a2e2b2b1ae759395389fd6d870d838a92e413e91a79f438a9c1524ee927152973338fbcc2c58e4f9d627dea27572224b3136b9049ae672b112e4d93e498eb38aa42f497bad5217aa95ccccde09b25d52598c72f43aaa496a428116663d8556226a94fd3c2ccf20fe77aacb34481211fe3f2b4baf4ef2cd722429b18e47d274869e99aac7fa269f5497418e779e55641d662f4b35c84b91eab27d5271166638c74f8a7a5c9b27c75d76428d84faf4b31662e52ec789ce4fa4bc2a4b37a9ae75cac7a9ae4bdd699c1c58953270b19cc4d160b3468f54c43fc4c3cbad0244c89bad63390f535ceb958eb35e423d4d73ae1a3ac9f549c54ecb)))))
(br 94
(br 126
(k 8 14 0xa53d47ab2c505ea23e9775ce4759ea83d6446c979eccb8f93983a5641d56b91722943cbd62a27c95a944ad2eb98c87f9d61e54a5ca5e0e3d4ef07991a570d1d648d2b5784e8fe9b24695abcd2166f5256af3acf307a09bc488d21e4acd3c29e9bd66463ce5f191474ceb30752856d6490c050b25e4bcd21bc9b948f3077a92b4345999f0b079a0a5226e5f0775a2c1e63e77a320ef9da6f5910737d4c83b3d5e2b3374ac1e6ab06f9dacc79a6eb31f0409236d2942f8e3599cc1dd647c910ab26e3f3923ef30d6559212473b4dc05731722e919238c890c8e0253d2f20c3f9dc5ca5e8f95858ca42ee660f25d8f5247599ccbeb65f08723d219c89d23c22cde4790e48cf291ac887949c49989b244a19089719e8b2729158c0495a0223c9b48ae60e25e4a657150a14381e6b67b1226b47c8c3f9064acab43c5ddec3)
(br 131
(k 9 15 0x8ccf53927a9cc84ab92344e5a8a9eb590bb90880ae559167190972be025dc84923cc914288fa8e85c86733514a4a4691e4da90929489290a9a2c8c5d99f217a92189a2c4b92210b393487995b1515af54e4f213648cc513090a5d96eb54855e4690cd425e4625d96244eb9ccb5723d47b0d72b14b4acd6af0ada5a56b303cab4a90beb94bb2c07f80ae4a92e8899643f922b99c95a9b09747cbe25c2ea6ceaeb378a53d51321a948ab9cbac4f626244ad7a8a522aad759e448a264550d42dd6a945d042027b32c958b12a4b9809747f9d62029d5ca143ae6a285eb3906b7f9d689894c4deaad4b84b8a1294fe2a50ef53fd7617244cd626ab9659fca9a6a4d63e1292ebacb99f97c89a3c90a6aff55ccc759524ad395c84a8957589b2ad731fac913272eb948ad25254a6c565292eabcac9e656bae2a2e4eb12ba292b7584d92eeb8fd661a0feab26caf15242d5e2ac9b5c8f34dc952e5d6859ac5c2673933933489151355095733808559c5764a5230a98aa333310a4a55a6d10e35bae7a25c13547cceb67b05f67a2c21d9e9b15e3cc4ce7267508a11c4479e55a2332d0afacc35226b12e43aec35bae5e19e8b1729ba1445ab5625553d27a96d5c9c86f2bc8f958af23d5b450be1d4ad47ccc2993647838ab4d6918989a9472ee464917680974459225086b3c875244cf5cce4558a92ac9799ea14384f1235d97c6f152cf459c642c3)
(k 9 15 0x1191237ac043ad629e9eb0b18647e8212e5994a47dd7598bc340a7a2c92a52c42f8fe379295050342cd645dee919693b14a5991f75c5c2cd061a1fc81129504d6911415994a919d6797ac4c898c33de2a0835d93744d16a522eaf05f1866e9b06f4882cd64fec386915079a087f61c3449e32868aca5e729181fcf6358c745937598a9d7137acbc568ff0ef4b8534f91f139992b3be2e23c1dc8f86cac3f886a94508f2ad21a9147c4d871b0b9808eb8a84ba749f7a90107a95b5791895ae65e26ceb8fc341228f549662a5394d89b5687a9a4a94fc4c1eef5808ad27e2733378909eb0b12b152ad4e65a7ac4c8985ca2741968a7c847bc7e6b012922ac3d52ead3c8f544c7aa3c97a829b226565ea9754c54fa15af5115938f54e6470112f91c3448875bd55a1eb233ae731345b2c8a87b8cf172f795861a3c9f9bc0c47845a3cf75295f0b8c830d9e47dd691ac4f70eb24875c7eb28c8af26d727bcd44add66189dac4f74dc56022b2a509b5c895a2dd7411720ff314d92b0954dc7dd71725e1fc8f9b83f9acb195b0e1af3)))
(br 88
(br 86
(k 9 13 0x272fd2732d0a544cff30d124ee7240c59c4e932507fa4445a958e13b52a7cff81c647598625e9dc6432d1b3ce4697d2522525193cc8ccbc92ced4b0d1fe1f491898b39287d8a9230feeb868759d4969fa7d18e77a1a8ba467222efd4348a8eb25ea586d24f21d70b2171341c31cb37fc9427cfa52c543bdfe75bf4598a524c9d9bd230d44d0423e23eeb2962f397e91f41c0fa59638598ba93139690b46cf3202839de599e62a236295e66d276b31222ccf35288b75b1c7ba0e3adfb178c89b1362b67bcbcf3528919fdd68b1225292b46d2f48c488fef36b88b75a9c77a264d8a70f32fc7c8f82ea6e6e7f758839fc9114eeb6b86f1fc45837a45071912e3788314e5b4dc7e7952c5c3bd223cd16164fec386d648f8a72ce263bcc72cdfe40c3786f7facd363bc4954f036b90714e458ff232461be0f0322a26e8b83bbd8729)
(br 101
(k 8 14 0x2726bc1c838eb41cb98f93b91c046ba669d9073fc54b5e6b152264860e1af073fe6b250459af6d838b38088b2ccc73be2a404899af072026bbfe4a8d216273233045863eeb8086b9fe3fcd746b04202959f556949e65d8a90144c7798e4d47d4f89f24566ff92d745c89096677ae44d4ea79bac949522a642d7838b92427d07d4f8ef6bc95ff3d08727c42875c051341d222cd7341378b321689b1c95901167079aa1454b04fa273134585cc0490c1c63bfe4b2d18e7792b47dd62329f232c728294bbdfefd042b5d264f83f4d9073ad2226d7215f3fbad1620ed720eb992892c8c56497a3e9191b5c91935af9418fbad4f0d)
(k 9 15 0x9ab5cef1de6b94e30c92a9e6f0323f0b15b489d61dc75a9e5613f170fec322e505d60be87aca9daf0d09135c59c066a2026b8b3489733546875cac5497275152d79e8a0ae42e66a3a84a9ad226bc5d0315e4995645aa44ba267f8ff4891775ace5a30c53ae4eb08bc2d726189ac5c59d05d69106b61b5e1b0712b406528c8c7232b37598620caca4572252ef123070eb53c6475c05024a51927c27e3280a82949752a29c20c83a56a7a0bac8ca72c3091406b2b986881a2f3722eb322f010eb94cac4fa5663966136a5139acbae2f1f0ea598eb458eb1d661ca6561d7394a42e85597c17dd68b9cd662e12135936c381c1c5c845c1d174ad861ad1b7f91b56c52b3e7620ec394bbccefd11f1af031d70108d8bc1e5a20f1710b24cae2a454c745c6b99f0322e81c1e4a22f3714a75cad1f7e91510195a3e6b8af152c383cb4224b983861c1cd781cf44650353853bae568fbf4172a2a9e460eea922449ae68217248dae4dd2b75a9cc3acc350a4048bc7d074ac94929aec94858d71870781cf47589bc5d364a65645e3efd24a618d72bc30a6c4ddd68b26e1fe5ec3ac84dbac3f9d6d707f4db0c4d926b9a0c34baf31fa77840d072d3f6328389f14e4b51b4953e6d2345995649457d2f958eb3d539f44b94e4fa96260fa2ae4b0123246cab928b3969fa9f7f845e0eab226c7226a08fd8bacc80a0e257079e9172532b7ea9dd61df3324a9e889d5cf346e5a9f24a3e85b9ea9daec1)))
(br 82
(br 160
(k 8 13 0x9f4acef4347f831c833de566bae61b250c7868a4c55253d40feab9cc36261df154948d853eb685a3f398984da048b11635936c745e5f0d3cab485a269595a45463c4deac11563062e8690d9c89d22a92ab49c8bb35ce226c8b9d68b56c34f21d6b33bd211d690c343ae5a8692145967394492d4355354859c94599210da875485dc941fc875db052b2d03f8b3439c5766bc35730721a8b9494a8b341c92a672b22e4fb5cef0bb779176b907b3a542548b8686f7798e8bcbc12ca6308de4dd073bc83b5cf635cef41ccf21449151069592f56c344d92145d164a8af1bd670722e45d164ad0d45d2ad70ea43a2e5591715a6bc6e9251c86ab499a36d7acbbcf2fd)
(k 9 15 0x304ad23631e730b0715b643071de81855a2f135692b46495a3f0b2664584e53f0b8bc4d8211f2b47c3063303798ef40d2122690b0c908cf549df330692a4b93895a25c7f17254a1c49a55831783cb45498e31dee45d5a8d853a9e1528329def2b7983bd1abb35cad256f30952e8951e4a93898256c5e0f1513b6b98621c35c5c21d4e61a2ebb1868bb5e0e07f47d0b899454bc389fdef17464558ab5388594c638fd1b41c5d9364598f2f8b9e55a2b40f28356cacd726e4e8c25da16678d74f27214c81c1c9889f9ca8b2b389451169126e459e55aa71ee548713692b45b0c9b92a419722a441a7c4190e0932b41cfe5392c612e4e21ee8114e9b98e29d37459e55b1779c34244719093b45cf322e31d17799ac47a1c4f89da2f1f5d86b29c5d985e6950c74391714ef34ab048b917798a72cd0e2768f1e66b4aa46323bcc745c6b8a722de70d15e465073bd175d91948a54d230c6ba1cab1ae7790b47e9e3be673b1194355a41c639671f9c93b1750d117396bc5c8f93740cc78c8d722c30a9e1af323e41d1948859c7d074367214f0d79b3cf24650735c4b9aeef31c21d76b31ae798ef47d763be663bd1f3cc83b5e2e955cbf44354e619030d7a58d7979ef0d9285cc850d0ea4846b255766baac5da1692a668708ca726b67848c64a91aeb94a9251533343a3e0e29ca90c7a7c648cc0c578aed3d1e53a3f0b1394092546453d65162e5522348ccb52b070a730d1e4bc53986f72494f1e4873de721064aa725cc5c54b0cba087a5ae47ba764b0d798858c72a5397bc7c81bbc85cac85bd427d060da9f538eb40cff22e819ff2d4aa5e254a931c4792b3cd4e419b49d7bc642765e3bc4ccbe4cd72a9438a9176b9177194ac1d8335))
(br 148
(k 9 15 0x15b332161aead89a5e35de635c909d73519ef54b4908d7a7cf44f5aead83899bbcad33c6baadfa8b0799af071ae7595e42983354e8f319f079695a23e2460eeb15e2db39202b697556d77ec5c3cc75c1c75cd4f54e8eb236839e66d9e8af35cf51371356875c5cef1df6923e779dc819df3d1ea3cdd647cef45daeab15e7a9d6cf7ea9c89854cb44f6424b53d3890a9d83896a7b0779846e0683cf4819033bd174ae0f2f089979691de81cf60e1eaef9cc4d5a2024fdae4f52183c0c80875cbe5683c5c8a895c1e2e11ea72b646ef7eb0c18283cb441d173d5490720e1aeeb7ec5d5e2bcff35cf55689ec1c7eb5c9e93d45d217ebac3bdfaf55393d1ff251fefd0ff44e4a9687fa55fa6912a21c9b8b91653d143be0e53bd55610244d563cd0754cb48d9e62a454a4a6d83cf41dd4e40c83bbd42fd1133fd1248c458f30711654c4e8a4bd137aab5867511331d5a0ef56997132072f3cc5595a226ef0bb7ac869f074586bb051b1aef32da6ba26a78d753e2a2af3153e6a3ad130ef29abe8b078b92f1ae89c6c80a06f332c8a8898f29b0a11e68aaf3ae7b072268d824626b365848acc8990e2b69eef83bd54e0f577c4c8acbc40dae89c6cf31562272d4d62e24289cf6062444f50b2b2bc8987121656ab13d38aec7a93d3d5453cab5df0761895145a5c5c2bdde598af35c5167aeb4ac1c47a5e16745579456193d14e956bc0c2ccaf35d014abfc1bd2a2b5398b94777a062ccd77fc4e4a8d)
(k 9 16 0x799969e90714ef332e1a0ab33e9e47c1c4652a30ca77bbcc41e9ecb3e87d1aec3186404d75599e1d50135d1f0710b41d015490745b2c4e8f244861d3c61abe3232d0154bccba06bc354e08da1cab53c359647c75c047598645cc357931256eb1e54f0d798af2cc3ad2aab21a435e6809e60f590d76186bc354e0eb30e6e0a6873dd4f0d14e7bc05e64050d65879086bcd4e80a1e0ea90ab998eb41e2e1ae53de70d2754e26e1d69d53bcd871942879996838af2ccf7489f40f73dc05e656491484486dad70f6f58390b41d969d1ea758cf3ac83a1448a3c2cceb958eb53b2d0e56ccf978cb7bc36721195d9f43ccff8c853aae0eeb0875494ed70ab29c7ba7d1b4e6162a60ef5608cb41cc10ef83875c35e6c321a3ccbb83c9429e1a5d9ae21499a025d9e60e454b32ac80a1aa71152cca7958b3808f55d9e59660d647a9ae35d4e6190d928690a76b8a73c9ee4906ba1e1b257991542d331ae7aa9c35c9b86c95964cd2535d834921622e7bbcc59b2cc18092530ca70759a64a8f1866b8d730d12679d6f30eb92b2e1a3acf54bc1d717458a5c0533779668729e928ef405863ad972183ce4254b3858b328e5dc860e404909df079991b2730d2154e3cc2de878685f33c5d956ef90c1d8621af304ad9c2addf4b80b062e2430140c53c79bac79d6c7598698c06965a65f0d26253d314860621d215d46d4a875d1c5dcc5670792ae51b35))))))))
(br 128
(br 88
(br 101
(k 9 18 0x15f47cef35ceb3fca2a5a434ff908c13ae528d1ff110b39689990879245fab90fd040c5d364597ceb21eb33c829cb3899d681053c3dd70d21a5e966b91d6c74888698f31117073ad6a31d820fd83a4c60b5c48af421eeb86a2c55972b31225c87f47dd6c71ece448c92932b3434919d6ed3c82b4be31dd69310eb3111265399184cbfd0d59a7d221264c9dd2318eeb5a8488774cacc8b1164992d3b522c70da459229f60c9c878c7a79362e4da8384e54f2b2f44850d87a2c95a3ec775875893a4dfec7608a709dbfd82990877fa4566731de3fcb95986392b45e8b192e4da172c71d6fd12d8c8eb9cbb5022cced3f42cd3231cff4fcb57a127aeb046091959a0e75d141da918ccb413ec118eb3899ae23e87a9cbd31dd7390bd9c8c72ce5ab99a8fd1fa29dd7291135988b3b443e56a775ce4b986a145989f13e9b1de4fb5d564ed4908d5a90b39056d05d66b936798687d3ad8e3bc1e5113ed2492c642b58e4f97a997fc544f9264da0a799212430518e4edff1513e7f93622c8aa7c9b9aa0b5d3e9072a645bac4c53e4853645cd420c7f9f53e45937155e863a7c31d3e59a442ad5398a6c1f556d709f3e89b5a86f20e919dd32ff9684add6930de8b0b53b8a791895a9dd659a448a82e97c889b66275a6e1aa9)
(br 131
(k 9 13 0x4d5031fe126ab2a66a2660b211de2a5324d83f99eab45c549290510b359c87f8ffa5c14759ff359089aa53210eb60df68a264909115f5029ace62a8d0eb60875cd672116b309b3acc3558ef7f9b44288b282aca6cf2818aab426d72415521566b97275cd50a1fe92a664256485136a92b222c7d4287d54aac26ea69abfe2abd0b5558852223fccf9aa46323043ad168529e9996b3f0c14bc84a2c0e520737f9d695acc7faf4a3a9ea2c0c22cb339a064bc8532257410d78795e4fdff11132262ab6b895c7d86266ab26dfe7716a26e9e11655a6586cf548b32f43ac970a6ab5ea061324b8df4159a15732d12b27e55e1f03949033bd1757821c8b26c97a9a044592140d360e74595ca42068a40cef4868e4ceb2ab618a9c844e57b412569089f9bea72975925256c328b171367592e48a642aceb949032ccbdac923b2a1572fd)
(br 121
(k 8 13 0x3bc9b11f96c9c92a5ad709b7eae454a5a23e77ca426e06790a777ae5fa4e48698f2d23efd2fcc48689b0b586b5e5a434af14e4dae5fb230fd5c895a9d5e47c86a4e4465b2b6192d0919e61afd11196aa536cf25a6bb0447d7a6391947e5629c4d9af2316a6189ca8aaf2b2a2b3d4f2b12b07f95ce54f1f86bac9592b256a708b61bbc81a2e95a6d0222e95a9c8ba3e95a6c2d5338bb5c8ba3e958af21e4eef5588fa474112b258a726d236784d92ccf3cd661a3bd8f15)
(k 9 15 0x4dcb4484f249cbd48ced2ba90bfd22b316a2e4c748463a3290a5abd48b3c4d9ff150868b363a465a1e4c33fe2a2f5350b37688b53bac5998e19e812cd362058631c22d4e76c35d67916644d7a328eb14ecf19eb3408a725c76acc3f94eeb868b306b59a2c599171316649d231fd16eb63a4672ad28a2ce5a5a8ed0d74b99e226cf3fd6644d0f226cf95cb552207451fe2adae95c54899032a5ae22c99464939fe535983692e5988367c9c6798f1395cb48c9394092d515232cd52ed25a33d2b9c896caeae17327257390cf95cb4a70d428c326c7fa1444e6a1a61a1b4971198b932b333e8a31c4cace5a9156c449d9d61daeb5590b26a88c4c47ddaeb638ab42ceb2433b7f80faab116c79ac4c59bacd70b375bb47f9af251da31c3eaae267f9af11338599d66b9cc46a2276888a2cfa44cb375aac15a265da8b77845cd51189893acd1375b1c4f84ca332559bfed62cd133ac548a94b93e650b3759ae7308b77a2611985acd1375b1c4f89f6b9de49456bb566ffabb042e49ba785cab30b9b89dc0dde22aaf30cb99585ca9c1733b3ad4e4eceb59c64ad1454b894cc497619d61bc36966a712e1bd66995ccac678cf399720f24c606810f30d56a6eae4ac95c7c3be464a54595abc9186d4549795b0c5997f958485db390c79ca7e2ce77598fbac598971fe567788bacc42d663f95f2b246ef42ae4a610f55a532b21ea7c0c7793b8a99eaf0979592b4a5dec30ed8fbac8788fc844bcac67c0cef2d692ace7640d2b888cf8bae4cefd))))
(br 76
(br 144
(k 9 16 0x256ef5c86f53cef1ed3b050730e6ab7a8ab29cb375bb42e4a71ea29d724edfeef1fe85b5e0a09f6b94f4f1729ba262cdfef50fa6388d49ce62cd732b8e87fbbc39a9c7fa567aacddb570b93fe7e35cb93fd822e4aebfd6643cff758ff26c5c89b639fe911d659a757a2cc59bac3acf2ab0c15597659bfc3ac9b558eb59b1ddb2523e4d9ae5989726cb35c89b6389f26cb309b2ce47659b8ef1de3acb995b1c3dd3e7799e918cf75cde3a47ceb1d6d720691a3a6b83b9671f75cdc33d3675b1dda26cb311f3d9dc3d92b3bd1f53e7650ae48f8a7a7b3e52fd043d4f91d5e5a3fc1de766b9ea21c7f25c4ecba37accc75cb05151fe2e4ff96cc4276b32a5feeb828b931cff29e3fd0f7ac8c87a3e7fbac1fdea26d8e4edff155e93b13e7fb0495a67153ac3be8e27c9722c3bd2e459ae9f2309f7f8c73fe623fe47578e8ff16ac715663a5c3be52638bb7fc8c47cff31d22b3166eb0b39487d558438eeb327dfe077a5bfceb49d8ec176b2c4e94753d3396829e7733e736d23e9ba7ea7d95fa2acb91bcff1727f9f4b5ab2545fe9d1475ca522a34b2a3337fcb60a3f5154dc4b553291363f92eb920a1feb29d0bbaa96796a4a8abfd7a26c8b0a9949733f16a26cbb2ac4da2cba2e52607318536759736b9f9fc30e8e30e064de46ef166498499674b5c8ab619152a53648ce6cf12e3f9362ac9b3b89728aa952cea509231533fa8bfe3b07)
(br 130
(k 9 15 0xb318e9588f1bd52eb16621f2b75c945492b2a5d6f30eb6393149d6641c4fe3a2f64aeb27e7591132d67274e893bac75bcc4fe4f112670754d4477917152196a93be662a49f3bd2232d8f274ba0e06f5a95d1bcef63c9c989319d92b56e4e56caed1e270f598ed23c5686fae9dab5081568ed5ab1c204b987af42b4ed4792987aa5d73907592ead6393e18f1349463bcc5cc1d7a256535756b41c83bfc40c4488bb566222ef19688a5c2f596eb1df072263fd9692a223ae0eb34e89b06b2ac732eddf0711363bac878b92b6910d68793827d02ab25488bb4e61fe871bd76b35a888bbc3bd1f79a233f2266592b88a5c3d52787a264ad1388acc9587fd05df0754cb49c81bced9facc47cee3fd6644d4f5cb1e5a0ba7686f2ae2e7fa7c7f92724e89ce56a4fdd6b327292a5aef1d623e95c74ee3ad5624b274e56613b254e489cb572c7ae8b91ae4ace62cd731d11d39839acd732d4a843e729d2baa8bfc7f87f9eb3343d3a44d8e872524ac83cfe3a76bad52c124e2d6564add625677b0ceb4e82a6568b9669b1078b91177b0ceb5583bca988845cce0ec319607f40af60eeba9865a229b0c3130ad3f92747bad8e1fd271de99c442d67e99c1dff15)
(br 123
(k 9 14 0x79c548aa4a9d1e61d6c72cd972d1764b9d68b8eb63843e5691bd4eb59bf42a49d9c8eb16643cff75b2cf3968639fecb1d6f38a89dc8ceb0eb919ff2d1fe3ad8e851ff1522a758ff59a764a22a8c92b4de82f509b2ce3eeb11e25a8cc8d3659ae5fabd075b1d1e23cb9538ff59818e568f1bc23e4e63a2e12e811fc2cceb40a3c609d66f95d845998eff6584d96633cb330ceb0ff1bdd69b4aad47f8759feb31d6c7ae859ae52ac19289f1d6c71d667982591d660a54a9075aa51e3ad3a639726f09b9fa2a4ac539bc4dd8e10d528f75a0431d1e538bd2a4b94dd372379848d373708f75a46b30aea05d6030d766e9b91b1c2e6764ec9b8fc5c3ad0a51d231836b3992e0952051e26d3f3711e20447c8d36c73088f12ac125cb35ccadfb1d1664552d8188b32c7ea5a9b639132cc89c0c4d9724b566c72c92349d1509d304912d5661969126d8f1d166fda493927e5988fcfea31d1038ec5459a2efd13744d8e44e072d4085ac544fea31d20626e9b9fcb55311)
(br 137
(k 7 11 0x4f9db270c72a51eeb12b09d5cb1e467592b21c6b59cb418e81a3c9f3fe3a0ff23e929f2cc47aa5dac11668b9272e51563881cb6521bd232525493af54557b392daa2a3a23c7f33c8ea826f17a4ac8e5a5162a8b82d6629687f33c4e9be8b1d81c1c9589f28aa97684dbb6061fc9b98e9f06ba5b3ca8abea5c0e5b11)
(k 9 15 0x60a72ed22e8fbf440cc7799fb1d22a3bc2cd1e7789b29cb367ca5fa20e4799f0312541cfd4799eb324a7989b7eb1e3a452721d7397688f40ceb41e3a2b51d8a83f9de47d4c918b33ae523ad072ce3a77033c7d1794b3dfa810ff3ae2a1d7397688f33c4799ef320675c1e3aa924a2cc77c1e5a3cc639de7fb2d078a8639dc95a0f537e8c71fab30aea8ab97ec5e5213b2503bd727fc8e0f2d0c73fd9683c5454e0e859078b8b33bc8f1730791bf57a3fd17768639df2d3f44acef256838ed4296ab39689d8a92b7ea048a877bd5fb4922a769074acef3fe5aa9888bd17aed1665ebac468ef4e8c718ecb1d7075ec54598bd838b94dc53cb94d966c71ea83bbc59a3283af64620ed70fe77ae62efdaca1c4acd7256eb29e3ae574b8e863af43ad5659bb4256cf172b31670327e24ea5a3e56eb8ead431cff5ec544ad033ac959666b9d74b8eb064a1d633c26ca5a3e56eb5a8c72e5831d0d78ecb423c7f08f29e56eb26e3b15798a294b4fdd71d17a1fe75d2e3b150a90b342ae682182b99487fd04378fe95a071d23a25677ad682b9a5cb60e10348e52cf20ed711f465daeb07716683d4e823ac8fcc5da3040e65ac7dd6609dc61936cf9482d4f68398225255cfc2d63ec7759dc55d074db3e3b4b059c5ca9c8d070f6185671f0c78fa2e31e46cf4d9170f71f11f2341c91b3d86305076b81dcb58fb1c8386f23e3eb375d64398851fe46176a2b065220e2cccecf0e68f1823da0e7f1666f8e91d14413f4dc7e3ab51764290747ce719acae5fa95)))))
(br 96
(br 118
(k 7 12 0x29c3fd5a8d14e65a4c75aac55a723ac75a849194849a8449a9c759eaab3c87954c845693e2b4256c79ca44959264ac8324d8e4e556a97a82adde59ca4a97f823d1ab3256a975c1448d0b43dea2acc72cdd63bc94acdfe0ee95bac4e61e91a4288bd552870ad59854a3cff4f917524a940e2313)
(k 9 15 0x598ebac8b308b55ce62627cb37b9a43fd661f5073fc41c8f59bad56792428994b1392970755c85de2ec974a88725447cee21c6f23e5683ad45d8de3b9572168fc852f1759ae44b4fd2b6963f507909213fd132e5562b4758eb9094f41e268b09552c55997215c9ae4e627171138192a15b571733941d66b512129f13458b32556b2d10e2cd2b2546ca43accf5497211ea72a4b90be5caac22d1e55d4e83b3cf2166c72ad2905ca9d9e4fd5c5c8b96789755c1e4231cff08b55c1e260fd4b91eab0733fcab8c9529f7b8a711622d4e54a4c29d2633d1647aac29e8b5593f1308f558a14fbdcd22cc4f966f708b56889a2d562acff16a75a3d66790eb598b389875acd2a55c8b96b0790ca47ba4225d2a41c37c5c7bc9566b946c741662a48d177e89d4b44ad8e5492d3f5deb916aff13a7ebd69613e33c9f56cd44f87d67a3b0326a31c9f99cb62618e54a3c21d8e16a8f59847ccd52ab23a899252d5fe4d4a72d5ea9f13e45cb959a35ef1102446963a3d5a548b953834a744754e5ca5423cde0d6478bab95ab1c196c77a9d67f8659d4839965d5c84ec1c87b2d16196b98b88f2e54ea94991d1353c877a3cd2ad22e3d51d45aa47a877a2ce62b2592a50e0ee8ba1ca7113a78fe41e1e77a2cd29d5589d11d4a899bcd5726b111ae398a7439453a4745da4e9d48c6449c99c752515793cd444eba24ef535d139ace53a6908b08b4ecccc73483d53b11439fea94f8ad27cb31d6ab125599fe48475d6556791561669d2ac599575d34ce420e77a2d565a92511f4ad0739ad5672912e2d5564a88f1bc43cdf170de0df2b47879274eeb559ae51b05))
(br 84
(br 136
(k 8 12 0x5ac341eddeed04d9ec8f4ec547793623e564ccb583cb41f53e4ad1e27c3d91ecf8190d19e47bb483a1a95cb50f1325a8ba4e1ea7f9870799856e1e9b30cf511f2795886a3cad933a889f33e972d8984cdff151fe5c84b9dd87272e91749c83a4f131174fe0f33156454cf798369670f47cad0f0511e8e8adcccbb7f8478f7337a8439ee2610e829e74145d362cc8b96a9b12ecb2663d45d5aa3d562cd1345d9e115798a89dcf71f33d86f7)
(k 9 15 0x4a467bb448d3e8b87d2450d0b74567847b3e5225c9ba6c3ea3d7b132267a98667875a267acd57af7127ad91742c9ba79277784f926972cc5395e47bac3ac54e629b4089b639273ad1ecf958af0fa9723cc309763a1a9f09b409470fb4f47b3e27050b0976422ae267b875c34434bb2144e5227d610d22ec4c47bde3a3d4ff09b2e94f7fcc421e9b2b66243dd6931364b87d4789b13140bd53e06998ae4f510d87bad2739828408fa45cd4a0a5a2ea731312b3d51e43c5d4d8811752e1bdd611e4b9bc1f52e813ae73052669087accc37c86720fa9b22c9723e2a25c8b75bdd7acb12d438cb4b6424b453ab421e5a56b3e2619ead13330d2a33c7589cb65216a1d52a3acbaab0d2cf136458f62045d2d4eb5599f13081172930ee7794b4fcbeab33cbb218e84d92e30cd73ad17351418a94f5065a485152ec4c91a72267418a83fe672929f235065a3ac7fa272d1d7150bb219aa1d7a0d3154849d11512e45b2e6abd133a38cb2d69651c90cd69f2d12d9493a23d7a54c96ca52644ceb40875cfc5597b337f9c47f9194767e878899d62f6628eaac23dd75327e99bfe2a54c8eca4a5a66ff909747aa262ad4130d4f9683e8f643cd45c93a43d1e6f1164d91e5d08b478f533976815ece430c2f91eeba9844e9e61cb65226224e6b15266a5cb5fead82c1c2bccf15e8f1d629c77678cf83a1c86a5a3d89fc35d667ca4758a7678479ec5791eeb0d2cf3cc74bda58c309b67bac5c9862570d455d6bd08f27c5aa6cc33d8a71bc8f7589ba6d9f1d7b931256778ad9fc9c9383796b3f4ce3e7b1365789b2bd566190f0718626dee4acef93b3c619274755663c544553f8389cabc8f2bacf95bae0af3))
(br 92
(br 126
(k 8 13 0x10716b0b12e42c5c1ed860a683d9d6a9516a61a9e4cd4f8585594e619e63e57467d162f4b0ab24d6a47d4f618a1338b565c84639ee41c478df4b08fa59eeab22ecf4a8c34cd17166b507f23d4f819078b8c311eab2cd2b4b0ef61957210b355bdd031d13f3be464fd238b90d4ad17256efa58c3166ab21a0b38fd162e817bc445791d08f4e9bd2e1ee9b2447b90ea10f737a744ad072cd0a2ccab30830a6c30accde959284bd3c20642205ef1d1663589765885255564fc9190f371973b4dd662e25c912544790e23d2ea11331df233d92347a7586bd)
(k 9 16 0x10d103a58ab7bc742d43ae967b9de1a26ccf14b958f74dc8e0611fa59ee9b2b2a59ef2b59a345a93a1d72b4a8cf6392d24f39272274b533cab93cad6705246678950a6f759829acc7ba6d223dc879ee61c8d3abd0b58684dad47794e5a29d1740cc714eb316acf898c712d5585346acc96a045a8a70d7b87d29c911869d25640d3643646435032732b67831a0a7ba344da1c339133dcdaab59ad51e2067d09d77a06c32269f98e2269b8689b33e06b53dc4423b614965a2aceb11352d6a156b595cb5662adde282a7a5c4d93b395e861a74b508ed2d135aaac30e269b818898cfa5ad44392b3f12e27672bd26625646ef23a30c2f53b252d52a13a67b0c8ead62703030d3a5ace481c951a4cd2d94a0a206c32d63a096a6a5094d2f332064bb0c30c957b213d9354744d4ef96a1c2832d5991d81c4c40e3a950579664dc8ca784d956611be829512b15e599be831396af50b070eb3de1a5e88114e8d11a53bdc2061a4151a0eb33d36f75ece522255073acc320a7b8f7819de8d2f53a2342366a4ae1a207618ea04870a5cd51a25683d2e3a950cf8ebdc19f2b4a98e77c156af31421f53a41c82bad6a21e9b2963dd0f4dad42046d4d9212752f17083ad53a4bbbc0bb0f1ee3ca3d6a2c3214bacd1a097869de43d668512e408b34e459c951a36c84469074094f4ac96a43077790f21c939ea49d0f3de568f59ad55625c3dc3ecb5563dd36851421d6f74da4426c971fe8730a757acb))
(br 80
(k 9 16 0x4545aca4769e48e9da4557b192525590d4d4bd7bab48e876cc4eba28eb5a8bd4c44f97b239082f62a871155ebdc3adda5ec864acb14f4ae3a43819f4b3c8cf7bc74b4a4e67ca56a10d2329d2b4d33512a31def1d0c395a321d69b7baf62af30619eccb2166a089c0e6a8aa055a46852c0fe812353b13a29295ac0c818a5a0656acc55218e85da3a9aca44e91e56633155ec1c76a1a5153a5a83bcc734a762a274b5061a768a5ac0e264545699e4e91740cc78a9a44ec65ef111961ea619e4b5568c332c4550e7bbcc21eab89c1d3a26cf532d0708189ab430d2e196817599f0d94885196798871168bc4e0e9d13a86a446588b8984e90aef10a8b43ca51a4541dec38a9ea9d26b130cf89856b0e2a7abdc33e2649c67c4cc37bc362221c7ad043f9563d48763d6433c8f899070eb63b2d0e21a33d8f357ba44619e648d15658d730cac9867aa1c878fe47c4e0e9d5ece4123489d5862524a662c35e8914c5da0ef1d3b414f2b758ab6b91f3bc8fa468f61ca483a168b9073be46768f58892311f0b45c7abbe52872627a8c33d4ea29c47b0c4a8d22e895da502ab8e90345cef769e69608bd25033712648d861d683c7483bd503290c33d632123a7a2cc394af41d71d9ba52ed908ab27c7593e61a048e9ea21b1f61c444d88aa468ca2dea47dd62731f61af5eefd)
(br 94
(k 8 15 0x1290f749d67192b49688ccb6267b8b32471990b2c27c4f93656c1456bdd1996bcc9b93a44dfe27eaf25d0322c81b0e52274ff0e24b9772990c1caa9171963dd364355347c8e8213e3994186a543acb3a0bde9215e87292a0a565248c2469fa669bc74c3aca549bc84a09861664bcac9d4de3af78cbf45988bacc759026391f2b18e47c4d5a23e0e15f07166cb09d23e0e45c40c2c1668131c8f939d72b41d5b0503da748f5799629e5799f290eb57c344b9d667b1c458c39399e8f56c4cd611e7aa269f0c37592e26d026392324acf47ab44d5d632c8fa0a2eb37b876acc65885bb51e9f2b24788f83abd0f39)
(k 9 15 0x41c414fd445de40cef839ec234ee43b2c3bcf626dfa26cef798811feed65a7c10e75b2d023cd070bb3bb2d1a1ec63a4c1eecb3ba35363f48988f3ce0b394fad44a4ea19f3722267ca5da2352333ceb7991d1d444e0623b2990a360e3bc4690f0d21a8988ebccfd2630d7ba7c76a54435ee4760e23a950eb86bdde64a559254f77ea050a20eef40c95bac4edfa2551381b3c7ea723b489a2e4644cfd67a7d1e43c8111a58445d1b39474ed11a8e8eb769fb2940c8487898bdd0f276a591f1032b9cbad1b0d2629f65a9c4ac1ee96ef2064fa4640c76a04c71ed9f1322695c16221374a6431d3b51126ecf7e92b3bc4794e1edde8719e950f66789ccadd7057992908d3c94b4386d82bbc4799e9508990f394866a8283d8d6ef253039692129703444858e929206cf7ea060eaf07bc663a7689c9a5198289296a8bbdc76a1c8693a49d4b47c162210e21e328122e43c44ed7e88c92d3f62276a1d9647493c14ed18e3b5023b4f64752d3b51f111054a65a0f7034863b0722216b294084dca51976bf59e22f394a4f721c579ec96a3a8288bca6424292540cf7072c2888f7ac886c4c8bbdc879c9393c8a71da9794b2d1ab311d409da1177e9399aa04ed678ff19679859bacaf0d20620f03a289a9db039ca051a45d034e420607070b540d2d2070712d948b528ea7c645a904269e66b3940b3c9ca2e81883c5c9cc349c90383ca51641caf25d668d8983bb0c8b91711730e733567a04565393cd1186845eb288c351619e5163af34448b99f394091733d668d7b895bdd3321b2716663a1b510f341e532d09d0f68f7788d5998e1d6c30eb3b9de59a361a1d70d2cc75a0e77a4c768b53b58e7791349e2ecf40ce60aad))))))))
(br 118
(br 96
(k 9 15 0x10b4744153e53d2b2b58ea53ac525662249952529638bb90bfc4e5ee41465ac482a7e4e4e4a48f79ca7c82890d647ed247bce596c713e47aa54a4e454966638b390c2c948658ee9323d8e59bf5d631cb30a92b4ab63967290a925d662cd22264a94fc85ff1f06b588b12b49f2ee0a414828ab4dd1b81c844c882a432b93c454a46d0523652e0b2907f1dd5648889264a94f8a4d854f5dc85feef1564951b4f84ca4af7599de0ce3fd5a4fd5cb513244a46062a44fcdca589f43eaeab12e264892a53eff12e4f8a3a5c67a9c9f81c6e4225a3ea6e8dcac7bc5c2ad3e9389946d2f213bca291e484894ad568daa423c7b4f92129c3da7e3619e479f5570388887a1c67cacb316643d0eef14e67c0c558912b566ff94c4c265ee18ecb3be3685a0a11e794b47ba7c7bacc23deec70c77bc3c13e833bca72cc3ae568f256ab09129441aa656c78784f95287cae37059c8cb23f1b0ff6585dbfdde196ffa7a3e20ca713ecb0a59c952c719653c6e570517629c95cbd522cc9d9d6a714e59d4c54e56ab14a548a52a656c79c854c7cef8dc3c4b8ab3fd522a451d529f8dc4e4243d1b1234be9221cab87acc26e879f88da1d0595aa4294a12c84faad124ac4fcdc39c7c4fc4d320753990e55a850554c849b86d2d55633caba292b4161e2a44ad573790889a7c90a26ab24299272ac9554e50f54a1e36ef14a21d0509f56885558cb52966722b477a969227c43aad12257051de3be568754b1e22f5)
(br 136
(k 9 15 0x40c3d652ef09f7b90f0d089c0e9232c7b25656b3e1a40e5211356c3512b522e818c321ddefd19e559967e8bb35cb53f45d96af5086bbd1f44cf665a46520d75a9eccb44c8444d5615713598d7166f59c859a1c7aa269b35d023dc44d672d1ea89d144391947dee4b60a89a05221671f1053990eef25631c9ca96b38fa6c3bce62cd3618f1f7bc748284e502a58b8a520a43a5c9ec6dded77e89b1034dc4c77966f5055a25ded70ef48843bbdea246260ab44bbdae815a8a4cac9b0ef5d92b47d2ed7256102a52269733d4e3d51359a447791f26ccb19eef10f39acdea48dae2cc9b89ad64299082a2f0d22f4508c8a52ce730d272ef438f78bb2c44e4259a6522225191de6ba32810af30cd79cc350a4e4488ef6bb2c99196898ef6ba256a30c8c8ef13995c6503317eac40215163dcfe6ef78e8b31861ec7ba3e4e3de3b3723a20c8f93cae1a3dc5888f52c9c2adeec38f93d2b440e8ac320a4e456e728920aad86c9c4f52b90c75de15643c6c58a430b6b91f3bc9923e14a5998f0f4865611f2b29e370507b918a58abadbbe4e13f9ccdc2167ed711f2b28a9cbbe3627ed723655d6cef1518d95163cae1e87097c36b68f91d5449f98f394866ef77a92f19c7b33c25e9b819217ad142cc974c92b26d9e24296bbd033dca481a4e54493d155a51467c74f70d08720a9f26d4a1de7b4b90327c4fbbc43a9c9b67c6c4d89733cfa33d0a3bc4d9eb1d0f52f9369f3daaca4893c36a24368a968ab13769256cf81a3e26a9)
(k 9 15 0x11b23e4f897cc4eb7b8912ec9f7fb2c30c3391e8fa948f91eeb4a82ae7ed708540956eb8b91f3fc5d92e245372f1fef75e85dcec97a3eeb17625e3e8db5c5d93eff176aecc43ae3623e972eccb7fa4642fd04ad02eb828c3132eb10f31dea33dd681132917b867c3c4d89b67986f720a7fbac3dd0544d223ac75a27050eb4193643c9bbad66ffa8a6440dde1d7058c8eb4a4538b3a2c3dea176ef20c5d9ea3acbb8cacc48e328fa6dff21978ada1b2f1af0b3fc132913ad4f050eb4295a51d3e95c4c3d6563fceb8f8a742cff6b84ee7aff778eb33e27218daa435c75936ff978eb3bc75c4c759054bb5e360b37f9d69916b3918e8d833a2448a65feef7e8a53ad0b1663e9234d8919e54a3f5d72b0da9f131929fa11f859cd121feb33ad329123e4f81e557313ae0a1e61a27c449333107f4dc8dfed720a85a46434a7c2c3cacb059888f9230d75ce5963ac5e93ed71aeff1662cdfe1d6c717a5498e43c25ea69159bfe5e35c3ad23051aeff8da6418f0b435d617ca72cd3746c878be45d4e14e459665f75c343ad0659b1d22ad017e733108b31e72a53c896b5ceb3fd0a09f6ba7739272f71474ed8e2f499a9859a6642ff48b2c4ad965986732d8e5792b32d1b09f65b1c46e3e46e422ad1b95a6e622f44bd4f4bcad8632c0cf3732d031712a47d032b13797a3eb312f5991f0f756d3b9ba3e12e572f41996c7759370914d98e90c7c0574cd4d224ed0ab313b638a3a4642cb7fbf632b1)))
(br 122
(br 96
(br 136
(k 9 15 0x20c3f65e2e67eb320a8da2a4161e7ecac415494ea7a4ad2f7ebbc49c2762a13ea19ea1e564f6263fccf1fa46e7aefa5c845d8895587ba3c43c3d6620a9f07798e594389d31e0aa520e43e568989c9f46912789a25deab4590f3f4419723f6564550f1fefda4acc43e7a48d2b4bdfaef17632d2b44cb24bc7f3fcefa5a3f214cd04aca0a89889c6c85bde6a0d282a7443d0224697bdc95a5efd43e929923e10f2b87aad6621c9790f1508791a5697bf46b86ba667a4e6262850f1b7789baa68da3e3be96992b249ae6420f7484ea79a7c6b92139a643e92143d3a8754a9c408ef1028f6383ce6e52596c7498459274acda69043c3e562e4ce10eef798779a55a81559374ac82a27391ef494f8ef11d3f4ceb322622a8dcf5de47e4235d133ce929f4cad49792767927237130da7e93a8706d14e9d829ee2be7f93a6189cd421cd747d33214f88988f95a74ad09b9ed3e658899967d55bdc3e90f3cd3721f0713f1314e47a1f2b4ea1d5229489a2ca4ad49ba562ae271d26e2ac9f6589f33cab89ab58f33)
(br 130
(k 9 14 0x2571d10256a3a7907fa7c2d5deab9695a8926447c499a55a21f3396a3aa925635cb329e7e9a840a372b03ad172740b1ca92673556853d533315297cfe3a1b49f09f53c6c5064e28e9f8dcac95a667581b53ea78dcfc9584f865a5c870f68f52986664fc24d032745b1ebb1921e1030f8d91321e89a36ad11943d0665a261a54e9d9a88d96ceb15a226a7cd52b4ec3d5226a2750296a4442e4eb5132eb0814d6a70f5989dcb44e92b2eea62a73d2a72d55c3dde0a54793ead11e4190e9d0296570f56a5a8e9bc25b1323acb52887cac23d4b134e881196a556a2c2ac9f196933484fab487a562b66797c6b89a7502b563ce495a5e7fa3616aab14a5aae47f97245aa4a3a3e51d1f5ca665a53c5294e7911653aa48d9fe992668389326656b98e8b920e27cbb77ccc41d0f659de8b12644972b50a55c91b54a9c52e0e8d91b9594f19637cadee29c4fb2d071feef9991b8fa653b21)
(k 9 15 0x2327ba269f1bc43c89c652120e87a2739559f48c854c860e1532f4861e04b49e72ab89a2c8da1e1530f9089cbdc3dd3b0f13e67c4e32a71fa43c226ebaec641f61f154b420f533fe2a879234ae32fd5983ec5483a1e89cb43ce2a87bf5de1f432c7ba3eb329d035313e53cdc59aca44c5dc1d0f2ea741df07398ef3eaac8792d2ee0eb911f5d93e2ec43cfaf751d1f59bfe429911595845c4d8e46c2ae168dcac9684fc6dfaef22a85b1e620f3418f74786d4fcac4ad1e6588b89b1e3229ccb2724fa47130cf19e8b4e88b96c1c46c8b6b8ef5d9194fbf64253c31d17132362a61f310f346d2f0a74f98ef744eba4bc999171396c6425cef21ec73e84385f3bd5667c1d1621e79464b953c866a1570726a2ccdc7b939898cb14f373fe429f0fd8aa1e0f22ed32ff27a96ae642ef1192e51e7787bc547bc2c90c3d9621c4e5567d12f8c95d4b6728b89b1e82a504ccd2ab14f1b9c9132728ca9c8c9fb2b7b8959ff3320eeb43c559394f93395c4c5389f2ae6620ca74ad32f75492b2d49cc4c7f8790b593bdd13408eb1ee89c3e6a172fd95aac8c9fe465722e65642d0f0ea91a1ef71731325e89bfe92995993747cff14a40bf45a8cb5290f67cbc33d4a32d564fbdc55cfa4088f0ea8b0b508f20d02529867622cea9f13ea491629e973eaac294fa5ab3e7313638a12e44f8ff14f0749aa45a94e4f887ad47910f5a8f3392a4b955a042acfa3fca74f853d2e25c93659f58e44c639d487aac9ba0ecf45a9448e0e43d7229c41d9e8b27e6e1dc9f8d87727cb37fa66431d)))
(br 92
(k 9 14 0x16a75c145e891599d7131523bc7797a9d096ace26914c885a26b321689b1c9cc356acb18e2a60a0c395a3f3986bcc5489186855c4d33778992a424672bd20b0d75c1c5e90723aa953849b1d6a20f3f2a32b152bd61c6c3bd3224c59a6450ccc3ce1ac325663853bce1ab540899075cbd42c35ebf420a42c354e434bd6184e61b2f05ea4673057982a54a5e9bd962742729b0559cacc9748af53229427e9cbdc914caccc7025dee914c89d25d86bd7ec6416b6148a3a266532cd763ac308a929ccc2f5524eb0c2ad02b59c87520a6196a8d2041d89730cf62d556475295dbbc3aa3a14e93828c352aa4999561528761af4e241c2060a5e8bb43a945486d20a83ccd4a6f1020939c977070ee55acd1ab5658c3122b51571d2725d8cf8ea9441ccb4b8830978399d86bd7e825dff2f11d7fa1f1b09125d965587f5dc1c948a14ee3afd22648d3b7fa1e283458388d4748ea1eb506f829fe87a765e4a51d7eacc75847d2ea1338a09664bbad22bd4cc844e9229092b7e91d43c9121e9d13b2112e25d0efd7789d2452110250bf443e729088121c95994a17ebbc4292287a4229481265fab32a54e1fc9d1763dc8491a5e8f92f2a33f95bf4276424ac43c8dfaef2420f69d829ee4ac2d8db3f3bd0f43aa5862449fa3ebb0fd7983da4d2281081436722ee7e19687266464f5218388f29c95a4cab67bbc4984ea3c23e569367b1c5d839c3ca5a4e912eca22148f932bbac8ab1fa9933acc4161a24cab8eaa56b11)
(br 136
(k 9 14 0x12126e89b1c3f49aa5677a1b394855631d2199a2c7e91523a4ece497bf5de0679250a48ce425d26fd8692990a9c8799e1b43dc848f879cfd2f95bf61a25efd0fd948ce52cf72177b0c3cc86b3d023f489b1d0d9489ca4263cdd130ad9cbbd1209b9ba26c708b67a2643bbc24e969388744e730d34ad42744ea9e2a7e96a8291b2d62620c4893a8a894c2dfaa710f4e96a2d62a14f2f21dfb2b12743d3a8a897bdd2743d6a52d2f4adfb4959889c74ad089c75028520a8da1e9d2928d94915a8ea051b9cad430d6a15ab59790f09f3ce7ab543c5495a468d88b061d26962ccb26b978adc8d2b46c489e74b43bf5de176598558ea44559164a4ab48c5d9574b14e5dc6dde47cff59bf4538538ee7d598911969fb3859cad1b878ab2cc8327c839debb1769345a743bc8d33937236ef7e90f2661ae7b33e6e8b8ead6429910f46e0a3dd3e4344f67e7ba2a87a148d90f959152da3d0e51482a8b274549fbdc7bc3c155153de3a51d053dc874e89f3bcff9ec853213e4cc84a8a7224c9f8689fc6e7b0504f9373d5591d4f532f704ad1e53a7cd743d0227cfa3cc694161a875a83bd133d87d144b54cc8489a3e95a1e4ad1f90c142654e89bdc5d91b9591b6b9e64e52b35e5e5792b52d157791b038a4ca79ecae1e87618296be55cd425ca5afcac47d07157133d89f6589d1f5332108f95a262b60e24e9f18f0f6590f1f429d39ad90f4e67a9d15b41e720bf5b20e17eb69330ea2ad27c1444d161073744cf6558c7264ab65bdc21e959ae8120eab03eaae568f9e8991e73741c4153f131194c91f2b4ea1e66a9)
(k 9 13 0x18e5e8bd17a99979e611661af4f7485fa8314a14a5ebf51615a3ad0b0d2f5862f5333709c92f2962af3869217ea9c31c5e8a52f58f39568c72f6371314a5ea0a8990553897a273542929097ca587130c340bdc4592f46e26136811372f7baf475a361226914e819cc155a09c90a819a9335654a8710653c15e62f4409395288b5ec4c22d4a22d7af714f2a733568a50d331131998ad75a0673056589cbdc9793323aeb7bd849792f32dee82cc42f6260cb9b9ff1d7b8ff2b4bd82a45322f477c149b91d77d848e8ea4ce0a4dc57c4d0552899cdd135ece46b886a1cea1d63a157595287f94ac307754d8653a4ca3a66ab8285d9573315643b0c8b5e9c48e8599d7538284d94f53878ef2cc8ea6dfe23ad73bc7793f1314e8fc147594b0f8d84daf44e88b2ec9b5eca47794f0525213661a384d9bcd79e877a4cee53c760e9921a1074ece66a0e32d2d63a4cc29ce29313398a7e0a156f71ee1ef5382a2c9d9560fac746e0b33528f710f5d9ee8b15620e97978c73793f335e86b91d2ecd727c1d1313e41e528dc14416ce13f059dbfc4ed237f83ba6e370f4cb2e42a9))))
(br 92
(br 136
(k 8 12 0xb14dca730cc72cc4dccba2c5c82a425889363820cb35d8f34d997458bc7c6090a3057624c9929521262296570581b5c295ae22e27e774ae62a153897c6428536214918c891a7ea13bc7c4fd5b4b94ad725e9fcad861e63fd766ba056b0d089979399b889988d795a7a4ac8da5e4e65665257050ee2c52124e56a1538ab121304cf55966991059888ec6d9e9314b4e6b659d0f9ea1d6a0bb97a7f0323f4b0f7230a13694b2b618bb182d723e25c87976a59ed162eef)
(br 148
(k 9 16 0x1de931272f254348b5a385aa54ba2ccef378892555613ac73bca720647d8eb5498ef12290a55870509726c1e55e9310a4d8854391d4b83ccee439e46723a9722aae2e1af593ac5d9ae79c5c879e63bceb45d22cf077b3cf23891e41481c65821e49792b43c650a93538b329c4799611eeb29e3e434429965dc5d0383a4c5d9e64acf32ee3e272672aea8a8ebb83839976952568f6baad6a12b45ec67908523ec6951078b88f19ef341e1a2adde8716a1aeab26c6ba84f61430733c8586810af26d2219ceb508829c44d8eb2155e9110757cccde484911222ac9b21a8ea5697408a126c95a5e46531661971d1674bd6648cad2e245366f8b848a3c4092e2152aab1020df0548a6c48d1e48d0e484874ba8586bd18e59a5641cb332c958854ad669519683a4c39a6c25697839df3337886a32913cd2b1e65d12279c8c0ee33a6c9724cf24525641d2b7593626c851d691659be2e20e9308395a5c2f503839de670ab4ae0e24dde856182729b24e1a33e06779e475895a0d2e40cef1de79499c441e06465663cdde2452b43c758da3bbce1a8553ac479a4663a2e40d4e2074747481bce6e060c5cde7991f6741423dd62ed824bcbe5619d2b0e70f21e7f8c1a7aec879fe91a45661d72f176798a8a24eb306561d72b2ee42951064788524536bd2364b92b232eb418959cd4f09595bad1e2550548536c7105484f6123054791d4ac2e921379febb97ace3e082cc50303055a24eb5a9829508dc651f4baf5ae26c26d768740c244b12c8bb21d0540acc6092b42a0621c8b9fd76950a14b8eb598914daf4489ae25c7f5d8bba887fcf543218394f1e645dae47d1741d7767121829052ed4999a9f3b122448ab2ed6660c3c3d9214b8951772160a85de99)
(br 140
(k 9 14 0x40c9dc5d0211797a6c8bc7d2a10e21d2137c8c97a3f3b59aec40c2ed0f1740b5c278439825da062e23c812560663bcc8ba76a391711f9dacc67c0d2210b3715e950f2658a742c34c740de625e9dcac9199ef314e7f99f030eb978914e6762772f95acc1e67fa4e4a2cd32c7b2ac42c521256f7a392b1ee9b32c4dbce460919ce8f25136598b35892d90a667648cff4ec919fe9d897999bc91a5e48459ac676992464ac7b1ac9b97b0eca40c4cd374089b58bcc2bc9790842aacaf25d02d704bcccde2469b4c9232469b6187ba6ccb8ba46b2bd065c5e66919234fd47819634dc4d84bc7d3795a549f93735a561ad36bd2763591e4d8c195b1c8ba462a2992f656b3978b331c99c5c6092e24751598b311e81558c70de3ccab47a545392e26ca73791e8152837a5d7b2b7bc74958338cb4b976a59d93d51c4ee9e95a060641caec7c1764bc7e771740c4fc489824bd3eb64fc5292f4f998b0c753b15e4b9274fa395d0b1aaaba978fcad2a10eab23c67a66af2743391d4ae2e2c5862c5329713b2652e1bd5e1bc814da457a32c485179dc7c23e9b23e8f5284c9834f45c60c95272b6392f1233f08ea5cbb8fcec5254f4fdee8fcad6705)
(k 9 14 0x47d8e8191f1e71b778910a79dea73cbce1a40cc70bb35e36ef10b6b896ced7618e539e5e70d5290f47c1cede4bc2c2cc9b489e72323e26cf391d2c51e1e3fe3e25c99858b320e971329b91ac413665c1e468f84dbcc99a3e97b5e37595e883cfcef1de83c0c4098e598970de8f5e93f31d032cd2b4ad2c63a0677856d1f4092a59a645aaa31b95cbc5984da949963bde3a4ac85c0d071479594f9da66ef206958959775b1965dccc53996559774777c3c43d8e26c4a91e791664da457b2529e61a6630c2d8f65d9973377925264b56392d4fc339225dd2d6612530ce626d234b25d7b1f82cc447d0614f839178f93b77cb5764b43ca042acf241e5a9522e4ce76ef6b87912f32e3e8313265a44868670eb96a460f655891f28e7fc1c8fa0c4cb5c8fa0e6720e92986256d712f074cbac8f93b9594b51e0e12eff6b8cb35d1f4ad077590733dc41664da463e49451cf2918384ee3e9723eab20eaf6bd657a12ebd1fe7729f0317a409821bc7f52cac25e6651d335283da853b4ad32ef29652d4f2633f8589916a4ca868e1568ba0424e560b35d93e6299a8c1e3a12618f391672b52d3cff27681a162174f1de4a17a4086f4cd1e56d71034ec608ab24ca752cae8e176ff4ae66ef14b53c0f64997d233f859392ee6653c5aa664cd9c26caf2eeb226d7b25a3c1c574aea5e7629c7facc4ecf64ca6d224bc6729659d2e33cc4528cf3b9582f93b33aaca7186976b8ab24c305568109598a0e59a641fc674a82fa766140966a55dc7e0b21))))
(br 96
(k 9 15 0x265668bc7c4c881256522c32933cab19e9990c1c2ce5e23f2b45c27e57038291706745d3e55cadef1909908327cbbacc7c4acf24acbb4cbbd1d908c72b258a0aef19e45a56818cb6390511546de759779e4a791195903176958398e2ac35c8c8da0e506567326e63d3dde99988829b4b190e9ba0423e0a9520b2126e4450553c0c4ad1e2574165b1c47d374f92b20b034791b0fb2b40caca0b175392b23f21095415771765cec1cc8f27dee27c951ee818b905818416568f1ee575174ab2d8f1d8ca942c5054a58e416421052c64a3e93b1235b0829bece54c95a7aed32b31535758e5050590b2e322ec8c8914ca7c244bb4ca92b324a5a91d2cd32c78f8bb216266a6b38384f8995d883a949990d0447d3e265761764f922890913ba6643050ab4496a4c45d8d643d25331128e5dca5deff14a18e0ee9959c74296b3210a72ae2e2d58e59ca63e2644ad32b32572914e55855ac51223e7f9dd332183865a4ca72548f8999bb1c4cacc5994e828a75892b529b497a2c19e8faae2e2c447a958e4acaea56b11331d5998427e8fa9e563cc23d4b2b6391f4752b599ce32eb2064162e445421162062f0556890a23372568b89ed2d2b81ca54e0ef908ff1cd2a0de87a2c4f652ef4eaec3097613735c66062532b11b9e929959cd2a1179ea232927a9493dac9214f6231b77a9d3210e4aaec3bc955da641ff05819de4dc12a77a6576ff908a73fc37a2e334f08ccdd164c44cc85de4a97446cff22e4221c952928ca2e2e22e21e37590f34977b2d4a12a90c6c90a570b22eac9171598ba1e32a503ba66431d1124c90b0a59ec6c53cad0f112624491b3fd111ff314c89da3695c9495a2ecb25656636a78cc153ed7)
(br 88
(br 140
(k 9 16 0x488c3410ae3cdee67a2c1e61a8183cc355aa709527d562cd212f49539a648198e31c5998ecf5689b94f0314f0d31de6022eb70d4dd5a2567333a6c9b88b8698e40c95a3e73116c733acc12e45c355aa79da940a7459587d22aad99d362f50345e0e23695a768553abc8ba468184292f8da475b5389125cab2431b8f8409575345c8dc8442c34a792a4a54f038389b10653c5453a9419e6221e8a9795b0c20d862529dc7c56cfc94a832b5384bc7c419373715a4f50aa78b84e47e42a9d0726f2f26ecf4589122ef312e5388157cad2a17f49867ab3179ba3e836390725245c852666e63cbc277598bc7d66eb276818819f44fa666e2429912ec38f8359564daf60e4944f9f441a6e26c9192ab4b5a4615d5b47e767593756d3b3ad229959bfc4ad4e27c86c3d164ac8b20ab306140a7c4390f45b1c5390f45886c3d660c286ce5154f88b63ced4a1668ba9dd61232321a90cec2f6a690c95fecb)
(k 9 15 0x20f5920e3bd07acd1c9d94175a632b14a27eb214aef0efa393682cc44de0eeb1deff3387320b3123eeb13e48bfd968920a436765790d6191f26e8695625c8b3ac1dd626c31e2eeb1d630c2fbad56282eb9bc1c63bbcce41431e0a43676a53ad973923646d8646cc723614e4d9267f9bc1dd62450520a1dd22ef123077fa644e499618af08ac5cf333e724e49955b0c5a932ff77829cb5988ad3cd875911f4ad873986c4425e3e8396643d2b037d4cce915e86f24a53c3e06040a9c6f3cab50f0cf45897a1e679e54ef386879a9c4ac9125ca62566d25d4eef17a4ad2a778bd3bca61031712b38c0c25bbd4f0757898cac95bcc25e5656d2b7992b2f6371f1395588b26e468d8cf29ca39ac87a6e065e487272919c44a89353cc65707246798673ce9624d3106750a044992c498ee563ccad2064295a33881799b43b903368bf0733d1641c98bcd56ef619374ac14ecf9bbcccb1425a853cad863cccf8bc7c2f52143456642679c8b34344d9664a8be65d4d220d659936658af92d4e81136578954b94f4726e38936539961cd2a9395c1dd632c3be0e26c91658cbb1ab48f83baf60e20eab32ddf4704da76cb86c3dff29))
(k 9 15 0x63cbc7f9d6f71ae759fe98923211ee47cf331d2a4bc4f98ef70a72c9e68f98e95b1845cf48b88f63cbc63bde6e14e65c5c8b27c79a54c74382f92b070bb2f93e9b26e4ddfe8fa0c4593ed729c8f9fecb90a941fe955588bb5ceb45881b5c40bad4e22e8712a20495439d5864f475a55332909ba062e81899102a5638c718f634dc9d4a8a5144eb09928a7c4c95622d4ac704ea05d62ad4b177bc74458ff4c96321c47a75862eca9a6d171764ba6421d366ba2c23c9721c67b4aa6c397923294ff30dee2649d9ae619fe671af1790af42d44588753a96623dd218e8869deb57f917052503152962e525de8723a3a8ba22ca745d4b216b92b12f90b5d1f25e4be564e49723c778fc342972b43894cae42ef618a4c151d13133d365594a7fcdc81a9c639364ad033de3a7facc7f92f3cd871f09ea57413990e26e29657218e93925f494c4919161768198cf452cad860d7494f42b55612f2f5dd2c1ac87a48a59ec6dfeef05d93745a962e14f3112b98c16064dc4b8978dcbc25e568da1c4a65679a3f057788fa5c458abc6ddea590b5d3311)))))))))
(br 118
(br 96
(br 101
(br 122
(k 9 15 0x265094142ed4aff236759114388dc462623d3144539047d7e731b8285596743c2c93a37092131308f4264e89899a3d098dc166a2eca51ff3190a7c0eb88a134912b54def219790b109456931325e95bdd1e10f230852068a4b5214ec4d3e13e4569f0b21290c4d5642d13454f7101244bb4c93f217facc2c9124788f1f47f86f3e91e755191b059085ce6566982ab53e2367b9fc989598da7c85890ce6764c636ff55890c148da22909e4485fe85d2413343a3e2248447c6e0a10e82a3e16093989c48d9ac4592647692909f5ff3924285a4e8dc254ac70a312b59bde1612b31d1f2711f1b8281f546ff3de2a1334b46d0511b9e895a3c9f31e0b0b98859a630544c5d844cc4ce272912ecfaff9081328f82a27272264e489265ff218092322646ebe7f24e28cb39c91b1fc9731d5b2f12746c0d34951c8e7244e028f2469388f8983aa3e369f84af42ec9f988bb90891d242d4a39ca42998a9271773b4cd2b82843cac95c842c98e1f4a487d44aac5260228cbb3ea66972711e4f956565394394b2aa594cc6e22122244eaab11e3accc2acfa4151f3b1762ec9226b553a8ad2ee771b84bbc1f48f2ae2a27c378fe4f87f3bc9f88a049d8a528dd642451c550e8f918a34842647d9088723c999784c9f52f4ed47157f87d13e97a3c518a728e5f558d8a30a73f8b37f88aacc30a2ab547a648d9fe46d094551ea523a8088aa9c7f95aac8a9331dcb221481598a3c6d331471547a7e26f9)
(br 128
(k 8 14 0x8f12b4d61613332d54a18ba7c2f53e2c54b63c7ca5a665da3e2c436d2e22ef13e7789f8fc8449e2e7c8552d6431d28a488aba3cbd3e822c9f32865a2a5e4212b47af4889458589d48a7e4e28aa4acc20b2bab8fabd78c4c91a2e14723638bd31cfe31ca7c8d134792744c429174d4ea24f0b18f2345cca874f8b08f156acc11e735aaf43296a3ab1e3e4ec5190f2947c21ce621d571777c244789d31cf14f8105abcade29f0f9aba3e260bd4d5e2224ad6391e9f9383c4de47acc2f43da653a4d5e29f09f24d62c78fbac2cf2318e4ed7b1f9c8b323e91b1c8faf5e2938969354e6132321252525968ef2ccc727e731f49d6210e93af4ef4744f9617798f1fa592d49e0a899610b38f9ccb094b8f91fa7ce413f7392c9ca78a132aee42ff)
(br 146
(k 8 13 0x4443c6571308f5e91d4ad8f0b0f21dea5a4bf41df31177214c85293a3bd32bba4851d24c71464caf44cc84242b385d3e72ff28e77a3614a59bde3a46d2f7585397c3c54e4ad567f0ab2aa363c515a3a3e264e45596651c741ee8f529661bc8f19c7751d1dfef9089d1d2b5e8bd11589a429f858a4a94eb7e84facc94af48dbbc5dc85fe46c8dc748ba36eb0be4acfe53d2b21d1e46d3f1322a1ac4fd1e2648636ff7ca8427e164ac559275ea44829e29f8984fa2efd0b323d1b3c53f0575890a440fa48a8cb1638a3779662ad7b3913249cda45527a493578a422c485a3721416729f7fa2418ef73f5223bcbd08b216bd98a923dc22cb3059cb1d4a31cbd0591a60a9f758b4af493cd4f111b9a97b2914a4f9de20a51d4d7a28cf74151d9ace4a28a38a869216b109d63966f79c90b93d25fead)
(k 9 15 0x9184af44269e4267ab314615649bfcfd4269ec714a4c87748c4c12152c7e167ecac9594f7f835a66295774f0a55dcf612ef1054f8fa2ccbd44c9f75877ce443a7e122d4265d648acc215325189326562245562456ac712e55af45ea0a489d69f25e2ccab478ab16abd4887fc5452ec2abc153f1305aa4482a7e1222a47e0a9f7fbbe6289132558fd3fd095e852c44529ff214f847be47facc0caf9aaa442ad6653c7594b3d7cc747b8971e255a9c559fc3ae8a8aa3df32b09aa2b0b29c3a90a445094d4ca7f43884d552213d7cbc5d642447a36f93fd4a9f89898bf44c5498a8a4aee42ff24e8f9315daab0977a844e54a849d6028d0584a062ea522eeb4f90913eff3ad66272a53ac4e53eff07d0fab345d2e2953f095e9110fd57662a4a72a5129524488fb3955894a7267519494e53eff13eeb0a328298c153e4bd054bc258e048aad2eb30fe3c50b4baf45254a3c5d64d440a92a584a7e2607d8a851c551b94bfc4f8b148828e831f1023d9069bd5451d242f4818fcf54a2c447d3351d2499a3e93a373d3ec25dead))))
(br 119
(br 86
(k 8 13 0x139aac1419ea32c49caae6a4157b0105d8190388c4c89a9458a2a0b231d53552568f829232270313a48a3e139516569d47c165215c83207498885264f1127a1ecbb99a462848f95c3ca592593a7254c7e02c3055ac422c8daacfaa38aa0a2ec5997a46d1355a4482a26c3948a59ed0580bfc4bc6197a55a8e2a2ae1e11f2b8290f27292a3f058082ae8289102792a48d84f9572b46cbe9398739055c9d4689d2622f514e47cf541833d5717293271571f15b45893a3ec74a4ff3dccca5a7b1b51855c9d171764583bc9d1b559f49da5eb32761233b2d9571f5889388f61cf41ee9616c7b2ae771f8292f1163da3c61ca4949274a622ab13b4be8a9e855a76949c6aa4bc27d43357ac6e2709)
(br 80
(k 9 14 0x439ac8799e4f9ec978ff90aec84a4240d0f92aac24b211563598701ac8fd202c314790c4c4044caee42ffa490155448c4c48a024bd215dbfc2ee5e51a2643d0ec394890a9487b0c4be2a90bfca3a1e22a90d1e4a456aa1ec486669fb0c4df226b1340490a5f4924228c809aeae07b98aee5f4f1469787cd562651c26662bb90d8612652128d8fd445092aa5dc6e96222c33fc406968dc25460ea3fd6afd1771b10140d867fc964251426af908b09aac6c2434753c8da7df281a1f25899dc2458651e267e9151224fc85fe2ac8aa6a3e91328c338fa6b2ae934784855c2489c961e14b92a1c949fe494753dc8424f4b4cd867fa8e028920210f257c8ab908fd263112225262af926e8d957215291152cab8cf212424553194821e2a21ccb297ecbd8646c4790e48ca44551e1f46b28aab8dbe6272b1768a844d571b1568dc9428f133f9465663620d2b97c55f2809234ac5d94621c2a68b1328d572743c439564c91327e8b1b8891313723e8f2f27697a6244c9f21e4fa1d2f9ac6e1213f370f65d867a2c7b2ed869d2024f976ff1163c93a3e87fab8bb4053b04fa3c4cf651aac8793e2949f276995dc6e42f5)
(k 8 13 0x30c8f8fa4ed1e8dc24489862456a455211225dc6ca2a36fd1568dc24fb3112b81a0a4851b7ca6229f152430343c912948d895c55f27d8985dc3c2153a4e51f030ab8192b7c9f4959568961c942ac8f2c447a1e7648c3e93a4151f2b61c0495a3e2ae021592a68b2b82848d2c972a62613f232225165f2b25f138a897cecaba5f138491f2aca32763e4a94553995a3e1e43c90a26ac94b485133ed7c90a22849557c8bb3c9b44c53d36a944393589a7c52d3f90a7a4393d898912ee76998dbd43993b9c85dc5e9e29697c0c2d67248cec3990e87cf51210e39c5c1571743d0f3b808f910f9e9f44887da392587a262627c485767d0a39c903488ab4f89f5dc9425e4291821c979dc8513017f855a771f105486730f03fe729927e2a21e1f230a3cbe2a23cab84a4287c4deab3)))
(br 122
(br 89
(k 9 14 0x14f222eb25e18f2f82cac0e65e90f2f7c88788897d2435a5f4f8488f80c8ca38f7959471397bcad3e18f1d4b5674ae7e2732513951c5509a7c2c5d9258592f758147539ccb52310f251d63ad3a63cbeb648482a4285ce485c969e42c9cbdca7053ce60a54dee8f0bb909397b89785f11f0120e8b3982a74889f28a9523dca4a1e72ab043ce556c795c3c153218284894ba9c84c78492114b90d648aa0290a664a13e4c87355d4c548e64f9563ad334588851ced0b1ee4ed465a9d690d845b842d2e8121e912757a554b54cd144ad0b3aa76c7075d05ee2d54190aae731f02a692f7ad925485764551f21f2f4141de8e245018f897264875dc86764944b6cf0129e989395264af785bfc4252e485114c93e22af91234be929585711675a9df3454791110f5b91525d3f2109f9089f1472f8a88acbe1ef94e84b953214948fc455625e21f2f8abe41aca9abc85ff13)
(k 9 16 0x84af475a36f909f85a0c909110ea41c855221f2109951c05095ec7c87890a64398f7479560bf118dd653e11b87c85015e9010f211e795588f2ad0f115491145461c3c9790f90c6df32b08f2ac43d7a4fc6e125142ae3646cab54c465610e3fc042ae4e9120c8da5c7fa2c7f9569f09f8d9fe2dcab2f4ae10e4faac3bbfcea30c972dd3aa9908b70be1de1e2d4ff1b0fe4b90f6190f16a7f5b8a367a743b8f645853d2f21454d6ff28e46d1561848a5d4730e46266679ec6ba78630bda3a6741123455aa3c505fe6783389e6ba7aac33d47479fe1fd5628e9a9847f8da7df3130c7978c717a3ad8e8f7b8348f3593dd0514682aa4aca028493f9caf40891e4be41c4501ac9115486b20cf711e299e44187120e821ac83296533ca8e722d420d47411070584b1e3e4451b0c788cbc6385ea3cc72ae72f71115489f274ab31c43eab1b18e831062f4a980a3e730595834a3d4908f28613351114d53ea90478aca86373584af626ad19e87a2643c43e035722b1101b4f35988c6c21f593acacc6d0e3adee1d687a3d1b82ce442dee2ee1e257059c913849390a1ada27098dcd41ccab50a3e2851f8dc853e4bc88c8c9c9119bc6c28e731f2024be1207d3aa1e50c26373521e3ad0f416720938dbad0f88cac46ce646e3e21d1f4e8631d44ae3687236993ec855244451c5497c2497a9e4bcab043cbcfa8123e570f24a2a4979084fd5d2f8489f1462059f2f8a89ea1445cbe1f1312f25e912221ce429f9b89cc444450f2f4865621e631dd2b26a9f89c6df2a7))
(k 9 13 0x4fac48f0ee6397a1fccf43d8627dd617ac3186114a975c151f2b058cd5d6156b11e2a314b61c158e24aa31fe61c157a0eaa3415531f15225c8f5e93123d3e2a50388c4c95a7a519e2818559f4752d64213f2314f43d0babc84518f127eaf1705b22c679aeaf038484e61e414f143d532b26e53cabb3d0f95c0d8619ea942c589464fc7c4e5f220a9d10e4e60a8f3c53e222a13c50554cadd611e52d6b031f243c8f54882a0642c3cb145895a7481a3c75bc53f5789a9c4fa3e47d4609bc5d2343a7c9d90f0f078ced464e5631f848f115a95c3c5692d4493daa92b2b68a5aa3c4788f2d6071189892a43474dc8ea433f12d4295678895d5d1f132524a52b8888592882cac4a6b6ab9cc3c5889927cb13391e09f1bcc29d23cf151c7dd613f85c8c75c7c85a3ea34145a8993a8973e8972ed1b210eb8f93b20aeb929dc4264687a264d4b5909352d48fac49a96b2121f059c8b14141e8ab2192a244e6464e4f192a3e3c49ac8d2558a0a89ab5feb3))))
(br 88
(br 101
(br 124
(k 9 15 0x4648ca032309352c5c245e31311940509919012a68131e2e12548bc6266f10d9183ae570d8d90d3c50112578b5c4896a494b5309454250a4ac164fa155ae515232578d7e267f1218b92b2ee2a4c43c65648bae3212b9cbdd1b04da468a2d67331032ce5224f49b5dc261a2a27f0fef110a555e291899171152154f3712a28e2b0d10e89bc5af2f10d3c5ae465011259bc34849316392546509788eb86dc50e3c4c74c9094357a4cd09266455252448aa166e86b5c6392b86bae2e17653a1cafa6d090afce61aeb8d9214249293d849844f6128526a1423ec6e8f152ae92925516221f44953d3ea64488fabda3bc6269f11b9091b7e8fd28b1b243172424651b7eced4a574911fd112ac3fa1a55c55ae5253d4c49dc342445d8b59ca6e1b1b84bbc0debd21e5e0c32126a97c5492a5ef18981769b77cc4a3c94a3c663613e6b82d2453935ca67f1ac22d365253d4aaec2c34b55d4f988eb9b8fd9e93115b3ec9673710fe2ec3f8d6405777d13d3f8d65ddc46b93d5d9450e2ed01085254b598a7b71378d72ecae991ae5d842c04d71369108b4daecde1469e9fc6b11659aed0e05b3f9315d8e44f4fe4f5762d2729e96f1fb4f56e6221b454c432d76e22eeca4f531bb9bc98a7aa289ea4a6d3c6ca5d4faf64619c809ae489dc4950d46506486021de9b5d8831fc3fa6c4294aa36b95c20286ad53635d2a1229b12259a557a40432a447d35c3e8aa495014650ab34c9bc35c90c04ae2029b3f9ee25486a328b21a808913f632b35da1c21b3948a026baae76ff)
(br 132
(br 134
(k 8 11 0x75cf4256462ecd78a86507f4f9ae48a55d65d0d72ed2a2ed4a26c52aec4a936d75a9c49aa5e3b86bc6c4f9236bd5ca0bac539773b8c8d710135eaeb3176a513e8dbae7a850ca1164fa6cfa1f49da15664651707f4893f1b0bd4d9229dc7dd624459a0c4662e9f52ce43c8fe2f49f428a322c28cfa6ba14915986f1134f913246215673b37c5d4a1172554f1f23691a3e1e4858ba7c52d3b8f9534ec18e775f8d9fdd6ad)
(k 9 16 0x25ebd16a82c5c3f9174fcdc8baac979174fc6c4f8892b45aa2aa15e92359bfc4bdae1fceb0df172cd5a20a8ba0459aacf1117415022cd5678c4411275ab66b1b4fc4c13f114e69218efd4e4272818b97a245664451b4f89112a52a7d8e891398b88ba04ab4fa6e6235cbd2945e8bd45d3eeb09f7f9e235d0ab39e81bc91aa69f529d68107f3f53e75af43f53e0deff0faf151922b320aa2841a447faa87fa483ca943ad063fa46bac756c7c2ce76789236385ec8ceb17a2b5538b891106ad63cc4a11399b939122ad63acc5e966d797854d0317136bd0b748acc4195a4e4b748b1e3e2a6458ee54daebd0859c95a21d760ca8715a77489236bacc41895488a32aa9aa448b56b1dfe1b4a509cd4e2e1b556485fe14aad2558f311125296f1f099448a35690ad7040a94ad22e85196724e4f122e85abacc3c88b3690aa14fc64639fe7e8fd156485fe63ad44f9fe8509f938c78fd6d1245c28c9b37af44e5355ebc44f84593f3510a5ace57aff0652d672c79189aa7c91a3e47dfebd23ec7759230a142c5c9081beae8591bfc42c7d67011494f5668fa4e45c295154f966659b92747c97c55fe45d1f49d561fa4489f45c8752a0493a2ac799848a0210b5d44cc45da943793943a428ba3eb39d89e887aaa9411341286331514a27c9b3e93b4a8852d424a7cd7448bb136d750cc636ef))
(br 140
(k 9 14 0x12f50cac959429f8a8f159c4c06543c553a1fab321d0a10f23454b7a02b32a8909e22f5fb232424d53b78acc484c74ca0a22cb310656b1e771534bfc4e90a27de223e7fbc5215984293a21d46b310d4ad0aaca7c7fa0aef8ab5c808f17f827602869e2d70ee22c775e8c722c9caf499379354e4994f96f2247ea550eff918654b48fbc47b9e313092a6af79c9fa10e959082f8ef3b96bfd66910892662a21b153c91b414a9a0aff7e9220869fe9f3cc555a18e1febb909b41766d7fbf4568ff7ea452a2448aa0a4561ad7087518ad63953968416a6c7112ef4367254c82bbdfaff42cc48a8d715ac72760a254adaccc7202255fb3b8f8255230d23e9b939404ad24676b32024ed065689923f3b48b1dfe49d1f2469aa4e7fa1c9945c54e2eab8abaa73193c153eeb256256f73f5664ac90c2d3e3f50b6392f869de4dd1b44c3bd272f42c8aa422edfa52673237f8b331c639de244d711f6396739033a0dde4592d55d66bb90bfc8a863c54eb9cc34176b37f8838f98e47e56214bb77bf6762629f18f2129e54e72f74344e53e3bca12731f9dbf62e4cd0d1d636c844a89dc85fe22c8563c548fa3623f3b63877a433b7fbf41394fa0cca20c49d069f38a760aa5)
(br 128
(k 8 15 0x3bc4fa455642d8e4e5fe27de32713217a40a1a859c824c919c97c638c7779fe895a855a144e5567faf47fb1e5a272929f4929129128a8283b912ab3fc7faec7fa3e73929b426ce2448ff4c83fcee4d964639fe899cad64206d55c7dfb3124e6b92113f2722e7793ed74ea1a27d8e1495e89963cb42656b210ad524995ece5fe272bd4344e57b35495e3232424148555de244d1f13b212462263ef16b89cc7d232461dcb247d1348d3213e37a15132d0aa9293b48e724f492a26af217facc10a78c4cfe4b4a09454868ef110b231398298e2b53a48442ce61a17c86ce5e3274f93913986c9d237f89dce43f42b4c73951af4123392a86742acc3c939938515239c9945ecd5e21e2bd2644c90d3c4655ece50a9f051224994993915af1132854fb1e3eeb)
(k 9 14 0x42c35cbb52a2aff2167f87fc54eb8f88ad84ff89a546b91f528eb7e889176b31766bc8ceb7fcf40d63ebfe7213e50bfd7613eff6b90542c4ea16d744c6b8a3c2d769cbfd6647c4f9ef2744cd71495089928e9dd25393e89dce512ff8ac9431e3e95a261566bd3c4888d956b56b93b52c7e162c29ca044adde8f8b51b5aeab139959d6c78291b13614a9f24512294b59cc7c828bb8dbbdfa2944f9767d1ae27cd72ee4b4907d8a92207d8ad1d3e59d4f236ef5d8956ba6409b8a98492a443b8ef27d3679414fb391698a8de4886d26493d1d3e2943c91b151df0515f33ad6722446d2724cad5ae897fcc414a7924a6d0d72ece2b59892b1df272771f1af2f8a9d61fe97a4e1f646bb0b5136a538891a6c774a8eb454fad7a490525e4edfeaf922a50d21dc931de9b2cad432845cbd1f3bd3635d3195c54414829947f9054fa94f248bae730d0569ae4596663c165e1ae992266baacfd24a89c153e244d72423adfa4c5152960a9f2724e9214e522b30ad75b1e3e31c1b55652bf5272428ab5dde294f70d717d6a15b452d54b27247213ac5988d89f93c154a244b575ce61b1116675815b498a890913615253959bfc82a2a2430544566d718e4f8ad7ebae3e4442b5d7050adacc55210d722d2a27e224141fe571556d262607fa549f9098f150c77fc8c14f35cad27cfb498991548c2b693137face4a2460f23eab49f8ac4c277398f84ee3e93d262a15a7d91b5c26a9f8d935939354453b8f84ab5c8fa4e9f24e1e63eada495f27c3e87d56c9c4d448cecca4ed0b1f9cbae1af1)))))
(br 107
(k 9 16 0x45d0525685cdcf12725a89ca9dd678c34449093690128502225528690f7caac27244ad61a7888b97a891313ad2a4b91743d130d0a14b90f4484ac3ca175cf61214ea915277aec5793e44af6331b09b2ad6a0bd96854cff5dcfe42789b45793613a7fcb4f148576f90f92ae9d2465a2449d908ff78ace4a09b5ac243e482ace329d12e2d53609590cc52517a549f221c6f59a47195dbfc929254abc65e24298a544267a21290a7c84a5662b5262929058c84acc53d84af6369910e558853b855c644487d8a94b0d4055243d111133f9ff257c90d52c91a6c4e4eeab779132a446e123fc84c6e62ef098c6ddea1045d022ad52893ae73010e221cca2a4774d8a921f0915284cbc8da4e90c4440457bad021c4635495b3bce5130d5aa8c15d3317a5990577a4459a744351b82c46721564cd76ef27cb312ebd4462a1feb30ffa4a6ebd1664ce2aef23e8b9d70d1df111669b84baf5fe25e1b2f1de1d6ab45e1a13e8907f4fbac975ec6e1212a8ca4b170ee0ff1b0ff235dc3492acde2ad202849fe3ad2b3fd2f8690f45487a2686a2b2f0f189a57257c92b3ac959d70d1f25d901434ad2551375bc41d70d84c6cc6106a491321095908ff8ca02a92024b51523339484777f91f3fde2b3152598fe0a5908b39cd75314193f2cd313bc36761ff31224549214abac789fe49616b322643e563fd762268ccbd1175be53246d2b2168d91915a90a331b95a7c92a02484eb8c89ccedfe47de2b314b909e23c43b91321a4a321274add69f10f428eb42d22b39cc360ab7)
(br 119
(k 9 15 0x10d2ac55b0c8aa8a84a8484acc899fe7c87caed0f8484893d87c354e27c8c91984aed431b16609b36966ff31e423e45dbfe2a2ac9d31e224249d212c71662a491272b54d898c54207254dc841f643195dbfe5e0f99287cc95318a895cc56a9b242555317c8bb84a545d836c96428482ed37315aa8636990c3868a5c256608592c054240497c251543c8f8ff91ce5361f24887cc361e9b28636a3036aad8607fc545dc6df32511b5d846d32592f5122ac4caecfb311155e89d1fe8d9f5771909d2a96b014d8ab2628ca9480a325598f091122ecfa4ec55cfabb8cbfd6608363a244f5fe9926261c04555fe9e8b5136bb98be45d8c798895b1cab618912428daedff19119a989bc5d1f5585dcc425eab1f465fe639311f24bd5637094a84d9123fd33311870128a30c5dbfe4a4ac4f9771b98be429662274ab6189daedff1911747e021371f98a3243cbb8dc2542fd1224158631c55a36917f8c318eff8a824672bcbfc8aa46c37e8972951311582b0e222cc2ae3e868ab2edfe48d87393f60211b55cd50510d61a14488bd4da5caaa1a52e3e8884d9170d978a18dc54888bb31d0d979178da948c89dce63e3fd0d25cc797ace12ad)
(k 9 14 0x40cf144ceb05287fa0d2275ce5158c91323eeb7893743d1747c4588b63841a452f2f84ab44252213b63c255a2135b87a223c4f99290b43c43cff9da174f08ac26762149175c7e72a310f4be267f92b75848c4c95bacc648418c9156c252511a3e94a4290910f42a9506087a0d4a852755a119baa1441a9478c9523399d89c9e22728354a949c9398ca442bf3995bae0ab71fa16e9130d120b79cc34971059ccc491b0e5625428e72bd1394bb1c146bd0d655b1e72ff12e7ec244251291b0e3e89878892bc4fd28c8c4c50d47e727ea5d3617a43c9f95842af49a90ac78fce426abd31e3efd75881882cadd711262849d6fd048c35035691f51b0c21b03989137c84e61b2b75add4e23f0926e8fa46ff2562163eeb0eb8793b7f875a163ea323e2ed393c478ab48510a78a8dff251d71109128e3e0ce51c7dd64dc56cc791c3c2558f1f84bf442d3b8490b090bc64b3b7f88ccfc9bbfd0f44d2b75add6701))))
(br 94
(br 101
(br 120
(k 9 14 0x9aa430112e4e4ee569558cc341770d8d8954047e933058fa6c42e7a42dee284ad97856cbc569764fc6c4f9761fd2f56c8e1a46531584255228da7c2ce1b391152a7450f2c74b8a3598c74d8c725cb348ab63e27b2702ea8fabdfc216eb4f51c8c42c7e03091464d93e122b34a9152cd4248d152cd5a1f25995459c2442a6a2ecad9789590cc4242a1176958a8b3254a19aaaa690b34a859a566aaaa463215a4cc148fa4241676b313d428a307d51a44a19ac8e02ff0fa0f27c9f4b30fe3ea865621a651c495262a4a7a3f9f40f94d9fd2a3ea648a8ea1f25862a7d26cfea14f859d5e0228c4c9fc1fd32516121e6927d568a2c348684a9fe573110d428ad4652ab323286aaaf948c4c212a13a851cfe95555220f9a3a54a3a853e1fd494255a48c24295d7cfe4cc4cd1c7f4fc4e022be7f0ad4acf2488fe9f8693d1fb2b1223c932ad2562558e9b0ad27901244ad31a8c244654f44acacad4bacc21a79256569e879568909853d4da7e3eeb)
(br 124
(k 8 14 0x232fd0eb35cf58aa368484fc546bc26274122e45e5a4e56a13f1b7e89f10a7ab5e13311064c48d9fef54f83ca947fbd5af212265aa43010e24b48ba26b51ae7ac26623fc7a9197faec638988fb477f9ea9f13e3f8f5949253d5fed79083fd6b2180a649185aa247ea56363be2e1c499216263acff1d66b8bb98c5d1392a024e44e6621769ccc5ff1b0c22ac8f4bc4dea3dc428bba2c6c1dd0b0923641ce61a4952f3dc7bbfc4b97721095296626b8f77fbf6329121a236732ee4a26286c6d6a0913f855ccc329fd3f1306bc4d01a5bfe42185194348992b86a331b097c344fc4c6b9d72b30d8428d3652cf251c9f1d72b35cc3258a8ef03fcbddebb13d4aa2ad78483fe2a8491b98bbc6b9d648d3b7f8d78b88748637251fe7bc65faa1)
(br 128
(k 8 13 0x11721286a325ac9c8b87784d2c48cff7a96b2112d94a3212e4350b612b613131d64b84f9de8fd052d18e56a326b4286d1fa424fa971fe84acc4e5097fa3eeb3a921097a7a4f097aa8c3ae4a5a875c964224eb5848d73ac45d239a92123f295ac25faa107aa0b3993a121ff214244e60a8522e899137fa72b5988ff44d212268ba3f09598b527b3903ebfd4655e272d0a311e875a9eb0906f1dc7f7f89f3fdeb21918899fc8293a9f3fc9ca4b1f75a645a82d5df1711e7fc9e122d4fd0fd4a4ff31e6a7a9275ac250e1232d426261692d6632d1d63d53a5ace60a063cc4bf4f0f54b8d74e98e9f20a5a9d71f07349e4a2760a48dea585395abfe4289)
(k 9 14 0x4fa3e7b8d751d270cebb7fc8444e167b8f70cf2110ea37fc544563e2ed157f9eefd0d7568f513659ab4bb0b39ea323ad237ab5d023d448deabb27a8c9237ab5e421f4f5089a991e2558e9f2427791b7aaec2160a5953d5b56a1d7051e41dc7faf88247ad52a1fceb2366d23627a8f93ad5ead70c7828971fea51eaeb20ac73cab66228b1f44c528854e56a25cbb4d489a14fa2c32d2d46b91fb1a148d9de8fbf52a504a5227454d55b3110a52842cd55a20c4bccc8d9febb4ac642826128a971aeb1d2c91a7697aeec24ed4513e59d044fa6c89a2e3fe468d9dc41c650a20c3b9367d9c84b9ac97aec7f56c3485a2623e463be4e44c54c7f4091f23b08af9fc8f27ca5bbe361fc7b8971fe4631dd7630c22de4ed7978ef48c4b98e98953919d72f0fa46dd6a308f4364e8cbde72f5488972362b87975946434ff1511e4f9157f891a4e9f13e48cfead868ad0a52554598bf427cc25a8a52d54548d863e267272c297c7ddf631224f9fe27c91bfc4b9233fcbe1a45d2746c488ff2f77aec254fd4bcef15b13a49158c89510e3f8874d91347ad6621b48b8eab59eb5d4309))))
(br 107
(k 9 17 0x3e85ac2cf544c844c922415130910d3d61ef9048616993589924eeb1330b82c041ea79262778ef48c1612ad0ff908ad8a8f50bb87a2aff0833d56f21548b3089a25d6a91d6a11124b9d62b68b113869de7b25c2047b578aeb33ad220c69723c2ba2ca49ed42ad0893d6b647cf52b713598ef16b13988579666b26c8caee4612982cc4a4aa6f575a66122624852d8ca94955544861e1e49ea8612f514b7f85dcae1e5444ac24449431589addf32f13f90847a762a42d2324242ceb82adca1047c148524659a767220a912765a3fc9d90a660227447c5496a429125a0e29d3fe42997cc948989990a2a1c48abbc77cf426ce277cbd13232868717ac85521df192725b8ef1131326aa0a550b0d04ba54ef47bd44a8ef7a91382ab43bd13448895b877a6e9ea2689478791d64bc4d5aa91217aa329e8953d41053647ad4b798a644a9372551354c9bbbd1e4dc8abbc9ac4d5a2d425f3177bd532a184c6c98a2a2ed1bb4aa623e6745e4247c1d71f50d2519085a3f0556877ad48fa17054490b47d1b4a8a5a5e90ad48dcd543318488aa8450cad311fe244a5a862f250142bb33bfe4210a4b891285773b4ac215164acd615d3648471244a15dd4e5f197c889252b34cd0b092a6e94d2d6717276494b5a58a175a2e2845aa2617212661ec42ade3e8b823e62990973bc241ce428985a5602fd)
(br 119
(k 9 14 0x283154e44e5fe28deb1b0f519e5dc16722271b1eaa0cbe2aad0ff44ca32661ac9b51cbc899471b8a8972eca32627f9872f7ea844648c90f86d063618f15037a6c8f8a89b67a055a465492725d90556d844ed064f8254fd2d65eb35dcc5323d4252b37a8f551cbc8c88528e1a28dea435194c52b1b12a2950512e5da5632fd11b869358c897a7305b0846d2f8692f7aa5c8fa1aa525eb3a0ab52213747264bb1225184895c671fd3643576ad1357a97656e1f1b11fa4a3209fa5c7d1b98bf5430928a1fca32a454946ff11ef58a9fa0bb8dc3423c87c3636295097ea26822724fc6c8dbf496852c97ce5371b5a85a9772f46e121764dc6dfa99988a0a631b21a7a8f54356b2f27292919389397aa8c4265e92925465fab324a263092632d8d91b0419ccbbaac6420d338c96d5644dd5637317ea55221ec9b0bb84a2a990bb26c368f28f1ea51d36a38ac944acda878ab26d225a87ad144ce2684c3d4617644eab15425331b23225e4bd371b9892343d864c44492f4dc55197fa12fd50be43d5522577549d2223ef50f667a44a5acc91a6d4641459a644ca74829469113a27705136a34889dabc98a6c4d976ff4ccb64a14b84acca12965655e48d594c58645c96a631f84a542971f0a1a5c8d8623f4b84a8dfb01)
(br 122
(k 9 15 0x54871245f31b12f49463ce52223e710e32f0eb48cee4651563ce552a31fea9839a72a2a45159288abe447e63091228f90f514a995c865e42495a622a49f8fc8495891aaa62f98da643e47cc3e261f3132268311e359072b5b843cf226d617cc5441c8487c25324840eb90d1e129509922a4aa3df32b16e4d8f9479094853f371214563223c3bc3c9aa7e121fe5161e7712b2a491a2a3c4568e9f7cc4e361137ca029d0f93ae2647e03212c22a6959b5362264d91f4728a5b91f2b7cc564aa113948884a4a414833e42ceaf91a1e7f8838fc067291115425064650987890c064aa15192113b010837ca428487b4e887a764aa11f2849454854b9290912b8291f51c0672915b891a3f0910f47d19415224e96b012422862b251152430f7c90f1d630a0c41a269184cbd32b321e44c9b518a14fc7fc8d5126e89c6c8288f26def3909b7ba3609b51d8441d465f15548b347c0b323e1f7595c1482aa60221e20646b34dca08f31f2323ae62549371d71f106b344d221d6831415161b1350cbc4a8a11e66e1430d89c6e12ad)
(k 8 14 0x25d5a28c579068508f4195e44caead4893711f51a0e730910f5b8b7509251ee51ce522f911f518a52bca33ad5a23ea32568fab522f10d612b24512eb82884c8d0f3ac9dbfc11e78c264625286c261f5b0fa7f83e92277758479e22ba44994dc7d4648496a43312722149911f51a0a9196a42ff09d21e8fa454647d322644ccb50aeb928891229528c28e3f310670a194a8e3eeb23e4dd0e2854648d1743c9da96a4c7d2b097e87591285057a1e7f91e852468bbc56611e5d435a3d0a9119e3d93675aa63ea30eb22ef1245660479ae4e9130c15248c361eeb95c14758d62cc3ae561feeb59c1523252163ad0935891478eb425663c63e48c75a12b32121434b619d71f51bf55b01)))))
(br 128
(br 101
(k 8 14 0xff3d4899feeb0ef47e968985590339908c73d90d44c4ec86464e52710ec775852d3990aac45d2b9ca12875989cc85137ca447791f75875ccdf25ba8423d663ad4e3bd360ff47d668b95c635191747c3d6a6ef31c8fbfd2631d6e22ed723e89cb48fa263be2f0913135dfa3d4d73fe732118e17c2fb5c8f77c9d561bc8b9fef911e7facc7f88f93b1c95a4635d098b840cc51193bbd0e8910977889bfd1708f21e4e45e12908ff444daef20a2226d29690a250ec7988409bc7fc8428c87102519c8225af6190bbc43b1e4623c91bfd1f7590b3bcff47ca4c4c8fbac77a3f091237f84398f237786f8fc85661d72345c7fc847f8fe75c4df299)
(k 9 15 0x43c95c351f1ad2124286c1424eeb1ac2264f058682a48b9d88b85a2642d707fc8dde22e77a3e8919e7a9d6a9538eb10d3b9272b70f45d1623f0d246ef0b3ccd5352cd71740a244690221f5b5582bc3d1f75aa5ae2468fbd4759ae4d9eaa922e8f8d73d5023d53a48d0b47dfe99109918af8b8eb121a4cee1e35c9b8f8af216877fa2566a31494d484a0457c35124c9524c51f11f75c348ba623ae1a1ee3f4b3c859c3c17c9b599860ee5bc34c7112549228f75cad170af868579230d4790d77c9e0a09b8fbbc57acc87a2e938a0ab2eb8fc3461867c7dd6a951ab440d12166af26cd74c8d71aeeb0ef579d66ba1491931819d69b0f57791f14593bbd5a3bc8fbad3626caf3ad4f4b3c847cac87a6c988675092b47bbc95a064348f75a9c2266218f2b7a90f4add6b324645e664fdd6d74380994e5672b7a9af0f11e77a3e6bc9c938488a987a3e56eb8284fdd63ae1eb321a4e5864dc7c8794b93bbcada6649c86c7dd6d7518869f247d53451532d2566b8cf45c2a68a27cc32be930d56c9c5392b7c8a3a3caf5987b24ea3a3d9f0389c448184cc0c4f98e4cc8d174d89b262c33ae5628c618489dc5f23dd626536958f88f92981cc445e12892468f835a462e81b3c95bad4e2849c89b4cc8c2b48f48b3c908164954cc7e620e64dc7e1289778ab284859ec39916858519571f77a2e893adae0cf358959350e54ccf4aca454d2a23f4b90c24a1156678af1bc674a8cf5187b4c485b5c24685cdce7093ad0e891ae112959099ea050e11235e7a815191f2448713b8fa6c9babc0de3bcee3e85b5e4235ceb07335c9da6e3f310d65dc244d9d71d4aa6566fd))
(br 124
(k 9 16 0x50a153912f7bc449593107f4cc74914a85f1fcff0755292243a3d42424f711eeb0878d9d67f8b3391febb1ee23dd72b176516564acbb88a8425ef70958e95f95c6d0a3acf78891b166729186b2c8b836a6e36899131390b34b4dc6e5626cab21c8522643a3c4995643b2d22212cb0bb84c6c2ee3a2564fd2c4caee36fd4a89b22a3fc2ba6e3a9908a9455561290cdcce43d1d555315192b47c44439464dd3221c22f2b26d0e8528c4f9215d94b4da66631b2969794628e923fc4f8a52964fa6d3227d0f1b98bf4849fe3fc9b4c92b4792b43b2d4210e899424c498d2d134d9414c52b1b0489372f122950859dc4e368f10f476364752788887a2672a30bb8494223b1b48b2e1aef10f21ea7246ef518a7102508812863b133bc959290d6638994eb722623aa177887cac848a18abbd364251522a84c4ca4c3d6699978429325dcc44789ccc51212a89a15224849b8ff1760eccf4b77cc5329b1211135192c9f4090d23c89a15224e4b728c2465e8598a9c21c9f89847cac3096e4fc4cba26e634a489d15314293724298bbca2aaa2c93f134ca86360acc6d1f3721e4843f8ee6393f1b9ba6c10f5b9192143e56b3051a1e464e5314bc4893f378d88aa728f19e4550e8595a9c2568797898c6c9b8bb8da8497acd324ac4d89921d232f47852c87d6d0e4cc8c9c91d27e631b51bbc3193267aaa237374cd274fa564dd212c3338ec4e224bd1328c95089aad024bd130de2792b3fc8532591219c895d7e220a39cc6d091571114a55c4d0267236263217faec23c3ad1f1143646485fe0ff156efa58a74749997cc41febe97c3636132611d68589a4596f5)
(br 132
(k 9 15 0x21e15b3b8fa8c26d522863a8789133d5b2f22e2b4915989092a9113648ab58e2b62614b3d26c529676116e3faecad09ca2c9cb1d4a2154b4e5d623c7759a461acb0a92455a4a89950895166889222cceb32d022451155ab45993ea18b89527aa190808f88aa67a89196444cb3293d9491e8da845591b9a8b33acab8bab62646c47c4ccdcaba4acc659fa3f5423fc559fe1135385bf4a59772f46d332115a65942414a327a44eaa44d05a4c4437b2c75cbd1b4cc5e622b647dd691a8cb71418a96691cbc5593e4790e40a421537591339504e31b1d62de5e1ec54a2e3ba2489bae363acb365a461ad7046dae5da66622644cb2cfd599412448f0d7978cf9ca8ccb86911081227114c922b311f11e9ac4d22cf5685991f110cf56d0247d1b888a38682ca6e633911146e7a86c3c2ae3688890a22446b73d1360c619d4d968d92123d57314cb5c88855c7d1b7e8a5aad961ac9523e1a912822722be7b61505025248fa373d888ab48ab512474d70599371d2ee929922a5999ead047d265e2ab4b9b9132ab4b98c444dd2f23d4a4d51f10f3b5984dc7e62fd06ba3d325290ecb10d5562a5855552843d559e0e290aecd798c6d42ef21e89a4665854c8e222a4879528197867c7c8fa6cb324ecb638b31234cb5c899365394b47d13599af111766bc6c48dae5db2e4249c51c7c2ddae12356d1331a249d9ecb333d5b2f28a9b887889569ae63979130ee31a9e771b2be2949397b2e1a1ae24459b5d3222cb3454cf56cbc2b63e4bd2789c444ed32cb0d74c94227a891124927b0f14b98a8622177319dc6ddef5)
(k 9 15 0x8ea369ca8cb7059942ff2369cc3546ef04aa8cb77f91b10b2aca544ce444ade1ad70a735ce20d79f8d7919c6360a52ad12d710f8aa9c87ace7223e9b0a5256364bd1b87b5c97acd3221a8aa9c4a8ab44b5d6ef51317787eacd213bc8b93e5253732d13598fd77cf5ae2bceb44c93a26ef040c162e23efd43d6677b5d5a35c6b915485369f2520772342c91a5e95c3e924bd9648626b32629ca9215b2f0cf4b8a844926362373d12b4dd261e23e9b246d725e55ace42ef7a88fb5c8ea26619aead1234d9123dc8e9231325628e3eeb59847855c6dde896b8c33ac8d9d6d756c34438d74c94628c75add4e0f228c759e5af49478479468d2ac47a649fa5e4bdde8759895bacb3053a7f1f4ddee89d843491a2cd133d90d13626646758f68f3c851b5cc313e539265f40d255a13f0d47c4fa3e1ec9595d1e9b0a48eb48e729b43891a674951a42d7075a3d3ea7389130a497d5a2b5df0d1362dd4f1f1de31cab87acc43e7a4dc29d0f2b3be72136670c63acbeada4a3c2acf223e6323eab518ef1de4ad33a4a3d0ed744bd55247c89bdc9795a3dc0ceb11f8b91f59852bdd273ae1acb2269591f90895a628123f217eb5c56955133318d92b44c44c874dd244dcc51e12fa4c742648740cc5fa0f254c753115a46c9b47c0ca48ee4488933d5b271472186bbc6b9298f8f721e6e25251a9d660794fd6489a65291139485462a75a3d0ea995895a3ea713e26c9f2dd53370ce488994f953139087bcdc9ba4f1319e18c89a56cf5684ad9e794f977590eb319264f90ea916e49d5a5dca61a1266314b449528729695a4e90b3c13e5dc6e624de429977bd54311)))))))
(br 120
(br 94
(br 101
(br 132
(k 9 13 0x7d09b4fa54f5284ac9314c94225ef513f373e8f528536ad09f89826b23b3a7dea464ad4753d8f848cfa50a7cad0ca9e882b1d5356c7c44d5a9cbd4ff0b08f7aa1a27c9aa850e48c5713e4790777ccc305fe47c2d1f5189a91348deaa3086c8d3645483c8cfa2473545542873f842d46912847f9de47d2386a14569424cc54558a7c2d4610799a1d4335246898fe2651e26b2777bd4d701050cd515135479d6324742858259cd493c56020c19ca3c60a2b2f7a9270ad8a8f326df32f8695315b1508f63b04489459cace3ef723e13f1f3044d5224d943392268fa0a1f49b8aab692143393cc83907304b33ae3e2cddead9e91f2cc56c544e49f59cd63216685142267073ec5448cfa41d42244ef27d67358091f10eef1064da0247d22137072cd5a6f1f275a0248de61370748c8fa46eb569fc4564e2b64646d233f8b33ad238fa7e1ab125e20f2327a439de25c730de9b21e1b2f0092b39e9f53e276a9a7a4f46e7d4bc7e8a0a9c7cf54b8de20a509ea977791f3d53e7d07d4fa1e6611f4a942731324ed2e47d82839f491a6c86886a560e8723691bd4fe2628c859c7e1b4503b92e3fab65a47e1a952028ca0f3524648e967bbd522bb)
(br 76
(k 9 13 0x7f9d6550ff809f485a02b90ad7b9762b4b95885c8878cac48caeccb4510e4d87f154658081fe83013e87ca0eb13dc7fc2c35a3e44d1f3f9fe48ddf015ca145c9ee13f131d65cc1c8395a4fbfd62045c1d0e3fbfd76950f97b9190d647d2abb09ca529ebe626f77f89f47c90bfe163ac77a16031d1061fd3e5d84d93d3eaee624c51f06f5d8fe3ad627d569072261bc7f83ac50b3dc959669889d2567f83c7d7244d1f1274b5078fd4c8fbbc4395741d361fd072cd721fdd72b29e3fd1f4d83fcadd63acff83c86030507cd84b14f87f5686f1fc3fa7c91a8283c050e4c41f53e5dcf5012025d8bb4050e25ebb34c64808fa43c1c3fab5fe47d2b12b8fc044acfe9894180c1c4c4fe8087f3eab5d61fe5712137c7c379fef71052c5213dcde43aec564ff26f615687d47c7fab2ad2867a47d073fe6252d534ee027f4dc5494a561535ba0c9f0fa54c954dab62a12251c8d1323cff146ef1131df23a5a2a44d2b27323ae8871dea3999fe022167fcec5991e911669f2664e529456ce0ff0142d33456765b9653a1672b24459ab5ee1fc85a7c858df4f20e8dbbc29f2191898967219dbfd76f5)
(br 69
(k 8 11 0x1f49507d3cab4a120e3fe32868a7ca5332a5ea9d0912848a8b31f60aad899130ad35bfe320feeb86ac423c51e26ff2b8246266f23c18f47899392c34f91bfcd644c51bd4899fa2267acce0f290f59188ad253989889ce5fe839a4ff0124622b2f48e0e4be3a53ca7c1dea22a4f5218ccec464f5b092d27b454860e243197e83f69e97c66bb237faec4363a7f8913e426c7d3a95b15898a91531529e7facdeaf7)
(k 9 15 0x404406b2a11433125a28477ab5018ea443f4979498fc5542275015b82c9430147d3eeb15a23f074a90baa84c50191bbc5ba471f7e87f4051f202ef8e8a3101428b756a5c47d2e5ba760ab907f4bcef1752e25e77a5d3a096439fcef51891843c6c3cc548ac4eb2594fbd44d89b5895248854a6c7ba44e23dcb14a8b12a4915685d8fe8f8ea9b13675ac4828ea75aa441c38c7dd68e90d20e7589a46021d70d09b8fc1c86bdc26c8f21ceb41cea0ff2344d1f42c05722b41472344d0244d230109191aecf77a8b111d89a4423e9f80bac2a4428eaa3809013e50758ae4568a927ca796777a263be0ea38089723dee244ad2a576f5999bc55c56ce6267a8ad5c851a0eb93d455e4683c4cea41482c7427e16f55d91303ad16567c9670d18259bd5ee44c146b996c1c89a0e75c145984face2609f42c7dd70d588c120e4d9ea693e4568bb13ead7a9e458976a98a90d4d4f522644e0a7aa04414f59c9647a84fa15626923aaa89da8c3fa5e0a0d6972468fa0ea39aae48288ac4c4fbad621d73511f4dc54eaa9809054547ca0a1f2754acb0a7c4b93ead8ac4c414f94be2675c1c8e891ae4eb41e6a0ad5ca27574e477a5656cc44fbac89c1e0a27d6141e2b010c122a794b90b45449ddf01518454f244d07489fd5622a5d9e53e2ed52f5999131531511f1831d06f25d5315518f5153158987aa8c970a14b9a442d234bae4d70122a3e515898912b51d455ea25e0244d1d2030505f809ff150ff5191547566f53091323ac1454f93abdc8a9018e88723a8aa7dfe254ad27ca97aaec246b9839418990124228f215cc1e6a44c28d7289c1cf9828404ad378a93e53f132d27c8c12b692ff8aac69e7d))))
(br 119
(br 93
(k 8 12 0x455190fe951fe849360fe9b8aa84137314f52a4ac9b13715508957ac6c21a7ac24c35096625ea10c397a6c8ba54e2255051364a9294c5431525699a36f54cc1c40a1a829623d5325989930c61ac5423d5293e452c5c5293e26c4554af53f92b4ed5e994abf47f9ea14a6187fa5c7f8aa6b2f5093346d2f167351cc848faff2328fa36f509f8c91b28315465097aa952ac120e8f894bfe2a25e1a12f9e94b0d23630e5f1522a94bd4f230c61c344bd367f987155884a55e52c5c5287f57a648d91f4365f094a8b326695c54a4a0e5262a80c5c97c7c8bc360aad)
(br 103
(k 8 14 0x7ea369f28c3e9327b0a509980bd5466b00d68dcd50f0912f84bd58214b1d0d63dbd532135a591d8dc241330127309a5bd54607ac8cd625e91915959ad0ec10d63dc1c1eb4b35a8d86a10f69583d8d6c3478f521a84c6c8ea02fd4bae4277193d49dc5dfa2468bd2e0eb322e186f59190948c474f584a665e23223ca3809194350161c8c4069640677177e86182e8dc7f8bcac95a721fb313d60323839153f51d2624762b171359c93d8ec26369b)
(k 9 15 0xf51ea991fa27e36294af958a32be0e09fac9e50913e997a88ea564c4fd4fa6536950fd0ffaaa653626509839594a47d1464f93699425eaa11fe89a522bc2da927d30cf230cff0b7134c89b46c8d96e122664ca5491a66a311394c1c48e92aca531b0fa7f8be1ed86424b38ba994dcbdeaad20e7e8a18aa3e1226b4ec9dbd459946b94c87ebd5152e441dea4d4f57e8a33f62aa1618839f2912369f06b4b86b1fa1ee0ec34788ebe47ca0e7551ae43d9461ec7aa3a8aa6a8f61a86669d22e2cc136a5c7deb235184ccf550a1d0526a8291f48deaa30f53587f8a37a9ae328bd5d8207f4da9723173170f52e66623a2ce6ab98b89b166579ad32952668b8c318612cc37ad2c1d6969b91a8dfa142c30f73307b9992a14b7ac8d33519d44c89b09ba5a66f59189b8b81429ba5c56127f0998aa2e29f2d52ca5bd646132ff2524cbd48ac252a22f4b14b7ac8d661337f98684cd47f93384c544e646f5509ae0f01101919f21ac91a3e9b5985ca5c7c8509fe2a9b1861f26b5c886be52345536a3978ff4241ff554a9431522a2e50b0d8d884a2b0d404a5acc3e88ca1b394061261a8422f4b4cd1b9aa0ab9109358849ad5e245562126b598ab2cd0d5ca14404d60b33592b4dc04a18aa660e213010d63ea558210d25691b0d37011fe95091a1d86a1047e8a918c91f4ae6a11991a0f3312e599371f9c93923e247638bcd602b97e851ae4c321a519663e91b8491f28d726192c4f9665b03ec7cee30c7d3faac8a9662b897d14fd20a910b337a8e3e25f1521a4262b373fa6d5ab1)))
(br 122
(br 131
(k 9 16 0x94a12a12528494b08b3c932eba0ab44ad394a54220b394a55a0fa458eb2bd32ada08a10eea322a7d22ceb0b14b147354f6468a9234cc9ca2b2b8984d5433390884a549ca6a52e82a38f88b2469130c57922b32664fd331165188b2b6959bd233924ab40972f91f59998ff61a842be46a9a6b090ff919338fa7e47c9eabe568a86f136ff2be42993589a923aca841599ca84faab135509355ca8c9591fa983e9334b9189115e4da655a11f230de4cc7d73412463ac91a6ea69ac24ff0112e0a32c96647c918a38fc0573413782cca1809a4a945838ca50111eb905f20e66808c14b90147a858620c91a3e4a67e9088b95acd329d09635922419354260220c405172308b33cad8630d722162450145c8d2b59880a56c30a32445253551c0647094db3c578be22cee4a499c7e0a2469a9fe40483619292fcf44cd064a49a9a441a644cd23a798648d326b80c854252448d047f99e8b08791c24958ff48e0299599212831f27f1b13233d872b1214c9212e89943c8d3626b210fb234a49f8fe47d2b48cfb411594a54333048c8d5e4cc4dc8cff0922a948872be560c2872bc7fa829b90a652abb)
(k 9 16 0x42c48e028489f31e168f07ba3e3a8288f85cac4748ccce02a489727c7f24e9ea3e571322685919476023de12b321642e564f49998ef78f91d4ae2648d133ad6647d131ee89c240fea548ceb8987f274f72466b8fae4508eb4c880c84914e89922deeb35b8eb08385a46cf132849094890126e4d6026b20cfb1f246609d71308f529d611ea548ceb898379ac47906a548c84bae3eb910991891c044ed4a91bde261233acde4ca1277212c78fa6c8f8adc4ca7c2dee2769929e7fa2d3a02699c7da7c2c80c7c8084d0812b691269353ec06132367acd462cd1f28d05079478a5b78fa47dd64248b1f486baceb1321691a3e0d72b14648d1f3f94148cd75d8991382c048fa0abb03eb052326e6e42d05436564a484a033b48e3e0fa478612f90d4acd6a511ec148e2605f3ca2c89a029920a7d21aab89f5198566f756ce44256e5189918645cdd2b478959d71f4192b276260eb379233ad331f091c7d2b35bdccf5c875c7d2b21a95c4c22b2b47bdd5a23b1533cf722b13033d8f3984c7c206124550d47d2b7bab454d5a9581fe2b2b7b90967a65372f061ab49f26e2a858252ad82aed159584355a95a3c5091e4c84a4ea95a3d869d8989d12abb0ad4b976414ee4ad1f3310d3f899a5577098fc6c28c2970b4790133cff4da2c4048ab3d36999b91b3ad3309930d23478994dc54908994aaec4d8d61ad1f0111f0b9584fe022ce2569e995d90156c489334f67c8c948f253d2b4cc2d6617630d6451a844e94628cc2b908f20c9b978cf1367f252acaed2a20c9dc049b5188320220d76a1276b32769b90a663efd))
(br 92
(br 131
(k 8 14 0x56a566127a16754d5a95cc4c34113530c5c9911e15e519f6828b8871fc8f2bc7fa828ba9ea39a851d15171468bd3e1a752ca21e822668728e6a4850b48d413f451a424388ba54872fcd48b9178584da6643053fc0426ceb8f87b0dea320a2fadc95a3e664e52d2170d23e80c1426cb34288d9bd47358b92d4f44ac7b9ec153228c8f4145091b4ad1f3361a748f8af2cc26e3ead4a885a8eb3428957e856a54518fe758b38fa16858690b0ba91a3f2b23e59d1c28cfa8fab48c9171366f8fbf448d0a45d2312e519366f8fa170da28559f51f2cc959013f8a39985192ceb2ce8e26e3e6f2428fbfe0a2cca10419967280841d1c4263621d87393aa8c559675190b86a3e47d66859aac43d909418a7c2c5162f2b598959058da3d864e5314b53d514406464f54595b0c918879ac2480c5d36cf)
(k 9 14 0xa3246ad0c395a46f32367992b568f3a7857cacb38bc2c9596611ead5292b030a955a9b978a526c29e6f4d91f2b79bdc8e8c34788f959fa20c849868f25684a6de6cf0b148d462b65e79875c6c5191e4bbccad0519dc9b2b6728d84b9464d9d69d799be823f52f1d65584fd3a6f4d858d152ef38b8b7294358a548d372f46e131f23a0df0d4287f10d4ea0d4a1dc9d2c60a10b96a1aa5216eb3a852d0452a6445d462951e7508f918a325c9b23d4af707f75ac55a424991d499a744b94a59bdd6e3ac7591d7cccc3acf9829233e4eb518eb56ac65e0ee3e51f33105759f2b18dc4c8fa26aa851c2489b0c42a66ca2828586826e4675c7cb39a8b30759fcba25cdf2b0de578fe1fd1e29f0d45d465bc4e0a19f2319e43463cd51f3706f48ccf4a88b8de858688509785a6667a566a26caf05d4e8d65f12e4ea3c61b3e0b2b1ee519414e5218684dcfceb4cc55937211238b91e26ceb37a8e6a1564dcfd214ce0b1f7989b12e4d9471f23e47e668ba148ea168f91f19e35d3e464ac8ec7e660df1d8ba542c5212aca38f89b47c518d64dc8c4b936cf19e8fa56b38b92b61cd5fb01))
(br 89
(k 8 12 0x9127d1f10b4f8914244f8deeb8fac44793ef723e29616cf2dc294c24ad1747d761467d3ac2fa4562ad1235d99e858bb42e82146af21628e3eeb8bbf4848f71ac3fceb4ca12958e81ae33099a91944c89d043599e7ba07090b11226b276a38ba830d1d6127adc24589f5473524e49ceb9586b8982bd22ad28e2f059c848c5c5192a99133310a3255331d23eeb7ec043acde485097f91712a4d5230920a8aa655e24457c044652280bfc8688aa6602eb4e8ad09b56848d2c9b8fc24265098f90137bac9690b2442447d3b87d37ab69e15a4d6032384bfd621371f2970929e4384ad3c27a95a7a1e46ff13da79154a62e0a2cf50e954053248c48d2e12af5d9231762ee32990de33907170914597628e2e45532404309234caec9aa0a4aa4537311225d91510b3580c259f07)
(k 9 14 0x11d18705113a0a12b2a1a11742d2260a6275cac3ad223acfa1fe631382ce48e851aa5094284dc2423f1d75a652a0fa3de3a1d699accacac9d71f8a82b3154ccac4fd324dc7e0af323e23e579d6994a88fbad62fd0fa948eb282ac9f4f23acaf2269ea622cf312ea6d32524acc36120eb44e83490a322dd657937594a45785d4da64e228c94a12b29ac0fe9b2bd3284a546192afd09ed4dfeb29133aca9426823ad091aeb315129388eb26d3213330e527107f3e9229935c160228c41b0c379098fa6c3ea1a898a32adfe0be9775845956ff1466f61914aaa1a8a875a267f9fd463fc8a9d67f886aa715849fd373758867212619dc14b338495e7f9868309b6197c8b98623f33244af1fd0d849234a5054fdfe450c20a54c9fd361f517579864a53f7f9c5760fe792643e8fe1f51f1323e43422e828bce45ba64feeb0ee454fa1ad320fab2c552945bfca086b4c8a0a526b8babe1707))))))
(br 92
(br 122
(br 76
(k 8 15 0xcb33d0120ebb0839fd771f06795ea118267a3d1f8e87f12fb39ac7594a8f20f1f828f74052f11e26e3f07a0cac48d1f889012230b4388fc448ca5a53e3b0b7b88fd760a41c67c74438de57c04bb4a883d044064a7ec74176339b67b110489d69daec148e90515e478df0192941839fa959584f457cad2383aec579ff011fef722283b3c41e8282875a76231f90acc3682c90790c14358972c89ec8d1f1d20a44e3aa799825b4125b05476b625b1391cbd1b23afd0da226ad0fe4894675aea43118f91d091a591d2753d95c459e4447e92b47e2227b115060f2125690a3f0511b57883c851d47cfe955d85192b072565664648d971d10790c1602ef)
(k 9 16 0x2cd4eab21acf1564999e950de1666f29d6e24a6f29d9e9d07bab58647c85a9d6e48453c34549dec391824d4ea91ee85a261bd2661b1d8231cc1679d45983abbcad848832749f8b728e3e6789eb050724ccf7791d1eead20e75c3427add527553886bdcad1de9d18e4adde4eb3d871113f8e8a747c88a3e5d23f2d475de33ca75983a94f1d5491d3dd1f19683a4c4f5355148d9dceaa719e7bb0e1a051a670733c7ba1680adcba0b78fcb459a571d609bc30475968ef2ec244056e4988f47cea2ccbb19f2b20e59c04ba19f2b2ce3b254a837a4c47ceaa9186c7266808938fbbc498912dc839d675539870d568928eb11f334996e9510749bbc1d60e25686c1d2a54907779071672567841cef0d2a4b35b9bc598a92cd6ea711341cb24be1a0b290cac6092183ccddec34ec1448e564ae0a33cbb9a883a0acf2ed663bc8da0f3518e47d6677c4486911599117794e1223ca918e405672523683c2414b80ace4a67c74549454e5595255a3bcb3848af19ec70eb4eace4b05378fd10a56c6c444f243a0b072728ea0ab710a21b1b8e847e8aad8291f23e22a911e3f50d44e3a41e0a091a3ceb3d47e22ef216406468e8874160e2ac878883dd0595a0d1e27f055bacd4e41c83a22a11137bb1c33c99c8499c160e88bbc4151195a3a46d075d99e7bc35868d0ad11d999d54e41ca5a57116781fdfb215d92b3dc475471f26a4ad1e24c35a5ca323e3e3bd2b37ccc5d8cf26aa123e5725176504bb77c252a47c8f41c869de5dc24899de86b0d5215a1d505434fd499848f83792d849d51f0b1134acd612f37cad1e2b4c34dbdc424ce4b92b778fd4d875a771f2232b25a8e895c164a889d51ecf638a71ee6799c274de6790b4ad4e8320e7eaed66a5))
(br 130
(br 74
(k 9 16 0xf711332c90c1e167b84495a83c34b34863eb70d7798f965a0e42885c1d5a35d0760a4c46d074291b2570756ac444cd78d8f740425cef1f23ed77987524cb16591f32c809741fd628583858b2c14af742ccf95a3ef30b1274758fc1c67962fda79f44e92b44a6260825ceb478611be3ef3808ad4ac4ebe62632c2b67b2f2568e8cb8fbf5de4c48f2564ad2165c7c8992b47a3e05d5594b2b98984274b14285893b2b7e9f60f330f747d1b518f747d1b5691347c899df01608a2a762ac93295af1f7e82ed13310ad4d94b5d8559274b1613ad16571f145306565d895c353156c2c4c55b0183c5c0cb58cbdde2b50b898b7024ec256bbeb645c52bbd832f46e3f090931fcbb9593d04ce57213faedde2bc7c9d67f42e264cd3d1ae8ba42bb1318b875908af95c2e0e4fca0a7e4bcf33f6623f53f90a2407f5dc85ae3f5dea50ef5196ec11120ce897eacc95a2e0febb90c1e3e3bd2b0af9591f90bcc959458b92d90c1e029914a839072b5824fd07304ea9e8a32dc5b1e7210ceb344824de69b2cc5691f2b1824adf259b2dee0c22cdff070fe7fb2c1fd3216c87484ea15aab24243a64a530b5d763cd2b29f076788fab70d1aea50899fd960b63fcf5aef933c7e9334394f3fe430717642922b358857cacab3ac31e3e3ae57790c78f8eb9596c83a1c26c4ccfccf8f87b3adae266564b60f211274765633c4cabc759bd12b38087fc1cb320ecf27e7e8d732e4e7f8cf2570175a4c32d074991e3e4ee4fc8fb5d1341c4ee3eb337add3b25)
(br 78
(k 9 15 0x1e63dd1f2b2562dca723e8f1328e79847b3c3e91f13959770704796e51e371311b4ad33899af077c875ab23ad0aa719651ac45688fbcc8fc6d07379273ae4a1d70728e2e932168f94b53d3f3ad4eb729e75b3e1a771462671f45dfa45e224cd960f67d4360e4b53923a3fd353dccc618c11f291404d74b15f3b11f97a0e29cc320e9cccd1f2b132cb0a797a0e3d996bb318ad2648f09399b2c4c92b7ebe49692b2ee7a4f586c11fa4ad1e1762dcad82cf2264053665977072cbbc898fa23a95a27572271b539136184799679c047cc4c126ad97996ef1112b6924052b1febb9ec1e6630c839c483a1b119088da573d2929ec4c90c045399f0d75aa48394607765946b110747a94fa4842de02a32422ddd609badc7d472511f6bbf448525809ae3ae57073792541c75a3c8391ea51259f90b52e3eb75391322f071537f8df250df2b22e4b62632d1195a3e44c3ba44a33ae4b5d24a44d079ebe44ecd78fa560df0147d0b83c8532b3)
(br 86
(k 8 14 0x176d716253c8da0f1729cc320e8dac8a73dc9fa8b1f88875a5c41e3ea31258fa441d4eb30ce27f498a714e8515b11b4b539fc42d62915bc3432d019384baec6ba9c8f20e939587d0f68f99a3e4ac58c4d1714e41e2f3304b513094ceb69fc7e922ec97a9d012231f86899b2d3f1823aa9c958c141e2e4cd3f3063ebb21a3b8fe3c92b83ac4b2ef075898a51d61a14b0d7b81d56f0d8091f28c899de8f88fc5e1a9758b1c4b52e25b0b578ea2bd761d45f42c8896d4e2ec2f8ea46d2b37a9d8647c85a3e890b675a9d6e3bc53c7c2e8c31d6a7468a717d0b3d0a78690929e3e890c345d412ec04838a2a9e1a4fc29e8b071413794ec18f9d526a9)
(k 9 17 0x31cb323eef0cf45d1f7791f33d6641c8fbbc8fa4ab358cd499859c1d255888dc1d9ef926a41d2607d83b3d5e126cb26a1f68f07125a3b5d621fc9153858b5c7b9ae2c62629f4729c3faec8bb3c244fa5666247cce0ef916e428f31ee8f99f2545c7b90767b0d564947b99ec34d88391b1d7259aa228527ea7a3eb753c34ee4cc2ee7645df2fd0c13ac4499b2c47917267213ea1b0719641d763f50767907809015789921b0732d6241c88a648f5398c5d9962eccf83865932bb33d014d91f13d4ba64999f2cb58875085839faf953965de2bc67a6c958b78989977996b16384ac8f79c0480bbc45e03070cb424c39e90745cc380a4c8f9de4b5355153d83996bb10732cfa305078f8c3869d4618bb404f32e9316082bb494f6671f88a2416ceb4790d1d73d42a9d5232c26e4b01152264976b83c95f2580a248b9fa92a0e1bc1ad0e37daca38df074c925265960ee3590b37a3e995bac47e837c5ca5c960ecf22e27aef40457cac3f4df1f1f3074c83d90e9992aec25685888d77e91f1fb2b4792b22675c960e2173f21635e971f5ba9d668d0308ea8f959368984ccac30656cf256b17791f25642ccf838f747d370d05da3f117784ae925dcb479a3e5ddb60e41c37a0cf32ee1a8954889a3e33e5711177070de678cf0fa7ec7cce41cfd5d88389dc853514e37d25fb1f6ba248f96e1d6d74ac75c1d0a20e8323ed751ac566a5))))
(br 126
(br 82
(k 8 11 0x11f42d2b29e254c7678b12263ef314e2c48bb1e3ead0a7a7a568f84dd3c8bc7d2a21ccf47d66bb0b14bd475d99e256b1098c84fe43aedf233c6112b9aa244195ab110e998879293220c538baed2a33d0b4ac21d9ebb59c1c81a1a4651f4e81fc83b293b2120ea8a1d7621b511468907f3090d45d3544aed2a45c45d1da583daec9d909471f59b5c5156214e4ec7c9d93b33b3e3a21ab111258c7d5a2744e9131f6b85d0d7652744ed4b8f87fa387b1fe672128a9aac43f96244a5576ef)
(br 74
(k 8 12 0x2cd1f3bc97c1c9794742e421f50d91a3f4f1968fa0e12f1977ccc808b32771f202799763225a5d1368386f56d161b171266797624a931e6cf02b9d94253e4abb9e91744855ccc23ecea5a432524219e9623e67acc5e0229e2ae3f0d085c5e1a8326692a2f0122e8f94f20317778a7a851f17667ace0e6720e41e663fe4acb58cd41debb558799ed2645c4ebbd9e5441572b3be662ce4a19e59d2c42c9b9bd662f01468bb0b35d93b67bbc23e95b04b3136cf2e86b1fcacb3c6f19e933992b09b2bcd65d8ff5d0fe2dcd75991c05331d12b3cca789332e4b470cb778ab4ae0f33588872ac4ed4f589e65590f250d73be67170fe50a625991741dae2bc98a7a7f77a65763cc8bbbca39312cd0d5dc1d9ef9)
(k 9 14 0x1de5d0cf77890a65671d22e45c33ddec3888f321acf21a2568783b0df2404cb58cd419e83c0c9dacd624bcb38e82c4875d9ff07099465079e843c1e66d77cc9431c3ebbc4ee1a63c9562ad053a168fc34ef8885da2f074353d7c88bc1d011118bc7d622668f8b314e031729c838b14f5de45e024f61ac31e65d9ae434f914eef2ce7a242631dcb3808af2accb589f4988a79e8a710eef808a71f235d6629ddf3d08777c04fa6515e5881ae8f4ebbe66434d717667a1b070594e956ef618ef06777967014362e13a871e54e459a90d2470321a59cec83bfc41c988cf29e9f010a79eb5e062c58e29ccf10e8baec17667a1c799dc047fac5673525f1d107434b35d8a39ff0735d3a0cfa3c1e7a176a39477f8bba7c1c9da9e7fb2d62f992a342ccef2561ae9f0d5384e99f0719f0d618a8c341ac8a2ce97018b9014bc6b8d7405673d928b34048b9dea309933ddf2f8e853acc45e3e67bbc3ad26678a28879ea354e4ad234bccf61c362231c17e3eef2724064695a4ab3107818acc056646511779b424ca123e9177859c7c558d71780cd45c66a0f39192f4aed7452464accf9ad3d4e3cccf61859d6410b35cdc56c7c56c1eb3450b3858b38f8eb1670b41cd62e12bb8d3d3b92c35623bc8ea328bb5c51a5e10f2b35c86bce7aa7119a390745d063bc31a77470b383a1b3d95895a5f0d79ac47991d7794783b3df285)))
(br 134
(br 82
(k 8 18 0x41cf30ad41cf3a29073ccad36cfc839fc0831f47f3b45d461d58e4ec425467548e5e2ecd78d85da2463a6e4a22459a9c51c5e224ac752ec92a2ed783829d372f0aba0c6c84a2e05196cdf418da0e4754145e4a951461466b58b1d5a22e92a55e71f256568872ae0e1763a8bb2b557070de47bce9e2b4b35391b1770723a14e6f17eb2f30fe63ab62f0b09b2cd465b86b29c8198e8f11e9b4e43698f2b3a90b0de44cec9b4ad065d89b2228f24a95056cb73b4788b984c34db1d5a25e4ed2f09537c5d374f14e10935b1d1f3747c1526f4d9454951e52c7cd154f2b79bdc56656187595d8f714e8da0e75166834287bb1c92a544aa0d1e14e47cad0713647aa49510b359d695b1de6cf)
(k 9 15 0x5049199f1d186389e648e0ef90cf8b883add1327a95bad4f1111b41c67bcd861ec61a3ccb2c483966a39c8b145ca710e8b9e667b0e2335282236cf5398620f1711a43a9cc33f877c1c1bd62b33e54619ec326b171e63a9f21bd634175a142cceb8099e43a5e16e4999e778e85b9133acef1f27e59bdc75b3e2224653e0e679dc28cee5b8a33799eb3588b11767994195bddf325091216808977b9170ee9753a1430d364696e49847adc358a73ca3646758e91724c7bb0d2514e3dc97847cee5f9eaa2a745e8a18f1f3de4a8d12647c9fbde4a22624e8b1f3de2e1471d2471320e23647450779e91f89bad4e7588883a4691246a331c29d1229f074fd066d07f468ef518445233f9b4919dd361d67f4e9d41fca727655a5c93778b7222970978896f3f04b2ae3e8ba2285c1c3cd455391b3cd2e1bd47233b891a8c9763a1562ad17679a2e1e6bb8488933cbb297019290919642ccf8d8cf425e65d16e4999e8511aad06b1fcbb468f71ef015b926136f329e95a3d9f258e8f332d25095a4d96256937996ef71e641e2e2568f1d6a2bce4acf7c8a0c9448c378eb41d233f9761248d0792b2c1dc7f1ac7ca829d9e65d8488fa44839fe4ab719633d1783859c1cb73dc46e828bc2d228092532c2ae3f1b0b345cab8fc1dae2133d22f4528b2527e9191f8392f4179a145067e8387f919238483fd644b8533fc8c3fa4e2e41d23136751234d92f3b1074b9371737ab56295))
(k 8 12 0x1563abe423d5259a751f18e23e563062f0b25623e324d84d91ec79c9032ccc78891709b47c0c95136c711eb392bdc45d1323295a75f28f8b3097a65fe8bbe490c0d76d723e33c8ca566b1ec9b0d61fd2abb4c92b33e3647c90b3e22ef08f35e0e404f78b86baec2bc7f4ac0413c899fe0e14a7f6bac420e7f14e29e266b9b67a7bc4606444f723f0112365891b2d46b1638d7145468c324cea1970b24a4cc052b2b0d73dd26176992028d182932952b17079c8d4e24a4ac8d1e49457bcc48de692a3e564043fe62264ab2951ef78984c9b4bb6bc0c8988326c29532494ea8f13260b2dee2268f2dc7b87b4aa6602c7080c7d1a4c90a2ed012652a2332f203233a8bb25f1f52bbe3aad)))))
(br 122
(br 130
(k 8 13 0x18e77aac4f91e859ee4491d49aa423f3f0be3acad521b5de47c3c9324c5532b8ea9c2667a8086d3ad124ac9fc754eb30133bcc95de6d53a945063e8d87bc248fa1280a664a14e24cba4ad02890bb77c24a902ccde499b4e624c5d43a667a2cc49aa42cd0b404bb39895aed0143a645dc265a1673f0a74f94a14e935482b2499b67a809cca54ccae3a951ae46d4e132cb23623e724c88f44a9c959588f05947a644d53f8d888cad1e4ce3ea75492522c89a3e1b4eb95a9c369d64947b96ceb95a65665a5391760d647a9e571113999c4c2664a99c7dde9d10924e3e3bc1e4a93a9332a53a42d1f13940a23334491b1575153940cad4e9f11fa08599c8a754a4cbe23ec73bc53ce447ddf0952849666ef23a5565e96a5698aa586ad)
(k 9 15 0x2ca745d90e6ba546b9763a9f44f4f7598438fe4faeca74a8953f6161eeb389cac519fa1467d3f62a1b4fd0fd3a9f54e4f47fa5576ef085a7c3eaad962328fa8dae3dd6619f0b42435c9f8dbf54f350678eb1f44d423dc42e72549d55a1d4cf4a85692b1f236979eea735c3dc955b8fd4f448d0b53a54abbdd32b39f83aa8451885a9dee9f085a9c9d55acc538a730d3a196ab3e8cb1f453a84eaa908f9aea93a93e67a566a067a9c4550153aac7d0f74f95667a74d3590f75592f67c643dd3a4995614f1314ef74089f46d2f3aaa453942598d70f72cacd3a1eea70de929fab33e90116635d4e7d2168a959809cd2a9995c745498e779ae132f7598ef4d46b8a910eef3a9b54e15263a84a713f53ace3a21cab2646594e75095aae2a6789ea65761332b35cbb14648dfa1fa51a24a99e9d54eef11229c339ae891259f9fe77aed32b33e88b264898f79aa9c4598665899bdc286568753aa42ecfa33d164c8cf618bb0a943a267553bbc29d3e27c8b1f556256591ee73256419767d4cacd3a29c7d24c499864098c0bf133dd3e7511347d8e47c28cfb2744dde23ca71411f6171395aad5b111ee5d94e678a726a8eb3e32565414c8f714f131094a853c2d09ac895a9def354f84aaed521d4446ba1d63b131464ecab1566b89ab40d2cf1d63a7e8f756a3d8e283132368cbf4465ae9d141848ad8894b7e889a9d3b1f099978d7156ad15a7ea9e8215a3f54f4988c5415a7f8888aa1341213354aaec84895cbe2a41d099a94b4aca188b3ddea5))
(br 86
(k 9 14 0x8382ad47157788abbdfe45c77aae27111de0a72adde59c464a08b2adde63c5428cab7798e59c95fe41d032ccc707545cab51bbc4eca72addf2584ac492a26959092a49314554a36031d031d9659c962209f3a92b195892b0a99f81e64a9f95c063a2672b152262a78bc1c6396654c060aeb084c94ea17d0311347b1c3aaa63a588c7256a98289329c4686f589fb03146127551773182aa60e2267fa8a8491a40ca41763fa343f9762b1103aa2cb23e95913b558a87d7eac44e83f89eccd254ad768b2c84147c15dec3095c54750a38a8fd424eac31174a9073f4549668bcc62a1094aaec9392a36521d44253e4251b25152599de9788dbbd4715888465fea90957ecac4091a4553e28c9549c5c49827cb73d538955dc0e3a28c8ba129527c3f840c2546ef212b3292948a70fe9f20693b68933e84aca613255892b3bc4ad268b0b124e532510327227a79accad3e47c4fe570349a9c92a624c62a8fc5c2526d8184ae7b5977b0c4a64a51e2647e2e49489a4f3d07b28e971f77c260ad722a8288c9b48ad244554e8126220e3e958b8fd8191d3f453c147e8539e60a9f1164a8fd998a312abb24e3e12a4593f498ac5c41577036b85d91f58c641173758c9447e130509ba2c53a7e928c84151733095a0a0a711173784c55dea5)
(br 126
(k 8 12 0x43aec47e56eb23a2524c92b58bad2a26a47616255358fbad67011565888aa3e954f83ea5576176959f5010d65d93aa16181f62b310a72edf22ec2ed3315988b12ec5dd66329513e53976a152bbc23a5dc9492a744656224abb43a543e4ea589767d7f9013e48facc47e56414954fa9c2531f23f194aac5d6cb0fa2cd31449150b351cd4147494f62af950851c951d16613e692254735809354a494ab2990faf91357791916f257ccbc224a1948899a8a17ca1c4962e52d1b77894c04899a883c95197ca8d054e81e51620e29f4b8a9f5f23e53f2525e43a84418bb43879a9d1622cba28d3f195284f51f45501ac9e4599764994f5b94f2914e98917a0a0a1545994f3194a244952b4f54e22f4b5d877a5731474539664c4959673d2aca5598f91f47602991768e877aee2e29f254f446a7b2b8abe52ad7)
(k 9 13 0x1fecb1fe61bbc2c6028381f4cb25465f2d70f913e5dbfc7c942c3779136592523a58c0454c1c1f64a0fb2f3ce32f96bccc7790e0fab3101349013ebbdfe202ef618405194fcd43291283c5c9aa52ef24a8cbe5aea311920c98cac97aecfa4649da0c9f1f32b2121f52d8ca62bb4a96d2127cd75421f3251f25d94c3e844e66f9508a72ed2b2b14e28d134e9771903e94d2b41e9220e95548a38c8a110e8b887a787f95c949d90e4bde61c49d9f547197cc55aea50a57c89d598a5275ae3fceb2129e89f2ee624ebbc27cb39292b3be624eb2c176ef84877a2ea322eb398b5d123fc92bac7f91314f2575829e57131333fd3e3ac93959772543b2c5d8a725ebb8489f14f2b4391519e5dc954aef1098f8a514a51c54fe28d262ae995d94e25af94247ca12bb14b84c7c2ec934692b8e93b29928b72c4599626f0f95ba2c598bb43a645b976236872268d96d6259c248fa369591d25e8dc24a22af132af2b1331bac92b47d2627f1b75a9e7ad74a8a923eef22e2c4a377b5c4ca2e3fceb92acc3bd864add64d4a93bd9624e8390792bad6620e92acc4963eef26a9da73176ba7444d0e44c89a3b2b24ab3759353bd176ba560305))))))
(br 122
(br 96
(br 94
(br 89
(k 9 15 0x21c9523c21e1eab25e89a421af213ebfca09079a89523caba98ab7fc7c8789f7583ea3cff5190f8c90f1569f149a5a7a4d6268f8492b06943d1623cfb3513e21c84a7287c151f53226ff44c2c28e4a4ed3d4d6124491307d9aa1c6b06b21e4a51d358496a8955892ce45a93f4ed471520b27065d1d1f448d7217fc0425612196973e8914c88712b1f0ee43c3c4a92e5f4090b4ac65c243d9967d2251e43d1f4ac87a4e8fc245ba4a87881479f444ad5562644890e32d33390e65a932309444963229f0b32e727d405fef71422468fc252a13f0b29f2324b1f4c89112a871f4438de8b0e64852e4047d19680c14de1f50143a65febb0f941912144650598a97719242879d70521e1ae465d89cc3e3e75d04de1ae6b1fe3fcd70120e7f85f1be1ebb10f9ca330b4592724e4f51f908737b9448eaaaa0925226859472743e0a7c8418ee9120a7b9ce336f11f82a1e8aa2623efd3992143daf5911f90bacaa8911ce324f52149493a4287ce60b014c8112698ad6447be4899fe85823cb3598ace41cd1e474a5c952149c7f95991ce4ee264592548937c056a9d)
(br 107
(k 8 13 0xa909992e36972367fa7c7e81de9727e67598d85c672617f84f942874848ddfc9ba373d3fc545490507f4ca12955b87546c45bfd2e0e7090898dcf48dc153f0b1212556e42c45893cf616654f82dcfe9541448c5bc9d6a6b4789541412e5bced4b45997217fc0442d014c88290f395a86f2667ea42990ff85a2d2e16b151127ca548a9233cccb809fe8dc849093b56d1f42e4e2d48cc9637054f847e826f080a3cd69920a908731ec3baa69f9ae02b521e9386b8a905256168b5b890c1d0f46d1f09621cf9308a91e6f99ec541ee963fd0f45c05869d08799895123059391f909211065bc3ea649c4190f0fb789527e77a5c998956189ec8532286127f27e2561e878d90f45411261cc6368ad2c8dc144583e997472461428b9dc0422d4333b481ae0299266871968ba9c85febb)
(br 101
(k 9 15 0x2d4439842f8fe779ac829138c852c15324150f5aa3c31d2e558aaab2a3a82c73fd3e1e4ab08799a7cb547863a5c7fa7c174ff3eaaca0897a1f5948cff3ca8c1fe7d51ad4fe28c478f335a2c418d647a641acfe4391eb54ec54878877f85a8faab0ff3ea8cfe224651fe31d3d41513314f8a929414b093a9127d2a69593e9921254c82cae72b547c2c51a6613e4b90f234c86b4596a2250910e4894744ad48792743dde51c9a974fe7d5586f25605930a74891f667592622e9131bcef35d1c3792743d162a4a33ecd58e1ac586263ecd4879bc358b5438910d66f1f4b551c8d1e27313276a320a4d53b51c3c51d122ac9f28cfe35c84a5a421ae0b277fc040fea3928ad29e28e5e7fce49a9ff0110190d9cd60fe911fe43cff3b8a09d46163a8c973e87f94a7d12b52a644951d9d8c72a666959bc8786f3fe02b547bdc13d4edde9721c9f8d93913e43a644fa1e8b4e9054847f1163e9014ea1c226624951b829314aa7dfebb)
(br 80
(br 119
(k 7 12 0x61ce5190fd4265e426264653b1f07fcc4acc648dc252abb1f231e72272799acbb84b3c9792f8ca1228c619ff2f0a37f8a391dc6720738d86133ca3358f72f48eb216a4ae5f450ac9fe565dc9448d0e51e2631e5e48cff51ce5f223c28d1e639ac20e7d3faacbba0c548aa0e48c55c3c454d655c1eb20965dd645da13314d52a3fc2731535c8c3d956a5cd54701)
(k 9 15 0x3fea648d1b7cc541ae12f71523de32849539cc2c8a851a2e462129528e167b88abfd232729ec2cd701033e43017990985a0c8c85bcdcab23ac78083de6aab31d1b8783fc051542c10f0f61a7423b21809598a897b3e1ec7418cf2329c84a9fdf3151399ec2c26632f71f24c8d621f23438ab7bc051f2b2728d875a3739929197e861cd4918ab1ee6af71329515675a8e022dd232024aa47595061211b44aadfe1325a9863b13b42d1b9a94c559872b479255647fa648a9ff21256859217fce444851a5532272a361c64265fa29628c8f99d664a51d233fc9956428d8f359cc04a3a42494952ed01a9c24d617685d1430e568f12b61a749d92f959d6c741c7c35906558ff2568f1093faae2a185151fe99224a9a7e4ad3f9ece61622cb510ec32665a8a91069761c844b95292be53a09ca2d869d22a8f67830e4a418bf3d13a7fa5425d860ee3f8cf255583bb0e362668b7fc857628c4b90e5a85f21d1626a91a1d869d0a34591535a3c23c7f35861cd5462721fe973543aac2acbb08b266966b90bfe03070358eb41cbeb20ea4ece63a27d1f22b2fa09235055924646c97b1eb31522a858ab7b99f1927a47515aca73019586384fccc7fa8c3586b41b1cc20feab19e8e906c73e90145899a7463c045598ef733d873927231d397b861a3c28ab2c7678c780c266a16ec73fc3b92e4fc6c639fe18e7fce463d64ff15075558c7758ff12e9135bdc4f9564d58e2726b7fc04405fe097595a88fa0d869d0c34e8a363b3e423fc8f2ac97b1c6396a20c8f6184b20d1621e3f92c879749cbfe669d099a8ec790a7a0ffa5c860e0ff3731c4594735bfe730118e274c71866392eb231c8fa3b3df313))
(k 8 14 0x6b4651f09f2d84c9fc9d3d8f311eb51f2a335c541e62a454fd8c895c55f2cf11e0e68a96c4793a7b4f93548c7b20a8f8f9264d74b51c044c4fe4c5fe3fd3e4eaec97a1609cc158f01156f7082c04cf63a0e56232679dc59d4622ac7458ff22d094b9ac31d161dd4646c4be2a8093967b1cff4b9f6262168099ea31017fa5c25c9aa2dfebb11222a5f4592b22d094baae0e33c1be322ee831519e25e2b5519e25ea0a5e2a809f5de0efaca129727c3b9de8113925cd65dbfc25e7d283094b8771599da0c80a32464799ca12619ad46c7089a02779f52e27c3ea5d12ab8f89cc4c7b0be619ac618f2898a3186793fc5444d058488c9d489a0a8945844c4cfb0b0aca8d138c89ca4e8982c04404d20d72b37919257013e889c650584bdc4ec7bcacde22680c9c28e323cc54fa2b31924e89c161211f2731335d2d2b61b3d1ead)))))
(br 124
(br 78
(k 9 16 0x2ec5db3c3d8a33591e5db0c7783b12e43aee0e8985da032b203131e65d90128c90aed323cd86ef3589520a6b2271d2370f031c15872b25675b3c3796a52ca5a1f2b3ad8644c872c3054cc051eb9077aee421e72f8a95f4bc97d1e3648c1fe031312f90a2af3b39130ab4b9079e8b71fc6f3be0321226959df1b26a4281d4998cd153d54a730f21e8989ec3e5e117134ed468d93d16a87a5f4f28b2b79c54fa1171328a9996b2b1de10e4053d4e60a5b959170f12389a1eeb0c6779059593e8ac6d1ea71fe8d9e63ce562368721ef38386b23ca714f3e9015a92b46d4e6307f43d4ef35b81dc6b99c1c1adfe3fc4cef20e5762628d1577a2c8da9e77a1ea75590f14e77c841773f83a2687cf444c89bfcef909392733548c43cae1f011fe21ea70a92ec9790c1c87c4cbe21dde21e871d67547ccc8791b3fe6e43e5623cf3266a37791d1746388f519d6271561877c9c30cba43cac3ce571543c4e6561174b186bb90c1c1ee8e0f71d08ea7a733551c9651c3dad539888c31d6a72ec4d9ea113b519234ac4a9473b414de175155a875a3d4e29c378fa5398c4ad4f055b88b2d495a1ea75590507d87cf420e5d908b58994b4ec77c9d4644c77c9d0f82c042de42484b543e5e1f6261ec48cde7d51c5532b313e9184fc9de652d21147337f82654648d0e79c063216e23d325dc9e0a0d65dbfc22e9695845bfd77218392f4e461a0e9cc0483aec83a5e49d3951cce1e27c518a728c93979d44194e2e9464fcec4cc45a9e5e52d46872569088b4acc329c9f9987f3bc9f51bce2ad7)
(br 103
(k 7 10 0xfaa311596ad421e99c1e0a4f51d8989323c8eaad6ab912f4750a22b2b102b79d71335844e126d4751e2124ae2af324b071570f11e3ad0225d57133ea9c938929d501898991274bd7275093a1e75a15725d9e8eb11589aac878b590ae430cb589b1e3a44d3d119455de28e26c71079e81de731189aacfaa1)
(br 93
(k 7 11 0x2ce5a8706b13ecb8d8b31671d5cc1493a465585d127778b321e1e995ccf40d66d8d8a725c9f21cff658cb3bc8290e59087369ad723bc95a0f1d25683cf542285aea524e919214b52383967087c760ea12cd72286363bc496cecb2cc43cc2d71666bc75fe95)
(k 9 16 0x28d3d15611e995ab2c4a8f35189523cff52b5ca1065a654623679bbc7fb5d4a44d2b1e6d75b8ef1fecb559f48da560a3a5bfcf36b8424e221c9947a94b51fe27d1d8da543cd8e3fd465a90f559f596931ae3ccfa2ab1b8287527d55055cd4ea7d899371728d91f0543c555025c90f55855d44aea72429d51e2843a952888eb30a3d3f138e92f28d1b44c830fe51b5c97bcc27251c4e6e44d564ad2f0fe4793f138dc762a495130ba27c8123cab156f399835956813fc5489bac6b8c317c8747895a3c875592f53c4748c5d5cc3c35e128a8879d76f1ae79c550242479c54e622709186439530f23b1547a5487a2a43d2644c9da26798ab3ce671511655c3ede48c4fc4c9cc3dd6a5246799d64ac9cbcc9caae0e486263cc1d68e2ae73138482da3c277376b8cb23ceb231021d51e4753955c4c40956f38a890aa539147155144ed2b8aa8a8f22a1e672ab879f67aa720a49e262ccab10ea708f4f88b29d567520a991425988acdd4e265725d9e85c9668708f35cb387c165a0b979a9ca1264ab18e27c8f759e455a2b1308f55973058e89f2dc8aa9c839cc264c350966b924e2570787a2a8f0b35c849c9d15478b77fc7428cd630cef49507479373fdae1ad2559cb52a14244d1f274841cd321073b8d6995c91e23c6b4a9672d1325c94e20a851e495226994787f27c939d68f126b931cff509671d5a8a32a443d8e7fa84515e6479d6a71461fea33a8ff439e6932261aeeb11f2b0fe53c4cc61fcd724651656a779adc48c6b5185b9fcef398b321c2de5a952225bc4d1e1426ba8c3592d9dacc4ed46cb7fa643f87f3fcd6778ff1ad6624c8f20e7f3bc9dbfd0f6589ea432b44d0f53aacfb01))))
(br 130
(br 86
(k 9 15 0x2633330c98a9c8d91b4994e4451b61c7c2d53ab305f23e668482fc6e3e1fe6f6591f46d4e29d1347d8623c23def0922d6608f89ccc2ce732507565966479ef0923e47e36a714e7f8899851ea523647e1e758a949d1b3684eb2d1315f59e268f156466371f9997c85b5d3f3521613f0b404f765847b0c4fc2c4f987010999850930d1ecf89846e66610d25cad447b0c3ac263ec728a5290221e96a25563dccf6381a53a6388f54ccc63b3e221666913e6189f34a3c9aa5a3c8b334aac30eb234b1c11e9330d2ab9172478479a53e43d2d51586a98082a65f4f92e5d8c72e4c354cccaaa4aa0c9c99c6c998eb4589f126a953987458c8998694e85f2947ba6669478f74cd029f26675a1e29d334f986a913e42cf733d0229c87a4cc354d1423ebf1b29e878692acc3808b323e1643d257b88316a929868f67b1e732b07729d560d29d11ec34244e91f199985d88955c263e46493ce423e260f68f9392d5163f096792713e1a55661cac92acc96c7e02ef)
(br 78
(k 9 17 0x47eb254c0461a671908f47d0f6185b9871f0de61a3e3241c24cb73787561c7e4225c8723c83a3e479bc5d92b41895a0e3ec35485aa4c2ea0cb3a5e3ccb7a789321cc25a9866b049cce7240433d0f99ce4de2956a4cd0161a3c9996a4040eb3547ccd871316e8ca820ee935a8959ac8f20d871f6392133c3daec612d4444b223e972ee42990fe1ec6b4384e4d72b47976c377ae443d261653e2951e2e4a513e25693119aea56a547ccd8e29533778931521de8f52ccc779fe17e1ebb45835c845590eef156498d6c714a8f5a84f9641949ca0288965528f13310e4f8ab3f8f74ccef672c8ff35c8443c9da8f218091948666ef4cb2c47c4e4828f3482fd6d1f23d124453946c8dc7c8ca2287a8a466364d6728f048a3c8dc7e329595895a7f1b2569ac3c8d89ca229f0ca9995a3c88c7d522568fc0539778759532b2571b27e9792a4cdde6b0955d89dc6c3ccbf591e701ae9073cc95cbd1b54c7e42a724e232a78d91995901177197788b1fe77d1c4c85da2e0e8788b2d49993c045a9865391b25eef4cc7e42d710b4956e13985add1621ecb12143d3934887c1d12ab1d6233453ac9cc3e5623f2b52e42b7538891033927d6a24e92a3f110de3693954c05191114e49ec064e4065aef1ee2a61e24e39bdceb8c8eb8886d2a447a3e37d76032b07f96e37c9e024adee4ec3b8de1bcf74b8fc8532b3)
(k 9 15 0x791de59a64a911fa99fe14e9f8da245386ba3f1b3fd2a05da54a98fbfc6b8958fc6d13211ee1666b98f258591b11e55bbcc78fc245d9ae2ec4cbdd661ef5351447d3e9fc6d4e13346e16679ee8f08f35d1fa9a36a752846d4e6b0738dc7c1eecb18f0b46e8e236a795a3ca3a5eb34ac6489854b1e564952b47dee13e47b2cd71454c8ab1567fa664ab39388fa9cb32ac6b99659bfe430114e2ad1b4485591ecb35c659af1b8491f46c8db2d5223d1b2368926411c8f40ce49891e52b2c8db5c4c94ea928a2e602959582253e6f1568b0da4add62e45ca061ea721e101939ccda9910f4ca0284a544c836a65122054eb5598132b92ae02214a94e54e12a4cae5770f17644d276792f8fc25df3d061aa602132ff5d8809530719e5dbbc09980a5656294bb405de6b2124ae1631ca91329580a3c24cbb5283aa558628c733bcbb4c8932256a3be1280c7d7225647aa495a7c4c526424eac716a548ef2a487242b94cc044f877ae54abb658177214ca5480976ef12b859fe8da7dae54cff172a9899424eb0b05c9d4899296a4e49ca4ab59d4379fe6b4cc042e4ff4caed672d099c059627275598405531f11f5ca9cd718e1d4a7202995cace7e29cb324e99896a3e952ce02b90f78c8b92a49580b1d1b9585a97680b2c5ca62a712b7ba02b312a80b5e431d)))
(br 136
(br 119
(k 9 14 0x91d6c486263f64679d2c5ccac90a1e43e56ab13256d3f35e1e35c511ae793ac6c46d4a4e8a727cc3798849728da9c8494e9f3a857636a327a7ead4879724f636a724a9ca42aa89ca8e325aa75324f4b52ba7d14b51a26ad0f31d4f244d5aa7275571f2363fc95a74264b1aacfa4ec7e4247c5c9572b0795383cb5d331b9eaec21e81539521756a10fa9a36a75288122444a645091b53a95fa28ca9146a50a73f8ff51a649392195aac5391b2a54a46d3247d1b0ff2b2570f55cf45288da56a5a492b448a14cbf4fa30c26e7fa4aad2f1e6294ea5247f55a8d5a0e643895a0e69165875916a20587390ab21d165398627d6b492422889f5aa646194e2850ea94ec545593227c43e561fca4a3efd16b27a5aac7e8d79ea64f2186f324e49cbaab1567509cb0e46a5a4e995185c93a2755365c8c9ecac2acfa164a94e810d567d2764e07d5596a53cadfb4b43c0456c488ea4bd174ba2890c4d5651495a267d08b2d64e10e3d8f32ecd35990a754249c47e133d07b2ee429d05ad2e3e91bf57249c3dcbc52d8693a8c8fa5ea58224faab93c4d5acf)
(br 99
(k 8 12 0x2023ac7c558a5678eb130a567a5633e3eb9216809eeb32027bb2c95875899725991f24a6187589a843a8b967a3c47b2d4a0cf9593790a8449ae56b1d0b9479962848f2cc52b2d6afd09ba4c8707521d1ecb9992b44c55acc52b2d161a4cb2cc5999632d02890774986b23d0eb95a88723c3dd0189a3e6b20c898f3106cf95ae5869d0ab8f8c367875a56cf97885a66cb4dc6795661c7d4618737075758c355c7c55b2dee14a7505f4f8f74cdfe2d5098faacaea922964a5445f27cab5a9862aa892ba7584b3e26ad)
(k 9 14 0x2ac7fa2a2759f371766782faac41b3d3b0744c5282ca64f34e976cb0bb7fb5c8388aa1e5e4561e297370694ea859ea723e6b996236890a78dc267a23c759571f0739ba3ea77b836a8430933458f733e12ad0eb4791f096a58da9e261771b08f53a74448b520265a75320b6879d6a711b53a942054eb53ccf42764e29e37139588344c2665da653acb0ff8ab5c2065655a364dd1b5291f4ea9e429f13235cea20c8f528cb35c439eea71326184c8eaf721d4e2e54b3d368b925650972a70f747972a58e81dc87559d41d5125db5c21e8923d564cb2c479e66190e21cf340897a2cf7116a33a90f47c42ceba2a6e2ecd78dcfc87a6e1d53d8dcad32a73e865aac8719643984899968b0ee3e91e99089a1d42c30a147e4218c75265ee11f192850ea74e853bcc751968494ef7075898a77ba7c79b0d5aa915f3fc53a04fa25640a9c539453a12b5c93da9a9c0fd46478a9a290b7f9f4494fa147014588525f4b2a71f53a74ea2b49d22629c8fad6a75f08f5693a848f744c8ca754e754f8539b453ad50e40439cf4fd11f3a90f5392f20253c7ce63dca5a9d1e7d2164bdd64bd27a48eb44d1f90a743dd1d4f67e122f74056a4851349c47cee47bad3ab91ee1ce3e1cc2ea1e7a2e5017e92f47c87a043ad4e7ba3cfa23f2123ef711e8fc9c4bdeeeb4ed4c4e5ee49cb3cfe16ff4c85a8faff1ee90c3c84a963fd4b9a87fbde431313542e261493ea3def2710b29d3e21d0b09ea1d0aa787cac3e94b4ea6a7f8a7a9c7d56b3)))
(br 142
(br 144
(k 8 14 0x4ac8099f130a54584a972935a834a8c34ad445849c54f763a9424e2a808879a53a54aacfa13e87a744cd3a771fe6b254549f532cb0ab3491b4c9521d4f333cab22a9f264b90ea4c87520487a64faa9aa90145499a7b1b21e4faae62a72465c9010f380a9e6e2ed151565c98e1329519e5d19e6b79c06561d4b90e68a8b95da645299e52d2b559014ca2c4e849a9ceaa9838132ff358ff0118e55bdc5c956a7152638539d56e22d569d33e26a120213e91c050709f80cdd3a29cbb8d8630952ee922ec8b549d4177234ce02997fb5c3dcea0f7349f48b4e92f4ecb9538ff4f845a749584bc4e9e2569d5abdc4fa1ea75590141c8ac4c89a1eab1ee80ae4809ee4051589bfd32b3)
(k 9 15 0x80ab4659ae9d096c2e6e8da5429cf33d050ce5198f91f2173726e8f53bdc0aea3cea4ec963229c2959e4e8b49a4569e54e8f0c23aa8673131334989991661c4d3a5d84fc6c8d902499134fc3d4e1431f23d1332c4fa9dee1ff4b44cf71ee698090b3dc79c7c5d9322ed870704e4ea4cbae6e4e4f75c840933318da9c9ba362ec95202a37fb5e7ea914e232246930b3a87b8a72d62739277194e8899d5fe21739464ff10142cf73aae44ed3a4eca73dd022329d07d7ba16ff2e4eb495b84e88b3a88153c4c3e96a4961e4e6261f4b593bdc898758088b4e82053a4b91e7d7b90f10f34bdd4f35558f722643d1349deeab2e442d4621eb78984fa1e81232b77ba744952713e4b8ef237b8f74051589bfc858f742e32232a38087ba1719405720f7a7a0f0b7fcfd32b31159e915898a97b91319e55bdc46455cfd4f9e429dee1e4f7549a4994787bc64a956543019b9131665599ef73f45b98647c93a3d321d5522acaca6567015c84aa7abb456372b0cb85a2a1e4a97b88f1e67bb2d4a16651c2ccf0b5a8bdc32d461f4b57bc54d210b51b2c85acc296ff42d471f0b91d655a863e1d4ab59996f722a2947d7b82cca15b90252cec077349f48b59942ab4e84b6ba30d731f15d3e88b55acc30c7d7b8ab30e6aa13a93505152a3c47ae475a6aa167c4e7211f51a5e4ce269d0fa30d3af722642d2b44d1ecf8c8b312aa912661ae48f966792562a666f72661872dabc4c44caccad4265865a8d1345823d5a3dcf350a7cab999a602c7))
(br 82
(br 154
(k 8 12 0x13d24af717629e1641e7b1b0ff4f98e2a67b0f11b5d99e3dcd210665c2c65bdccf0ef27e36a73cbf487946196a30ff56bdc1d4cf5693b134f85cc7c85b2c3a9ee678b94ec4d8f390779069d20e7fa36bb6b8549de7d3dc1de7d8d9febb6593d3f5422749e84fc6dfa7908b4ece54e2ec838972ee3e6f23e3bd7644d9ec30e64b976a75cc843dcbb56811f1367d7467cb4c215244cf736d7487a5e899eead1215d99e85cb4ea176ef31c51a4279b5ccb1de484f711f134fa9d3b1908f7e9071137b89f67a3c4a9ee89a9c8d97649d1367bbcc220e485debb050c4d8e41c50c9c55c4ddecf2ce89c2c5493e63bdcea29cbb19643d4e8b0bb65aa46591b5391b47a7c5c9568d8b96791b5dbbe7b09)
(k 9 15 0xd7056c3ea68d87d10f4eb2cb954899c54ab46e62184a7274a919e79a54f71ee67c4d1524a55a5e53e770f8ccac5c95a2735d2e41ad9ead8988742c2b6723f93b3b23e4ed094e62623ead24b2b4e616cf4790f1e622cb51f53b1510e4ec2c1f6724550f98bdd96c71e69e976176fd838bb87a2a43cfd2ec48cf37eb3c164bb7e8bb87a744c95651de6246fd67c56324ec30cccbb27697b3d151764bd1b53cf612ef08f9aea711f9daedfa19e5dcb4658f3538a76b976fda8879b1c32d8efd8a8c70d65dbbc7995228dde4ed06d716a3cd1622b2f22aef18f0f3eb2c1af4b20e87a32f3458459a53ea74ec847e88c9fa8f7ba2641d191fb372e52a2747faec43d3a4cdfed7176a113d84a9c538f747d159b895c7c8fa0ebb5c91f35c6ba3ebb7fa545388fa9e6e23ea74e8cb7fa7e4221c4aa64ab2127e90f23e87c267a22c87aae2aa715a4854e255217f9215caedde2e4ad15a2e4ad35c4c21e163dc7bc2e5643d0b4263e1d49d89a3cef25e87887a762a274899d61624c6b1fb311fa2335d36a3c95a1e7d7bb2d8f41))
(k 9 16 0x65957392a60e89c84779966ba271904abce661f52644d562a4ad15a51ae451bcc44d5aab61c7c549462a50e2a5e612a89c2444cd7998b384cec4f5966bbcd3e44c4eacc31d9644d667d0894f59689c25570b15221e7d5591921e4fc25661871956bdc0ab7ec2c7e89f85c6c42830cf27bab5530f98844c79c1d0f449f421eab20ef34488d9d6659170f44d529d90889a373d236fd0ef43d567d226ad848f31e6559f497a1e85a267bab48988fc3de644cf755a7632a72325c887b0c43c63c4d873900a39ca3e26619989cc4d871908f8993e1471377c255a3f50f4e52122690c24575395690f4ec654ecf1fa9e9253f5ee276264b48cbf47ba4e9694b7ea3c7e9ccb94a84ccbb2c8ff35a74266ff4eb5ca111f32cd74ea7c8fa9647e4e8a9152ec84a2a2860e41e3ea7398d72edfe16e52d271f2ed72959090b4248aa1e84a433d0ff8f85d1d6162e4ff5dcb4135ee1fe8722a7b92b859cd2afd21647dee8a8833dd15216465ee7523e43c4a9466f8590f7b8519bd0f8ad4d020eb0b27aa7256f747890c7c53c3d5622451a3e8585b3f5ee751ee21c9790aedfe7d10b96a2a44c8fa8c75897c3e921f4eb95bde3241c87cf454c91a1e89966b221e5d9bcfb151133acb2f720e89907a99ff1f90a756625f09172175570f3fc28cab618ff2acba255fa28c3faacfb1508aa1f6f9e9fa4543ccbaab3ea9c3e9722544ccfb217faedde99)))))))
(br 92
(br 128
(br 89
(k 9 15 0x1392729d2f46796e7e8fd0759c8afa5a457a1cc6d0d6910fd438be5791e794690f1f23de568f17635a3446942cf428950f9518f94e8f91d52ab70a348522146af12ab74e843a85fabd3088d28c909fa951293ca0a3e51d4156e2dc8f28d7a9d37c9419f35429293a8ef12343dfa48d1383cd51a48c8fadc9d8af33e465312e519bc4d477ca54228d0732e82615ec2488888a0a5d9ea3a7e895c14a9484f94e91d1114968a8492b21e75cd6728f25642bf43e50a54add1aa71f23f62206d88a84953d93d25b07252fd408f9196838429b6225d27a8e99629e0e11f2b7ea055620aa3cac538f64e51f111094b69620b2b9c8874150a2973f3dc1c23e3e8393f27b2b8893f8ebf43c9ee52c6b5590f23d3acb46ad48ea2292892a22cf12b4392537aec959f29d11a2dd3a415118792b7ba468a3bc87be47cc949f9f22144ea448985da592a612ee8307968814a511414282819684ae1f05ae974416ba574bab51225aa3489913446ba23cb71be0a9d19e359053dca343d3abd9c92747d2908ca8ea6bd84894a0a9d0bab513b49dfe48dde1be1ecb2969dc942ec97468bb5ac1e42075ca511a5c7c8ea225ae173f21e4863f3b2a69e835bbe96486762335d4967f232724fd1f9494b8e93d88cadfa99)
(br 94
(k 9 14 0x1053dc6590528e0f670b77b88fd05468288fab4af1fe8f9dea399984829ee25cd6414f74d86b578751d66b519bc4659e44c8fbdc75c14fe49475d9cd69919621e8fcfc87a3eeb928eb23ef33798623f3f48d070f66590751ccc415e64ad6e51a0e6f15e20e8f1ad6e1ed461fd334ba6483b0e729d20e658f711f050c2a39c8568839d5473961aa48f85646f4bc7de625c4d52ea1839963ac4e54307095a5e3ef36192b14b83a843cd365b907276eb51c7e4a26ccb12b929e63fd966b1e683a843ae4a33c35a5de625e0f1f4cc84839de25c7f65865c4d4f16e51923266919fd97673bcd644c929fc79b3c679533fc1c83bbd42226cf296898cba9c8c91a27074784d91e5b92351c95078fc2406b37a6d221bc91b0cfe1bcc35186b1224e87a871224ebdc30e3e75a0ea39c92311e1fd4248e125311f4d9bc1ad3623e9b9f89b758af67a6495b0ce623ccb23aef41c478f6359471f2521ef1f9c835c7e429924229f35919218fc2448451cd63e23c7f95b0d2e19677a8c19677a8e47550a7b2c95a6cef918a3859ac4c8953dc5b9ad2e0ca953dd3613961a04991354e5875551c7c099918ba973b921418f61eeb72769a8ef26e46a33f89ac1c839df2343a84c2fd)
(br 124
(k 8 12 0xf30a1798a183a6441d43251e60a637cb64a2422226ba2a6490c951a912a40cb49a3c87a9d521fe87a6447a0b2517148d32136611bd1f0796a141754f7992143e0e11f2b5b877a9e6b23c43d1f070b79591e23e0f2537887a3cb7539070baf30efa5a8c89a56b721e4ad2596a3d861dc2de56888ef799ac41513a2a3d329d090a664689847a661e25693c75e609950c84415265594652c82cad1f2d8392b11f1d1464a88f1de0a234a190c1e4a11e77c9c49d3a8ea8c93c4e22b5)
(k 9 16 0x1331f13f8fbcc5d479cd63efd07f2eca625cbb52e3e25d4b11a4caed430705ab3d0559c5aa42992dcd65084156acf20aeb478cf3ac679d6b524a4cc85e64f52d0ba4297c2161e414afacf4196a3c174ad6196a4b5214cc7c90a860e2848f47c2848f83a3f4506f4690f41d87350c3266461334b8392f1d7ecac28d13569130f24a8c35588f43c1ccb29690bcd1a0a74250a1869d9c9d42d5964252179884cf5130b52851f9cc860e8d2563dca33cd078fab65223c9fa42f3243078e8b7242f32aa1d72b47ce444c24ca787cad1e4844693a16a5f56d163f07828eb21f2b0a350a3f3f0ab4788d21e7eb530e22a910b3fd135551f9492b197334248fa263f656c34b8a33cc95ade7e4445abcccb2562d63efd2268892582adc23e3ec37590544495bcc8fbf44da3e217372971f44c6189ca056b2b47ab59ec720a0eb2941499252504b527533235182664e971214e533236588e91a679bc82a6433e3ab50cf46a52053a5cba9d8293f247618e91d12b8eb3c4fe3b234cc850979891c3c4694e61c7c9181034b67c241474b91b0e3f291461329712f2390c75fa1394486b9199eb527e91c3c1874b8f93d958a5a9c0934b43946992969cb0e46fd8882ecab82cb4132bb11a4c90ecb99c84a589765c8ca5956297234d8fd03fa6cab82c3e568f13a29690cd5fa257218ea860eef))))
(br 144
(br 143
(k 9 13 0x95c44fd0a72668e19c992eca9a9c6c4f5374ce2229e8ef304c94eb795acc889fa1ec49a663620a88d2c54cec498a52f5531b5193b035b0e232b24b1b5b8970c34d96e4ba74bb09d254a5378fd4c96a932565a91199aa5e73f0bb5a85ecbc2cd6a4ec453226c48899445767b2969d99dfa1332b0f29b2ec0bd2ecad864ca5c671335d911436569379b3c51e3614aa705d55ad4c312a99958a0ab32b46e721231b26624d4e254bd619332b4b8a709b2cccf392665396a26d332b0b38297a91a585ea5cab42444526b50b09d63612e55a2482a4cb795b0c4d5058d936a75489512a5d1d4136675a8ac952776194e8d18654966a51413f966995dc1c4684ea0d8626c9712ec3222a09525e9c60e30c9aa04378836194e8d0b333a9426cb337825d074784986bd7e89b25c4b85ed05366f07713a834bb0c54a9de6205110de61966a512f506122974137986bd51852d47488974eacc184914d86f598b31acf3244834baf532eb)
(br 103
(k 8 12 0x44c24626b5033ace2628f137c8b343e5e284779669d0932acbb77823b4b89a566759ad6229909b0994d8ceef17633ace46fd0c32ac869332b9c8991563d936a10b53d92b4f5474cace960a143586284b34ccad231321329526aef50ccd770713616a6b0994e96b1112e2749f9d6976196b0d958c32bc86a4c7b2729b1334a94286aee0e4ed4b26c619322ec86a5d4a21d6a2ec7b12b61a6d3b590a14b99c998991112e932b595a4ddef3)
(k 9 15 0x86942fd20e658ef41e122dcfd41d868d07fb2df221b2b4e45199633aa60eb516e435e64aceb83835be435926ef25e8392d19727a7acd3218e9b2cc245669909583a4d6a223374ac9cc4ca392b49c1c91a9641c99959e6ef618266360de972bde72b1323e5471311b4c89924f1d4e54604b9272b35c15e6ef1d62f4b51523ccbd4bb0d430720a3bd4a5e8935a82ca0eef4cb2e669d16a369132571b3ccd627b5d25d4220e750d6f31e72906b79a53590f3959294f6369377883c44a53ac7994f839073ceb225707498f341dd72986841d6483a1eeb598a30444ea7993d1ab754a9c153234d829672a32dd118992f24a4c94eb73f6562645ebf5131fa29d6f2b7594f1d6a30eb3092b3ad4eb70ab8992f25f0f95888a5f0f75a656621f6743489ace86a5c9ca8e878b526656b325e2ce1eeb65bdc236f911d4abf65610554a9443d6a5287f4cc8c10ea52a4b527a997fa1ef9658b50da1fd6a8d0e24ca74918cb99857bce4a7e87f4ca5430e5282aa48e93a9e8932649e0b5339265d494fd2652a47461a748d54a84a0a222571d50495c46a248e530d8389321299a344ea642d4c37991b445333f2224f5e616a8d07f5aa6596f91967e9e632cf32224cc6e7a32cf33f666a528ea58971fe66505114a61a4ac30e57291fb3350c1dde2d41bd6acb08941437a1d96a524e87a5629efd0decb9188795f2b28f2383a6566bb)))
(br 136
(br 90
(k 8 14 0x28d271f082c7d5a46a9c414a78f8ab29c75a4d1f2b2269ba564ad1f9f88f44c4a5272b11e245271f759131272b1275694a8f8812944e5d75d8993995a3d9ec712b48de64f5762823ce7e8911b2ed3f9ea94ae9021329b87c8e3e4bc91bf44988f55c9d9eef23a7989111e35bcd3a1ad7644c49d1e9d4759ef913f8e819c6d87cf48d15d8fa56fd4483e4f68d1d6994e855843cf6568ea1455a454e1323992b438f70f0ab4794b3da44939399191d292fda5a5667678a510f3ba349910f91a4e9f90f3f656875dacc7b818cab9ca250b3dc49e92a289d9cb3c1e6969cca45584995675c7d468993f7b99f51568871455451a44d5682c7c30b3921c498b37e9d66b46a0b291d6f748867cac9fc7c91853cf656146818fbf429e3f1b7984ae7e779058fc6c3fd0e82c9c8fbdd770d)
(k 9 16 0x2cc4acebae89320abb33dde33c5d99eef11ab34892743c8790facce441bac43ebaef10744d1e59be53a4bd2347c8593a52d772b0892ec8fa46cfaebbdfa991462573d4a4ad23689a3e959d5d641ccf27e2363e67bacee2250f77889a3f0d2570f16b46889a5657e3e7586bad663bcb31267bc342528fcfd2b75840ab475234ee47d0f77846bad67394888d33c67bac9593311b518d8971ddd6f9272ef1764bd1321b1f9c8bb87851d3f3aa3e87d15d6b34e83cab46797452e3e8d25e33e6e4f53f8f8eb95a0447d1247d2e4f53952c999193d5284da972367bbc17723ac91f4add6b37e91d1d67b88fbaebb0d1d67b875d160aad07547e364add6b71d63acf24392f7b8829073ac5f569e71f1d67ca568f99a3552a70ee67847eb667c4dee41c234ef1f75891aa73d7792922456b3d8e3cd0f5449cbbc8d9f26788fc6ea223f3f29695b3e7220d2b75b1d3a4bc419e60f32ea147ba34ef1f27e97cac7594b67875ca656c713a2573d52821cb29d9192f2972367bbdfa20eeb1d621e669d1d687a9c87aec31c7995aeb43cf215aa7225471f13f5092f8683ba8e3ef754b0c4bece5089329d1e0cf4bd1f2a70f9e9b4fd2165d88f9a87b23d2f47c9ec3d5275a35662cc7b8ad236268fbac7e8479371356b3d8e44c799761d6cf19f0f97cf49e93d5da35f246cbb2962b64ecf2ce3a9fa41d1a1455554b67c4d5b2909ca9c9ca8289ad94b67c7ddf09))
(br 124
(k 9 16 0x11b41c8691a911558d91a3cd1b32e3a61aa48d92721497c342151e57891778de8d79c244752b979964250d7992b8d879c251b83ad414595c1492c4dd623a9912307968a112250ad444d2b47b0e3644d0711d979468d9e66b10f4ae0e41de63cc79a574120e79d44b0a6479ac2a8b0ce220e79d044dd2b8d90f839e7513089948a3c41cf361849c75255aa86669d1e616ea9167512670727af387850a751d16b292329484796a54c4e3a86d4636097bce528d12f79c34a3a0e8792579cf612a721e44d0f84817542488a3c9d6a11ea184c4e4a4cd2b10223cb348cb4a5a27098388690da8a7487a1ab524e1ac8f4349aa529ea865f0979b3c8490521a829332b3be362364161ea71054f61e49e12ef798ff20a86c6c2d60b0f21f09658929332d0cf43e5691acc2e90a5a92384c344f612a125a5992b48d1b86a1c132869865a21b4505d5a9332d48c160ebb)
(br 132
(k 9 15 0x838a747a3429d022354285053a3d02ad12f4b47b9b53243d2519e7bcbe0a33c29ccf36a943accf2ee0e8d19e48c5d99f0f468cf2ed4afd9aacc3ce3646d3d5d879a8497a26816785d896967394bdee28c51bacb34bca59d7078fa96823cd070f341cee4bcb759a447e92f79a842cceb9c8b3979e647d234be0e7512f41c53926fd488eb1fa41d1375a34b511f759d6721faa34bc97c4d2322697b3d075690720e67cbde68194c34659662b6263cc03cce51e8156c4d9e2725b84e61af76591f56a96823f423c9b67ab4569d43ad0d979ee2b6268d94895294489d48fa34529968f9ee11f1347d9ead82b1c5d9136788393d93aec2b456a665f1fa092f24ebb0754088f97a4e27b2779b3c489455055b1f82840ab426d9e47c26c4d92e7b67c4d5a41d7679d9c5d95b448bb5989aa44991fa798b0c4d5a8167cec4e63e4e4f38692f32d6644e0e7520e3ce1a2edfaa194bbc92a724a52fa8875cbd07a083fc4c3fb2c1b4a9528cb0ea9cc4e468f1531f1222444795e519d67224a7526a6187ace1626ccb23e65a5c7e84d91f395058e23e8f24ecba9a9447937230679c892c9d2347c65a472f489254bca0c8c6187acc3fa5e4961e1419ca8e3eeb7b88fa5c79a6c19d0f7e93226de60f28f26d5a8108fbad2e1ad5e4152f1ee82a268f12f899ac75c7d3623c672529959a444893252c9b838ef12f3579a859ebd)
(br 140
(k 9 14 0x2ed4228e3e638409d4859ee6159c743ae828e8a753e0a475057bc344cc56a9d0229cf70f7599d63a2cc3ad4f0d1de33d8e33d0229ccfa2ab60a2cd322244a64a166752246f26672f708f929e64cb3d7a910c230c9942c94bdd0219f1d4a44a5669948cb4638b72956624c4988723d4ac720a52bbe660a547b1cef11ebd0cf4788f6388995195a3d7a295672516e3cd39868eb2958e1d628add661c43dd6e799457b4137882adcef14a43c82ce56eb3538a09429520a3cd4ac71e68d90f10f4794672bd619130da67a4444d052936125f1f48acc8790544ca343d061cc146466785d59ce522bd4ca7482a2624c9d4791b4163e4148f887414f347a94c21d67ba0aad0b33de3a3ae0ab75391323a94c349691d15679a94bda88f71e656e3a5e8eb56a8d031f23a5ea8586a9067a3ec72cea219eef10d56a9c798f34295ac3176244a1779669994850bdc67b1c33d1e2063e50bbc27695a054e14995bdd32b38e84c88fce49761a741cc97ac95197b3c4d91f32e6648c378914c9cc245329795bdd7afd)
(br 126
(k 8 12 0xc72f4f733cbb0bd838bd65c2c31c30932bd859ac75a0e48ccf123075e98e12b61a6648c1dde8f1515a95161840ad4c3639de24461264a8b0d7b1f11f48c5d94f2b8384ae9e8114e5256a9185acc0f7a8a0497a0e75a451a2444e49f99e83d455a29cf724d2224ca733de6815a94b48c9ccac8fa575161c344b9d624cbb838b529c9594e5da656630d8e29cc37788d24cb51e69c94b4e453bccbb46b0e1a3dc859ee1dea3999847ba64b79d67bb0d7aa1)
(k 9 15 0x18e5ec6c6397b3318e5e966758869135ebae82226c72f6666f29c226c72f636c308d9970b2366595b1341e662271b41d86a9075bcc8fc6c5997b2585875d0477986a124a8da446191b53aa6260bd61a845ea445391f61aa45056629d52eb83d143fccf2dc53a063a3ac4c94e914681cc7748a65354e91f12261a345b98642c61c4d9ead12b44cde4151361a758e26483a9c82ab489a36850a730e6a9d77856a3a23d1a6f23a4e95a3dc5b22699bad1aa72aa15aa33ae3e41d42c3548eb12e2dd66105408b725689ab6b6a06828575a9c5185050250a15d6c38686120a9920e829ee670fe8f91f379074151347e4a28666eb12b7b8f761aa428e66266a09c491378914c883c6d869d5ece48390544d07778a9152cb2365da0a89bbc32d53071de4bc75c1e1a13ab303aa443aa76730d5bd04de23e839494ed0441e9e4bd07a4a444091d4e5072ee8241d0514f67c4d22ef4c91f46c67c4c4e6264ce0eef23ea90c73aca38fa262b65e83c35872d19679a168291375a361d68f1d71f126a1838eb41c46d078f9433f5484ae272f27e4149995899235d72521625ef795b2c2ee469f92b75c1d66236569e665c2c599d667c4c75856c7d9e59c158e48ceb4bc20aad11abb96c1cf30bb7f891498a89429334891468af3cc53cfcb341ccf196519072bde6eb40ce61ab5))))))))
(br 128
(br 126
(k 9 16 0x12a7bc752124620e19659a748f91d05467b845cd6433924623e762ad2326e55c866a26cb31667314b1cea68fa0c245989733cb34a923908b34742ce83237bc64b28b3438ef23e9b32c9f857a5a12b35191f2cdee0cb99bde322477521691d2c48d66f706fa9a7e0c32377a8e8248447d3659bdc398c25d96667a556b292669da1e23c4eb2cb39189ac1d0b13b23a5883c952b15359c8d350f647d6e26abb83ca485a0e8fd2c778af598b335e1e0d659c943596723839091e65b984b58fd652a09d27d9659c8c274ab9a8d716ab394c1c4d89f2ae66848ab2cc9b5ac7e4232c4566e6591595a3c558f62acb73591e565354dc7c43d354a6568f847d0646b37ba2411630cd60e41c8f8584ec1e4626b092ea99884a5e0f2923e48d1f84d2d2a4a41dc94a5e3e424a9c1cfe4d5234793348ddf6713f26a84a3e0e7793942494c8e3f4b5194729e26e6f232520bb94ad5093fc1c5ba8e9a8b530e531f908b309f07b5d4dcdc23c7f9ba521b58e4a4c24a4c753c9f43c8aa3d165acac9496a6196e4a539919232666130e6b1f7ba8452d0b48d3b598830ee918735b8deb3246a0a4248467c64e628483a6c3de32b335e7210e6b20c3990eb312351a6e2a810cf4a9152cdee8fa987b15eeb274cf1426b9366106b284d7908eb33d2a1429b7b9cc2dca35094b3dd1e2472123e47bdd37159b855d3f59c8c2ccaf448eb3f84967859d4ccf5d867967572dd0730a5459897246bb838b3284b78fc848f91e4acacc7d3647d66f723e23e9b284778eb26e3eb3308b34ba8e5299)
(br 156
(br 84
(k 7 12 0x2ecb72b411eb542c478fb33448891f576cb0c705f50c4d1f0c73fc9ba565750a3e9b23d5a044c3e0a7d22a8f65bdc286524a5537f8bb3e64623e6a8711f4d8ff6591f0fa8fa6c1d72748cfacb18e4d5298f8c37f92377a84eaa3)
(br 72
(k 8 15 0xcb247071e61febb2ae0e2247987b27d6ea116e5da0dae0ff5ac1d362dc9959859c1c7fb2d0e09b265ff0718ef329e7fb2cd72111e504d62ac67a3d4223d6623c830ff30acd6e11e3f88f67d744ca52a08c73fc33e128f9a9ad5a27cb312393a3cff18e558aba791e7f9ad97132ba41c5731e3e4cd9625d1e23cff1f566156479fe6394d4247c2b4de57a04ab23c4b9f2c712e7cbfcd62325692349d194a566811424db1c45a3d9e1dea126aa0c1c22d42f91414c90f23d16b34ea8c1676d4692550859a5725a08b716ea116e7faccad5248ca66ca2cc8f94259a8c3fc8f2aab459b2e6af70ef559fe6391335a624c50733d1e41d2b44d361464ca74ab07d19e8b9a85da3a3c2bcd667a044eadc4e97689bfd660ff90c1d0b43c3ad0b5b86b79c9daf05)
(k 9 13 0x2827ca84a0a0426d1211f4ce82a33cc41add42c705559659a645b9534ed46a17cbfc9b8ad948cb26d8e283374a49ba5221cf7166a3a9955323bd350839fca39a8a377ca44d6267989733d465bb1c28cef948873dc3f841a059e47a8ea65550c24197331e65b9bc6591e3fd0f23d663cc799ac83c15ae8b0d77991ec34489b9ecf32dc41cff3bd0ea318e1ac7b23e0e1ade631c2bbfc8a9fc1a5f28f51a2c798c743d1e21c8f51b0d420d6b748c82bfc7308f918897fa1c28d5e3dc8f84d7fc8489aa67fc3ca334acc8290587848eb355464879ff0590b5d329d0398fecb21c358ff43a3c5b9961e648d6ed711348cbecb358409fe63b2d0e9d1fe3ccadaa691c1cd63fc7fc1d0e9b4493147c28e3f290d648c5d3fa3c2a70721ca33f912ff0e64d8ef23c7f112ff43b2c949fe15e813feb6b316642d23484d643c23caa3ace7278290f3fc7f9de9fa1f2343b5d322651304ec8c81839e6264fe4788f1fd6e6b10b3fc4d8d72347929296ad89ba9c8cff83a1c43887ad88f359531032923d9e2dc4dc8cff0fb153fa8d42b5)))
(br 146
(k 9 15 0x1fe9b3cc55b2c4d9e6568ab658f74787cbfc4f936c730c542969b478ab6595a4a44db1cc3090874794b0f721e2a8f658b34a87f984bb4548fbcc21e62cb1ee21cf78aa3d36b52425662a26de65b81fe666b658439ef154789da972106f5b91f1559a7441ca39b9fe23223cc7ac9f26b11ef72b226e467fa8c7f8f32dc5b946f9639862a18e47bdc9aaa663a52a309f2dca3ac8ef948f328cb763986123cc3bd0ea3146b72968a94f1fde63fc7f51831cbb1547a2c8a9e621d46256919ff1547b0d3a3dc8712b7bca428e2a90be40d65ba3ea663a53095aa843984a9ccd7938ff308399366bad45d85d8f92ceba6d9dbfc176836b9669d90832d752911e9495351d23399b45d84ad4ce6b58485ba847ba469b2a6123b0cf5593dc2491f338ff4b54d6a8f27a4ec90d4cf95a85993665be4c2ff11e2bd669d8aa648c8b38290f24f4b20e878f993c144a656f75a8255de55cec77ca45183faac50a3e967bcd61231c33d365b91f55cecff0b38c933052128ccd479a0e7fbe64291)
(k 9 15 0x893dc4648945c9c44d1333264133271de3793e47cce0a518eb7baa44a5224a47121e9b4492920a7b946715490f11f274cad499831df29113a892e8a9274c71524fccc54ad4e20ff292969da464ee62ff4cc843be4e1328f9187f122549328f3be522272763c2429689c9cf7266758ff91c8499859d064e3be5223e47094892724e91c241fe463e5ff2108f918ef3fc8f938ef23e67154c915425331338aa8c3e91ef754d848ea469982854657ccc585f2b51024e8b5af29b7fa64224a161855b2ca1998571b46ba7445bfd329709d9189d285864a4895a89d244949fea1998599ae9d24628666ff4caec389325a8715094f43cff659231ff336baa64222735047ccfa595353409414d51f2327a8993329f213bd2e54977298495347c3be12284b532d320de8b4fcef1575344ccc5489d0af1fd025bcdd331d05ad4d1d4c8a3c862699bfe2b0706b5a952276462a63e3e46f06bc15127ca2c51aa44a844d060a06b6b92a55a267ab59387c9329d1de95aac559410a17ccf53a4ad8e9520e49cacccc509034113b2377a8e2a1df33464679961566b6b835a6aa34f5df27047cd66f238491f32c54932d726695a3eab196c72ba548619367f27dae2d4a31f26b175420e67f136cf0e66b839975369f4ccde42f3))))
(br 124
(k 9 15 0xa32dd071465ba0f6f2a435e0f210c350c6c89a4a8dbac4781c643076b8c31867b0972ebcc5a91b4e5868f20e89a8d4333090bcdae6587911f41484289251df2f3ce825aa6c0f271a083ebfe42cb24275a753235d1b4e44bdaef3272cb1c459a4a1d6d75b879184eb2d51318f0f658cb0eb4eb5de7411559796627445a72d75b9e653d2f43c2cc92a7e8e35bfd97214485ace46396b250b59ca4ab716a9924a5043cce5def316a22c8711661a3d4617c970ae5a92b61a3de611eb55ba74899131feef518ef3fc95adc958838989b3fdde999782551f371464c91f130a35aa123fd32ef8d92b3bde63fd1b27c4dd1c7991e3cd6f2b2561368fa3c4c5bb5c52de62d51e3fcf351bbe4a7f50c54919217f921142ef8d92524692b5d6e12746d0d4c52a2124ce2a9550bbde621b2309550c6c8d9331473fc8e530914f918afa38d79993355892a66a18d94f1aea99492312a3886750ccdff21838b546c496425abfc20b3187a121462a13e8a89f9ebfe429921248d1ba5a4291116418d7448ff43443d16d73c93182aa596bb21e11d4ceb2a1898b30acc2626a122687a665e08f48823e56a18aa12ef13a244a15184e92b4e56aa1063d1e4e9147c4e4a212425154c90f48a6c84a428a88492b8a976b222a9d4dcc7a3a85e64e423d2228e5dc9447c4d430905d9954256428e8b30eb2a14ec860ecf)
(br 132
(br 80
(k 9 16 0x5696e519371f11f449ee9f2baa59599ca161d6fd2b5ee4e4d70f74dab62a7f09b5689b8393579b3c56a726b9e64be2a4f6162b251ce4909279abcd9e3b12f4ed478f91533d1fac81ad4a8f28c35adc1fcd747a648a847d1d3943d9e5dd64919073f99e1fc1fe3ebb0bacfa39af29a9867a0e4cd1c79a0f599093d2ccd71234d966f71ae83aec9491e63b3e6b250d626a94c94998b37bbf4ea1331f35d073f8b72cc7e8971ee36d723e35cff075da544bcfd9d8c7435d64345b9e6c71538fa0e7f8a806186ced4628e4a18e9b3ae5f1f26a45c1c839214d66ef36797611f2524b5385a0c18f47479354f847cd6722dc5bd1c63ab49c9221598ab1c9156a3c63a4a8da7c92a370f44847d1c9ac3c759411465b9d72986a6b397b8ad4bd254e47589ad6d233ae72f728e9cc2c568832522771f46d2facab61b153f89a91e51b1c434998789b3ad0d2b2a8cd55b2f0c2479460a341cbc3f95951ca61a31d291868f0f2308c73ea8e6b39047ce66b0767c4c8da2656d41237319793951c97d646ba8f29504999025292f41cf3a39fe2a1361fc913dc4c9391352e52a303fa3e264d54725040ce461d1cf60baad4dcbc3d9369a89b94c1c9386b0d69b97bcd9e41c94c6c8390d79a362370794a5576ef)
(k 9 14 0x8a9fcbb0ef5aa241e7153f835ea6b544a3c1af3747ce66122a30883c566e8d8cb13e56997150da35d6a8909f20d6656b3c7e96e65a36bba994716a89252cf236bb77cc43f8af23c659ae7f858ad7b89b2768792fa2acd9e11f3dccf59c3c2cd9e83232828c32bcf2ad07f85b5ea63f4b516a3fc54569e62b676cf77a044f8eb46dae27dee3cc41a8a94acd9e13383ca46595312a92d1daf1b5dc846b89f6585bb5c23d0298b2c4a662434818988f47e0aad44851ce44d89b40ab44bd218795acb7b898a6441d32d7262ad10598898a6642cb5daa419c59957297e9253bd1347905156478eb97a0f4156863a36a59ec8292a89aad6e23d1f1d631c91a3d131307f23cafa5820e728982b5c419292ac8f898ab1473aa3e4a24a4ac8d1f7eacc27d0f12e7fb389f1fe26cb8591f0a33b92347c4c2831f7581fd5a7ea044de928f91a6c2830d2928f8992347dfa26aab4a491a6a8f92886d6c8fbae5eb318e898fe4cc59c9d1e21b5b24aeb978b33ac7321a6126aa987b2dee47d07129839972313654dae4859677c6c253076b9667795c295de658cb599cc1f45ba55ae254ad77aad763bc7786b57a043ad0647c51a5f1335b1c9d8ef93a268f0f64c91e4148f15189b1d295684b91e25d8e7d51a6c264ad1464c86156d4d0242d1f2723de4b230158b76f9cc4c7794792c9d1e264ad2b6929de6794acd9e91))
(k 9 13 0x33cbb07349cbb92bdc97a26227337bce44c8752dc44d12997b8f35d8f367c8441a9e46cf39992f1aef34592f46cf36189b3cc3599ea331e4a1debb087cbcf340889ccd1ecf4c88b18e45ab444c9b67976991134cc6cf31324591e3dca34d9e6116cf16e8963c94db1511546d395196e25f3948435e82acc55e633c67a3c5999e8aa8cb792887d64aca271b22a67bcc679598aa8d869d2428f93a5d84dcadee1ff210ae9998e79cbc3ce2a25e669d242bb0c7959664d92b2ec2fa24cef74592128d1f12b35936f7242bb4c9391cd1525c752461462a4ba7433a427baed86fd0ad32e2645461aba4be2aad26689a0b3944899a2cc3196994e9055d85da56116a18982fa2d1ead1865193297a6c22c9947b2dee3cc79a0c5bc4c8f838b0d3a5dc1c41d762769ba3e97a8dee9b2668f9e65b861917072dc994e89b21e8dadc4cce220d33075db5c27cffa3a66265334e8878ff21e7fc54ce489f5ee53c86a7c98a46868998dc3c29e7d4f86ba2a2647198cec98c8d16ff5db2e42a9))))))
(br 96
(br 126
(br 107
(br 93
(k 9 13 0x99294b311b949f29d0206529d295de25ca5a65661671913a8912ead5e87c929275133d094a857b3102767b179a94ab92ecbc40919495f2464ea0de1949f254c87fa249922a1bc6592844cd6029d1314966a404ba116677fa857a0ff459327d083a2dfea11532793b7f83fe9f3b45d97192063f87f779020feef4c827a0c7f8bae54b211fe194ff5e8329ff254c94e17244a822e5019ac0c8c90f1133580af41ff255cbe53a3e47d0fa7f9971913d4ac9ad3e0646507103174adf2b952a1c4ed3a5284c532bd1598ca751225c8c8c39092551c1761e8bcf5f29d065cf502a55c849c65092e4778975eb2c45d263fd7a8956c144865627b098f882c7e6217a8911d83a7a4ae4af94e85e8974693240bbc4890b43e633522e8790f53e170912f5e93243d1a9693b4ac61d4e0a12e49cbc779ec468f649b2c95ade971f948bd22e53a24448a739a64878a77790f3be6a30c39a663f2907724b535ea2e2f49977c26362525554984c7c7c84d6128da4c1c23a8d949f24ce13251120c643af43990e9991661a36524143f8e64090ebd849072425b90f4f22533317f88bbe48bc143e9171f294a84b384a3440a3a2065241df20bb3d82b0c8f8ba7f92643cff438fe99087988cba889948490a1e1fe2ef99ea957295)
(br 138
(k 8 13 0xff8297b315049ea631121617b014e8ef15a4a8bd44cc6375916a1ff210f22b50227cd2a38e8ad16a8ba245192b1d468a12b4951ff21528ac912950ff9da172111baca357a14a46e56a111746a243ca3646d46ad88d24243594e89b9fe8b08b32d2b82bbc5654e415269f528a091baca244bd3baca757b1917a276321de59a34bd44859a3498a5e46af5420ea46a2cb30ef5196a8111e4baf55a495310b561926a3292496b28e856b2cb52242de569398a352b291379e845e6f3d0fe24ce64783ecf53aa195852ce6951179ba9445cca236569d08b99a76ff9289b9fea51e63ce6621c7d3ce7695a7632f9)
(br 128
(k 8 12 0x1079fa2e90c743acd48e88fa12b39491daa82ce962b34b51c5cef1662cd0e35c0e4a40c2e50eb31664f83e8ca44c5e964ba8e6a8d037a65664451d4f89f3ac4853f0b3985993e8d1de4f86f59a66962527510e4fa342cd162ce162ccd69981ad445e1225d7216f0911751889598b35aa3475a1642d1fa58892d6063ad0b39a665214f171730314b8b86b819dc85a0626697078ea545b9424f92e13f0326a974e86f0ca197175ad642253e29e83ca542485594ecd50e0ca9f2dc41e3a8f1129d12e5991f42d035bca52abd)
(br 133
(k 8 11 0x16b3113e59c942ce3e40c8ea9535112bd989032cc3ca7c1e54256af64b4b10245d354f846cd49bc4452e3e87ca5664a45acc6073d09f5a94a13eb52967a112b5296621fe4f8ff81a941fd424eaf64a2042d532b35cc84599094f8b34245a8b725c9f5ecc51217b291259aa2f09568a7cc51713ab35cc149589da7852d64998f9fe414a52657247c4891d46d24accf4ae969a58915a9962f47facca739c945992e5b9264cae65214bb0cb4a5ca54920b3d08d15a759a8569d57b258484ad6ab72129721256a7a95a7c4fa5681a4c236f352a0a46d3220439a6652a71294688492b83a04b9829032367f8e741207054c9292644ba04735ea266295)
(k 9 15 0x9e813bc8b9de9904b77932970de4252e297533aca59ed32b310559adc26517888cb3fd1b82a7c4c8ff1854b2967359884c6cff4f89920b094baf4294408ff82ab53e485093fc8290530ae4734a83e546a10ff47e968194b2974f1cc30b2d4222f4b51a5422f4b2252a8186f06f4ac5d96ad94a4c20f25b78ef3e6320b983c8421c5e9ad4b194b892af4ac8b724cb35cc146193282a5c5e85ea5d4a27e731869782c663e32c5092a23c7721d72f92f443c92c7e76b311b4791b43bbc55e562de367311b45c24d2b1d958c32d63e0a38bcd424e2e8fa542de3eb5a49170938bae67a1df1f0b75e9df1b14649c5e4b4b0bd3be3630e3e23b2b46e0e27695a37058ca5c828934aa2e46449cad861c482ae45b926739292b12ab720eb35ac0e529d077cc4849f32513a4bd4b193091b23629632ef4b917103828a57cc648bd847c8992060a43d2b3bc95c0c75c5d4ab91113e4990f9aea96a58b9210a59dc651181cdc8284fc44ea2125ccd50540882a55320d703254ef1192da7d4b1b9e88dbbc8cc5c2e4798eb1b90cd445e128cc743ad2b5ca371113b8c8ef2cd721329f8dc163e143350654cc94928f946d2b2769fc0e33052b4b5102a4846e0695a043ac6b309463ad1b39a6662117a79d4a7a664a0e6990eb46e12750d64ad035b91740c8ba3e87cad265d9ea5652a7)))))
(br 119
(br 92
(k 8 13 0x25c829112056aab21e79a642ce2e5a88712ef35292b244f34c82b51e10556d2e3e7b122799ad869d1f24ae0a1294869e9dc15322055a4d440cf56a087799ac1ade61f65656c7c4ee5621c960fa8723d561f2f335cf54aa713a5392e2d505559112548c83dd2e3f05568398962d4d6a70f6294f935a5de6cf0b34a88fa2eab16a1ad87032122ce2e979a932296874d48bd142349998ad6230112f9e861a7435a368a1565088faacb32852f2e8a135a366a13a6b119444f935cf44e91b9ec854a102a523e9889da5d668d0e63b8f69d82832ca1469322621ae1290cf54a7f0b34693d52a5d2abb)
(br 127
(k 7 10 0x46445a7665a32951463d8a36592155a842d5562928cc7d034e88192e9558a4465a6626299143338a8a146499932a4a263e9f25228c8292942696ab0c394a22829ee3e1373cd25194a62a1558fc2459ca45592945c6562ad0894f83eced662249703e9fc67468754554b21508b323219e131f045c9612948978cac55a1f284d5484c7c42676426a725252449333129e44a5c4cdf24ca128ca7d2abb)
(k 9 15 0xfaa7254a124a45c8f9e890aed42f90a291f3d47d4e14547d4ef36783ea2ccb588a712a589f45662f1f28577191568d88d94ef3679763cc65aec8d93251487c6e32a79e899132a1236cf1424aaec4acf3a28799cc878d956a78a91b2544392a21cfacb58cc412d4e6796223cab8091b47d4f0ba5891f4052b3b4b8a1142bd0771bcb358ab42c49f40a557629c55c044455acf056a34998d956bb18e0ad9ea62812ae9623495308ab5dac4fa0619dc7ca293b55a373d1568d95acf06b0d71b31d2a1971f56ac41f596464b1aa73d4a95a558254a665cee36bb5294b46d334a42cd1226235a04c74a8ab4ccfab1236cf29694a1e4a41434b9aaae2f014392f04aaec2566b018b89ea945657a52a5453852aed2a58d13058fcec41d2f5d99e2227d16a58e0a892845e93d2260a94a563e0509570746cd49aa3ebd80d2c3cd4e4f4a5678a7284955dc6ce70907d5591e11132c040fa40aeeb216451a04732ee8b194e83f8836793340d2335a2c8f901918f3247018ad6c2533148931799352468fca6034b08118e8b5881d653012524b53cac3f87f52881103295393abb4a8c72749a945888a52c6327d0918ca465ac7c55901229054ea3d5a21335247292464266a10e90cd4a7c8e52889ac2968a94956a726a7c9359484adf22b6234ba2a74252a74a92990aed42c3)))
(br 101
(br 127
(k 8 13 0x484948c75cad44a8a4a557a23c9327e9e2f5120febd0c2c756c242c4de438bb4a45dc257a12a3ec5484aee422edf3070b94a93e4a55a262a084a95b5d94b1c588878486921e52bd1627bbe4c217a638b17cd1d1d3985ed2443d7a63ca44fbe62a2244a51a1f562b305ca94349728d9dc8441662a493b53d538489528652bd13b46d2af95dc9415b0514b4912a56d758e52482d4d7a1254aac4f77c9152a6a394191895116a59daee4319)
(k 9 17 0x7325cbb10ba7a3e6b10122f1f4ba8c4048bc657a7cbdc2763223c6f47e524653e9507d2851f9290747e9227cbd31c5e93e9591f0c2f72c58e790bb18f0b18f1f3092b22cbd27cc78ad266211b539ee5da3b257c8909eea115d638c714e9f9082ecf74098f4f43e573122a538156618ecadee8f17a2ec614f882a549dc854e23aaccee2f1f8ca945d8949771baf91b42d3e48c14a5ea0a8f4fc2e9e878a52c490a2e87aecf78c90f4f49e95a87ac48e95a87ca47c97a53e1ebb83827e6a750e663ac43dd1e13e8923c94a850e39af60212249ab42ec24ce71758a5458acc9f0e6c7044a54754b837a05762544ad64e6bd20a254a11953e2b4162ad40a7c25a7552491aa7194f49e91d8cced0239a562e12e4faed7a53c499631913e4bab58ea58fc245a92512b50ad58e23d1f43c47a1e4963f054a830a84b57c87cad5563dd0124c256933dd0b92a0231c37ace3e7311fa79011664084b4ac7e2e9710f92a3e7c91f8b88f9bd66bb46843aec30830cad174991721d769525621d76f909dc948c93149cadee2768f27495a4e3ec752ae441c80a0f6f3f92b4051e1174cedf1917b014f8568a58ca9c14f299584988137a9e2e950a758acc2951e2971706713e56b549b1c34a1244a32446962c48ca94c29f0809bd4645c610cb094faf63eeb))
(br 128
(k 9 12 0x1eebd08f5ec2463895a7c8fa5688b1c838ab8faf4c2eb0952c60622cbb2ac8f5e829e6b94a54a7ac411d3aca43faf52a8f958752748f1761fd5647af426a7547b1e3ec32224863a3ad62484a792995b0e062d42c56b0926a51656eb4f91f4ac67cdc9d11995a3c8488f47dd628b2b61ca419eeb9b91e21c95b0ceb94a644852b75ac52aa708f2acf215679ac8acaf63212e8d2de520ea9296b1f4c8b10975591e9110b48d1e2ee1e872167b9234dd3e2962768d2f6b2951592de76b18f9ce1213e47c7447c1c9b883a6437ad55d9fc2c58892c851a4ed295e88d17a46962739a8752d6231f75acc52d1d9288d9a88391e8d242995a853d0ebb08783aac8f132a73684ad865ac444788f5aa658e0879dc8723c6f5aa642eca5c0c4adef1d92888a3a8fd7437c856a47d0325c43aee6a8d5992b1ac81a3c5ac7c1fd762ec8f9cd86a110747e2e8185dbdc5dd2e571d2061ad2e41c8b8cf3cd871f5dcd44b8d65dacc106a11ae5683839a972b25683c0d1e11e5bd74bb8f88f8de891acbb5982e86f39a0c95a06b727e8b8bb52e571f8ea652ab9)
(k 8 13 0x30c61ca4252bb619d652c8fac49584c5c8e88db3cab23a58c642d6632961c0c45519528a7ac6bb8486b42c85a8c85a2c41512ab2124252e45aedfe7588b2ac831dccf2ed86bd14e8f89723e16234995d88fd2c47e96bb8482550ebb242569770b7f897c74ad21647e5673162859258fd2dd6b3095cf4fa2b485c752b8f88ec84eb12e25e430b10b98861a5e532b4a8ab2744165675a9c9884ca763b0b598b512aa109795a74294b5416562d556a7156cf7c855a94f914e498a123e362d5572908f8e93155b3e061f49a94a82c7c09d2869f352964213598a950f03135415254394a24a52c8542f908292e8746acc3f90e4f49d3e88d20621e56a59887714f49986838f83fa34a526542252879fe8759a5576b9)))))
(br 107
(k 9 15 0x4651706b32d724a942993cc4e97227337206b92329d9ea9c255fe4849509d9792a1070790a64378ff175caec21e7a5088745e4a8c87f12f9e9428c84acb47d929d44cd1a32ca33ea1c539263f94665c5e6e2843e8874869f2510e9dc65fe2b28ea541d65a289f43da843e9334ed1728c4cd468726649d2311733b0bce02276a5c844a8b7458b74fccc5291348ec245d2327e96a3929940fef350894cce4b2b1464bd0e948a314f52cbe7651c20ca7a793e53d3d77ccc4fa8de7194ec544e8bb27a8aa9c8f2528a88aa8e40d273ae7aa50eb949769132a763211384ca445cc341e3a9d13d4e90994c952a41d1343c9511341e3a2dd1a8f1467989903bd6d3f2575a2e53e1e0ca3bce6262ee0e9d8085990b1d4b48e90796c04bb096a1ebb9ea942ce0245d09495768d20e41c75c6481c96524b5191dd078081dd4675c9c29d171be5e83c3c3ae4f5d22e83cb67a9d5cc145293d4a87fc9447c4d3d11f2b50883a551d454ac9058e895455433d2668e8a59ea0a8ac645b9d60d3218a8254d6b730e67254e9073fc95c543993b3d1663e89f65c64274de0e67fa549d2456614c51dfecb4fc95621625ba548a90992a848ea2a3bc8ec1ca19e8a5475154163241d2f17c6f3be4a9d04ac760e0e32d45632242a1087a7a0e9592bfd761fcb32dc3fa7c3fa462a4b3254de495052556f291074a83ba0e958e8f38a91355cb73cc87c1e0a06f81895919ec619770706f4aade4a9d09d1fd2a21e9d8293335a3c8c835c8e0e24299a563a4e62a1768aac45da772192bfe02bd)
(br 101
(k 9 15 0x8f89887a3dd70110f1acf721ebb59ae44f453c4d0e11f1914f25759194ad0711a92bdcbb5ca545d9ee388bb0a7aacccf723e324b4f75c8a2a54899ac5dae44adee8f9e9254645084fa86733d11b3fd2a5c93d50aec2848f9e850cdd1731e4a23e5631c4158e95a3e32f78e847cf45398ea13bc5088f46cff9684f98ea1469391fe77847ced8f4729e77cacfb2509f5090f4788f3fe5b198aa948a883c75422c2f75c81ee44cff8a9d4fa22a7d2e51a2c65b470a3ac4899ff153ece48a88a9f4b946a5b2b0ab4a54e0fe53d1e759ff3711e1ddfeb37bc764a09dbfe2a7d11e22aff3e8b30857bc95728d10e2c5223e90f75887c1483a1c82aaca35ccb4558ab14e6fa791320a7bcad1e28c3fc4dff1d80ad43fe4a9e82acfb13959150e73d1157fc641fcfa849390573ed1dff255883ec545091f3d1ff190fe559661bca54783b8508fa634787759d1dff257b88da948da0e5091b2864b0920e25a8724297a2e3210e9513ea192bfd7631c47bdc7ba0a5644e58e479f62b1321e63bac8a9070d74f06ba79f65a2433b92bfe02bd)
(br 119
(k 9 13 0xab5cb3c4a94207550a744ea9e660fa4ea8461a269567c944a9fe1f48d11e9d93883b0cb322283ae65b011011fe61cb52a5083ac95011425594f4f1872b3e895284465027d09f2ee4a8087d8cbfc0faf34a90116b2b147194788723c99a568cbcca4a32a350b0d3a13b19025c4e5646cf38c9f446a5a8c87f29c6b2ecf323e7a9514e2ed1aa152c54036aace33d52852c642c91f014e919405661acb31861773d849cc42453976a59ea0425ac367896b0e028f11e48879a0e6b21e95a3d869d4a86794e5d8d65997443d275da941672f5da56808cf2ee0f2d0ab35966679272cd768d10f4790f20295c852d0a393a1f3d4c86b23e662ee0e9d5cc147f89f25d624e8b14f50127a95c54fe44cc32528d92d9e22a80a3c4ea5c44d9e4662a3fe02a33590930c8da9427e4aff5d88a89192ac47faec929157fc056633c51c047f92f84aec5d847b0c30ca547c4e562947d26679a26c38cc5542bd)
(k 9 14 0xab3ec4c0cf799f4a123e56c33ac44dd6226516568f8e92b3ad130c33ae56899ac898c33ac7bc76568f4ec144acab494fa495d64ec9d89d95a843de568f2ac4996e559f489882a3e56eb8ead47f88489151dfebd5894e424ff5d92d2f423e5623e4b052323de56839274dc8b8f792cad3f1d1155e90f8284748728e7d47cac47c1d6b1311e24a9f08f11e9d92c149592b88ad64e16a82a7482a3e262d61eeb24a28e9bc751520e3dc6b9ba76a3c957a26f1d242247257ba267741d6aff80acc8caaa5091e13b3ccab81cf54e5d9191194c9568f0ea1ad56a17b8ab12abb8392b29c3a91acf0753b83a8c68f95a743b855946771467f0c60c23ad85568f7b847aad4e1aca713a8f67c7423e3a23ca32cd3a5384863a8da4cab67c1c53841eda753e8b34ad074e835aac3588f7ba0eb34683fc4c55c1c49956a71138182acd74f4adee8f11e4dd477face3a11f2b256b318655c1e5b015a8b30f34e9793ccd623af743d1e59cac23d6a4bd0f9e846a3e021568d67897a0c3f9ac93a1eb327a4052b40d0fa796a8f4ec4c2ee5a4852d10fa2aed3a2564f61eab0cf96a3a28a96cad0f24b1d4ec6d1e274a721ebb59c1e0ab9)))))
(br 101
(br 128
(k 8 14 0x4943ac4798f13829172c61a851627b90f41eaa48c4c54f5cc1c9dbfe4a0eb86cad0716e1624eceb51ae68f0f10e5196253d07495732316b4c923a788748e4aff42cb48ea0a2e45c98e913fe4b211ee8687bc747bae443d62d71ae4ca9eff968f743d1312d48512b921eeb82aa483a2e90905878c721c7d2730d898a3484378fe53d1ef78e886c3dd64e51d4942967f9184dc36772d7fad4b088715463a1a692dea793353d8e869f41f43ea3e8e1f4358faab23e9f61899234cc9f43dd61530d11799aadae273131259cc8c5aa9e28ca7a8e7d92cedff15)
(br 88
(k 9 15 0x4ae1ab51ef2521e8a8fe46d764950d7bcec559462acfe1fcef438c746d3f331363bc86c3cee43525638b943487a268aa1b3b20f5309b9d92cfe22f0d24ac74f851ae477a6c48916c711559936d70b9518b521b154d9fc9ea2a24ac799a7eb25d113638b935dde0fb133acd724ab916a35e4a631725a8455371335cb99292cfe03f9f626c723292c6d3f4708b6386b9722d51b86c3cef3b85ca8cbb0b9519092d5364b3f88aa1289a1a2e509839fc6b90d5dcbc7ea2aef43892a130d22675b1d3f2322e87a320b392c2439cc424a9924576425254db5e520fa75d5439cc6361f5090fa44cc5196388ac4cd709f244d7b7848b5d767bc5c519d628a9dc3d2f3bd314dad42d5364f89b214ca27a852d52b098686ba1e99212434a3c95229b21e48896d1c86a3251e624267b0f42a8d726f23627b2346e0e26632253072ba9dc65fa09519677290d723252b58687d247491423ec4c27cfa48ddf3d2130d133198a83ec541f62b550ce96896a1e468daec3be764c4910671ad0ea11f64656e373913b9089d9f62ad7098a6cd7242599f4b99daa607d9091559cecde0fb1544d1b4fd1e4aff)
(k 9 16 0x4847113695890bfe7a954346b9fe869de43c9ba7cd7898ff1ff099e8d71ae792b2879592351c86a7a51e4aff1fe43e1a3fe4a77a8d36a10d7296321ae87a3c87aacff9e8559ff3d1365594a4f9ff25308758ab6bd648c8ff1ac54a3e7aa538827d8eeb44c8c84fd1e4aff0ab3fe7ad79088f27d2f43d193bc9793e4bd8eeb0e65591ed712577c248c9554e54792bfc31c8f998ff0f245c3cae3592513e6b9f5093fc4d42891722e49c8a92d6c2a18e82dcb326ca544bac9cc4cb91e72107f3fc8f8985591f133fcd69108f7988f529334ad135ba8e4e444cc7477fa864a43c5496650d3c50837a3c999ad231d24a8ac4c454a9a3bfe323f4a0a143088b504e2a91fe424b58e88f1fe561fde64ec478ff2b87a84215393a87ed25393092b2572f4b8ff464d69186bdc4652221f19389422629b24a4149598943091094c922548fd45542d79487147426e3a84a8443cc6361167125e4a91743ea243dee910fd2d54a3bcb727c919fe12a186890c6484cf5252129292121d6b3120e8ca4a425212a29ecb662991218c8a29c66286aa42125aa5662266321ef2d25a959292f52cf786a44455324c50d5a83fc353d8492346d2192a85febb)))
(br 107
(k 9 15 0xfd12d8391720707435fa951724668e1732b465fa8381be1a91296959fa75932b95bc144e482c0c5bd2dfb25095465e62e448a929583850cf497c663a20e8ea5483ae5197e890c4c2551655891359870792ccc799334847b21e44e668b3ac51e4286ce422e3225f1786bf41de52a74ab9e89ea74ab8c92b1173fc8d2f86bcd122c2a3a724e8899d695c94feb71564953af305b91f2b3f8951551d4ebf5431522a1338aa749935927122a3c4e0a2149d2069112254d33255051ad3ab706f2dcff90a664a1ad05246a58565474ed2e4a2ac9d82c84a389b918ab9991d2acb9156ffa5cb60e274b91362e5254553a559ac2ac9d1ae4f0513a4892527a52d4792a76421565653a898aa55e70109d109484d6b982839abcb31231bd5e245666b212206ff48a6e4a25c4bb0cb31fe8692115e599872d4e9ac4e95224aff4ca6c7faae0e1571522a22a9b09d9ea2a99a7e2e4344f9372513b15ac974495153f8b94b892ae55f470b95793622a84c353f2379ac482882c653a15596c65fe425210ca1bd069d0b196a1240642ff929312848aa0b0143445656274a120a998c8a92461b2f13248490a12914a9211ff0950c956e21b0f095494910e2b116e91c053a16e9110f3890a89558a92461a13261c8d337fcb45664a4cd562551d4165248c4accd257fc842ac5265a9ebfd2a8682152ab112d4aa447fa864b0983821e328684a4df194362e7129e45d2b3992986a547f890852cbce3538c853c7398bfd2a991fe4a60e2aaff12f7f92b55c3e620a5a9cbc7fc8495a2f058c92b45d2f86a242764a45c98a4aff9089d0837f93a5d256734aa85fabb)
(br 119
(br 128
(k 6 9 0x2469b122296a30d68f5a8a3c9c51c8c51bfe5a11f5911e52d4727246ff8ac949c8619734711d4e895215732307f1ae96ff96c1c2563a8290513248d0d48a565a1599588f93b0c50c762af3)
(k 9 13 0x30cb906b5cccc30e5a48e2e24e6b46435ae6669122e494a5bf5860c24b91921d86fd1872599a845647e9e6a54483fa9532113929fa43486a7e36434ab11b436129b79a268210e899469b0a32568f61861a3c5d0fea34da7430cb59291b2332f4c92f7e89d1372f79a25431509192a321c6622461a21248a62891fa8d9c4d622479c360a3fc7fcbc2249197bf50759830bf48a96a7e90d84d0441cf3848b514a7f985fb3114a11b4fcc5fe991451ff2d24a2ce6309839254c50d799334a48b98719435317ea452a1e64cc944260e455e64cc4554a7fd2dfa950f63f5152e8a54c88aa9438932ff3fcbd42bb047533153f536618fd5c90912afd2d4968b384846d0a9b7e96a8918e51aa4849fa3cd52b9988a31fb19226518c782cc48391392a32b312546e8a41c83a372596919237317ea540954dc1e5a3ce0a22e9522f057eae52251c28b092ec34639139c85d4e88f28d1b5a8a30c7309765d84c9489a1211e51c9495bcd8646cf30f32e88f1fe72a34dc5542cf10917226d4631cb9849be5e2e60e212b9799073cd1b1869ea53391452d5464a479cf50b0986855a8cf31335a9424dc6c2cca19c8b326e8e2657626c4a9435951de709928ff1ff090fa3fd372f10d21b2f1459190d899237fc9536a30ffaa9422850d1f47fa12994dc6c579864ac868fb4542536f38a87faec1acbba29c448c64414c244cc427461245461246138c34849157facc61a12555fe30c918c9154a61a98a5451e12115308ce9b7f88321d86a109728e858c84ad2e48d473398833a2f2b28b0f94ae5fab1))
(k 9 15 0x33cf72444dd137b99e1bd090de196133909627cfa489372558a8c3aca12453a43c84a8489a56917badc488a52862a42451a469ba5eff58898c3d2352c7fac45889110ab14392e57cbd766790f3fc9ba56eb7bbf43fd3241475a2715a0885475054562e22a8e9fe9921a7fa84895a8ff09942bac82a456e40c2653e6791f27474818a31ad1d91abc2156e5784eade4eeb28ea9915215539b92d27a3de6f159188aa3ca39dbfe4b011423fc8f0d6af4891321ea3c241232394a8eff58896a3c89c3c25a90c753aaf3fe024244250f0f212184994eabc4b53d4050eff5d903256a582853b4b4dc741ec6f4eabc28f3728f25a5c2451d2287a7290a131367c1c43c5bcadfa24aa321e95bf4f35882a28595c6cfd26e2a656f3678244b795c9494a5e8788528aa8c5e56fd10a54a6e10a9b091a2aa2970378fa91a2aa28f95bcdee2a48ba6627b054ca7433e1f0921e23d49555224cc42932cf8ea1b1b0b328546479068e8992dc8f95933146b10bacf16ef74888310695a741dd4f999ee67a464210620c91518af2cd0ab11322851ecf84c96262a42660b211033fd1e48d034d90d20a428c34ea3c428a7a3d3ab7959233fc37a742fa15663ad030f33fe6e81a6c33caf7996f2b1fe3fd3ab390c960240ca0c3c81a1e9b4ac50c6d2104b95f2b4184ae5b412451e3f5433303fcae5a1fe4284891c3ca29457ecae52106af28c972ae6620ca325cb31463f52e4b1257ea5a819094ba6e8eb112a51d3352e0a40e4a06f30eea5d20a9914f3fcc253e072509b2dc4dd1d239885fa79fe8596c043d8854791b20c3ea1a7b578a3c0c429234b12d42cad664b4849252665a7ed2c4889182aa47ea12236a5cc65a854db3e0eb9))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [105] [102, 106, 104, 100] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4) h3 h15
