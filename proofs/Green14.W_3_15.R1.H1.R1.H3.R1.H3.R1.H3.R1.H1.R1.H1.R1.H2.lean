import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H1.R1.H2`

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

def rootR115 : Nat := 0x2000000000000000000000000180040000000000000000000000000
def rootB115 : Nat := 0x7f100000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([102, 116] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 93
(br 119
(br 94
(br 80
(k 8 11 0xee44c6ca09da46e6b09044d1e4e29484b3c898fc344354a13a1ee36edaa8793049da28ed2266b190fe30cfb4087899d09107408c33eccb652687f0ff83a0c4251b83a54c206199dfe4ce36a5448678f6954ec7443dda3390b848ed2263643d090fe63a24338f69d1fe81a1eed9f886a171b0814ec259e1131b112ff1121bd069d60c943258230ca37fa1a28c3ecfc41946c187844c950d112c18189aa8aed30d338383ed143e94f354961729)
(k 9 15 0x61c9e1a30cfb2d3338e8a5216cf92885cfc85b3c64c1e52474519373504eccd0bb4c961221683c74b4a5a05b949370361c344355e3b6c664bf49c8a59ea3a26c8fa565b09b0a0421b2d87843de70d31e1229c9f1e69b8d90b1fa84b1c8fa168dc341e6af4b61e58e1242c4ac3d0db4a052e21684a0481a130d2c664839a9c519bc7738933136a3adc6d4a18f0943446e1a29c9b81b24a289b87a0623689869c48690d47529213194ad2a4748dc35294d8a2c6529434fb0b9f826d8e94c3c0952265af387c342154e1c5361c4769852a435131b7cd048781faa526c85a8e13534090b32440d4e799487d1cc5a9e45aa243ba043b4e64ccb544865936a34089f0e6a73cc2c1dd2a1da652d4519bd361e4b50f273539c42d5361f67353b2636266890894a96a9910f425024c909264714aa8c0e2a38da1e1358dd8e122d48981a6d8f3114a24a84a0d3a10b40a8c7fa7c20e4a4f487cb441c96129d658971fe10d031ce36852367e8ff1fb1b9a91b3fe4a890a5267458c8893251992a754e24f1904b8e71b988ff8cbf47e91b84cd48d89d8c89d3fe132d21228e16a29658d9197f92d19571207594ec941f666216af28e4a618839f47ed0d4f294ab04266a51e52e25c99a953a4c5322129d26596106a50ea4e8fac914a9907d2170930cea30d093291b42c9d52a053607740c744cd2b8ea337921aa29339a88cb047909ba0a631b5392d21735849d48592d4d58242d9e4b535839844ce3a09784cce5a9d0cf4c919539354ae660f660c3c51c2e9e2674f83ca52af1))
(br 76
(br 138
(k 7 12 0x4344e931584a140a1b2f25698c2c14e33d371b31e6290895a6c486c29d19628d7e4c5214db1e8e263532631b85bb45a479409494b52290be41ce665192f4ce4251d49489311091e5033d136409223ca5a50d2636109b0c9c99bec7d91ba4a453125699c8490a858f1d0f21e43cc2e621b4790573c9149fc2d4224e7946c1e6964667f0b0a7398cf28e9e3ce4e9d48842cd3a7a8499d564329)
(br 142
(k 9 17 0x3e5212b484899a36a1cf61e4c4cf8591b86bc4b091b1370f9890f1ff331371bc09414c5813f486c652d308b929c49afc96a369b4889dc34818493342c29ae499a364fe8683a9c409febf1f695a168da6e4223699c2c42cdb3f15a97216cf78d54b0a821730f9885cbe44da067a8690d09b2d26290b2494a86ca28c90897319021b4811fa632fae434d3ea725a9fa363246a9b09d63a0c46e1683884c3521b292194a86aa851fe87a125a436cf5e214e449370f2370b9891b4c48da1a63a84f167c94909217f843682908ec509ce3678893112509cc859551f741999219ebfc9390b4f6430d27442d1b67bc51642d1b1964497f3324299a36fb10d41a3e224bf4ec9c1e63646e1e14699d861222441946433d40a945a53b50caacfc50e3641e5a294f993d85021fe63cfc7ecacaca5307508fd18e5cc3c4b4a23c9931b988ff42c7b21e8dcc449ceaa50fb5a4858b66123e418b709408512b65b3258e89a081ff2b41e8e2e4c7a1899a7eff31e9f852569f9074ae8e0f6b931cb7a7d94a391b3fc7fcae664ad3f858cf41e53559088792b1271926e1731294b296e7f8334990bb48a1c2c84ccd1b51a248da1a32616cf78a542b6932821e52db0cad339389720e9131e36237412366397331878c722cd3262a0c6dfa43c4ea370b25a4e92b9f9494f636ff155a198669c1e42c5)
(k 9 16 0x1318d9e2fd21243d3a42e372525e8c8819ea4b0d10f4ec46ecb0b16a52bfe42485192430f0a5a672f9092178c1cff9681a68dd965e236cf9dc85fa49c978bf93d2478cf478cb427f0b3ce8e97852b3e77218681ed039dd9444cc45a5429889d3fe4278a9446dfa3ce1a46e16cf92b243a94a7f840a24a487540a5c46d02a5848a590890c0d0f0ea0c7878718fa5521448909d4b54bc265a3fcc743c84c851902ec26b62253d316631b7e878c3d1b42d3f038a17814863640d1b2369fc85fe46de2a592887cb44292a1bd6b1b11fb28894f56a2c71b3aa5c46c45a37219ea942c7217993b3ce3e1633ac86173f86d04878b9266958ea4654a62bfe4216a38c6c9598e8dc6422c99abdfe4ed418dc85fa51c51d728dc1c3cd8e31e76a985a8eab931d1ba0c3c5063625444ad642ff9680c2f34ee5a8dd061af9107909e241e5a41c8dbe5fa4fd2d27f21868f94352d20ef11331374f83c86aa0f92061f3d2070d20e43d219e853e0ec97ea1b6525a49e1a33ca7c1e43554290f14f90c1c67a62fd0f2a094241d3f90c352a43c96c84fd6288790f78b248791b43e1731216cf92ca4093a36a5aaa44a18c88cbfc7fa36a533e4a3f49fa067e9f31b1f30f18b079483f58f190c793c250b25e9d82d67ab2cbc1cd4e3f4c70ce37ad5373b389076491985c6e624952910b98a869f84d984cf9d93b9ec6c3d92e678c57cb1c4942d58b3d9f9f2143492335d1478c96b3d52bfe42ed)))
(br 100
(br 121
(k 7 10 0x9596c3ca2a7a4f56a4c60647d311722bd373d16a15e4dcfdf74585a0f2107b252892961e142cf26290a96172523e4a883ca60612b4109ba0c7d294961e19f251361c52eb504bad5364a943418d8a525ea0d8c5793667cee430d)
(br 103
(k 6 10 0xa2d4d371b0a5081215722148b52a6e36fd050c96370d26626a4dc6ddb071572464a9994f0cefb50c4ecce4222c52ccde30b)
(br 148
(k 8 13 0x4cc8c85094e898dbf48da6644844cccd33dc3c1eda70d23650d33858898191d21a750ff42d2f45103252e90b40cce40ca718681a556e10249c77489e25ca744e8a7bc52aa71337f93385a1e0bb452bb25286b0cd606a13dcfc5391b12aa78585d22444a9e073108b49481a16bf4e90f106a1a6a92c2d030c37f9554953581a1651525879ed421254893a45112550ff43d0ba2903aa90342e6a4f485d153a21681cd5127505385a1e81a554ec12424b5554d6662544353db2891aa8910734492ac19a9d54e14f1b15550ccc9aaab037684d4ea912569b10d2872153a54485333da858707)
(br 157
(k 9 13 0x60c9436982ed07714e894f496a5112205364aadc14d8243d0346d4e236f941d6a9f09f26c9d7c8a16093d2429d52863c9478a94b50b55394b33449bc8c93326b0344876a7469a8481a9cf63c51b43c31d1276c0e6240d0d3fd1f1128c97f332633d52841c2cfd266ff09f274ed5f89d53c0d8246c96ad496ccc2849d254f646d02ed838fcb290b41e6a20d034f51640c39a3e9ec6c39c854e0de9b1f246e0e9f21a90a956a0b54492aa707b8ca0ea1121b291d1e33544a7aa599848a9c40a0e9b26290a548ea3230642a17694487a1a2062de1a8910f99903769ee7e11bb29db039888cbfc998a12429d76c0c4ac3d824343b52b0f0952254e3b5371b7c88da9c276333313a8dbb60e6308b25b33242ed4e878a1ab508b1dcdea506f8dbe45a9db074d8fd1fe398c14ec649aa7aa29357c89186889245fb1b12a4cd225150d1833d3997227ac127af94ec854e75)
(k 9 13 0x7cc3c224f99aa5a98c6c4d5e2639333b6367fc84768a1638a57fc643fe5634c938d90f1863dbfe662672146df71d1fe1f2fda091b237079a822636ff11b5ad048da0f359e82849d638671edff1943481a670f2665392161c1e8e09fcadff1941c638f9a9c3c3f5079a9537f89121498a42957cc6dda0b79587b99bfc8cc0c619db07136a98f94753a63895475e30f1fa7f9f23fc5cabe6625c4fa5460a0ea129c839f29b76c6ebe6313d40c834ce422aa76c843feab194365e48429e3255642f9a385390b4dc85192168dc36824648c939263338dbe47ea364f6428ca1b41060c0c9ec1e4227633470918c89990660a748394320e7e13b3d60a9c83a6e430b026e7e60c2c5cc1e4286a32095224e62e6c62167318d22a720e3b46a9b8dcd6e226296c3c4d5f27ec6c24cd387a0e41c99a960629dff2113629dfe4f5454ec66be75)))))
(br 82
(br 103
(k 8 14 0x2321c636fd13a102c397c543893a7893d236286672540c24284f197871284f19dc348692b103338a93d849334251b92c2c2562a186998677dc550940841e427ea3333494489fa8ca42fb10a4095a4d91250c263611b84a0461a12a186899a250d12b4cd87072670911999a130b78cd448a4220e8492f7dc853a4244493b42d43218687da12711167da444cd167d92184a86362871b4350926684c2de31d22a7ea124560e465614c5210733891990a6c84a8636ed)
(br 121
(k 7 10 0x2fd222fc95608b5126fb38c546196a7dc848ea4a3ec9b2fc7db2e4225426ce7591f6bf8aa044cc4ce7af98a87da4484a063a2b281928425333ee3a6590a7443e66204a19283c943357d88ecfd0f27b211422b4bf28473aacce121c4a14856b1b04be2ac349451e6b094091d0b58acd5254891d4951f25e27ec39ac55424f6430d)
(br 157
(k 9 16 0x81a9c90ad5091fe18b317ea1a5051d84c7c62acaa2909465079a9098e90313b0941d7f3309d196424c4e25a4a0c842633343d21afc250229c8da2c84a75833d20e1226091412b314d9c433a87218d909464368e2348833397f217f88ea329130432c853a11b83c74b4a067fc8433a865fc2502ed0e246d222666f40878c7c4ad1f9aa6226685a064b5312246d0d3c4e24cc41c250277b29414841de830d11b8590d42eb3252668687128441a67217f8a1408531bcb578cd512485352065056985c958a48485a07254e837c847926221a77a09c4c1081a4e8da1e90d045fcccde2435f84a067a484284918c8951428390bfc1e52a4c519488794dc6c8ca4a90a7442e4a27a8390a05da2d07130460d04f14193d0e30d5a9093f5211db0320684b4cce1418da42a723613a6590bb448912b50b5b194193a4309a190d10ba090d5aa671b1418cc0c5abc48688385a6681c857e7523646e6207776cc446d033d1338dcd612514a0cf451636788f1998f184cd422c91399feed8c90742c2df0b98c6c8496985bc63a1225aa4e7ed84f127a9aa3b091a69fd061a5150d16985a1b1d13147d198d9032670b789197fcd42045aa248b988224e64191763b4cf44644dcf49f9de364ad3d7fbb64251)
(k 9 16 0x8ad4c988fd16a205f715267099a9614c63a474fd0e24487776c268223f35474a2a3a12677a0bb6431b2822250740d099a9092670f8ebc48f844cd63246c419168d9692986b51cce3a2563ed3d99a2c33a8c1db3f95844cf49ecfe66831164cd06c32369390bfc84a329885ad164245448c64a2c865e45499c649ea8aaa96b212328a95590cbdf221a4a89d40d85310b0bb4a4c24ca23651077254e309aac8499a1651bc63a48442e3af10e28596312a26d0244db6431b0e24fe430da09192374123af1262a0a1221299c7484a07197f91952428c937da12555da5acc41fac1137093bd0636233351093bc75e27122a8c87da063a465f29d11d232ed4e881cd51d789354cced8d88da66a3126fb0c52fd0222d133d7fc86be1338ea6a91236c126af122a8e83f6832784884c9e1a08984c9c95a671d465fe267090ed4263a654643f67a1bc9721667411533bad6367122a8c9f24ad338ea746196a5153d7683fddb2b46c9ed0c27eff426ab338e90316a839e33327e20f55466671b9a90934cf93047dcfc4fcf999a7b1ba0c86e275))))
(br 118
(k 9 16 0x475194848ca431b0a326e373112fa998e2849b8dc5423a84a32a1ad82e448ad636fd40d099892b46c93a568dcd52f8a895a66a189b8da443fcb94a88548945f2630770ee952e54618e246369b2e56a1390df3385a5f1525a8cbe53a7517250a622749123690a06a18a88121e20636b90ee4da44a28918aa75f329040d09a0a42ff103263090eb1538b1d2a12a3ed198a9f3213053a09d95c54639194ed1c9fc74ff20e7c903639fe455213fca35f2624c52a25698c55192871db88ff18a4dd16427526229d822760f3b04ecae1e2760e22a83a54a71152ea6e072948adc9588aa558e0a34a9431d455020ff53a4412d8cbe5077fa5440921305077fa84c642422b2b63a6ca73a840d074d94e911fa7f91581a0e951038a90383895c5642a194b0ca1927819071f29d2e460bfe56284913044893550c1c3c8a0a6363484ca212795c93b5f8d869c9c93a428ac0c609534093a5c919183217fcac489824d448c549ab048a4753a26aa0be4c190c6c8392146e6254e2b0b3aa7c2fc8da6d3a1224fcad2a0b94d8a1a5432ae53f1b7e819d431515324d3624d431b7d89d2845c9431b8482c6c35093b2b115508418f7154eccc9a89f28d2a4d9354cca350c6e0ecf)
(br 124
(k 8 14 0x475157dc9c7f9f65acad1b0ff299462ca44a3a8ad5e37330c7999f6435154856a22afb1f65acac9cc6c3c90a4558e2b48ca74df33b89d48d91b458950534aabc48ab42b65a8ca7667290ad11b5693a274c33328290ad61e15b332668dbec31d1b48ad62af31158d84e96b2b16aa0c6cc61fe4e8ff5acac5aa831b3a85391b5ad0c2761e86a36d39d90d22c90ad5e69f232878c78a83fd6b2b12b8abeca29154e8ad639fe48463c54639ff1db8cccc6122568c116c7fa3b214a92d4ecce520c75152999c542549d9996b0f79adc257154084cd2b217f895c54c7099a5642ff22a1231563a1a12b2b0918eccdff71318408ff60ab47fa9cea12222aad22a9560de44898a4ad2b219492112a4dc548fc35e6c3095c553a08b968958aa74274812462aad9988a9224a582ad6189d08340926133b0a368156c55f6cf)
(br 142
(k 9 13 0x9544944849f628512633cc798a1458a18489d46df715092bc5214e883b14519f715488fb266ff0b8a2666f128699a17291099fa0f3b4a891224ad1099fa2a83a55e6b71fe0f144a561213b4f636a7424f383879a751b8aa7c458de8383692b59858a127612495094f892c6c9993d8dc244e8a18dbed26cf1e21f630d0467bc52a4e83ba4c849fe78adc3cd2a455263ec379093ed2755212f167a74e2084d6cb685d047fa1a710ca424fb96a8262c8426685adc9333d2af14482429384b3d723cc49c2c4e99e5bccca19a65ba9c4e9155b89d67bec4acfb4d94ec3489d4308f30af79bec50a2d2e10b309f6a3988a7c2c8dc240ad57d14a7c9de657e36fb8a87ecad3b27a518a39488350d099dc2c1dc894e885a133f4555a12e425129551ccc5bd260be7fcccc6fb12545492a2a9d4d89d629091f715568974abcd6e2124261675107399a73b0c587a1645a4a45612f34f87fcac98a2afb50c225fe12a50bfe56147637d844c2507a198c0a2955191541d5a7510795ca4226128a890d15294bd4383bcd8681)
(k 9 13 0x25d312667dc543f5318d93346e1242428bee2b5f12e3ed0998a2a75109ada622b484a9e7da862af32068aa1242c7ea1a81a1741217093a9212168190360c9490c26762430b41c8fc3485c251579a7c50a3e286428a90d143210f250c56e2454608dea33a886ab437a8c9b0a331e2aa179b0c4861242d25173094f84dc2d07112c121683a55464347dc55095682668b90c2c8dc350921629f079990761a12256a799d1b7dc5542cf099c2e6224448cce2a22a9114e29d2ac11334b48b488a760c840daf1568a2a2a794a853cfc53a2d22255830b10714f3ec552229c4666628cf3a7a55829d5b88c90a5692ac10918a8ff40d825b0a783896c1d154487fa9d8321618a7a670f29f0d21731216284a39295349c968a6a399c54868f3878f38a9213c5158582dc3d0d1e660c849fc2e8241d0f42c51c566616c8ac2c60a2a9d92adc838f1858509154ec1c9a8a18ac2e661430b92b3c49e1a4ad27142458a881c54b61824ac41c1d5e9526c2160e49c83a566728e2aa190b0d0329))))))))
(br 94
(br 101
(br 96
(k 7 10 0x630be8fa948d9bc48de29484b90f1f12a44a7e36fd0a38d91f27e4e54d358c88fc6dfa3fc24538a70817ea5c878f890a5278d9d2b3f92146cf14fc2c25c3b8c69f28e361f2a39492b7892b424a74ec3c5287f50863538a714e8489f3e63263a984b50e9d0fea10c6a70638d91f3b4d69f9189d8ca7a9fc3ea1d46ff)
(k 9 14 0x46c50b1c20e4e46636ff1fe29e36fd1424f96e4da570f28646cff1fe4fc9c9b136fda991b236a12066b0921e43d8e16e9986a360fda0c343f937094090f1e70d1da5a93349d1b9ac24fd5091f1fb1b1e699a570f788fb0f39783b9fc9f93c250d0f14fc2ca1a6649c9b79c3ed297216869191fe8dbf47fa830d3890b23e879ff1d09922def0d045ce4ca49d254aed243e82fd133586d22dc9ba0c250211f27e17450de4fc6c41bfc49ea23ce7b0d5090910238a744bde70d0898493b45845cec9dd4ede11238ced2b33bfe42a50a528e366a98e2948905aa263e4fc6dfa46d2723679cbca0c7e1259c7ea4e2947999d3c78a563f44c92e2fbc6a71f27e1646c254f2f10898d9473cbd463bce1f3112f9089b242f527aa889f4bc26e971fa0bc61a13b210864dbc47f47c8d9e29f8590d14e63865494ed50a7c4088178850b1cf18cd3c3ecb5b185abc4c724b0da8c7dfa2fe9f1aa4cde22858e354f1262c74fd3c9aa3213735a8831d37654d5db2f0fda9840a6d1986c7e1209d7a9fb414241bc869e2634da167ed9c26c793c4a18694f426429f090d3d6e939fa4db1c2653a42de27ecae1e21a95a649ea56890a329dfa711464a8875293a53cfb0a77d96b3d4484320c586de3b6ae6b13d8cc6d332113a464f54f532f10671bd162127f1126726a7d31946274c741a842253a22c7f508871fa8b528769f73d1fb4f51a05ff230f58d8798790d09fb1c6c8789f3d637312884b51b4d9295ba630f236fd3084a5364ac3c45a5aff1da4dc6c6388b19d2d7f85396afd0de9b8da264243c87b1c25b0f14af7a0c3429cf78c88b19d2d90bfc3b887099c650a6f518851e4379fe5153c6ce2f9))
(br 83
(br 129
(k 8 11 0x27f2514a51d130d12392a1b1913f8d9234fe1a43d3a46c90addff3d1e23c61a26c9a9f6422ad0d21afd42c4493a9b928accf47893a7b27e4e982a38cd3c26b1b4941b63627547199f89b2765efb0f199a4251ced9892128f19a28f12dc2967691c667a594869fb592b29dd55450752d56f3d9484cc9f559e31910e4f95f1b27f2928ea7c866b0718283889579299f88c9219ea94a3a368927a90a53078689ac6457c844bd3f4d8b583ca5e2146a2ca4aaa8b2127e20d83254e84290f3d0a54e90b191358c83fcd64294c1d5743)
(br 141
(k 9 15 0x838ff41d82950ee1fe8b2547d7a8951f60ea120e3fcfb41e663fd6a3ed0790a24449e27a8f5225fe08521d473f2668b839c41f4de43d2106f1ce42510c637ad5120ee31944449bce223f0d3ed0764a6c41e6648d3e30e7e3fd1f21b5b187079e87cccd073b90943c87bfcae8f54d4d590a66434ffa2c7cb88ffa284b9824498e1f5ba98a386d9f9cc1b67f2316f39ccc1b4c64bcb0cfca9a476f39c85f621e4363f5321a3e63e4360e0a136982214a27310f237dcfd471900a23713ea71f3991f51c2c524a3cd63e1124f0e244abcff458a10c3234fbf49a929183357e8f98787cc7c86a8a22642af10e425256088926e4646486a429b7cc3ea63f49b10a4d94c258614d85a984c14398c305ee7c8c1285fa734f907242fb090cd6622469abee8a304f13eeb3190a521323909120c2f93ed929b11d83890cd5f64cced7c9c42985293c90a32ed39c2e7f43)
(k 9 16 0xf1515822327eb04a5112b784953252fd1458c85ba7a799888ca752960be484982465439fbc61e16f3d24a4f63b5b146848a37e87d22484a2d6f4f0c71f7f8f93f5351fb291457c822ce2f19ac64948f10beab3fcd59ac860f3328a78851cd449512fd2a6a893d27b35789fa909534fd215b93f51c65fe3c43c67a7aa62b7090a75f226de3433f61e16ef5061c95128cbfc9a9194d5eaf1232505532633544b56123d4a12324fc5bd3deb210a230943090e2508b1d1d120f51d98532fd28a1c66a264459c53616f1f7abc61a434fd1aa9aa1b0916f7f9aa355434ec8443d339489d90959514a2cf61a21c60a126327c6a8e28b9abc60f2328a7e8ab27450d3b0716f5b8428de3ecfe32ff90883947192dc92d0cab05bcccb544b548396e4d53f8cbfe12fb11fb191f43ea63c50791a661534d6328ea42ab23a1473f8ca42ff4344ca665187b919354849ac8e0e1fc79132838fbc4a23c43da0e8324660a625ccf6731824248f9f73f304e6a33e9231c44ca1f3127e919231328383c84989071ee4627eff0f7234cbc5aa1e2398ec84c3c2968a999fa909ee41e3e879dc7b884983214961f530a3b053139a7c0d5908551b5e23f0a53b50e4f4181a4759a94af11124cb542faaca626b19474213358ca3a9495476895265e33139cfe870b)))
(br 77
(br 56
(k 9 14 0xa0a5e91a7491b1c28723a2bdc9f9f25159e91c6c3b65631e463b5231bcaf0a26b86f1de86cf242988890a2cf1126f9a9f31f8dbf43c521798908cf78bce3e3c42bc5f33e86f79586f2bc3b93f37a9437be447d862864acf8d91b28245a3633c92c7c679474fa8bf43f99e4bcbe5063e0fc459bc4597e9ef191c347894390a62918f1484fe484f12a25454178c8c7e87d2d5e28dcc63e5782bea645bf41e68ba7bc492c6c9aa56f76791d465211ee1f5e34f0fb412d414340d1642fb9fc2c2be1a22caf0611fe7e42d234595f0d1f69d16ad59083190e3bb3caf8d8f31467982fa2e474f1467987f91ad446d9ec378c1c18f31449214c52d30851a1c52a24379f69e1317a98452cf4296861ea897989d919bc7da0959505530778ec6c102cfa9c2c1bdfa17c6f7bc8c4e850d9f0d46cc62751b3b94546e7ef3928a3c344c6ca5667af11e72d18e78bdc18d0e3b8df1b5a8c72468ca5a0df2390a743b9f20f93bd4e564ac7cd0e431b76c3c8d92b282a7c8e1a3e437a475120ef19694f43c4cabc919be3210f959f617c6fa7c8ca7aaa50d4fa2be42be9e53e7b0790835cdf1b21ea88b546ddac729ef19887bc349d46ca8cfcb88fb35c4f4be37d3e824fd4fa8c8c8d95163cc64b03)
(br 80
(k 8 11 0x48d1b3f50f13591c248190397a56184651e263a526d918f143481a46993f891bf479c3c48c36c7deb6d4492113d86a3a9495490995025f1034266a4850b43c318df1f24241dfa87cac0fb9f9bce64fc61425e24ec8dea21290a04f10bb0d52a0c7ba1287a363dcf340cfb0f387a066d9f89f93a6f23644a7c849fc85a528698e4e9025f91909103451130d1131b5290b1f71b08185bdc7a9237b89d79c3c518814e9594d4c23fc259f25)
(br 64
(k 9 13 0x11b1e3231e70f061b3e36fd0cf8d91f3b647092463b5921db432dccb072427899248cf387878c8e1a1e70f0b1bf44ebc6464b53f43de70dad92324648e43071e227f4390c2c5150d799db0f14f37986769217dc0eda3ec90bcd230fd86a1f5b3297c3f6460fd8fc8e121da2961323878848bf238392112f90a46294d58fc25f62bc8fdbc67d5c8f909a1a570f0990be5378a12485f73f8592121b3f25e87cc417d0f2bcc7070b71f8be37c8e068315e678a3252cf12d47521289853241cfd40cf76192346d290a581a172176857a36fd0be46d2d17e3e6793f41d5f217d92316e578fe8911f3fa945052197a6246e6a1643f9948f9da63918fb07e878ff2396a5e12951da7ba163f450de70f1f70b2469f8ed42e6303aa8d512a6a97c249aa89296820b66aa2448cfb84b3e5a4c4891f67ea16cf6490315e7bc3d0910951a1c879237ea06c91653b6623ee7e3ecf367c84578f72fc2ccb25)
(k 8 13 0x955abc4206c746d0a3e91b16a7d9db213c52a5108312167c950a20e41e068319f254e9841cc92906851f48d9096a884a36ed63946622541cd062892521483209746d0d5839f64218e56e1a5f18e8d8b2207310e663c8cbe4b4c967c944250f3986f8692563a0c2dcae0ff23639233e4cf39a54c221c619e6818c3919fc2e8fa52a0c41ccf948c29578a641ef5b8691f54c63bed2a3ed0643c07f91c250f7aa0c4f8fb15e4ed0d1f2596e950f3869fa0fda9d1e1e4fe063f5033ee3725123849232475b86a3642d0913a63c0c3258f1b92d44c243d030614ac6c84b5448cfb46dfa48e1e4d5238493549606c79890b40d1f0764ec1c4c9865ad0c504ca1ce1a1845d4e98e830ea3088b0ff090fb33c6c87a3691a067db1ca295037dbdf68192f86a363ed0363c964289))))
(br 107
(k 9 13 0x8130483a16818f55ba643192320e7e9ff3321a7f93b032675b2f9032d4379169d1ea6a96a9938a248584fe46f54c892c0c85bf487aac282fd85941496070d1fa465258193f2668b1da6790bfd4a4cd0318319206306663061e226430b076c2e422870b879214960650cf51da37c6507999c53a830b7878b58d876c3c5ac6e863fd0f15e60bf49a8c17ec6c679830b3990f2c686aa6a1bf444a0f21418ff41c89212185feb51ea4860e18c85a42b744a0c879353fcfd448a1c3df23f50b678af609ce661070b1daa510d3fd323d90941adc435ea838977fad6462d53114b0d0f72509d9387f2bcc32b25a9a8992d686988af86a244868e9aa530781a549190f21f1b09d46e1eed8588ca6b1b2669ac860e4ad1911614c634bc6c4b933459333f92320f3341c85fe26a551fe3fe662d636630977f99f0b2467f8488dd8c46d164b91f41d4c8d90f4251bad9351de0e25c7f1fe22e366f60ccc0dec141e5255844a5e37437e9414a441cf441cbe3f8ff41cd49f9063fc9606a1)
(br 80
(k 9 14 0x24af709f8dbf47e8f74f6869984376c3c14d2a92c2c1fc78b3e161fe0614a929da4310291b1e1e25c4fca6c71194958e677fa0c242894f946465274b8fe30ca3147237f8a34647aa467f8484ae467f24a897e8f342c86a12305fb491c41fd13250a6618c35289f608634ccf330d9e953b9194350b10b52c24999094cc6752a46ff0c38684cc9e160de91d048cd661e2a72384bd4a8a123c461aad824a461d84849875191bf5071f0cf1c4778d8819c64248444c9e3a25c771ea831ea92826a5c41a2453d8ecf9a98e124949ac2420d9e4bc861628c9799e4bd1b378cf48d8e8b07a98cbe1a4634aa5c3fcf5448c79187313a63c8ce23d5352aa0e3211b4bcbc31d062052f1f18e22c898d9bdfafb155117458c87f7e8c99a9351163fbf6924d499c644ccfe45bf49a9437ed24be1dc90a6a3ba2c86a42459fce22168f93a46d093f6930d212859fb1d10b4eacb2128a76c647e85a1fa90b0e3f290ee3f93e2129f55861c6d091869994f8fc86ca3fc4f8c33bc6dda53ced0ee2fccc90b0e53354a8c30ed559fc90c2c4f54aaa8a53fe8b191093b476a127f9d91f61867425fefd04a4ae3b5567f33e763f5216193f42490a13337fcd50707)
(br 125
(k 8 15 0x474928af9ac249685ba24cf9289aa261219f3511b3fcaf4499f252463d5457c99f1938d444492e2131f528f914f40a5c3896e892787ec2c638ab274e3192f885d1533112fd57d045a8519dc5aa1c40a5c4bb1e3e2d52f16a518ab7ec7c9e10345354c72acbe67cc43fd25999fa16f1d3f519a29094b4678bf3325a18e33454e94512585a055e2371f27e96bfd46c10399dd4a236a541d3f3049a96f2d102348c6970a5a09079a99e3e157350ab9a897a2c2c4ecbc8599241e6b1f279451024b96e9d10b4ce6a19e3e42e7eab1238cb1cbe2a6672331b14585a759e1353887cd4d6f33544ed1434fce62dc8941d070b579351079a9c4a8a8a9ac642994633841d160f0b14641a4653d0799addff21)
(k 9 14 0x52bf4464fd0c2b790886ade4eff13248512608b73087fa250d93c0c908fe29440b055e48c78a433f7f8f167c2c13a94b064a3f4ff294b79983cadd321fa8125b2176c3c27e3633c2949f398b531bde1a1fa8cbdc5bca47e9f294ccc8d8a23090290bb61e0f30f2873f112529cc3b67e83859dc9987f619235187f25b4107f28d33514845299e264b591bc61a19cf71325ac6c61b05fa14a145833b1eb414747e96e3d54723848c12947caacb51092d63633cf9a198c7ea3a304a5789cc60a16a31e22d5fa305655051d84ccc4ccc24850b434faf305ac6c8cb05fa30612c33b84cbc493a325bc3c909e2ff14687a4228a9fa65e30b0f1a89253392530d82fd03fa943fd12b7999531eb3f858a52dca391c25071f14f30d1d1db291864a5dafd0b73f6922de5a9ac25020b52b864a8d03290ee5a8cf16a775193f1b3544094f2d4ed38aae621fa8b25a9a89d8c8af28e53330778d843c8d297eb0c8e899bfe5a3fe6b0960891923a2c35192563a891bd6cb310b2c25462ca91ade672d212424b5157333088b14733424eb350a348e9e1645196b3599ca5e20d64198479ad45186b12935a2e4681d3c0d630d9479cd68f0923e236772bc31a5e8e94b0c7aacaaa92f4a4a3c641dc61b2a52b796961554a18ffa5db4184bf4f9acce4307)))))))
(br 124
(br 83
(br 161
(k 8 12 0x2745153d9f8c94ec449f8514a4b92ad823151d5153b0713e83a3e47c9497255c1d82fd09e89fa2c8e224be1af709ecc4f27b8793de1a1ee995c88e9e4c15591d435450638e911a2ccd3b0f09ea664ce6aab8c860aac2967aa2a7642466530317e878bf2324d93986a8b0fa98872ae060992ace2264c93197c649561c4c54c9cc529329b1458c9559089564b0c99a1a4d45a9dcacc65da41cbf2a294a6c94a6719a2a1e7e40c53119489123b490cd52a5a98cafa7e3261e244855a9513b6429b13244895608768f43a9bd222acc910a4a8eab530bf425499215565a88528b153f1b)
(br 95
(k 7 10 0xf725e18ca39fa2afb12286a524e87fa947f9729918a8ca76427b822d92750ad60916871ee997ec8c2ad1626d3e294439573526cc5a982658a9f18a8b3ee461369951c6c4d6329492120f199d89aa77079188a955454c531a665e1299fa6cc545421e6297bf441d0e0e29155cd63703)
(br 40
(k 8 14 0xf743c87bfc8687691242cf5194c61ed30ab9fa2afb20e94821483a558245dbd3f7f851632ff7b84cd3d291230d8a89f3144ca52b719683a9e98b4e1f2305bc3c9ac1e525c90716f1f07934e222556f0f5584ab04af16e8b27b0f7fccc3141d67a9ac65fe244995c94f25229f3599a770755c0c3b4ff8c8d34f90f27e97a6a69c3486912459354f87530cab1da992663aa6aa2a1ea719ad89b132c51564dcc44492a4fd8610a48cfd56455453b533197d8af3fc2f9fe55519618ed4c8891369aa55933f1362158a9f838c3315192330d0b528ea31510e21cc626695245564fcd63f1b)
(k 9 15 0x1214bc7e84389d25c7f4c8b93fceb63908791a6750f28787c8c3fe4621c88a429997c0c2e4ff3a8b93fc3cc448fa0e8cb050e274b93fd3214f9ac1d57330f230cc92469f3a869224790f2c1439314bca3c65411e5331b16a4f5458c87f1bd9246d3e2327eccc45c8c4ec0c83a36d31fe1bc27d0636c3122448d31fd2a1fcff45b248191b69a7cea4849893f46e435523634e224f51f90d049f8571ea6f8d93f40dfe4ec65321f643cfb8ea33332671f2429ca824ee3247e6b1b55844adc88a4240d1946d823048d9e58626c8db4c7f649234f9d4448c909b8d9e622236c514a4abf43c9534d4b31960a1c8183fc1e66ab11981a360d637c651ba0869c8c48da70f2330346e6213e43c644d8fe699e622246819f68dd5448e7a4cd1b8fd0481a66a989fbfd1b276471990a64776f13a8d982464e212c8ca3e8d9bd9247c83c8c83a3f1b4f90d1338ca74818b9276462245aa46369f037a44898db0c2461a47d724553a2448f92e37a2636c9318fb41c8a92340c2454b338ca74b911591c340c75b1e852c64de3d4488e2a52559223e915ac6d0e40d3b2068388587ccc274c199c7c3050a14a42b04d2214c241d194890f38887214918fc6d5759))))
(br 101
(k 9 14 0xed1da7d91f43e66a30ee4489118a894b92b0c75fc6caea362550d949e71f0914865279c3d36b50c74488f83cad61e632568fa4648e1f290b58fa1ef34dadc6097229f233fd1b4585c9197fc8caf857d22f53a8319a634d8b571475f43c6dda9f081908e2998ff7696a17f1b1faff21a3f5fe3f50f4096c23677a08ff7691b7d9c4ea4acfb2042d51f7bc34306327b92b183237ebfc3b89b1dd1622b19315f646488cacaf9ddda2456b1b4385ac3d0d79a9408b9792d4f431d174f918a7ae6568fc4491a562dd194591996bfe424649789dd463e2874547c0e2935bbfc4dafe570d14b8fc45ee4344acf397a3e732669792d8fb1e2a31c8ca54a2a6c7fbd47f98e712320de634ac15e46c71e691a7d361ff2b27c48d3644b1d6f2d1194989b798a288996b1e86f725640a5213c49cad72d3878871bcbf0de5f91f2fcc7518634fc6423e2252b7fad50e17d2e4fb144fb4c31cbe54cde444ed21f2334d3e28c8a916b510d5aa2ac75fa6e3699)
(br 92
(k 9 14 0x11f7b89b8dc347a98a6b8814dc3c4a87ab24d707f9ac1d4607b83cb46ba4c69b253a23e7fa142990a932448fa0e95558930eea318a9d35cdf330a8cad234749ec86d240c1a7314d8d36bc3c5fc6c53d3643d036b97f21aa8bf09b87cac97a4623ec5909218195509f4db161f3d0d390a1ef50b4bdd1ba192b1371ba8c368225683c0c8389f176060c6753d4e3430bfa292b4a9eb2722283a1e43c83a1f4f918bf2522a8ea6f8d81869e952142fe9e7581a6c5ad4f4d9ae13675214f52560ed396a64182fd9582657ef72861d57e31657038888e91196d0cd725a2872d4dcae1e0ca9f1bd0f1261fa654f89555821eaa4fbf4a2a830f4dcae365a49ea3aa289f244957e9949892309f48c6e6ac9048aac4a9fe860fe51d446793e914d88da466b2d83bb410f76a2295558488eb0f4987b144694f895bdc95c4490c0c43a7e378950ee3aa453f1b0f34993e1850e13e731bc7f4c94512298a436d3ac3d362b4f524e3fc341568521e36fd08d98d3b4f83ac45561d526770c63dc67498fd4b64627c37a6431a1c9486f4c90d3aa4e361ee8daa30d4d52179a6e3e0ee1d443bf53e910634990d4d8fd3d881a369b236fd4392340cfe995f879a5c3aa6c438909da88a54eeab033a369b34e8a21d2a991213387ecc4a3c852d4c8fd4b44dc6d229f83ad4a48999514ce9e19d1d4b6560cf4116333cd63f11135988994b935315030790893049ab4a32ae6a632caaaa8a7a8a32ae6a71040a5d562bd45484b54985ac444c9272143b14264872067e24e561bccf318cf47d8e9b8d84bd0f1b12fa898b111325586364c848d83fad622ed13650ca888e9b49d32545572d0a3318af0af8dbb45794656d450e2375f4fd4f55cd606fb)
(br 74
(br 125
(k 8 12 0xaf2430309ac84ce5bc5426d5e0ce5f9189fc54e7450b72f8ea22b4579864d150e2332167a7428a9ac545155f03958f32dccf29e7992183abe664644d60f212568c9e69ac567e44448d44a095333c863eab10e978ab25c15b3523a1e3e09143a94ab10e55932b52f87320e41d8a2be478cccc3b63321579211261c55656cd4ac9125551f4d4e7190e6488894fe429b67c6c51632093238559264799abc51632245519aa5a878d895a325913255a1495bd4a5cb455cd44d63219e9eed2ca2de9e0bf1b41eab33141968679ac7e42ff)
(br 107
(k 7 12 0x47483abc67a8c28a52b721e1a65bcb490cd60eab111999fe2dc9d3fe068b10f21e81add231cc819484b667070d339c3d5615147e5ab7242fd7f828bf52d25b2386a645055525c8134c1cea694cae1e24287cadfe3fe46ed)
(br 131
(k 8 12 0xb733cfd2472140c8ca3a33e62889514465a2acff9090326288c3c28bf4818ab69c869e992068da6a1fe992ac87309351fe55cb4a8c6c5bca5223ccab1a74f9087348cf340e22b510d95a4610f237e8a2a5b2b48d4390929818a321c279471435596b358f9dc4d72a1cc8730abca3838aac799ab3e36c3286485296988fc64559ff557e887a472944491c668a1563fd0c88993191654093a55b4c559fe59652b79688115e67ca48f95e2bd9f1b3fc4b51fa8a223fd4f90aae6b330ab96a524748cbfc39a465aca5fa4452981894a6a8123246529b8a44918919484da4471968719ad442f93e28c9f67cc636ed)
(k 9 15 0xab2dc6794a5b9568b09f97d6e434fe678671fc3c8f730a42a8addfe9916e1ec2be42b77fb0c33d3a43d561ec53242671eeb77fbb45a8ab76864926b5868ab09ec316b2f222289da9f10d61b3e3627c5593f2113555c44619da5a82488eed4fc6e0616e64ad44a6965955942bb61e7705a9db2f4fc9f9183b9dacf0990f2515a9da9f8d89f09f8dad48dbb6061cc3ca042ca9f21e36b5055565969dc96a429f8dbb61e2dc236812369321eb73090d88819f4587a0467a1f0d1271bb5a640c24a4a30f4990f5b88d9453e21e8da1a6121b114cad440d1b9f99ec325e7b83fca6062d49f33e3612dacc6e1eed9588abcc8a85799e9386cac909fa2d4998a8994353f232423b53b0316e4389d4a5da18473434288c23ca05330fa7a6c5b92d4e87755843515a8c644c61e999e44cea290cb426d272dcff96a1b414c834ca486bcc31826d931b9d91b79a7c43cb2a6b1b2891179a4c64a1c888e67fa645b8b7444eeab5a8fd0ff274fc2a27bbf61b430eea31fe434a095196bfd3294adc282f74b61af310e484be2acb53d448c348696afd3bc6d871f))))
(br 65
(k 9 15 0x56886945436768152c8c2957e275af0320640dae838a52ae568b040a743fe0e8b56855a447fa94408e26988b8ca75af3307faac4ad6e67a6d2221f2b41c2fcea2fd0e811ae4857eff07fb5e663fd0f2fe56ab5291921e6787124f455fcac4460619e9b87d0c4da33074ebb42ad4a27f234d8434c74389194c8c8a91594956204918683fa45ff2b56b0c5b92315e1a23ec522248ab5fe1fed7206bf22243d214cd6f1f55899c7c911218fb141c511a28ed40d2390afd3a1fccf3fc274ff81b5c18c5531448c653a4ad56bf1234edfa2ae064bccf3fe67074583f490d55ae1bd3649d7e7524e35d0747cce49cfd24e87a067eb5c3ca6e860ab275fa9433d364b63e5fc54878a1c3c90a22ff958486471145490c0d7e21e795063ec54090f40c429334ee2a4cd8b1f18a4c543769234c488d0e06bf63a6441ca9c7ec631c9d9f92b18f1f14a31d333f8a8af0afa2a74c7818c7232ff15663c0c2dd022dea647d274fd8f1556863c642048fa5e9fa662214a89266332127e49c31d21a9c7cce2acc75bc545293a28a90a04c74c93f55c0d8afb)
(br 56
(k 8 13 0xcf4e9bc8b21a505517fa6430d4a4e89d8f84b8ab2228776a942ad169d0ab98881d1622556429983890aac4558e0bf330fe45c85569911b43890995023ba9425d3223b334855622c631dd269d7db146783bc6cde1f637994a2bcd6e15590c5422a5db681d6db2140d141e46f57c6c378f2454a30d07d9462ac74c86503f8ded33dd034513261c343ed2e3b87737c6d4a454f508ba2bcc3a8fb79a4c43dda4ecf337a9424343236937d91976b3d3a9b07507527f15117357daad2222c76916ab12b46d1640c8ea8b1b0c7277d92f28b2b76a4d3a40c51636514ab8193d90832a062afb0ea5590343bb54a115b488aa075346e4281102498769ea1be8b1945a7424ced4592140aac18e4622297cac7ac6d262244f51fa0c8d4651488d2428cb33d81bfc20688cb5553a850e8b116291924efb8ab1d32bf)
(br 47
(k 9 15 0x116a52744093a991865a83ca949d16a8912390a644c88b27c998d86144d6e0e18222c8740a94609029d27e4551b99a4e4fe42990c74c93a897db145a8409569911155ad4c326624cab5a986778f93324679a064f47acb666990ab2dd2288ad4444814cb0e0e0b7949ff3326681a2c2054a43d337aa65aead046d6a892055a2d53e2acfb2d52220691a7c7da36930891e491206468d8ff46e06872ac4551b7dbcd4a24c409156098c22d831912340d1630481485f6c54e8464c53f5271b236f30637f902638c72453b232060c2ff2049d31e4e40d1b7e91b4458b4908acbde626290b14fd8d8486327ed3c4e902ed3ee476d4cafc8391f21a4098f237e85ba5f2323ef38a89d434c77b85a885205da18f434b5332334c4e8814c9295abce1e0b530a146389f3d4c90c288a1d6a7916a30a243088522c6d09336984ae48d3163a6421d4a18ec3569530de28984629e5323b53a81079a7c755a89f10acf7688131d32918d89d0c3568631d4875a88da1c86a36f3529e43085a984ae0f31121e8d984e646ca1c8d8e9918a43d1b21cf35290322c2d8f2c35687ed052d082629e532810f36491b16f157d82525d7a88a3acb5322525d08a46d292ebcc3998e990ca755aa469215a1ccc798822ced43a96227911b31e6231d1b90a241266d1fc8da468b2b91543d11484fb26288a43232224bd1f4fe431b3983b4f31b1f650e232363a644f89d7d85d76879a525d5a87d894cfdea3ed6a7323650e46c74c8b514c46d8e993aa447da3e1f7218392120efd0993ed6e79c5646286515e6993b61e1db0750c7dadca7ab60627453186ad242488de288f2998da06da9b)
(k 9 14 0x9f1029d0fe4f9fe9913e7ec1c529324ea243f899438ff19f1b838c73fc4e902a989163c542bc912d52611647314632d4c70c69143c6df643c9d2ac4cdfaff6bab4889238c8a28c12453a63c644088b4ec464e48dfa24cfb14a4f93a20533231f6f38a9233cc3f4ca46512938dafc10e813054a2ac874e87f8ff114c88d93ac110e1bcfb4ea04ee1fa67c6d1143c3f85aa4481438c3122b53bc7c999326196a4cc48ad4c33bc1c275824890240d161564ed0d031eb2721afd4cb5d5a14a569e41dc87528c54eb042b4a59391513b0362a04629fa40d23938819472724ec53f4d6990c22758214b2723a88a2ac54088121a13b278888ab15026b4c8b51f65a9fd224d5f830a741d56a2d4c2186ad1e6a521e47e36b5889e43a8f20eab521a63a36798884ad2347cfeb50c7878c78d9e4c2990f35286f30d5a5052d1153fa1e794ca053749))))))))
(br 99
(br 101
(k 8 12 0x4d451c743f5098fa1e49d0f79a5c0a2fd5191142488ad4ea76cc44896a8e8a1889db151da2231f2470f4d915242489031d22a4bc448abb53ab708d916fd3fc8ac24f38e9150eb23050c564ef388857e628ac6c465fe256132376a7c51887bc4ff3cced24647d13094f88ea46ff3cced112a31ee9b48884a243a90e799c4455ee9b5a90f12d40c25191f679a5c49d197f9f679c8c38a33154eb5457612236ff43c37c264a1ff5d8e90923efb3cd2e1e646def110717bc3c49d1f3aa224b5aa76c266243c5f9218cbec46e4a242c58e92746d218cbfc96a3a49c5fd0c4ac65db09282799190aaa8a6de21ab5184c364612b49a2231476c66a6f722209fa7d264ef323290891c9d7e18b3349d21a7bee2a99)
(br 125
(k 9 15 0x648ed4cc649a9ef110ea4890346d463b4754d9191db111371d4c88c87ea04758fa9e951023b50e46cea9b0ed8c9218e87516e2fcb929e4da568765236ed88a64bf312427e9033fe4a3f4819e67fc959225a2664b0910e49533196a8a10a343b540c75f3cd424645fc6d46c99a89916e146c39ad6e3a8924e264d51564cbb4354995193599c2511a78d54d46a9db192423d5352a24d4c5b2c84bf119f91911d99c242de669fc841ea44a3263232c32fc6dfe109a0a3a990d5267114752a222711324094d8aab8fa5c28c5b97e9b6489b136c309b889fac915a47d36b73a89b222ad1213f69e76a3e50c2f97f1b4e946c9438bf798b90a38ca54ad12a92a247f8ff47e322dd43568ff25a929fb1f44a0c9f8fd4263e9b1432dcfd959254751228696a4b3f47d365c52116e958c97c4391b4594328f1b4d8908e32712531a6d46bf4cc8c619e62864e99840ab4a112333888ccd232549b5b850cd5e65fa7850cd461a46799fc5584652aab156a19a8c526e2219c8c89b8da664626aa1315e65f9f89aa6c8328cc309b2b4a39aa228702fa85022d4338fea1888912863aab11147488a54a290a663e2444ea0418cf3508f321d3ac902fa05424442f8e33548aac53e064fc4dc6e4649c91a6d4679a657f151191371b768a11478da6c4dbb44db56463f5438e91b04ce32ed388298cf1540aac4890945502ad056a5646d3619e9f1540a866a2868caacb9095106919aab43d47fa1a3220c711eea7a066aa10538fa46a183aae49a9c44ab0d238da6e22cf)
(br 95
(k 9 12 0x93c75190aea6a938dbf43566b0913e7b9e63dd1b3ce1a23693a6408192bcdaa8984cfc7682d526998d8f73ce222644c93544b54ed84815af79aa043eb242f96a4a58a485113a91149492d44c5b2a641278897d32ed81cc481a1217341495098e884dc4f38888110e40ae5da136b52b41e65f40a75aa21a9d2848c9ee50a2c819fb4f2073313310f51819fb253b592286f343446d218c8631ec8362bfca7a5a5454f86931768a7a6ca7acf193164b030a19c5da232a1936831c5aa3551192c243b541494da28436d04425da62cc6e254441d061a2d4c590bf533230d54e87b8e2d54489296b1109b7b94f49606d548822d56715083b66a62bdc3164a76c0c9ac250228c2068176a7491a6640cf392a8592051d4521918a38dbf449a3626e46f725e62bcc1374f9789b28c839d81c50e4bd374525e88d3c908db3b928a329f11a4c0d3315)
(k 9 15 0x5ba2af70c5819ef2f2067f076c65eecf1fa5b81e49d99bd6222ddaa25b31454f118a5bbdcfd4c862aac93a329d76c3c6a9424e9252a30d4753216e5f4b9270f65587b4cc64c51115685f4cade7e30c1ed2f8c941515517e98a99282282f74a5514cade46ff055c0c998c91d56b0f9887bc34999db0f9f88c9db0f232f7679dc324b728e765580ea9561ab47a8757e8d584a8c5687ea052aab988999871126644542f142456bf59e454928fd5aa131b15643a7e67d0c325fa7fa12a31567f91d84ccc28cab33d2a50b0cd616e869fe4641c4b786a2af724eff2a28aa62fd4c9113fcfd61cac9f8678a661c45ea4748a99f112de127fccc86a6620487928b733e120fda196ead61862a3212b414956ef723286bc45b8958cc24434cf496a284bf5332341c7c44515067a661af1252455924c5154cbf49494322a67a4d923d62233ddb0f1da1aa50d325bcfe1a3b61e8a84c9da9367bde564550f0eecf30c61876a22afcc53f4f9473dced8785152d4d587113b44093249592263534d52176bf59f432628a8c9187117a867a64679154cb25fb1f8d83e96a67b24b28952d4558f925a8a6453ea22645cad63e7511d0f3454c96a20467b243ca664b0f19e494b511da094392a64ed87876d24a4c7e22f71ee1fdda33e9e444d512540a1aa48610b6339452a998fc242648787881324a9a644cbb53e3244cb0c5c932ed67876c3e5610e224ce4a9729f2861d4873396e5f099a891684b3e9e18684a04254a8c365299135a8b263efd91819d3e2fd3c949114a4ea30cb56492f1fc9f21e5f21f2b0c6338bf4f4c850c67264bf4f76cc46493b4c8997695751e220ce5f099284ce9fa7c56069b))))
(br 129
(br 131
(br 148
(k 8 14 0x2c6324db4705d36d0c5156e64cec4389b2f89b21d7253844922b7136d514ec93b84893250d245ba9d163252ab529224299204c916e3f9d4b0a87114a8833144ac662a54457c64c50a74eade8a3048b2bdfa12b2d2c2b6cfc55902bf142354814aabe6b3312a5389526c86a9e5e2d45387525a814dcbcbe17ca711143a555ec32465a8a72866a136992d461a869243c5261e471425d0f248942b53b8992848309ed5d63143552ba9c4cae4da2465f1368326a62ae50243c4455e5561e4721f2319252555438871ec7fb1ad52aed)
(k 9 16 0x10904fd16471928a8dc54425514f6463c65f0d24214f42ae4998f12e53261a545cad65a4844a96b2d8692f25b3b46e2ac92668492d4f4426475186820d2b3313f238c89b10626ce33b081b0aa32f8a89b29e99c8c1dc834a97251d372f90b5414e9f248a8a4479a861a0be8b121a795e955591b465215442263290ccde2267231f684c6ca1a9e424c3a38aac2455d3e672129e53d1621a7f142a3848876193f51d4f7dc550222a9110245522452322462a870814d895558fb2d54a711224d9062a3094cd2a2d573216a93b24678a362e4d57d8f161d446a92178ccc7d94e5a94f869ab1564cd44bc204e331a28798f1529aa559c4c94866a2742758a27536711328310228c9b3a9564f932b91e621a78d0d321c5562db093ed4f3a8b93c4ab629093ed3a959687d98650d4953d332f4344889d264e24197215653d3261d1c4cd0d2b2d25735a888c8f321c9e3fd445b98a8ca2c43a32af2329d17253e424096d0f3a1d846293b5954455a3262d3d2b2d1926a9023a9e614af1354b9438bf0474aabd5618c466e2873cc489162555eaba7cd66630cfb53d3325a4ce8a9d034d0f319f85fd866655c4ad66562847110245b169eab048cd57e5255a29e634db562a2aca52744e8c34da044e97e2048b1dd4253cb54d845a76da7117e13a793c55a25691a1e792d53626d434913a5090952923434814ca0c3a9322853a1d499788a54d445ccd2155a9c425026a90929cb54f836ad4c54cae67b110b9918324a14fcd6365446acd49ac6e1225498a6c848d54dcec409ab2f10e5793e2850208141a845790e38a55566acd62a0a227aa4a8a9b3c899508d55acbc26cc5a294f0ff639ec8ca484dae67b2b0c55c9573118a5c8c54094753c2ace3434acb622ed))
(br 125
(k 9 14 0x993249289aa8e32d526a768c928ed58c8871369a98a8115143ae456936d5889b4255da29c95649722dca32b5020be810bf26cdab94c8244b52553588a333f2334f55cc4516824c5fa1aa2ae6b258487b9aa55cd63253d2746d3509d76cbe422bd4f17f2b28a4e8873b5ab2f17f1b0b58d89b3153a1da9ea1daa27a71464c513d3898b3555cfe22a507ec6c8ca42929faaba09256482169e2765f2176b043f93609ba4caca2ccd4709d4dd3c57d36264ab62cfe222b46728c338bf51aac33946d5055a54810be22ce240afebe14a71324ab16a48a1e7f1b9ac5428c9b2dd922364ea942f8a326d7e2e4fec91462043fa546d52536d51365f8914e972274a30be3fa6c49d46bf40dc4ea1734f28c54d4a26d3a5ccbc97a7f1b4389b136bf24e2fd229d0871bd061fd36314b72369b2f8c55fa043f8769b57e53c939fabf26cbeb906d4da4e8cb553323)
(br 107
(k 9 14 0x954c451ccc4a89d256959987d50d4e112a75aadc183333a90d4aa2a50c9b136b7928a32bd314566a811728a91522aad252434ea9512a26ceab55bc4486a4a4b5254f4928b59e9b6222549e8b786ad47fc965211b7ea4a811731116a92ca6624ac222813a96b3d10a4f5295a92d25a8926d2b0d1024aca79371136c9646991e23c66a27453d4340a1e4a4952724292cf449d21a789d879de824f443cff4fc78d3d4343c449a85b44936955389b0e2870f29f9e28d9dd6a46cf11219ebfd0d0de3f88ccd5fe7529e1fe7e4ac53c65fe874588dcc48ca421372346cff88cf45f9369e8bf4fe3627b117f951788bf4ec94a89e24f6824fc53e473d88c3532a521a22e32264b51028b908870e28593699929214348590b4cc96ee0b59ec450d14a4cc643fd321b49ea950f2528299a4a28c9b5a933299f89b28c4dcf43f933495064dcec519364952b29119519253f9251fc6f4da664629e92a44b509b888e2445228b079a4a6a9e89da7e9b92a062ad5)
(br 95
(br 82
(k 8 13 0x12510ea72d416a46e473d9088520c990e260a1e4a10e41c8e32ff1358ca4af122a24454d32769c64ad51429296a538a1494a74cc3443438c8438c66824f50d1219e9c438d26125246aa36715a838c446a93b2176855d0c9dc852f46d4e1bc4b0711e2c5418fc3c5124898227ed546ce28707f3c94238aac508f1388789c4c537bce4a77246486861d487a48c526c22536f30897e936879289b09da1a1c629373b53a7c2be664d54342e1a3154f8a89b0a34dd3cb4d0cb389ba7a8687085d3d43aca6af39293d27a486868313549e7a8ad249face28d2742c9ba7885a1cb4a66f32ae872584890cf4424314cf219e85586a0c9ea869398b4913da1888cce4e1435929ea1c45418598b254c89dd252324e9e8c598a5711263151314f543389361958b211fe556a63168a42d43378a0ad32742d0a274f74dc95da81)
(k 9 16 0x86a648ca4a86a6ad51359289928e1ac921a1fd3328e4a8113d85a4a12594a6424499a8b5493935506164d652c9868d521a9a9aac98c9b44f8c55589f3a84fae5da27d922ac31622ad27d0210b2eaac22275558755ca7c2154588a4292a4e2aa7521525859114858a814c84d5e2c918a9aa4a8144818a9f9aa04928b549652992529ab244a532133255cbb4db3112742d46275362746d13a51885c94ed4da05922d45ac34495229d21a90b5451492a245f8598a8125214f19a2894ae5fa14e5cd061a2a30d6a858e8b21768948b9a89da8729f0b929b5324450d3f4ed2ae9fc944f4ed35d3d2b4fc8c3b450b24ca2644db253a4d44c942ed15795a9f115585a9e52113a5a9c4a7a9226e4a916a8ed14e519da99087539422930d4cb2424aa4c853248b54da24b3f0ed3551192cac4e895c455626d196ad3d3e2233d1aa8d911a9c94649aa8492f768a34469f6d0a34ae7e3cca3a7c2c284ad28e9f3511192828c469ec540c547e9312ae665390b14399a4ac513348686569432434f2455653d463153f35408a3284a1a748a92b50c9a935315034f90aac4e925428c540a7dda4cca3214ed0a73abf478cd44e9031511628d024f8819488ca749f438814a4f1146ff31c9592c1))
(br 149
(k 9 14 0x4c9db3f43cff2aca513ab907ea0532ad192559321329522d4a7f022533619d90d9384ca0427e814c956952f899102186826aa22ad0b2a57fadc2064a60840c544a9159a992c13e89da94ab45abc4c94a295e222a995782fca48aa42d55b89abc491a2ad54f88ab249a992f121a9084fa264a16a712462ad5b4890a64ed1da710d525eed91a2a4854b491aa46cd53c5324553f4084fb554b259e9251594c9025bca492b241324097e5213f1b76cc42059221a789027f4c93e325295bc8cc20fea515fa4c545aa833f141496462851b1da9d09f48b5461a062a1c478a654b590b53b65331092a64a5a88ea4d5517885ac54ed1d5aa454a54ed3e223545061a92a229929e4f86d1fc4ca7d6a4bc7f2229f76cc42d4ed4385f0da7f4c93f235ca6c5b87d30d02129a2c64b2a53250b594c35924348b1564dc944dad5aa274a125b4f43c86a4a911424fad44fa4a86929495aa6d8884e93e50c942e53e4e8ab50c45da244b910f13f353e92948586812525c93f43c9a98b4f55c445a93ec925e27e955593eed9889fa1f2913ac912913f1b2ad4227d72ed60818a85a467e4f0f2289353f5565f1fc1d4e250ad43c51b434ea4d48525462d6556c31563f4c526e36445216abb54a77)
(k 9 18 0x119445292d52507f6ac244f9093a86f1ee94c950940894ad59216e950fe4f837a264a12b41494be810be3f83a97d3eb94c92f0be1b5729f76cc47696a4c85f2626f8d9098c8992d43790d3f93f090814fbb6421fc9f08927481979bc3c912225e21da773886f2d2ed40a1c9f96a4bd0f4fcdef31e26a8791fc6f2a65f40a664aa525a204c94464a1da3a93a5f464978d59dc840e2889e24097d0e4f8de3ce5e3c4d59d93b9fc954a0959da2292d4c4954a64bc4324ed216992f8993b436c453eb9988a53249d0afa98f315f2f8884ea5a6f51a044bcbe4fd3b4bce248491444328f242cde8192b562a43c22d4a3c5322949912552a8d026a9bc79902255e26a9729f91d3c26a4f64698a2a51439234c5153a92149531455561729f2623047b92aadda4bc4365e5124213fb5cd632888f76f0289c43894248cee1a789191dd57595287b24698899a76327512f7e88ac366a48d2f4d93548d338ca1c22a49869254553a26d733b6484ec5523232789733122244851d055924686a4b118c92148d2f246f14da54888ff3c5120a3918ec91a7eff3c6324bcb925ef14d9b53224aed1573526a192879292f0db254c84aa1d571105f4a892b251228a99324db29192264c9788990994da7d721224ac444fa64254eeed55cc427c27e36878ab909ddda13b92a74f10ee4492b2964b0426d3e4467e21c92a42991212b5193a91227e6d9e9261a26a6d0da9978843a76774e91129e9f89d2161e7755a9686a7))))))
(br 134
(br 64
(br 131
(k 8 13 0xa190c2cfd21683145789fa96963276434308ecfe42564a1c465af3252254c9355299084f25a4e98c9f91850c542866af179890b54558776790f35699290a32d0f227e5b232524465a91adc255e22549d90d0cfd1e22bc299373f90c2d3234c33e2af31213f4be2427e97d372345d3c8fa5e918f321e90d0c4867ad38e92f48d2d43c4bda6a1c85aa1471b45451bc66b090be3f4d34188da7f3d11b38cd49a96394bf49492b4a55e47d293b89ad152167b4d4225ea7a5c12461a28f34a6433f11badadecf4d89f95f21424fd292a29219fb4c2bccf9ac6d2ac3)
(br 101
(k 7 10 0x1d52921ef31e66f22c79c24938712dd2742e7a3c6569923627da64e8a13791626d0f3fcf14c90b595291e29d9289984c8c8d9a64ec8754c777ba4a24e908ff7ecf51617f273cc4892b49ed2f74c90f49d2f0bf93a1ef724627e764cc7e12a5)
(k 9 17 0xd315e67c2c5b9a6264aa42c4b94ad32dd35a0893a6aaf14385a6acf2de4af70b77b91d4464e187279abfc878a0bddfe30d5efd27e678f7294cf929867707119e84bf4b7518ad1c48dbf50e3cc91bf53e3cc22647091e6d33f84aaac61bcc3c52a890ab92a12618a130de6a524287925255e23c5facf3b8a198c78a4ea19c50b1ee84bf467b4c488958eea5224971ee9f97d2ab741c7c425213dc84a433f79892b2444d051d8792119f258588797c87a953f078cd5863c64acf8d89f03aa64953193f0f05f7e9e3252369fb0d099189acf42567f0b1155792397a1efd05f254b9a085ca7c41a865f4c8b91de4a25299083a1c959ef795855d164bda650535849351325285f1c4a34e8994ad94a4cf5e3231254595e78c2c496161dcb933e56f724a78a2a33d159789ebc5094564624a890de2f93f23454a587bce9e09952d0cd31293294219f1b34d92fd044cfc51c8c37a9676141ad9d45051295146a54c895495092b29967bc49a9aa254fa2468a98c429aa1e52a8aa7c438fe2446128450e22792f8b90c23b37cfd3229496b3d150e2484be245214acfd8613a7bd9c771157ba7c88a8244541ada924a511aecfe4af38fa6c47de248e121ee78a12a1212a32127f9a84959f1b0b9496868dbdc17ca5a491b2da8f93b3f9292148c90a12cf5cbcd3618cff939214a52322a4da0c485e69187ba434f67ae4455e628b4322aa2ad2f37bc9616bf090a13235b89d85884cd5292362652e27ad352d05fa0a39a8a533dfa4fca569c6c4249ea656e698a59ac8de2d7)))
(br 79
(k 9 14 0x892e4286919a65153a44538bf26c55a9d22246a71f57241c92b3c7aa6a92bcd4229c53936b517e4d89b5a94e9110b78a0e48d4e41d6ab93ac441ee5fad48da9e2226cbf29de2474a0c844a89b2fe4a48d4ef1448bf0f392b2c34d234392334e76a748884c1c368ca90c8c908a7859cc53996d324a1fe12cf23e0fe8dd8c88c853632da61ee8aa372585bcd42a5088a6d6a4446599e839852a0614ad051248d070c29526a4464e7d5c9112232326a48ea2ff16e46d3669bdc16b1f9a9a648d36f316a26b1b53c1d22d508aa9d078d95b455079588b2d48393d78a9e46444a1d047ba0f350fda088398ca39ac6c95b4c9296a1acada0f1b53c8d0e0a65a946952e4959dc4a9729b17292afc34e7e54cd38a8fd46e46a711b2854e5ac1e7625691bc45fa2c2749524669a25e32567b2442d72285111852a5391f4ac4868f070c983c6d3629c8aa6c456565044bc463663a98bf32d46504972173f23a648f788b3c545728d9218591b42485a7b218e84edae2307a1888c1c8f84fe831f8d91b88a6c9fa3a496b24953f88c2c65adde62dc4ac64fd0be43d2d1ae9e84c1c0de3dae525858a2d05fa8cafc3d51b43c7abc682276a1c6612cb1fa7885ba32f13f4a1c268e4848cbc5093f4d642c18686fd8da9cb7941878b79f8731aa6b45850a830f24a4abc4f2454611d45c9ac90ade5ba0f47848bf0c639d0c87d6d078da6e4699)
(br 69
(k 9 13 0x4bc14f2f33da67fcec45596f31539f9a62dc94a2a92bcd365f84c99f276bc2c24b151facf5f915295964fccf1cdaf1b04cbf4f32f81d47699294d5378fd6792f3fc1ed926a8875289793cff3ad3d4e1332f1aa5293d4cbfd9613a50b24859417a9417e941245216a88cc84914ea657f23111142c935485a667e3249957888c9d216793d544254839fc2de22532f192af13264afdfa1a73f0ee2649310ed32fcbc29506af12664afc388a5284dacf7b8991677ea4e6aa94b7099295fad72fccb7fcac6195610b4a9132124490923290b5908ab33de3113a891284788ed1124221c1dccf5094f78c2e6a3c6225107f29f0b508619a679cfd2f1fd23595282475190891a9cab4456a71091d450b908f38a8bf8da45aa1fa8d8712548385d8c5b9fa8db0c8ea524b67697bcc2f92f1facf6194506b2dd2a33d372114bacbf69e84c8d3307)
(br 59
(k 8 12 0x7f55cfc539870713a2568db0d2550b3c85a562ac48b0e7e16ed342448b0e0e2e4c367848a434f051add13410d35396a16e9161c1e52055c2d1b9f8d383a9c9fa0eb5889d48790f559e62449b28c85a36a7088a550e55bdc5597e4dbce7e2e4ad67816f214ac248d93f52da6a70b7446864a5a6b583b54959e643c1d616f11425a90b50d4ef712a508a35f936f39f8a1069bc53b2567887bcc4fcea4fd4b69a9c69ad425656255e6c383b242769ac7ea284a364ac8f8559ccc39f844b0d9f1b14f47c29e711e5573f53c2de229ca0a1253a0c6599e9330dee4851b0891e51b39946b54247ea7e15667cd636c3838cb26c2231f9f94c24b3f9091f7ba36c314f3897e6592183c25e6a5)
(br 76
(k 8 13 0x23e6788383cec519ae4b497aa3098387f29c88a1ca38fc8c25e9b2dde61e6164555121e7910e50d413fc243f8c333d365bcb646106519e73b1964b52983d0c3c9432de5a1c46128e132327d9c46e826a9e28a85bbcd1b838fd2232d544a8bc443c6c43d4e3d5073f9e4137652891247d438e9516ac26466323649d2f4ed4a32d1f8a8d72168da6d9e16e83196871e23ca3650612a70f197a3e6788da13413c61e9b91d4c889e24851142d1b48ec248e9e1470b16e51c8c8dd6c7bd0d4e146b70631ccda22546a709b5aa1c42d437a9e67f8f81fd5a49dea5b4a8bc537236b894a84f10b779a17212171183cfc21e2aa0c930f1aba1e7b8ae9b67887a6c398c33696b3f2823f6a2545e2552831b1e229682f74386d21e4d926795b9273f51525a611ff512a2f1282839fe545e2793f88896e49a6c7ec1d5f2b)
(k 9 14 0x5ba45213c441d5612f3f4b4f75b92b1c47967c44558971e4895bd04282715bc2448e22286919489ab4d4355a9c908e229c4dadc53bfd221ee909c42dda68d93f7ba463ac324a618a320c7524c878f91f43ccf24243cc62d48fb0e7ef316a67bc5364b469c84b522a4fcd390a36c38393b24278c8c50e5210fadc8d1b1ef43319ec46dea30c8fa5ed37b84da9f237893b18669cfe0e3dc48e9ef1a19d48d91b919a63dd07a1a1d4ec91ee90879cfd2315f0f46cb4a7ef7a08cf53c8915f2b13f33dee9b9285596e5120e6115e41d567184834dee8dd6c69c1c90a36089a09d613231293d8d3252a090790b24ea34d0e245573f53b545599e798ab33e560fe5110e3fbc4789e48e93f4d84f65a0e710fea18491b12179c7c9090946e6a242f39fc1c8d9a65599f2b6193b20f2321642e869d84d4eaf191d9c44646699433a869a869155a773f1561ce761ccd343d4d4ea5))))))
(br 79
(br 149
(k 9 14 0x11535433e16c9090a2a9aa544eb2deb1108dd6e328585c996d5878ff24e1435d87a42f58890b325fb41222465fe839113f47f9fabf41e92236fd06098e36ff65a2c8aa2287a4669883a847f8ff629fabf23a41ca9bf5021fa731157e8ee3641daa9ba48ff3f43f5023f6366a8859fb232a31178a6c1851139c1d2a09b7ac44ff0cf1ef314dc2c98bf442cfd31490a228ea5a9b39c1c4d90b3f69f235c85cc3cd51731121e34e16f1246ff65a64838c920f353562a3fc9abc6222acd509b7a9e30f236fd26b071ea26cc578c46924b51520f352167e9fe5952d45622991fe78a2ac94a84dc3d0b25a6aa6b0710764bf49a9fe1dc9b7a891cf5354b60f115cad485887ae51b649aa45493ae44f61ed588888a470f7890f04dc768b0b7b8813c5352171d0d3544f1455363051b5fb24a57e89348c91afdff25048b2c8aa6e3619f111728da6e1e464c526c9388db3d37157b8a143c87a043057eab2e498a2a21c8a8a16098d960a12ae8649b04ef1b7e849d9632d0e24298a2b534ca044851565a744c4ea0f7a8ac3234c532b90b99f97eab858909fb2330418d8291b2dfe1731d44412246dfb1d4452a26a6325b0f0658ebf57343033982b97ec8e0eed)
(br 144
(k 9 16 0x2e5fb231254083aa46957887314d730b0cf5c8fd3b46a973099191111d98a464959e33d23a384ac8ca533ddafd14b098d899102ed0af408ed8da5440a37250f33699eb985d0c4fd311f43eb4e163c4d50d67b06b7f899789aab79192311d16ac909160bb439a9636fd1725591b0c1559310bf3f4cbb4e70ba1a9c4458a4d9117a911849fe4ec52cd5fa282f133c9f89914d9e9b13250ca6a7858c935467c44244898d91b3e9aaa72369b699412830b27e509724fd371179c7c849fe504368eb35474cf4c5fa26cc513d3b58a8cbfc5cbf45cade4d955544eda1c264623e8da129b7994f1db3f29c3e8ca4451d18278cd4ea5aae44994679c9616bf1434ee1e14ac17f87ea951d3b47ea1276cc6363b4d31318e837a8cd352cec8aa66163547ac446a9ea7fa644f4a54450e0d59ebfe7608db167aff0d387a22f54cd050913a4f5fe29e810c5a7bfd0e42c6ac243d4c59ebfd32ed9186ac9c8fc448e91588927276d36ac3c182b92828ea7686204a59da4f0b79b2c3f4c58e8a39a82ad4f1d17253d57351654c93d8889929e3a17d9ec442ac5153c74156c146d4e5acd68673029d3d72a3858950ea5a83d4cae46292a6b13d274f13549e87a9c96a1e27af1354b933a6ca7a8ea8c264612a5cc744dc444a9e25589b5ca6a6aad45cc25e707)
(k 9 14 0x2552540895788cf4c5235cc2c2d4ed85a12192cf7ec6c1e33f454d30fd3dce743858d51ec7ea134391836bd5093fc7fc8cd313f85a1214a912844892a44b05fb438da9c464fd4545cc26460f388a129b0b57fb145599e2ac3eae686fd8d91b3c4a710946d02245572513f3e8911d63a78875102a314cf336ae616bf22a1e309918608a25097221d02788edafbf6361d4ed0c17ea128d8a794cd39d9e681060c943cbb64e0f243bb6362474f84ae44c523a7bc6160a360c6c609e2464a276902424464ea31c6c9ea06e323146426473b7fb2c136918d848b556a0a11e4915389b0ee4d98d6a7ac6c1732728b1b4549fbc4fa1726296378cfc39957155abce222e4929eb1b0a2a7f4f3e94e5abc61628a5196b1b48dfe34c9191b78860c6d93251e246d92a70f164ad5fb1f172172ed8d91d119489fa5a88116a558f29114e1e572c1085244c67ea32a1768fd84c6e861f54b0c953bf41d5fab51fe5c84d972752ae87136cf8dbb509918409f423e7d88bc421e3e2acd58aad45cc25e707)))
(br 144
(br 69
(k 9 14 0x958c52de9f233cc3565e111232ed7aa745fb56462becb27ed78dc244d996949e22bccb19e294cf97b5c64a6267a46bf8dbf414de234d2314daa4fccf16f234d96753d7e13292a32af33c98a4b2753dae106af2fc4a9065fbb426d2a5567ef195c2c0fc974bc6094a6a8a535ade661ae4642d331425386b20d33235f84f66a305fa4bc4b94c528d6b7a7ccdae4644654ac10ed8c8a52cea7a667b236589729491adc2864a237534452ad70a1274ab60afc3b4a560a46cb95bfc2964610b3154a670a54dbce7e33e5e29f2324e16f4f91c5479c2c33e6a4d62a3149b22abf8885fa64cf85d4d0249c4cc2c5fc8c4ca4693b2cb70ea438bf4ccbc42cbef32167991997b3d3a5051d44479ccc17fa9c2dda29e9ec2c4b94ac588a6a42de73f559272176316e97a7e85d4c4c96f330953386732d4a5b88e9db2f27a76b2c4aadd33237f9191e64c532137535bd9f2f262474c93b582232a12244453538afc9b67d7c2fd562acc629429cc6c90a7a9abeed8c89933d232a2f34d98b3f8dbec399fe7889128469558761a455a84ce0e71b0fb4f646ff08999bc44a906ab288ab1c49195599a0d024fc34c99284a59e84ca6ca12fe2b4914a3ee2a3ec3ad3e169512334c859a65152956a78e8ab3ec4c9a70b292525365850b4abcc539f72f05bd2551418b56984dd25872b25a53e8a2c6b79e34f9ec8c50a5a53d6f5593d4b40bf4f55cd5fe5249ea5a9ad3de3338891b4ac26e9248d0648d2b4bd2ac3067a54a709b4c97e474f1657aa6a20ca7a546996f49968ff204b710335aacce521234c93abf1e691895b4cf31224093323a4a6c99a0c84885b4c67c8e9e2225bcb53599a5491a664e9234cd6a1070b34d2314f9aaab3348a9dab07)
(br 149
(k 8 14 0x9199e9f9a6578998ec2c1512759f5d0994d8ab3556f6588bd48da5246caf8ebf4156af399063551d6996a1657a96196c45299985595e67c75114a5870718657a3613242cc52de663556592986839f8c360833a64b530e4620c2c2a8c465b331514b622c383bfc4cd0b7f833c2e4646d4a237515950b0c17fc951564848c975bd947fc9447d571529e41dfe67cb6220cfb199cc10932dcab2f99e9d28a21556af14553c9319e16ff0b29129326ebf1b8ebec12e9d46e1e7e89d43c356ca596c20ab69d94ef3f8583399e4450b9faac2acbe26d9e9d27e5959f1b7d8595f73f0974e96533c8dfeed)
(br 131
(k 9 14 0x3cc992d4fb0d3a788725c7f999357d83fcd5919fe127523a3fc34aae6a19f234ce52c314750e161cca330d0991909799f64d496ca42665ad59993525efb25ea3bcc7fa127dc8c4b6225545b9e72d9481d5863d90f4f9a9351332d555ab33bd93c4ca864a4a72664646d864d48fb561250d4b46df648cff2caaa85b92e3f9d4a7d965b2902de9f6596c4416f295965ad519e20542324d55383997c69b3c97558d52055f359998c274d38591b26ad3538c95a91b3ce120cf9ac6d8647d2f46df6081324b796ca425f6112f4f96c44848c9204a530c69aae9f35999dc1ccb526616354b523a996988ec6d862ac4d8a63591d444e69926ab57993523a9a8529029b23a2ae6b43398ff13d461cc770ea5369c2e9e4d49abce1225ad52c2b6acb29062d865b112122ad71a78a505f559d45586351ad2c3b6cd6660a12d68a96c44648ff5294f15e4b8aad3cbe810cea555cd5f73f)
(k 9 15 0x9930ced67c6c46dfa1fe132308dc8ddb0f09d4261e57899679099fc2c3f487c264613a8495f5321e679dd3f85d3c69a664cdfe1e3311a67d12e5167e98b56161ff191a64a56e2dd0934d32f51ea4ea1269b564646c3b647091db0f11d246ed878559323a94ced9fc2e86a7026646ed84884c8c60c2cfe1326abd45b8a53bbce1e0d5264ed8cc8dfecb2522631b0996ac8e124c49b262778594f286af33c978ed67c6dfa305fe10f3fd32133096a93f53d4388c8c21f436a9434c469cfd331b7ab5c33d3f34c0be67a6c778d9419f8a769cd61635467a37117a846d61408ab46c8dbc54b357e91b0ea5054a64b05fe355290994d9834113f4d8ef0b2364e87a9494dd95619fc45e71f23e97933a793348c8ccbc3ce5e19e9d2e6664fb3888ae467a2a4d44d93b118fd144ce46ff12e1135f67c6cc64cc889db2f26a88992156970e65599d4b1f1820ce9991bfc6094f26a8952a2aaf1364bdda19c40abd1b9ab3ea653c46e62325832f0c10ceab12e33c6d4b1f0675590b4e935475118db3cee1728dc8cff29467885aaccf3b9124d86294c518a65150c8c8a7aaca66752cd419c4dd16164d63254c9d2168c936a999e2ac909aaad2e149b1aad7319e55d3cee4948ad251f26a8a92d67d3d3633c75265eb110ee19e9d05385aacffa784cc6dea54455a1453d57358cbb67efb))))
(br 127
(k 7 12 0x29452c6c61c1c8da0f2d2a2314b53f68221e6a10b418794554617251fa8da1e41c3056e7d182933090f46cfd24d732915e3f96e1566724dfa42cc5132fd5c8c57d89f89330d8341049a64c3529836193c746190f49ca2861a0bdc93cfc16f457b9517ec8d061ee8da4ea5246b7658c11231b7dc64999865a9652ca6ac951d2672d9f9274cd2524e8da673552a0f11)
(k 9 16 0x6d25c99b3d234544b99e91bc44cc93936b52f83b92f3312e544beb58f95f1b1294c96a2525f768afb48992d497bb6a647caf93852c94ed13276a6d9ef716a12691985329685aca62a294d51ab2992941768b912350536c91239887116e61a0b5425e82ed0cf1aa51b293f17c7b33d65575da8ac45ea444137298cd14a09338892332493356532578c3c889316a9253241d5564ec44132d398b561e136c925255c462a4fc4e9565867f152830f768145269b0a0ca4ed264bf3f060d16525749ba08d324c6ad76630f052c9506af1a64d8529032541b3dee19f1123226c7733ccb94d14a795e6794f4596a99cd433d3f4c8cf99c75e30b04997daa475258591d4944c93a19e9155c65ee4fc192878f93c3b67e5f2bc4c66acf13f2bc24c8ecf9993f5ac463647c57e22af33c8e94a2dd9215e3ca053226b7f5ad9f450539a8ce05f88c7d6eab2222ac2ad6b118f9354455e26648cd49b67c6e2afb135324ed94861abc768a53b586cf8e876c461e2673578891b5478cd4ed0cf245867d9db1d286ac93378c465a30c5ba64c9186ed09d2adda998af2ad87111359993526ddacf02bce71d4d68a475358dbee2b0710b43d1b988f19184dc2d0f09e8795f1b52883a466111b6190715ec14548a811154995647c87a1691a0e60d14a9c556e759482bd126092985a2a2bd864548a8ce7b92f1f55a048a9021463678956a59a83c54a4a5264a56f4f236788c39485ccc4f14ccbc2adf62ad864c4f14cc7c144ab528fb40932af8e9292e47f2525c9515045acc6372f252a491ba0c3ddafd))))))))))
(br 103
(br 97
(br 86
(k 9 16 0x8a89ea72817ec5c2062aef1372365b40c34464c14a8a1435de18f131564dc5c698874de3644dee22ef72bc96942c77dc541e62a272ab8b8798dbf446c2d8ef44d2b3f8ef51cb6c212795a36af28d430d22e63843a6e79b891b4dd13146ef60c2503350c21fe1a7787ec8d8e0c789bdc455a68dc1c8b9defd15e44dee1fc9ca8cfd69c3503290d31fca31ee69a448d94ac14a8999fa519824cc6d0d548fb28c7eb4ca17784d952fb3f44c68e26e469963c74699f644dee424f77a8f53eca32567da36af13655bdd2a49c69c6c2d89b368f312d40c4cfef78683b90e7d9177bc6c93a361fdef0d27e9a85f4de2a137454d52d41cfb3dd8a815488dc4c96a6a8acac0feab898256374344d36f70b2a565a4fcf7a287ba066a153378abec26cf234884a6d02f563c4489889a04c1778899f68157913518991f689a044ddf689a458e2adfa44d5b17e22b133586b47d2c4184d62a88cdd0d3fcae4e4cc4987f4d5564dc4dee28c448891d4a2a91e412a7b1f41f495968a287548a4a6f153cc44252798a84d92a799a8a1cb535889650f3353f662810955784aa9c93a328f51b041dc87268fd4292a1166a2553744ca78aa4636f9)
(br 121
(k 8 12 0x339094352e41d1643477c744b9173563af44d57a6392a44d0d41ca177889d2c8b46d1e27e89c6d3646c8dbe48d91b9aaf4ef5fa8c25622142d38688389834d334acac41a2e0e2429512b4ac6c8893550b1df6af096a43654be1a28b2d4344a937157c87512af911b4d98a4a8509957a31533598e8578898d89563bec439163e48d4a98a7723646d46bf22a204a1868898e2bd25a3cbe43895589a06369b9a8810a71504cc6d46bf236a2a2a9b0a7bee2a0ee5145532951452888b3293f4ae5ac588aa4496120ef92c2477c56b21e3071022851e256958dc544791626cbf8d9e3099a9091cc84a3c849f689c6cf18e88da429518a5f936a98883be5e7b92f9fa6c4865e8b121459154843fcfda72b0d34797e12e7722c891e2754dc6e1aa5)
(br 142
(k 9 15 0x11747c538f62fc509524254aef45847be43e6b31717ef755ccc86886b4ddea58a523c2961aef0952848f69c1cbf45877bc4908b2bc67f0d07554b1d37231173bd218384da443149555c85f21527b21a63a6c254a13ba2e63aadef1314a0aba462a90aadf215255d5658e2a2ae42d383cac7c8549dc62be626434f944d1e1dc892b70903c479399de86fd1434dcee1e512f95393f45c434de242f93f52e3f58f434ac486aa4c521246be7bc4d36434f705394a712657a09e39d0d52fd14e24d114c9520ea7129d22f95f84c8ab2aaa748be42348f51af42851a28d1229c9b48aa45395655f0e0de4d54945cf2a7286abaace655c76e1c3991f1751860a427357839abca327a5424521af89acf49511e48d3749ab890922c59b89aa844a91247b044d91e914e6b68b83c6c4784562e32cdcab579177b8fd07352a4457cac4b95f2112a4893531497538c557be446838a9ca19a850a5d360e6a77eaf418a489dd2e3167212e49922c512648a84a72569527aa636244444f248a54af08dcc5114852aa921290a2a2349b8da858efb)
(br 149
(k 8 14 0x9aa3686a2c44d0d4b845c358e33af4264817a819d02d38384892a3ed8e8d0ab8ced383a1a819a8638c78dbed07768629a68118a8b31c63a844591b63a447a9074588aa6ab2c6cf563a56221134551b62953698c54546998b6588a64909161c44ba052169a544a87f26e2a23cbf26e3646c9b255a6917caac4cd1648422ccf156985e8954bc6df634c93a3669bc61aa511552c8ab1ca28ed48a4222290d24ce12aed1424ac458f1b7d8ed10f3526a4d51199a2c22c9b4366a2acaba6e22d383883a2c970a683b4c4d916147a2a429b4bc6c4b907458a2a6b07698972fc958da44558778d97e677caa47c852b148aa429583850c445092b150f9628874ac6df64ccf92228abec9a8909029569c1d06af)
(br 72
(k 8 14 0x9b2228bafc4d5522ad8f130a98f9de48422c9b91bbe324e42fde33514e55ca62e23ca71529b2fe36fd2422b641a2e6614e55ca51114e5494a44d5735698459020a12294a46dc5591368154cd456e6b178dc1c90a2e45c76c8453c567e22a7e8819aa23170529029717e679a84f19d210e63bcfdda88aa6362ac8ba5a8a839c6c4da045faae6aa97b88122a8dbb44dc447689588aa58efb08dc1d19479555f8fb08b3bc6c22c9a9c636bf226639130ae958da6d524e43b63689a6c1c636bf2366989bb1a55564cc89b4c454b1cd4f20de750bf1dceb350974d946aa454a3a6a75112069aad0ce6958cc6d4ef9)
(k 9 15 0x90a944dc8c86a1290c6c4da042fd462131b5387ea1286b1d377117a2f54e1cc4db1d521de8f3c54a21a639c45591363cc4639135584ac1e372111e23e3655b0483853af636f11c907232fb11e254849eea95598f1308d464e20e6478ef07608bd78c6ee223c89a3e90a369b1134843de2683a36714daa441c9b8989687b073c636a311341c90c6d36479214aaad03350c11368117e7dcfc46dfb215483dd368126693a3c8ca431b5e834d4a8f089a469b4089b47a8dde2ac42536a963bb48991926cbf8d93334c486aa0e64cd16331b53883a267b12189a6cfb11949844cfb4b9dd2a2257e4654e48490cb5371b54be47a9525287a9fa869c4813c5363d4fd4349746d4e204839fa84c8eca18e890ef45d4e44bc48d98e558639568db8907789c45e9de41cf53c54ec10ab2951e226bd24250de2a5226b891390aa536819a89b2370720eef18eab09b5ea94838426468131c90c6d36a91a6484bd8da9dda304ab0f260a9c89a360934d6ab1b5387bc4c1448ba0e71aac6d36a97c8f92ac12efb8ba949a9077690744df2a90f98990746d7a558899f71752a3c15663bdcf5898af2529ab4c8b97a44e6b1b83845521409151568d63cd5f6a133ce42bc242a583a2c445ee4847cabe0eab9988387ec1d4a8b18e9b9182f55e7b1ee63a6c7c9ee63aae261197eaf44857a4fdf2af3dc4452a5785ecd51150b1df683))))))
(br 105
(br 92
(k 9 13 0xfd0509233555c1c969219a9ee315357ea6c13af13a91729e22445210ab24e1ea16a89722e9b276a76484b935355371709bad89b6ac25030d129476664b529475323dd0f42e4a44d071aa64c940ef071fd3626d0757a66421aa64c961a1ef2b1571325655c1c13a64cb521839fa474d57ba6e2e9508183a1a2344d9d6121949512b49936539d63a3dc868ab26ca790c1c868819a89b90c25aa4d47545c4b5aa0f34dc1e6b0929e22a902372d88cac1ed5e23d5713106234f655c1e6643c98a42485ea1be3b1312d4d9570712b96c45324ac8da4c838d6af26633a3689a0eab10f3f51d6287ea432f46eaa9b8b91720f132770f08521a75aa87564c6d4ef922e7ea1a4d6123f50d1494f6369ac25262125b2266b26a41d2248c4b24e3a5682995b3521a7564c6d4e48446992fd1e30d1354686ac84eb0712d8391d7ea64485f23c61a4a464cf5fb170f1484ea24275242819ac2536ef)
(br 87
(k 8 11 0x1f50d0f37c8f31e678a564b2b090be4fd8b9150f987a644453f250957cc5e569b06ac85354f90908d26490a065695127888d50fa819aa7dea1069d08340a7c359560d641c85029521e64a5646d3e8ba6df3130813c66a7c84abe4254d72b4c80c28141cac4d4f6a907b4e956204ab4abe66606ac8536a9848ab2362555653064a8451ab5024ad2a6b13222a7f40a3a2524ea055a4d49092ba4c55929b8bc1c85a1a8395a87887a2f3b11a879931b7c883c3d52a7)
(br 96
(k 9 13 0x22e953bc24e2e77ab43e4ed898f97787ccad2647aa44de160a68323cef928fd3e5131f2ef8b82055b351061132dcd51ea58491b2848d85b89a3dda9f21627c6b8f8f98984752945c84f9237178390941c4fc4c89be51e2671524a8bbf5091e241c45a951e41c8911b7ea12ad40cd422e0e15b3345d0329212ed2264abe5dea313583883cd4ed5483bcd44853589bb53e1db0f47c7c93f130817c8f94691d4ad170762820e89cd50317568ed2568da3e17e0e3dc7ba7e273523653e0e3b626f947aac27c2a66a11707909551558dc1caabc62e758e885a36fd20f210839cd2a3f48ec1d17171e227c6b8d8f146c8dc2445c1eb2ef52846e2e46ddefd11e558753bc4f4da1b5429f8dc25da42c7ec6c83c844a51b7e8474e71b83935112fd41de3170358e71b9a91714a1f68a16e771b7ebbd922ad3b27655c4c1de6e1de260f3454e41e4ea48993358389513e54d473ad1464c544a923358cc6df2a7)
(k 8 13 0xf54c94e9f09f50a2253c3428e2653936205fa1714c502a30fd1fd024b5154aa6e0f171172861a46c1fd294dc5dfaef0fd4d827622991fb174f9de3c51f26d130ee339593fc1c23e5645d2b83a2c4863a20f21878458cf070819a9daf795a5485a268ba2276887a26ed13689c45329f26e21e6746c4aa6c8f959111179ca1e818384852a4fbb42426795a1e4853e8189be55613246d27210917e89123a48a2e0e2449f78c5c246527891d8d8731226b23a8b83bbc9da0e8788f2748793eab8993711b0723a8789d1cd3e9921e798dbe54e1ee2428183cd44ad134ddee29c55c5e0f1d25689a0e5390799855c1e2f11226ed22644d1d46499cc63622653d4477a062a27b17256ed0978991f33236a788846dde839134d91b539d4779264ad135599c77876a26269f908ab29c44e42516629b87be552c5))))
(br 121
(br 69
(k 8 13 0x136839f6474f977c545253732c443ed2b90a0e3ecef8aa121096ba0f3509d6bc7483be55241cef1358493383b5d46c121a7890d42daa35471222c5409116390b21a88a2a2232522b4f9f8f10aed5205ee565458dcad362044ac842b9020817ca435f2fc6c59d4f9a92a62b1df64a50d242f114225642d518a1c5494d93341a060e3e44c9424ac840e2a98aa1241e42d512b88a0ef124292a571b1219da164852595890cfc84d5e370d6babc26d5192848d36f1a783f9528f0c750bec24b219f925a7a6c137599789b27c8da669baa4a19ab5e1221a9ac252126b338390d0d76ac84a524253e4ac924a3ec9fcac99c1e4365095909821954226de31d15e519073ed423549bc6dae4852b4fd1b4dcd616bd)
(br 125
(k 8 12 0x2a4ad21254afc7c89d267095e9353d54b26a88cfc99a7e77c257297056cd43baa4ef4b856be44b8891dce6a91455c92e39bbd2651c51521549733f0724e97a974dc6c5e895a7ea912b40be62a2044d90739a5417a42d1140cfd3627e9b4aa741074695333b394b95885a6e7eb99082547b2429bafcac515214dcfe36af2224d41951f1512a454951951f115493523a9ac2477c555a13311578b90a12066a4cd3b26b3f8aab4103154466613b119fabd06c7)
(br 132
(k 9 14 0x6babd03350af6a8f19a9351eed53ba6c4753626cc1236bf09b8889b235aab99088310250b5c8da6c2366e8d946bf0bf51906398bf21683788bf17f3744e36c11aa3aa361d6160da40abd360e48d9d51ab99aa7c4d52e46d262e60e4788da8dae4543fcd48da1a2942a94a46cd66ea35f86aabc86a6a6a97e711ab130811d66a485aab94daa45489ac4d2e112d7579250fe224a3354f857a3457cd52727e35cbf4de6b0b41849d35409428f06b91a3653d3785afd464b478943394f491d44789421d5023d4c34925e9d8419134e9728dd94d5a3c84579ee44e37350d546e4a53d733f4daf42f64a7a893ab4a96a8b1c6e6a26aa11ea9aae493a6aad418479eaa3152d54445091b5c8b9284ad419473589b1c4ce4a28e364f58246c51a8440ab45182057e44a8e36c113e4d89f13d8da4c4ba6d02b99a809326d4b1b5f89b13d8da4d732113746d465c86b63a863a27ca126663a0c26b578da6c4d5026093550a8d7aef)
(k 9 16 0x10d49936f71154465620f453d886bc44468b154dabc868779ee2ac722242d1117b0d788a910250c34c7182ef8aa8c838af15f150254c28131d5f1195855656af12157af4ef85813b2b6babc8da5677ab50f2362b4a912aaf15e7d95c45264751117aa10977c98e12e63c55dead11577863c451e4457ea922a31e222f4a983abcf641c237115faa48388a9f5aef908f8390b5faf4c718256a0e20e16ef51ccc2e4bd4f8f75f8f73588aa23273dc8688aab622c722333958bd2fcac9022e6229f85889b1c6b24e7b8a92bc4092a54bdcc78a854b1cf7868a925c54973271aeaf152c788cac7c98e3e4c762895b1c629dd52435df1b4988392147542bd1de3be360d73f27cef85afd4628b1b484f71eb0f12164c2c2fcc98591b7792154c34958f5938bf85953110bf7b90735d5e2fcef5190d12d456571163d3c95a4277a1e15f218392b17e53d5aef8a862be45faa415262c752d95b1e23333d885a2b3f10d5693f434f15e82a9cd730f13e17a5cc7cef39837bbd471b11d5e90f44df225e4a686b916c7f869154345697a4750d5c96e56f712f4ee4214388cb49dc853e48487a375d53e7e3c43f8f72122a7b96c36a42a2c6e56af4da648d9ee28d1b7783bd471b1e250bde1a0f786a4c4361e0813c4e70d7ba6c8d89b878d5445ee9f11b4990d44464a22934e9354453ec75c846e1a8793585a7c8591b2429d879515a450c3dee9b03bd3f4dc6e1a13a9b8789f3be16a35e8951427b13e6383261a88b1c88cce568312b88a1686b5c46cc646e56445353567e43c87bc5112226ac852a2375112b8dc857a4ad3f43c90a6b1b4fa6d5f25))))
(br 125
(br 99
(k 9 14 0x26b092567a9094453ab923a454759a9f28889ac646a87524689a066b091134ce6b151324d59240bf51ead1927ca3a0e27b20622484814452a204156328ab248ea3542af23228a9ac6592267198e895284c920d5e8b19220e3a2271d2362a34339a26c90f61ed02835783ac5c46d2246ceb5309abde2e18e374323a4891128f1b3ac8c4c8998e863155a3c6c533ac4d5213564c5ca1942969931104cd4592fd096a629cbb62e4c52d88a3af72221d66a8ec24a3a261d4afb24a6111495da910eaaf911a3c74489454d51d3c93ac931c6d7247496c4488ae48b9358d85866b1b7798c8e9519a91b7791b4ac8c3da86830c998a2222b314b5324c52d1478da2b3540c4d5a9b1112231d4a942569171214a9431d0671d52a28490a563a56c468650c8e8712a6d548c6c888819c9338eb14445228ea84ad318752444863ac503ac448cbb4d5489438ea54e64cc88a6a8e850c7417c714dcd68f1b8982868f1d11540be429a664ce868abb44652a389152b49540850ddb194552210321424b5c5543352664dd2bb18a1a1c4506ab)
(br 123
(k 7 12 0x11d055d450649c5426d5a579571915e5691d4449ca05722971d324ad24a7ea6a81498c53f53507348a555646c912ac64abd17171fa1cd5e3b51d5f84d51d7e89aafd2273048cd632246220e24acd63b3344d56474912227ed0c628ed475732326b134d88cc748a94f52e3b1715b3549aa48ca3a4659244d2b47536bd)
(br 141
(k 9 14 0x7ea42bd27eb91522a4ef5f8ef5e945485727518a548f91db172a6ef2233f5ca443bc8116590a55723f49f93d8bc857ac9152242a92454e1031135448be44ae8f1d0c548bb5721d450c757a9727e7e91d326421218b91754d7ac939a26af1fa31921899333f44ac84909534d89aa8f3348491b198c7ca43134b83d936a923a95578b90b9549f24a9d4235524852b1d1524fd362fe6a6aa44e6ab15e3a8ab0fd9babe3a6484daa44893f45d92a723a17d8aab3183b54ec126ac52427e8af29cc515e6d09efd9b8aa9fa3e58a77cde671d14e629635fa4426b331358cd4d4e48452a9d5ec9398c50c558e427789bcd57b1d1822431d2c7354fd7e911355f8609653526d4ec991a2c5c98a1952a548a9295de4d4f91197cd1c8b89ba87612435577c74ea17e26c635cbe4a917eef4885cbe45f8955cc5cef648fd15653b14bf14e14f1d6297e750f94451d1aa50957355f98a9112a538a15fb25162e490b147c8a922290a9d8a750ef2a58a9126a21d137c821c962da45dead4b87e87190888d14fd1129115f8ec8552c51f24a8f9898a1245dead0f945c8ebbcca3e517122ef56854a452195ae4ce22c3c91238aa488a429526a8e9f2958818b854cad722432b4a99c22295958fd8b88ca6f337cab445840a6f357cb255e93)
(k 9 14 0x8ba5ea1a6c848ed4451d96c4c6091d5e91717a90a2f1d5c9cc242a929d8a56972931095e911425722b4a605c92b21b194d563143f4c14854e75244e62947cb04b910b908732e5fabd4189ccbc36921628bf488a7649cc2958223285c84fd5e956830c55489b5e8c928a20522a95f8fd4254f2345cfc2e4ad11f1517256c4c2b5df094991147476a3a8896447cd50920e5c88f8abe5561f28890252a743b5de2b5f2c11f2b912f50caa46477c7612475197eaf427552474f96095a26a8ebe4ef5ca4c2997244d1e15a531cd2a29c4d5724a94d157caad2e23a889948ea748120e4453aa708f8e90723d4a3e42764277b254ec125609d3565ea71fa8f8e992bd08f3545564247a763a11f1d13b113552227592bf1113a922478f94d47ca6b394ae0eab45ccc2b5022a68136841cdc498e74b4fcfe2b4f94fc4fd072ba29351065395af90ab2066b079991d2f6122328eaf4102c939927177e8813b4f922249cac3987310a39a555641d334594319d271d09b2aac540963256a54a85291a38ccc2060f635e92f2c6a9c1d168302aa74a510a4e885cfd1739a6d7a28649aa68ba269b4084d9cc8145b2642af))))
(br 133
(br 81
(k 9 15 0x44d03171254d90613989ab492a269b8b89b192a726e834591d2b429e8689a0f2114e4dc5d2a226812222066a9520d3eaf064a3b174a921359214184a9527503ac5d2ac953b0441a4a212ad22a7a93578b262e3553529f1d26e4e902475314d5e2c911d3269e4ce0f2123a275930d459352b4449162ac4891245c6ce253c755206b9f93593cdc4d64f2508d93a0d3ebf21a41d4f4351653d099f853ce50fa98bf4f878a8446cf13891b3c4c1236a95386750ce4538d53c62e4589b2fc1d5e2a7b1c749f9a845932831e21d6430703fc5ce24ca6c3f89941afd4a4fc9ba0e49d7f3349449d7e8b08b4250645d1327e834dce47a9174dc3d0247c78bd50710645d1b83a844584d4ae3f9c478a55138ba6c2c2817a90d53c496a290995fa0ff17106474e2990e29ba2de2bf13a8d9ea235fa23445a55e2a764af442490a52f14cc5688b2463b3fa795352c0de914263b3f4d890b544249952c74235aa10699c8433bc50940cd6c62043c51a2b5033517e56a958212550ce450c7429c9b9c89ad8e3af124a8e8819ac257aef)
(k 9 15 0x20d230a75e97e531177e91d23abd848bd22c29c5c908b92f4c97e8bd78a9c8e91d5ec267e9709f53a4a8b89fc26460a29f2a492881324f18ba3e27d17838c945d0977ae429dfa8f93522f436b8b0cf52524b4577af4e71b22e45d5a495210fe1eac939c5d725491b25c294862da0c84c8c989ea54d5d14f43789cd7b0f22e255135492320d7e09f92c3414d02205234ccac9494339a27175c9294d44b8fe43c9f39d0c4f9515165684c8c1329fa2c4d7af71354447b4f88b27d1754d921fa90a37536b92126a326435319210339b1c5e0e2a4bd21e2f5933f21e6b8f164892b24d740c5c9aa421864a9fa190750d3f10f3de4b2b419212568bbde26af095ccc912c9431ef2b4f8a1354509e2998687317333172d5548f74cc45c847e8837bc341af33298f555483a549b172d7398f789c5d0221b8912a54d4c22e4286d9426c4dc244d8ee9954895a2f3148441abd2a4cc90a0d171d17e22e5612e4594c4a9ce2e86d654a21e15e45a56672b26629c8b4cde3212428d9137bc362225c48a7246dae0b9a7a6c8da9c45d5ed7b1827e37250fd4852a3f4f15cc5c27e36a7a19cc22d5e7ba0c236428494b7bc4c39a262fc41c1c83b5d2b4584b94c57a0c6b9cd2a41cbf35d1354cce6aab))
(br 85
(br 137
(k 8 13 0x1214d5ae87aa419642136af28c51c6e6a9f1da3b61e48454cccfe48490a5411b354acf643d393faa44266a909218da7d5e2a411e4ac6dda9f090d2e6b1751c1c4a857a56663b61e20484cd490a12d54458ef51327698e1ea2742352a4dabd321aeaf76d2e4231d2b35c62a749c8a74b946c112a6b906af10262a3225656b066b1599853ce50d0a699a044fbb61e18e4655f8aa6a7d2aa4550d47526514af98b1d88a6454d2ea725643c62caeca26ea1c75354fbb636f9232629332466a23aed09192cd53e475355490f21f1b0814d96e1a23c23e967f09ad451e9112947cce2e53d3354d174748126e18b1d99c4414f5de567d99cd44d5364d5825157243c26e9699a8b1d2a2a2cad8aed7c8628ee4199c44456cd6d65309b2d62868e7792c6d8ef7)
(k 9 13 0x29cd74ac8ba6c4acd78889b8ea6b0d1ae5fa2e4d61a18f1f13e63cdc4d572d776c241473ba6e5613292c341cd23174cd7ef72520d790c266a2bdda14c1c572ed24227d1776abe86434488914fbb448a43170aac55228689f514919a93590d4ce6048cd5521226bcd52a730adcd672959212422bce3356ba2e660c64a916152459c6133510d4754a4dc9515e6b9c66b170e24abb547071258b84db1c50e8e6bc8413ec19e95935e4a35e4317768a1a546ba052131e522fc9b04a953434deb25c44994ac1a4c5cc70511a452afe6e24ca53b68683c863a2fc5492b1d1723b5360faa95fa445fa3e41ea62fd461365fa351729c4a94e4dbb6869f14a4253340ab43b457a06aa122256a2730b9254e6a91225ca7d1a204b978b5e6afd11d3157e2765344495a62464968a36588a523163a934c85fa0e7317ea3048d44c5958bf454c59ba4c4a6aa62d0e2e15a530bb92d8a5ccac116aca8a5f4092b2b66b0726ead89795a3e6612a429443191f41d43998852548ca44e7352331111f4b875244e624516935389ca560e7370e69511643ce67183b14958879ce0eb91462fa768f11a21f433b87383a32a720e43cc78f84bae65643cc7a1a6ddaf9))
(br 137
(k 9 15 0x76c8456a42f9424205f226a9f84864be49593e64c1e42af19219345245217c864d1521245da848ed05b08176b25f3450ed7ca0f2157c6c8aa42538bd7a850a42f5848b921250af42751b5e92946d5f217691b2e4af0a1c853a51d0d51636a71221525ec6caf90bb5f30f2362620ee3cc7497a8f458d94590897aa4af8aa65177c8b921eaf45dea276a3bd4d544451ca93a93e2055b3584b1c7ca2e5490d2749521a6aaa46aa7c4acf6811479589ac94ed4fc6d5e474a8c94a8bb494a230d28a4a53176be44e55147a87175c89ad44509fc4fd1492a5251492d249f50c3d7a45c7d08638a648885e8ea3d5032b9aa86531723e4d52f481265522042da655a8f126a38469428cd1e4b1b63bdc0c7337ca2e15a6b937172427aa541db1b83911103357aa7c44a1a26c892b446a56361364ac851111a714e8ad20c9ab5c9b40be55e27c3589f8dc1c45d9276bd4528ea4250211f078da5226b472370776bbc23cc651c3dcd5de8b83d864ce4eb1b5391b2368f76be58220e7aa0c7a9075094f4b1359c89fa5c24304a18490d23264d15f21433927cc97ac9c304f641d424654f0f26a77885232649da950e26099276a3df228e633bd354244d5924fbb60f1b09d3a89d3e59207d3d50339849093b477c749a9f2c98d9234a42bd4c92a124a5da6387a6d7a26509119556362331b5e9361de6f45d5af915a4248f2b67622ead14240992af15b09358bd45d094dbd58ea3)
(br 119
(k 8 14 0xf91124dc74ad2529aac67e89ad8df245cd53e42c67d4896344cd53e213275681cec717069488a90934595b37a44ca1334378bf4539324562ef914278c344c91a4f4d3098eafc84a0e53871212814d9424f84da647121a84bc483a12a18eaf4949da4d5173b53e4d52956822503290ad225025293d2251b356b856ca45be6735115ac9599ac5c4a5354893eed838a513eed13e4f489205ae56cd61223ca73b45fd8c3a91f3912a9f1179686f2062a9aab5f2c1)
(k 9 14 0x464d717a9b14e26a716b84ab5d3629c56e2e9b5e892a6d7f0d0bd17b37478bd4d83aaa4878eabd5397e183353b5af0917a5684faf4c71253b57a63b245e8c963cdd1e1291857b2510f5e90f63bb5170ad3258e43c5464ac95ec7d3623af10ea2a5dac10a91c4f14d90f8caf49b97ac95389a8a50a295908a527c957896142494bc44ac8502af23a326420a246aa492a7e6a1cc56a7c64a6a898bb05ae35d1d24a9ba4286b2445d928ea6a26b3726a90c951a9f1ae0ece60ca752363a23c891c54aa90ea4c91d3892548442bc449535a89c592bd5fbf42549c92aed08cb1e664562f37478325dabd04aaf5db1f4d82144d9d57a6095b5517a8d28a6092228a958795b1911a2b62a2f4ad3a8892b44367639c649b4ab254e4dc2249b1d94538a649b95b3a8e24de2b17122468993248d8a8b1cdca390d64ced310ae2a4e7353aa9d7ef91521bc753244895a54c6364cd5f20ad11a45b5d53351233a8fd648c99aaf4538af4a95a6485392ac1324ad9abe6662fcad2431d1fa4dd3d4e61a2863abd0c1458d711a45b055217e8d4f88f26c81304a15ecd61223c3aa9c94a62951393a9314e5929b4d4479822f4c13254e2bd2af97690d12b1d13e4a8c60c71da1a345f9aea92524dc95a883066f1d486aa1bc8aa528123aa509f4692247b2692234c99ebf4528d72b502648469226f3254e47464abc76af4e22f4af4aa6c102716b8a513e8d15a9c88d285ae815784a93e730813892c204e28b12a35ce2636097a4c420497592af3b1023052a6364cd62f07)))))))))
(br 118
(br 85
(br 124
(br 135
(k 8 12 0x22290a6c24c7f9689316a7f29e434310220653070a2aaab9222c540cac9d8792454e11e5bccdae1828f18a292c147a0656d32768c83bcce3a1e462a049129ec194826ca71de775d16b450d3388a7608af315034190c4c5c91d4b5294a89513e5052b132f89541c498e24a896c7d73431594a8935ccac5cc4cee4e4a0c7c1c6b21a6719c8d3a2caca2a8313478a99a60c5a0a54b949cac9d93b506a71f18e4a8c74e51f10e932f8acc7d3f430b594849ad49f90c4d36272a0c7d132321ce429cd0d4f1b)
(br 141
(k 8 16 0xb6c7c50d4eff12e5a9468f2625482fb14cb4089b41ce2671720b2b52e4be2e422298ad4fda5a822d6b297163a1a822d6b2878f8659354a97287135b0aaa25ebe770979a96414130ad52a0ef4162972677f89755c60952629a7451fea2aae5b3f48886730ad51f2b2aa839075390731c5165630561a1aaa7729dfe41c9b579134ac899a7374e51f1d1725389529c4e536c70959fa1e3e10eb918ecb2869fa9dfe03a9967f93ea254e8b2b119278810c6756596b5509ba9986699473947a444dd9626d1311ea319647936d31721ea9b9f59626ed3478c734d3643ad8469fa62895316871d0f24098b4109b63a2644d475b3593726a2a4c59bc4dee0c1a1cd5418f89930446919234ea912723e863a19e54e9f)
(k 9 16 0x8f11f1f41c47d2e12e9523e672b22a2325d56195a5c7f16a8c8f29693e664558e31dfe28c5fa86c711d4b98e1aea347cce2e47418f1d88823e3b1f8bccc96a8a2668f2fe2e154958a8b091f33246332b7bb2c8b84dcfe4e63f636389529e7e2871d0af5ba868323a9527253e3acb9984e63e9bb1c4b95e5397e2fd473f0c76588b12e3fb04af47cce2afb09f11f15958c507f95a6ca712ad7121a593ecb8bb4c6b8d727c3fd268fa5c959fe961fc7fa9f1d116d79984dc74d757846c74659fcaf14e9f6988e9aeaf05f2bc9aa7d2a27d9647caf4dd2c4fa56d310623ccb53e3a1fc46a3e566bcce2a29731169236929a89b1de960ef4f998631dc62a2c9fa2c7426b510b260d151e5154b55d3e52c9ad4462d15ff2b7bc4c94a660815fcde2a1725391f4f2261fe869b22f07488a1a0f2d0b5d549b97230902c58b8a8cde27312862fca79b94189c853e4a4a8a8b3513e3f8ff27d2a6297f21136184a7bec8d3051e1828f2dd7f1514f2d4be19d3e53c8aa7b57478935f8bf3149f9cc5ca7c4d91eb53fc465703)))
(br 96
(k 9 16 0xfd42c752267dc943ba0f35212f509ca5c7f83890a5c7f7d87bbecd33bb144e52b8fb2c7b94695afc44e128791b3de6a43d8a14699b2dfa8f12b3162615e9fb15f63ed13226ff5391d2570b5f857c6c838fd1fdf6c50fea72728f21695afe2e8b0752144797265a34ac8f729e2e2e4cb122a7a1bf44290743d2146b16364ad21092bde2e90a343dd0f95a42c50a38488d316367bcd62657439d64495394c48a22b313adc45fa0420dee87cac488ea4284897542284899466b20d1b3518a658cb4ac87d0d064f54e5fc861607f89a847ea1285b2c3de26226f743ca3a3efd95a3c44d0a908752162ea769a7c3ec419f72b13e2668d41c1e2a7a889a37351ee8d88d9de1275087cb4eaf55c8116718e91396c1c47438c852efb1ee27c9722c938d9a67724289833cae1e83628a793e23b337bc4c9b9397da2717236283337ba1e3ddfa18499bec3ea362b2b4784ce571548499c740fe459d66627d464cc95bdd070b5faa424a9abde261d4a93f6362a47141d2b44e1e42d3f13ef726a7e93f1b23689c3d4e07f99a0c44dee8da7ca3a370f508fb3fcf726b0927241a564fc2c4193e3dc971fe56fd65af4314ee5394f3dd1e4551322a90d1d0623d4f26a4d51f0748892a2a485073727a45e9e10b2512242c8686a726e96a628a87923485216819290b90afc9a8fd8b94729e2b0711522a62cc68e4968211a6b29e6b134f90b17c484eeff1fa359255c88362a7c4ce4a7e8fb8aa3c2164ce6a8d8a89342e42bf95890d0c14f21a7c4c20c7723d032b25a0814190ca794c1e1f03)
(br 131
(k 9 15 0xa347d1914715213130c2509221fb4344ca340c6ca3a228e82cc5451a731f7d89cc745092a47507158584a98b191af1518b394763607f8abec8ac2c57a13132322c29ca0c9115ed78accc8e83bbfc5f3a8af2d5ae3fc5f23d220c6b917c4094c3f50248d0ca344d3f1b9aaa41868b9f8950a18aa227f0592b2bf8aa2e662b31f0b9286c2a8bfc4b8ce89a3c99889ad4ce122c305198ad52e474acc7c21ec2a8bfce695286254a3ae4e689a7e3687cac4b95e849fa102fda189ca2b0b51a264ac9135e661cc98ad44e5468f27242e62262b519e8651a7c255ae35c9f509715553940abe371709cbf496a6b09409294241fa676b88b4fc6c28c7f94c3d4222c8fa173f2270912e518a3478794fc6e62bd0819a848a9c8ba227f9889ac6c5090248c545090298923170af509022dc9a9027f48ca6aa27c7f21296c6c2bcb589ca494838906a90ce2755e9596c44478fe15130aa48126aa15793f15a38bf16e455114f89accc56667115f9cc8aa8a489157e99c102bf8a88a964a94c513889fe565252b4b49585c92b4f5665b1112a3f5424883fa6cc540ca61f03)
(br 138
(k 9 16 0x4c91e9b2fc899f629c95a3e2e4ad7e8b13f1aeaf8593f2bdf619c9fa5cd38fa1e2168dd8d3305f69b5d0f14f7d8a36babe2e34c165f73f0ce699ee46d211e4814445ba452f1f1161023c923334b9a67ba3c5bc3e5695047b4e564dc4acad358d87bcd626135899356b936af2fe169f0af8587bc4d2b4189f97c90c7caf7d844d1f61a0c57bed4246d133f495c2c95bd5ae4647ac5c3dd22888610f734ea2714456b2b478fb15f3b07f2bc9f8991b3de3f351f68d9a71711ea39134b95f8d91f1fd872b4d8419470b23a3de56fb5faa434cb721e4fa86267d843103612c3130b2fb53d1e20c9f2dca11424d4fd4882566a54a4471153115a96e8f958aaced4713e27cafa392987c4c489254c53e87d3c3f89fa7a1f2b4d8a91468126e9f14f55cce2a4a54796f2b5fc0c43e5646e3e12f1f2bc1ce3e8c9ea1233340e9e5f7d84453554e3f1b23e2a71f8dbec27d0fa789a93f4f43e57034d8a306795c0d7e47c20d33a3a7295a749523607fa8859254c32b7b8bf7da6426a8cc7df67ba4596c7)
(br 82
(k 9 17 0x1498891d43e831f087d063e7dc64466163f5118f9197db14d71ee1ef0b8e9093f63ebf1fe2831d123197b8a5bfc46e631f7e941123194461e1490e7417e889a667ed05ef1d0fd3889523d2319445532b10b3ee7e4ae3e7f92b878b727e879dd464c430ecb2b23e959f73f11347d2b62a052e46d3f34d2220c815790b4cd0f2267da549b266879dc38889a168335cbf2787516a711cea62176308385c3c4d92b1b34e5642c84ccd0f12a62c6cef7707da0d8a42d7e1cc7da57654acfd5244d0b15e216599fbec5090b6b94eff45c847fa167b8a0c2e1e42cff0719ca664ce56f70e250c3e322726b8f795c9492c3c9592b98c6c5090f4ac419ee9ccfce3197e87919621f418f90f89a0487a86121fe195fa20c5f9364192a510a62fd464199616810fea11469f86bcfcff8d92b2173f879c642bd1422451e25671262791aeaf4a8911364a8b538c84958d79ec45521ee4acd77e8d743e42989c446e1ea15e91b17d16992d4e430b26292bdca48c59cbf4479965fc25031713d909251379ec850623d4f488a1a2721081a7c961e0a11faa2a1e7917e81a0c943fa1e1ddfe5449d19d7f2102c9dcbf3996ab1a9e98c465703)
(k 9 15 0x2fd2b3fd0f1867f84fd0d4e10ca70b94f92aa334daf1b121464444e7435394318a3aaa519287215f87ba0e570b22250d2913e87c954e444889fa53cb5859de570309126afd8d895c2e421524958f472172b888b1a544aa425914e4a9d47ba0c910b241922c78cbec3f53e09f6bbf67e27e264fcc746df62fc5392a254835ecfc4fe36315a69f8588f25689a7c4f97ec77b82e656771134d9fc44e8e95911a7a3c9b90ba78952e483959372134789a7e061231731c458b1c5d8e2549aa2c2463ec78dbec2573f459a64fc909229f8dc2c699f634e1623e23f2b5aa542656ac713553a164d63e9f8dbf455d224acfe5a848a9c48bec8596a42d2b2b9f851d36244929e54f4344ca3a172b4f9112424856a3c9d45c92142d325a90b3ca7c316229099c29e2285a469e2341e4674fae49593e995fc0cbf311f64d44d63229c40b2e7b218590b22ecb08ed3e42fb998409233509135e672189889c3c84c7c4e63e96a5281232466164ce3e13e48bde26136a911e6b9c48f9ae811367aa32911029f8dcd42829ac6e3e11d7fc6df6c727a212812466a32e671723623dee8589123c629352a4c58ea331b7f929283198790f23f1d11e6bbfdfa43e232bad87142c28e16b90752171d3ba5447cd38591f8da9c3f53d46636d70a49c47fa16952e4ee23afd6bcac8b8a912a7112a918c8914ae221c4408e3392569529e42fb9f87e82f5af3384c7d1712b7a84cb5e1235c8f048d766a6bc7c8fa7dfb1b1ee23d119984cd212452b198f8256571f14f3f8d85abdd1b8bbec12a917b884c5ce227cfb90c4c45895cfc1225790c7d2a03aa05965c9af335e8b91214c8cb44d02c54fc2e6297))))))
(br 101
(br 124
(k 9 14 0x1fa81121899132456b292e48b86ba2cc18988cc8c60c4e2a45c35cfe4fc4c5444fb0626ff23e4a62efd25315a5a8c8a8ef1fc3a92d48a5d6a3bc8f2048aa2ec111e45dde8b5287f0d78ba3c5c91760c7c8b8c18abbd473317a2656e5a88cc8c28c9fb1c7c8e93f177e93b2dc26d22b58ab1c7e895a945294f1714a4fc4d824a56e23cef11f110a79bc5c47c4d6ad322e1fc910cb45898c722b2b123131338e9134651595922995b9131354c6268acac8b8998a92d09ba2cc622915a88bce4a2a771d53897c4447c9e474de4ad7f3711145e6612717456561c4c1246268f22e810918ca3aff52bdca29fa4b91d6388d0de934888d1de8fa726711e8f8614468e14672751264c5390fd3be572144a5c3bd2e1851e4c447c44ea9918631d262343b926ef4b8779dc3b91e63a6d32915a860c745e87126cef5c88d609d423e65498773d582915184cc85111163bcee910ca1268f958753bb049ba3e7fabec32721828f95af54a444631dc2d4a2389833918a295831d14a7a84698c8b1fe775a87f9dc9b0631debf1961a454e0ee34d4e19546c11134b98e194f55189aa82751eb1749ae418c99908c7262ef3f4c260af53f1b)
(br 94
(k 8 13 0x49cc10c195bdc4cca38c906fb094a726330e3615728e367bc652152890c9c4e946538ef6b8a14853f1b9183a851cd5214fc6d82ff14609f60a8e4a2a67325ca307551bfc25daeef0c151a7e361ff2b1ff197b87f9545199c91a74519274fb046b92328d3f1b90c2c4c445c8512389274cc7bc94951eea55089ca949c89fa8c8c27e56c18b84196330547270fe5fccc9c89b25e56f785919183351314d88f5293330d2f2b0a79894a23f334bb5c4853130923508a1225829f8dbf45198e26b2746cc72664211341195823fc1ff3d4c64f0b2820f331284c19ac6c968b931e6231cb925c9bc6e6b23b188d98e5cd6d2311b4498e5ccc4919230ea7aa5d4652a041fd3e1443d4ca8151b067246c998448f2a727c4488f4cad6373106d478ff23236286668989f232859375391a5daf09)
(br 99
(k 7 9 0x1024fa2427e129911b7ea12236f713efd13f099891b3fc4fbf48e8750fe950ff354fc2646b90fd8c8fb4b8953ec266997bc4427d2a4cc26624cc49a669d1ee910a9cadee276837da662ab724648e12236fd4248aa2299236849f6973a84bbf51112e4a9124cc56562ba4a92e91c447bc5522b5)
(k 9 14 0xbf2167e891a8c97848a30db3125e36b921224ef5898b9858438eaa37f8f510aff2127ad7c1048d519723f6be75146878db047e92325d7242c9889711f318dbf48dc448f9293f89947c556a0a0c7e167fc9c7fbf47f9415290b98bdc8f848bdd1f155b88dae44e8c15c9a70b3fc454c1938c169a36fd4fcac1231b11b4ba95860fe4b9ff2b146d75a84ec546a93ad325d6e276fb1835f2127dcbc7da56bf24e14eb52fe4624ea522648a8d82ff4587fadc4eafc8d92746dfec108dc24ff14669c2d82871153fd6e0ff91a16a35fa653f21062a1223dfaa56089c8f7959af2f1ae26cfd52a3d6a1fa7b9d57e46c23e561cd1b23c5191e996bad4518a391888a352eb94a93d554771fa8f077379093f51ea30f74d92e0d7849b48e9229730546b9109519eebf408212d551afc938fd42d46275a62869b96f3167afd42e36c12127e90910b32b05462130b2464aa6a62bf52eb94fc5c126a39386ac9e3245c1d56a5f983331475a97e29583278a8a52e44e62ab58d856c51c66461871952983271465a83aa8c9f60c6dfe16a3053a1e49d3062b331464f8a325d725ac6e1622b4b16a5cc9c4b9e42864e1fe5cc9d3316a5f9732351d8c45e962fcb5938b522ea599a2c51d17529274cd1751b044fa2e45d4a4556ad312b528b79b4c54f9233044fcc572277314848aa624c522930911dc9d9666290a956b1b7e8a30ff51a7cb70e2165b89466204bc6c8f98a65aeb51324f89f51849c6c265af334bae49393e28cb7266c38ea942673b528195472742c27a6551c6c1b636d34fb0612ef))))
(br 97
(br 94
(k 7 13 0x778ee5fa8c23284c9d0346d4a48c2d63671305468f1fa8488f41c8981895242972428923e36a71fa23e127b88123e0640d8e1026f23e369b14a18238d6d4614a51d6e665388131d361467106783a6c50dfe28e0ea78dce44264e63850a3c529430911945c1e6649e262bd2731df68301c51f1b4d91b4951913619d1e5fbf45fc854a1fe83a2c8d98e9b5484bc9c20e8f3fe368199d432b)
(br 148
(k 8 14 0x1133dcc7121449923bc51cae7bc4d230309147883b2483a56914a846e569520e8983ac7c8f8d91b44d22f909595a0e1fc8f89c0c0c92452b1f8d89581b1d36b51134582d5f3138d8f931c89c0cef4d8c95f8750ef3d9164da4481a0ec94aa8c5a9823bd032d57e62889be4c71fe83bbd0344907089ada0d2aaf1fe8d8953049112a6089b14331a7e3bc65231b7c94b2267eb4dde224c10d644e364da440ae893d8d6899078d8914db2606a71a622afd11345bfe4222623e5629e0e912561dd15899155f91511b44cc73514efd26e0ec981895c84959829192b8abf421e8a4ce2b070a7a59369590764c0ddea1)
(br 67
(k 8 12 0x4cc99bbd2b40c3be464fcef7d8a11067c9f6a995851c8c77a5715838fb888a71155f936c9077c554254cae07451de3bcf648d1681877abc538a764c0df63ed0712233c0c88a0e2fe06a995cdc07191a563ec97c0d929b5a848bec7da068a88388cac9191522b0395a6d52c718e2d4a77c83898e9b2427c884a8e7ea7549114bc889413ac7c4d91e23cceb595823ea94a942fb083a7e95549427723c9087daa67e2333f7ca06a748822cc74d9074aad447abc244957c84fe6b0781a9d931b)
(br 58
(br 184
(k 8 14 0x8ab1c4788194f3bd8f2307147c6d36b50819c43ed138192744d2377b051e5f8ff4aa8c8e8fb8a8ff46dfa3f4fb12aff908378fe5fcdc9988c9c4913064e8f0c18e8f78c91990bfc1c51f1b7c89b8715a90932a3c8da569b2fe0649c28c9b40d8c898d38e8d38c955476127112754c3fbee2a47613372067d902514b59173d7fc85dea513f7f87dcfcd31fef77c8c134dde51d13484244ff23cdb238187dcfcff11e7f919286fd34e7ef90899f9ff038da9c81a0e41d032072b1eefb9b91341c45afc298778ff2351a6d020ee1f69728c4a91a4893c289cd4f3f8d8ef3ec456564adde9b6391346c83c24539454f4a25ac846286292b41288c13cc747e89ca6aa33892b14f1b9093548c65fea9)
(k 9 15 0x31d2124223cc74dad4819dea7206455197792b90a9481a564fc4bcae364e52b7f91522a9b639554e502a92122572181852a047ca068f8992b2570323e4dd5747be6374125622a8f11b47a8c47a6c8d93d90a9e062328f29c69a6c4568a3edfea37788da6c4a91b4d97e1a633c9d030cf1b47a947f88f8da8c819398da9df240d2b1368127e3b9464d9033e53f53c6c95a42409f2ff5484ac54425154dad490a2a425154daa58f4708b46c7fc842fe7e55561958ee12e5f0ca399fe7f0e28f2fed6f9116398a322dfe4789b3ed02ef5287da36f93bd4e4ac8146c4a98aff1414ab1d531d12a3bd1644d072fc69a0625ea69b103485365fa943bc7f4d97ea3408425a6ef05296b133ee4e99be4244c18ac0d1e40c326421de3b1320653895519ac28e4efb11d9b9de818a5958a323e268b7f822d4a22d52294a34a9dc1de3e10290aa4b52fa6c3e54a3e56a8f1122b860d052112e4e5473f54847d2e6327e7723df2a78d881a6c8e8918aa541df154dad495a367d88fa57154daa58f5f))
(k 9 14 0x1dc6995eef3e457a54425428b0a92f9365793f3e54e3ec8ec8415d532b40cf93bc6c27ea349d1b7d89540cef3e4b615e51c0c24546ef14e3f95e51a54d641c90c4c1656f2b284778a19599516ff08b1fa839ff2b3bd035289722c9b12b4b8fb33a0d5213cff1fc8ebbcbf5188ebecbf1463ecceef115485f68357a04779093fcd681a362a65628df64ad1b40d36c70bf51903485423d481a0ec55485faa47797ea3226afa9869a66ef03ec4cfb9391399be43ee2a95c0d1e2fca7095578a3a59ac89a2c509532b0a393bedfe3ec8aa069b6387ca3c1dd2e4d93147ad42565f1dd2e4daa447abc5488912a917ca9e364cc22aa181cac938ef998b528656494496062be27210ce47947150a995c4503531f6286563ed2b0a748c0d1e1039f933838f58aa844fd0762aa503451f6c702a4a18ecceb624313a584a8a93063b277d8a11214b9163faa656ff15e4a93647883cfc54946ff16a8f448a927e951214ab249f839cfc8a4fd2a9153c6ee263)))))
(br 105
(br 91
(k 7 12 0x3dc27b1d4654f0b1ae10f539064fd2b3b8f845894c552af58994f099539ae9d1522268fced2ad585c843f88f9fa7ba3d3e2748a9157ba3d5249c94c550f11e8788f8abdc2451efd13b4e93b6ac2d2b2b0951292651f1595894cae1e28a4843294f454e98c359161ac8b4ea644aca626f910624b0b22b3b5381933b52d128b2769493b479ee262749fb548a9312ca3e5703)
(br 87
(k 8 12 0x4dc8a90b52c4c4cb5c6ba269f1ae27f1b8789f898d744d218493f44c9fa9cd785aa443d524da260499034f2266f151374f63685a95af1713b4d89da0e6e2242761128d94a84f64a464ced371589c0c81a2e40d1b5390314f1b9b95326e4853a40c5dae23663294879ae9909d31b241ed3a9f0d64a464c8494d05123249f7a9368189be49da2e26e8ca84585419ea049fc86362768f11752a2b3728227b1d529354e62b1b849212373f0f68d9294dc560643d1321e4f9931b29614c9b21e7b9d83da76261ed37466372118a46c4a6831344890c4d1b4da05f2ef)
(k 9 16 0x8fa2677a0477c6c8f91340c7caa70f4091f8da6c95a3e77a6e20c9b1123dcb5021f33726d133be369f0a587a0643df225b2b88a3c40d224c84fc0d0f1372f13e8f9de53398a54e41ddf277c749194a7cc3c54a0677a445487348a7e362268787144636f91111c67b0347a9c459f23f5091177ecadde47d133bc8f5488122f370ef1b1179ba36a1206899164550f57e561d4426b6878da3d3e09f13ef947c4c0ea47d3f1b47bbd462072923c3a92287c6c46ddea788343cf9236ef22e7aa529614e1642d3a4795b12c0f33d3aa2e7326e4f6b68744e369f26a3b929485351dcea7a925454f550877a07291de8f13e495df1b4488aa24819dd3ac953b044a88f8987543dde12a77c6c77a3dae4450940d17093549f30f47c15250a1c751535b95a3e5f08f46c7bb555209643cae067103dc0c4a53144532f94783262b036ac4c40d0f21f1f3991f8da548a93b8790f4244cc551e24c992468a9f221c999895e360ff23455aaef4d91721ef940c878819de8b14a9b97877b24a67322e48d1543d3f54891326063249fcdc3bc4df2484a0c24a0c4c6b993311fa1b4a584cf5df1b116324779f2a59d8a9be5031121c67aef8da3c2444f6430f549ded55387b284c510b47d4e43dde2548fa468ba2aa110b29a9e6e7326e7789110e4c9852a454935089522e4cbbd3627a98a14530ea4c4ee4467a4953c6c778455de89c0c89c25364251b53b549b89b1ee2622c4c8ef3aa6e463e45453130c54819477cc465648c4ccc450c55111de95a26122752666ef98da3d3eb5)))
(br 81
(br 125
(k 9 13 0x11731c6395238a6c8bae4265f2778f94844cbbd7e3e44a9031722e4cbbd5e0894852a8d1124aa658f1d0c13fe428188ad1d1d77845c85173e490a822a52199bbc2e67e5e93f14538973277c8b09831577d1d7e1345f952ef16e952e422636224a913abf8a8b92fe23471525cce58e751036a9fe2073b21c42d02bd57844adc225525c9445b9d4870755489b5ca6448e32bd63a0c3fdf28191d2e48ab54ff77847d367522499a762752d8fadcb963a443fe422e4ff7c87f8189d3fc455ab1727e26b239387b90af48a88d274892e64ef92421024ed14d58a8893064b035f8b9224226370314e14e44be5fe47a2c92a2621df222b3b0f941d7335818b98ba044e90a48502bd578bf2542057f232368fa321fab91fabf9191940d1b9889511abf8a9b45791e5f84090f1b5cbe43fd2a1371b5c84693319133155f9ec243255fa258ec9)
(br 133
(k 8 11 0x7723e832768fa9c1aaa95384fe76d53fd2b2124b031154644fd3348c74418952263b21b889d262b94cbbc41cc14e8c1242957f9094944f8eb315caf4204958a94f22c9524260af54e13f212f51789814f398dc5e0e22e8ea4a8aa0420e2a9aa4aa122a92b0419c9f8b89f4cc85deaf1724857a51515779211733f22a4cbbc91af44542a533238192724f235ed55061357f972a91ab171212667e99bbe3a20c6a903170449828192c0c939fa1072390af59258c41a4b2724a93a7440d214c9215ebfc9f9828193f8488127e7b1323acc4c193ae53ebf)
(k 9 16 0x4250f1ea7fc8423aff9982229fa29eab99391d1fe9109d4dc3e52f921255484d1e96354ff2e6662e52909d94a6e1eef1277c9de49d7a3e5218e860af44d8c6f90634d915465254851d505293dbbe1e2f44690a23c9b4091744be592107a59ac4b5273dae53eaf045ad6428385aa3c9d16a48e42112b58bb544c5de8bae61211544ca49aa1eb924e8a82d8a28990abdf2d70bd3e543538254899aa7c449364661e23c9b225924d53ef98989a982bd095358c953c5c1ad0223582f98388114a14a8990883a548f286ad93d50ec28926d022250750c7444a662346321c7b538f949c3c486869aa82305729f778bd2e4af0754a87ca3c989397ca6d7a4fc7ecc44b5eaf95cc7c456127f8b93a8a1a24a910298ae63a3fd2225432ae5192248fa6e1eef63852c8429e7a7aa2a4494a2560f171429093f45612ef11e7f883a3490a652a4f89921d0f24250e7eff23c9f5492324298bf44cc25deb51524f5313f44fc1e2e48d3177ae5af1b0c943caf4d90f2bc7f2423a92246d216489d4961ea7a182530f3d9dc879fe891254b48aca61e9b1364488aa6e1e172449ad3e29c891027ca6d92af898b92244a626919298aa364dd5484a2a90913a593148d3747060c849e91329a5844ca5234dc3dde4ec9f25a94c3c0d653c6e6a968a7142449ac9b94b24137474ee5a13b3b26cc994ade0e494103079dc549d8bd4ec8c49d2345c3be977135a7c3064248d354ed171369dc566248c4c50290a244693b4e93b40b064a25a94a629b1359489aa062b3b83b257f03)))
(br 125
(k 9 15 0x18c9311548552106997c8549f25e8ff77a0d2e1de9d3547cbfc8ca3a8aa3d1733121548997c8a9132f907fcad527c8895ea5d06274d53fc5e9137ca3d17270838a9724552a5ebdc3bd3a6a889a229da451e0b9989df2b25e77b25261de8b19c7f0a3c45157ba3c83ae4d54191522c8abdc3e531979157799d370322e2a451646bd958f7083dbce6484ce3fb26063dc3be4e7b91544606751ee4d53109d60c851581b252642c51646f70b333099a29454e8b56ac0c4ea4caaa92549267b81d5dea999c743fd323e4c14e9252671945c2f93392c850327e4be6681bbd42354f740d4ec945afc3bc46d122e58253d0317498813bc9b92126efd9d9323bc52944999985145c90a66268b08b908485131b77890bbd321126714333a372111e44b062e938e87ca42ff2e4259612254a3bd0349a045098228840a25fa908ef5b88cbe5032328ebbc77a7f2152cec8ca2a4ce7e908aaccc8aa43637c91977a068724a8caf50611b8ba4c90a2b031214667e1364993b217c982ef1033bc5f93947c5d26127153bc8ac0d36812328a915608c107b4fd5f909dea12888aa850e2844da044854253c6c8f8b915113214ca2c53921418a2c8536bd64abc3bcff9987522490890a24bf8a92b88a656a26444b255e22a232c57c9194b92144adc318f61eb152256e03da64878acac93a2a7b93b190878abd51ea90952890e5eabd0622e7e88bae4b77b91f3bc7ba3eb98dcc41c62e51cef47d438dbe45bc8dd1c275931fa9c54a7a8e3262e28f1b45df245c5bcec9db249dcac2891b5a92b4c56f478ac0c5257e22a8f8f83ca5a993f9312449ca62909c43a8f2445214c99253d1f38d248fa548dbbd6a14788bdc47c0d1b5cc8d36c7)
(br 129
(br 77
(k 9 14 0x41d4322b2f20f230d5262b98b95719d0791a7c24ca50f740a0e8a3bcb5949211518aa2290a941c642b56a82f4a525a227f4e8f90ff075ccac1fe2e909720e75725e7f19e46485f225e33a862a1027f83b2453c64cee4a43c87a752114240a42c98992122243e5227cc99a91b90c4df214796a7c88a5a1434794c3c9688194b260eaf0a4ad4a944488ae6562925ac85de276c91525abbc3bc6a08388cb488ad424c6a41945532b8a81d4e248506a90631ecbeb505a8eb1143e5a94ae5f210689264419844ae2218b4f13e64d0e2e27cef8dae453d220f74f50d1b4f88dd0d9227c871ec9797e4f8d656455091271b77ad662c724a4ae22356421454ca5a94a43434ac484aaa4653137c8ef276122908da4aca68f1321627c3989127559514ceef2be77b1e8f2b8a84ac55114ac8887ca4511a3cb48888b48ca60e24442d4a3bd22752f48585f97a645f8b61de912d59329077a4676226f795a3c289924685b3f43a9b4f208e9f4bcef48ae422b2f9593b22b2b77b1e62b7)
(k 9 13 0x22e9f43c53912c91de2634325313a5931262993be1611e4fcc42e53294a2aef95adc46dde1deb516a10e8f54c5656c71431ad9218230440973318ba7c92a2a26662c98593113a98899275f24a583210a52d49d7cc442849d9795f3f53547827bbd6f1595afc44a0e858314cb1308732912ef0ff074f8ef07b53a2677a25921124f92145592a718298a2a4451585a0c131489dc4ea26aa29d931308aa3c9532913324ee24a89b2512ef2629693b8a89194a230710b9f8fe7f84f9fe594189887f889651e2527fccc932428ac2ddf2b5b8a722aa92744556f0b2624c64e41e7e3bd3709d53c1e9613a40cde169f12327715102485334e90b7fb064a29e6214e49cbc8aadc4554253cec277155bc2e6ec908f242595a8933dd0b4f8449823052177add3a11e4e9fe552428abbc90a228aa6a815488f3246724e859159aa0433a0eef50cad7e8b))
(k 8 13 0x252f91f3214244a5f23e6821f29d90894c8427652f9252ef2f52f0f1292e4d54a97a21e27c8f43e8b2b1162453b297cbdc77a428b845e3af742454e8277c3eb63be2a4549ac6c4a5df0f8388ebdc2047d2d5931b129a0c3c52d1a3253a408324ae27cc940d7d478dc85f2af0ef13f17262993991b3bdaa12e505214ec3c48e1e1cd3e48ddf1b5e890af44fbdc9097a22a7377c3d6e1072b5f846c8da057b35045c4e2b212368aa42ef2868a9354e60e4862717578bf0951ef6126d6e182f75fcac27d0f3fd6e22d7f21262266b72fe2aef0d790a560ceaf77a1c1feb72fc22daeaf9091b27b091699ec849bc548dcc5de9908aa0426d3a8dc843254ec1578f7081579ef435fc5d270b))))))))
(br 98
(br 124
(br 85
(br 135
(k 8 15 0x2dcc3192264f5fe5bca41dcad2291d4693d1dd32265521365390627acb19cee7923a3aaa4a20ee54d049cc5ce208330a644f49e916828e9e444d324aa3a715b8790f21e6793b9c42833d3893d8baa54b3112611ab70ea935c94145c8da9ce24f481a26b727aa5077958cb9ea4d33211fe5153d07749d3c24cc63cccb3bd04fa23c53d26cb8b84b9651f2154ec125223642989290c331998510ee9e9e5214c95523c56cf798a6c3dd338e9ea3cd3334c94b05219eb2e2e29ecb0534dc4c3e8f724ca72b19623c999ee770fa29b2e56fd0ee90bd4479e63dcd308a790fa3a88a614a469c85973da0a045aa66a091b98865bd52b8aa3a1a67bcc44651b53a0e3d51965cce8a3cccb0a9a34c3330f3a79971709d819a6a71314c90290d067b11)
(br 144
(k 8 13 0x266fb0af99c4c3fe7a5fa863fe67030529658224c499d4a509e57a3e8d3888bbec3fa670715e3fc4c3d68246c7d03390ce4b8711ac7d861a04d66720d5e4fd033f888bec32ebe7f1f6358b741abc3b8a68d8b22bc7f1cd06ff998af2fc32d062374133bfd2625d1512e3d637658fcac18efb44c4f52b53dff33b485fc6cfb093a7c4c498fb99bfc89857ccdfe830fb408998f532b7aa8b73fc89c5469cf49f8fb5787353dff3346c742d48b29e06899138f87f2371f23646ae434d039ea82998891b09963a371314e29e7b037f84c9168bc0c4ae0689c54a0c7d029f)
(k 9 15 0x10754c56dfe4fc641ddff290478ee5fcdd3379c449da5699a5224c27e2e81989372b498a66f34ae22f50ea9f8ff9593f798a74f88b30ca7ab88b0ad8fbed8e15e47cac4fdf68fbcc608f2ad998256ff3c89f98895bfea2512b68f8af2a2ff47e56799848f9e65451f4f858e3e7554c456b352be9f95b63847d7c55656ff4fe66444aecc460865c5d032908f95cceaf1d098a66f38884c9832b8c8d33cd330f399c45199e91b1372665ac7de71113756a57139a846b0471294a4a7223e665657d98a040a59bd766245d831323651626618b094666ff04666f4589a36204458a720ccb30a3444d4fb49444dd1353ed2a999c463af72524ad318c9338887993f31099a3657111824f93341888a7e6f199e8c126e30d7e83a5757099b055a266c1546571315222c0b6ad216aea74cd831915a79830cff514ce57119ac0c5b8f39a88b9f7393cc8b8ff2b3891b4cc8dcdc3dc8da786b1fd862bca7a3e672b2671f11f639374fcfe474ad20c21e6af399bed021e631cb59ac7c8d95a46c63bee3b3713d53df68f82748b2be9efb0ff1f7995b3309a946d225c5b26e419967f08339a9e65ccd1a235494d56b2b8891315a959e67d15789a0629636a70f724e563fc5c4fcfefb0f320d52555022a67dd55195284597c45a3c7f5688f196f30af409168346ccd83152562869da6f0315b332527b9033ddff2b8c89f4e4b1cae2e3dcc74cc7bb0e3e4dc40cc422d8241d1f4dd02ad2522fe8227f41a291f23c9f17e8fa4ca59889532c32cee5cca5ff2b8d84dd0745986810459335d1967bb0e363dd1f99cc425c9314ad38b895d551999b063afd)))
(br 97
(k 9 15 0x236571cc3cd2a6114e46c8d9d56a23d5a52cc49996a16b3115e4556b51288af30825eca3aad428abca590a24568ad4992740c19e57215b8a52d4a747cbf8d90346d15444484eea50fe8f9deb72428d90632cfb46e3aa7398819eea724e7b8ad8dd049e899bde3b1112e27e8307f9599d6e23b1b5381de8b2b5ac85fe185110b730bf43d461988a8c554588ad51e992061f67520e46959e620e819d4f303fbcd1645d26659b87d95b4d97c12e4f3aa9c538734392f1f22e439e6af1361d5164c9234d51143afe3647420d2e6307ec651ba08670774bc6e427513d8892b0ce83909218ea65fea914588819eaaff9084cdff218e89a8518e9e6955787ba371d0f720f1b8ea554e41d030a2839ee8187524ccb3709333843916bf3a8bf79c6c3191d4c84bc85413abfd5208da4c97549948e8f29923647c5ca2a3647bcd4a711ee79814656671334fd2e4591544d1d7ba0c458513fbcc419157988319e3a794c8bf1ee8dd0c90a821e63b8304bc86824548acac22c74f29922a1fe721e63b1703fce4ca46c8ea6b373cbcd4a45c0ee3fcad3224c7f8b877cad0e671438e85153679237559889f91669a068dd56425151728b1ba09d4698f72992722cd3a2a0c8d8bf8188b3f8870fe9b0ef99a2e8af3548514a5170238d72b4a96444e367d89491c971e44494656671f6253154465689a0c0e641cad2af3578930da7ea3c93a662fe368b11b3f6823c8abc6d270798aa22a0ccc8da56fdadabc1e532438bf44d164dbdc9ea622fd2ba4a264566f0328222739328f521c81a2b373c9fd5a81)
(br 101
(k 9 14 0x26494c4c8ec5c49bf494c544556e1e6935494e172551e445d4ac14b8831d447bcd17330fd45512474798f345c55323f5723cd6a4543a9154ca2e44de69303e90249c5cce9f54b1c29c9f8985c89f40c762e27c4fc5dfa45c3cc9947aa44fa9c95888a3de6b58ab4c1cc8eb1d3218f1f23c90972972724c5113aa4c3aa656a23aa2a5c5563a4c88fa5c8bb1cea935484b9168d09e8f8f5479fe755384cc74670714b847a2d8246479539d54a0eaa91528b1529922a48eb6474f549c5c0faa969a9d3f1b1155a91d5391914e5ac4488cf479c54539531d4c87521cf32651722c8ea9d4a14e632568ea644ce224ae2af35bbdc1dca1926289cc289fd3223e49c6c24e2ec14f9411fc999e646cc78ba4c1ce6223da63ddfe1e4f763890d555d267458da65521fe753cd170734992e16d1e99529293cc448a2799f53304f398fe28b2b262c77b9314543b9033d3ca656e28ef51ea971314451e0df2144536990794d87f1dc791cd32b703a875a2d8c28bd6620eb45888a9224549449990a4d6a27ca1a767302898c93b1899235a660ca460bfc0e63c98d320c6f5468f545d26182854fc6d4f0f)
(br 105
(k 8 13 0x43a2d17088a66568eae4116a5c55de266263be3623cef95aa4899172f91e22e9311e998789920e5f2369544d6a121a792146c5c43e564d51ab50b54790f484de144fe995ca6c8b823d1badcac26c7d23e8a8dc4c87a2a8dbbc3a9117991611e5b4ca2f375493709b95a2677c6c4de220c33126f114ca3d6a9f08d9091b081959df0f44e824744392647c3c778529ee2623e568308f8891577a0ef399847c5521444879e69327d6a41c2d926ef11b2054a6b1264f9029b8babc1d64683a2611b1d0e6479d447a7d161724ccbc3a87f43d33074d8af22e9f2525cc3c43c8ba1e8d5c94c1bd594689d52cbc4553e1de4f9be1e8f9d88f11b390634c9264443b8e32146c744450e398f54694a4995b4dc3c23cda3e8933a80f4519b9cd323d4772771960a7e36a7)
(k 9 15 0x94c842432933c3c2768af723613ef746e828889d13e46c6c27d6a46ae6424848b09f8da534145d02af0af908b727e822dd164c52126290a3428819ca30f4991b2924224293a29d56a8b8f746d211ee233414c61e43e434510290c5532c709a9122bd5b1322e56afe9644ca722e4d55abf8d8af17eb50b55fa66560ad89a0e23e566303b91f2b41d134cadc2751b22e4ed33374f84f53311126c11699ea055a53c5696a7513a40a6656bf4588888d9097e63d3c4e9525ca9c172514f91b31cea8889327cb790ad45ba464092327a4529e8796e624553d8884f9cc6722cc72fe42990b990a5211aaf29cb99e8bf29e2b174dc0c8aa4e29c8b15a938d8932b606455211068d2564853341926510ad475271709c8549448156c6d26233211031541a1d5e2bc2e6069b04ea2e661375f8198c9089711340a2e6622a8ea4c8e9028b93893cf54581a656e2069b2d441abca38ad8a94322c9b8ea642749b3184cd07152431d4cadd8efb2068784696b1511a5a88d2d573110814a9729b0236c2818a8812e622839589396c5ac6c830f7a096a7b088ad6369b0f740a2e2643e0e44c94c3c49c6c2668b40899a2d831577824e93409274ad335153b1526656d452d53349c6df62d51709395bec256afab849bee8a455115ac6c8aa2e2229496c4d9fd325ac0c46d3641bdd7e1033dd322be6608f938af3be671522b0349cac939134adee6b1335791593bec16b1525689d15ee8191124741173311032987a6c89a3a4ccf78884194f47cacfb44c4ae7e204c199bbe2a8b5b8455333b3ec2d48ea64fb888ef3ee2a7b0ad889de0ad4cc55f649d1515e56bde268b22289a06879138a8a92d45796b131525abbcbf8da4d8ef3)))))
(br 136
(br 129
(br 138
(k 8 12 0x15653a7c32a0c45845a05561328b6194e4cd06ad27e9b9334c55a2053114b40c95e6bf0f616aad27c99bcd160fe8127c22e664abcc98c3d562544f922a74dc1c4d8b72fd221633f95f3756becab85f9c692296a4936b50ab3fbec5249547b0ec62acc7136b716e558ab61a3c52952bf0fe9998eaf27c23691a488f4a8c72ace2b5accac2b5f62b51621e4f95a814d89b798234b5799ecfb1021ed329b6389b42c49ab427cad49cac40936f35f82951e9111e4dd02ad0b547bcd8641c2c9ec7d17e3d8faa921e41cbf799c423cbf33a1e23c9b0e28593abf7990b1326b4f88b56a05574f)
(k 9 15 0x3ec9b2d49ba9e15aab30df7450a7a1a6e3ccaba7cd47993395c944d94e7d8fb3f8f39988b27ca95acf429e9b5792521f3d53892a6cd329d3e0fe9b29d862564dc956e6d0ad618d34f96e34c8b5390b11b30c8b40ab424d5a42d3ef35f92d0a9206aea9cf487a17251eea5a174f4d88d2544a9c49292d136614aa645f8613f8bf45a044fa1ea955855cac23c47d3d56f308b53d02ad0ab409329f28a23c9f96aa4a796a53e4a13e51194b553e8b7116a538a7a7cf4f622e9f13e26d6ac715256b0c92adc3a89146a9cdb3113629e7d8992d64a9b638a90812651ead61861cac9b3ed6e2329953cfb4944653243d1a4fcf54e24a9b10661ab52b09d4dbcd7f230fb5b8bf34d324a45f91e992b4f3619314852913b335584dafc87a8e79abc9f1363ed3345adc4895a53d4715e952a5e6c3039ccd0215953de73308797c9f3994f338a79f4c32355f471caae5a09b79abc9f2565689b2bde6c30492d47d9fe6e27e424aca791a29eaf4a916f338aae6a3c45593e8d2a45b95e102f329f0f559c41e68b5b845a658622d3e1327f22c812a45aa7c7d89f35d3d573714f29e8f27c4fad41fcbe99558992d536b9156698ab8795a242ab4fa9e7b071e62ae9e116b72fd322ac99538ad464ab3cd8613340ab491a33477d84dc3c2dcbf3fd322d28155cac5f8289dcbf9b91e558a2afc9b408a8cdd1a4ac9b2fde2f3928751e3171163c478a6e8d61bcc1e63392b78b0d0230d5245aae6a45cab06d61bcc48e428108354c667aa5))
(br 99
(k 8 13 0xea4ca2e91bdc2d4f798a2a1ea9789aac237311522456b157a91707b1d50f4cad44cd32b72a4ab455eecb07b959252d4995f84cd1c0f6995684797e7b32d5255ccc8d9562ad96f7988a78f695a3c830f6bf13a5b96a54b2e4616a459b45496a7b08d9289f4ca0c4cd568d846984b510638a6656bf1ea51e562d44caac4f91ea9a7b2e2af30ff9986320c4ccf73da647b87520cad9992eab1453d4f6f39f8b511f1fd3628a96a6d6a23e3fa6d525688da6d7e991331fe42b7918579361cd572b12a1369991c74ad16e4ad5647d5a4cd5e830a3aad7e2972b4cd5e24a26495acaae7e51c439163dccc4cd566ba7bce2afb)
(br 84
(k 9 13 0x44c2d6429987f27caf89aac4ac56a2e6624296cad5ec308f29c9b4c88b26d2b61896cad1d43d56d3083c4d0f27f1b5589ec3d9612e32e4e14f3f8da648d9061fc9795aad86ff0ab30c61865c3e7b173288790f46d3ecb27e99b4c4ccfa45aacea1572b4fcd346432c47b4cc2244e2b54cbd4116a726da617e8b26d8617f33558cb10247b4cc316a2953f99aae6a0ad8db0c52b2c87aae2ef70ff61855a2c979984b5572b9f92d1571d578c31961067f55ccc106816188355cfc8e899aae56af8a88fb0c61ab54715690c7457855cf67e2bcbf8acae360c3408a555cd44dd8655cfdeefb11b8e92341e5a194579a69996a8f1a64b666ab28ea8a925ac6e2a26e9f10652abc4d9f69b87726e36c304d8eefb8d90f4ce3a968578fefb26c7da0e2aab13a4cd5e26c99aadee1ec9b1225a9ce36bf9f82d69246e631517e658a283cb62e11e8fb4c6197f1b3dc4197e205863ed573f41c2fe36558ab32c714790753c8b8af7d94503152966af3)
(k 9 15 0x79ad47983fbcd6ac3196295e63ec274fef38aa1eb712d16a7dc552e23e47bcc4b96aff8d883cb51587aac3ec7da052e3ce2a16a99aacc3838c31e2878fb8aaac78bcd4aaf0af4d8a2c3d56658c3096cad873f7f8a5061d3cab4ba3657c745b88fa5d56454a557cadf62bc95a3a878b53ed3357aac0d72b57b0e0e12365bd4fb18707065a64a50b2b72ac9e20eb7294ab3f97e2ac295068157cac5f95e2674f5585ba6485aae0f1d45c8426aa56182062aab22aaf0af8abec6195e1fcaf69c1e5625a8aa643ecf7969e281568f534c2adeacb8786189b69ab46584d5e27f61a944553a0bb153c4f73faac1fd56498c322a83aad1e4dabc618b53dc8ac3d5622b2b26d0757a5417c8f1027f61883b0ccb0c34ca3d6a13561bc54a2668f22a44e0e7f5587dc54a51e30757a2de71707ba9c8b21c998588a9cd4312520e2a52d3f4545396b1b3de6a23e974544c96a4595f0790c2c41cf1a5a367bc4d561320997aa5d732724253a2f1b172558ff4c91548e4246c91a762f0f658812ad172424fd4e5a88796b1514f214cbd492852cd54e8bbc5a614b2725a56e4af11325a88155c54a09155ac6c2be9e3c64a106af2ad162e56b350f714af19291b20ef19a865c3c9b8afadc6e7a17f2341e5a05140aad1b8ac5de69f))))
(br 142
(br 144
(k 8 12 0x43d1b22eaf04ea652e24e36cb0c3958cb26ed38ba46123a18d32ae6e2965741186558c32ad0248d33558d8bf17e2fd5657d0c559732b85bf44c831c49a5ca54ccac5394a60c4d5610b91a6448e36a76589725677abc9b9de8d8af2a4ef95cfc4cc8d86ff15e08b46abe2623699236a714e2be2e29d17135589b2bca50fe53c7f45aac4d8a5a267f55a641dd322ad1746a9da6256af1525794e2bd56d31522fd56578952354f1b61c1c6196e5cade979fe24cbf30c26516b79385394a5cb2c7f84ebbd2e2c231a7516b712e2fd4f45aae662ac60a46bf8d883a5460a2c2ad2a2ac224a283548ab45a9449897ccd0620e7622a938b90b0655ba87330939b9073d55a055e0995b95657c558efb)
(br 119
(k 8 14 0x22eaf11757c6c4c95f0f26624e3625d6e0a2a5117498fd4550681578b716e2dd169963bec8588199a1e5f85bc550f6389fd0442c7b308a511a09db0ccd0649c55f60fe99c54998a5a2c2d0745a055ef3091c3d1b4f92e11b4bc5c46e62751fe87a369f24e878fb22e36a521e1cc85a5cc78da65523f4c713b0f5bb2c27e3c916fd9988122c409fea91fe45a964e1157d8948a32b3edfa8157b0c579962bc4884fc552340ab4b9282b0a36206d2a57e8a7a64af11623636a728a2b52215f2b7eb0e0ed3)
(br 99
(k 7 12 0x2628ab2c5b91724531469410b92d96f314c99655c4c498b92aca965bf411b47d332365bfc20d0245e62081a7c55312828989855c4c099b1d3e6244b2e1ef31124b95648d322dc79abc5c96e55a5c5495a5bc8c3f8b72ae9e5f933272f35792320c4ebcec3154083789b9192e99246137498aadd22fb)
(k 9 17 0xff2260ad60c4d5642c55c4da6f7226838732e446d232522e16f326644d1634c8db0e0e236c32adfe32c699968b1a69f2367fb0c44e66ab7b91546c79abc7ba363cd02c31027fa36a51ee8d845a948f90238a5e66ab7d88397ef313e4d9377b84da660ed31074590b0eef33f5073fd32ab11b7e8f346e0e46cab7fb0e7ea9136658cb20e1cc8f46dfa25c4bc6dfec35287ecfd071eeff1ee8f1f6294ff388fb40a5d561ff3320e2adfa8b1862adf69722647de609799aacf396bdd6e0ab1565152d0414a83a2b717d8fd41d868108324df61728dbede6c15788a9e6fb0ea2bde61064cd1b79abdf6a512a3fd1e0974094af741cfd458499fb1b1faf714a2e583337daac839f67e8ff8d81fcf62892e810eea5106ff7b8f741da60914b891478fef71eeff6587baacfb3cd7e9922a8d857c542fd231b838712048faac27c6dfa12e658addc4f7272c2a0c6dfec354815661a092234d82f724652982fd0610832fe163ccab89a04917b83ac2c40aadfa8b11b839fe7e8989fe1133ced225e825140aadee22af73f5a6994fcac4589f6989b5781e42fa062a4488152a6c305722944cceec155b2e1e2bcc3156245871b115103393f922d3838af1732746df614e4db4c56d871b1a6b904790d024c499a052e4e43ce1e22eaf3111340ade8dd054a23c46a7c6597e4ccee47a0582ab7b869a7cc324ca514a1f6ab256839f6c313983b4c52b2ee2810af499962052e46c54aac699868152d0422c8f27d961029f698fb11b53b4c2a4a2cb4989312645a9441cbe2989347cee4cd1e8155b05fb17))))
(br 148
(br 64
(k 9 12 0xfd8bb4c81b1c3cc3051549c0d7e6384cd17070befd10769916ef20e8a9124de470361ab4799fa26e1e1170b21e45b2c8aa0ec3908971e665c3dde09787b2c32e1ef363849a64c31124e91317e77c2d5a8b087a750b929869b81adc45dea83917116455de19c8a982ad8ba4e162b51745495a1e8ba6c4193356a2e0613683c5da643d171165f9de42d0f4dcfc5fb0493877ce4c146c5426e2f07799174fc2b607150f15692b0761abc7f8f589a163c4fd8b8c71e317878fd40c5f9213f6570b1fe8591f87a56979f899c2c85bf4196f13cd8e3ce2f0f0fe4dd1343c235e656afcbf03989211324592161c0c0fef15683fa66f179a73178387e8bf81890d560f53061cacbf8183fa426743e0e1870331c9cc5c8b8bf63d3de68d8a90709d2565f9ce663f44797f3345c0c838f13f6563a9033f55a32e1e2bcbf15f331fd0f79c5d82ab)
(k 9 14 0x1173bcc70c717f035a94f3117e45d0353b048188d9fe7e9de26d1b81a454e40c77836c8d1644bc55ac31fa30c89a168b9089743dde32c7ac4d8e2264851361a6c4d982244c145a9e06b718e1fb3141c2990b83bc52a5c982ab16a40c7aa2a81cac31d56f316e539570f3c97231c5a986b720630dde30e0eaf083c3d4eb9908c722e4c5078190f44d8eab27e83abc818cb87a9c65867638ef40c5ab1d6e31c26d6a3cca69557a25e231c3d47aa069b63ad41b53677889a069b63842e069b45adc838c320ed377891a0ed313645ade06a748822e0620e9579abc1ce6640c41a0e89bcd16ab60a343f4f36393f48d2a3f41568b4cde687c5c288622acb7458ab2dd2b0310646e1e5bbbc7e95115d289e43181b1e6241c2de6283891b0cbf2dd170314e454cb22d6eef0b7659fe1ec9b81b1d2242c61bfc206b746c546386998e9b32cbf5a8ef31c5fa2d6e3bd4f230a72dd8626ca769895add1612b470671cd2b0f55c1e4299))
(br 154
(br 82
(k 8 12 0x27c95916ab236fb09127e36ff1fe3fcab7b860a7cf38dc2c30c85afd22244c13c53e1e260aae56262ab46cf179c0c618a730dfe245f64c46999661a44c17b861a44c1818d33fc34e2f0b0a7858a7a3a670378c648b899aac558812ae2ed3156c3838a730c619a7177b83049153cec27c919bc5c30e56ab8185799655a2c1e48d55c5c23d22114b0a3502c37985f8ef8da440a3455797e0ce7f5585f986efb0a05f71509132e3622e53b4c8db0e0e4dd3b1a6459868114e8cc6e0619c8b085a0506af11f48c6df642d1b08157beccb1f68db0dfe053a45a70740c69c2de211661c1c40bec4587f22e0e7fa067d9d42bc8b7d88b81a0d5721)
(k 9 15 0x81b4c7db1c7991342c242f54b98f1765a7c8d8f17b9a623c90b4cbf8191322afb40d8e1f67b9e2cb31d2e3fc79a06c7236d34fad4909064f83c5a69f1a6ef172456c69d8b9b8c0d22a71de22e89a06838c78ad4485a2e42d2e83bc4c1958c72173f0fb63c54c1418699365cc842261683bc4c14f88d97263d44c120ef179abc1ee2fe072b1164960644d8ef32e66227e4229f0312b81a167b216970fe16a3fa7d73077882be2a78cac3ce2a788fb41e428b262838bf8a8bf41e430305fc0e623fd2e2fe2ac7388339f44860e20cbf81a2c42c89bfc7ba1690c0e4a1de2e9f60aac3ed03639a640c18317909178db2d3e45d1b08da5e2f21206c734c85883a072da7a821034db1cd332e2e9f09120e42b887fa0683c84ea0ce48c1d0e17cbf4de2e17e4d9071579b0d523ec44d3ed331cc313e1f6935f98e1f6871e72d61c555a44c30626306172510b4190342d074fc8469a1631d2181903998f741c876186707b19d6195a0c14526ad7dc5424df68389b24cd31e2c395915568ef44c4dc0cd34fc5c8391b3c53f92846b1ca2b04a298e41d2b6190799857d4f49cccc77dd862af35783ce669cc1c899318d883bc62ef50f710b4f9e703988ff09f89bdc4f885d5d3395c0d83252162fe0627cf60538f9970b44c9fbed2e22cff17f036083f88d22ccf3922e45a7e0f211365f93744d4f568bf30c46d3e5619cad45c5697ec37b85906746ce41fe0689a7c3fab60e13341a264a9e52d12b11e4ac1e6769186b1a264ccc7a7a35e612a7913963a344191a5688d63d85217dc555681))
(k 9 15 0xfb1f72b1ef170459f68329d822469da468b030f71231b8b834d23173be1626f1709d4885fa4617550bf30d222ad832b262b4bce07251ee83855a0c2fcaf40982f3245f634caf15e8b09561c1c45bdca48ab2bd061fcaf4abee562fc458bf26ccb548d330d02f70ab79899a058630499a05a70718248bee2e256d327af322e46de70b0c1798c32bd028dbedde1062fde671079afe76136bf3ee462fcf39987dd165615683236f327e6281156539162fd2b3ce66c12567d97e2fca723d869181c547d885a0d5661834e471546dde4649da7c8a9e218653a46334781840a7c914953911e558cb4dd23190c313740b4e72f18bbf448e2632cab4c61e43c4e9025c9572d8b83fd3e79c6c8b83fd3e63c8e56f71123dd3e8b865956f7196f3638cb77c3e4a3fc7fc6c51656f70c24a8ff54c3c658b71315bb2cab7b846e46a9495f6c78c8970a98ccfc4098e2dca74a9532325663a1e31cef0ab408bf3bd272b8d92b85cc5fa42d0f11b7e88db0dfe8589992eab30c7fa0df73f1366189b29da63ed133fc45c2cc7418cb87843cc746dfecb14ed34fc8e4207f956793052a1bcc3256fb54d1422c713be162accb11b95b0dfe11657c2df63ec3ed56619967793eff9ec84186818b90b236ff3de563dc4fdf67fc8469a16ef418ff0ef45d02102c190c2d3e3fc6593655cac43a7d173be1f25156619f652c9b27c4651b7d97e46d566585146d86a995869996789fe4ad570b0ff958a74fc6e42256cb34c65c3dde11b7da4c29926ab0ef9591b4fa1ecb1639595ac31564dd2b3bde24f502d38bbf54b41))))))
(br 123
(br 101
(br 124
(k 9 15 0x9690d4b50a1fd2a44d2b22287cb68a9925b171725ea2a4ac8b4a888a3243e5a4ae1a4b63a9523e97a2624657154cadc428854791a31d2223c478ef0f4a8b92f4959fe87a544d626304918a92d5151587d3c4d626888fd0ee95d143bcf61f333e89131d0f23c47a544a91124d23158b8bd2545f8fe9161869a4c9ea5b110fe1fd021fc777fa141ce3a87a547f85bbfd0f4a887a4c87c44ff3ad1444d2b5b93788c5532ab12b8691f9e93d8e911126ff18f0f14f88cde5a4c44ae830d2cb1d087d3cff5b886bcd872d4a87d22c63a4c5f8feab0778da26559130ff0d79b0e6a244c71329b87d559133cd8f4f079a3d1a445564b5394f527172268da6ec38aaa45e935608a2a6b1917e7fa8a2366b1b13761c345fa77150f22891b394885fa444c9374892a5109ea149551667190ab48a363a236bd11e23d2655b061ea70b72fc9e43c8c97b333b8bf27a49b044e62a3cc939e9162e5051d11b21a8ccad7f4545441888a2e7979a1f3d4c8234e2465831d0e24653d60c3c54d178c97e3ba454e3ccbd4585e9e66f122bf09aa731d899398dbfca9c7c2729ea5e3e5fc5d86a526e86a2a505318989ba4e22157354b50d22e89cc42a4fd8d9454b43295628ed347c550da88fd98986564b49689b869847e8a52dcab0ea930932dcc345b1cc4999a6a1c461e4d41d6d25cc34968a928a9b13647d461a47d2f4ae2a61031c7e6a50d3796c45e614f94c4c1a65bca6630f25f111498da1e0abb1c3e62fd1fe14e263ce233522e8892b87cb41d6a225a948ff95d453217eb9ca421ee66117eb99d6930d1e623d3216f4f1354ee3e9b2fc3f9272ba4c5522b5)
(br 94
(k 8 14 0x95c64424a79c89b87d0c29e6a9588f236a72de3a46e1f332723fe3ac313584bcc8e8f187845c971d22f0f2987ea1b391025090d78c75864750d4ac4f49b8489b2863b17799192163562f3922e86bcc3cd2f86cac6182047586cbde645e6622c9995c74a18a1cb5e6999432862e1fb413c6570fb4a5c3a91245d2b14e6192b3cd6b0d2571926aa290f1d5fa186758691b44c339cc86b0e3b41388fd1870d4244761249d2b86a1f690c386842d0979a6661da63a224c37ed848fa569e85fc74fd43ce61d50f898869fa7561d05021866721af350a9419c95a2ea51197aa6aa9479454d44ad357aaa43f4de61a952e4648ea4a1d66a3ce1e8d21c9723a3fe4a226c31f66a1f6567f1179987d89a3d5645d453d42248f8ccd41d447cf4899a9298bc7454a8627b338bc3d4ec1)
(k 9 16 0x182b923a6a9294752e3f47eca44cc74d59894a0612469f298aadc7891343d159493145532b51fe8d9aa14a3052624dfe409aa51af93145447b04d516aa59d8c314e5f9475a8fd61c6c5298214b71244c161bfc5f91361a04ea3fc8f23a8a9fc5a9fe3f9335f9d55610244d566ac245fc445591f6ac55e616a3f503350b745c74505155aa948e9161e69723d6ad505fa963a4f51d3562a9995aa46a8d55f9861aab91356aa5288ad52e30cd51ea6aaa4ab24a26c976aae434c9387ad66208d50afc498a7b55e6b51354456a21f112a247cd556950ab8ea2234cf36aaa62a3549ebcc4787755aa48e9354c4d579afc2fe361024aa5cbf55b0d4a0a9499571d0951573554a340eb355482364b290ee5f91f1d0fa1f4eb3555a0430c87a3a938d847aa55623aa94ea95831713222c93a656e1aaf35a82a66a2a63a756184e92a8116a991524451d5b9115a9d48b8f3978759385acbd0f95b56d224445a647996e5f879d4479a8f612dd52d58a88e9227993c41cac9da26959e68b0759583bd061e1dd222228b79ad41dd061523b9c44f477a0a04ea1bcb74641d5fe774887579b0c3c922245525148b9cc8ba5693da502bf52c347983ce4ad54d56a23ad5548999e71d5b844e8e49a229923a8891a6a9093a91d515254cadc24d13468896a850e22914ac4d9270f4cad4889fa0a244a563a7a83f8de752a23a9128d9a93547488a1e8bbd5aaa92324ce2287aae6224c9abcc4d91a1e6a1498f326d32b52568e8d526498a35118784da329aa457e2271f3faac4e83f91694a3b133cd222575344c87a56f34cadc2ae26798932628d2663a10753136478ff132124ca4c4bd4f4984b2351ef36a8f388aa62ac7)))
(br 85
(br 124
(k 9 15 0x57bcd03098c5de70f21e4750f21f1999a0621f3126b198da9c7991945e060fd514e3310c398d6e36bf2228c9a628a2b66b194560611e5fc45e60b54cd0e57a3c819e661afe3737056535525faa715a87d4c14ec631e962b6a69311e3584d26aa7254a656ccc26d2256b0e364dd631864b5418bd6c53d32619154b62e9129e26d330f25a2de3a9accc478b94dad5e71f0a9608851069110a3aa3d723fc7f9dcaf2dc8f4a94508d60c5460cd43f6ca4668a3066b3311b43e5a1a695868d318319a29fa254c19ad04fa15e7fa9e8f11981afd164645f9a75317f1d1a67ea044752a23c7120c40a562ab72761a73d8e8a2d4e32a523aff0d3878f3868bf7ed053223c7117e23cbf38c5457902951e61e68f2fce24aa962e0c24566e8f26c262a8c7c9f2bcd6488f319c8aadcff4d4c29515134e5a54447b4e1a1ff294c5fab95acac9b8aec3ca8cae825054b03f96d27519488ba96722964691169a3285169a4a549ca963a08f43e6294a56b70b75391147b4c4ee3a988812de5295a6c99a621114a91f338e8851643e9268f29e9b95c668a4ad390d39ba731d0b552cec3e8c149903298a88f464408e29b2b4478ad07d6095a8f998fe6389b23c47bccad5a9566b13)
(br 96
(k 8 12 0x44c7aae47987f85a6abf1fa8f24a4ce6a1295fc5485c941153ecacad4787120d255fcd5030311334c698ba23d03178e87f1ac1ad1b132b469a268f20c41a4abf1a689a9e6a9f1172fd4a4acfb2fc3ed7f1510647a963a20c44d1a52a3c3f9094cd06bf9aaa44fa6a21f1f439133f933266fb26a92c0c3f9453d5353ac4d1e514f54d43f93a4951942a7c99a270f085cf48f5293a2671926661a273542c754ebd)
(br 82
(k 8 14 0x4ad192228ccf44dd134c6221cc5b1e6333516a26abf79c94928f39ba260fe992d65630c3f986f39fc343b906284959a4911d51e2b54e8b13634c8330eb224af320cc35f93722b2b262a0a6b13137252568a853ebe0d70bac9594c54f9abce4abf8184d5e6bf23c1fd3647915475355f9c427a9893d52eb29aafde60fe9b2fd872523aa088f1d66b138ba04819413565625ca745d8645d191063ecd72b57a54418ee1dc959c4123132e8834dd13329411e695ad4e27f4787f0fe1fe26b54d87f0774c87761cdc39a0679986712829993f40e124cd86835faa44d94e4a9e222c92a6c30e4abf1f661a55024f4fb0f386a4a3cd36b50bf1fd36c3113878c344c7526689bc63aa73881378ea4b3d3fbcc3f99d42bd)
(k 9 16 0xad1e69520c27c7f95a6c8c8ad88bec61894ab606a7133619e62a4914ccf385afc4d97e0f35fc2d1b44c89a7e6a1c4832545ac4e560fe47ca4469033514b51e2611f477d88fa7c46061072b3ec9b2328da22bf63cc440942418b7206c70fea927d36152d313e8bbcc1c56b2b2564d511a7c0d1e0c738a229913e79a849593e46cf363a448e90b3ce22a95f91b40d4e27c89a844763e950af089cd48135b1d42474af4abec878fe11d63c4eae47de62556e8318e2de3e1e71740c4c9524a8b740cad5e284991e68110689aa4fe20c79c7c9ac4d3e9b0fe4752a4453ea72064965625288a6a95c0eae257035b8a92447da6e95c0c45b0c40a4e361fc639527127e8fa56831032579afca220695d6463952b717e54c2c4d9a60e29b2fd8e2269b23c8354d1c6389b2fd0217ec746ca4638fb95c743a838aa42fdf691285aa1c4911524aa851a42489b0c425e661afc4797e26cbf2b4fefb40cd45f9f646c5f8a74fc2e6a3ed8e1073708fa393f56bee07113dc54568236261f57ab909f3e96a2bdf61a72b0a71d1113e96af38fa54d613a30cea9527e53c7f24cff9593189ae4ee30d131865abcc89c3c8b8bd2a48195abc8985ec4de67f4d82a4bd7dccc5045ed45338b87145656f334c475114a61a4462e9a97b134789521647e364d6270d21e47485a270f78af54e97))))
(br 97
(br 77
(k 8 15 0x226f92270309892288ab52a14b48c7ed0d132fab5025e9231e7170ae40c4df281ca4294811d65e818949bd1f1fe2644ca7a7e5f0be3a8c32f12e488614456b1f2fca1a261dcb1cfe3e7f79c342731d899135e88e9e6a514a7aab4b5286899fcbf8b8ad29ef381bc48b9f63ecde3e63e2045f40c8b5fc6c1d5525a899102755689491da09b488a527ca456e3ec8191d454f989d3c2de3a1026111b989d55b1f2f87aa0487264752f47ca223d57a3ed138e944388a1a3f113e522b528620df689ab4fec7)
(k 9 15 0x31c18ead2a64679a2c2dca51e6a121a0ff4b7c94b4a98ead3587cab6371f1e66486493c329fe8b0e2971178e9e67f528970fe7f9ec4c8e279a2d52192ff23a8698e6b1fe63a2d6e0d641c7420cb645bcd5e12e579ec3255e6b2525e89131e3a4351721a63a2eaf6489ac55e68b508c72067b10640cf62848ba541fd029935abc869f217e063b84096e5497c77a588e9f2a91313e552778da4c3f8639f34f5b9e64dd064c43fbe4ee132c71fcd322e4caa4be8b56c4c1934386889b260645c4d6268bc757a1f25ebfcf101fdeac92b4529de1a8187e91b1d5ed2cd613f8ebfc48d138eaf423b1348dfef90a93bc34889e244d93033d9032f41ddf281bfc548898e86f0f98c96d22122f91ea25e32956483bbf4a9569241fe9132686738da9c1027f4c94a499032f54e24ca70f37c97b5b3590d1238e9e6bd09991be4f61d4454f55ba042deb62a4992f6471d0815690350b2516206286a52869bab5f29319216d223e4bd122468f6a92489139a9c2b4a90ad8b97a65ada2e36bf2220ea43a066a454fd10e4b8fd53839a9d5e24d7f1b8b8b722229e6a910ca4d502ad16e21e6a516320af2fe362b503354de2ac98184b88928a7353c757a2a43a932b72bc8e992889220fe5b1ec834cab48a91206b4766e45e6b1557a858efb))
(br 105
(k 9 14 0x11322e9511e23e268b08ea0e760b72b4c855cb7138ba7c81886bc52a2633b4f88bb543aa3d16a712a7c88f5491707b89917959dc44c42c7b9acde12830899ec44e6b3b84a3d3e1374fd1785a7cf911e8b9192b53d819f2a521623a8aa74f18ba067cb254ec115a1927c9dcca285aa226454f99587ca1b5b40d133d9843d9d51e1ac648d629488a26c945a3c899111171554864a268b8b90b13f455928b1ae1ad5538234be8f95c549138192b13294c4df28f09f7c8a09c51152c3479877869250bf2b44e0645ca722b2b0eb130ee88c7d520eb1329d3ed54dad41930d3e4d610d79a2e7d266561930311a42daaa910f47498b2676f95382661f2b12f0d1294752a25d310ff236ac5c4466291c0c8ba564683fa144b4eb45226954c84b54587cad134356af94dae412b4b1152242da95073b86894a829511947d0f998409726aa56822964a13e812e5328327694915295e624ca54c85a933150998abe50d358a53f4914ec30d3c868f32d62b2745a3e561928e95a7b1ac95916276f1116d54fa0c6aa1a7c9033d84c8eb414a43552995a3a7c984ada971145a3e26444b92228ea2ad512989864a3a7114a919dc350324653d1345be54eb7)
(br 121
(br 95
(k 9 15 0x4dcd70304a64a5ca34529c4d71721a0fb352dc8b9c413246ca6a3258acac609f25295e4c4f946c6c49492c354a0e229448b564a4c66f033685cab49ab042e34f5664b154093f0b1151524d44c4f152c9515818992358f0922a7c878c954b0d9d8928b72a5330d45656454a514a51452d744e89d52d65022a2aca94db0305b9da7ca0a3a8aaa6168315226a548e32b5a846b1e4a16af92a62226ea924abd0a927e46c78482964a7f2a61a2a4bd26e418b4a964b0d859ec2964a5c8a55492527f0d4257a12b419455cc35152365cad5f2115424e624b158d9156342c436868d9252d4b98f88aa64b59596d3e4545256af916308d2b9267136881489ccad93e5e9f25296c54825b3d6a9c49fc9502354f15e9fe2e2d42462e46d6b6d1f24468a4256d9a88928af99692b1ab4f8a9c42a499a092384a0c94a624c5233e67a86ae418491228b62b2a7c54b3abea797c8913a3fa95022d2a52a3235e9354a49894a5b28a789156aa36711679da9f0b36c96069b)
(k 9 14 0x2a8fead12b27d5a7b1aa32915509121fd5a8b10b869f2459414cc8a94b2595a0c498bd2a454941234fa5abe4f626b15296a7be516054c34f75b23a0ff5186a9496a4e5066a44c9ec5c4c9163096b0da8be42856a285619386a9b48b51445ad6a31595a3c45e862d65623440af447440c962e13e8ea649286f5aaf61a236bd2066a89ad840c342551a27503171ab030819ac4c51529409aa2066a234d5a8cae2a2d5154450343c8a96b172729488d9ac4c5066a21a24e2a9945c5cad6a32b7ca6c47c4a9732b358494b58a91d43545454b57ccac53e2a86895d9c7cd3e268b47913434454892961a81ced0b22c28a5cc2e3a27eb92964a8a852c941d5725152b4186cad061458ec2c2663a2be5315212204a2d04f18e8b90c240d164abd1023a84aa12752d52e2d445a55128a85acacacc951d4454b0d21a21a27f4f87cb52a27e959174f8a92344c5061a8acae8a4552d227292230d5abe44fe4a43438c552595c0d36b709ac255a2e4b52b456cd44750d444f6a9478549062de7f0d0b59a9523256e25835d3c5496a7b4690715958b71ac5696c549294745acd62a11f1b7ca4c5e942568a79f244abca5ab66a13f6723d4f5ba2e26c7))
(br 125
(k 9 12 0x23c8d10656a04a504ac654a608c920c9a932938acac1fac944d1618288ab4c949c5c8a852c455a26b1564c0c12c81294c18e992bd1aa5c88ca2ac91265cc74d54a891cac64847c8e3a8b5e856c2447c649283aa3e6226e47110c911ed59dc5606b712224ac1455261928f0fd64915498c991c6c26ac991b55162652b4749b5486a84c94b25a08d52966b2b2b48c8939a9350a798a6a8b8ab260613f92cac516471d2324fe4a29229e8a4ec8e3a4744793b1964a2d7abf11e0898ab256a3255e23abf2328eaf49102f66b13448308bebf9189aa46bf8ab25424749fc444ac8c4c8fe2774f5bc4d5a26a8893b6a88cc5532a907b47ab44ee2aaf08d0fe44b54449d55219247dab3b22a64a3a889d55a2625f2771522532b7418a1c5c8fc441d5722e51d0c218c7b3ac4532544899022a622752265aa25aa4ec8f2268197d6f3112b03a9327147d1e064753589c54b19495b85a9725ecfcbe0f6a1a64fe172a4d8d6f51d1e11d5cd8c6a9325e88d265225b4ea7117a9d5fc8d36c7)
(br 77
(k 9 15 0x45c126992f4f72b23a919438682f4e617a739fa6416d025cc3c5eabc4c90224a738684949fd053139a65729f95adc173314f9354ac95af6461728ba7d2613fa1c34929161168127ca94ccad06bf22e45c40af44d51a4753243c9f5ea26b608d949ab2b103358a888ad51d10315106958b92053f450814fcd5f22530f22aaf11e5c9aa9f10f919452d50f18656bd0e221e96a57410ea4cc76d25c92988c344a61a13b298a97b27c4c8615acac8ba2be56e27696a72d50b54c8929857a4090d4b5255bd042756f1d0b5468144c6468c29f5ecd4a58812644f932b52e4b62a488932b52dce33104cab4b52125aa4ab92d85ec7c5ec3ce217d3b2311a8e9710915b8af46cedaa11aaf29eb711ab5949470615796f29475331527224cb794a3a2e4b70ca28af68a2662a9a89aa8b4728298c3d6af963c4c3555a16ad52a285a66560ad9ac4ca096b2b7c84c9fc9f1354451945d3ef907ca2ab52e52256d3c98a6a5687ccd45acc68f130998ca46038d455e992d62b2b6391b23486a2a991728111542e624fe4a4651b4b4b88b98bcc49894a44c96869f115389063e50d5c82b26d206528d25220676d522a91a6491af4a592cad7e1321d65a5152d8c825616b59490b92d0ca5a76a3c4c8c812a9930c642654b0da0856a63155a923224a55742fae24fe828192cad6f03)
(k 9 14 0x2b5330d45c8b97c25652832521313052b290be419724c52a9995adc4561a1e2ad3262ea726a24b4346c9f0d52053294c561a30515092b050343049502c1a1c6e2ebf0a91ad5a478232f9456532b4184a55b13057ca47fa650616b292651f2b5b823e371305a9328f8acad8e27ca5a3622294abe16ad028b438d9b55ec9538c915a45d15649ac45c94a4ac1065368ad40cc6870b098b253227c8bab48bb2492b049abe6871b07cad4ea1f28a9f416e818ac947cad6521f2869258cd047c9514662b292628ac2d332b5f846441c54f99b88a9f33789ab4898894654ec90d63e45a8fe54a951e295072b15a64894964a58a53e4b28f95adc42e4a9888aaa49aa2a4ee4a8d9b82d5154c8b54556f29102516464dd4f8ac444669e22a999bbe445692419159bb555a2224a4569d66227633452322bca7284ad9bcd45bc348ba9f156491923286c2c2849d92c8c8ccc49aa32f9046cd69f1595afd1703))))))))
(br 133
(br 94
(br 83
(k 9 15 0x21e9b22c9088b5783faac7fa2e671315632cfe3bc87b2c429823490f3caad2e4fc7f9ae4faad16530af07b6496f3f1314fc6c9f8ef91a424a51b989e30f4d8ff4cc4f9ff1b0957889745d432e44d62e3ea86c13a91b50d3f3f12e1e343528b716578d0e630f558d746c90a630f659cc28f0790907ab88ea522aafb90abc3ee422fdfa476128b9f8ff20e7f1fe7789fd0d0757bee6609e93e86a524627eb7286a548ce64852924652bc6c69b87a0c1749a9ecb7988a1c3c90a325fa0d4a43c9290a9f608892fc3c4839b87ba7a7c8ca9e2757ec91fea78a52af358c912d745878c6529232928bf43e42a51de879163f8289ecb739c8ca7a8e22e7e0aa73878849ecff314dc0c288e2789823c46d0d63fc1c0aebf9f9ec973068e246bf2bc81bfc3ee433f15e23291c267f39165908aac85fa48e1a18275a28c1928bf9a9213c5ab47418f11d42fe7e7792c306c62fcf64685cafceb3513346d3f5fc8c5f9de0e2bf2367e60adc4592146e0e4b9823067eff8e84b2dc5b9ec9705c9ab3f1726ac256f3110e3d9219e9ea4dc8c3c67a515258c9177ab061e21a952069f88d57d0c46c5c1fd323a89fa0c7f8382ba34da17226494a34af3f3dafd92a3)
(br 68
(k 8 11 0xa516a84a4246d7eaf057cccc22dd322dc81afe122667ea42af7da0c40d214e8ff24286a06d75b883236f30a5408954de362430d79b5d5e49d3f1210cafd3387ecde36205315bc0d7e8b11f3bc2f9df3f4b83696aef819090cf292761e13f79c6c3390d2d4fd9fc0d7e12a262b577c6c3f9094189f4a8b5425df0322e27606475df0f6b88d90f23a95cfe826121a50636711417ea4a43cfd4252a3f492c3dea8112a1c4849f6832567e21b6320c9ac4e0f2157a6c3bd2e1fe9f2524e8f36aa5e4e1de9b0b535d1d77a5c55ca69f8d8ef1fc26273958d51cddeb70ef8da522848496b316aa5c3054192a367fa7e1ecb)
(br 78
(k 7 12 0x3ec810fb41936af136b70779169526d6e13620d3f0f1ea849fca3659035fc8c32e7a11d99c2432d0679c85f621e3ba423d4d578b2d321fed745a5c51899ca5e222e99ca445a2e7dc74999f7650839eb554590c1c45878a82811c536475095047110238a472165879a06ab26c8313238892c848ebc441d0502a35fa941ec849ad46458ff5588b6b841a7c1df337da5c4f884cf441c95de8ba8d96c1)
(k 9 15 0x32a62d71422a56ebf1062070d22d6e12a20f2186abc9f6b87b5fbcc419e610d9fbce0643c495099194b036b8ef24294d0c2d4f72b117226b590889c852978c1d5e9b10647ca620dea3b9338393f0a3095c8f526e833bc90a525cc1c77840c5e0e9b5784ca9492a13230a5788f18690991c74356424de127893f86bcc939e23f5034cd25918992961ac95fa8c1133bc252e8383d66a7fb0444d16a526707508611c4a10f11c50a3ecd484a041c56a20612a54d8f30bb3126707212a55faac246991325aa5c3d5253c87aa64869f0ee4fa8e4e16b314a492a82206626724a1ea5acae6279878356629492b48ea255256779e6663bd3523aa088fbbe7a49e6a97262a195127e6b238487d2a499aac84a7c9e9eaa360b2c5183f87fbed2e831fe8b08c9eac13e9167d8a0bd51d84a8d2a3bca32125a8ef519173f10977c0c4b96a54cef2e6130f4d8b74c428e127d916a509f5191707102971f6424fb2065f9888da8e0eb92361fe062dc81212a587a6d5621a7fa2c2e50d81a3624e8345a7c12eff99899bfc98a0e9f8d89787aac778ef8d884bbe064a4672a68b9df1b13140c261e9b6b829606ab1172d6069b1073893e5593320c99c1d528b206938f11065cc84adc9ec62667dc8c3c4e25ccc6a24ccadc5c38ad636192529031712179a8eb19f438ad490bee7e26265324559c48e8da8145a8d7e2369b2129f2a63c5de4253ea316e43d5642477d8ca98b577a2f1b4d85cc3c91c6d3e2129f0f15c9026d51cc413f092d636213418785451b3b90e711f621e7784a0546a523642484b551b27a7d9e6627888d93d4d6127d40a5c1f52e26a49d07094f89f0834fd4c4267a4266aef26b1751b059675))))
(br 85
(br 129
(k 8 12 0x2d41ed733116aa507f27e6252925608af27cad8a81fc3fd05733115e92c5445a944088130916c195a0c948b59589f14f308a79d5325f125424f65a9fe6215f4f8a87f52a6ca1a329489f2dc3f9114fa1e7b9889f53e2a20c912b49092b0f528a560a9ca289f2064a0fe810fe33a366a13e54d05171e633d3cea20d2b14f88a7c88aa4928a7c466e26b3753cbe818a84552540ca426ea7bccad4093345d4f3acd582125acbcc9295a41c244ae7a2573f4190d21a8aa044c4fe41aa66e2064a9929d4abf)
(br 84
(k 8 15 0x4fd0730441d3f8ea2265196b52946593383b54528bf32c30a0c81106a59a8652963afd14a26c772fe6a26c79afe2e1dc9b2fe7f09172418f3295361832b65c3c4450644d3643d963cc65ccd7f150879c48f8ee1945317d226bae52e26c485ae41abd4a32c87a0d821fc95c3c41917117abcad36af8aa4c8b8cb999114761e23b3f84850b544ccfb958c18bc74419365f8fb95c462a1073ee2a4ac7427efb8ac442bd063ec9965a9453e0ed590a7483a8225e6a418d3262a0c3c83c842fcfd0d4a90f44d364ccd31ff1b2825051d8bc3d9646cfb13f84a3687cc43d66a4f63ac1043305466991d8dc1d722423ec7dc54fd9fa8c8ba7e22337458cb3fccc3ce8299c6d7e75)
(k 9 15 0xff0705ac1e3e7fa5c5a88b96a4cc1ca55189d6982b54eb94bcfc78897a085ca5c45656af1e2a78f31d6833f27ea0c6d322be4a25c7a87aae52e236f517f558398217cad35c4ca6c1ad46bf8aca46090707f5ca5eaa17ec19284dabc51afe2b1d0c18f97e17ec15782e5224b97cbf3a883ae420f3379946bf304ff351e64d95a5f8bf0a35fddc78d65414e85fddc24278a8d7f3517f413aa962e810fe13383a1a83578869fcff568ff2bdae4844ccd38e94f46469c1d224190d56cfc3ee7e6094f52e0e86bfd4e41c9315a53e3a1d66a23ac140a8c4987524ce24194e28c475f695a0f3323853a4b33a7c849fc357e8b1070758ec845bbc5a60ef2b3ec34d6ea7053b4d6e5f9f8a314a22e5397e0ed31214e8b73aa5e3e242a525628c45cce4307083458e62451d1cd2e51cfdfe47d4314e5fd2550cef4f14379a6ca0c644552652c5c5162a19ca2a827934cea4ecae1e485190ce79cac3ee4235e2e0fb40adc205479988148511abbce571507da2e99c1c889f697409076aa755e951021d5fe0ea8198878c345cc852e34d0d21253c844565686d6432d0a92a2a495152553a4844b983173f4ea8121a4fd0730642ff8e8ad17265a34305158b91632e12811a634d1aa716a146bf48898a0f1b5c8b9408b91068ba12ad1a6a7609d66a17ea796a849d4a716a8787584cc42d52a5c996972562d66a2bca714eb590c1c5a853c1e422d4a79ac56229f)))
(br 87
(br 121
(k 9 15 0x8d29422cbf133ec949f621a949e299206562529932495a26813562a9b2424861a6092b45c6491752c3444d3d45b562ad71065484d9744564b0d40afc9f899a0656254d58b89ac5e1a4a49ac5de2226a12fc4f9321335758d029b20c9aa523ee8a9590c1c649215284c9925953d52c8515869252c24d53950c54a1a7a2fd3d5284ccf62a5153d83c85aa2844a883a2c45a05428d07b50b244fe2a9994bbc2b4be2b5de173216b828f213c656952b4bf52917484fb23a90a52d729e81afc90972949e32b609331f486952779131f6830a7ccd29aabbd02ad2420ef99d3c4cddf4740afc4c93e53d391ab2b5488bd5caba1ea2a074f2574740a6c2c34f9a8a7cacfb44c4ccfb40bbe8a4443c91a5acd68e958aa4ca0a4a126d72fc1762a4ba6e2e2944cdae95a9f158185f12e8120ed54a89723a6ac1c9594f4ae2220dab15295521ed0712595a0e8323aa0a42d74f826d2e1e45f9474da362a4247d8518f62e91a8399c56c281252455256a992a112628502469329483da848d6a94a12e9b1f67b64c85de9d1033be4a2672b45c9c933b0bbe3a09f256aa254efb0c7477b264249445eb6d722a24d352948184a4292bbe364948aa4a2fd1326e2e810c92050689a2c45d026096111ac18a91341e4295090a563a9aa4a2353f52c2fa81518c146d3e2aef9485ac844ad3e44d164ad2b1d12b53d365f91783cd5e2484f122a7893526af18ba4a4fe82810618a941909e2991064fd4f13651c5d2540892c85de1df3f22b4f45b2422d424d5e290a961a89)
(br 76
(k 8 15 0x3fc569ae5fc0c398ad24ac922a9ebbcd781a24959214a686474c95392b448fd23a444c90efb1ad43fb567aa2c860e45c53c84ef1df2b19253d4e2a3c507456262242de5729125a79de2de571581a6c839163c61a1368397e812962e2128926c44a54103152d965de2548b91581a6c45536ef8789b27ebf45c7d8894d8895fa2c13735c557e4dc0d924550722a44bbd3ea320616f2b4a9072067b12a819adae1ac4548941cde1cd4a950e6a953b4c7e9e23c4818b88d89578c75de3f4f1868fb29cd72862d68235cb53567aef4b84f5aea7224ad1ae444f15687fa1a78d051295528a926e1cc8195a5440ab41aabf4589b40b262a93)
(br 139
(k 8 12 0x5387ecddaf030839129f6488a8b983b24d52870320f134086bc5507224a1c0c83c4d1a9b08127c8d295ae2342b52aa55384d51a52a546ba04112a527aa12529aa55026b83b4c12b35408bf29d1a04d95aef40c55aa0a140c1c8903fc1d029b11a22502bf29d9244c95102bf52a8c4a51a4a50d46d924247e8f584d05024a450d414ac7464cd5e215aef23a56846e6a8b64a9d2e12990a3446ce290b24818a8d7324152898d8a911b44a54e34148426a894abc54a3ec2955a11b3c66a8b64a9c2a4951124a9ea812e686d714f2245d40afd8293)
(k 9 14 0x112951169f21245851a256e4248b12a899aa040e6fb959de41c8aa9c9f8f12053627d46899aa344d88ca6dde7d87da0cd39585097e53a2c81a8d821de86a6e0e22c9f17e4953653c0e2ac91de95a0e1064dc0e2ad509aa34a55493f77883aa69fa543257e22b3741c0c47521494a1c25069f519152949d26e8922a40cb552b5ca7699253ec4f9de2d4a79aa34d520e1f692a0492a7d12c94d8b49584693e8328d82116a1256952fd4a8385f93681207373562a10345b248aa3445a954e0959aa04106a91463ed06951469f9aa34484f1458f14f881a431540b247788329da627d03518b728d16a54494441936538892849294e8d8a8936083d67f414940bf92a4d824dd258ac0d0210220d4625681a0536b70b74494e29d464da342d65640e2a1af030fa53d1b2b60a4d2a234b70818390789840c561aa324293192958aaaa3378a8c935d2b60c0d16284b708b3db2449489d3cfa1f5462dca345a04928835390f474879f43da9d4628c1ec6d50992a745a3421ea77882b666a7a062a9377ca48aa0e44860a2aad1128aa0d262af2b183432fc2b62aef949033bc9593e3bc7f9e28941cd51a2070f11549cac9f888fb09356bbc8393540cef8482252b2b22a90bbdf6832fc7790356a1ea75290d4fd030c32b41c126ad45afc54a9c20c40ab54615b1549bbdaa87))))
(br 95
(br 129
(k 9 15 0x8927699a745de4a5de126092598cdc8689994a2b3f1e24095359d4f29e44dbe6245d4f8a8a5256425df3f3f88ca57411df091aa4ed3cce9b1323c62e8d895c341aa6da8c9511485e61d43c532648ad2d6526d15a810a58d9295b883236913253226478a95e64f15a3c54a5a9fe6209f370999badc55666a584fa7bce2a3cd170a59e8ff26f1b1e2f39aa4a6d0ad9aa4a1e4c98a89e8160a4c2250232582324d515b2913a871d422a92a25022253a224ad6aa64ce0ea4ccc493dcc244c99fbbc9898223453b24d53688948d3145533378d8929378ab241031544b54328652745d2344da062a5a89b4fd156aca46a915888b54ce521b47ea24c1a09d424c75369212430d3f4b5495124ec40a6e2a995ba2c2045c9d66a888894c8305267506d224c19aa2a81102d52955a454b722e3a91594a0445d0206d92c8c4cd071594a3425275369128aa6484a32264a79d646d51251314566e9297b59d07092d67613e8acdd258b848e826aa2a834ca96aa13635a64459d4355164dd4f40c549ba9e4351921b299f9291d535989371174f8a9b486a6a4c64a0831ae6f3b26d4f8aa243a9374962e0e26d4ca941073726e40d3e2a2066a0ca8b1068192b05921334188394cfc9fbbc252c14c6773726a204ef8a86aa249d92d3de6a3)
(k 9 15 0x9f27eef32c798a5265523cdde9b0a96592630426a8d13a9965aa4529061e715498a922a9d65bbe667f192438ef46c93becea1123aa0490b549d4c88d2dca09d410cea44a65063050715a5095281274d5998c10ea4c9ec86a524cadc608753bcf6264ef5bccc8b9de26f173be2a26f1760917adc6d268b0897883acec84a36f34088d9e2755c8a5474f32647e8a7c562253c995063a7508d95c44a051a16a895288d95c8da2a81236b93a84d9131b79cd5523551d14e3fe4ac910683ca453e3a2754e419d4929072253a6aa644694a1fe831fea72e4ea3fc814c9e6a90b55c8c13c676236b922a9d4c892cede69f909071414ca52fd20ef108b53a4b151378aa0f1b09d4c95113eb99194f4962b27282288b553d413a853916c994893a42c9474505fa90d8d154c8a0c851579cfe1a41c90a12a5103150d532516549027f2773320e4d883cec9f1b09d354a94689b93a6aa2d920fea952852a740af15a7a1a750e2894087ea2b371ea8e8eab94fcfc9297227d967d8d5172a9129305ea78a049fadc9e2e13a99252ff26a262996a86d266531542490a52f1030642354274652786f618a9d406b40a74c18abce9e0eb214951d4a5ff331418e8b56a85553b1d2c6d54ca5226de613779c76123544d5023edaaf30752048da7ca43a9424e8a79bc7b6aa662b3f1075bc670998e86f79cfd36495077fc6ddea3))
(br 91
(br 121
(k 8 13 0x516222263a8aa0c92a221614093aa54fc22d2ac18e84acfc8e93a9f8acac92a7e32c3a941a2ae55235d0714569c7c3bc3c0fe8322e568388fa8c8b4dcfd2a4fc9f983411964a884a548ab2d3a78860d05095cc753f2122a0eea322e9626c4da2aa320e2429595871255368b9f85acfc2563e41d16f12531569c349f93f21a92cdd064a5251412d67f2b4d91524e4966e9f6bc0c455254e90da0828b3f4d844a2c9b4ec859228b2121f250812566611a8b0c14aa8e9f15949151024ea9490a8226d3a1954144cfc8a9431033d4c6ce22c99505099fa5c4fe2a4de12a30ea264930f2899497213689287214ec3e3aef)
(br 76
(k 8 13 0x7369a9c9f9fa0a6cb1fe831fe939385c9fe951117fb2c9b87888a2a514b987bd4fd69cac3fd4e3fd961261ff09659fc7da0e424ee204b93fe7ea320e41cfe5c87f78b4d2a172a309578b4d3e1073c67e9b1077887dc8d3f23aa2c1dfe9545c8409f91a3b4b24a94bf491a0f211164fc554625c4ba4c8b28e4e1d490a2aa39fc34434475233abc67e425214552e112730f1339151d48939a6c4a6624ba2a9387884a1a92d048a89b87ca425eaa5287fcfd2a87a122049d8a8972544da95e31d51bbc458a545452a2aad1168927e7fcad06084c54e73f3fc51d0d4e4c48324c3fd4a8b6b925454a30a54555a5841ba0c3b44a2dde173314549487595cfc90a4a958736bc3c78a5286889929298abbd3703)
(br 148
(k 8 12 0x13327e7eb4c499a64dc3c20f3f3fd4e4fcff3f4515a7074ac841f4b54b893a2a9d0753e94e5acfd460fe7fd2c6bc9c47453b25473f459151fa83d3c90a4f1f16a122d553cfda70d27e0ff4ad16ad4189322c499169d6b9250f24ecad3f4d8c10f2699824ac3d3f53c0c999231259199c1b4ea92a2a734d84554e792752609387a2a7d4b8a7145454f24553a9fa6e0614e3a8958acfc44a0e2062a9d12ac1518519d4d524c9fbc49f8439989fa6d471511556925515924689fa2a78a25aa2c34b1835722b553ac0d16ef)
(k 9 15 0x1de868773bc7da669529e9f895224c125dfe4fd3377a2e436521a9fa0658531485de1fe8b40c90a62ef1f684a06fa4243bd3f98903262ef40c550d12a29cef518a340d363fc9fa66ef45c86cad513d90a5653e1a26e0629c8306ba2e7b2111690c342548b99a1f2b13d6ba5703b2c4426e5635c9b819097789ebc427e6f4a8ef1df3f4dd164248c91a570309f35e46d311f6994f519112570328d373f86d0441c8a9a6a707dd849b8acac41cfba283fd52a70d38394eb99ec845389b5aa8a35c9b8ac0c49e9e485275ac36224544fcff538fb14f7dc552b210ff458538df4f69c346b8b54d9434c54f0309d25c99a7e8b5164286bbd92465154248893f8aa1f2b27a8a84ab4e0f2124293c3435e2b03099bc6321473f16345c1e420e29328c831467da04988fb236668b8abbdaa41c7f9a6a713a4d8fb2129f5c8519a6a90f13567e7fa2d4e29e89d05334c53f21e51a7f434ac841649b45cac69883b4d4e3c52745c34245164246f0ff549aa0ca46c55268b998930e69b8793f12b1543cf11559fc2546ef8edc44acef1364654f030b551a0669c3486bc47ea063bce642525455027888b34cf186944418ff458a7254fe2a521256fd25725435124244da7b21256fd1a64ae7f0d3ad054a27c9faa4ef0d34f8a34a9a4518a34a9073053a26c86a8d1281115488a3448a322d3a4fd074a89faa4ef468cb28c951829d1964d9164354689408fc838d3958f1908f18693343dde758e8778d729c92bbe068b1123f88335c409212461a78a253e35d3a40c8ac354ed3092bfc7fbed2a20e952428aa248aa7ea7868a1a9e06a310622a90cfd463be1e4353124b1581a6d922328ea2a69a9c87cac9f8a752a2b2114669c34419ae4dc0c8190345bbdab3b))))
(br 101
(k 8 12 0x7f34c778991bc931fe1e9b0eaa30758787551a7c3f84c90eef518752127f08dd05093a932a34fc8c999f684a523bd3210f8b90f46d0977a04778f58baa48ba7d262347793e994ea5c10f8b89795a34518d349a652a12ef31728d9fe3ce228d12e23669a9d1a12b8aa42f349b544d90f21ea344926a51361dd264acfe99548224ce5192f1b11b44a464ba6428b0f4990d1413ac6d2e092d05218dc3d46a5097998a31e6938787528c3aa5c4ca4e36d577ad453917518a34091711f1fc6f3fe6a755482562e2543acd5dea32562562e1d4ff3cc1bd27179aaa51a4ac3cd2e49aa44a93a23a9527546236954994f1713a1d546ef52829c9d8b92b212ef45e82a51e649cd346e4a0de78a24a513d939465c9d6120a344c6cb98b94f351127888ca7b0929d2b3a89ea43097991b8bc753ec1)
(k 9 15 0x22aad106c108ea764e20c651cc9d4360626e8b8d90d22b1b5a84c9064d5830325d72f312149d0360a2e49c86c0c306064bae5e6930f63255a1fea513e779fec960877a2c4bae42a52e45e1e4a606c149a9c3be36818953be1e4a43b93e32475264a0a7af348ddf1b0e65492577c3c1ee1e3be3632477a6488a961a1fcef6ac0d6a9b11720e95a2e754a88323ed754913434a922e3045061af164a555a24c20e5335cfe811078b8909bd3a952a57221c7f21a504972255245c8e9e63ccb52667e8ba54d645c64ad44ca62b93bc7c0dec986a2f130ad2e69e1930d5a84a9726f0952e4a6359fe2f075194f5047893a990fd6ba27170f31e637d044ec948f82051215b573acd66f094187982b503099a8929b483819093f5158bcdc4a9131b22a92a3a9d6bb049891519452c34756bad53e0eac92d441e7e8b1e241e7e3c426a7523af16491b23af152b04b54ac5c41cb56a94a1d490917789bca592b1f1464a94a28c9522ceb3f64c341ac832367364a1e0d645b241cc8b21a90a4a8c9ad9357a7c0c2e51a234b56a932a92364e91778853434294e71b5a853274369928ec6c9a82950a4a8eb1d0c23a9128ccd62ef160a7d4ed3)))))))
(br 138
(br 83
(br 129
(k 9 15 0x1b5066b9c46b93e55a844f9164ab042ad1a3051b22df69127655861982752b446d4260b5c478d360a7cab9e947122ad7d89f13d98ac21ec7157b5c6b98657a3c2fd3eab46cd4254c216e8b2d422d6ea3448bf2acc306d4d89b45add2216e9aa2c499195ba5582136b734c1e536ef1214d856b0cd32aa56a6cda24d0f2b52a6117e57a8d3230cb5142830f6559214dc3c2551250b5c4ea3655855afcb745a451b291062fd3e2ddae20cd73889ea6e7d9cc5f96e9d16eab9088b26c47bec4796eab18626afb0e25491b375fc6d2217e56a267d88f2ae7a790912e94a2a4d33ad5494869a967626a75295571960be42369e56a0e27c87d3c5bc1cbf16a4eab6962646ba972911a9d4d84797e912b5f62fcad1a657b5e364fd470488b799cfc5d2fd4f3c845cd4d35aab50f07f8397e9f55c444c51326cbfa586b919225864dcfc4de321b512af146bf08d24cda4bd2a4f97e498d87e9368cc6c8b17e61a849484d97e3b9dc861a34c8d890d3e1a16e8b9ba2445a3646d3b308c12bd47190c33d8c334e37072761471912651bf6364bd1b2dd16bf0fd225199f89ba769ac1d195789ac6d7efb2362dd1620e912653e1c52a9b39845946bf17e7f08b5fc6452d16b723645b4cab9462fd1790925888b748a6d3ac9)
(br 125
(k 8 12 0xeb1d3257e9d27eab0d5294c92c89d3553615f1b354ab9ac5c4fe222be3a64861a949aab48dc748db262e9508d0af2dc4b95e994ec844ea37178e89911a8ba3c9fa669d23a4895b1b889aaa926e1fc9d0c6c10adafa2caf998ab05fb253aa39f81468d1c5935123a5693564c4449a32c1186558a9236a62731f31a2e2fd1628c4d8e6ab0c6c39fa4636f923a518af479334753a122f947636122a314948c6c45addaaef)
(k 9 14 0x8d11a8b45c9188b34e270d11330cd386b248d83ac6da643c27da723908cb26e3252a4f89527d3627cd754c6e2f111568b91d43c4a667176582ad0d9da7d0f19294864a861a32d57176984fcd422e532108d22e531712234d4a4c9930d9182fccb30d1a1421e582d34fcd42854a285930d27a15a699b963a48a5236b294a3a2bc9ba7d93178dbf423cbf4593e4d517264c95182bd3622d572189854ccc648a53262e22f1d54c6d86474c926c8eaad0d14a46e3a2747326caca631b64c5c8e8d526536a9060cd5299c89d294b78e888aacd52955a8b69c1c35d1d4691d4c9aa132af11e8ea524d5aaa389830652a3226af6194b1431b038c348f1421e5af1b528a10eb076aad48694b26e52c308b46d4ac169bbc8b91f558879160eaa9465833365823c9d60cec2bc6f9dc5da628c9b29e29f5b09f60bbd169d8a330d36d30459828f998c18784c96a60a3da6cb918cb34c6988d15e7d0afad91665a4e525715e698e24883e98c7560a3c2dd462dcc169a743f91687860cd5a6ab8985aa7c4689bb4d6ac91172fd92711324993b4de2e47c8f09339afd9613e9f8978fad4bf558a927e9b11347c9e47cc64de7f1961a4499861aa42bcbf51a347ab4e6e26d5113f358fc442ac613c8912b49529414737379d6aa34d921f4752453313e610ab5699232d235308a274956491f4fc93324eaa38cb0636f9)))
(br 73
(br 125
(k 9 13 0x4753523ef90c34797f1729e32e3e970f39a91d9b8476be993ce5623c8b25447aa44e6be9aa062eaf1964757e2dc569e68ea6aaf4a88e88f88adc9ab2c799218e895a0cf32b622af5483f8f346582cb07f8fadc568ab8ea329aabdf21aaf31464752eb714528c7f1ce3a13a7f79afc204998e9452c229e81a2c75e6af77ccc23c47adc47946bf7c8af15e950bf2bd0232cbf4ec845f8c64c94f2bde6f9047a8d863549d5f8f357bbe3a2b451afc439e6af0a93bd46324b0bcd5e8f17ed59a8cb8bc9c5591d4455e2bc2ae3e478569455f355482adfa19d6a49d468f1025492aaf2969a89b49ca5ab73540afe2e32cab1962d55618c93c5d468f26a26b2b2b66e525394de2eaf2569a94793afdf224412b1d3cc328a2ad40abcafaa6bf77c6c23cb79b8b7a3847b0cb729e20ebe6495aaf256bf8888f21c51827c6ebebf0c9408c943abc46ebea795aa3aae6a2fc9aab49bb262f03)
(br 129
(k 9 16 0x619ac9f236558fd34cd6ad23256a0c08179ccc5693579d3c4888156cdd562049ba9ec9135a78b79bab44962e9a9353f66e6ba584266a6b8dafc17f353cd2915b1713745d7e34d5e6ba5b5c4585f9ae36ef1924cd2f7c8d718253d5e5a95a6318e6b95a752ae6a30cb516e8916ed715e55c6455916325865aab65313063b551e106d55655e12157b55de2fc30c63d95595fb240efa2afe4220cbfa8b565e2d4619d457a64f305aa3c835797f2f7c8b72fc2bc5fa864a0bf64ab5862c6fd34d6a4b1565b95e1debf0c14797e77adc8c95f77abe662bca12c664ab58634cfd5a9845589d5b84aadc7b23d5e2dcab296af9298611e955aa36520c156afcb0abca78bf568a7afd56266c1579f455860a5428ab55e4bd335fa2c23cbf2a464ab4ea2a4ad2850ec30ad5f8f318e69b55422fc8f98ad66a2dc92abc578b792869abcfa4c8af2dcacb4d6a2b5868f0514a4a7bcd5e5bb5c544a485f40d7eb20d61e65f40d7c2d4c61f48b38cd69ebf88cac2065e6b89ac6c2d66a485256aa532f7786196b29186a3cd45a96e6195f2f899591565796f290d640c4494846ebf4988911929134c70e2bd6eb528e265299793516a5696f29afb0e5626b1306b95a87c467a9aa631715e2bdf22bcc39a8d50f6c7276232b0be56986204ef244c95f85fa44c9638ad57cbe9e9b)
(br 121
(k 9 17 0x5ac7c8dc4c8fa262fe369f0ab2dc9996a4a51b28abc11e41ccd5e23d6aa916a5249511f273d6369f88cac0d75797f2b0b569c7e2244c9b16acb87c844d99615269c75350bf408cb5492b11558af017e228d27a306933540afe361366b94f4d57e810af4d9ae65a56531723e2bcd3958d3978af24295adc8bb4d92256a915253da72f6a89b22687adc32e2ea7b4e522b451afc44d0945d02af12232cd350ad66b0d23e2dc93abe56136559970f094a6b4b89a1e938204ad3ed5ca2c9e56af06d2bc7d95982d309597a4e15aaf899968ba78d30814451eaf47c0feb70614a86123652af9594f45956d715222d6ecb99855c4c958af898ab46c579a72b88a3c8792b578a3a9f2b69a6c57a36bf111879474bca3cada6cb5a811b30ad6a20e35155a3c5794f69a6c4f52912a54902ab2a30d57b5c063a5d455e16d46d2636bf15269b2e2ef90fe4f95e4a51d4d4a18985796b4b16b1b2a2888c9274994456e223172655228446e924ac456b2b4782366a4264eb5147898a7c464e53e1eb7088bd6664be5626ab54262645d3329309938550f94451e37d1c2891b31a7aa5964ac559968d95195a5e8d14653d094691b425422856b355fb1c94a3e31e5e2be2e3545acd6362842b50250cd48dc76122529b1295b890b556acb878569474c82652aaf0d645adc22d5ead99a045a894ccd6e6397e9127aa2a8e4ceaa5ac85f2ef)
(k 9 15 0xc74351704595f210fe57a4f0d11e5596a204c957b1e27290a9659a60a1a8b1c93a1e2acb522ea963b2c54b4e5612b1f17f4908127d7e65c5c4a91e57986699972b8dc448f8a9254c721a2fcaf948a163c5e562671d4a4948c78e845b0667176584d4b0c752a4fc7c2b4ab6b93665c5da631d171a6255872b0c74793e2055e9b055ad4afb0e6b1f2928e9922ae6a142c9869174f98ebf02a5825a9d49127e6a9482fe929bc5e3acb8dbf48ea521431d848af2d4ad0af2b50247c25a622f1d4a48ec25962d431d168bc75290c78e88b31caf94b0c23d5e205295696ad39593508b5b8ad26d2157ca463c26261233526b17048afcad2d66a94851afcaf09128693172663afd05aa7cad9a826d5e5fa04a18ec2636ef0c71828f8f840ab5de23c9b12f1f08f3f8a92b4b522e4e051b0a055eef95854c7c9f0ef5ac3c5b96a265172ad52122ef4591122d8e21ea32ac23e2ea960ccd9618651d455acac3bd6a156d73bccb1be670f12b0a3579834b6b936256c165c5da615aab16a8b98614ac3222b5698c318687264ab2aaa8c5e6e30cab8fa3c30d1e4f897ad517578c331e3e9b1172d5a6ef09b5488b1eb17608a52a5860758f91f110c78f9de915ab2c48848a2c81618a8cac38922609de1fa93d2c9b95d24236a3378bafe3631ccb28f331966396a47c7f3bc8f31d867515e2b44eadc1455aaf998af2b586484915aca41fc8f61865a5c8b28c4dc3d6e26cad578cb15197a6d8e990af9ba72233331338c91b4f94a3a2d4638ce4895b4f9aaae26f9))))
(br 63
(br 125
(br 99
(k 8 13 0x142ab2b44a9421e6af44855942f35fa341bcb74c89d11a4cabe4216e8b16e9d488a92bc57a5455a6c2ade6bf0779ee5a32ab5022fc57a641a66a40aad431d28e225e613aa913faaa66420f35fa64e21e6bf26d021eaa926cab1568b2752220cef44c20c8ba8cdc196c28156be408932e8e9926d6a26c79afd5615132912cb23a26271a3a6d522ac4c957471571d1565fbcd4226aa8984899de9125a32a04a156b54116ad9b8afcae924aea22bd0315ac325615ac38bbce9624661906ad0992ad7ef39f8ab2fc559cc81a6c4d84ccdd5ac3a3c441169b5a8892756e24661cdc9508b369f28356826e77030ad4cb0c8ba4ef31e63d8f341ccd5ec9)
(k 9 15 0x79adc88abd352bea3899d7d4788c0c2be3a2bcb1b0e6a102c3a3bbc95a062be6611657a04c193be43e51e30e56778c39f8a311ec32de0626c81adc77b2c81902c33c82b4a164afc47add162dc959162fd5277a943cd6e2fd4af91f2c96083ce4f2b40cef20695a7e779cc4ae3a12a879a903272a31ce764d52b0e73f3bde68157d144448ba955a474ad5193b2950640c8b1468164844c7441cac20ca34cbe44ed07035b8b5132a92dd9611d44a8c991f24cab44494a23d324c511569b42be2e4fd03132ef26b1756a0432996a922e2de567a8f9475354451756a558737077b2c7ca22a31961f32751a6454a9428d0223ca345b257e079cad17408f377c748bb248b9e7115786497e65c8479be5035ba743cdde13b1b506ad5b84c5924ea8c8b133495930315a142a34ce3a28e8e28f3379bbd7ed527228cf39f85fcd5161072b1e71711d4465641c26a8ebf9accc4d9110ca88a6af35fcfd522de2bcc1af9964d55b33081799364dd5b3f7c8d515a54656136a9a3c445f95a4dbe44de5656881a3cd606ab))
(br 101
(k 7 12 0xab31c4691663ca45496e559871d0995a96e4a98e48d3331d2b88bd4153474ce226a869a4f11958559aaa927e6a264d58684c8a4c9d1184aa44c9aa88ad48ea22b711a44532bf63bcc8e85aa3a266c128652fd4693210f79ad5aaef08fa8ef35b8a908f1ccc74cadcab9984c95130626a31520caa977ccd863cd2b1e6338c74589969c84798ab95c44292f344d8e1e48b99a456af9)
(br 97
(k 9 15 0x55be4c715a3e50d21b2b31d6e45d4b51a5494848a245296e57cadf24adea434c779840bd494c0c48982f9129818c17c9ea5f56c4c9ba1a6383298f1345956116a92bc8690d79a943e6528695663ab656831f263a2e1569106935ab60631c446971722e7caae3e2967ac342b653031164d5563ebe62652cd344464a22f505595e813062efd10294855a044c94a91ac89bb4e2303030a22995a891444c140c9bc9d5a45d4a13daf9a68144556264952051124ec157be6568f22e325117a93f7c84a902d3798994460615686bcd171a72b31e3e3d4f926a97a8f031024c9f2c789a6c4de2e2a48bbe41f299479028b91855a4499324a90831364e57be6560549f2ab9fc7c9494b86c5c20d5210751204a957cade6204c91164fd564d08f2b5573726e12257d0359929455649b2b81afcada96294a33291d2b6f351c28c40abca579d2d122a4a5182af95860abcb52de4c9e68ba951e12b7caa42bca340a6448902a55f89921cf326e2dca45282da6f1d4a4ca27281cdcf3710b63d899295169114a94893cddf2c1568992948698f210c77c932910979e65b5690351a0536ef)
(br 105
(k 8 14 0x8388b27dae1025f255371720627c959591341d2b0ab18e263cc319568f95be6662229f14a64a23039289dc3497a6f038489f2042b2569aca4a6d024ac1c2551a5290d4dd3e4ed2b26d02d78b8529332122e4de12254892b46aa529b4ca048491d4a53226a529ab4b8ba85deaf040a660644c997c8a511640a75ae0d536c0d0d10d84a055a107909134adf3332524ad033d593254252ab71172268bbe4798f652bbc89917838a577a2d462569512b22daef95b83e62f3726a7cbbc834f91728489a3d56c11425b91e355364ac2ae571126df22844a50d51b5c88a3c649321e7076aa6d162850d1e689a6d3e26423cc2f90e2c94a8a1143353e4508799c44c93ea14db55deb5)
(br 121
(k 9 17 0x22c45d2951b043bd4a3261a116c926e5228450a8c389de9b6aad44a51a52852a2c93abe928f95a9527b4792b1024ad1e7b14b2f91e8b899034ac16b03479ec408a547889aa2a16aa2e0e1073b4ac27d038496a7b0c9948a586892cad134088114240a26ad6aa2dae40cc91aa9f1aa40c9f28a86a532b44ea244eda992da325113564a8492b27a4f53b5b8ba05364ac99a8a41daa4a656354285ab3513329a5a2c13281478c156899ca5350a5849294cd1d427b0d540894cfc6aa53474ca6ddeaf10d8fa0e4a50d1f22d61a6b6b8818c986cec86a4a4a6672b41886d7d13296475299f92999c1c4ea1a2d53394b5d16b70a9222b53d8b716e994186ac24991324096e2856a56a2e262127b13250abc4cad4185093d916ad77b1c8198e20663cee123bca9998ef1f2496062062e234a5265df4b1f21026b81ced463e438aa4569524ed5b4ad32c704cd2e123550999bbcf645c2232521b094090954cfc9f95eef06aa64da548afc950940c0d36bf18e7a92b4d6268f8812a60e05f40c1c40c7c9ac4d5a2be4260f032571726695a268b11199a3e266af95a26a947889a56a927e95a2e8111154ad536207254cc436be5242ed6e6b1715b5262e1033512b578e71199aa44d5112229995b1d7eab)
(k 9 16 0x9a9ea2bc994a5de2bc23451579833315eb57c877b54959f251dde9913e424f94cb1d3609f5aa673518ef52665abe5571315a648c95f88ba9484a049f6b8ef2121ab095ab5cf60d52955b13142a896f07089578c95696ad715a6b99214a40b5c318de4cb24d6bf9d8a31aa354a53251151ad45685b5516aab60e2b529778d5419174343d8a364ca45693b83b55ae2651eaf048b555a44c4455b09478649ab3b297296badc1d496324c611a5ba229acce5615ab73e45bb244e9326a992594244cd022b4a16acd676bf458c714210325649174254a495094ed32bf222495176a89f09da5a561aaa19dc959235532af0c74c91335cef6a8c912208a8714542d5b6ad5362529ac4c27e6b070b52bcca8982bd322be125ad1c44d325ac3e0e3e51110250a22af1f288ad6568f10941899a0e56444818385acd626ad0b6ad60e3e440ca53589a6c10329aa9174cd5a2dd1111f3508194a232595afd5703))))))
(br 78
(br 125
(k 8 12 0x2ac4848fbe4ef79879be4998f37ca3c1e71d99bbd163e44dbbd463be06b70ef798ab39840b2491122ab818909232340c4863a8899333458c94cc26d2740c5c64c0c91879a068e49c5850290cce3aef10249d3b51ce223b3d23b4923b4509993d1ddef951afc419e6106649e6f925677c7511a2877bcc418c9819ae4240c4dc5c55a540d6818ebbd460a92564214a5bbcddf1d0955b879a0d531199abc908bf2b5de549560c63dbbc4d9132115a4da056e079d3ddf390a132d2426d024ce4355468711565c56e91156a11365b8831ecef5689b28d7e816a851d46bf2a2ad15e28cf35fa349caac4d8ab2055a79addf254446546234873cd064dabc4d946bf15a2451e1d536b7648af14655afc5f90355a6c4790620e66156838faa44d933578633cd1e26ca38fade22c7)
(br 121
(k 8 14 0xb731c5b9a6778d388ab4cb1822dcef408c17c8816a8f949ca91f2b7888ef31c77b4cab0f96998e8f0ef51afc63b2d3244cef32c558ef5b8ef6395c6084acb74528c89b1d6e6b45d3c256830c963a3c40d4690b5c355029b3bd5e204479034db244889b40ca56e204c9146a50c92961a90877abe6b40c0d7e256af1964dadc5596e65b1c6392120606bf88c9425dde818ef2d85fc950d11b8ebbd4627f1163c2496a4a77a562aeb6304bf2ad9631d1135855b5c55afc5f9ac5f851d6d5e9b9f8d726cef32e722b402bd6d029b3bd46bf15b5186aab6814dabc458d326d02ab9ec5c6b8c75f820e56af32e4e22c950af305aef9698c748447be48387d22e569532d6e0c788cac1c49555b5cbf2228f91d4465683256cb548a332cc7106106812d86ad1c6aa04a53dabc1ad46bf0d73586b9ad1665adddf33)
(k 9 15 0x3bcf943c4a5de7cabc7a9f284b1c88860937178388f26cada6ebf7c8849f252abc869377ca12bf1f2c17790d31c8e8c10814dade52ef0af1f666f989a8c2fe22355294cca3838bf7c883ca42dcad26e9e464b799be626ab17e31d6e1274f98ebf246b713e4c91aa9888b72950977b2c4352113e54c45ea22c77a644592115eef94856aa6233315e081254d6af15eab998ef1bc224d6af51c5e0e1024c88f156d799851b5c2e9469b8babc43d1e6badc5b8b728dae0635b8c951ccd1ec17cb4c2d8b7878b72fd16222bf55911111354c9639032542457c5c2456e8b4d8879aeaf17e45d096ba8c8b17eab242638ab2dd2208157a8d216b857c5d929b1191aeb7519162fd562450f0819db5c21e4a8bb25376f2b888aac55a6455840b55115189b63c268e08d3bd46c12ac2451a0b6814d9164950953c84b5c9b13264a527cc6494bbd46bf22e4c8c91aa52c64ef51abc12564ced7e77864c950945d3629e9b26e95afd56c73588d142d5444c91de5f9aeb71ae5f8c7276af2fe3235d6e0af35d13a5ca5dea316e43d4256883abd060b794d542051a5ba232b5faae6703)))
(br 97
(k 9 15 0xef2a49522e40cb68112223ef32dc34839f6819e617e659e6a90a36095e958d8a106d57bbd1e40c20d42fb121578fb50bcd8e22cbf1168f15e1428b47c5c8d8a186bcd4a2a4a12b43065a750ad3065a50a1c2af07958a156c5c5295a3bc77d855e17ea92b4a33065a12b1b31d1a28cc721d2150bcd03350b734e5631e26116ad24679a26a31e648626af7792318e57cac28caf34e1a10246abe4211a4dd1c81242b763c4dea2bc89a66a30b76992e51828e7346cad5e952424d486a42b73aa2c24299a2c975b95a22e77ccd215788f2fc56de6ef51a060e56479a562055b3529626445cce564fd36b71133bd5e4ad63479374781ca415f2b12a4e5531b8392b45c2866a47d525b939143354855ec77d81033799a2c4a56e47a8c89a560a3adcddf6af26e26d2d07350a42af51df6c777c7425caf28e6a6993628caf7d9160736992e51c1cfb4a85189722cd32bc5797ea340923711e721868579ac57c4c5b95efb0de0af212452a40a6c16e819288d2de6ebf8182855189bd503048c6c674d8a30ce8f5696e11b174d55efb63b2418c99a38339a657ad6562a5e6648579533331c2be265f9dea3152569464a944548bf266ef519950231c899066593f4d9bc0c667898b765a3c4591b06515ea33754afc4dd1621c8f518aca737163bbd2217f553242fd162fd4657cdc555324a94657895afd6b290be77b1e42f9)
(br 101
(k 8 12 0x5462e7dbe48b9217d88fbee6a545f28d131849f6d51de22e9723d524fb0428cc74694a14aef8489ab1c4ca8ca514652aa5f61f646b1c5293b7da8df2bf266638a931c478ef8d98efb9a89b28c972668f31c6998f217c8908f377a2c1318b9e68f99aa448be54a09779aa42a5e6c713951c4b916f37dbbdaa25451de6c73bc6991b1e6c726c47b4ea2f94cad47e83552945ccd0f778f54742a5f6d5638c712a4cca6424dc43d3299ca49494f51d337984f9e7514cb1df2b7)
(br 105
(k 8 13 0x8ba7c1524a91f3508123e6aef518814f89f1168ba8d92c10a512a86b25ae21dde14b0d08752bbcf9478f93544c4de8b0e21d4f36aaa464932950afd6450cd54a4c9316abbd36b514713350c6c8f23647be4509de28f214aca51a3bc951de47be532285215290311786a369f6483d8fa324c3331379ac240edde6b85f1c4a34d8d717061818949edde4a489a42c94d8ad324d69940abc81a1a4849bc0d0d6482d68f036a8810de47a2c9592b9992b35a5652129899ac4c9e68f0519ac8b99b5df2b7)
(br 81
(k 9 14 0x77ad427e6a77b044a61a22df235460a432977adc3d6428683dca5de2d43dccdf2af132849297a9f2c71de7c91324a4ac5cf92965f9822fd324856eef948929debf0c94d881295deaf0634d877d2c90cfcd64a51348d16b786877afdaa22c6b0d62dd16ef2b6bf63bcc09b63cd4d58488496a13252afcb73b1ec57a2c5b9255f88d2649aa049292989b255e9b2b8af44c899aad70a53257e5b1de7b041a055e478c95fa2e6611a64b04b531c324711354a5e6efa584251a831c676bf121528638b59acec40a6d92af35c0c04fcd4ef848ef8ba3427e2ec960864a3c6a94aef5a8c913f1326a7c9931f15aef638c922ef921a425339a86b8bc1c8188d081adb24a58bb5c4a606545f20d727cf346c25339ac4c46823c871ee668d9a86b133334096152bbd5e3f4a911d4d61215c731ae2f37206294c98b9f27113e13f4da05e664c9445c8ea6b09ad89fbcd1d358731ac579ee66ef5fc6c8d91e4c84de2e77c753540841a72815288b2068ba049bbe5920578b9f24d51d264a577c6c0f73529ea393dded55f8ef11d51dded55b94712aa389579cd45f95e254af30c7451c77c757e990879aa3225a81778a3bbc4090f1f549253bd7ed51218e9f2b7142988a1186a25b95b4957e4e49aa84a7aab2106b9da6b5157b258efb)
(k 9 15 0x3d4ef16af946c3e4ef94c3c325ea7ca125488d3247ca656ac71021df293e51a2d5921517ccec545f248653474cabc6096a3e47e9de99242a522646daec95784fb547cab24ccef6aa6419d1b3592f99b257e3e4d54a44a5de419ae6495c7c937649210ad5fb2652294a96accd6e1926adb4953bc6a8ef4d44cd1c8db256ac711a4c8d52664627e6a2654a648d5324a52a4389deb52b96d1c4ef35afc3d9f21c53516b474693245c235534ee4a992d592af24a778c92767792998ad5092b8af1ab09a3add370308bbbce63e4c91ded5819534cc99b549995ac94589b0ef6aa5c2fcef40903132f947899c0cef6aa2d6e23a9da2ea51f2569218ea644de763f62e23e6ac9121205f244e3a13b4d60689a05929b1354ec2de675340a0d5e2b456a645a913569332771357b244c89544e3a53cef91a76b704acd56a4c89aad4a96a88ec4d035b848d032fa2647d2ab511f33916b720689abd929b1aa568c9578ef276af5ba0d8efb08b40c951aaef5a8ef1f21b4a94f5de2a4ef39a6c2a6762a4b514f779ad37035f894c944695277a57333ec93895c0d1a4f8fb4cd522530f484a393252ccdde7b226778c92b8a914aef99a2c9a99243d021b4952529aa048d9de40a649092140b24ae1df293e45b4ef94a64c9a3a6d5e2121cd3240c972bd36325170d04852aaf999321df0f2424a92140abca3c0d3619248d3c90ad4839df3345ca56e2bd09265330bf849325b15a5b9ac5b93357bec132bf5a8a79aaef3ed5219246a3c46afc64a6afb132ef579ec14f9ac9e26264c92b44d592af7d8a78b52ba65de29f133bc7c992fb5ba2d8ef3)))))))))
(br 83
(br 148
(br 129
(k 9 16 0xa1b245e91a4398646d926b15a4643ac35928b16e2dd72515254c92548a6c28d922f4434eac9458a196f6323286a4ac94da24648954d49ea1ab5495ae32464a84f1778b524ad7236c9a19ec5b95a09b46b5c369d56a2fd7a1d42d4a28d136bd5c8369d5653f489a1e8dd14879af254c89b15646a2c4951a17e75398b72b48dafcba6d48887c9430e6a7512a35d6a8d04346d3645af51252d1b0bf225461fcef3dcd40fe3c9ed3646d7e2f43be3634cefa595ca58ef8dbc5132564cc42b51652c7fc6c35b4c5e8bd4352587a6dae26c8343cc92b4618619ed935903264ab74d89b619f4618515367922d6e1934556945de0c9519ac488bd64a6c4895a0bb250ad8d96e519d5928b5fc8c3be4250c87a43657e8ff2fc899dec3116ab9a94308b1dc8a1de2aa25194ac949ba862255e126451d57e1171b1eddf356485b9fa8b14719242878ef3a9af3d5eb049090a15b4121430686950c25254348ad5fa10a831370f1368c9195fa468a182c3057a364221582830f21571944d82ad226a194328d1b5fa44d79abe46187f55855d153505d5e8c13a85faae675541845d950d048cea9b619574515735236458b71a6c34d8bf55d552226c992469a90d4db0c175162d4feab56834cea2f56a9b2225568e216b2ab8789dad49f8952d5370d0c310e35a8e362bcf617ea31fcaf4dcd59307)
(k 9 15 0x182182ab4b8b920e7ca74a2a6ac1518d51f283aad1626d075784d9571720e325eabd20e4dbbde22f50d232f904e9834b3dbbc60921838b77caac838af7c864926af77a6e1f1310d9f9560ef91bfe961eb130af83bbde20649ac2ba6e7ea37e91d232f923a8cbbd170c9608f55ebc47f9135e8f58b9df4b17a3fdf2ab99b0c919f2226bd7888bd2dfa1233062efd2268bbe6662623f6469526222efd91af41238bbf57ac105ebf44f18c999dec610a4ac6582f987b2c16e8b838559170720e192c1a589591bf62e41c48844ced2364bf61a2b691c3c4c676a5844c3eb621e8bb2582234990eac991bf4609336491627287a43234dc1dde45c919238bbf45c8b94d9962e4b54696e559270f7cb4c47c9fa35fe7e9ea12250e3a64b0e0e3fc9ebf5130ff55c1d161364c66af50c1559234689e9d59223a6bc9457d0d2afd1563f53547413d1d69b252b078b89b3d422e4646582147439fbfc4591922e8d51921304a347586193174dc1cad8e625e8628490a2443ceec165898a0f1d6182568692a0f1d43c4c91a3ab2546fd5e84d49348dfa17e8d2f60e41d234fdfea309924c449453688921c7560b25fa4d4af26456b54234759a9354a8378e7350eb3d6ab260ed3778126c18cd1c778c18c9370f0c321e934d83fd2ac38ca440fa4292b19234b54885acc49112ac1879652d55afd0611dcf246846a44c10efa1c86ab1d069c84615a97246582186c1568bf1de7fa4c3191621e7eab0773c8451d632c348cd434e8e5691926c55a34d348bd5f31b))
(br 143
(k 9 14 0xf91ea83a3a7caac478ef7f847be556c30fd5e93d7cb2c0f55e9f333558849fa64c34326969b07cce51d99aad862732111e2f556fd7d88ec245e9ae45e3afd156f91fb4b65a5c60a0e4c45eb2c7797b23305e2192bd0c95eb05fa4346aa83392b4d714286a2f1d84864b04f9296c3111326423257a7c9defb1523f48bc757a305f2cb99884c344c875619aa5e992fb9fa8c3e5364351d3d460be55648426e470d0c19ea1af965c3c6087e9eaab7c87c97acb2229a90d4d52a0f2d70c6755e8ad43c9ace5f2ab242305219aa82484fd7c90d232f9488f964b0d2e15254d7a1fa9ad8c48d4df2cb12a445073053e294c15e8889499aa7c9ace47a9fb0f7caac3f57a7c886c447ea32f948b0ce635499112c90c99fa0f0d04e4ea6bcd51a4c9aaa9132ef26a41c9ab068e87992bd242988a09d4b53261a2b50f325397a8c32348718651d1a750eac99abe5471b1079a9924250f41daa0f19a8f18ebf62e0c190bd408f52992c19da46192528a560cd636fd4f8485aa26c9fc6e22f5548ab11b3f4f164a248b8d50dac99d91b55cfc7e856a7c3ab25e3230a5adcab78a9422ea5095649d5368d95707869191934b13119289304b73b12117278bf452c265e265469b1aa43cc1528448ea9dc3430676fd64c6dded3)
(br 158
(br 129
(k 9 15 0x90c1d2311291a0c47a7c7895e48c7b5cb5c1530946cea1ae87c94518f658df68d83fd8c7946d36485a67591a64236d75091b0e2ab9887b41c6bc6cff106ab9088b91634e7737119569ae34d3f1b29e45aad821067121e6b93ea10718c834d3f3b9b9194e8d78d956c1ac8c10e691a1a831370f1fe8d91b91a1aad23630506434c156a1e77242918c15687545dae8b0ff46cb7288bf5088ba3c9d1de69c6d829fa0a944f8b5468ea50d194c89f5589916a2e53e8d09b34d6a5b9d4da2328521e6b93e35d6a8d07d916b747a3646d7217d5675988b713e9296a8d09f42a648d9a62b5167d8b52dd3675918ab1570f1564cab455a7c2d4ad459f616a87add361fc3fa7c56a2d56758385b9d50f136d72b43aa1e569dc8b1363993a50a7d4b110f1918c108d9abc6321fcff9084cd3f9a9fe41e7641e47190bf919ff210af8c8ff20eaf90d1d06276b70755c9e29b08c9e6628391960aad3e24248de29b090a94c112152cc68683aae1e4851713f9a9ff1b10a1ec8db066b1927e9891b91a6daebd1ae5689b2ac43d561ff195ea0c60a7c28ab45c9825eb5d0a2ac2fcaf8ca1e7122e26d3255c4435d322765e9568338c841c6323ec69cee6e4e90f55b054a08b98c8c6997f111561868f3fc4faacf26987faf4ad4593a2ac4ed1e55d4c9acdd831917e2353a6993b2329d2e4ab60c84eaf9)
(br 141
(k 9 13 0x1466984cc75873f11d61a1f070ab8e8ff6b8ff1197fbed922949fb249f97eab8688d3244d557071218e891cd592fb0af4fc224c1279599fbed92fd8ba2c1aef588865b5e6a4c8ff0a335039b0e0e7fc747fc44ea196ff3ed076aaa4a19310b59ac1cc1398c16587ead43d5921d47952b05a69f04d9ce3a136736484d6668f2fc9f232a1c3c4bbfd5648c3a9356b93f090eafb09f91bfc298c639a470f65891c3446bec9ac1cff0fb28f075f9fe751963c4ffa19073fe330f1363d4b5388ea46b25463ecff1e48d08d9abc44690a7d8a12360e4b07323d3f8491d7d92123c47a8e0e242970e73f7f9d586bd11d24298982c9399171d4ad325260bf8ea346b8bf8ea6448d218693f7fb54504f18ea1ebd51884a0e9aa348ea642261a4760ed52629084dc3ce21cd82a506d25c89242a58688925ca507352b05fa1e3354c51d83b25a6ef)
(k 9 13 0x1e21df0d1deff1328bbf4f1a594b17a2c30977a3c4fe3a485f2425217791d5ebfc4263a23aff41d7af122e7f9073fd7aab99b0c8b85ebc4fd918f923a3f5af1799891a7d17434305463c686998ff2863a9214fbc646bd055cc686998bd91982f987b2c8ca2e304116b77f87c97b075787fbe5354467e8313a7f84e916ff9993717a9d0779ee66ff57c7445d075785e9deaf0b55196e8b7f88b2bc2fceaa34eb26421fe55c7490a221d63aa924a4e9217f87fcce3aef077cce3abd84bec27e427c84f87564bc61a3bc27d4a304eaf906321c389e27564c35fa196a518252c247c9923e5565c850b24a586bf62e1dec912164c5c8b85ba2e431d1f24d642888ad3262f3307526653e96c9778a90c978864d2e42ef4d83c6e28b9d51723838cb16a23477a657243486be597230a526260a3dde3bd3119252c843a8ab4294ac17ccee1ed3)))
(br 129
(k 8 13 0x20e276964585bb25f655c447ca223e4bd15e4ea95063e5113a87d9573f14a7c97a9d2be8e157115693b13aab8782dd167514a7ca75931917a7c883d9420d7a2adf355112d71e25c9fec9908f94dc5294743cfb5e99222df3453c4528755e9f2ab8cbf4419ae87891c6491afd0f2327fb5d7a0ee8caacd78891148c4a8ee7b0bf88bec464bf43a2c91af47f972232c14eced93251824582fd728d1e2a520e7daf5061d4bda39113fcb9569190af519073dae477a9e83bc59211a32676a31e247a2dae4fcc127e83a0ca79828393f30633470c18cab55735)
(br 124
(k 8 14 0x7f956a52545c9563edff551f63edfe0ff0720eff55cd46987fc4c55c1c17aafaabed061feab488cb6bbd44e88ca7498ae5a6274c107718662d3559190ab3bd15970f0d33bcee16ad38389f9de910fb9f95e77b2465c3e3232d512429c90f98921aaaa4aa9113aa1e15f44cc71164b4c489475555a2bd371171311afb6495b87c65ea2354334c69bbc468658e74334cefaa9dc4695e2a586892b63a55c34e0f6f1f62343d98675089468896198e26a1d7c699973b1f689a0e7fa7eab9ac6c0a38ca2e8f2423063aff2ad8641c9d8c31922e83ae487a0eab6984651f171570f658156468f31d43e869b9dc4dda643d96892868ea62ad02adff55908c92ae6b0715a32c8d2f52a2b489528ad2c69dd5477a7f453ac6636fd)
(k 9 16 0x41d86788c37f95735354839fe7d8c312eab889aa911fe445ead70d5699fe7db242871b7e9fe15e7fa25f71d07f9e335528f535e221a6a51fe931f6af2dc05bbfcea4ed55f6bf8e91b44cff1fe1feb744852abe323fc9d5fbed923fd076a8898bf7da0f351af111fe7d8fb5fc75568b236559a61aad3192c32ae0e21e6bc44c9193357a81dd4b4115a6b91a41d5678cd48c91265c75fa4742b55707222569ae64bd43263617f1b558ab20ed378bf517171fa2e43ee42ff0ff3d445c1d223d5af1b9a87da0f350d73ca322450f23665b5d1a34ccb3abd6222367f954226367f93f4ca5430e36485f64853f7f9d63a22289a1e0ea8b83b4ccb3edaaa91fe7a93583919192f50ea246fd64afc64a6b078d88f2fc4fdaefd119a1c3c4fe86ff41c0ff35839470ff357a91d20f217fa1f13558909e335236ff0a383c2483a26a0a1215678c2428e0e89c6e6af523291a2e50e36fd0f1899fe83a0c45d3f2fe868c92346dfa304891827729f3f7fc75860f19a9236ba3b0915f2fe3626f1d35e2efd1fa7a898bd62f0f6588dbf5090e651a6b1907fc1e422be328309aa2e3213f22e6b1b0e7197e9250a38dcd642c915e4ba463fc31c6d1215e7fa24aaafe431d7daf44266a8e84fd176bcd46ba4a992f4d527e98a471d8d822e8cc1d1efd42447612f110790a120ad3f844d6d5e7b8ebfd8608da966a8ec248c860c5de25c844a34992948cb2636fd1926a8909d445a36871e244e36c99ac1da613564bf42bc5fc6d93210ea56c242bd1e1635bce6c98d93a1cdab190f6528d5448895186aa2ca317a735f813293ada2447a36a557c75f6ef))))))
(br 78
(br 153
(br 101
(k 7 12 0xbd24a2de3aef13d8b8b8c7529305de2569729622f31822f61e48e22f50d50efa3af6324845ebbe3a474f3246c788bec919ae2fe3a0ab609fcbf7987acbc3f952c12947ac8c79a3a91c8448daf535e8445ea8ea5c92c8d8e17f5514b3d088c3d2e60bd62e3c460cb5250b92f4b74bc74879e69282feaa818ea95df09)
(br 85
(k 8 14 0xfb2f4222d5549191fd7b070a98e90f21c7f5eb043fd0318f11959f62231f12b476231307acacf388a3afb4b83fd0f3aadc05f3ad95455bc44a390f8892b43d6ed514555632425194a5215baf60e2bd0f2222450f8cd1420eaf23eb7959118785bd3de72d119578fb5bc75f29511d8b8c1818fb132976387ac64b77cab44252a5e94a35490af49097a7aca60e2dd0f21e1f55ed37cb5c549fe3ce12146bd7d888cac88bce063ec84a3aa923b1724b0360890ca5110f5948a588a041ce3251ca2bce22a92524b5292e921b2af60ebf)
(br 105
(k 7 10 0xaf305de14b2b88bcc89857aa622f503cd174acb5922dc8bc645bc85aa15eef06f6496e9516e8b948578f645aa6230714a32489a3c8e8ef9e9ead7518649ea611453e82ca65eb1114a7ab5c95579133cca535c04b79c1e5a8ea556e53c8bcac1bc993dc1cb2cf49ba9e9e89995c7489a0e44d0788d143092d4cbd572f9)
(k 9 15 0x1925fb0423288a3e566396e6bbe43264632582232d54460e15a6bc4c486829488f2fe232b5ba2c1fc997c92e2f50940c1a63a245aa30592474ea474c95ea5444606779f2ad458264bd4491d325824460e8b5f8f9192528f91531143921204715ea0d5e2f43d8ef8dab4324bd3546ac75127cadc4b9f23bcaf3d888a5c8c9eaf947a0d8efb12e4584251d4451e7b0fb84a22835483d51e475de7b0f57ca4d724750911f111f68b21288a0c84bbd5a294236224adae779f6f92221f254c452183863953117d881192408818ea84648d53254321779ec43d09778909ee0e41c3e4c31195854c45f683578639df090a59291195c0c60a4d7e206c121e43d2af92227da0e41cd66b87cc45074790977a2d6ef31de528ef608ef252bd838892c2652b5195145ea1ef57c85ea430911f35ab71726e8fbe44856f070929ee1e4860e24abd14b1d84bbde6224bf48c2fd4a608d77ca0e48dde6b046be519495ae8992d4a45e8bd35c660f3b0f989a0e48d29779ec41cc15f907294f917e77b05ae8b81852c5cc73e43b97ebd11e6b8c72f48b5fa34639075e883a26af7cc647f8ff448bf5292960a4628b29838ad0ca56c75457cbbe36192bf16e64a546a92564a23030234995f96e890379657ea58ebbc5c8c95685f8b7b2b2492a32d51e63bcc64cc7512c71e6465924668e296822dc52afe4617ea53063abd0f55c95a485191e7111de8cc755e23a955bbe5f6a3))))
(br 143
(k 9 14 0x4247d89555997210c13e56e1f2b77987da5c7da9484b0597270f31f2935f8849f6c1658a912efb099528953d5f23ec7d60c84529827ca45571b03bd2e12b417c84aa7e7cd052579add360c13e6867735c9b1821eb417cc4c3e4fa4cbcd56264f317a891524ad3e4ad6e5e9df2329477b05970f1ea4c8cb84883475f63ec929f60c71d84b2d12106fb9f8475f69b16384b2e4621e44c998daac2ac83968ab20deafb7cb1c45de63d6362f5f6212205f6d53244c9921e6991217db264a14140c25176aafc63932435e6484ef7dadd1210f7ac4ca09ea87a4ef31331b23a2265a2b496bcd397abedf207d9e6814dadc3ccfb3c5098b9233ce1a46df2bf0fba08325e6bf32e42475e2bd529414a4659f7170ff559f6424fb65af47aa2e2cb3f46d277dbe45ea527cbbd82a3054a428ba5ca5152f5888c122230642f33be1e1e23ea4ab712e45d5a0973ea4af35bb248ba961a26cab1462e53655c5e0ed3)
(k 9 14 0x354891e681a8a40dab3f28af91fe8190344886bcc2fcb76a9463fc0e7e1df1b2425ec4c51c0d8228b137ca2c2bcc716e6aa8c8690f7c98eab8990f65888c9c4d9df0f7987c98e77bcc89aac2e5f2d30c71df0f91b2d321fecb34c63a0e86bcc55860c854632e4e2dda63e58f1345d3c2f64613665af463bce1e04aadcbf91c850f22617e3cd6e69c8646f58691b18f23182ab04598eb791982cb7f8959ae5fc346b83db5c95a6d6e26c3fa2d7f232262fe7ac18190f4b41373d87830c3e1b65081c64d3958b709b3cd6e7d15e5b9369389d1416e558f357c8626f57cd0443495adcc72f61e146ff34c3be1ef31de21eb74d8af2ddae2bc4dadcbf44c0e7e2064db1c87a06bd040a6c8b28e06bf0f6658f34d87b22c28e7eabade9b8186b9370378ade461563bd471b08d996a377c3c1af0f5b8a36484517e8b2051a28d7b0360c945f8254f557be52612581afc798f340d124847f83879a05f2af4d8f9296c1127182efa58efad887d6d36f308944e964dc0c3bd827c8951df553d60f1b51895107649074d92e49ab446d4612b2341cf94dae426c4a9ae0e7cabda604bae5e67ac8cc16591332c146955797e34d033fc1c4888dbd502f92268395a659035fb055717)))
(br 143
(br 68
(br 101
(k 8 11 0xb54a5210b1bbd215b96af118e306423bd2117b358dbec908b54858e56c51b064e28d2518e5a98631e4b5b061cd546c18dbfc12ab56b89f4954a4cd0f12a5ab1c6ba1f3d18e87c957a2bac745daa099af6b6ef17a2049f24d5291b1e3b091174a97e5b92b45c3ab1d6a13ebf2a4254a90cec746ad66a424bf063a56c6b715245d3ec18e8a91a6b7046e768bd6552b5528a926243d1b60a7c4e51d43e4aa10e6a508da1e63ad93554e629189799ad57afd25a4b6666393316ac77e8b512d4856ac7878bd12aa912149867245feb50fa5f831a8d864e52b2456b3512914a49cc424d23215abf636f9)
(k 9 15 0x4cd0f259274ccd6b72fc1ab33126975b8bd15a4cadd8efb16a8d9255f844d7afb16b3f1e225b534b85aa5c7379c3d6e3c46ac24548a0c257a5abd43d47aad61e12664ad636f90649073f5e889cd484c8c8db256a21c8e906bd5483d5f3212c7095bbed8e9b0869ac635a9356087aa1a1aa94d2dde49df26b21a7c9de434f93be1e9b5b84f992ad0c93196e6b087a4296a65095ba6d8e26a43e427ca1b3b0ef87a6de61929ab044a952295deb526a29552868717cafc494c228275234d5266f93ea1227c7fb2532c78d9250a8a5aff7c8d577adc2fe6a2fe3a21c9fa3684a05aa4c91d0878dcd49ca6afd24abf648fd4852d4256ec77da8c8483fd0d4acac7ca0e86a6cfb17a8ec252e3d4ff3e444e524fe1a9b1fefb15a45cef8ec25461f2a30f92dd2c4b8f91fe1b2b11e265fe23a9abfd2e26b214fc9b871255fef90f3a0a6a8ebbd46fb938adbfc2b4d64dbe44d4f98e8a32de42fb15a2c69b5e8a0bee3b09638a12944d4f943aa40f39a92b21548950764daf44abe40ec9b4ab256a970ee1e7355493529423cc6c98685fcfc4798ca39e6898e24a9ddf2a30ea569922be5ecd5f67f8b52a44da444db2447ab5f2c78db0c839fa3c61a45d4622f0d3f53e324a926a8b9354691764a8c3f66a45d929f608529928f11e3b9de5b0c9319266b5a84d637074242b5022d4a3648f352c358619252c850d03ad045aca4f3869ac4a60e7e8c30d6b586cad6e48452aa4908d5368a0c34d55486f2648d4aad536d3))
(k 9 16 0xf53ed865aa843ee6a868ef32886bce564d454d45297aae4698d3368d34f87d9e6d5264889d552ad16a29e3f656b9408b94f85abf45ac258e354750758ea22651e6a10ea8358c9a8f36a92b464ea7154b2c3bd324a87798e910c73a992950d343e56778cb63a656e3d535354849a61d636c321289a363f596c75488789f69cad17569093d42655a3a992fb5a9111972707eaa5571b0ef2d5962a5570f152798f38791d4a5fad32f854ab4849fa46d0f79855aa4ef7dae4354995b92b5c83aa0c3cdaa0a33d464ea71548a95ab2d2f311fa8492e3fcf11176191765bf43be3b09998868ef435323bd0d3ab0c2645aa1a779d546cb938cb8781d5869519624286a6a7561aa43a9e69f10e4c8eaef8d8f1424618b54f92afd05aa7e22222b586bcda6a510e28d353a9e6648ff3f65223a94bf4fb43e565047f8ab7ec7432cab7f856c6dfb355488dbf5091d4f34f9093ec4bbf48488eb2dfb33040b2dfad38bb0465a262e4cb4b819e2e257174bb2dfa28cd72e43d5357992a6baac45e5a0feab9ab2c45d96fd9991326a2d5facb638b526431e9695b0cf315130546fb93894a6c5a8f53c982ab05493ca19dd56f315219d6e5c9824a4a0c34b1a432d5ab2e1e1fa75136b90fd95a522a4ea18d22b50fb5296a1d4f312279a6546bf07d5c95225a754c929264488b6a6c14d37633ab2d6ac7192568ad4c8ad9492b08f32d464bd4cc73ab0c8787725cfa266a9bd47995a2fd223392f357d93219c19c7595aa4630ea25d5a775a81d4915aa6cbf63aae36f9))
(br 124
(k 9 15 0xce3f91b58e1ecb12143e268d8753d62ec70ef8d877a56a7a661e2447f8bb4c8784d90343de6951a63ce4ef54cadc1def34a89ba268f1ae956090334c3b8ca7ac4c8986577c6d721ff1b1de7ac5c69c3c8b91346d197f93d4661ec1659173cc45c0c7e9de46c6d7ea311b09930627034788cc0d1b5f913a7845c4c5fa329592b89c0c264ea48c6dfe1fc8f11b3a91b7aafe2e10a2147d65b0411ed39593634e9e26d4f3bae46b91934d96214a79d536990a7cc4c226d029587aac5c83e9868f26c890fab92a88326c77a264d8a0aac8d9592b242ef26de62672b41ae50a12789bcc99a42d710644c4dc5de6b97a91726683206d72aa46c846b9e62dcd3959368d8d743eca26c8b411192ae5b91b2b9987ac4ca2cae8221f1335c87bce9e1af5111d1e7358991d95c85125110da5a36898d77a91b43cfd10a79c865653d174da048989ac4e323ce56c14aabc46cba9eb414e45f95f51288af2068db0c57a364351744d1b61ce50240d1b17e8b10a554cac34887993589abc8d91781afc8ba369ca9eab2068da26c360ab46593744ccb448f31e6995c8b734c8d869cae1e9b236bf23687b2c9389b8789b2b55e869eb1322e4acad89869a6c1d6eacb87cc44d89b7989b2fd1321ecb44c84a211e7f89557c6c8d89b8985fc6d0334e567516e69a2640ca7b4d134d8d31fb31485970f24e3d5a644d1ba8889a6c87b2cbf90bccc20b756c4c3b91363a6c818c78dafc34e2e898d33fcbf8d89b0674db1c7e9a67787b2d22b5)
(k 9 14 0xcb0fd3d596811a6898d36b90f658d732d170d10629eb1c3d96c7032e36fd4357221ad356bbc579fa7fa1e2bd0f17e65bf62e0c978abc0af4dc4ccb78c3c8997e65bfc5f8b565bf58e196899a6f146c5796f0f15e12aaf8d8af69bf5de0c957a1f1315ef321ed386a240cb4797f1b18e8dbce220cb79c5c4d85ad8d962dde6c712b5bbbe1e0ab2e4d318eb595c3c5a95621eb5639df1b7e864c6c265174dae45fa2628aaa9d4959581b4ea4aa643a92ac310fa5c9536b712ba2a6a2fd352e93544ab446c8b5faac878b92243f96ead898ad44c7e9a72b4782565f2b44c34e570f4d856c6d7eb581cc47ea1e2561568b89bfe423cc698bf8d8a32accb4088f2fcd732e6a35c43d46cb4abf62e2fc5fa576517eab2caad13d57a14898d74adfa952568994644c95a268f558d744d5e4dd33287175fcd45797e35dfa5b82fd5657cac95b5d1a2bc40a62bf64c9606c1))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [102, 116] [104] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
