import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1`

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
    (hk : reject3 218 g 4 3 3 6 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR120 : Nat := 0x2000000000000000000000001000c00000000000000000000000000
def rootB120 : Nat := 0xfff000000000000000000000000000

lemma r_bits120 : ∀ x : Fin 218, Bit rootR120 x.val → x.val = 120 ∨ x.val = 217 ∨ x.val ∈ ([107, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits120 : ∀ x : Fin 218, Bit rootB120 x.val → (108 ≤ x.val ∧ x.val < 120) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed120 : ClosedState 218 (rootR120, rootB120) :=
(br 129
(br 103
(br 101
(br 84
(k 8 13 0x22c7ea4688bec30cfb96847d21379872d476aaa109a86f96a2e0e212619172d95888a472d7db141bcb73fe5a2749718a4e9fe8b9084b49d9996a8f58846b0c6911245c749ac2547191621dc8f628408eaa309d45946f75084e9a437a444ec752b2511622cb690851a343796d476968b598790b6b1478fb30c8b09f619f6459ac45a4a8f629113fc8d24ab7123329fe9924a48cf94a51d2285b9169147642495666f08ede4ca3dd2d12f1b0de8b48bed2a16c3fad44bb0c3c94b155028b079b69292532dac91a1227fa528b2e8958e9bd42444ff1295adb448d1b7d91161929445161297dc6c8da2dfa911165a98616c9d7dc75133d)
(k 9 15 0x45a343fd2346a643f9fa234485ea8ca05160fb494648ca864a1e4a38483da8444c1448dea21e7b8c9e5861e48ca8d329d0a12567294a66232798484aca51d7d87a96d16b706d8c81bcf33d46880a4a7aa3446c65463ec2dd133d49422c9990a3a475358782ca6a8d2de46f5146132f590c653abb12b4a93544494a228b246236532525b09488792324a5232512251c253a2424a53d87cac8ea0e95a322573923e48e4f3d4d4fb4f09d7b922879231d4815193d1349d90c95424b495c741fd433d0fe2551b2526a24f290d7239ea3b0124e28f278e8a7cd52791bd42764251c6532af07d4f824c952a42492a4688a529a9f5222327725532043c64da990fa1072525afb3f896bed6e955d832c944764e1f493c266b012861f66a4249926a7d93bd42e8991e8db190f547d253e9091f4dac55187f2549285b1fdf6a10949f4fe5bbd416cee47947418fb50c653ab11621fd3a51851a048ea641fa9d909c63248d35212a32c491a6a1fa7794a4446a7a194718ea66021164e9fa84a3aa308b3de6a4d63b0112e25ca38d8817b8fd264a34581ee6a5ba2c82a328126a774ecf5121a42266a939f4aaa74465065190e49434cf4feb30ca4488090f9eca47bcac8941e6a0f69d2031d05d3dcf64e2742acf51d8ca2d42b5))
(br 128
(br 142
(k 8 14 0xa368ced3f2768dc9c26489132d19dbf4479e624d6151cd42769a9b5462256a1465f9b47926a8927e51b454a17e7f0b322d7eb526aa3508b528c51967351464b935449b5636d0c12c44fad4494d16096e9317e5a96ea32ce760fe5ba8c4496a2fcd12dd46b38d8632d4b10fa498c33c912a51a248c9727e9aafc6f36a644ca55775708b07d9a33b4ba949aa8d7e1a245a8d6e0d19da4ca322d5e28d623ec9ab0c4c94b2da8c2dca54493226a5296e459fa2d6a0792256e9523e44a941e52e25cda4aac41266d38845cd53b7ea65766505acfd764f4b71bc2c4b534686978d8fd19ab31424cabcb10459fa6ab5a58bb1424c9a2af2cc4d532b11554f5322cd128c9a29aad4b79d87bad5f67b)
(br 148
(k 9 14 0x2c451cdaa30ba46c8b66a8425c8f22cd233512a50c12d50e116a1668f522487b45468d0da0da68a8d1a0d151a356a2d51b3ec5f9466696a8b5087bcd4609b451b454a3905b608b35a81a2c12da3430cda68b154616a68a5c3458293089284995aacc0b66d609ee68a8e7614266acca684c8b346b44959ea8e360da61a941dd12b515d3f4da990fd4ca5428d1a4c92ad15dd5c2c44bad4af9d858a5df612e43ad586294cd2bd2618a6d2871b132264da68ced461258fd4d3d1325a9a33b24aa699a16a1e4daa5b68b59ecfc3f5215296a07941a94da3f4cd4a9a3435d866a84a69fa66a944a899399eeaf10f9da8652c5ba3a8c1fa66a95124f5423f532b5459947b946588f53dd1a296d12e735ae8b128c7b9468d14625d626da681468d155669916e57a844c9f6b10b612b4749d463ee1ec113216c68a1cb33ead67a25444ad45796a2e74751a65fa08b44a8c5996e9511b928b35aa859a7b20e3dcee7a9a24d4d13e8bb18aa32c4da344bf17f35ae87bc1c7b9dc51b44579627d0715d8c5519626da68af1f6b10ba46ad46896ab79e8bb2c4b512a46d16b766846d7661a942fe362fd0f45a8c8d8a545ad44592a5aabdfa91)
(k 8 14 0x1212373d27e908a7ce6374d0d127ab58c85aa645ac664a2d45ab445abf6433b10992a3e1fa999088b1825acee33350fd9387e88b2469b3b9085899b3f116468b528d033b0ca48a664a1a258db468a4428eda48522fd12148d367228499244951822847ea65162957648afc2448f5dac45d8bf9d8fd19457a12910c52351684db696a39ac5c3356609aad61260a34c5518c313d5a99ab329a224f5346da9e87ad3e6aa3358b12d45aabc8c8d1628b60da68b04761621b6327d2648cad462b44d6a327e3f89f19c7f6686b578af2ba689e546b39d89ea5c8c86ba7868ced4f9294f9ea8c4fe329293f9eace36119589195aa3cb730df60595196223d9b1929a2664b3f0faa694d3d51b39081254993289fadd233d242264a57b8478fe994a90723d6255d4f51cd57723)))
(br 146
(br 84
(k 8 12 0x2d440a8c5dac42edee711262ed3b439ee1273b2473d358a31eebb2962d67a6b47b44175161ad262448f518931ee8b37b14439ee16e5d3dd263dc959f6876182d67a8125ab69228ec6d46a11764847daec90a8e360a34854a48cb4518db1d35a54a1a7641d2b4a96227695cb43454a9d90868a1c9308db45095192a8d1632d12a9d1624ac76962348b10e46d46a12467fb44950875086b21da2551164ac767ab3)
(br 93
(k 8 13 0x29423ab39ea429911eb114a16e9d48859a75621fc8d1195f9b43691ab34cbd448962122b1264fe294994682767a8117e66a6446c814e97e52ac6327d0b318253e1283469220aa8ec648d4c840afc518837ba353ad10b2488cd4086d58836ac4f905d20d62592a246d7e993f93d3e43699a2736d2c9f2835b8d11517fa651a950b34a810e419b5ef295292109591f3553493368b58eafc1b48ead66aa1bdcbcacaa8b353227e9da66237293e68620c94a127ca4c4789145a64819aafc5252287891a0666cd13f46c458eeb5083949f3579aa86f726a7cc853a71)
(k 9 16 0x3896c7d9fd264648c9333b4184a4de3e5028b05b2e87f16dee9350afc41ac416e969d894c3df620ac523c05d94a457e711f246e523e57e9545adca1a362c434afe7641e962762dc95a76712d91b3fafc2d8591f4feb1ab83dca43dada49c648ca532b878693d4d129642b307b9c5261ee7f1ee94a321547f4ca2d425881c5169d2556e1572d8593fa743fc241fc831f53ab1129879292d91622c7b4a4fea159b345b98613b2d9f616d42b707bbec6b3385fa326d1eed12da952619aa521e52add16c123622cca4ec50cb350d2cf6294952645982acf516a10599a26f3da7450932cd22e294d19da0e424142deba9516282a52b59ec4a526175172b878830fa418d69312a45d054447d1ee8d62a2d22af11913d95cd53e0bf4653a27dee57cec9e9ee5bbed0626aa10bf4c9424ea3c9584d67f3d27ef77da7d862642bd22275027d08c9d53e23abf09acd4c8f71328c8ff4d6122de52bf4e9c4529294eb444e5194e84ccd52713544477174ab199e866c645f99b3594a85164f4a517e9d1632fe520fe40afd3ad1050cab191fe7a0e28b116871fe52a11fe9d8d61c48d4f50e12938a2d7e9959ad42533d0c55467a54687058f89cc14f99389ec9c53e2e832664d64ebf0f59ca6aa1c3d1610632a531723a94c3c68a3294a2e2cc830fa419668d0fac58f96c4a4c523ab78f9ec4698a8c9518b8b38f9ae96106b10ca4aa641ed3a7bb445b8b73157e2c4b77a8f768d74a5a465f91a1656e0d23ecf49ea34418fa9d8ca04344992c4fe4b4b53051a06d58c6448afc4692952b458a6b9d893a72949f54f27a6514f91c642347f314b7a596d2449eada8191b4453cfa22d6e0da6b22c7d62929424993fafe36a3)))
(br 74
(k 9 13 0xb3166fd16651aa4305322dda27b1598293d4c894a8da31b0fd4197e17efd3e8fd1fa24d52999e854cf4ac9232d15996905122f99ea72fd132aca72389521e56f1d68aec2527c9f6da1773345d3a0bb99a2f496682462f3502ed2317a4ca5fa22c7b46c0de5fa4516c511616e20d76918bd245f88da2d6e2428b578549a44ce5291d645ba4576d196894bf41f5661f576485174f4ce7b0723a126bb9993d4c93529487abca7a92712344853396a7a8eaa44855e52b151610f4591d49b04bf126af11a1271d54aeda32b10f1331d6095e22ebf11d7eb041833b68add461fa57a649dc5d663f44ca5251afc8ea5295abc468892648bca5fab30898b8d190a3a0dea5c5e52b7458529631d257290798e9f40e3433f4b78ea1e8b23a3f8ff468a1c74aca7294c7dfa990b7908b7919433f420e86b78e882a528d1fefd2de3ed128696aa29a8225fa5bcb535a4891d24b4d0e53175dbd44989322c47526a9608935f87f3156219c94a3a93022523494e62e8887ac5d0f22e13b3da3c6e524f63a8b5b8549435bc747e83fc8e7a45d297a96491a2e16e87ca454c451d9e929475eab113a2c4cd256a514a5893a91a4889274b17acd576fb)
(br 164
(br 122
(k 7 13 0x5d9665ba74a53151614ac561894a949d68c8430d3a528cd4496214a51a2cc37fc644ecfa6884ad3b0934566618b12ddf614a4cc8f55ca34ec6461a1268a3468add772313b4e9867d8242732256e9d2951617e58a943f51e20a6f2fd16415069d5d9354a53326a103439989194d2ca9a6620e86bb4ed4717)
(br 140
(k 9 14 0xb52c444884a250e8d07d58850916b51ff1b1875717645ccd7e112a54245da363d98a7d51a7427562508e22135716b1b21245ccd12cd084ce527518848a5629b45198a7d5881c54a9d908518fb2da743eac438a4e45a259a3fc48d6a346433b18668a12458f727b282b347b783dac4cd9fa4eb50fa4e9a2274a511b26d64519627d142cd5ad5e534d1627d9a211620c8b1ae971708b448ff8fc2454845a968d9a54244b0cb6834a84f6d151861bfc45c5e421f61125896c83a2e9d41db52b99cb41126297e9d0bf4e946b52a4d22d44eb140eaa979b46b208951b049991294ad41ec599bc93949fe9d3e84ea527d2968907d5198614b2da8d21458ff41b154a14a7f9f294a259afd07e8a1439d4508a92cda28d2aeb5133459865a86f4eda29dac811b4f30c46b4546a111a252c3346ae30c17566d17faa44cd162cd8641cfd7da741ac835192e1468b4484bc6caf0ba8b5088948d3ab5348fb2d47d8695aa859a14f21d82a32bc578a321d82a1043d3d46b10a346acc9382fe9f1b7988da8c5198e4628c9711a8b4383959ad448cf951841a8d8a2762cd163dbe4ff7ea74fb3d)
(k 8 14 0x234a9152358a92d56641c1c5d8b33e85496f291fa5bc156b1f054ca5358d8b12a622fb1663d859ad63646c4a56a7b16a252b53d921237354b53d48a2e0e0715fa4cb31292a566b50bf4896a26acd4f622275272a6428b2229a87d274e24694b4f496a7a4ec8552c395822e531b17e96a6b1705f96a7f2dca99ec45f6a11463da3617e84a4c5797e2a491296428b1215292154b0e564f4f72c43f62222e2ebf7db142dc579ec549ad261f44b60a948f94a6967b08982c6c5f9ad4611aa313d469fab527a389fa9d27aa95983f52eb51fa9d0ff2467aa95d91b00f649aee86712a53b213f44e88ba46a929491a76da3d8bf0832353abb48cb60e09d3895215e912958b2115290cf41348923cb31ad527c85da3e472d11a62c16561eea39bc96a7b231295fc5df6d1)))
(br 65
(br 140
(k 9 16 0x13a60a8c20582589f4294a360962990c127546d112e518b6b5123a793d33491a756a2d491a75a2bb0b11627d265465a89dad4b745896a735348c2dd163f43ecf502275a33b5dbfc9a8b5346761a33bba94d4b48125a6d1f7355885897699146d109d96d825793a2aad67a1b49fad59a2d4d1909ec2cb215290f58909344bb28e8b079a7ced464d49da9f3d5a87ea7c90a7468a9419a8ed1d3d9dad41ae964268e0fb479da8c9e4d53d27a25ccd304a34c8b2bf54d1033d5a94d4f5a33b0553f4814c96a4f5a2bbab95312d7c8b53465214f3e96b3d28ecd9adac608688fa6716cb14e909345463455e4756b4b0975abec3f54d474aba0f3d5a84bac44bad5f64845196a87cf5a20fa9d2ec33a8c4f56a58a5c68abe9f3b3d84e96a51d2c5aa2c55d4a518a527642bb14628c9d1464ea04fa2ec51acd3216699176a52dd16275a25349ad941a5173d5acedff9108122c3e9a28d518bb1335d9bc578f2609f4368f2408cd44a2c33582fb17e51b454a1a2c116e3e88b46a8c9a96657b35421023e9164cd4748d3b68a8caf2763d99a22e458fa68d2c8b8a568ced46b30949fed1438813454643d3366aec2a902205164fc49903335d9332667114a4b4aad19dafd3a19a8ecec0a54ea8e3b330458da892042768eb2b45473927622e669fca44091250884916892854622416e76459c57e1168966cd42748b4487d1a54223446942696888b2744e914fb40cf56a22e848fa7d96c848cd274c23ea8c9e89d2c93d408cd2866ab514a25d123e9b5636d)
(k 8 13 0x2ccbb7ea6494ad42d4f6a109c9847d42546424f6c50bb4c9164a56a335210f645cf5424843f566578af5b8991fa9d5dcb5a30722291a3a1fc9aad4b75084a4a7cb53d4bac58a48c9eca51d68bec4a494beeaa16251d453548c9a9fb1d18b21a789a9a31d0b768a6b23133219e9054a535048c256e45c997ed2c5b9397e8999aaee3e11d3e9234747ec85328b8bf0f247582a368cec4745bc86768b23e415358b93d1ee9ecd64626a369fb1f346520af4893238d0c52adc29e8b34532fd90aec66962fbbf884c7c7d93584c8c9ac5c2ee2e1faa1a94b7458b72c5f62723da74a568c742c4bb84a2e4589d2dcb17d93d68ca6daf5))
(k 9 13 0x61a7445946b508b5a833cad86a923630c8b2344f586a9958bf17e93152c37da847b88b5fa3e09354cf41269d94afdf6c523a0db1d3c91d12b8ea6b694483c8bb448fb50c767213a590a32bcb291186891862ddf6a194bd45f8bf4b60e1465dc8c43d4247552fb9e894a3aa995b44294a1608b74e8d1549355a9352cf474cc2d479b46b23cecf3b5185189328c8b4e96b3b1465d917335f92b4b455c7dd1d422d5133516e5197651d3545ccd9a11a3ea8c235a24493eb5182578d1518518b71b5a9474cd0f459f6a10b346851c6cfb22d42328c322d12a91124091b61a660811ee76b3689477da767b191213360e17f3547c2fe6a55652fb6291f2668fc844cdf71d6887dc745dc842bcf67d8af45836a94aaa7577297a89316a8b2ec22cfb99816d3a9314a49aeeae7fafc4792616b3516f3345b363209d225ea274fb1532b68c744acbf629097acd417eb59585086d52afd8a0f7a1bec2d5ee2be0b2b688a52bc2ec8b5fa75eb292569d85ba4c8b99850b044a5faa929a9a8d12a652b54386889ab0d2e113355da94476664fe5223c9f2845da5c94a2e6ab5093948b322c2ae5b68a4e7624c9486f24cb78ea2e6627cbb2cc41e668b2ae8792b99a4e6a9d5f8f91124cd3b3566c66da71)))))))
(br 128
(br 145
(br 93
(k 8 14 0x14d3354a4c9fc4d91a26d9aaf135a7a8c9f9351f4d1a791f1259ad5c62a333f9497f1a25a8792bd3e7614a2cc814e92b250955893b0913d4853ad107d4752e2c53a9ead6be24a0af7bc7ec223e9e2bb5f53e7b351ee12b5f9ea3451a4253e7b194c9ec2949914d2669ea33f8a7a8d1ec3047936cd4f6fe29b395053db38276524cd5c4ed4cabbdccd8f921504136cb23d63350244c6b12429da68814ccf69e6f13a2449d5891f5189d908a33351d16251899c1d9b4d1464d89b4ecf5022429b28da25744e92966c951d0fbafcf52ab7)
(k 9 17 0x2d4d69f2bc47b0c4f95e11f23c9f6095e83468fe1ed8a0c31929f468c33f93562d3d1f35a8c0f68d8f89f07b8cabcd622eafa7cf330c949e65b2522d509839ecfeb30609ad6a2d55e18a8788d1fc3db169e830c51fe9e1325ab053e26b4f0fac5464d1579ad4605b4f87b5795c4c8af242519e53e6b0ae1e45b4f96e2d4f67f59cec2d4d653d5e6181d9fc132c12d4c54f927464c5579ad460b69f0a33dabc6694a2da9e99b19579ac92a7a7f59c6c18e8f4f96e3dd8613da3a7c4d5191828d26ac54f8c52d4c33fd3d46fb13a13d4bad4275222d5214cabcd64f447d0f13d619fd3ab311a908908fe999eabcf207f4e93eb30914fadc0813fcf542af6694d14753d5e990fec35184e9465b9fc1ed4226a9398d221dd3a1f48ca6a774cabc5193a51d8e40a3c4787dd1d4fa694d5053d3a94f21257d7cc61f5e624e7d1b49d4ca7d62cb0cea78a3478589b42446d1f562b505acfce6cd31d3e16b3f0a3a6a7a4859b370b55899a51a434f5795716aa7a5c608d15aa3c5aa7c3362e2753d3366e242792769eb469eaf358c114666ad4b12dc3eebe1824eac4b5a79bc9f884ac4b56693f162359cd8263a7e6631484b345893e7d264669bc50a4a14690d3e3a9e8591b4af4259ab514f4854a5a852d3d46c33f8b524a5ab0c6093f5aa3c4e9823ed625253d5a9bc425620f236ac58213f928633ce6b092656a9f09f1be6e24a9ebcebeaf7b85bce42bcc12d499518a158860a64b57bcd44e93fae89d5749ca2f6da589d5b44a5835d7b8a0b24b6ca59b250b59a8ea15e953dcb128d32183335053f79c763e9b))
(br 121
(k 9 14 0xb12368cad42bcb5908bf8dbf499a771d11746d122328da2e89508a79ed5e06d4d9378cc244f8fe23cf67d58d3419a9b588fd578cd27c7eafc9a9929b5acfc4d921296324bf4e89b66c946697f3d5891717e15481a5c943de6a5f9969131c8bc855e1033b24f410bf185274e8b6bdd1b35232909194f91940cf56b0719a336a29c8b52fccd9d8bf3354b948bf1ee468c530cbf4ec1e6a297294d51b17f1f0b5329365fc846197f197e8618d630d1633537170d1948d12fe4b1b136579a26193b5fc845198e2966b6188dcdd3b5fc669a08332abc68ad4a5b1c2966b29e9b99b0c1ac9b9991b26e7e34676bf8ea9409f368af53d47398d85f84fa949351cde32146a6cdd3315f3b23e2555e52d1b5fca5fa30c8b27c99964d117e27cba37a8f1b9e84394613b335fc6429f4b5189b5fc5c1b4a14dc7e6a2c4a51368526a37a243469a17ea11269aa249fa3e9b2d85fa7c68a94e23912e276bf498bf47d4620c9ea6a266766b4f83454a4c926bf26a9e93d2da7c9e9bd37570d19f86fa7a3e7b8eb044389d3784496ccb4f9434ec7e96b3f13e5791b5f8cd274df410de579ec15e8b93a6e1fb4b9fe0cae13d8c855909bcafa394b1574e96a609275192e9f08da13575066e9dafcd618f251a24f95e5fc646892e3f67f1d1374ed27929a321499074751b28ea19394d697170688de9d9093f8e929525371a261cf6375714b92884d2e2e52d5926ea3cf4bf8d89fa86810794aa4cb18ed044d866c25123f53d49521475a24849da9725839ecfe0fd94a831b16266b2e3eb3)
(br 139
(k 9 15 0x8b1169f28e6690a72fd2535d2ba66c940a547bf57e23d622cc3691ac151cd42fea24ed661162ed1e4dccd3b16335608bb26c4da7e7f1d09b5a88b16a1b5629b838812342de76a11424dac566236b31868b27c5f96266a6c9d88da6a8d124cc5d97e17f5199c748c9932516a27ebb17f1b44ca41b4d1a6ce45f8af51cd54a27c4f85aafcb1335362dd46890b119237902cd4dc1c518408e29f5a8cd28c4f96e7f5089f28d62b3081344689515fcce3a5a5434fe4a28cfd1774d9c8bf112cd1b45f946d1948bf9aa94736d09b5a97616e9b0b74dad49a8cd5baec16e9b668c92fcb75185bac5774d4485dccd214a45884ed929b66c942dd366388b579774d0c74d9162c5773583925252fd0c99289bbf6535d08b28e8e999774d17e5894b3f54d518b128d77356089fc952919294b34fd27699aee26cbb9f8c7334a30a3418de5faeea31d1925c451d45fa1365dac4bf28edb350c74d98616ecd458571133317e578794f9ac369fd462f34f29f39102895dd354a6509b5a85a89bbf59a9b5b8b75d851b2428d9a28cbb4cd3ab7a685aa2c27562274fd5fa6c2dd062757ebb8384960e12d474b1fa3f8bf61c6c9a8debb13e6496f3b598a48cd3f52a7913b599162d44eafccd19ab14d87f22d8618546c91865d94d3f6723f56a9908b1469d9a8bf53c3fd0e3a5a48ddb427f4994a6b757e8cd14645ccc2fe92bba6a254b411762ec7eadc2ecde2269d3356f4d17e58cd5125b42fcd14e99b250bb30d3b3506d94a6afd04ebed1b1ad46112b745844a8c6b2fd8653cbf26a895dd354a0bf136cd94db42fe52fd08b26c5baee5290d345b8835d9369d8b7a0c94618bf5dcd60e91)
(br 142
(k 8 13 0x8fa8c7d932b106f4592e638feb306542463966993d8a3458fd28d4b5eda2af07bb051e49c93b44f757969146abbdd7e233570b18c97f6916657bf67f3b14626aa52674d4fd622944dcfd6a46c51a364d5334f537570999a9ed820b53dacccb5345896a49d3d609d428c8b1358c9fa7b6091b146cb59a668e16b1911225ca34c845da4a355d3f8cafc459f63f535255328cb044fe4a304b3224f526cbfaa87ea8c8b26c589fc5192e4595ea69826ba7b26769f29e11e3fca535a389b064d3d3665a5c44a323f69a4da944f8a59acbb47936c1998892849499244a945facc2ce7ac193b0c9da662835f4ed6624d33608751f6224a54584e9fd666888b46cfb4aca4304a5225163056a688a513ec17dcee8e4a465acc94a66c18f9332ec5897e2ec9b1ed2b090f23f59a1fa9d5f87b2252a8b12a52b446697e4d8895dad67eb7)
(k 9 14 0x32441d3f4dad48c9a23461e1b4d14db04879433f49b2e887c1e6a09bb6cfcaac3d4abb13f3f87ea6abb1fe1eb311b9f85aa6c4ecd60ebf16231c689fd6627ad10fd37a2d5e28c3facc68a32afa59f62bd0f068b051e878abb04f75f85fa2cd157da48ccfc3692526687db53a0911fd3abf9e85dcf5fb079da4c27576658bb37848912bb28ecb13a519373b5a92743df630428d1a52b34498f65acde9d599472671304ec1d7e9fc6c59838a75820a6d7d3b1343d135d02fd3b0748837a75125904f56b07489074e94b21459251675d1167dcf41bc9fc248bb288b44b3446d167dbf52a12b3d2264a90f51a35a2b713d41cf2439ee4dd07908b505ba269a83a76262dc2dd3ab314690a26a513a5994d52a122cca589d7cfe4dd27425070b74645b94b5fa695f83c4d1e1669d20e5d96e59a1c1b489528464fd498ff4b599e4a68d12254a60a8e1e2d44894a5abf4245465296a6d0266b744a2c6da685064e99a2e0e46d4b59a757ec3)))))
(br 123
(br 146
(br 145
(k 8 14 0x62862bed069f2bc7d8a535b0cb381fea9608ad3458b3b358618ad14ac54fd7df6a30f63fd460a8a66ae9dbfd0655c6f11a28c37ab58a2049954bfd1ebb15e18d8a1fd6a2bc9f94b578ff773d9861ecf32d46196a7f0b09092a6dab59fa3c304b5a5c7c59de6af2b937107a58c126a772da8dabc7cde0da2a6aec10e24c952b50a9619092a4995a9fc2a58e5a9d406db4a6420c254966ac41b58253552c54f8b69495358a28cc7a8d9c2d4a2a69398293529b514ca77577f8a318e6096a0b6a3619dc14586670c618e4c96a6895c3158e408912d5a2373dabc408c516263a642cad4f6204a5132b50ea2aef51c4a2a9619fc2d4723a96215c6398e0e2a4cd2d5e633436b043a98ac71099b8e2b53da7c30cc12ecce213373ecf6152c52d5e6314c3304b5839bebe9b)
(k 9 16 0x31c47aec47b0434507418c1afabc1b60e19aae9a236a7e83ca54a07d9a98c3e8f236a6c4d652716082666a577cafc3f8a35a88f09b47a8d82294c115256be58e53d3f57d76870bf3167e1e4a95289327a1b56262a6c9a91a5498aa3608792a60e2b452b0428c9d9a936bf1163eb15f29f0a9252ad26c4da36967d89b3ed7e27e4fd2c4467efb26a5a8f951afed617e93182839bc52e26a527e60c14275295289f26d8226e7f1d0bf2866a15a7f27c51afd0228489a4e9d1764d88b65aa4de3149d13b414a54af9afb0c628d15a87d5883c94384a0494a1253d433c9bd5a0da9b314c313abf106459363dad67e26c65d2c4d6f6a58a99da0c848f2948c331ccb5494f52d5e57ca5a9f35117275a9bc4ecd64ac40ced36bf8389b0de51b14cb18ac70cb6386f6294f52ca5a7c9ba82a7a966f61aa449d2b4ed4b62abc2849d9a8a362895a76af28d36bf7c8619695f99a4ea64a918a4ebe4314bfb49f33b0a916c5795271a8c74106c50fe418c337b45534d29aa18c725633536bfa8a972952bcc3453a1bd375689ba86ad4256a3144dad4c311326c8336aee7e09d61837a6d773909d9a851afcbba88bb2bea68c7a8935369909b9b88b2ec9b3783d676bb41aa54a2fc9a95246cacc30ee9b8c52d8c55fa8c23d7e628d14688723d522fd46bb11a2347d0e31da888d1531d0995196a4dc6f54d349a4742d3355050e9d9f5620de8d276a69f58a4e54910e82933a6c253a9b6084d89b56b1c4d89b54946c506b5184d11a3eb1451a7536c108b26ebe26ccb9bb0c45851cee6a628c72749da8d36bf09915f46d063e5365620e7e2b49b16c62a0c62936bf9daedf2ff))
(br 122
(k 8 13 0x2950790a3e82854b051f0c7b5cae3a93236848998a97db051f0c93892b2b8ea7c53d394f5378d937948a907f549c453d52cb8eb0c0c3a4d365a264c18f8ad314a926a5498aa5908304c6304bb32d33350c1379162ecc14c9869b11632d3225ccb1973d61aa63aff18a27c20612af0de1bcb626aa4a7a6f248dac11f618c9ca93051d6120a6a44f6af68b15364ecfb1f6548ff4db046889f7db15460954ca133509d68b1447d3d4c8a968bfc548e24195fa49bd760a354cf4518a31029b5694d4a494d5c1d536ff54d244f946102549fc6f1529f4dcdd8723)
(br 98
(k 7 11 0x9b32e56ff29a344c3919f21234fbecc388cf4999f684883c264606f4dccd097f9860a33ec7d0979cd48493b7d93761841d1f3db44c33ee4605fd269ac3425fe247091a31f0579ec8b3892a65c1de72d1214587fab4af6889ca93238481ed36519fe28de6d10a391c263f05)
(k 9 16 0x266f989d344466644e9a26c2ece24252b1f91cb409b91a547fb2e568f8931be271d02d4fb30e47293e891987294e99a17e8b3ec89a0ec39688b2d4c382891ac43ea128d1f62fcbb7c92384a7446d235d95ecd0f97f8fb918b115e6f22de72d091d74fa4592384c152a0f637987230574df5f61c4c99a2630d3353d232142448d363fcf3458873fcf348e122d6f34a5231ff1361cb448d36246b5247098fc155b492263e53a23a8127d8224431a8d764a44591d25c7d8fa8ea8cc7350cb7988b61c9c619761e6cb4b91351a349b5a91d3ec244de7daec7fad421e22445298981161be534d5a53fafc4e3ac35487b1217ca0ecb07f3d93e3cd234d90765ad4799fe4f8f39f89f3ce0e1329b1fe8b7cafc4d82dbe4c64ccfb2d53e13efb54b0413428d525f7d837c1d9649c3e4de3e5fea989b0d4241c7cb34579463ccfe132f33fd36bf15e5487d3ed46c115e28d1a21d233fd36264fb54aed2a19a2656a9f32c1bd164fb0c1ed5e5f913618813e4f33fd967f2264a85f44d863ccf965a34618c39b92a102f33fd969b1262d5fe48cde3e5963fd6d0949f26f89a441be271d61aa55b3d17656a26146a4c8d2b0af2b48daa693070fe49d5e116a9152529fcbf61c4e523cc54cac619ff1390891c7c3052613a549bd87130f33fd2e91c867a24c052a2cbb1eebf4d89a0ec33e41ed7661c8c618a1adaa526d7ef396849c9c2d5e6919214f5fe9b17e28d825a9fe27a1ecf355ea29b91c7e0ad1))))
(br 98
(br 158
(k 9 16 0x1217cc4c2455e47d4630460c4e0a2571f0a357c4df2d122651bec8ca1ea6868abc51a4e28c94b46aebf43d824960e3ec8f43c459a2af0aebf7ccecaf851bed820fb5491521838b125c6096445a260a20a8b12751bec1551628df6274a32bcfb3b7ca7c8382760e957d82ca7e9105948c1c5fa1eaea24c145826eae8786951b05a241cc11828b49443d82fb888c1089a46bea69832527e449695652960b460a44c8d2529d1a243df68f95d1549d92db482d65f2b70954d8955d8792ed961ac9b32c27596b70953c8549e5965d9be66274bb28c82a4413a549feda2bc94a75225b494a44156da48aa59653d766f07b5784e9ed765189128d3e7d9289728c4d9766f0feb70c1afa9e9fa7df623e47d5e122ad2429d5d91f0d62ba3eaf519ec2bd1f4d89526c56a457643c7ac7d46b768c8cb48a32edf225c48d254d8f965aa440952bb3788c9f29d2c4a6879919f2a308ca7502bb3e8464f9568ad4b9529b27e2a490a769a2b4a9276467caeda2ff1f23e53e658f95f868962bf1169f609250fa2c64a1eda3232328fbe41593db463ec15189b07b8ca0c91b2c8b0f648d4629e8fc8d0748c955ef3222498205134d41c4590249be44f902204f63cd054a67e12637ca60e2049f918409262047b2d9f5f2ad089948898282f9fe46415f2b74e83c8ff3d91b4644eca5134d13e68c8c50912225161f4ad3c96d4dd2509f3e8d3134ebe5464fc7c92eff2da56894b44814e97c2467c9e55a41d2241cf94ec94449f237946414f9069225f26f4ec4d7622246d2eff0fe2f8deb6ab2f91964b5461acad28e9b2307524cfe107ab8cb3588989d7d0f37ca552c3)
(br 148
(k 9 14 0xbb2bca30cb5689d5d91f5188fa6ea331d5f093ec4d94628d7624a914848fa8d5ed10af24b072af1f4d84bab4a908d2464aaf65892c15766f1212fd161ad4344d1b1233fbed4647c8f2bcbf4d847d4690841eda895fa95761828397e8b14a7c98291a0e9b0bf44d4abb37c5c8ca26839079287f14683c3c56a0eaf0f951a0ebf4587f43c2760e51afdf63e53f12d5fc1da231c2faec5d9bc5191357a2c969ea2b6aa44d0720e89aec378c74795f2bb6c24415135d9130f683c855e47c2be9b1351b441ed46fba3a4c0dea9414b14d85687d58a3d8e03fab66f251a31f5184593651c5ca394783c248394b4898e51c955e2943054a9b0919289d6886d84a4c4ee6e8fa8d7ef316d20f2d4a8da1b55a10652cb14988951c3c4d89d3049149afdf6266123258fa6c5091a4892acb24a90a26bb3787ca0e41c9b46909569131dc83529e45192a21e714e89c9e54ac115a7e843e26829bc4ccd2bf4e8b6c3cbf51a243d490a26ad3d90517efb13b13448f52254a5349d0b2bf4840c755969fa9583a45161cc45a9447d2a1b57e9b25a43d212269156abc485364b52a1c489a455abb11f09dcde4a8f9b6ba0895f9b69a47c48d349ba3ec123f2396a8da2b7256878649fc1126b459bc1bcc936a4c908d123c23d2244a2e26a524282889898389130545add3a1494967f0512613949c3d3a52c4d7643c9ba4a7f1963fa1f2121e32d0743d16344ad14a893fc4d522971328efb4dc7d8fb32e6e928ad34452a26275f0cb8ca4a8994b32e6e8f14b126528a5a2d134d89c3d460f2a5045d352d11ba69b6268914252a5c478fe1bc8e244e62dc6f4486f0b238a4da24d4b712b83a4c7ca0e6f45a757ec3)
(br 143
(k 8 12 0x84a7c15a6392adc345254d8929777114735318424f6a326c5d9094954675609212432517e51cd5f2ff1254d8accb5254a909494cb588524cb849a32d09f56c954604a9474984cb4ae89b28e97253ac8c2dc4f9fe296a35bb045d94b518a36594b4fd6f230acb056e136519ee46d19685b9fec11435bbe41a256d2576658d14dd3f193510792c49d13a5b9469196d25372392c14828a39a851d666609fa6e467cc14bf92882a6c91a8da2f3139495f2919254d52d2a6bf1f296c148387d7cc84838671bd6f4b272609254e5f291a8d361224d9434687ca92bf5294663182235f244ca49f321529bc96883898a4cb60a90add7717)
(br 153
(k 8 15 0x2c4bf8ca264b60e92cec96a26908a332ebe4fcc141e769f12a5195a4fc5fb05079688ca92c17eadc90a265fb0ca6a761d54d10792a424644eab50789ced3e49492a8c65c84af8a928c9da6c4d8618c90d356ef9051a76328389ac644ec85ea0cba7bd50796827d962c5362dc9f51d7c4fcee4a163254869b2322210960afe4a25a276836494d3c9f32514a274a391bd6421f213ea3a6c849d868cec569a25fd3577250c3a6cb626ff1f29689d9a989525352aa5866b19485ea22c4b6c2aaa544d91622cbb5fdb60e5742ec8ca8df22ec8b83d54b5a7228c8b90d36271712d838659372316226d7f079288f044906a5478a93053ea325ab11464e93560afe32f3)
(k 9 15 0x95c4491a2e22f6183858c26567acd430c83bee2241cfb91846e96a68bb60bd4b692b078bcb4659265361e1fe6b24d8e26e41a95fa4ec106a58b9ff2d0fd5370622ea54452329aff358f33fd27375188bd3420e2f2d5892d20c968813e5173469b375fc647fa462ec9b8b83c9fc4f8fe579ac5495e63bcc4593615cb69fcf22a4af20ec735c5e961e68b9fe0c315eef17a5a94c11361974f26cad3f94f3fcd65dc8d46126c713e518f3498a91bd366d12351ab48b9fe5788f27c93638932467fd75467d5892d2b41acbb8c851a959228edb1720e9f96da6a6a95bcc638c94e97611b3ea6cbb60bfd7f25236345179685dcfc3fc3cd3cd15195e1dcad10236a6cfe5dc8cc192c144adfa04fc6e0af50892b60b139c889a72146d19b913aabf42be6e658ff1a43464679d648b9f60c37fcde9616c834dde6a5518fb0a551c5d621f69f1524e94668bfca591622e4f1789d3632116f52768ba0a9d1163455e52a0e22cc345df2fd20a45d4a09d0de915dbd6467cd743e8ff45d4a22c7fb4452c5d0665a0e2765d94b4ed17178989f2bc3dbfd1318645b2e574d9088b9378ca8c7da1228e2eb1116ae98641e2f219a9211e6d130c2ee0a0f6af79c249fa46254b113ea38bbec91a2e45d6248e420c75dc2448a428b3460af50af4199631d6221252b0452cf3186ff52d354614b4d90c64908f3659171e62ee2f6d4ac1e5b47)))))
(br 93
(br 158
(br 127
(k 9 13 0x56d24f50b5408b568c64465325b440c655a2b446a75a23442d50246da3194b8cb0be65c6c4accb54c745b8931bd527ec4c17ccb8d89d2a48b89c65134d2264c9629aa3226c58bd4689625ac652e4ad1944c4a8b7418a989a2d133f09b2dd5a16b05448a3146b58c8469367d1214da652a4145ac64b724247a36224795ba6da2186691bc752042b4d64a9469912a6886f344c37a8a38c9448e8b58da9aa0a2553231622b47ece44dac44eb44b22c4d134868a3437a6cf20b28f8de8d12a9b4d41ee561be368fbf51220ccb0fa4e8439e55b2510e21d02b513624d5a1ed3ad18c8b53449329a6f03cd5da25a856c6cde8754857196899bc4a9a3514d457e4a9b0f2498689a446bd50e3d4dea90fa7aa26fd2c6b5aae59c3ed3e4a89845c74892b597194cacc186892a4aba1ead087a355a3f53ad1b689512a6896c25a6f56b2d3508b4a9a2fd4881bd3a8911695232ad11256a659af9)
(k 9 15 0x8ca262d4929fe0f5f24a12e41c1cf988d3c4d456c65f226b5724a7f2d60ebf2528c91940883256222748ca0c959ac3c959063e52a152c1534f9898494ff5f22292a32bf25299c3e0e485132320fe834aa26992428388d2a63e89d048ea3217c3fa0c7c9be26122f98fb4483a7efba3a4c146895a95a3449ac653a2b49fa1e895494f4fe923ed0f27f5f929292be274f937c64fd06f5687f43c7c9bd12a989b0c2c5ea43d5a6891b474204a98ec3d1230cd10949655ab50c3344b543c8394a222d63a899f854bd47d91d4091647552891294751228d0546b444ce7e4752987894b463e95608894845893a5a8792be9156883449645a9ea43cfb568b530cfb44aa443d167da54235121f65ad7d5b118395921f6d0af4868e486be13a90d1cdf1304cd3a89141b68cb0871348ab4de12b59245a31f7cadc28cfa5a8954c8992d4fe2b42c9127d12a99112b523ed1469214949923ed123e9fad6320b528c9d4d51e8d15a7f29e244d1206be53d5f92a6c2b4893faa586242a911b5aa43192a6958a9b3c3c9988d264f61675f0a95ad8d971f119a69693e42d53b19122a90b58ca664b4f378af41c689f683d7c16a37b2ebf0f4fc4cd2a504de2756a68c7d6f23))
(br 143
(k 9 13 0x1051667c9527a9bc8983fa55ea8ca648ea0a8381fe0aad7cc2417e5a8e8a33f5f21668d3f60ad127e304ea224ad0cd9688925a92a54c75f0ad378ad84a4a2b5a2877c8f93d45689566c94568957ac2456ad490a265195a4ab4652283251435052ad1048c255a122ad9292d505a2f92120b69543da25acfe0ab72425f831ce43ed26be3d44d9065fc953212a7b26a8711d4b68e236823d5259aa65055986f1ec2a5263d52d49546752128c8957a9a22fe4a872262fe4a992830560856c24329361bd5a5fc944e626d126a5053592a65f2ff10718228df2838cc5b09d2d51a464f5416d6304f91217aa4aa5a9a0c2424ba189f92e0ebf438bf17e20506890b14197f07146495027fbe4485061f34341c3ca8d7ea5318871dc9b20e7f1fa829074fe4a8c9433053f7aa0d6e17e909c4f52b4a1acc999497eb04345fa4864a505394ccce344ad5bbe4df1711d5255a4763216f417a896ab5193d5460998ec644ab441a2955bbd6b20f53f9363d546631663d49941996464f55252523292b2d366f15a8c9417a9494a64ab766896a34b70f65bcfc5686f4d83ea125aab459b451a2b4d15bd260b23)
(br 148
(k 9 16 0x44d0748c9fa261fab783a2c7e88348cbfb6a271713f10e52afe2e5bbec8790f2fdf622517126711092da1e618c337926a92be57cde87ade2617e31c5cc32265fa4c7da1eb783830cb582cfc8b95f5b95f9191730e5b071173797e55d5d20f2dafc4e92ad0b7a38b6c5e9217e8ec5e86247492565616f212fc4aa425fcb60e30c426be3795f47057d1e863054d41ebe930de878912555eb789b44525433f91e57868abd5f4ae462476d50c30e37499f85994a3ec8f57d3f4496757e474914a4fd13438b8b730c5796e61c84286957d9071707faf95f2305d8bafe0ef5105af97e57cbf838b6a6b3f43889c3c4dcfd8643c9a92bb6cfc3f84ac151b5f08d26e0ac31be464e45454a9cd4c2d5362b48da6ab55f89b66cfc2b4b55f8bf318de0dead27e5aafd4b438b90f4fc899c49b0cd4ac1c4fd9a1649558952f52464ce0e0b62396b5f137239f82cb351387ab41225acfe0a57d0f89b456f251572d52532d6232d9a4cd2d8991332c44e9ab5113449133356b071331c513170ad588569326d66c8d1e578ad2ae870a599c5d7e0b1a8ccc438e223a4e99b5541a273b8789d15abf33417f2520cdab108f9286d418479326d66c8c368ad21d175f88366a2415a875f92516f4d475624744cc953566ad67f19)
(br 168
(k 9 14 0x11142491a2f072464b5358bbec969238e845e932d838389531d95ab48b89cb063a91831e472d8392347656d109cbfe3612a69071369a2272934a9e4a7996a914f5186f588b782a263a25a9ac1d4325b490692a65a424a99ad3c9994f0de7fd265a0decd9aa262ef5123a68bf9d89fbe53b3fd0e2a47cb346890e8b9febf3891719a5fbf47f8ff8bcb6924cc99d1c99a9e68cec0db1d0cb2d588b6a257f1707cc5e5aff066cfe9b234193306fa7c8c84932ff65c6410e9d4745994a7d7f86f43d3f8b86d23c18d364c9f4950f65b8dead918a092a2c67eff06f43e9ea1c5c4694a344d2408a93468226c65345321b426cc67d0dead588518752651a1fca326cc6ff11d34a12b74ac8ece1324709959863608639bc5198d4b4f2323c94f4c92b59895a669b60bfd7e043b1e56998839f9190e2bf4cbfc3889531919254ad29e379fe714cc8c51a3231cf211c5f8df4f48d3317669430691245b1b499b4a1f3f07fa6cb79fc8e0b25)
(k 9 14 0x1212123f52d8bc1c7e8ff458a984cac969263e50e18e58cb5358bbec123849fca4c865a2232d475f624c82a3447642a99592116e5846f54c7626ad08ba565a48e4222f2d475f6475051fa54c86564e5211829f9122de731d89b449aa0a2834f1fb4906f66cd62e21237cb4a901fd632d0de68c1692b7918a1a4cb74141bd52b18e88bd0c7114a4cbf4529173455eb729e45d668392d91aa642f516248c91a76425559a3e4aa99a90cad397e88b89d7fc8489a42669213349f99a8d7fcac0faaf1bd3a2646f11eb75894616a4c9ec36a3c6f66c8e9a274c10b5565633f0b74186d588b6ae68113ad189ce63a4842c4fa2649d38845bfc4e8e252a1c931bd12cd9a863be463ac47cb347fa8c45d4f7c851d35ff2196c649d9114396e9191144dfe3f4bf09d4197f078b9131fe7cc8414a0deb744c5ca6bfe272d1fe618b77d81bd6e8989c755a4b47dc752107f6192653441cb51d5b91d7fc4da214b21143a39867fc742b25665a90aa4908992a6c335a78ffa4c8caa889a192306fb386f66a2693177a90720e4d55f7ca1c4d61e44cf9afb0c56a0e8e95f7cadc29456add6213fa4add9b2302a6273f368319a4792644d92aa95292d2b44d95a9d2bf137c8952dc3e8de9b0b127536bf11a5bb34af94d329a25fc4d82ff928ad0bf4730c448e2b713f3064a3366a96a1c9f88f4fe8e44d8616d44b053f5bc7490a262a44b4e2a5276b221e44a4cb766be447865c748ea6a92d3cdf230bf22c8f20eaa0b74797e37d56262461c5128f14a4b53544afe9248c4797f0709ab34e221d7e890de2257ea5b6c5e3333)))))
(br 88
(br 158
(k 9 13 0x464993ed26970974993e16b191329296a9b79c1c3fc3fbcd3ab31064983f9ed235189a9067b41c3fa6a89147194f827e0f3b24a4488183bcc378a485b8cc9479a0d3f234d879a469b2527f16b3f9366f0938c9231bd361233ed25293fc9566cd17e8789b5a8fb0b65195e3ee1e112971573e96d7f3b498cd19a8915251bd449936954f8a316a9b10f59847a0f334d9bc28dea28d124aa7e461465f9f4b5254a49322fc9f998815ac65e6c111d448b5225e61fc4c8fe26552ff0fef3598a5906f383848a7cb528cafa9e123638fabc20463478993ed334fc9c4c8b53ec6f9487d9ec7aa7e4e1a4791f666a24ae92a99a89fc27cfe8fa66334de12a57e42af28d325aa6c5196b1904cbd53e08659a542bc9af523a94a24dea991b2c32e464ec91a52cb8398221c276333b13a4aca566304cb9990512b2948c12b294e953411259192910794d05238f860c8e669b24a449662a60e1fd1f21e8fd053391b2cde304cb26c908d232d2983a8466a256a1471d10228c9d949ec518ff231361524eca4ff070f521e952d90f51b05f6b7)
(br 122
(k 8 12 0xc70feb723a93054c5cb62a4cd908ff638a7a1230a55493facc8e89959a0e07b4c92d48abc969fe46cb24622497276c13fd2648c971f64b592a510648d17478fb4f9fec151820ecd4fc8ca19214b535839471712560bfd3611e24292a32794fc8d973307b3060a16ec10835b953235194b084a756e54a5422f4b3f8a34256e1329d54c95662830519249582ff0c6a9c5c99a832326a4d66e4252a15e66922c9929f44958245d2366a65371f03face7e2cd7e4fd0719a5ad4d63d1d2623caf1fc2a43f922af659be461922a54aa3236b3096a44a36499a9b8b8cb2cc599969513a13a9089548c7d362bca920e91659bc489463fbed6f29)
(br 140
(k 8 14 0xb322e2dd6a9b32c659662a45267eb54d89dc3d462d452d37172b2f316ab7b795c5f86f918b52fde652e2e6b05f9acad9290f28df69309f13e65a68b6841aa4caa3968a32ce3a2cca33e89313ea309f21e1228e2eb3668b324c3eca69965a1f69da0e3aa963856c24b512651bed6e26acd1671d0a331d3efb08f2be9ab565d1c2853a136b553d17668f33fd090a34dc5e5a16ab70b645d674b16a4ea6c26566cb8ec7c21e0e5298224c56ade5213aa57986f13a66a7c4e99a8f91851b044d97e65a745186f4d98e1f48332d3ecd9a8bf28c7da0c9b16e5f8fb418b74dcfc1e6c73585ba0df63353627cf365c1cb688326a9b32b065a4fcc11271312e2d57e2056e5b55714a9f99a654fa0ccb1264189fc953665a763b33)
(k 9 15 0x8eccc888b78ebec5b93f99c4c9194182913246cb8ec7c959079987b26c7dc9c59ade5216621e0ecd1235a9f68bca66a2d4cd1664d9f60a48c4dc5cfb968c1091bed1794a743e88fa6cb74ec144cc3a9055bc7e1209b32cb78fa2f770cb8fc8c91a2f073785fca45b937177dcb52a28c99a2e22e9b32e522dcff23f2345e5a23ecd829bc9988ba4665a6d2794848d971f0cb8fa6e0a7d0fe5b9235366648d058fc255b4914641d9a5f91716a18e2e7986f23c4aabe46571e61be4652d5348e2e6b2ae36922934d89d548cb27e7986f918cd8ba6c4fc4dc5c8dbcd4a27566bf046cb36d3e8cb0936497e37a54a14e93b66c1c24cda28d4a28ccb31cf621c9331ca327566ad3f859a8cb507f59a7426c59afd074ea5427491498593fab56e07f2a4ca4d4a983a7cbf2dc5f89db1cb7838bf0d6c75283ec1c3eafd82930c13283fa955aa31e65b88f1529f2de46cb17e254ad0de4f96e1e54f4fd9a6d9193b48c5fa46f3838a90decd2d54a2751d08f0da6728dfe7d60a6e6641c51c8ca9182918652b566b70b5274952b56e7b0b37f8bf79c6c4f89f2dca3328b7568a1246c728ca91233f96ead5985bc8ca0bce0ecb1173ccda2a4a333450ad54a1f4a922e79b34568b62de96a3598b1a96a9c5e0e2126d0db1d15d5a946294797f9f5822be66d241bd3a2dc9f648994a59a82d4c6487d6096a770633e95aa391a6e3f25))))
(br 143
(br 73
(k 8 12 0x849a2c115e4fbe489a644f4d16098e146d15bca45687f31d66224f51fad160860b456f05113495821eca34c88c9a2c12cc2b4f5848b30b6c168ade522dcb596eb327a4f512212b77a9a2c1828848af245a30554c9ea12465322cd131ada3477c8fd475414e4304bf3a87b4cbe5ff4b0579f59a1f42b6826125282c24e227ac11fe2bde67d42482854d64bf799fed1a48b32bc60b1c23582234b363bfc5995e1c46093a57bf57ef34acac8295310560b456e2cc5f8bf63be42fd324960ac17f8ad059abe7abf14a2b5f259b344f5324f666c11664f57e4141ce7abf60b45e69b)
(br 78
(k 9 14 0x7b0b77c8b73fd822dc5b9fe7b04b4f96e1a2c12dcf6f90d14686096a838c96f23a585b08d7985b7fb0636a31079191945d231fa8c96d3e4a494c24268e317081568e227a414ad056e06f82adc5060aff07f27d7e4b88cad44094ad12d81fcd64dd472de14def38d90713282a7c358b616d2eff19a4abce5623323232f32264260aff2324f47f265fe4dd2579b449284a9be523d437c260ab73dacc21d056082b5f343286a5a9e252fd496a7078b90515e5695759b364617f19182a125464ab464c95e64141b4959493d3f5257cd4c57c5c55e4a9ea0a2459a16d2b235b8bf1f26494a609bc6498241ca35f92c28cf7230f95f8a360bfc598a34f57e2527ccf51960857c9592f33e86f14292bfc2527b51a0b233cc36add6a182599f26f28c609f24f4f6ff0de2d4f64a5472326e3e52a242b32d4bf92bcda29b1325b884c14997f9053345a835ad5214ce15e615e5a93d2d52ef3838b71ec9ec145abcc2a67a28e3299099968af2a49b13654ab430ade4a2de0a7903f9ed665bca646cb)
(k 9 13 0xb77c882adcff6087f9ec16d094f96e3dbe4469522a4b741c8e961055b9357f8d15b47d335e6c18da8c4f5fe5b8a320e518b625c5c8490560adc3f91a5493e25282a345ac64f65bc8e9612efd12e8d2a420b092d55a2fd0533692711323fe1295958334a382adc9ea264c8a896f4182bfc4d57e284a49a351828c12d4959e8b566bce36b309e95209b2351b440aea391b1c20eab9be4679b356620e51c5c9e831a6546ff0cd9e8a5264d151bcd7e48cff2963f60a48e7a54864bcc3e9a3233fd47511059184d415fea10a38b8ab9be4614137d253d292a379b35821febf11d60a12a314968c141be467fcf48ca92919e6cd5a84ab34338da28267669bc23abf414da7e884cdc9551b4436ad56e9b07f8cd2647d4253ef90fe6393d5489f2a5054b83ea129f51c8d5a05467a953f91acd04f9fc8d568f3509f491c2443e7a6394699598cd4f4f319a82a13235a82467b4127b1d4241294752b413783fa5612cd2d56ecb)))
(br 78
(br 153
(k 9 14 0xa31253cd17439267f90737a6c79849ca9464d62fc8d3ecb045cff43b453644c3cda2a50a517da24fc8d4610ef365ad44593d335ea22d124a88719a465e68b9bcff4d8345268f08740c3c3f5ea44d129f1ea4dbfd46c1060a84ad14689898479fec108f92c8c7ea4a13e32f9358465827ca0e6b11943e3a57cfd465f2225fe1fa43e32a323e9713458870a98ecf417ebe2b53e7fc8424cce2327ea3d0745c4e562468b9ff490f99088f8ccdc7c937798c1242a511e51be6be0fea3152146bf3d918389f3217fc953622487c1c409523d48c8fead4fc8d96c306d345860fd51b044f5e72b1464951327f1949cecb6494928f38cb0427638c65e707358937d88727c44c89c769a83b0c1bd19448816086f2053583c5c7ebfd1641c9324a8388cd4d258eb0c1a2a5928d113583a0632f324aff0a58c827d556114b6d83c5d36bf1462fcad464b612992afc83a548c894a3b194f62689113449137c8f917f2983ab51628491a245684aca5128b17e839f2937d91d21f0723323658a12b43895a368bf1bd03190bf36a3a28c81919f2485ff250ff4592337a5536b7)
(k 9 15 0x1664dc5c1bd66f306d4d9074848ca4b0f2324f51241d5ab545adc478f617e712245bad51611b83a4a9bafd36c308f618b341d6ecb17e28ca5acc3ee6e9fa6e2e16a9b16ab321ea391859cfcaf136bf7985facc87b2c6f06d4d996b52be9fa1e8b11e5f8a322e1efb5b893a3c9bafc389122a5424dda30f05aa6d7f3f618bf1465796628d6b1715e2369b5f8a32fd6a65bcc5a8957d9663ec9f8dab516b3b4d89ba249545883c3d96b71ea5ada22856a5253716f3d44d1265b0ede571074a90756897256876192b598b505f43b0c5991945ade7e3047e96ab710e51a26c32262de3291b2d1e2cc5ba8c599a27b1197996ecb57d1c5985aa2d861a2b51462946d5ab0d1e196599a27b5789b45c8c8b3294e234536f324e2cc719bb0d7e6b0d15a8f941c83a6d7e16ab31666f9189b20ebf0d146acc2d5465fa1e2e2766597f554f48ba0e2d67e4ed4b5fc95e60df130b516c4f55527b6b939be26ad14628d4a51c49d666f24ea589b441c5360b3529c57e2db2356889a95a325137529474d4a59f8b32aea991bd58641c4967b4b46cb503dc4d5a2cd1b7ab0c2fd074a85a8a241cdf3d448591c4897a8910ba134de891924486f489641bd125a9072e9c55a8b12a388bf448a1518ad22586fb0569eac3598b5918b583b2d6e7f2567da0e294ad1fa4ae42b32264ae43076184da26c32dc56a4a7a8afc4da2b316f073f8568a368b0c2d9867dadd1e2dc4ee4a8cd5cfd9f8b30b341e4251b455e122abd2d3b1097c9742ddf72702dc66ae187197ecfc489367d8fd958911fe77075f895b0c389525bab44ad862ddf73d15a5f8ad3694b599135488b3ed6f25083afdf65b9132274b3ed2b61c661e93))
(k 9 14 0x256c7256478fb51b043049723283a428b11d95b1cde44d4b3facc838cd8c86f1ec68ce62646513a58ad1fa952325351d4f552d195abc3367e3458e19a45a4a25ac72a5a27f43d660da689524e4a96387da24d151a3c19b551f76d8ca7b0f609072b51927e83c944f6d27ca7e4b60ed15785292eaf27ab284dacca344b0468a4a93a1eabbe42bd1f3f27a24468b1e5a56c1d7f3b083a3d8e609254fd662429541c66a0f254655e12e60c64688cd92cfc2bc791b63215ab69c6564dc1d7ef303fa1ec72569f94b87b056643d2144cbf5295a52c3451a8cc4c938d19bbed4621d3d484224cf132562428b89c1c4b5367d8d12b6267f05f41d0f3f2561cd4228d135693d2aa9ec4d130f54b0c619136890715f13848af15b0f12a56afd162bc5915e464ad8797e8b15e28caf2cb46764fc475a31915e5f8ad284a92467e87c945f95e30c8c95a8b87c4e960bf68b0468abd3622450be483aa4224a12561e5fb05f6b7)))))))))
(br 121
(br 99
(br 98
(br 150
(k 8 13 0xb10f2a12949120ea9054c947bcae2a8c9274bd41898a90d735839bc9594a3de2a4fc2254af7898ab0f371252954d60e8b0ad9ad460de89112a541d5651c35a943c92b0745c5c0b234886ab82851bde260379ad525fa4c56a2c3c8ac9c52a5faae0ed1112488af28cab4692f0ab3692b2c4f74714646c8e4a1bc7b15e49cac48d625795acb12341d5e224deab3a8ab09560abca3843c54dead45c24378899fd4a2a4a511543d64a5a7eadc4c65906b14f84ce9e9fd65135589b90a9f0a5c54d6a3a66ff5189f14a41d2a1b51251d3542aac99a9e4568e8ba8d7efb)
(k 9 14 0x1152127725e9583fd3f6893f5fc9626212bf4ae2a93058c8e12898a98ab2c7b9468b89fca60a4ec7c8ab83b2e4a126a52c43e6a22be6a61196fb0915f912a38a8ab0eeaf28c156af162cb91c2451c5c28e467c8bf92c4c4bc89a8d26226a357843ac59715ae9f48b883abe128c909284cb0f941d4265aac3e61283abe4a2bcaec4c9a9f24aebaf715657889518894adee5b14255a1e2a2969fc4c4fd565794f234543464615e53c8cc1456561832b2129f982d189d760a8d0a58c915464539466924455947314288aa32a311951b448b9d8295a3191171524a1fe5fb0452cfda3134987da7c44aac4c49192aa42452b8aa268ca9d963ecd1232a5226459a2ab1ee3c91920e7945abc454d1465468992b82895c55eea746907272949f242c4c2154f1917e24d620d658c654e2275b22c93a66fb518932155749232455195184acbfa4c547dc65633b1131e55641ca4c5562cb20a8092b2fe2625ea3a8cf98c8b11267983abcfb4d20a84a32415091167bcee4a4c519495153ec41d19454e621cf2ab2268c87bc4d0792a0a1742c8557ca1e2a8b508464a5c4df23de0e2062a8b20a426568c9414245f9ef25839ed5e1f325057d2e4b1329b1912309123a49257ca13051094f9223dd1a1bc4f97516123093dc8b43c5596ad08911295a967229c44a2c2ad124feb6d1988af15ea51422bd4b298b850b044ec8b97a4ef914e28ea168cc4579168b86b7d88153a96320359a51649902a505fcae921c65214f197ca8432d2b5393f4edf6a9055c4e828b8a928ca57da262afd))
(br 128
(k 8 14 0x24a7f4648b91548dee48d47350418a850963153f9170ff2329e84c566a226930b191b2cdb5d162528891565394a711fc52c650a2671527ea5c4c84c652665824c8950a8c839a271196258a52c4ee2c5f67f1263595e24cf20d6a528c932bd82126a35094b3ed63193ed343e87b3b9355fa32112689fc49c60c66966b119232af91a4e7bab88926444a8450e42b165c7490a4a1097dac42851665acc32c7b91a0eaf0a191a3a116a18bd44fe4741f562495421fc6b5ac164ecd0292a5306966b2328aa2e5e142cb1665254a60c64608d62bcc151c564e3349511253a945f88b14efb2ad1217cbf27ca70cd459fee6a119a55abe2e2bd311160d75760cdc27d166094157c9d2f1427d8b32d4af459473253123a98a249355cfe26fd)
(br 123
(k 8 12 0xa53d917152a4968cb54c4c234ab848a929e8d8a8ab045cb4469172956c5456c860e2b456b2c5088d56a2c2b4a196aa627491218388b2a4459532d89b445387f86137a2d5a3351d9a865a9c89a2aa50ee5091365ab4fe2ad132522ad12116a132d5b154689fc4d1522a89915a58ff95a766b113475124aaac8e88d8ab2d53311326894214252a4c8b15b1515a57c24668932be1335388529dc58a4c45a843da2683abc253079acec3e542838ff5455acb3f8579ecab0d12b4b7130ee4987b3e55f091022bce250865942592128114265be55b150af0f232d02ad15a52b469a24c49abce3074689342515052a0ed1499ac425074a90750aac44df28a85691aaf83b2d5325)
(k 9 15 0x4ac95c25192868c9193464f1320a4a97e1acbfa68a1464599525597ed196c1c3ee322544752acb848f923295cbc8992b82a84284ad828ad84b2c56905256568cabe52a70fb20e82c9d42226a4a42cb1294b60e84a0b27568559270711e82a134713f7d9498487dd1e4e32d49196ad1fe83a86a27f25aa99292d24e96bec52c7dc269a424fb96d1c83a3a96cce32b124e2352d3f5274497e2268297efd9588707d44a8c3ea5ab12fdf62fc2fc9b2d838cb21254cac32e1208b3fa85f2284af0894f8fecb54c4c82813f3f96c8b46d0c32caf84c9e26212b10a1459593fc6f659fe0f495683facc53aa45491a7ea1c32a8c7eafc28d135487f2a63a284cb10989db445d46506272d4688b29c5fa263064e9fbedfa891122047f508549bc54bfd96ad9889125284ac4294a75787ca95267108997e7f5787f2c596ad24e5465215a5fd0d277ca841066d175261668d175420cb89a427f56aa64a1c4978d24292f50a0c4cc60bed095185a94252bed7f4914952cae2775752cd628c478de8b4268f13109549095a9134bd5acb18214aa9928519f4a984a4c7da962bccb278a930452d521f5829310a46b2cd61fb4b1427fbed46a72123ee5a4ec95a6749016edf497dd34fa284cb56ac63315))))
(br 87
(br 124
(k 9 14 0xcf11796a0b1f19b290a78fbf42653f49c32d4efd8f8911fd21838fd89cf46597e8993a1f4608afa6a6322d973d7b92b07ecf626cb5391520b1f41d9ea122e848cb29e2a3de0e0cd93cf454a4f1589893c853b0cd82a2a8b96c1f4a7649ec1332d4859a9b0fe4554ecb8fab449847e7e814e89d4266a44c26d5a27aaea444da74fb1f11a1fd2124ea356c5592089d7d1a4266a29651cdead54bdd96091a5c1c51c245b52750c159f2512ba3a3e040c564abf49890b2d4e484fd24251a847e9467d67c648c94e11b2b44e1212b49e4b15464a09270ad40bde4b1309d9589d2b627090569f6262b45260a8d25424d5b1384d5cb64148aa0b270954597f1713e8b83ecee0b1f23e26b41426468b86589f3dd2e4b0713d4989198c50a7cf627d9641c3cab517133f90925e93c549ca4ea5c5c8aa2f1f24a8bc643ea322747d5f875284459e55b1351893c545fa0a4ad4e4e62f1f27229e7b1323e9da5eab8a793c65fac5)
(k 9 16 0x93c1c8f94b83ab45fc948da465063e4f64f011294960e405254264e22b574963e930a647d1349c2563efd9e93d3f4a38ca9c51e360a11f54719938fd4163e24e84a4a7f19ab583b3c525429284c9fb1f0b7254991316a7ec7c5acf45ac953a4959e23e33e37570a5274f24a88b6697e7f19a5fad42fe2625cbf8dbf60218b1318a316270918a67a0f2554cfc274a7255fa314f71ec628e254b3c6697eb38491b071274a967cbe322d4bf12567b34948cd49d4b92a129518a92909297254fbde0e164994249793a1fa812da8c4c89b41e12f720e49c918b71f5191f5face033520e132958287ba5448cc14ab161224ac5454a08f792c14274b18c98a568c5182f74a858b3ca39267bab454b14628c17ba56af092d84259ecb15aa913613b076599e9507b92a2a4b49fad232e9725838958287ba6c92a6b0713e45c547b2469a952cf84b15222c45095a49536f707b50b3c4154e1430567acd6a464952329320a3052aa7093a2e2a608a752b15fb2b19e82a264f60e22d2709b49d9f053f45260b1f05ac54a77ec4c4d96645c1d4214e126b38fc1445953131496491632e4e0ff275ac1d5a28e8f99e204a733dfab58c87e99a4f49dbf51d1467d10264b356633c8399e40992cd45ad49a91b7e89d1f5ee27c4e99a26cfab38fd76020a1294ad9da2ca909d5999f050fa2cd3a49cc966c048c8ab09d3359f4b93c1ca0a8e102cb294a97bc4e4b211074a96653855c1d624b5213f63e2b43fc962a1170708b83a44a312b44d1952bf58a20446a7c62a8c13e772fcfeb318a2da465f8bf59c6c2fd024a8a6c8d9a33495608811fd669b1232452aab11311b4b3f852b1497a729ab05463052a06541e967f66a2e0317))
(br 123
(br 104
(k 8 13 0x9328c424b64d8a147d4e44d072272d09f96c255224627e3f0509f91a4b0923e4fc4d46c511b41c92c4d524851b0a398a429ec4d0a4150709d92c4d4201dd9ea992c2445c1c4593e27d461ac3fa7e8b54c4e5ac32368f84d9693d4851b5088dcd483a268d9427f3149b4e84d844922c927d8a80c7c629014fc6c4fc4d46bf04fa8e022344ccd69d83a122930114e51a4f091524f94e4ed4713a6829c7727e37019e91b29c91a628fa8e0ac10975f913519054d90524284d34828c98092189cf50a41c948a992c4c939254dc15422b5254d43fcf48d20256e0a4fa8c8086327d3f82a6e3eb5)
(k 9 15 0xb12fc92865ab60a23b615a64e2fc83aae6a7119a60a345887d265095f905425829b14e24b074149fc255629d82c51091092db04b54d892b34c10ada4942b59390922a84b058a05a982a14c8c344c742664b071825a8c130d131511f5a8c19c9121431d1365fc7d33010c133495988c12d602928c162c266a9f0539fd92133351329b5f813b019aafc3e95a50b0c136a14cad53e1264c8de9715ac914a508cb56b0c20f0124ead33d9615aaed0d491ff3d1439eb3d42b545c841347fc4e5a2132d4a883cb44994e425461428ac7536c123655d0a475964752d9f93541d1327e90c5451a423fd139fc7542c398829c8b8aa4c8da0e89942c32265360e8a89723a2362a6f95b2d5a256459870711661c4c1372b20e67a2e5b0913a8f845b2e0e2ac8b9f8cb29c8b95c558a15a1dcad9684dd36cf50b0c2760e20e1de129b2d299aae7e0de50a6c0ee6d96aae56c522611e37cae2a13c7f1213b91a6f8384ec1d21093a5cad9ecb92aa42fe4a4955a18aa714725918cd14ec90a33f8a34dafcc11566089f18d46c58f8bf32c6598aa7142196a75687d0cb3fa9ca362c7c5091f6291f5f8c55191f30c1bd5acb54c962a196ad196c515a628c591cc40ef2d5697e62837ab59725848324bf32c4d06f64a55573112b3d13360986a117e6192d4f52165ab42669b2ae464ce3ec51566186924ca15f94131429a6f5698acb54c960e3045f986659174314d4f556619832702626f65ab69a0a69bd5acb92aa48f89f3f8ab27cb6458a76088f94265c955247cbf1429da2c9f51b1626f9))
(br 81
(br 139
(k 8 14 0x136469623f8fb53ca47c87cce5fac5263150be7f97e4a5314e4753fc042973506b1fd4a60bf602123536c6a3891adc6d4b23693bf58a29a14abf0fe8da4eb37ec044cd1ba69fac50bf8089b2fd8b154282d51e892fc5997e7f166b11313e6da489fac5089305f646cfb7ea9c62a0299bfc296c54794b4cdfe52cfb3f97f1550d243eda28c87f17e9b2db199985fcc5258a8ad49519588a3c641954afd1471ae96ff2b71313548c8aa8eff348ff48d224555b17f4712752cd27f52bed8b2d03aaa2c9314cd10252afc66b04f94d87ec85571f)
(br 124
(k 8 12 0x49d231496286798b31938628c55fa4c67cb64b0924e2a491b1462cbc30d4256c9e4b1503e9a253b0499b165e30cc1137494a7479374953ec50932858a1f58259b3e4e18262cbc6094d27d8b277dc642ccc1938a68c19ec9e521fcbf55c508ad648a160c9e2a22c7f2fc4fcdc9d8fe5f8c14253f5711e2783fa841febf4945860a4d3f2762c4c569a2314f634556132415a218b0592cec27da264aae4e18a60c56671f)
(k 9 14 0x23f1544c91c245f88d4251991d2c569233e901424822b453a1289469013fc5ac7c45a12cf4d9095483e94eff426322325fd3c5399f370409f4895a94f1f7ec6c5399e23e4fd060227c44b3e13271823048eb3c30e627dc5542212c130d1229c53b0c22e961128b84b3e32236c307fc565afb4258a4641271984b3c609fb1f0c14485f20e3315186275095f9092969da46939dc2dc7d83010c38c9194963626719153157d8c18087725e93a6e932332d84b153e0b529e371f23e8a82d97f1f4645fc9636ff11292a330924627ccf9387b16c16d6a9b49e3f0159cd48f925938632668da6c2d4c35095aa90b56788db3d87197f82657e9517ea10cf5a987197e8bf30c2763ec90b5328ef270fa14ac3a693b1911f598b319e8b47ca15a986142b54cd7efd80c841fe4e49c9ba4f2d62899a746089f9194d4b54ac58c8c50a1539490b659ced9e0bb4962cc46092f5389dcc4c162869041ad4d33b24d9f19097a8f1b13f2762c4c33cc19983bd1c5758259cec5f8525125b6084cd656664cd6371f7e893a36a724e2931b49e4acf027e5a8dd26461a5290898dd2626c52a2524c96293b938cf1f409f9bd659e6296e371f8292d24c2fd2729036c95260d3313044793f23a484cd16c148e5ac516724d3a96893a672d8c92d92b3e1248ca7c6c629fb2f1827ec9c4be32898c591859cf54d28e97bf636166fd9391949c3169b1329b2327b1baba1424ecf6292f4cc8ca27575f93709a9aeaf2f26e4ec9d829311633e364640ef1952a742949fa6c6d7e1a43fa4e9f236bf14755e3693b3d6614a4f4d31b44c14a77b3a6b190ee34a528cc75833b0919f51d2956a5f8c50fd8dafc8da76c13b84eafc7ea3ac14f82dcd5271fb1b59c7e02d1)))
(br 75
(br 141
(k 8 12 0xc12329eb0c4659e44afc33cfa4495a47ccf388b10e2cf509052930917efd4acac29ca6c063230c2fe0250853c04a145ad5fb2118623efd212c907d9ddfa58b3d2a56829d82224a761cbcb1486323043ecfd978cf90b0d42a917e2853a5894e17f1529e62274b129e3252466cd48cc84908a4cf56b0513544890c649a8cda4a256a53bf63e5a5572d4fd2125a9fc2fccd5ac7cac88fa6c8d828b56694130ca71867f2d67a204c912a40d65fb49192538ff8cc8602b303ed460a17e82d245fcc5fa04fbf65a50ccc5555117f3116b597ec7d3a30c7e9ff3d0fd82a842d4c12cdfa324c11fa46ace0b1f538ff4249794efd4143f4f282b0c47cd6b513616a4d29a718c9fabf6789f8c69b2429eacc5285f9674d07d5a88d59cf50a565fb4917e0d73d5a8ff2fc9f59cec0b52ceb3217ec7e02d1)
(k 9 15 0x23f074041e68258c5465c24839f62ce7a2cd9a47d094a8b31669580cd49e8a727e2a414fd20ab58f99f2b15a3f63219ab332c8b808116cb83ab6821f50113a5399ea161c846187d987498a820a95598c956d063e4648cc54618fd60cf43f5831f53919142c367be44a9264154e30507182598a72d453b2557058f845bf484a0ab530d9e2d427e76b31268faae02d126268868afd263eca4c25623445896b054259e3ec7e99e838b12fcfd7d95b491495a9863e5f73d08732450b0d52212932247f59cc62a1f2ad07b2ac9f1fab382a649e93d8384e8ab44ace0ab50ab968fd2b44dad444acc3f5922cd26ab82b463e3047dafd2107d3f4bf3368228455c7d6a84acc33e469093b8e85fc745597efd8fb46033f0ff8fa0e3047dafe02142b50d6c12fe3221cfb13b072543ec22a5d45b2e5f1908ac1d42569094acfd521f4465628911996a3e2c692ad23a8aa32334bf7ea844657e7132c6791f33d62a90c22a63a4b456b2e12959585fa845f9971913f4d91695bfc569424f916324b14a856a4c4593e9d65c1c6497e2accb4f8cb45c06422acc130c47d5acb4249e94923ecb56c544593e33d860ca50a7ca760c65f21018faac8f8cf47d0e41c8fc0642b525e24d3e3c8cf47d0e4751f4ab0433d0e3fd0740642c32128c8b527cd6425014d813a9f4ad27197dafda333))
(br 69
(br 153
(k 8 13 0x4f4608ab27d6b0116a1348925552cf08a99efd54b145a982a70fd628cf1756a1faff29c52d0f15608c1224cf6684f5f29a8c13e5fb1919b0724a3c87daa4f9438c390c56caa1050b059e25ea962867890d0c7fcdd3ac319e3eeb29eb144bd4a6194b4bd3d3353ec12dcb40beab05d4f85d1e49567aa58a1424492aa90f23599a9f142a760a4c3ee2a33e323ee0e08abed3ec5568fb19e9b23a8a8f98ca029f60880c8450a7d6b3b15a22a3f632cf22a83925465f32f20e9522a838a167c855206f8390767c856acb)
(k 9 15 0x4f5193453b15661a8490b2c3fa4c4495a1427f27d8203f93f1344d2423d3aa1618b32d43f8892b53ea965c545589f284cb5a866d2465942284cb19b49af9fd6701186345173e55a1b44fbf55645456a4483a2a32e267f23289889d24cb8abf552c506b5a926305422cc6493c9565a9c19707424fd5484494248596a9618a71427f126fd608a134450c1495129455fa3f642a9083a864a84b35660b31accd80a1480a0a4150766a844f502358a12a4bacb5ab3c4f65a1865f1fd4220eb3498ad0f96190ea1152649827e96a8915a112b334887509fc14244bf582938a866bf4c111227d42b50cd44cd149846a4dfe0b73b1922da4c498f6438ff1ed9aa13face0227cc3117415132d942ad0da127137eaac4885362b133f8959f622627157eaa58a40460c544952b304c5848a11fac58aaa482a12809fe48656b30d113e4399b01429011292a50f1512593a570550ad59f3f119968a39bc7f5082627f599a41834944a142f8a98986f21d3a44cfea18a8c113e48542b5077284fe7face0214a7f152c32ac4285d50a7d8a3043052aa15381e45b7eaa4484a4bf552c309529da21fc14a771a692fd54b047ea0a4a88cbf5523f59ab30a4a43010d6d1429352a44ec649a93d8c9525d26acd50ad59f1b))
(br 141
(k 9 13 0xa119e8954b0c2aea961a9c2fc809428fad5a214ec32c44ddfa16dfe7db15529b13f6299a47cb56893f47d52ab07ea26025899e28480d5d21094a84ba1bcbf33d12fd4e8fd1a31f1facf5489d17f0129c2929aa25fa49e031f09d2845fa64f6264a9202a143b3d6ab306499e5f99a29d829b0897e9926299aab4a8ad17e8fad42fe5a3f63e5aaacab8ff508c18fa9da23eccf0de7d942a7058bfe46378a77d8b167a6c1f67eb167e8faad522333312ab131468b3c4d5564657f1f1822a58a80a3e1f6a9679dc588d167860c64d15389093d68ad4c18087d9faa962a14484a72c56a6687d9a2c529d82a14f9cc2d49e8a168b053e27c60c5c628a55f882a85822fd172029f5ab447ea425893f2c5f6a94d8568ee3150a9f2922765ad10cf90a4a18a56912877d8d189aa5861432525ac31256793140525284de61afc0b32144caca127f9e4b620496a3e509bd7ed124a149a889b9dc050a3246f0fd1fb13415a25b13a52afe3e21c448d229652bf50ad4a49a226b3d0a17ed24565fad18f816d1250bf66227c9ea6ca14251709ea727fa7e76d129a5646f325fa30cd19ed2602c11a252c9548662928892b4d189aa5667f)
(k 9 14 0x152cb07db2d5293062963490c55496b25406962c44ab1656182937da7c3d84560a6f1fa84d245a8fd60c7e563e44f4fd60d25f62123ee2a67aa596a718a23e47e56c54a94f0bf3f47da24f8d15a92532d212c437a3e9554aac182953145696a5b182a14f8a90fb5496242468bed829f49844d01202969ad3f4b27a344f989bed8624a68827602b520b2520ad12dcec27a4f5a2a4a0285379014f93d1f296cc48aa1349127252130124aa13d91524acf14245d9a3453b012dd2d663f5092d480a4a5aa12cd09d599094a884acd9b350f218616e4ab324a9f4ec859641c4a90790aa44d91d7db44494f2314c34e98232ccd84856a6e0ef917e7d88a8c33355af917e47d8247d6ad11073eeb230ccf90aa5373f22a848b53060247cd623a8a99f593345a90760cf45ac8536314b51157cb05f615b2133441e42a965a7c1ad3e5f98647c8f8bf50a5b2129298a02cd4dc5e667f))))))))
(br 125
(br 99
(br 123
(k 7 12 0x142928a928da256c5483a2a898cb4ee1eab1070a51bd1a3ec5542226d1969eac30ad7aa2a1533f13f9d956c59693344c9f8a94fceca387144c6695b639faaca3854cb47aa34ad9fb0e4b1122244ca39d9337a89b1127aaa55644c7acdd871d11e234a9315464b60e41d0927626cd1a4c54525254fc46be0ad3fd0cbba1213656c96227b09b4fa3e7f23)
(br 93
(k 8 15 0x30d0744c536129fc8ca3a9e2fe7e44d864fe461525894b191465fb4451b149544c21cb14797e23e7e5b8b8449625491351c64951524554d48d46c5112588675494b5196dff2d1626697e20d3344c62a8c9998dfe4a489a24ad6188999a254915f9c5563fd0f25a87a66a525a99be44665a28eb2c4ccd92cfc28d8a4955b1543c442c69e44c5189941c8dfecb0bf99a0e8793f41d0f61861cac2c4a3a8c3c8eccdfe334439865f99b3f08f589870728e1874b1873f94a9408394a1cc3a59294d4a8cb5621472d1473566a262ef5)
(br 83
(k 7 15 0xcd809fb17113150fd8b8b1202cda6c6407d8c912c161956458ab4a9622ad9a20460b0cb99154751218e32ff51a841ec9faace643c99bfd4625644a3255c74ad5887fccd3f8982b4c60e75f55ccd9b11226073a1a670f55893ac509232334a384d7e4614631d0d1348dfecb13349d0f559861872b147337f8cd28e2ef5)
(k 9 16 0x30ccb02faad1630c5495a9f0cb4fd3c5495aff9691132c88996ad8486193ed111a3fc9a3fcfb4960a8c4d8ad9cd561fe9b292ab998fd0fa3fc9b4951afc4fe761969f142c32ae8e918519174325aa6c65ff132662b5861fea1186a50896189f65aa41f29f3fd96ad89850937175f9fc1474d91828e9a66c8c2fe9a295fa66c5d0a5351d23a94bf428e9a8e99a13522b492bc5dfa89044c5d9a6097e7f508a13347fad5970114912250c9499bd5564eca4c8c1ad47171ea4fe024ed1735851a0ea12765188955bd6673531865a7c9fa46ab1359d8a58ba467f90256a8c9d88f28e2e7f9ac48d3e5ed634fd574701e4aacb3d53e1550e27e32e4763222873d557338c88332c891964752d55a548b9471567fcce3af55489f22250a5a7ac5c7abfc4cc8ac4c99c8d3ecb3fac4099ab5173f89a1e26e4611356837c4d4a8b0635fa6e2e12d5f88894b8aa1e669b7f8589335f8a9a2e265341c7a8bf88a467b0f98992d548ff48d62cb4f90f48c8797e43c5c277338890929b2d9191114b2d3d62e9f13b51e4a9a844c544562e456766b14d8bd1e5a52c96c4e66ff5189528d132fd3f1275191315d4d61ea39d8296eaa327f138b851d7c3c9474f4fe4620c7313e4ac8d130894f97ea3a395c45ec617f1751a266b24626a8941ca53e5235088ad1d239690f41d159d9ea24aad20e9fcb62248c8792d88a2b672be4569f5928f1365ccd56c5))))
(br 124
(br 93
(k 8 14 0xa5c94254c592c5c9fc4c5292f51c6419e9d92c2499867a761227f6d3fe324cd2f3fc55cfe263fc48a673f8a89fc54ff27e3fd1999c1cb7a664ce7e4fc9fccdff1316d2b53d9493f989338cc3eca9309528e254ada896e2e2fc3fd272f8c8bf8a830e97173f92f48c91c1ca396d3b897aa4b72dc5c688a5c5d3f2d927154888ccbc30e971751893067d9c56cbe4b0924b15093a38cd6795997c66672d14a17ea59291225b250872dd3526d9b3d4a9351471511b3d6284fe27332b29791999cb49fa1e5fc5410e79ac8879e4aa21c816689b48cf55b110ff21cb74a844a8d8a44d0f465324f56306f1c65e93246898994993d31bfc998c623652b7099a1f3d4490f4ab3d52226b748c919bc45888a13334393344c92c24df2f04be86635bc3c4c6261bd4b43e5e91bfd5acb)
(br 135
(k 8 13 0x16f3108cafcc3498cb1134ea856f29030c9338afccd9893b284cb8cb3c5b96d499968cb1413a9313ac39484e89d50afd9e4bcbf2a4126bf9da74226aa8ca8d8b35153948ad27632314ff18a4989d53b0c9895394adc5ba32cf18a1652630cb7538a5a4cc367dcd421829303ea4d464d556c507f49862a4d5224d56cf9d8a92ac4bcc6a318230e6a304c3428c92b4c166a9c6695612661b054254b3e2215255094aa59e7909356844b3d6e8b65cf44a45197f35b68a326aa16893514e67965498cf08b5fa4ca39d9974d8c8ff33c2b52624d560ba44a2d473b32c6098a5b8a795c467b15)
(k 9 14 0x14e6299e17e9329c60b3c20ebf49982c53688a99ebf4885f98ac30c58ca2a9319aa727a1b6322462acf4b86793d53b0449a4689b148ba2649afc4f62a88b0cff3f1862fc5fa744953d8caa4cd4989282fe329344e9ac50935fc54da2dcc324ca718624d7f15488b744c227475f889a13295ba4c22e9da486895b1596b0cff270938c85fade268b92f46457cbf9489f2fe4a7fc4c92c5d8a4a43f93b4fcdc96bfc9d8b69fe5b178a88b1826310b191862852d4f56e142b70b2d362684a4d7f2929a928a3c945f87d4fd363227650c962e524b2c9612c510a498b7508c130d1e1a262a14304ea9da4d3e24d7f1593a8c8aa76334a38893b4455627ca30a37f8d12553e9d14288a9c898fa3fd46137252233d4a9130ff51c5542455a229c9da7e329313d5092a3354ecf6082771527b114d8c111567aa5267f232898a72ae924644bd3f13456764f6228b053cf6328a88a90a3ecf6229709d2228797856c453e2129f7fa8d8a22a7f98ccf1fe3053e93096a224f9786698dfe24d2d4453ea31fe4f4cd679190cf629a244c547f838c559e93a490746433e8e7fc565a19b3d454c525a4aa7a66b3e228b5b86799a4a4cf33516b714654b145b827c651522cde24c66adcfe25ca34fab59733)))
(br 104
(br 122
(k 7 12 0x42428d3e28d864251d0a38b8931fe0f295fa744a6360a4d6e5a46c2f9ac529fe52a38ba1e28d2312351ca612c50c19992e2fc25506b72ae1ecf17e5492309f30e46a984a1ef70b729aff8d87bc1c518cf7bc26462968da66ff1864d5562256e12b4367c3e3a2b6226a3354c41fc3fd1ece5b8950fea928ea32d1062757e4d5232dd2a2252351ca62ebb)
(br 150
(k 9 14 0x24c24d7e5b91744d867f17e44cb72fd222768bafcb70bf8bb0cff1525e24c459272712984a2a9722f1b4891b45dfa2dc29587173fb148a87ec65154b89f2ac4db042a4c6b70e6bf0f21fc975fb0e36cf087978465094bcbd3e25e9b24d9e33d235589189797a7c474f24a9364bd2652b3d820c64db3c97a9450e8e83a5e93126ab5f89491d499fc212839fcbf94a5e2544aaa59e8b5bccc2652925c94ab467a5e3f92948aa58627483a26a55fbdc9392f8ca1207b94a2ec11562acc394a2ebf4e89f24c3f93e2247f8bb0c2253e2528b90aa13fadc49e764a68e1fe2ebf8a82962a849fc42434c6e8ebf2320635b9874d8dcbc4253f230b748d220c35fd1cb748cd20ee9f2fc349fd4b176292325e4fb0c61afdeea3236898a3a4c5f92acf28ea9ade6633c4aadc5197e264a92749567d1e3a33ca699e32c651d10e3793f4994d5bc4e5e212378d294b0c28e9ab7264a7a7eab095999072dd22cf918c54541fd477e8c14552351d9c918de3f895265fa4d52351d444d87f5691323d524a8c34bc9544d2251ade2ebb)
(br 157
(k 8 15 0x22a1e61e11d60adc9b0f24745fc55074e91513f1d60a4e667f1338ca2a8788accc6b5a8932669b60831ccc9f91947666935fa5c304b72fd264fd9e33d6a24ccf7e8b2a7b2f99849c9c304b780cce3a1fe5bccc4f96e418b749d2c41e6620f3349afe2a4bc7fadc464fd97cfe260595b9fc5a96e4d57e2dd06cf87a2c4d61e8984fa0c67a469b17e56a4e2af717e60860c64304bf8ca1f294e91726b0f29a91c658a48c87a3a8b16a26aa55fa7459e328794b5763a5351d8bb06020b54495215a9364c743263a1fe2e7910e429269d09b5b93e52d26c18a848cc64fc55eea3)
(k 9 16 0x534425464253f5d9fe14b4cd274ed36531307e9965e2edff192ce45a7e17f337fc543c9ee519350ff295f8c307f5fc5494a6a8c90f2476d9eb1445a1ecf24e931264658a8aa8cf72f88797f353f443d9f1d4a93d2368787fa5ca49fc5494bde262260ab20d9e275873587ca44e9136289ec3d9f192663de461eead2765315b2a8480a5216b237b83dd46c31ee3dd9eb523649aed1a4244bccf99c642fcf74bd9f1b2365d88921444a8547174e89fc5c99c4c2ecbf2dd225a9462fca350c6c4fe2e26c858dc04404c5236cf608498b6a52528da4ebf4e89d5d8bb33d6a1475be5f1b49d471916e518cf09f91bdd6a3dc24d772f3fd3b09a6848d2f3fd36146b742c0448e4e4cd275b92752e531319e5d8cf4be661832f18a5d93b2351881274bb0d2cf5ac667a2373d09b5abdc4fa8c33d4d8d8a92de66ff17e2754717226294912669d5f9ee224939ee7d5193f1765f96f337fa4c33e462e83f99eb50fe51b048b89b22e7f94afcfa266bf48c5f947171ee2444d9f57e1f547294ea862a5649fa6613a8551977130b726cc318aa32ee9a152c367c6c558ab30e3612260c0426aa193c5546123355dc5dfb49))))
(br 139
(br 93
(k 8 15 0x9fc645191b4fd230125e669623f92227ea9244b1368a36089fca4c55282452a18d9b6367c946784b33cc3a595b58e373504aadca5a96529c84499f639abf47e897a0ea68992f10661d2c61919588c397dec62bf44c515438ff2da8d13549311234c6a3390f2388b67f07354d23a399e2de52910c133ca5a48bf122cfb1a26fd16e0ff5b528636094798a46a34acb42b57e2b59a89815ab19fc9462cd42b57f15408969fa891464bdfac513f89ab55222666cfcb199b352f28995b51cb45298258d9efd4ac443c8244e69d2657e3f5531fa298c74366925475292a294a1c0ff96a6a89306a22252329652a31121fca39690f4eac5524b49fcd5310b1478fe23447a7ea92367f25afd3994b41d1c3c84d6966d30552445311fa3f9472d1473544d4452cda4fd2d4894b0c71b2a72d3f8a528689083a5b3dfa224a551ca52af5)
(k 9 16 0xbf22a8094e1532d3fb0c918a929eb69eb233f85f901589fc7a8b16099aa719a5f90158b3ce61016797e33d9a735587a9fc5393e3d4fe8719f2f07aa7d3a2759e274febf61c6c3988cb3c60c44254b167bd50619f110cf4ebd45399ea961c3c44d6e1cd135f8b70b74ab054e304b70febf8a866bf466adcbf3043f4cd4d50ab51825f9135a96f3b17e17e7f29d82a18087f2fc9797e630a787a0c608aba689128efd9fc4d8a0e6c12dc175825a90f5bcbc418a7608835ba5421e5d4e8c62d4e6bf048aad7e222635a84d692fd063a4ad636cd67a2c27cfe224a15b8449832d5484b4f55ba544492d7aac48c8b7448b760a2214b44a46b730deaa79487acdc5bca42ad174705bbf4a13d6520ab7ec6e2213e17d6ef516e4449d4fa465b5b0d63f84fcb68e4d424a7ec9cef493d44d6371129227d1217c36a7c7a9fd532dada94968953fc9f8dc8c5b9523e894a935b0774fd1d4a2b72d7ab058a1125fd3452a4f3518a49e6a24e8da94c17e9dc5354a09db4a952393840d35354c61e24aaea9a653fd833b12a1fa46c9d8e91d66a05123fc5ba5582a1808888ab50ca40fe9b6098a5fd24428692158a56b241a4a531956292692156e8914988864c04c520262a250a9f02fe7701449012b5921f4a114e3fa6ca5a24938febfa4a045b87f182a7508c356849e92fd2b427cd6294ff2d62aa62aa3))
(br 84
(br 159
(k 9 15 0x1133f93a539621eb117ba7ca08fd539373d6224cc89c55fe1faa794a4c4e9623d54e222a72467f4d8b13dd5627a95222f522aad49b2429d361ff3329d0e2467f246f713b979ee831ee1fcfd4388718d3b97a2d3e21c212879cc8bafcbc4bbfc2c5134fcec3f4be3fa1f29498933dc9691b9187121d3d88ccd0f15944e22fd55b143c92a2233d5a88ca132f04aa5e637ec458a1b4919fc969119eccc25622fd05b8c89ec452ab112f9692d8c8ff48d3b8a8952673d8882dcf49d8d84ac45fac54d84452ac51633189539ac5562228aa327924af7222952124f61e0e7437f8954f6224450f25b0997b1526cf25e4f64618a56c551924b0f41c8ca272f089c951e97a0eff4991348c67bfc8ca46979fe1232f4984650f2f25eff33cb73396814a7192d743889321cab629338ccb429d123488399e95ac895225233d0ff1259798d1343926ad8891148c46d114a9624451b41d0eff7aaec5d8716787f07f25e88a52939ec3c4ba1e4a4fe67bf4f213d87a4ca729296aec4b63284b3c64839c1d27291294994e5d99e25ac54a515ac8931127f2ec50912cf21e7ea9e7b1143833a9c889fc96a22bb899091267ac3c3d6122862b23212244b583a1f290f5ae86d4965a1424494f0f2d450912919e88756c45eec3)
(k 9 14 0x7baac13b074a9271fc2ad3b077a88ec6427cab8dcf47ba1e51bd512b112316243d3a13b077baad2a06d3589af707ba963ab17ab248d88987849c3e5222451a862a4450712965894b2d119ea244489f8aa0e22294a628941e1ea125e48e128d92d83831cc4a541e1ef57bb0c849294561e8d88aa2c8abdc83a5255c6e7a30cab20e3dcda9f4bc99a76ff96883c9c7f8ff1b0fef71fe4392f3fd26424f5126a54f957331261ea87619570f4eb1453d568d8ab30e0e53e4612733222f719649a644460e879792323a4f62a928a527a8988887839077accc4392f31c6dfe455311ee8a93d83c44839fecb26283bd61ebb04665f4b5d89d17624c97a0e8b62a1c2ee0e952323151996919496124eac6662c4444b1b2ce661cf417673588b530c65aec639ebfc3b89596942275970724661cdc31536315165d89726c449428761cbe3614265a2c9309ea4d8a5d88927aa161a1c558ab29d96b11165d9962acb193acb3993d3148ed449d49a561e4749d23a444cb9ea24a48911433b9270f5da548e9964b431ad410e639ec3d86a121e2462a30ca58892d32e12c57bb3c4cd2f629ee25e9f3fd4e236a706298dff3312f4fbdd362c443d2af721ec555839c3c87bdc9392e2949787b14999ee3f61ec14983fe5a4f6233318248d8af704aa5e36878c57baac4f61e2566643c4f623336288898d6a8b088a56662549da233d8791d7b88892f3313a9ec3d8a936784b94e27b112845a99d9f1b0e66794f0f619194248dbf4839194265e7fa4c918956794b245337fcb42559e4f5fe978b1266a8a54574b244cf61f110c348e9e18244cf61e20e8dd1c2c58283d4487a462460f3d7fbd5772b))
(k 9 13 0x3dca70a56090f5fb3c588ff53a664bd237b89746cf702c6369788ccd9e9b10f21e88b14325eecd31887b2441deebf21e91a22c539aac304c522283afc41e66cf458c1183097b8c518acf3347e94e67b061e930c691923266ff9692333c234e6544c6ff7a84393f0719fa1f07559cc4cdfe20f0f4fd564d49aaacb117757e669b6798e224b4f5253094747f99e8386d27b339fc44294ad2c6230f49aec315864bd4e3051593911998a7314cf17e931fe4f4bf88ccd1611262b0c6b1628aa4e9322a48e3288888b0e36cf0932accf88ccd2e0b54d90962c8c499371d7b891987271926297e2c5973308517ef5558b1658f51fd871b1924cd7e2ad8a24cf561bdc3d4cb998870633892252bdd863f49fa4e232a199a4c3f542c35f831a251912a464809eaf71ea8cccd06cf08946441c24dac558a5c46d9e80884c95017b84591d7bc050a19f193de2203ea7b199fa3646c8a8639eccd16cf3dd42b511b4493a7b8775a8894047a90144bdd861131527699a4f01266264899dbdd7e224f5063919014662acb588889ee8d8a3c6e322467d84ac488a2ac90830c6cb8a883212cb8c83194b3346e228962a8e6a9f))))))
(br 137
(br 93
(br 104
(k 9 15 0x11aa91ec2054625e5351583bfd52870c52f8c748e1e3157eab21e43d4643d3f5487922d3f4aadc2dc4ea12ab9ee6faf9175f8b741480c5c5bc8e7e2a4469527ea1c464fd4e9526f0deb79793f10f4692f7e9522fe8e40a1c4ea7e2d454c8e1eab1019f91d24260cf61eb79d9dc4fd564fd860fd60a0e879792f378992ac7b4bc6f919171bc4889e37cbc54cfd6f2d08ba648ba9c3f53a45d1a23532b3378b310f598b3afa34c504ed3a4f532fd59bfcf61bc096ad388b309637be51b432a4518c797a2ec50c1979398b89d7cbf4609667c91513af9629155489d7ebfd0e4fd150953bc8cf90f9439233e4ee48cf9afa3428e46a9159438dec51122263a8b89d7cbf5560f63fa54469c47ca2e1f3655667e8711a488a34487b1f29fa1d2a690874491a28ca0aaeab4a93f22f21489dd6f1f062a749991879464c5232990eea995362a44f6274fd1324549cbe53a6f13a4a8a922afd489744c862a0d2a2a5232355887ca42e88b1ec6522a4f5297c9bd5a91156218fe3e5064752d3888ba530790a556eaf1098f896abcbf8381bd169d2b48fa345795f50cdea97b9192dc2a499225398fbf63a2b4b30b33f8de8d2968fa0e28cad2a6afab88927aaf2b67ec50afa39314ee3efd15e8f9092267eb78284967e2dcfd8fd4c3789d5f91f2bd6e2b456abc9d629658c89d2bdfb4713f1fc4eafcaf628bf2be3247caf7ecedf22245f15e2a4be5b119314fd17d3a3f5523f55e830af276ae224f9b79bc596325789d2bdfa244a32ae9fa758abf97862a32468f737ab44fd4b0df578c88b2cdfa9d25e4849fc941be62fd476a6465254685f23a7ea24b39eaa5fe93)
(br 84
(k 9 17 0xc11266545449a74948932dcab4e9dc9695e499573dd293ba232b115968ab4ec1c8e8cb116b57e892d5c92c847c996fd4e92d24ccb4466609387a751d4b65220c5b9568f1568b25a8714792a12938a8af0de8325a578b765a2c4b4a71dcaf0decba69668d12d32c6f7f9175ba3c1fef9b2933425969332c64378fd4386f5591d156fd0c37fcb4b611d5aa128baac4596ab730c7ea3e969bcee1bcb7658ab11f0921e7fb0c3fc7ecbe822baf7426527c9bd262746193f8ba134d22e44666fd2969fa5299c74849861be2e7fcb63211b978938784ccce9325a6f222877fcac8e845a4dfe88cfc1665d4995621d4e1751161898923570f72766248a671f122cb37be67a89123848b73fd078b8225ff3329c44c5dfa16e83c5c4cbfc4588f558ab2de1e265ff1d08753932fd98896a3a7509d459dc4394749891a3d1b55cac2c65a24cab4ec1e4a2bea5a1e931337cadc1a56e4990eff20e4c5f2ab1070be654989321dfe9916ea79ea548894e4f465bfc57c5cde20c7f1bc225071161845a124b47ccf4de43d8729109578fe2f93d379d5260df3d08e3fca53e6cb1941c4462e6190930d26894388ca0c8f94a37a22870f937a129314a2fa0e8b22e37a128f11e3790949a2556c50996591111a77618af0ee659073e55f4b11735c8c5791e32d161f2533bc3d6e43c84c44879dc28e8984853a131f7c8f98896d0e0eaff3dd092527c9ff4b0ae4fd1f2fc3c425f259a344fd8611e892cc97be6125b498495f3532cc29897171239696c848b38fa5a7722e2349991abc4a5f2132b37f89110f59a349991b2c3de3a43e5e4acb37f95747d2f0aa849d4991ee2cc778f890a67473feca877ca4cdead)
(br 124
(k 9 14 0xa509366a5424c45a1281328c345c44c24b624ccb378871bcc33cab49884eafe4a1097ba4c8792f37b2c24e522473fb28ab47c934ec942cc8b49c555a71066cf52a09da6cc41bd3b3d4492311e8faac9ec3c659266f5689d29cb328e40abca686f2667a8906d26684e364a3367a951963fcf622c994391147d563dc59c7c59abc87a66cb37ab6be8d0774e8a523e9d4484ec949990f485334591f1a4cb53cf52a32c9521e379867710f4855e65a2c4391f4960a3367a2bc938a8579bd3a8106f43e729190f2ad2622a949259e9bd5e4f51510f458df2965a441dd86458a726687c251a2673f43d1f5587732cde8956adc4f532264a545933276aba3e99cc53a4854145c98a2f1f4cca59322dcff2ad4e22e673d4abf43f54a45d3313f9d929ab94b254e9233fc7e9294cca3d94e2931faaf32d3224ccb294998fd3ba7512444878de9345c32d324554b2527a2748b1bd2665ccd5b1905323e47aacaf4688b5693a15643c954a0d222d269d08324c879288745a94829fa2bc939ea558230d0915d30a127e91136aac8899622d26ad1faa51170878bcec8b34a751223430c5fa2d26ad14d46a9c22e5b4385f21d265783797e871fa99c5cd29d0de99a3e1fb1143a9502c5)
(br 99
(k 8 13 0x8ba228724c56b0c0de499094b4b73144915534b3212968f24096d5a8d11125556112ab5a9254b5322468ba233f126f74b54a0a688aac94a5a88b0d5a7104487d92a12935888713f4bc6f3fe92455028d568791568921c88a2c3e8e244a4c389132d5281b69a668898ea4c4392f3788b7fb2c7fcb533192028c9164bd171568b4b51215344c7c97c0532fd09348884a4d125383fd966f12244512875687f1bc45cf244a1c4bcff3c86f44a4d4a41d2325a49a9484a461be2e88a2556c5)
(k 9 16 0x13f11e57d5d3324a1825b9ec3c87a67090af29cb29c88b2aca744932fd0ff29ca543884a3cbf3fcf61e4a52bd094988497e8955b1438887ab56e2948795e1bd9691628713f4b78e8b52943896ead12252b1622164712b4fd13a528cb4cc65fe24d2309949956919c42ac839f8ff9290f3fd1632d4eb70bf41cb23fd233cb1429d397f932fd4ac84568b74e94a2aca5adca50bf4e88f2fc27a255652d4a699d844aac628b744a74ad0fd44a965a22462912ab2b462912a5888ab30455a027e9072de42a55785bcfc9fc046094b5283fd12a321cbf4e841add622333f13f528bf4ec04ef3b0ad5b8fd6292380abc9fa8e99c445f89c9b4a55682756f3f474fd44c7d0215671044a1e0a2aca396a349997e8389d4b512c51329c89ca5a872ad12fd0f24e55e24660c7c84a033f3b923569494a5098387ed244fe3a7ec7d112521fd3f8f86b2ac43a0e672d44add2b1711613f84a56464446f8b87d2949516284ab52624c4e8a727e87a7484a54f61bd332327f173893b27e55cdf2323e47e7f1713f88837c14aba1f29498969fd3f43c4cabca49be4615798a4a88cfc4fd4e55cdf497f92d8bd7d1a2129327f2319613f55d273b14a2055a871969ea664a1648710ecb4456aff0a37f8de57c5e321329309ea56928c8871bc538df4944932ff13980c5dfab3)))))
(br 101
(br 124
(k 8 13 0x84aa454abe9f0c528e4fa5e9325eafadc15a7f9babec354a2c5062a1867f9ea664a49e8afcf586c515d5667b1545a121263facc1fd26ad27a84a9d9b0f11f454f228e2b5ff1513757d873312661c3d161294555aa98486195a1f4c343cc67909315a1febec327e9630e1e8b112224439e55b0962a8c4c9193f5421e50954845c5413ea984916a75688b2843ca12a910944aac3ca1214ba3a7d16ad62b1c508b75684f5528cc8d4e12a52d1b250b7a5a1e8b0f6a70f65593e7d15b0962abc5580bea34690f334c73fab6860116c337cc55b4d14b0ffa69bd5b2504ca4dfe5589322c2ea2490a1e3f894891afa2cdead61cf5520c753856a1d46ff0486bf3d4586322c8751b0c479464ad5e63aad8af7)
(k 9 14 0x91a527f13e06f2aea62d676890a93f96aad8f88b7fc6c8f923247094f88ad5dfea314b4e919539012753eaf062a7448d6a4e92949accae91e2ae66539093fd26a9878a3aa44cc59a2b0f54a4c24e1e43e2a99a7443e5e2bf0f7fa9c4153e4bd0f54b151616222cab9bc7b62d1c43c7b91a9d5e037abd56a913154bfdef2b21e22e2a05aadcfea910f1bebe8b8395f2bf0f20e9ec0566454458fe2cd5f0106fafbdc7ba2a0b74595224ca759d7e7b0f8e8afc1e2228c2649f80abc4042cebf3d3f9012bf3d53c3e462c44993a58c643eb1462a468ad2c8fa0214ea96287f22e0e1526f59c6c54a326294d808a922e2b0f031d4ca315a8b24c499171554bddff2123e46456b165e25e8786d23262a262a83ac44ec84cbe2a4be0e2130f1bd12a914b2263e87acd262a4ad21289276464a997c54a5c1d3e0ad226631f15e15c93879158f8c57bcec4ad1957d1d5611958a0262abc9794b87a9ca38a787a3eab23e2be020b63fa3f5784a7e4614b98a2aa72027902b4df49464a98a9332d15a80a2c968c5037a2526a9988ad0adae98a8914622526a98abddfec7))
(br 85
(br 99
(k 8 14 0x9512941d2a509a29320eb113f8aa3a47d3f96a245396247491c24f98f8f928e8795f6928c56a362a15f2380d0c23ea7212b14555a555312830114e1e48b9f5632566892ac4509263455f290ad3464715a691f4565b2724a4fca79989343c49abe5243caf276f948e2a24648e7f4d476031914e1f2936891d05b9fce48bcb49f9f331448a1344898a84fcaf27f1f9cc5e02fd08d28e461f48d0948d28b5095331147232f88fa34a945414e8e49a2e88cfc4693e51c8cda2548d15e3de7650a228b24e0e3f49ca62a114d8392324d1f68a343c83ca2d42ad7c81f4f93ca4c15d929f4f28d1f23455224cf28714215e5317cf28b52929212a0c8c43d169f9ef4d27245e7e45d1145bf4378a58ba4688cb512c5)
(br 87
(k 8 11 0x16b2114a930faf70fd528a590b14232b13e8b15089d0fb016488ba84c962a7c4056e4ad8a3dd01256c5528fd25284b151718a92a2f2183a54649071fb1120e92a132345d8aa916e8c866cf52a4f42556f250d649c653a0952d67d93cf5257b8952348787d1ecb651a741a48d9291648cc93ecf449cde8fbf58af9132488b74a891254d64fcc91926b115938a314ab58c952475fb470f9939523e5fb1f4e854c547e96ef92952622c41a843ea9429684a8e8e49a749494a20c3ca8e464f4fd7ca558ad1)
(k 9 16 0x20a88cfc5489d2a4b5598b5415a31f0c548d3a24a2b612932d449a3e9d598a70c5499398fa669d7c857d238fa75a247cb113d7ca76c51923e58a93549232ccf918a246a147c935985f9c48d3f430dfb3d187190de49b15f2475232471f10e47cef3b68a74212f948d8a61891a749ea528ea25a2a92dc3c13e6485b5f8ad4f59af99385f8de2783d96d3ef96291d4f450b0c49442d34338d33d7ca22c554bdc314244fd4a69288afe8e4444857e889f30717e9da5a88c5e66266f914218b0749a5b290c5112a78b8a77ca3c3150a50a229f1334e86890790ca5112525bbe526bf9389dc745bbe4226223e46496b119ea9c8e9f2475524ed6b150b79da0a2fca52867eb2453ade2f011123f60a48453bf53324df214b211f288ccc49a2e88bf552c59f8d124d051191bd3a54d26f918a31446642b716e17d8aa949cee1e049942bf15a9eb35f32711264aa42853b445f2c57ba2c5b98a5485b95262cf51918aad878c522a8b18af75f9112a5193f4c54f822d124f95b5fb144f97f0116221494a2494d058a80c9c8094a4245fbf53b444212c54f97f2d44ccc4b51248e971f8b8c51dc7e93a2129512d34a24a1628770bf3355d2749afc15e770f0897e89194a895a8a911744bf59224c3b91da9a2e895b852a6291d4c9f2831762c7da2212bf16e4ec9f99a745f93e13b45a249387c549489f999092fc9f9384ed1654e129387b14628bf3248bb14f216e8911a19c8727cfa27d5ac584864bf44fb143badd3b1f1924f57e2128f13b45aa6bf1124f50a9f62bddf2a3)))
(br 97
(br 69
(k 9 15 0x10f31c2fe4e99a7ed108954bfc06fa5d7d2f2fda23141c61ead90ca4638a6c9cc768c142949d68912274a5112a96286527e5b1ff4b0b2466970f0aa48afc489526f56be428d3d7fa0a3f50511268bfc4bcff688bf45d13334e8a97b8a32a58a2d4a514654bdcee4cc519521bd5aff0bf1bd5af927e5f93f31e5e87054bdebe978ad266938e27ba757f2927e63c1527490f94162a2969398e8ad1ca4cce3247529548a928ef94148bc0446d27a392743cdf2925e4bcbf1be528b9fe0a9408def94a6cb334e88a9157ca1c3e5498ac1449cc73797e464a90f92a6976587ca5261faa913343da245552872662427ecfd33093a6c3d0ef90de0d29d5f87ca4ca587ca42069a7e94b170a3ac9270562818d528aa4af9474a4a1e3e57f297ba842be5fb465e8b8a1152ad152897f837a84d11331073797f276898e93948224feb325e7faa4448895095ac70875765e948a324c7f82b462a10ed120e90ca41263fcdda30515a4493356d6e52c5d8a0549bebe5fb451d0892b552ff7bcb45f8a12b45095a44aa5ee45c5fbe43f88745d3e10f3d106fd9faa58b11)
(k 9 15 0x3e4b73049d09d5993e5b054cb62f3312d8b8892b42b612c57c84252d93a7c93c8da2a3091a8c8ecb5114fbdc9792f9686f2532d939fac713a87844a750f3dc3f98a212bf93a1e1fcc57ba8df214a5093af71ee87a8da27b0fe7b84f1dd46284f721ea368860a4c344894e9fd662143155249da32d1fe2a5f2f709d4b62e18af947882a4d3e45c62be5fea31fa4153e4c52d7fb1cd61174a5662ccad7c9172528bc9da29d22e7e9fe55df2a90a7285a24a4a724d52142a720a94a4d670f2524a58213e9d7cbdc98a7e232a152444a358296a522844991950b06022b47fa528d7bb1c24d8e1f2a118e8d12d44aa4c57f9175f8ad0f98aa250106b2265ac54fa8cb74b0f92a67a18254a9d422cca949887ca4152a1538b3294a125ea949c558f2b0fe2b4c5518c52d87f1013fad42d9293fa756628c22494a850e9d1114393ec523a7f897a530f3fd4288a9c3bbdc23a88cfd124455a7f54846912a90f69d25282a8c5194d4f5fe82a14539ee0b6854a5053f92f51d244bd46414fe7bcb5a31b))
(br 89
(br 128
(k 8 13 0xaf91c9c828849fc5b3461e4a4ff0b768c8d2716f0f5193f20b2748d5e7b20a63894a0acd579054f90f31caf1469f146334a13f8416928d464d1579ee4631ca347c4a91a4f8d6af8bd2c939299098e41482cfd0f5b86f16ebf20eaf8b85256f3f7fa2c0952757e87ca428e9268c156e344b7465ff1b1321fd6a275a209f275a27f8d8ff0938c9fa5bcfc21cb73f95d49c3d161fe8b2d43f5195ac8517232466ae2dd7e2fcfe8f8872de1ed1518ae89d689ec7e8d109d2947d689ae329f1164c8fd68a4d5f3b)
(k 9 15 0xa992c6c3f9fea309dc65fec71055791b4f84164f5f20b3f1f282c3d6e49d3f43c28519344f6af9187b2dd0f29288c6dfe24624ca72dc3c668fa1f4c1334a9928cd539fc48e1e46dfea358cf445c930b7a59172d441526d193d7cfe45c22d3ab7169485164652763a4d7e52ca592752cf72329616e4652cf69d05bab87ccf4d19383daaf47a5a4d5e0f61ed4f230d129d42b71162644f60e8b9da4e1f2918e938c12d50f246af084b456e2de4e48c68adeb6a33d87ecfc1fa7b4c96a2dc519ec9d68c3e760f61ecff23252849257c827cd62da8c91d0e0a8d1329489f82c9c8b90e49aa482863a24b50f6d19d868a8e2efd212929a24a50511256861142a7345827b3f8a714ea121212e2e8906b12d12d151ade96222fd068bf60a9f1090fd4e947493460ab717eff8dc7c27a68c9e0a20a9fa2c2af25464abb4652324d182abc21df282b1d2614e849a3050674ec3c10982d24d13fc6c29d420d28910f8f905a5a36a1215a2a3105428bf43d268b5b823249abcc77cc9443d6e41d3f1075fb1c2debb0f49a2c638fe4647f4fad428ca9294fe2bc409fd3e2a48b0fe87a8d6e1527eabc7e952c749b467624a68c3cc709f2d846a9c8ca74f6af16a23e8795f3d4654e2750f92a122dda2a39180fed19d96c0fe1f4d14996e76c72921f4b59da8c51c6c2374729d4249863d260a0509fcf6439265907b2749368a14c79da2dff15))
(br 104
(k 9 15 0x29cc54583f53a7bad42353a2a487a3efd448a13fb0412ca53f89d0b6c13de3e324a587b1676870f75a87f6098a2d4c143d190214c6f752d5ec5919ec5f8fd608fd2a47f8a9271f3191155a9825fbf53a4f44ec8d4ec6457982fd809237b9230f73dcec0c2834a922294f948cfaaf1928ba467ca158a9f1525787c94aaf639092bc21e8ef908b2be8f050488f3150f2f957cec9d88b9bcbd8a27caf47c454f2508f7371474bd5f458af20a9fa591c80a2a99aae17c3f52aaf0794a9129f9d96d8241411994be6967b862a9329415174717b8a87eb249d5364e99cbc3e63222af94158b3b5fa4c99a1e24e57c8cabcec12a42b155e225213263f4b3585f8c557d1c3b87e945054fc7c2fcaf9484295e84be50562842a7e2a474af23abf8088aa7af90c72925a848ee325374fc163f572a64494f0f3d8af13e5f8c557d1c2767faf834ca57e97ccc57882bf41354944d3494a0b2d5fc9c224aeb16770f4591514e62a034d22a2be031d23e1fc895fa1f2911d42489bcc1636b7)
(k 9 15 0x3147b916bf045aa58a116c50afa2dee8c88b62afd273b1fa1fac588a7c2bcbf808c50a545c065288adc2fdfa548a726645c04a108b29e62955b8a924a3ea7d8aff16e628ff54901314f74fc8c2bc82b05269182729360a9dfe3f48f18aaf4bc15e7d4be9a2b4c582a7c9687d60bfcd607ec04c54655e464fd2bac551d7e931ee464fd8094d4450562a7c7ebfd161eead2a48abf519119928bf2b51922449925465fec13e8af2fc871129f45b1676c70b1404c53295a18e62c245b98b2d448bd85fc9eb6c518a7e87eafe4f0116b448897e97e2b42256e52b165a304c588ccd16232b115b536dec505b98a305fa89465065fcce764a42de4a56c7c56b14a6c049ca52a48c517f019da3e3fd292471f246adb165a890ad8f9fa0b72d0d2fd628fd80a94809290d257b147fc05162028d1fea91498fa02fd11f3fd0e1b4754fb14b6c1a5c5c568539264953d12657c551a1ee45a129354ab592464508a742512a914e7bab58e10e499fc49a3492829c82939ea5413b250f645c56c24ec919ec3b8823ea4e7aa1023c54fa4e827a99ded167d53c658222e8924c3dd169da2e7f125498938ac648b849a2e2afd5f8948a79ea5423f174ea1289212539ec14e4ecf52a2fd0f24e99d251144a2d6e21484a4c56abc47d0e2bc5f95b094f81f58257b1c9f3fd261fe9318e5b93eaf35d2c8c97e14b7fb04fa1ee5798d4e0f2ad2fe127b1192fcad929390d252d2ca6cce2e21c9317e8910e18e7a8c8935fb04fb3b11221c4cdfb17888871ed4227cb75785fcdd0f54c4153e464ad5794b5fd1c93a6e56e1e0fa3cd05155fcbd260fa9f21e2167a6513e57a1f1914a8915e0b29387ab43d93e43c9bd2d26bf9da2d8af9)))))))
(br 123
(br 101
(k 9 16 0x2ac6324c57a5f0925f0f15657a1e21e9397c1c98bfc1b60a18c9387b3c31556132bb9895315733839331769967827b4309a9967abc1c49b4caec1a4994a54209167ca43eb243fe628393b50d9e9980ad44c60a888938a9153f83fa4cc39387fb0d36ad0979e4c94398667b1517211fe18e2a267111423bc3d09928679564a587154249d86798cc350e7a1471b50c94b0d1250cef0f9895306f558ab22d9f3319e94a36c383899b0c1b65f091562869722c6361c3c878c38dbfc4992943d1b61c1dea2770f4550721e4962a83aac50e1e8a92f46e0ec322a1231192a0ecf22a67826a7a6298cc314f61a4acf8dbfe421258a86d84cbc494f54f65f0f23e84a1e8aa3aab21e8aa122ac6f4550f426528eb3c3192618d0f4750944884a1e9367bfe56a902052b98c15094442b68620ca39dc550e27641cfeb113b8791225f2b4ee2a4ee0ea9499152630f15f0710f49cac4451283ccd560f52b6630f47ca6c54a69258a8a92b44495ab598cec21e8909b5689b3154e7b39844aa5272b7fb1c22c45ab61e43e0e0c663aacad0639ea663e18aaf2a42b55293222314ad8aa8e4a0c62358eff21ec313243d2a62aec9e89ec3e62186a14550992aa4909464451522a909bd2628c9bc45157fa1e415091fec78fab6862a4c515a558c324acf5493c4f432c95861bd094450f56a2c495524455a47d0f55b1e661febb12a50abca6a5a4853345499c3e7a92aa490a128aa1e7f91f45449c3d1a4bcff4d90947d0f0a9c2526ff54ab42b61233e2a21cab33cff908ab87842552cf99b1656f9)
(br 97
(k 9 15 0xa926c5498f252421129b638a31069e9466b1469b54bd49a8529429b638a54844d54a30536c77ac0480833d529b2fc33d524eb447cab4548cf688d1146ad7ccb64a344a91a3291524ecd5eb090c719e5598e14a67a2da2a1928ab31cd17ac3c12f2143d162d267c853618eab26e525353d5252d19e25aa941957257cc1c6292d1533d1073e50e948a967c949098e4a552f5458c50fe4dd3e8712d5498f2913e7c838cdd52cf4d93d13e63952f513e639f233d532555c44629360f52d536990d64db3c80a7eab9a890a6cbb0713bc250f27a1dc96b1413556a19ac1c2ad4220c418eeab038c24ee508cf88a6e7f251095193ea584d4a4889ff2106d1fe1288cfd3615350d070f14341cfd7604f41c3d56f55492d43c4fc142ad3f070ab0fe9b9f93f1fc4cbfcee1465b2853f257c899414cf146770a3968c12a4a37aa7c508a97a849501ab96d3f4b09da6a523a8a36789f8a842b04a382a6c56a0a838cf20a67933250ef079689920e20d4387a7420e1ea97aaeda229c539ec25b312223bc951a25b310ef2554aec27d0f989111dca192a02ab10598a4a22325404fe285114f92d47468c140b6753b94325405fe9b63c8c3b87fa1e634a54208b1dd9ea1928494ee25a8b50b3e0e11a31932ff15329a870f7a850c9441d37318649134d52bd53e1597ac1511262928a117e4fa65eb351373260a88842b253ec50ee41d1124a77628839dd5a4c49709b7fa4acf41d4241d0f12e87a9c4dbfdeaa99084693aa727c4a64a9b214b8892bfc9ac559e94a0a4150a15b07404ef4905fa5c9f83cb450e1e4c53d4065e50c5fc1e525c492a629e85fa766a9914e5d9534d7f89ea9c4698aa32ecc182bd5a31b)
(br 93
(br 145
(k 9 14 0xc6cf92c1c4d8ab29d8b0520a928aecd5eb0f11e579ea47cf54b52226af587c247a8f51c467a6d323d54f2109d8494e13a88a9e7a11f4467aa725b094a84563e88a9c4d84ccb4e3095684c50540a9c4e9054689d55c258a15e29cb68d05b46ab49687722a7fa6c57c1d1a3fd3a1ecab1bc77569c4829fe414de1575794e8d31956c592be44245763f01448ab14ea525a992b4e2033c7d4ead0835a8a32ac9525aad8494f310ab8391116d5a294ef25468992d525404574d8ab1071dcf32511a1ed5a23e83a255709222a762b1c62890cf4ad4c843e3e6f5393d2b56a0dead314a6a3e31e5b3184907424559149d0773788f55b142bcdead09b3491f256af21e7737847c1c775585a9dc57cad9e719281be1e20c9fc95fe9912143cdea721f097aaa414e8d8f89e98c31a35ea13b09414569094eabc31a0b1f20a9685398c80ca5058f89120a6d43dea8d09d1c63e43d0157831c05052b641a870f7aa64de47ca71fe8fad41f532af16a4ac774e87a8ee9d1254b63e3bab41dd3a4cabe867127e828ee28c84a0a2da9e3e20c36a1ea728dea8d13f3b93f968a77a84e91aa70ee455052fa8e3e2429d0638aa0a84a455ec53d82655e454496123d533354e9c42450f0919ac1d0625d6a4d50921e84bd5468d07ac152a4c915147094ea6c478ee57aa59ed1)
(k 8 13 0x2ad070ef31494495567fbd48789567931132f54966a1e455a2d8a43c9886f22deaff08b4ab3c62aad53210a926c9a93a4d952772a614c63a1abd9e131a99a40de46a9ea6f57fb443d5fe11f84a1e4250f7caac3e50e254c52a65a234c510f43aa5eaff21e8491d4b4f54250f5491b3d50914e4a91f2bda27ac3e6a12153c1509272a6a6a29e7a7ac3d8a63a988ac7c4d5054ac3c87884a563e426932f0714ba1e10f4a89568abd2d3d4c6cfa18378ad3d61ea91522a55a425ea13a54b3da27122a2b4a931e1213619f15424e29d11538ab48aaa5a34920e26e0a20ec784854cf4f587a54979fe33d3641c13acfa4c250f9a8948712945fab5f31525f0943e861074265e4259f4b2ad0f54c95272b))
(k 9 15 0x12f43cff16a92b3c628c52fe629293b3fdea9f1162fc9567864cf4bf3d66a4d9521e4c914ea91312950e565112959e8b0fa4051692a7d8b210c526d5e11a1934d62c043f91a122c962c153e22d354544d8bf415164fc9442848eba7d57c059ed12b632479628c9314b6a1e192c582cad2a15331c1464c844450731cd53e43c9ec1c92b3cc55489b21e84b3441c95c3d099ab249890708f1e55f0995b148083e8da4ecd64a1f4715a9254144ac2492925162f584cd59a04ac1c84bd43d4da3ec04c735649334253f13584abc9d22a84a42a362a7c2129527a98c9d924451f1414ac1c0f31f494a61338f9bc9f83a742349d84a4aaf2128fa4aa362be45a89592909212f56484b6830710f4186d47c947a86d9690f4953b0962aa49fa1e29c82a54ad1153e94e1e612c58f91f23f0929b0f9891f28c424eec526e02314a10a94a8712a532469dd2b18aad0629ed5e9b9283891a66cd484cb48098b4d062abe9a1423bc3c6f27c30abce32583b1e46ab))))
(br 127
(br 101
(br 99
(k 8 11 0x5361301454539265362a1473580c3c25ab30ad66be6be3e6971f0b129c544f62a28fd2ea6bb3983f47962aa444aecb1498a8aec4c89954ac5672b2320834c96b191ea87866ad633515d95148441d19b1a0c24e0e7cd2e3e23e90a4a7d62858946a4a4a7d2d456a2e2b3b12a3c99a425462d4a90fead28e2a2d602044a8e3ea91fd6227c4263ea36287b18a4d089808cdb198d4e18a910f69526ca30cd8ca4a968a38a87982a348c92d318aea6a4ac947cc66a2242ae9e4a380a657723)
(br 93
(k 8 12 0x136b51068ca748cab42b49d4053d33e329924648e723c9354c8839cc909fa87a4c1ee1f2395a5443d194c8a35a84f59f5318ca38d895314f529a4c9bc5892a22546cf27a4a8815198e462d467a2ca988c92acf45c6c5396a0f28ccf53323908a998c4f4cf43d1e1bd3723084a246d33e9633e1e9395aa45695209e669471943d324951943cad4584990956d2d0f9593b212538de750ad8490f5398c4659a51aa243e7a9991be421d324d61e11246aa49aa64de21d571164c96a4723e928b58c8b12a48ca649e4842764319b7919aba0c908b553e6b0f9d8a71023da742c4fe950b53f90f4154e2a4de8d13d7c921254b128e6a999185b20a58a7a6f0df1b0a929c7e9526f9e8b1a8c3e56b3)
(k 9 14 0x47cc64dd9eb323ef90b519f213e6322a49aaccf98acec3e4b32329f8a818cfeb3808b31329f8f884a42a90b5264beb367c8c18aa9116cf8c8c5232cf27e461fa9f8a82b517150f32312d1e55245b3e4246456c7df34b24648d8a8a9251173d4659e4051513acf09d3f8a367c8c519173b598b30b7808b567a2c4f5ea80c8e420b52748b598b154a9c29c30d0944a4d52c50a94983da75662ccb527aa945b3e5628ccd4545398629cc34252651b1498a32256c39e861c6546cf7cc3c5889f95851c7d010a364b1461c1c8098b2308cad516cf9089f29c14e6fa99cc589329093ea3051d358ac304864644cf54e28e2a10f51b0ca76298c4d8635392145813a8b5098b21619252ba92cf446c6498a4a3167a22e332151b3d521424cc84225fb051656788fa243f4d6a703ca2d42448734ab3e7a58aa448c5b43e7a4045a9173b26422d424a88b8cb3e421fc8d242b73f60a9d045a76025887322d4ecd2ae404a187f9db3e1e2027f29c55d4f3fa32cf91a8d671b)))
(br 93
(br 149
(k 9 15 0xa8a7b23121a3aa29eacc618c75989512afd10746b1ea231495998b32a47ea66959e863a7b2309d254f6b312b332dcb42957e2d52e2d4849a2978d8712929e9827ca549ea9c3892a53829df3631827cd2c9b5339834495b1a5ca70c5829ee463e49eaa4cf1f283a1c4ba425244392e9529e7a639987b2429ca6a4b505484fda4a7b630fd9ea0a2d4fd5f882ad4fd4bc6d671f0ad314954b8978d93d878bf1f30f2a2254a914ef99e8a72a4b7633984d952ad1f29533c56844cf552870c54b8952b59a14a955f844a54f912a5688744aa67a639984794f0f18a97618fd14a5692a6112ab10a4d752d5fa0a890e2538cd928fd4952b51046c3cfd4a8b5448a72d5533d59c44345fa5492d21c41e3e2b622bf334e20899e98b0f15a6292f4841bd3abf415a31f0a9568a962c46b618f0920ad11fa62c844bda231e13190fd4498a4cd0556c46924152d242478549e482a34b491e0f5f26625aa563afc599530f928fd485331051531d484ce2b89b2a4ca424d146d2c838a9316421ec46c1d8e471a28e88d84925425338896c9991f475117e8889ed0763afca8a7a1ec8f2a30988c3d2a9313330e964161e9093f19a6d233211124f532fd0b12667aa8c3d66136ad18aa518a9114a5399a892c58e11aa71364683792f214f5fa990f243cfd9e8fd316429d6891b1c44ccce2660e54e369b0619caa2688a73451243d328d0b64ba724f43d96c6894e8d25d1227b0f4cbf52a21f5110e47843d4cc38d849a360f4b1322ccdeb11478da0f2120e43d6621eb341ce623e464cd0746cfd2370f1fb1144cf552f5)
(br 145
(k 9 14 0x2a430a548b9f2891529e86f4dc94266f99e84f52a992d482a7ad19884ca6c519364d52b1722eb3346024f5011f441ad429a8180c5c9eb463228c9b2549eaa49ebe441936d108dcf4be3face4a19f33314909f33d1054f56631d8a424a8a7a994acc42ce6541c9b4f5524f5f220f514f56725969a428d9e28cc618c82d4da255d3b2646698df21b4b50955b9fc494d6276da1aec6a38b8cd28c5260a7b6387b25a9aa729ed8c66d5d6612af910541c5c96b1c9eb442a45ba562e3149ea2466a55f231519638b1cf5a24525e3e4c7669c47c89b8ba743d825c4f46a3254a8ec6336aeb3348633e431b445254633eaeb309b5194b3353b4151ac716e29363518b7a5c5cb71f14e4c89aa644d60299d262e0fa3794e4e4611bcf28d16245c8d9bca744cd466a424fd63191218c93f43cada7b21afa6566107a586746d0728e43332971f0de145862753f09b214ccf55219e4756e26ece951321ec994ec84a4898a35330512a4c91b5488d944994ecf5a2f5)
(k 9 16 0x5262a455219885262a5266a9cc5e022a4f913d4db444d466cfd07079293d4848b98a0c7214ac1c7ca4325969154752127a63a3a90c0421f2f4f5215493d484bf689097c90f2958f2518e5f8d131e2a1cc314ad7cd964307499491527ccf41c42d92d908e29b2b55219a52c858e12b2d2353d2b5f32588899242a90a621d4619e299064d24ea625c56a5b214f4cd31be419f4b2fc5324ea64853d2fcc6d112a293151a31d15233d074acb6961557ea745252b2d90c5c9082b49af94389725b4b33496c8526c78f8bf3344c8997ec841fa6728d074c8ad873b0a62990cf3994b44d262e950cd314d241d62223493c89689b8ed2ccd44b1c4391d9ea42475211131717e4f51a45c13d064bc85fa994eb441075265b1713151c76961354fe3a88a249fc1e7a1699f9b44e8ce20c7951a950790aa5eb33132318a586337d4d5208d39882a7a9731d4da24f44152e5f9fb491332115335598a90899e9495facc9f96719888bf26d112024051990a2c525fa4c50709b39afe2e950e2495074c52a29cc362aa427acf27b05a98a926e76d1068a5cb4a92bf9da224f5524f5111394f60298ced2da88d11212fe773149454cf66a4f53527b111a238a0292cec92cb632b33484d6965fd2498a029919a8912226d33211fa9c8f23f5324c49aa629917f498ba544c844cf61e1328fd4c53a2ea3136adb0e964d4b148444cf4dea929a9ca6a27a5fa666609d264a93788d5b9cc9e8a98798ea613a4cc850561b4426b3d4c88d1629a9eca8a1e1e116871fa9aa652e3f5192327ea6a995f9494c490ce5350468fd524d4a9bf5333d37acdeb1b)))
(br 97
(k 9 16 0x679464058e9b0a13d54e152a36784fa8c50b1e034b1014f851bd62e4f5211f28ba8c40696c7359010a98e8a38bbd4929ea3d6032f1018b8a168afc284ad1498aa3a88a25521531d455a2455117ccf45b911928ada74cf838a9146cf7a8f580c851618f011f231c4766f177a840bd4c780a8c8b89768afc222f5495523d5a2494f51468ec058f2f09d3d44451d3ccfd52152f5455a2455117ccf427ea927eae3447aaa52e16e92a0e7aa74cf4051629c3cc058e29c3165b374950151c85373321e20a4f55b29e4229e1e97629212d490a5c5f87b2228b9ec3d9e4b48ebd48ea1e88cf496a22bf15b7e98b2199cac5f92113f3d13ebf2d946484a31427aafd1629b4912590a7aa91427ab44a497f174d93d4c51915a2a4b31d517415422fc8ba8d05448ff491425fc962a0b62fd054b92551a7c2425fa6e2e4145fa952ed10b64852e13d14dadc84ea9724a7f4d82469b8bd252551aa58a1465fa942fc4da8e2e464c590a844c93a1169d286a38b85fa4282a74908a1a760a7f598a52644694a97275a2f58085b1eab33440ec6345c9ebd552a3538bf28c5f9215296a52d052fc29f658cc85428b17e5382fd21416929750b445085f5246888ca2d432114305038d252d45afd3ab30314a134d267a085a4b4425d36c505b2929b4b89ea3a4d1251c45f2ea7516a19088910231a8428643191432551aa59f1b)
(br 89
(k 9 15 0xa13d48fb1c05bc5e025b33e1e454b163892c543fc0444c7ccf51cec2663e67a7e4550163a6c445165885b484b56786154482a9c9699a8924a1ed4e4752d54ac58e0f6a713b5353a0a99ed0d16cf87cac7e93b668959e941344689fa66947498288c8b6971214b97e992121f5091be93054e9490d14666a989493467611651ced3abf1a25251226a28cfda4ced3b3d08923e9da491f1fda3058a83f49d9099a257495060b1f1521525192f1f1527ebd5922145493a6b6888c9fa891fac966cf54e0954d96f1f20e4ec5bc163f492429a87fa4bd45196e16cfe54c94a49479289f946cd53c64548cd28cfa1fc43b344da8ca99294e4ccf56212345d6ea3276bf1419d85a946991eac99285bbd673051125047ace5494690f16ca35b853d35498cb346696aa484ca749dad5a33d0ba22d9a1a4794e8aab344c8d19dcf468d363321808ab9bc90c8d0f1534dafc284d1a492a988a1929fc508d12927127a0a4a84acee1e2041c676995fa2c9e8bf988bf6884dac484afe4a0bfa4b452529e325b132464999089ea249d2860a0b6c6516a12657eb509513a4acc49ac944ec641fc8b2653ad190895264a72d442b44689fc6894e5b12d524de12b3b87a2e7aa927a9d88ca74469fa953981c692465426f12a46542bf45b349d901464465259acf61e5953d1432527a4dc0450c66461329b12a44942b75fa8d9f1b)
(k 7 11 0x304b12fc8ca1292b142256a464f5494a76098aa917e2556e588a927a8f98c8b53814f91a9d2a45ade02137010b554a844d97e9567864a7c438c6a962c845f8a117e95678bf4cd8a2fe2a246c517e50b3d15929354c448e92a1ccdea234b731462afc678672d96d576465fa6c6098a18a851de461829b2dcc52d97f4917e458bf224b633d36a124a9987fa18bf98bd60317)))))
(br 131
(br 101
(br 124
(k 7 11 0x424cd59c3c2ac9eccd5a59a5c66b1c11f13f1956a5e660c39eaa61e63a4c459865588b2ccc3878b313292ced5ecf19e4993e19e6f4589512b61a12930fd679868b878ab30c27dfa4f55a1bc9f55ccd2e246ad2461e666ab63890a9753087cf4fa5b64a84c8d5ec51262659e0b3a5c9433d6633d2624e1e999d856a4c43d16b704ac3d52cf9982b59b0916657a6646bb)
(k 9 18 0x33c67abd4b24a5ac9c1bcfe2ac6f30dfa2ac6f3356a1fcb711f9dbf60b1b12e2745ab3d5e27a82c048496acf1092d602949092d59f1b3f8b55dc8c4cd1b5895319f23578246b54ccc3275122758a267237a8bb1763d53333979ac27437b155611733499254cd9e951238d90f21289266c5a6836b159226687935ea156f54eac5522652510e66ad443d56679871b0a92d4af6787f1629eb3e362125a932cf5dc8d6735089266c50da99ab52e07991a44fd578af2ec8f8bb679b425c9d8f9764159eb51265d89d2359f0f23e274bb24e52fd598af2ed0f1767e8ab2ccbb24e1f4119e24ccf878c50c659b3d5e11acf43d772521e8f9764d49d4b58b090bb67ccd2a123252c3879fb3d21e5792624d233793316d37c959e9519e39839aac93878cf5d8848df2357ac424cafa58c308b9e84a9629db4a9624a849a42fa76a29387cbd532b23e949275898a5d8bb43d262c692b165e4959e454cf18a1433d67c3d862cc59b3c6294f2de52122ab4159f5318a67b0e3625cab33c16e6f4599f2917609ecf20c6f458499868b27c628c34eaa52f2f998b121e9d04aaad52cf1526789693aa95b8265531b4cd3e13ab5599fc187291564fccd3a2a58a9716e24f3d2524cbd51958a025058a2d59eaf0fa2a56a0fecf4caee47212661671f21e9322333558549623cccc2126d4b56226684d352d54a4e5e18a8f90f99aac455062227999a7c7e8a9978794d61e52c58d7cfe2c53e939d826679a6894ad59b0107f3791f1fd6610d1f4cd562a51918d3eb11094f83c9ec6f57895484999e556c50b54b9094a9354caee46c7))
(br 97
(k 9 15 0x2a4976293d80d6c1a29155b3c689530f31c5358e3d61e122a925e48b4497b1e5a29a9e9e454a7467cb642bb1ea8789711e37b1c4495a92c3d26214aca4e87a84414bfad8a943cc72fa242fd274587e952a13452e4961e4158e938a8a913e4157e222ab2fe7e8b090a0b3f2feb6971520a15fa2c92aa5270f629214f505444284f5a6a7a45c3d9e33c54c3c6788927ead3bd24415a26388ac167e67cb44490f6292f43d5b110979f92167a1ef55dcac8799e688cf7c9154b6224d443d0e3d556678f591aa4548419572548d0f4e99e44467a4d76f99e86293a4058e9b16a34449aa52e87a2c6395268822506a9888d131d26bb9789718e24cf545c0445896aa5014bb141ea38aac97a6d2e252a13d49345a740a97aa0e7e20c88a5e5ebb0ab20d162947aa749b5db3e4227c55b44b525c8aa223f65229a67933213442b4b7177add96432945d3a28467c456a8b5fccc43ccf54887a74cf0cf37aa52321f359e8b5059916a13d6529d21e27d565492ec521ebb0c542848c8cee4d48ba2d42cf90822c4b917474e84ea859eb31ea9686f116f54eb444b4f54e850b3d2d3d517175f9012423f6929d13e68b145089f1fab311a7ead692cf0ad68aee0b1b)
(br 93
(br 145
(k 9 14 0x414cd2b6a892d4869eaf9fc4a91b4b52258e42af10f84a422744ec2457a65f221e57a7484a5457a65664d50523e9920a90ad447e96266a3251355356266c244ccb58e23c9693a9521e62c152108ca6a62a7642af689ec2a4a592d82b4482892a5a714a99ac71a29997e3e4446892a971f23152a4d55168889254835497c3c9f25492526b094a88d2743ca12a893a95689de1e1c4f934496aa51e31443d2542656316428ba5484932a909196848a54a6a5a9ac853ad157aac26696c94a5a5b097c8889ea9692d52c9e8f14a494f55492d236f54a9fc4a8a5c954d4b52290abe2e1c5053d454d3423c95244eead1524cd214a9232d12a4b522af68adc92a6a1073b202afa68991372b1519296d7a8449dcaf266f59a84d56d3fd244d8fe9996c5d2a23c929c49aa5a9ea249288ba432d4ca555213a2756254c941534b3fa43171524ec24528714ead44853641a656612a59a6a82836a55ea8d13211a775495f4d12512b353b89aa0d5e235ea9d0479e44852aab5494912b671077b107332451a2545495e915bcb5a2cf)
(k 9 15 0x444a597f1716a3e4a95599e43d171f28ba22ab33ce22fc7b12e5f98c2bd1a45cee55e222bcbf235a2ab33e923450945c848fd94a7a5d1a28ba12504d14261e8910f22e5d21311559cd2b430d1494da5a8b58f8929b4b55f8d12561e2fe2e34454ad44d5a2712545f85da5aae878992a56b2567acc9e99e33e1e27f1127a22c9ea558a1fa7da491f2bdeb210899dab64f4416776d23f313d52b0fa08549c497b1c7ac3e12234a5905456ae90b3da243c87b3c4799e2f88e4bccfa5956315355f90987974a3909979ce4a93014f57a2e42256562fc8b1dda2ab13568cec2a56a254bf12b0568b3e860877eafc67a762ad5e4d4ab2fdeb438b8a90fe7e96b4924b351ea2daf55fc5c524ba52521528d18293b4b4bf8b8549dc4aabe6acf59c6c2949e3196e4ed9e0cf27a0c9731e5e282a4c54a4aa32d1561028367d55358b863cbc90a2a9ac5c5b8d128ef9678cf2fc6796e8325e5e087b6a34cf19e294c6bf10eab1124c52a2dda2838bcb497a6a33cb72ada2638cf19eab7c88911f011c45f98c8a89521dfa4665aa6a0e2f3b3484aafc2b5f243d5227a83116f99d8bf8ba1c22492a7a9541adc5295224acd4f52d4ab3c45d2a5483e65b5924acd3892d90aae2234431d7e22e22ab12b4a8ab68b3c678b111e8fa1c4a8a3cb562cf4195611eab20c4c98c56962559cd7f177a855a5463ac42fc850f09513ad1a3afc255522fda290b3c67896d6445cf5524b4cf9098f111065f8bf4589ac3d5227e832fc56a5da253458a5d8f2f0831fc8fa393f47c4392b0f9d887cfcc712e5f9784e9c4d115289256276629567be52733))
(br 89
(k 9 15 0x3444f91751d7f490ab4b98e25cc70ab4b98f6d38899425174ac7c8ba5212eab15e87866aad2e712128ba563e9d12e87854aad8eb118e57894d0494c242bcc782a2a31e52d13888798f4110f94c252a21e8b10f94abc94b1e4a932425a89515245c961e4952114b38ad44aa4b0f57b3c2a3051414acf61e3358e1633dabd0f0689ec3452eab87c7d3a12a3fc9c3fc3c3f92d157258fb1d6203d4d6734f9093fc9c3fa3ec72829a8ff0f07b3f890d5d270cd4f8f74b35abe021015aaac7f0712a44266a689cd570f2962d49595295264d62541be967f48536af67c8c4942860b499d846d2525414bf8b82d60a27c7f414bf8bd242d4959e8b76687e99a0deab5ad260b1f448fd2acb70b7a48b4afe2f1506b918af1fcf619a6f08fd4d473994745afd56494950256a66f7ed25215bca53a0da1bd233f9f5090ce3fc5c45d09a490945dea1f4999ea544d89b284e61b5822045fa6cb74e8955489d2a4ff255889f84e96a66c7ea62d68eab13a43d16274feb70d6334b58f87f4f868846d256b1f13e7f9d85aa347fa38d15bc144ba1e4855e2d509484ff2317e5793b2bd1517e57db4ff17809354849db444590922d123e917509210fe45afda3492925097e82a432506992a544eda24f4bf26b1f929434c53b4f60222c68a7c5fa7490a96921eca49fc4c57e82a2d42b51124853a4943dad5423f52a2ae9b27c9d24a8ba54e612afd2d48c96aa145b3445cb550921688a5a434d3f4e24f521928994947ec5d2aa909d6884e9f5092d45293ad120a669054845ab349aa1a49211424ec14a49194a542cd9289e8b566d2466c860212390d3c9493254c95174aabd9f1b)
(k 9 14 0x3d45bc04c5142cf03795e67d0e9e116a13d66618c5799a64884c7caf629ce569504ea559242490a2d8a0eeb11629ecad2167aa49aa5a12ac533e4216d33cb69eb5339a757ed10c9282acb14cf4a88092a7e88b62d4ccf9085ac04cf23e57b1425d122bd8a12aaf67d0da30517e27cbf6289d94343678ce2846f27cbf13542a5acf3989498a6b066ca521a1b3d5f1713a10f7aaa5622d59e3442a562152d162a7c5496a13a48b4448a565a2a49542b3c344de404c54f84f52d4aaa4d167c9c6299a12ac57c84ab144ab3d521ea9d68c3ce63442a4953453a484d180b24569524aac47ca4243e822550f848a93e49f9991f4b41e642f568b152e2a4d12545aa1f1f19a4a89d68c042d6929aa424a952b11f24952a255a22a4f93461e45cd129a9e9f496a7a9590b1490922484f23155212295c944b523174a83e9214b45bd2d06911212465a9568b3d5e43caf4cc3354257c04a68424e72d14257a5a43ad86f43e66c50b13364a8287920a4ab14b196c7d8f23)))))
(br 101
(br 124
(k 8 13 0x2b47e95b2b0c7449055685595a48d5e7d4246792a5060b6d95b146293b5d8cd4bcacac723538a9998aca153367824ccf3caa58633c4999e19ea72acaf4a89354cac958939da46631569d84caec50a9c66a264667ace3f3d0a37e99e0c695b0cb322e7a3345b99efd0cf246a7339173d4a88d1765491a22cbb3d16e67bf45996ecd44836a249531c4f52aa718ea11fa12633cc3459767aa91163b88b30d12a36285bb34a323e2dd7630c3d212459b58b051465d86f30cce2a92f2ba2aadcc345cf55b3115a30cba19e991262a59ec308b9ecccf24ecab1334c516cf30d4615649a659b19)
(k 9 14 0x8b44cf5154cd3b0898f92699aac22aa73148951b0c12a62cf431a2477988a34f47792925156378ee31cf5eb2308b2552f1de6292822d46a112522cca950c3574c645a24929de7a2aaaca2c44ac4a38cb3c47c939d9864550124b2909eb3556a7089669469ec7cbb91892a12a92ba9292384a049927a7aa4a952027a8a92764a84ac59eb30b133652274b117645a4e7629d8604291aab66a9cbb918992529d15d2d5421c4929ea8d4ec144eac59e0899e817eba8b8aa4c4995955462d7461cf516cf176246c555888ccd8606f9eacd1112f2f49825ec3a6c640dec39488988cf59e79084a252623c8918a7aa7a6f918c52259eb1548bb1668b1762ed132f088ccd2e23e53a6649ca66209788c7c6693a54ca566ab0a958825c86ab6282a55662a5e3e31454a526f1ec5495e635388d5dc8c62a6231531829357a8a906353849ca535445175d4ce7a0c659abc9d0ee45aa64acf4acac318ee4c4c345893156a72ed1f1eb015993d4a431652c39594d4044052b49a5c24e562b4c32324155a9345c565e1265aaa44556e4c4549314655b1549a2c4e85da648b4989d5bace763d480a334d045cee533d27a2a471316565663250d2f7aa74265eb1d678910dec51525692a1524acf59e628990f69d5dcc42659e1e459a646194ea99ebd4265ea2d4a72667b0191c8422a6d07942552971324269aae929456568907d628b32a6622a41e4fab17aa333b49812e93222b394cac8ea225366b3304cc656226a7d6281dd332b3d51949ced562126f26a82c7c1bc9519a89252ad5384d51256c257629c6f4258b310990f2bb468b15485794f2b11aad12a3caad8b25058b16ba2c4a39ac0646c7))
(br 97
(k 9 14 0xd1958415a32b9ea9c29d5213d43cadf2c51127c9666891514f3d95b3c4666a639197c8a72b4bb252b327a45444cf65e1127994aa656930c7182d182946344c75585492568aad9e19e8ccd4495294592355b4455b1c3f632f99988b1359989997c976293512f2145d4e12390cf49ac659ea905b8df2953919494378bb3d67b4480929414875388b2329d2429eaa59eb38d88b22a17f6d94a4c3e4f62fd3d415371c516cf0fd274c78290ea716605f39ca5524a53d1824f5a3050a94ea1d4e16ab310e494a79eaa49e9a22753d54a5d9f5795a84568ad638a90ad63952bb9187cab2cf14eab18ebb13d548b39ac6e3220a31cb32a652930971fa9ea1d52c5112568e20f2ad15aa992aec14262db4fa08521c7950912a99eb3c56a7a31e0a2ed0ea795c4454935688a79589aaa482b452b5d882a36242b791acc91897c6c51c8d4e4144e933235db44538a714f1195851a9cbb91aa67a11b2550c92a86b30c568cf497825d4ed12ce7b2b6792f14392a63170cf132265174eaeda20794e9fd67238095d146c90ba3ca94448a1224bb350bf4e9468114a5388929576c71439aa462fc3f9faa38e8a324aa529e5ed126a9793d2262248ca9a7b1d444f2314a751aa666f5)
(br 93
(br 145
(k 9 13 0x3453d0f941512274994a9212cda215244ad459a424e9212752ad13bcc429e778b9664d459cf49a88d2de7a7768c04828b529e7a0e2c72129511ab315a38aa64b1112a1c4a72558a12a82db53d688a795a1c4ab98c7395a542569e9e8951ce5656aa43351a4c8cf4aacc0f6ad4893215a714a8794eb464a29e8ba545293a9eacc2ba953e8794eb4602af19e4f4f64943796f3d28d522b43f0eea30e27b6387f27a4fc80d760a8d0b12553d949333526a6f0de3b946cf5990520ac5146254568c12752aa73d84495b433789513aa75bcf5f2474aec942752a28c958ed6453a4b3d0a329ea2495661bd8a2ba774fd6f0568c7c33e2e1f517265093893d2831746853a25391570919e1cc6d55a666a26284c5d6e224a525420309588b113aa5449333526a3c87b4ca35662b2954845187b2ac6095e8498d2b3513d3c96d505254f4a34ea3405f51a7556c511a1a5094aadda24949aa62aca542ae3a4c62e9aa8c8eac5211a2242d15b92137cf552f5)
(k 9 16 0x135232c73e463824ca6712a28a88b1e6da31d26838c8bf4644550ed180cec9e9466798e33c4aadda20956895b59334989062dd4f3d7cc7c14ef99e8ad31e4a16d4494e568e2a927ec729e3894ef98cc442ae6a4743e9173b638cf68833ce6212b4cd51144d0c54aaa9ac64aa8de52cc62ef524a9ea3a97a220e6b77a8893d41cc774a89dd0d12ab0e2224774ab3e6a4044aa8d2f202295ea23ab74d52a494a554d4c2868b4952acf9084ac8471090a8e6228e027716e4159f1f1535596e2449d26a4a53539a559eaf089156954156ef56889ca620b258d0cef01202af444a8a765184c5135124298c068699bd62e1c4989357aa550120257a221354393537d45eb1714a82a6a29468a74992555e1a24acc51914b019da22cf59c6c3d5121edf21a25f1c49ea544a9dc559f267c7c629a23454db694e929193f52519b353891733d2aaf1358c9353f56d62951928f99ec445492a224a555a2e67bd4c6344a911660a545650988cbc4a9ea12a5898e224462b171154f4959d84256d37be63e5453d7a82252a58d4429df33d24b1588aac34525222225ea9531b3e860aca125b19aac9c5561c49567c446787129c9aa562ef5998ad26a99294a9222710fa45a5425487889eb170a9688a9ad91744531344e2444f59288b1ed2acf5987e9533d0b37e92f54cc4f527684b14848a9888998289911256be4a92f8889f26787d2b676871359d99ebf11f425f2cd38db425e82ce52913d88a52829e4fa1ec575599ea632f459311c49eaa42fcab989eafd4ca129520a2a51533c67c26227ac95272b))
(br 89
(k 9 16 0x55d3a58aac4a96220a71212952c43892a9d55c7c889ea8f91f3d44bc46be20a58c562ea7092b362247d2927267a988b1ea17c959e8fd94d067693082a1268a4a7b4e95225453a248b94e68a4a29d258c8e29d2ae55935444f6b5089212f9aba22a93383364a7721292a4c344f282894a859a7b5784a9f28888c952b58a88d2a67b4345b3c58a02334a912e892763e33447cf59aa326f538f50ab7aa9c1573d53c4453853cf63f295b8b702d9a2b7809fc9884cac489438895bc7e76495312767a8b7504fe3d54f018b92116e52cfc4954b2b1a292c744967e958a168c1412b50cc44acf6ba848a36885199aa12a52b92cd415244ad67a8cc4480a32928fd464539a2b79ea3a344508a168d641a3599ea4a81828aecf48fb4453c64475522ff295955e8fc966b532628095e88c5c14a4aa24a91529998a0226b31465015a898c062e1471947c174812fcf50168ced9f1b0b631cf631c9ea5d565b92b11a7b19aab2dd3a49437aa4b7589154044053d66a366f13d4052a404f51eb254e8f51eb2513b018dadc47e6247dea1ea9d928a128284a2492a12f5809ecfe1a216e564f4f58d9bc235a27a93d1059ebd636b7242262952c5011a27ccf4a20cd50cf444c04f5a692512a66cc47ccf6522c4a34c9293449c8d1bd9f35f27e47df2b7829ec668cd2563e92a0208d50b34b79e8a1688971a25ba75eaab539314953d26a5189d5bbd451b442d67a7a88328da33b0a350853cf52a28da21433d11ad1928d114f3d80c6c449a20f2f566889494469255bcf4d111a5bbd53a3453149552ab068a4aa92d95e3bcad9f23)
(k 9 14 0x893144a88b4494222d8acf0a962862a2c9529d6e2845397e951425b98a2dcc55fa328b67c842240db29aeaa6c52a6a75b929474a1cd44666a4d55e4dc5f26e6940521233359da2c53a4a4ee024d53d4163f5367b4448cb74d6521a24492acf316764a64a254811a24e5825299eaf14d9094d9ca633b808a72c4908a929aaeb2662c505b4ff4392864b144494eb798c05eb170893d4bf8086d29499911ada258a2252b222bf6785bc04a712e4054aad8a13d54ec51422958acf908cf222c50e25b98a4f4bf67d0c7a87ac0444b3e87170cd9991a334c619a636784bc7c6794aaf19e33d2f1162cad2a2c48911628d338bb14429164f453232a35093d44892cf52b4ab3d5241499a3e9d046c7cb782a2e9dc049887722d4a23e4c51f2fa8d124152ec51eaa704767b5b4ac8ed0d5e28d3d2524f6b3058f8459013bd0e76cf688f512b67b34588f51eacd538e2c914e3d62eb72ba3b9129e81f91eaf27a9795b1414ec908fb354eb79e89e9e4950958fa7aaf20a3c93d4aa5c5087d4263ea362be47aa7a3253a589253d49e93d7accc4e9259ec7d8a2132b12b310b54492b3d0774ac959ea92da5383ea12a38f8a73166219aa1152b111a4a8ad51b164a2243b9127111f3bb1602c70639463bcc58a0eea325e0227a77678cf19ea3314a1a4ac70771be629d5081f67ac50fa4ec049e84ea0c9592a56cf5789e96f012122555ecf12e1123ed75462621e682a34ea7ac57a91d4044ec953d2b213b439ea545b8976295115f79a1c144f55d4493a077bed45650fa3bd758aa38fb4646ab))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 120 (by decide) [107, 106] [] (by decide) OMA.W315FirstRed.r_bits120 OMA.W315FirstRed.b_bits120
      OMA.W315FirstRed.closed120 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
