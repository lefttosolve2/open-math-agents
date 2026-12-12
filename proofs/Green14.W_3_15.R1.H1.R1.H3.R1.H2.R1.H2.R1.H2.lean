import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2`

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

def rootR120 : Nat := 0x2000000000000000000000001000800000000000000000000000000
def rootB120 : Nat := 0xfff400000000000000000000000000

lemma r_bits120 : ∀ x : Fin 218, Bit rootR120 x.val → x.val = 120 ∨ x.val = 217 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits120 : ∀ x : Fin 218, Bit rootB120 x.val → (108 ≤ x.val ∧ x.val < 120) ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed120 : ClosedState 218 (rootR120, rootB120) :=
(br 100
(br 98
(br 121
(br 84
(br 124
(k 8 12 0x16d83c8c1f6071f0f73ec444fd272134b3f893903a5a12ad51840d3a69c1d111034ec26672509b1968b95891a3e95db4da2ae99de53a15e659745e65615e7bcaedb4d56c5422e7e29cc332c3791ed3368fb2568b12b57d2c95bdcfe1270929eae55d4b5194d071a086f33c7f15d9da3ec2691619aa9450597092761fc8f33d973199c349591388845cbd3386893c4ca5837abe5e99c3682071a090345ec2690bf819f447d3bb0a964afd)
(k 9 15 0x4cc7f4e95b250b18b8a344d2b27f25849a32d1365387747d4623696a8c97b4d1e1a4a6ac4ff0d05acae9a29caf32c4352bb4a6c69a4ca3978a4c35624b52f1a6215464452d3fc5c4387f4dcfc6988532cff2b6193f11f0d262898af86a2c4fe5e22d86ad14655892a1586bf2222bccb9796229c9fa1c7f22d872b21c5457861ab67e186ad2665a9874d9591724e6995f2b1a657cfca696228d870392830e4a3fa766a30c32cab30cee88ccc358af34d3624d96911362c5967f06b689860ee358ceab26e2e2fe06a396837a3c51986710de5a946951628192f245a65794b122b130c5f8fe479a547250de26cfe2455ecb86c1c558849a2ab9f881a7e5fc2455b46624552d25b111113e96a2272d6892b53d349a8d1968869f65a9a2ab9f868cb42ec3663653483991ecb0fb4247dc35a69321a8b8ee4ecfb43926a397853d345f8a7a6c345f9472d589030fecb0a73aa449aa5a4b6621493b9d5224bd0ea3619b444d0d459357d92d26296c35a252d131a2a31468da06bf9292d3f51114cfb0f7969f45465ad12062fcfe2fd5e40c96b45472511e578fe7ba2eee1161f73369a6c435f645845cda45c8b34cb4348da1b65b0d68a8c49916af97828e2f2d07f7dc342e8a38684d9fcfb25588929dc8191199a6c831464451b0bb032669ba8d367f103378a33fa2d86a511b4d8a5a6f1b4585fc948aa1a96d647ea1a3de5b111374065a88a1a4ae2a206a32fe4b4d05fcfc5fc0e4a1173f11624a6b51c0e5a09ba62a7519d446d47251473b1378da2e1b6534883a132520e496132d09b9f88b95c548da2afd15e5189fa66fb45c365e0af40c9fa6cfb2511e46d334fd3651cb4478424ff334d88f51c3562cf))
(br 124
(k 9 14 0x9316e539354545bd2c55d1f5b94f3d999fc93a26455139da2c44d569d82da66ab8fbdc47e627e895a9cbf9a8a5cce4b030c35289b1265f13d2669fc347d4d9fd622151117c53e564550593a2e6f12b369fa21b4922a86b2d1199a3d5619c8f44495c0c4acda0df0d456667e91648ca7cacfecb53b4c569473de4615b1393849a34379f68120a7ba2e5644c899f50926a9e92649ab8455f64351553cad0312b49937171f6699964d9dc919969d856a4c5f9ee8f29e56631053ee4e22b053de568b3f88a88326c8b1e61b2f14e29e3e26e4b0524a1f656bf12b4983ecf50253917137eabc89a4ea4a764cd278895e4549ec246797f112bc9e4cc57c8cc614b9792f99c947d9a243613231099894b4ee4a425f7273b937276849258acbc8aa23271ee93a5e22493a5ead57c4d16496063f4a5a670d267151273f97f1140c4be1a51e4aaf8b89b24e774cd171034da9c4d9561a48bcc467b189ea34ad3f6a24c53a2067b7bb463ea3)
(br 104
(k 8 14 0x2fe06c30438df2d40d86ad0ad1fa7b81a9c47e3645aac22c7f829ee81842a3c414fd3d94a9b5683d9172d20e8ba4c2633d3cc7d5621286cbc52c7c4352548d31a789b8fc0d4ed301ac958da6d0a2ac226369b8f83da9c23e7b82a6e06b510792a2659e4e20f354150dab87ec5c45a363f57f13a4892c1c7ea031b44c2366322cd23bc367616c849474be1a83a266905fcee0e9182951f4f33e368998c84a0e14b2f869dc1a50d44d4a435139888d67a2c2961fd8697a835b86a2605fcbd263491b4b17eab83c5e5a21c44cb67b1ee34c96a1af74ecf6435054d931296366307bd6cf64d8694c4a5559dc5294155c5e3e1fa295318689129448d965a6929617ca5b3e4a47c9db3e1a8d0a53f88ba4b334dd7ec311b3f99e2b31b8f9ee06a3)
(br 129
(k 9 14 0x12b2522d6e9d116af12aa72d417f3726291d3e3629ecf41c83a9f23a5a8c2455e1372532d3a49509518932125aa8ca73686f29cb54a9112631b0a35299f250cf928b733e370d4584e922af196a7256930fa5396a9b13625a958da8c25b0d44a622bd4a4952b67a2eee6903fad53620a6d3f44aad54e24448e4a8688148e3f0512d43522f75794b027537234aa9c5cad48d8ff33e97092e68b519ec578a7a9caf928a72be1a29c4dad52a41ca3c34a7c9433e4b672628388bc1e5a2b507928a7c8c5f2be1b4b51848e0222e5a2132d86abc1ed2b9aa9dee8d14e13a52a2c95845a94fe9b29e0a29486a62a77b97e2969b94a989fcff086a4a989ae968dafd46c32722b6528f87f08bd2522af202404daa3968539fc918a78f8a767a8caf1599c86da6ad61a24caf12da48a533eba86a44998a5a7a76a5a8c5a891abca6c1c20d5ecf48a0426cfe538a70f69b5aa564ab1)
(k 9 16 0x116ab12565a9c658cb3f823e2acb2adee22265c54cf45ad405d3fa6d621170520f412c5561b465c241b48d65c554ed302c63f15156fd699251225ac54fd5787f136b512d1b55653b4c46883a364a23e46e228d8a8a5c1c8dafc22433c1e82ab96a8d2a4045a947150ad9f94a29ea38abf4989fa89cb43ed464fe27110fd7da261468d1fb2f5292f1f6a38aabd171709d9969d3f853b2c47d2b65ad5ee1fc9313365926ad1968faac65a9da652444d045fdb47d85fcad3f45cfe29eae1f68ba25fa2756a6914eab95a5a87b4ed6423e2a24c9b32e0e494fb3da455e14e7f3dc6589b8d8cb7bad488a3e3eca723eb5318b5266aba4d114bece2d4a723e49cbc56c3fc8d1252e0f418ba8c23d560ff17519f62668baacde32d4ed34a865adc55bdc0911fe0e3da6d6226d5a4cc5f267250fd4ce4a9d55b4c3d91a91833d1b09ab85f1254eb3c89294fe2fc4dcbdfa1f68326c18e0ecb04d235627b93f5f9ed22af0a0ccd56283230fe57d6e964bc83c5c1d41d6b64596c8e1225e8b8b14be66a51a647d3355c1c4d9a6ab852c052d28317a58928eb2d848559a447ac52f99c8cc245d2315f2f25f337d82965b3361a8cee33d170f7af8ad234a3a78ad8a9470fe23def4f528ad2acb79f99f2d19e8b88999eb7266ab2bea794f4be2a67a8e5a11e3f99ea30fe67ade76691a645c8ba5e8914613e5ea5999ee03494a4f99aae7e679dc296a39788ba6ea33fa7e67a4c998a72b5ee1b469a9c99ab40adacbde2ab59784f4f52f3dd9ecb13f968a5096d2d47158b8811a4a3a344f67e3dca7a78aba39ec8ba247ba8ea529e7db3e362b2b94548989e2e89117289294cf3cd1c294cf96bde563ed3f126891fa1bc4f5a88351c547e946a51f6cf97abd170d)))))
(br 129
(br 130
(k 9 16 0x1dc53cac53a6c89a4ad31213e8a786abcb5053b3d161166894b533e5262958608945c6d3e26c4dbfca99f29333c89b0cce49422d2e6193eb90ff33d3aa71a24f99eaf1864dad4f6fd14e2267b4b85b0e62dc6c7b4f852d772945abd5098da7d1616a274b524b1f7f9ec8ba6216481928af2d63e9f4d8849b43d892cad3ed313e3d9f2af0f93ea2e84a75261367f226988f68b136b5113499258488b98a7586ad2121eda20ee912b44fa24cf3e5161fa92c7d3603bd1cf64499e8b0891ee3e9b5a87b084cfc49686cf3d9257ca2c8f91f7ca6c8d8f64d88945b0d3ab71094953e618c31164c5129f8b92d4c5257f8ad14d8bcb445e5a4e92345d5b3124648cf629f2352c94fe1863dab448cff3da754e2631326252c944ed4398c5d2615e2d4a77f9ecb122698a6ec3948ad4e5292361a29311345a7e9a29cd191c345ba9e7f88b4253f31a3868ced2313e3fc9ba7deb1b7b89327c5b93148e967b0a53e4919ee4a3e5fa9b46e3e1fb1f21a98a4a2fd0fa1a2c8f8912564b4b1a244868d654f8684aafe4b1b67a8c4b89723e9d538814842752594ad55e23eb529ca37f84aad447cff9892547e469d5b93149456c4d2309d988af28e471f2563e495a628ba788b2629d53d1d3e1237aa62892d43f82e8d331458894fa742634f7ba5d860fa9f03ea7d7253a5c44a8c518959ed2e1f50d4aad45794e3490d49492c7c5794f2b3d91f494fd4fa759ecb)
(br 139
(k 9 13 0x15e9324a44e5a1869f22c80a6e360af359f6931218092a5fa6e0e851164d88fc8513698459265f13e4d92707136f912169a964a2fcb17aab4459264d92223e9b22d6a30c2fd9e8b1f29b4e8b17a88b26c44d16618c3235369d96adc1bd3619d266196e20c8b2dc67a0e9326c5ba0e9f30c4d94e3396e83be64215a44a0e9f13e57a4c3e55a1f2af27d128b898c313e57a4c8396e9b09f448a9679f28b5fbf445a122fca757636202a548d3133c80909b6c1d1a19e8d06b83a7c17e0ec34e88d08ba6856afc46c06373108d9b69a1b55b297a8678cf359365454b8391b68a345451f9887f24d1f52ab491a0e529f2678a72469a26dfe9d92892a95231360d69fa5c1ccf24a4e66247c8fc96461a325678234d73b26e0f6d035cee0e41c4dc7e9e8da449d8d648d3649636ff968690917da7c4dd3e6184d98c931f64cd169f125a5a7226e66c3bba942fea66186b3ed3f0723645892a2c808a52464a6ba9939202929ac929ea834fb3c2ab334dd3b9085793a692967292be5faa3)
(br 127
(k 7 10 0x147330cf65c248992b889311522473151d359644d298db0c56853c6e9a1871b9685897e51c6e52f525622733226c39684ed473307b32d9e7cc7c0ea9747cf665cae42146b514e519ec1eccb95b0e52fd089a74f6698ad13a48ccf4aa9ca6a7d9632cb715a3d9f252ac42a54b212fd3619e95276771f23d94aad19e9dafc968f613754b0d4a14b337ca6d4725)
(br 145
(k 8 14 0x11b4f88da5c9f61a144951b6985493aa727d86ad0d13598615a5ac7c2d52a7f4d94e24a511a6634f883a22b13dc83a5a86c855e7b19e5789d6189092b0f27e9f47c2792a9d24224ab18fabd36b707f4d92e3a8a725d9e29c9f0cf5aa5433d4e2149129a96aa53e49467abf354b55eb131892a5a950cf54854d34ad4b4fe26c8d15d494c69157ac6522bc4953a57a9c3f94e4bb0c1ecfe4955eb70915792e53b3cf2cb2021f6f7a688f8c383d644260f01468cf0f729186a54e92906d346b3391599cd74ad1ee29cd180a534d7a868a74ad067b451a1ed3b012a64a0c34ea36849fc9f0d665abc4e96e2753f3313b1833dd3e4a30ca73469b0124b1f0f26883b28e6b8d88d1e596cf86867c1d112bea7a7667c9452cf6107a59ad9f0906b4fb0c1ed5e8f86b67b465aa3)
(k 9 14 0x459262a57e1f6af29cf6fd0912355e24a8b4e962b715e539523f49729ca92a63da76422dca74a87aa9c49522af58b2c459125fa0e41e5a2971f7a90747dfa07146b44bf92a8c589162b4fd5353f14657c1df60fb519fc4b612afa3851ccc7ea6a96d1c5287b9f92d4960e4353526684cb52528d7c496263edee24b132367dbdd33318cb29cb5146fb2427ba268ba3d34929fa2fc92c4cf79f92128f131f6f7a68a32fc92c4cf783ced3e4352514e2c4a3266a38da917d8a32c445c4d6b4d2125a9f7075b84ce4a1f6a31eeeea50bf9989fa3c1c44e5b3f1465f89727e6d13e5faa6264844fc4c45afe664fc7d9fc45afc8d93f4ddf69f7b89717c658b1959f67f2423edee89a7e8f4d26e4967e116a38787d244892957f2961853ac47b84fb2d627d1162fcfb25196162cb959212fca392cb44ed3e5fbf4579260b5a3a559646c5aced4632cb724e9da8ea7a8c4a9ed170d67c443d9090e23da7c4eb3c4293ac38389d1f72747d4648490b0c95846a9c7d8fb3d962be274dec32dc569464ed3a9f09d28d6f1f03eb2d522dd212fd3a2349d51b3e4a47c9dc4c30d3389c4432d3b33e9e4ad8622c67a7667210a32756e28d9e27ccf9dc95faf9)))))
(br 105
(br 127
(k 8 11 0x4b42ae0f2509f9e89b92c444bc56c953efb11b41d0a56b0c3b9461869b0ee1dd86a35487e9dc3d9063f5253ba8c92ab53e0fab12ac4d8a09f556a908f9f682455f61f49192a7d97210ad4d88fab499a14fd558ad15a52bf442c6d3e125a0aaca695a929070d64dc8c8f8d74f96aa49da5a1f74d456221dcad92891295fa9f51c5c838534fb216583ec853388851c447db2e2a444ab8fe26cab99a3c4d93d07d9eccd568511a3489b4289d93b333ba8c27d621f5565187d54b2e4a1335194a1110a627a15133355c4c28c9d5c94b257ebe413e47c6c4bc1d5241c8f93afd558ab1fa92a6c7e8ab26e4a771fa0f69b92a155ad1)
(br 139
(k 7 12 0x13f1544c8ac6c27485559165ad2f4f925223157dab45395a2bd1229caf27e2a27d4a0534fa242bcad4fa944f8ab4295ef989bf442a768f842b444b51f9c836aae224cdfa891164490942ab53e3e55e51c912e494a94f91fa1fa7f9d89f8883fa7d5f157da8c498a92b5361bc10a33d2cdf1f558871f65f236889fc55c7d4611a4898c51d537e85c9dc8551aac909469596d7da4d5f07)
(k 9 14 0xd1212ad21a23e5793ea368c94296aba9e1acb0a7658a714efd2b4af14ecb4f8cb2b52530e1a1ecaf4bc2263e9f13e2bd12fd13ead68c144be1a2acc3548ab92299885112597e88529d0927b3336cac6187d99c8430ca7ad8a4a9a6d2944ec8b34a2666505258fc353f1106357a56494d125e92a144f88568abd4613e8514e4598623e670d0752347d5792f11661ae45593e7d42cf62214a44c444ad8655a144f89f9294e2769f2ada2af7e8a72bc9994e9f12526692d34fd14e3ecf53f4713d4f9093689f5189f99cbd96f9051b465a26a9f34612435f21eb2313f2b828f91ea51c550d1ea27c7aa2d470597855cac45495c365e22b2b55be596156618ab295170d12f86be49d83ec7c7aa3d5661aa44351f55886907339d824509368f63ecf4225569dc36269f88bdc1469fa4c43cbd160a597a4c21e7ec3549474fc9f8a327f2f28d7c3e91529552872361473710b3f6183e8f736cd68f4d22a1266d13f9aa427d5891554899c3489a4b3f1254f54d3e9132156ced3e28e9dc9424caf86cbc1fd213d9475190d0a384cf65f1122a28caf9d890cdc8a92589d1d3e07521e7b092670d97b2df2fb12f2ae4a11f559f64630c99987111560ef2d92847aac87256122668f61c8e1a3ec0bf2f7da4c47a124cd533eaac3888797b0c4d85f2bca0a3d5617d872354897a4c8992b49abc4995ac313f3d9860df1f2bea6ab11e2a4ad4b8348ef2d0bef547d4605f405ea8f1461ed2f1f558a309128cc6484eea99ed5f2368895b0c9293d3f51eab08f9fa5e931463ed0e49854a1c8f61957110a324d625486f55b2c18d059192b29a82cbd264ad2355abdf307)))
(br 101
(br 124
(k 9 14 0x37a4c9f0decf0cf4993efb10d67a268b091bfc848faab0ce3fb0c4c66684b3d365443193d55c251e1543ccc497c2526226c314d97a421e4fd9eb3d170f03ecf55644c5599f2b4789ec4ccf45bdc21a6f5686f5491f5593e09e8730cab2a20fb3d84a7e260ad82882a2ca99da4c44d3d54b0c27b33425524f5431163ca132b53b3c18705256c641495a882b46d9ecc49e9f4f204a8f35f95cf612ab8784ce9a9e8ea4ad9ea92b44366643c86b3e56ab7ba5c9e9098f887978c326e99a2c4bcda20a7156c253e48d0927684a7c89a132f7d8989e4c325efb09e4f99f3312f47e7a48c36c7e1b098384695b251874b24a9ec25fe0c6234ad98a9c3cbeca88f231b0c5061a9ec2450d336193167a2e1e23e30ccf9e8a986ccc6193d7fc4deea3256297099191f15667cadee0ee1f4c72387851cdd0f1472f48df60c6459ecb712e47912ab10a224812155a3e91a4942b50b0924a7daba7e26af)
(k 9 14 0x10f25a3ecda3eaac4ce0ec3051c1ea620e879f56204f3e92249cbc48887d0d333eac622cf15e8d87f25c28d6261ca48d98e0e33c2c59e771461f5626387c8c48d524b9235790930d460cf8dc45f69f0cf538f743d5621e9319e7f94187aac979ee879fea74e887cf429e270548c18e1e7bb3c9e8839ce367bbfd6a20a9710991abc4cd2e57c4cff4f90f039926b193a664bcb1878388ea9789c4444d5e1dc8f25cc310958b3e1f230cf3f89e9b4cf878ab33deeff54cac4cd415591343d4e1feab0ff55bec829fe87a4aa74e94641cff43cf71ee495fe4961f5d11b3dccf88a465947ba365d7fcf56a061a5cfaab1f687a4c99a1e7d89188b3c30e0e28caf7d83eaac3fb0e1f230679cd023dc953183ba8295558c333c61c6d3651bfd5216e97bed0f0f62b58624c3e93a56b0e1f050a382a1e4452f7db3d1648c46d8699a5c92986a324a91abc19e8b46c7e8faaf88bec51d33a68af91c4c9189d1f692c6d46ff4fc845352e2668db3df62672d2be0e21c47aacc30b54a952cf7b89333cc3055d4d4e063a99eccf5a986f715e518a35a9870715e21e8b09f56a8e622b43dad4c34bc4e0a12f99a5c3f90ea30a0c25464255e63087518cf998af15f41849e499a3624f2f27d462447757bec27d4608fa02b529eae1ee968111a40a7d5f130794b8fe30d1e1868f1867f9583f91ea9319332dc8489525d6acf3bc3e470d))
(br 125
(br 81
(k 9 14 0xd11dc3fcec2830946e1a68bd40ee573dda2af236455ee3de7613b868514066aa50d62034d7bb455e2370d2127bb45ea9f14d42bfc4bcf746c49a353e1b49f0c31ee9f48cf4ad13b27e6e2965efd908af14d9d93b97bdc11689a7cbfa3a5e53523a7c6e1b1128e94849cbc6928e9f7e84f2e491868499a252cdb297a91b44497a3688c3424e5ea0bf446e2214b36d34fd9491b9abd6b62bca5a4c5594b498f568ca48dd1c3d4af9487ea4b4b49ddc4f9252c535939412c61e1fa92a4c19deac3a591108b94a6af58dd6d4a0f5a6c9c8889f579eb1b9187ad2c4f9357ac6e0e1755be374d1273498649d1b4fbf4534fd93a4c4f86b1163f5527f349252fc4ea7c56c3d273b11653e371124e3c9161fd378dbd4559264685588949d05a224ca5a367f16f9d91b52e6e2766a6b4fabe2b171134ce4a21b4793a1e24e45e7213a9397c3449e9b1504eafd4b25a4887125358fe9f1254f97e97a4c15a935f8ad1ecfe51cad4fc9c7f93f330fe21a8b2749cd74ad49c3e762127f25e84a7c4f612ff2662b5169a9099ec3e224dd2712641d274fcec2b64f23089d353a568ea1ee772f282574ad929258ac5d5ef9)
(k 9 13 0x2ae4e4ce4af904fbfd175582e50b177e88bb0c771278b92743df2935bd2449845aadfa48c4fc4c4fa1e1fd330fb0f7ca4d5a13649c3c454cf8ba2d6f3b091c5d0f5b91b22a26cc38d89f7ec5d0a1367f3dc2dd9e8b9d855936d12370d16e46c8b8a88b94c5dea09b2ae7a3de1a950ab16290d34cf1867f8d93d43430cfb357ba7c5387f2430f5b9564bd151ed3e27a7aa9c1f50a9f67a2e22b5073559261ef074949d1ea09f55c8ccf8d8cf4cc499870f1564f986f71865589b0d28b67c6e233d42819e7e93061cfd1b3f89b22a7ab0c93338f52949d926cf45c5c45a1e1ea8525e8b10e6795649986679f85fc543f9164da944bd164db3e37117e89f4449189dccdf29b11b2a2f7439297ab0c88a5e8aa0e1fc86a7b0f7ca4d5aa9117688f745c14a5d909eecf4587b90f41df2ab1f20fa9f22c54d0e22cf398f91fb17116ab8987c9a290adc7b22f1b29c5bb3c5b9154f50a10a9f5aaae4633c434909f53e7b09f8a8d13e67a3e51a86adc13e67c852f8891313b5659f2f8bbf506242fd0978bf3dcfd1654c442de4e4ed2b49cfe13a9ec1cb70ea4f5159dab64241c45adc4f676ad87be4468914860e20f254549d21e17d15a5c356e1f252a2b215686794aa6cbc226824f96c4485333ca59796e8b7ec5d26af))
(br 97
(br 136
(k 8 12 0xa32562ae66973dc10ab1296563fc99c4c89bdd563fd230f77f97f1351be48d889c6c42aadee24d3346cab25644d56854b88b97f3344c89bdc1ef3344d121eb3344d0aab21a2b70d89c6d469f0f999847ad4a52b656435ee27e5f10a8f0f922e55a25464ba7c435464895abf89a2c1fc7ca147d4d8429469b146ab7f94d10e8b2adee0678792e9b051c950a21ce2ab838f721e9b21e7baae4610e3e8a342aac5697e8b8987f17e21e269722c26cfe22d5a2fce30f95836ab45f9c50d087368fa21ce24d47bd350af5038a5d0e45c4e36a9)
(k 9 14 0x52e2ea321af707f28c9b3461e22a928977e8939ee9f51c4c8a92b7ec3df21258ac3c8aa26fd8b8a6a371504bc6e4295bf44d8d1136a9879172ac55936a98d93346d47257f90720e87c947bc544d89b8d89b46c28e4aab1075593617c92a6e36a990828ab44daa5a2ff24a7ba1e24292aad231254e92f2b8381573d7ba749724a54c55a7e7aa389be6ae85097958f90977c91654cae1e1057ea5c20a9f7c8528bf7cd2e2ea3056d361e49487bf4ea224869faad2fe2e2dcad21ea382a2e26931461470d038a94ad22546d182849a5ca302787b2aceea36895225cab8698d956a34fc8e0e4fc80a264d60e9f15a5190746d3ed11a20a55195ad10e256a7e37057b85b95a8b2a44d95651d4f1565fd6e360bf979fa83ccc14aad2253e5fd2e26a38b91b3dc9714b3b8ab4291b8ba8c4b9ee0bf42a7c970fe9b8d91b26ca5a3648d371751aa5ff2d21e3dc294895196a9f0da1fc715181b4e22ea8d12d18d84d50d99a5c4ce1a46d3368a8c4b8a3688a327a852b5530f14628c854fd522a48791b4fa8da2f79191b1fa839298d91b95aa4234858d9fa214fd54b45fe4b50721ead14987916fd097a2e1e2c5058dad44bc52bf44d957079993726e52d372bdbca4a6ea1ccc989fe8a9fca717f5b8da8e2ef5))
(br 137
(br 81
(k 9 14 0x2548b1fa3f52d99a4a9f0af5ac8c2d5254a8b54953eff25e928ad11257a3eb514a5fc960a14ea912252a4a5aa7c5054d2ca2e230d08f2fd1622ca541d3e15b5b1174d86852ab4889fa22e9a8909f55c1e5a1261653e8913ead13e09f36d3526bf282ab9389f1fa27d7e0e29f56a94829334e61a12da6a7dfa892762ac7f9524f9ae5b07a5c5c3dc9d4f8ad2fc5f95a672742b53eaf9284e9acad13b0d49c8685fa4dfa92892dbc679d89cbf5258fd2ca5abe2e2bc579ed4e45c9ca7c4f8ad579ac5797e4f9eca9a1a4953a0da9313e8556aae1227d0f2fc1ee87cee7a24b314255a8514b4f93b8785943c7e86992d2d095fa4c449339e909568f75fc4449d4b4697e11724e4efd44884d1c9da7d2f45d5aaf45be42acab9ee7b8f8ab056a14c67b5789d4248fcb43d8d6af3dd3e08731916690af459ec2fcab21e87348bf498ab23e339ed5f530831c54a4a912434fd48a7e0a27c929fa1eebf9d9a42249d5f88b4249d4fa4c4250e4f84386bafcf4fd5356e850f2529122ac7b4e90942abdf24ed0d20e7e835a7e9b2d49c7c8935f844aac449f29357816e5a7124a4165a6915e6b4fd2e2ed1)
(k 8 13 0x3443e55a0ad34672f9339270f1077cbdc45cd133895bfc86c45eeb513f345fe3f48510a8f24e1e41d117baa42256e568a517e44cfdfa24e0a13f43d26ad10a49bf5f2056c267e44ad6228b10a1fe7ca160e1fe82a7c4e51b8f926d1022e623e95384cf50a2a70f49be55a0b92153eff02793e9cccd0a3463ef97e89689fcae7a9543458aa4424da22cfa47e1a3fd1f7ebe41ed6a458ad84896c250a47c7ba14fa9f88a5c2fe1a7ca3622e8913af93456e12d82b4490c5c928429f67af98390d13e54d5c4f5253ec844fa1ab58888f912d144456d1247e7f1709393a1e22d0a345178fbe5faaf))
(br 141
(k 9 14 0x1052571108925e56ff1163dd6a2152e20b07222f757807d4f88968c1d5f0514e7a9ef1139d4c15ed182895a5467aa4254d1a9c161e27ed10e6255412c52f2b7f833d5223d6a6722c22d9eaf8bd0c54c9eaa411eb522e1af788a2e0854e93d5aa54d10e21f4b142895cf51ea91524e92e14c299cd0a9f7fccc3489527d0a1a24f9cc4fbdd6a1364fd0e4fa147ba3d52214a94344f5ead110a9f9a29f4b91709b429171ee7d47aa43d91ed10f73d90a9f57c8c87a0e27b0f41c8b5590f41d9e4c4f521292a0b074f9112d41ff315a91153aa49d9553f56a3fe4a9f0af82a228b908cf3d4af0f531c3c4951e2955e9f0695a8692d53e5347aa1ea515ecf45c145f8cf3185c9eab54f8a533d1711868a9c1c678af19ef743cc643c42b3c31abea62bc853d4accb496a2a4b602f74fc8c2de5e2a72d2acd20af3d6a645bdcf63d4479a43d5124a90d4895af74fc15a24053124a8515b5290d6783fa95a2af44497a4615311a69519a8a6cbc2f9a28d98bd44289527e5a2160213f3b29e16d3e91cb64a2d4a7123a494d98a7deaff08f808ce344a93f8a908d68953252e45656191a54246c223d23aca835b969011fa5662a7f1524f834a7c8d68cb50a0c74124a969a43588a94c52c8cfe9f5789f08d6893f5b1a27e91b017ac1e2ea3)
(k 8 12 0x4ea7c0f97f8d14fcce0e9729a3465a3456a1a27b21642af0f56892a29a9ea0e8523d521f239ab49e9f23987c96ceeb74e91f3d47ca145493d7cc446893d47ca77cab52e1628513ab72b68f57c3c87a124f4f58887ac3c23d527c840552634fccc1d65a1528f2766b090f50fb3547ad60ef7202839f241e1a25b0d3e4ff1530f9284e92556be426296a82792828f83c361227c849077baa483c356a33c57835abe834b1438fa66ff11149488a3eb70f8b89d1a455e1b1f3d4504694799e3d4694fcb44b512af15a23c891c4ada18f59c86992c3da2a3)))))))))
(br 122
(br 129
(br 103
(k 9 13 0xb322d2ab52fc57b345987bacd6a4ac9491a48d06fb1f67b57c1c25638a943d87b9aa9d264151d0f73514a5ad0c2554e50d6a7145b04182a72ce961667fc953514f296697efd27629c953d91723a94a4df612966a648292966a9c8b880ad63a476529545adc25b438f8a72564e7f87ec7e5249d0f24a53d354cdfa15e87174591723b3914a6888b4b52b251354a4da4d59a4d43dd0e3a7127298895968b525652b723e8ea5243d174593913598903252d88bc1c5a92d58c94d68d0419494488d35cb62e47e5222c5ab4441a02539b63afda58928712354a3c8b768c8c49563291fa358fd4f88126696aa3311ad1a58c5c116b346892932b322d4a3dd6a2dca52d5a229f392532512e25ecf434ac7676a304a858d356b27828a3426522ccaf27c3eac44b5462d60a4b563271625a89ca5aa357a3457ade462bcb114658a1422ca751a345893340543519eeb51820daa72d4a3318b594a563acb)
(br 123
(k 7 10 0x28c47d09569829312755e568f9358da7c8db0c5192b3ec5fced823eca32564c52b9db047d92ba3a771b4f81ee7ec129ecb262a7c6d871d07b6993b5191f2bc66a7d822ccfb0f71f2bc7da7e0e49d350a3a4a6eaf8dc8c15b393063e34ca304b9ada6c1152cb8e846a8c28e52296a7cc63a2ccc332ca396aa4598b551d0e36ff)
(br 128
(k 9 13 0x3f45fcec5ad8228dfa51e3665851afe769f13151e36c30a9214b5588994ed7e27eb33048da77574aadc4d8cd4d44ed3f1d18653853a8d5e4fd35821874b0b1335829b16a5796226d9a7b0b533536b71529d91f4da8e4a15e7b0fe1ad473b16a2bc7fa694b9687d42533252b566a6e0e14eb30ae358b53354e9f2bc6996e7f8d846aa4af0b73f96a8710f6193ea30a93f8b711a635793eb165c8c8796a48c23696b30c3a58c3a8a95464945191228d671d0a346d34988a7a689b07f4692ab392b356e3349299a22c99a6e9a6514647516294951f4cd4da9d821fc535522d51a6694b519ac2bcc73e8a34693166a6e0e2648d30c54a4c30cf230d82a30931527f27d6613ec151cec578ce5b93521f3b21e5fd2d468b19a1fd7e52c46a52cd27ebfb89534ec83d2d0e9b7e85fa2c5aa6c27cd6a315e5f9862d45797efd1fd361ac8e9fd46650b55b91d6099a52ccd7e93751a9e3717)
(k 9 14 0x1526995a7e8bf1a6955b9471d20e28cad1b42bdf7073986686b3ed46af44c5c22e95598ff4d96d45c5a8fd60bfd46136951fe8ba8d6e3fc3f5371715a26c8da8d33296685bd0c94c6e0a16e95296a316ebf182569121ec9f92c144a5fa83833512fd297074dc5d271f13e28d8628c4fb2e4623aa37f8a33f62e15a34c43a6d823d8cd52d4626d6f2326266bfc5069623b4b7ec5c4da364c498d4c4dcfc4fec298d2c609465289b56d464b058f86d49c36b4ccd15e48e3e545fea310528ccd4d851b0d17a8a4e30da6ad11a2d60a2ccb506d8eb4d2a3fd1f5181ed2b251fe8fc6d9ab71517fb2c19a51a262e152791aca5a8c59b35fefd94a9c5256607f96c5e0e21253a5cc7568c31f63dc9c86a5a1f4958eaa5821f6a0c350508948cb51d5b896c8c5ac14608b75a95f1d65891917a1ab43ec9b4f89b8bc1c27cc348d173187fcb44a8fb1d5484fc8cff20ea1c5d36c118221c9f91b2e662cc31d2aad46c9692d8bc1c4b51d5492d5b92d4d4ff4748496b0545d36c120a28e2e2de468d85bc8cff16e3e95b053d90514160bfc5a8a552d471713f27f4bb0a83234dc963e1fcaf20e46c8babe9a2d45aa343fcf61fd66cd92a8c5a88d254b5a18838a359a3440b364a2a4cd13644ad69ab716a25b233f829cb5a6c8d5e48dfecb126204598f67f4d933424a74b9170fec36391724a65d7d1f286ff51ab652b1))))
(br 125
(br 103
(k 7 11 0x10d2c465ad41fcfd60897bf5435a888a3a86b04a19fab599a2c4452f458c186850ce6ab09531831a556a8b04aadd82938b9a30f11155982545435abdc252b54fc2ec3ca8bf65e5452911b1526a97bf50245c419272f48e1a26af725f3f3f53e24694a6a97c1c97adc97bf5a2af)
(br 123
(k 7 11 0x1314ac60b1c5496a236a934cda2d4a334cf62b4a34489da8c2c54669cbc61c6d4a0519b69a9327aa918697851a4e76d360c34699460e35d051cbea299c1c4f8ad499873f548558a323d3f3326a27d3f5489da7da72f051916a59ac6e1a2764ecc39bc74559872963c44147354f827d46b52bda22224f60e9f28c4f60e88aac27b119fb0d5323)
(k 9 15 0x1331873f54c449f95e0b73f5134b51c5c30e2e2acaf27e7a26cb716ec1286c734d2a11b5b9fa91b44889fec715a23b433889ba871d4d8ad2bd1a293414a5377e88d09e3395eb72769bbf4d7175182556e7eb452b0c35498f1104f9873f54c8c4f8ad618b768883a558eff0bf319362550652cbf619370b78ecec6093e42c9ca786892a85a1a6f1b23aa08c121e7629b37495874b51c5cfe3f4953449e847aa487a5657110958781cc7f22d5abf11d87a55822fd5e4dd3b0af42c9c60a1a234b744d2d471749c542467b5a9826993d22291c549eb0497a6a88b4d3e2364f6233f13d88a3ac12529ec8c91861c8c56bfe7f155492f4fc97a7f1b13f3065f331561164fb065e1e48b2bcd316a4ab067b1d24e46cfe5793349d4723868a319b1112a6693351bfd8e46d3f48c7ea4e8da96b52bc7eb1c448daa30a961861c6c61d2d0e48c934a84dcdc46a8261d2d47158ba9c0fe9b6088d9fc49abc51cd53e1829b49d0f08f9fa366688dc744a8952e861936812555b15609fc5b88d8a8b74fabc449272b414f1b4483f936ad60a062aa38b8c116a49d82731968899a4452324f17609fc88a4616f238aabc9188dc8e2a1dc9f99a8e1a49d3f1973321a8ec6c8688f9f87f252a38d97c8691b2bca346c542bc8ba8d1a21491abc7f28e7a27e939358da67614461b070fe57845d1f1b51a949983ac467a2468bd261a4ad3b45e3ac15491d45423ca35288d2b62b250a6c5461947258b8a1c5ca330e3ac1046c962e534ad94c1c15b3f948c32a4545868d8a8438a97fa8cab99c458eb1)))
(br 123
(k 9 14 0x1329f1162a50e152b54d53f0d2464b5352a4388ff054fb4407d3353f079a8b525a9e9f511548a9c14244b5a99470d0a31128b27ce226495ccca34a84fb354f3510a4c9161235ad25014784f5ff3320f5348cfa435534ad2aa98daac414ff608cf20a95838a320e67d2ca188496a9583cac8885a9fc88a0e8d8784ac2483a22b5222a7669ec54aae4613288a0b271a33516a29e6a26552ab19a1a3431a33587c8c2d47d608d142885468d1a19314f495182a711653d244f532d154bfe36b30a921aa321aad063c050d35b063a26a9f1354caa414338a255a529528b14a54aae222ac46acc51b4428e9a4c8ea4fcff10f2fa590755aa64641529234d10b328da3430857fa522629ebfd296887f4461aa91160fe5fa8da21fc8b116bf548294c2712253e18243d0a5f598b7a1ea92cc60a7d4f358db0c33d562c4a7608635a861c3c4695625c8b235871110f475ff2b5490f1356188d252a97fc6c0958ead59e2a4559531d11aa0c3dff2b5991d1222ac8799eb34a8af468912548d58cd41828f4bd26559330a25254d3ead59f27276536662d50f5592f4cd8646c25e5e47cce22a986b2c4be7e4be564eccb808c108ba6cbc2b65ec32ac2958256cee1a1572747c568915398f2f12f1570d56cec498cb47d5618ea72b65e212c114e56cbd3f2b8283066622ea63044a516ad9fc7415ac797c55fe27cb31a259a8c4ad5b2f10122a336132b4f853986519ad52212cd59b045496655c1e460c313eab86828ab4a514a83aad8e30c3eaac8b32d53330ab266ad8688b6388b1169354cee22d3)
(br 127
(k 9 16 0x163291439197e52543a5c54a6846ced6e4cea2095bb9fe870106796317344a9878b72a5461faa712e54ac45186b474b53342263aa3808cd5388eaa563170d623b054494e2a4fd9eb4636ab060c54535830129c5b946cf8785392524b2d58b1c53822e227b67c3e561a2a492b3d13d4aa245ba7a2dd9a116b70da9eaa4a335851c145a9a33d3fc044f4c1548c116e910e6a908d549fc9da52a3928879cca311da1aa27f8bac46088d519524753d1468d27ecd5b8235523ecf5faa78dacc978a1c5d464f41faa1d2537a5a8cfe2662fe362871b28733235471706b54b444bd8251b1e021fad1166c125626e9616d4b1333d8d8d6a90fd97a0ac71334a481a5a3663a8d4e136c113652d1b46a8c4bacc29e366090a4b48d51aa44b885548568f72b46b1d62c31254ec538793fc8e1e15251c044693d4aa9c9da7a96a52b18d8fd27aa90c32ccfeb10952a54e2cd9f0f95b2c2dcfd6884b6464f4a39d9fd3f25e998ad186a3a5b1cd18a86b05487f4ac9436a667eb30d64cd560859ec6d6623446cfe955bb442560e28d3360b1e02d3)
(br 131
(k 9 14 0x82887a97235798e3451751aaca5855a46b545d2ab32463456e17d111a30555b4c31d056982958ec3266cb054a34fd2b656d394a4c5998e2a49eaccd325ec3958af08d3f95627c4b6965f9fd471b146c38bc540c396b463631c55b44c36983356a7f0c15195e2acc35486b24a849fd67351a625caf15ed3266214d6a3a6855a5caf20a4ab4cb8ace59cd6a396b46460fe57d2d3317e63b0c27d4613ecd3f45fb0cca234fd8ac6e2f0109b5493e2bc80a3ca927e2e25451a7c578a951c5c87a3627e6627e4e25c2050f3e96aaf4d899a3c9529ab521e19c6317d0f579f553235588491f8ba5463c94244a39284552a2fe4a809fe2f1b0a34fa1e4250f49c52d2c8b8a992c6cff235988da8c2669b2352e26b1b12f43d373351c34b312b48e1e43d46a908ba3656c76188d9fc4fa8c91c3c246859686f30d1a1530f1524f9fc91abcfb350a9878fe27d5f2b18648d6a21c9f1fd1199c3596b10d13382de971727c96b4546344b126a3364e9f57826d9b0f0799d9094da8c24a80a3536af0b53d88299b2557cad6624a84a66a32bc5a92357cac48d464d48d1325a91b2b57acc57899254a35ac3596cf)
(k 9 15 0x9196f0d2022256ed10a95894d11a58d0c4694f3180c5c8091712e952a56216e9ad4c99c5d4e2d4a715ab133c23689808cd5386326d6267c5c6789ea9e370d08f28d62a911b4485bad54e2dd9ed191aac335265891f24c3da9c53ac5562871f286b182856ac62e0cd3dc459e1352a5622dd4eab20a58a033b45e3613295404b721219ca392ac424a9b24a7b212b78f843ad45bc5e2a46c87182929ec4291a4aade027f10e55935234f61833d0f68d23e4487b4a91acd5ba9c494a74256e125468d13c88d84a6d46cf91acc305662571148d5228cc122295a46a9538c710a1f582a91828b9a226d8e4ac608c13ea6d52a7998d118f112861597ed25371707f568b1478a797854ac4ae95253cbe232b13626ca5acc4daa4fe3041e536a953c8e2a182137157e9430a746cc6371709b29d521827f598a368c8e02c31562b4b1498a714f15918ab0c6b52c59e4bc61c54b147458c8d524048ea0ac32021f5633b1868a8a38084a9623ca035f2dd4f2308d91846a8e6a95b3d66187050c14a8f3234cc53646254b5608c199ac45354e5054d3fc549d83ed344a98c4a91a7991b3e1acb))))))
(br 126
(br 128
(br 121
(k 9 15 0x1412434d03b8f67d868c3908c31eda2754948b91f45eb645d822ac55a1cbf9fcd49da3e5791f8b869548b724ccb45c54978af8985195f0d0c18bcd52514689889abd168b9531534854a1d253e90d2cc57c9427e8aa749743cd5728d0af978af11ab32a868adcaf2ac8a8bf3459ea9348b319ea93e88ac5d030cf92b44aca9a1a34d978a30d66798efb12f51b46cb2112e2acd631d7e4548f9ec579172f51cd5728512e6592f27a8d57826cf61fd87214bcba4bc3e868a5d7285266cb1863d99f033586526cd10b38d8b34bc7ccb23e26e7e29c9767c0d0e15e8b8af45a06598cf1eda359166b951ad48ba1a28c1472f057a24cf45d964285167255c892c0c26e4ab346844abd1719e1122b8ff3f33d5e8b40cc709b3d92946886a2682b35ab345389bc85f628c53a2ca9929374cc498c71dd574708990a4b17bb89fabc2be3e4fd170d093cd64ab324ec724a46d1fa7c0cf6224651524587f5986551d2ccd09dd252d86c4d1a0f6af0b5112af908691dc9319e53912af86a2c1dcbf26eae8a94d32aa43d94f34b1e5e434909474be1b2d0fea787f5fc0d86a5)
(br 139
(k 9 14 0x5296a2d517130a5a0bec28e6ad321a448fb34e6a3ec8d8a91321e45946fb52a4c456364d468912485361a2449a4a55197f157d9334d5a6850429026893ea3282b311ad38d88324c2ae86499a721126bf0cf2ace6698b9a148149b344296a56e6a2ae2a235821268b31c9f52a8df649c4fd3f2189abca594b519335582ae0f4b69c7c8a907455465993f09f99a8c83956af8987f0d66789f225268b1068991333526af16a56e6a52d0f2bc9f529256089d294329364495e8d2971d27e2aa37d89aa24b33045b8a35c95f1569cec41d3a224cf8e88399f5327c6796617ecf54c750a26cbf0ce51a2422e661166554c74117334eeda1126199d4e27d4d32c854a41ccf19e83a7cc31463b887334a344a0e2da87234c34dca459842a2d9e4fc8b89853a2c9b668c1089344659db3d471d5a84f90e23aa92949d5f89327c5291a9b66cfc519a229d37430d6498b33f841a8d9e335214fcec52d462757e2ce8d2d47d335661073590f52d4f5187f1ad7ea952d064a41c3294f44941a189b34e0e8715e2bd0a4ea0ebf0855f8fb22d12112a541e821829d2d54e14fa6a944f986c111a2e69f52a3acf2770732a8e6b03)
(k 8 14 0x43c29483ad5671b0a546d52fb066c951a20e5f89328c8b32d9415d167da254a19a770b325d0e518a366a2451c1d6b031325585aaae7e30c1dc51a253e5fcce4224c51cec8faac15ea39d93f55ad5a213ea32fc6989d13e93a2c13a654fa8cd39d89da7ccf13f2765867cdd2f4ed5f2105aa2c5aa8cd39d93b2d55ed131df62946534451889a2d5e890d12be8957cec9f84ce9ea5a38b52144588519547474c8599ac8b3ec449ec35b2ebe28c650cdaaa249b0529ac8966d3e769f13a102cd928b32250a19b3f5aadc89a4e5f94da7b0c2a454bec22e9ea5286a7ad64216a89017e8e8b5a9940f73b5ab454614a770a32bca74694a5a994a794e5a9f6896684fe367da148d9f6a55fb3e071d)))
(br 103
(k 9 16 0x2bd3eb90532fd162141cd7e7d5493f254348e88fc156ad109dc5e4a2bd118688d2d492a141a56b05475a2a3044ad67a1235368a1a54d1713d57ca51d928a31a2929158ba143452587abe0e1a25ccf42a25c67b5312266a7e5cd951d42c95feb316692a1a495fe46c518a927c46ace3725152123534ed66b5092a8df33383b2c29e3629df211aaf15ef95c8a312e166852d5471b688af49c11b3b598af2fcb97cc54548b52769aa346697365598b909151c7d2d1473b68c6e4a4ec4c9a25acfca327e26ccbb1a76af0b59d9461dc3ea4a9b24b3b5784944dc56773f12f3345cbc294a312d4ba7ea79659ba2cd22e443946b509757b34f60fa5ccf51a25c57cfc5652e524b92d853a5d5e8b97c6e1af31358d93513b0520ab53d8829f4b5658a5a5a90a1490a3ab51465ac15a24d51725a7cb460e038d951665a9ca319a20a66acc3cc7b599f44f96a4153ab9a59967709d8289f668d62dcf34399627e9dda44ec842760a27d9a51d469e46ccb20a3e565a5cfca5997330932cc83b2ceec26529641a52274a37cc1c82952518596768ea8d1a2a4a728d6a14ea34eb44429054e89313e831223eacc8ba528ea2c8ba528e9ae963448eaca94a2c5290a3eace36bf92935236a511266a42b50cb0cb99889346776534921494b5334f646bce1b0304fc6e420cb3e9e68eaa43ea771717f039289fa6689454888af97c6c5293a2750a335264745a91b42c848dcd41266526a5366d451557c5c446668d95e9f26a4862209da7c842254ecd13abf8ec0d7243d3b21e931262649366abc5792f5a81728b9aa644d53d45ad432a959b11066a5e8b99a364fc22e372f57bce1a10a9d9268188324d154bd5f170af17f034e9035ac75a2fb)
(br 138
(br 104
(k 8 11 0x97236a312ed31053f8eaaf20a484a8c4e3a931563ed3622d1b5185255189aac8eacc8da8e3e46c90a2efb156538898ec4d5eb508ec4d5621cab27d17518ff45da611d699f69f11f899138eaac20c4dd3b4fa8df669c5d5e28c9dae49d89fd46271d0a37dc5d269d1862cc97b4cc38389f0b91a4c327e92938985cb0c348af4889d10557a4d73137c84facc95b0c2bc43ae53a51b4c246822247f4f82f9fd862bd26fb8b84fa36b30b94eb0c44d5a25c9d5cb4dfe85)
(br 92
(k 8 14 0x28c25ca3799fed311b51a7c07ca15ff498993379a2c7988b6388291a8ececff0a4a431f3d89746bcd66b513e6389f31e2225693b1de6fb1f22cc869f6a314642b4e760c74fbee2234e3e2565aaac8d27d5f170ff45d2b59827cf951bfd9618e7cbfda61972b3fd862769f13f1114628d3f177d9fc57cff45d66698b379859bcc618d379cac4fe42fb88846c5c3d8459ed5a1171346bcd5ea71e68b8a31e67dabd161a6a36391730d662cc6b08b31de6116f37cc4d1a1f645e0e31c9f95db42fdf3250a38b9e70d5282155ef30fb57a7c4162645df64bc51abde68b56a4c3ce3e21ea31057f8c38b8b716e3d90ea39da142fe2645df679a4ccb459254cc8bc6c41626c30af24e2efb20a7fb2d3e9d)
(k 9 16 0x8ba927ca443cc93578af24d668d0a948ad48b89345d3b282799ff4959879d258e2cca33fcf31f64ade693548a4bcdf2a5057d05e67f9053fd3e24566156116f3579a4659fe79845a7626917ca246598614657a4c6595ea70ca44a948f9262bcbf2c9129d8982247f7da8cd326628cbf7d8d328e76931a71f2360ab9a87f24e76a37dabe2e4bc2dd1f24d4622e8908b89a4d5e548591c428d5e89539a45387f24d664bd13113499c55e9111626e4232c9b4389b47caf5189728ccb146af5391f22eaf44ad432d161544f54e25f69197414d9a48f93b46d1757997592c8af44a744d8d328e3e2425f9fca75792615f4f4ac97a6ce218e24d174d11f9a8fb9da674944a95e70d03ab1c22cfb44c8447de689be4639137c8ff3cd1b491418992f79c3431c3ccfb9dc8492be6cb6d2a8a4a5ef3276a48d38fc5c1365792e5199632d4f1f79865a9e26f912f3e47b7991723e1ec7da2c8fa7af95393a136f931c8b3abcd5e117211e6b30af14993a5e99a2e26f945c4bde68bc352621af323ef965906b20af45c8424e2679be428caf1b5e608953e56f31131345869bfcf31f34f24c458f98ba256634cc3256f31a679a26a71a63fe2679a258e3fc9da0a7fc4d3f4922e45cf35791345c3696645bcd270d52832d4e2bc9989f9fa2ca34992b31c28d57213e5131325624cab9093b8bbee3aad)))
(br 83
(k 9 17 0x11725668a2e2adf3132930f1124f9f2182b50612251644cd33ed3ea55689f95a27c8b52897a2c9f5ac4e1b1122279843d5b137cb2c68845ad51244c5b95a45d12cd9f8b930c22d9aad3cd4a3342aa87dad1665c4d257c90d49583030c740d4a8290f1e6af166cb1e6335fe2948b9fec14d8a51497fb055b0392ca4435e628c8b0ca22ceaf91170589a1e2272f2362cc92916f98992b256599171b86bcd5e0f989c142be2615f2b86bcc878b38dbfd960cb2cd6aff256f31829f83ab055a3cc9f44bec2a48da662caad2267e8b3aa0a4fc9f27e3fe36b3166a95ac4e233d16e1a2ab13e5998e0b5448cb24cab56d253909f2ad6b3d86c4427d2f639a3050f665956f989905049ab4d18290520b2b32df34781860a8c519a66b2ac24e7e304b70b759a34a32d8c13e537038b828cab63c4ccb1a24f5671b1295989bc95822ab21495f3037f844c3486aa4519a6242b54d45456b054bb443da9454a064f61ac11122d4f60a32bc978dcf51ab31054b94613b2113b058189e95a4ec949a8634ae7a7529465a570557be5e71f)
(br 143
(br 68
(k 8 15 0x1053d936f32cc579a620aff15ef359ae44f9351a627d2f0559b2c25d05909212ba9aa43555c8d313541572b39e91186a6414a5195677798ff476064448da064d9a655bfd3e19679a8c65ab465946b71134b8a551aadf33314b6382da94af1f2a4a1a8295b11dad9f3332b67cd2eaaa314a4cc9d7c95e2958eab898409f2a3156af7982dacc8385b7ca8c9b8190d48497c445993ea513b5199b35095957494f8b35cc15a717156147173ce1a32c60a8c9b8188eaad8e2344762687aac40d1b90890c6e7aff11b66913414a32433b3d9133351af31032bcd65195643c5d66b50ea03e5729d51bce6a3cc819e6f90d37f8b979d9428de7354282bc3dacc89adec22bcb71263d93eb3a4a442dda64f5664f546b9828236ff3cd2eb32064f52f415e69b0a9c6e0a79857a7f6547626ab22e798adbcd728ea8d6ad1)
(k 9 14 0x20a8ec0c63966b90a579c349a8609f4799c54a27d0713e4b946f9032a8cee28d3ea55c9130a4a961af32071d12e334def956ccc334c181840e724fa94c15190308d2dc4d5e3053927da615ef9083a56c7529673920695a7d721f2754d431caf899a6a586c5c0cac78b857accc727e0a17e55abdf21830523a7cadc9c8394f8a53e47ca453717818c118f076982ad4654a944f446b34bf57acc2fd464f4bf57be5e630456a8cd365c949aa0a24b4b4ac56c15a64745fbe42e4ad9f896ae4ad7cc160611b1d0af92be415f3d7c8af56c16262cc3a87cacd0a82a5c2b5f2a317256b4de6d10b52bcbf81879abcab7c8f332d5232cd34f8a316e60b4c183333b92559535564b24bc408ee7b3ebcc518af28de6f98689fd6451892c1cc169c5c658ff414f61b4818ec0c4953665aa48291d41d465591724ac16991d415969f20a28cf307d3d9370392be55a12e52bcc3b90545c5fa0af39fa0f0322e41d46415969f10d8b93352e4a13f2545e0645d3d4d52579be5721a6ff07b86bcc44da655a2e2ac9712e44d567b79cfc2ada707125559258185ca8cbf146ab79be5a29d))
(k 8 16 0x10f41d4a82ab4414cd2fe063ec2fd4a3e91d56c0ccb8784d95a5fc0e2e1035798e7d2960f25040e0f495687d9867d0fa65aa415e52c14bf3ec0e4a3ec32c93116c32ae5613eb9909a31316e958ad3462630c5fb064b0324a24aa912596b46360fea34f40b734cee7f2125a50606bf24b2f86bcc2272d958b72acb50a32ac9d8ee8b89a0ead4941a661cb53b45ae6421e66997e618d330d7285688ad2e40c1aaab4d145c4c0ad45afd832581bfc2aa8ea24c18983aa7696a07558389da068911695a9481c1d721065f9a655c1da21464d5a677089a2d4b2d052a8cd389cee1b170c340cf35c8ad344b9838a334d0f3ce1a23aad0ff45ae47515aab21aa58982ada7073ccaba921fe2e4ad4fa8cab9dc4c799fe4f94b2e4ad26d8626d6e15a9f3fd470392be6669d))))))
(br 102
(br 105
(k 9 15 0x4450945c4c52556c0c8992a8b890907494fead8182ddf3130b94f4ad89a4aff0b72ad2f156694a9354b5f30723a978b77da0e2dc83ab4c18b81a52a2b4c13bcb47c8b997cede70d99a745b88b1f28f5584c9f43eab53e5790d2bc6096ef945c6094a7cc45f630444adc49892cfd6ead81a9c838858994927c8390945e26b31138287f25705a4c0d5a41c3ed6e26afb8893d7983dc1455cd425d0b3d83be48983ec153507fc250b3d83acd721213d90356a7c4f86f246959fe0e818a31f428e92ad7face4a27679994889d4888f349879a4d0241d171364b9253fbccee49456912a54fcce1ab1097c155a09b2ae2f0716e558a32ae2eff4a82ad5a44c5cff4f94948444c5c495564ac92ac62f0709da8d7212eab5691b44bfd6615b1d09356c1426e2f0746c2c536f32360b183c5d233cd37258182d9054ed8248c9d225469f20a9dadc2549d2be9756aac6096f031232c557070a3306aa2ccaf28c2553aab0de9b83c5c4b94a2b5822b43e8c137a543492e50582774e8af2dc4d95d121dc829f452c5d2558bce1b1f0b34492b06f7cc1c84acc9e853c0c59cf63ac14a822283aadf259a1441df296a3a95167055c92f4748ea0a9f212b314e4453f0356905099a7e76c111e82c1c55847aac588a556a7e771111625645a4d4e14ec120aad4fcbc5696211f2b0ef1f55bce1af704ec0cff45d6e839e66091740c8b8b179c34ea23684bfc2dc9b8ec0c26e371742881c74ff0a78e8b37f8a3304858bc6d0716e22e8fc3556f34a879a2ca72364c60f17829173cc5784ede6b14dc0c799fe8b8b781a2c136c181a7c26c7d5890a1470746acc3fd033d81ecfe35adcab29e462caab8384a54f0314e51c5d820ff0759a564b01)
(br 129
(br 77
(k 8 11 0xc10de3cc6f7cab44755a8691d4a91d92adc28e468b88bcc50d247255ba9c27e60c44f386860a7c5bc75233ce4ab10f341d5a29c608b78ea5429e3aad98819d62f330437a1e48d5e7b12624cf607f599643f8de8158ab45b8f621f235389fa1f651cd269592ca446e0a4950512a8ea0af95b8a492a9ac1c569465998226ab183c962e20ab727c4aa6a5253586c1c3394627d6e4e84fab4b758c9646263350c1a0c352526292a341bd2a56be42d61a2943eace4ab179c7c13ec19d85fcccb52bf1f5b90f21d1b07b27e4b0724a29d2a29d3ec112a9296a87925578a72d53eb79184fa14a1966b712ac10a5518b35b8b527c8d146b18386513ea760c962e0f685294a0a552115e5aa761ecb3a0c34588af9268d2c566528af2467f3dc95e701)
(br 91
(k 8 12 0xb92b447e125a94f3124679c342fd82678568ad58c7d2959c942fd07519662b4bf499252c44957f1d67892ac459c0492b3c2ce024352567afcad2dcec2554e8384092acf5f84ab3d120ad92ac417f2551b3c46912a759c6c2d61a2d492a5449526ad948415128496b3128e9fa770d0ee83c959e48cb98c667c76027b21a928c13e626224ad5383696aad07f5691d5fcc41373f9ed5b25948bf25445e0a29e3a8927e1225acfcee1c4955fc949f895274772268f0d678254b54497e28c9529d9f1d0cf3294144bce028b1113e51d998c122e3d982535131d48e02101a186d25533aa845a9e631d20e8bc959efb)
(br 70
(k 7 11 0x59c442256651b04519832d0a55994e5a8a341cf30f7598cf51b052b3120e8e858c4467bcc33d67079aae428e462cca379867a8c28d2ac18ec04529821471746e3e0f6a71e69341e521829f48c608a551c5c1ed5e59bcc45cf34ed6707808f32863892aa31e650d3b4c5464ec2cde73fb099445e767d9e67711da88a7256532b09551838a9495a772959c1d9f25)
(k 9 15 0x59c5c4155af310747573110a533d462c5e62d9073d93f0a38b9e74b4cd1617e83b3df620e3db3c2b562f395c9419e2c4cf8ea0ab9888b316695405e63cd1147c4adfe47c7cae5271d0932cca795c155a3cc22d5a4aa943fd5a7b0408c29356a3e80acc105163b8b39589928d7ecf929170f3599464ad271f1fe7993182bdc28d258b9e701051cc451c063a22c7b2a32b15e7714a51afe4acf38d0c5fa562947b33c7719ebf51867c9433d463dc344fd6224c4fa64959ed9eb98886793e2e484a55253dacc1124aa4acf9d9293d9f6a38387c9f44ca243dd1f2252959a55e62644c98213260a9cb1929f42fd4a4f94951845a3686a56c153a24264c15f91f16acf51844a56c153a5420ea358a3e13e7b2159eb9318c1146799271f083ace4649852acc52abde6f709551893958b33b81ed2a52acc3e6763d8958da8e0e1665964aa516592a8d7e1ed1d3e512cf38cd4274fb4181bd123f962f312520d4a4a94ecf2369f09f5890548cf37b94e27c9124a95679ed6624ab124b012522bc7f12aa7809ec57a3e3fbcc5893b45e029f21a80a4a4345ac0440c967616a9514e891123d9c636cf5191122486a4aad1824461a4045fb3e4b3b182a384a9515cc44c1678ad2e467c95e72b0ada689551d827c9018bbed260929fc6f3da3a7cab4c125657d5a5fc44496031711b7ba029f1ee2be02f320292a3643415676a7c94ca26b1b4050d4485989f5c94e5b9591b07192a02a35fb3d1727))))
(br 121
(k 9 15 0x9d47c5ab3c9abdc1325aa263e24b073ed3a16e991fe88c9416f3d88ad4fb678fb2d42dd27b2c96022272904953d5bc452a18cb75cb3c2256e4964e49cf626e5f0145c844a896a55259489b2bc4d666a38f96228e0317092c4492c25179f925579254143491a7fa0a898f89522c83a2282ad41ed65828a5a8c4dabe0e1173f2cb2788c9425b2546973096789522e29495929a48492715e3fcfe4a7b0b59ea4a8d24a22e5b28c8b9fd2a5ad06022d48496a4452a7f07d22d2a5aa349fa925283f91a7d22d2b2d2024c501524f7050b5839114267a42663357b8a54043f895a16133d4142b4fe23f1715b4951c9562b312b2fd2a4487f414b90f6998ad3f91b25588950fead26305263357b92507b529627f20a1ec55a554996c9e02c722e257333dc28e2f1f5683dd2b0923f17988f744484cc44459e4463eb99a88b0f798c260a2bc4d94655cccfb0abaca855c8f74ac245b91a3ed5a1f6cf3dd2b110ad578954688b5bc4e7af923e33c38a4b1f2af015784955ecf1054943dad55f019f88fa2222c45a56ca5714a33d2af9102183013bac666276af123b2cfd011462c525163052d55f1f1825596a0cf304ca529dd6333b68c11fc30499157332d52e53cab9fcb55795707760ccc44c6d471f11b5195e4ac5a95f1b3d8b528c9289fa2ce2af978849f6af4cdf2cf057be6562ce3e0f6bf2d4af236b331847d1b559676516653cb557a24e2f79a833d171b0fe3b917330b5579162444966645a747d8cf45a56ca690579468912ac12ce3e12a5a9168907f4aace034103ecfe45a5666f9236424fb2d5461f64d9dc7d9368157ac56f0d)
(br 125
(k 8 14 0xcf31c2556e33e4aff12567a031716267be467a2616e97ac4cf86867c95fe40480a8e2e770ff5196e21cab2de1a2adf21fc3e43196f0d60a8c51b1d6230422e6687adc247253061a4bd4d23ac14962ea38089b05bc36668b43d9e435ef3b019eb780a2e422dc51a5e5b983330b76099f0f14a14a8b28d83273de1a28c87b3c5b98228e4b018b84354628e7b271825696f0f11e434fe978c12cab787ccc436663061ecf7ca4c216021833b2dcab33c26d9f238693549446e6b0d16a529021472f8689b92c062e638892b45ca1acf7cabc5b8ab24e561832525f0d4d85bc344598f2556856be47c9828d856be61e1ec8d1fc9b9fa567a2bc4d5724ce1af90a35c95ac7588559270d7b84d516b90939a83fccd3613252cd5170d09b8695192887a668daacb9266bf2361c66692d466a1167ba36ab1fc55a6c22e36b79ea559f11)
(br 137
(k 8 15 0xab1ee928a782d2455b1c4754628e0299c5c498ab539eef910d3e526404b14f8404bf31a2e2e414518b1888b129e0a9f0f729cf7231471759843622f7092c34ad8292523f0d889f29311e4296a8290545e4a5550522f2556ac44c9254362221a92c447cc7d5aa71055c899869471631145e4a2223e53b0d4955a5520a7c83e63ead5384b6230d7ba027155c9c405258b8b9126954044acb4608a75190a214a35acf42bca3539632520e225471759a348da2e29df224ca70912254f1b598f95789d27a49a9c9096b014592529c5557227cff9988ea9d2a4056a23e99bfe4b2104acb66641cb920f25a5c5c8f822d133d429171564587b22c9353cf52a82be449889304f99993d2224995e651dc895884ac24a72d44165e8b80856cf948eae6b2ad1b8fc3546b7)
(br 89
(k 9 13 0x82982162ab88c7c3dca4494f6cf18231ea20b133e233f07f88c3e86ff2864744fcd5053fd82f70b910f3fc95627b8f70e25ca4aaf67c1c2b49b9283db04b780858a6cab1123fade3e30492a7b110ab8fadd4e26c9d936a321210a9b92add9e21ec128c87addfe297172d48b8b9848c709b8fc3e4ab12128b83fb1e4b011254261e494b5425462949f2349b57b3e0e2870914e4c50184b05110d65593d253493d8954d613077bc8c4b5057f8ff051a14957fadc22f432ddfe89808b706fa3a028516f0f24a4956eff056946631469b2de0a7fc7d6248d172dc8fbfd4e4753d22e8ec941c488a54895193d2cb2542cd4216122554e4a48592adc28e4a25a9ec052517280a151a08b4ac049d8955fc956eff125518732128ba4aa334851bfc92c151712b92cd50a112a327c9b2024d64a8d57c1d9e40488ad45792d415fe67d0c8290d415220c69f10acf5ac9c4467a98838aaccf86cd5ef1b)
(k 8 12 0x3e8cf4a98c67a027124ead053cf52a2549d56adc80a3e6788fab5117c98e0f94767292c7c92a7a67c452a9b19e80851a54f95bbfcf715e47c67962af868ad0b9428b957ac447a12f77c88f93347e1e9d092a6a67a9b3c212639abdd2a33c4252af71335899e18dee80c9c9b4f8f7042a7cfa56ac58f0719e8088f1c51f12e8399e91abe1a33d013dd161f4b90fa5694e1eeb929d0191c9c4055e9b4f9432dc87a2e9b19e8091744488b3d367313d1adfe4454e7b86921b111fe4062e856798c478e25b8a73dd5a15327d9f350c68b9a60e43c42b3d37234a88920e4d845ae445c0433dfe83a556f2124623e6798c4f8af67c1e6a09f82c1d6f0d10d9994e2e52516e4dc356209542cc441d2b25045a54895b9370d67844a4667a0e4950b3b0cf4093eaf80c5d471b)))))))
(br 130
(br 105
(br 78
(k 8 13 0x1e68b09358957250f365a9c5387b20224cab2de3f0792830e56f324a49602ff45c842dccb80852c963e47d014adee496269f18613e79b2d4e4fc92c6c61c4e02182a7161838799ec3ec1cc13b93f4fc963e2ac799968b0f32ad96a70f345b0def0d09f0fb3d929314349ec95e630c3e9722dc931ee8f2583886bccc141deef911314e61cc43f923259484fab4b9157569e665cc4609e665c35ee2b45ca644f96e79a9c5396e26cb73b92346c98b2d3f258fc0c24a83add2a0d6b75c8c141d5a0934ac1e2a3045b982951569f4bc95881255362b52525557078f89dadcc12771b09b2ae3e57c1e0317)
(br 86
(k 8 14 0x4bc2432b68c1c30e57030da294b990890b2cfa27d2f8b83bc349f137034241ede61e73f4bd534ae0ed123a9793f1749c7c7998630c9f8b91f3cd073f895b44f345d271527e8ba5e6184f4db1132d3e2bccb24cc3798af1873f13e3cd1b15398b2cdb1f81a9c24e8e26c9325ca717c84a9e7f79a1a25a4ae922568e49c5e0e25e4f53f0945c4b8794fa9e262544f8a5a48b91bd2a859289f05bc8e064ad0379a9c3e852d250b252070914e519262d8a30bf075587f28d37178fac4296939792152435b46469d94b4ee0640d9630c48cf6d183855a5e79d3d0909724e5e4f92f4ec98a5b5b3db463e25b03187271e71f11e45a9665cbc56cf65582f9ec49ae5a33b868a793d3e8a758bcc8fa3a58aac8e9621b436dad0906d4bb465e93109346ae0c249b4455d270997a7e56f7)
(k 9 16 0x1312e42acd297c5c9692d5589793f2d5bb44799078b91b41da23cd073fc545596e4b57225aab348b71e683aae3e20e79a2e6f25aff27c8b9a31f448988fa5c9073cd253b863cb50a7b1075992d559a48dc74d60b92ce77251665cc6c4b4f7073ccff010b92dc7caade62e44cadca99f2ab83a4c276935c9075988f91f95b2c4591f3d94f7cbcc0ea7da7c1d56f708ecad824bde628cb716e4f92b49b04f38f88d916b712b8ea1ac18183688fc0e4b1d1ef0d0a31826d898f979cf596a7047d227d928339f49ea9de64945390d9c90d4b64a915b883a1b3907d2ac95964953d0ee46e5617317839254ae3a12b89c267a6f1663b81bd56911fc92b1e0e7d428c709b8ec5c8ea9c9ec2582b112b41d721f64a4c481c9481926d194879cc495849b1c9583ae444e361263fcb60ed18a88bacc3062e53897c7532951e651932163075992f41d8eb914e14658c1cc18bc346098e4f84ac749f538b9254429f5632524a3fe361ed2f1270d8392f1ede6d18f9211e72b0f955c1c96a3a112b94594e25a8961cc495a3e4ad1f79861cb60ed1222344c3838c340d3b4bc5c9632b1a31f798c360c35eea5)))
(br 91
(k 9 15 0x2363e48f9271d4361eb33cc49847cb7255885b434869b54e22d9f0320286a12539a23e62e22e25a8547da28922e455f23061a9310f49a22a78986794f3d455e612f27da33d22e4bc9f68cb46794f0d10b1d8d91d0d126d4e46d131f14e435164b446c7ba1c75a2cf81a8c8a894c0c45bcd26ad0cb405124752a0cb98c551f56880c6d1330e2e0cb87c8c519871b0a38f8a31968b80c4cf386887c74af15e8e91d51c6c5784a90b570a6abe3a8929d47133cda2112688a1c755b290893d9962c4894dc7c0f645c3512262476867b68b3e06b5080a4aa38d89350c4fc8d9627d867982e5251728ec05471b12751c4c98a02c38b8839871b0cf8da4e47ccb87c8c458af2ae589dd1f51c4cf38685786b22e932bca5a2e849dd4645c4c929561dd464955e45bcdf209530523928ad49465c74c398ca45ad166593f172659dc8dafe4a27e8b32e1acf0ee8d926224ad494f61dc37a553624b230f6449373165c7e069d)
(br 77
(k 9 15 0xaf31c0b543c7ccf51890c045ac7ccf5798f231465ab2c63b0ca58b330e7e29c9f98296c058eff088c7d1222ef954d265899e4448894b83c7c88a9c42b3c2d60e889622d48496a7b3f99eb39191129c93618cf28667a4648ccf19e2b49d26284cf54f2f18224ccf4eac65695097c8d4e80831c8e3e2469d67c34435822c4a187918e46a724d5af965c3c8b84aac42ccf661c04fe4bd17538b32a659aae3e34486a7451a222751d428a765a559e22e4f9ac59a2e4f9fc28cb55985aacd562bcb54fc7c9292d2be2ecf8392540447ccf23a3e9fd2ab316ad120240856a027f33d664a51f33c6791d3facc8ec5d2a2b48fad5a3437fc6c4959e484f92ce3e24697a3e3b87757c3415b2d8fb46ae2b4c323e8087f47d2ab516a678a52d4ad8fb44808693f8b367a2c808f99291f5696aaf9f9151254a9a31f2132f14ec316a3e95a19ea32b4b568d4636f3162474b130d5a2b5a22d4ad13ac32871d9887d2b4618b53d94330e3a54cc30f6b556a9c23aaf56a4c60a3a6190f2049f9fe87a54f69d92811d4aa7498ab50dabb042d45a95a4fd5e462b4b5305fecb050cf7294b5ff1b23a528a318e7b5a8af0f6c10ff3da8c3dad55a12a45d5ac149860ad4ad5882d5965183ea04953dc8c9184c55a81146953dbfd3b250a3569254e89d5a82964a9d24ab5348ad246a1a7f2558856a9c4ec94d17cbce3f03)
(br 63
(br 101
(k 8 13 0x212b329c27d72a31252133d09f9ea3aa723ab195887a9d09495f229cb186b0430d723cc22cf6b909384ac52a07d24e7992c1d3e23687c94c31536793e61c9e1a19eaf0cf92ac461a4622d9eb981a7481953499032c5e61ef2140d0d6188fc0d3e3fc5ca12f743c3dd1561c8492a1261acc7b8c387be4253092c4f979c0e8630c1e71f7b8c387be40fb238f8f32a69f30e6303a8ab4678a1bdd862b5e61ee7b474b10aea96ff33e8643e4624eb179cad2a1fe79a2479880c3cf761a5c43a8c33e3a24667c3cf73da556613a691ee879ecb11eec31531ecb1679872786891c7c3b9122634356ca486a62f709d5c89d988959292b86b3e06b5)
(k 9 16 0x33c67a2c15e8b67c3452b44404d28e8ad58c5c8b8ad0f756b46a23de6a9f05b9d81f53e6789f5ac1e9615b090c14452aa711256a227f9ee3de0eb53d81729ead61e7b0a7448889ec87d0d2ac10f60f98a9630f1493dbde86ad129928ad688f70cf579ee7b5ac1e5616c4267a86c444762e84a144759e22aa8b45254053e4350149434a2c6793ed151a943452518251cf50d34a3a41c83c8c23a895192acf12a68aa2ff3d93520e68d453eb522a3790e424a53d88e94a857f87ba7e4e212529ec7ba7c8ac5ea2ad8dacc8f9ee6792524a2d61a7b888934c87bcc47b91b67c34194d1a5a369489d2fcd167c95461169f2569327691849c3531a39ec2cd1b8fd4413b7ca1cff5196611f51bfcf652d3b1eca3cad274356c0c305111f2a4ab5ee49450e923de5aada5842a22948c14462b0f9588aae49f1eea52b43dd6668a1456a1b118d84ec9495ab486bde06c314e28da23dd154593a4950d0714b94e3dd1f51b456a1a30922286a9c5750d4f51640d115393d84acc22ca74aa0216663c064a1ee8dafda2304f74061aa524a8094d6888da3ed19e90186ad4448b54aa7447d4e68881a2c81a9d2518e51b466243459a0663a1b4f4948f9eed152892a4f2b2a27bc0e12ad3d84958e7d20649495cf64e950a8c0d4e31e4a24b2b84ab50d588a7212a324a12d51c7da286a94848fa98a1a2fcaf92a744ac772cdee819160a36887b53c7ea2424d11032be56a707ba3c944aa6e9294e6f93ab5f21299bc0c274ad4950145c9c404ad6892759c6c40e5210aad8acad86f3))
(br 147
(br 56
(k 8 13 0x3ccc380cb492be48a8a304d51bdc839e695a4a93968a38eb4440d2641d5631caf304a380903236a3678b30da60922c328def0d15617ea322eb310d16196b451751aad122acb31a22261aa3678b31561bd6686b1c8b95645d035fa3a86a8d2628c28d130d53a5413ed17b881c9441d5e81b459e206d18e84f89ac6c47b2d5661bdc918b328e364ad964acd10f68981b3e1ab509f959f28b855ad63e40cd10d14b95e3e5034244fb45471f13e7c9e68b9a31549832e630334479997150cb498b531d5679c7d4e3ccb540d2b25698946f91e64993e61b44599968195e15640d2697368af27d460eb4d5ac35eead)
(k 9 14 0x25b0118eb90891e6cf96b441571f186f74c9830d16241cf31033d9e6b163903166c132e3a29c9914e24d66c114ecb86a547b827cfb25678d18e88f9ee9910330dee40d9e809ec7b94e25c9567b2e1ab51326084cc3489c95561ee9f40d861730311f33e4af912555a55e60cf27d2b2b13eaaa6280867bcd0792c8415e7b2c5e66193e16b3113f2567c0c558ab08367abe4a2ac3db3d6a6189522c4f99e61cad4f0d65a7433cc7928f90f645b1c8a8998f9eea35c844cf363cb60233c9f30c4f98630e0e79a4b2d475a229cc32363d8f761a6461a3c3dd86c11ee46e0223d6222c8f678b0cb512a386883a22ab14ef30932c47bacc49a0613f3d65a9cda21aa72cc67b2e1ec121a17e99425ee8b8851b48b156d145d123445f99468c55261565fa2cd167844c351d53a8d2a22479c7c98a02688f332e7a444579861853f1b32e1af71115591751a067989ea243ce7a9565a9c9592b3450d8d8d11823da2444a8e064f5e607d53a2c8f27a8927a9593d44a5596cf5a8b530d171462ad6b1f1233ce1223d864968e212a38fac48e9092bc989f2849a2a38f8899e6f927e2a10284a2ea358a4c6589f1571f24caf13186b2e2634457c848f95ef97989591627d974781a9d5a63))
(k 9 14 0x8b9864d0c3839e7011861363630de6d11b45891b68a0240d07202f3639f4818b1678f325a22636a38f8f3808f323f034ac9bab71b7bc3441d0d214b38da0629de60b129cb687c348d9e643cf765a066d609233cd1b1a21e6d18fa032d132539b44f8cf45a2e3051b53c3546950956584ab2dee2cc42b4636798cb0f732c32c831b3ce7a95087a06cb3ceda32e6289368c310a215663dd871b10b0314e678957b8a781b2c67986f33e91f1625399ecb3cc9596232e3f031e6958952253b08f889f468d6636f786ad4186c7808918f761c1c7bc6c8fbcda21a2af20e14f2379b1cfa1e701369592c28915e40c44c6d46cf0f340e9e3cda261bdc31ca379c061a166c722e68a02a3202539b429ccf54e523ce027d081966c122ea344897bce030d4a9311e7012567b82ce36659e6819ec41e369f6790732cf3809f446eb2585121e61ee0689679590a32ce36819e661a25ee32cf380c356a28c6d12e7b9153dd46f92525399e808cf51acc1ee7b798f7618f343c67c6d5623a3dacc3da3aab5790147c2be2681a4c61a068dbdccf51b441a28933d56598cb53887926b310332e3aa7608264d14490349cb4688cb40d4e32d0367868c4d1717f0349c75469522e8f84b95ef323b0322668a2f150b33455e3451740d471f498cb0db03206972bc8fc3c43df28b8ff81a8d4e0af3d916f32067cb2c49accc30cb7ca06a37bab4157171318eaccd1051b45178ec0432cab8ec7d1234468a575d1a34d0f661ab5ee1a27b0f74a6567d15e658ff81c7443d968b8af68837c745c9e67b81ab54e3446d11b598579ec8b7987b819967d23665895346071d67ad68671))))))
(br 134
(br 90
(br 121
(k 9 15 0x6392f4b84bd9701454cf459ac539154052e455169514e4b87d224cb57ac48f91147e6645481ccd2f47ede2be2ea325e167418fbdc9f93b15f3f8a89527f212c6662563e40c88a068b01a4fe8b998af8aa3ea32c44b8de3fa56be9b12e46e3e1471f32e2a4bc65d060222297d2425ecb8ad3459a0225cea32d1f8ad05ee29a8d11665cbd9e0fe84a6c32a3c23deecb58aa447d1533eb2226222663f93346d9e87a689528c22e2622cd61fc8aa2d2a519146091f4488b254898a844a2c954e9a682116870cb3f8cf45a5433c45c5676456da84a8c45c4d1a203036191f444cb18284a8c245124dc6c41c893fa3e2768367c0c47912af58adc12f1f8d8cb45845b2e5e25e25ecb4eccc65c5448e070133c2352e22a59c6eb297c7d0e11565a3f4122a80880ced128d1972f4a9111238099f03246297158b9478d867a02712028a99e8b97abc2bd1bac91797c7d4611665c54818711f55e4bc4bb3d972b0af59a06ac87b9dc6c1eca32ad6d22a9fd66820f6b6d054946c7def35)
(br 136
(k 8 13 0xab24e5bc4c5b92f7d89f2ac44ade2649e3e4749fcd49988b9fc4e7aa71f689a06479035b8b745c2de2e890fb44d033d9967d57849e264fd337d94781dbc6593640d867d1f7176087d45c659568fc9c29a7f31a068badc51996a98dac44cd2765858a5e9e9533f13d9ac6c3f8a94d517337d844c8426a898ea8c2254665ac606cf0659871b40c6587f4a8e22cc55946fb40d12510559168f30c4799ecb99a061865598c9f27a44a2c67ace367d9a8156899a944559862ad3bba8ab32cc39a8c318735186b1a69f64e28cab196cf14665ac43ed3e55832cd586266cb67cf552f7)
(k 9 15 0xb133c5596e26651b056228cc180845ccd9efb0b758a031315613e67dbca92267751bdc13551966f78d851c044ed46f7106cf7d8a313f80ade26af0548f6a32dcab89c7c5b9562ad3347d3a186c15885496f138089791318ebec308f93952ab7b89eccd0f04f553334789ec6d2b31bdd9ecb09928d3a5884ecee2c536c1808cb196b11824cc048d94d65bdd8622444ccd1f13f4c8c19dc056e46cc108b4a962b706514aaaa028915e4eb4676194d10be80a2636a32663ba56cb67c0c24a8f28cb70fac1588a3306023ed9e16e60ac492c0487b3c3062a28cc109f43d46b7588b728d9e699d851c94584a0db4ac8b7a0d5d471315642547078f91533d2f13f27df659c6c2ad622ae3e679f42cd46899250ee4c99f2f7dc055e236a3146608fb5bac46089b8389b5b8cf11a5b9369d30547331414d60e2834b92c7c43c9f4d89b12a589ec4dadca09575866aa392927136b78dc060643c87c5497c051f0774a87746b3c9e9273b8b147c578a951b3e0e1ec4a9fc588b1679de1e21f33404acc7ccf81934404cf47e061153fa544a936b10fea38798c3b91528c2be7f958eeb187a3c5795f47e1e27aa793c4d97230a37d99e808c344e6631c67a2c6096e80a6c8aa025899eab20267acc898c149d1b227335892f8089d3051b8a88ac6d9ea39d90116e55ac4838cf405158d92326b157da8c5ba03135783facd1313989a8e3f17)))
(br 82
(br 105
(k 8 12 0x3cc6087f79ac48392f79913608978fef358cb49789f23e264bc3cd8e7f1126095a9f58c44304ad9792f0ff178382b5627f23c4dab6344c723c6f9dcbde69322697896cbe461254995ea305f518fe17c6f1fd2657c1e2e11e37ccc7f1120feadaca5f2d20e1fd3f8b92b26e5e93152224a763abde71509d9d95613b4f9571388925056c94d13dc4c4b4ea55c1e462bcc1296a312624e561fc3f9bd3655c1e2e1ec1ee772114e5489768cbc29d2a54ac5e71f23e9d92b4ed8240c22e9a9d956935693b4bc4ad2707305f21ecfb1f72f13f27c8ba6b0c47aac23f5d4489f56cee224ac25ed190a573b0ab3e916225866893b56cb5032771f23e30e7e9dc45e6f7)
(br 147
(k 8 11 0x304ad4ac7b132958f7110f6888c167a2c6094e5787bced2f227174589d25e8babca39f2405158bb0526fb07b4c87babd5a48ccf8389da4667a2eaf8dacc898c7568f78d92383829e3f1314ef788aac4792d568c760881a76662072546c1b562c18088ba4e2a3e43e4f645c45eec31f63ed5e344891fe367b83dc051f116619563dbdccf9688b9862b5f6b11f645d8245e37011f63ed3e2fd86187114889930cfb3dbdc3448b8191734636cf3692330c8bc6c619823dbec2262e1171b67a353a4952f11b7dc8c24caf7dc5e2aa3)
(br 154
(k 8 14 0x22ac72bc61bdc40e3e8a9ee40d1f206619f6f7889ec2a5ee46cf707f3dd269d22cc7126af7d89998f2d445868f063acd0e1f681b1d2a18e57bed1b18667c0d7e30d1b14f818c77d88961c45ee992024ac99a6d625f9074adee10331a2eb1236f761b04839117b86093b3315f0f9188a95f1723f0f12a9bab6f78d88b17e99236c3236cf1ef1123e80892a74c199c8e0646d0112f43e021267f99a749c95b2668da5e6d88bdc8dc55f6a311547eb229d1a7c88b14e9722a80b1c49a02c14a860ccc22c9b99a5c8094e4cd26c72be5e2bc99a7463a3626cc7998f63f22e99b057e30497a2417ec136845cbe5b0111b22e5ecf116689333f88b1dd369d0af458fb388651c58315518f909d2bc7f31cfa4bd1f15e81cad4e404a745d3c38a5e106c146838aacc17cccc8d92f3e48d968b38fb4488b0deef3)
(br 84
(k 9 15 0x40ccf222f74545598648e3e1f71748e0267a0e474c38d81d55661bdccf8887bb0e5e990cf3dd5648d2f18e459ef3b2bc4955e9307bccd1b58c45f68f12b2469b22e0645c5893a106b13dcfe9f0fe45b3c44d2f3dce2116cf4aa4df644c418fab13dd86c11823ecc34443ee22757b90367891a2e3ee5e8d9b4a0cb60209f24df661995624952f1257da3717236a78fb4d91b68c8e2aa30fa68a4a45890a66fb1463fc9490a664aa2c96a7e7b88f22d9ed1b283f98e57d2c49c4c45a8c3e9a245bdd1a2fc88a5a45bdc81a7480a2a7b9fd8611196bdd157c8c718f1707f32ccc5198e57becc31ee8195e0b68f349f56217ec31f261bdc20d1a7c98645868d948d22ec3808f91664d9a4c38a9fc47917808d17b8d18f895194d14691f7c92b22cfb3449b97a4c2fd364588b26e5e12725469f21f50361a747d9a22551628c4a85b80a2e5e28c8092a8b46b3c2bc49b1d1b9291127e97d25f61dc831fd8616caf1253faccc3069174fe9b3eac6f6484bf182579214ec7c30c6f5583fb4498a34f91472f30cd645bdc494d13ec8bb291a28c57a2e5ecf22e99a4a3ecd115e458ff25b28b322d1a31c9b15e8b9789722c999fd87010c79289b9991131ca32bdf61fc4ccfe9b3e8929fd86b10a331c908c32ce9630d7e519fc47abe4a26c37916956087b9fd2f0fef938c56bef3)
(k 9 13 0xc118215a8b57a4c4ad822c62245c0c7b9133dc7bb1d5a4b5153de0eb307ba02c181a4622cc78bb0c7da0622444ac66625a4ec94d145e3e47488c4cc33edee679231f7178aa8c3dcfe1ecc34b895a4a24e664ce5ab125a49c54f76393b4ac3b9153dd8e7b0a7899eeb35793347ccf3dcd11b49d27624557358d13dcb42ce4a619f623c7f2be2f1551896bdc97b3c98a4a96a670112d9595b1545bcc5198230c8f99f2383819e77255827f22c80b1c80a2aa37d95728d1109d8388fcb49d5189f47c1de1e4fc0583238185b1827f0bf2c66630cd19fa5c33e7e99a2c588c24591f33d82266d122d3aa37990f266619e67f07f7983fbcda29d1f6818cf40c4ee5f3379a2c44507818cf23f030b130e425fa5f3379a5c48d038f92f24697b060241cc18ab1c3b8f330d3a25a92c0c1ee5a6093af38f88ba5b23116f38a8f367a8ebe9b)))))
(br 74
(br 105
(k 9 14 0x49b04a332c8f8fb49cbc81adc5b9ee3dc9f2dd3a27c609f6b75887d87dab5ef311337d86f3edeec149cec32deeab27629d96051ced26c1126b713d97b2df625f338392f157071269db049d8a72c65ecb7bbe411e6b1fe0227c7f16e92c7d62266b140427c7f65a0f1f3e8ad27acb16e8fc0d4f230378fe934b60e1472d06f1fe0e938aa0227eb728c28c7f5b8a349a561fc488b13f9bd3652c6f55c1e3f1707f3e8cb5392f04f97b2c1555a6086f23cd22e65e4ec60cb5f29d12e4b53b1972f279234ed173fac66623c8d91e246b13fd3c1567726cfa45cfc60c5e024cc3592f998b73f858b1ca7a5ea334cb42967f8b88b3ee7e4fc53b1e5e9308b27aa797b2e2a257351622b4de2b5173b0b129cd24ad260de4794f2b22d972f7b80fe9b5885f559f426d5a20e8ad05562ae304ff415b9bc306aa28d3d234f2224ad31a9e3ef3)
(br 121
(k 9 17 0x115458f73facc5994e971094b533589ee08b59cb460a4e2ac722e849321fccf4594ea313a2069d3f87f33d1622ca715658ccd2e23ea733d461fc8b0b199a5c8f99ea3b6a6c469f220699a7ecf276f7b2925304379165d4e8b29a496be48d8a84da9c31e7640cc7929f56229e7559412145cfd2fb2a74538ea3e5254ec7c9d84d979313e4659314ccec8bb2bdc29eca2ce830118e998b30fecb0770ba319fe76c123cfa3049b53ac45a4fb1268d378ad25ea7a6d4e1a49332d171527e5668e1a44d9f5313a9f226c6f11a999d92f45b3ef61272f5048d2c45387326ca35f8de2c4fe5044da56a71bd2e679d43f88d2c5413e87723c7f4c863cbc599828ad04499668d37cec3f8a733d464545591eb163c94257334b946505eef913a1fdee1667f8085b24e2a4ad9e8bafaa42d87daa5030b6888a781acc9d9f6930cf3b90927606cb3f83053f3e53b331413fc048ba9e1a4939fc5488a062b2698db3d164cc67a3ea7c8c81a67471f62249b539166908a904fe40430527155f84da9e3f411153fa3e46c8b67a3484a9699be546b70f7559095994e4e8539164dc550133ccb1ee5fa3c3a87f80a65523e48a99e8b2027b822d1b15213011013ebdcfeb30e64b88b3688b998fea7608559c4c11161ad5255bdc1acab3ed530122281912a7639152743062b1713afb06097c7f809ee4c59e991ee24e2a67a2c81a3e449034da9d4735)
(br 101
(k 8 14 0x3049f2dcab13e558ad4956f2309d56897a470f4d87c9832f46c91c9c4696e1bd531323a1d49997a470f9ea9c213073fa0648e3687823e1e23cff234e8919277d9fc91a770f60ac443d825192328c55a5c43e7ac153891a36849fc3fb0562276c1146898b781a1f234ec7c459f64be1e3ed0f91c5421e282779db052621ea955860a1c60a4c8faae2216255cd45048b9d86f55aa5f2f724a8d9231ce66519332769ec7431c8e1e2a4990b19a8399f4499617c9bc8b54ccdee54c3ba57470752c68f1129229e8f2381881adcc123687893839330fe399171b9eaa5f6cf)
(k 9 13 0x60bdc8f99e425ee889158bc1c92831e3eb133e0e47c4256243d1f4e8a367c1d57230a9888979191719f115988a91567a5b171564f88b67c45471b08b6087ba2aad11549b054628cab48c45947170ab53963119391b11147aac558f923ac149a8d521dd1121e9314e4bd0f80893424bf8a85f8ef092469923644a9e3ea35bc4c2ae0e6089999e8b5b9013dd4616e7f3dc978cf5ba2c6092383b1c17f2530602266b74e9eea39d833e4a8f24ead1173f9254e4cf45adc7c99e1b4f933e5e83aa49387f9d99e49d0f8b83fadd2f49cf7131b2c3e3ac113a7b8f74492f4ed82455f24562ea3498369f2448b760ccc2dd828d98eb1099b04fe1533345b3c30490c1c39926cf54824d9ea920ea39abde22fb15a0bf5f608495835f4f8589eead28c7b957808c71eca313237d5d26c19d880cec30602995b8c128c28e4a459f6b706d4594f2fd471b678fb026d82b14f96f3307d9fcbf498fb1f658ced3ef70b12dd82594b1548459a42ab3b4d5131d51b3e222dc2754627c96add373316e2660e0b6b707f58a6e4b1f152518a38d90f27692a7d821329da8c5193a9b5bc0414f1b51b3e4703))))
(br 86
(k 9 14 0x7f24da63e5110af5491169c4c69bcd4f3d2263ccf941d263ce06162f965ccc3e4f3538899e6af20ed349841da7173cd3b1f2268f88b7b845a8cc711649b4d7247d13187277c9032e4cb172579130c70f658b732e06a707f28cc734d72b115665853ae5a71f918a0c7c14e8b32def311524595eb71ee8f8af235722433308b89bde635f23e7b84591e4bd27331271f5cb4de645cb71137c8d379cf497a0e2a441d3ab7107a09861fd6232e5ed3798a97cccc898d38b8b72a44bc4eac4fa5c9074feb2d3798659e649aa5f31faa9d4938939fd3a4243e5f72751879a358e28cb109f81a74639a634ca69a6f34ec1c31d621dc89a4d3af913e4990e25a8d49cd35891d4eb06660f965aa4658f34dabcc114b44d1ad311a2a50ea307f54913579a61f27551a4c6384d9267f6992734d46b120632d5244cf323b035ba4e3cd23475a69d8fc947b897a8cab16e0eb474be4e932be2629b270a324e76af7d8c32dd964bc2a4d389c7c0a746a8c3db4e267dabc8795e1fe4e69b2e461867d83fac4a369a4c59927518a369abe2e10e7b91f51a4c22e5e3fb2c4d88b25ca3296979eec7468a325e3e0a397aa45492e459468d49890a2c97a4229d469b22629c51c4e1231d728d57d7c408659fd5224ccb4592157adc51959979ee8f853cc50925e46aa49f86f97a2d2620446b1d5e23413c7b9be5e8b65b4de715)
(br 154
(k 8 13 0xb13dcc31eed323f232765790f4cc878f933e672549887a4d8641cf769a3c5f9ee17e930cf49abdf6618f72fe069913343cf749917276f7698bf33c26d632381b0433d6224cc32ac4ccee32b3dee3ec619f6999329289b879348f91b2c5794e304c34489f479a227c65b0d3b23681b3c2673b30df6f909a47c8c8d901455f7173f8d121d17206c31a245996cf4d868c8c34676f709f9da5efb0c18aa668fc5da6a3196213335488b34d721a6ab2e67a1a6cb40c1f582a92ac4b91645465ccda6b94390332c65aac3fabc22d961fc6d4c93b60aa5ee2a4618fe991f2c15f832b04a09f2bf30c29d02459a28d11757a06304ee33d1668a6c4ed1f2bd0247da24ed2d4593345d1f3bb4d46f3)
(k 9 15 0x26cd3a6a8c58b2c54a644cadc65a3632c65ade06cf19e1335ba4ea334e7634e3f172764593b22d52534c123e5f22d3b69840d171b29aa0c843bc7d6ef30d3518c34c8a75b89b41d0319e77658a32bccb2dc65aa4ca0cf659dd721a707688d37c8a72e4459a29b196538cbbd9313293168aa444cee45a0632d1329ef648c89c8481cc4ca1467722d72b71a25cb4de6266519a70729a41ccf548b95b87d1748093b99d35a6f3aa9d43cd5e30ccb0eef33f9270eeb751893cec5b8fe49d47031471707f28e0640c535413bb2e1f231465f896a0657a8c7f9189b0eed33dbce0255ccb2273b1465fc0c2dcd33b93b32c5b97f03a6bcc4f868bce5a16ea334cee4bd0f658cb1829b136b70f268a8e07230b72ad2f6982acb73bd2447849a3d473b7d88f2dc3ba8e261a68f4b53b79be66616189b05171a6242af1fca3282d383bcc3cd36162af5582db4b3cc0d962dc2acb73b93eb14bda60b734cee34d3e79345461963dabca30a33bb4e27232262bca379be63e264b721ecb0fe90a1e11e5b88f3fcec58b2e66fb022d6ebf8ec0c3f85b936b1136bf998af0cba6aa49dade42f311e3cd6d4d881a2cca49c9b68a8d9f2509b34e4a29c8926cd11a69f518892a49f5b81a53ea33ed0f60887cac34e269f658bf44c69a4aa30ab899f6b709b34cb2c17c892a4c49b0c449f66182ea25a6b70af83849df669abe9a3ec8d172b71869b34e4aa321e14e47d124d9a546c18b85391f4eca30baaf4d8af6988f95e895ba045c8895b8ab2de5a4992f65a2c2fc9ba684da83253045792b65d34b226d1f24cab8fe90abc9788f1fe661fc8f95847cbd16cb32aa5e715))))))
(br 138
(br 86
(br 101
(k 8 11 0xb73fc8c11a7f549461bc8b69bfc579273dcfe5abcc2bcd3838932adee4bc54c8e1e2bc5891a698b58fa5e952626188d97aa5e72b0b127eda22c9f5c92b3ee4616644d16b711698aa425e6f4a87f4f9131ee3fced2f45b4dfe29c970fe7bad45392f37b4c428c33f92f49aa47b95eb315e7fa5e8b79822e7731089a2da6ff0d395a26f716e699524f8ff45bee3b2107f54854c4d2e2a453a131f1532f0fefb14384943a5bfd4616f130fef3578a306f9dd243fc54b0e9a1bc939d95628691a771d31cf61e1e67f14e598a345d0c61aa5eef9)
(br 73
(k 8 12 0x24b0f3dd1722e838409f23e53a4591154c3e56c3276958558a90de95346961fe571783b4c548b7908c37b8a911657adc2dc99c95434588b18d47471a292ced2f7cc4c2273b50e421b423d4657d0da24949395f4d24b4713ea192792cedf241d431a6448af24ea334d3f3b8b90f2bcd32db174848794657be44ce128eaa622fb0fe4588d6983fbeca30ded30d33da5e8b909652132f09795a355225c4ad134867e8b1095fabc4fe12f75991f12596a3f2f0d322c7f4a91f3ed468d0fe519a6b18b8af4bc1fd3a579472725e5f8f757cac459275192128d5e425ef1315e8b8972bd4e25caf3dcdf1f2661fe4e1fe7e1472757bedf2f3)
(br 87
(k 7 10 0x9f89a8c9d87f44c5a9a2f79188d27c83a262eb30f95196e344a7484484f93453ea3919231cc4ecfea38bbec25e46c5e0e13f3b24251c5df6d312faca1228c29df67bc85161134595c8d5483da24424a53d8a33dd1a7f5984595c90a9229e567d8bf29e4a7b146899ee8d638459f68913651a744d98e1372324efb51a9c8ba4e26e3e3dcbf9592727a92adb3f7d9fdf2f3)
(br 66
(k 9 14 0x1870f1666995661bdc50e42fb02a4ff2b618d30d395b0e0e7b84f9562a5872b18618e7baac9f28e77217dc4407b5aacc5aaacc33461e2ad0913ec31a661b45ee4ac3f93f2124ac7345f7231317d89b618fb4953169846d3b3fc949ecc5664f47d96561cc55213322d2569b1c8da4a3dd16b31662c4f715645c4d8ec3a48c311345adc22c9b619f6a99087bacc63952c30953dcfed368bfc3452b598ab48c3fc3cf7618f70ff4bd2545a1268a8c319525bb0c1c6865baae2618f2550c92a8c8798e51c45f6f914b13ebf839251471b5589f2568d9fc63946b1598a6cccff157072364ce0f2d0c7588ff116183fa8caa8c728d72b6c45f616248c9f51c94256b3589564d85f1fd47070fe88beda7171622972746cfe22dee1fc84ad4619ee0bf92b0cfea99f84b96ab311a1f65f9fd86a9958b51467bacc1fcf761aa47f9ee8b9092d4448b136d326288a928fa8c518598bea3469495893152452c95867f8b827c9c4c4fb5192ad3030d251a524ab25da6b114a30eda1ee0e1625fa42a592a6230cd37d9fc44d2ba48c398bdd8e47d3d0ff491f61fcc7a49548f9f689a4a13c589467f12e51c7e92a52563ee662547bc4e7a92c245193f22cf763ae5f2f3)
(k 9 13 0x24a89aa4c79fa2e9589d24e7f12e458fe99cadf2f30c73e5e63ce123e58668bdc344c745d462d4475a27ca5ca30f751b1d5645c55d2591a367f3dd6603da5c9b689215992f63bfc2360e97c5da626cd34ac69c5c45d464daa426c7b234fe7bacc2cc9b3f8ab4cc4ce56a74bbe5e62ac1a343157258792f167437bc8c59854a1c6324a9f2cc25c9da1aae26f945c12e7b9bdf2f32dc7c3cd2e16aab0fe4ad2e5abcc7d8a54bc8d8ba8d2a28c46b4c4391ac35491f0d352a1227b09295e67f3dd6626c4cd1f44aac8e8f64696b3b156618bf79cac3f8529fe4a1a689186699feaafb638f72ac63a46c30b19da0e7bb4c5a95212e3fa3ef75984cd12ab4ec538ff2563bcc43d6621ec7618a907584a5c1843fd7d625fb1de630cf369cac6094628c8bb4d3e146a727e8e9fd52544468e6538ff2526e699219fd558efb1f8639532318e31cd33fbcc1ef235596627da63e4b345de71f1661fc2ce7a8d3e44b98e69ac5e72b2669593b1a72b2433faa8f92dec707f69c5c5b9870f4fe4a1e65ba5469a7c8790f51be4a99ebecb711)))))
(br 78
(k 9 18 0x11f51b042acb7146c134889adcf30b79097e2acb751c5d0a1138791334dfe79add968b23660a0e32d237d9fe41e2e9f14d2156e245e6f904be76ff5b84bd3b5bbfd9625ecb798cb3cc7f92179a2c699563fdf62bc8f0ab9695ebf26cfb22de73f548d346c90c4cfb146608d34799634cfb32cca16e8dbed1323156276b734ccb90bfd3e30441da67da368516e46d462dc5fb04349264093ea37d85ba2460a6da73b146297073cda71f16e2fde641cbf26c89518d324a5bbec90bcd5228d3eaf8bc041a493051cecd244d173cd2725044987213e56e13d7cccc5bc85e645c226427cadd46850d37f8ff678b734de6cb458a30fb57adc49e429ab2c22ec35b9173e4194798badd4665c953eb920e34d4648cfb117131f67c92d47e2ea325a8f91783b4d6e1168bcb5e62dc5596e4fbec79a2d2b6591b20ed305cd06427ca56f325e6593328e3613d4ae672128de68b1964d52b3e5561172b3e5e7090f95ba364860e283214acf917255cd5e6fb25e838d31565ba8e3628c51cb5e717428839235baac49c4296f339d85bbe51749bec136fb44df24ed1b0694dc8e2ea311617e7f9f82fcb59fa567c9fc4856e8b1367ca8e761fc7cccc8ba8e5a3e53f45e3ef30b1799217fa2e7c890bcc5b947179887ca2ea35cb4c6992734c8b7992324e69bce56cb928a344c4d96e51bcc45cb516ca37991769c7c09f99ceccf45df62dc95a7e8b9fde645cfb16e4f8df3369a141168b9fca379895bcc84a3af945df69320e48c3fbcc1ee1ecf95b2d82950af30c41d2657b4d1e1a71f10769abc898d34987dc5d5f4d1a7255182be36fb34c3dc53692ff45e3683b0c699f246c9b172d38ba8d0ad1)
(br 90
(k 9 16 0x23679c7c4ace2cb0fb4ad731114622f074ad9e28cc727c127a4bcd13131e72b41c28d66cb5c8b32dca31467f8b37ba2627c9b28df6851f619f437babda34d14d0ab26e3e57c94c102e9fe5654966cb879253044fc6ccb2bdf610b1b166c17b84db4451c7c8396e9f88da6da28529acb7f8b90b1504ba1fc9b95a6a951363fa6a404ba61acde621e7ba3643cff61acc7985d4d96e21f351e73f46c6595659bdca19752215679cae12950b327cc33fae6233d0a38b98e22ea344d6611760879b05119eacc60b1d1228cc33cccb27c4389baba36929967f93f11f5196d41def354f5e6b323e276a3a8d5f178089f20e4458644cf779b1c46d073cccb438f38992b41d1132c9ea56f37bacd723dc4ade6cf08bb05664d517519e71f084accf39ec44678f7798cf1eef39a8cf0b97bbce56cb4aa3428d0a6099632d1121e32d867f956b39e91b051966f78dd5c2dcab243434493633e56cb13b8d895aaccf65895ceccf32d824ac95bee233d4a81467bacc3fa550b1b1f627cb3156952367b1108d598ab33d2acb5c826d66c108960abc44cfba1a5e45e3685042c855259b2e023ed1f11b51851bed135babda31d)
(k 9 15 0x61a8c24246e2e85519e68b08dc5d46b310ac708ba8e3645e0e4b422d668d79879a2f1f1f679a4d821173ed1f51bfc7da2f07069459f64b48d38bcc4acf341d2617e4dbfd071177c916f396b0422de631df64ac3cca363beebb11a4a543ed46699071e6bf34ca35992d25e5fd758e3fc28cfe5d5489797ef30af53a35f21f6116c779c447993683c7c1a6fb43cf395a0e930a3699e6959365f8518a31fda71783cb52b2520e41d86235e645cf920e7dcd4599f27113529683c5e364d5173e5f67f51846c949592b618c31eea37dc4445d667d9351ee6d1ee8d61c1c428f7888b11aca724cf70d68b46bcd8e31cf945d1b11a3e657251f695c44a788544656254f929e95b1d1af308dbfc3fc5d663cd17146fb1e67b63c1da6b913e9289aa8caf2a4b331e9a96854cfc2a547211467d861a8e5ac77f91b3063a10a57c6c5798f071f61072fcda54a14af8da8c5351d7d986c18b8b331c22e76a911620e5fa9f356391730d526d1f66191622e7e4956628caf8ba349f96649444b0c8b63cb5e7010d31a6af2267ba16361f31308babdf67bc6d25518c728c3f8c32cd5269a1467abc1a661bfd2f429266d05798eb30fea330c498fe52d46d38bcb60ed1))))
(br 90
(br 142
(k 9 16 0x12aa733c6793a4f451b463e33c9d2c64aab0b36790a33c58abe4b1b30c9291f9889e98d9e33e42cb11b808ab2cd9e1562cd9e2ad632b888b328e3e19e952c44c63616f1b80c8596ff27e8b93a2ac55c44af045ade42cb53832d524ac956230497a8c146b74492f2dcd68515645d471f1a25babc22dfecb80c4c2de663455e22533658ad12b2521ea688b55cf4af0559ff3d90b2d4e24660a544f952638c722ec14ac956213f2f49c929174865e60a8c9098e246a3688c18babc1fe8b90b2e0243c4f6369584ac6cb990c4487827a638da5499a2e42cb2029093e68abd9efb24e2ccc332d524842cd972b5c91109f46d66156ff33c67a55972b4845988daacb3222fb19ecb4acd46791b558b333d962ccc3186cb56aa67a2cd2f146256a91133542c6c2ce6a256cf186ad54b2e62246b324261cbc5195659c6c678cf54966cb80bdc32ca3112b745c30c9b56913609131ff25519961973149422e892b517135ba7425582b19991350c539465bb44659575b93f12a51bfe8731146255361823da556e45c5192ab75384aa6d63259482b582a5a8c569463456e274b192a6c98a465bb2e3e2a4b9153317b8fb0f795c6c4ac95aab2c16e9d4a8cb196585474314650d2ab744cc432c5ba75294ac941128b4a91b47c22d1b4692a1fc7b4ec9546d16789b33c9d9869187f274af8b88b277613459ea31a233e9e2769199ea3938a308934546cfa19234ed3f287174dc6c33d06459430a39dd5c388973e8cf4a9ecee1ecc307b18d46cf4484fac44fa5536c104c8df4f61892cd41166551d0d9ecb2ae4ee46112b10f64da558226e7e2c44eda2a31169567ade0303)
(br 103
(k 8 14 0x20f172468bb448b84f4d29528cb17f8a90a38f90fb2a5443d654a9a42a54657a7c2369510a879f552b191aac08d83d2d4643d0795883a434d20e68a968d246838a3545ff3d8dacc4a87d48491ace7a2cc959580e67d0e69555946a90953f869548579472946ace0e237217fb2c838879de2e9d89f43c1527d9ea2e2227c90a7a8b5783eac48d0959e93b2165bec11b31a7f3d4ad2a2572711a8b28d524f49e9a42e8fa7b2122bca383a356620f3b47da2f3107518a36884fa543d893952a765ac4fa04f8f695519fc459293dadd3a4a5352a479b44808d14ac7794a544189529c3eabd96b112a236712560e46c91a530968a8d1b03)
(k 9 14 0x21ecb21e57c5cd10a30f6954d81dcae3fcf6955b8d107b5ba541ec519894aa33fc0c9d8f365852cfe37c1c5b9464dbfc21e9b2dc9fa58d1295472381ccc518b728e26658a325451b45e61fea31e62556ecb0b71ed2a8b9173ce429b81c7c8b9e62acff03dab5562cd1751c4c8d946f38f84ad2a59c3c84bcc2ce42ff658599724aa3490a2644c3da6657becf343e7a7d17284ab6222db23137173cc28ccb23e87d2e47331a22dc2dd3a571ec8d4a94650cff2de272981a9c41d52196ff136f390a5e40d2a40c8b8a581835ceccb839a2a320e0a93450f6d81860a0e51c0e2e1968195f070a781b45e74b22f2f46851abc9194679c7ccb16e2dc8d518a0a9707798d11fc9b2543d9a254d575ba6aa391c0d3a0b98dcec79abc41d521f566cb9ec048b860a0e8d818c740e122354a1e71b032cff2b8389b22291aacf39f9744ed3648d5622f1f7983fcad9608fc8cf660a6c48c83ca4f6b781a7481a128d4a8ab156af0f34d8f313723137075587fb0446d370765a542bd562bd369f14a26c22f1b33aacc383861a95e608d99d570765aa455949619e6c720e0f6af79986246a71e6af65891b2ca48734a8b21ce028f9ec2c93347e6a48d173fd2ac14dc0cfab1)))
(br 86
(br 146
(br 88
(k 9 13 0xf310f4d8f33fcac3fa7c83c5c3cc3fb0cab93be445d3e24c16e3e7b5b90f2422dc7d334d9291ecff0322e938ff09f889f28bbecfe45c45d26b3878379fe87a6c1fe6716d0f4dc7c9386f27cff0cea54dcce06c109f8b82971f3dc8c3f93f0711ac10fe4d9274fa960645c5251a23f4942a948fc25663ed031f6819fe25a84a14cb1fe8fc0ebe8d15f4bc3bbfe66424a58fa6c3ccf62d95640df7277ca8c4792a3ccfb1f2529833347d0a206a512b0911ec30f34aaccfe29c41c8510f959f7114783dc0d4ec303dd0e121867b079619acfb52a8c40cfe425133fe8e10f138facd1ac711f4d87f49881c8c3c94942b045250aa54f86b23e7b23e5f10352a9c4f87f972a327e92856388f9f43f96e5253b7f8a3222819fd1f8ba348191f8b9fe11f8b9fea5a4a15663fd171033fd17609cc3da74aba6627cab63a1491907425e60de9b252b37f8b31264a606a58b9fd2ad3)
(k 9 13 0x11345c8bc3c37a1e5fc0c41e664fca59fe0632c959f68744e1ea91032cd7e4e626af25e45d2ad322e14a3d9fc8d2a606a307cd2e0665887b2d03608f30b32dc4d5e17e55be41ae2f031f28ba06f332d461a28bc1c8ba430369c7c89a2e45c69c1cfe345462bc93152cb878bf0b749c3ca30a34749897e51b0cbe28cf67f818f3137031238193ed309b818558f72169881a6cd351bfc3ce0e3fcf310e51c8e06cb8f8a31a30f13f031a6548d3688c38193e0d37fd4d2f0d3689232fd52c327c87071a644d86476560df1d10e37b0c93a7e06c11e630cab28dfe1f655c9e0e2a4b78983f90e27e4ec328c618de7f9e69b1164dade06f999a7428e26878499f28ba47131f2f357891c3d2111399be59626693be4c70639f333798d331d3f18e27d83337d855b1ca987d74878f34bd136384852f44d8ea5226c1999562232d2318e51bfc909f28bbcc32d3a1f2cb5495e639a614b8bc8cf951c4e3e1fec10873ceca3a8872dcf34ebe4439f665a97230c18b89b32ca31ee463cd1713a65be6423fd1789c7c34d4a60887b2e462dcf315269c8e9654523518ff15e69983391fecb89ca606a7))
(k 9 14 0xfb28689c0c81c7c7f87b7d889cfc45aa294cc6063eccb40df2a70fb7c8b36998eb107b7d9fe44d3f4c6069d226958ff90a2e44e0644df240c45da71322e8198e2de421fc40ec2c11965ca8cc77cbed621f2ab43c7cc4ca5a270314697c5e3e44c89b2c2a64281bec126c3549036990320695b4cc311381bec7f4d22644e06659a640d217dcec959a6ab7ba1422ea334cc17d91387860d0e06196ff44c49996fb068d5e63030ab7f845adcd3898cb25f3b7d84d9bc9f27e45df21652b60a4c459f60da8b89ade07334e851c4c87bec898fb2ae7b1113d879fe959330632ae7b0f7cb2c48d528b8a1c5c2a4d398adc28e86ff94c0d4e14f031a634d4f1324681843e76f945d036098e40d1769bed624cc275a2a30b363917518d145da6ff1a25993613b23559970f2260d1266cb390938bd0e9616f2926597038f840cfb3d93ea3132b3037aa5fecb0a98992b4c6062266f43d96305f6932ac2ae561f69f196ab8988b32dfe23e899f73932e06d37ba545195e69a1e50d2b4c42be87138188998f112bc26d8e26d824592b4c4a19a71394c0d4e31d0309f255a713099be4fe3e503518a33058e13f3b69bed6228cd31570f15645d46469a71325252e72136ff13717a1c0e3e40d1f4ac2cc28ebb03186c73e6628d49c4ad21898aeb1d218889d94f29e9a24eaf3181b4deea5))
(k 9 14 0x17e4bdee67a8c28c51c0dee1470367c6c898937d929099aba4c4da9ccf81b0422e3663845e3661c3c30e468dbfc7cc4cfb08b6797e46d870351a248987cbdd861632b46e0618681c6d3a099599867dc458e3dd1b23e7b8fb4ad6311698d309f2366318ed37dac4899037dbdc7c8c740d328bc7d46b906999eaf7d8af40c81a9c7da06cf8d91340c8190324df72921e15e9381c7c81b3d46d118e51a3e2ae660c728d6267a673b19e34d63117d8f916267c446394669c7dfe4a428d5246d66cf16613aa944d571f19e8fb461e182b10bf4ca744ea8c26451c5e961265fa64a34dc7c28ce2548934a863c4c4eafca368ca460962274c15f8bf106358e28fb4546cf81c942bdf61268b31d863dd1709dd45a28bc4c909278b8af9abed464cc45cfe9992745d4649d5e63bec26cd13f98e31c4d98f575f83b9524ad3c8ba3e9b22e67986bf1165791733ea248cc31869b4eb45470392844d8e8bb0c49e2efb1464587da4a7b187573b89328c67d5d7e17ea19461bcc3abaa4aba55370360890cb40b32ac9b3eaa642850a9909a2af0a9599214587f4853645ca797ec324e9f17e329a2cf51c0e3701))))))))))
(br 121
(br 98
(br 124
(br 126
(br 82
(k 8 17 0x15f2b1139588fa8e6624caf978a359449d766f190af266a38f82668b6695e5b2acd307d57afe5615e51c7ca597e2fda649d5f2b8a8bf29e4fa5e8b12b439174ad7e4ce5ed325ec715d9ba5e454d399a8c2dabe324cc6995e45cbe1b4922e11124da657cae1a4ae261133d8b641956af266a38fce48b8af40ca38f8ae974b2a242bd0653d3e33290a14ed038c8c329e2640ca38fcc445a064ed1f17f034e91917e7951c2d8f25fd2d460a745a848ba325fa4d03638932328ba850369849e57490f6459573f14624cde419054bda73b27695abe8cd1d5f25)
(k 9 17 0x93c65134542e633331971f22693a2a4c4fe40ccb358a92e6662fc6093a8322e5b8fdac1729d304af9391944c57a0717a892b14257cbc828d7278a81fd826b2548bb366649d0312a66a0aaf8f9bc494b9173159588b345258984fd17139b8346a299c64519171322692a5715978af28c6896ca5a2c16d463049d35c641ae9a8287d2ec564e4649ba575124a95c562e1fcaf28e3e930cb6098e13d4cd17371966f23e8b96d9a1069d31c8b93d41656d35393b2b3274cc32eb31f5492b24e1f657151193e85b45a4b3d065a54cd37c7d5e8111729ea29385b2fc53b4e5645ca78f82b28b4392ac128c2d9825cb34d399c4440c16c6549a068b4e8445172740d4e1194464e8b17f03548852965fa4d1f1062dc9c8ca4e8fc0d4624e97c64659364f48353c7c49cde205072557b3c5ca328988b5089ec64bf8186590f4b13e4fd17132fd522971713f27518a5c5c2fd420de9d5ccada6c3024d3b2740c9385c9ae2ea3a58af40d334d9332bd9626f1922a40caf52e33270932be4e9fc4c8ca4a49e264fd4b445039bc5d16b712624e1a88892abc49a2e264a52b0cd88cce2e3344f2563592a66a266f1468f13a668c73350288a7c4a62e92abe4e066cfe2eaf24e99a8e3eab))
(br 99
(k 9 13 0x44c848a74ce321465b14657d34877dc5451835c5c65c251e4bc429973753884cbc3fccd270d0658af3da354e11a3eabd462126b13b8a96ca7a32cb11a3e9093c9ed1e43484a343c8b67d0d3839fc4090a468faaf0da1ecfabf49c941ad4e1ad1e4388aafc8d0fa34cd6345172da3c87518a70bf86b443797e56cf72d903107adabd1a43c9421e76889254d5152255efb3d8aec6505454379a64fc9db4d7e1e4fa41cd146c9425e6f4deb6345170aa368f325a583cc9460b46770d4995d4443deda15f1744eba2847956c9427e5b4de2705226223478ba5e24e670d1ee5ce26125a3a4e9fc4cb615aa143c5516a524e48e0e88843cce321a298c8c68836a4cd62bc46a4d162b597138289334caf4e416e273f424539a733116344ad2fcb6f79292f4dd391a63458244d5f4b22f3f13f89a2e52c539ecfb32e47510af9792f49676f7276428cd2969b9ad263352f65cce1a1034f2fc88a7665ab493a469994d9dc649194b97a66565969dc349388b9f8cb9788b17f259dc4c48e7e2b440d364e99bee2a9f11124e4a3dd434fe264a49f893a5c962e21b3f15e3369f5b29c4f92557a7ef79191522a82ab41f51922689222ad8ad345266acd9386697c4390d7b99a6f10d466ae2b54223434c34ad3362265a7e66ab)
(br 81
(k 9 18 0x7da3f0716b52d160f768a7ca5a2e6313089975424dca74288d2746898685348b704690a9f6889345c4ca79884be9253bec3dd3f1318258a4e9dc0cfa1833313ec35cc6433d6e49a0e2929f2bdf64bc458934fc9e27091372e4afa3ccf998fb4ce464ce3f11068a7e62234cd11e27ccfb59a2850af9ebee4e0af5287d3ecd14fc8e0e88933156d114e99c45038f87dd2c27ec62e53b338ccd447d3b8391f8b8279a7071167b9a7119985787f23256abd171306b2b6ca9dc1c574ada4c5e962964668e9d03693ab9093a39f63230c9d9ae0e2349d68d348384fd7d4b51e273d22e2ae261e4fa52ab64e0cf49a14a5a8e6d296a3a741ec8ba3abc3464ea389b2fcad97d249b8cf2fe8f11849274cd3716f3dcec0f24e9ae0e2fe6f4b81c94508cf4985593f0913ed1918af41d090ad97a0f4b12657a772726f03928632129f0a124caf4593f4b14b4f9421173d57c9e2614ad109f9d95727137038fc142962614ad18f93b1ef134bca3c5c8b89b539a31f9c9234bcf7246af25e2ae47578483fa2c9f1dc8b9173f9174fa5e8522697a2e931093ec8b9792f8babe9611155868c8cabad9f69f33d1f0a4c8d17429270905ba7ccf42927310c63b86321ca924d4a1ac5694ad122cfb4f8419959f3b99c344edee2be5223c31abc9f918fb998bf19e85116a11360b98cd2d16af14a465253e8cf1a69324aa545cee5e09f2d95652ab444849a2c49a7e7a15e4f96cab56c4c5689e30d3e2bc27ca592ceca6d2517190a693a9330cad4fbee4e26c8895e91a5293bec57c362e2669d13b295ee6302faacfa9f0ad99c5e3f15)
(br 153
(k 9 16 0xcb45c547b98630e2aad0de55a2e2c42ae4af788865cae2b4d065c269632d2f4593b1571f1060a69f23d57110459bd865586f22d9e33d1ecb7bc342a49b29d9e4654d5753e27c4be32255f68b0cba58ad8f89513eb17d9fe2a22a9b0fea7162232888fa8153b3c3fa0645adc1ac3ec8b344ba812222062aadac87322d7216c1a25b4a91a6b2b6129f9e8a71062da7c4f89fa7c9fa4e7a13e3786ecb97a2c2a4d220d4b3dd4a4f4f7292b1849fe1ac126a4ae2a33c9fb28ab8f9074349ec6413f4f4f62b3b4588fc544ee2a24e1b4b14e47d6f3d3f852a6cc323eab26a92c244d5569d852aae3f0d7b91929627c4db0def2519e182569ac175725b4f89b5bcf6069d14d2760e2763242465c1ca68589524fd35ef119289d9974f25e9b0a6ac62265cac29a439fd6229ab14fbeca79964ec662a0de4f861cd64b0909b24e5e4fc644f92629b4f4fd0a9d92f65c5455824e7eb13f843aad1e0fab14fc467a2a4444d2498956589d9972f3dd529f12688911478abd3d3f26a88bdd0a65aac919265cac43dd3e3de224fcb152ca4cbd26a586b4c5c9968183fade122dc2049f24cfe27da6b1116478d33588b40aac1fd6222d02ad88845a7c83a94838698e645a0622ab9a8ab0a50eeb14d8b11829f659174ad267f0ad26d118ba2c27c935289319642a7d62444a490b1755b4e1acd)
(br 63
(k 9 14 0x15a44eca9314aa121a8a893456273b25654852cad9b111155690544e9a2dca7113ac95784a7e7a2274d5492524a8aa541a47d8a895d5e133d18622d6e27d2b47e2a47e4b130ad4f94e5b987054e87d94944516b722684a6a44d1f82a7d9b27068a9536256a5538424da4f51556d653e2c468a959a15a9f30c16e3ea54e90923f11116658cb8393f88911296cb84c941373b32e4a32e5626ccb8fc5422e768889b8f93730ccf65c3552f718684830d5aa6bdc3dedb4b9286194ef72fc5696e53cf491a3f0514f829ee5f89f30cb7256bfa5c953a204a5196b709bcf612b166c0c22e2627e3e2b69da7e4621b5195865c8c9ccae060ad41d171313f23125a3915a7cac22e4a8ac5e961dc4fc1413f2545e9622a817da4c494a7afa064f9ec2c256c554d3c94e8b9383de765045f9ee7f2509f7ba063ee7f2328e5269e53d4781852d3c45d1dee13b0927afb0e22da2e7f2b1252d889a7cf620aad2970744d1611c4aa26529bc45a12204ad9296e5627b153349e99aad7dc9ed213f868fb9ec8c81a7e9cc7c828fb44e7b27117a589b9f826d029fa08a5538a52c54b24cbf3dc9484911213479a9131033d3dca691a3eac449d4ba393aa59294b19e3ed273f868939259fcf4528951c5274782caef623e27e265b1134f9ec1dc9f91b2c828a55389f1ec4152a414e29384caeaeaf20619a82cad2345c22a814465691a9d3e414468794eabb252469d9f6222c10f7b6a342fe769d95c540c15fced11958a791a2f0d52845e1b2313f30ca78889b94f57848a78286594e8d27f3d19653d362a24c85254a732e1b2b014d426db690d276a7a354a4450319ccb1974f05d216f73b3e888cdc4ad274784c9562d3)
(br 54
(k 9 14 0x14d27ac11052552549855c163e9d19a2f892dbd3e1f69f4992b6790d44427e5692c4ed22133d1420d682a7e769d1023794a5351124d564f53ecd93a2c5f8b12fd4b92884afc4d63f051a28494f345092dcf58227cbf49429e3223ebf16e539e6f73d0a795a468f87947e4b054e852cc51f11652cd4459a213f2784cf59b0305faad420ba9b27c4e4faab8f85fc94cf0f645a7cc381868a129b1119ea6a9f21a14281cd54a1ec9b4fa9d821a48532c95d346594e61c3467956538ab849873513647d115588f6589fc453b40ccbb4c95522c4a5103446129f1164ad2384aad9af724a23c9f9187351c930cd4793e162a7a78715fd46568b89f21a9316250996435254f527092329d8b165c565e1254fc8c4294265cbc4590313e8532ea32b7b84f956850fb8aa848aa2e932563dcb192c467e26cab4bc55865a9e5e5f1035292b559bc294a16189fc8c9ec9c4467e7bcad568f1ee49d2f5388acad0d162425433d14f19ac88ccdc8aa332f1f727b787dc550d25e7bc95524653f22a84cbc4164a849157dc9d269f22a8c89daa64abfb48a7042cad5620a86cad4e6f232bf2624ae1288909868a78ca7eaed3)
(k 9 14 0x1265399c5387b4f9cc5589f818ab338ab1ee9f39b343dd4e4d586a91261266f5594e2c486aa4669199e8a786a153ed312b0e31f558a527cf621b2b53833a549592b9a9234ae1a7184abc436564f52589892d2c67cac22e2695d1c7d9094145f93d4ac36564ac4097e56a7b2589cfd5e4944793e57a7f23049c367f2b6989ec249ec64428ad54c960613b5793b4ec9427d3a4252557c8c27d82294cd4593a2352522c46a9ea3c255f2b7b84fcf455a34204a12369a254a12041277384a367a24a8156abc56aa415ef72562a15f3d4961227c9ea4aaf899134960a9d085344b1849099aa0acd9388f99e4fa74424d14f891a3e95aac44e1268a7d9a11f689869f23e1029f89aad3af716e34526049b049d9ecacc34fc0c086a7b0995aacde1272b5f891c2511435194fb4c32e3e8987b99f1519a9e8bbcae2a1bccf5060b1f09d5c9071944cfa2529ec4c4d5eea399e414389524ad1d272b84abeae5b)))))))
(br 88
(br 134
(br 166
(k 9 15 0xa73494b5d21495a2e53b044d94e91a563bb4c53885174a5928c329e56a914e49497b0ca75493b0f71fd36495273f136538fb29d272f699b43dcda3f9371ef2f4ad5248d2b4bda64bd230ff2b57d5c8d8cb7b841aa44993717196a70eefb5783d99649cbd2b48c528f75d1f62058653a1429cbe3dc935f8a74f9b5a69106939827df6539a422e959a672a53f8419967f122f722267a9c7b90ec35489797e8bd2455936499dc279115faa42a46d2227da14d21b489488fb4454a9f69ccc8d91b8891b5794f4bcaf15e69a3625e6318269a96669f7d88892646c8dcbe3240d36a953911266979dc4de370361a8c4888f27c935c895956af26655c462e2fc4ad3369a7c489123fabdf64bd4f25e6519652ab2ad26f190fe3d91e27c8f2bd272b53b1c26c4d8f746d7e22e819ca329f11148d46a93487ba0c8710e1ed36479d43dcaf3d91e8104154841a7cd227c8f8ca16b231d0309f3dc6c1ed0232c7b88bdc418813dabd22b5)
(br 155
(k 8 14 0x27c5393ec12a48f95988ad427244a7d9a0a5a8c4552257110894fa576d609233061229ca8a769b0a4d06da84885acad461aa6367f27e14ea915947ad646424a72d5830313e19e614d82ea229b32d5242488a9d82505594456af727e2f8a514ac15395944488a9430a12c15f888cfc26ca788b043c86353c8c526222b6b2a53f8fb2d62926933622c115b23139564c27dcfc1ec8cab25b309f61535114e7dd6499d2622a54fb4c3f8a0a24529033f91b47c8ca0b0488b3d52272652b49691b7da1289109222fb44b04236b588b3c818898d8fb5051199909ab93b3ec47c6cd24251b42c8d3ea303dc442262e95a4e7e0fead25aa324c7d9ed4a0ff3b3ec53a7e849ec4f9095453347b2e461464991269424439263da9582c7)
(br 67
(k 8 13 0x2a6664893d57014e936516b5942a3e16b5988cfc849121a5096095209f3494ac10891e536cd2a419723b2c26667f09b41ccf2964a8490929d8220cab5489fd2440d0433d0b59152acc456af70c10ee8894f1733f2da166622e8494ec10c329eb29fa14da13f2317f070c342cfd222570745c6090b4f112445362949344672216b33f3fb4c9192399891b3d073a891a6d07928b59d855e26479a4852d699a768d9f7111394cc7dcecb6a54f8559f7072127d8c3233ba8c3d9334bd2b4ed822aca51828ba4a930a92e64a5855924b5195c467e24c56d662a4fd471f665ccc889f6659fe46c7)
(br 45
(k 9 14 0xb59fc94295119f842452923499fafe4b132761599cc4427e2a255834119e4556b3ba792511e4acb46340c9694a6099e77a38af21261a44acad482a83259fc6c26cd331caf7da1219f590955791f471478d9599fc456b2b27e4fc51b3cc1a38c113b5497284c568225a699eea517e4fb044787f2368fa79eecf0a5549733f88ccca08bf88891295392e4529229c91533ca55494e4a16f3f1829fa7254d045fa728c9531110a6789b9fd656b1f08d498914262a1264db35096082b65a9ca96b22721535152666a50cd2967299b049ca92accfe23170b94fa5a2b448a6c4898e530a695ae4244a54f89b67aa64a09f8d95e63d3c2a536638cf57cfdf62034946427c8f28e82a95a84654b515242bd221464da44cda4953418b8579a66389b51cb45794f51e369fbec57a369fad6b223c2bc8fa3cb41dc8926e933f028d0a56d1e5a9fd643f91b28cc7478c12b53e57d061323)
(k 9 14 0x1259da944795e4954655d1c92a324b525a8c8c10228d4b259cc1415e77468c72e85aabd0223c69946639dc63b2c5cabe47411362052314ea54885d16a7b4a91b17f2f1466396b2347d644ed332731f1733f4889f28cb944851a3c5ca25560f69123c895a8ad99653ce457ae51b1125a1f73d4b6464644952709978678a72d64749147898b59dce60a5249fa563ee77514b428df66993b41ce6221069f1f693079b08bb150519dc73489171a6fb4991f070d34ad1b8b9860eea331caf25a7f7da96b22bc8ba4d1115a88cb43b95e1dd4611196a24fe1dcf2a50ab32d8e1969f6990311e3c83cc6d2220d127751841a9428f2d8ba255f2311e225392f8791cc34caf95956775c846b1ca32127f1417da447992857a443fa4c3fa7d970716a1fd5725e9da0d5e51b3c1dc4fb2cfe399461cc959fc7949b06f232c730e6a7266205969f16a578c72bd1a4a912ab0a53b91a3ec3bae512a30d618f23658a355a3c518bf6392f6990734d9655a4ec645)))))
(br 99
(br 150
(k 8 12 0x6694a792726d2335d20e5289320cdaa922648e0b490da4687fa8c9308aa8f1149cacb622241d5b51914d60db111fe4555c5c5489f20e17f25ada4cda48c92cfc89d6cb656e6e32c479265b21ca612c92a4c4f915224c149cac9ca4a56aac3ba222474f818c1aeb2c8b090cd84a2a4560229b1514f81c8e0e4dc5f4ee32304cd17e6588555856d2546305274189849cac56d466b09383aae2e2a489a0624c36a963248ca554d3491a0ea4907247493c8931eca3c8e1305929f41fe7b20d5b0c17f8ab5fd1cae17c7728c9f9fe830e641a7ca79fe10a539fa1e6608a4553f5590eff10ebf14a4fe229f3584b27f1122616e7eff294fefb)
(k 9 14 0x11342428556ff12b84a4c3355624e5656c4415641b36220f73ec0c7bc469a7b22244455894d759709a7836b2c89a1288aac81a227b9583dcff1ed1a2850332cdb5d163539ef4d8c8ff44d174441ed1e4fc0d0956c8c2bdf62bc938ba264ec7fa2f2907d29e334d818bf464b90daa988a94519264ed290d68d08f94ab455b348a13e47926b913f94a328111e244a5358ab13ecb3eaa69b070a4cae220ab83a5713202538a72275d3ec8e7244d072b44fcc19597e83ad49595aa7948c103dce646235832b8485592624c95c44f73f0f236949519a63da94818a765a022ad3b0f6af1463dc0c27cfe53b2cfb230ab24e7f0792c14306529284fd3bb6d451a17e8cca6ba494126c194a564ad5d9d8a323c93929f452493a52af7da4a8ca568d2267da564264aad2d84cd2b42a4a7d1963ed2b88a347d8fb42596ad4382064a2148350c5c50ad42850a449594654915ea140bec52519488a75ca34928cb7d848b2c8553ab495a5e09383a0295c5c99a5e95a9c9988c9129f1fcbf9dbeda64ed2f14f2b7b855c5c5653e55ad45ca92fb9f9b4496925252549880a0e929ec93aac9fa92fb172a4a4b2b5792514fb0a4b2b1272fa4b496590720ea92e51905b7d9234adef499d9f69b15))
(br 129
(k 9 15 0xf667a4626c9560c7d071233063ea71a6c309f608608f69532d6a618c133d23539292672383c4413e51ae4679828313760cccfa618699826d5389f29c23e6e48ccf53c6ca6abcc15ac648dab219e182952d9593066f2b8889b9b483a565309222306322032346448ca53f92348860cdc8351d6454947112b2a686d2549baa623333e8831ad1b05b8f8c19ba6e2e06728d833712b918a96784d93f332029ba8d825b1823584ac465644440533a7c8d964584880a8c519b43f93751aa5872d2929c88f26c931119ea7c60a549b9b612618c10db4d5383fb2c5395e4f53e7b09cc8e6e224cf2da9a8f5a85ad245aca63f0509fb4cbf1972348835a3c919ec91a6d6a1a66d10748d9620d9a5493f41da67f12634c919ce360c72365a4448cd641a8c8a1266b26c8896a7b13da789f34ca32a6a32309f489293f99a4b5520da54d3d46a59b8b489b2fc9f5489f26d6a6d0fe5187f5b8a90fe7b4782d67e6d2b4a791ecd4fc8c4f99a13e6d51952a508323c41a7d6a5491951b3cb60cd2d50236ca45196a32d5d16426c931ec8357a045f99e6d48c64b189fa787f27e9f2fcda23c9f3d849cf748c64772fd9e4a53352d2416b0733ca52e84f9ac9b20ca7368cb13e6d2945f8b6cf3eaa69b25)
(br 139
(k 8 11 0xd329a91a8c2ada71f29a5354a26cab234cd5360eaf1a62964f112524a64a4cc2055f29468a32851f1469291a2b294becbaafae827cb6d3292a3569011f46d2e449df695d243f90740499d25a6244b557a044ac3ec9622a9a6c54548959f69326c2d936cd126618889f71b4daa4fe14afb1f6932229b1f6498b74da455e12b5928e8fa447fa227d909252acbed2a7f0833b8c14a9114fccda61f48924622723a0a22750adbec7d9b6b2a511336a0e2947d22aad9b5f74d0d6559f653460a9a44e22a5a888fd6c359114dcdd132227f82dbed4a833a9070ab83d34a592aa5472d)
(k 9 15 0x2fcd305b2ea229b9d9f480d34359074792641c52c453647c7724c20d3e5592641c69c45374d36834c5b4dced1f2bd1109b9d95e26e234d3ec94609139d913888c14461217e4da44338a66d14a9399e1ac9b2ae227d9291310e5593725618d34cc9b9fc3fa66c17dcb45662aa686d8894d9387b66893a673729d8209fcf6228abec3ac248993388a0a2233392888cce12cd07b348a119b1184ad4fe25a16e4acd14d8aa4ab57b83fb2c244fa7d85d1f56b4d0ea7d844c259a224812e96d5e053bee9b1528291c24409092944494a7d14acda4884a66cb27aa736c44928911b54e4551148e13056989b0fa84afc252aca6e367b96c9491b3de0a49d1b3de4a20a27e60d66132723e889431b9ead43f9962d5560c19ea5b111114b51260c249194a28e498eb0960c14849f64a64b152dabc929594a491cb5258487f21d298a8932942d87d424fecb0cb24e12c182b4d2a0d39d9f432d6a32c699eea736853c443f91ecb0d365cecfb4d069cec2dabc67b2d113e8af11ecb44c3dcd36595f0727e698939f55f11a6c9491a0e16d82424c30da6787f60beeb2495132266592733e4b07a69371265b2ac7d87f61c6ca69510fb5b51cb6af2b6a3b4cb0a333388cb5532b)))))
(br 82
(br 97
(k 9 16 0x8b46d250bf8dbf50d082b463653525252fd8b897ccc53559a7a8e97c6e1aa3146898acc5c3bd253522e89a923dc7da32a39aa253e28e7bc648287ba2eb2691463b9168986845c4cf71ee8292520a7f20a8b34b4c9490d44d12224ee25249116232899f49236d3471122a4c94d2a36883bafc9aa7ef707f899ee8b0fe3dd3e710fe1574d4dd1645c5fa448922cb622e8ca0e46e034d22f251c4eea354cb427d7e7ba844357e1fd3e3dd1617f3349c96cdc224b9458b936c5c8da8e1fc8b1726d9b8bf53e670d518459fc4d53333c9f21a969dd12459373fa8c92a5a20d379a855907331573f4de1af713392a6e408929dd220e26b19c774493334d06545253fafd531110d4d48ca9b257b85cc360a1ac8f1029b117436b2949fd7e136f70b624a22622674dafd5224a94c14358febf04593f378c81b6966b26e4af76984e9ac33e4e99a361014962e6ba596c53e3621a929ac1e64a9b99afc5f91e3f886a326ba587f8dcdd4703)
(br 79
(br 136
(k 8 16 0x34ccd106af0f638a44899ee66a8419a812269ba566da68899b4959692d8691723e95bf53525b5520e4dc8238c3672116cd2264cc89a4a95a668b6694c519dc9b13f1f71b1a73348afe926912234d7e2bcc78988d8d73306b20d167d88399b0546435357bc6410d3dcd643636a3998af236a38b8c7226af23699a8df64dd053dd1345a246393320a7bb1d162373508acd4fa45cdb4d27622f519ba66fd1170d51ae434d1b11b519ac9b8b851afc8303f99b4cfa34d132fc8d94999a8df605d93a765466e99a8d133dd16a9)
(br 154
(k 8 14 0x1ec2325b21a8ca4a7d9ed22d30f73d87b698a145b1c38a72448d30f6458b6f78ca74408f73885a64a7b24a809068b3ecd28c82d917173ed12af20622d8eb910e18e4ccb73b207255f89b22dee2bcf724ce21ee9b07d92b4caea2cbaa905cc347bc64da4e8d31fc2db1e2e1ee5b126c70cd349527f6881066986a32d30cd349fc3de3e809392a4b9868bf106f78c96e660cd86d442e58f150fe21c5d1ad8f010d62850e66ccd16c11195f97221a8c90d464895fc6c3b90d464b62257e6b9984ce32929ac92c6cfa2337315b969ac0ef490d77386a6eadc6e2e4651f0513b883a332d304f7349ac4e91f82891cb53b47e1a5b23e1dc9699a6986c6da22e501232838ec4dcd24cd1b49d171128ccdcb66b08946606579174648ba66a7c54d2834593b0fe1feb699cb422e8cc0515a5a664564e9311544abdf6a3)
(k 9 16 0x44d1f22f392064dd338bc648c83ece32b838fb0fe6386951b462648e061828f851cde67192665091f7e8e21c5a21367f22c83609a42d8fb418fd306261465b1f6519ace2a98bcb444d162fd2d7d8fb08cd74f645cbc7ba268ca0e7dced8e2e4fb9591f1532d12d7d9fb498bc541faa92e6ba4b5f6274690e2a9688a7a7f2d1468fa5ad129e4618e1a546d11a657becaea5a092654988357a2e5e22cd346c1a6519c5532d47c7d9163793f4e4b641abe2f0d202898a720253c0c53c4e6210353a2f5122e81c0632080a2e071b44c4ad033dd167dc644e4d28c9124e460c64da3eeb610751d6495d26671720228c8b8387ba24a49a626404f78cb449990744da210751ccc418834dd461262da8e27518b87ecdc8ca0d011471345aa65a206a344c81b340aa8163946142c7369033453a2968da0701206f748c645198eb90fe5185b4e8519dc93146808a38996c359ee51c0cda14622c7f34cec69a4caf1ef032eaa64a0d64dc947e8ba8b093358f620e8c9f5259d92540507297134585fd25f6c715e22492aa65a2fe931722644d1229e32a4892b3d520b650a2d732b8a93334cc718f1318ebf1015bd33459a2a31a2f71ee519dc11b134cd160c1459acbf6387dafda622e7dcdc7d86545cbc359167dccd46930b64197e29d257bc0c679173ee261172f519257babe1b4d172293152030d21a4e52b899735d45863d2495a1a81ce4b953881a7634caf28e9269146b99290d1832d11b51d244b54951a25a305)))
(br 151
(k 9 15 0x1529b09d68a1a4344eb444d50d9986f9292d435a2a94dbdc2fca73489b8b892a1a8b9f6bf22a8292b7ea1aa74a8690259f46f34a6c93548a9034a6c93548934eccc83a0a24ca18c8d20d29b24d526d11b829f68690d53a45a2d30d18ca2a4ce1a33c67bf4a48d143677334d886b4c369faa153a2c494ee46e3e20f2d4588ccb5f626677069318eefb1263dc93ac8b79ee5f1068f13cd28b869332b6436664cc11d0d549acd32d11649df6930ce3b90f1f8b88717e7b2769ba9619df624a9a91f074142f91eacc35a655d7e93232549060f71b20a86d5d7e772ae9d8da416ba4959a29b194d4536028288b89d25179696925b59869a5a2a307dbf52625a8a9fb5911b126fb7eca441a062e1a4418f35907b3ed46770fb418a73ecf6818688322e7da4d522b4b195d4569b0d1261e47d906695661aa306f20e1a252651bc8322bf516af087518d10de1e51a3b925344972b4990d18c0d1adcb468ced4669232869054e43cc354e435398ba4a25a9117e435a66d1a646a5a6768a4cd6464479a4af0c11e632869154650d57a9c498810a67957c9413b488d32d8c88925a6986b44f61fa8aa1ad328407bcacf24b0a7b9a266323abc8aa661a68aa56c14992b7b90d24c4358269359bd16c7)
(br 70
(k 9 17 0xc108b1fe0ad31113f83051692c1449913112dabc898af668d30b6af4a9494b43fc4448abd16139524d23c9fc4e4be41abc3c8fb4a453e5b1144a554717292a7899a2c98a928ca9e29f1936a8c95a5949669197b8af22e53ca7c6516a3202448a78cbdc4c652a4b366a126af1a69529a6993629a8b20d5ef712b26e9226e52cd0da52c36d34f2a39288b29298a3ea723e3de7207b16c9b8fd24f226cad949732582c0c4160629dee3dc7f608a70de5587953a04956987914e899ee1ecf2810892da555e11744a5546083519ef1910544d82690d63b8a34060629d5e52d1349849d744debea3cb60a7926633cdab945c3422dee4d54619c9d0dad308b66ccc69a4440d9e8fa8e52414117295bb3426e52c111744e5a4066a82836d36320ff1f20682b3c8f94a8cd209e4b51f8ba06a344b4452ccd8b8f78c95b3ec8b346260f225635c0d2d7bc647ba2636ae64a292a323222e9313232f78a923495152064995f4b27e57c4cf78690d12583a1b390fb57a243690745ae4359fe304af51857c94a77bc666a1131520e4cd3b7f8af7da8c928ff8c8ff8ad2c4b468d352583b344591e296937f845c1d5f139482ae66929843f889d1c81579728b1eea713351a2666bee222e52b20e9586f948af24cf25cc945360e57d4f1bc4a64aa4abe562bb3f2be268b22622e6e2ac7b24c8b95a9c2baff1826994b460ac7)
(br 61
(k 8 13 0x1faa72fccd0d328caf348f25c87f2bd4e2569f9fcaf7d87f2aca72263c9563792b44cb6af45c342bc8ba783ca8c418f23dd42af9287f8de6d12afd2bc3dcda9d53c0c4dcb98691517e439ef1920e0ff1195a2e9e4dc95a548ca22f712b869e54e11c6f12b8cafc8299a223197b8af3dd7e8105b1be9682ae4499054355e29e06799290d0fe435155fcec22487358bf3fcb42257e6694eaf08996a7233444afe7f117db1c29c66aacbf8d88cb0450a9c8d91260afdee2747f13aa7818819fc8faac47ef641c8fc367ebf69881a77290a714e6982c8c4b4d22fd130d10d1232d5f92d7bc658e236819fc8989d9de36bf12996a6a829194e61a81c7d46d1)
(br 178
(k 8 14 0x45bf44d86994d7f2511608b96a8df735126518c1274609bd362029bc6c26ea396867a9ea37ec65163f54e28c7b8771ac8351c64458d70723635afc519529b92c0c66889a2c44d16fb9691312744d17197eb1c8187ba2644d03519b69a2061fc8b206a394c959a227290a3418a345c643de321ef19929826d20e94b365ad10bf51936558f734cc737820635a36915fd2451ae43dcee5f93634ca6a992855b1c95538d30939fabc194ee7f31df6334f711e36922d3126c709b54ab27f13b7b91f6998296a8da224b3f1259fc4c7d8ca51c5bcfc52d1e3fd3cb64fd571b296669ef3306f2e87f33d46535115b91b60cdd170d)
(k 9 14 0x81c649cc5c638fb0af2ea2e56274fd8bc5446e664ad1946d1628c8b31df6116c1689034ccfb10647b46462627f24d1509363a375b1a62ad471f4ce2f2d26e958af7d9a2126c727e9cabe2e12b81a5b4745c344a91751857beeba23e579475d0bf28e069d08b959a222e06cd928c740c638ee52c4546d471722c22d8efb182d19683f95e6994f2bd172b22ac713653917030c72bcd34a8ab6697e52ca5d3d47177eca4959339292b22d9a19a7ba2c899ee6d1465798e45a54929f61ee9b28cfa45aa65a0cd2fd272b17e698a32a66e9b12b4fd33a48a396bec698fb19b2b44cb62a299db66e8b7e88f20c53a4a7da4c7ba6c3350628e99b34f72da2e1b112066383f95f0d137039286995e3fc344dc0cc75382da6292a5b0d057d1c5cbdccf2dcac6399f3745866c944ac51c7c51cdeba2aca366ca4305364594631d572d68c14698cd578d324a23c7795abe1a28c4993646d467d2564da9e061468f20c9294c23cf755946266a33dd367d5481e4cd2fd272b0671dd26ab146fb638a327f131053362228e2a4fe26c707f24d335193f8983fca53366c5c494ba82925669370be7916c99a0d470308da57478288da7f1189c342be562be1a20e06f7458548f708381a8cda66c94136419b6070d2361fe2e46e0a1fe2631c89a2ea3232d35f8489dc8920c8b2267f6688b7bcb5a34d)))))))
(br 130
(br 79
(br 92
(k 8 12 0x669831123f27066b3e2222b3f49a2cf70c68f9236786f22a8f96d26af13a2851116b1f8d9272445087d88ad5162569329e84a4a46d2b5ab3c20d6b1f578889ac88d6c4592784a4a9347d473515e1dc932be960f6b50d28892b235268b9f8959bd117b82dd11459865b24688ad6370d24a98939494accc52b7b867c9435c6c3066e304b52dcac28cfa5396b239e92b32e3f0321a4552744d232993144cca4fcc13dc24c6f3e89346c565632cf724e0ec7)
(k 9 16 0xb516acd19e91256a7a4a2073d4ad071ac57a06cf5aa042468aab58e22d9a3dc47d2b9fc0d6a0fe4596acd50941444810b65196e51488b516a66a8427eb748a342856a22c60b1e267ea0672591a25185b3f55e29c4ad9eaf3451a2568b2fc7eabc539a2c7508d30f629936af11b51afd2211f8acd48d89b8f91523eadcfe57110fa4fd3646cf768c8d6a46d2f24c405259f98283cd48da2683869d6e571113f5794e5ac8e7226f1b4ac57895c54ab13ac133d174f0ab3f53a48983410a16392231caecad822ac4ada6cb0f6658be45c0d3aa7142c30e291a2627e53010dee7b9fafc9f9829b8f84ac544dd16cf1364a90227e433dc6d335427b0f68a88b679c429cda9e93ac195ad4508fd4898207f3de771b27a7bc8c07d9f9edee1033d60c7d6ad1ac9a4819032b64dc8c26cbf9ab3c26d6a5fcfe4a2bc5a97e36911679c488a3e5616a57cac49afe262565d0f72b56a16a69669ec5697e27b2b2fd6a226ab15acb2b68acad8e6d12b5a82ecad5ecf50865cd491c0c32d3a2551a26b577b89d25a95236b62b4b5142a70dacb13faca22959ecac8892627e2369693445164f55e56d8f1360867a4e89a4c6793124e8dcf582a108d6099f2d68c2434857b2cfa3fc45c444dc8b51cd45791124d170da08cb40c88b4c88a0686a26a3618c140d131565693f44d5f2b8488b2368f860cb6465b91349a8da289))
(k 9 15 0x494da225fa691fe8f93f3fd1f2d8ff7e9ec1b4fd3486d46b4c11a892d9faaf11e7f833bdd968f9072255eb513a47d3f6995e0f644cfd1624af73348fa7ed304997e7e8b3694653c7babd1f0445168d5c902564d33f5ac3423e8d3993f4591b4fd6a0d32d08d9fa4c469573f5593cc7da624693a0e8f2fd1f51b4412729408f20f2953d88985f9fe889ee5653cd19187183a5448e6227ed189a5683a84d21a2444d73f24689a5683abc27ed189894cfe0e0f27b1119fa12969b656ff46b1c8f913a5889a2e7e22636112a368889a468fabd1b1139fa368b04db34c18d9073051651b44968d19192392836c243fb4465916a798894a6c98b2e3f0346adc5c88b538690fe8d5785f9ed6a1729d2bca317246d5e0d31b51a2c28e36a71022e48915e813d91a12aaf28c8da2cd2b58685a916a329c931254ad5e5394624a95abc95a9d03771461bd5e256895a84e9952b539ec458849728b5b9250f665d3d090813d9169157946244a3539354e53d1298fa2422c7b5794f2b5aa360646ca70672365bab8fea108b1ee061ed42b512f47c50c6c8dc0cf62477b24e8da2c3dc0cd218c9385b8da2c9285b5367a536630346a8da2cf13f33e22658ad25ea33b92b2568901fe7b92a455a2849b5a844974495fe2e96e6d4ecfc9a8da86cc44584d5728b4e946cf8184fd3181a5aad1352de5a49d1b17f135093781a8da2c3))
(br 136
(br 79
(br 64
(k 8 13 0xad9fc4cbf11917e41956a9a6bdc24b330e6699f57e494489b48d119a69f5ef3523e0fb499592a31c3eb4d7e495ef1523e23e6623e3655d3720f338c88b159349831b1139faaeaf14e5fb4e5629caf266c1159348bf8cad6073d16a254bf232f70892a637132a91356c9bbdc1f71b899ee7f1a75718254ccc46ad4d221c952fc8dc4c3dbdd230d26e99a3e5652a2324fccfacc6c8cc0c4febeaba732b9e84ae3693b041f6569ea3f3f89bf42672b9e83de7a9594c559dc8d99e60afc3d85f9173345d8267966922568b1fa9a8af4cd1b86ad436a0e60c5e72cd)
(br 70
(k 7 10 0x1090da83b3428c6b9e9496690d5253f7b8a31ac6d41e2691122398f78a8c31cc8b839032271b3dc7bb348b1eec736ae4213133dd8e3dc2b4b68dc4d5e11b8b9f6619a49a8fba4a267d1357da270951a244e49e9ee89d24d211734d259a12a89cb53522b4925634d378dcf61246cb50d6659b4358fb499cc35a2d72c1)
(br 46
(k 8 14 0x524d33d5aa1416b2b46e12950256073dac85aafd1308b5a95f3d23e99bf4d222b4913f55caf95a6b3d848a4c948b9164de373566a843048babcaa3ecc31f6930ada676722d4689c5cd21358da573d848a4a6aa31fa89abcfa09da6f358d87e9a49b9f50999a8d7e890fd3e8736098e2367b20c7d0f71ce7a955a93946d5e30507246839f47b8c135986137adcd50d8da2546b912b8a8fd9992523e55d1f56e373522a8fcec7e8869fa6bb3ccc86933b3cdd460cf9bd5c9aa763f66f1b2b68f9091f64b3f14d4290e46d0d9b8893890934e4b335f91b27f1f8982ae921164d9574d9fc94839370fb25a6cd499855ccd8645c35eea9)
(br 58
(k 8 14 0x152b51ee6d15e52546206a35c8d32fd220f73d95f492e56a1ac5cc6c8d9a72b1225cab24a9462d4d70336cf45188cbde6a56489a7b09368890c135c252a45d3f20626f3356e2ea32b23eafc4fe4af727f1354cb44f5121ef2d09e81cf6120c184cf6922fcf727e8bc4c4fe672554ab41f48da661acbf9f99e91a493d4a85197f3317ecf54bf42bca37d81067f134585f93b7ba266914629d0e35853b3e3759548f72fcab8b52fca99f9ef731ee5f8f75a94e6b0b534cbfa495248e3215f3d2fcf744d131b4893d0aa45ccc6396b3f3dc48d465ac6d730d12a2fe9202dab4959ec242fd2a0b65956d25822068da672b43416e5683cd572cd)
(k 9 14 0x257150a311b519b6073d2d6aba32256b24dc9bc5c7ba261ad7f3f54cb428d335ca5a2bd1b20f039eb3444a668fa7a225826792b8abf45d539564ada3e999198dc8c5a97f074883ec8b46d46b72bcbf2e5130d2468d892a26a92266d1254dd5228c9536c0e5a24b03668266872fdf689cfdfa2373d0fb46e9f2d15244aae3ee5a224b7334304b68b8dcdc48854c6d166182bc8b8997e892545faa5f73f20ea792a46c8b3067a2a4893057e4b4bf19e60aa5ee2e59b3386d945f9ee9b8a33de2a4ccf783899909ad8fabf2b68cbde5a18256d3b4ce0ea3182bf20ead93fb1854c94b59dbde1a26f1b06d5cc5443c1c23635ad5733f09bc6cdac19e8ab1ec5cd0f073059b351122fc45c4c899ee5fa44aa30c44c6c8dc4c8da66bf26629e36f742835c4c4dc44c4c8342a8c95a66bf7e8618b929e375922e2e5f63ee362e48961a8c4fd1649d462258e3ee37130ab458912a54e2a586106a95abdcda226a32bc5785a93336cd546b90ab32e0e44c55bdcda28cf72fd9ea93e85191b4cd16b917e5aa4424cab8b8554591b5aa859b4d)))))
(k 9 15 0x25a7ecfc96a36224a99fc348394f91a7ec712a2542ea2c2eb1d1241c892268fa46839d5534112d3f67e2549f9f6a927e8b8692341c5f93f89a258e22c41d6a9505f3f55e639075aa0447a7e4fc8f86a2a4348b14645a1c9994645d360ea912a2bca32d61a256fd17e7b8f74fe270d6387ba26af17c8f45a26826911b5a88b2545a9168919a458af3dd6a8186866a058e7b11b5a91616c44ad55e0894aa8c918d383b362e15e5aa244588b5aae61a14641dee899a441dee89c244ae46103259f88183b358e8d0fd334d21a4cd3f52a3f4cd40845c4c495154aa8c1173f92b351a11b57ae45195e4fd1345a242bc8b44a048d92d3044ac6d4620495578c14cc55cfd166911622d2a5188b89a361a2fca314e9516a4ed1b5197e669a43067a22d1b51840c959a8d81adc46d521464f54f031fa4965a29e1aa93a87dcb47d97efd17e8d8cd5789516acd45cac22e5a32d2b928a72d42da2d0713d65c96cb030955785aa2c95539522bc45a8ca726e2fc8b99a4aa9b2c34d229c66ad45194e2556b0d0a32d907033db3c27f13458bf6988dd3d463dc4feb2899ee8b1074788bab2ab112ad9f97ed320e2fd1267a8e1a08969ab4a70cf508b54d94ef71424dafc2d97e2246d9ba8e06156f71162adee870f78a9127f0839a5464d455cfdeeff24a26c7f21e5610aa326c878389a97512bf08b9b937519374fd2b26ea33dd0e1024ad373fa6c875fb3d52c3))
(br 70
(br 154
(k 9 15 0xd331c32da6465314597c3dcd29c87bb1e32849b42564dbde2a117079c8458819f5ee5f8c91b40e12b50a29f84dbdc7bc65098a88ca060e20c7132c849f73f44abc45cd1449333449991628e2e5a9a3490b58691780ce4d28c8a794653d378ca575d4c43fa66adc6c80880c0c93345466b84b04304b52d849c2436b058e0b6935786b3ec7d99a0d70960a4ce612680b042867e8733516b90fa465294588b2061ad269f84850c25a2206425a2a32721f6320e30384a7d6a20286a1281a2c1270968a8d4e0e22d4894fa067d20e81883ce5197ba449492981b341c51628c5b274714fc255e2bc57a548a8af24e1a8b0b54a99b030cd2d893398953355e0d6668e5169f5cb3c27d034e8f740c40cdad3538cb1367bc0c3de069f5a898a0e67c0cd151b0c5a8894545ac1d5e16a9520e2bd12a32469882fb4c40abe0ecd8b85f2d4a312aaf0b5579ee8106d6995eb9868f71a651a3c368f783a12448cd22caf5ccfd3e27e94bfc8c97c3de630719a8a9298384d8ca048aa1a4c51941c57c369615f295193f7ba258e13d84a74a5b1cb51297f81a58f29838639ee12cd112988cd286460ce8f27e0e13f078fa8da2ab)
(k 9 14 0xf696c4c96c1c2555e1829f96c248f8ad2fa0e41c4ac0581296225474947e2a2dc5f226c11135b851d25096087d95b89a8d129f16e30489579073048951a565b170897d891912ab2b4c18493f12b1783856a24adb047f912ab898ff15656c4c3c9730792860c2483ae444cb6659497da244fd1344aae2ac703fe925f1ed07928ad0cd8088fa8cc789a0eab15b51a0289a0eb796b4448cb717c7b4e5221445a8ee2de725f25a28d2648e9221c459a2a344d6ec13489c97c63cc42455e15e8b51adcf2126126a35591351c93578ab5a8af1a2a35b9a43b85198e71304ad2de5a28d27314485595e71246498a35b9447b0b79689f24689a36b7578c72bca349a242bc38a4d162373d254a344d6ec18488fa7c3053ef7156d316e266c149a2c899ee48d1fab87b488f72556aaf19630526c75cc34578d311283a2aaf558af28c41d5eb514215d5aa555f1514f8398220ea34acb62e46446696a30b54a93b52d472508b5b883ade4acd095848955a923538af24a84a8c57946b516a52d46a7678a71095a9ac9ba8d873d818a30b72aca78dbfd1327e608a3679270919a47d8228d9e19ea361c0c55822e66b76696a2ada64249dc1d1f45d4616a9511f36b348f99ea381c9455909266cd5b8c333c67c8c4259e9311f81add472d6893f089a261283abc849073459a2862a0fb191263ec4ccd96bfd8f29))
(br 64
(k 9 17 0xcd4ccb519ac722efd0ba274af15eb53364a3467a34517226c7a692b31c44c5dfa6919a5a91f334b522cd36898e7b19a3343ed5efd0c19e99ad117e66845d2c5b7ec0cd2b725e25e8b20eaf9587fcf5a2334bf0b6fd0cd5794e7b81b3c1faa91fa8b1fa4557ed350996152cf0a74e8d73d16a2b67abf81b0c21aaf7b857c359a29c5090d65ad432dee2d516a910d5aabe5e2a4892022249fad61a2262a2d45aa760e6916a334b56888b274af334b58688aa54cd639ed562bc8b880a0f3345aa48a8f78cad43ed5e2b2690bf34c656b3d01a56a8b196c734e5e13640516464a97da151f1a6cb4387d96b1b304d35f88cd253b14e5ac0c5ae3292cf4464d298d75ee6d0cb6389157836c1d1533d520f6f720e8b13d3dcf645c0c454f7458f638abd6a7d0ab2fe024490723e918ab83c067220f0125e7b9035f93383c955240c5b2d45f91f7b8dc699eed18ca7419687255a60d33de3e65a755634c3f8fb69916872063eda6bf08fa76539294e40d16f7548f74fd5e232f71167ba143dd163dcf7032bc2f8da608bf3d9a56b0d23681a0e345492243b99f3986b353e262a9464236cf4547b8cf2fe3699c35521ef0d5ad244f96a2a49999e9d2d50e2d49d13a36b4d7e22a6d275eea1099bde0e16a41ccf54bde1acb09d5a9312368c86f86aa46593eb57b835a7c274ba41d0a9b5fc0d8735)
(k 7 13 0x11f41d3f34489a0ec71124a9072b483a267ea258e688639472d262fd54d0434cb522ea33684797e7f9b69a9e8a310751aa480a261c60ec7968d1668c70bad249544c5dfa6904ac1d8e2d4c7689ec448fd4a8892444594e950fd16a6d5199a29d2a6981860cf481b35a2b725a2b4b516abf262838ff0dabf44a8e06284ad688ff3f5034fc4fe5a8929a26c8722ca396c1d52c3))))))))
(br 102
(br 88
(br 134
(k 9 14 0xfb18e7b1f29314a3ed268308524e12b31234e87dbe526cb24abe8ea20f251327cc7c519f232d3323829f40caa34784b93a4c92d062749f65964638f94254622ef924b095982128b9966e7dbe49949816e669f1f29365ab448d0a5a9238294a8911e4cdee4b95e23c979b9052d6921467b95f392cb0905b7bd264a2aaf93043fc0cf7246af65897102af1d467c943ec143ee7244a94b58088bc24f922e57926892cb252d42bcf74ca9305112a5b691d09d2ce3b252464de22750cf55c7f1f2a33e87f28d33052664ccf930a94b5a8a6c5794b4cd1b8b8ad0b66584796e36852468ec9612206cb112518854950581a0d3229e770fea30eeaf7d884a7e2469f57a0c9b206895aadc1d45192e859e8a324c5ca5e6626c2167e999332f88922e95a4ccb3fbe4da2028f9f28e8ad3a90b55111525f68ba949cc150245c4d96f4f2bc2b3178390560c7cac89b25cb73a89d42a0a2dc9392cfcee4152519692a2e196f948e12650a549499c5e924dccb49612ad0ee84a24415594467e49505919057c9f53ed3)
(br 146
(k 9 15 0x24eab26c83a8c83936af23a4ce2215f88ccd1b3dd360932d956f71967f9390914b11698d34062e27f1146c444b24cabc5cadc274fe2e45957c9c0f6ff0fa4cc467e52b4e429f16e16e49cdc2e932d34d92926e4450f69136b50935089f56851c25293e89b5ad34f61643f89b7b9ec4da045b8cb2dc3eb4d3e47c849329f09fd35427f4d9b646057e9a9b3f8a6a6d3f2313e1369f919064fcaf69c442b5964dadc20d5fa4aa29487b15e4fb2c3ea6c3ea0e9a8183856d24568b54dca54a0815088d49cfaa30b7a58b79da0d9f0316e4d8871ec9b48c830499956e4d99c19e77468772b56e47d365b8184f91a4d9b4a48b95251a22249cfd0352536917b832c7b4ad423ece45694b83d2451e5651e93091361fecb95883b2c91a0e7b26c2d9367d2463c8b6ada4bdc2b416cb23c9f69252d5194826e9b370654096f4b84c0cfe206a4d2c8da06a4a128d08720c8fa1572b7292524b246c9c8191ba4a129b51acc2d90614a8f7d89f0f68f0ca297013d8af95a4caa1266599491a0e59865acd267d0b665966ad0a5499076592b25620e29d45fecb59a84fe206659473dd5f2325284acc94a93070599ddfe3ed09328b39592b3fe0ea10f759947578b349ae51ac7)
(k 9 15 0xb31f684be484a0642491a65f2750a4c2566426064ccfb90889a64fb24e34d263ed6f097ca14b51666394a28c599fcc718e81a564dad43dd4795c260a474d322e90c1c5998e4dccb8ec2424ec74853228e67cae1305aa859c24939a624e3fc25662648ec26068524e4d8419972713e9b81ad67aa12567c8839032ce128bd245b9f68bbe65a8e890c1c8984bbe427d97039ea6428d1e44cfe63beeca1464d9a7173ed4a166639492ccc78bcb45b9a631df71d069c5e0e7dc8432e3a4b62e1fd661972763c243ee423ee261472d8b8b725aa4a26659fe12f9aa83f9a68907ba6cd3a49f34f2427ca6494947958f744e930982ab45b90369841adc7cb4e222362164eb32ca4ae230308593be612484f91f285047d46b30b632be56e69d563a40cb331c486832734c81927639f25547cc7e429918e3e49f0b3469a65b11ac795c260ab91050fe49e93095987b32c4863afb2928e8b582c9d8e53434e3634e474108a36891cb440c750b0923633c7f2bc9f9186526c894863ab58186516624cb744a147d936a52d62f01)))
(br 103
(br 124
(k 7 14 0x93c25662128ea15055b8fb4255e8923e1f6af2de0e4ccfb3f42fd3245a667dcf6229513360811238cd49595bdd6626b2f47c3ecfe4b8b72b579335bc341f4276570909ad5c7b484913f50699819277b886cec55c9384cacfb4b905206a4cd50d2764ae071d10781c844f92f11459052573514b20a8d95909257059396d213f55eb9)
(br 89
(k 8 13 0x83ca49a8694ac4423f7ba497286c14828b98885ccae3a444a58688ea0286c0c294b98684dc16031b0b98e9354151d46caeba8b1421fa9f40905468811654894305476721436547440cf717f3f49e2282d24d21ec7e9468d1117b8a4add353f6360d2b73f48d81a448da0652d033f93f20ef70f646c0ed211b3551a86524444d5272dd3b0515e45882a2d222bdfa8d5cc945c85264a9590593a84d20e30d49413693c464a26d278289f9aa85020a194c944e949a793640e6295c14494e24f495c954222c2dabd733546c242e44883950c14f6545271433d43424a7f49d43050949124acad431d3482250151881ca5114a892a027124a7f509ed02203051731115106988cf5013f9fa814f81fc7192a1a692254a40d491c4950a39ea2457ae4a492981c051ab5)
(k 9 16 0x4041a60e8e9f689112495053ed0714b0150abc41d1d15f014489ec450541c82a3b0150ad47e89d5b8ea2bc578b2c952669828a11d62227afd41c4f67e7ec4532b916e4d5297ea0226c5aa8c4a56e8b1f6af8389fa648d9f61167dadeca6911b4c97241cbf5a9ee2216b0108b998b78d95efb8e826d5f071731d05796b3d8ec46569524a494b98489515f2524ab9888bf24aaf2d446ae60a132af13244482a85015a9115cc9c5796a44572fd90909254a11424493284859212a11429992abc4493228612bf21215f074452a1ed42b50a12569309318e56af8488b8391f829514f422cc67588ae66a9f10145841535448994acc42128d2866b0712a52c05460e241c9406d20ce3254cc741fe3aa127c23a719d91f29efd8da8d7e20c4591f51906a1116950a7c751684c044a87b4187b0f6a35083da432b4cc955e26452c048da248ea3695132296024a5111ff1d4a869475128b5b91d26a4a5424d50544d2446a3a5084c8d3114752b3d1112fcd2848952865229707146bf4cc9423444bf6522263b015a88b1ec418837ea7c425268d022d3f079aa7a1a47b24e9f92c442764a4c51649491cc5354fc143296e7f8999d8959fa9f3d92b4949985b95c244e92a99499213f47e9fe8313a4f96d171d5cc0c8491212a9b3f5322241fca34aa654a47422509409333541425df61a5164ca958248d2b10940932449092249938cd441444a13354086f4ca6c44a2222cfb2254a25d32fd57891c1511474164719793e164579c53217f1d15e7b44cd427c7b0595fa643da266a27a6926622fd5a83da5c2d96aaf0ba16cea9f25e3d93e126af2642d6369f88bf572264519162368b1f646d1765889a49f845a24ca11b4c9dc5a91b13d3295abc756f0d)))
(br 123
(br 82
(k 8 14 0x25663cb4266571d113a8be4476067c8c7458818777cafc89b1d33311165a85ac7607010af949394f88ea6b392225aa562364d97e83a866b2959826ca1aa2a59fd66578699a57f29095906699371d5fa660608d4a94356895a3543290ad459562b483a22713da658f25060994713483dab5324485fa6456a2df22644c96a7116a899a87cb04999848b0955fa6444ad53609b4f98444a4abf69c3417e47d1b59cd61a17f3125b4d21b354483db1c9a8b2c944da6b0d3dafd32089a6a6ab39c81067f34d7e1fd6669236839133f91b4d9a67b08ddb48fc9444cfe40dfe7b599828d9489ac1d1316617e9b1373face3f050abcd57e898b32669ca6e3e05b8faccbf96c35f2d1)
(br 85
(k 8 13 0x11342469ca4236133513f849ff1d12a5ca9a254b98ea0a274a1047a06124ca566a9f091105474e2b59f93e414814d9091169517280c14b492325172808c2b5468911114246740a541225ac949a71116135391ff694a64a3fe12a19aacc2664a1dd3144c988358c2ff92cac98a4b0746b1c3493213e7e41d1e42482a3a7927e13caf38a65362228eae5a70d095a3e99a44d311f4fc8f9a9c61a5692341d11057d024ca36264cc8d88cf434e7b1d29eaba62266221b5332460f3511f4fd334d9a70d4a84467a8d2228e92b86b4c93c1572f9)
(k 9 14 0x9b113415a27b0d35f90d3e59663ae413d3fb2df226ecb26e1a688cb6383f93669cf40de5fbe4fe4458f2d098c0da71d4a85f9ec9b34c3dc440dad35f98f1d9287f1b47b1370d3444d89b137a89fd96f90f665b1e0aad21a4366a41c83a4b03045a567af907b5f8df0d3f92507b83a464521a929c58eaf2528e90941e6a475352460f6951728d83cf45790748d365fc9606116658889c4f725639590f6bf0cb2c9125fcd4838bf0e3594467e9b86ad4254a15795b0b72b1131b5987d25459a84d15a87ca3a92868a460ab9125368d148acc928999ea029592b68ad4425662cc56972415a25bb4892ae6660fa40acc8b1327b5a9564e1427b22c3d91341525a8ab420cd21013da86124cad43b8d24052512a50a02b53d8aba9709202b521a4351321b357c92b52e0ad12daccfe24a5b22c306827ca220de4ca563a1ac93928459a295a4e0ab92025c9a2b516a344b51a2c13585329695c24b512da08b5a68ff4064a293012260a415099ab44b6b3469110954963a88a0aad6991109992cd4309130512aad1254069a12b84b04b6af09acdc828289852a80c8e1216c3fa8416692910c2799292511216e030568acc848509114acf4838a19fc950d4cad5369f)))
(br 128
(k 9 14 0x17c8905f12a895b8895a9255cc0c1ac5aa256e207255cb444f4fd4a93d5a8792e43c972d192acc3f52a5a85abf4ea2d45aacc5ab451a12a5ac0c254b5819a2751224e8fd4a9a4494b581966183032cd2a1672568a356f291fa6984ba54a122e21612895781fd432524e7ea556649d59424752129560903344a15a8609d43293f4abf417445a4e0622da28d5c8cb4b49fc7c48e7e7b1173451aff1024a88b22e90a548fb4572d35581bcf2953444f9a21a3234fd2ab905f9fca34e8a1a7eabc24b94287f0fd3c95784a0446ca35f9a52ab3117267032af0d429173448d4ab0445902146b322d0a27c90abc45a8cea1a48d0fe6f146d10d28b4a88d0af51a056a895bc7423ed38682d52e24d173f27f275993f6392d16a4891b1f24e5c91a93688114ee305170d07f0779fbfd16b30898e8b32369b28d1ad15b88dcfc60cdc304b986d3c24eb34891243573410b3488935090d31cf224222e7eb75cc94214b250972b516e1fd665a9822dcc14488dadc4fcc149c9d72d14fc14929026088b31c469033d9fd421674349c1fd1ab712e5f87f4db05a24a4459f6a4b1c99a4a22d338ec0c9c9299282dccb598ec5c15f171fafbacc34f223b0343427d7e2dcbf8198e86ccc90a1a81c949c90dac82be9e5fbf6522bcb32fcff146459963b1716e5f8af8b899ade1a1ac7f63bec2ce0a27f0d0e25b87b55cff1dac8b349c2fd464588b3fade52d13488b3eca4c5c4f89f8b85ba2cc77dc8431e92d114968c141fcbf2dda23460a48446c5dfb2920663a2e2bcc77d9160f6c72056a50c68d349092afd94c7512a5)
(br 78
(k 9 13 0x81c149548459a0ea1065a66067ca6a2dd2b3d09fc150959a2e093c155a937c86592ab716e3fafe073122e1365bc6caf1fca35989917e5996e9116ea381c9420ed35f881a6c819fe3fc92c0cfeb32064d8f940da6bf529252fd56d11722ce4216f1b0894fb4e1a2b426d6e89819351662e53f053e89aa3ab30a381ca42dc8d4fae64a40c4d92341ca555b4e2e1a72b0973f96f0d0ad494cb8187f2de1a810fa1accb44890b2d5a28d729f4c8599fc8d34cab0b9698bf519569913628cd322469ca57e23a8959a95a249d030fe415567d0bf958d62e4bf518a355a648ea1b170b32ae4e818ab51b45f31f13249cd34f84d5a23e55a9f04d8ee717c869a648b869e163a9a88ba6cd386be5a2a560886a7c688a33f8d169a648681c4ab8ea6483a072968a957e24a28cbf25e6a712341ff1d689f2d31039a88fa07357c848e072519681a3e8390792cd51a9f5c91d0953493f072628fc5c304b62351d4951612a92c75364c52523f1d65c0c2250a1a6b92ae9917e891a64ab04a58ec34459f69e95a1173d5c88b8688fa5b0d529650f24509b81cf4229a71d11f288fb22c8b0d4abe56f33)
(br 73
(k 9 14 0x1664f4fd57a546096645d0912b1d4157ea114a4248ec0cd3aa96d3f4d382ab47fa06848d382b447c9a22ce06254cb84a2f3115a31da2346a2112c716660b451a3444a9a34b5b9170abaca959ebe4d193c4c818a318eab2b48184edfe26e073f68adcda31cad2bcf62bd1711d5fc0c2857ec707f34d7ed152911256fd22e1fd7e7f8a1344fd9fc0caf142284955f884a35a2c759c948882bd4a60c4656224c11465789fbf5a6958b8890ab4b8b96989557cfc25e7e6995ea5057946994a89728cd33bb061a1414757e34d729911252894a351d60a6e06254a12b45095e56a940c33345cf25691123a88a6b1750b0416e3a4d62e1a6b72bcad14626b572db06828920a415120ab354152e45d82b94f888a1a49e0a9709b2961a829177eabc95c0d662fc86b05271fa2957e599724144fe0ab955a5c2e4bfad9312955614b0d13f0560a8c5f894a3459c75370314628d4a4fc8290d4167eab06d2260b5b5b935474448358ca2f9148d9882faae7f055c90326afd14b0d09f0bf3fad93f4ed2b5cc1582d368857cfc82c9c4dc0c93a066f156939461373d1569513663121568e25c9213f52b2b5789b81a642556e0ee9728c518554ba7d7228c4fae4ad09b5295a5189f4bc3583330c1569468184aa6cab57c5c3f89f2cd2b09fc1572ab4b860cec8baad4617e9b81b45f31f)
(k 8 13 0x4aabc7c8c60bf3b8bf8bd6cd63450d40e36a315ecb04d4ae7ca8d7e40d6a434f921a9557a6c6888ba5451b44d245cd1469211214c91a0a346a565b031470da08a0c0cd18291715e51c342cd97038e83446f8195e9b0256826f26606cb7cadc578d1519662d49a96ab310551b451a15e81acc9b22e8695768a8e3a2fc1a2bf81a6c34606b30bf4c89b8b8bf68a8caf7ca941825ccd4f918237d051720a4163620b1b519a6d12d8991a23452e45e06b30faad8abade5a26482b458220b4113268cd636a33585996e5049960c0cd30994aabd3640c81c74578af5ccd44754117257cd606f90ad2e6060b7355255e6987cd5d21a0c15969f)))))))
(br 90
(br 88
(br 134
(k 9 15 0x639975915e65c241378da8d3e7d17e8f84cc8c815789965964518f65f8a38b891bec8ec458e890cb2c83ea2e5b2bd12095d1d5e89638af0678f6af2cce4990fa4ac247b8c78888f81839a0439b1d5e89afa348f8cb3f97e4fd1514152583231ee57983114a888bdc8894ac14fa6c21d462fccf4ec528f76399e14667d35128397f494283eb3e3e27e67d64469474112584a8e28c8326def4d8188ed9c61a0623d2e4ac329133363cfc6788ea26a31b0c38d9564dbde22425030fe47b1c3f91e67bdd96a924610699678855284fc6cc7256f724617e5e29e56af26f032564dc40cadee23e0617c2fa3d8ecb19632cc71968125ea5b788f18e65abc6395ebfa391b2bc3d9070367cee9a4bd372067b82fdac6360a047b88530666a529699c8e3a31c40cfac123e9194795867a3e8332e76af19e99a8e8f84aeb2cf5394d5666f1b2a254666f788c6413e83254b64ec9f98311359f6658889ce360651a53ec111f32a9c9b0fe46d9e8fa254620c16c464b6c141cec51c6c8093f999598fa6c67b2e0620c52cfb4188f65a044843296d064da555eb7)
(k 9 14 0x10105d1f69284a022bcf70fa4ea9b2b8ca7c225093f890975362bd175b91145d1a9511a3dca688f65cae3232e02a91524ac87468659fd4224e549f6024ad331833b1835d05f5785f659429dd3632c711f8198e26c9f31cfa2229b2dc8d4a84453646a1226d5e8d860a064e9511a27f233fd364264e2dc8921499112c18fc0e7a1329f31e030522e24e9527e560ff2b6389b11a4cd1b22257cfd364264e9517e4fcff23657bed2b2112153881659274fc4ec7d2b039e849e7e2866ec723e1825b57c5c4c8449534f50c67a7f3d2dc0c44885549232064fb3c5095f3f4cc8602266973dc999ee9f45c809ee30465bde6ea6b1c7b9823dcc1809961966d2053a32ca7a68a14ed8f038cc74889425f8b726c2bcf74fd366927a2deda990af44536678af3dc8399f2765cac46d37174a816d36f712b93888cae32cf4f827e7f3ec4414a7d8893b47e3623e486229b7bafccf1099592b9394d11e67cadeecb548a10fe9b23c23d021365b93c53e127f2be461fcaf83b2c5b8831ac9b8384e95e7b8f7a5a0c1fd529b52afc3d8af6586b29a94a04b7a586b32e461526508f8ca84519f4b623d7e4fcb5a77271963297f43107102f7a5a771941b3e065b4a51225290950d344648ca3c990da52aa4ca294419b5420f73f49c91aa52b1d2528494929b099391d15e7b9479da074d8c93b40ccb549f41edee1563d9655e153076585599657cad074aa358f25))
(br 103
(br 142
(k 9 17 0x27a5fc944497f010f72fe4a22e02a90f76585fc9501465461970129699c651615e2fe3eb94f40b73388c945085b2bd7217e5b548bf25445a84af4cc043ee6625eafa594b7bc653e2e4a912a15e89519ee8d2324497e465eea524a8083dbdca35091b579969959cd42bc22265ccc6bb0a2d7228422cd24ca567a1fab90855faa49e88da157e9912a5994b50d168980c8450911222715c85fc64464712e88c974fa5fa844d5113d91145ae53e1fc6585d50a2c2e48982abc578996583d974bf50bdd661968b08b5cc84bf09765bdd522522e6b30523e65bfc8a9129ec452b2b27628c95578952fc60a8c4ab2c8889565a2e662cc53d16598d33b12aaf1464f52a5f9359bc463615e65a766f15e2a49965cd44dd521328f99c442a5358da5622ca99da95ee46c2357222d52484b34c859916a52dcd33b47c5c8b91c5321d55222ca9255131108b4aabe7f0d09d09d4793e53ae4a992a1a2a60214e7d254a11233fd1ab99e84a9352a5ee1ef3b52ec32516e32d530d152529434fd33010953497248c24eafa7e8b4aadd333d32905045cd4a217cfa54c347b9464f51a29e9ec8cb74c94b014484c9526b0d7010b74193f598a935cecab8a53f69e0feb39fc6d7e1eecb1ee9e8a322c45bde674b132608609ad4616c6b5fcee3212a8b27f1f2b29a88b53d4d8c952f70b3a96a992a33292ae264fe4d55993895224b0ae51b3d95c0c7e852a2c9728e1a28e3e17e51c245fbfc4ae4e28d6f05508bf2dd3f0a55f8a54bcec4685493a8d2eacc294c19d93d8da8c4feb2174957f9ec295064b8be53c52ced2b152495194054b4b2d9421fe9fca4ac96f3d34a2e06d1)
(br 130
(k 9 13 0x4049594383a847eae4a1a9280a244e9fa1166927e525ee9aa4e7b0af22d968d95a542fdfa4950123e50964388bf50c248f91b8891b57ae66a1f4950da3e9279ea845793d9391ab995a7ca69fa32e862e4838b965a345ca7c32e4e8db0e6a13e57c0457c7e7e1968d1eea5c1d1f0fa9a82bc92894685c9131f7ec6e9252c3dbdc4f9873509f1ed3a928c39ec9c8f9962243d8deb957a3656b307ea26921ec55d12cb9e9290c394a84a6a248d1124f88961cf49389d9a86198e7a0ba7fa473d46ae6562729d0b94698657d3f3d14b4f91a59c5788d84d7d279ea532b2daa78c395afe4b032369584f90a81996812c9392462fe3751349232072b12b81846d8d592fe37355c88fa367b2368d0f645a364d6574f0b322e3695a7e2567b30e6b6d44c345191a4f91b3d8869a4b99085193f1b9e8a5a57092567ec84235ef230fd3d93e46c6e9227d2b46c3493e8b06d3f9ed4228c27c7ea5cf62ccaca7d471b8f9273f47b1439284bae495c267a2872594a3606d1)
(br 134
(k 9 16 0x1ee8b27e22a45aa432bf5199da7c4ae06c311614645c6cf72be321471b2bc57a2dfb2f059afe364ad1bab87ecbc54a7c1528b9797e7b8f72a28aa7c7ea332f519a6762468d88397a8c4ae32f716645a255e4644653a690eaa917e469868981d345f9ee2fc1c6123ebdd0246d0311b54a8c8190abf3dc5fab22029ecec7b16e0608759116a90e309429194ad5e8112a8489557a653e46c8dd5c8dc7c255322734f1f7590a331c2502af21256532cb9793317f1b2362fe570309d7b933266a8ab2f74cb2d862e4892644f9326b2928f99657cbc22d962e4892655e95057a04fa236af40e1252a8c4ae124ed2b46d5e46d194ae062a51965bdd1b351666589e8ea87254f74587ea325f9a43f5128c9f48d92e9092a5fae41724c92a5fc6dfa1ee51a04998cd64f60bf1ee579f503191fa1f4718c9a47eab2990a33e8a33dea2a91ee11b7e9a67a17f1b22caf3dceab94f9330b99e94f4fd37ac844cdd464d44f96645cddee5fc6c3f9165452e5fcad8711)
(br 126
(k 8 10 0x117212430111b11669276af90c6407122642af8cd3423e8dd256612b3d15e4094b0190ca459a7e4ed3e11ab908d5c91f54c062a49446b447dabc5985b2fd3f1f8dcd418646cf6521172790865236bf4a64a1522fd3f351125fca63e13a8b30c4fcec5967628e4f4d14b43841d1c7fd2d465fca6330313e3489d9f6819a459a06899e83dacc9097e9f1358d88b4de42fb5c85fc6c49d3b08345ccd4646e7a5fc0e3311)
(k 9 17 0x1528cbfc95899a2e9257c1c909ee5f85fced433de321a246d7f650c3258d6f754c0c27632849194265e4e44055e81c6440cfaa927a1fc715793d27607094f8a11ee4653a54b2c2848c9f67a808bf4ec0d8622c83a022a4bf1743dcd67d1729d81a7c52c95afe06c35291f32c1ee868097f03116424b92447b8187b59a5e166cb17f03618a12448195eb915e50c253f3d15e2cd962cccb1ec9f30c61afe069d4c8459ef071a30911b51c7c3e972212f75992aaf232296b383b2c53c8493b07a588ca444aa648da7e4a84135ae67a13254c1c52e0e95c24a58b332ebe4ce9f197bc0d1b3505f8af212cb7b8f7465327b21283a32690a5525ee65b0c80a123de3283a3566065bde562fe7e69196c31668f9968d5490714aa12371f6890924450d065fa96106bf2771950ca9b29a4a193fa59ec5fa96c3296266a1a96f78c895d360e5254d50d4b68a360729206909192e5ee206bf0d25ca3248d52f73e90304f9d573210c327e6642606bf030cfa81818a55987d4f88b32d52f7a68912e48191659a645b9038c9a47b8b39fa067b1424ca32c3172424fe8ca7e7b111724ad5d8ca0220f49276a90f75990790854a2cb395ae4116af4ee4295c669a49417f3f92a32b34841f4955785d10e5fd35422ccc352865bdc7bc649546cae521522858615e1b4459f543192e53ea51099e87ba5e4fabc4f91b61a863213e7d17484a1602810518e259abcfa15e7bc64598a357c243eaa6024a4a94a832d1687255728d9a92b2422a521958a3838fb4ad1b5f8873dc8fafc4397f2baed249527e9592b90828cd24f9865d17e7b9f5532514a4a8a55987d4f8f713e3dd867d54ae45096e27e125ccf62315)))))
(br 123
(br 82
(k 9 13 0x12126a50c44db643010a6ae6422da7b23652d1095d36424d60229b21040abe9b2b2da27c8b5796d5089f8fcd6331523e2a65631ca9485030654c85fa155335809334ad03103a5cd6331d09126ca15f826cd261afe0620e5f9c4a1639352cd2122250b1c1031da5a8609d1ad7e81a6c0e321371d0f6b31660febf81b0c50a3ac74c829a889ad3e0967f14d819ae3abf17e3f83fd354b81b0d52256b306b88b1c236870328627d11a6c84459034191f40c8ac44d6a95c84688d5488d94cec546531f01ee871911aa9a6c0da32529a2228ea654d565362bd1f4ec8f91f998b99dc744c9125cc46a209f9dc849788d1465c9a67681d345450a8fa071d13e2fc65a8913115492b4bc61667112231d1724444e91230ceb039b8af97d363211b9da3ed120617f1d88a245f9829911aac869236768fa061ac751868988aa42f91622d122074d3a92f2bd1f8ac666b0d)
(br 97
(k 8 15 0x11924a9a8599732582d2431e4a31ca1c860a24b3f8e92520a7d0993046326d3e205673d27492827d375b80c766aa10829bebe4765e7f91d1198aa0f3554892a267f26aff59b2c56927416929ea3215654cfc4cd52bf02ddac2dd6e7e9f13e408d24c9372fd527f92c444cc93a66a5a9f018e90726e2049ba9f35a5acc1fc549ae973f92c0c54a6a13e598c71b8288dd048dc149fc74a587199a3a2fcb326e4a2fe373581883a2c4de267f05f1bd172f6588caa33717f331122a4b92671da8cfe230d)
(k 9 15 0xa32063486b12a9b838f6bf24281952cb1074599623450e0665a22ad3db1c4e865a0eca1725fcf49d348af31c3695abf3d91131ccb2bd1ab3061225965f8cb2e6421365f8c16588d5ccf525818bf0f6568af46a24579963da75662b42b64a8d63c14578cb4d89b5f89b44c5f9365095e65c064215acb5491911f233044dcfe0632c80a327b2028b6385f2fcaf1fe17cd62fd12630be44d5e17dfe26a895f9ecad8b949501a088fcd52ba888b4a69e2be9640ca19f95d671d2320beb326c9ac058227611f3581a227b22d8e1533b28c10b1d35acc304b3a08b38ea6c8c93f9a93f9d9594d63e44d1b889ed7e26c23d3b3511e3fd45010de4b966a90fe8c9522a31f59d65970d0d1548b35c8b98a897304818688d18240c353221325404a693a9ec645490960c348ca124ec8cc7e1ad113b47d093693a0d259212c186a648c884a5484c05824650968a366a2648d2a4a6c644c92b8c8a3548991d536bf0a15644ac267a4261a136998087b11a9b8cb04234b648c9fc7c9f8a9466470335895c54ff45ae63a0f7234d456a0e8d0ad2867a86a02c10c21333b4acc6bf09ea5690d664eb90a14ae121d53d185272b23e9fc84859a0f3548e928d34b443a8993084252b3d435016089190dac9a50968a6e0a153252b483c3519212a4a1a8cb044ca124944cc353624a6b549338cafc11b5149d193588d27a3acfd0745516b988a7c16725888952cc9f82a3a4451d8c91f4fc8f95f2b09ec7c8fcfd3388c351a23f1d09f2353f92a3a4fc4f91f3386c45522a5192328d0ad1c4a992854cce1a8cc4420d1a23a9a9f6324748d44abd8e4348ea1aa912920a8ec9c44cd52a225532b0a99284493246cd6a27facc0f646abc46bfe5699b1d96ab)))
(br 128
(br 130
(k 7 11 0x11d23a61a2c2c93227f1f2bd72264b990a7c8f8afa5861d26365048d2969f30c61a3b219384cabd1f17e57a3e8904fa5e3e6b1fe7eb311622c7f9f8bf26cb78d84fc6c4c9733f8f99617e9911ab911659a255f0d24e2349f8d8235565b93e5b9f8b942b446193218729264c24bd235c859196993f94f3464ec7)
(k 9 16 0x34468adcc318e5b8c161bf4618ab30dfa47c65a3e7b1033e9fa4249d5f884a15a29f1f64493a8190765b0e6a810b3548d140d7245e2a24459aa489206d17e8af27f1f08568a7c81b0c2f912b7868d11668b88981bf65232caf02ec0caf5c835c2440cd6b960a7c5994b3050781b0e6a8d2065f972284af20f212cc83a46598f64f986a0c0e7a47caf32c5986b83c0d1a2bc59b2d3a2cc48859c7d72851869aa844a8b35fabc23f593588dafe7e4d583037e85caae46e3e850bf8da3e26e470317eaf0d6cb206254bf8b8a31ac4dc0caf32e46172a3172bf8fcd61a9913e6184f987034e8a92e51a30c40da28d948b9186468b94ecd62a18e8b97730607192364595e4c8bf47c5fc0d73210bf50863afd5e30cbf81ca414257cbc9f30e2e2e62a2352f0a35ca7e3f357e92f30c2157eb91163452f47c4fab3034392f25f1f183032bd4615f154fc5cb057f3586a946589731ccb40d860a344aa4d15b881cf4a13446893540cd160c6460a4e30632b90da28cbf4baa53e3450314b4ed66346471917ea923e31d96ab0cb44adc4e88f5184fccd7e4f533818972cd96c340860a8c8512aaf06b86b2c0bab93053e2dd2a09f60d3ca7d2d47034691f1036889f5c89b5493a226a93f974116b931d0a819ac4484f93b59d44c13463e0ff4b13e3fd3e0657a8c358fd2dcfe3449da9626c9d99c0ca12063220c8190a6b206429fd5213b4fe06831522a4d6855c9331671b2bcc740c4d8f73f44afd4a2e49b2cca32542cd826b12131eb61ad6618f372cd821ac3f9ec9b9fafc639364a88f8aeff1fd4640cc72066386f19d66890f67f5fa8424259a252a26c7b07b1bd12b35fabc9088b2cd0335b2d331d))
(br 83
(k 8 12 0x22b1111a88846c6e3eb32364351d0b38daa3054bb4425d2a59b2c4169e445fec7142415a2214a149d822cc828d134a2250b04fe22299b045092b88c55162664451d0c67ec167ac181850882cae231563a7c45a1a8190d11b054748d89b81c8da23f51d2328ea0b031038eb4434a0a11f519a63b0d60adc4589f40e32226829a497c661a2532506534c348922640cc135c658e12f8d9219391199a2c3d86b45b1c8fc0d72434a111b8289786c7c94a1a8e846a3b2982c0da2a5)
(k 9 13 0x5ca64a512a658a55fca42352a548529ec8d95e8d59c445592e578af9789b1ec9ea268d888bf2e49f8b3344a98d95eab0695191ab7a0c3449e562de7e46d3f868a0ae4a8aaca52369faa28d598a5196b78190d2dc2ce369f93f7eaada3051a2435669588ba8cbf306669385bb060626cbf17ea5136b712e57aae7f1d20a475058f89557846acc952a62212b1112aaf638af15ec765851a7e579172145d0d5b9050d216e54c4cad40a8445b2c82a7a5fc45862a45facc46e1a19c8bc6d52236bf59a8caf21a29285445728b1112188f21e7e1ed5e1ad16c752821d16c72fd250d30d22e474cb54865d061ab70d25490544e121494455a869430960a7c4d444a9505a487dab4848bf54c96222cca965b0cff150a559859b0d422cc59a955e2565ba5457acd9668832d125b8fd41d873d34451d463591d5fc642fd4a32d6e618c3081618b34cafcae30c68a953f13220586bf358bf55416e61afe7f5d0c39fa2f4b3fc960601c6de8b28d3eb905facd86a12bc2dd1623566cb8a841d7228cbf929358ca7c295725b93622cb927d4613ea35fc3461a841076196e8b9084c9fc45cbe1acb0ac921b2a963248c30e6a94c1c345469089f2325cb0d7ea592891a3452d3428d1a12b2dae53e618494d6995fcd61a27c86c84951195298234646a30d695936bf8ec0e6617f0332c5184b9acde2bca33dacc5c9024741192f9ed46b9598b92b30d1035993651c75a2a512a5992929489a344aa2651c75a2ab04aa6c91b2e06b70d19c90d2b5323f45f9a3350c15197f1d8c852c145292128cbf9a8899ee3a56535829c41ee3a5660a0b68352bf42d90627b0325cd68d5ca7e3e9d))))))
(br 104
(br 130
(br 103
(k 7 11 0x90a1a94a9423646cf74d9a54abf08d9248b528852451a47d1b7eae452c45c9c2dc6d6626c4fc6c47df2b74a88d23a8924e40d2d526a26913627e36bf23ab7080aa2949a44dcc616d168996a06c352a8c26c5396e6d1fc4b6628ea8c2e44dbe63efd4a82d91695a4c25b1b4dadc44898c0cd29491d7ca12a3468a8cb4519274acff1d25a6196d2da69468959fca38eca426a5babae54ac1)
(br 123
(k 8 14 0x6d28c9f04dc7d1b5193b4ad1b34c9b4fafc4fae431d0327649a7d820891fd3e49b0447d2e7f9225198e9959860a7c22c935393e9107592a46c75ca345987c8f67f34d8e4b45186b63a34a898e565827f1099ea6c4290960b4d3e25a7f23759129609a66f1a6ff61ab4469a611b1f11a3d9fc0b75144a7c3491ac7598d30a38fa6c95a364363e28c4c95d949b50d9d92b47eee7b0c244a7d7e21a990ad3d826e6f5d5b4b69a51b296092726f1b1424953181849ebe7f96a648d94d9093734e5a8920696ca586304b3494519664d5831f25a24abf093a8b063f0d7c8a314d6991b3124e1a4c369c8572a5)
(k 9 14 0x28c4754ad313f56acc28cad7c8ff46adc20ed35591a4bc92cfc699754ac707fcfd034ae3a0ff2789b041c54a13e545f2ad235664fcad23427e7efd5c9513f446a0e7cadc93ae5462b44fa34fd2572716e16d3626cda2b2957ec0c4fa06a36089da543d93e51a949d8952b48dadadc0e2a52b6b64a4994ab049592b93a063f4ad296422ac46ade7eb969834cfd51a549a85b21b371c6a213e49435a6a505465a8da9546b312d2831d2452a2932d5285592295295a6b711a236b7236fd5189929455bf48d69ae425cb713ea34689b23aa34a8a311afd5cb05131f0996091a25ed30ad5c96660c9d2652c91b4c95917270974ad863053e1fb4959c6d0a23c609874f3fe06304b718249d8ea518e8d1822358e9314a4696f56863b05ff039490346c5451b46acc5991b5ba8c8193e13249ab448a34a55cb4c8695a46c5b9370334cda2b5462249924ef92b5fac18fa9c28d6e28d664fd1b09347d22d35c85b1fc3fadc22d4b46d3eb909f34a8d8223a96b4c5191b69afc5191d4fb049391a13f8faada6b90fe4b51b23460c754627c8d27a9f9831d69add2a0da8b1324fe527f2764da364b5860fe6926582485729709f30676a884fcb56e304349128d1fe96132a4d444693eb78da4ea3126359353d889a46a69a69249c49cd26b24e7f96b1d4b01)))
(br 126
(k 9 13 0x9290a49a06990f942a060bf8ea5cf94987ca4d3eb914640c935f89acb44aa4d3ec10f99683a9031d3e5422965fc9606c30b94489330d2e21445d0ac32ddf260841c754d25cf91fec181846d66435262cca79fe9981d0428637350858c827d172789a06f99ea9c1dd599fa6225c44b4c4ba7e98a7469a357227451a6451a35661728d1465f92a0ca9d1d6b29960869a64609d4898c151a34518614fda64b8ac9d58228c4b946bf146b7305129512e5193e28c899464aa7d8259899a7e95956995fa763a2fc3fa06c113b44d665f8bf2cc4aae53e55a5c24c9d5c935255825b97e2249527556a37cc7c4956617e5bcfc27cbf42acd32183171569f93f25d7e28d662544bd648d60c7e6a4d459c942fcea304b3132bf2768fae66a1465face4a9d17e5c96e2fc9aab249ae4b79f89960a563b010a30a38fc3417e4a9dc27d7e61a15322cc59986a912ab946c6e6a0a38fc3424e81c953b197c86093554cbc5ba6aa30fb1d6423c8c3518fb3e48dc94755fa7440c39a4d527c8f9266b223681a8d7e126a9275722028b27681a3ea35ba563acf)
(br 134
(br 82
(k 9 14 0x1ac6090e9340c4f89f5182a4f935a7c29e323e5a65f978f940d864ec519a69340d720eea92e45483ba0e325ccd42e52681c757e9d25e13e2fa8e6a4bc97a273f1824be2757498b32dcc11822a57e972365b97e23abf44d827f0d24f834aa57227c7f5b89f1ec6d2757e152a8c753560a8e76968bf4855917e9fc76070117e3e4a92dcc123a7cafcfe44c9793989a42b9136bf4b9194e4b91732124a24d72bf69951304609fc6987b276d360a4c3e65a8d9a689119599195f8d35c9337ca75471f11b183332668d9336098697978c30c33f8692cca696c6f45aa461a5e420838eb04a91864491d206c35491d609fc619364ed1b8097240d06975f8bf3049b0b741a2c5665a5b92f4ed7e2332f2766b25e9b60d5c2351d9dc0c9ba4226ac12fe5e27cb713e34afc81b0eb31b51b3cb285fc64f646d2d6186989b4c89f54afc69ae6762a445b0c4ac8b8c88b4eda6b99789b2e51925644c21516b9466ca9317e0854fafc35b1d5213e2146d34aa434a5ed35ccec48519b281acc792aa424c9d9ba57194683faccc13d89b4849bc6c2fe6f1961c0e9a4ad25464619665fcb460cbc5c9824957f3b7c94b464998b32d85f8b69d9585996c7b26c4699e5fcac5997f1b42d5c9589913ea93e57e46d833b09f3e57e1f32b13f1b598a7ccd1b61cb4595f22a451926f9a88519ec92a7cf95f8bf1f23e53a5b59c7e6af7)
(k 8 13 0x5ca5ca330428e3ad30a334d265051d818c1182f98fa9c1d43a986852a2937cbdc4956640d8647c8fccc24def255c8599335ca3430cbf998fea94c81268b18667c0cd35c8ab24c9933d7e750bf3f8cf47d460a391926b910234d26bf99c963a47c930b32a97226c7b8b999c64d3b2a145c8f74d861bdda7257c8c3236b311b0934fccd1a69ae46189734d732f07cccd8625cd35ca1c8f9334b861a64f93f9a6bf1865f809f2dcadf35702dcadf32d05b7cc7d66f717eb38c12fe762fe3e156771868517e5ca4c2ccb92d97e55c7df207d5f9fd3223eb346a8e6a9d))
(k 9 14 0x182ff40c1469f2e44fafdf62e45cafdfe11a4b8b6c31729594f8c8b94664abf81a7463946296c7898a330cbf0fe4bd4634d7e937d84cd8269834eb6a5d958e937f86089334d8e9528c174fe8ca564cc7f9282ec6451c952b49afe07292265f92e2e4bf698bf8182fd370351c7c116c12fc4bc85fe257210e2224fe6092e1253facd52bf13b8c89cd3e4a8fa8e06cf12127e9da66bf8185d2547f86f67c85161749fc4c2ea26b324281b0c29f4b4ee0653c1759f578dafcfe13321206c32e411e4cd06a926e060baa9224febf4e827699a0d7f032668b152899335f9fd82266909ac9530c27e668992ac109f99a069fafd2e2a42a67e6d0c135d5c5448b3f93f35cb5036394b4dd271359ba9f2d172609674be668da4f3b05f996671f24e8f93319f3ba7c0c5b86b13b3bb393b819514b49d1192a4e24e91f13e67c8cb6c19ad5d4701081b1cb97b86996613290b4ca35cc7e822747f28c2352252bdc4684aa35a6b7069bde9234c9d14aa30d39fbde06c314628483cec3d987037bb1e5213e27d6661bdc22743297197bb1c7b849a3e9f5c8425ef2d11e3f8f737c0d869d7c93f34cb32067fb04909562849094692c0d8609749a7c9d8ffb292ac11421027fc9606c399a744cd2e6994650d4b1264ba47330977f87cb0e9f3d81a9c3fd133f92e6989d2ccb78190351c7e3aad))))
(br 96
(br 126
(br 82
(k 9 15 0x11f1338f91f8abe427ea894e4ec7ccf8ea6a2a32b22624e564d63f618aae48b93517f11257178f84ac7c4aa271107ca569f295384f9355cc7d9e44c31df24fafca797e95ae4679360bfa7cacf64ad3e26d1313e5383fa7d272b7ca54093a597ef9958f922e9f8fab62b490998fa2a24e524a44ad27150cf24e2ab95481fd4249c558e19f1d0b9255324154f1f819332b240cd353c7c24d72548cf47c4a95a93acc553f3113e47e2e4cd1f266777c89994f8fa8c3eafe062b4bf1f23e4fa5d0fb8a8f999a7d2615f4f032d6606509269f5393b0fa8b0fa8d0a722e96c32764ece24ecca9f67c644d9327d91d458b92a44cd5315276137334fc7e6a22a8ccbc4de3b270fb30e9a8ec4d8e26a8d25229e9a26e6b2f30c53d5e8fc745262aa689fa6f7347c958e88b26e6a9f8b88ca7c29e9e29cc311da7a2d9e1944194935c653f4b1194f865679518f91f1accfa7a8c27eb226c16eb34f8ea549989f4762ebf81c049785ccd44be5af94e95109357946f917f358f84fafc9a88bb2cbd9e4cd2f13654973352929abe62a15789cc5331265794934cbc3b9369797e4c832a2d525ccd6030d)
(k 9 14 0x11911d81c0409f44cbc4ccf63e4c48fae4225465cc359e22e8706554cbc32a8e033509386a0231cf91f2af2cc3f90132d9ea93e9195243f926a922649be54222ea92cc504d2506628ea7d1226a9f08bcd5114fa240d6875486b4fb3c97a7a89a4d73151f244889988cf5cc144453d3aa0a13744ccb29e3a751f3058f91125705071549731d10232cde1d4554994ef98a82a51acb06f43a9d86ad11740c8c895a265fc76aaa90c310e51ccca78cbe4ea0bf8e8a194aa424d7294cad174342b4b9499194f54254499cf63ef98a88fcf413ebf999618a89917e9ebe63eb909f8a91f2863633d1d0b94cc7e07310b38fa2e40d17618a90654cd645fa2a8ba3eb94fc0454854607314c88b30c5f8bf2aa65724ac51c7df30d9a8c347c4f89f8fcd45c98622a8fae53f2b0b91025653ea78fc0c4f4c35691547c29e3f3d5cbe60a9d1f20def945e3e2e48e9727c88e9371f8b9843c9125c92b2671f7c9bc8e92b4ce22fb8a91d809154f440e0a8e9d4f95393127c166226072998844a7b115ca3426e9fc062e4cc9fc051f81c7414e9b8fbe56e25681cc4989039488da84af40c7dc467aa723a225728692b126b92aeaea9f295643e972f99e91b4fc5f9a72b26a94a3aacc0e631f2068fa2e17e9792f27eb31f9a849afc2fd273717eb38ec05321171d23e46e5e4c5018e8994fcd4809294163e88899cc438c063b030894093213d5ca7e230d15e4f5325389b12ecb9989fc7d3386be59e95))
(br 130
(k 9 16 0x994248b1627ba036912a2b5154c6122b5867f1013dd1a1fc8da75862e4919098acc428532235731f17213b4ea663e0d68d1969d29e47014fcd42354227422d9e22c9ec25268d5c8c33dc65a9c892e4445572ae818a869d5def095686d1fc6189f2be12196f7989425ca343dcb184986ad598127799eac4698bf27dee57a6424cabbdc3dd362fc9f69ac6125b09ebdd27162d3538949ef371317bacd3213ea71a6b112650996f7849b44544755ecf458659429f2c54e4c455d3fb59792a88d43cf5321eea11ee24ecb2bd112862a9f0d39eac6127f4acac58884a7dee2349567827e12f7084a3572cf2d8ad1325398624ccb1625655f4fa5467a9e133d368a3212930a7a7cff36a9c4fa4626c4a8dad38ebdc2d946cf988ad15a284988b19e95b2936a9c4752a2e51a4f465ad7313688d0b74aa6d46998fc0c3f916475321049ba9f1d5386d1ee5896c5899629caf24eae7f0a34995e65c4e121b4679034fe3f1d1321b54e29c932dc7f848a730cb74e867a2c89c251b3d50844e2a8b13d7b91d818a593a9c44e2a49e7a09f24e4f3d58c247ba4e44cfec356846bdccf1ee67a268f96c49e2a8fa8d72f91265689b2dcaf294589ee8d4c85cbdc4ac2e69f1b67a2c8da5ec32d8a72dc618c323e9b136b753c0c4fa022dca567a2c468b3295362949b5392f2231b61bdc539867cb4cda1164054e61a244ea628e901222a730d4b3919e8f91f7bbe44c42de6f1d4a94a196592253a993f88ea6c80adc80a949d1ee80a344e95aa729e33e5a4de06c313715f4f4be021119bc6d9e8b51c348e91d529278a832dee8d22a1268d7b94e959888d11af75c895c24f926234e56a70c398bdc61a12b156834c8d8e853b4e56f7868475a69907f4592d30e6a86a9602c7)
(br 134
(br 82
(k 9 17 0x3e49f09f49a074b13649cbc4f87f1729f51828df245cd445aa49b13e518a745c643e6ae9686526d199db4e5e2a45496e69ae57e9d20651a2e25cd30d39daa2bf999332bc248dad344d4e34d131528c8d35c9f2bf2325c9327ca8d3b1f27646463ae65699853c665e0fea908b53c6449ae66a4cc4fa3e5fa8c97a9c45d4625e6f26a9f998bf63a4cb095a9592b5f92b899fdf3150b911661aa69614eaf1867789828e766191545aa49b9789791734ccd7e1464a899d44955fa645f8720fb33266aea906b4f96e5388b13aa92dcee2dd7eb98e845cee22c3095e3fa8e9f4b0be4d93326d172f1321ed72bf9ac0426c8ea2e66455034dd2311926e2226e3a8accd462574d1f69f2068d9f61729d99c757e28caf22c5191661aa4538af8dc644fd335484b917338cc74a789b28c41a2e673597b3c0fe9b3e8d311a4d9330b71f69ab4f210653b4cb704f518b63fa6c0ee9b34cfa799c84465a16e92fb13341b0c3b95e4cd37a88af28c3fa6c879d9f55207d2dabc0ee652b696a325697b4c1f65a10e7d4b52f8ab1c5b9a626cd34f94947496926a4d2cff337c8d314f571474195a2771f33c41abc5f3ea8c48d2f4ecfa17e8e53b1c4181f25b3ea1c4fcdc5f05f3ea0d460819797c43afc4450617d5a9f698654b89727c930be8763cce32b105c9333bb284eda68cc4447d5f4d9a6f99c895a76f908dcdc4dcce331127624c7ca6e671da88d320c268929b11524a764ae667d12b6991b4ae3240d114da9c9984daa417c9f9bc6606c3a68809f49526c9591f4da9c4a828d3b39277611527cd44fa4644da56f953d3c5388329c1371d256f93e94e71a88a7254296937c9c4c213938cec28cfa4ca325f0b625be53a80ccc1ac9b81b0e6af7)
(k 9 15 0x2dc12ea9a387f5bac417ecf3dc55d7eb78e8d33ddf216f095885d2fc69ac45f96222cb113669afd6f1d0775c8bf4c86b3dcbf17eb78e84fbddf258d96662265f9ee990fab1226204be2647baa67622499afd6f1d23a476caf93fa1422cb7849335c8329a465a767d4646596f09588f705fcfe5a8faae7f09f3590e58ccc5ca26234d32dc9b34926a37cc543f9861728d1f27f4f84589f698fe7ca9c6986b4fd1ab94393334c999a6f90da06ecb99a2e5e15269a6667a0469be44b8fe995f93b07d418c33891f5984fc7d4ef97b92f26d1b4ec264f99682da7e3e818bf49dac409335551cd47c88fa667bc7427e664e9264cd0906f99b0deef903fb0dee8d428af196899fc930ba408a7918cb6191949be62a3e5091a613ba8a67198e8d384a1469a9a8c8c7246499fdf224c27da6cb3e6131558ab47b88b4cc9b10ea9678d31124561229d9f3513347e3ab7408b93dc17293afc548b926424937ba031d22e7bc444cc57947174486f5c8af24e13352022127f20e45a4e2ab70a314657a2c5ccce6acf4687b99ea319e44abc7bacc7b88fa667bdb6228ea6c3de828ea02a917247e822fc67a3e894f5018eadc678fe172cf1265fbdcc215f3f0bf7b98d122e51d4249fa073180cd53255ca34cc8493d99a9c23b335ba74698d34988ba6b093f94e0fb3f9372329e4dccd6f1517224c619988124d358489b24d4e4e53d0c3354cbdc538f7368f73f8af518b70de4189b32d2b4bcd666cf7c84d89b4c82cd05521fcd37c9f4699333dc2dabc8b949919fc91b4df2133318d64ccb636b4caf1237da367f5bc2499a82266b7848aba67557c8c79cc756295))
(br 138
(br 82
(k 9 14 0x3dd4f14f57111a7ccc5251a1ee5b8e9e499ae4ae95a49cd34a94d44495222ada4a324cd72147010f761865999471911651ae66a9f0a4a7c8fa55a61fe4fd251615b4910e8b29281292988406b31d3ca54fe4c44592b0109f4a95b49126b951c5c2672b8c80d2a34599461869519f44d9167d8bf99cfc99947178081365b3eac422e6a988519fc45cac1fd1635c1e928d27e8ba631d4a8498933788b678874f97f3328d72a907f958959fdf626c99cac26cbf3fbee5a14f3323e8988744cbfa49fd4223e95bdc95ccc8f97ea35c84f9173323ea30b6d2e924ce229389994e9514e9f8f8c38985b7d9fd5a24c6196c4995ea311622cbe146ad4fcce32f912b41cbf126a94a9133dc9582268b3fa36632918634d24459f6f9509270a31acfb3514d3ed2430cd6475f6a98087d9c423526a129ca49021ad5224ca79a8af3dca724df27d8c92b5744ed52a4d3497987351f68c97ef908522e9e958851f57f1d08c9ac9549a357210319222b914e22e260e27f7dbe55ac7)
(k 9 14 0xc316f0918630e36a911b619662331b3dd3f3504aac42e66a9f84cac187197bbe4948a18488ecc501548b327a80a7e6a30c9f2c656254b18b8fb4ec53c7c3e94f57285f27f11d5c8952fe6209b4ee9ab180845c65010bf0875ca36028ca7e6a23a9f2c6564c51f8b91f1722dc9f9fd2b3d2561f4b94593f197cccc464b92028ca3f6b4f898cb51f8b8bf0b327e3e286273d23e5092627d73197ca8c224a998972214af24e1223e57a0414f174ad137daa424d5224d1ab91554f49ea349ea0657098e95541d1f2b25fcac49d33838699d45d2fe5749022ebe69ccc459f653a127f95cf6220f73f8cb999bc3f8cb99a9c538f714f27127a4a7b093f95f49e672b126978af24e4e48d27848cb53c4c53c64638899fe7e31ca393888d7d1949e66fb7c895a7c50a92c727e958a132e52a903dd8e59d1cffa489f3dc899967f54a3495a928127a7bc44444814f8f73786f444cb0b713196fb3fbe5863eca70ff0914e7d8754751184a7c5387f4a8698b73328e93171192d92e45d090593ea13493f91751acc25e661267d30ca732c3e94f1f0cb16dee5249393c4c2d996fb3f91f0fa9351be417f2ba48f91f319429093ec3fc4c96a77192d8438b69f65b1d62ad))
(k 9 13 0x222d33e5030f94a93f40cf94eccc53a2e40c53be6671f12609b81a7e7cd966684bdc2066b28e662154e40c81899c65f2857bb0c25df210969a2e9f31cf9aa909266638db190feaa8971337d94e9f8cbe50a22e4cdf249cd363bec69a9d2ab125227d033e63e1ff2b17e8fc0d9e3dc638a747c938ba0729296818fb9987f28c99a6e3e09b28e2f1fb0be55a4ac81a749593381b3c24e56f71ee1ee06698b620c5b256819ae6640d1751c7d7225225295679338fbfc9a98e47e5630e26f7126538ff2fca717e9d998bf28e3e28cbf2559e1c45b152b9266a7a54ad15a55d4f4aa6def0398917296ab8af24d46f912653b1c2e94f0324e69a063e50345d471f0af22e5616c459b44ecfaa381b3c7c820d9ea32fe06162f99b8f904fae5461f44fae57f034eccc3e435b1c14e6b20e6703a5853c9d99c0c99be5360da63a9d4f1373395bde3213645d3c4d97f331338c8a35c84585b51d3cc30f72fd3b3354cd43f8a757a3f170de2553e22d4e45d3315e2a5474f3b816c6babaa416c8b4f87d519b63209dd3dee6f0b69f4d91713a995fc0c6184d6669340cd67d93540c953ecf62264a9fd1945b1e02a5)))))
(br 126
(br 103
(k 8 13 0x11d126f932c92a3230cb65fc0c495871b04396c6f455f24741be2af94a832c044a8fa29885358cb1523a8952886a336504acfe3a40d279ac044d465466961273b97c551a8b0f66589f30c37ace364147c932528f94650d46d0e3e52b3b20acb45832c948e9f319061d654a23292d2e3a21df2297258296c4866a2563a1754714b92a1c957c92582a0c8dafe069d1f6222fb998778d861c75110fb9fa768d865a551735548fb214954450511642a6427e761dcb2c6516a5908fb13b22e23330854c94a30c52a2e231b868c32368d2865f92b1d4441dd1945a950581820e673b26693a068b32df2971253ec929f69d9089aa34991252ebe65e29c46d3b25828cb20223493be67a8b3ed2aaf)
(br 128
(k 8 13 0x4548a8ba5197f3508924c9d3da545492aab11254915116894e8a7c54894aadc5ba2e8188924d2a25e6b27e8aa2e8fa1c57a566a8d2062fe4a28c3795f2118ebf42849b1caf34d2a15e9525e8bb1c9384ea7cbf8189f8fcc4558ab11f40d3a9f3589f438af4a87d8fb3d956852064fa757f3f24e8b8898face6a990b330c599334f9865b186bf81861c0d522cc9f0ca4793e49aa44fc0d1623f3512a595163ed334fc850d1865fc0d2e4bc4fc9c4351e978fb4cd2753d3f3b1339aa2f1f09ac5e96a384f9ae9f03518a12d692a2e9306ba5c0d8ea5)
(br 83
(k 8 12 0x61a5c891173d2571512140d6f1d4148193e82a744792712e69cacde22d6e1bd3e34d56f91054b95e12eb33e4af1667c9064bc0d3a1f2d331c7f95e28c5195f1d14657be63eb342a643e65e44e3e167111164f89722caf59cd44451f9a90392be67a10f3544434e7a34d0e22e26f98a84595eb32628fc0c27e56c70af8f8af22cd38abe60a8d1161ec8b52c8381821b2f99a2d2e256f90a124e5e8b69889d4435a2c97b4d8ea5)
(k 9 14 0x11d4a8955b9174f9a44f9335bbe44cd2e6998e3ed5e8d0fb518459ac670a3639a4a88a3a4be50a34c8b3ee22a5146599f24f91123440c8da7d46a50ab4b8a527cab51be666146699ac27ef94d55e69aae2e4148512a296a28da8c5b92ad310a4f8a32ad2a59abd331f057a252a13e7d88859c9427cb39ecd41bd126995e954693f2ce0a15eb31a62255e954c84fa5c9d89fa8a8c51912d3528a882aa7e669728c0de55a5532af7c863a571d1f622c894ae3a9541423d5651855a8d5e25ca32bc82a2d5a34c4ae2eaf4abe413e9731cd313d4fa2cd63c8c71f6af22d2a4ae0a8d13e3ed1727d464958e4ac3ca544ae2ec76993f23a979bc8995a8cbfc49d469f45a962a9322e26a4c676fb4f895a7c4f966c38292b45d0522e7d86b61cd51a1165993f3b16628d3e935284fceca116eaf24df2495574ec98c0c4bb2c90a2e81adc81a5e17c9721a929159ea7e6a8d04bc366a1314192e4ad7f1d81a649a91990a1a27d0dab92125e4fc36760bf98c748cd6606a5021e56c324c9fab89f9d85f05bc94a58ca3c3592e41892a571d464b69f81be66645c99a064ad178aa7e9f1174d4de8d09fc953f05093958f65bbe434e767c85fa4cd31f24fa8e662cc9f1a651d3cbf92a2ea514a1466d8185fab3354fd3e40caf25c41a8caca430559895cf4899464ad7f517ca663e9d))))
(br 130
(br 105
(k 8 12 0x51c58986f71214cc7c6191b8092b7b86f14649921559f63f0d09358849676f74554a48c9325692d1c24d3af73bbe481824e0e29c56a4e57218a92180852c344e93b52be44fd325693b52c85ee8b2022fc872bd324f4f784824e56b12566f22a8b07bcacbf3e8b184d5cb63dd1f1f2b71fe0c72547d6eb148897bdd1f22af95192b15b411ee8093a1227d27563252027ba3e23ea5aea66429524229453a34ad928438a515e8d539272b8a8ad20e9920e24e56b11259d85fa4e5645a95ee2c602c7)
(br 91
(k 7 10 0x1671b10d4993b434f92d86796c6f90a2c5991647e4214b9293d45b3d1f2dc0c8f891c051f33e1a24a65cf51533c65c7df24348fab427d969d90abc4c91561916236994048ec552a4053741d1f17e8fc349ba4e8fbe48fc0d3aa3)
(k 9 16 0xf92067cab430c91aea060f792a45f233c7ba6457a067bacc8b90a744053e22aa349890abd9e33d154048aa02a3202c7528459ecc3206f927c4fc5428d323e566282a7d5d3f1f4ecd47c895b0e42484f9519154058e2567cabc5596227cb15796c4f99e58a444ca8c8485896d215789351c752a12625e8eb10b66384996df229cc390c54484f95195f1f09f47c4593ef79085586f4593ef70a349c55f27156892cd424d3f2b24af907c9753f571864993e3d8c327e6a2c4c327e5619f254c51f09f30cb641a473d8182bd333d1864f8de33c9f49c95f291296aa86f618a5a0c3ba565b2966f928295ee4accb67c969b2112695a064545993f1f9a9251bc59c7ca524acf30c30d9e7ba3e92a7e424ac22d266192b4c41b94b254fbdc4fc7c13cf64591f4ac95c94b6cf7c9c53b270808f78aa4ccf458f733d0322695a4e1220686b3d864345989f45cec33cff45b2d3a0f99391595a4c7ca1af71f224e4a24d3545b3d5e21261a7c67a1a4a884a4d3e4544993a4cc7ca725665b3df2970f724cb63dccf24c67cd53e32d3b4ad3586849c7cf733c1272b8496df2afab88aa4c8aa0267cd41ed3a2bc8b679094948b4988b126972c89d08fa4e4f3d15f5d11f4552e7b9665646caf3de9214e9714e0b6391759eaf9aacc2cc5992e91a9e7a22c30c9f9e965ee27c8d89d2c493aeace3e47d2548c4ecd59f0314e4ea0240c2ccb6f70f659abc8bafc34458b5cf50919f3f4b8cf47e061664f96c8b2adee156f729c8f85d1be56cf2568aa3e53418c8bb489f22ee33d93a4d5ef948886a132b14e2132b49c943e64b270579172b53853a132b41d271512f4fc529674f2b64a1968b14a4f9aca724e6224c8b83bdd8e8d)))
(br 134
(br 82
(k 9 15 0x1868d20cbf1865b06b20c6196e32f7133469214cd035ba2c27d8640c16c6f67c844789e0df2167ccd160f999aac5f9664cd567d06b22622c30de67a4247a2deea927e818c37b861916cf14e2b28b67a3f1b12b6794f0315645986f73688ca56a7ab88fc6c61a9af72a6422fc4d65e2b43594f514adee8d1119589d8397ea925e6789f5452646d6230c4fa4d3a59488d45ee2932f3dd171999a5c8d93a1165fc54c618c3ca364eccc8d93b1f0934f96645c5499aae8abde325451b2af0118645bdc464bf358f94492715548abc042753e534264ee9d5fccd152ae16d3a8dc7d6ea30d648516232933c8999e429c933ca35624bcbf126a98083d8d68511a54a4c2fca31aca74292549d444cd3b4be3224d1a8b8a93b0da24d0a2fc6f30d524bd2b8c9ac235865b22deec71622fc8b25ea70d64b8876397eb14284b97eb18889525e8b25e6f23cbf499234fc7c9625fccc2352f2c4f999cec95933839338ba5e938a845a569340c9988b9fc444991e5f88f22449ab41fafcfa37847cac890dead45cedee04f45d464ba544b88d2a31d37aa63ed3)
(k 9 15 0x156a30f955a14519034fcf957911475a6931268f89ea350a22ca331c88a3ed32bceaa711a30d5222c93699110de55be48d42853b1c51d1163d441d5f2a9055cfe22d392bdc23c1e64a23d0b516383ec793186d212634b8f763a16325b88d12249c943dc2fe225bccc25c8b1f3b98e8569ac431caf5388b1a66b498c324c5198e4ad2f4595e4bd2b7b91f49c64b70972bd2624dee8d7c89f10a49a5cc718e8d2dc4bb4d6315047d23519ee758e9623dc27c8b49ccc850f795a5e99c55f208b24d9e7512e579ee18649bde66f95488195e45d1c57c8c67a4c1ee936798622e66851ee40cb4bdcda40c49abc37926f74890322cc31eecb0f767a4e672512e51d2324e8247c852bc29a32937cc551a0cb4392e21449c94eeb16988b08b8eb3c2fd321dd6224634e7f3347c45b3e3b652661666f2fd3217ecf146b38e88b97ccf2cd6228c45ccdf28528244c3ba8c40c7799afe3a24683a7cb3123228af4697e41d3f6993f2d9dd6247c8fccdf32520e166859ea2624cb358857c8d1f4cdf3155b8999f2970fb4959eaf34c389f26187127a99a5d3225c2e9862444592f334ccf51a699ac1325385b61c0c9723681a7e40ccb99a2d1a69a1c549a6bf186419a6a39aa7446d46579322bd262bd9e224b133c4d4378fa4996eaeaf06d25caf58b1d1a23e7bc7511088d05eef91f637916cf548808f98a99e8b10147e3a275f2a31062d93d242898086f8f8b13e62a10645c859eaf5b8499334eadc359ee2dd1231c4555a4496d268d2ae2dc938a9eef90ab2bc849f6972e88fabe462741ed7e2fa14af49917266fb5bac5a695))
(br 138
(br 82
(k 9 15 0x4f92124a5b59bdc558b32ac24cab90c9420d0ac37baa499a422dc6d4d4f94867613e67ccd2124299a4c234d64389d474f733e42526668509f90c45528b23229ccf938ad7b88d444ad4a91d535114847d85fbece3354f890b3d1f1f69319e49c45524749d2b461849c85f73f2568cbdc56a5627445ab633337ca5c888f714ea10f68e95a931077fc46424d51d494ad4a85f9127bcec4bc7c4692b8ea4c7b97f115489dd3cbf25e9dc643791e5fbec7ba425b51a12e49ced118e93b2b7cb4c1f47dc7444b0c88a3a952cc3ee769f26652e5e2b67688a2e421a71f4462e0ad92a328fcccaecedf22148f8fb4c445ea31f8ea244589522c9f3ea4c4f9a69d9aa8c388f7a687ca242c48e896a321da645ccc2fcadb2901234f9a78459f4ad449ac459a6a725622e76f7428589eec30f743b4caea3a53a2d4225c9a9197cd444fa2c8cbdc95a0e495f2d30959a9f22c69a8d2265fa571d498469a68b15b3b0f745c1c4b88d459a65fcac9f88d4593b4fc4490f3369bee22c7)
(k 9 13 0x9332c9517e6189322d9ea91213dcbf2267b97e5b28ce29f12b549213dca344d3e0cb4ee02898897dc856e6926230d33a082bcf748d05662cc49a7e561b48fd062e32c9ea7c6191612ecb4fa1e6a8d16e21c9345c3dc85a629b2114d49c9c24e42b74f89712e8d2dd66b11465b8cf0bf9ab0cb728d422575728e9fc84a35785fd3c1bc9ea4e4e5bc4c2bd1a23d5269cac518fb57c669a15e358935fcac28d271313e359ee5189f24d7f1f08f44d3f19388cf30c99a34d323eb70c35991719428479336797f4716e5fcfc0d74d938bfa385334cbf9fa4c6793e17ef728d273b1465fc7c5b9274bd2624cb74894712f51e3269a4cb790946af92be4256a932d8619645aa53e27c950fb93c848fb4c51aa5264856e15215f2145adc639465b8871462da2c9354a7e2215e9f116950b645e8288aa44c5ee30c8b89a8288b1d1a25c4bb4c4854624d2e9f27e7b9a616c8d12ed388996c7588af32c8f9ee51aac7b996c315eb723e254a393a660c6bf1969a2a63a9308b578c7659561bccb61845c64af2329d1ee51aa526750c627c4f91e632d89f498a31f697196c78c96eb109f459ee32ca72c4f713344cf74fa4d2e1ee4aa4c91578cb196b163a35f2ad))
(k 9 15 0x34e7f1140c57be44ed0313e5bc7df29d2064c94a18f23296222748b28cc740caf7ca9c264818a563a34c31466388b54a7e2249cc72a42be3246cf42d8855188d6388b30d52751861bcbf14d8c96d269d7cbdc3dd0349c4996d3e1963e4b7035b8f9126819f3195192145c4994f03698a51f7470ca4294a919f240c8532e667bc644794e8d0ee4294ed363ac49089728df225c9d818f91f2274da90c0d4e1a6931170306f2355263a0622df285232214954b836c4503214cb638970854ba55a6b12ae9d99655d3b7c8c324c9f2a43c97e2dade069d99854cfc4cd2e57946f9093958b165c0e3e2a4459b427c9354be4558f906f7cb0cea206d3588f946a145493d4c5a69504f926a99f92315222da73f81861aa422d32d32358e29e13a93a5c6463a344991661aa5f3257b9213e41ad217fb1d57445032568c9033e5463ec8ca4c95b0d8e1463ed2e49b1c88be5a6b11feaba761468953cbf11e16d3e5fc6427e965fc9424d7f2b81a7425c8b7f88b1f64ce569788822d2b9996c5f9b495c845f845cce568ca5c485162fc45d2d86a981b3c4e90313f3e50335a5655ccd2e40da6445173e50351c7c2de062426197e2dc0d5226b3348490c0d1613b334fc4595321267034b8aba765b89f93c84598b3a89164ecd44f97e8f8a9a7c0d462a52149c45cfc126679aa7f572970363c04928a7809313e52b256819f29d0c32d8369f3513595145b1d1a22c276665194b22cdb0309322d03a5a56c7133a885b09f99c0cc7a5be632484f9222c713f4ee4a4ee6225c8f22e57036992b4049589363c945598e51a6627463951519ae4a7d2624de2281b0c889034790a21642575468b54bdd4b1d))))))))))
(br 103
(br 129
(br 98
(br 101
(br 124
(k 7 10 0x13549412e51c7e6a929f451a322c4a38f91f828a392a344c6428c9059583dd532b92d3442453cb719999314a61e57caf8b64bc4453c3e561f44ba9c578491752e519144b82ec247d5196e3e2e425c8b54860d2b45aa6625c976433d053cc61e12a485193caa4a39989f25ca312a1d4814ba9e3efd)
(k 9 15 0x18c8f0af4a8594648951a34518848fa60a7c48a9c4967a57e6a2d68eaf1127aab24b69e4d612a331848a9c48abc29e7a7aa8cf22ae5a884c352d495525b2123e90d4f43ecb486d343ec9552a347ac45394629d0221292cf4425472d21254946464f547cd562ff0b53e892a54839eb214e8a72a47ac8483a55fa12eb515e3ed5253bf4a596a4594e9d26a838b513aa78fd4c4eb0e7a0fb5793d539e414b9ec3d5e11234cf56a95147a58b249d0f41e6a41d2aa34688f29cc127a16a55e4b3d4b493d351ea90b54689ec3c9285d9ead5214a890cf49ec9493d3522af0fa4892d44a8d63290953a90212b0d2664abf484cf4d212e53943213dc25d4e4f56a953d88b102971162e886a7a977baa486a7aa361899907a3925a7a8c26695aa4bb212be4d68e4269f3d4f84acfa1b52227c8f2464b4d041a4521578488fa9f23d5253c48c652551cb42a4ca3a8af28c4491ea92e89112251a1ea920c23d525b3e8a7304a336884a3c4a9b45191e7d5acf44a8a92d51f0d58c44274d2848955c90913e4aae69e27c48d729d3b8890a7469870f1465a85a9dd3b23988246b5a39dc48d27348f22d5733d868af11a8489d9ea9c9f25a988b94267a9717253a126507ed24609fb295a89f84a263e2aa9f11aa708b4f83d9166d53b04469861fc5b4f8aba427b53a7416295234c643d16af09729f893d8af0de8b14e5b1725398d1a29c3f8b68f5889d25d86b5958919864fa8c53a342de126188d1a41e6728153a7460ac42733d918409129729c8f959399388194ad5eb05))
(br 81
(k 9 15 0x951ea4ac148ca4b110a78ca4af9096a7ad12c652106c1182fd4947127a7ea4a68a75f222460bd44b8b6d182c7c7c94788886a4b052321a2832fe4af921a20ca1afe4b1193931404424f9989054487c965094d6324d5057aa0c4f911414d250df2bf8b927252889f3331f282d0e1e8b083cb539ac9fe20c41e5a3464a6b9188310796a7a929ac494d7173fd620c135c8c35c5c22c3e916c18c9121f48bc1d2554a947aa3283835d3d0792ac66a0d67d1128c8fd7aa2c4b4d2d124ac314d8c9a247e7a7a898b464a8d1194f52536ac65229e87a2ef513d4c52960889345fb1f11f84c960a1170f243070fd41c6420e1268a0a345fb1f0835b5318fc95f34b0890da45c658245c346334d2332501f4da45b063227c8b4487d17f2554cd54a0f54646541e6a8b3444589ac1cf55a835c1e4a165a28d9492522c418a4c650714b2535a7e2227a86a9b193d419c970fa52a7e327aa0c434f55ac04ae8c127c3eaa4d725588688589f4d141c648b9a3311a208b5491a692328397e7d3584eafe63257ccec2c93d0e30784a3222e5b1c4954494b297593fc2a4d192c8c92a2e2a48961cd54a54c45e968b17f252ee92b449aa96c311941d166188941d199a9079285a9865f4941acdaa72567a41d1f4948fcf5a28d949091124f9a25b0c33454aac8accf53934c34349094a5a3258294f30c9ea6aa70a7ab89c9c43da54a7a7c362211b2520241e4b4d0763594f21086a9d01494d72314a849128094d0db3d4354e971093591e3e91224688a6b192470d5392d808a5cd454d3c53e47199296d631b)
(br 97
(k 7 12 0x2fc5f89d2860a58ad44a57e2fd0d2532b829012050d21a40ad56217e8112e53ac50b1b1212c438afe5627ef72fc9327aa704096c5898e36977d8bf2c4414b195a5d1e1091f6925385d257055c84b67efb2432b58a5cf7110fb5487da153e47837a1ea9222b509d949338889d7cafd170708fa588dcc5197f89d2a435ad45f88b1c48fa5a9652242fb09722d52bf8884c435c9696a97c887cc60afd)
(br 69
(k 9 14 0x1210fd8cb3460a0e7a95327dfb590cd46c5fc1d0220ecd46cd45f8a97e8bf3358214ec114eb72b8fd152538b7a9cf416f254eafc4796ecd3483ee0f21334f61a44aaa48f1077ea72336cac10f233483c86a623283a4acd34add4a2bc6695e5ab044b53d4a8a725484a0c929659ab746ca42bf2b4f85a9ec2e4b65f8815aa7e361a45fca4b94c5fa0b7250a52dc6c4364e50e4a8b90d28f2b8dad4fd256272989a45ca36870f6091b50c9490f98a1a4f4d19285b436368d5bc142869ea9cea29ca94085c912fb5283354e8316cbf17f1b09e9955253bec4ac50b34bf6090a24acd3f4e22fc8db356f773485b14e0b59fb3542fb050d647d4256a5ca5cf629c8299a5fb047119a958f77d9ec414f718253972cd2d866c65061236b4cd3b4ad7e8f099c85f64ed7f074fc442873d4161e4f4cd8c853b349990f95a433d8889d1194853b3d5b84699aaf121b6aa466ae416f214a90f5ccf60e2a4b7152368b7694cc27aa18396f2113a1fd2154afe4a4ec5bc3c5c94f191520d6a92d8a72dd062a57f250a932849521b6aa4de5fc1dfaf9)
(k 8 14 0x48cf90b543e7b290a72bca594bf44f53e25ac158858abc97a18a5338af21a669fa27b295acfcf7111f24f6521f2791229509196ac62e1fe8eb722e4a505152f97e83fcf98ca2e8f55d821a30513a68be56e3f429d1f2545c57c1cd63048ca0e7d252888bf7cc9423d074f8af41d257cc5c41cb7306522bdf2d19d81be7aaf20a83c244155ed10fd465f28899a1fb1f8292923f05a5a9cf6274a915e2a4af7cc1c9a88d9488d21292a7e0a2133521305495f2c11053342e8e2bf8494f119593515e12aaf5b93343d82296a520e29cce5b9a47b7eca42dc67668bf41d3e2552127ecd3dc442a50a43d825ba0e13b079a8bf45c5793b0792be5f693)))))
(br 102
(br 93
(k 9 15 0x10258a12a31175fa644c925588b18b891c96527cc1c9e8b92661a102a12945fa6450932b192c447c8a32528ea664a2ca5aa0ab90b258c9622495113e414a95988752d5728085fa664b1d38d0c589095188eafc45bd5324342fd32950f64ca844cae62226443c81509ec2864a5c92341ac4f983841e22a10fa508f94a89544a8c5292a29542c13185aa05092e483a64295824cd4c7a8849dc4c94307889ec09d92afd3217e995c91b44c742e49583be4e3352522d62208720c8b4d582a50da4d52992a66a61d4a5173111464793a528b50e26d4cc963a4444eb0444906a308792a644d4b65aa3d622644e92244933357cc641be524a4372e66a4e962162f51517aca458a6b1923e99c25464644a8959abd53211d23245cd5724664a2d52a990954950124b1991a8e3625a2064ab107149501a6c5c404837a8994a891d455f92ca4f90993e87d2249da46a141892a04f9224994a845a657253d5721299d9517232f938cd60e202a5173051422642aa847d4184e94b193888b8fa771b48b5ccd48c8a33e8529299a9dc4c9b542475353890513b355cc9492892ca4f94763e48d0f21e772527cc1c899aa55828d0914e838c9492bd5322d49110248ac44a4ca4a60e2d632a52323fdea9941850e0a5296b491f28e9c48b8a52d6528ec04518fb22d4a4ca0d1213d60869929072aef54cca486a4a9ec443ecf24494347d331d099988999e88ea0f314f5f6f94aadc8b9021c51a06546ae4890ca955788946c3e881448f94ab05464648c9c453cd295101949354c5194051a4063a89528f9434f54c43fd16830bf8ea5325111113355aae494a3a3d51a0cf1f41cf54195323a7cd5cff5fa5532fd)
(br 89
(k 9 13 0x48c5663a71142809053fca58b73548d728d24a494b5173099589516ab943432c95193d951435250a8c95424a9ece3111f245cf9468a112ab527725212f90a1254ff113d91714a46cd4594d2254f652c4445a12f938c1c439253e5224492558892a0492ac48496a7b1f292a228b3f892a222260a7c9ec828449ee6a7ca045aa94e24a44d6325288c9eb4b4ee53250e2091a9e6b1927a4f66b0914a4aca4824c5011299299480a244965251e6b192dc6d1aa305b1ee522363dca522232651294e965625c83d5252dcec2c48951c6e2e10a5c8e22965b92a761211d9ea53252967b0de9189d2349525282a24f71b5388ea524ed4b928895191d4a6429d0698ea2241df29514d47512a52527ca0a8889fa972922220e5994d964a9145adc4467e444f99387b1298ca2e8d13d93be5161733511a43cf72908998c144650144845a35731d1174abe696112a50de8d1224a5124453e1bc9e96d1b6b14f2d895379ee36129b293e812028c89f2031d44a948b9198e85952325112b594a344abe676fd)
(br 81
(k 9 15 0xb9b045b081829f2466228343c2c45ba74af3061e11a5b93527e32c10c111a58c24da2528d106b740c944949f2349aa524fa247aa4a8160bf4b62c4b545cf916a8bcd45a8995788d247194d563250e2265092532546b0419d82fd35d2c2642febac11fa9ea0e24ab1305ea1c4f95fa047c8f6951d84716b0f23a7cafe862744a8ca7ab045892940c94578f96088ccd4f5495627d16e60a64328f6b54183d4e24b64a9920e4b64ab12d4449061952aaf08d4c84ca328d92b04d73b16a24b274ecb729e99a76c12d9193fc8290d466227cc9c278fd41d1d4448cbfd6a1c49aa35824451d1ea8cbfd6f3b4187cc1c839214651d4a51722e7f7ead48e90714b194951a1f3194751722e677eb0483a4a5a94e41d06b7a5935415291114164e4a44350311999a488a7c2564ef91f28e87c97c6b1ea80a4a7f8bd2c27e6a1a6528885bcc63a255f33b5fa2c4750527b11a784496afd20a8ea6a608fd4648ccd56a710be38a022064a4a91d4153529529579622256a8d08b449294aade962c44467a9ac252925284994235825a935495631926a828812356a58a24b629e3b16a2d4b18c85960e44a32b53884c4e280c248cc94948999ea02405121c632b505b80ac51a6b918529324453efd11223a8b4aadc2669a465259aa0a41511b29018e9c57f1b)
(k 9 16 0x474f927a4fc9ad1e33110f983881256227eabc7c95e4ed434f49dc44f987888a3a7fa3adc2521432b8e9fd32254a1889fa0959d9f6fd57899085348954cc750509527e762549f959f71107b4f9f6fd5c8539b4538cefd14a5390247d1729d3e5b0af3588127cb73b2762e457c94a7a19ec4ca12579331b6965f88d3e61e0e2a52e43693ea72dcac14a50d4e6d1fa958ea22465f2fb60909414f90812dd2c8b9333b09ea563a2e49ea5622255f2fb5ba4c1c54e4d4a52d88f11f1941c7d8753e4e2a7998951f225269448654654aa77e87fa64496522872588a0a6920a496229f0d22543fc95331d5f860a36839fa8d08d1267fa664a8d88d27c997ec7413f358389f7ebe48d98227dfb050997b8930fb7e9ec869d54e23c7b26493a6a8c9d53f115c94326a8cc6ca1c1c1ee22284712660e7f0f623b43107948993e67a95379294451d41d0627b112771d7dbf55e11b3491aa741c8e8b9888539c444bf48d8d91183a140fba39fea77e85396c53bee227b2223d844a963a284812e53e8f26a4a64a475294452a4457228488ae4834f91d4a4389654f447a7f1da1c4494c1c389114a6331b13d888959491b7fbf57e995a89fdac466528ea0f4b0bf2565288a3b3b27e476764a494a3b25a5e2c7ca2e29c9594917a59174450524e9fbf4b58ddcc3fc9292a7aca4929eb05232f906592c744151d44ad6961f2912d48e9f2a48a580a24266522d63a7ca54de475251f2912424956a494b9489257fa657f4312516c4cbd652829f225229e3b3f41cffa5841d4a494f53491b294451d9da0c265724a827ccd4e4cc2961a5ad1e22267077c8b507e96b19405318e9f2898bbed6e8b))))
(br 90
(br 142
(br 101
(k 8 15 0x3da245193a129a1a4e8c9ecb7509744492e51ca1bfd3a287215096e690fa38a325089d5c8f70e221f4331a8d127517253898a2428f0d4eae60a1735929a977b88951a3449e024042027a9c4bb4315e45c9c50dea27ade420e641acc7fa2d4624e4ae3359405ee990a11464854e89318893dc9d5d88d23c8d95eb7274eeb1091c9e7a2c4b91eb293e90d0ef314f42766a93cac5b9faf528e3f69efbac8891725d1124e84ea256e691125ca344e9297aac4aaa4a61d1b0fe3d8de559e8af2ec8f7a8b74ac8f98a668695094cc423cdf3daba4e4344a48fbf9f73d4ae8e4c4478bb23d62a58bb37cf69e53cb14cc51d2c35885174b65994f4cd27a6cf61249c87a8c4ae5249c37ace7a951014cc84257473fcfe87d2d1651d4b0bb37a634f49c47ccc22e964bcadeea9)
(br 81
(k 9 15 0x34672345fa3464a3d51912a89344f611968ce468a3f258489a8b24ac945bb455e02da3e325f9c4809ea1ec919ae326d2545288f20c6b468b73db45824c45395d98c641f633390fe54a2e4a61f251299293351e3298a02fd0bb4345d2c1d4528ea71478f5287311a3252bcf73f9294e519132fd11226b478c8a568abc0daf55b8e2c1252f74187e9478ca0cf71191b4d141b04b608f16c388ea4f41869132892da392fc643f4be2dc045285f2344e974e22949eadcd2194eb314591951c8c9017ed3c3d5192e9014668f430d250d6ed13d8991fb47101a5a9511112688592cc7134632af24a17f2554bdc689ea224a5b451a4e4a3c652938b04d73b0953d9191a2fd4182a677257b868ce612bb17350d124a454a24e22dc7526a50dfe5ba24d153827a5f7f9ee991527b9a52a49d571534f0bf478694f2ae93a9ea1cf4d12a6a7a86bf928a90ea38afc2d94ad1276a5a8ea197e031b)
(k 9 16 0x4ac4edfa4ed2b4cacc4c6424a84aa0c7f4caec7d89d29ca9235162424aa75762cc3a889405fa8b42895acc7aa024c53d3d49ea56b92793d11294cacff4a9313d4b926a88c9492cacff5fa2c419011724f0d232a56950b94949637afd16bb4c82532b828995fa2d8343176166952c4f79a9fe071a192a8b30d824ed2b49c7b85da0ca758c642bd725889fcf52b43888fb50c27572449a305176957e9ec4a9627b8809fa2649f26a6d929ac888992764b2b28ea5bed861d43a9c4a18a7274ea13b353fd32296f752c94264755f9ee4ac444cd7e8287f13149652264a580cfe96fd4588d11ab90d11b4eaa11354e92ab10bf9a89fafc91a6af73692a992a41b532588992c52a54c443a9322553afd5da3c1c542808852644fe6a29e4f3d358d12e45c94268c94a3c360a40444cd447aa5ee17469234994a9352a4fd0e25c885549d4405259f9353293f959fe995f8829625f8ec7b89ac5e965853da38fda7bec929475ccad860ea468de5887b9c66a54a3c5fa4a3dca9a7ebf458714a845afc95a187125552991f64ba0a24b435f8994abf5764c5010b946853cb6b952a14256e617244bf6967b0d67b92a5fa65671b2122c49557820d4244c14434a9478898086d41ac43f8f61c44c894c9562f59f81a6867b4ea5576143405328329c689130506938838c950154838c949fc04ff4cafc2a51a1c44f67e4f68e653fd320a9909eb3d0f53ee86892729d34a5516b7)))
(br 130
(k 9 17 0x494d258a8c2845ae4a9d34925252f558b2c5c9114c512689ea7b028d3a8b2627ab2cd22744e9dc8924ad114665bd4f6710b9224f62c44953ac3478895185c9127b30c2129d1f64a86ac5961871b12e254a12e49ea1a89889ec4f9868f0c39e88986b0423e8dc3512a30a10fa893d8a1618894350925244a127d58b2cc623665c341f652424b94e90d12584a74ee435127b10d3a91b4ad3a9f24a8692b94b0ce3350a3349864c460cf488c34496d6f53d8c3182889ee5614e30d733d2b21628953861cf5730d17f258d84492a40cc495c94f5262204b17ad34a39eb0d0893d9022e4a12258622429c8f3ea0434a55633d65c9c275764352b24abb1a214345cf572858d93950c84a3689212213258db45464349510951b444c5468925627e7a5953d45ae5820d33d4c41dd2b252561a67b0d25691a4e94bd447e7a273237a91f43c40c9d4398a244b89acc4959353bc9495c353a17c8b1dc45a5c47cba959eae5968d21a276623445923693a267a27b090a3494a465d663e26289262d127a44a524ebd68643495094b2d02f521294b445d93165a251a11284cf45f92b2516d44c3449492a4294d0d7650d96f558adc94869448a4cd572689291a4524d2d10659a6921227b146659a6528908d658f6b99e8c312a690b225471349dc254d2bf08d1a67a4f432d3aff294ee2949f5fae4539465cb464a2530f0893d95754d7613a8965c7e62fd)
(br 136
(k 8 14 0x1a5191634316e3dce28ca947bae48c9f450dee28c48a86f72fcb293e61aa45497f0938851c252950921142b10a1a94e2f73684f986bf1026193e30ccb54bdc84a864264e8c8a332d52b13ed342a4694a8991a47b5c9092e4a94653e27e57a4440c24848bb28e3232ca3549f5623ecabac70f465873d1215ca7a0fa32ca499a8c94853eba8b99afd3d8cbf49fa569985cc843ad653d24e8cbdcf6564a54d49097e519491c4832e5ee7503d9f63229d524d5733d4f899102529329a98434996215355ccf4295522e64e9aa258607da4895ac95965c9c518f64793b418a3539971914e4a94a32c95acadc2dc8f5d9460b68f65aa5630d)
(br 148
(br 126
(k 8 15 0x80a4432d3a5394b51bd440552176a9388a344a9422e0250d3f47dea2027aa2cbb48a64459760659e92a7a91596115462622fd227aa2c5f92a7aaec46d1f989eaa34c94b2428b17ebb1193d48aa352d4c4848c9124a8954957f1b12a5353d5fc1c2fca77a9124aadd1622441a64153435f9c41fe8b4c88b20d6e955d8539ac1f53a4ba1c2dea695658929334ed4328f772bf5340964a391ba9c7d4b519a47a8a7359252cd3d23eb9a0ebb4a95f16d4610e51c945ce7a22d0e3d5470124a98a7a1548b7aa55327b0a33e82448f25e36bf28ce2464988659ec044d57ea5c953211e6b1ea83a1ca340b0c154b22a4fa25d127a87d1c5073d45985d9969d2cca99ea250e0fa590f70711f46e7a8923ea5bd5464c53d27a9888b37a3e772ce1ee7b0722e8fbd52a8d)
(k 9 16 0x8f22ccaa928c6d05d966f728cbf38a745b99651d4ca693a6085093b1908b7baa5961c47f0caa951850cf49528c13a7119516bf5b9a44f52a4f54b519074645993aa6d0dee7b17e548872fd3a51b0c15458e6ac308b1ad5230e6a2cd6354cba9116f099e8654f4a32321c68611665123599a4c354bdc3fd2b1955236afe9a24452d5d5341de9b437b8691092466ac35f9c53a9911941cd17b8b3132bb5f8a5aa4d1518bb0a94cacc59906bf15268a8cd22fca361a941552a2a4b748820d6e9514620d425b1434d2e8c1176992dca33693d4acbf1fc479471929a534b629a8f65946a93e8771968f1423e91c1dd07659467f11e28c349ed424aadd3ab105b3e8b23887ba46321ee4ccfb4d0af4199632d475313d3dd6617c9d05fb6c6d0951d5c0fb4d7b87d9ea460e2a4599645287bb2d527d0ff57dee711165d88b2ed0e38a54ee2dc5492abb2cc8d94a276a9a865998a12a368a3459a321b41bcff46a543da06861324098658c645da351e47c8ca87255183d9625d0519a47b4ea9a710811226f4584adacf7270bb5882bcde2bd027b24e22caf4aa667a22c7b7b858ced468d8389e974408b12045d4ec64425021033d535632724e50d252676d1ee45d36328d65845a96a3116bf13b52d461346d4c8519742e8da99a9cf432d3212acb408bb28692a2ccb348f69d12a9299612a40c944e9323eccb408cb0febb4a9767a19681a6ac4369a216481588bb22d2a2ed3b0b74b51a356ef5))
(k 9 14 0x13943428e32484a3869190bb28deea99285da8c99a7acb09ed6596f50a34f459bdd53254cd342ee0e27ab79084ed6e65d36324fccb1462a47d4787d977071767dadd062dca3538b1a4f3d1533365d361a23c950832ed2a4f602b713d80c644a88f28ccb9eaa45b93f11e519f63206547aec849eea311ecb54d364ab10b10b7495634d7a8f51214ec6490c048cd35fb17020e77199291b040952a32fe62224711069990c6422499988b2a2ca32fc65bde32f517e23dee518f78c845afca1a32f7232849873d4cc969aff060933071871b32e7a2ec0c681266a6cb46d4628c54a13072b31b10fac90184b2d6232c4693254d9465c04808b693a4051b0753e96a31225488f13a57b2d720a33ec644799651aa5022445d986b94ccf4409325484cacca34f8bb23683accaba8d1a52ca91f586f70c347946155096588f28c2ed1e51c647bc24fa20f39196518cb28cb7190a35d996a5c260214f55c1f48632d8d1ebb0d6a32c6cb54ac64a0a3ae95da5c045c8bf0caa380bf44951905ba5c048951a34839015f8bb46c80d2d46c30479475d80ac62e23ca311e51996810832fd4665a649e8f74f5327b0cb519534ad7ec3119132b99e9090fb197ba3446d4620ca31528f5d85d91e55244ab94309152849f596b107b5c91f9884c973210995ccf4bf92bf5ff35)))))
(br 104
(k 9 14 0x2565b4ea36bf0b32757e17ec32ce369917e2555e45adc5fb04448c12dd2a418711825ba0e3255ca7c6d43808949fc83928929ae3ea308d96f2116e92a36a352875147250af2728da2d6e46cc15f946a58ec341768d2de4628e2e1868d146b70c396a86296a3a6c5cff528a1a645997e5784a84c8e2917ba3577070714e87149d322fcc35289dacc48e0e849438faed1aa323e96852e5aa352896a12a346ade52176991434c8b323ebb4694b52a8c93b0422c20e96a3528af22ca59319da8c3494305541d5d32bb4aade3af51864050a7a9193d5fe20299020cb3a5adcf551a3429d8659829d32f5908f51ea92a65463ec2eeb2f51768dc94264a9929d57e9d1322654656552126a35f972578af296a322cfb5b82fc834c90c4b97e1d44f55c7bacc7d76958e85dcf4a31765fa3a106a5a8c24e96263435dafe4a9d059d2e3e13aa392a144e95e52d3b519254751645d1d17f2521e5649ea5b754b8935fc7d76957cbf42ec59986858d88e97e61a94a59474f5438d986495768d5185194b1d12d12b49c752a4a54b272ae87849ca4b95292529aa5cc4a5a3e84cf43e64a8fd0d468d6089ea5a564a5a37298e8519771f177257ca5451943494b922516a507b22c4f4b71b5188fa4aa1a85768d5b91f46caf1728d18222d5e47d314f5464c42e9131f5da55fb05)
(br 96
(br 126
(k 8 14 0x994740cb259481f465a5c95f23e4948f52263a7c96c9aa52132f58e9257ca0d4626aff4a47a8bb1171b928b724df71d24af95f853cc422cc398ae47c832a2c499a4f95cc960a9d1018e84fbe4549f2871198e8659f5f2a3928b91127c9733d20e41cfa4953113254c04ca1f512a39a92504f5169d92ae60a8d23288827cf52da4c49b0c3ea0245d1d7a880a631d5ca2e962a43890132d2c92a3e9a91d3d501496967d14b45a0d4626ab98283ed2c4fa4cfb077498a1d4d0e0de6d41aed7ea511f0bb4051b179a898a64839f622cfb98a02a50fb9e8894c9ec838994ccfb989072260241e4a3ec879ea36520cb43d4f3125325828fb888809f6891f65dafc406b2224bf949c43aa74296b25a498a03594cbd63a2664f69ebb0ca29e7acb08b9391796a5307051d2ce64f88115e6f65c95f295)
(k 9 14 0x495011eeb92542ec8b28e4a1875780aa45c8b9256620da2dbde4a176419c42a64a2a636ab96e027705d9c52a25455d26f792895126f75ccac50d260b9a19c4a95d946bf266518f730cabaeca322e6a08b3a8f2b911e711162965b519f55229c5f892cacfb7ba4c41aec8b061388a93ea8cdb1909932cc313a1951aa39a8849528f20c9a9f43ea556208730d528cac458a6aa3528928cb9abdc55d764996ebf0bf92a8c9ca32107195188346447cac8d9ddee2e4478a3549f57ea5089518a94e4e24ea563a4cca32dc5896e54a1c518bb28c959f65dccd7e1069ac64a8aa5ee46453adc4394661aa562a588c349486d95a620619c4db29929355c8b9868cb0a32293d24a6d1730d9a98c3d87cc95761f32543516b7051cc47cc963a869c52a30ccb0f629d970f186494da24a8b30e1e1024acc450d7f2543546710f62aea1c95764951622546b74e90947c6187cae6133d1125c8a34092b3117221eb961c340e243d427794851a8612176a128df213561d5c9ec3d732546c144960a176a528c2c8da4ad663a1094ec144154e51a04a504aa8cb12c8812c5120fab18498e6a05398d62cb45c29c6d3d94643ca34588b21e36a9d0965c149594645939265971d9389d0da28c8e1ecbb28cc39a8f72fca34ea6428d32132bf132a34ec745184d57651c945da0ccb4eac408f50e3a6d08f2da7d264744190e6d5d8f76189f186815188e9bcb28459b4a380cd42d9865d946b131a963211622e8351a942557651ac447e124256305041a8cda4a84aa8e7624a4c9b44ca557616ca324b0f4586d1624e52b0f7dc756ef5))
(k 9 15 0x2fc5fa745f8b62334b2c449986bf4ea3c30c8b9588b2c5f65d8fb54c449092b1169d2a58624a5b0b6a95987f5dc6c494a959898c8516b720e6585da652a177075288f08d4c90b1b1666195e5dc1cb715e595252af354eb2d622943b8b13de56095a767f4ea3cb75fc941dd627ba424d4b75f89d2147b264b74a8bb3ec53d0a619165b1ee90a5cbf52c6c23c77589477b8774ad2acb8e86d1173312f270754f8f6242fb589327f2dc3ec8b34aa44598630d51186b14b88c8fe995da96230d0714888b3f88d5d8bb071488c33fa740f69d2356648516858d8bb1163e88b9ecacaba4f0d8892522c5792e43d1661a3430d3e22c93b0e4216b3d91b2530e1e24ab127c8b2469593d938208cb259ab0cfe9d65865a544953d46a2c3d87b0f6a759909659432452143d169d5bc14107212fd3a2fd762948d17622d7e25cf62fd8608398c8449576bf30d4a23f3d46bfe6a232989f63693154a94328657d9013ec4b845a5e0253df69942844cc422e027dd3d4b21034a2c995d85dd449d928bb8f8af25c3d8cabb80814b4f9093a657da547d95222c61c6c5b98649bed3a0da99266224419269da1a9576bf8e8972fc5fbec5f9164c951225f69508b2ed12a588832e3f3d0d72511f41e4222c83b0d7e48424d0643d2c2dcc324e96127435dafe4a9d0b332e3e24c5393a831164e96c979090f0d66596c9743a1499a3a4ce1e2672125b178388b9554caeccb8f86b08b4ed2c9e85d4ea0c5dafe4a957c84e96b45a9cc309f9947f9dca1afd3a2bc8da767b250bb8b865abcbb07b27ccb9287b7ca74fa11a1ed3ab353c7e0afd))))))
(br 125
(br 102
(k 9 15 0x11220c934cadc838a18dcd48d8b94056e173017ec747a98a18a5d1a5424fc9ea844cdfa50d4f5d9659fbd53226a755cc4424291c1c2e4c691c6e6a46c4f501348933fd32b73f52b8e88da1e5d91d9998c87a669318a1562dc675d87357a04b22dcd25c84d1d4a7d9426d773d4cc86229508ea231b26c9aa22bb3188d4751139935474732223f4c12de3aaf23a2666a88aed261cc7ea4a80abc285118d95e24aaf444f539aac3f4479fb35a48b1aa32588aec1a6222ecaf9aa4d02222fd23b0112d23a9aa85118d8854d5119f98c579ea0af5ca366a2be3a1a563889cc07f8eb04fd2de960fe9914a9abf4214d3119fa4d171712646e46136732b3235892f0af2b8af978f68110715f1b4be469910a3bac66a117330bb4c8a56090f5ba4c24e5e43d8243d6e8dabe3a2e4991a445a7e7b136b127e8327e4bdee9312f2c67e12a9b8dc8c9c8a5348a53c8a710a4d98aa560815c6942aac8ca9c955c822c38d863ab2d1c95d3cb28718ed453223c9b17623d5620d367758cce230d0935c97624d5e1731d13662c34878a724e664cd8b19608952729ba5eaf23a8ca5b3312f578286958ed95270f5b8b716e62aac55c3c9a92a484304ef3396aec8784ac8506af838992c49fac63044bac6670d022e67654288ccfd0f12e23c97559262149945cce6ab92924fd634ce1a2bc4857650d638788b99ade7a950971fc9ec867e1624fd033d87858a14b712ec199b1622f9)
(br 90
(br 136
(k 9 16 0x830bb41cbc2bd06b10b1c95767eb0c3f65e3149ba2efd27a5c96e62869264c517e891325fae5fb33115509125c98aaea7a2e45c9a47aa672f7e84ca848913346ec2b98ed0e428b23a3151d2663192f418838bbf50a494f514390cf446e8695c756223a892e44c9728e9cc5c91d4ca0e6a950b18c85890a5d1627b9f461a433d6282e62e4f4f73ed8c18d7e25e5f9ee713eccc2fe361f4997bb0e6a2436309aae5871b10a9accdfa9f1724cd3530c32cfab192834a868b32c3491b5881a50a8b9998c428bb58c8c4291b5893f11333849cc7b889286364c89765b0e7a08ca7b2f45cfc5fa7a90c6c4a8bb46e429ed8c9f8b9464952fc8ccbc42cf53510ab0a7b2145ccc314629c497ae67e2fc5ca1e36c37e91546c4951938ccc5553d8db0c8dcac46eaa9ec863aa91370d33d8da42314a95887ec85174182ee5e14c8f58cfc9790a29d631b918152999faec4f9594c951548b95f8971fcc5196a958c6c1ee6a27e5e27e6e4bc7b9fbdd8610a4ccfc7e91d54a2c978b94f845cbc9f3e834a5e8b54a1c5b88ea2d0a9aa5427c990c6266c218d0a6945afc13d5623c9923a34aa45491e634591941bdc23297609ee23d566591b5dac6670d)
(k 9 15 0x12112115f197e9eb171968bc3445e2a08591c6c4653222caf5bcbe1a25e8325e7ab0dfa16f212321ef15688af2161b232428a85d95e83454c33597f17a6a9445483bd642197154955210a579971b1825ba764fdea4ccbb6591b4fd5f4d86832d53217f88dc34316928c9498a8bb0b741abe1a11941abcbb7ad362eb10a641d0604aaecf7409c43dd1792a3c48bf6921871b10755986f70ab2c458b0e37171160fd45a64b13dd073b4291714a5d8a915223e2f4961c6c5d8bb418bb61c1c995088d2c49912f7ea0c3de0e4cc8d5e12e5dccc1dc6397c6c5893230c8d2365dac552ff65cd46582bda2b7304cb9e81a24a8e34357c1c2dd1620e8b509072dda34d1a2c1242cb8a8589861a4a52445bac4ee11a95106b157c5c4796e5088b9d83eac4879ee8d65aa64a41c2dc9987ba06868b83c840e69908d41add5e2650711a58add771715657976235ee212bb5bb45ea3150110283bd42bcf540a6a951222049aa542352a83578af12abb1774b7ac5c5591646d869d91b48596a97eca4879ee345211a29090a9accd1621a2dda3330953456f0f3dd0646c52ccc632428b9a283132484d15baec7b952c35082eb444a9a221efd9a9cd2308b2556e7e8fd12ab768a0d5e3dc9504aa0cc3a58bf2561f170a1aec4ca868b5b9fb21232163196084bd39a9c3d6f0d21e9c90f14aa1d2d6e1a5fad17a89722c4f6366b13295236b1186f716e4d4a1a02b74c8b73f4174b718e1f434a8318ef1b3dc405328b54c849b93da3858aa6664ce1e23699d1c4c953357bc35971d))
(br 98
(br 124
(k 8 11 0x111436d2c121a8a897c353d22a9ec86229710d888930799ea1a8b6589b2ac5ca4c42526b74e911434255265b9971521a454f24aa2d824f50d22a86b044f6322353d8aa1acb4bccc1f4a99e90d1563998649a760e5244a6da84a4d6e50ca727a9327a8b25e4267a97658978b66309ec44c68b32c58a1a2de7a8317e4be1a5b5099ea4d830f090b2e6e32e1e43e5e2232116e65a230f4188ba0e7f13b2125e2dd073c9074ac3d26af)
(k 9 15 0x489a359424b9122578c354a0421e7baad025488157c1c2427ba74a72bc97a427baa502cb1263f95e30c931175913e97897a0c93acabdfa22c4bd594188391abd6e1ef2308b9797f1712d4d88dcb496bf62f5960a940b991c8454b0c57c1d0a016c9140d3507175b8918a727caf9aaa59609fcf42dcb4cb54865c6c26cfe4bcce1b230fe1030f41c5d82b10c350a6624e1e548b1c844be1e909c55e43c24d032111a979622044a9165d9085d68abd6e2368795eb10ba123353d53a2bd6321659254acd10694bcb1548bf68ccc45996345062fc2551b154f5270f6083c9128b12e32cf54591b58d5e810f5409162548157c5c4994b3489b122939787132d8626c97867a5a4c4bb0d4aa97eca42c4658f72d25efd0a12e4f68b908589eccb1969fa367b8b19e97446cf74ce6a7d266fd4f88914ab904961972186f73dac61a4cc1d4a54593343d26950fe41926254bf45c5c52962459238d81fd4abf09b3f92eb1998a57bc35824b51b1272b091cb52a29a96a0d63171164f83da24a12c67b2112a50c276834fd8e42fd027cf68ba0ec616542cfe470d578fd0a74389f3314e4b4fd1fa86ccd7e690c127e31a142990afd99a7c2364fdef230631ce4a53ccd3e21cd22c429d3e48d335896c4bcf74f8730b64b98d633760a6c27e423f4999fa9f38aac8690d408d228e7eccd3e0e6a72ac9f58b2c3f4d20ba693f61e4bc4a867439a666930a49973d3f61e4352d0be4854f3d13d90b2c1c57e43a42fd8d896a1a58d092466a5b4b6d96428512ecb7bb0d5311))
(br 104
(k 8 12 0x10f17e265871b2dc25e5ba2c9b999654ee1ec121e14387a0d6eaf0c34a60e1531d17ef9608852fcc31870708ea0d5eb711d24d7e187297bb054b1508797e7bc1c999a83066693236af8e9074bdf227e7ba4cc3236bf2dc8797e7bb045babd4b0d17e5792930caf038ca42429d61cd5322529d0f79490f9aa651abb8391722a45d154da942874b3f84caec9b0974da966656452ce61f1d6084ac7429652296832563aaf087d0e3a45d0f46aed6ef51265790a7a846aec1ea992e53a54b0e6a26a7aa3415e9397899908f524d7e9d01a4e71b4ccbb9685baedea1478baed2620c9357a563afd)
(k 9 15 0x27c4c90a5ba2c116858d96e48622a90b71969f5891716335126b70b190b2e3a2fc2fd26b77c89f16e8b20e22d6e22c9330d0a27c95a431d30e22a952c54918cb58933264bf2c66a4951b2dc7bb2e3a4950727e8789399cbdf210a5ba2c24d1e22d6e30c8b42899cae22a952847a232b11d10b358d854a147b8896e8916e26b252dd261525bcce22bf095ccdf24853388849996bb2bc419269d9ac1d2b0d12a15f35255322a47f1268b126bb5289d2bc9695ea92fc9b93a950998b78d8bf4ca2d0a4cd1b15e994a8bb4cd1b52c84274c38d9762648d27c46926a91129557c5e3a242af26434986a9032c84bf8aa944d4ca1cd3324d7e08b5523a4f8f73544a5622fd2367b9119984652661d2c61c6c4aa330f8b9292524ce3b2b45c27a95999495361ef915991a521732d888b94643892330cfa475115caa424e522c62246c88cce3a9595854ded0f8ba962a034a136591ac45f9ee17f33152f716f0f42c741f56224d7ef9065a471b13949c3c49997338e8bb27e7f1064bc9cc75270f0ee659265bccdf246cf726e7f15222d6e4d88b3388a542928cac6463dd1b26e9ca770f08b0f738a6e77338e82dd1926cb699cbc2ec9b99afc464caf70fe12e9b2ee66b188a961a3dc88ccc21e99a6e223dc26e23338ea545884bd3625ea58cccc2dca59cc3e3a2325d9ee6d2467f1515253613658a96333388c344444aaecda4fc619622563b4b3f822d7e205634d0b72952f25ea1cc5164ac761f177a94b10152a6d1114a46d331eb2f4ac34529ea13630c93a5a94f223a475269d126a55f8295ea8b136bb23a889cc4a51d5791d7aa0c4a47ac762a934ac5dfac1)))))
(br 123
(br 101
(k 9 15 0x95c7424d0a4ae4a266f9267114ac3416625d272b9384ea1eb30c34ec844bbe6870523a24e0a4ad527c8589f461a3454a0a9d25646d2b928b10f937aa6669586b0410fa1c151d31893a868328ca198c4d543888449025c8b93d53b438283d6b246e02998ea2e42084a3d624695729445151162ae66a994311a8b54d462a6a325c1767a3e91a8b61cd4464e230e6e276a9c064212f3395c755221f1922b2910f9ac441ec812361e93c1454c8d82a3a4c454932132c32350794c944c90246c666b1b26a274f526441cfa7a8a91c62a8d94840a4e6911249d43509ec9491251cff565728d828951192ea84ab1721fcff54a342a5fe998ecad660598c72b5ca33474d48dd6428c8b116bb23e36998b395aa4349722e657051461328c88f54996361f44b91647aa6671186ad49685888161aa66a2bcb516a20517211464596a61a570d82848cbcab204157254dcfab10915889140b0c4943b902c35491616a61d0cc7210a96188b9d84b91e1a516a999c36221468b4941528b8c845aa4a392d0c8c9199e827aa41bd528b9284d92e4784b9d48124a6f45aa61b33084aa4c65353d04b94d530d99cadf2c5)
(br 97
(k 8 13 0x2a44db0441df29a94a306230d0a18e81747d548b9909198ea2e22106ad9571186ad421449542a37c8a51469f2b6558a34daa428e7af90ab26d0a0ca69116a551c3622c510d116a388888a2c466230d5a90d60883ca5a2f50a36286b222ab5a8f540582172a524a83a22b513583a22c5548558ab88a0eb5598214a34da94c50a526c46a85830514628d3626451a3576f568c8c5296a4458a2944950a8891126f1d50ad42c50a88b1552294416928890508554c7542b5031aa4a14b66a2b252a2e0a88b164208582a744966a11d4ccd5424a442c169288ad56611335314b91125ccb44289b6088e8fa4d4e27b0a8a7cb322e6e655a829512a3162116695196a549728562c461a4544a65aa53140692254aa3968a330542294b942c15a31b)
(br 93
(k 8 11 0x549055c8952059a9321a15e969eab31a24759a9392a642cd6a668b511ad182868c14cd7cc1c3e61e19a82a8487abcf531852c34953d4829eb0922a7aa0ad11775f8bfaba1f2549b04669ea1628eb045cacc256c152aa64a2a6120999a9c48d26a11af5445324653523546b320e0b1479dca19289fc9622a95a860a0411e51a048d92ad441d3228c9489128e6b0746bd46093624aa3286acb051b0568c8c2230d4c892aa488c35820c687c342450f3dacd9a166772424d51d54828e6a8123a9a9ec8ea6566a10b386c456a434468a19aad41ed2a4d92d24aa146c15a31b)
(k 9 16 0x92a7c5295e13e9588c344960a8887d5491120b254f89095986abc2fe1b1145b14a98a14451615f074653e0695092a44c1488962c5050c05531d908ac9a48915247842aa54b1d12a4744a9a4ca3d87b0c5349528c9953e575171186ad4455355a85665a9aa958a24ab5948524d2b51495a959292ac9a58a7b12d34a948d1492fd0a4dc9b912c557a7e0ad120e4c8c59288e9ea8f445075a847a2211f3583b3483909479092c546c503ec25019aa2283ad53e2572526a848a511eb19292588b1407129cfd2b429250ef3583847c9622b55484ae3aa941452a0a88c345792318d424a9339593554c26c7188cce1acd26a162a992854cd5fe147250af2846951a2e0a0e245c3622c51193892520e8e9c5524c451c1d2a464c590844cd49d851aa6af1d0e24a95799c461a414af52656b58daac213290f71d5a82364a7aad4cd2925c8b90f64d4e252d1b495a85ca92b568c1442a0a275a266be60e09b66c9455ad44d4469632b6684288d2c66acd848f5688389522151a4148d26a2a64a7aa96966b2ad6b071077a9071561ae97255aa642350511a9b68a8e4641482a1a4588d474b12964a8526488a0a44491458a4c152915750cd44750d5c8b13fc87c16928592b348a94a2bc51a7c50a360ad12520a592ca452cd424a9ea9269518408ba9ad24f7054749aa3a99509054a491cd4949ec2260a2932594a3a24b29225199aa8c8e90d9aa655e11b3526aff17227c7f07ba1a6a632025c9a28da4c1421a92aa486a56b952c750a0851ee6e0fa7b4766b0d88ad636b3))))
(br 127
(br 141
(br 104
(k 6 9 0x8ab0d7ea517e11b3d17ec3628bf8aca43f44cafd662d4bb2ccf60fd5da551a3f442885629fabf61cd45ac74a48bb2cca4b0d4250c39a34972a6bb2ce3f05)
(br 89
(k 8 13 0x2c45d9014ae42a5132888a51569990bf4235967e85250a659fc1fd1a0b6853790f16cf73511616cf6b70defd4ec14889254666a10246cd44d6a6991967ea224ae3a11aa907f88ae4999aa5454d022251a4ca8e7a2325494a4ccd44053d54c744ecde55bf642253251194950228d4a1ecc34ccd42666a265531d089529114cbf57e4d414e8926ab99ec442227fa187b30e6aa10949fe561868918622c7f46ae66acb82ad42851a4463241450cd5113894914982c951d29244a125c9633521243e92425425ca028d4288d29c8ca949511a5ca15fa4ec4953a162912254e7304f558955fa2d6e046a860f4916e7e91b3d083a36462d87112ab75fc945251a5249dafc5b5bc0452849543354693558c6546cd)
(k 9 14 0x6720ab50c54051acd18ab1142bb1014956a094a346350c94a4c059aa330c4854a13abf1322ecc352c85fa50c5293ac382851c54fd2fd0560828e768887ea3aa30b97eb0d97215a8808fd2de42692842e5254ae66222b940686ab11a2fe4a80844bf5192dc7e96e8cafe42a366a2c7e9210959a6529d6288fa232111d88cad6a12134adcfd2568d44446cd495c759a0639a9fab911d999175b91145dfa2571110731a866acd0634ae3e50a22b55d8a9a3a5756382ad46295348d6b21658b70997ead494a22c51115a929253254059a0d3054452962c5d46950c35c91958860aec8ba8c3e972c3202484bb30d731d5289528cc309551afc5d9964f452c844b916bf61ae5fa11a4463a9512a47ac418e3e88942bb1160c639a352b23b214a89aaa67358b2c508cb5888b5fb0c28447512cb98a324f49da2c5fd4e4a2948fa221a596fd2631d909314962ea35a816d1eb10a74095626a4d6a67358b2c8887d5282966b5324a96c5d62a30cb948850bacb1972929511908975f84db2d6229432e6a9e92596ac51151b0d8aa9)))
(br 101
(k 8 13 0xf921219c988ce47c25524750141d19a587e95245d2e42b5084907a5a42b154860ced4b7cb142ce0a24a8d12af97e92b3e58222ab307d425464148d55d6723106548812651659858e7a95276472111a548a9a5cad6abb20a4ec496869d27a2328d9d919a1ad42133d4656a6289927a91c952a50d190c1276872558aa66a14659962b518a4f56b23908c57c88d11a9d304f5094a352a5889ca354382ad45594e2a58624a61aa4a6982f949b16570f)
(k 9 17 0x334b10d1468d18eadc97115415253d5620c68bad4c54a925162c554a8c1eacd5b81ad1acd2c49b5181ed6a1c59b110424f6cd88c3e56b30414f54db061e1365a98aa9518415822d45a98a9788cfc688f56081ee7ab5316230f958959fa7ab0462cf42a4b50bac5888c52e44cb44f57e87eae4b583c847e98a2227ea2d6a116fd01364a264fd9ec4516b53155241cfd68afc7c92531552b1117558f5111319f2c54d8a1bd4243258891d44529485eab545a8e66c30d1116c11174752a9285fb05075ca942a57e17f173e52a13252c84296425faa4106838a7214ebe4558d219d26955c84abe43e60e930957c8bf8ec7da2fd1219291d1619ac1c68a43255089f88b90c962226aa923b1723ad18fad4475114a8957c825692aac5c5c9351fa694abe60e22e4acd0999098245d116691713288b34a4b052a1fa8d030d3b219aa52304fd8ea65a2f59990524ab524acd1ea2d60e41482c1c2851a414d216f63275632520e60bd62e9509b232838a3929724a91d49536a56090722e9fc956aa913242496a12cd51acc23ab75a823542b78290526446c1cc11328e894a0b3f46addead19193f4b44a99a68bd446952334c3153232d67e1631d99a3c2cc54b0d6a23c7ca4cb366c44235a22968d7a9050952c6a2f55a93366c1c4a89190f49a560a22cf924a8e90f4ce6a95668d10f68e962957ab0656bb)))
(br 131
(br 101
(k 9 15 0x3e491abcbb928f9152bb998b12bc4d506bb4ec342a66627b254cd2afd07c93e599fb25468fd16e939fb254a89192b59a357648cb59767ec9422e1e7eb0d3b051fa41499bd4fd4f888bd42349d5c9870595811a63518990fab123577350439eb334ac442757261c161a2c72517333414254a392851c942e4ca9599bf5f2c12469991648d5e212426366351899c444ce5e8113e22491a367d5192507319d5637ccc2ad46c3a6ac55227c8b12942646af2522562215f23247094ccc358aa6562232522228d63331352c51154b0e4228c5490957946b12671104694754d2aaf2757261c161a4f445b0caf2aea30674983ca12933f83cc3c869fa6f458a126c9f22d821170f0ce4faad47337cb14435522a43e8bb54c3562046a8d52599349792f4c8b31dd1a434a958aee6a3d4fd2647aa7a7ea56950951214f6a64866673558c345846892a34fa1f6133551aa44e9154ad1a7e89a9fa812469aa354643d271fb1b033a47538dcd4469532b9e8fd90ace522c491acd2b12795a6721266599339084ab143f916a995cf4b1858a548b9385da548b99c36223f48b1872b2362ee7227491a55730d0693fa4e4685265230e6b6d8d81ecce3fc9c579168d95ace0ab5)
(br 97
(k 9 14 0xb5122ab0f5339370f0828c57ab46ae55cab93ec514205f4e86726a5f4685f62d5dead1558a94da8c1de1a54850c14243354e90f09ea346bd5a2bb222304b52229ca2a9eae60a24c416927a8c13149ead6228b87882a74a53d444552b5046c15a25ad5c4e88b5296a7ac3d772b09d162b5398c51ea3d50988885031a26229f2ae88be58a28491a520bf579abd5a2ab518b516a628c57aaac7aa6abf1a22856a0e252c8452cb58a1c4a317e51b443f642b57aca4242b97e98af90c152851aac434d21c552bf62921121629533d05f194695fc356b1145887be48bc543e572fd07786890cd4b15ca941fa9aa6422f3551a35a2f526a589427a90d21aa988ad577330c596862cb64218b2d588a515b42cd462cb57e16251a14a521a2ae852866ab513528468cb546c59181471762cb44553d5a8a917e8b11aa362a865209f7eae48ba1ac514ad114a60833a34529c56a77071a49826884eacc2fd0f4e94a8b5ca142d4c59093e0e2b559894a928d68a860b1b)
(br 93
(k 9 15 0x117050a360a41487a35ead121eb5092c14f9a5aae20a8d3e61e21f0d415724a50d3d452d1b0568a4c689115a88d92888ad52a3351115957e1f055c85ac94b94c817f2594a22b51f2cd38acc95892acd9a0ab3b943214ac0e349348bf33542b35a8b568852cb40b551c952d14735a5a342862a2ac55cd59a868a396ac62e28ca5a8e5cacc2e65a404c1156b946859cb563172c62ce3e50ad44a896bf4d25355928cb32b2a146b460b1b1fa2e62a7a86683ca35a2f51ea668bf5ca969a103492fc2d47e96ad15192a7a8f566a366a1431529b0d1354abd5621529d142953f42c490bf4ee2dc90d354216317485eab522e4852b143353d52acd0694bc97a356a235ead194854ae44bcc117eb186a9486bd454a42589214ae7a86ad4508f58b9174ad2a4bc55ac61acd8885526ad12e424d72950ca1552a0ab3b9269d22e2764a43cab8fa55a227455926955cbf486a222647116265aa8ab13a559de6a2dc7e9a44e871559dd2acd7cccc668b75a884b3438a429aad566304b9294305ea998684ebd4b5415a21324e933529730d20ad115e445354ab34869a254935434ee2a656b5978994143e95e45e0ac112524a9a9ea958b83fc5d0926a7159b341174ad6725414d22cd0d414ee434b37aad44bcee25e51cd61a0db590919ad2c9a93535a8dea2ac4b506a11ea34942a382b451a03ea12c13b84ab044aa655f0d0fa495174cd2af52b2849010ca50c962e45c3285750c949ac2566cd16392877868f523486add2a14ba6c5c84cac3ba230d54ad56323)
(br 89
(k 9 15 0x2d50519af9105344cd7ca2c92a0a68929252889299ac259a1a47b2343dc44a995f58c9d3d87aa2d1b055ac3c2561a2360a07152c15a248494a5452ce254e4e1ed1b055a8829f34b11a494f70f66abc66882aac7f5a83393a13a46aac9b84b3420a6755819c9d82a1a712a47f3491ab58782960ad10714f8a5264529329f35ad4a5a560e28d4db355e20a7a91ab520a4696252b344d64a8b9354344f91a6b5a8869c47a9ada33b22e2528d2c64a26a8d2c6129b51c8c5a8a4ad4b924a2249180b34455723f59b595295145452d465459a8d9a851b356229451b443fac44f64a4f66ab52a2426ca4694a22e4d6128549562cd9180f6a1152695fa424d67a1dcaf7ead42854a5a811b497ead60208d5aa2f393f52a19ca3246af0ee34a4451ac4a192b365213548a1e7ea343f493a6a7e9ee4a1fa6f45a741f69248572143492e5018b8af285291faa7d242766a7eae64acd0a8ca63e4e49e8f7295096b294fd4d5720f6a7929b69c452a86a78879164d2943889329b6a3412b5394929b1a9efda4ad428c9f5294d4d52926a0f64f9c6da7ed256a142a346b460b1b)
(k 9 14 0x9f54b14d11ea4fad4334b586884ad4c55484aa0ab50ee7aa75a22a45ab44cf0f08f1ea9f5888f25486aa4849ea9f5a82248f58aa4ab95747a7d8a3d43489d7aad44ea5a23c9fabb15a2a30955a894a558a13294a559a256c512b4ab3440895ca52ab53490d254a946886a043d532952a562334794f9253d50d18b050489c60a691464ca0a9f68abc339212355e16a62c84bf0ce3995ecda6829239ccd9a8d9a89aa145a99a2d58a67286af5884d468c855ec52424aad45790d31833a462e2bd3ecd11e6292527d9a18a54a1431932af86ac6461a222e421a4b1548fd153459a32157b144a96212afd90ad4578c528450c85162744cc852acd948cd2d4d109f668772156a73142242cd2d4d1a1a2c485422472545d8a1fa9f121a1a2c7ea42955c87ea527313f235a83dd0c6294d434e27ed4da2af8282bd3e1530962857a7d6b350a562852a7d6a314b51353e9532558c34929598684693eb53166ad114231445ad6421a462a344698b5368ca486862c850d9289514234a1a8b27d6a25a7b10a9f10a245428d252479a5a3050cd22ab5152c5a690d588cd30454ab282a52c518ab19688d20abf10527d7ecd20a9a90d495154d676b53145598ab1428314d30513240b3466894a54d162a34b15092d1499c8d196c14589494951b3524a3153e18d1a21a92a05632319a689291a49f234b14558aab57c5d471b)))))
(br 101
(k 9 14 0xb14749a89a9dd6211659a15192664ed234cd62778e925266919dd2b0d22222df2fd030c9395a2d1a21a8b13d4ae4a84891cf45542e9e4ff2b61acd3a4ac9e87f23657254ac14619014948ea55fa09d58bd42e64b05958a929a9909528e6a8d03f8c63bd25eab11163b8992c5ea14f334ac741872b9c973058692b4cd050458ee9eccd2afd7cb044692a2562250c1dcb69fd1b238281dd1a950891dd561127353ac44491b9eacea32322652a08d3ecf51951a2c8e84c841549128ca35461128d30e0ab39a82365288a54575253d4c62ed52b11622c48d918576eeaf9ec4eb0c949121bd728d59c16562c5292564f52b929eb1111222b2ba69254acf54ec142a8ba2a4d20bb18e868908ba1a65eb1d908a31324acd43fa56254c612a4eaeceeb11579e8a313d54ace76232a9998773d4549733d91c745c8ee0ef492e64627ab9059ae51a61d66570586ad4519861d4819791b2bc1067a448ee4d9f49ec256208b30e5288cbc5388498cc34dac43192f1268d246b194899cf6225b5312c72324e0a9595829e468108b49892d3494a75032f09ec452940b0c0631be9a9154ac642212b11862d4b91e64603ba75729395c161a18610a574f33d3f517314ec28c98a12a9278ee4643ccf517331165b5314983ccf50584888a54b1998b927a1e490a2e9aa961cadf2c5)
(br 97
(k 8 12 0x4fd232ccf920ad109aafd23549a3250d18a9f23460b2b1155291b4ae6a13668c944dc364626d0d314fd7c8892cc235667eae4529fad182d243e5fa3e4a36284e94b1922452a6c86a0b2b60a4c4d58a8e8b33460a166458b38ead5323e50508b8b91b4a51d54ad454905689f2c551846c551d2a4d115795be41434aeda9ea35a30560a8415295c95190894591554ae54a4642a4b98a8b32a48b9283facca99ecad6a2a4919469b17e51a2d1b0b109b22d52bfa68a4aa67b2b62c44146ab8b8ab889114596644488a2d8a1469b0a53ca0a50d468b14658a3a4165691c358248c4ccbc7e98251897a7443b0426d022748546a8e47350a551982294a19437ea5f591465d937234cc7460c15a2f5)
(br 93
(k 9 17 0x598932be1a9921a8b91d4450559854a944aa6666fd16e254a94663a7e9492528e8a99a8f71b082963498b9522c52a41491a76b186adcee47454966a32424151d86adc2fd0559bf63e22cb31671d11b59952a308ec6e424151d8badd4212b2328cfd09924ab14aaddea0879eaa48eacc5fa4725087999468b9671922e59bd47a884accf72b88ad4256560af4462e4447b59c6dfa49486a2e2848cc45671b202869f24d51b59c254612b9ac3495be45797e2224f4d9ea26a9395a55322770122491a0a3bc34f916a92a1a1dcf58b9f2955bb344e9251433511b34c756a12a46c6e0a26a91a35ea2bc22e5fa764a275258ebd532212f509cc75ea9511a2a4a3284494d2958e8773d4a182ad56e264b70f9389ea8b028d32f58e9f29d23a82c6dfad11054062e6889288d2961a6890d4aabc66a848b9a343318d12224150d3f4ff1751850c142555e50b3482bd40d15ca360a6690533458bd4c7431ea4550512af58b8cd414f584866a050592a4e5622e9580c516a945cd1119acbe53b150f9498f94a94d1268fc754b0d10e3e5461a31d0d12e62af94e90d5289347d114abf44761a1952b4a8b9255f2cd16216295888d18ebd6661153d62e9508ba555e7a89d234a50f5a4a12b13bc344ac4954a9b8a84da949586aa44551d4e850a360a2b31d7ab4646c1)
(br 89
(k 8 13 0x1290aea0a7b5a8b12125a9ed9b1111d5a99a5884ae4ab54c8d116a68cec92a12495a29b5189d1054694ad1088bd62e3d6122ac58a6e4acd5bc8c8ba4a4753516eb12548eab2a58691d445fa1fa8d0b73f6925663e9d8292308fa3547353f44e8a352c74468a352c15a221a692342361b2317e1ec8d5188d1dcaf7eca45ca3311084cd50a349430d1a1d6535444f6224d12024acaccf57268a151a2928927ab926aacb44a4973257ec1434886a24bf4f50a0a344c34d11333d5789950a231d5a84f64a8d13584a4ab10695291a4d5631724a1ed1f17f259a858cd4a58c9255b8a50893b95e8d7eca450d35519654055e4a5358f8b10b14dc8c565353892b469094d9fb53a4c14235422de1a1728592c742c5722d67a8cc459b1b)
(k 9 15 0xa19e8a1a991145ad4528a71f562c514e4c8a72228b6288eaa44a5119ea3a474894a98c88a3a8b5ac845a85ac143d8c54da548eaa6a627657ad4c545c347ea1a15e8915e58a6cbf1125f936956688ea85014349a9fa8910a50a22bf5a87515ea51092266a82a528d2c51162c5c25eb52644be1aa51425a88516d8a8d9a807f1a6a73d46b165225e812924f6a67b1a434a942156a6098a8d828b516aa114aaf8eb442c52a474b15484acf54aad4869eab109b4ab35322d4c518a890632556a62bd47aa3a23462a0e4ad1518f547482a4a7ac5c11757946c5146b5a6c345aaa494a0a1c4f514b3949451a663ad15b88d25c5294382a2c1cdfa9511d445faa9135445054a931404475465895b82c351212ab7434475114a87d25546a99e9118c8256870595ad498858d264a2fc9b80858a149917e4da061a4a51d444a19dc39afc94a3a889329b4ad2acd14658851ac6462c4a39a8a545cb711245d2a56d16a394845a8e0a2a45365651ac622c50a31ec51a366a28c9e8891f48d51b1652234579355663efd286a382812b25ababc5293a5a9461c61b3b8eb4636ab))))))))))
(br 97
(br 98
(br 124
(br 101
(k 8 13 0xf7079424f736a848990581a1e2adeeb90ad45a6e22ebe7d884cde0627a92c4dee22c4c529898919b66f03478fb41c84c4c1171341cfab94f9114d43cc8ca8c0c4d686631268b8787b827e7b314a6971350c9e9253a8891f4ad3193f372121dcf3237fa8c27c4fd2c51d164253e0fe37a2ebf3389848c8b25d3f3383833c4c3fc8c9193d89d2dfe4d49088b92d3425ca737884d7d4f3f86344ca74f82da7c1e6429b0794266e91a8dff3d1169e947958afa2e66fd81840e428ca2a21b3349481c8445c4ebe6f2662433d496267f12581892c0cc60c655a8e26ff7b95d3dc3e95b15121afa4648d2956a233d4344ae8252e52fd2861629395a662c43ea8ea24cc95c543f8ae1fca7378b6cad2640d2b7fcf4f24f521127134593325c630ea8b7bd361ea9)
(br 129
(k 9 13 0x95c4490a522a45192b549c69a2fca34ec1c40863204935d8b11a49318d464852912144cda4652144d764c498c652108928c4d3b4d5b92311611e4fd1e565dc4c9590ab983895aa49987d2e64212eff9598e233d13144d762970f21e4fc4d465353d29a22e269d2ed6f050f62851e1625ccf50a0f624d6e1b51ea10e2408930de8b23d421bc7f22c8f3cab57624c8b27a8529e9fa96ab85f126459bc3c9fcbfa9ab5520f33d0bf45e968b10a2fc939539bcf4da2bf3d1ff2956c242fe924dcbfa6bdd460fe345473d4cc408d21ec8f28cfa26ca37ba674d08f52cd68997e2bf139993751ca4a5c5c3c96e27a6d478af88f9ba6cbf51c153b2524249c53ca45386b5ccce3224f4d414a5ca6620df334151709b9fa9729929392668b29a92a722a5059888ba748b99d2ca388b1be66bb8984f49d5d89d538a706f19e273354d3427e2641c7b90d1c5689d5386f2fd529cca656fd)
(br 136
(k 8 13 0xf743d17334ac3dd139996c3ecf7928f7868a92267da8e7b371f61f64a2a4a11f47f8bab99e84fd1642c4dfb210bb28d120daa35c826c9f8389b7bccd1309f8989b5fcad521217f88528def330d33d93f45c4c5193f5d93f69bec5f8a7878b927f132fc87ac52e3ecff43d7623c54afda72b31d3428d368388b8782b67ef743e464fe2641d0f0ad9fc4d7627a7ecfc4f97f071724f4fd549770f9582fe8e9bb4c4987b215a65d8b12a4ad3fcfc4ae2a2ee7b0f7da1c3f442d353e434fd9f9f623cbf14699a7e0e2473d434ad2fc99a469f7b8fb48c9e9625f8bb43cae1e24b1350c89869a1442a8e4b3312e23d772b7faac7ea4e3f50d999553f61e0fe99a1a853f5a60ad3fa660ad3f91f337ec4c4955a7ec85762469ca6ed343cadc9c86ccd4717)
(br 80
(k 9 14 0x44c2744fd7669cf4bf899b418e7a4f61e22d191f651c9389afc6992155d33267099e93aff92a8c24c9b3ee1e22e93bec5369626e66ff1f70f5190f21efb09d8295743c8ba1e9d4fe9b135dadcad9724d539829474fd3313f558bf95d5e4a34cbb28d0f07fb4e4b331a68283ee7ebb11e23cbf49b4e4a6d2265195b2e64287855c96669da6851a6628ca9cce132514628d561099290f2eafd165dc4c9994650cdab90bb1772b928bb13e87cad7234c97146ab1a6519ec47aee27579ec1c5a44797f2748447ccc90a670745845c4c89a4b332ad057b8a6a4687102ab45449c161e12643d171341d151167bc955241ca4c3c4588155836a3ceb1314a44e9b150ff90837a4c8b23e267bc9483847d5e2623d2b44e1f055d831917130ba7b88ba388b499f6bf0fb286b5a2d2620b3191c3c44e6284a2a4253392bfd46ad26695824cd32ee4a4f5732b0b990cce0e1ff3d17298a8c539722fd0520a972ee932b8789593355a7427ea9a4d474ce569714b3393aa327e17f274feb62a70f24f0517f1749a6623c9f11f3f29693afe8e8b2ae3fe96174814e82051e2ed7d0f45aec409337f84ad0ebfa39338bb4e26fd)
(k 9 14 0x246a3092ccd2351bfc45c435132751bec44cf743d5a4cca6c3d6e49c87ccc1167bd362b4321a87a268bce47da2e7b9337fc954634c99a8c4393d958ff51c3c2da1e45cab458b94b82d9569d545462e5a7137e88c8a32ae4aff43ca68ab146ad146b79e89d28cd392c4c3d887a74d325e561fe4fa75351ee9584f9ff2599d344f9fe959333dd721bc8f3fc9f89cf557070d383a1e2562ae1e9d15697172d389bf6ae85034d365dc9666958fd8b8a1ab41174d9eadc5967afd2ae1528297e7129cb97ecae1e10f2fd0229687d0d575484f67e5b43c8793dab9bd76ad1165dadc22e7a21e8b45e0a5449d13e5f96b87a2e9a43c45a1d1722e4fc167245c9f12945e96bf92a8c4ac51a7d3a4ad3f54845a7ea93a82ec97abcac9f96554e1e8b4393f13b278288b05b2fe96a32ee2efd8989d2eca1c3c8790f5dadc7fa6e29a9f93a1e4e493a97258ba8df624e51869cfe4287bec4fd0f4593f5dc4c4b90f5d93f3fda73307fb4eb643c899729734e563fd0f5dd5e0e93)))))
(br 130
(br 104
(k 8 13 0xa5206a715707142fd20e1eb074491b3f54e12992c0c7a9270752891a36839dc4c523a49238489194c0c4a60683a4d5ad3081a9d1e7e836a348901ee7f0346a9d6e4fc7aa4a838f587a3c46cda53436c951a4c53d2eadc98bf54220650923291411466241eb2790913dc255abb01599a9ae5b5b2ec5dc3c2fa1e4045f3b93ef7918a10d25d834d65ef2d0ba27a5d44907468f72252952bd63624617e4f916430e29b9fd4a6914e5da8417e8b93a1224a9fa5a4e2652d4f127a692591cf4a9a964969f3124a535238dcde06a3)
(k 9 15 0x27e8da5c8da8c488935cb4c27f5b5caec2fc244b92952f2f8dbdc14b2f0d6499bcbf958bf8d8a53d452c4456a4ccb878224ba4bd4b1b7b84b51e49cde9fd6cf743c34a928892f2fd1220f2d444cb5cc6c888ad4994a2228f4f5721a45ba4d1144c4e1a292a540488c5424cb7444da2b7114485f0ad225465ba92889fc7ea2250a3d4b1308f5d94f2fc9abd63669c1e2e8b1a60ef492e495a24a70cbada567f8d8a313f458cb4bcac448cb5c8d31b8384796e83a2c88893a5a8cd319641d1b32d164b9a72b14b518a5a8cd225c4e696a34993f2b6d32b654cff1b8889765c3626147230226b6a331844a8c226b62b66f212227ac354b1b7ba7c23ccb1ecd24b8935192321f3f5d81372544c498ff3736a8c888539b636975891b14a56c4c26c932de7e17651a6c519de461467707f43d3f9ca469b52c941455a7e849536a32b45d936b7226fd1fe5bb2cdb313c9312621ae1a7112e4e51146d47370a32de722dcff8d9371773f88c4c98b2d1208965c9d1b0f62d4912748b3491b053d64db273c91132c44dff1b2272744d341426d92891112b52126d1ee2214ea12d4b97e83da447923688a2689223095688b27284ab26d0fe44ad492aed6f3f24e87854e727ea9a6d89cc45a946224792e45c86d3cb2cfe2dc691467927d4e21e494ad1ecb79f9b577239e865a4b2316b2b49c2b5113f6924ace2122ad14abb0b638ad64b3f1119b9312961e4951b444fd112b79fa2c95a7e4fd5a4dd139c87fcae220a323cfb230a5136ff479113fca524d5a17e9b5bcfe4a4fc284a79f94b2b4c5fa6d9485353f2964a24b3f4de221f47b91891a6e36ad24e14f7fa6e3607792bfc9f91a8c112ff49e620f34f4bb2def03))
(br 136
(br 84
(br 82
(k 7 12 0x7da5c932aca78ba978835f84597f77898f54aca7a7efb4bc95c4c4bafce2fd10f0e3079a90722e9b9291526a4d6ea4d44953645c5e2a7d1253b91b3f9b69a0fe712241f8c67d03195733839374a4ab7dcd4a3a6e2fcff94925a6c0c8c8adcce0e4cd5b8994f29e5fd6d4729ea3ab67f7dc5e5a0fe5f43c87a268b7e8912248b1fe1aa3)
(br 46
(k 9 15 0x3ec9483cd43fe664ae2a4cd2183a7f3d3f47e8fb12b879f6216273d4347d8bf89bf67e4ccf743425669a167f3d918b6cacf726ea7a1e2b4fd9fbee2a4fd474cc90a571521e34cbf99cd453e670d0bf48cfb21f2b929724ae273d83a1c3f67e4fe0e20ea4c3535999252668d9470d3f6b622ca1a669ba8cb687d426aaacab4fd8ac5c4ac4bd6c8788599c1e6a4d5334ae2a28ea7c6c5fc9c4f97f33242ac88b42cfe1a3fd0f12b4ce0e9187ba1f252e5139fa1cb6973219e9150faac97289cfdfaab2c210ce244895c6d570f74f9ff210f710b134f8857f885224715fccc428893dd370fb684d9b49197c429260beab4590f17e89ccd0f073482ad3e4ac38ccd7f0710e46cd33dd3e21e9f8bf2ae67074597c2fa2665a2446cab44d4643d962671321f2b7ea5cfa4549fc8c9f93f2fe670720e4cd374fcbe3f52e7dac842cfc2ae7f071124992b4bbfc46d2b9ec3c4bbdd734d)
(k 9 14 0x29e871ee43a143d49ecac42bed0e1f73f7b83f52d7dc5d471510f438ab7ba2644d9610fa6a5b172270d51c8c458f722ea3b187d22c8532dea22c458bf2b67d976a38b9572d434e244c43d364593ef71fe2ad3ea30fa2269589f9990c5f45afe9a3dc5f8bed30fb0f0d32fe5a34cf7869c47d8d32ae664ce2e13655cce1aa343c1c21eee535354344bbf4e205f4386b236871361ea9b55bde9a6d0878d843c6d2f918ab2fe0f0d1563590e43d1b4ac90bee2afd4293324683c8499a066b15643cffa6bdd9622cf72fc5d85f458ce2da1c35a267b8f746d0e43087a1d2217e7bd35ea851a63586d438877ba6d5a8110f49886a9c86a9a938b8d32fc5b439560fe449b441d234d9127d103a791b87d348790f8d87bcbd0f7da1c928fb8a86d17c8996899c1e1a53d0fa6c5c21cfa43d1344aad4617c894f440d132d206a7846cc681a566d87d348790f44aad96b1)))
(br 79
(k 8 16 0x1070a369bec1133312b44cdd7e2e4a590c0c3ed3351bdc99a562d93351e429b92d3f67f1314f34d3f7d851a26061f4a1244891642e8d2858991b0899b8859fbedee10b1310abf08da8d133dd4a9111b5183ea8deeb907d26b2d5197e89318869030bf8da7efb0d65fc4cf7a493f46c5fa27473de329112110b0d51a24899ee51ae4a34d24621b1b4accb4b825dfb1b9f87f2363fa5c4d68ea314ed37d89728c4bcce0e11b29afb44d6a8528cad7ba1c8d889c1d162e5ee086a250b133dda626707065a24bb2144c4d444c34e2f74b83dd2744e1a20f339aa2546ab044e6707458fe0fead14d226265fa15a61b48d116a520e8a92222d4ab911355a362df1b28e8ab4df625b13ada254717)
(k 9 17 0x25e5f1eb0f1568916a2fd421ea895687bc3d56811fa4887b5090f1ee83a265f449072ad72a5047c6d4223d5641cfd0fd7da1f2f1fa83a4b211fb135d842c542447f26d4afd698f544c969ea894545582b6665f698d30ad4094d2eccd7f072423f62643d46a545c5c51855ccd2e22452946b95d9a64bca79475fa5f1b34c5594a34d6256d233f7d84d956519965fccc5fc6c51cbdee27e2accb99855cfe2651ca721cab7d8b1113132fc8727ea7aae36970559566608797c6d3f7d82ccfe26bb11e5f869224872ae7e9788d8f62150f3f4bdf61c455d6e0e10a5f8ff518bb4c838f64965e25e972f88dd64fe0f6972ad7ef74088f2fc45c87699565fccc21cab8d97ef708f5595a1a54a234a55c83f91f174489122e2b4a3a6956895fc4d170d1fa3f5254d45b9133dcf6137334dd47775289728c5fc860e44cf72fc8996c3de5a2de7b379f91311a912b28114e89ac41ee634884296a2151e24c49a5dff1312eb10be7fbdc294d6499eebf40c6450897588972fc51a267ba344b97eb1489645397e588f75d85f9ee9b5a85fa448b1426d519a422d46589ee2568b5f85694af728cbf3886b3dcff21b6d2f8f725cb69227fa8d962ecb525c3f9fe479b447a7e5fa2e2689a68ad2d4879fe52c84478bb244b5294977fc4c3ed3723d1222e1e51c89ccd377fa8c5a9124088952afc3ea7a4fe4a658972d50225c9f9fd0f27a92bfcdab19487f2fc458b14cd36b520e4fc7f23e26bb226918bf838fb4945c9b48b52a8e2f03)))
(br 127
(k 9 15 0x11b07aa2546494f540c5c12234d264ad11463de363dd964bcf70cb55a8d3e46d076882d57e2acbf16a539571909b16cbfa6956a942c6c8c842a7a46d7f5713a42bd55307055aa6368182328931aa5eecb40cd44847e9a62968dd24b951c5d3e6884948389326e4b1796a8c46cee1dc9333883a2e89cb49351bf55217f493d45b9ee465a64b91b1728cd2c4485b5cc85469f113a48a31e48da266226d2b22642136799289128c7716e4c52b7ea06330309d448918cb4434c972ee5a2272d0ee81c848ca9e1723ba4cba677e91b2367724c8da963d4a5a672d4dc5c227337ea4b0351aa69a09727636bf0a96997e172972ecd390c1c9284485b5cc6d3e2067d1237aa061a6374d23250e363d48dd3491a668d9c60f2d54a8e6aa508dcf52d27e0a4a6cda5191c94518a54fd178d93d65cd606083c5cab9a87d92935237039e889a2a83a144dabe8b9572596a8c81a5a2073d20f2d3a9354ad56cb54ac423453576b72b4fda48b57a8b6a9af51f72d12e0754bc6cee0754d8f59097f1b12ea49214f5eb2b33bf47a92626c933aab449521526361073a907534fd52c86ce3d43a94a7d11b48e9246d2396a44568f52969a8924e2ea3048e5a7511b839f54690844c3e56cb5486993abf0fb699762748997f4d508bf7ac1c5354246adc24ad34983d9271350ab5a214e89d2c51a6c9ea26bb26227f8b14d246adab94e9b7a8bf2b6564b6271b13d56a461373d2d44daa44491aa3a6b2c26e4648cd62962615323295622957e4dc546beabc8d472527e4653d16b2b4b86d29665aa6622572107b26ccb3c8d73d40892ccd3f2334b52bf60729)
(k 9 16 0xda81c942d60e2254611249a8c40d227aadcdb4d14d48d465b8448bf48a8c5f87da4ce2a983cb481909968a325aa97aab42d4a983bf45ba0e2855a17f0f928bf8189d08f5ad344cd3a46c47c0d6aad7a87ac5422dea81c1dfa4bd0312154bd41b552bf0a140d6a8f054a2dea2fe07079aa049a853cd65e29c7f40eb240c81ad42e51226d3536aed1e1132d3d47a90348a1e3d56b295690f0be44c34a5c5422cbb89cb487bd436a2a99a1e3d56b295b85aa2d0325e1b51ebb133278bed38390707da272d3d5129f0fb0d307969077ab449282fc1d1620f2d0b7a6bd5a32910f2373168881a84da4b4f540e0e3444f9c5133551a3450883a05ea23e0641c4d8fe41d26ad6987ac1c368891b69a83c0d461270722a25b259185f8390f2065d24e9aa354ac47e84e51b4951551bec569470f15a5b85fc4cd33ec489dd470d13e5d91617c51a7c4daa526136a33bbf6924945dce419c8fbb85c947334f952fd0949127f2ed5a5b833d6c4997c2268e34526bf11556da23f525549fc4d68e1734d23735ada7d46fb1134583bd1c5fccd465d89b1529322da70796887add073f419dfaa9242bb15917f294d6362fe665bc670fda591529f298d9fdf60f28b46446e9aa987a8dea28c276027dcd40e32d4a5ea26ea39ac6c949395665a11a5fa8c5f9c66b0709323e0e1fcbb568792fcbb5b89adb498a522e26895236cdca5c4e5a2a66a652964797e21e6516cbf9aa45474d1524660205fdb696a8a8e6a43c91a8e532514953e5a0b7019c913524405532128f192262dca32d9422029b3cce69a94bf606a5)))))
(br 90
(br 123
(br 136
(k 9 15 0x2ba90c5489a6f1d26e8aa0aad20b4928622515549292ec899acf49992313333b1c44962a99f9330f73f819339ac6452a2615a992e68617e7dcd53e0ff1309b9f8ff23599191573f13655ccc5d9372305cd348d2b67efb1f65d84c9fd36132bb56d0d8e2323fd35949f44dafe061f69ba7c29666bf2264fdf7474bc27a5e13ca34fc8c918ad45863a52a526f0315a8ec8d364fd477d89ba1eb3659fc10f3f7da0643c2b5333f91aec4d8ab21cfab154c94349324481129ba488926e4343599371564dccc4bcff1fc894dd0d8e48c9ba66c729299a6e9e88ad753da1c84214ad15a994d8ad0fe99286bb9189ea652910ebb7dcfd52f51190714c9527da67511064dac43eca60a943bee0e264f65f9f9274cca8c6c3eca6564973ecf73f3f88d8d751232194714c9853e26cfb08ba6c6cad06341512a3236899ec41c9b99a267d9130ca2fcde36995f84ca5c11299123054bc6c233594cbee5f0d)
(k 9 13 0x2a5214d494a845891a1fd6690b2c54a429a9621362ec9b9189d8dcd5421671b4859614f51937658bf4ccd45c9334107f2369babca445a365d9962128ca3454a949b84f9197e994dd360725090a66824544cc669a2b5211478d9970394bd454a1e8c89faa64a26b25466664863631d2110f8daa6261ec99a6c80899919217dcbc60932166999a89b2a67f251321d529548494eaa92666b1b5089927e86c644a4a948e7f251192661a2c4949464c9acfb54cbc2029b98c9bdb55217c990b6cdc992f88938aa61b1b7a8406329f3ec2fa02466267b06f80a6c3f87f0d69f2ec91a6eae52d4f4fca59f691a64f649d332ae4f6bf2351c949aa961373d153314d6ae9384fbed13a38a6a62a928327a7c6e06203154c4b31134053259894c6c97bec2c4897f931536bf1354c8431899166a91be262674d57e1e18e5f0d2269290d15244cf525a685352f1337863a7814b3fcc553137fc0d971d09d2e889378ff5986b2ac60a0e9b0ad07fa5bd686252f51234992a0eb309b405825684da85499284dd260ec7919350a9a75eb4314a9f0ff659ea4d4a5ac694c8e92b30de2b2711622fd12859a9967ac36361374dc8d272461327b598bf9aa4e4fc2ca923ec8d372504fc9d66435254dd371b1fe9a86f242ff9b95f93b2e0705))
(br 93
(k 9 14 0xa52a29496307089478b72828f4683fa8d4a09b91a3caca9ab758c3452bf45691a7e90d5b87ea95232de0f050992b4fd638a31472954887a64fd15a7ea1e7d8fd89b1c2f88b5696e22546a98e823d47292c4a516e47c548392f52bf62e45c4952b247074d9137eb1e0aa111b5498e24aa9878c712b48e1a63c1e0a265070a3529624c9fc828c758a3c8aa4628d4a405155bc3e2e2642de0a2dc4f4cc8482962c713d4cd461069958aa5fef52862fa260997aa26fd4d5fe87882c1ca51eb2920a891125088f2b573150fda4a32146479f4a12b64a818b811258cfd513b9194852f45ccc27b4f4be365467efb07747847d462e3f65e1ecb92644c8f647a347111744ade7f138687eae4568e32546499bd495bfc8690d97a4282c1c9f8b98a88923a8691a8f5886790bec9293f476321325c91b251331d23a82ab40559fa351f0da8895a5f517ec4d8e0b18dd3d2f07f24a8756cfc8ba5e1325bc367f13086ac53d44e7e48cfb45499c365f072568c899a56b127f217a8ab4ac9fbee4a41d214fc509125ccae7a27f2527f3d89bfc46e42225625185cc5484c944fe2a998899ebd50f0f54c4423e9ea09534fe520e3292531b11f07253257a9fa484b1095ca4b990850a334d89bf45893355c47ac4a39487b0f74d48e7b257f858a269fca49f94f91cf42b289a3e8ea785bcf67f0d14a3fd4f1fea7a2d2efd8894f22c7e91353e3697051d3384a8ce24cd3d9288b08b5095a992a45ba368989d344796e44d211b45ba053a53e37310a9a6a4a152a35c89980c8c2a49992a2616e3d91f2558cfe3a247254c5491112b6921f4a10daad92cfc089a6bfe5643d5f9181ee4b5f22292cd45893250912b79fcf60b03)
(br 88
(k 9 15 0x147250519f64b1111e3ed254756e3ed46a103fbecab8788f0feb78d860bec3fc6c46ccd46f511911e5b93351c5dea23d0f658fb2ad270ab44a0e8bccc17d122ad17479175357f1b88825e233314641495c4460b2cff1324e9fbec3fa2e6592f415177a87f1513f96f1388c6cef0d14d29ab786845cfb251197fa1f1d14d5ba0e1dcacada5f8dc350a0979fa370d1251254362f5146d467d1198e93f1465bc6e1a898881f48951cbc7f1130f07f7d88987c7443d1b92a2aff658445234a4ff1b4fc2fe669fc1c46d234acfe26c65cae664fe3b0f13246d6e43c3fc6c26e1f3351c5c46e3a11b8ec5ea29e92b9489b9fbfdeaa9107306920fb47c345593386a26224acfb50933182ff13346c1c3da0e27e84c451e25d82fb7ab1c4391e3fd3626c8f32c9fc449fbfcae2fc8895991a3cd607d91c9482a223e89fadd1313246cb3f82de26659433d4644e95219660a6ca30ae8f1967f3e90716e4ddbd432513f8da0e535961ac5b91e43246529fc4789b5bcfe4af594925304839113fd1f2b2924fc36c243fcfac192a6c23d82cb998b711f19232cb08f6585b9967f23e230d20e5b8ff65bd68e0fe47a0e5293560c9423e4626c8f60c760303)
(br 128
(k 8 13 0x2dcc146c6094afd0295f7357ea8414b9a936574e8a323cd652c5c9329d2531b3f9073044fa2622c9d5197e22cd622d1b3fa95fb030849fa8111a7ea6682274a592f359468d20e0febf52bf652f509d2fca39a851cd596146236a5a8e2f297abfc46e4263a2e4cc4ca2f1b5f87511b5f9ff2145d461833317e1369990c6dea1ac7f43486a5f1313248546ff658a7c6c2369f1124ea3e8e262fd46cff131317e89d6582767a8f14b47aae9f609ac23717989171124ed1d1e48cfb297171f7474f88b3049d24645a362e5829f1164e9fe9ea32627e8a7cc636bf81c7452e261fe36508448ff1b7a826512ff21f0d1fe1127f87acd9705)
(k 9 14 0xa310e3fd4b51bd47e8fd1a62e82828e36ff237177a90f27a7abfd968b0ad3f57e8290717f1b7a882c3cff65acc8394b8c93f46ca4bf5ea28c8da96bf2971392865bd51313744cfea3a8c929fabf7f838a4a659ac4c519a3a8c5b836903313886d2041b56f3f92afc1fd6e8cc4e3a2dcfd15a17f252b4f53891b32cad449fcaf8cb938fd26b259f9ae0b031fe8b99609488b4cbf642ff14a4f903177a883a26fd125226fd459254dbfc224d6958a597e6b26d2b388c1256fd5c88f2964da8c1ac98a2d322dd02bf92845903193f4b7898a6a461b47fa791387d65971d81ccc5197e16ead1465b95a812954228cad0409534d51a94a6a5e51a35ea11750afc90846bd62ea37f90f44c46d2b3ed7e28cb789a8451bd44ad5259b2e3a2dc89a84cb14265ace0a45c91a670f2672b11717e9e8bf90a2cc79990f152bf95c1c2369fafd5263bee223fd051031722e82acc2427dca63a0a340bf4225162842fa246b40adc8d8bbd43fd66cb4e854c4c17f4d237357dc5c90bfc44973050892a55a0d28b5c829536a92e490bfe4a27c15943ae636214ad9faa490b1df71104d92b45aa62231c15b3f5498f117d88913645aa415b29408a344833cfc5197f1b54bee2e2533711254c85fef50ff59887c44ff54b2cff15)))))
(br 104
(br 130
(k 9 16 0x993f426606d321e2372381a8c50c7aa6c60cae1e3f4d3898c116e379fe26d519192369c94fd818b93f425cc13796f5716e379ff03159609594cbd636851a649923304a7a7e1b49126646d381ab413f56b4e5631cd37f89ba5725818a52b626099639831d18e5b9461a68dc0d328d0d30e2c127f1b81ab54f291130d3539a5724ac524fe22c69a7c931fd462156e0ff2d60c4d075287fa6cb734c2950a7f04fa8e2606fa4c1da69356c5469883b4c7aa8c3f926c1468c71aca714660a920d65f8a8c9d4b4f8fea331e5b131ea538f54b4ff1b52c04405074c8564d29489f9fe87c24f628d122252983a8414e899b5424c47f90f91cf444e3692cfe06495070406373d36bfc80c3dea991034d90724d0351894c944265e879ff1350b051a123131514a51a4c8c783cb4a4a4a1fb3d253497f92b2a32350e0e0ce3b8de8d2de26a111a6987ecadfe2133f1ff4b0be3f96c6f89a4c95a4648ea248d0f9e891a6cb71724cb4d2921a91d467f0356aec26d0a1372346d821469b34c2ee367d4c85acff92c0c638b99792f5d8c743c9f51a0e0a392c0c83a4aa160c8c539721fe87a65762854640d831b468968a3358c1a58c728c27e6d7ab05372309b54428d1b2992c0c2e50a25b434c8b90be5f88d4fa244de5a819ea7f518852347a9fd831b528424b94953d143add250a9692d5da34378777f94e2145dcb64a9b2861fc9f2ee5a26c8da4c6c939231fd2726e1226f3fe469b928ff8dc0c97a06055cde9b8190a28cbb96c950791b4d5af7)
(br 122
(k 9 13 0x2664cd469d08f17e3fa8d3b290a3809354a5015d899bf4548ff29133879f62acbf51cd53a9920221e8d9fb4b4bd3a6382a56e1b60e875d820e9da0a6b33099c1e6b0107f8da5e0fe53d34da3ed1b2f88f83ca5468d17e41c81a1e3fa653a608c1638991f6265254eca42269a2247f4965315156496961fe370151a944e9252ad1725f353dd1a22b4d13b212fc60bdd4a123809ef0f1074ec844f54e48576fd25e9e93d5d9ee4cd172731b80d348d84ec8490a0eb4afe6613a5397f1b9e92117f0f8089b22cbb0fa4688d2fd3b1b7bcd5322fcf720e2a4bb4c9f48d17e48438afe0e2373534c979ac50d358dbdc99a4222e36bf4ca7652ff1466089730552272fd10394a8c9490313f1f71533aa5fa609d53a10f5da74b7081a2ea72ccf24cd0154bf42631781853a46bb87a8d1a1a6bf0fb40e5254adc54b040fa44aa62a8090394a8d4a34c81a8c818bf485fe1253591655bfc55c3e669d03f93b3d8d9211a73d81826cf33d8790f51a9c40c3f9252a73999bfc91c3e7a1ff5b14e7ea76422470f51aeca58c199897a42792fe361fc3fd3cbf81c05331d)
(br 82
(k 8 13 0xf91a644c83a06a349ca45ca32466061a70394875207297cbdc44c99a9683a5af77cc349a94b2931b0fe7b835c4cbfa4ae48997efba68699079097f330b93f953133ed261eec109b22deead23624df74d50841c5bbee9a2367f16ed35f90713afb0d37da4d474911b5194f52c536967f0b73fafdf72d8b87bab43fd0f1fc4e9293fd5e2625313253437bb042529327626143abc4c42a5b2328def257cc540ff157d87f25ea331c4ccc797c4e02226a7508a6a524cb1cd3484bf0994592e0ff576081ac3e96eaec1638c722eaf9174f97f4b51c4c9393524e24f4d4fa5e4562f4b51890cbd39455a6fb4980be5391ec12bf254ed2c35b1c5389d92a6c98a329594e21f39898bf13aa392ca45554f8d8bf928a360c06071d)
(k 9 14 0x44c7da2683be49a89accd321ee99c1df32d0bf2be4ca8e4b0310a60949304a38b849542a3304479827594850a8c284eac18e8bf0931fc9f89a2ea310f1fc5d89f9385d24cff57899130ff572870f7b8a151b05f31524a4cc9cc05258190a4951a1334ca74838a4972c15da028d9a9032148189ea9d0a1772546d042ae0e2657253890a85768acd5fe5950326a92aec89a070113322afb24a8ac4d26232811824ce3275508931194c513538c1809d498a02306672581a763a13d8193f256d389a9c9989ac54b2ccc99a161e14733839250655c90e3ac541febb4ce4a0f6751762aa105cd96662e62a85898851fe57e672581a75f2fd1fa40e4a8a84f4f7818878bb81cf68325455fe09d0754dbdd4244cf749bfc51a2648d130674d9768dbddff0312f28c899eeff498873dc44d168ba4ceb15949031269d147292129492f4caec47a2644d762ecd33ec4bcff4fd7713498b914d126c19e93148e42a727f13819d426d0212f99bfd131fe87d5d7634c99976a5aaf13499131325d9133a8a344d3b3310f51ca453523539762649f86f60a46754ecf607251092ec9ba267550851bec54a531349c563a08712717a8a52bb13d8189389a1a11d4eccc4c50e89aedfa7522686887a268bbf54e7ba141fd4613d42c4c9ec0d4e0ff2849399c4c26cde1fca39487ea468711e3fd7cff99c0d3a2462569fd7d239ec0c488fd2dd421bd262dc6f81c4d7651d5f3fc27c7fa58911fe37a1445a86bf130de1fc4d9bebe4dc9b7fc0c7f89f2ee321bc9f10aff4dc8def250fe7b9090aa539442e69627e2648dee754290f21ca31fb131461ec8b89aec3abdd42146fb3dc3a96e21cab9d4ff1349c55f2ad))))
(br 96
(br 122
(br 130
(k 7 10 0xa7275670f21e1a65ba466d53c0c8793f43e1a21a4e64b3f21f3d81aec8798e23b1b8bc04295362963613a9b2468d93b3559810a52ce6a29ac6e1a34c69a6f2515728c9b867929b5372316f4de6b1b8198ef7)
(br 139
(k 8 11 0x27d15087a2cc752c0424d5229d022ed014c854aec54c542a69a8ec054a2a452c04a7979e40834eccd014c82a4fa56c5456aee228714a14b4956c4c83fa6d02a72821034356e6a2863a9d998acaa43ca04408815485d56c441f6923c83f9f552a58a85b1fe52e3a1966a990a5bfc54c569a16e3a1f40d24cd666656696659aa9602a32368189b2047faa6664cc4da6681099976ff3eaa54623a88cccbb2962dc6c2b31b4089d4352d1598dc7552fb3f8fb14b3fab29b0a320cb613a7f4dccc3facc9285b26628e2a9b2ee9a5361a107338eaa61e1462a27f47bed8eb1)
(k 9 16 0x46c4be36a917658c3458b1c1768aa7aa931cf20c64cc3499b1d46236b331c2c9122476917653d4533454faa958c3c266020f220253996ab9ad527507936a1e999e84fccc264759e87d176670f5188c98e8f047cce3225d534f09b998b73f0a99e9962671992c3d630310327c3cb1ca9528698f252ce440d0210b4d86c644282693b194089f9c48352aa4a24d437a6c13c6f4da0458a143c9033ee3225e9b54a94c6065ccc9294f3f8cc0c17665c3e6a9f86f27e06a93a87d43d3f27cb326643d3341c34538be1b4a34fc0d32f726695886a8cc75890d5d827a992c67ea913d5d93f58c3458b1df62561fcfa56ac42167a4f5761233ea1c21e6691d241f50f2b8a88ea144d9322ed1b4ad0e7d58aa499b1e1e46c5293346c659770f3e827a6d1fe4699a6c43ca19b646bb3ee7ea904967e9b91848d0b0f4d636b325e1532f27c7f8d85f1fc8d9369f99c3443c56a1e664ddf6c77bc4454880b1ca6aa54a2a532101a69014caa429a8ea960247435d354ec79785d93f331235293f012670310f34d4b99b1d461531d11d3e84db1c8ea37035298c1358daccc70faa9888b32a4549f4ad4088cc0c8c93946536c709f93536a952d346391d147198193517665c7552751520cbb4a027d0d69d27cb39a81dca3a6c648c8d3929971d81a65ee12da4acc25e32c70858eaa48c98e4b44492f1d549d4929660fb3554a6562ff)))
(br 130
(k 9 16 0x49acdee0a324e266d27c3fa1eb30f72ecda4f915206f759cc51244c44d8e13695c96072920663bdc22d1381aed420fe4d526b312644cfe9f10f45aec4c53d8193141d8ef75c887acd178083f99649a1f011125caec1125cc463613e2fa24b981bde1a8d036a4e060f91f2949b537037b90306d92b1c63c5443df28192b63a9c819f2bb125819f226d8ef75084ad8e41d3f35226f93dd722e51726ac78081dc9b81bdc5cc061aa5126869073dc2de2623c8383cf5421f21731386cb48097643d137ca84cb4585c92341d0d80cb44ad729322a405079aa1acb4f87e853cac7cd961ea1093c4d1b3f9fb2d09f93a0e7f87f7b9150ca388b97e8809c4809feab352461c47fafc361ecb5990d06d98a241b6621f21c4da9b92ca4126599c845aeca7508539b44fa8cb7c3d123f5733d14648d274950d36bde069d07ec0cc7948c77b87bacd171eec7053a6cd33f67a126d326d317bc0cb240c43d6611d4dce489426073d095c3d2629d8e1ac26e7ebb10e44a9c4e5364ada69381ca46388494a9b34d3181bdcda1a6931ee8ea2434deeb9868498bb5089365cac48d77070fe498bb50849c3d971307ec96520bb29e469b3f67b0320691bddf2ad)
(br 126
(k 9 13 0x1350cb51c942a47facd964457231cb316654a843ecff44e9a8bae527151254d60612681cd62f011420a38e8a37fc9438a025ccd606869034442e6964066a8ac5c44d425cbfd52bb2061f28b94b819cc87b2e4a21c92a0432d0394881a1ecb7c9d54e23a45d0394a348e9292271d819292071d8b9d41bc819290743d133abe5760a92cd2665ca463a2e59c740ea9332e1e19624cb67589be47dc462aad0928b98acae2646499c953515292c4e0626a95aa44951981a8c40d3292a2b137f85ccd48ea4a9acb43aa3a116871766aa11724d91d06580cd4a7a97255192589c0e2e2922e49aa86570f043e56932850e34d470726a2be4a517a5a1ca392c0c27e7a9987521ca18ac4df29d094c0c4fc5d4e8a90313f17809110932ed5229d8eff0bb404bb17978ad0f921b179984669643d373381a7422eb92b5271521a43df20fa56d25252e62e43c38a4a5cd3e06bb14f8184d4cb038bc05464349f10d21b179692b0cb4b81a74878b92e90f4be1abb0a98e9f23e543152064351d8bc0626a5)
(br 86
(br 138
(k 7 11 0xfb2273f4ac0d693468524fe8d252f72c5662cca163bfc43dee4390f59891bdd073ed8e18efb10e0ba8754c3e571118e4694a21ca30b62cd26b1a48a910e979468d294b196949494aeaab2f5662317123518ab9265099645c0fe5daca1e232b8782164b237b9271630f31c43d2624d4265a8df616c8798e3f89f2dd5c878754f9573fa4c438c6126a93aa8424e1e10f3fd164f994793fb2e26f9)
(br 146
(k 9 14 0x10314b81a1e871971314b818ff7ca8c89889946758184990ea919621ca381a0652142a310e51c0c40a0e23303438ff51881d7c5b89ccdf29d09332c5186d126a9119a6a067b038e8cb152528a91ff1940c0e521e4a5888ff0cb94c4c4fd2789826e7e16e9f1949e073d7ca9c24e528ea1a282a54a452cb62e14b17226152752067b1d0ff48d4689ca6060aa8d0f2a588841ceb3d21c4cd237fa8c48e323f87554c4df2bb20610d4988d6591909fce5275f2329d819446384f93c5493f4ce329d819d63a11ab331c1029b27ea4a35ff039485c8f22ed528d2065988d63ca42ed1a8788891a6c930ff4984fd2c9b81a7420481a95361bd272913f4a69652e8e06584a04819bebe1fc9fa6cbb91a1c27d0a21d424982da6651c65278190313d96757cbdc43c8f266368afa9e9b2d93a6f1298791e43d0f1127e9ba66464d394bfe0640d0f09387c4426c8d94bfd6611151a348712988a3d8e21e47c0c52c442267faee921471988d1c4990f8889381ca62e28c9318e8f06347c9c27f097d9fe222659944e96e268b849bee4e7f0ff5d88f0da6f14729819073fe664dd4327e3ba23231ff337ba6df2b1)
(k 8 13 0x10f7dbe413ecb9e87baa66217665ccc99c3e33030fb3fe561ff2d8b98e43c49bec65c4df21f64254b8ca8c21e369bd4e29cb62aea94ecf47c90243c9f549a71381d548782d9d6060b7030f30f7c837c0c409e4409f3139990311ec71fe81a1eb32aa16d27b0863a3c938cbe56244c4daa42c69a3ab1c2a51a267192893d4c4eb031571d54d8cbe5ee8505d9632d8b88cac426d4288bdd8e44c94cc4948b10cef740c66062c4464b63de6e7545c49a6f297ca940feb18891110e27626f90a6997192885f2e6224cdf2f71127c8f98488d34e3ab142869aa2bb1178c81fcb7177cac45c94d819f288bdd4b0d)))
(k 9 15 0x4dccc99bdc23d32fb054c4cf71ee99923afc3ca244cf743d32cb1622464dc94a243d330308d2c66a2673596c5c43c43c1c41e6641def25498899fd0f22621e0f33266f742be414244aa6269aa560b17d899aae6b5ccfc475722e66a9f08d4a5ee89acdfe43c5261e8717286926508894f902a30a94261a80ac62e434524fe50e1e3dd134aeae24d467d157899ee44cabc3d0e1a49351ae4466269985d3dc89a56878791351a85f31504dbdd5244c49bddf24a44a536f7818548937caec4e94e1fea35dc0c13757549577c89fa669b81bde3231cf9444a7a721dd2b1629b99a520d348dfe37a6def0315287a063ed03a38538a94ec0e66948f931ca783b96c9b9f94b2ec9b7fc0def193e89cb1d131f23ed8e89a9c253137caec4951925292a6e060c65b4a45d937257c89ba6d8ef75092b44d032264652b81a7424d1154899c4df281aec31d03928c713f49a2281aa4f98c889b1c89a4af9237033bbdd723dc26e5a50a6ac745c388a9a689f4d6324d879136a927c8fa7c0e0226a7ba84b92021194fdff2d1f651d2495c44fa28c87a5e47626445ef3f4ad72a92021521275d4d63244c466274da4bfcfa25313136f750895c74519ef5f146292ff899ef4d5cb1c09b91a9ea3a484dac43fa8d52808795089f0fea922249a8d7317063ac4a344cf7127193e8f721e7da267b9d5175c9130c663bdd42f98a826e66f725e4664e87932fb0809eeb94e6be03f3eaa69a3dd33030fb58a267b932f912f5d88f3ec34953135883ba9eb925e3fa648c8775cd35ef11101455265d8978febb89849c543baed464e5193e4545f254a331111b18e698fefb2ec87a6cfb4958c5e1aa5)))))
(br 130
(k 8 14 0x20ed30979f87f91c0cf902dccb49c3c9a91b089d2ccb035b892a47030cb0f659fd3ab3042c6c3f4b78785b9fb498da75662365b9fa9f11b2dcfd4eace06a71076990f1fb077c8496be8d15a7fb4cfd81aec87a2e0c746c443fb2c3d8ce658fe5d9111fc9332d662148d2eca4a4d8efd95856d3b3509f4ecac0cb525fa8b11ac718ed395a4c274fd2b6420e68d63aee0e126fd2ba41ccb2dcfda4acc69821657497eb1c116855b9965253f49dfaf989c549aa1a20f21434c79690f45c459a687c351a2432d21acb0a3a5a3646d969f11b838ff0ff0f65acd3b01052576ad41d8e16665c9606244cb4444f9f32323665c0e4e2941fe9d8d89d65acc65be68648c45a224fd2392c0da6f7)
(br 126
(k 8 14 0x9d05f95983c0d3a2ec83a75014548aa032f46cd499a028a845a069d07f96aed01456b22069d2a2bb45481c066aa510a2a44b6568ba4333049c1e671552823681c952b11b51a43075d849c1e2aa51034e9035da666aff2064e97640d358092f27e95c4e2a13a5197e2fe6b031035d8a5a6b034e99427606854c8499328ba74908b2a4d525452d63aec89a565085145d271511b4f98e4bd2189a2f0113a131a8b1d355d82fe9f314d6030352c744b94a4d41a687818879ff1b59a167a5d8872fc484bf9a8bf95bee2b111464acab428d3528898878191369a167a40c8188524c4588b4bc0d328b90f22683a2c9acad0f334e93309d9a9268897f2b3fc2cb47438d35594217e8b4ac45a56a3a1d2665c4e2a27b254544d60e7fa1e4562e4d6069d0fe28e4ce9f0345ca7c1e4245c878fe9989a9576f9)
(br 86
(k 9 15 0x2c45da942943dcde8583be4468c734d622ec69bdcb152c44548a72ecb136849aedf21623fd772d32c2ee370303dd970d196f9899213e4c77d8f71f29332dfe2469d27e98c6e07653a80be449d552638ab7ca9c27ea94350331cf93abdc8189d7c8a31f28f63ac50a22281b1c40cc6698a323d8eb10ab3b93e4584461a81a2da611a699ac88bec88a2d8ef71f231e2222d261fc46b1e06bb52c7432cc740d323dd4a1b442b1d62206a525a81ac62e1ef0d0a73dc935498f571627bb2c34c4cc8e7a24d621ec4cc8ca51626d5d93f2bea51324fc8dee4cc3d8db3f09f3a933234ec0e3a48ca52073d20e2ae4652bdc549a64c90331d1a52aec698a516e699b6061f67b9fc8f28f1711a870f636a658eb18890344c81cf4819233fc49c4c5ae7aa5a262dc0e669d20613a7f51896bed3363ac41be2644cb64643aaa5264f606bb093245764f98e4cc2767ea5c4d1612645a764e0af97f6589a228b2eccba189322c87126659d552f77cc94498b190846d358e21c69ac4a50a327d4a58a4e2e4fd2b1eec706d63917235532d12b45c9fa2e959d5529332e3a34cab25e9092f46c5c9f2567b92b4390f4be2ea90b6225a6112d35288bac47da1cf746b1e2229afb0c60ff133ed0f2d8631634d1f6879ee87379568524e5487f2a68622d0e07ba268b2a96e19552511192867f4595275a6a2e930c7544b72a5f71121e0ea8b7b91313789a7d0f0ea31956ff51b2df315)
(k 9 15 0x5993383a4c851f6898850bf3ac6c4c57f258185124a42a643de6227e467565c744acbf92810f351a72599a4c1ee8b99a160ef908532e9a3dd669a96210a752574d8e825b4b5ba34b110f22cb34690f58a162e49c7f34c2fcfe22d1769a8c3ed13a69133ed0e4962eb77cc5418d177c8ff222fb63919818132934ec94498c7ab8bf243134ae5aff43c639631126288853e969597e9d92c0e662ac445f28187f63a6445d2621f117c90f0f244c447fcb58e4c5254648ca6292d3e06a35d8fb45c63a842658e2649994d26636b790cb45fa9e2fd3252d4f2fe4b03808fb18c54a427caac81c6c46c22da64ec96064644ec95f211719116d363a644445597e85549a64cd134dd257c8bb3ec44d767dc647f8bed36391914f8dcc4a7c9606a37b87bcbc1dd2b13abf9282d97e7517e998dc0c5fa267b8bb12d319a6b13de0ef92365d92f46d0799883cccbb96c5c898639a6851b423c7f639471758851c5d4f0fe63a4258cfd2f5d85d98e9927e2ae0e8da5e852662a6824bda6a37bc461a28c8e9f23ee2eb70a39a92d8bc1c8b8c709369c85178382a4d33545c2a469b1dfe8ba4d462856f4d0b3a48a363851a4e4228451a4e2e34cb7126a37cc947b9f6958b71564591b117079a883d7c8dd34ab9faa48dacc5360ec77f83fd133debe55c95f24bca7a565fc951b1464cda663c1e2e851ee177338389f9467ba6a69b1df62fcfb08d639530f958ff41ca32fc7ca7ef7558c74bc5bc8469afc46cd34b5f6a38bc462aa5))))))))
(br 124
(br 98
(br 85
(br 101
(k 9 13 0x2129f0f22ae9f84a8c908fd44abc29c7d10f0956b1c8898e19a4f45666fb1414acde48c434253e5053312384a7d46147414cc999bc99a129f63891a564ce9e6f6989d957919ac639fa51a431f57c1c0a34867b538984d50d37c7c898a986d7e6610d5492f1f242af9588995247d1322240c94faaf121a99a649626436666f9dbdc23e53cac95a6214e84cae7a0fb1f4266b4325713262504ee4650d6387ea9a88aa44792ecd95ccebe0ee24ca7a0f3563893959f428cae49bec4b95e24d8e6f9d8ad3344b94666952434cd3cccc31c9728ea212f15414f227b5b222a0c7d5e7d12e31c973ca9c66866d0c9c9f60a0e2a986c26470f1f684895a9c8ca56936692b44ccd7b9231267bc4d1f0ce7bc94fb08fd5d4b91a8709518a5c4c4266a92c8c87a2ab1aa22b4cd84d0c44d1f3e9f64541f546b1c864a44d31495ef3b6389293d494d7230fa2bb150f23dc9b24cfb2192ceda6ff)
(br 125
(k 8 12 0x90a5c3353d7fccc8699ac72bc9e840cf59b0f12e5798e7b21a1332ed431327715a19274cc9faec4294350b1e4a2429702ccfe42bb1ff3319b0f22a9292599b1e22ad24e878ad63873359761ff3f16d45cff9fc842b6da9dc3d2613f112833b27a66bfe670719a43d16143214cc99c3d7629489b3449c3d5eb722e7f8af918b78d6c79d89a9394d5273b878ad0d25f886ce525579ac15b0f9da2e939393b4449da230f20e0ee6b2b64a2b50988bfe66a3)
(br 137
(br 126
(k 8 14 0xa518e699bc31cd33796e8518e5b94aa10deaf1179f98f1122234d0a16e5290325344a8c5d5e6b09dc3d162852b68a4a5462ebb0c744895c3d273795328caf31e4a49d3f2761e4712b695a4e89a0c3d1649c93abd3f3fda249c63cfd518ba4c43e5631cafa2e4e12e69a14c79fa9c1435f2770f1429f13effa5845a4c5953aa13784ed11afa2e8f2770f1462244094da69f0d325d120a6d34fbfd0b3312a3e94e0faa913ea12995345d7e31ca325c6397616d3a8113e37a855a27c578ff51a6627f55908c72bc348fa52a8e731744821cf224ccec709533aec19cb6970f2a30e2af1398b87d56531afa75a31f)
(k 9 14 0x24d168492313f053e8932bc8fc362e890af23e9386b4443d169f9413460a31d3345c52a664285f2fc6f49a2d094489711ac727a50aec4263ea39188bc34a11574848f9f9094ee1e930931471786c7e72ad1264293a458ff0d14255a9c9174fe9aa127a9cc7d7649d5743cff13a84a84852731f5189fa4e8b45cd11099e90d68ce55eb7044ab5265790f4850a2caff4ee6655c8786b57d4e1222ebb284949175dabc2b471458de518379c58e4c5a28ba4e0b0723e848a7426ae29e4213f3b1722059a3dcd33ebfc9589734ca34f85f45d7e6613f95a9d17045d6d4d8b847b4c47a5c69a8c5691e2fa2ebf3386c442055a14b36a668f54849a75273dc939ef2113b446bf334593f2fc21c677f8369c57f071fe8f921083509266d9fadc2fe1a18509468f71bcda8f08d23c998a590a2d4213936a84712628149ab5764448ca22425428f11e4cdfe856988d081afa3c2049f3e95d2051a2dd5c127538396f215789313e57a348511a4588713e8b5084fcc47d42ab58e5755327c7f95e4f9ef1911fa5a4e7bafc4a94a47d1a2953ad111627e124e9eead08d1f63e3fcad1169db28af1a256c7e7218eff7b99d4725))
(k 9 15 0x21f11049c95fe24c8a8e24454f4387ab4334a6478937fbf48f9fa1cd2a5c8879fa36a3c869fa7149c1c84a621270d50d5a5356e47d3b7e843c249ea12cd8885f26a446128f8389ec1c95890c5e3efd07927643251fa569099e89ea059b117fccc4f484c7e1e45429e7a47e2b0f56829cd11f67b0f1ee8bc167211f2b047a5d4e28c8f3e8479f4a77bcf50d888c728c2ae8f5798e51855d1136a3ca354bde4a2bc7b95f6d1ee1ee718f909429090e2d157b344285d9a2950af68b3499bdce20e2d151a740b94295b0f28e82223413fe673d18e578c78b88fd44af68c14504e22b487a1c4b9765187963a1e71a88a323f3343d3a2971f8489d21252e827157c34ab9461c509638c72aea97b851d2c3ed5d5f2583c8c86886a0a2767d91a3e4a1259d92591a7c91a3e220a38a8939089b445ee1ee7d28e460fa8f28c9ec249ec4667257f91122e50a227100e30d2764757429bc446562851191a3c918930fd9086b92d5c9ec4666ff1213f6561a2811ac90aee468babe0ed3))))
(br 91
(br 125
(k 8 13 0x26e99c0c57b2c9188190aec8188988a8c1261ad47278c844b36434d24681884cbe1e25f191025688166c466608145b36426314632c40c4576214a12a697a4c5dc461e8712f879210af90c0d0fb686d2742be4e81a8ca99970f84ca445cfe14e8b9985f9b44fcce0622e9312733242998ff034e91711741eda41e127f4bc24e66ff5d84ec847f24d2928290c5d5e253093fc89a132f45c49d1345d09a49338889d579ac84911424fe21224d3a5145d3e5fd1d472526622e8322e9387887a4d3a43c87a4d1648d0f21e7fccd7609f8c9369e97f2510b4d51828e4e9bd34498a6cdd4691c5d5e43caf6590f48c84909519824f4ad21d173388c549789ba5ea3a588ba4c1de928ba8e4e49ca9ab72f878889965113e3f8c643a4e670d)
(k 9 15 0x214af15f4b14e26f3d2fe1225e8f91f9b97f6b689092129f938bf15e4f97f0917e4f9295789f8fb46967b21e43c174631a52a44afd262bf332fe2245c8b9e438a355e8b23e294cd1065691786c248bcc61e222871449313d8f93d5092663090bf63f177f828cf484c14424d182cc497c34849a292c1c50bfc8f90d88c5e4608768a349508156a743890e4e9a4448875351b1111245d2a45c2f8fed12350f5688f4ea4c9287f848a5aa70f25f054587ea55a224aa6d05213f62eaf126a996713aa6cfe0a52c56c84534fe51c14fd8ba8626bb11683933063415370929e1e0f2849170f21e8991346a9c43d1644837c3ca721e8b3cab42a8f2848bac4d098292331a857643c4fa4a10a9f03f98c6b9ea5612565171357b2c5d9362ecde4643ccc54e1ecbb32c9b49e1226c26cbb28e334d6883699a56c6453917211766889b2ee12485175f26244da299d34c602dc7ed61573cb3596a71825356d4c5464c5135d94311b4d66b442753941d4652eae65c26521bcd12424c52147d4e4644dc7da222c41aee666308799c932fd1623f6b19acb53ca451820e8e9994f1927299c4d164a53324294a731f4d81be2733227395dc5dfa1ec204ae8fa66a6a6c9bb2c9e879296ba5689bb2c9ba66579469b28699a2c48536518814aaeebe0ad45cce9a630af274a34d9215dc5c419463444c5a2a3a59333f4af274a5a8d3627e2757f6b22f4b458fd65847d099ea5460a124ea8cafc4d77299288b1434597665ca452d9a52d4629d3627e87dad16658d14251743d3f5dcc4688d151851c2451b44f63f53627afd2124267a90d0d763342b46d9ec25971f1365da6e08b32cfe5dd7d239e8a31467b1fa579464ea6c50ebe91aec4d95ecb8fc960b03))
(br 79
(br 101
(k 9 14 0x23e92a8c8495e4258f2318e4ed1631cde9193d1825cb352e17245982977eccc608ad52e121f52522a92c8d8e22a2c43eaa6772569bfc27646484c950d97a8e9612151cec86c8d8e153212124553d90cdc2733d88a3252e1a90cbda64bc8492f4ee32534a7cee2b5599bec21c6b24d238489093d8f9f491c944de47095782e4a9a3a2c92b042b63f0923e9184e60b410b690c968eafa59154dc8a937a8cec4c525a3822e9b154265e4552524292bee776f28257891a9d82087569132384d5c495234ed5e28f2560898a4b4745d2d8e25cc72a443054bf5254bcea9da2c43c24439253aa9a5344ba1e5e22d5f3ec979db06661f4fb48c45443b789ea2a6d31d4e0a625a1e672f1255887d54bfc4955e4cc4ac94cd58858d344ce568d272566af3d3f4cd53892d34a5a433d548b12a429a24fb4769c4c9e8669bc389f66a4ad3703ecdc7dd7d4f9ec8c2e8fb2428b9e8909f66b473184651f2da6ecd494566664ce2298a4afd12b4c6268f8a32a5fe53d5d1468f91cf4ea263130cd538a945c642a516538fb210fa53bfe9a0fa53cac98c4d1f24a3054e47d253ec8e0b03)
(br 125
(k 8 12 0x2bc69ac425e664fc43ccda72f13d8187f0fb21579474bd212427f699471b50d639ec222938984ee268b11657a4e4a2270d18f1118f253d8446668b12699a5caf97ab491a2644cc78aa7a34c4f6267f089a465ba3b1e4a5353b29ab19990d13b49c9469a4649527899fc5fb1cf612693a2c9eb4ca6a7688cce5ec124631c9513d496768b9989292b3d8188b25c7f097254e24eccc8bc8527070276932f84a322354d1a29d8392f4ce22484a4c642be5e9cc4c1d64f0912f9c8699f6422126b2b47fc4e67119e849c9c8bce452d3349e7657c1c848d242893a12d34994b34d5f2f0d399c461a27434a3415ead9ba464f4ad99c462a0ee5fcec2962eaf40c4de769790352e2e9325e4ee4e9b93d819ac4461204ee2e5b38b054aad29a464529dc52afe922e49d14a34b043e94ad39d93d4553388d1e4aa3)
(br 129
(k 8 13 0x53b4d3b14e69bf49dab4494a720b0924b172d87bced0928e82a9da64e499c4499a2efd0f7638a6bfc30ced176086f1f553254d89cc4d194447bc9446511496768bccc829059d8a8a4e33667194962efd45a3c8291314d9aa0aa726a4ae7b0960895b3484cf6222268b182249fea77e94d48c34c8bb79262bcfa2276f1f5ef3b929ec37a1209d37c96761ae2e495364645cc851324a495fb3b1337ec5d1707089cec6b6094b0c128cec27676bf92846539495825b1ae2e3dc7b22e3de4a6b3e92727244e0e92d2e124651323289dac92939496971722e2233d2b4bf89a328388d41cad182bf92ced16a3)
(k 9 14 0xaf15e7d3445f89d2bcf73e92324f5f1270515a5fa5f6b8492f48c8493a47d824c69b6b246f7689ec4e9821a29d4249ea72929a2c12d89d0f709428d13fc7521305139494b717499074e5251252dc5c3d8d72357d2ca895e2fc234756095e7b96e4a45c9d3dc92abc2fcd23f5332325fc94b6c13091715b411fa9cd7434a74af2228aa4af73e855cb69d0b65fbdc224b6af13a1752a1498aa1a929c54a16d1a24a8d34b05a33b01f6d64169747125b5c5d5e24aa69d4496970520b2f29317499473dc8bc9c4f66eafcce2217f6f02dc968e9bd2cafccc5fbde768b15222a17e52c961b3b51850cbd332332321aa6a0b2b24a4962a14ad114b2586ced8209b92c8c2fc7d92cee2208bbf6963f4c19dc6452488ccd360bf6094c54a3c29a8c275821f5627b0a9aea6e77257f90d10f3d22c2d85b9d9165310a4585fa84af214a6fd10a419114ed161574287f50cac22f6b5094788a2c22cd2429154f4fd50ceca6c10854442a64b3b2d87ea8431c44508c760ced168f03dda2832247d1fc8509cdbd338b8bf9284691269112469c4856896e761334958242cec2a68f1145a8c588a3304d224ab142811ebf929b4fd5090949497a8e51dfad1579ee26d3))))
(br 88
(br 101
(k 8 13 0x6d14ecd0f73ee42af34cc71093f9a663840d4f590b67d5784793d5489b23d9b03152424cd4d9090c6cd53c3c8394ed308d53b1c2ae87a561a18d1a26d9a4d4948c7150fe63c95053eabcdf23123247331254d6470914e99a131325efb518959fc51cbc998fe51c1c28e5efb6988fa8cfb6393314e99b3490813e56a736b4cc728c6998e0fb2551cedee8713352d0951837d1d1f4bd8e1bc3ea6684a8c37b1c18e6f97b4e0e2667f2769b93b0da909be5ed37d8fb4a509213050a37dcee1e9307d5499a3dc2133d819bc81b044855d92b4d3619b0f1099e9356099b0312946b1d4e19afb49423f3d3a8cd2b6530951869bec1dd46425a64958f294991333492a12494eea31f61266d2344d9f64ad31f63ee6a24cad92b1d0eff)
(k 9 13 0x22e9795e9322e7f86095f25424ff0ca7f8d71749d2c51d11294933183ea4cff92849d44af02dce61a653fe2f3b1093dcaf319ec1bc7f484f64962e4452505b92b05fe495171099e89d9ee4aff51830656a742415f2b3fd4e28cff84cf420ec7304af378608fb3b7fc942b484b068f0509b92c5d2703126495174ad0e1264dc94f627a86c2422687848af0da9b2524be0a93929ee0e25441cde7f92b84a5c21e56a71fe3fd1788a069b097c252545e0e2128b8fa46c95fe936092f25e57c4c4be124bc8724e4b0745c9e8aecee4aff51b4c4b8936998e25f215789731c7f8499fe7697b4c3aabe222bc3d90e83b4c57a0e934290324c539269731d5a25c40caf9190f1fe2e495fe9b20e45487cf6524cd0f0d33fa1f37125b4a668796e7621a8a9fe2e5a53343c5fd1c454d33fc5c87cbe9a9360881a1e7f03bd7d5e15e77979ec129446124f9791187a1c4a68e4ec56cdc69ce62e34e5e18d3b45e1e57a4c21494a6a21676c727a929dcae2b41de7a85133a395b2514769c450e286a5ca53b24a7724b1749bfd46fb))
(br 125
(k 8 13 0xaf3349098e2668715e4ea4ce30721e2be5e13a9313b032be0e88a8c18e57a341218b9c5269d8384d89383a546989d99cbc63c4c4d86d27526bf6094b1fe8d0f649a2e9d2965f8bf17e7fa2e774ed1c9787f126bf2be2e7fd754626cbf09fbfd2688a06bb11721cfe285fe5fb1c3ca8c45d1651926af56c94146c79d84d94622d8f3b5689b31d3b2bc49afc57ab457a8e4a1a6639ec9b8bf9d9378ba46a315e31d0e5f946ad88c5444493126af5689798ca390f498bb24e5f1760869a67112bc87a66938389cc5c870bfa3887cd54b9d892a734b8ba4d470d)
(br 105
(k 8 12 0xc78c97f1340cff21a4995e9c8ff24caf92a8c4550d9d892a86264545f9365093349c95fe233350da2feae639ef2581b049594717e4dbfe4a4962e4ad9a2668725ef70a3a8c5e1b112423453a4450e51c40cc68b90e8d22e8195e9d9283452691a2eaf82899c5c8babc9386c1c50845a1e5e037d1e4a9383a060ce839fc830fe29e675398e8b28c449428715e819bc40e0e938b94122688ccc4d92653d1931c9b9da0725092a0e7f21d764ec872766f4d90749c5dfefd)
(k 9 14 0x9d90d4b1fe4ed0ec718e31a6692856a1c894cc2b50f4b8b91768c7ca58c79da3e18dfe2fd2522cd13d9a490a72106d13dabc52ea63198e1b443d1f9d98c7f8d63f5259db1cfa089194239f4bf63cec47c658688f994bf0658f97e7f96dfa47d4192d2e2e4bc43525a5c5c47c7f2fd8224a5b57ceda220f4b4bc63925a5abc52cc79dc3d16930a1a6651cec21b2f99a4e1e24a9328e9792f21f3b43cce0e47c7e9bc26a228723e47cfe5f8835498e18efd37883c3c37d1c112ad37cbd169389851c943da9c284af9790f3de864551913ba1c94a1c3d826f9184ae671141c60a231514e23e632568fa266f99bf40c643ccc3d9063790f133395210f135f8630ad899bd27257f90d13a44eba4ce2a44d0f8292f2670786b0421a6f999234ccc6142579bc878986d20a8997ea10da7122526ad0779d86313915b252da1e3e436220658f9ff4b43cbf49a8c43cc60e30f4991f2845b23e832924863e6f998a8a3e8729614d065fa4c4e5519784ea04a62a2a0a92892de99ce4ce6f89bf62ebb0bf33494c7c7f893abc65821fecd88a0e22e45e72ad26a45e72c1828570bf839bc3d947232964e54b51856aec56a6c4da96a38fc5c5f83dcda574b6c117e9d485361365fb044d9212fd26ad5d95d07dae93abf2b4306ba9b51bfe4a494929bc4652b53d1c19a334c6a78c93b90a62484a7948bb26d3b17e51ca64aff08994a765d9534ed3614e8b0b65f906bb20e5197e47a6cc6125608ce47a0e9b1294e4ca5393b4cc44ce4cebb3784dab2252bf11719ae974484328bb7fc66ba8924a28ca1226db3949c5dfb03)))))))
(br 102
(br 88
(br 134
(k 8 13 0x272b31828c9335baec9c9339a93b4ce325bb2c5790a45d094ad6626a8ba13230c64d96e4ed172acb73bccd76425170ee2dc972ad0b33699631359593591c24228bb1fcd343ccd970720e265764d49acec21e6b3365842c1c5265e9db0429e5ecb69bdc558a359893105498a38bce449a2f1114b4cd3e49b2cfe0caa315ecb0658baed6e304b707d4fb2d11065a7e672f2a31769c4c8b89b28cd39d869cbcb7498876584d8fe6995f0713669c4469b2cea2aa32cc71911722e93a89fc24e1e5786551adc97a7624cafade66d34290f51c4392d319332f042aad3a28cd32150f0708729eab9998e0c741a1c43aac939f95e21da71118e3fa1e579a6cb9a841d2f96a1cb725e930bb28cc63f92d5bd1d4afb)
(br 92
(k 8 12 0x2b465cf444557272264f62228f3d83b4c7fa0616e69cce2609331b4df68c91f3ed19968d31a7071670f0b724e1253c0c32e062accb246d383909157270af31adc9994ed389d967a851f62131343c2a3438e863d0e5aff658bb3ec5d92d2bdf72f21e999f6cb8c8ff45d1312f89b2da634c598af4bda6132d34cd971313396bed6f551a61095198df62ecab1a6ff2762668e9989314e5b34e57031562c33329a564b53f15634d0f338cbee2218e69a650912b1ff3d1ff194cc0c2663e426670f0a64752143d1251e32fb658cb40cd31a6558b3658a8c8d035dd3c34c979e8d3a3c2411e4ca1d7621c9f6589755ccc25e6621c51c668efb83cd4658d38994f17717838cb41dee1565d98d2f41c4991a2666acb09965ade3f05)
(k 9 14 0x133072127d8d34cb2c838935b8ff41d1343cd3659945189b2ec57b4c40caf7da8c28c9741a2669a660e26c28d338392381a1f3534d96750424c7135196618df643c2cc9f7f9fd9644da644ca71ac8494e40d0f34d32cb2423692131bed6e8514e29c4fd0f49bec18d0f7db2d121fea31a689c1c41cfba39fecb10769869addf629d331fe498c7a3a66fb65a145794641da615efb34d0a7d0c15d9a64edf64ee2613f0743c87a9c998ff518bb34d0f49bed9665aa8b71f711069c44c18b9337dcb47d8fb5b9173ee0e89528969a657bec4c93327e21da7477dc1c538852bcf718e551fed34c8af51d337db2c59888bdd076989f3fc53e8e99cec699070726e4194ec18190727f1120e34e233305b24d47477d9f66b1917681840e873d6585da073d32e0e1967f89848d2da18ab93cf5f616ea724ea8bec81997191ee2ae3e8ba332d0cb99881a1ecb8482dd97035385bcdc5bc4ca716e44cfecb7dcf50a0ff8fa0e95aec8c85bcce0e50c99c6499ade1ecb1665d832d0d26659332142ecaa9314e99b2e3232cbb5bc4c18e51c66769691d4b487adc4bd76998934ce1e3fd8f1965beeaa26cbb049aee2681c5ca713760bec40c1be92bb8b9f72d52842517599175dcac4c8a4a6cb7878931fdeecb14e908a71971fa4c0c42449c5cfe212cb212bb5bc4e0aad)))
(br 82
(br 93
(k 9 14 0x44c4598e9322e3ee5ea3081a64fb43831cb62f070c621f43818fb45c8bc14eeb70938989323eb781bf445e0e1830f2567dc447dc1e6a266ff43d0744c2dcab53c7c95a5244a73177e8a309981a5ab7090cb5323ed171f68b9c4ef0721e24cb781bf662951821fe8b9f74747c6096e4d60f3313b45e064d68e40e3e41d2f2acb799d3d2312d4cbdce245cfb0c69921e99837c0cfb96adc8b9323ecb6a666b0714351d4e45881a77511a62d8df498ba66fd44c647da3245c4da5b2f5189b1eca30d3899f68b9c62213387a273b48c69cbc69c5d822bc9d91f5589997a2f137e84b646990ee55ccc3b956fb0fe698ee48cd32ad5f1783888a1e8bccc83a2f23083224a396a66fb08fa262f135bc3424d17899178389315181a3f170de839f72d09929e3e91890c7e2f05226819f68b8a8c0cde45e3e41cfb969c68616c4c94e8724c7d90f47cfba18fb979bd3612e499c497a2444c344c922449333ece32d8c8a72231723e888ff96ccc1ff3396bec1de3e888909bd5f132222cb0f1f65b12db28489dd126fa1c0d6e10e499d44650d8b88724e66711292ae92378af45a049105f1c52657a6424caf378a706f3395f172da25faad)
(k 8 13 0x1a70d23a41d1796a6ad12069692d86adc698ad55aae1f6c1498ad26b191562ddf70d88868a32c1136b781a9c498a5adcfd818c120efd1037ecc52a3f453adcc12262bd035ba0e34c53c0dfa898c9030c12ca7ea447ea26064643fc1626935690f15f0715e49a0b1304d92653b04b7a1a0f0368ca431d4e43c6394b3454629c4eb461f235988b9a2ad14b8bbf4b7060ab42d8bf16dfa898b8894c8b72a30d05b49c15a2a31fa5196e4a95a13aa32dda2ab898fd2dc2da8ca18651668917e952b5fa934ac29d6e08929e33177e85b65b1783a6e071f0b32ac5990781cb459a07055692f4441171141e0669cb455913358c855c4c4ed82d38690328683acc12624e770d60b4da2f7))
(br 91
(br 130
(k 7 11 0x24cb5c0ccb0cb819032bccb0ab84a4e26ad226d111743c87cfe06868af32e0e0774ea24a690f4eab4a6b4626bb0af0af8baec94a630f91834696a32ac3f95ecb0569dd3abb898ad3447ea6c287174249929d5a245131124893246a9da2bb1724245d9413fa64a756b2e071f)
(k 9 15 0x81a3eb910344c9b1971f4990332d4e34481a3ea71029b5da441734b346067d903538792448f93365917899314a53d818cb7da0576ad0b97d8932ae2641e1a2631d1f70d0ab22e2622df681d5432e1e1ec88a2c69b2c698ff45aae2628cd311e7fa2df6121a3a62893448ca4293ab48ca46871f665a66073d5384dc3c2971751c4c45d262744ca24a74dc0c4e8af28e26ab15e14eb38786f1069929e06cb8fa145187ec0d36264425670f033a5b41378289fe124252d4cc0c89a06af6588e9fb0329665a1232e3b130a332c2bd0951aae2645c9b81c7d2622681cf4558ab8990945c8ba6e071f23e21e063ed0796a3a116145370320ed33ec4590769aaecb334e80b74381b4447c9332e2632e1e266073111f819172ae26fd11d22488d96670d091b2e1e43c55d0f3da8cd312669a2c4fd1669aac19e1e57d2f69b2e261fe87a4c69b2c45a1f117d91f48cb58ad3f59729079659369981cf54e2071f24640d46909494c434d335599c1c90a220ff518bbec44cfbaa816e8703286fb2731368887aac8f9031712665a66631d21e4ce0e554c140e3e48626fd0afc7e660c71f919fe4fd0f1fa3f65242443b46be1ff790fe2fd7d331f81891a0669a6440e463fe23332063fe6709839032071d0af83c849792390843cbcff99c4418e3a90c3df62746995e45c852922222cd154e7291aac5865e8faf222cd32be429989cf491a660a249cce1e8994f43c87a1cab7d90f25e87bed134c891d451f22647e67558bc357695))
(k 9 16 0x119819a6c1021582d318263851d0a4ab05a6cb8987b2e4ad3f44ad239eb042544ab0491ab67acb81a9c28e460c13f8954151a52caf305faa38988d3f4254d64dc1e0617225d5b1320641519266fd568fd0fa4c95483a072d425721321e6467ec0c8291a7ec4d5e8901e4999eab47eb06061e58ea765c7c4645692a46536c111707818ad2264d656919233f91912b68cd6aec124668c1d66053a161a4a9134650d415a2c169bdc7e95a15aff6582149588927568c728d3345c82b45fb1321e7fb2e3e11f87848e1e89a0b1fa1ab43455e1a30f1093461f238fa67074e8abccc930c7a1c7c2161e698ff24c638cf1f89bf45c95a43447a3e117337fa1e69ae47da26ad4293d4ac447f84d52398a443f48d9ea544f5223fc9ec8cf2ad87b2d4e2e4869a25cc1c43d2db286f3fc938cab486849a3e996887fa4c40838a4d331f1fe1a31f4cc99a2e276556bf44893220f330912760f0d388fd10623e579d4e248877468af0e2774ec1da226695bfc998eafb21efd23e1c4aa4891a08b2695e993ac1d7335069a648ba3efd688993f57247d5b0511f45cee22f1f688204ef1f24d2d5683fc879ea349592b7f8717dcd62210e96a344ccc6344772bce3351fe3b92157b4e0e22e9d95f0743c24e5689bfc264aa4e4ce57c7dfa955d92711969a46122b92b49e8d38695a8ca149ea5627111a6a7846c4cd326b23849352ca1bda6b999c1c0e33586a324644649ecd50a3ac35225683fda64ae3285415721fe88cf49b1fed3257354ab2deeab))))
(br 104
(br 82
(k 8 14 0x1a6156c7898c181c750d1a6435255188ba8c89c35829d028d829381824da6ff1465f8c149bec5396e518a1a4cb715e6094645cff4ec957f03093518a35987fc0ca70fe57a4d825b81fd829363c4e3a15e49c4c495265bc0e0b2918e2754613aa359893c94b70c75696eab0898282dd44af071a8a4c9d8e89cd4493a761aa38984e95a0ea8b9c44993a9b6096e24cb751c74928936096f0581c7c948ff0c728d37238187fca56612d1ae0e92c8c1372392c0c4b60e92b4e0a4950709ca4b474ed4713043cb4c197849c94bf12549b0676d386bdc051c8def25598c13fc4993a2472d1820b68f28d7f3b7bc95a62cc17e9348d3b2ae4a13ab92fcaf17e9397a8c3495e4bc8c8973fced2669b042bd4669956b789843b1cb71268997ec10fe22ebf49a8df715)
(k 9 14 0x2e5fa82c1c4955a82bdc28d3a2751520f057bc8c4555e455ee2b446c149d8c1a5bf422f279282dd2c60ccdfa9d2464961af707f18293568bf304874ed3a0afaf885a6dad4b13a1725b49cedfb1551c4c1665fbf43f52a4eb062a7f84eafc86b05eed3126608a3133899469326651a762afb23e1725198f1f2ee0e176a323e23577074a8a30a35d91f5fc1d3a44c8994663c7c1271f5191f579a69527a8a9a60f633c56260a38fc4d7e9d23e4161e21d137f88bc7c5fc1c4562651c3c266abc95158997eff4e89cc7c4ce3f0712b9a88f95438a74af40c3c95a2655e66455179d899a26678fbfd2abb7e8931154eacc89b1c8991f87a4a47c938a8898a17fc948fa1f054691d22715123898937fc96322670708ba76271f13a37c3c49a6624e26ff7eaed5aab11f4554624c9b29e06227156982273d5dc9428e2623e9329e066992313f50c4c91a4a1bd0f4fe268fc0d77054684b60ebb12d5db4c23a94a4c87a9c2be3b15519a64753d21d771302be136b0f64dc7d2622c9b53889a1e43e3f4327e8fc95770321e838ff23a8ac5c60c3e3e45d151338bc1da634c52e0a69957150af55c7c4995e194ab8f91f43aee2626ca7113a389b998894e499a730f16e3ebb81bf52a24c8f9f68187d929899c48188789bf52a52cff1424b4af83c8c16e5223e426875f48e7b0313fa69031dc9343a7a24ca12be53139289695e87c1c4be7a1dc934393f27f3d5469b1309ecfe4a1bd0f8995721248d0e3e91c0e0a43c8f95e50a7b23142174512ad271312657a5afb8aaed5ab7))
(br 96
(br 82
(br 93
(k 9 14 0x256fb1f72d0ff4566651d158b90f3fd172071f22f07a7bf412a8bccd2b12f8ba67138e889a342fe3e838bf8ba26fda4a848b8fb45cb63ec47e86b0c5ce245c88cad1311724e86fb8a91329c8fa27178280debf20687a7cad137eab421f2b47e6a9692b47d3523f2d8292b3ec8b8fb2d897c5ce3551174ce267d93345e3f618e9172467ba2f2b117131fe91a2efb8aae4266ae8783aa52fb45cb61853a18d292273325a4be6694bec97c5ce229c8b246fb8a93b21e51ccc3fc7706f9dc0d0e5fd3dfb190308b93796c872ae3fe76136ff3190e28e2f154684dc8d3328e8bbec81c165a3fc4e5ef031267523f1709b53eba2849347c7f97f0336ca63a0a7899ee3fd4624d7e711264394682ae53a117132264f28c328e28710643afc4ee0e16cbf7fd9434dfe81d3dfa09b37c8c48d0331c5c48cbf1be0622d42ff0ee318de2fc5b368ea2727bca437cec5197f1738a4c51853c4cb61bd2648ca19bc7eafe068756c9499a461bc979065f9ee0de7187a4e7648cb72bc5ca4d3209d95a26932de0a2667724c28f2b4cc99ced270725e24a9395bdc4bd263bc4d0e0e27f0de091d3d2ab73f8b728d0e5b26644dfa2dca341ea277089add2a254e2af10f2fe76546822fd0f95a2a69a4e2f0d)
(k 9 13 0xf74cc3fe668bab47ba6719056c763efd22e5cc144ed17a88617b89dccc3e97f1f4e86545d630d1275fa524347d0b6ad5883fc9f9dccc4f8831fa5b3b97f1f4e93b7bc943495e18d2615a932333b9985b21c93246a5abc1f4b68c97f3b9283e87d8c95a9345c5422f1f15a95936a7aa849a2e45d4e5b22e7b94e7107d518a3aba763247c9595aa71267bae60a45c5fa97191fe4c89b8bc7c328fa47d729d0ad4ac9ba4a32a77e8a30b61ad46b11fa5b936a70bf3895a4edfe3fe729327e7f9135387fa8d3a28c3793e7fa6d633315a2fd3a22f4b49882a4c2d946b120a51a75371f15a4d5435f9fe17e56ced462fc9f1bcae86f2a47da5c8c4fd3b50ebaff4dbde4b031fe9c9135387f31c3f93e498b6a358856a8c4c8ea09331ab56246451c953b3314b4cd0392851a74a71fe938cca63a24e7f31c49a8c1364b546635893a265273386849c9c7f8ff498b123d3e111584fe635bccc7f8939da2e526230f31c5849b34a2227cb75786314ba1a4f1749a8e2afb0938ca4a2ab1309d89c944e89f89a2f190938389f27626fd12f4edf621e0e8bc366611741d263f42fd26539c607252063f527191fe7d92f8ba0e44cfd53a86521fb4925e478fe5f88b4953f3b0fd8c889a2c5fd6c28e3231d7f3b0a39187d9da6e4aff1fe4b68e28e2e28cc72ba2fd3a9f9d89da56bf88bee2a0b0a4e571d029d432926e4ea663b19031d375d9d9194ac9dafc7f9329b8e849cac4997f3b40e0b2512b4465e136932fc4d97e6f12b4992b25692a6d0e7d9dc35eed3))
(br 91
(k 8 14 0x17644e2a2c42e6069312544d42bb82a344957669849a8cd322c43aee265ac3d9371f069d7d6b55e1224d1f23e6d92ac45ae7a4da9c2133d8f836cfd1f92aee0641c26e3e53c0c4994f1322699933a7aedfa08aa4e1e45e46bb176d31a6127154588b9dd771309945d761fc4ccc68b96d622fe2afb86a5481a268e84ce0ed30bf8fc4c5d903039285dc8c4cd0e8bb4c51916699771310a4ca2efb8690f45c4650f5dc8cd309328546698a15d9171325a495192865228e2efb8a89ec3c50aecd317628cbb8f8bb50c4c0da51c24a12e67a1775f48c9fca4518775d9371f92c0e0a9d)
(br 79
(k 9 14 0x284b99291320725284b9828cb029b2d72508a149c4cfb8a90d284b97ba34588cb22aa30cb588cb53b4e262122466d24d1f92ac434c9b246cb36a9e0627b2315728e4b032ae23b3b247032769392b4dee32c65ac44cd9622a9351865ac4a769c4c3f94e34d3358bec276a3898a724c309273b69bde1a40d332571719689c5445da64da9dfa951ee6997e51851c4cd340dfa8285b28c899a649606fd8c8f710507ecec93c8cd26551c4c4750a34892a673b7bb4c44cfe6992d48d3b24e6651bee1a0f795a26b340c23aa393becfd0415632545caa4343bc963a24b1d7db4d2a20b2746445666fd1ee276a389acc126a38abec4948fc15fb035ca744960e7ba46049d2c4091a3a96e4a84849c5516a3898b13fc4b9091268b8a9095889bb1d4f136590545c82823676931d64af711e24dfa495169d0cb8e8933dd33277272669b9289b84ac445936475054f596a7818499472525e658cb23b039ea9c4290349c49d194292a65cce3a40c7f28c28e4f472333392ac44ee266584dd971363849a3ccb9983fb2c3f91999a4e9351c55f6ad)
(k 9 14 0x1a6518ff45d6628cd32cd267d41424c8b90f091361267f43d6624d460bf89a1c8ba4da67d4ec3426cd324aa4becb64cc69c944da76fb45d2647489a06a72ae89869c4e5f090f7599170ee2d95f232265fa4d763dd9606f4dc8d1724e0628e8745c3fc8c818bf7ba2e6f2065b60e8ba4da725828cb3ed132267db4c15ecb19687ace0e197337d90f3dc8c0ef095d8f710b076993344c3ebdd9687196899f63dd05698a8cac84a670717e2ee66414ff130993fbee8e07f55dee69c946597669ccc3f9a6fb9da4c7d97669c5e1a9508d2d87fc960611f254543f9ecff7d81fe4b23046a8e4aff147175983ecb69522a92c648294921b171fefb4a891a22873fc6f92a35763dc8bc3c1347fc94debb24a26725266959686322b1788bec23c16d3391a2e6f10e4ccdeff928496468b9be0b034d841e467f9fc0df0f919fe9512524aff51a3497837c0c8aa0b0f919252068aa1dfe9b6590919645d66424a70b63fbec50eaab0c5d2b1d07d9fe868c9332066d1ef1949c9d917a1a4e7f3787b9b439c9c939fd7e4bc2d94651226819f66317651c5d1b25166878cb2cdfe2cc7f1668d18e2627e28e76637d851bee2f152263794e40e2e2046d84c1526ad))))
(br 82
(br 93
(k 9 13 0x86a4c44cff29a324357e6120649a741b50d3883dd270d8c81ed423ecf749c75a72f1328b831cb5f63dc9d1dd19103969ee4eafe4aa32567d831bec1b54e459ec89946ab0b38c8e23f88cbfc7f2fda6998e92f28c1fcbfa89a7133de1b11048cfe69a665a4e8871fc7b1c451917389dc4ccd31a6712f8710ab5134cfe9386c1c8ea5a27e969fe4a0c72344e2a4547b89383c36a20db2f07bcbcb649c3418d4e459271511a2d9653dd27258c91f11749c0c3f9166d0819b50e2cb1340cf73a836a1c8ba4d632523e495ee96c142fdf62ac6f45c638f853c4cf73ecb606f87a2d2715a1ab42fd2629d254ce3e1326f0d3ae933a4899a26a2879788f893a8a652523e9787743957338391f13292a9f3b819152669d0934c94f4cc99cbd0e4cd575187821c5fa663f03156a9a8e2665f1328e2654fa8cac19e9e4d52d574a7d45322751592cec458de1a696c84c65453222c2f8de895585b05f309134acde9343ccdfe11f99a772127681c944ac9d8fa668ad244cd03a4cb426695a5e898ca3a41d2b9692b8a83f8de9386d462efd)
(k 9 15 0x20f2d8fa8c4955249546f709d8790763892ac51520e92a754629655c95ee43cf795acc8a9ee43cf74e833a2afd41d8e20e23e4af722a444fd539ee975587ea65151178f85b2ae664ce1a1948ba25fa8ad441fdfa4287f8fe87ced052ad268b266829278693322e2a17f151269dccc5fc7e4a22f1f276418872dccdfa9d11999a2a8693b15b4392bdd471314622ea34996e4ccf788851c7cf782851ac49d13a276971f063ced26458a1ced46f79284f96e2dd0e498ff2767f96c9a995469d1525188741495a651749853c147f96e9945d3b1f7ec0c4b98e09f3f96e25e6516cc72d5189698e51ac44ee5e28c51c1e1a24c7f93ea392a766628c5189f98c31916a349ab42b4b74598e1164ea4c4ee325fcb5472521e5f89321cab4b98e4b43f9128b51c462afb031bee228288510ab7126a3929131f7192267fc948996311043bee5e2dc43cbd138889383c345262e55849c1c45bfd174ebf66610b3b1429dc9421cab508899dbf4525fa276fd8c94f0bf9d9275d92bfc1d45b94687a3a2e28e7626eb70a344cec28cff1707521c5b94649c5ec244bfc9da56bf88bee2a45495c149dc342ae322ae1b11045b1c97a9cbf4c88cb1cbf256ab4792d24cbf17f3b51c944595622cab82c1deed3))
(br 126
(k 8 11 0xaf15e45c5424b1fa588316e669d51c4c99892c5533898117159db1dfecb1053e9328b9174988b5393310e4cc7c8ba5424cabbfe668fc95054ec0c45d0f4e90f45887a2caf22a9521e8f9425fa754652c1962653a2e0640c4288ebfd1345d3b33133284af89c55a64cd96b72664ce1e13b45ccdfe8b84ca5ca32be3e14657c4c51b2c5791687869917337fa2f15498ff07fa15171334d4e1c48920a9910f3fd0e23e7fc562643d1f23f1782a344953383933878997f847c3451932898ba5576ab)
(br 86
(k 9 14 0x82a4a9d05b92bdc5793b41527151ee8284ea8c5193b52d524ed174ea4e4b0313a08cc94a29d499112bc5495e8893349d46938abec5492a828a325d26232a324699bec7fa122be3227691a8c84d5c919231173b3fb1ea3138ab2c9289f1fc42a1a8aa5df624a4b9fca1a0a1fc5b92c0c4f897cb4c64cd032743192f2d3fbed4648d172124c92a9324621c6f8b89549d4412da1c2517828fb24e2a1dc5b0de478f74324e4a8d2aa3ee2a10e5b1227724e4b195d8456267f1321bd1a133233fcfe0de8d1fd26bb1f61f6873fa8d96b112520aa745840d3a49ccc8895e22eaf49c55f621f1522aaf65adc2350d8989344e3e18d0d5891d7b87dac4f74a889c9c43e871f3de0a14e0c636a156249d0c7bb2e2a0c689a0b090ff65c5444e3e9312747cc6b1092cce32f75188b23f252228f91749c548883bccc7b96d1e879fe8d12636a1a47e2a3dc770ea3dcaa9392c6576ab)
(k 9 13 0xff92966232fb23215e49c664b134fa8c6994d1168789849d344594792889a2e9a870af51927177dadc7d93253c77049c55f669afe4a2ed3349c5da66fb08f0fe55a8e26f78888d34c55c3cf70fe549a6878ab7bcac58a1e222ab7b9dd9612e51aaccb0d355bdc43aec06d1fe8f515d8b310afb4b8cb0ab4ba15a6b183822626a30935f913150fb0d71769ac56e1f69f34c9aa645d946698fb4fc9424a8d5d9a6051a4e66fb4fc1c28e2641d1769828cd3428388ff0749ccc4dd274ce9b157dadd3b0d089a357613242c4da615f265768d13e498a355c9c2bca3a1562d3246498a347d3f0317628d3e558bb24ca32ada6f79287b93a1274e9ec43d3b2b58acc48c8d8f9237baac3f93a1572545c4b6469946aec7b8a7c8d1724618c7ba3abc51e4a4b4a38ba4ca78932ae4a8ba1562d38384f9fc1bcaf107919267f58b4c2be3e34e2a31c63c7cbb8388fc949f81857aae1e24cab7ba359632c8990344d12a3087cf52d65889cf5a6b12271511f1fc9389a0620e899030ff139eac51569a3424b1f43cab8329ee4e47e96a38981dcaf9ea2b1369822e4b3d0f71f81a756f05))))))))
(br 127
(br 88
(br 98
(br 129
(k 8 12 0x14e84ca44ae0b1114f1b12d5691729e3611966cd405ba8a8cfa8bcb6222364da8c569362b5a61ee3e96d476992a945b8f58d9054b44d90929cb53dcf6224acd315a2da6e4b3f05b1ad461528f2dc2ba8d3614f3512953bd40b66b518a928cb74dc963611f251259ea5a4948f9a9d49e8378f67992c1455cab9ee4b2965c8c89909a18b59b937bc9ea4644648cca6ba7d2124252a65a3451893538a765b366a08996d464991f4dc5c28e8665c24889464dcce5a0a4ca55195a4c16d1e1ad1aa30952a4f74a51e4d5374fb2c3691a4a4f25755a24c36cb437a128d2524a6767d2da6e4ac1)
(br 99
(k 8 12 0x4b4fac1494b73b25a7a8a311a464772b5472392856cfe22494ad4844fd2d90c4e0eab25a3d933838f54b436c955a4190724683c94928a4cce23091eac12528ba764ecd618317a38ab3d488a1c2ae0f2199cb546fb232899150ef23929252272d22a28c909ee5afb8888524c8aa4a9aa343d9f655cb60e4d449c9424d3b9a9f45262a9aa4a8d0899ae9644d199d844a8c977dcb58244c50c54a4a272d0f64f9572556b4c41e429492130494c8e0a10f4914f0f056d0e12c1243079292149494a3449646425835d10991b366a4d53b21c919569da0a9a860a8e527d105aea6a2335d94a34247494a50e90ab62a1f4f512709141898f59dc545593b51895a774149c1c0a33ea128725292a13638fc8e5acb)
(k 9 16 0x1829326c8d99aab1828a9018d93583b4c2dc9710f49b05f64a49ec244860e44e229755884cac87b059625244972cb20e06796a6d831769a540fec125df62033f12591bdc429117bad446d134291356a5d5644d9620e88a4b13088a24b999becaa8f516d4a5ac6c49626f707d425962125c9d4ab14a6d2decd1732d24617d55559f6364bd074450910e55c6df7352267d896a22b922b498dc5d46182306aa28cc152d2446e4a4fdf7192366091146eab091f649513464895687d464445f68951919088c4cfa7da25972115a16d82405258d856a332508960856d262b1151c5da69f069c5e222ac2769b60b4c3ec2fc6d0e41d5646cc110f079da8c9482fc6cd33dd56cb9a87baac4f9564d536d31ee69956cb1359d91b8ba8e4a11f919ea27655a2e5d8a826cae6d4544ecfaa592a8c494f524b355183ec94848a33ecd5a6c112591894cd5824a49aaae2acbae8fb2228391305b3ea3e36ab27ed31077d92969a3644c83becd3042c1cfb1b90a8c8a92341d21a59232472b8789b2a6a327c95aae360937d8ab3ec85a6cb9e84393ed3236ab11b55a3c27c970de21cfa9b2767da4da6c10d346c9f1079aaacfa46d0744491a0f217d888a0f131239282faae0ed3126a5bec3ee9292c6e2ea31567b8fb485a627c934247d51b2e5aa9)))
(br 102
(br 89
(k 9 16 0xf514a32d272522692982215971d20e16c97608a12248565cd429e220ab7bc450a177171ee4f449ca60624d772556887cac49aed8210ea11069d1437ba444ad764ed8e934244890aa76591c839253d492c1cf640d46608c11259da8d079a8c11832b111538a1194489642cab64a849ee8625a84b1c829ea5264af743c4b5251eb293dc0c4750a10348d07b2a1d29929117a854d42c70f592c0e0b51096a12c743eaa1832542576284f51432594cd5967f17612b94a7655c9429d720da651664b0514e8dbd622212a13d431d0f958a781ae50720228692406128c9494d5731b42845d255dcb448d77091232b90f1b51925405823d4415355ca0243deb4111b4060a9a91b7aa9c3e9354a5195089ace488a6b190c728cbb438c75587d50e0b4912baea9228c7b9fe6b292c8ab2067f31c8290ebb5cc95968d2761eaa74ec5254ecb8792924b3b2528492550d4ecb818519ac51a9d0f22e2454e5b8dadc32d722431f56a024b555233350ad8f91f83a03053e88541448e0f358488fa3280cec8cc4455c1c4d6922775580c6e2e0cb48ca53b13d41d2232c9ea333b2cc04429222763fadccb053829ed3a0f64ecee9121546b90839868e8d93b0daab46d0a46c9f26a81a767f1233fa1d9646d46a11474653d9d822d2521a0883a363dcf73f2ee6a41c839ec4eb2ca3829f46586d1563d8df494283b95cab0b27b48ab64ad3)
(k 8 12 0x28480a24f5468f55ba8c5095a40450c951a22249ab56ebb10556a02d30b53d946658528d356c145a9133d0fa2ee7e529832525244982f540919069ab69305172182bb28ccb8ccd41325aaee7f3d1765b83295d460f6b72ee7e1267d1a6ad6085da845b9a6ad52c94db031464d5036587ba36ab246cb28e3225b2146ccb0b665c0d6e132a1156ad099508ab56c4c3dd3b2ad1b9ac642163660c042033b3d8ab2b67b3e87b265421ecab56c944951f406464d582cb69a7c2b441e6a92a6576246ad41d564d49ac8d9615a21d32bb1114967e91a0eab13591b2caa222568f583aec7a894cd44f9054950f519193527e0ecb3f865a0f3541488a0e20f3524d96b923a28d0732e6b191762ecab232a310e8fa52cb9194a20c50aac15d42a383c942ee0e65bd51ac7))
(br 90
(k 8 14 0x254f56080da2c9f494a564a233257ab06069b1253d62e13725232f581a8c3d6223d60eab0b78fa225087aa343d51a8f0739e891a6c8d92a3a23723235ea9913a9e9ea106998e891c951d12941bd62eb74a84a8fb2515345e4b1f1121f64a8cc442569fca51a4cc5bcfe3a20f2b2224c9235bcfe7af55491124a8ea658e46d11226b7227193d45196e9f87d3d8418a94da8c4dadd4b2581aec48d3646c91aed6e41cc144c494f53f89b1fd772395894a7655c5507119a5a1e2c7014646f5d82dc95198dc8c1ef15ae85d99ca9c6e7a48e3b2124648e4a41d237a8f755cad52282f549426e4b1f1764ea3646d533d129255368c9eac1818a922a48e6a2a64a8c9eb5d0fe13283548549ea9525289538a955c742acb6438592a4fa8c9037aa358ecb)
(br 96
(k 9 16 0x1370331c5d9464daa4952066389b28d531918e8bc048c821d764d946a908751926c73e84d9a649d2421d7669926a94a9191f73f2329f1251f6928c92546652b324a80c5d3b1504d966729484db2cb316e4dc0c53e0663b4e1213ad323a2653a46acc4d539aea3b171a6c780c1431d964ac82c6c46d0f414decb5984264abb049a5577170bb28e4b0314951b1c45d09a49615264ab346894a54b0a9259c548194e8ba13050cb7ba662eca38b8276f74a4f64fcdc8491a29cf2872ae7ba66949be064a50921e156bf4959c953628c65b1c8190388bdc57451d26065998f294544960632e6e2532559c763252451acc9db1c22f1359a6e45e331d2130513e24c4ed266d8184d9b494a928b9fc46a8d6627c4aacd8f2569ab48b9f622f495d89f126c7658891175693a545353ed256612a891661fd0f4aa64495661032ca7429d333cab448d66819f50e0999be4a5922a48c999be4aad1667d9d93321e8da67110b296cd62f494d8bb2cd035b83e87db4c0c24c9b3e93b45d3ab304ec951d13b3559c3c4d49aced661ef2529c998191d297358ba8c4953b819f62b596c78c8b328c5986f2669196d7651cd43ee4a14992a6cb3132cb0fabb9aa742ecc74cc99a8cfa8bcb44292a32d4e7d8a33a9031471b3ec1f64abb8b8599766590a3eda42ccbb28cfb614cc7552f5)
(k 9 13 0x4fb2ca3126bb1465dc0c4657648d96c712655a2e1767b24e0663b4c4686d31e325b83ee429531da6206a30b751976254c7699d45998e3ec5bc6d465d8a32dc9369c5d4b1d04eadccb0fb49ab5a62ec56b4e2e32c56a5c2766a45c9d5ba8d3e2225b892ced1742b4c29269c967634e2ea3121a08a334e4a46e2e9d5987da0ed322292a8c659a6ad63c5402993f40ccb253d9969d598cb28cbb092c6d6627c92acd969d9a88baec1fc5b5dc0c5d848e373542835a5c0ca91438debb4c837aed96b30ad41d761ed075989306f969ee3cacd96c7468b309959a3f0320646c26636b327b034ea8d6e25c92883a462e0cb45d5a4cc7c9fc943d95645d762ed970790a548d99627e9945e2610a214de849331b4463e1f4a3a7a8fa6465a426f8387d05f1dd2241c852dccb3fa343f8de53c32cf4348cb073da764ab30d640488a0e56c7cf610a9528c9365b1da705)))))
(br 82
(br 98
(br 129
(k 8 14 0x2529b2527b04fd335da9cd1a6adc1a3654ad2628cf6465294153611a3dc1535ab854cc45262e89cb5290a324c5f9469b2ee2e6885dd4d4f19a6b042e60a4a451bd62e2428298c98a6b230975685b60a6d4e25c82a6da31b0a798853cc52b908a3c5c3693e40a9e322925253f171498fc85318284d946891ec3354f6594bf44d84993f2b998c717e44aeca689b96a6b198b84fcac4d59b1953c446397e1749f958bf2363da7da6232304f75f85b2fd8f3b15350d1f5fc6d4611a3dcac3d94614f3d947357bc64499492051aad03ca4c8351afd76304a3274518ae93b351034d7bc640da8d2760a1a57e51ca46096e51837ca51a29c6f3d9e4688f73787bb048f28cae4faa53725)
(br 105
(k 9 14 0x136c111311232559494dbf497a4a3ec96ae60e505fa3ec5cc944db0494869a0bf41a48d94c1e2e9514666860c6c60947175f88bbf48b9117da8c51ab51212260c94fb0fb51c5e329f093608889274d112418d72d5190710799a2ec13788f9eb07119496a6a089726e6ac105fa0e8fcb44da3f25a09074ec99bd455c7e6aa31079a86b41c99a6e4a45d2508393687a993f33a6851d471720f3396c44fa4b49313e49b04ae87d9a84466a63093a0c5ca39269f96a8df6a922a455ea83a263d43066b1f05ca4d2383a26305078fd04fa2b497a26c11264d92155c1d119989b23289c448f94189bf412741235564dc1e2e1ec28d7e2fcf73b0f646aac1f58224cf254a6e4a22e8ca272d143251339689fca5eb0727615b3b908ad9f85fd1e5a44ca4a8e67117db1c8c87f28482bd6363ec6b14d8ca527b23e7aaac469f6938389314249c655a2fccd24aa92368991a7dca41ec8750836d2cfb49c6582d1)
(k 9 15 0x4f8fda587e9261194fbf4b74b8b85b24c113170bfa09f4b73b6388f9eb49464998b6b917f2523ea0a4aa917229e8fcbc89a3e92d05522a44bae5253d45b4fc849484b4f25cc8e822e52934a22107494f5359155248c224d6bf0a67a912495525b4fc5e36a30674e87eca43c8fd5ca5c2e489a088dca444a34a5a364cd1f91d062ea34a88392346636976891b3dc8da2ea312e43c89c6c88bdd1e2271b7e84951f8dcd424b2d91a371751d0552266792672d0f2ad12d83a4aa312615244d05fa568595267925a8951c4d8eab09360849b04549371b33812996a55829b3f87ac8427e42932b434526c11369a97226ab94f953114b899c1c08d94cccf2ad15a50d231eb3360a6d8e49444973112924691ba0c5c9291b9a92523735ae94116153e222ae3735049d2e831796aa4a0a961eb1b05cd365b4b90888ccc83907496669d07716e8f1b9aa7c4493b35a6613394bd4f24a423693336094b50d3b07ba59159d9ac5362f4712183a233396b1d46fb15a7e88d16e7ea32699d8fd8f8bf4a51910689a262229cfb107969e4969fa445f68903dcb60e7eae42e60e2672920a96ae582222674a4892e5fb2b22250426dfa692227ea2692126c1282a35c8a325a47d474116e8388951a3653174a87da4c99a3695896a235320f418b899caca9a831733bf40fb112a6f5438fb4cc7d8df234d8959bc97bed26c125e16e8216cab24a99a36639a9410a3a9e6396cd5f613322a235311f2db113e92544dfa46c359372344cfb96d062ea35484b9562e48d1f5263dc1c9291708d8c97f258987a9e489a0e92a232d9991129ea5a4a53e232d7da8c25a89888949fc9726d42223337aab45c9125945c9135110eb29132d89bf58ebb)))
(br 104
(k 9 14 0x808cd5393a4b88929d8e15a971325696e8b1264c95ac7898b520a235ea8e91f66c045a99aa717e9d8daac8385bc56261fca78791329cad1152a901455170763823f2941515a1ab5ee23a8a87aa3b0190a0a4059a8b20294894c56262e485829fc8a86698c999aa0a265eaf78dacc2fdea182931365f96e63bd65280853516b7116638b72ac2de428b99c1c44d16c12271b08b8385fccd82938abec2749326e3e44c4dafc22d4e1fc8d49b36522e46097e63a4c8d84c8ad94d0cf6b315223e5231d5a9b7b8f717e8d96f297a8609a42d636a18c1499ec52c9b5b95a49a341ee364991b305371f11ba1860ca51a46cc116a609ec126c194a3536f7828c116e8b17e9b13650c5ba354e272c149ca44e8c1498c72b4b713a2fd26c14dc7e3b0309caaec18e88da3abf7a85997f2510746d7ef512541d7e232cd414a591b1d3ed8293948c119a4ec9413294afd3af518215b215c8cd44c145c87f569330a9469734b608599ecab136c14ec763e126ad14b4ecfeb70a13d49995a2fe4a83a4e522fd072dd1261049c1d7e0f5a590a7f5b87f60bec3f83e9a41fd334e95b41428971667b2ae3e4949dcbc639f615b6599c1d26b98a847e0aad05cc7e0a25e35ae62ac106d4ed330db034d84bc8d4db044dab58e264a91ed661ac9da669b1ed7e1ac8b5cc95eed3)
(br 102
(k 9 16 0x3044496e60c7c17e83aed832923e8d85faee220d24ce22bb838bb29d83351561179aa2576156a70bb34c5d118f8bb1463da2652fd12630459c6d4e6984865f1f4ac9ab04698619ac1d760c18f8c1999f693089a56fd46d662530360a9c1ee0e4d5824ac95a9c81ccca8a5244c5dfabba4a8422e0609922642d3044c862695d8441da67ed257647469d0450576485a699177391568885da260b498f9ee1163dc0c22cbb81adc81b4c3d8bb5b94f0935d96681a25fa2851147c9369d2652ad166639a623ea7166f708b5092a28d66bb11f59a74558a334c819a68dacc59aae3e2fc83acc2ceca1c45fc0cb3a8a845fa3e0f6bf9aa557749348a72ec4acad53977490534acad5383895ab311f3fa5456b1d76611669d3c863a9c508e2819a6f71036986992681de42fef29526abca42a123a17e95a09c4c22f243afc0f6bf3f4d3b1a9aa10818b836946bf8185341c439263dafd8e71a8aec2acee9d4c8bf25659a06a71666097e9322e08d185824ca4e561a60e184fd34d7ebb0b734e223b869bdc69aee06206fd206d349ab431d56698ad59895acd4e1a6bf1039a98f2b499351a649c5c5fc0c7e95ac71355f95ab35da865325090a24c123aad142539127b4589d26a895987ea258e285030deb30e250912286228eb1ea234c458bf4982dd6a8b539355dc0c538ad3788928e6ab3045a85762b54e44b1e523f459d745dc4434d66638a1d76071d13a5091b166bb44cd63e10a56acc4896b0313256b1c31c89c4427f5d948bf2ecc7a8c0e4a6d1662072546d421671b44cd5ef190459a45d9f6895b82548b5baac2fcd28c85bc6d12a314228cb74091d4aaee2e2ec8ca8d8e4645dc1c87adc5188545c82d2489468a322d6e143258cc6d6701)
(br 92
(br 138
(k 9 15 0xbb3ecd31f62774120f4b69a8c4d54669c147e907444b77d93b2dc526668ebf6262848395a930ad7d856cce0f1169c847e8fd518fd5d925112fd15b416983f96e8da46a3093608935687f51aec28cd28e925304ada0b4e2e9513b7e89192e4651f2dcd63611751adc22e0e8d91b51cd5f69f1fa34d33101465255196f3ba6925a08d3276fb888b522c8daac3889360863236b551aec2fe36838a346499c1cfa41d16d3051a1499a4e0e48483912a32fe22fb9a83f51144a0eab09360aec2c31399a42d39f8ab1164991125b4147546fb093388936091d51aec12707a5a425f946d38baa413ea09f676126fd458ad28c5195a4bd3b7ec4d235d94344cbb11660838cd4a996a8df620e9707b3ed12a314f14d823d95a838fd445122b5ee8b17e8388cb04fd41e96466769369b1c4664a625657ea2214669ade464649f9128cbf445adc4ed3f928abd2521a0c1e2648c28c8541e831323e83c144754142a0b3f45c82cd636b3)
(k 9 16 0x1568fa0628e0228c8da56b316654aadee20622e235d116508a988d348d5d89aa8cbb2cc41d671f26b034e869c7c519a6f7095498d381aed5b2524263889b1e2244d218182dd162dc8ba6a9f519a72d256932624589395c0d3a3ec63ccc31e275711b4a8b30fec7ab982a10c77da564ad13a88992b44a952c199cb4147357d921899514ce563ec49aa299cac266a31363c445fa8e4848dafe6a4452563c0d762cc51aac99a2e14723639664ccc154aec8b98ed32564e531a5831a273915a5fc9577038f851aac5198f1325e4954645d82bb242484c796bec2144c8b342ade431b808b316640ebe55a340c64cd752548d8e2ce56176631322ecc66d81c642ce3623681a8d165d91b44556a916690892a268c95a8b6385da648b093aba9e9fc9606d37bc7410e8b8188dc849f22ed306b5192145c0d3a09f9ac6c4492e54aac63a36b3296576624c66b030612252a276936389da7566d38f9130933d83499e67212264c666a92cca895189b1c4a9319088bc4c8bccd2b4991b44d2b45c22d178994b95cce5a4ae3e263514cc98d1e071d117a4899a931b29317839212a2bf17f498f91f46c5fc0e624bd2120629a562acd38398449a069d12620c8781afe4b3511915624d7e97cac9d8c7256a219d171344c4576fd09589a062372b40e6a485030fe22d129531dfa41c90a2e1864a8992183a5483acda628c5182da75671b31c9a83f985fa4d4b1bf58e46ca4bf566bb0939594349429e92fd3d8b38d88d9833528e9889d22692fd5dc0c2d8fd2b507132bb132899084cd6cbf41d8e29e83a743f4de8959b4e3e40c2548b8196743103909218f92129f0392b4dee2dc2771b51c842ccc75dcd60305))
(br 96
(br 93
(k 8 13 0x1ea8ea0a79049a360a8e887a4dfb2923a7a9fa99292809ea24cd3828a12b450bf6261465f9f5192b5021fb412234923b391fa18c9346a3b294ac5c43cfd8988cc4c0fb495fa26fd4142b6261f4ad0de43a6dee828875fc9429c9a9a64dc95ee1694ca732529e0af5368236564d97f2514e28cfa7ec644d88d26e4a829297eab5021ea47469bd5059c9e44c63a1a6ad2fc2ba6e4a7eca426cbf9285fbf662505ea994ac0c06f38c948ec05363f451a271d26a28d1f8ec041ee40d7e634d8bf26d462824ae5e5b43c94fa28cfb1f48ba342fe8224d118a851d3e52fd081a8c9338c752a28c7ba6cbf594518a34d92a26c875fd4c4d831a6c8b28cfa265113eca34ac75eaa9)
(k 9 14 0x23a7e88c95a9323b01a583f4fa2a52a936387bbd5251ee95246494f54e90547427e9a2a63af580c5e36a322a808a99989544d164554b4cc54c3d260812549fa48f524d531540546474f522651c54267498aa5a4b63b0163bec7a8fa2668f86b5fc94265fa8fbd45aa6a8fc654616b1917e82c942a64a2fca97accc92c7d362dc94bf47a8791fa8ea65294a8a8aaaa5a872982a6d4e44c2a49998c745697f2522e2fe3af520a17f252549da96adb2841537259cca45f95a8ca0a2a5ea4a494cc5fa3f48d9583db1c674dc7d264ad1941431c4696e5725063ce4e25486d31e32f523a8c87b1ac1ad7f1b9291926b1b7aa8c1c455e524ca5453c663a47d1b4645a9392652a46d4f1d7a8a70fa3786d31c5b4994f290bf4c8de538379b45b499341357d4687b27c7d236ba09e7b27d5a2be5b8e98424619c5baf9de520f66d2063254a764a9b7bc0c4a8ad12aa1638a30b746a5456a7c34b1e922a4c728483a5492a2ead13e8b8416ae9b818a11c416c6b30932951198e9f58f1f13e525196387da555315498818bf4f843a6cbf54c9449a068a90345e3f190998193354bd53a13f4daa48ca0a4751f465ea0b614f3dded3b36a6e4b031ea3d9190fa99bd52535931464f50574c8ad474918999dd74c3254db1deed3))
(k 9 14 0x274f74f8fb10144c6cf754a8c4e82649f2a64a9b7bc0c4063615794933032364da8d3a4ac224f71b7bacc898a74040f69992c0d363dc44e22a70fd89a255608fbf6268940482a9c44e22f759b1c419464e5198f871227198885ba0d4208bc4dfa892327d1131111d4c82229999a27217ea840d244bf4b70fd998fd41a6642f545891a270709b2864a4442fe6691a26a18ea644649911689242a189bf58e2228720a5f9192fe227b2425f83dafe360f6a189bf42fe4a80a3246d1344a8c5091f444a1929197a8a13d5118e8a1242f57ea65662dc8d9055b8bf05197d132897e897ecc45b9462fe52194909ee38a6c41936bf4cc944c83da3645c85fa47d6ef50bf3de9a4fcf7928992dc17d3aa38e81ee2651d1dfb1981881bf4a68b74463a2a62fc6d0308ba3c4dfb19404136a33e894a6ce223aa30fa8d8f826e9a8e9c6221ee26e36712dc17deea381c9448666236fd3894d475324856e46ca6aa646cec8e91b3151bd552bb))))))
(br 91
(br 104
(k 9 15 0xbb3f446481c9576cd05fc6e02f523e1a73d7a84c498cf52a7aaedfa24a7aaed1f66846c8daaed38f8bb5a9012371f66855c6d8b250a73ee1e819235d9a6f522681881c6c49c4d76fd46d04459664eda6266899564bda693285762ecd3176a18a8ab40c8f9422133d44e06bb056aed43155a8ab11b03136c124a1b69a24d5a59c91cfd039e92f44d032073d46aed8a2d44be373d08ba7f235d8732ce360bb5aa560646d1f69a35ea46cb3126bb11f4ab4c0ea7b569330308fb15562545b40d7640d260bb46e06a70b38f926ab4688f88323606bb4cc948ba7e265a629aa717699818912549915653a3636f566ca444d76226bb34e3e45498915264894e626bb1395d93969c7d2a2cc5089e9b51549b4c0f7134f6064952144d424949fc4c951f71549aed5a22cfb2662b49fa5626bb27e60b4c2ada613323305771f1261ed1b11a3aa2d4e27aad08948e7a995dc0d9a3ec9092a20c7b89aec48d135dc7c0cd94a2d4e3349fa9b1327ea686954cf577035a8bb296a91f68198246c9e93d9fc0c4f5529c9014f46d4cc8d7627f290933485f304eaa9265a6952060d2955dad5eb1d2261224c8c529d1a47d6aab11a29d9ab38d846b048491b07b2356b4394a9c3d936c51664dc7e0627c2643f4f69f2ad131f066c7d578da7a132f52167e21448b351f12a6683d8b71b469fe77011292624f929243314f52a1fa952b692243314f5731fa582b6631547e76936993b4bc24d024bc7b488f544933690ad9d8ad9f881a133f8e856a4ca1979843f499126ad69a26918989134115a5a9331d81cf43d51f69833a84a5a7e938994959c265297acfca6c5e4606d9fc949dcc459d414ee4a89a93292761ec899fa473d2471f81a357705)
(br 129
(k 9 15 0x47d113f48f95a0f6752653b1d14623b4b45865a973148e3f0524a4c51922626d7f254e9334448fc748f913294a92514b9889b92a4c5188926d2aa709b92881234a8aae9598aec2349909ba1c264a1335752e62296256827b5cc7e0a09d519172663a5049982c7deac10f6225192fd1615d3616f409ec5bd024acc5236588982046944c4dfa92a2c9b9989b24621e9a2468982cf44d9464a88729691a5597295389b23a52e0a91b2c8d8a7224f64a51d41536c18f9230a998cec4c60b3f08989ccd1f0891024ccc48ca4b3fb78950f62270f7ea244abd4a204390643a9a134d50417c6344c75533d5dad4888a69a4758e93211d4498292a2e661665b1ec91b2c9927e4969a4cd828b1822b51908945932f5a5a4c9e912568752d6324fc4a8fd534db4b7aa9e5209549b04519671b14e47505494a0d5e46cb8f84a494933239ea543f4a0a9a46a3a999ea24448f61024cc8c7b929498fab48e8992364a4fd6b1920a0b33f11a899494d5551f2833d4cbd576cd14e5a85da9d0212aa72d413b3d53a04f61224f5024f52aa70cb40ad4d21764a92336a9c4092ab546889aec5db345d8a33354e1027b103192256b4d1334265a92b06222e43c89513a8194972a723e2629ed2c9e99b4394ad491a621fe3f0922e5391245ca75c92384a7c4da2e0599eabb295a816d36792e4408b23d49b36ca54e2ec47e469b84a360ac5)
(br 139
(k 8 15 0x5dad45db34f50d38f844cf544ad4cd5d91b26ca314d40aed8b1111b13aa309d8094b8fb4e0a23e5d8b92ed1f4ec144abf4f5608a32ac8f925889eabb5a87ec442257622a83a8e370509d559115da058a2647aa047a8c54091347cfd494f54ab043d5023d4d2891ea414f580a3eb366d047e9ea4b501a691b34e2222a274cd80c6c8089d91b44c059ad382a7c5a99a7a852d73153f48fad4f522625a92a557644c84a5546c518a8091f928897ab36823f47aad42ecb525aa34ab146288fc952d4a91b7ab365218aa316a62c4c4b52a47c41d2abb929ea2eca362b36221fcab28d13066acc7aa8e031b1465854b8995f2845b3d48191aec4a895809016690106755c7d72d382a343ed6a808334c189ccc60aec1a6fb5cc565a095334c199aec99a96d38f8bb1767db05eb1d)
(k 9 15 0x88ae62a7a932d31ea1138ea849ea27111294f646f55aaec44d1a444997e847d3b1b13ad305b8d835a351b4590169cfe0a4a48d91589bf4f5050a764a424b98a84ca748d80c1582237012371f23f112030517e87926081236df1b45846c6d4f2911b88849c9492a544594ef594853c6c7f34c48a2e033f66acc215fa34c4cbf62222669c5469ab434cea24ccb4ca763a04cc0636a32028fb4e0a026e668fa75471b14613aa322e66fb202539294e8a5c4d1654d1f11245ca48ec0636cb11d34834c74504c705448f54749e92346dea6927b3f9487e9a4a0aa6f50fe48cce4467f1d4c87ad8c1ea989fc87226a71b2227a8f58ecfd5212b113d49da9646d01a994b89b2d16bb5a87e95a7aa2c32e7a8093d0ea4a88b42c05731d0b35385260e955d8f59483aa9d7311069966f59483bc6c9f2ce02116f547c46d165ac051240573050955d85aa5469a365abd6521165ac143d5162556b298087aa2cfb146b544a043d5763d6464a4659ea4aaee0e4bc5dd046592d5dc748e92d998cb3d6528b23e659a69f44a659a3f47e99a750fb2d652448cd5cc445da3629e470514682a7d8b21))))
(br 98
(br 70
(k 8 13 0x43d1b44499c1c65a2283b3496a0e2e6229713d888f765ad47b91b173074b8334b58dbdc97196d30a09f65f1c636658fb1f73388a8e6a9f09d3361e23c8da2219e0e955d836c1da629e1c6a219e13072244cd1388a7d47170a18c913123286923dd03255691522a34cf6812268988892ca5052523364a0fb2996a0a7112b94bd48999a3cd341c65a339296987184cd60e3eca712d3de6b191a6284cf2926a1f65a7ba243364a574fb29e5224749829e596c71a63d4bb2d4284f591b3492a027ab4e364a46396b250f284c155a3343d56a6720a3366a9709fca4da19b3599aec9a89fca4dad326a828793369a7ab1e0ed1)
(k 9 16 0x232bb0d24b96a549ea668989ea9f1524e9a4cd42c6c9994d638339a5762ecb52a6364f54d215a646c3daecd34e99b0713a668a92d4cd8d9ee505a61a7213dccd63b2c32c897e8ad15a485fa89638ad688494faa3256cb11b98bf5523f47e95a44b1c2855ad13d9250f5a6a7b07049c3cf54e99a5a8f563ab4698478cf2b34d267abf49589d2a4cd879a63f4cd63b2c9092b7e85d9a666d5c7aad5a2136ad3f4cd639ed0220eb5176fd0b5839fa494fd51c5c5da3616a47aecd38392b16b1b7e92b43cd36592341d4d2471751aa44257669a3629abb34c47b360ed125a7a8e244ccd28e9a534cd6582d67695b2cd37eb1cd32919617307519fa19651a24ba2b58e164569e489688335fa6595a791fa15ab5688fd2b4cb63ca4839965689332dfa89408d30faa32e446dfa3b8972ed732b16a0ee7ac6d2e0cea15d87769b4469a4648c65a54f234d2340b1cf643c87bf43dd96b50892e5fabb20e2e5fa2250751c5c8d96a48d1b2d3072361ec8995bf57646d073f5a6d1071949134adfa20e7ea54a165b1cd232c6393a519a48d997090cb3f5a63f52e2371751a2403d16e831b26acb22e6951ae53f0520e4b8a31fa4855a184bac74489716a89408fb1214ae7ab520e4ad2e23d0227e99c1c89256972e9f55216a41d7651a5695069a1e2a28e0ea920e9f87ea5a89a0b1cd23ec9fc4c4b9772b286698fb44b1cf63ec54c6c549ee638f53ed2f330854b8894cd8f131f63de2629b211f68fcd63653507172424f544974838a4c4d126999a8ca3ab68f91f45c54c96762b5192a48ba26261532515a14c691f51313242f599b4d3f11))
(br 102
(k 9 16 0x8892309d8dace828ec7c43d6668a3b011111292861e63b2c9953859a449924659a549191b59a8450932f57b850c8c4aa8c5c91b9e9231ee4a2547b8388fc6d07689073448b5044a9a27b7aa657618f11274275662658e46da31f0812664a4acd13d6360f7254acf588816a63ddea24e8d149511b29a60ebb2561ed23236b3929eaf738cd47ba9a34432d8e68a66520f7638bb68a645d9137bc44f61ea48e6af71137bc453e4ac970c7346273f1a263c8c29d0a5a95a65ace3b19129598c711145a3663cfc4a9a263a5cb353890c4c346272b1134a98e23b3316b1368a5c899132533334c1d76fd0b90ce3d5133d933839072652abb90856c8c5dc1e2e20e7e9294c9252848dbd4f61333d20ab9a08a18eaeda220a9120e95246f70cb9a8cb8e9212460a9d59b4c23c7b46c9fc44fd41d76236f71ef354f8bb20b01125464f55dc8c4e8952844aa1c1ad2a8f5dc1e2e4150722244dfa83a5432cbb29c93958ee2860f251355d92332dee10750c94b594c6429d2e83bd58e1a6998d391aec4e8f51ed769913a5388f28443e6af55dc6c47c47d6b1b5388ca3e975dbf44e843cd54d20a9a91ea10c79a91b4ccc794bd5770768846d0a65b4c2163665842c6c95b2cc2f729287a0e3dca165a747e9969327e31d0f9589ea532b7e8fd2028b8b9284f5958b9464f59a8a14953d404f5a4a163626a95bdc7aa56c765a9d668d)
(br 104
(k 8 15 0xa191a3669aec236d3266698d391a368d5dbd411abb7aad42ed1b6991f34cc723e47e36bb4688094e4ec6c12590a75018db4c13e9d8dafc4cd1a6989e82fd6c953e93a2451b3534e36bb7aa644691f0f69d8a82ed7e5ad343d9212fd329d2968d7a8952d4d31263d42d6a34d5da360b07069a4c8d92169c7e821a634e267b1768d948938a8c72ec92b4c46489a42d35da845d892ccda6938e9432421730749b4e0aad21e8f88ea74a722a264b92d6668b1268fa5c4763ec7898f505c9329782c7c599ea5aa9c5f91f59a763612a2e60b1f23e47482a35729311d8fa75a611b34d2a690f6a68f5a0a6434d72265422268246d1323e9db4cb534c1445d1b12713a091f0d383c5c4ac6e6a44d2b1431b0ce8d9a71f82a3444844bd51f414449268fc4d1a1a71f5cc7576fd)
(k 9 14 0x91c1513088c74fd4a91d3f642474fd89a2444dfa254569fa8cc4e22a72261671f4c91988bdc54a322a5193e8a32268b98efd4491b49454c1c4ae6283bf52a28d0713241d2b46905257292571d7ea54235fa255320cf1751aa4569137e8ad41d1ac78f83891256a2c56b1c2267a8e93d26489469fa9520e12183a54899eaa45188eb1e27198887ec848b846a2495a2e997ea542251ac70a31234aa663a28c47cad1aa97aaec9595248505274a75981133d2365625566a78791f23e89485464ac3ba562571d44aa411a549de56b37b8a8a128920a2a3294248d4aa9c1de56494549131d89bdd8ecb17669869a362a45d21242d38e8bb1ee5397612b178aa345d8a72ed1b351132ccf7538952a5760ea9ecd4a911b9e9ee8d8ac447b85da2ea33de3e23e7ba24909eea712a0ba8f54aee220b395bdd971d5a89329c2252abb027cb328e3669c7c41d2abb9aa642cc59a26b553854ad4955d88d8ac4489a3e2cc89c55262d54e484a91134ae42955dc75fa25429d1a29d6ab311b5192346d760b38dc7d0129cbb5a888a9c8da5cbb46cd444d1628e3e49846d2eb32268da2d4e2348e8d246a5576fd22a80a4222afd11280a2aa323e809073f4d249507a087b282894cc852a197010fd4a91a8959b4e0ab9)))))))
(br 130
(br 91
(br 129
(br 143
(k 9 14 0x1a331212539ea29da2c12521a36b98858c9646a3125304b94e8d12e4689728d538731732558acc2d4ac972d17e8255a28484e92b0992b06be10659c964642405b53a7566b90b31477ecc546d106f4a894972a7329ea146812cd122e4c5146890fd2fa4da2c1b59ec9b9a2505475dd82344a5305a60c1538c1849a27b02da5582668379ed1209eae54e5b2fc609bd3a16c6f58dad671b09d928d159894d5c314b19487b84c958225aa0b053116a475fb3f8b8295822349f668b54e98a4a509525632591a6c2d686224b5a08c52d4d11325a8d368d1e6214e2b5326d224538f6c51a687b44112224da83b586d224c63dad67e5ac87d0c41a1f3f14e17c6f20d328488d68d1c28d12224ee6885f16c16eae20d471135f2fa8d0f4ad058205ad8e7f2591aec29d9a173412d4132cd0a2b5448cd2d4398b53da755b6b9882e6972513a0da9b2b484a259a5cd5c4f64a27509abad646cb)
(br 93
(k 8 13 0x50d230b5a191da691d6090923446a2457b44b11a33d918c146c9695f238691d45c213233d9172132346a3a8f9889cc752911b3189d1c2473d43446cc4989a3139d89ec75250953448d1a27ba8cc6870f12a4944cc3489132f5368869ea951ea6d0daa712936c96ae435314953d4a61e10f44cc43685910e6d94c944cc3441925a89251b652f5668a70f22cc94275230922e26c599283d9654e246128d629514a466a245092d4a8594a509569ec4d92987c7491a52b490d133693687b48929113093fa1e8d688566468ec35134c43693148d120a2592248d88192c24f68e9633d16f2bf43928afc941eebf437aca56b3f)
(k 9 14 0xd12e4c1236304b93da3b3f19622ccb9393f8d90d344b50f6458b6c18ed1c0b9345674b16a9b9fc8c265ea0fecb5687f9291d21e1ee46cb5a83dc9498d1d8226459840c963a3dab44266289212225161fa955ad09988bf234a10ee5f9369592b04a58f627e60d0d258e826eaec146b45262250943c46c8c0f66d568997ab349883da567a44936c110fb5a36d153ca45ae7e29d661ea992d50911d3d532254449b6129329d822d4878b59fa9e461833d2b41833d26c5aafd2a48c49cfd5b251664fd6af5948b50de5a9ec2254669c6c5ab2c46ccb4c851c6ccb538cb5ac3429cc1598a72641fcaf91ad596f5a3ac437a9a9da460ff6f1a291abe6e1972529a93127a6892b2e467faf853a128f09d538895a9a2849fc898895a92148d296892334612afa389ec4c4993725246b5a9c8da4a91a52d10b62795e3fc24898afcf6864dad67e14b3f116af1094494d6885c9ec3c972a54592513d4a53144ad5967f21e1ec5acfd0f459364c52365a9c1ea9ba267b26e1253847b05a22bc60c3d16934688ba4a5909b22e2e8942484a4e183092e64a4967691cf44590922d0646c8b94b49a2e2665d1d3e51c425122d5967f06d84a4c90a6e93a7e528cd21266b2ca39189b60a9d62c5)))
(br 137
(br 104
(k 9 14 0x3fa3422c7f8091f53926cd1265a916224c50fd4a9326b1174fd131f0c544a4d5eab1178e93e27cb33d83d957570a53da831b318af10f3d93e851664fc7c2e93e5a90a2bc5f93f49529fe2a1162fd0f3d8952948d8d9fca3a5e93857a5e4fc8eae6b808abcbd0f28446d1a8b84ac6cc71f5382769fab8afc748aa7e969524e17e7b2aeaecd13e8d498890d62263645cbc49942579ec8b92f49a3e8d05d145120a289235269f62a8c0e27b2aeae21a969c4b38d84a91b492cdfa0895292aaf0a5519fa17244a7e7b27cfe858a85ccb44feaf1d14627d22cd11f2772d46cfe8d808952351b2ac23e9fa352f359168553b4c9fa3a2ae9fd265e0f3594249996862a8484a5460a344b6123f63a8911a66a66f211b3f084a8d6a43d2a2455a7723e9fa5e93438a5cc4164894251b2d1426f06fabcbc56884ab5265642e91aaca450950cfc1bd222659a2648a8f69156abe9abb)
(k 9 15 0x11f06728e3f1b0fd378a52748d14efd8fb4c5891f56d5f4ec3c16b33c7e3614e84c7da6424a787b348783da9cfe2127f60847d12a7669012c488a9da60933fa1e9d0b94262a80b043fb35173f044b155e1fb4124f0145823483a555e4fb142e4ca44c7c62a0255c9d4605cc969655c7c9c84aced8215f3966c05a631452eb6266a2ad0d39793f4b63a891414bcb18393f29b315052f474b14482d34d46a3a58cfd5b29288d4414cb59fc7d5a81272235123f52f10e8d1131d6082c9330725e889098fa256a1fc4393ab558a55771714e668a7608c18d8b91322761ecd1624cad5962e444b142d646cb578cb091669825ac045aa1e4c596c5458224538ca27eae9980a3ec10a7274b24c8b522c97a371f44b341648793253a16020c1a0a64a78fae42c8a7264ca166cd44972b111622e7a5f8a5c5c88a2d12c5518a722e53917196a76698301141449820913b9666f29d731f69967111538cd4c8895acfc9ca222bc9356c5c608654c888a256a0d397a22892b62e9528e182af9f8d39793147480cbe1e8b0894e82749c9169669c5c8b6089113a4896259179a692f4e60229a88cfe2e895a9dd770d))
(k 9 16 0x1018bd0c3d5018baec5a98a31516044bd6b6c508d2c54a60c062e3141dd7262d347aa3ec10f597a2f5b8688fd052f474f5294a0846cf54186b05a2a3162504fe53837ac42e562346027f08968c7e76b316245c62c344963e53b45562027a9013d563170b53b85a9dd023d56245ca73c83bad4adc5d1212aaf3d5330d1014f55b8d88d27e4cc76865265e524873d64ad15d9494449d21292ac42c53a22a58c5d824a501669fc5251f4e88d6885b23a86a544fcf69d60855c7d9aa759c8c8f89d112a7669314552322a5c81e4da4c5132f62a2c2759ab39089319ab304ca75672386b2c43e1a43c32d6b2114647e1e2c5325ac3457c5c296af55946d1087aa2b5868af47c5263e57ac62e15f2d23e9795f4b0afa490da8c3da2bb918a0aad17176d1156868bb68a2e7321e5789f659175dc8c4c9012e457b151622c9f5a86697258a649da82b586857ae41fd5e8d2022bd8a9f03c8b3253b8d62f9720d74f91ac62e2ec4367625a86a968219b013153e4051b7968a8c19b0113228da31f448a52e446b04fe24acd0fe8f91f37ae53a1fca4a426099a6f1469958ace3647d1b11f5c86f58d24163255052a45880a5e58c959b211258f9231bd630d11f5c880ae6362e65e2ec80b348fae51a2ec9683fcb4afa7c6d63171321dd7221b410952965a7e9ec8d4484a94a8923e96926b98a896a54ad22e8fa5e9922e8fa35764a53f23447d12236022548d5dd063615f2d4049795ebb91b45a707)))
(br 85
(br 137
(k 9 15 0x87acc8791f15f4793c345884c9630d2b64e7eb1c8890d45d1e8789945cc78f84cb1c44c5dfabb18e598a71a69d0da63aec6396618e95d1e4e2cda6b13e8b318e59a4c63a4eb112b63a9c2653945dfabb508425668bac4a49c45dbf447e2ed35693947c2b63ed38690d45d1b21a63b2c31ce234e2f0780b3423e9114eb59f8718791f23f3f8b82da2a95095ac59a5aacd1711621e9728d6246ccb8093f8fc364e12b150898facc5dc5dfa15ebb15e80a3f1713f809251de3f0d23eb369ae48f94e2bca34990f11b8fad453b1c48d1b8f883c8e1ebb08da5cbb28e3e2ed1f87d0d1a23e2955e6698e9915e44926a316a2d88d49ab64e23f1b28c47d76ad0cd2ed5f076980deafa394e4fd27151a68b8af28d2625457946b544c7cb2898ab31f5a8254f65d23e8d5c96547d320df0f2a68bc7d12bb7eb44424b547947213572d4fd5797e2ec93878af29c49d3f8892e32da655cb53f55f474f92724b3f14e2fe4b5711132cad538bf929b45689765c3c51d16a31462e5968891132e561175956912b586858a2444ab50714a34caf8384e5494591e6927e6997657d05121a657a25074fbf45f8892fd2a41c8fa22894fa8e2e14c6732cbf11a4b88b5084699c33a2d021433f10f1f3cab4204d645d2614145e72811e69a0de8ba4ce307638a116aaf05a98e6b579267114da3866ca53145e0e0f6a10d29523e4fa3447cd2a592a8c8789325ca1a1e3e4253ead0ba0be23e37d1cf74907b5ad64d24b469a1e4fd2c2bcd3349bd1f44bf5a2c5)
(br 131
(br 105
(k 8 10 0x494a0a4a45c84929170d14f91b1c0be798f83f503391e48957c5c1ee62d4cb18692514f589bd661626f0692c4df1f10140abe2ecd11fa9a2e45c6f23d164ad232b3171fa8727e24b5345e3e494993f55f214a837ac566b91261eac53792b25a7ac6c62c8d1e173151234a99b010996684ccb4fd4aaec9492d3f52a54c869fa969c49544b155e1269925c4b9bc66abc1d6b246a57170991a44898e2fa365b230909fab9498469fab94487111a4a9e52962d4e3ed1)
(k 9 15 0xd13f443e82c5087d04b54aa2e12a6923e87a345663eb968d0c3462a43cc75884ec3c2a6892c57268a5cc78f8b97bacc7b95e2971fa9851a7c87887bdc4fc7cc551c34334b587acc5a9271268d588a324d8ac79db2c121a0b14b54a88fcd42d51223e97628bf5d86925a7ed055f476894715ebb8b84ac7c31a02031c7d1b35589eeb903e9370d11731a7d6209f4dc860226b0d7bb345a9fa08938ad602d11016888b25c8791f3de4247dfaaf318cb2747eabc9f07d5788166c94a390f7ba2c7a8f5a39414a63eb505797e71448fdac8cd2b652d139b16a62e42e6822e64ac516a2e66a7e89f504a0a4b35116a52824593f4762c84589355c8f73891a2fd5954cacd1d8b0d0389fa46d1d125d89f26a94d4c44ab24d553948d34762b445c88d809625d8694b4a125a9abd435abd8b17518b5122cd28e6880fd2f1f034a5e3e6f5aa241ed0f13e9166a7451c33c95171366f66ac46690f27d6af759c6c51d6243e3e7b9175d89f2cd011274d53e5992747d8eb11625d887bdd6628c80abc95a6af74f87111f46ac4bb63c9413f018d95e4058e5dc5d9a4848fb1c518af43e568689f2bca8ca41f51a7963c945195e1bd8f176288f8c718ecd808c77b9c427e025894b8f84fb1dee9b09f35852d2e3e31dee43d768d11e5d9120d23da549f5c92b15ec794b156a15f2d19a2d4cd3886b47d0f46c043d91f087a8c3d1abb0bb28d428f8bb31ca33488f12e9f8d9593c8bb13ea313ec79687925a8925b2957b15a323))
(k 9 14 0x11f456868d28614b5356b14a189914c7ba9bf423e9d2c493568b919a9319aa72c62227454d729329dfab312b9a8957e94645e860e2257594c9014dc359a0fd4ac7d015c90d08929452a8d2a28e1b531435d94e146a5808a3adc5d8a28cfd23f012a6a70a13d51a7eaec23ca34488d2052e11f44a52a352b15a211a688871bc888de975ac7c47d9a9d11f4d59ab119a68a2ea759c6c95a1a6389d2c5660de9531c5893ab38f90d06f66acc959ea62b1d26cb0c7346023353a5888696663b2c2cd3a52562cd12a22566b90c792b463e32c658cb63b348fa22b90c746d3256b454e264224773d56a5c95a1eb1b68a35761427aaed1f09d40ab431cd151853c34c7659a434546568ad18ecb8f8ad32d4e8d14e0eec7658c7568c751ac58b230635a98a0c63bc3e1a4c48ac7d8e43462a7c13f1114b259dc7da61624fb4c23c2e51ea5698bf59c943352616a63c7ca6abea6485152e4c71574a98f1f698d343d66cb9590d27c32c86b3486ae4c614e5f93e6d43c2b52e4494b212d58b5308949e1a4366a5c83d94a458894fc844b91222d4b0d62a8c43c9f5a92721a122a77acd45a8915fd1d9ab38d83d63688a9c7a8d39591f88c24314f588ad45c8af4b58a26acd2e49589d2d67ec54f8959ea4d89f56b344f972d3598ad2644d89f56b341f55a2b546c563c9646f7)))
(br 139
(k 9 16 0x2b51f314c1083ced8a4b64e0c14690762a4c9194a1392da942da4d8a9fa58893051f08948cd6c58189f1016684fc8d7263103319112953ec58da8c4c98e13a9f18d4641c87c6c05b81d44fead11b3192716d1b4fa8d9a0fe1bd1a5b0b6879463d4ff1b60acc8795b45421e6351c0636304a3091a664a60c7e069b23e15a28f39518202a3ce53f3b6096c4c86f2cd5a519ae261326307f5994618d5f1b1462ccaf3790e6b10e5262a80a3e9b08ab1e569383b4c246954c8810cab35190321b2312581c7d15247014d9253d50d23e2cdea9d91f81cd43d4fe31d1e3d61e41e3f231034190344ebe0c747d7d155451f918f587c441b546a54684aa02996986396699103a1972469362cda6ad10f1fdea92a02c137859b344256636ab421f2b4ab044951f81a6c5190f5690d405828d0c14ae0ed34984b63f2343c44a46598953360e991498f86d2467fa89a650c41cfed35cab48689928f399295b255ea80b04c6bb)
(br 79
(k 9 14 0x1351fc9a96ac524a49e4626c295727f8dacc3043ca76a69184ec8e360fe831253fa432357890c9d35315460c649ced233158ecb0b56283f8c64d6a71b1016081f537251370966c8d6631460c050d0ad26e5e0ee4d6b67b2929aa6e4628c993046294cbf21a90a92ad13260a6e772509194b255690912725608ad14e4aa4a49526c197cada6f70a5c354614b518b38dc35826390d20e56b1d9641c25ea71b09c9732586a8c24b473f8cd24631ab58e4961acb93884a1ac128e86abc8386d9695e60a12c721286a8d8a14656982272c1929333b28e0ec5b97cac8f90d979490b72ba3c6c869ec8a94d18281113119791f91825532448fb2ba3b2da71303fb34c556909315822644948494e5b95ab44944ca129529e56c169852b34c7276c13151e2269284969e6b91b1492a262e4fe4958b3b5184457231cd42558249677270c1868c18987bcee4ad3146273096092b8891348d3b4ae4ac53d853a125ab14cd091c959a9903694a3dc959aad24a3dd6a8f1254ed239e92b0da5a5399dc95ee2f284a47578fb0536224ad33452ae47f276918feb31092e5253594789b1411eb5628f747d9a2fd829b0fe3044a98a568fb13a389554e3e0c62dab451cb6c153b4e363144258a53a3ec10f54c89aa4ecd34d4e292d3598538de630ad2267ad3315834707d9b862a8ca79fca7a9e7a2567f314d31a69918a69a9e8e3148ea6a96896ab64ac705ccd4fb578fc8d9703)
(br 73
(k 8 12 0x1333b42413646a5582f715a255324d4b198f5f92c1c2b46f2661e0de4cae47b90f5d98f2583acc304fe1fd461fd3b5d8b19bc57cfe314df3b6381b4dec120e25495ce5830d2cc12a7ab05079db1dee0e65dcac182791b58ac701f9fd6663866982b318ac73790d2ccc74ccee1ecb1962771f6383064b3b868ad24ac132c23a5a612c14a84250d4ab058f2f9584bd73251324be4b2b24b0d0b93e9320db6392b1e0ed310916d763048d17260997273161a197270de28f25424febb196379330f59865d1c8d1462d94786a563054d51d97270c10df0765b158f1315a1ea86b04de2e44752a869eac14c8c127f2927e2b4478ee5fae54a254ad0de5960bde4a19a4c94e53612ad276939278989923c478f6af95c444a895434f54c8c52b4f519b2b53824a542546d95b14f584b068f03)
(br 145
(k 9 16 0x7f23ca787b2cd3047a347f5aaec2e64a4c8bb5a8a32ec57b4e2626ccb2a2bb87c3456856a1a92a361e2d60e2644064e46c3d9624b0769b1c8f8be31c66bdc3d4cd7ba9c494f57bc24fe1eead97325424afa6466982a787acc1519faed5e27f25544fe27f2b27f257b813b35abb2c5d8af2ae7f65c963e07f659729923f0908f1fd96b51461966d2553659826cfa8123e639dd5e0954b4fecb11abb47c96be2d51f0cb5aa1219651539fc4251a29c63d3c62a1a7aad5968f1328496a445024358eafa3c0c2647b95d87c248391e65932b55d91341c41cfecb6988f8fea334c2964d6af1f92aec1fd7669c4c3f98a4d9515dc3e1a27e7f34c057d46699f6968dc94ff07091928a38f85cc95093fbdc5d85763ecd3e8f72ed321eac153c3d66314d31460ee56a35770f03fc94f624a8d5d9a6f76389b16a92aecd343c32c3d56a8495f92aed1a2ecf74da3c34c5469f0d8894f8d8b315abb28e4a27a3cd3d967f0f59a8468b99aaec264a366929425829b9285aa6ca792d92a127f65c7e06870c141d21698909830f22687a42af0fe90b4d9612583b4c87aec172955797629da613653d261ecb8681b64acd25ac124a494a7628a760b4c569821513ec3c60c7e4abb27a8f8cd3f8c10fab5468a72ec4a95a6696b1f4d812a4496d4e4dc7da6254252b54263e9b11a4a87b3ea9c8f62b2e063048994ead41c1953256aeca39073f88d5d869cbc3169f030a6d3d8b0f53b2d8e2b46391f69b2c8f9828d863a34d365c0c1967f6998e2367f19a5c996d331e9f071768da0e658852b4cb6683d64b0160c3d666f)
(k 8 13 0xa78792b7bb2c1132da1eb546aec83b4c334b99a9364698a5d829ea6f743d9632c579465da34c589837bdda70d0c543c2bd33076582e55f0769b1c10f84a5412ef743d2a630c686c6d7625641cc18698ef76590d18ac78981f5972b0cb4ac1c8698f1369820deecb12b1830f41cc689aec32e26d30c141cc61770765951314314eef710265c1d462ee2629e95bdda70d0a365865b162617f1369b1c6387d3f84ccfda611f2fd32bb28c2eca5a8cfa4d53f46e4a7f838c111f669767d1769987acc236f5434b93e88d90d9fae5324344fe527ba6c4dc6c7aa8d6a2cc2d67f2909b9f8b952bde4a1325acf45a9330d21e25636f52d2948a334c37a6def2560c0e7687)))))))
(br 129
(k 9 14 0x15a4ab3434d5a5290d13d26d2afd6088cbf50d1f64dcf491a1ecb5a887bec87b2c92ca446e7e3053fa393f43e473d66a9c528fd27b0d4a9134644fe268cc742b6532508923e8e9fc348ea1e919638389b9f844cfd0784cf56a0b5136a58690729551929c4524f20da9992884a042f8da995a84d9e54aad13f8693f545299292310f3f9e899c34a8c9457ecb3d83a559abb125568475829509f3068e53a961a14e4c9f641cfb5c95f29c9986d948c8a786a940fb32ebb1932836c8cb341d7234c48d3b9ea527b065d8e1e4f89b2ee7e6d13e49acc1f6773ca955b256683692a3ed121829fcf4658cc744093fae86d508349ec6d2351d4ac9460a7e4fe362ecc1998c146cfb2eccba3c356ab10cb4ee3244d074589b1464cd365dc6445977138b899a8f07849071628993b2ab4751a7c4ee2e9babc83afdf629411691a6b34bf0c12256a2ee2e19645a7cbf99c4c0a34f923132fd122249ba6d4a51d3b29b334dd82fb7e8911624aa3483a7ecd0a5669542c4a6a0f134684597e4dca59a810fb8997e25281668a558ab64a09b9ba7ea71132c69a2bc1474d3da2eb2b526e0ff3b4e41fe772da3bec659363056a4b4c17d896a7eaf9fc8f07566a7d163ec4490234a2d7f338685891b9bad52523646e8efb1135a8899a44f91b58a45f6892124263616acd44c5a913095dcfc1f6814de5226efb2da8b19aa7a693322cbb0819bbeebe2d5093ee8e21efb0d228d62b59db041175317f3b928cb2bf134ed6a24a452fe124cc4aced477dc1c4d8bb65a4a1964fd776327f595a96327f595383f95f5f7dc8e7ac5)
(br 139
(k 8 15 0xd3868d37ec7c22da62bca334df71511a176a58682a972950d353976a57e91b3ec4aaedeac11133ed4e3ee2a08d8aab491bd50d254a090d3d51aa315a7ec8452a4a8aa1b2f0a6a25fa27e0d73f8fa261b135dad41571346cfb5385a94b0d24a4bd4aad1825447586883d452992a549192260a8246bd576cd10f5195e292a38d824a86a54cd46c8d76093d6d126b0c15fa668b15156e7e999465048d57aac3f5074a8fd43502bb8987ea24812a63349557a5ebb1761fc9f4bcc6454b9304a52248d2de18eb72f2b691a7d471b29a528fd335828ac3df6c50a389a366984a95b153345291346d6b0d3d57610619ac149c3c49abc112c5173152b653e470d252f58d91587a8c6692d0c71b869297aa2abb19a8ab4df6b1)
(k 9 15 0xd3091a55ea27af524a48dea950897aac492a7b0714238a9a56a3b135aaec13d53c4dfa095878a78dbd5821ea43e4ab12329f8cb1eb1b87a9d9ab322a09ebd636bb29a22e2a91b2d6a46c226368b2b58a1eb1b48c32d1b53acd9a27a9514eb914e2371f5dad44497e4f8a515e5a9065597e8945b16262d44588b96b1422d8a32cbb5aab4659a62accb629332668b5db360e2b4fd146459a64cd3b7e8d356c545387ac6caf58887a5f1b14387a5e8b5dad42929ea557658b34112912e4a52ecaf968a57e93d164b9668a312656abd3e173070b9969ea3d5fa8922a83912811025c8fd4b512a545b15f72116a919a60b53f916cb048a0cab6682c5533f22d6abb116d399851a64b519627f3d4591b518b933454ab5a6a70b5578cd2d54629da6b1055ad55e2d52725a60ccd1b5189f9eca530449a2429a6944982bf45b145795748c45b4e5e46c46d6a778f8a51564cb3444b142b532245122b4368b12fa248e9c552b59faee2626448c97889a3a8d622474f4bd76043a2e5f1315f2325e4bcbf44d23a3a8d8b1b1764dd2f58b4c5694a5a99a27c7f60823d9b474bc2959a13d6b4f5d92d051a256a28d4b1b13e5d84f8cd319949ba54fec109f52b4d6217e2788946cc13b91b162c14fa8c2fe36968b11627705b195629f609fc1d53e41cfe3057e8b62ccdf70d))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 120 (by decide) [107] [106] (by decide) OMA.W315FirstRed.r_bits120 OMA.W315FirstRed.b_bits120
      OMA.W315FirstRed.closed120 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
