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
(br 126
(k 5 7 0x4ac89c4422e5e99c3449e2652c1bd5f2f4ce1b41038d0481a2f613485fc0cfa23e9dd854b25)
(k 7 11 0x5b60f2307d81c7c3dcfb1113f49c84d2cfe24e40e9684ab5461034e9a70744440d3b0999c9426c65a2e562468fa576d368aba67794e8579965d179958579ef2bb6d355b1508b9f8a730ccb0de47b4cda3ec95a2c4ad5f4b256f73f849c24a7ab95752d465341c6821bccf1fc576768fb09a45866aa514165c249d87f23ccf65cc6670d))
(br 103
(k 7 13 0x8da6c52d378da2c2fe4a4550d4b6b23f50d1ef2d8889ba032d4450d257151035197f25a682fe7e2fe072508b9f88b12535a8e072d04dd3153a8cea236a3928a39d89bc6d170db29a441d099290724b099684dcfc45cae2a46d157e8af28c4fd337da2e1b2f057a064fd367d9288f23699a7e9b28e5a23c2127f99a6c47a8e1ab1)
(br 82
(k 7 13 0x22686a2c9abec969314b61ad1296898d1518a346d035fc94969fa888a67d87bcb4fa2a32d6890317e7f17eaf2064b5a2a39288f2bc7f3dd177708b0fb99b4d3621afb22c22e6d22e459a65a1a46d0db2d86b454624c8b57cbc147179683fbee1a17451c3426cfe7d92ac4494ee40c88ccd36418a32228d85d819334dd469b3f8819bc519fd16c3)
(br 54
(k 7 12 0xab109345573f1034fcbf848ab68cc48aa5a4b6222227d2d444e5ad1256a7a69351a32d10d3ecb5345573f0d19685d86cc6ca6907323d961f6848fb86b4d26435171dc9d9f68724d472f0a7a68bf14f4d868bf28e5ab12061fd9614e75489354b496cc4292773aa4497a1d46c3)
(br 131
(k 7 11 0xaf0c356cfc30d5a4ccb530e9b2b22e49cd32be5634caf9f94d2c451b0e0725061c947f4ecd461865956619dd119986b15e69a6c49b2d2226c58b2cfe0d6d130c1dc6b19d564dc5c5fc0d472d06f478a330ce21bcb528d2a2c50325e48b4caf29624562618bf1fc8f34a8e4a1bc4d9fc48abd970d)
(k 7 11 0x1331fd3a56c942c62e28d134ac9fc961268cb44d94e1dd1f5188da5aa325ed34786929ab13fc3416b2ba68a72bccb10d4aed29b1a69328e5e2930d5892d4bc69885519114b4ff1710e1fd373f1a6214cb3fcad864fc47c3498a262be1a8b13f9788b61ab45195624a8561afc888af32e5e588a727e871fc8b61cac8715))))))
(br 124
(br 81
(k 7 13 0x44d275253b26693c44af22a4f61233cbf8895e4f2662be46630a5cbc97cce4a3ecd121b0991884cc4a5a7725212fb939dc9b93b42492c565e45511938f749d2f11249d2f56abe268b24b031fa52d33869338a8939fcbf88a0625f0d28f2557c5c4d9273ba668b881a6d4e26cab0d245e6233d8c4f51a569fb512629d1033dbdda31f)
(br 87
(k 7 11 0xad28e7bc8c2b627270934686f3ed02414f745cac899133ea124d53d24c935708abec86a2aa795a062569326e2e3ecd332c9b3b92332d3b0ad498bf3dd1e53cacc620a7dc9c4560a7bcad167f1151064d9163cc365e29c53c7c4dc960a4943ecad7e2569307d9ea04a722e26fd)
(k 7 11 0x24c5b94e4d51516f4b15747d6e53cf6667f24e8991544e768b11355a760b699aae3ef711f989fa256a72fe6a2973392c0c30d4a26c4997c4f499a7f0d1f5367f588854445f14f959154164e8b9bc4acda7e886d248aa1acb446668f5586723d112570312b36837c3515999fa4592329f2b3fb2d4ed3)))
(br 104
(br 81
(br 129
(k 6 8 0x7e8a54c61a244a512365969a4a585f296cf9291f276cf86a34294fe22e92ccd375fb0c46cfe678acc6e3e7b)
(k 7 12 0x83c95132cf271079aa0a86d5c3f62e22d1b1fabf89d244960e3f5018da2611b31916691de1b3b0b6424a3a5f0d41d133482fe770748c14a8fa799f1b44cc6425070a597c34ee0d286a26a521a89cc446b3d1614b0fec34bd41adc351302fe5e931a48da58bf55c1e2f2d10e2265b3d8f71a64b50d7ba767b21a82a6c9894b1b3183deb67b26c34a6252aacee294a0aae2f1f))
(k 7 10 0x2fe06c30438df2d40d86ad0ad1fa7b81a9c47e3645aac22c7f829ee81842a3c414fd3d94a9b5683d9172d20e8ba4c2633d3cc7d5621286cbc52c7c4352548d31a789b8fc0d4ed301ac958da6d0a2ac226369b8f83da9c23e7b82a6e06b5))
(br 129
(br 88
(k 6 9 0x13915b2947c3f845e9291579012026d51cb429cfe48c53c7c53b3d46578acce436d356b0d12657896d245299f5d435224cc52d3d3b52d462d448d5e5360e106af67a45021367f29c5387b4dad52b25)
(br 97
(k 5 9 0xa709d295164ac22d4a7f4d94f0514a4353153bdcbf14b4dca54c4fe7f8435254c4d74b46d7ea3)
(br 70
(k 6 8 0x2bc53d4e57c945395f0d14e26d6a9520e51e1a53e4a19f25b393141c45e0f2d15a83c9453e462f95f0da5a8c247011172d10996c355e0f695cd54ef7)
(k 7 11 0x4ac948b5ba7445abc4aa9cb505fcdc98a474f8d8a7b3d0720ea7c8e96a30915784dc94cb4e9254254624c8496aa329cda1bca72d52a44498c6c28d4a67c9433e4a2dccf8dc351613a48abc65a9c95a4c3e94e5aa6c4d896a5636a3096c3512988af529254ad9e8bbb9a40feb54d8829b4fd12ab55389112392a1a205238fc144b50d48bdd5e52c09d4dc8d2aa7172b52363fccfa5c24b9a2d467b))))
(br 134
(br 69
(br 87
(k 7 11 0x27f2d14a12da5a8e2b17102349474689ecfc7b94f4f157473d917448f751d4a53cfb67c6c565728a91313c5d1222e5125299e79a385299f2d7bcac7da7e24d123f43789eb5106a38a8fd28d4a3ed9f2f)
(k 7 13 0x33d170f7af8ad234a3a78ad8a9470fe23def4f528ad2acb79f99f2d19e8b88999eb7266ab2bea794f4be2a67a8e5a11e3f99ea30fe67ade76691a645c8ba5e8914613e5ea5999ee03494a4f99aae7e679dc296a39788ba6ea33fa7e67a4c998a72b5ee1b469a9c99ab40adacbde2ab59784f4f52f3dd9ecb))
(br 59
(k 7 12 0x196b7156f702447f838f69b5889b5693317c99c943f53392a7556d30f646a460cf46c26ae17c4953acf224a53f8bf1372f7e87da0c9b06383b2c1348d589ee4fd7e7b48abc28333558a0c8c3f95f5ba592f20f17075075ad9165b2384897a2e2c52f99a946991f4cd570713669aae14b014b4a0c5e9624a3acb6121566911eb14be67233091748c57cbc97ccdf60a596ccd86a3)
(k 7 13 0x13b32d3a7f0a76588fa56cb5abdc3f926266cb24d5a32d1f558cb53b4ca4889a08bfb68fb0bf95a7e8b9fc53d5c3ed1744bf44ead4d229d572b4b50f69dac847c544993665c1c929f67b48abc29cfe7b8cb1371b196f75a91147c7d94e47d6a6316a4cd5749a2297d9c5a94e47c93978ad87f91a24a5c1e831751847aac1fe2ea33ec4cd17559bc65a9da695)))
(k 7 10 0x116ab12565a9c658cb3f823e2acb2adee22265c54cf45ad405d3fa6d621170520f412c5561b465c241b48d65c554ed302c63f15156fd699251225ac54fd5787f136b512d1b55653b4c46883a364a23e46e228d8a8a5c1c8dafc22433c1e82ab96a8d2a4045a947150ad9f94a29ea38abf4989fa89cb43ed464fe27110fd7da261468d1fb2f5292f1f6a38aabd1717))))))
(br 129
(br 130
(br 101
(k 7 10 0x25c4b91f4ea9c40a4213a92ca56aaf11f5a94e51bfc2556a23e7fcc492a3f234eadc98a4a2b6269184ecc457947238f92b1f24ad3145d3c459314ea9e8e9f091bd5314496a1fc1746998a2c44a7d3a131a7bdd2ec307d4f81f53eb929d2e2254628c4acf6970fa86a556a2bca71a486a4a4963e2bca7959ec8fa4a7ea7d3acf)
(br 81
(br 103
(k 5 7 0x1fb1f21a98a4a2fd0fa1a2c8f8912564b4b1a244868d654f8684aafe4b1b)
(k 7 13 0x84a4a9f30c6188b262894fc5c96a6292bfc568a6c5e5a22f2d27491a2ead989232467b14f91a964a7f0c31ed5a2467f9ed3aa7131899312964a276a1cc62e930af16a53bfcf6589134c53761ca456a729491b0d149889a2d3f4d14e68c8e1a2dd4f3fc45a129f98d1c346769189f1fe4dd3ef58dbdc4993e2dc98a474b3d8529f248cf7251f2fd4da371f))
(br 91
(k 6 10 0x1090f6d10774895a27d12679f28b0fd4963e9b01de8e7b224cf458448f71f4dad43d84267e24b43679ec92be51647c8fbe53646c7b26c44a2d869d)
(br 86
(k 7 11 0xa71133da5c2d87316e363da7c296bb94a2d5ea84c6d3e8b0b513a5a9258fbfcf645d310b240c945796b1f4fa6c424da1ec496569f6989f1ecf95787c9f5174253a9309b3f9134c47b4589b5a889a4c92c2445cc53ac3)
(k 6 11 0x1dc53cac53a6c89a4ad31213e8a786abcb5053b3d161166894b533e5262958608945c6d3e26c4dbfca99f29333c89b0cce49422d2e6193eb90ff33d3aa71a24f99eaf1864dad4f6fd)))))
(br 139
(br 81
(br 126
(k 6 10 0x1a4245f69f1374f9861366324c7d93345a7c496969c89b99b0eeea50bfa99861acfb4fc1c8d91624a8b20229491929aea64e480a4a6b24a7aa0d3ecf0aaccd374ee4215e4e9a4a59ca4af9)
(k 7 11 0x8b4245f94eaec6c4054a91a62679012136d83a3433d1a0d7074f82fc1d869d11a1174d0ad5f88d80c6e6211b36d3436ab652f50cf19e6b26ca8a9707236d1468a8a3f310fe49a3ea55692341ca53e4cf14e48d344dbfd3b2512552a4626c1ad3f4b8399e4949ccc48f91f92c8c3464acf0469ae764dc1eda06b9dc1c8389b8fd3d1b4893b1ac91a6c92c6dff2d))
(k 7 12 0x57a4c9291396861a7c8b2029b8d82bcd67da4c486024a97e9b83a144593623f2144da61164997c4f93649c1c4dbe4485a6a5928bf2c5eaad116499364888fa6c8b5a8c30bf67a2c7ca6d3a2c5ea22c9b1134598630c8d4da765ab706f4d867499865b88322cb719e83a4c9b16e83a7cc3136538ce5ba0ef99085691283a7c4f95e930f95687cabc9f44a2e2630c4f95e9320e5ba6c27d122a59e7ca2d7efd))
(br 127
(k 7 10 0x147330cf65c248992b889311522473151d359644d298db0c56853c6e9a1871b9685897e51c6e52f525622733226c39684ed473307b32d9e7cc7c0ea9747cf665cae42146b514e519ec1eccb95b0e52fd089a74f6698ad13a48ccf4aa9ca6a7d9632cb715a3d9f252ac42a54b212fd3619e95276771f23d94aad19e9dafc968f613754b0d4a14b337ca6d4725)
(br 145
(br 81
(k 7 13 0x1010fb7bd3447c61c1eb22130780a346787b948c352a74948369a3599c8acce6ba568f714e68c0529a6bd43453a56833da28d0f69d8095325061a751b424fe4f86b32d5e274b713a9f9989d8c19ee9f25186539a34d809258f8793441d94735c6c468f2cb67c3433e0e8895f53d3b33e4a2967b083d2cd6cf84835a7d860f6af47c35b3da32d)
(br 101
(k 7 9 0x3fa6c971d45392ecf14e4f867ad52a19ea710a4894d4b5529f24a33d5f9aa5aaf5898c4952d4a867aa42a69a56a5a7f136468aea4a6348abd632915e24a9d2bd4e1fca725d860f67f24aaf5b848abc9729d9e79)
(k 6 10 0x11b4f88da5c9f61a144951b6985493aa727d86ad0d13598615a5ac7c2d52a7f4d94e24a511a6634f883a22b13dc83a5a86c855e7b19e5789d6189092b0f27e9f47c2792a9d24224ab18fabd36b7)))
(br 124
(k 7 10 0x1ec848711ed3e2759e2149d61c1c4e8fb93a3ea3242485864ac2354e3ec7d9ecb15f13a6f6196e2b4a32769d4f84e946b78f81f596a916e9097e9d11a4ea8d9f2523e4ee2618699c4e221969d99f4f256c311633d3b339085193ab7146cf13e67cee4afd)
(br 136
(br 103
(k 6 8 0x53ac47b84fb2d627d1162fcfb25196162cb959212fca392cb44ed3e5fbf4579260b5a3a559646c5aced4632cb724e9da8ea7a8c4a9ed170d)
(br 97
(k 7 9 0x4ce4a1f6a31eeeea50bf9989fa3c1c44e5b3f1465f89727e6d13e5faa6264844fc4c45afe664fc7d9fc45afc8d93f4ddf69f7b89717c658b1959f67f2423edee89a7e8f4d26e4967e116a38787d244892957f29)
(k 7 10 0xb122c569faa6a7e28caf83bec1f6a33f896c255f470a3998fd4d52da38a50f73f25a92c1c86a6a4cd0996a4a51af892c4c7dbdc4962646cfb7ba66631965396a28df6484f744d1747a69253f45f925899ef3f24251e263edef4d1465f925899ef079da7c86a4a29c589464cd471b522fb1465888b89ad69a424b53ee0eb7)))
(k 6 10 0x116498a95f87dabca73dbf42448d57892a2d3a58adc5794e548fd25ca72a4a98f69d908b729d2a1eaa712548abd62cb1164497e83907968a5c7dea41d1f7e81c51ad12fe4aa3)))))))
(br 105
(br 127
(br 104
(k 5 7 0x9f23e3625e0ea920e47c9d7eaac558fd495363f455937253b8fd07b4dc950aad)
(br 124
(k 6 9 0x1070a69f642cb07d90a67110a3888fb65c54889571fc4d957334789b27a0fb3d99aad0a234691368513b27666775184fac43eaaca30faa965c94266a329422214c4f42a2666ab8985193ab92964afd)
(k 7 9 0x12d0ab83c9427e7a26e4b1112f15b254fbec46d074295ac30ee51861a6c3b87761a8d521fa770f6418fd494eea324aad4f83eac4ab1362827d55aa423e7da09157d87d2464a9f65c842b53623ead266853f5562b45694afd10b1b4f849682ab29a56a4a41c359372323e35d3e5aa92769687dd3515888772b64a244a57ea7d4717)))
(br 139
(k 7 12 0x13f1544c8ac6c27485559165ad2f4f925223157dab45395a2bd1229caf27e2a27d4a0534fa242bcad4fa944f8ab4295ef989bf442a768f842b444b51f9c836aae224cdfa891164490942ab53e3e55e51c912e494a94f91fa1fa7f9d89f8883fa7d5f157da8c498a92b5361bc10a33d2cdf1f558871f65f236889fc55c7d4611a4898c51d537e85c9dc8551aac909469596d7da4d5f07)
(br 131
(br 124
(k 6 8 0x256c324a4f4fd47aac23e7e97a4c518fb439261528723d8655c4428c93589521bd56cb063416464aca6a0b2f4992b48d56af)
(k 7 10 0x25e55c9423eab3ec8c6193330e222ac1de5b2508f5590e4ac244cd1ec391c347d817e5efb4988f42499aa67d5587110f2f6189b0be5794147aac2fb0e46a912f4991325693578932b58627e7b30c1be3e57d4d5623c5495a970691de5a17dea8fa8c0be80bd51e28c3da5e3eab1461225198c909dd533dabe46d1))
(br 125
(k 7 10 0xa34fd2621e5e8b052cbd2610f3f61aa4a3a7e4fc5193f97946be1f48a94aa94391b0a39b8859fb0c1f47b9b66b47a69150933689fcd5213eac48aaa44ce1a44d259f892a7aa69f48990ab6769f1474ee4a12657c365e0fe909eca3a8c86851c267b2f8891514657cec4866e45492c4e8e9f03a90f3d8493386cbd96f9)
(br 123
(k 7 10 0xa368cb44d53e68c2486be43d64627e57051f23d4a38aa1a3d44f8f545a8e0b2f0ab9588a92b86cbc45656ab7cb2c2acc315652a2e1a25f0d7c93b07d8f8f547aacc354886a3eab10d20e673b048a126d1ec7d9e844aad3b86c4d3f11)
(br 124
(k 7 9 0x31abd2b24a6892f4950a27c42b455ea309f428a722cc311f338683a91a3eabc9788b30d722ac9f3ea167b110a522622256c32ad0a27c4fc94a713b4f956d157bf45395e4cca74f8929334969a7e8a71f67a9fa389ea7c849b44fa8c4fcce5ecb)
(k 7 10 0xd1212ad21a23e5793ea368c94296aba9e1acb0a7658a714efd2b4af14ecb4f8cb2b52530e1a1ecaf4bc2263e9f13e2bd12fd13ead68c144be1a2acc3548ab92299885112597e88529d0927b3336cac6187d99c8430ca7ad8a4a9a6d2944ec8b34a2666505258fc353f11)))))))
(br 101
(br 124
(br 87
(k 6 9 0x12b14b84c8c8f8ab33e56f70770fa6391c3c28e6e878a397a46fb06322cf65b89723c89558851124090aad1f48d24a15a85849253ed5d3f13)
(br 81
(k 7 10 0x4f484c7c43cbc619374cd1625e6d10538ab6129f2468493b4253e44d0997bec4c4f26192f7d84f27ccf99897a3f3d2461b63f0d84c1c234ad928c3a59254f612ff06311a56cc54e1e5f65447918d862830d4f61228699b0c98b3d170f11f18667cf454c366630c9ebfe26f7)
(br 75
(k 7 10 0x434dead0dea923eab27c13d0e619565441f67b094fc4c15b05105459533b49889a7aa96184f66684aa49ea8622c7942656a767830e0a4ad8c8292b510568db3d9893d3e9e40951e6bf2b9ec25570f099d353d1d495b3d5256886ccc8790d67cad56f7)
(k 6 11 0xde9327c37b3c33d264fbec4359e89a2c246ff2123eaac338fec313199a12cf4d9510c64f55709478550f33125f0949889b0c5365e908793f67acf45c3c0fb3d5591315667cad1e27b1333d16f7))))
(br 134
(k 7 12 0x29a9713346d9efb1339695f0710e23d566185aa54a967bdc4999e6182aea6a7031d4cf667ad4c37b8af28c51ad4c3838af10f4584fab5473115a1ed6a61a5e2705097ccd2e1fc8751850612a3212af31843a8c67ccc578afa0c24f24cd1b1279793ea31223babdf613ea3047d015a94f570f74b4088d2053eaf8983ca5c7f1868f0c3478c33fcac1fc8f5498c9996e4244a92eb5679de1f23)
(br 144
(br 79
(k 6 9 0x48c46d8699a5c92986a324a91abc19e8b46c7e8faaf88bec51d33a68af91c4c9189d1f692c6d46ff)
(k 7 10 0x266a0aac89a1ea70ff5587faadf6414ff43d2553a74a320e7fa1e7b8f724aff24b0fae88d9ee67c45232ca3dd1b2ebfe7ab5030d2e7d558fb43d264cd0f3ec48c459e1870714657bec1f5561fd870f91833ce6811ee4a98c1dd414aaac6199e30e369b28dfea90b74bdf68787b15ac31261f49d2b5870f82851c150f22297bed9e8b))
(br 149
(k 7 11 0x19ea71ee87aac43d2633cff2830f5592f3dd0f3fd4e9d10f9e853c4e0a91831c3cf76793d10739c6cf77fad44152e2132357899a5caf899fe9f21e07324d63274cc979630f0711d52f1388889abc3b91e4b986212b167c3e4619e7f13d3699f0f15667bddfea9)
(k 6 10 0x10f25a3ecda3eaac4ce0ec3051c1ea620e879f56204f3e92249cbc48887d0d333eac622cf15e8d87f25c28d6261ca48d98e0e33c2c59e771461f5626387c8c48d524b9235790930d460cf8dc45f69f)))))
(br 125
(br 81
(br 124
(k 7 11 0x89a672510da3c9d0f12722f3909d49cbe1a24f4d8a82757ea592d24438929ac7f4f892a7cbf4bd260ad49afc568f67f28e56a7e4e3fc9f9987f10d4593a4e6ba56a4e1f3b1093f92f4253e27b097f93315a8b4d484cf61f1126e9389320e93a7e7615b2791844e9a9d2b4750f73b979412ba56c9492c562eaf)
(br 139
(br 138
(k 6 10 0x5d56f8dd3449cd26192746d3efd14d3f64e9313e1ac458fd549fcd2494bf13a9f15b0f49cec4594f8dc44938f24587f4de36f51564991a1562252741688932968d9fc5be7646d4b9b89d9a9ad3eaf)
(k 7 11 0x1474a424e5e349474fbf42797248c3424cd12966d94bd48da224bd1b4461a1272f505fa237110a59b69a7eca48dcd5eb5b15e52d262aca5a4c7ab465246e8e1ea57ca43f525a5a4eee27c929629ac9ca09630f0fd495260cef561d2c88845ca5357ac6eb6a507ad364e4444fabcf58dc8c3d69627c9abd63707))
(k 7 10 0xd11dc3fcec2830946e1a68bd40ee573dda2af236455ee3de7613b868514066aa50d62034d7bb455e2370d2127bb45ea9f14d42bfc4bcf746c49a353e1b49f0c31ee9f48cf4ad13b27e6e2965efd908af14d9d93b97bdc11689a7cbfa3a5e53523a7c6e1b11)))
(br 87
(br 73
(k 7 9 0x90bf425e2fcf73f45953110b79393b4ad273f84ea7b072dc3a93d45676ad90907116b713d9dab61ef911a2452183883c95152748785f456970d5b87c94a8ac855a19e52a9b2f089a093e5b11214ccf2965e5ba2dfb17)
(k 7 11 0x8bb447ba2e0a52ec84f767a2c3dc87a0ef9558f907d4f9162a68711679cc7c8fd8b88b55c4c3e4d14856e3d9178d94e2dd9e2dc8aa7a850854fad5572319e21a484fa9f3d84fc54689f33d1f28d4356e09f33e4297c448989dab2cf97c5dfa83))
(br 84
(k 7 11 0x39aac930f783a4a4e8f504faae4667c6c67a6624cc3878ab27cc37b8c32ac4d86945b3e37119ea140cf3f49830e7e8d9fc4d9153d5864999c7a94a4ec9367a2e2e22d0f0f54292f4588733cab24cc333cfc2fe2a1fc8b26d4a25e8b26d9f1b88bf44fa2248c4ee66f94d88d9517ba1c94bd5864452f455070fe4353d87be526ad)
(k 7 11 0x2ae4e4ce4af904fbfd175582e50b177e88bb0c771278b92743df2935bd2449845aadfa48c4fc4c4fa1e1fd330fb0f7ca4d5a13649c3c454cf8ba2d6f3b091c5d0f5b91b22a26cc38d89f7ec5d0a1367f3dc2dd9e8b9d855936d12370d16e46c8b8a88b94c5dea09b2ae7a3de1a950ab16290d34cf1867f8d93d43430cfb357ba7c5387f2430f5b9564bd151ed3e27a7aa9c1f50a9f67a2e22b5))))
(br 97
(br 136
(br 84
(k 7 11 0xfe3e50a3ea6c214a34d8a355bfca688745956f7033c3c974d828e4a8510e7155c1c7b90f4d90f3dd57230871f451a15562b4bf45c4c3f8bf10f134b9161367f116ad17e7187cac1b55a2fce2868439b47d10e7126a3de9a857a81c52e8722e271b)
(k 7 10 0x28c958ab99a5cf7042ac4a5958ff26713226f7558ff48c3ddfe5fc4d46f92362271b10aab7b8934cd1b2ac9591355a152e22e5fccd13226f707bccd134487accd1342aac868adc36271b51a7c3e66611eb5294ad9590d7b89f97c42a3c3e48b956895192e9f10d5192256afe268b))
(br 122
(k 7 11 0x10f1ee14a44a8cb54f86d0fe38a8c0da71175468968c6c26a86ccd2e2670d23699b454625c51b445193d4295aa9878a314642a7ea915243c8da7d46d17bc8c8d8fd41c94c6c8dcad5211a42c6cfd10a7eaa5a2ff25a8390f568a4c3c8b7e84bd170f16282c6d6a25e295fa26cab83ccc9b9372969b95ede5253750e664c4ff454fe538bfadc6d4717)
(br 150
(k 7 12 0xa30a38681c54a56912a368c1424d2e51813c3d9567751b44a912e55c34c6cab51a7e470727e4051326b074f8ad28c83a369f688d1052a8cad688712b53f1b82bdc2dcad4595226cab28ea78ab2feb71b05fcbcfd41e660a5569129f2fe971351c5c8d9ee4b8a59dc55a148dc5d4625cf705fa153e4b87f4dc6c8d93652d1b2469b8ba8d52ff)
(br 73
(k 6 8 0x4bcac7c84bbe48b2a6570f082bf52e1054fbe42945fbe697175182b69b0f24a43dfa75112434fd5697f1716e5690f51c151713)
(k 7 11 0x52e2ea321af707f28c9b3461e22a928977e8939ee9f51c4c8a92b7ec3df21258ac3c8aa26fd8b8a6a371504bc6e4295bf44d8d1136a9879172ac55936a98d93346d47257f90720e87c947bc544d89b8d89b46c28e4aab1075593617c92a6e36a990828ab44daa5a2ff24a7ba1e24292aad231254e92f2b8381573d7ba749724a54c55a7e7aa389be6ae85)))))
(br 137
(br 81
(br 104
(k 7 11 0x15655cf73dc7c5582b50a633dabc4ea1247e5a1ec6b579ee9f04398c8b34857a2cf617e5590f439a45fa4c5591f19cf6afa98418e2a52548921a7ea453f0513e494fd0f75fcecd21124eafc45a124ea7d262128727c21c35d7e7a7ea9ab742879294891563da7484a155ef9276869073f41ad3f4d96a4e3e449afc22556224f949abc0b72d3892520b2d348af35a7e9717)
(br 124
(k 7 12 0x7b93a9f15a5f8bf2b4ce4e856a7d5f2509d3595a2761a9390d0bf49bf525125b78cf3b1397ea4b1fa594b57c5c578af3da9c8b9394f89f15aaf358af2fc9f3d95343492a741b52627d0aad55c244fa1e5f83dd0f9dcf44966284ab50a2969f2770f0b2878fd0d325a5a12bf498892673d212ad1eebf88893a968d2fc22e49c9dfa89109a393b4fa5e8bab55e8b)
(k 7 9 0x9522c7e8fd4b66692a7c2bd6b230b54952a2d5254fbfc97a4a2b44495e8fad45297f2582853aa44894a9296a9f141534b28b88c3423cbf4588b295074f856d6c45d361a14aad2227e88ba6a2427d5707968498594fa244fab44f827cdb4d49afca0aae4e27c7e89f5f838a7d5aa520a4cd398684b69a9f7ea249d8ab1fe5493e6b96c1e9717)))
(br 87
(k 6 8 0x17f0d3e51b1174489d7c9a2b7096c15a24862e494214fb3d7cc1c8689f2a6ae27a929f64227d0d5ac4447c8968a222b68923f3f8b849c9d0f116851a28bc7df2fd)
(br 75
(k 7 11 0x2143fcf942c1c3fd054f89ca371f24da2045cc47d2a7099ea1454e1e937cab417242a7dfe04f27d3999a1468c7df2fd12d13f95cf52a868b1548849b4459f48fc347fa3efd7c83dad48b15b0912d84a148f8f7429f53f11)
(k 6 11 0x3443e55a0ad34672f9339270f1077cbdc45cd133895bfc86c45eeb513f345fe3f48510a8f24e1e41d117baa42256e568a517e44cfdfa24e0a13f43d26ad10a49bf5f2056c267e44ad6228b))))
(br 141
(br 81
(br 139
(k 7 12 0x1014c492a1456d4a4359e0fea568abd1125e91854c469a5466a29b2f0be68a3662f510a2549f968858084fceca785b4fa472d928b529c48e92536629f7abfc23e02338d12a4fe2a4235a254c94b91595864695091b088f48eb2a0d6e5a4047e9598a9fc5493e0d29f235a32d42831d0492a5a690d622a5314b233fa7d5e27c235a24fd6c689fa46c05eb07)
(k 7 10 0x43d0713d87a0e45aac87a0ecf2627a9094950583a7c8896a0ff98ad488a9d524ecaa9fab51ff254f857c151145c84679ea5787a98e1e24a8f14aaf4f834ad43496a9f29a3d50f528af67a2e0a2fc6798c2e4f55aa7c5299e8b88c3454e0e33c578cf7ba1e6321e2159e18d5f5315e429ea5665a4b51525b017ba7e4616f2f15396956690579eb5322dee7b1ea23cd21ea8925486a44ad7ba7e0ad1))
(br 145
(k 6 8 0x6912a4fa143449f3989f7bad426c9fa1c9f428f747aa4429528689ebd5a22153f3453e9722e1368522e3dcfa8f5487b23da21ee7b2153eaf)
(k 7 11 0x41495c442249795bfc458f75a8854b882c1c88bdd5e01f53e225a30757c14539ea7bc44e753057b460a2569519ea9095346a7058789fb4439895504b14bcadfe0cf5488f5a99c8b08b67abe2f4315327aa9047ad48b86bde228b82153a4f56a953443887d2c50a2573d47aa45493a4b8530a67342a7dff33)))
(br 81
(k 7 11 0x10141cf920f0d12d869f27f8a987c9427492ab5f21314b5413c94147c1e1b0913e42483bdd5241e1ab519e2bc1ad5f41a58a1c7d337f888a4a4451f5b87c5c4e8d22af0d8f9ea28234a3ccf1ea34a7e5a25a89578ad11e448e256d0c7ace434c961ed1)
(k 7 11 0x4ea7c0f97f8d14fcce0e9729a3465a3456a1a27b21642af0f56892a29a9ea0e8523d521f239ab49e9f23987c96ceeb74e91f3d47ca145493d7cc446893d47ca77cab52e1628513ab72b68f57c3c87a124f4f58887ac3c23d527c840552634fccc1d65a1528f2766b090f50fb3547ad60ef7))))))))))
(br 122
(br 129
(br 103
(br 101
(k 6 9 0x2542c69ab593c1451a13291665793e1f56225aa316b0525ab1938b12d44e52d51abd1a2bd6f2315e588a32c50a11653a8d1a2c499a02a1a8cf75a8c106d5396a5198c5aca52b1d)
(br 81
(br 157
(k 6 9 0x24a1c48d528f22dda32312558ca47e8d63f53e20499a5aa8cc46b4696317045acd1a24a4cacc8b528f75a8b7294b5688a7ce494c944b897b3d0d2b1d)
(k 7 10 0x4b6871f14e4ac9cff0fd8fca493a1e494a7a6a99bf42bd0e2e8b22e47672294d111696a564a26a949b49ab349a87ba1c74e24e53112b2d16a4aca56e47d1d4a487a2e8b27226b312064a5b117838b525ab1929ad1a0832928911a6b96c5c8fca4458b568883404a736c75fb4b))
(k 7 10 0x2cc8b4aad4bf15ecd1661eeb35a92b2524692341bec7d9ed5f070958e2a50f61ee6aa7499054743dcd45296b43095539435a9c516c1060a9cb3a58599ff254d453ca59a5fbf49d8a7254f645c8ea52937d84a59a9920a4a59aa722e202b58e91d94a5516b7)))
(br 123
(k 7 10 0x28c47d09569829312755e568f9358da7c8db0c5192b3ec5fced823eca32564c52b9db047d92ba3a771b4f81ee7ec129ecb262a7c6d871d07b6993b5191f2bc66a7d822ccfb0f71f2bc7da7e0e49d350a3a4a6eaf8dc8c15b393063e34ca304b9ada6c1152cb8e846a8c28e52296a7cc63a2ccc332ca396aa4598b551d0e36ff)
(br 128
(br 139
(br 141
(k 6 8 0x17e8b16a9b09f35a8c5797e618b515e5fbf47f4d86b23a7f519942d56e475826694b335fa4dd46a7)
(k 7 10 0x10f2d491846d2d661874b1875152a8c928a322451ace3a1468da693114f4d1360fe8d255672566adc66925334459334dd34ca28c8ea2c5292a3e99a9b53b043f8a6aa45aa34cd296a33585798e7d1468d262cd4dc1c4c91a618a9498619e461b05461262a4fe4facc27d82a39d8af19cb726a43e7643cbfa5a8d163343fafca588d4a59a4fd7f712a69d907a5a1d36fd))
(k 7 12 0xfd17f3b16b608a37e9478d996146bf9da7c4c5478db0c2a4852d5622653b5f89faccc12369dd5d2ab71363353513b4fc746194e14ea35793f4d60861d2c2c4cd60a6c5a95e5889b669ec2d4cd4dadc54a7647d36a3928579ec3f86b51cec5a8af1fe9a52e5a1f5094cc94ad59a9b83853acc2b8d62d4cd53a7caf1a65b9fe3611aa92bc2dcfe5aa1c43d864fa8c2a4fe2dc4698d5e4fac59723))
(br 88
(br 148
(k 7 9 0x7f2bc8391b22eafa68b516a8d0ff3d87f59b364aa316a234952d68620e28d668d102cd928a93344d912b5a6adc5a896c8cfe0a72d69b23579237fb2c498811663d9fd364cd0929d2e45c3fb0d8e45c929975f47ca1bfd46ad)
(br 143
(k 6 9 0xb30c74aab51b25a4b62f0712d475524b56e4b5353fd1d2125ac15174db04828a38b8b791a3616f233fc5b8fa56c14f641450582ff16a2954b51c5c4fc9fd2ec2a0c8d3725)
(k 7 10 0x292b303fcb62f0710929d2e63ab4618fb1ee4e4352d0fa4ac7552c10fb5061a82844a465a8eadc4b6462d60a3045bad4af8eb2c48c8bd0d5a1f64da7c4dc5e0e13e61a468b98c3fe5a2547d8eaa427e467f90750e2e9b608c110e4fc8d9733)))
(br 83
(k 7 12 0x27c51b0c5189f65c8c47546ff1467ec5c2b4698874db047b19aa5a8c4dade464c4cd7f8a0d2c47696fd8b89b46c98931a989b9f89fd8531a58c128ca5136ada8c960b1f0da9386d6999a2bc91c7ca8bfd4620a5199a9b0a361a2f5149c61b4d5a2345ac145996a0db1d69a547fa3ea303da564a3fd1f8db356e2a2ff658334a344c5c2a4f23594b518b366bfdfb29)
(k 7 10 0x1526995a7e8bf1a6955b9471d20e28cad1b42bdf7073986686b3ed46af44c5c22e95598ff4d96d45c5a8fd60bfd46136951fe8ba8d6e3fc3f5371715a26c8da8d33296685bd0c94c6e0a16e95296a316ebf182569121ec9f92c144a5fa83833512fd297074dc5d271f))))))
(br 125
(br 103
(k 7 11 0x10d2c465ad41fcfd60897bf5435a888a3a86b04a19fab599a2c4452f458c186850ce6ab09531831a556a8b04aadd82938b9a30f11155982545435abdc252b54fc2ec3ca8bf65e5452911b1526a97bf50245c419272f48e1a26af725f3f3f53e24694a6a97c1c97adc97bf5a2af)
(br 123
(k 7 11 0x1314ac60b1c5496a236a934cda2d4a334cf62b4a34489da8c2c54669cbc61c6d4a0519b69a9327aa918697851a4e76d360c34699460e35d051cbea299c1c4f8ad499873f548558a323d3f3326a27d3f5489da7da72f051916a59ac6e1a2764ecc39bc74559872963c44147354f827d46b52bda22224f60e9f28c4f60e88aac27b119fb0d5323)
(br 88
(br 99
(k 6 8 0x4751508f28d4a234ad8ac9429b1518651c962e2871728cc38eb0411b258b94d2b65307056cfe5230ca915161a362a10e2a5fea32ae6711)
(br 84
(k 6 10 0x49d3f1973321a8ec6c8688f9f87f252a38d97c8691b2bca346c542bc8ba8d1a21491abc7f28e7a27e939358da67614461b070fe57845d1f1b51a949983ac467a2468bd261a4ad3b45e3ac1)
(k 7 12 0x7f4db0446cfe24d5e28e6a9f0c14da4e87847cfd1b33446e3a2544a97430c9b4092aad8ab04fe2dc46c545ba7d5e2249395a0a78da241fc9b56b05031551c5c608b524ec1398cb444cd222919278bb04fe445230b791c555e48c46e47150ee4fccd470d)))
(br 83
(k 7 11 0x48cf6b5304d327a445238a93d6092f4d51169a7c46c9ec467e27b11475824a53d919230c3918ad7fcfe2aa925e9f92f4fe3627e60cbe662ac22c9f60cbc3c916579a62d49560cf63a49c8d9fcaf26693a8e470d14633622254cd266a37fb1c8da7e918fd49d1b52d6a578fd638891b546152c30c38d8c3a5a1c919269509b9b88d504c3a5a8e2b17)
(br 138
(br 73
(k 6 10 0x3f4953449e847aa487a5657110958781cc7f22d5abf11d87a55822fd5e4dd3b0af42c9c60a1a234b744d2d4717)
(k 7 10 0x187171565793f3d1365b8b760943639a69508dadcfd48da2444ff638ad11da19c44dd438ea6c5695e8d149a0a529bbf44684f19caf5b93b4ddfa6b8ba8c12ab73f5a295861aa4c788827cc39faa64627c56b0c5bb4441d2ac77f85f98c9b12a832965fb0c9b85bc76763049f2164e53c3449542d0d378d91d5046090f3b14d9ba4ac3a5a8e2e7f))
(k 4 6 0x4cc61cfd531127e5782dcfd44d2d4717))))))
(br 123
(br 105
(k 7 11 0x25f3f25f2b27665c0460845d365e15b2f6195614ac12b6770d0ab93a3e2b448a9cc7978978ab86ab67624c65a3eab0c75395b2f109608a72b65e9f95c1418333117531822528b56cfe3a0ad63cbe2aff13e598d12cd46256ad9788091519b0995a7c29cc328cd6a910966acd822a4b32ae0f2306189f55c341455a528a541d56c71861f55645996a99985593356c3445b1c4588b49aa67711)
(br 101
(k 7 10 0x67aac5894ec10c6b50c38788d2ac4b91646b0e2221e8ebfe56a921e26ac311a4a552ff8d812b1d5ab3c548ab2a63a2354187bfe56b323a2445590f33d669515e8d1224a91ab19a83051e97a4cab266144a4a9a7d5ab3e4e4eca6ccc5aa1eab25e99b0c8d84bcbc8f99c45530d)
(br 97
(k 7 11 0x152435464355a0c780a1a6b60c744d53e26a995482867144ab4a52a516294a955c445588d598a368851d34991d49f9fe21e5f4b20eab54c8c82a52469a216651b468610aff4a44c53d7fa52d10fe88c355222c1fcbf51b443f91622d7ea9052984e244a7c30487a14beb316f43d52598c14fa9e6b1b)
(br 89
(k 7 9 0x20a7fb04679054ac1c5190733e9650c424b54ac1e564442d4fe4450746c3c2561241d115a91153b34f62a5572309944505938d19a8b514f35132a9558cd0d1a18d19ac3e4616a3eb0468a1442a3468d0c98a7a4a8c15388b29e9227a9968aa5ff1b)
(k 7 10 0x4ca7c458a943854ad5354fc349192d4d4a90e23fc153ed101f4cd4fc1e6a2d496a7a7d445522a7050912d6a651c3428c44a2c9f388992573328d2a13ecd53cd44293245848d6b494051e13d7fccc83d4d233e90d54d2b4aaa636ab)))))
(br 127
(br 105
(k 6 9 0x16e7eb4425b2327a51cecfe9f92f4cc568c351d2d8e68c543582a43fa564a1b5333f5986b266ab042cf636b311a2367f4aadda212b0714699b058f01)
(br 101
(k 6 7 0x24a9d8a70f27f91c3c2a4a38088d27a955393b4f52d4a5631b1fa4f552186599fd6212a54a9c59b3e1f2b)
(br 97
(k 7 11 0x4bc50e2ea327a0fd50e929bd2d467f13317f1b1438d9439991aa38b835aa5a225ec128d8f010fd688b36092b1374b0b6a58999ec6c6b5487ecbd0563899a5240d2d1b31d46a709b6089b2968da354625d6614f1b3048525a46a8d5225c42aa42b47b95a358eb1)
(br 89
(k 7 10 0xc18a8a6b0602538b728d9f0f0a724a4965ab1638a7045c44f6cf87cac345492567a27a95448b74f45bb3422d6e1b53d549466b0a3828b53467a7f8089e982a91822dd221cd5211aa93f93b4a5472510f3994623b43544ff17588c111aa32a48ea7a28d1a4fd9ab7046aa47d9ebf54f1b)
(k 6 12 0x163291439197e52543a5c54a6846ced6e4cea2095bb9fe870106796317344a9878b72a5461faa712e54ac45186b474b53342263aa3808cd5388eaa563170d623b054494e2a4fd9eb4636ab)))))
(br 131
(br 103
(k 6 9 0x6899c16f4b8b93e4b5a2a31a25893519b274fabc136cd8783ccec84a6d461254051a9b5785a9ec414cd92abe56b3125425335195e2d491abe56246a326a468992d48d95abd662bc4c92a51ad61acb)
(br 88
(br 101
(k 6 8 0x2367f13ea32470f091a165a1bcc346854c3c5493e7f246af3ecd42a61e3f89f57cac619235a88727c7f446670d)
(k 7 11 0x136a927c57901479524fc5c4a8a34f8af152a38b90f46c4fccc4fc9c4b840a1e7d2d55e9b1334792a5356a43c338c62fa1eaf3eaa646ab10923f174a8c7928489472508aa545fc95013fc5e361469f43c84a1e938a5a5917153258d9fe46b311b5184cd3646a5c4d63625e87a6e66a38696625691c3c87a8d5211746cad8ec3))
(br 128
(k 7 9 0x61cb5a31b18e2ada261b4c19ab53f860a8caf15661aa435925424feb39a8d312e578af6993310a6b51d342ad2e57905255a65c5672ce6b51cb5a32307f2be96998bf31d8613ea309f669fa2fd866511a7ec563717)
(k 7 11 0x20a21ea5c8d5e638d145d46ab29615691ad5174aacc918d15b85f44468c1556d30c7415a60a563b0c99b2c1528d3f4ad95b4e5293166638a927ab334c97b0e562bc234fe5589f12da597e7f51c6c51b0e2f15))))
(br 101
(k 7 11 0xab15a58a4c538a78ac8c558635a962cf25e30e2a58a3a2c646a920247505619010fab19d8c345451c04254b11e501af96ea791846c8c23547354ad9eb30c382860a547991a6629b2312a5ab0460ccd6229aa7282a69fe2a4ec1f69a254c62548d3cc8d9f0d)
(br 97
(k 7 9 0x182b312b88a46a9146609114ad2354a9c638850fac1548c145cd1136c7256304609f536a953ccc688c7889430acbf6929b8b83fab458a3c53cbc2a562574a929e5f119589b13652d6626d527f1820f29b54a9e47150c109b8abf4a1853a36631b8b84d94ea90c13facc51b464701)
(br 89
(k 7 11 0x66a4cb123e4987b538a758aac50e3e50d63050ad58c5c19a7b88b3c26a54ac45ba9d56414b1406768bc6c2652a8096e424339472558849536494f64256f1f0875a8b78bc548d90e305253d885234955bc04fe21cab26a469ec3067a1ed1a47c890f6952359ab75389294e84adc24a8d1a27911b094da8d9f23)
(k 7 12 0x2465bc34808895bb442a562534469634311a53cc6031720245c4ba54a95885ba6b5326717538b529c56ac4cf08da26023354e18c9b5899f1719e27aa78dc3423ca358aa446d1216eb5538b767b4646ab)))))))))
(br 126
(br 128
(br 121
(br 82
(k 7 11 0x29c4de42fb14629d1654c949ba6624c638eeaba3844c85258bddc4fd5e15f1f27e8b86849e6b2559927639252368fd3e067b112328a922c3facc32a8e966684ee9296c36268d07b5785a88957c84348ee498cf29c8957c35160ee5f93757454a6995521eca79a58f2f21a484a3a5f0d9687f53c3fafe06c3)
(br 102
(k 6 11 0x11743451828e5e0af4499e8bb2c850a2ce4ab91258184dc95668d08957a2e33c224571fe7e67abd168198e1367b2528d10d44d0566b5)
(br 90
(k 6 9 0x25ccb25e4f51aaf04d9ec3fb0e42979749787d0d14bae50a4cd9630c7b33e066b0ca4d9a21671b166978f99647c4dcfc5392ecf81a1c2bd1715e8b40cb319e3db46b22cd72a3)
(br 66
(k 6 9 0x57cbc5788d599543456e579564545f9a2cf549a4598cf549f44562e81867c95a25654d0d1a6cbc5186b33cc77d897a8da365908971566b18ebf22a47cf62bc8b97a8e6ab9)
(k 7 11 0x1412434d03b8f67d868c3908c31eda2754948b91f45eb645d822ac55a1cbf9fcd49da3e5791f8b869548b724ccb45c54978af8985195f0d0c18bcd52514689889abd168b9531534854a1d253e90d2cc57c9427e8aa749743cd5728d)))))
(br 139
(br 129
(br 154
(k 6 8 0x1070ca53d125068626cd383a1c578af4293a83afc2157e3ec8b44844a9507a0860a74b553853e9aa513e61b04468b9a7d4a8eb3c9dc1ccaa3)
(br 146
(k 6 10 0x13e4388eaa4a52757e24c9f14a46a6d9b3f146688a74dd0c359262ccfe106a3678cd4853f3b14b5189d5f8b3a34b51f4cd59841cd643d4b53d461fc6b5faa54b41)
(k 7 9 0x83a744499f1d10733ea64f8cf2cc2fd9ea98ea144d97e19ca344845ccc22ccaa98e822e669ddb4224c333a9c4fa9a6590a948399e33d074f98628c7710e669468941c5b50e469869b948b308545b3c9f917130a745936cd182112688cb3b67a8e3ab5)))
(br 157
(k 6 11 0x11520e8aa8cb327e13f33519072ad5f130fe1accf13e44a4d1620d1322666a4d5e2d4adcd4a5a1e5793ea524ac113a5286526c892bd1a52e3a4fc5546fb13544966608b7146b92be2ad3)
(k 7 12 0x14a5a8b545c4c29682fb0a39ab4c869123ecd39a8fb2362a44c8791651bed4a931158d9351a2449214d86891269295465fc55f64cd3569a1410a409a24fa8ca0acc46b4e3620c930aba192669c8449afc33cab399a62e68520526cd10a5a95b9a8ab8a88d60849a2cc727d4aa37d92713f4fc8626af29652d464cd560ab83d2da71f)))
(br 142
(br 129
(k 7 12 0xa5194d11462268b57a24344afa255f3b27e133a7a968e2d4851162146551d1d321666b22cfb1127b0d6cbaf8a3194336aa8926c14a6b2259b4f9da7c4e840b364a2cc8942866cfd6ab72269397e5369ec30a9152fb08ba7a94a1a9eb59085aa2405fa3a2d6a6503dced6ad1518529dc28caf29d1a5296a6529e5396a7da259a13f8d9f6852367da957ecf)
(k 6 12 0x992ac2d5573f1860ee28d129f2fe672112628e7647d560af51cec9faad6ad109f5197e34c4e89f49d1609d32a7d4669cec4ed3e6789f93b2c33e6e97a76af9082d5162d54669cec9d96aaf6898efb))
(k 6 9 0x43c29483ad5671b0a546d52fb066c951a20e5f89328c8b32d9415d167da254a19a770b325d0e518a366a2451c1d6b03))))
(br 103
(br 125
(k 7 13 0x27e37210659f4f3475521f53b8b8bf81c944fd3344a2a44457cbe362949d13a8519a9323a2d48da164246e6a0933293529b36a28aabe2e2233346caf4f9352431104ed3e42112a76689d5fc7606b921e9d90f4989313249b355e2bc97ad40b945cd53226a9ea2d6a1954acd8883352f45ccd1b27e1171b97abde70d0854ec9340c419268aa5eaf8b8578bf81a7481ad63ad1)
(br 129
(br 134
(k 5 8 0x4d48da944499a90ad432c32e66224d19dd94d2485252d4cd3d91af3)
(br 146
(k 7 12 0x38d951665a9ca319a20a66acc3cc7b599f44f96a4153ab9a59967709d8289f668d62dcf34399627e9dda44ec842760a27d9a51d469e46ccb20a3e565a5cfca5997330932cc83b2ceec26529641a52274a37cc1c82952518596768ea8d1a2a4a728d6a14ea34eb44429054e89313e831223eacc8ba528ea2c8ba528e9ae963448eaca94a2c5290a3eace36bf)
(k 5 8 0x9ac6c9a89d829055a9ec414fa5ab2c52d2d4850a4851d5a8a32d60ad126a8b92d3e5a307)))
(br 121
(k 7 12 0x14f1b14ef908d578af7cae4518970b34296aa38db4457a4e08d9dacc5797e5cbe62a2a45a93b4d51a334b9b2acc5c848a8e3e968a39db463725276264d12d67e5193f13665d8d3b5785aceca30ee1f5254d9259dabc24a26e2b3b9f89799a2e5e14a51896a5d3f53cb2cdd166917221ca35a84babd9a7b07d2e67a8d12e2be7e2b2972925c96c29d2eaf45cbe370d)
(k 7 11 0xaf4fae414cbf458850735f9f5524fc950d23a23f055ab4427717928af4461a234b524a850695ac151d68a8c112b59e848d4da28695345c4f55f294764a28c68a4a4562e850d14961eaf838689733d0a89719ed4c4899a9f973654750b257facc59a4a869257f91b1462a49f11ab38dc9454848d4d3b59ad424aa37ccce0ecb))))
(br 138
(br 104
(br 66
(k 6 10 0xc31664bda661c1c4f85c8d26193f4949c4c2e5861a457a444e882abd26b989be427d664ad8615e21d729d28da6123411123fa7c17cfec315e937dc5c27d1b5985ca7586226ad12e4eae5a6ff)
(k 7 10 0x97236a312ed31053f8eaaf20a484a8c4e3a931563ed3622d1b5185255189aac8eacc8da8e3e46c90a2efb156538898ec4d5eb508ec4d5621cab27d17518ff45da611d699f69f11f899138eaac20c4dd3b4fa8df669c5d5e28c9dae49d89fd46271d0a37dc5d269d))
(br 92
(br 78
(k 6 10 0x1e71f10f51882bfc61c5c5b8b71ec8751ced0a17f1322efb3cd2665a2c92a6645e3620b1361857927177d9053fd969f)
(br 73
(k 6 9 0x3cd171463ccfb57a2c34d46c722e61acc598d611663bcc22de6f989a343ec8bc1c6393f2bb685fbe64a147173ce1aa5042abde61f6af4f882c4c8bbec978a357bcd16ad)
(k 7 12 0x28c25ca3799fed311b51a7c07ca15ff498993379a2c7988b6388291a8ececff0a4a431f3d89746bcd66b513e6389f31e2225693b1de6fb1f22cc869f6a314642b4e760c74fbee2234e3e2565aaac8d27d5f170ff45d2b59827cf951bfd9618e7cbfda61972b3fd862769f13f1114628d3f177d9fc57cff45d66698b379859bcc618d379cac4fe42fb88846c5c3d8459ed5a1171346bcd5ea7)))
(br 86
(br 142
(k 5 8 0xcb538af26627e7e8b28d264acc70a355c84f944c4c958932ae424ee2efb)
(br 82
(k 6 11 0xaf45c8424e2679be428caf1b5e608953e56f31131345869bfcf31f34f24c458f98ba256634cc3256f31a679a26a71a63fe2679a258e3fc9da0a7fc4d3f4922e45cf35791345c3696645bcd270d)
(k 7 13 0x1d58e1167da264223ef344df231c89be47f9e68da48a0c4c97bce1a18e1e67dcee42495f365b69545252f7993b52469c7e2e09b2bc9728ccb196a78fbcc32d4f137c8979f23dbcc8b91f0f63ed1647d3d7ca9c9d09b7c98e459d5e6af08b908f3598578a4c9d2f4cd17137ca2e25ef345e1a9310d7991f7cb2c8359)))
(br 134
(br 121
(k 7 12 0x12f0b747c935188ba2422e269357952164710a357a254e6914e1fc935992f44c44d267157a444589b908cb26d0e26d1f2bd4625ca332c51abd4e47c8babd12b50cb4585513d53897da465d05366923e4ed1b45d5e65d64b22bd129d13634ca38f89097e7f29d5e49857d3d2b25e9b3886389345d3447e6a3ee7699d2512a5)
(k 6 9 0x32cc30a32bd2632caf538652254a47c9315e5f964894ec4c1123fbed46699331465fbec699473b498d38f91b055cd43f9273b51bed5f17))
(k 6 10 0x22ea49f2910f324d5e2bc9359a342a522b522e24d174eca09e67fd25661e749638b328cff3cc7d92b79a4d52292f37ca9415f41799fe414ff4f89159855845bcd5e691967f9e61169d89a45f289)))))
(br 83
(br 143
(br 121
(k 6 10 0x1130d21aa914669890ad5351515ac152ed10f6a51528193d86b04448b53d828caf25e373d46acc4152e5184ec844ec160627a5693b2526a18d2b9e9d4a519695c155ef9)
(k 7 15 0x2dc3455627cb331c16a8919649956ada4a7213e55ad67b0d8884fa5ec73460a1eccb2adf31320a093569a30520a4165665be68f030c1518a334cd655849cfc6096e16eb3469465b1827ca6e0717051956c7899963449eace36252b313792b045564292be606ff))
(br 158
(k 7 10 0x21af314645865116757c88b82c4d0f1139791b1664948b7cc4c9592b2cc8b8dc35e6af07cc4e0a15f130af95c35e643c59c6dfecb065966b57f92b798c14fc1d582ad1e64fa25f615246d33165569133f459d50527e4f93f1ff1b598b354ad62711)
(k 7 11 0x45c959a28b8ab7cc4ca4c3c4493e7c860ad4184894591334cfb4fa955a27e5689f22d4a25e8b27d6b1386c44889e610f56c4df2cb1a2116b54491316e5691744b367e2e4c308b66ab4f3528cd0aaa1f6b4599713495f24352560c0c31d0352a0a43c79abc59b2c798cd7f8a522e7fb0536294525fec156c0e4b29)))
(br 143
(br 68
(br 104
(k 7 9 0x7501f2b94ea8de7351e640cf37c869bfc5cbceca146f39aa1415e1ed6644d6f6115e5b8931ec9f59d252216ed327ab327aa35cc1411b7f9e6975990327a97a0af34d854e37053cc2bd3fb2a3b13559173cc56de6b947546b5)
(br 90
(k 6 9 0xab0a38b9e70d196305464dc0c47556c711a23b1343d562068dc84486373d7f88db3489a0a519219d9ec8999a8d7988195e6b28cab21e2eb3)
(br 139
(k 6 12 0xa5b1c16d4a578f95250d414ad88ed6cf99995b3e69755518a52664ebe4af14ac755c4c204f9518ab57bcc16d6641c2dbe5464dc0c86a424be222cc9f5289da8ccd9a84acaba4a7c59ae60ad3)
(k 7 9 0x1053d936f32cc579a620aff15ef359ae44f9351a627d2f0559b2c25d05909212ba9aa43555c8d313541572b39e91186a6414a5195677798ff476064448da064d9a655bfd3e19679a8c65ab465946b71134b8a551aadf333))))
(br 78
(br 104
(k 5 8 0x69bfc1ee1af3113699568b8ab25c4b913559ede73f0ab69c1c4955649606172a32fc51aade6f9)
(k 7 11 0x5a95e5fc0c3cd5e55be479996a919669a7c518b7305a60c1999dc92aca9aab25925e204773d9f5e628c57946f37cc344feb228c4960e60b4e2e32c7fa0a7b0da40c760624a9b32d524148ea0ea32ac8b92560b4c8ea0acb4f9051467983e9ec9b81c95f2ad097295e61dc82a2e2fd0579cfd078191720ea320acb4f886c5c99a972509f92a2f0322e9ea6a92bcdf2b9))
(br 104
(k 6 8 0x4d505125a5a562b60ad323a2fdf217256cfc4b57256be60b0308d8e857c95f20af9ebe457ab60b131661d43e566854152e15af9518b92b5a6f3)
(br 146
(k 6 10 0x1958f170af5998e4fc142fcab57be43060a474f95b9390729f14a7c8f948a6e2f0318231e0ed3055a8ca95289e88d6697eaf5985fa8c9e97eaf7cbcc608ad519a6cb)
(k 7 11 0x82a3b0318e59ae4295e70d26a1827d1e6715289f41c4f92e51be40caa33b8a34fa957244c292a586bcc81c744b8cd37be55b330cd306061039c93ea53054640c234b713578c14e49f69857be420e95b1d4a59ce481a569f5c87c9d5350c72be2669a961b17)))))
(br 78
(br 153
(br 124
(k 6 9 0x186819e6b915a689730714669a1e79c344755a1fe8b5c8ea2b5564354b13055b4e0e799575243fc5c95a9f519573b898f33fc9f2965c95a4db0c4dadc2b53e7fa8e0725)
(br 139
(k 6 9 0x1554751260c4c1d53b4b503aac1c4ed034488b4ad4a40e0eb90832fcd32ae0ed10a326ad33b844d16a59682954669c4e770d)
(k 7 12 0xfb0cb24c45b0cab9584fae64268c4c5ba562b4d1898c317ec192c0c92892aa44965ad18d83fa8d3d02dcd33b9fc849694181afc92cbe1af3089cb6562dcab2d428cab2763ba2e2683ab5250699872d4ed16b9908799a65f98634cc35ca15a22b4b90306aaad345171302b516bf60c9606ff)))
(k 5 7 0x20707a4ab43ecc33e87d32d520af2960a5f9f60725))
(k 5 10 0x10f41d4a82ab4414cd2fe063ec2fd4a3e91d56c0ccb8784d95a5fc0e2e1035798e7d2960f25)))))))
(br 102
(br 105
(br 128
(k 7 13 0x276067fa2eb741cf33048ba0645c58bce1a7511b425fe16e4dc76061371b8ba1440e3a7f853c7459bfc5198242c5e36838b711747e1aab79a543cd165391b263078bc148b9e62bc276f358a6e063ccff45c5bc0d1609b60c0d3e1363eac4850a383a35661fe819ec0f67f1ad6e5594f2316555c1c252a7818a728e2ec107f83acd2b25)
(br 123
(k 7 11 0x59a2495837be60e425664f429e062ce7b1d60a5411141d56f92cd0a20ef94b51d4a8b382ae497a3a475054f909598a72229f81ab48284cd3f3b6088f4160e2ac23d562c452ab53f3b8888b12b22d26a70a76090556a7e5e2b4b108f958778faade70d)
(br 143
(br 134
(k 7 11 0xb64153b609232748951a7c82a76b7095274afa5d5aab1825bc0c48cb155c1c28cc1aa8b32bca30954eaac37a6e0f1712e528ad608ad0fa304de950d24b941609dd3a2bcb7136574487720a7d14b1749562f3)
(k 6 9 0x12f82ab413655c5e0e2dcab14655c5dfe95055ab4898b9fe9f292908898b892aac9592558c5e0e13b51ae425d56ad236897facc2b63a126ad8284dc5e0e8d858a6de646c163078ba4679a6e4b03))
(br 88
(k 7 10 0x41c42c4ca493e41c84a2f1359889c143f92b82d2606ad20e1f6b71357dc449ebcc1ee0a2ae6a12e859ec1df244c1f60a9a83fe12859ec1d66b90909ec81ab53e27c379234acff0740c518fa1474956bfd672513b3ccca444ea44479a4c3cd268120e8b89b25c929fde67724a2b48952a7e670d)
(k 7 11 0x111425171314955b032264aa2e24241d253fab6060b77cc4c2e53d2b62692bfc2dcab4bc559a52a4d52d7cc1c8ea5e2ddf6838b720ead3062e0694a8ad304ef2d1f22e65f3b79c36669d16e22c7ca3d561327d0faad4f95e434af1825bbe517182529f3117d8c1112b712624b3f5bab606a7)))))
(br 129
(br 77
(br 128
(k 7 10 0x9f60cec2fe665a95f8fadc8790e8d83d93f258392514e9514e9f60895494b543c92abc5396a9f5bc8c27d0a50cb35b89560852a8c59adc5a93e468a358c1c3289f53b064b1707b4294a5052a908af2d53b0f659d061a2c457c9346962b3294579233f9ee4af3)
(br 143
(k 6 9 0x8dc1492a0a2551d415f2b714925535838ad28cb33044d5630792c5c4156e4f8954d4a4a6b0d8386728c4fadc9d09f5696eb192c8c4c66a1834186a4a4c52546837a54ad7c85ac345287d59c9562f3)
(k 7 9 0x304378f31bdf2ad11d56a1a4752a4764ab70a391a2e22f3143491c956ea709f983113ce1a1829f16f1d48cf392ac43cd07568a71822de3a950a78eab66206758bccc10de87923579ec498933d81fd66590fe37a0562ad16e3d887c8d4e27e87d947349a564b29)))
(br 91
(br 125
(k 5 8 0x889f28eccc609171ecc129a898ea4701080d0c3692a99d5422d4f318e90745e4acf)
(br 69
(k 6 9 0x10d494609f31311256a9c1b4b55683fab48eafe6209b9fcf6ad92ca45f92a22f0514f1d4493f0912d67e770e24aafe4a4fc4a93a3b9134786b3c12a5aa24bf1464a94ecf8e867994a0a25e701)
(k 7 10 0xb92b447e125a94f3124679c342fd82678568ad58c7d2959c942fd07519662b4bf499252c44957f1d67892ac459c0492b3c2ce024352567afcad2dcec2554e8384092acf5f84ab3d120ad92ac417f2551b3c46912a759c6c2d61a2d492a5449526ad948415128496b3128e9fa770d0ee83c959e48cb98c667c76027b)))
(br 70
(k 7 11 0x59c442256651b04519832d0a55994e5a8a341cf30f7598cf51b052b3120e8e858c4467bcc33d67079aae428e462cca379867a8c28d2ac18ec04529821471746e3e0f6a71e69341e521829f48c608a551c5c1ed5e59bcc45cf34ed6707808f32863892aa31e650d3b4c5464ec2cde73fb099445e767d9e67711da88a7256532b09551838a9495a772959c1d9f25)
(br 147
(br 69
(k 6 13 0x24a7f1bcf68e9f2ad3049595f5697f1112580c5c46dee80a7c7b8af80bcc80a4a8d90d0559da9f253289ac6d014351216627d725396e5646c1c64a80a8d7ecf)
(k 7 11 0x13a7da0c0de891fcb179892906a5254a76791b4f84fac482a4679bdca713e489254ab3cf6b3125589258092915e3f89553c04f62bd1f1fde62c49da2f014f90d4052521a2d6022064b3b0b54a8a7448891ece31b67a8c8891243525568c12230d2022fd9f259d8c151c254a8ae62260b3c5697233e4af395856d344aa8ec13e480c5df693))
(br 154
(br 56
(k 6 9 0xc1146799271f083ace4649852acc52abde6f709551893958b33b81ed2a52acc3e6763d8958da8e0e1665964aa516592a8d7e1ed1d3e512cf)
(k 7 11 0xbf4ac528f6678ee33d7ea30cf92867a8c7b8689fac44989f4c92b3db3d73110cf27c5c9094aa4a7b598224954959f3b2527b3ed47070f93e8994487ba3e44a52b34abcc4c899304264c153963253e85fa949f292a308b46d0d4ad82a74484c982bf23e2d59ea30894ad82a74a841d46b147c27cf642b3d7263))
(k 7 11 0x1671710556bcc41d1d5cc44294cf518b1798b641cf64fc28e2e79d2d334585fa0ecf7d8838f6cf0ad58bce57250678b133e3a82ae6222cc59a5501798f34451f12b7f91f1f2b949c7424cb329e5705568f308b5692aa50ff569ec10230a4d5a8fa02b3041458ee2ce56264a35fb3e4a45c3cd665192b49c7c7f9e64c60af70a34962e79c0414731147018e88b1eca8cac579dc52946bf92b3ce343))))))
(br 121
(br 134
(br 91
(k 6 10 0xcf45c6c3f8ee45ccc2d55e45891125999169d1f633d1695b29a415e51a244ab04b38f84a96a45a241fd2ab380d040fb3f9169599be48d9093ecb55187d936771f64da055eb1)
(br 154
(k 7 10 0xc11fc30499157332d52e53cab9fcb55795707760ccc44c6d471f11b5195e4ac5a95f1b3d8b528c9289fa2ce2af978849f6af4cdf2cf057be6562ce3e0f6bf2d4af236b331847d1b559676516653cb557a24e2f7)
(k 6 8 0x47c678714963e55e02af092abd9e20a9287b5aabe033f11f4444588b4ad94ae29467a55f2204306027758ccc4ed5e247659fa0228c58a4a2c60a5aabe3e304ab2d419e60994a53bac6676d)))
(br 124
(k 6 9 0x11712b999ee147178fab41ee958491f8bcc47ba2242662222cf2231f5ccd44587bcc6130515e26ca32ae667d855d6542ae47ba56122dc8d1f6ad0fb679ee9588856abc4aa3445ade273d)
(br 99
(k 6 8 0x9597e952243fa0a5c87b4cc569fc8d92ac44a87f56931829319abdc9283da94b13f9050f62ad2aa4cb64f01)
(br 89
(k 7 11 0x49622496128bcfc92abc92a0a1a48d3fd0544c7c4a91641d114156a0f6b2c1452d4626d5f0708b9f96593c464a12d92a34b984b3c4a91714a4ac94d2424938af1fe7f253d85acf525469251172d94645cfe952d6830116a424b5222953f83e916952d51a4fd492941fc8d3e916959690126280a927b8285ac1c88a133d213319abdc52a021fc4ad0b099ea0a15a7f11f8b8ada4a8e4ab1)
(k 7 11 0x9d47c5ab3c9abdc1325aa263e24b073ed3a16e991fe88c9416f3d88ad4fb678fb2d42dd27b2c96022272904953d5bc452a18cb75cb3c2256e4964e49cf626e5f0145c844a896a55259489b2bc4d666a38f96228e0317)))))
(br 125
(br 136
(k 7 11 0x2dc559272b0c19292f86a6c2de1a22cc792ab42b5f23e4c146c2b5f30f0f6468fe4dcfd2b3d15e26ab92670d7c851ae4ad63ac42ac9386bdc26a8b5c849cd41fe669b0992966a8b8684dc34a8c9443d3346d565c9335f91b0e333496a33508b3dd1b558fe2ad361171b5bcf52acf)
(br 87
(k 6 10 0x42c04306765b9566784db3e470d26a9288dcd61a2d4a520428e5f0d1372580c5cc7112568b94359ef9)
(br 73
(k 6 11 0x33d6f0145c845b8a34bcb73066616ec133e1e2942951651b064e7bc345190f678b730451c960317086a8c51cf64e304ad2de1e23c869fd2f1825956f0f99886ccc60c3d9ef9)
(k 7 11 0xcf31c2556e33e4aff12567a031716267be467a2616e97ac4cf86867c95fe40480a8e2e770ff5196e21cab2de1a2adf21fc3e43196f0d60a8c51b1d6230422e6687adc247253061a4bd4d23ac14962ea38089b05bc36668b43d9e435ef3b))))
(br 137
(br 91
(k 7 11 0x46d1714ef912653848912a78dacc7cabc4e93d24d4e484b580a2c9294e2aab913e7fccc4754e95202b511f4cdff259082565b3320e5c90792d2e2e47c116899ea148b8ab22c3d91649a9e7a95415f224c449827cccc9e91124caf328ee44ac4256125396a20b2f45c042b67ca4757359568dc7e1aa3)
(br 70
(k 5 8 0x80a4b1717224d2a80895968c114ea321442946b59e857946a72c64a41c44a8e2eb3)
(k 7 13 0x2ac7ba4a29e0b49156c711d518a380a67171262ad4e7bbe4434f9499012c53e1012fcc68b8b9051462c6222c4a782a7c3dca73dc8c51c5d6610d88bdc24b0d2b60a4948fc36227ca4c4790a5aa0a41517929554148bc955ab11324950d88886a4b111f31f56a9c415722661a51c58c4517928888f94ec352556954829f20f98fab54e12d88c35ee809c55727)))
(br 89
(br 141
(br 123
(k 5 7 0x101222b515e4b5057f99f4320a4350548831a7c42b3d6b271119ea620e2ab33e1b35)
(k 7 11 0x25a82bfc7f828d0a4abfd6e117a196eff44c045b837d1d01428b78792524ab77f82b4a3318a34d96f053fe3eb12468b96e47dfea723a9e9174764a0e24452a44a8c9e96592a166a10b0912aa725242c956e1472512d4f602928b94050a8d045a56024ec4aafe4ab77f892a8c3990945d25519a428dfe4960a8b895c966a850895193e4d90126b2546abe0ecf))
(br 145
(k 7 10 0x569372507b6096f010b14d9562247f5bc7c609254f6221571f5ba9c4d93b26d4642421537255bb3c43d825190f5bbfc52e2e5a9171730918e1371f87c95624251707f63c960224a84c3c9296a84a8c5293e46936af67c1c50e1229c98a030960a221acab27a4a6927b12a9ac260ef7)
(k 6 9 0x20a60858aae231f0f7291253db3c608c7a882c4cf88cfc1fe230fa1bfca191d13f35414ff60bdc2e443cff25589ee3dc3897292abd9f07)))
(br 141
(br 81
(k 6 9 0x22483936116b9117010cf7fa0e955bc849188f99e6313e2bd9f079a827e0b075bc3443666538b94945b9370d5882550b311074ac94116952256e4dc359e1129199e8392542cec33d024fabe0317)
(k 7 9 0x33d0111e38a3e25d0733d2357c3467a027ba2c3e9721f4ad29c3dd7253a032393880abd369f2865b90f45d3633d0122e8891167a6ce627a35bfc88a9cf70d2436223fc80c5d0acf3188f1c4b714e7bab42a64fb3e6a18d1734c1c8788567a6e4695))
(k 7 11 0x3e8cf4a98c67a027124ead053cf52a2549d56adc80a3e6788fab5117c98e0f94767292c7c92a7a67c452a9b19e80851a54f95bbfcf715e47c67962af868ad0b9428b957ac447a12f77c88f93347e1e9d092a6a67a9b3c212639abdd2a33c4252af71335899e18dee80c9c9b4f8f7042a7cfa56ac58f07))))))))
(br 130
(br 105
(br 78
(br 139
(k 6 9 0x12541d6e9506b5bae460a0ead049a560f151822dcc14a8ab4fa5e4ac4092a9b15a9292aab83c7c4ed6e6093b8d84d9571f2be0f01)
(br 129
(k 6 8 0x22629cc39887f2464b2909f569722aead3cccb988c13cccb86bdc568b94c89f2dcf3538a72dc4d96e772468d93165a7e4b1f)
(k 7 11 0x1e68b09358957250f365a9c5387b20224cab2de3f0792830e56f324a49602ff45c842dccb80852c963e47d014adee496269f18613e79b2d4e4fc92c6c61c4e02182a7161838799ec3ec1cc13b93f4fc963e2ac799968b0f32ad96a70f345b0def0d09f0fb3d929314349ec95e630c3e9722dc931ee8f2583886bccc141deef9)))
(br 86
(br 123
(k 7 11 0x14b49cbc90a921ada3234eca5a7703206cb1862467b68c1c2ad2f3ce9e8484b9272f27c97a764c52dad9eda31f12d818c3938f38f88f22d4b32e5e2b67b2ac17cf624d72d19dc3453c9e9f453ac5e647d1d2c556474b10da1b6d684836a5da32f498849a35706124da22ae9384cbd3f2b)
(br 88
(k 7 12 0x49d1c4d9264b94e2f90953cfef34344b495d244ad1c938bc1c4bc9ea7e128b8970f29f53c4c4a89f14b4917237a550b2513e0b791c0c95a06f35387d0a5a4a164a40e1229ca324c5b14617e0eab0fe51a6e2f1f)
(k 7 12 0x12f090cada3070c395c0c368a52e642242cb3e89f4be2e0ef0d27c4dc0d0907b79879cfd2f54d2b83b448ea5e4fc5d271f1e6618c327e2e47cf341cfe256d13cd1749c549fa2e9798613d36c44cb4f8af32c9330de62bc61cfc4f8f346c54e62cb36c7e06a7)))
(br 82
(k 7 11 0x95a0eb90fb2526240e4a40c9368ca43ce624ac24d8e4ac1d722271b0931fe5b0768c5445d661831729c4be3a994a8f328c990b183acc97a0ec75c8a70a32c60e60c5e1a304c727c2563a4fa9c5c92a214fab1929251ff1b0f69789386c1c978f6f368c7c908f39587caae0e4b51d0895ca2ca712d44b0e624ad1f2568fbcc30e5b07689111a261c1c61a069da5e2e4b1958d18fbcc61b061af7)
(br 88
(k 6 9 0x23e913ec9419cfa4f54ef324a29c86ce486a5b2548adc41d0d9c83e9564acb24a9e8772372b0b98bc1c92a571d095c4e133d378b31dc0deab488fe4958f073ea146384dc762e4754e4f612c1)
(br 83
(k 6 8 0x47656c125ef31465b8b727c95a4d8279c7c46c8b5b895c750d60c0c1b447e07258e8f7868518c136c4c7cbce7acb)
(k 7 13 0x1312e42acd297c5c9692d5589793f2d5bb44799078b91b41da23cd073fc545596e4b57225aab348b71e683aae3e20e79a2e6f25aff27c8b9a31f448988fa5c9073cd253b863cb50a7b1075992d559a48dc74d60b92ce77251665cc6c4b4f7073ccff010b92dc7caade62e44cadca99f2ab83a4c276935c9075988f91f95b2c4591f3d94f7cbcc0ea7da7c1d56f7))))))
(br 91
(br 78
(k 7 11 0x4052551c6c49a8627e46cb13ec33cc172928b947602a38d893a8e264c50161c5c41cc38d867c6d2723e65c3e4622c579572c4ee8fa8e2679c342bc359174995e52d17424eea322e26494ab0eea324aaf22de6f904a98291c9456a4a32e3a61cc6522d68b32c9f8b932cee46d7f2513f459970d6787746c9311256a4a7b0ee1bd2a9b1259187b2249b98b2e3f03)
(br 90
(k 7 10 0x65a028923a95065cc62a8fab4406368998717065c3e4628cc38d851c7c518cb45c062679c3443e3a578af4748ea8e362bc25485ab85355f1d4494ea3899e6d108934450e3aad948449eccb16244a6e3e07b22e1a8913123b433db459f03)
(k 7 13 0x2363e48f9271d4361eb33cc49847cb7255885b434869b54e22d9f0320286a12539a23e62e22e25a8547da28922e455f23061a9310f49a22a78986794f3d455e612f27da33d22e4bc9f68cb46794f0d10b1d8d91d0d126d4e46d131f14e435164b446c7ba1c75a2cf81a8c8a894c0c45bcd26ad)))
(br 77
(br 129
(br 143
(k 7 11 0x4752a9d262ad436aec10b516a5693f57918ad2d4c17fb2c1433dca52d7fc6c8e94a28c639ed6a2bc3db043fcf6a30f6b55684a91756b0526182b52b5620b5659460fa81254f72324613156a0451a54f6ff4ec9428d5a4953a2756a0a592a7492ad4d22b491a869fc956215aa713b25345f2f3)
(k 6 8 0x2c48e96261ab456b445a95a2758650e3b310fa568c316a7b28661c74a99861ed6aad5384755ead498c1474c321e4093f3fd0f4a9ed3b25))
(br 121
(k 7 10 0x24acf2427c9671f1234bd1f1dc3babe1a0ad96c7da35715a6191f4043fa3e955a8b533c5296a56c7da2404349fc59b3d164047cc948fab4b557cfc8a892a54d18f909978a7618b51f4ad0cf5195a5ab46a31b)
(br 141
(k 7 10 0x117095588599ecc3809fc97a2ea716654cb355c7c6890d4e8a34444ea3a8514ecb4ab3c45c9f358b345c9f3f85196ab30b559aac5796a9f8f92525a57c5d9f0724a8088f99e4747d3fa55662d5a2404810ad404fe67acc94a3e678cf23a7f5991d8ba545691f5ab4686ff)
(k 7 12 0x2bcc702d50f1f33d462430116b1f33d5e63c8c5196acb18ec32962ccc39f8a727e60a5b0163bfc2231f4488bbe553499626791122252e0f1f222a710acf0b583a22588b52125a9ecfe67ace46444a724d8633ca199e9192333c678ad27498a133d53cbc6089333d3ab195a5425f2353a020c7238f891a759f0d10d608b12861e46391a9c9356be5970f))))
(br 63
(br 101
(br 90
(k 7 12 0x33c50deec315af30f73da3a5885754b7f99f4321f2312758bce56950ff3cd123cc4061e7bb0d2e21d4619f1d12333e1e7b9ed2ab309d348f743cf6588f7618a98f658b3cc393c3448e3e1dc89131a1ab652435317b84eae44ecc44ac9495c359f03)
(k 7 11 0x84acca709f5ca8c49484cf427e7a8ea9c8eac65621ea7425257c8a72c61ac10c35c8f308b3dae424e12b14a81f4939e64b074f88da1f2530c54d9e4f9872786867abc33e4ab11869188b67ae6069d20654d2640cb17987bc85034358623f034f8ff17284bdd0f0f7455872124a84986b31ee30e1ef9094c24b13e5e703a18c3079c7dee30e1ef903ec8e3e3cca9a7cc398c0ea2ad))
(br 121
(br 97
(k 5 8 0x4a66f0309d2b52540517271012b5a249d671b10394842ab62b2b)
(br 124
(k 6 9 0x29c84a8c9284b5471f68a1aa52123ea62868bf2be4a9d12b1dcb37ba0645828da21ed4f1fa890934440caf95a9c1ee8f2512a9ba4a539be4ead)
(k 7 13 0x29c51b447ba2a8b27492a1a0e29729c7ba3ea368ad4346124450d538aea1a9ea2c81a22a727b095984594e954042ccc780c943dd1b5fb44609ee80c354a4950129ad111b47da33d2030d5a88916a954e88fa9cd11034590353a4a31ca368cc4868b340cc74369e9291f3dda2a512549e56544f781c255a7b092b1cfa40c9292b9ec9d2a15181a9c63c94496570956a1ab1)))
(br 97
(k 6 9 0x182888f95255af724a287491ef2d56d2c215114a460a231587cac455724f8f75295a1eeb33450a2b50d88c6c2764a4ad5a435ef03)
(br 129
(k 6 10 0x11f3dccf24a4945ac34f711126990f7988f7236cf868329a34b46d2913a5f9a2cf92a8c22d3e4ad264ed2309386a63473d859a371fa88276f9439fea32cc23ea37f9eca5a763d94795a4e86ad)
(br 89
(br 141
(k 7 10 0x16c4267a86c444762e84a144759e22aa8b45254053e4350149434a2c6793ed151a943452518251cf50d34a3a41c83c8c23a895192acf12a68aa2ff3d93520e68d453eb522a3790e424a53d88e94a857f87ba7e4e212529ec7ba7c8ac5ea2ad)
(k 6 9 0x2dcec0fa9f33c4fad60f4b0ad84860a2295538892b5113fcf71ef075a9ec0b94f56b0f3d853a24444f643e86956087b07cc54b1878a49edef4356894c9456b447b867abcf73dad60f2b))
(k 5 7 0x33c67a2c15e8b67c3452b44404d28e8ad58c5c8b8ad0f756b46a23de6a9f))))))
(br 147
(br 56
(br 86
(k 7 10 0x4fcacf945c2ad6b1f20668868a5caf1f281a1227da2a38f89f3e4f345cd18aa4c19731819a23cccb8a865a4c5a98eab3ce3ea71e65aa069592b4c4a37c8f324c9f30da22cccb40caf0ab206934b9b45793ea3075a6ad61af7)
(k 7 12 0x3ccc380cb492be48a8a304d51bdc839e695a4a93968a38eb4440d2641d5631caf304a380903236a3678b30da60922c328def0d15617ea322eb310d16196b451751aad122acb31a22261aa3678b31561bd6686b1c8b95645d035fa3a86a8d2628c28d130d53a5413ed17b881c9441d5e81b459e206d18e84f89ac6c47b2d5661bdc918b328e364ad964acd10f68981b3e1ab5))
(br 49
(br 86
(k 6 10 0x2d4c345c518ab5ac7c48cf38488f61925a3884a8e3eb123a424af2627ca1268a8e3e22679be49f8a840a128ba8d629319627c55c7c932bc4c61acb898d115f2123e57be5e62564589f65d1e06a7)
(br 90
(k 6 9 0x22479c7c98a02688f332e7a444579861853f1b32e1af71115591751a067989ea243ce7a9565a9c9592b3450d8d8d11823da2444a8e064f5e607d53a2c8f27a8927a9593d44a5596cf)
(k 7 11 0x19e63c947c87b22d8e4544cc7cf751ae422679b1e5b0119e4f98627cc3187073cd2596a3ad114e6191b1ec7bb0d3230d1e1eec3608f72370111eb111647b3c5865a8951c3441d11558a7798499623dd6624d0309f9eb2d4e6d10d5396633d970f6090d0bf4ca12f745c428da458ab68a2e891a22fcca3462a930ab2fd1668b3c2261a8ea9d4695)))
(br 78
(k 7 10 0x264c10998691392aac3dd3e81b0c2e60623e67c95f224aab4abcc19e4fa565627d554c5010cf79a0f259082bcf658bccc327c2d66227e4acf818ab156106cf57c945587b67ad4c312a4589f33cc395a9e1acb)
(k 7 9 0x25b0118eb90891e6cf96b441571f186f74c9830d16241cf31033d9e6b163903166c132e3a29c9914e24d66c114ecb86a547b827cfb25678d18e88f9ee9910330dee40d9e809ec7b94e25c9567b2e1ab5))))
(br 56
(br 161
(br 90
(k 7 10 0x2ae2e2631d599a20a368a2f1d808659571d8fa24688d14aeba3469a1ecc356bdc344f61ee94cacfa2bccb1ff038e887b2d1715ed106f8e8b93ccf70356a9c688da236b30af3d916f30f70332cfa46ccb12a68c0e3acf)
(br 86
(k 6 9 0x45d1f0972bde64760644cd145e2a16668abc68a2e81a8e3e931961b60640d2e5791f87887be5171ff0351a9c15e7b22de640cf96589359986196f940d46f7)
(k 7 9 0x28c6d12e7b9153dd46f92525399e808cf51acc1ee7b798f7618f343c67c6d5623a3dacc3da3aab5790147c2be2681a4c61a068dbdccf51b441a28933d56598cb53887926b310332e3aa7608264d14490349cb4688cb40d4e32d0367868c4d1717f0349c754695)))
(k 7 12 0xc363c0448c7bb0e0e3de3647de6d10d1579070a791bcd8e7d0f3809b4ac961448af20622636a367879a074f1e6d130dee18e51bce030d0b363917345015190129cda14e67aa7291e7013e840cb36091751a244bde70186a54988f38092b3dc1671b32cf340cf620f1b4fb3c8399679c04fa237592c2890f30f70344b3cac8519671b40cf330d12f719679c061ab5))
(br 90
(k 7 10 0x12acb09565bdc5988568c6cf31961ee658659063679cf52a10f40d9679db465cc5126d18621442acc7bb0e362160629ccf12af714f03658cf30de67d23e2c4a733d967992b2c465c7e063cd2b12a44a7611f113e8d1acc6def0d)
(k 7 10 0x8b9864d0c3839e7011861363630de6d11b45891b68a0240d07202f3639f4818b1678f325a22636a38f8f3808f323f034ac9bab71b7bc3441d0d214b38da0629de60b129cb687c348d9e643cf765a066d609233cd1b1a21e6d18fa032d132539b44f8cf45a2e3051b53c354695))))))))
(br 134
(br 90
(br 121
(br 154
(k 7 12 0x978fc6c65a2c22d972f12f12f65a766632e2a247038099e11a971152ce37594be3e8708ab2d1fa09154044067689468cb97a5488891c04cf8192314b8ac5ca3c6c33d0138901454cf45cbd5e15e8dd648bcbe3ea308b32e2a40c388faaf25e25d9ecb95857acd035643dcee360f651956b69154feb34107b5b682a4a363ef7)
(br 91
(k 7 11 0x8fa2a67d6444c444cc7f2668db3d0f4d12a51845c4c459ac3f91545a54a3228c123e891164a913150894592a9d34d0422d0e1967f19e8b4a86788b8acec8adb5095188b89a3440606c323e889963050951848a249b8d8839127f47c4ed06cf8188f2255eb1)
(k 7 13 0x18e4bd2e12f65c051533d166b14e455014b91545a545392e1f48932d5eb123e4451f99915207334bd1fb78af8ba8c97859d063ef727e4ec57cfe2a2549fc84b1998958f90322281a2c0693fa2e662be2a8fa8cb112e378fe95afa6c4b91b8f851c7ccb8a92f1974180888a5f49097b2e2b4d166808973a8cb47e2b417b8a6a34459972f6783fa129b0ca8f08f7bb2d62a9)))
(br 136
(br 123
(k 7 12 0x32cc38da0632c3fa54711662aca37da06892882ac8b4798623ccf65ccd030c32acc64f93d2251633d671b3ecd40ab44cd4a22acc31569ddd45599661cd4618c39a8c358d34fb27146558cb678a332d621f69f2ac1966ac313365b3e7aa9)
(k 7 11 0xab24e5bc4c5b92f7d89f2ac44ade2649e3e4749fcd49988b9fc4e7aa71f689a06479035b8b745c2de2e890fb44d033d9967d57849e264fd337d94781dbc6593640d867d1f7176087d45c659568fc9c29a7f31a068badc51996a98dac44cd2765858a5e9e9533f13d9ac6c3f8a94d517337d844c8426a898ea8c2254665ac606cf))
(br 139
(k 7 12 0x51beccf40461a273318e33d16304b740536455012c4cf5590133d6644c60a4e8d91399ac497c044e9828dc5445636cf51cec808b72ad6241c67a028ac6c919358abed462dd0189abc1fd668989cc4d471f)
(br 145
(br 101
(k 7 10 0x10f21f1525f0147c1dd2a1dd1acf27a49cee2c51f15e2a546cf8387b12a7f1622c59e7787887ccd012b31f33e064d10133d1f818454fe9512a4dac43fa8e1e630ee454a30af9fe563bac61e8f15e57d1f8789ea9e4f13)
(k 7 12 0x125479465b87d60ac451983011f6cf0b7305624960243d9e183151466084fa1ea35bac45b946cf34cec28e4a2c2506da5645bd06aea3898ab212a383c7c8a99e9789f93efb2ce36156b11571f33cfa166a344c92877264cf97bee02af11b518a33047dadd623044dc1c4dadc6788d2dc9b4e982a3998a0a6b07141a5c963e21e4fa6c4d8952c4f626d6e504abac33551c949389b5bc6e0303))
(br 129
(k 6 10 0x13251a74b109d9dc58a6d830119632d62304998091b29acb7bb0c4488999a3e27e991833b80adc8d982116952c56e0ca29555405122bc9d68cec329a217d0144c6d464cc774ad96cf)
(k 7 12 0xb133c5596e26651b056228cc180845ccd9efb0b758a031315613e67dbca92267751bdc13551966f78d851c044ed46f7106cf7d8a313f80ade26af0548f6a32dcab89c7c5b9562ad3347d3a186c15885496f138089791318ebec308f93952ab7b89eccd0f04f553334789ec6d2b31bdd9ecb))))))
(br 82
(br 105
(br 123
(k 6 11 0x11f4ec95a76c12061174d4ecab49ab49da5e2569383982f90f67d8fb9789f93e45d358623d5611faea244fab6771125612f68c852b9d8559f48b112c33449dab65a8193b8f91f1873f4ee22f3)
(br 143
(k 6 9 0x4ececab09da7cab89c449282b64a689ee2625a752ae0f2315e6094b518931272b0fe1fcde9b2ae0f170f60f73b908a72a44bb465e14e952a562f3)
(k 7 9 0x3cc6087f79ac48392f79913608978fef358cb49789f23e264bc3cd8e7f1126095a9f58c44304ad9792f0ff178382b5627f23c4dab6344c723c6f9dcbde69322697896cbe461254995ea305f518fe17c6f1fd2657c1e2e11e37ccc7f1120feadaca5f2d20e1fd3f8b92b26e5e93152224a763abde715)))
(br 147
(br 81
(k 7 10 0xfb1f6af1a2448ff1b3dc1ee028f88b30cab1edee67cb445cc315afb588fb22ec122f1b808fb1f69f17ec30c388a444c9867d9edee1a245c0c8b9a31b679b49198645e3630cc11edf61131708b8db3d1a9d24a9788dbee4612657bee2f15)
(k 7 10 0x304ad4ac7b132958f7110f6888c167a2c6094e5787bced2f227174589d25e8babca39f2405158bb0526fb07b4c87babd5a48ccf8389da4667a2eaf8dacc898c7568f78d92383829e3f1314ef788aac4792d568c760881a76662072546c1b562c18088ba4e2a3e43e4f645c45eec3))
(br 154
(br 121
(k 7 12 0x8aa3f5914e8d3e4458a74b9154058e24d0160a54306661164dccd2e404a7266936395f2f15e4cd3a31d1b13663ccc7b1f9174cd82bf1824bd120bf609b422e5f2d8088d9172f6788b344999fc458ee9b4e857a2c7d9c4328e2c18aa8c7c84e95e3f98e7d25e8f8af40e56a720253a2e9e1c52f08360a341c55660be66646c979f246cb459c7da244586f7)
(br 81
(k 6 8 0x41c88bdc3049d998af87c8c454af8b91f878954dd5b7bc6c458bf4c91b6191b678f78891f4044953a60cce470323680897a1f010933fccd3a4e4ad93346d2f36c45ee46e2afb)
(k 7 12 0x8ab1caf186f71038fa2a7b90347c819867dbde227b0a97b91b3dc1fcf749a748b31c49abdf626663cb51161a3c18eb34387da06c74a86395efb46c6199f035f8c346c53e0631df622587117ba648092b2669b5897e41d2b7b840cc68bac48dbdd86c1)))
(br 84
(br 121
(br 175
(k 7 13 0x1212fc6095e4853b1f0c31bd560fed12628d3e451cbcc335916f7125344fb22eca468a315e8b97b3c8ba66928fb344579163fc96ca2cc8b468c726c57a2e5e25c8b2667f61c0431e4a26e66444c728caf7d87f1333fa6cfa24a7f61ac428cc724230cb3a58c35f9467f11eaf9289b0de45a55821ee7f4bc3fbe4e315)
(br 189
(k 7 12 0x5fb0c7c986f7083469f2619161a3652348bb0e023e4599366930e2a7f11e45e02345ee3463e254653451a47df24ac8b3ecd126e5e930bf4d91622c9b97849c951a7c87d40d869d1f668895458a312a16e028b978a32024aa2d1acf0af126c746e4a4449fa5f497d87720c7f6185b2bc494feb330c1a45d3fa6cfab1)
(k 7 11 0x7d3452522c485337d8a31fe4a48533255164b53f3dc47916cf68d941fcc72be9624e2622d461f4d122dee8d17e4452d22dee40d3a405153dcfec3088cb5ee8abe4638c78b83f9966628cc72bdf6618f740caf05b479a4fab1)))
(k 7 13 0x40ccf222f74545598648e3e1f71748e0267a0e474c38d81d55661bdccf8887bb0e5e990cf3dd5648d2f18e459ef3b2bc4955e9307bccd1b58c45f68f12b2469b22e0645c5893a106b13dcfe9f0fe45b3c44d2f3dce2116cf4aa4df644c418fab13dd86c11823ecc34443ee22757b90367891a2e3ee5e8d9b4a0cb60209f24df661995624952f1257da3717236a78fb4d91b68c8e2aa3))
(br 77
(br 175
(k 7 10 0x43c99986799fc1fde60fef368a747da0633d0313b97ccde68b11141e0633c8fc0c2c4c39097e97ccde69712340e3e4bc91a5ec1809073062ac70ee3ccc34e896a4b0307b969824ebce3e22e96c8c45bce2a3cd9ea3)
(k 6 11 0xa33046191f33e4707033cee4ab04fe459016390145546fb2ae51a2213b0711f9693aa313e8f83bc3c9f80b0647030b6304fe17e58ccc619a33f4b867cfd33458b11848b23e67b044cda245a7546f3))
(k 7 12 0x30460856a2d5e9312b608b188917031ee44cf71eec75692d454f783acc1ee80b06069188b31e2ec31f681889112b19989693b25345178f91d2231330cfb7b99e48c7dc5e2aa30f73f87b30d2e256928939993396ac496927153dd8e4ed2b0ee454f7639ec29e267bacd5e4cd1f33cf73446d2749d89155cd6344f72d0b3929867d88f1fcaf8bc554625af725ecf26292a5a99c044b65656c5516f3))))))
(br 74
(br 105
(br 121
(br 143
(k 5 7 0x3fa6d6217d567d09b56883a2b41558ab8c13fd056e6f0c1aa8a34f48d3c8892b4c6a7)
(k 7 12 0xfe7d196a725e09f2f6582aab4c10de479a45ccbc9d8c196be53a25c96a7632e5e4f2469da2e7f58ccc4791b23c48d627fa782acee4d9f48b9f8c18bc049986b25f3316e7f0b16394f4bd466996852cff171167dcfc9f8a763cbd261164f54f2f65c544ae6a2c4569bc56a2e76162539a495a4c1bc8f29e5645b2e5ef7))
(k 7 12 0x49b04a332c8f8fb49cbc81adc5b9ee3dc9f2dd3a27c609f6b75887d87dab5ef311337d86f3edeec149cec32deeab27629d96051ced26c1126b713d97b2df625f338392f157071269db049d8a72c65ecb7bbe411e6b1fe0227c7f16e92c7d62266b140427c7f65a0f1f3e8ad27acb16e8fc0d4f230378fe934b60e1472d06f1fe0e938aa0227eb728c28c7f5b8a349a561fc488b13f9bd3652c6f55c1e3f17))
(br 121
(br 154
(k 7 13 0x7baac84acca727429c8b26e2a8099e658f72fd1e1d43fc0532a91f2454cf459013dc1168d8a909808809f5ee7f5987325c459b445ccc7f53b042ace26088b0d6a92adee0d6559f6a98091140c8953b1c8a93a183158b89d7d8304be3fc04f7262cf4c8f71271533d1640d1f22481a6d4ea3)
(br 91
(k 7 10 0x16c3ed528185b44453c0d664ecfb498679dc8493b03659fc1829f9f29d998a09fe0245d4f0d249cfe2a4450315934c6d9e8b26633d1f53e4640d33a38fb1124da9c8b348454827f202182938aafc26d4f1fa088a9fd1f23645b3d1a4254b4cdf2a3)
(br 84
(br 175
(k 7 13 0x1272f5048d2c45387326ca35f8de2c4fe5044da56a71bd2e679d43f88d2c5413e87723c7f4c863cbc599828ad04499668d37cec3f8a733d464545591eb163c94257334b946505eef913a1fdee1667f8085b24e2a4ad9e8b)
(k 7 13 0x234f91034cd3f6793b7bd94929821bc8b2ea74594d24b5f246c5426d4e18f3b20663c94fab114f3aaca090a2e7e97d953a29c751f292a763e4ec26cbc989f232c98a667645d95ee14f6516741808c74cc5987f6583b85d18cff3b6091e7d1824da9d622d27d893469bc5692f53d36a70d2499968b8a93f2b3470d226cfa989d4f91363788d4ccec97a2d9f7b))
(k 6 9 0x455163dcfeb316653a5c4252d4cd627b822d672d182938ab1c8ba124c87f33d1653a8c4e881a74fe1fccf4588b29c55963334b88fa9ccf5187f22c2c6669723e67a8eda9b))))
(br 101
(br 103
(k 6 9 0x12546c918e73328c9993b4f63a18e470f1524c858cd41ccfa24cb0be4de45aa666f72a61dd2ba383a963478894914f4791c0c40d6e6091b43c49c1c9987f1cc8b8dcf552fb)
(k 7 13 0x3049f2dcab13e558ad4956f2309d56897a470f4d87c9832f46c91c9c4696e1bd531323a1d49997a470f9ea9c213073fa0648e3687823e1e23cff234e8919277d9fc91a770f60ac443d825192328c55a5c43e7ac153891a36849fc3fb0562276c1146898b781a1f234ec7c459f64be1e3ed0f91c5421e282779db052621ea955860a1c60a4c8faae2216255cd45048b9d86f55aa5f2f7))
(br 129
(k 7 11 0xad05fafb0424ac1afa7c2c4f7569463dcabc04638f6518991beae9360cec40676183014cadc609461472522cfb5b836a2ca797ea38db3c7d8136c158a7cb79983ecfe5fa4c7d8fb2c6769f7b85896ec12ca58aa422cd21559da6a898ea8d9f1116e13aa313e4b56e9b998b71330705b5b83fac537258f8a928c51c6c8793b4953ec10994ed4628c9d4dade020a78da8d9f23)
(br 125
(k 7 11 0x157073044cccf45adc809eea30b73f9ee4bc67add1630491c1d8e0bf92983011335ba74f751cec19f25479275688b9fc92a7267a2d6e3e4cf0da7c99f2f41d5249c3fceccf24e87c5c1fd6e97a4e7b898d961f1d6089d3dc7ba2497a76c122af922b1751a4c1b4f92245bb066616ec146cc75884cd827f0a999a2d9e1824860e1cc9367aa4126cf5490751cd5ef11)
(k 7 9 0x182f723e679097ba224562f0724a0c78fac4cf8391f1095890f47d3a28d9f0755c8c2a62225e4645c67c456622a4559e96c5c5593e22d9f1151c6c22d821ee8aab445526c1518a32ad2311651c5c2ad4e58c464e46c4451eab1563e48eb0526a35487744487a4c5392f43e0224d092fe2a17e3bc2491a648d912a78fa8d6f13))))))
(br 86
(br 138
(br 121
(k 7 11 0x439ee47d469308b978fecb13622c9728ca5a5e7bb1d1a28c978f828e5ea91524b91651a35262428b25e908a751a6c898a714713848c75ca355f5f1021967f5489332d164855eb71465665e7ba3e14f314249791aa927e1be5e8b4988111ac75788d04f1ee6f97a2d96d3)
(k 6 11 0x3dc4bd46558b7075a3a5f274995f1314d938519273b57bec6196ecb25e15269c4e3e053a35461eda7133ed5e43caf0ff2734d97230c33ec1fd6251b4d262cc93a8c51b4d5f17))
(br 146
(k 7 11 0x1271273fa748487cbee4ea30f346b1c5196213f034e8c734c6994d34de69d83863ac43b91349a75f227c9321c4b51a939a6b123a9d60ccc1f2cb548cb1e69b5798229689a35a623454a1d460fea9226af34c3e4eaa3498c709b24cfed324e69a8d6240c65aa4899e647606b749c79a468eb4d3b1f)
(br 58
(k 7 11 0x44d1f116f708b5198e22c9369ae48fa2630e4ef92065c9962e4af22618e1ecb16e65c0d4e0fe5198e69ae5622accb0a75cb4e3f231418f829d1665bde622a48b2bd6e3dd1f15e46ae448666117137bcc6be47cf708b23c97a4e6624e3eb969bcc8b96e226f91a6f39e92f41c54883a756e20f4130c3fac465cbda6f3152f9999131a71716e5489789d589f4b920e9fd65a6f30cb3cc9354be63f55)
(k 6 9 0x7f24da63e5110af5491169c4c69bcd4f3d2263ccf941d263ce06162f965ccc3e4f3538899e6af20ed349841da7173cd3b1f))))
(br 154
(br 121
(k 7 10 0xcb10999aa4459a6b90d3559733d0d365a060fac15495625c8b22a32e66d35ca1c8199632d561fd5e116cb0fe36a649db0552f715230c7f4c8f960afc19582504f95f98614e8122cd14688babd031827719e8b345362768f95e8123ed127696a2c99a2e8f9dda6a3)
(br 81
(k 6 10 0x2bca718261a244fa3cd113e32d869d91b40d9e1339d986fb7c84d23e4646c80a2afb8b9fc6890e8b903618d122ccb67a6c346461a33b7b84fced2f7d860c553347e2ed3)
(k 7 11 0x2c4f730c7bb4c8fc8c9d95e43d3321e3e4cf99c952621e93619073dda68f17e7b85fa4c33d26af7d9863dcbf81a644cd0f3dd2645c9dbdda62fccf09b58c8e06c10cf5889330cab1333b8cacf7b8fb1867da664ca4a26e1e4d23e46cb)))
(br 138
(br 121
(k 6 10 0x14e47d3b28c2eabd362bda623e57a256e811722256e2acb7969264bd968b0bf26e9a136a0c94c115e4ad974d2c89b47c932ae3fa42af25e23c7f9987f23e5611f2f45b2ccaa9)
(k 7 11 0x13669c94539124d9a234d3ea31125493eb7034a7d467da1ec110f95869c4d3ecb17e898d349546157133ed6e1366996582f912549893618893ecc305d44b4d6e15f07093becd357d347d91a2e56e30d3669c954643c29c8fa249b34a8d8317))
(br 146
(br 103
(k 6 10 0x992dc87b2c3fa428784796e23cff3b162cb99bec08b5bafe3b030fe16e4dac44dafe662bc32e9aa9276b790bcc478f35b5362068b3292726da2a3)
(br 143
(k 6 11 0x58626c145c69890abc7f28ca0b4e0ef30f34d858abd560b6d2cf303658b70ab2dcee4fac52f6982dcd33b8d34f9e4d1518658f6af28c28ceed389c8c898af28de6f9)
(k 7 10 0x1e6af18665877799fc938775ba8c49e762dc7f24ea3818a38b83f9470320629aa09dd970f918a32fc4b5032bd463fc8c4d877699ede7012ae659139d8a32fe0616e699dc9d9962dcbf81d35e627c345e72d0b7519a67725e87b2c658c14d89b5b87934547039185b95697b4c1565b9de9223c24d1ea39dbec4796e1dd47130d347a5a9dbcdf333)))
(br 58
(k 7 11 0x1a6a31869914eb713683a0633ceecb146579965b8cb5499419ecb3bae434e0ed11a6f914e5c88b3453632ca71977b26265262d1548899dc8b40c65a2653dec91913909039899428cee45ae56e344b969bcc4cca334e0e5348399ea9172b70fa2e90127733a6b4de755)
(k 6 10 0x26cd3a6a8c58b2c54a644cadc65a3632c65ade06cf19e1335ba4ea334e7634e3f172764593b22d52534c123e5f22d3b69840d171b29aa0c843bc7d6ef3)))))))))
(br 138
(br 86
(br 101
(br 124
(k 6 10 0x3faa42a6269715229d098f8a99787f7d8a1c24a1d2dfea30b78987f79abc51837cee921fe2a5874d0de49cecab14348d3b8e98e7b0f0f33f8a72cc51a2e8630d52f7)
(k 7 10 0xb73fc8c11a7f549461bc8b69bfc579273dcfe5abcc2bcd3838932adee4bc54c8e1e2bc5891a698b58fa5e952626188d97aa5e72b0b127eda22c9f5c92b3ee4616644d16b711698aa425e6f4a87f4f9131ee3fced2f45b4dfe29c970fe7bad45392f37b4c428c33f92f49aa47b95eb315e7fa5e8b79822e7731089a2da6ff0d395a26f716e699524f8ff45bee3b21))
(br 73
(br 121
(k 7 10 0x7f22c46b4c1fdf65186f698699ed2f45c84b29099784bcad1aa912e25689a433f45884afd5e27f097bacc8f892cb51f978699163fa548f9f6a34687f28cd358c5c57a5e0fe9d2bca39392f2fc7babe5622c93a8c90946af212f7898af45c4b95ea712e579ee6f8f9330ff270ff3f0a393abdf6f9)
(k 7 11 0x24b0f3dd1722e838409f23e53a4591154c3e56c3276958558a90de95346961fe571783b4c548b7908c37b8a911657adc2dc99c95434588b18d47471a292ced2f7cc4c2273b50e421b423d4657d0da24949395f4d24b4713ea192792cedf241d431a6448af24ea334d3f3b8b90f2bcd32db174848794657be44ce128eaa622fb))
(br 87
(k 7 10 0x9f89a8c9d87f44c5a9a2f79188d27c83a262eb30f95196e344a7484484f93453ea3919231cc4ecfea38bbec25e46c5e0e13f3b24251c5df6d312faca1228c29df67bc85161134595c8d5483da24424a53d8a33dd1a7f5984595c90a9229e567d8bf29e4a7b146899ee8d638459f68913651a744d98e1372324efb51a9c8ba4e26e3e3dcbf9592727a92adb3f7d9fdf2f3)
(br 66
(br 121
(br 124
(k 6 8 0x11f4f43fd247d87f31e925523e7da269284f162519fc4b9471fa4a94958fb998951ef139ea4b091464fc8b3dd8eb9)
(k 7 10 0xb114b93a367f116f70fe4256a30cf705fc95867f54cfc25cb55988d0fb2fcfec354cac5a8a33dd660fe7bb0d523fcf745c8496a224589b699314454947d4628c2cc5f51a34a4ac498a922964ac33fc5c13e4e2627da8c95698186928d2925592ed3588a51876d0f7070b12fd2152c953118669becfe22695d2461cc5eec7))
(br 139
(k 6 9 0xa589f5fc1c928a38daac4f92b46cfe31ca358acc536667f8ab8391b2670796863ac47f88b0c1fd4655463946b95b622fb0b12464fa8e4a12b59ac4ab26c2f8fea38387f445f6d3)
(br 124
(k 6 11 0x1a295acc55a461fe1e7bb0c7b87fa5e92a2d093454618ca92dd860e3432dd57130c792a864954643cc728e22fb)
(k 7 11 0x61c3c599a655986f714390bec0a93fcad8634c34e56c3839ee13e558a961cac618639eeab27ca39dc85f71101ed6ab316aab30cd1878ab4244fb0c69986d17b92b0fe4fc8492b1cd17dc8c4c5f626d863ed254c5a611b4ecff2527b315993d1f659587315484cc8b495a6c7236928f745acc598b13dc559171363b0e9230c44d16b708b26d867daa6421eeb318e54b0c254f73fb4da2ff))))
(br 136
(br 45
(k 6 9 0x18e54c8c638c734cfef307bc8d565989f698f92cd1779c7c5987f0b39ea34f912e639a6b179cac99a564ec69cac90cfeaa3e4b7b1c1fda71716e61c3d3f9287996e951a69f21e43d46f92a67afb)
(br 31
(k 7 9 0xf72ac63a46c30b19da0e7bb4c5a95212e3fa3ef75984cd12ab4ec538ff2563bcc43d6621ec7618a907584a5c1843fd7d625fb1de630cf369cac6094628c8bb4d3e146a727e8e9fd52544468e6538ff2526e699219fd558efb)
(k 6 9 0x79a5c2d5561fc95a5cb5798fb14a9791b1751a545188d6988723586a923e1a6a54244f61252bccfe7bacc4d899a3e895591d1ec8d2d6762acc317ef39587f0a53fc9434d1230cd33fd55f6c7)))
(k 7 12 0x92a26a931e7e8ba56274939fc4b9163fa672b7cbcc31cf9798f3848f9619a2f70d131d17518b511d689f29728c3dd46c755917157496468d9fcf75980f69726da2485664bd8eff08d83a5f176989b34d2b1a71711751936a909b1ec8d3f9eeb30b326cfe2ad3313395a9d2ef9798ab068d0c55c961e4bc59d0def231661528718c92a7cb309727686ab89be51704b9ee6f7cbccb71f))))))
(br 78
(br 104
(k 6 9 0x5798620e932bda68f0d38f883b4d5e44c69a4c3ee2eafa68d392a8c15f1b7d9a61ee29b497fa2f1b41d8634cf92364d8b969c5d4685)
(br 74
(br 96
(k 6 11 0x28d131365b946f31172d45b28de645da71f027e673b33d177d8b72569fa2e7f799173ec5b93e37ccda685045a2e7f28de6256f32128ebe5177da4c839230fef307b87b3e56cb)
(br 146
(k 7 14 0x839235baac49c4296f339d85bbe51749bec136fb44df24ed1b0694dc8e2ea311617e7f9f82fcb59fa567c9fc4856e8b1367ca8e761fc7cccc8ba8e5a3e53f45e3ef30b1799217fa2e7c890bcc5b947179887ca2ea35cb4c6992734c8b7992324e69bce56cb)
(k 7 11 0x41c69a8c919f622e263ecf925a8fc5d464b51f22f0769adc22d1796bcc5b8ab2dc9f7d8f345a56cb23641da60b9a0c84f94ade64bccb26651c6c27a95cce4251bcd1632c9aa567caac22e567cbce121f2b746c90c1c50642959f22e4ab9abcdf64bd071a62acb751c6c518a396bce2e85)))
(br 92
(k 6 11 0xd249828e76692268b9e693928224c3909f2b709ebe6662de42f322e113213e56ea342869bfc7fb3c5b9a6f365a2c5187dabd6e24f214d59611761adc8b9f20ca3cc5d6ea332e4a9f)
(br 128
(k 7 12 0x97cedfeb7097a76b77fb2c4bd96f3196798ff242f3458d32ac7fbec5791e1572d2bd7e4d9f645bce7ea91a68d921899f628cc11a68f32c699f6659942dd1b7da26462ac4ed6e69997217fa7c60883b4cfb46d0a2dc8da8c5b8bf6086924c8127d46fb0b7448c14db4e7628c52e0e79b4e3e2dc5fbcc8397e4d912a31a6494b77d92179aa451a7d5f17)
(k 6 10 0x11f51b042acb7146c134889adcf30b79097e2acb751c5d0a1138791334dfe79add968b23660a0e32d237d9fe41e2e9f14d2156e245e6f9)))))
(br 90
(br 142
(k 7 12 0x14685304cb1968890f196c33fcab59cf48d828cb37bc6eae16e55921a1a249b19f2b6589dc6c4ad5667b2c4ae7667996c12564adf7119ea540a33dd661fd2a858d8fb13e598ab4a91b3d88846acc5599e9565ae4136b360844b055e2267dd0d2f22f1b42821642a92cd97011f68f88da8c28df689add5ed1)
(br 70
(k 7 12 0x1471731c45d4689acc22ec10f360a233d598c163a2451986799964f8871375746d2532cff27e23ea32da83bde6a9ebcd6647c4ed4751abe2f0113e41c88b0c899eef36388da0e79996871e71325683a226593d4ade6f759ae47b895bcd9e11760acc9aa2ea33ce3e109599e73d888cf1eef319e3dde73519e172f779cad9695)
(br 158
(k 7 13 0xa68559371f2be4a608174ff2b2a4b365c3c9298227e366595efb0858d8b360bdc26da228e3e41cb74fc46d36d14294d65bfc5c858a825d0fe4dcad354a89b1fd352025d30d66f310f3dd1b21e7fb0d663cc2ea6cb710f9a8f39fa3632cab2cdee50cba910ab3ce57094a85993e619fd7311)
(k 6 11 0x23679c7c4ace2cb0fb4ad731114622f074ad9e28cc727c127a4bcd13131e72b41c28d66cb5c8b32dca31467f8b37ba2627c9b28df6851f619f437babda34d))))
(br 104
(k 6 9 0x698d3579133dd0b1b0f989845d5efb3de3692a8c639461fc61966a934d0a33d5e0d330dfe97a14933682bcc75987f5198624c7f296a369c5e5b07)
(br 128
(k 7 12 0x9f4944d546579525998f4d4b42a67e152a3908a33ec30d472d63bfc8d9831d0852be362bcc7838fb08397e6d2a50a57c6d4629a8ebecc360c5c5998e1173b5488b1072fd4f9ab1c8b986a9368fb30c8b1173f24ab314657c5d1a4fcb324a2258645b1e5af3)
(br 92
(k 7 10 0x10720ec311af322e7c9073ee6a2ccf93889a94b41e2f1b26a8b9f2fb3fa8c2364a4ac95b0c618f751bee2222eb33ec9a8f7368f746b0e0e2147bc44588d6539267b86b45a35e6c718e7ca2e8d88d1f32b928fb4ae2253c42a232b12a7c94f4ad8e8d79846dfe1fe2eb31e68b8a37d8f33db1e0ed3)
(br 146
(k 6 9 0x1f6a334c838f35f9a651acc9692f2febac71fe1467f2eaa44bcbf79857a9d1af90fb08b63bce223cc9b41e3e0d37da1e79cad0749851b4cf34ac9b2fc28c518fed38bc1e5a95)
(k 7 11 0x186a309091b8ba154679a2c2371751acc42b1c22ea38d9178392d08b59a35e61e68bc7c7d9e69360845cfb47d46ff1f68bc1c1a5167d92d234e2f312b3cd074985f936ff41c45df245bce5ac108b798c77d92b0f328d8efbaec469295))))))))
(br 90
(br 142
(br 129
(br 128
(k 7 11 0x26ccf27661a461fc9d2be2e22c9dd84d167a8c688cfa789da4667a8e4e28c224d151b3e8648d3b4fca1c5d371b0cf4191650c28e77570e225cfa33d2a7b3b87b30c1ec6351b3d1213eb113e954db0413237d3d8624b35045995474367b2cab93b91844ac43d936956089b9f8b113b68a8c45a559eb7)
(k 7 14 0x659462256e8b861936ad226c12263fe4aa332c32e6292845d1256a2e26b74e84ab056333226a18a728cb7688cb2aeb727e254a37fd0e6228c4aa6c3047b4aadc8b8a32556ea70954dac64b29056b054b518ad28c68adc4e963254d93148cb765c7c549722a662f71f61ef2b8d89592b556582dd3a9519632cb0a8e8628ca1a556e89988658b74ea529592822516952368f845a368d2543f8f69d92a8da2cf))
(br 123
(k 7 12 0x49c5998665aa490859b2e56b922213e8dacc2adfe678cf4ab2e56908b311b55966445f633d96959a8cf236ab16667b2c5998630d96ad54cf459a5e28c4ad522266a858d859cd44ad9e30d5aa965cc448d66484c3978a32acb38d8cf19ea92cd9701)
(br 125
(k 7 10 0x16f331a2af11299b2c568959290f53445aae7a5782acff9ec8596a71233052a27ca931c6391760a564ab109f97a4e4948ba432f30546484c712351b4460c5d5e0ff45c85970121e27b1b4ac256365cc862243c13d31c6d2a4cd1721659014849f3455ecf)
(k 7 10 0x4aa9ccf19e4e93d146d18f8cf274b192aac2cd9e428cf162af92c6cc324a47e6227a63678cf90b2c46e022acb3678558b3678ab58cae222cca38f867a54b11318d85bc6e032165bfc9fa2e4e8ab157112bc116b790b2d4e0cb5492b25588c125ea3051add124bcb735a145591751c7c6896eaf08b7fb2e0313))))
(br 103
(br 129
(k 6 8 0x83a8c51b4427d2a1ec49ca953b2d627d027c7b4aa8cfe22c949ed6e9d2529a9523cda240468a563bca52a20c4a94e1f55ecb5889511b3892b0723648d2984b45468d)
(br 121
(k 5 9 0x8d98d3f9ea569512b9388d45946a927a4f4d21747d3d90915e51c1d1ab31079da3ed1)
(k 7 12 0x83c5c91a2ed122e13d34a54a32c5fe2a428e3e43eca9510f5952a690a95195e9f08da5442a1e7d54ac646ab02360f4b5190f41e5620e90d34839a2a5a3491a0e28d517fcf636b312a1f521246b39e8b3256560399f439a555651aa4254fe1a55215e51ca51ab38388dc85fecb20e21e778ba7627d0f0549f67a8b8889f2429ea2d5e0fab12342567a4ec8596fb)))
(br 88
(k 7 12 0x45c3050746c0c63a070911aa50f38d81967f95c1c4d91148d5679cfcba2769b246ab1178fbcc1fe56cb047e467b3053624641e527b5bc0d3a40d0946a54558ab57879a6c7989b9189b83aac3fd822369b83b2d2a15eab15e9b4f8a51361178d99d5661c1c30d4af3046cceab83b2d522aca4b0cf36390707b57bccc3123538f357b2c48d9652439a54590e70147cf616499a3f352468b9fe9560a6e067d)
(br 128
(k 7 12 0x83aa432dfe26de7214bc81a548191714b0306b9d997073454641c15268a1edb030c141ca381c5c32d032be0e14f0368bce9645e5e8d0a35792328cf38f9962dc5b91aa314152e0ef31a23f9364a87b344a9aaeb74d5472381a741731b9d8f357883aa43eacd973d)
(br 83
(k 7 11 0x1173cc559fe07b56aac59a2ea38991b28de71f095a54b38790979859c85fecb0b32e4954692144c8987b4ccaf7d9e687cf4fa2e50956c445b64626e2e7985199647d0fa5c8e663445b85ba74ae3d91a9528ca19fe5bc4e5303)
(k 7 10 0x87b2c8795f1734428c3da55360772b8ff3da556e3441ed6e9507b1466252a8cff032763cd9614b3f8df0716e51936ff087a6cb727e96344a551c8e07331462dca38999628c95146d17987fa8c798955bb2c2dc7b4aa2e45cf390a6e071f))))))
(br 86
(br 146
(br 88
(br 105
(k 7 9 0x8fa6c3fa4c40e461e4a4a15822928552a7c3591f3d91f2f881a954e27c3fcb95193f4942b1c47cfa1fcb72929dbfc5191140cfe8fc5d1a40c8fc5cff08fc5cff52d250ab31fe8b8819fe8bb04e61ed3a55d3313e55b1d0a48c83a12f306f4d92959bfc598932530352c5cfe95)
(br 99
(k 6 10 0x23c951e67d8f9294c199a3e85103528958488f61879a55667f14e20e42887cacfb88a3c1ee06a76181ee87090c33d83cb0cd67da95462067f212899ff4708789c7d668d)
(k 7 11 0x3cc43d363ccff2b0fe9f20f170f30fec32ae4ef91174f89305b8f9ed6e43c908b71f4cd364a47b3fc0c8ba4e3fc27e227ca2efb3f91711749ace1e0de7fa1e9b07f99c5b43d371f24e1bc9f3fc33a95373381b0427e2e0a5c7cf7230fe4fc1c46b043f93649d3ea5819171494688fd250aa523f09598fb40c7da067f896a128532c7fa3f03afa3457d2f0eeff999092963e9b0f33d8b6559037dc9df2a3)))
(br 83
(br 129
(k 6 9 0x7fb0421cf3b28ea21cb73cd3af910e7d996a5c8c3062e26ccb28c7b918f345c4e996f9908ff45e271f0d35298221ecb918b73cc549a723a595148d463fc579a660ce47fb2e2729)
(k 7 10 0x1471343c24cf945d23898f979abc48e1e90889ccdf2cb13349df263831cf999bcc6998e9f8c713ec199bec2ad8e54c3eba43c79a5e89b1c24297a26c75291360cccab11196918c728dfe484f945de61969d0f965aa4af31cd30a5c5e467ca8e271f))
(br 78
(k 7 11 0x11345c8b8d3839fc68a8c579262a5970f17e16e93879461468e9312fca36197c519ecff031e626e062470327da6137030ab1ee42d31034d9a6a37f879c1c7f9e621ca391c0d971f1463461e27e0634ca91a6d11870327c1a6ffa9a5e1a6d12465faa5864f90e0e34c89b0c8ecac1be3a21c6f619274fc0d823cc6195651bfc3ecab93c1c5496f1307f21c4fc9d86518c31bcff3cd3622c9b5bc0df333)
(k 7 10 0x44d1722f0f0de8797f031079993f2967f818cb2567da1d1387aa440cb35f93989abc979174ab4c8b8528f67f234a981a8c1f34b8199621ecb40d823cc2ccb7135785f956f906b8bc0c7ca2e81bcccb51868a2f0722e90c0da71f))))
(br 82
(k 7 10 0x28caf34d0f28695a6215f4389c0c44cc78895e136c7136c122c95a6250cd389ca606a718e8184f92ad38984cdf27f1f281a8c51982c709f9db4df6b1146698ab878ab22ea3234d3899292973909b7f89b8bd0e071f2068fa561661475d818c3639f33146a4e25690c4c5758e90c444eca794f4d1275798c0da6f7)
(br 74
(br 123
(k 6 10 0x40cfb3d93ea3132b3037aa5fecb0a98992b4c6062266f43d96305f6932ac2ae561f69f196ab8988b32dfe23e899f73932e06d3)
(br 143
(k 6 8 0x4cc275a2a30b363917518d145da6ff1a25993613b23559970f2260d1266cb390938bd0e9616f292659703)
(k 7 10 0x117519a660bec89c3c30687030cb7fa2624ccb7d8346af3181855bfc22d6e69c4c6592f9dbec26cde4f93f22ef90b295b052622cfb06d45c4d6f0399a7428e2643df644c7d9573d8889ec3cff4ac998319573d87be596246a945c50e2e15269cc56e147437fca606a70a7818d31a6a78992340c21f3b7ca2e81b04c72068bb4df6b1)))
(k 7 11 0x3eca1a27032071f1fe1edf62273f116a8a5331818fb32d037ca9c3edf22cda663ac41edf67f9134fd3181a7489a563fe428b913819137c90311769c4c8ba06638b79087f103b0b0465972a331df2fb5887caad0f1f31329689c0c51a5f178f913226cb0a990a06fb049b0d5240da640c81a56d330c44e06fb1fd34899138199669903485f73b25669aadee85))))
(br 128
(br 141
(k 6 9 0x2432d02ccab26cfaa990a142a64268abc2a566485161fd214d91729e5fb0c93a7c5f8ca68b3d4703)
(k 7 11 0x57bec24d1663b0c7ba2e13ba8b45178992124f1715f357da8c9988b9fd3324e8ba8c93abcc77d84d9a27f31c6389b31eaebf0772a495a791747d3645ccf30d7e22caf22e67d449198630d369d68a8e0725089b1d1761893c5df628c8b0fb494f630eae77126518cfabafc2fd4328c3798757549574aa6e06c1))
(br 146
(k 7 11 0x31ca347c55ccc18e51ac4cf4ce7633c69ac622fb1f22c4cf888c728cd38fbfc94851aa48dacd9e2cc2755289aae3e33d1f68c3c3056217e994e89d5184c8a38bd2c24cbf4c9469b8f8519c4a9126950c78989d5f946d1948c12c44e982bf17e20c6b1c51f68a8d9f03)
(k 7 12 0x17e4bdee67a8c28c51c0dee1470367c6c898937d929099aba4c4da9ccf81b0422e3663845e3661c3c30e468dbfc7cc4cfb08b6797e46d870351a248987cbdd861632b46e0618681c6d3a099599867dc458e3dd1b23e7b8fb4ad6311698d309f2366318ed37dac4899037dbdc7c8c740d328bc7d46b906999eaf7d8af40c81a9c7da06cf8d91340c8190324df72921e15e9381c7c81b3d46d1))))))))))))
(br 121
(br 98
(br 124
(br 126
(br 82
(br 146
(k 6 8 0x22d032768f8bf81a748c8bf3ca8e16c792fe96a3053a2d4245d192fd2681b1c4991945d4281b4c24f2ba487b22cab9f8a31266f20c82a5ed39d93b4ad5f4668eaf)
(k 7 16 0x57cac44e5623ea3998932be5e28d651275d9bc642bc99a8e3e099a2d9a5796cab34c1f55ebf958579471f2965f8bf6992757cae2a2fca793e97a2c4ad0e45d2b5f93397b4c97b1c5766e9791534e66a30b6af8c9331a6579172f86d248b8444936995f2b8692b89844cf62d90655abc99a8e3f3922e2bd0328e3e2ba5d2ca890af4194f4f8cca42853b40e3230ca78990328e3f31))
(br 85
(k 6 11 0x931270d4444955e24d171325295866c46671719a2792b1ac9533513378a34789d3346399a814453e253174955f2703367f17579274cd471f)
(br 91
(k 6 9 0x1269d93a0649c2e4d71751d2c57a0699a6c9995ecb1378c91520657a97199384995f274fe264652524f1327ea5a2281cde2e8b)
(br 97
(k 6 8 0x2e51944c45a844f6325fc0c32c87a589f27e8b8997ea914b8b89f93a8c52e2e17ea106f4eae656d3)
(br 103
(k 6 10 0x8182d8ca9340d169d088a2e4e81a9c23288c9d162fe06a910a52cbf49a3e20c5b9391949d1f81a8c49d2f8c8cb26c9e906a78f8939bc40a0e4aaf)
(br 136
(k 5 9 0x22e53d45270b65f8a769cac8b94f1f05651687255825185b304b9669a733)
(br 64
(k 6 10 0x65b04c709ea668b9b8cb3791f45cb6cd0834e98e45c9ea0b2b69a9c9d95993a66197598faa4959270fb2b8a88c9f42da2d259e832d2a669be3eaf)
(k 7 11 0x93c65134542e633331971f22693a2a4c4fe40ccb358a92e6662fc6093a8322e5b8fdac1729d304af9391944c57a0717a892b14257cbc828d7278a81fd826b2548bb366649d0312a66a0aaf8f9bc494b9173159588b345258984fd17139b8346a299c64519171322692a5715978af28c6896ca5a2c16d463049d35c641ae9a8287d2ec564e4649ba575124a95c562e1fcaf28e3e93))))))))
(br 99
(br 85
(k 6 9 0x88927251eea1a7f132524fc49d2e4b1710d9f8af19b4fad94e27c92abd3f7bc8c8a9154155a0fa8c9134491156c569a2933566c9c334be21c86bdccd37886a335715aa111a1a61a5699b1132d3f33)
(br 79
(k 7 11 0x1272470744421e67190d14c6463441b5266b15e235268b15acb89c14499a657a720b7139fa1229cd39988b1a25697e5b7bc9497a6e9c8d31a2c1226afa59179f89fc4d1729629cf67d99723a8857cbc97a4b3b7b93b2146694b4dcd69319a97b2e670d081a797e4453b32d5a49d234cca6cee3248ca5cbd332b2cb4ee1a49c45cfc65cbc458bf92cee262473f15a2069b274cdf715)
(br 82
(k 7 10 0xd6a70d68f21c4557e4687d1a66b1a28b96d1e43a8c5385fc35a21bcbf2b67b96c81883d6d5e8d21e4a10f3b44492a6a8a912af7d9ec5763282a2a1bcd327e4eda6bf0f27d20e68a364a12f37a6f5b1a28b8551b47992d2c1e64a305a33b86a4caea221ef6d0af8ba275d1423cab64a13f2da6f1382913111a3c5d2f12733868f72e713092d1d274fe265b0ad50a1e2a8b)
(k 7 8 0x11321229d338c85196c5195f4d21df7151460d717197094792f10a65cdd4e2132f0ff3349c341962bcf68d538468faaf518849ac4ee2a5b29e8cb2c468fa424f27b4790d2128d0f22d9f434e0e7f1024291a3eabc3687b3eafd2725))))
(br 81
(br 138
(k 7 11 0x276f715f2911e18d5e4fc8c7dccc5f8cf4288b5089b05cc66968b578a5232929f4678d34992552a2e772f04f96cab2955a22424d1624d3f3d0af27cb655ab6262b44f1869f15e13e52c9676536928b8c85349d4998656a7df727136444af48d2949df62be1b171334e89d94af731817d567d4f856cce2f1f)
(br 134
(k 7 12 0x52c4c295a31f2763de26979478b917136a73463f39246979ee48d5e4bc55c8eaf0907f4593e3b91722e7f22e9f4bd0a44d2f45d262127d9172f25f1757d2c222ab0d1919575b3ed3e67a3e14991a2e8524e120b74f99e8524e6218c770c64395249a94358ad295a2459f69f08332b3e7733)
(br 130
(k 6 9 0xa119e930ab27e1227da32315e83a1215b2f41e9624caf4ee4e4de07250c64253e1424995e8b27e962969f28422e7aaf93c4c295a213f3b2ae4e26e071f)
(br 146
(k 7 13 0x8fa770723f1704f34e0e22cf734e23330af0fe464ad57a2e260d656d953b838ae95b498bd2c52c8cd1d3a06d27572127473ec646193b35c1c4693ad1a690709fafa96a3c4e7a45c55c4c3c9f4a556c9c19e934294b51cda52d474e83d9174757868c9d471365f95b2fa493719e5fd1e230924e99a6e2de7b9d81e49d35c1c5fcde9703)
(k 7 14 0x1f68fc1c5ad4b4583dda29f2968b98c4c2265d5093729d0a2349d1a261a14d22dc11a42a7da224d171329e6212fa494efb0f74fc4c6096293a77033e860ccc4fb0d73190cf5b926838a4a7caf7d92f11624d3f2789c244dcb92be8f33e663ed33919338fc441a29f9888d3344789f33ed668a142be7afb9382bd4a1f4fb3453f2383a224cc55b4453a671140e3e1f74b09fb18b94ecce3335)))))
(br 153
(br 102
(k 7 11 0x2e4cb40c1fd6f0916e1024f9267f13ed35888b23c699ac45a05560feb11168156c4422d3e41d4a41c34c7322d031155cd45585287758a6c588c14fb2c8ba56933f85693688c5d1613e49a94498cb2153eb1222524858baada70d)
(br 105
(k 7 10 0x29a4ec1c4ec64848cb8394d0b12a49fa6bde232513b32e9e4bd3614d58c44cb958534873fac4535629f7d94f32c9d8cc541bc9f0c39ac961213649cbc9f8c89f24c5369e9fa153b25ecb8a8ab049cfd627f08755a3c1f5629f88cf4548889a49312acb13b32e5e7baa53e24d112228f157a7a7e4d5117ba14cb5592324cb95887ba7c7bc449f962a594997a4d4b0d)
(br 78
(k 7 9 0x1352571519e4fd9455c7c83a1a4f63209fa7a7b159da2c47e2a277151270da58a723eb79e9fc295366191f559354961226aab4ec295571f86bdc8c94b13e26d86f7928cf0c12b4d60bab92da7c4dade7b03)
(br 96
(k 7 12 0x1524d94ecf232a6aba9f13e25f1912afb45865d2c56c7c4a89f58becff151154d87f538b11194447d40a9d9e1fd0322d6e0d61f6459a25d409111031556d6439916b90b60d12da548d3595b094fcf45388316d3e27c4fd3e4fd273d09f1bc3765cbd1615269106a59eea527a7b94958c24ff0d)
(k 6 9 0x32d17151ee618c38aab4379568b8b10ab92bde221972b8ad3419709a58cb4bd164ec55c7c41829a7c8f55c441166f619561bc8b678cf47b2def0d)))))
(br 63
(br 105
(k 7 11 0x1030cd4165691a2e11540a232b48d4e9f20a2343ca755d929234ecfb1116087bdb51a17f3b4ecae2a060afe7688cac53c8d1786a9422f0d9189f98653c444dca7abc2453c1432ca74693f9e8cb29e9b151264292a539970d9580a6a136db48693b53d1aa5222818ce658cba782e90b7b9d9f44466e25693a3c264ab1)
(br 87
(br 171
(k 5 6 0x8f89f8996c44d3e7b07727e46cb20a2954e27c7b1054a90538a4e132b)
(br 189
(k 7 9 0x4fe1a3ee7b232069fa731f20a3ed139ec9c45e9626e7e09b40a7e822954e294b152c932fcf72521244484d1e6a44c40cf4f729a468fab112752e8e4ea964a52c678fb49cfe1a24e4967f3d14a2547149d1e0b2b)
(k 7 10 0x1171313f1f15b4ed3f2310da8cac32e464e65703056a0e8b8989f91892d1c8ad3e56117254562f4b0ee27e0a09f92a2f4b11540bed2624a53d7d0327cf61612b62aa69e4a745c9c1ef3b2822fcf73f9284fbdd031f73f919472934f29ea3c0c2969e22e8ef709d8493d7d87116d173f9589296c44d3e7b1055694b83a268b08e25513294de22d0910256c94b72b13d8a99a4f4cd56bee4f69)))
(br 129
(k 6 9 0x30d09061ab54d7b87bdb697250c329dee5f8ad2dca79e92347e0a29f053dcbf13e6196e4ad7f4b92a744094a32d6e1379ec2562cd)
(br 123
(k 6 9 0x3454a9b12b52a9c2126d27a8aab6b29f1623454acd0ad4f9860b71f52a748491f8888b32c65c1c9fc448894b65c264a09b9d997251972b13665c7e2a1173b4444dc7c9b98667b2e1aa9)
(k 7 10 0x15a44eca9314aa121a8a893456273b25654852cad9b111155690544e9a2dca7113ac95784a7e7a2274d5492524a8aa541a47d8a895d5e133d18622d6e27d2b47e2a47e4b130ad4f94e5b987054e87d94944516b722684a6a44d1f82a7d9b27)))))
(br 54
(br 105
(br 171
(k 5 7 0x29c10b2b55882a1b2b539bc8cafc9892b84a224261a29e329f)
(br 180
(k 7 11 0x26cab4bc55865a9e5e5f1035292b559bc294a16189fc8c9ec9c4467e7bcad568f1ee49d2f5388acad0d162425433d14f19ac88ccdc8aa332f1f727b787dc550d25e7bc95524653f22a84cbc4164a849157dc9d269f22a8c89daa64abf)
(k 7 11 0x12511e4fc8c39a8e49866a3c9f0b153d3c38afea32b45c4f90d498b1284cb21a92a7a93849194ec58b2e2b2f092a7e46214a132e5e22c8189f429975195bdc27cab4287dc5542455174992b1ee58c96233f)))
(br 123
(k 7 9 0x2fd56a105d4d93e2727d55c7c2fe4a6787b22d3e61c0c345094d888cf5354f90d0a140e6aa50f64da7d4ec10d2429964ae9a32ca730e1a33cab29c55c24c39a89b23e88aac47b2c4fe229da0665da64aa916252881a23094f88b25691c2556cd)
(k 7 9 0x14d27ac11052552549855c163e9d19a2f892dbd3e1f69f4992b6790d44427e5692c4ed22133d1420d682a7e769d1023794a5351124d564f53ecd93a2c5f8b12fd4b92884afc4d63f051a28494f345092dcf58227cbf49429e3223ebf16e539e6f73d0a795a468f87947e4b054e852cc51f11652cd4459a213f2784cf59b03)))
(br 45
(br 171
(k 7 11 0x23e6793e9d1093453e2468fa56ab113849a29f66847da261a7c8f840a7e26ab4ebdc5b8d1498126c12767b2b30d3f03021a9ec2656ab37849cad7e247094450d4653ed30cb8fa261ee67c5466a7a2ef2b8a86f33d4182c7c2757241c65133e894a7b131357ba8e679050e25492b4749cae12af)
(k 7 12 0x86cac9ea4b13125a58cf95845c4d2ba38fb212828bf27a9586cac958812fcad4f64b139fabc9288f27caf4fe4609386cfe56d313d8493d8c88515aa992c0c276af2769d9284fa7484a4aaf9184fb045299a8b27446a4a4588d53d4784abe56f709f9e8ab4684094246d344a94240824ee70946cf449502ad578ad5482bdee4ac542be7a92c244f93d4955f1322692c153a10a6896309213354159b27))
(k 6 8 0x4994e6714e1ed3e7315627e062acce2ac7ba7ce6cd0f75393561aa4498499bd56538b121aa919a4667a29e1a854fb4c4ac38c7d562949f3d886cad4e0ce952564ae6a48d2b869c612af))))))))
(br 88
(br 134
(br 166
(br 90
(k 6 10 0x13626c7ba36bf11740ce5194f888a46a3549a43dd06438870f69b23cea1ee579ec8f40820aa420d3e6913e47c650b5918e8184f9ee360f6811963dc45ee20c409ed5e91)
(br 99
(k 6 7 0x9111e4f926b912b2ad5e4ccab88c5c5f895a66d34f8912247f57bec97a9e4bcca32ca55655a4de321fc7b23c4f91e57a4e56a7)
(br 81
(k 6 8 0x11b23711236af29e9795e2bcd346c4bcc6304d352ccd3efb11124c8d91b97c6481a6d52a72224cd2f3b89bc6e06c3)
(br 153
(k 6 8 0xd27304fbeca734845d2b34ce54a7f08332cfe245ee444cf538f721d86a912f2fd17a48ab26c933b84f222bf548548da444fb429a436912911f688a953ed3)
(k 7 11 0xa73494b5d21495a2e53b044d94e91a563bb4c53885174a5928c329e56a914e49497b0ca75493b0f71fd36495273f136538fb29d272f699b43dcda3f9371ef2f4ad5248d2b4bda64bd230ff2b57d5c8d8cb7b841aa44993717196a70eefb5783d99649cbd2b48c528f75d1f62058653a1429cbe3dc935f8a74f9b5a691)))))
(br 155
(br 99
(k 6 8 0x1ee22113174ad273f07f5692d519263ecf6a507f9d9f629d3f424f627c84aa299a3d97230a324c8934a1221c931ed4ac1)
(br 81
(k 6 9 0x1fc50512294819fc8da3e46505824459ea91393295a4b48dbed09448849117da258211b5ac459e40c44c6c7da8288ccc84d5c9d9f623e36692128da16469f)
(br 105
(k 6 9 0x4fc5f14a29582a72b2889115286142582bf1119f84d94f11608790c6a7918a4c4456d654a7f1f65ac524d266c45822b646272ac984fb9f83d919564b6613ec2a6a229cfbac933a4c454a9f)
(k 7 11 0x27c5393ec12a48f95988ad427244a7d9a0a5a8c4552257110894fa576d609233061229ca8a769b0a4d06da84885acad461aa6367f27e14ea915947ad646424a72d5830313e19e614d82ea229b32d5242488a9d82505594456af7))))
(br 67
(br 99
(k 6 8 0x1ec99a5e95a76c1156528c145d2549854973252c2ac925a8cae233f1262b6b31527ea38fb32e66444fb32cff23)
(br 81
(k 6 9 0x1232473312367a0e751234da0f2516b3b0abc4c8f3490a5ad334ed1b3ee22272998fb9d96d4a9f0ab3ee0e424fb1864677)
(k 7 11 0xa9999224f55c053a4d945ad650a8f85ad66233f212448694258254827cd252b04224794db34a9065c8ecb09999fc26d0733ca592a12424a7608832ad5227f49103410cf42d6454ab3115abdc3043ba2253c5ccfcb6859988ba1253b0430ca7aca7e853684fc8c5fc1c30d0b3f48895c1d1718242d3c449114d8a524d119c885accfcfed3)))
(br 45
(br 145
(k 7 11 0x5ca7d2d15a24536244c7298534ad7212252a7c4db3d532504fc6caf31e9e1529b31c67abe7efb101a4a3213e479474154ad4232a5a8a9215e910a326d2266d24a9a0c5c2bcd331c4da8e5a2bca7a8f1b4fdf62bd1b4fd6b5911e15e47d1e5a0ee44937499f8146852b68f2d4feb21fc8d94663a3c6095a9f2be8309)
(br 139
(k 5 8 0x46a4c48a131509326d9a84b0415b2d4e54b591390a9a8a93335286694b394cd824e5495667f11)
(br 143
(k 6 8 0x5045fc444894a9c972294914e48a99e52aa4a7250b79f8c14fd392a6822fd39464a98888533c4dcfeb2b5)
(k 7 11 0x2d67f250a54467e10914a48d267ebf92c4c9d8566731109f8a89560d04679155acee9e4944792b2d18d0325a52982679de8e2bc84986912b2b520aa0c967f1b09b34cc72bdf684867d642555e47d1c51e365667f115acac9f93f146cf3068e3044ed525ca1315a08969a67ba945f93ec111e1fc8da3e9e7bb3c295525ccfe2333))))
(br 34
(br 177
(k 6 9 0xcb1cc39a9c9988165a7c5a95e31caf4692a44aac294ee468fb0eeb944a8c35863c8d9628d568f1462fd8e4bda641cd36595693)
(br 188
(k 7 11 0xaf22e9344456a232d0ee578775184465a893f8773ca942accb63865a7da640c478f20f31b48883449dd46106a50a3cb62e8957c8c478894e4be1e4730d32be56559dd7211ac728c849fc505f6911e64a15e910fe930fe9f65c1c5a87f55c97a768357946cf07713ecb3f8e6518732567f1e526c1)
(k 7 9 0x12d0fb9ea5b2323224a9384cbc33c5396b23a48a3c4c5acee73052924fd2b1f73ba8a5a146fb34c9da0e73110834f8fb4983cd845d8a828cee39a448b8d37da4c8f83869a568dc5cc30775198e5792d3fbed4b59)))
(k 7 10 0x1259da944795e4954655d1c92a324b525a8c8c10228d4b259cc1415e77468c72e85aabd0223c69946639dc63b2c5cabe47411362052314ea54885d16a7b4a91b17f2f1466396b2347d644ed332731f1733f4889f28cb944851a3c5ca25560f69123c895a8ad99653ce457ae51b11))))))
(br 99
(br 150
(br 125
(k 6 9 0xff3d906ad860bfc55afe8e570be3b9464fcff4187320d3e53cff08529cfd0f3304522a9faac877f8875f8a527f114f9ac2593f889130b73f7f94a7f)
(br 62
(k 6 9 0x19b094548ac045362a29f0391c1c9b8be9dc646099a2fccb10aab0ada4a8c60a4e8313093958ada8cd61270755c5c5491340c4986d52c649194aa9a692341d4920e48e92791263d94791c260b25)
(k 7 10 0x6694a792726d2335d20e5289320cdaa922648e0b490da4687fa8c9308aa8f1149cacb622241d5b51914d60db111fe4555c5c5489f20e17f25ada4cda48c92cfc89d6cb656e6e32c479265b21ca612c92a4c4f915224c149cac9ca4a56aac3ba222474f818c1aeb2c8b09)))
(br 138
(br 166
(k 7 12 0x819288520d4317142b50a1429125651952457a8502fb1494652229d728d24a32df6122cb2154ead25697824e0e80a571726697a56a726623244a7c7f2fe76fb6993b4bc53cadee157171594f956b5172a4bee7e6d125a49494952620283a4a7b24eab27ea4bec5ca9292cad5e49453ec292cac49cbe92d259641c83aa4b946416df648d2b7bd26767d)
(k 6 11 0x60ca52509fa776da8a342fd1994d7492824d83294ac95abb3b14647927253e8a49274a55efb495194ad1a44cfb4ac84c955a5b099a5685494fa32c7da5711468fb1f684b2d5a87))
(br 130
(k 7 10 0x14995c44157074ae26404a714e44eba7d91ce489a0e5689f9832b2fd075a92b2b54f2918207b9cc8c46b0657090ab24c4992b889ee7e1e46d292a334c7b5290314ecb40455a761ed5e28c7b8184f9fca7659f64615649cfe0f25)
(k 7 12 0x11342428556ff12b84a4c3355624e5656c4415641b36220f73ec0c7bc469a7b22244455894d759709a7836b2c89a1288aac81a227b9583dcff1ed1a2850332cdb5d163539ef4d8c8ff44d174441ed1e4fc0d0956c8c2bdf62bc938ba264ec7fa2f2907d29e334d818bf464b90daa988a94519264ed290d68d08f94ab455b348a13e47926b913f94a328111e244a5358ab13ecb3eaa69b07))))
(br 129
(br 146
(br 166
(k 6 11 0x334b5408db291465a8cb5745909b24c7b20d5e8117e679b523192c627e9e1fc9fa7cbf3688f27cf61273dd23191dcbf679294cd4b4905ac1ccf294ba13e6b26c8329cda32c4f9b4a517e2db3cfaa9)
(k 7 12 0x4fda65f8cb91a441ad1e48cf648d36b50d336883a46cb106cd2a49fa0ed33f8931a648ce71b06391b2d222466b20d464509335936444b53d89ed3c4f9a651953519184fa44949fccd25aa906d2a69ea352cdc5a44d97e4faa44f936b53687f28c3fadc5487f3da3c16b3f3695a53c8f66a7e4627ccd09f36a8ca95284191e20d3eb52a48ca8d9e5b))
(br 130
(k 6 11 0x1494e44793649888cf53e3052a4dcdb0930c6086da6a9c1fd9629caf27a9f3d84e647371126796d4d47ad42d6922d6531f)
(br 150
(k 7 12 0x1111831910191a32246529fc91a443066e41a8eb22a4a3889595343692a4dd5311999f4418d68d82dc7c60cdd3717033946c19b895c8c54b3c26c9f999014dd46c12d8c11ac256232b22220299d3e46cb22c244054628cda1fc9ba8d52c3)
(k 7 11 0xf667a4626c9560c7d071233063ea71a6c309f608608f69532d6a618c133d23539292672383c4413e51ae4679828313760cccfa618699826d5389f29c23e6e48ccf53c6ca6abcc15ac648dab219e182952d9593066f2b8889b9b483a565309))))
(br 139
(br 150
(k 7 10 0x2a44acfb4993616c9b6689330c444fb8da6d527f0a57d8fb499114d8fb24c5ba6d22af095ac94747d223fd113ec84929565f6953f8419dc60a5488a7e66d30fa4492311391d05113a856df63ecdb59528899b50714a3e91556cdafba686b2acfb29a3054d2271152d4447eb61ac88a6e6e899113fc16df6a5419d483855c1e9a52c9552a3)
(k 7 9 0x34ca6a46a30ab69c7ca694d5289b2ac8d3354d83abc698a593c44949299293308157ca51a28ca147c51a4a468aca52fb2eabeba09f2db4ca4a8d5a4047d1b4b91277da57490fe41d0126749698912d55e8112b0fb2588aa69b15))
(br 149
(br 84
(k 7 9 0x34e767d0cb5a8cb1a67ba9cda14f110fe47b2c34d973b3ed341a73b0b6af19ecb444fa2bc47b2d130f734d9657c1c9f9a624e7d57c469b252468385b6090930c3699e1fd82fbac92544c8999649ccf92c1e9a4dc4996cab1f61fd871b29a5443ed6d472dabcada8ed32c28ccce232d)
(br 74
(k 7 10 0x26c3ea12bf094ab29b8d9ee5b25246cf78292746cf79288289f9835984c9c8fa2250c6e7ab50fe658b55583067a96c444452d4498309246528a39263ac2583052127d92992c54b6af24a565292472d496121fc874a62a24ca50b61f5093fb2c32c9384b060ad3)
(k 7 12 0xacc554d0db1129b270f6cd1274ce6e53b0413f9ec45157d8758491326711414446672511199c259a0f66914233623095a9fc4b42dc959a29b154956af707f658489f4fb0ba3ead69a1d4fb08984b34449025d2dabc0a77dd362a505238488121252889294fa2959b491094cd964f54e6d8892512236a9c8aa2291c260ad3)))
(k 7 11 0xbf34c16cba88a6e767d2034d0d641d1e4990714b114d91f1dc930834f956499071a7114dd34da0d316d373b47caf44426e765789b88d34fb2518244e7644e22305118485f936910ce299b452a4e6786b26cab889f64a44c439564dc958634d3326e7f0fe99b05f72d))))))
(br 82
(br 97
(br 129
(k 7 9 0x86a6a4654d92bdc2e61b050d6478814d88ba1b594a4febf09b7b85b1251131133a6d7ea91254a60a1ac7f5f822c9f9bc640db4b35937257bb4c274d619f274cd1b080a4b1735d2cb629f1b10d494d60f3254dccd7e2fc8f1fc4351935d2c3fc6e6ea3)
(br 136
(k 7 12 0x21abf0fe9f1ee8b0bf99a4e4b66e1125ca2c5c9b62e46d470fe458b936cdc5fa9f3386a8c22cfe26a9999e4f90d4b4ee8922c9b9fd464952d1069bcd42ac83998ab9fa6f0d7b899c9537204494ee91071358ce3ba24999a6832a2929fd7ea9)
(br 80
(k 2 3 0x4fafcf7)
(k 7 13 0x22d1b4942fe36fd43420ad18d94d49494bf62e25f3314d5669ea3a5f1b86a8c51a262b3170ef494d48ba26a48f71f68ca8e6a894f8a39ef1920a1ee8bac9a4518ee45a261a117133dc7ba0a494829fc82a2cd2d325243513448893b8949244588ca267d248db4d1c448a932534a8da20eebf26a9fbdc1fe267ba2c3f8f74f9c43f855d35374591717e912248b2d88ba328391b80d348bc94713ba8d532d))))
(br 79
(br 136
(br 84
(k 6 9 0x1a68d88da8cd64dc5c28d7e4181fccda67d1a68997e46ca4ccd46fb02ec9d3b2a3374cd46899ee8b)
(br 92
(k 5 8 0xc7266414f763a2c46e6a1159a9f48b9b69a4ec45ea3374cdfa22e1aa3)
(k 7 14 0xd333441abc3d8e2912267b99aa1066a0489a6e959b69a2266d2565a4b61a45c8fa56fd4d496d5483937208e30d9c845b348993322692a5699a2d9a531467726c4fc7dc6c69ccd22bfa49a4488d35f8af31e2623635ccc1ac83459f620e66c15190d4d5ef190434f73590d8da8e662bc8da8e2e31c89abc8da66a37d937414f744d1689)))
(br 154
(br 81
(k 7 12 0x8cafcb910d46486a3244afe361dc86a325b112bf35ccc26719494d6496367d119b98adcb4d6077a486bb9c353756e37172328f8289dc41d19969827b9a4d62748fc1448e5a9da3f0d2d91f0ee4b4cd34c3636d11728091941c7626e692668da4e8b8894666e5b35844a33032bc8ba3245d3353e2a6941a2c9d87f0ff5b4ce5a117466028ad2d3322b274988aa255efb)
(br 96
(k 6 9 0x2e61a3de326d274698fe16d8f170f72d893638669a4a93fb4408334c3519698669a4fe1ef1f4049c9525cc345f8837bc64b733066c36a2172c78a87f10e2e8d6c78086b14287336668b)
(k 7 12 0x1ec2325b21a8ca4a7d9ed22d30f73d87b698a145b1c38a72448d30f6458b6f78ca74408f73885a64a7b24a809068b3ecd28c82d917173ed12af20622d8eb910e18e4ccb73b207255f89b22dee2bcf724ce21ee9b07d92b4caea2cbaa9)))
(br 130
(k 6 9 0xb91498a9018690d27295c4cb9aea2c31e924ad0d40e725ca9c40d3b1a65794749348a35cc94868c19688da8e9225aa4a8d12d1)
(br 166
(br 134
(k 6 11 0x4ccd331c63c4c63afc4056f4cd1668a8c68bdc7b94677046c4d33458305166b2fd8e1f6bf6988b9f7371f6195172f0d6459f73351a4c2d9065f8a7495ef0319e45cfb89845cbd46495eeaf)
(br 138
(k 6 10 0xd64dc947e8ba8b093358f620e8c9f5259d92540507297134585fd25f6c715e22492aa65a2fe931722644d1229e32a4892b3d520b650a2d732b)
(br 146
(k 6 10 0x81a8d13206cd02aa058e51850b1cda40cd14e8a5a3681c0481bdd231914663ae43f94616d3a1467724c51a0228e265b0d67b947033685188b1fcd33b1a6932bc7bc0cbaa9)
(k 7 11 0x10144c5390129e0629e2731081a9d17a891740e0319040517038da26256819ee8b3ee322726946489272306326d1f75b083a8eb24ae93338b90114645c1c3dd12524d3132027bc65a24cc83a26d1083a8e6620c41a6ea309316d4713a8c5c3f66e46506808a389a2d532d))))
(br 134
(k 6 9 0xfd549735d25afb13a3487154b4453d3f968a347d2d6894f230c70d2a3688d32bdf65752d04932a4c41abd172f11669a360d328ce2a996a3e3ec8b1bc9fa725b20d5f17)
(k 7 11 0x11347c8bce4819374ce2f192320fb38cae0e3ec3f98e1a546d18992381860a3e1473799c649994247dfa388716884d9fc8b20d82690b63ed063f4c18985196c7d9466b38aa62f2d113458bf4b5f63ec2335d3d9172f1ee89a32839f73b638b93ee5647c54cb44b5f67ed262f15))))))
(br 151
(br 99
(k 7 11 0x43a8c6886f0f28d1dc929a24b95a4c868c6068d6e5a34676a33491943482a721e61aa721a9cc5d2512d488bf21ad3368d32352d33b45266b23223cd2578608f3194348aa3286abd4e24c408533cabe4a09da446996c644492d34c35a27b0fd4550d6994203de567925853dcd133191d5e455330d34552b60a4c95bdc8692621ac1349acde8b)
(br 87
(k 6 10 0x3edfa9312d454fdac88d8937dbf65220d03170d220c79ac83d9f6a33b87da0c539f67b40c34419173ed26a915a58caea2b4d868930f23ec8334ab30d518379070d129328de41915fa8b)
(br 81
(k 7 12 0x24a772371f10796a2c4665afb1333b83498c777d8931ee49d645bcf72f8834789e6945c349995b21b3326608e86aa4d6699688b24efb498671dc878fc5c438bf3d93b4dd4b0cefb1254d48f83a0a17c8f5661ad32aebf499192a48307b8d905436aebf3b9574ec6d20b5d24acd14d8ca6a29b0141445c4e928bcb4b492dacc34d2d1)
(k 7 11 0x54a6c275a28690d13ad1135436661be4a4b50d68aa536f70bf29cd226e2e24a86a2e7dafc8aa0a4adfa86a9d2a1a40967d1bcd29b24d522a40d29b24d5224d3b3320e828932863234834a6c93549b446e0a7da1a4354e9168b4c346328a933868cf19efd2923450d9dccd3621ad30da7ea854e8b))))
(br 70
(br 99
(br 130
(k 6 9 0xb94ac83a561be522bc933c9732514d8395f53c6f12992a92af958aecfcaf89a2c8988b9b8ab1ec9322e56a70aebfc609a652d1)
(k 7 13 0x29666c5c7bc64ad9f6459a31307912b1ae0696bde323dd131b573251495191911749899197bc5491a4a8a90324cafa593f2be267bc3486892c1d0d9c87dabd121b483a2d721acff18257a8c2be4a53bde33350898a9072669dbfc57bed464947fc647fc569625a3469a92c1d9a22c8f14b49bfc22e0eaf89ca415733494c21fc44e8e40abcb9458f753899a8d13335f711))
(br 104
(k 6 10 0x45bdc9aa8c3393a1b5a6116cd998d348881b3d1f51ca482822e52b76684dca58222e89cb480cd50506da6c641fe3e40d056791f29519a413c96a3f1740d4689)
(br 134
(k 6 9 0x82c0c53bdc7b8fec114e1bcab0f2a74092ad30f229d133dc3d9e5021125b4aabc22e894aa8c106a33de3220a89b04d21ac7714680c0c53abca5a2693093ae89bd7d4796c14f24cc679b5728b)
(br 129
(k 7 13 0x5254f133459315251953c53e326d5192b4b292cd232f715e45ca794f8ca2d464048914f197b898ca54966cd424d5e34d2a534d326c5351641abdee2564dd244dca59a1b4a586da69e547251165253147d4e47c7bce40f62d9371fa49e44d95b292e64b05)
(k 6 9 0xc108b1fe0ad31113f83051692c1449913112dabc898af668d30b6af4a9494b43fc4448abd16139524d23c9fc4e4be41abc3c8fb4a453e5b1144a554717)))))
(br 61
(br 104
(k 7 9 0x14e335565fc6c465822854e46c893057ef713a3f89d53c0c40cfe47d5623f7b20e47e1b3f5fb4c40d3b948538a734c164625a6917e898688689196afc96bde32c711b40cfe44c4ecef1b5f894cb5354148ca730d40e3ea3)
(br 99
(k 7 9 0x9b9730d22a2fc873de3241c1fe232b45d3c9b92b4a919445ee2570d3ca9c238de257195f90533444632f715e7bafd020b637d2d055c89320a86abc53c0cf32521a1fc86a2abf9d84490e6b17e7f96844afccd29d5e1132d4e4668895fcfe22fb)
(k 6 11 0x7ea9cbf33434ca32bcd23c9721fcaf53895a7e7f2bdf61fcab29c898f2558de4ad132dabd170d0af22e9e0f2a31063c8f750abe4a1fe379b44abf4af0f736a754f03)))
(br 178
(br 134
(k 7 13 0x5fa8c9b2ac7b9a6639bc1031ad1b48afe9228d721ee772fc9b1a65354c942ad8e4aa9c69849cfd5e0ca773f98efb19a7b88f1b491698936384daa5593f89dbdc8fb4cc14b546d11259f892cfe263ec6528e2de7e2968f1fe9e5b27eab8d94b334f7998379743f99ea329a88adc8db066e8b)
(k 7 12 0x45bf44d86994d7f2511608b96a8df735126518c1274609bd362029bc6c26ea396867a9ea37ec65163f54e28c7b8771ac8351c64458d70723635afc519529b92c0c66889a2c44d16fb9691312744d17197eb1c8187ba2644d03519b69a2061fc8b206a394c959a227290a3418a345c643de321ef19929826d20e94b365ad1))
(br 166
(br 104
(k 6 9 0x1523dc20e06a33699b2504d9066d81c348d87f8b91b8287f898c72268ba8c8cb4d7e122772248322c899fd9a22def2d)
(k 7 11 0xd319aaf1a6494478ef2b57c345189326c8da8cfa4ac9b53c0c28d1e41925298479eeab28c4cd467ba6cfaa903c99a5fa4e560ce3ba4d5628df6c71464fe2620a66c4451c549fc4d8e0fe49a66a327f1307f94a66cd8b8929750524acd26e17cf22d93341a8e0611b4ae8f0511b4fe231386857cac57c3441c0dee8b))
(br 130
(k 6 9 0x40cc707f2be1a26e07250d32bc7f8689b8198ea705b4c5254b61a0afa38b97b99e5b958c733e6e8b0cd928958a38f8a39bd7455946cd94860a6c8b28c63aae5ad1)
(br 136
(k 7 9 0x4ac99c9495916cd0cd3dd1644cf7368a32bcc722d2a494fb0f74d9467d22d532d06697e93958bf34c51953374d895a7e99d2451cb5f634c7d8cd95a265b1514cedb3745bf44790629d253ed263dd3619a831474cd9a7b96d170d)
(br 148
(k 6 10 0x9522ea30af7dd7447caf28eba17e51c0d3a1172b34445c0d9b2518e818c71dca588a8da8e2e45845b1df6305a32d07f2bcd329e57a2e564558e26ca722e0618e579a695156cd2fca594ba7a8e2efd)
(k 7 10 0x207192731718e3ec2bcba8b9589d3f62f1511b9992b4651b458a322cc77d845b05a240d333ec4191ed1918989fc9345424d8e8dd6c698ab51c7d338bcb49ba562bdf668849b1c9fa72af8b84ae0696d1d170d)))))))))))
(br 130
(br 79
(br 92
(br 99
(k 5 8 0x10d22a93a269194c98a266527e609ee126379f449a362b2b1967b92707)
(k 7 11 0x669831123f27066b3e2222b3f49a2cf70c68f9236786f22a8f96d26af13a2851116b1f8d9272445087d88ad5162569329e84a4a46d2b5ab3c20d6b1f578889ac88d6c4592784a4a9347d473515e1dc932be960f6b50d28892b235268b9f8959bd117b82dd11459865b24688ad6370d24a98939494accc52b7b867c9435c6c3066e304b52dcac28cfa5396b239e92b32e3f03))
(br 68
(k 6 9 0x1a42bd967d1fe22e2226e45a8e6a2bc889268b86d0465a06445a6445034351351b0c60a06898ab2b49fa26af95c244591b47c3065b232dc89a4d46d1)
(br 132
(k 7 11 0x10320656c9b9184d97f356784dad4bf9fc94578b52fc6d222cf3891147cac2d4af958935fc4c4acba1ee56ad42d4d2cd3d8ad2fc4f6565fad444d562b59656d1595b1cda256b505d95abd9ea10cb9a92381865a744aa344d6aef713a4b52a46d6c5696a2854e1b59627f594452b3d9591124c4fc46d2d2688a2c9eabcadb1e26c10cf49d13498cf26249d1b9eb054211ac133e5ad1)
(br 52
(br 172
(k 7 12 0x26f1b4ac57895c54ab13ac133d174f0ab3f53a48983410a16392231caecad822ac4ada6cb0f6658be45c0d3aa7142c30e291a2627e53010dee7b9fafc9f9829b8f84ac544dd16cf1364a90227e433dc6d335427b0f68a88b679c429cda9e93ac195ad4508fd4898207f3de771b27a7bc8c07d9f9edee1033d60c7d6ad1)
(k 7 9 0xd128c2d9faaf14e256cf579a28d12b4597e3f55e29cd163a846987b14c9b5788da8d7e9108fc566a46c4dc7c8a91f56e7f2b8887d27e9b2367bb4646b52369792620292cfcc141e6a46d1341c34eb72b8889fabca72d64739))
(k 6 10 0xb516acd19e91256a7a4a2073d4ad071ac57a06cf5aa042468aab58e22d9a3dc47d2b9fc0d6a0fe4596acd50941444810b65196e51488b516a66a8427eb748a342856a22c60b1e267ea067259)))))
(br 97
(k 6 12 0x9f99f1132c5692f519dc9592b4480ff3dc9522ad1424dad4224ba24aff174b736a767e4d46d4366222c26ab945a74a367c0c27e98c0d2d5689a96f2d24e8d8bf89a849bc0d46d1)
(br 103
(br 104
(k 6 8 0x11b29c19c8d96eae3fa8422c7b8187b50ad44bd1f1431b237033d891dec93a368b0f7033486324e16e368b24a16d4d9e94d98c0d1aa3)
(k 7 11 0x2e445a9c3487f46abc2fcf6b50b94e95e518b9236af0698da8d161471b53881172448af409ec8d0955794646d16695ac342d48b5194e49892a56af29ca31254ad5e4ad4e81bb8a30deaf12b44ad4274ca95a9cf622c424b945adc9287b32e9e848409ec8b48abca312251a9c9aa729e894c7d121163dabca795ad51b03))
(br 91
(k 6 9 0x11f2274b11345cfc44c6c22546d111348d1f57a362273f46d1609b669831b20e60a2ca36892d1a3232472506d8487f688cb22d4f311294d93165c7e068d)
(br 99
(k 6 11 0x24e52811e41e52a7b1130bf3fd113dcaca79a3230e3074a891cc44fda3134ad07509a4344889ae7e48d134ad075784fda3131299fc1c1e4f62233f4252d36cadfe8d)
(k 7 11 0x125368897e9a47fa3e4fcff47cb63fdfa7b06d3f4d21b51ad3046a24b67eabc479fe0cef765a3e41c8957ad44e91f4fda65783d9133f45892bdccd23e9fb4c1265f9fa2cda5194f1eeaf47c11145a35724095934cfd6b0d08fa34e64fd1646d3f5a834cb42367e9311a55cfd564f31f69891a4e83a3cbf47d46d1))))))
(br 136
(br 79
(br 64
(br 102
(k 6 9 0x13395cf41ef3d4aca62acee46ccf3057e1ec2fc8b99a2ec133cb34912b458fd4d457a668dc356a1b5073062f39)
(br 126
(k 5 8 0x4dd3347caca544649f99f598d9198189fd7d574e6573d095c6d276083ecad3d47e7f13)
(k 7 11 0xad9fc4cbf11917e41956a9a6bdc24b330e6699f57e494489b48d119a69f5ef3523e0fb499592a31c3eb4d7e495ef1523e23e6623e3655d3720f338c88b159349831b1139faaeaf14e5fb4e5629caf266c1159348bf8cad6073d16a254bf232f70892a637132a91356c9bbdc1f71b899ee7f1a75718254ccc46ad4d221c952fc8dc4c3dbdd230d)))
(br 70
(k 7 10 0x1090da83b3428c6b9e9496690d5253f7b8a31ac6d41e2691122398f78a8c31cc8b839032271b3dc7bb348b1eec736ae4213133dd8e3dc2b4b68dc4d5e11b8b9f6619a49a8fba4a267d1357da270951a244e49e9ee89d24d211734d259a12a89cb53522b4925634d378dcf61246cb50d6659b4358fb499cc35a2d72c1)
(br 46
(br 84
(k 7 12 0x95c547eccc9291f2ae8fab71b9a91547e763f4434fd35d9e6643499d9e6ea3067cdeae4d53b1fb378d95b47c848fb259f8a6a148723686cdc449c4849a72599afc8d93f8fc4c1574908b26caba6cfe4a41c9b87d92d366a4cc2ae66c322e1af7)
(k 7 13 0x524d33d5aa1416b2b46e12950256073dac85aafd1308b5a95f3d23e99bf4d222b4913f55caf95a6b3d848a4c948b9164de373566a843048babcaa3ecc31f6930ada676722d4689c5cd21358da573d848a4a6aa31fa89abcfa09da6f358d87e9a49b9f50999a8d7e890fd3e8736098e2367b20c7d0f71ce7a955a93946d5e30507246839f47b8c135986137adcd50d8da2546b9))
(br 58
(br 102
(k 5 8 0x9517f49016d5a4acf61217e9505b2cab692c110346d3395a1a0b72b41e6ab9)
(br 134
(k 7 10 0x15e51bec0833f89a2c2fc9dbdd13348a314e871ac29d9f1bacaa47b97e55c5a97e54cfcf7b98f72fc7bad4a73585a9a65fd24a9247190af9e97e7ba26898da449e85522e6631cb59f9ee246a32d636b9)
(k 7 12 0x54ad47b9b45794951881a8d7234cbf4883dcf657d24b95a86b1731b23669cac48972ac92a518b535c0cdb3d146232f79a9592269ec24da224304d7094a9174fc8189bccd5b8ba8cac8fabf13f92bdc9fc4d532d13d4487bcb427a073d848306133da48bf3dc9fa2f1313f99c9552ad07d2369986b2fe7e67a46924f52a1465fccc5fb3d52fd)))
(br 166
(k 7 10 0x8917e22e2644cf72fd22551862263646e2646d335f93314f1b7ba141ae2626e2262641a15464ad335fbf430c5c94f1bac917172fb1f71b17244b0d4627e8b24ea3112c71f71b89855a2c48952a7152c308354ad5ee6d1135195e2bc2d4999b66aa35c855997072262adee6d1467b97ecf549f428c8da668b5c8bf2d52212655c5c2aa2c8dad542cd)
(br 154
(k 6 10 0x2fcf74dc519ef152667bc1c4cc84d6c7d5f95b465ef2d0c12b69da6707518c15f90756c9fd8c2a64a5acedef0d1378d836ae62a21e0e11b1ad6ab99f84de366d60cf4558f62e68783982cd)
(br 178
(k 7 11 0x48d1b12544d5244cda24a9baa45192a6d81cb449606cd04cd0e5fbed139fbf446e7a1f68dd3e5a2a48955c7dcb44496e6686096d171b9b8910a98da2cc3057917132fd124a8bf54bee7e41d4f2548d91660cf45491260afc9697e33cc154bdc5cb36670d)
(k 7 10 0x257150a311b519b6073d2d6aba32256b24dc9bc5c7ba261ad7f3f54cb428d335ca5a2bd1b20f039eb3444a668fa7a225826792b8abf45d539564ada3e999198dc8c5a97f074883ec8b46d46b72bcbf2e5130d))))))))
(br 97
(k 7 11 0x13f89a2c5fb4c46e9ea31ee27f5944cf745883a3c45d595588956cfcbf6990717e8933d470d044b4d5a53867a845aa6ca77b8a126d7e16cbf11236cdd47030ab7b88b156f74387bc54893f841cd2a326a2ae7ef77f9251363f90f2b0855193643c1c4d4ba895f845cdc9ba8c9ba7e95937519ee870812569b9fd3643afd9ea9)
(br 103
(k 7 10 0x8daa428c9ea9e063f492cb453c3552750fb968fb2fdfa2fd1b19aaf12a2d59a8b95845cb465a572514e5a85b45a0e27acb92d960612aaf0b54592aa72a45788b5194e4dc5f917334955365869a4538cd5a8a329c4aad61a1465b20e067b)
(br 91
(k 7 10 0x1fa669a43499a7ea547e99a8108b89892a2a9551822e7f2566a34236af5c8a32bc9fa268b44857916894091b25a608958da8c4092aaf182998ab9fa2cd222c45a54a31171346c345f94629d2a2d49da36a32fccd34860cf445a36a308192b351b03)
(br 70
(k 6 7 0x8dad48b0b62256aaf044a554648c69c1d9b170af2d51222c45ad5730d0a320ef744cd220ef744e122572308192cfc40c1d9ac7)
(k 7 11 0x25a7ecfc96a36224a99fc348394f91a7ec712a2542ea2c2eb1d1241c892268fa46839d5534112d3f67e2549f9f6a927e8b8692341c5f93f89a258e22c41d6a9505f3f55e639075aa0447a7e4fc8f86a2a4348b14645a1c9994645d360ea912a2bca32d61a256fd17e7b8f74fe270d6387ba26af17c8f45a26826911b5a88b2545a9168919a458af3dd6a8186866a058e7b))))))
(br 70
(br 154
(br 85
(k 7 10 0x2d444a2a2d60eaf0b54a90715e89519234c417da62055f0766c5c2f96a518955785aabcf740836b4caf5cc347b8d328d1e1b47bc1d092246691657ae67e9f13f4a5fe464be1ef31838cd45494c1c26c65024550d2628ca0e2be1b4b0af94a8c9fbdd12c709ec253a52d8e5a894bfc0d2c794c1c31cf709668894c466943230674793f0709f83c7d46d1)
(br 97
(k 5 6 0x4fa069d1ee818819b5a6a719626cf78187bc0d3eb513141ccf819a2a3)
(br 103
(k 7 10 0x1f48ca528b11640c35a4d3f090a184b4440c84b45464e43ec641c607094fad44050d4250345824e12d151a9c1c45a9129f40cfa41d031079ca32f7489292530366838a2c518b64e8e29f84abc578af4a91515e49c351616a953360619a5b1267312a66abc1accd1ca2d3eb9)
(k 7 12 0xd331c32da6465314597c3dcd29c87bb1e32849b42564dbde2a117079c8458819f5ee5f8c91b40e12b50a29f84dbdc7bc65098a88ca060e20c7132c849f73f44abc45cd1449333449991628e2e5a9a3490b58691780ce4d28c8a794653d378ca575d4c43fa66adc6c80880c0c93345466b84b04304b52d849c2436b058e0b6935786b3ec7d99a0d70960a4ce612680b042867e8733516b9))))
(br 148
(br 99
(k 5 6 0x4fc2268984a0eaf21241cd1668a18a83ec64498fb133365aff)
(br 104
(k 6 10 0xa30b72aca78dbfd1327e608a3679270919a47d8228d9e19ea361c0c55822e66b76696a2ada64249dc1d1f45d4616a9511f36b348f99ea381c9455909266cd5b8c333c67c8c4259e9311f81add472d)
(k 7 9 0xaf1a6225074555eab15e51883abd6a2842bab54aabe2a29f0730441d469596c5c8c88cd2d4616a95276a5a8e4a116b71075bc959a12b0912ab5246a715e49509518af28d6a2d4a5a8d4ecf14e212b53593751b0e7b03)))
(br 134
(k 7 12 0x9196e2f8f69ca44288b51dc5bce4be4b451a4c91d244388b3454689add82691392f8c798848abc2bd16a35b9e424c24d46ab226a3926af156b515e34546b7348770a331ce26095a5bcb451a4e62890ab2bce248c93146b7288f616f2d13e48d1346d6eaf18e57946934485787149a2c46e7a4a94689add830911f4f860a7dee2ada62dc4cd8293459133dc91a3f570f6911ee4aad55e32c60a4d8eb9)
(k 7 12 0x3da5b1325b0709557860a7e5b0923e2b4be8390712b01604a588951d251f8a8b717c89b0444d6e14749425821f656e26a344a7c5b8c12255e41cc1225469596c5c225f624644aacad306124fc4ac5e0e15a892b6c11fe44aae263fc5595b130f25cc1e4a1830920eb91132d996525f68913f44d12ab8ab1c0ffa497c7b41e4a2b43360223ea331e2683aac56d4680a2683ade5ad1))))
(br 64
(br 154
(br 97
(k 7 11 0x98aa51908db3d151ee33cbf8da670d5487bc356b4913e5a8a926667a74b5438b52744e8dad35f88a9b49d7ba84266f78385a90733d52f786b2c2756a4c48da321be1aa91964fad5ee0d69f09d2e90742a6d7f03)
(br 79
(br 102
(k 4 5 0x46d0341c68a924487733e730d)
(br 134
(k 6 10 0xcb4392ad30699ef1f32d3aab1a61fc7db4c8b439031f6d35f847d3b29c94a72068b7baa47ba7eaf1197b88b3dd0a1ee8b1ee7b8195e17c6d3045f9ecd2b5)
(k 7 12 0xaf22e20283ccd16a922a3de32b50fb578ac9a42fcd3195acf40695aa2c65b1cd39784d901459192a5f68547c69b2d0e1f65ac6cc134d7e233494ec5396b0316b8ca4b3d11934a635d7b9b432d8e2455e0db07454cf5483dbdc83a2c4f4f73d917031153dd163d8e2af5a9f42acbf8091241c8fa462ae0f019c883c04979ee40d7e4ce0f255490316cb517e47dee371a67bb46329d)))
(k 6 9 0x10d57bdc2be1acd14e28486b2d6a196f716a8b54886ad55f2f152449011124fd6b0d1131516a2d53b07348b519a5ab444593a5799a5ac344552a66b1cf6ab)))
(k 7 13 0x335332d466b1c8bbf42e89d2bc57ad4cd928d19e8d145c89b1e9a4acc7113177e9a46696a47ccd2d48b34da2639ec668cd0fb57bf43067a66b445f99a1174b16dfb0334adc97897a2c83abe561ff3d688cd2fc2dbf43355e539ee06cf07eaa47ea2c7e9155fb4d4265854b3c29d3a35cf45a8ad9eafe06c3))
(k 7 13 0x11f41d3f34489a0ec71124a9072b483a267ea258e688639472d262fd54d0434cb522ea33684797e7f9b69a9e8a310751aa480a261c60ec7968d1668c70bad249544c5dfa6904ac1d8e2d4c7689ec448fd4a8892444594e950fd16a6d5199a29d2a6981860cf481b35a2b725a2b4b516abf262838ff0dabf44a8e06284ad688ff3f5034fc4fe5a8929a26c8722ca396c1d52c3))))))))
(br 102
(br 88
(br 134
(br 105
(k 7 12 0xea28c9742cf4519262e52f3313610b3f4cc9997c449174ad26659fdf26d10147cf9474569d485aa888a92fb45d4a4e60a8122e26cb7a795e1598bc1c82b063e5644d92e5b9d44ea150516e49c967e7720a928cb495170cb7ca470932852a4a4ce2f4926e65a4b09568774251220aaca233f24a82c8c82be4fa9f)
(br 91
(k 6 9 0xaf29699a371715a16ccb08f2dc6d0a48d1d92c2440d96224a310a92a0b0341a6453cee1fd461dd5efb1094fc48d3eaf4193640d12b5)
(br 77
(k 7 11 0x23c99bdc972bc4792f3720a5ad2428cf72be72596120b6f7a4c94555f26087f819ee48d5ecb12e2055e3a8cf9287d8287dce4895296b01117849f245caf24d125964a5a8579ee995260a2254b6d23a13a59c764a48c9bc44ea19eab8fe3e5467d0fe51a660a4cc999f2615296b51)
(k 7 11 0xfb18e7b1f29314a3ed268308524e12b31234e87dbe526cb24abe8ea20f251327cc7c519f232d3323829f40caa34784b93a4c92d062749f65964638f94254622ef924b095982128b9966e7dbe49949816e669f1f29365ab448d0a5a9238294a89))))
(br 146
(br 99
(k 7 9 0x16c830a547bec4f87b4786514b809ec57cad265509332cca48d072cc32d66933e85b32cb356852a4c83b2c9592b10714ea2ff65acd427f10332ca39eeaf91929425664a5498382cceeff1f68499459cac959ff075087bacca3abc59a4d728d)
(br 89
(k 7 12 0x2dc9b10e3d9369190609332adc9b33833cee8d0ee56adc8fa6cb70309f2349b36949172a4a34444939fa06a4a6d22f70658f695a847d9c8ad29707a48a3caca3d261226c3fd972b1076592341cf64d85b26cfa48c7916d5b497b85682d964793ed24a5aa32904dd366e0ca812de9709819fc40d49a591b40d494251a10e4191f42ae56e524a49648d939032374942536a3)
(br 129
(k 7 12 0xb70b724e6e1749969a6c9493722287b489b5a849a844fab428e12949f44dad69a7b0b21fc4dbdcf626d022dc6596e1f5a69f23e424994f84fe9aa13fa6cdb2302bf4d4d9fc535369f9189f09b4fc8c8327e57b4e2215acb26d6e106afd25514a43d8af27d961f5361f5074d40c1c2b6922b45aa6e52a5040a8446a4e7d5185bd2c5bced06cf)
(k 6 11 0x24eab26c83a8c83936af23a4ce2215f88ccd1b3dd360932d956f71967f9390914b11698d34062e27f1146c444b24cabc5cadc274fe2e45957c9c0f6ff0fa4cc467e52b4e429f))))
(br 128
(k 6 9 0x8287f24f4984acc3d9962431d7d9494745ac164ec729a1a71b1a723a08451b448e5a2063a858491b19e3f95e4fc8c3293644a431d5ac0c328b31265ba250a3ec9b5296b17)
(br 92
(k 6 9 0x2dc81b4c20d6e3e5a71111b10b27599652571181842c9df3092427c8f942823ea35985b195f2b734eab1d2065998e24341939a640c93b1cf92aa3e63f214c8c71f24f859a34d32d88d63cae1305)
(br 86
(k 7 12 0x4acf910720659c2517a48b73ed177ccb51d121839130977c84fb2e073d4c851a3c899fcc77dd9428c9b34e2e7da942ccc72925998f17968b734c63bee3a0d38bc1cfb90865c7496c5c3facc32e4ec78487dc847dc4c28e5b1716e4b54944ccb3fc25f35507f34d120f74d9a7493e69e484f94c92928f2b1ee89d261305)
(k 7 10 0xb31f684be484a0642491a65f2750a4c2566426064ccfb90889a64fb24e34d263ed6f097ca14b51666394a28c599fcc718e81a564dad43dd4795c260a474d322e90c1c5998e4dccb8ec2424ec74853228e67cae1305aa859c24939a624e3fc25662648ec26068524e4d8419972713e9b81ad67aa1))))))
(br 103
(br 124
(k 7 14 0x93c25662128ea15055b8fb4255e8923e1f6af2de0e4ccfb3f42fd3245a667dcf6229513360811238cd49595bdd6626b2f47c3ecfe4b8b72b579335bc341f4276570909ad5c7b484913f50699819277b886cec55c9384cacfb4b905206a4cd50d2764ae071d10781c844f92f11459052573514b20a8d95909257059396d213f55eb9)
(br 89
(br 90
(k 7 11 0x1722441ca860a7b2a2938a19ea1a1253fa4ea18284a48925656a18e9a411280a8c40e5288a5449501389253fa84f681101828b9888a8834c467a809fcfd40a7c0fe38c950d34912a5206a48e24a851cf5122bd7252494c0e028d)
(br 132
(k 6 9 0xb90a4c952b20b27509a41c61a92826d2788c944da4f0513f3550a04143299289d2934f26c81cc52b828929c49e92b92a844585b57ae66a8d)
(k 7 11 0x20f2926a1a52b1108fdee925ca1b0520a2e6221732b8e9112961a23a80a1b030a52e61a1370580c6c2e63a4d5054751b2baea2c5087ea7d024151a2045952250c151d9c850d951d1033dc5fcfd2788a0b493487b1fa51a34445ee292b74d4fd8d834adcfd23606912368194b40cfe4fc83bdc3d91b03b4846cd546a19491113549cb74ec145791620a8b488af7ea357325)))
(br 134
(br 91
(k 5 6 0x991464588da2c7d91b45d96226927e1168932846d327716a46c4f4ca56af1d)
(k 7 11 0x424890954d9fa991120fe51a5532a523a11284a04999aa0a12efb0d28b2654ac124695884a0499224849124c9c66a20a225099aa0437a6536225111167d912a512e997eabc48e0a88a3a0b238cbc9f0b22bce2990bf8e8af3da266a13e3d82cafd321ed133513d34933117ead41ed2e16cb55785d0b6754f92f1ec9f0935793216b1b4fc45fab9))
(br 129
(br 92
(k 6 9 0x8b1ec418837ea7c425268d022d3f079aa7a1a47b24e9f92c442764a4c51649491cc5354fc143296e7f8999d8959fa9f3d92b4949985b95c244e92a99499213f47e9fe8313a4f96d171d)
(k 7 13 0x2028b082a6a89132959884251a50cd60e254a580a8c1c4839280da419c64a998e83fc75424f8474e33b23e53dfb1b51afc4188b23ea320d4222d2a14f8ea2d09808950f6830f61ed46a107b486569992abc4c8a58091b4491d46d2a26452c0494a223fe3a950d28ea2516b723a4d494a849aa0a89a488d474a10991a6228ea567a2225f9a50912a50ca452e0e28d7e99928468897eca444c7602b5))
(br 79
(k 7 10 0x12524a5cc244a8af929255cc445f9255796a2357305099578992224154280ad488ae64e2bcb5222b97ec848492a508a1224994242c909508a14cc955e22499143095f9090af83a22950f6a15a85092b498498c72b57c2445c1c8fc14a8a7a116633ac457335)
(k 7 10 0x4041a60e8e9f689112495053ed0714b0150abc41d1d15f014489ec450541c82a3b0150ad47e89d5b8ea2bc578b2c952669828a11d62227afd41c4f67e7ec4532b916e4d5297ea0226c5aa8c4a56e8b1f6af8389fa648d9f61167dadeca6911b4c97241cbf5a9ee2216b0108b998b78d95efb8e826d5f071731d05796b3d8ec465695))))))
(br 123
(br 82
(br 104
(k 7 10 0xbf23e8dace6b0d0bf9892da690d9aa241ed8e4d45964a26d35869ed7e99044d353559ce40833f9a6bf0feb33491b41c899fc8da6cd33d846eda47e4a2267f206ff3daccc146ca44d60e898b30bf4d89b9fd671f82855e6abf44c599334e5371f02dc7d665fcb61af9)
(k 7 13 0x9598f2d09995c7444ea2f911d819f231d162061ddf2bf226c74ccc44596a16b1d81c042be524e53e23a9ace48896a9588d9365fa0ea19aca56609b286a8a967f5995e1a6695fca4256419a64dc757e998182352a50d5a2568d50ca42b516558ad20e889c4f69963c94182651c4d20f6ad4c91217e9915a8b7c8991325a9c45aa266a1f2c12666122c2557e99112b54d826d3e6111292afda70d))
(br 85
(br 124
(k 6 12 0x4ad1f4cd226988fa7e47cd4e30d2b491a0e8882be812651b1326646c467a1a73d8e94f55d31133110da99923079a88fa7e99a6cd386a542233d4691147495c35a649e0ab9)
(k 7 12 0x11342469ca4236133513f849ff1d12a5ca9a254b98ea0a274a1047a06124ca566a9f091105474e2b59f93e414814d9091169517280c14b492325172808c2b5468911114246740a541225ac949a71116135391ff694a64a3fe12a19aacc2664a1dd3144c988358c2ff92cac98a4b0746b1c3493213e7e41d1e42482a3a7927e13caf38a65362228eae5a70d))
(br 79
(br 77
(k 6 10 0x4442664b350c244c144aab449501a684ae12c12dabc26b3720a0a2614aa03238485b0fea1059a4a44309e64a4944485b80c15a2b32121424452b3d20e2867f2543532b5)
(br 105
(k 3 6 0x1110954963a88a0aad)
(br 70
(k 6 10 0x24a5b22c306827ca220de4ca563a1ac93928459a295a4e0ab92025c9a2b516a344b51a2c13585329695c24b512da08b5a68ff4064a293012260a415099ab44b6b3)
(k 7 10 0x12a50abcad85b958898dacc3e92a2cd4268ad43e51d49434523055c8929b468a45664944ccf5014ac95b456a212b31662b4b920ad12dda4495733307d20566458993dad4ab270a13d9161ec89a0a92d455a106690809ed43092656a1dc6920292895285015a9ec55d4b849015a90d21a8990d9abe495a97056896d667f))))
(br 90
(k 6 9 0x4a51d21283cd48ea6a48c1ed2a2e51b079e8af20e91a6cbf92c0c22ccb111389ee4ac72b21ed7e19659224bf9a90717e1c6b288cfd370d)
(k 7 12 0x9b113415a27b0d35f90d3e59663ae413d3fb2df226ecb26e1a688cb6383f93669cf40de5fbe4fe4458f2d098c0da71d4a85f9ec9b34c3dc440dad35f98f1d9287f1b47b1370d3444d89b137a89fd96f90f665b1e0aad21a4366a41c83a4b03045a567af907b5f8df0d3f92507b83a464521a929c58eaf)))))
(br 128
(br 82
(br 68
(k 6 9 0x22cfb2931713e27e2e16e8b31df7210c7a4b44525a30507f2fcb7688d18292111b177eca48198e8b8af31df64583db1c815a9431a34d2424abf6531d)
(k 7 11 0x125204c11166388d2067b3fa842ce869383fa356e25cbf0fe9b60b449488b3ed496393349445a671d819392532505b996b31d8b82be2e3f5f759869e4476068684fafc5b97f0331d0d99921435039293921b59057d3cbf7eca4579665f9fe28c8b32c762e2dcbf15f171335bc34358fec77d859c144fe1a1c4b70f6ab9fe3b591669385fa8c8b1167f5bca5a269))
(br 130
(k 7 10 0x47da70d05aa5c49a2e7e4fe4eb327ec725a2d4912363e49cb923526d10229dc60a2e1a0fe0ef3f7fa2d661131d16646d3651a35a2b711b9f8c19b8609730da7849d669122486ae68216691126a121a639e448445cfd6eb992842964a12e56a2dc3faccb53045b9828911b5b89f9829393ae5a29f)
(br 142
(br 91
(k 7 10 0x1bcf2953444f9a21a3234fd2ab905f9fca34e8a1a7eabc24b94287f0fd3c95784a0446ca35f9a52ab3117267032af0d429173448d4ab0445902146b322d0a27c90abc45a8cea1a48d0fe6f146d10d28b4a88d0af51a056a89)
(k 7 10 0x3f4d30974a94245c42c2512af03fa864a49cfd4aacc93ab2848ea4252ac120668942b50c13a86527e957e82e88b49c0c45b451ab91969693f8f891cfcf622e68a35fe2049511645d214a91f68ae5a6ab))
(k 7 9 0x17c8905f12a895b8895a9255cc0c1ac5aa256e207255cb444f4fd4a93d5a8792e43c972d192acc3f52a5a85abf4ea2d45aacc5ab451a12a5ac0c254b5819a2751224e8fd4a9a4494b581966183032cd2a1672568a356f29))))
(br 78
(br 153
(br 91
(k 7 9 0x474254d24fc1c98a3f170c12d88d475254584aa4b1d4d9314948fc75970308942869ae4aba645fa246992ac12963b0d1167da7a56845cf57222e1a23e96c354a5943c91426e073d08a69c7447ca23ec8b22c352af9)
(k 7 11 0x264939a69f09ab447cab53e09b1dce2f90d34c9170d3c2c75351174d9a70d7cb454ac110d4f8d11467f1a2d34c90d0389571d4c90740e52d152afc4945197e4bcd4e24683fe3ad13e5a62073511f40e6af9091c0e4a32d0347d0720f259aa353eb9))
(br 143
(k 7 11 0xb9167210b78d844a7da70d15a136b744c0c9a8b31729f829f44d51d59851c0e5216e46a7d732520626c91a0e52aada7170d39584b9fcb786856a4a65c0c3f96f0d4087d0d665a2448596ad146b94fa642ccfe469a65585cb4c5fa8cab4c89b1466991234e52bf11d44acd4ad124e8187f20aab3e85fcac6b1725fa8c51aad324750d8b8599572740c55a8da2f9)
(k 7 10 0x81c149548459a0ea1065a66067ca6a2dd2b3d09fc150959a2e093c155a937c86592ab716e3fafe073122e1365bc6caf1fca35989917e5996e9116ea381c9420ed35f881a6c819fe3fc92c0cfeb32064d8f940da6bf529252fd56d1)))
(br 73
(br 143
(br 124
(k 7 12 0x15f3f20b271370324e819bc55a4e5184dcf455a544d98c4855a38972484fd4acad5e26e06990955b83ba5ca31461552e9f5c8a313eb92b426d4a5694627d2f0d60ccc3055a51a0612a9b2ad5f170fe27cb34ac27f055caad2e1833b22eab5185fa6e06d1)
(br 104
(k 7 11 0x2fc86b05271fa2957e599724144fe0ab955a5c2e4bfad9312955614b0d13f0560a8c5f894a3459c75370314628d4a4fc8290d4167eab06d2260b5b5b935474448358ca2f9148d9882faae7f055c90326afd14b0d09f0bf3fad93f4ed2b5cc1582d3)
(k 7 11 0x44415ea5306232b112608a32bc4fdfad34ac5c44855a5c5cb4c4aabe7e12f3f34caf5282bca34ca544b946699dd830d0a0a3abf1a6b94c8892944a51a8eb05370312a5095a284af2b54a06199a2e792b48891d445358ba85820b71d26b170d35b95e568a3135ab96d83414490520a890559aa0a9722ec15ca7c4450d24f054b84d94b0d4148bbf55e4ae06b3)))
(k 7 11 0x5993d3f55e95182599174244ac75055fa845290923b0334eaa5b4fd34e0aad1fe81a1234e0ad11f2688b38189532e128bcc4568c7688d1a8844b1c59982d1468d112a68d2d6e45c2aeb2a567af93464f1320628c63aacad20613b7f89b81cfda2b7368c72b4af3d8af45c4757f030a15fb1c1fcd35fb454a44495bf48b87f5f9fe284d13f67f032bc508a12557e2128d68b1d6725))
(br 79
(k 7 11 0xc12e66a7c8c11be828b90520b1b1058da8cd36896c4c8d11a29722f035987d56c55d6f2d132415a2c1105a08993466b1b519ac2ccb72824cb06066984ca555e9b20640e3a2bc57ae66a23aa08b92be6b037c8569730305b9aa92af34c3e6ae90d060acb)
(k 7 12 0x12aaf1f23182fcee2fe2f5b358d1435038da8c57b2c1352b9f2a35f9035a90d3e486a555e9b1a222e95146d1349173451a4844853246828d1a9596c0c51c3682283033460a45c579470d0b365c0e3a0d11be0657a6c095a09bc9981b2df2b715e34546598b526a5aacc41546d146857a06b326c8ba1a55da2a38e8bf068afe069b0d181acc2fd3226e2e2fda2a32bdf2a5))))))))
(br 90
(br 88
(br 134
(br 91
(k 6 11 0x9f4192a5b2764fcc1889acfb32c444e71b0328d29f6088f9954e4d87f236cf47d12a31060b62325b60a0e7628e364049fcccacc7d3633d97031062967da0c47b2d02242194b68326d2aaf)
(br 140
(k 7 11 0x48c20d32cf10aa509f8d98e4adee48c2fcbc53cad5e4de064ac9b88195bdc47c0c2f85f47b1d9632c6598e32d024bd4b6f11e31ccb578c72bd7f472365787b20e06cf9dd3497a6e40cf705fb58c6c1408f710a60ccd4a52d3391c74638819f58247d2328f2b0cf47d0665ced5e33d3351d1f095d659ea729aaccde36544a8ccdef11)
(br 84
(k 7 12 0x10ea317e67a762947bb1ccf0a333e9a8941cbfa4a141f59f1f13f33eb2234a3a0892c254714641936f7a6c0c476ce30d0311e972561948999b1e7e33c47513518d861c6cab26def112128187f23d8e1fc8f33deecb)
(k 7 11 0x18e65d64579970904de36a34f9f45fa3e133232055e26596591463d97e28e2e246fb23b1163a2432cb20fa8b96caf4482574757a258e2bc19e3dabcb3392643e92b091ee31e2223e060e6810e6c757a26be8d23e32cfe5f93f4545054960c8c7b95e60c452a222f722252b053e9b))))
(br 146
(br 99
(k 6 10 0x16d2944894a425434d1192328f2643694aa9328a51066d5083dcfd27246a94ac7494a12524a6c264e474579ee51e7681d36324ed0332d527d07b7b8558f65957854c1d961566595f2b41d2a8d)
(br 129
(k 7 10 0x2843fa6c8f08f4084d96e4f14f849fcaf9187f2be0ecb16e20c6b26e0e13a579ee3de968307f54a6d4abf0f62bd961aca6a52812de961accb9185499423e32a11467d2d88f5f93f2d69dc9c658ca5fd0c41c40bde969dc6506cf)
(k 7 11 0x111284bf16e4d8579ee9fa6cd24f45bdb53215e88a6ccf15e7b90733e4ecb9588da6e2e9502da6dee2572711195c659e9f04fcfe7d888294fb112768fc6c47c90c4536f75f99e2132b2572729a23ccf95bdd96a9)))
(br 142
(k 7 11 0x45c49d2a4fcac1fe56c713623499a36444af9fa6c84c9d2a2fc9f9fe46caf7da5642242a7102cb24e9f89d8fa56073d093cfc50cdd8e47c304b6af8b8990892a69ea18cf4fe7a5b8188910aa924640c9f678a12be7e9990c044cd2e7b9333dd3e8b9013dc608cb7bcdd4d638f73047b9830132c32cda40a746594f4d1429db1e0719)
(k 7 12 0x10105d1f69284a022bcf70fa4ea9b2b8ca7c225093f890975362bd175b91145d1a9511a3dca688f65cae3232e02a91524ac87468659fd4224e549f6024ad331833b1835d05f5785f659429dd3632c711f8198e26c9f31cfa2229b2dc8d4a84453646a1226d5e8d860a064e9511a27f233fd364264e2dc8921499112c18fc0e7a1329f31e0305))))
(br 103
(br 142
(br 104
(k 7 10 0x3f4295164b9470d1471f0bf28e122fdfe25727146b782a845f96e9f852afc52a5e762342a49d469756614a60cec9ec6d4627f590ba4abfcf614a8325c5f29e29676958a924a8ca02a5a596ca10ff4fe52564b79e9a51703)
(br 129
(br 149
(k 5 8 0x12a8b27f1f2b29a88b53d4d8c952f70b3a96a992a33292ae264fe4d55993895224b0ae51b3d)
(k 7 14 0x4e84ea3c9f29d7254c950d153010a73e92a508919fe8d5ccf42549a952f70f79da9761928b7196a9868a9294a1a7e998084a9a4b924612757d3f45a556e999e99482822e6a510be7d2a61a3dca327a8d14f4f6465ba64a580a24264a93586b8085ba0c9facc549ae7655c529fb4f07f59cfe36bf0f7658f74f45191622def33a5899304304d6a30b635afe7719))
(br 134
(k 7 10 0x13b1464aabc4a97e30546255964444ab2d173316629e8b2cc699d895578a327a952fc9acde231b0af32d3b378af1524cb2e6a26ea909947cce221529ac6d2b11654ced4af723611ab9116a924259a642cc8b5296e699da3e2e45c8e2990eaa91165492a8988845a555f3f)
(br 149
(k 6 11 0x2848891138ae42fe3223238974464ba7d2fd4226a889ec88a2d729f0fe32c2ea851617244c155e2bc4cb2c1ecba5fa85eeb30cb45845ae6425f84bb2deea9129173598291f32dfe454894f62295)
(k 7 11 0x9e97f251125fc043dcbf9288b80aa43dd9617f254051951865c04a5a6719458578bf8fae53d02dcce232514216caf5c85f96d522fc95116a12bd33010fb99897abe9652def194f8b92a44a857a25467ba348c9125f9197ba9492a020f6f728d4246d5e65a6567350af088997331aec28b5c8a108b34932959e87eae42157ea927a236855fa644a96652d4345a260321)))))
(br 130
(br 104
(k 7 10 0x28c8d27c8d9ec434d25cc8428c9f8dcf452d2b8492b3f64211af79187e9ec9f236374913e95a361a49f458369fcf6a114613e3f52e7b1665653ea38dc7c939fa3d8a1c9425d724ae133d14392ca51b03)
(br 134
(k 6 9 0x46d2b09f2150332d025927248c5fc6ea26924640e562570308db1ab25fc6e6ab911f46cf646d1a1ec8b46c9acae9e16645c6d2b4fc4acf661cd6da89)
(br 129
(k 6 9 0x3f513490f62ae8965cf494861ca542535124688927c44b0e7a49c4ecd430cc73d05d3fd239ea35732b1394e85ca34c32be9f9e8a5a7c8d2ce2bc46c26be93cf5299596d53c61cad7f25)
(k 7 10 0x4049594383a847eae4a1a9280a244e9fa1166927e525ee9aa4e7b0af22d968d95a542fdfa4950123e50964388bf50c248f91b8891b57ae66a1f4950da3e9279ea845793d9391ab995a7ca69fa32e862e4838b965a345ca7c32e4e8db0e6a13e57c0457c7e7e1968d1eea5c1d1f0fa9a82bc92894685c9131f7ec6e9252c3dbdc4f9873509f1ed3a928c39ec9c8f9962243d8deb957a3656b3))))
(br 134
(br 136
(k 7 11 0xb332c4f4754392a7ba2c3f5192fcd21fa89464fa46c97484952fd720b9264952fe36fd0f728d024cc66b27b05f8f72bcfa818c8fd0fa38c64d23f5594c8519f4519ef51548f708dbf4d33d0bf8d916579ee755ca7c9985ccf4a7a7e9bd642266ea326a27cb322e6ef72fe361fc8b2a2972fe56c3)
(br 154
(k 7 14 0x2fcf717e0e3091f5ee812368188daa54640c855f9ee2fd591014f6763d8b703043ac88b5487184a148ca56af408954244aabd329f23646eae46e3e12a99139a78fbac85198e1281579092b29965cbc998bf8d91b17f2b8184ebdc99933545597ba6596c31724493227c993594947ccb2be5e116cb17244932af4a82bd027d11b57a0709295462570927695a36af2368ca57031528cb2dee8d)
(k 7 11 0x7ba2c9f88a916a90cafd466769f12b81b0c458519171b3dcaf8c851c6caf15e8b7ecbc166bf8d92b46eae1fb2f1529f054a2e5e5f9ee3dca8a2a9f1fa8ccbd46699d891a3620e5ea312b8cbdc5991689579191194e9a43aaa45f91a61a26074d)))
(br 126
(br 136
(k 6 8 0x9f1a44ecfb40cd22cd0344cf41ed66484bf4f89ac6c45a6f217dae42fe3624e9d841a2e66a32373d2fe0719)
(k 7 9 0x117212430111b11669276af90c6407122642af8cd3423e8dd256612b3d15e4094b0190ca459a7e4ed3e11ab908d5c91f54c062a49446b447dabc5985b2fd3f1f8dcd418646cf6521172790865236bf4a64a1522fd3f351125fca63e13a8b30c4fcec5967628e4f4d14b43841d1c7fd2d465fca63303))
(br 138
(br 136
(k 6 11 0x4ac908a94865628e0e3ed2b46d7e21cf723ebf10e5fcaebb492549fa564ae420a33493e619745f9ee7d54c945292a295661f53e3dc4f8f7619f552b91425b89f849733d)
(k 7 10 0x2e495abb1940441e924ed521eeb320f210a9459672b5c822d5e9dc852b8cd349282fe7f25465669083e92aaf0ba21cbfa6a8459986a50cb7b8f78c92a8d95ca42a450b0c2bc3688b3ea86325ca7d4a2133d0f74bc9f5789f236c350c6427cfa2e90942c05020a31c4b3579f42bcf78c8b3146af8487d54c049495295065a2d0e4aae51b35))
(br 136
(k 6 10 0x1034848c972f71035f8692e519246a97b9f481827ceab99086193f33213035f81867d40c0c52acc3ea7c45996a97bd344897240c8b2cd322dc81c64d23dc59cfd033d8a126519618b92127f4653f3d)
(br 148
(k 7 12 0x2fc5790965bdc7ba32993d90941d1934852a92f732d86405091ef1941d1ab3032def2b17f3f348cb618b347ccb46aa4838a55091b8fb4484922286832fd4b0835f93b8ca8654d94d250c9fd2cf62fd4b6194b13350d4b7bc644ae9b07292a6a86a5b451b03)
(br 154
(br 70
(k 6 8 0x1167bc1c68c2446d471f0fa5c884bdd664aabc8c8a5ace0ecb14f2124ec1e962329112a992369f92a104d6b99e84c9530714b83a57092962cccbaf933a7c65ef03)
(k 7 12 0x4ec650923284cbc9c880abd038c8819f5524f43f8e2af27a4ec0e129f1423dc8ca74a9658509193ecf50117e9d81b0c459074045497e2e87b9acfa2e53b034f8a592b5fc0d86a523e6583dd0d012fe0622c84972488f7030f6b34bc2cd962fe06c3142489032bd722bca184a7e7a2bc59b2c599963d93e618c35fc0d3a99))
(k 5 7 0x54a32ff2562668ba495f072427b97e17f3b50cf78c86891b5fd9430c9635bdd5303)))))))))
(br 123
(br 82
(br 134
(k 7 11 0x14d11147532a6ab29b15e8fa7647c8fccc5ccee3a264892e6235104fcee424bc468a32e4d33b40e9a2a28547d038e89f17e32d448988aa495a5e30b33889118e8b9222274891867581cdc57cbe9b1908dced1f689030bf8ec45122fcc14c88d5643491b3b47d030d63a8c344c455217c8b11689103a69d49795e8fc563335)
(br 146
(k 7 11 0x4893650afc1366930d7f031072fce250b1c9a966909112858e0818ed2d4304e8d6bf40d36071909b8e87b598b307f5fc0d862851d63a6414d444d69f04b3f8a6c0cd71d5f8bf1fc1fe9aa5c0d86a912b59835c458e11b438194313e88d364222c81a0c8fa06456226b54ae423446aa446ca6762a3298f80f7438c88d54d3606d1)
(k 6 9 0x12126a50c44db643010a6ae6422da7b23652d1095d36424d60229b21040abe9b2b2da27c8b5796d5089f8fcd6331523e2a65631ca9485030654c85fa155335809334ad03103a5cd6331d)))
(br 97
(br 134
(k 6 9 0x2a53509f2cc638dc1446e8246e0a4fe3a52c38ccd1d17e599372517f1b9ac0c41d1626f133f82f8de8b97b2c465519b8bf998891525c9338ed467f11)
(k 7 14 0x46492a6a1665cc960b490c7928c72872182892cfe3a494829f4264c118c9b4f88159cf49d24a09f4dd6e031d9aa8420a6faf91d979fe4744662a83cd55224a899fc9abfd66cb15a49d05a4a7a8c8559533f13354afc0b76b0b75b9fa7c4f902349324dcbf549fe4b1113324e99a96a7c063a41c9b88126ea7cd696b307f1526ba5cfe4b03))
(br 85
(k 7 10 0xb392c444a9664fc151d2228ec648fa7e47caf9584f63e47e7e99c461a8d11f8e84f91a9fc951d27e27c8f99c3622a91528c919468568e254c942a6670d466221068d11d4d4fb1923a46a255ec721a4750d548949054764e2266a95112a995854c94224992366b513fd6607b2355e235ff2b4cd8ecb)
(br 79
(br 136
(k 6 8 0x153252b483c3519212a4a1a8cb044ca124944cc353624a6b549338cafc11b5149d193588d27a3acfd0745516b9)
(br 130
(k 6 10 0x3dc8d3515a83a342b4a19ea1a80b043084cced2b31afc27a95a435993ae42852b848754f46149cac8fa7f21216683cd523a4a34d2d10ea264c21094acf50d40582246436b269425a29b)
(k 7 10 0x68aa459ae45cc544b98240c34468c12061a9910992a025349d4f6322a484b061a465092764663f0d6889da3e849b49d0692c90960c35324644252a42602c123284b451b35132469525363226495c6451aa44c8ea9b5f850ab2256133d2130d09b4cc043d88d4dc658211a5b2464fe3e4fc54a3323819ac4ae2a7fa2d731d)))
(br 134
(k 6 9 0x11905f599364d602c113b08f9ac0d113d916c70a99d9460858e9ad6618259d0459c75364649fcd49fcecaca6b1f2268dc44f6bf13611e9d9a88f1fea28086f25cb35487f464a91518faceb2cb)
(br 142
(k 7 11 0x2bc65a6c4dafc4da262fc9b284af32e03210ad65aa48c88f9198226e7f03196405193d90145b1c2f97e578ff0be6b17e893185f226af0beff13544afcf656c5ca4a80d0447e6a95d4445a534f15f4b20650cfcaeb3)
(k 7 10 0x28c818d21ac4aa6e0e3dafc90a0654b2c41d166588d1438199688ab4f6c713a19683b285c97f3d274d22bcc70da56afcf6444c732caf46acc184896597e32cb99084d97e30596235733d496062fc3d95a2bd1a8915e658f69d598ad0ad92a358f05)))))))
(br 128
(br 130
(k 7 11 0x11d23a61a2c2c93227f1f2bd72264b990a7c8f8afa5861d26365048d2969f30c61a3b219384cabd1f17e57a3e8904fa5e3e6b1fe7eb311622c7f9f8bf26cb78d84fc6c4c9733f8f99617e9911ab911659a255f0d24e2349f8d8235565b93e5b9f8b942b446193218729264c24bd235c859196993f94f3464ec7)
(br 142
(br 76
(k 6 10 0xb926cb328c950b3609ac484c7ad86b59863cdcb36086b0fe7b26e7ebf18e4d92a23e2bbfc7f5190331c8198e1bc6759a243d9fd7ea1090966894a89b1ec1ec6f44acd7eaf24222cb340cd6cb)
(br 82
(k 7 11 0x47c40da227d7226d524e889aa4fe5d045ae4c742a066b11213e4ed6751304d18f83fd2c4f8ff4f8195ea30d63f4b73f8d1276a589b2766703284818c883206429ac8190a7f5484ed3f81a0c548a935a15724cc59c6caf31d031363dcfd12bf)
(k 7 11 0xcb12e6399681b0c14689549a2b71039e942688d126a819a2c18c8c149c60c65721b45197e9754a7c68a062969dacc68c8e322fd5247c63b2d56196895b89d11ea309f99afc9ea670312e59b2d86810c15190a2555e0d70d6581757260a7c5ba5413ec1a794fa5a8e068d)))
(br 82
(k 7 11 0x27cc309f30e069d1525ca3461881b451b2917230c8d1729d9ac5431d172ee60c0e3246c8b2bc9917e8f8bf81ae64217ea10c75fabc6197f03948284af9793e61c5c5cc5446a5e146b94fc7e6afd25e61842afd7222c68a5e8f89f566068725e4be3e3060657a8c2be2a9f8b960afe6b0d)
(br 76
(k 7 13 0x1032fcb9142579079096641d232cc7b27cc3506073d23e579962cc35c1e068d15e2cd969d1662442ce3eb9428c34d54225459afd5e11fac9ac46d7f3f26ac181bf42e5572371f4285fc6d1f13723818bf5786b6590312a5fc5c518d626e0657997230b9518b95fc7e6b0d)
(k 7 10 0x34468adcc318e5b8c161bf4618ab30dfa47c65a3e7b1033e9fa4249d5f884a15a29f1f64493a8190765b0e6a810b3548d140d7245e2a24459aa489206d17e8af27f1f08568a7c81b0c2f912b7868d11668b88981bf65232caf02ec0caf5c835c2440cd6b960a7c5994b3050781b0e6a8d)))))
(br 83
(br 82
(k 6 9 0x22c4fa0719113414d24be330d129928329a61a44913206609ae32c7097c6c90c9c88ccd161ec35a2d8e47e06b921a5088dc144bc363e4a50d4742351d94c1606d1)
(k 7 11 0x8ac4446a2211b1b8facc8d90d4742ce36a8c152ed10974a966cb105a79117fb1c509056888528527608b320a344d288942c13f888a66c11424ae231545899911474319fb059eb060614220b2b88c558e9f11686a0643446c151d23626e0723688fd4748ca3a82c0c40e3ad10d282847d46698ec3582b7))
(br 78
(br 143
(k 7 11 0x5fc0ccb14612e6b378af28cf6b31724091d0464be7b51ae5662e4acc3440d664d9471d68a944a9664a4a52268d12a899471d68aac12a9b246cb81adc34672434ad4c8fd17e68cd4305465fc763214b0514a484a32fe6a2267b8e9594d60a7107b8e9598282da0d4afd0b64189ec0c9735a35729f)
(br 153
(k 7 10 0x1075c8a32fe4a4d6329f0a55c96e4d88b2e49f5184fa8d7f0d186a1041d865ba2e421327f1172f86b2c2b2486caa58c9230c39aa53070d151a4227c8c972c35fa964a2468d14b4d0a34684acb6b94f98612535a657f358689f21b212544654a608d191a8c35a564dafe3b03)
(k 7 10 0x14ab30b361a84598b352abc4acb74a8af59b2cd1065a24b71fa83b0e7a688a3a8c6b23abf8c85fa9465adcc3186102c3166995f95c618d152a7e26440b0d7e6b17eaa82dcc35fcfeba1873f45e967f92c0c038dbd1651a7d720bf59b0d425785ba2c46acd9715)))
(br 138
(k 7 11 0x10523a82c7c4aabc235664a953110958889557b1c578af63b2c28d3f2bc8b90a2e86adc828690b72a62656a054222d964153d2fe22c31522fd662370d0ce45e36a911b5facd465790d14942a22b94588890c4790f3f0f6af0d68b63a9410e8b6397e928698691723a65aa432e830d5b8692a482a27090a4a22ad434a184b053e26a2254a82d243ed5a4245faa64b1116654b2d867f)
(k 7 11 0x5ca64a512a658a55fca42352a548529ec8d95e8d59c445592e578af9789b1ec9ea268d888bf2e49f8b3344a98d95eab0695191ab7a0c3449e562de7e46d3f868a0ae4a8aaca52369faa28d598a5196b78190d2dc2ce369f93f7eaada3051a2435669588ba8cbf306669385bb060626cbf17ea5136b712e57aae7f1d))))))))
(br 104
(br 130
(br 103
(k 7 11 0x90a1a94a9423646cf74d9a54abf08d9248b528852451a47d1b7eae452c45c9c2dc6d6626c4fc6c47df2b74a88d23a8924e40d2d526a26913627e36bf23ab7080aa2949a44dcc616d168996a06c352a8c26c5396e6d1fc4b6628ea8c2e44dbe63efd4a82d91695a4c25b1b4dadc44898c0cd29491d7ca12a3468a8cb4519274acff1d25a6196d2da69468959fca38eca426a5babae54ac1)
(br 123
(br 82
(k 7 13 0x234d308d8f88d1ecfe05ba8a253e1a48d63acc69851c7d364ad1b21b1f146264aeca4da86cec95a3f773d8612253ebf10d4c8569ec13737aeada5b4d28d94b04939378d8a124a98c0c24f5f3fcb53246ca6c849b9a72d449034b652c318259a4a28cb326ac18f92d1255f849d45831f86be4518a6b4c8d989270d261b4e42b9)
(k 7 11 0x1b4a327c1371f46d464ed2b46cd326d3ebf13eb90c740c9d9269f6082247f4f926c111f4b9fe4894663a65661829f08b24d4e4fa441d64a91b1d728d1661f23d9fcd36392d1461ad8e8d2a263959609fc4267a9b10a42582d34f8969fc8dd644a582699bc69bfd86ad))
(br 128
(k 7 11 0x146b7146b327e8d849a3e9169ae42d8fe1fd6e116a5a369f5c84f9a546c111d4b5a628c8db4d7e28c8ea7d8249c8d09fc7d56d35c87f25a8d91a3063aa313e4693d4fcc18eb4d6e9506d4589927f293f93b26d1b25ac307f34932c1242b94b84f9833b54427e5ab71821a489468ff4b099526a22349f5bc6d27518931ac9a9ec44d23534d34924e24e69359273fcb58ea5)
(br 83
(k 7 10 0x132c12344bda615ab92ccc193a4ca59236992b22e4e12e95b0c60a7c3f692b38da14478c130e9e7fc0c6096e30493b1d4a31d1a30446b1d262948d2dead0c760bfe07292068d8a8a368d598b3236b75190327c26493568914694ab96990d2b48d8b726e06699b456a8c4493249df256bf5831f)
(br 143
(br 68
(k 6 10 0xd33f5469526a16c86cdc71a884f9250d69a9415196a36a551acc4b4a0c74914a8a4cb54a15648a54a569adc4688dadc8dbf546264a5156fd235a6b90972dc4fa8d1a26c8ea8d2a28c46bf572c1)
(k 7 9 0x38a9427ca8be55a46acc9f95a4684fcfdfab92a27e88d41cf95b9275ca8c5689f469fa4ae4e2dc2da6c4d9b45652afd8189f40d46c113b4a87b27ca35293b12a5691b5b5b81c54a56d6c94932956092b2572740c7e95a52c845588d5bcfd72d3))
(k 6 7 0xa311d52b4c4fd5ab30a32b5f23fd1ab7083b4d564692f24b3f1a65d52b1c1ff3f40d2b8e83fc9e26c1))))))
(br 126
(br 103
(k 7 10 0x51851c7e1a0bf254ee13ebf30d0a991662ccc3548955ca363735051c7e1a12740e4a9d8cbe43049aaa65e2dd355187d8eb211e461a8c7d9f246e4a3aafd3a2061cd26a93e47c9335911b40d46bf0935493ab91014593b40d1f51add2b1d)
(br 128
(k 6 9 0x24ab30bf2de7e13e5fa1566990c18b8ab4fc9f92ebf146b312a25eb246b063f3526a2ce4a17e75182598995f93b47d73350a32fd67254e8bf2e4b717e4d55924d725bcfc4cb052b1d)
(br 143
(k 7 10 0x3bab33f4c44b889698974fd314e8d346ae44e8a34c8a346acc2e51a28cbf2541953a3ad6532c10d34c8c13a913182a3468a30c29fb4c971593ab045189728d7e28d6e60a252a25ca327c5191328c954fb04b31334fd2b2ad32bf4ec745f87f40d8227689accbf17e598955ca7cab4b84993ab926a4ab04b72fc4492a4eaad46f9)
(k 7 10 0x24a4292681a643e50a8182fe3a973e5261f2934fae45190324d7e26b2d12a934fb043e65a0ea40c74f9508a597f2581b0c2e51224cc34b88511742b0cb77c9821071d534973e47fb060611b5990d498b329e7fa6607410a18dcd42163209f45c9e2681be67aa7))))
(br 134
(br 82
(br 123
(br 154
(k 7 11 0x52d192662ccb617e2da76561665b1ec9b11a6797f2b1665fc6d0b572562644faa4f95f91b60cec27cf95f87ccac4fc6d6629f3346d872d1657c8a914649be6a21467b24a9f3e57e2fc7c8f94e96d671f)
(k 7 11 0x1650bf8c9ec8da5ac30d31369913ea95f8d35ccec5488b61895917191169db4d732f1365ca324ac89842a2d728cd95262fc10a9f5f86b63aa427c428da69548694bda6b99d890a336503598f255484993b374ae328d07f599827b136909378d85fcde32c381d3495a4a8c8c32ccbf968c1978b930492afe76f9))
(br 103
(k 7 10 0x236306664cd1b266c130d2f2f1861867f0d25994d2d8de8b548c34bc841071d6095230c8923a40d86a923ac13f8c326c9da37012e481a0d2ebf17e6093616e83458accb4b725e9dafc4665e4ecd64bd36c1ab846a3b3b819374844d5825fcbc4f96e27c695f90361d6636a3)
(br 143
(k 6 9 0xbf1f25496e6091d3e57e7f2264bc9cc4d215c89b5fa5c8ca725c8b990925126b95fb4ca8982304fe34c3d93b69b05261f32d46cd34488cacc8cafc69ae499be53aa3)
(k 7 11 0x1ac6090e9340c4f89f5182a4f935a7c29e323e5a65f978f940d864ec519a69340d720eea92e45483ba0e325ccd42e52681c757e9d25e13e2fa8e6a4bc97a273f1824be2757498b32dcc11822a57e972365b97e23abf44d827f0d24f834aa57227c7f5b89f1ec6d2757e152a8c753560a8e76968bf4855917e9fc760701))))
(br 78
(br 154
(k 7 11 0x30c8dacc46c24d3f33469a6b918625cd35ccbc1f3336189734d728723e4cd2e186993e4fe69afc6197e027cb72b7cd5c0b72b7ccb416df31f59bdc5face304bf9d8bf8f8559dc61a145f972930b32e4b65f9571f7c81f57e7f4c88facd1aa3)
(k 7 10 0x92acc81b0c8f91f99849bde4ab90b3266b94686197f331fd5299024d1630ccf819a6b91564993267afcea17e7f19e8fa8c1472324d7220469a4d7f3392c748f926166552e44d8f7173338c9a765428b91ee9b0c37bb4e4af9))
(k 5 7 0x1729728cc10a38eb4c28cd3499414760630460be63ea70750ea61a14a8a4df2f7)))
(br 86
(br 142
(k 6 9 0x4fcd32cc819fec1242558a124251a4b0361825d269f2763feca4ab04508409ff2581b0e669d1334b9a65194352c4992e91ccc25dfe1f2c3a7cf606a70ff44cfe4b9a6274b32de0640d471f)
(k 7 9 0x10363972f70d32cc2652169946b98fd044e8fe51846a44a57b88d09546b4d6e0d37bd246993a295461a73f7bc0d8628c509079d87b30e06f763ca427c4faccc37b844e8652e32f7638f709347d3eb9084bde5a23c7f1ee6f81b0d3af9))
(br 128
(br 81
(k 6 9 0x52d3749c4d66ea7cb45c98259d2f99a3693cec17e6599c7c93a3e4cc67cee9f0316e1ac4eceece4ee065452d274464a93893a47c4f99f232db066b57)
(k 7 11 0x2424fd3b4cd7f030ba4a8ff0decf90a2c2e93f8985d44d664850361853e969dc0ca782eb3eaf1b5f9fc2664240d865c823c99a0d524dc0c17552449fd7e9d04ed3341afe064cd162a513266bf3fb044cd213592a6184fccd132558213f3340d3f5fa5c54854cfcda1826bab8a89167f27e6b96a06c7))
(k 7 11 0x182ff40c1469f2e44fafdf62e45cafdfe11a4b8b6c31729594f8c8b94664abf81a7463946296c7898a330cbf0fe4bd4634d7e937d84cd8269834eb6a5d958e937f86089334d8e9528c174fe8ca564cc7f9282ec6451c952b49afe07292265f92e2e4bf698bf8182fd370351c7c116c12fc4bc85fe257210e2224fe6092e1253facd52bf13b8c89cd3e4a8fa8e06cf))))))
(br 96
(br 126
(br 82
(br 134
(k 6 9 0x4bc2e66a25f2d7ca74a8849abca37c8bf9ac7c27d7e4d445d965ecf2669789b2a4b99a9494d5f3150abc4e62998932bca49a65e1dc9b4bcbf26419516a92e66b01)
(br 128
(k 7 10 0x9b264fb23a8b17254899aa62a4ec26e669f8fcd4455199789bc764e1f661d351d89b1c4d51a4a453d344dcd65e618a7abd1f8e8a4c554d13f4dee68f92b1d1164dcd53f171194f853d3c5398623b4f45b3c328832926b8ca7e962329f0cacf2a31f23e3599f4f5184fd644d82dd669f1d4a93313e8ec5d7f03)
(br 140
(k 6 8 0x27c8fc5c99a3e4cceef913329f1f5187d5fc0c5697e3e47c9f4ba1f7151f3334fa4c2be9e065acc0ca124d3ea72761f5161f51a14e45d2d864ec9d9c49d9953ecf)
(br 152
(k 6 8 0x4cc7d1512729252256938a867927155caa40fea124e2ac70cf8e85c92a9920aa78fc0c9995920669a9e3e126b92a467a3e254ad49d662a9f)
(k 7 11 0x11f1338f91f8abe427ea894e4ec7ccf8ea6a2a32b22624e564d63f618aae48b93517f11257178f84ac7c4aa271107ca569f295384f9355cc7d9e44c31df24fafca797e95ae4679360bfa7cacf64ad3e26d1313e5383fa7d272b7ca54093a597ef9958f922e9f8fab62b49)))))
(br 74
(br 103
(k 6 8 0x45c748f91b979314063a2653f352024a5058fa22267310e3018ec0c225024c84f5729f88c345793d4c94e26c4bb2e6627f1f4ce1af9)
(k 7 12 0xf906f7ca2f1f172474b93e44749b8fc5cc21e4892e4959338fbe4de47495a67117dc548ec048aa7a20705474ea7ca9c9893e0b31130394cc42253d88ae51a1374fe03172664fe028fc0e3a0a74dc7df2b712b40e624c481ca446d4257a063ee233d5391d112b9434958935c9575754f94ab21f4b97ccf48da7e2fcd3959354a51d56607318f90347d170bf4bc9793f598fcd424d7e17e939b8bf59c760299))
(br 78
(br 130
(k 5 7 0x30d1f13e27e3f351726188aa3eb94fcac2e4409594fa9e3f0313d30d5a4551f0a78fcf572f9)
(k 7 10 0x22e8191912b44cbf8ed555218621ca39994f197c9d417f1d1432954849ae52995a2e86856972932329ea84a89339ec7df31511f9e827d7f332c3151322fd3d7cc7d7213f1523e50c6c67a3a172998fc0e621671f45c81a2ec31520ca99ac8bf4551747d729f808a90a8c0e6299116618bf17e554cae4958a38fbe61b35))
(k 7 12 0x11911d81c0409f44cbc4ccf63e4c48fae4225465cc359e22e8706554cbc32a8e033509386a0231cf91f2af2cc3f90132d9ea93e9195243f926a922649be54222ea92cc504d2506628ea7d1226a9f08bcd5114fa240d6875486b4fb3c97a7a89a4d73151f244889988cf5cc144453d3aa0a13744ccb29e3a751f3058f91125705071549731d10232cde1d4554994ef98a82a51acb06f43a9d86ad))))
(br 130
(br 99
(k 6 10 0x4748ea9493c54196f74691509346bdca74acc44688d7bae44ae127c9311a72b53861cc5ee30d0958ab41a646c7429da72b7bc3423ad34c83fa2c96987354354b01)
(br 134
(k 7 11 0x24cad1365b95e528b13dd1a990b97b89585cd3e36cf4591b4bd865b14e5b8c318647d3626d6ea78189f4045b94acf4588d16652a6c52936a725e44636c37b8a730cf9699b422c80a9cc34489d4c51d2024454e61a967233d1f23ef77c89885bcde3a9529432cb244a75327f11d4d9015b9015293a3dd014689d2b54e53c67cb49bc0d8626e2be9e97c04223378db3d16a3)
(br 124
(k 7 11 0x1fc8b23a990824dd4f8ea9c368f72c4b62c4cb14e57927573f851a4caf32e27090da33c81a7f1f8e8990daa714e4996e3fc24539865ba7433d1644e128d9ea84227154589ebdc8ec0c52c9d4e2271524f3d04f927279eac6123dd272267f61ab4235ee678f733d1347cb624f1547d46b9)
(br 129
(k 7 10 0xb11094fbdc4692acf04fc25ee10946ae59e5b15a264a730c499962c4acabe9f4a8cf53c267a6d1464252614f4f9fe6d5389f48c4d8951b5a71d7b85b28d9f3115a2b4509311633d2b6526d5388ea545ca349e8cb5ae626d11a16e954da8d331f)
(br 149
(k 7 11 0x46a844e845b3c4593d84a4d1ab91867b8cb539125c888aae55d03150d3abbde12ad0da3f8c313e57c2432def31284b94687b9630930d5ab3024ef33d588d317e4fbdcaf4c8499577b87ba6c5f93ed358c24b613d7ba4e2c5a6a71293de6e262f759a6427d4e34d6224ca132def093688a88eabd9e8b0cb2853e58a9c988aba7f6b2f25511a879ea643dd423dc49d9657a2250c553e1a73d58c24fe95)
(k 6 8 0x2650922c589ee80da44a8ad45531848ad619fc404f74687f2369d618b92464262b310a14c88d5cc7c5c84ed3a998f835a3465a74a791c053f35))))))
(br 134
(br 82
(br 123
(k 7 13 0x2e4999dd94276d34662223eafa6cd37cce44ad3b7c846e6e26e67198893b1263e537338ed4469906134494d88a9253b257333e895b4c8da571920688a6d4e4cc26d520be4fcde330361d34404fa4a9364ac8fa6d4e2541469d9c93bb08a93e6a27d23226d2b7ca9e9e29c4194e09b8e92b7c9f4a738d445392a14b49be4e26109c9c6761467d265192f85b12df29d406660d64dc0d8735)
(br 88
(br 140
(k 6 12 0x34c53d5c51d065689dc7ccf106af17cfaa31234bd3b3e85fa394ec710607c96cfa8713f3717c17cfa835182065e5f10ebf1114185f56a7da61952e25c9f24c2fa1d8f33)
(k 7 9 0x1fd367d1a62349b26616e3ed3569e420ca76996e09ea316c7f4d81dd36699f4f339088cb42dd25f626683618772bc99a6f5115e5187f4d90f3b3eaa40fa5b5781dcca56d2d464ad2f6983ecb421cfa96a5f15638b734c4d9a69f2928e92d24d49a59fe66f9))
(br 103
(k 6 9 0x4d91d45ccc8aa069ba462324dc444dc751599a8c4ae9a3ed3e40d1b3ec2e53b338eafc5195e458a322cc3548a715f1b8c89fa66a909722e67198e94f1365188345cce6b2f)
(br 128
(k 7 10 0x17222cc354d2c29d5e30cef13051cecc322a8b549372f12f22e6999afc28c95133a892abf4c8bf0e41f6664cd5d520d69f2dca7116275525b9dc5bafd731d08b9dc458612bc7f51d3e9617c9b2664da2e5e2643dae57f35)
(k 7 13 0x3e49f09f49a074b13649cbc4f87f1729f51828df245cd445aa49b13e518a745c643e6ae9686526d199db4e5e2a45496e69ae57e9d20651a2e25cd30d39daa2bf999332bc248dad344d4e34d131528c8d35c9f2bf2325c9327ca8d3b1f27646463ae65699853c665e0fea908b53c6449ae66a4cc4fa3e5fa8c97a9c45d4625e6f26a9f998bf63a4cb095a9592b5f92b899fdf315)))))
(br 74
(br 88
(k 6 11 0x13626d320b3415487f34df27d1a64ccf70b6af22e526467f246d37c84ccc6359332d8dad32bc48df68d9fd6f09266a0899ade122ae99d55f231e731d)
(br 124
(k 6 9 0x55ca34cc8493d99a9c23b335ba74698d34988ba6b093f94e0fb3f9372329e4dccd6f1517224c619988124d358489b24d4e4e53d0c3354cbdc538f7368f73f8af518b70de4189b32d2b4bcd666cf)
(k 7 11 0x3dc45a664d88754b3c6988922b0914ecf9a899a3f1d5ba045c9ee0b949d7e2a45c9321249bdd018e9173de222662bca38ba2437ae457927099a9011093f90722d27155b8518a32bd162e6673567a343dccf518cf2255e3dd663dc47d333dedb11475361ef4147501548b923f4117e33d1f44a7a80c756e33c7f0b9678932fdee610af9f85fbdcc6891728ea124fd0398c066a99)))
(br 86
(k 6 10 0xf911f4ccf78e84fccc9d24c99a120df3361bddf207f61bdd1a8515e32d133f9261748114f23196c3232937cc547ca1234c277514ce331d1a709428d35351918e48c933fbe44984fb4d967cc262ab1)
(br 154
(k 7 11 0x7f30c2e51a3e4fe9f08b13ed31fcf9538d30d69fa3572872666993334df21b40dd973345cbc2a4d34cccf408d37c8971fd32bf2760fa831867123eb309f8fa9df2f725e4da369d84c9f32d05b4fc7d0317e93b5881266aaa3)
(k 7 12 0xb704baa68e1fd6eb105fb3cf71575fade3a34cf77c85bc2562174bf1a6b117e5888b2c44d9a6bf5bc741dd722fd321acf72fc5fade3a13ef77c963659988997e7ba643eac4898812f8991eea99d889266bf5bc748e91db2be4fe8508b2de124cd720ca691969d9f5191965bc25623dc17f3f96a3eab9fc27cd643963331728988d34cb726cd249a8df315)))))
(br 138
(br 82
(br 99
(k 7 13 0x95a0e5f89354a54899ee4ac113459fd1b31948c31a69222cfb7ca84938518d67d9a8a69f6921866b23afb54c043ece211a935094e524810d6a912653cd4579ee53926f93ec6495aba276a95269a4bcc39a8fb464bf7c8429174f4ac428fabf8e8464d64aa4d1ab90818c9115c8a7117130713fbedf2ad)
(br 124
(k 7 11 0x3fcac4acfefb1364ce561365f9fdf72d0a79991f44c43a265fd24fea111f4adee4ae6647cbf51ae427c8b9991f5185b697492671149c4cca74a8a74fc7c61c4c2dbecfead12630cb624caf5188b1165f0a356a7e6719)
(br 84
(k 6 10 0x13395c6406951a2cca30c34a8cfa26c8b3ec5fcce7e4cca38bc0409b2d9f562117354c428cfe22e560fe8b1ae0f494693f45d318ea5424c499bc45b3c43a7cbf99946b9)
(k 7 10 0xf753c53d5c4469f331494687b96e3a79266b92ba5692734d2a5351125488ab6928c9335c851c043dd861966651c6445946b99aa7c2929f23e956987f93f4945856d2443a2ca4a04a4a62101acc74f2953f9311164ac0427d2a56d2449ae54717))))
(br 86
(br 88
(k 7 12 0xfb29c3fc24539f61d51d446129f14e1fd2a1a62dccca3a4c5c464b64b917424164fa84d24fe45d46b3097998499f4c329ccb0fa53c7c32c5b7b94924e4f130b665becfe47c3ea4d46f905fcae923e47cc650a424fb0ff1325a9dc64b610e2da7d96c7)
(br 97
(k 6 11 0x2569f142a4b1c9fa56284cb94aa40f763967473fe9227cf7226659fd528d256a4a049e9ef111112053e3dcde1bd1132c2dc4c65becfef9)
(k 7 11 0x44953312e44295e49c2447caf40829e2e95a26fb54849aa449a35722aa9e93d4693d40cae131d2aa83a3e564bf95893a67070d33a8ba5fcae92045d7cd39988b3eca7424ff2b9ec441ee7f197333787f19733538a71ee29e4e24f494f6127f2be93cce5624d2f15e49c9c91a4f09196a7898a78c8c71133fcfc6394727111afa3293ccdf6f9)))
(k 7 12 0x30c5bc24618c38daa446d865988cc6cf74fcd412ab10b99aa7e132b061c65eef92522861223b31405522cc9ea029f9a8c327cb1958952c62e3ed3b14f1f0fa53d5ca17c9fc47572254bf98826d3ba6ac602117194042fc21d728d80a329f9a88ea7cb19593147e2e47c5c8b727e7f4acf49587d2e5164fc65f3331192e480a328fdad3e2632d47e2e2fc2cc9f8f8a189cf48f9424989f5cc65f2a3)))
(br 82
(br 128
(k 7 10 0x4d9174f1365fccc4ce3228d7211616d474f30c3dcbf4eccd53350fe29d5e8fc5c378954f88b539174cc578a951d3cee05b1aeaea905b22d3e1f5466d8c82774f7b9bc2da7d3645c4ea657f0318613599a4d03359f64d503254fb3d88992a7f46516c7)
(br 140
(k 7 10 0x45ca5aae2bc9351be44994ec70ba53c0c939a6818f940d1751c7c2bc8b9585b1166d13b3ea8e06cf1f208367a8cbf81858be66e3e413eb95187d13eb95fc0d3b330f90d6c70539ac8399c0e9614f2766703266f94d83698ea753c4dcce56f7)
(k 7 10 0x4a44fa067cc7c3fe562fd1f81b3c7b8c714e8f9271740e5252d031f7330fe519334dc7c13651c5e3f617cab4959034e92b2670367849cadee3dc3dc0cd316c418b64ad0335ccc81a2ea38fae44a44a52acf2671f7f93531c8fcac61c4dee24ca71fe5f94e2fd3b3317e51c7c5197e4ab3c388b62a5724cd4f4a95a2b4aba9e954dbde0731)))
(k 7 10 0x222d33e5030f94a93f40cf94eccc53a2e40c53be6671f12609b81a7e7cd966684bdc2066b28e662154e40c81899c65f2857bb0c25df210969a2e9f31cf9aa909266638db190feaa8971337d94e9f8cbe50a22e4cdf249cd363bec69a9d2ab1))))))
(br 126
(br 103
(br 87
(k 5 7 0x929f6494fb4ec844d51a4c892975f32f14e2369d92c146590111a49df33d459f695)
(br 75
(k 7 11 0xfb1117dccc3bc6c30e3a8887dcfd3b46c32d2a8b9aaa47d90a4aa228288b2153213f3b0ee596328b52c847d89d9171199842a64a518629517118dc346191b469432fc958ea220ee8ca2d4a82c0c107339d93349d0345996f9)
(k 7 11 0x11d126f932c92a3230cb65fc0c495871b04396c6f455f24741be2af94a832c044a8fa29885358cb1523a8952886a336504acfe3a40d279ac044d465466961273b97c551a8b0f66589f30c37ace364147c932528f94650d46d0e3e52b3b20acb45832c948e9f319061d654a23292d2e3a21df2297258296c4866a2563a1754714b92a1c957c92582a0c8dafe069d)))
(br 128
(br 82
(k 7 11 0x599862cc99a7cc32d8c35fc0c30e06a91664f86523c9f24d5227e068b11f9a8952ca8b1f699a7e42868c32fe069725e27e4e21a8f4bc7da6693a9e9f9d899cd5178f84d62f4b51c27cd74f81a8c5096b4951749835d2e06c7)
(k 7 12 0x4548a8ba5197f3508924c9d3da545492aab11254915116894e8a7c54894aadc5ba2e8188924d2a25e6b27e8aa2e8fa1c57a566a8d2062fe4a28c3795f2118ebf42849b1caf34d2a15e9525e8bb1c9384ea7cbf8189f8fcc4558ab11f40d3a9f3589f438af4a87d8fb3d956852064fa757f3f24e8b8898face6a99))
(br 83
(br 82
(k 5 8 0x8b0f645a9641c0c10d97ccd169712b7c8509272f45b4c44ea21ad164bda6c7)
(k 7 11 0x61a5c891173d2571512140d6f1d4148193e82a744792712e69cacde22d6e1bd3e34d56f91054b95e12eb33e4af1667c9064bc0d3a1f2d331c7f95e28c5195f1d14657be63eb342a643e65e44e3e167111164f89722caf59cd44451f9a90392be67a10f3544434e7a34d0e22e26f98a84595eb32628fc0c27e56c70af8f8af22cd38abe60a8d))
(br 78
(br 143
(k 7 10 0x1172668192b45e2a9fa7c45d3537a3427f254fc1424e563d96ef90d39d9f217e9334c7c93ea3998b327c699474f2fe4a8ba94528519b60617eaccd53f4f9032bc97106a32b290c15662573d2265192b5fd45f299)
(k 7 11 0x1171352633b7da7c4ad3e27cb361c1495a2e829173ec35b0e6a8d08b2cc9f9d8b31469f49a9427e76508b757926f924aaba764c60625d964851740d6e40d2f0be4b90d4948acf53f3546825e1b35098a0c97256bf8ec0d324d48cc850d13e86d5c9092f27e1b3b05fcc63a466b30352810f2b619264fd5c4fcec2f82de4a52c651e1ac9720c4952b8ea325b4fc0df333))
(br 73
(k 7 12 0x2bd129509f3ec442ce4a13e59cf66a0de8934caf4aa349f967050af598d3112af4aa6427d2e4ec4fd454628c8969a945441553f334b94606f2ad2a9957be431d2b8e8fb11644a571d4aa0a11eab28c2ad46af12e5195e41516ad1a62571757a55f209f4b98e6989ea7d166b1e4638fb5791695257054689f1f68b93ea324ac72561e52a2571763b4c9f91d4bcde44cad465fe24ea34fa2d4b15)
(k 7 9 0x11d4a8955b9174f9a44f9335bbe44cd2e6998e3ed5e8d0fb518459ac670a3639a4a88a3a4be50a34c8b3ee22a5146599f24f91123440c8da7d46a50ab4b8a527cab51be666146699ac27ef94d55e69aae2e4148512a296a28da8c5b92ad310a4f8a32ad2a59abd331f))))))
(br 130
(br 105
(br 99
(k 5 8 0x12114a29d1a56c9421c528af46a9c9395c54569074c9071272b58892cec2fd272b22d4af716301)
(k 7 11 0x51c58986f71214cc7c6191b8092b7b86f14649921559f63f0d09358849676f74554a48c9325692d1c24d3af73bbe481824e0e29c56a4e57218a92180852c344e93b52be44fd325693b52c85ee8b2022fc872bd324f4f784824e56b12566f22a8b07bcacbf3e8b184d5cb63dd1f1f2b71fe0c72547d6eb148897bdd1f22af95192b15b411ee8093a1227d27563252027ba3e23ea5aea664295))
(br 91
(k 7 10 0x1671b10d4993b434f92d86796c6f90a2c5991647e4214b9293d45b3d1f2dc0c8f891c051f33e1a24a65cf51533c65c7df24348fab427d969d90abc4c91561916236994048ec552a4053741d1f17e8fc349ba4e8fbe48fc0d3aa3)
(br 70
(br 99
(k 6 8 0x21a84cac53884cad27250f992c9c15e45cad4e14e84cad0749c544bd3f14a59d3cad92865a2c5293e6b29c939889322e0ef7)
(br 72
(k 7 13 0x8aa4c8aa0267cd41ed3a2bc8b679094948b4988b126972c89d08fa4e4f3d15f5d11f4552e7b9665646caf3de9214e9714e0b6391759eaf9aacc2cc5992e91a9e7a22c30c9f9e965ee27c8d89d2c493aeace3e47d2548c4ecd59f0314e4ea0240c2ccb6f70f659abc8bafc34458b5cf50919f3f4b8cf47e061664f96c8b2adee156f729c8f85d1be56cf2568aa3e53418c8bb489f22ee33d93a4d5ef9)
(k 7 10 0x1011ef154999e8b1ee67a0644d2b49c2440d0d67b0c868b313e8b9d8679fe8b65a741f32722b2b498f9435ee3e449c9449a6a8b67abc424c34f8cf4349510949a7c8a893274998f94e4accb67be52e1ee4996c7b99e498cf9aa7c65a7695a6b0d0938f9ee67824e57092dbe55f57)))
(br 147
(br 78
(k 7 11 0x24b350934fcac92be41f25d4fd5c619264f8f630c9f9a8b130c9f95867c953147c27cc32d90691cf6060af4ccf46193e378cf27d27257ca44a5aaa1bd86296830ee9596ca59be4a0a57b92b32d9f25a6c8449a56819151664fc7e6a4946f1671f29492b3cc30c3679ee8fa4a9f9092b08b499864ad3106e52c953ef713f1f04f3d91647d2b257252db3df271)
(k 7 9 0xf912b61c84909f2a322a80b1c4acf9578ab2c44f962af2d89f33cb148899519090b12da42af126a38ea5424c4bd1d6216cc70932dbe453987218a8909f2a32be3e13e8f88b27def210ab0de8b27dee146938abe4e2ad))
(k 6 9 0x3e4819f2ad0c3246ba8183de4a917c8cf1ee9915e819eeb322e429d1014f88aa8d26242af678cf4550122a80a8c80b1d4a1167b30c81be49f13f150a34c8f9598a0a9f574fc7d3b35)))))
(br 134
(br 82
(br 105
(k 7 11 0xb117e4592f5386b25c43b1cbf58a1425cbf58c444a92f4592f3791e5fa4c91a7e3e4b12fe6611a979627ccce764ac99c1c99c5d2f49c5422d2b49a064cc45cfe2224c8f2fc4791224d5a0fd7e7d1bc23e564486f56a2e76f7027a2ea325d2a25c469518e9bd531f)
(br 99
(k 6 10 0x6b2428b119499e44ccf214e499e51ab125e5f89354c041ec6b4288d2a52617e518d653a1492a4ea22669da5f191268d45c549d86d1268517e37986a925e95c64d611ac32d916f7)
(br 81
(k 6 10 0x46c9d08b2fe2a630c61e51b2766646c9d8f849a7cb322e2a4cd57455ef192a28d957808c322dee2325f9ac7ca24938aaa455e0213a9f29a132774eafe668a9570b69d46e3eb7)
(k 7 12 0x61a34832fc6196c1ac831865b8cbdc4cd1a4853340d6e8b09f6190305b1bd9f2111e27837c859f334583e666ab17e59933559f41ac8988b0c3799e9091e8b7baa49fa0630dee18645b3c538aca2d9e8fc6c4ad9e53c0c5591661bdcda23295a9eae23f1b186a6bdca9908bf135978ad0d653d452b7ba34446562760e5faa49799e27d514991b588c313e934e965223517b8a4cbcf745c666697))))
(br 74
(k 7 11 0x236a32bc9915e9315ecf1125899e26a1bc7d24cb7575783692e57ac58e8d11f3de3a88844682f77c8fb1bc8b67aa44047cc54cf45880a3f1d13af95188316c9e92144c0437c7c589f31508322e42cf57adc24c99a756e1acf716e8918e22aad224b6934695716e49c54f77c85595e424fb4b97447d5f2313a0f6bf17d0a57a4c8b9337dadd62d3)
(br 78
(br 154
(k 6 11 0x999f2970fb4959eaf34c389f26187127a99a5d3225c2e9862444592f334ccf51a699ac1325385b61c0c9723681a7e40ccb99a2d1a69a1c549a6bf186419a6a3)
(br 91
(k 7 11 0x8b08b8eb3c2fd321dd6224634e7f3347c45b3e3b652661666f2fd3217ecf146b38e88b97ccf2cd6228c45ccdf28528244c3ba8c40c7799afe3a24683a7cb3123228af4697e41d3f6993f2d9dd6247c8fccdf32520e166859ea2624cb358857c8d1f4cdf315)
(k 7 11 0x8fa46a33dceb1d2c47b84f916939990a1ef2b4bd338abe411649b3cea25caf3dc30c937bccdf2a91032bc8ba38af918cf4983dd26cf30c45ccd0a3dc819697b9b4818935786f24dee91206459863dd961eecf49cce4a25ca3a4649d048f90a5785346526f98aa341968725c42893929dd62d3)))
(br 138
(k 6 11 0x18e57a9c458d335a4c6192628cc725697a2caf25e95bdc8fa4e325b84b95e93126f746be44f88524d2e638c74696e25da6b1)
(k 7 10 0x55a8c3e5568514640d3f3e55e4451d69a4c49a3e27a8d4288b28cc72228fb4caf3aa9c468c35488b24da644437956f92350a14ec71474458f510757caa41573f88b4e4af708f0799288f42d458e0fb1e4c61b48498d2e3dd8e858c96e23448927250f70bf8896f3309722c7cee63a15a6b1)))))
(br 138
(br 82
(br 99
(k 7 14 0x1c47bd343e5121624744b5190ed322e6617e56d948091a7cd3c22cfa56a24d622cd35392b1173b7ba142c4f76187ba1da65751d29d16a112e4d48cbe6a227d16465ee4ad0724af96984acd4f91634d469132fd2b8ea4c234d3458ad9d87ba2e0e25c46a2cd32fe564fc46a2c9da7e2248799b4df711)
(br 81
(k 6 11 0x3e8fb8e889619114752a5987dced3e4cca5cbc56ced1145c8434e3e88c5c15b254651f9995d9dbe44291f1f69888bd463f1d4488b12a4593e7d4989f34d3b35)
(br 105
(k 6 9 0x1111ee29d421ed1d2b52620eff88c849aa3a9295a950bf224f79d8978f88d2571d498f72fe22a913ba797e4bd3b8c86f23cbf7d8f7484b6a3425c939da231d27656f9)
(k 7 11 0x13e4849296d66f71562ccab0932ae432508342b0deea9266908b71b5353e5219d84f99f3348490a669308d3590e2751d3dccf9094999a1427e431154a2c8c8a733e4e2b5ee235112b52a4754d445211f617efb38cd53e242cf47c7da4c67927115491d274ad186127217dcfc95a32f715a9589d116ad8cccdf297))))
(br 86
(br 124
(k 7 10 0x2bccb23e7b946ab1ee65b0c57adc8f89528e4e99831afc65a68a98ea4c22d5e31d965586f32d86117192bc8ca747b946a9499d43189f13e4798cb627d2628c7da5c65b1e325bac427d167b8cb29cb13dc4cd133dd3e934b87b92a932455e32c65ac58e8d)
(k 7 10 0x4ad5265b0c32c8b54a7c4f92a1f7279091f698a354a4c90adc2a42be428b5b8c728cb710e28c5b45926a94fc442bd3e22d2a16c8bd051154898bdc61917135051163a344b89769890a8c49a5d3e4fcf734c2d91a25da71132d8eb1))
(br 124
(k 7 11 0x28cb719e17f356196e51a844aeae51d3f90946af0bfa783793d49c9cb789857a3447aa4d3958a31f6af8cd342bc6b126bf95851a4e2627c6b3dca313e49afe3e11e89a7e327119e61933469a647d6e186b322e328508f266cf2fe8e2dcbf9f81ae9b2717f470a66997f3f498cf27c2fdee51a4e7628cbf8f8b724e97a4c4996e9128e25ea3c64d34996f2128d5f25)
(k 7 10 0x9332c9517e6189322d9ea91213dcbf2267b97e5b28ce29f12b549213dca344d3e0cb4ee02898897dc856e6926230d33a082bcf748d05662cc49a7e561b48fd062e32c9ea7c6191612ecb4fa1e6a8d16e21c9345c3dc85a629b2114d49c9c24e42b74f89712e8d2dd66b1))))
(br 142
(br 82
(br 123
(k 7 10 0x12514f012627ca564ad033e53a1865b06d3e6a26b2a28b63a344584eccca3296459b60612645a074b4ad8e267510b613f338198f4b7cc64909f24458e27e9dc949dcc44b91e45cae06d32568092b126c7928ab31ca34cc4e8c72a2a335c94fa4c49bc4503619112068f21442c84aea8d16a9)
(br 128
(k 6 10 0x5bc0c484c32fc5b81aa44d6669092181a2c276669f88b2a6424ce06971574ecb713f27908b31675122c9d9a89f2fd1f1534f81a8c54a429388b9f824ccf354feae52e06c7)
(k 7 11 0x484f906b485fec755d1140c95a3240cf9518fb23293256c3638518fb4b926c7222f969ac47faae9d851a254f2fc4785b4f97f1909fa597f250935fcae069d09722dfe22c7d93395a5e2208b4ae665b17e6d2572117e1173395a3297121458bf1174b61aa606cf13a40c4fcf940cd695957334b9036991145cf940d471f)))
(k 7 12 0x12112e51be44b93b031f23e44e9b52181a9c34d2622e060de46aa4c740c45be50a4644292a9706d88a0642996c712e10a974ab4d6255d3b32caba76f91864993e548792fc5b5bc0d3b330a99f899a5caf28df21272b162cb81c7c5488b3684f926a97c8ab1f20def9619d440da6b11f28d428a927a98b4d2a09f24d533f2462a445b4e7f030c354845a65a646b1c53c275274b8c8c74689322cc354be64af7))
(k 7 12 0xd39fc450315ef913b40c4f96f1f7ca748193252863c8ca58889d22ca331d032bdf2a70992062958e8d30c5198e22d529f8892731ca90af8c91b3d0b6215462358e22cc3549d46186f2fc536325b49a75f2f70f740d271265b4f8658f92dc0d6e3e449a067cc65464851712653c0da62947dd1c3290a52a467c903214cb999ef1911e53a343b90a53b4d8eb1)))))))))))
(br 103
(br 129
(br 98
(br 101
(br 124
(k 7 10 0x13549412e51c7e6a929f451a322c4a38f91f828a392a344c6428c9059583dd532b92d3442453cb719999314a61e57caf8b64bc4453c3e561f44ba9c578491752e519144b82ec247d5196e3e2e425c8b54860d2b45aa6625c976433d053cc61e12a485193caa4a39989f25ca312a1d4814ba9e3efd)
(br 130
(br 122
(k 6 9 0x2466193ea314e8d0b784986234690799ca054e9d182b109ccf64610244a5ca723e564e64e20652b5)
(k 7 10 0x4e9a50912ab921227c955cd3c4f891ae53a7711214e8d30e1e28cb50b53ba764731048d6b473b891a4e691e45aae67b0d15e2350913b3d5393e4b53117284cf52e2e4a7424ca0fda48c13f652b513f0944c7c5553e2354e1169f07b22cdaa76088d30c3f8b69f157484f6a74e82c52a4698c87a2d5e12e53f127b15e1bd1629cb62e4a731a345387f16d1eb113a4bb0d6b2b))
(br 136
(k 7 12 0x12a752042561a4cc957e9099e9a425ca7286427b84ba9c9ead52a7b1162052e22c5d10d4f52ef75490d4f546c313320f4724b4f5184cd2b549764257c9ad1c84d3e7a9f0959f436a444f91e48c969a08348a42af0911f53e47aa4a78918ca4aa3968549947515e5188923d525d122244a343d5241847aa4b67d14e609466d10947895368a323cfab59e8951525aa3e1ab1)
(br 148
(k 7 10 0x5a9f44952a41cf590a74539523d64241d2afd0975a8af1f6a929dfa52cb522ca74e93541c5a89d53c7ea6275873d07dabc9ea9cf20a5cf61eaf0891a67ab54a8a3d2c5924e87a0f3520e9551a344794e6093d0b52af259ea5a49e9a8f5485aa344f61e4942ecf56a90a544867a4f64a49e9a915787d24496a2546b1)
(k 7 12 0x18c8f0af4a8594648951a34518848fa60a7c48a9c4967a57e6a2d68eaf1127aab24b69e4d612a331848a9c48abc29e7a7aa8cf22ae5a884c352d495525b2123e90d4f43ecb486d343ec9552a347ac45394629d0221292cf4425472d21254946464f547cd562ff)))))
(br 81
(br 141
(br 88
(k 6 9 0x46c948090792d341d8d653c8421aa74052535c8c52a1244a0253436cf50d53a5c424d6478fa44891a229ac6491c354e4b602297351534f14f91c664a5b)
(k 7 12 0x1649e87183c25191172d8e24aa24a594bac9fe15268c96464951715244b0e6aa52a622f4b458bf92977495a24d54b6188ca0e8b30c44a0e8ccd483c942d4c32fa4a0d66d5392b3d20e8fa4a47e7ad146ca48488927cd12d8619a2a55645667a9c9a61a1a484a52d192c14a79864f53553853d5c4e4e21ed2a53d3e1b11))
(br 157
(k 7 13 0x1121b48b8cb048b868c669a4664a03e9b48b60c644f916890fa2fe4aa99aa941ea8c8ca83cd5166888b135839eab506b83c942cb451b2924a458831498ca0e2964a6b4fc444f50d536327a83392e1f4a54fc64f5418869eab58095d1824f87d549ae4ab10d10b13e9a2838c91734662344116a9234d2465072fcfa6b09d5fcc64af9)
(br 165
(k 7 12 0x41e5a9cd64ff10620f2d1a32535c8c41883cb53d494d624a6b8b9feb10609ae461ae2e1161f48b60c64890fa45e0e92aa54a3d51941c1ae9e83c95633506b3e8894647ebd51625a6968925618a6c64d123f3d3d44c5a3254688ca7a929b5632914f43d177a89ea6294b04449a2fd8f88fc264b0508b879218387ea0e3210709345051a2fd8f841ada98c7e4af9)
(k 7 11 0x951ea4ac148ca4b110a78ca4af9096a7ad12c652106c1182fd4947127a7ea4a68a75f222460bd44b8b6d182c7c7c94788886a4b052321a2832fe4af921a20ca1afe4b1193931404424f9989054487c965094d6324d5057aa0c4f911414d250df2bf8b927252889f3331f282d0e1e8b))))
(br 97
(k 7 12 0x2fc5f89d2860a58ad44a57e2fd0d2532b829012050d21a40ad56217e8112e53ac50b1b1212c438afe5627ef72fc9327aa704096c5898e36977d8bf2c4414b195a5d1e1091f6925385d257055c84b67efb2432b58a5cf7110fb5487da153e47837a1ea9222b509d949338889d7cafd170708fa588dcc5197f89d2a435ad45f88b1c48fa5a9652242fb09722d52bf8884c435c9696a97c887cc60afd)
(br 69
(br 124
(k 7 10 0x1439ea0b0f27a66c6429d9a4cc87cad219ec444e88ca429d9eadc234cd57890db552335720b790a5487ae67b071525b8a91b45bb4a6613d50c1cb79089d0fe90aa57f252762de1e2e4a78c8a906b5496c5396e83152bf9285499424a90db5526f2fe0efd)
(br 136
(k 7 11 0x50d3d539d453952810b9225f6a5066a9d062d97e2fe3613d32aa4a77d8958a16697ec12144959a7e9c45f91b66adeee690b629c16b3f66a85f60a1ac8fa84ad4b94b9ec53905334bf608e23352b1eefb3d8829ee304a72e59a5b0cd8ca0c246d699a7695afd1e13390bec9dafe0e9f)
(br 130
(k 6 10 0x57e569f0b53d85c96cbf102b54fc6c348bf9497298bf416e4a14a5b8d886c9ca1c951721a51e571b5a9fa4ac4e531348b946d0e1ec1236a192921f314349e9a3250b686c6d1ab7)
(k 7 11 0x4843f632cd182839ea54c9f7ed643351b17f0740883b351b3517e2a5fa2fccd60853b0453adcae3f45494e2dea73d05bc953abf11e5bb34d20fb83c84cd3d86912aa923c41dfa9c8cdb2b043c8cd20f21a988ca0e92b34d2b7528af19a5796ac112d4f52a29c952128324a5966add1b29))))
(br 73
(br 125
(k 6 9 0x4d45784aabd6e4cd0f608a5a94838a73396e691edfb290b719d9a2fd074f8954849fb34f7110a94290f6096e8384ec1e6a2fd1715e4ec1e4af9)
(k 7 12 0x45c94a0a2a5f2fd07f9f31945d1eabb043460a274d17cadc7e853a3e4a8b8af839ac6091941cfa4a51117ef992847a0e9f15e83a4af98b88396e60ca457be5a33b037cf55e4150784882abda21fa8cbe5113343f63f0525247e0b4b539ec4e9522bc5495ef98393511b2911a425254fc144266a4260a92be58220a6685d1c57f0929e232b))
(k 6 8 0x48cf90b543e7b290a72bca594bf44f53e25ac158858abc97a18a5338af21a669fa27b295acfcf7111f24f6521f2791229509196ac62e1fe8eb7))))))
(br 102
(br 93
(br 126
(k 7 9 0x45c810e28d032a3572448654aabc44a361f440a247ca5582a3232464e229e694a880ca49aa628ca028d2031d44a947ca1a7aa621fe8b4185fc7529928888899aad5724a51d1ea8d0678fa0e7aa0ca991d3e6ae7fafd2a99)
(br 91
(k 7 10 0x1229d071929257aa645a922204915889499494c1c5ac654a4647fbd532830a1c14a52d6923e51d3891714a5aca51d808a31f645a949941a2427ac10d32520e55dea999490d4953d8887d9e4892868fa663a133311333d11d41e629ebedf295)
(br 70
(br 96
(k 6 9 0x80a945cc14508990aaa11f50613a52c64e222e3e9dc6d22d733523228cfa14a4a66a771326d5091d4d4e24144ecd5732524a24b293e51d8f92343c879dc949f3072266a95)
(k 7 10 0xdf292521b97335274b10b17a8a8bd6522c5358c91f4ce12a32322544acd5ea9908e91922e6ab92332516a954c84aa4a809258cc8d471b12d1032558838a4a80d362e20241bd44ca5448ea2afc96527c84c9f43e9124ed2350a0c495027c9124ca5422d32b929eab9094ceca8b9197c9c66b07))
(br 140
(k 6 11 0x4a45ac4410e419169ab054a1b49aa53254cd4c3a94a2e62228c8f274a516a1c4da9992c748889d6088920d4610f254c89a96cb547ac44c89d244892666af9)
(br 154
(k 7 10 0x2c484a8c4757e22dea9921a17e994a87b26542265731113221e40a84f6143252e491a0d627cc1c20f115087d2847ca544aa25462949514aa16098c2d5028497241d3214ac1266a63d4424ee264a183c44f604ec957e990bf4cae48da263a1724ac1df271)
(k 6 9 0x4096284a8c45d7e99132495622c62e24725949f30727a2e49986840a84a517e991424cac64b111f228c94a3a99928b296a82ae42c9632588925444f9052a56621d4b55ca0217e9992c74e343))))))
(br 89
(br 126
(k 7 9 0x2233f2227cc9c3d894c65174689ec9df28b0b99a88d21e7b94844cc60a23280a2422d1ab98e88ba55f34b0895286f46891252892229f0de4f4b68db58a796c4a9bcf71b094d949f409014644f9018ea254a45c8cc742ca91928895aca51a255f33b)
(br 91
(k 7 10 0xb63dca446c7b94a44464ca2529d2cac4b907aa4a5b9d858912a38dc5c214b91c452cb7254ec2423b3d4a64a52cf61bd2313a4692a4a505449ee36a711d4a49da9725112a323a94c853a0d31d44483be52a29a8ea254a4a4f94151113f52e5244441cb329b2c95228b)
(br 81
(k 7 10 0x21c929f29122492ac44950249562424b53d8f949511459fc49511113053e4f6414224f7353e5022d54a7125226b19294464f5a5a772992871048d4f358c93d27b35848a5256524126280894c94ca4051224b2928f358c96e368d)
(k 7 9 0x1231598e9c450a02414ff2962dcd5235ca34929252d45cc26562545aae50d0cb25464f65450d4942a3255092a7b38c447c9173e51a2844aad49dc9484be4284953fc44f645c5291b35165348953d94b1111684be4e307))))
(br 81
(br 141
(k 7 14 0x23a8293d88d3c224b57e905475353047ea324666ab53885f1c501103252548ea0a9a94a94abcb1112b546845a2494a556f4b1622233d4d61294929424ca11ac12d49aa4ab18c9354144091ab52c5125b14f1d8b516a58c642cb07225195a9c426271406124664a4a44ccf501202890e3195a82dc05628d35c8c294992229f7e88911d45a556e1334d23292cd50520a88d9480c74e2bf)
(br 69
(k 7 12 0x2d44964e9d96e53d334ed825b2327f90521a8cc44f99384f1fa83a3a889197fad43893546b0488a3a3d5197fade76830f9839072428ca3a94a2e45cfefd5a91d20e2963292a343e6328ea2e45ccefd60907494b529c83a0d6f4b26a82a5222282c9c94886a062333349114f84ac9df23e51d0f92f8d63d501494ff17a584fcd434ca5110b798c744abe676bf)
(br 157
(k 7 11 0x13217f5d608fd4f50712558982f50e27cafd023e47b4a8ec238b58791d3e57f4313a254653d5822c494a064a2bc7cb044666a7aa4ab13e8b7305321947b5aa0c1ea7125b254c90725b255896a224830ca9557846a642651946c95826b)
(k 7 10 0x2e6c116c2060a7c91988a0d0f0b116e9d2bcc18784696e4d49f8cb04304469630936894a3441add032512527c8d26a9493e891ea92a0582fd2d8b12d5173e45aa2f3516a2655e23491c653558c943889942494c951ac106760bf4d74b))))
(br 69
(br 91
(br 125
(k 5 9 0x4cae49504f99a9c99852c34b5a3c444ce0ef916a0fd2d63280a631d3e51317)
(k 7 13 0x27f6b11994a3a83d2c2fc9594a228ecec9f91d9d9292528ec96978b1f28b8a72565245e9645d1141493a7efd2d637730ff24a4a9eb2924a7ac148cbe41964b1d10547512b5a587ca44b523a7ca922960289099948b58e9f2953791d4947ca44909255a9252e522495fe995fd0c4945b132f594a0a7c8948a78ecfd073fe96107529253d4d246ca5114767683))
(br 90
(k 7 10 0x11b3491aa741c8e8b9888539c444bf48d8d91183a140fba39fea77e85396c53bee227b2223d844a963a284812e53e8f26a4a64a475294452a4457228488ae4834f91d4a4389654f447a7f1da1c4494c1c389114a6331b13d888959491b7fbf57e99)
(k 7 12 0xe2a726a5296c4788f8ca0e3ec3a9f27153ccc4a8f912934a2432a32a553bf43fd3224b2914392c45053490524b114f86912a1fe4a998eafc3051b41cfd468468933fd332546c4693e4cbf63a09f9ac1c4fbf5f246cc113efd8284cbdc4987dbf4f6434eaa711e3d93249d35464ea9f88ae4a19354663650e0e0f71114238933073f87b11da1883ca44c9f33d4a9bc94a228ea0e8313d8893b8ebedfaaf)))
(br 73
(k 7 11 0x4a4286571d3fa644a943113f412b3b3edfaaf13210a6912a998ea0a12a4fcec4a93f2b3ee220f69f3edfab90a7368a719dfa294a72048fa2e53a7cb615e6b1024f96e764ec5c8af9294f433d899424af26636d2cbf11a7cc3c1c54a5c86d27d4e5b958294a1a9cda3f52b1d4448cbe5f6c1212829f21025ba59172667613d4ac745c93d4ac444abe5f6b7)
(k 5 8 0x11d3e49e93f26b478cc443e60e20495889faaf1f25793b50d3d277113e61e2228e9fe8eb7))))))
(br 90
(br 142
(br 101
(br 84
(k 7 11 0x4a66211e6f9ed5d2721a25247dfcfb9ea574726223c5d91eb152c5d9be7b4f29e58a6628e961ac428ba5b2cca7a6693d367b0924e43d462572924e1bd673d4a880a664212ba39fe7f43e968b28ea585d9bd31a7a4e23e661174b25e56f7)
(br 74
(k 6 9 0x48e4f3d1625c8f5949f48687798a7a13b3549e562dcfd7a9471fb4f7dd64448b92e88927427512b7348892e51a27494bd5625552530e8d87f1ec6f2acf45797647bd45ba5647cc53343)
(k 7 13 0x3da245193a129a1a4e8c9ecb7509744492e51ca1bfd3a287215096e690fa38a325089d5c8f70e221f4331a8d127517253898a2428f0d4eae60a1735929a977b88951a3449e024042027a9c4bb4315e45c9c50dea27ade420e641acc7fa2d4624e4ae3359405ee990a11464854e89318893dc9d5d88d23c8d95eb7274eeb1)))
(br 81
(br 141
(k 6 10 0xb9a86892522a5127116e3a935286ff2dd1268a9c13d2fbfcf74c8a93dcd29524eab8a9a785fa3c34a795749d4f50e7a6895353d435fc94548751c57e16ca56893b52d4750cbf01)
(br 93
(k 4 5 0x4a9ec8c8d17ea0c1533b92bdc3467309)
(br 157
(k 7 12 0xea2947538a3c7a943988d19295e7b9fc94a728c8997e889135a3c6452b455e06d7aadc71609297ba0c3f4a3c65067b88c8da68a0d825b0478b61c47527a0c348994496d1c97e321fa5f16e022942f91a274ba7114a4f56e690ca7598a2c8ca8e46480bf69e1ea8c97480a3347a1869286b7689ec4c8fda3880d2d4a888893442c966389a319579250bf92aa5ee344f511252da28d27251e32949c5826b)
(k 7 11 0xd19c8d17e8d1928f54644aa24d13d8465a3391a28fc961226a2c92b2516ed15780b68f8c97e712027a87b2466b8c9b49514a23c831ad1a2dcf6d16093114e576631907d8cce43f9528b92987c944a64a4cd478ca6280bf42ed0d174b))))
(br 91
(k 7 9 0x1091624aabc106a12260a21a54a3c44c0436a0d621fc7b0e22644a64ab17acfc0d3433da752abb0a1a02994194e34489828349c41c64a80aa41c64a4fe027fa657e1528d0e227b3f27b47329fe99054c84f59e87a9f743449394e9a52a8b)
(br 141
(k 7 12 0xe2a14044293227f3514f279e9ac689722e4a13464a51e1b052022266a23d52f70ba3491a4ca549a9527e8712e442aa4ea20292cfc9a9949fcacff4cafc414b12fc763dc4d62f4b2c29ed1c7ed3df6494a3ae656c30752346f2c43dce3352a51e2fd251ee54d3f5fa2c38a5422d7e4ad0c3892aa94c8fb25d05125a1afc4ca55fabb2628085ca3429e5b5ca950a12b730b9225fb4b3d86b3dc952fd32b3)
(br 71
(k 7 10 0x952c4f71013f44c93e4d4db25359111324ec965651d4b7db0c3a8753894314e4e9d42766a7fa6452deea59284c8eabf3dc9588899afd050fe26292ca44c94b019fd2dfa8b11a235721a2369d54226a9d2556217f3513f5f9234d5ee6d2553254836a64b113258a54a9888752644aa75fabb)
(k 7 13 0x12b13b7e93b4ad32b31319092a12a831fd32bb1f6274a72a48d4589092a9d5d8b30ea225017ea2d0a256b31ea809314f4f527a95ae49e4f444a532b3fd2a4c4f52e49aa232524b2b3fd7e8b1064045c93c348ca95a542e525258debf45aed32094cae0a2657e8b60d0c5d859a54b13de6a7f81c6864aa2cc36093b4ad271ee1768329d63190af5c96227f3d4ad0e223ed4309d5c91268c145da55fa7b))))))
(br 130
(br 126
(k 7 10 0x4a434a245266ab9344948d22926968832cd3490913d8a332cd32944846b2c7b5ccf4618953485912a389a4ee12a695f8468d33d27a1969d7f94a7714a4fafd7229ca32e5a325129878449ecabaa6bb09d44b2e3f31)
(br 91
(k 6 9 0x4344ecc4688b246d2744cf44f61214692948cbacc7c4c5124c5a24f4894a49d7ad0c8692a12965a05ea42529688bb262cb44a34225099e8bf2564a2da898689292548529a1aeca1b2deab1)
(br 70
(k 7 9 0x13abb21a959255d8d10a1a2e7ab942c6c9ca864251b4490910992c6da2a321a4a884a8da2262a34492b13f3d2ca9ea2d72c10699ea620ee959292b0d33d8692b48d274a5ea23f3d13991bd48fa1e2064ea1cc51225c4d6624ac9a9de4a4ae1a9d0be458ee22d2e23e5d4acf572cb)
(br 147
(k 7 10 0x1466930c988c19e91186892dadea7b186305113dcac29c61ae67a5642c512a70c39eae61a2fe4b1b089254819892b929ea4c440962f5a69473d61a1127b2045c94244b0c4485391e7d408694aac67acb)
(br 154
(k 7 12 0x5c9127b16224a9d61a3c44a8c2e4893d9861094e8fb2543562cb0c38d89712a509724f50d44c44f627cc347861cf444c358211f46e1a895185087d449ec50b0c44a1a84929225093eac5966311b32e1a0fb292125ca7486892c253a7721a893d8869d48da569d4f92543495ca58671)
(k 6 8 0x494d258a8c2845ae4a9d34925252f558b2c5c9114c512689ea7b028d3a8b2627ab2cd22744e9dc8924ad114665bd4f671))))))
(br 136
(br 134
(k 7 10 0x4fd2b4cc2e6421d6b29e927465ee7b2b252a6a484bf28ca48e241972f73a81ecfb1914ea926ab99ea7c4c881294994d4c21a4cb10a9aae67a14aa9173274d512c303ed244ad64acb2e4e28c7b23c9da0c51a9ccb8c8a7254a51964ad656e16e47aeca305b47b2d52b1)
(k 7 13 0x6946458d0c5b8f738a32a51eeb92327d1437b8a3122a1bdcbf2ca4f986a91525fc24e2147094a54248450ac4286a538bdcda13e61afc409864f8c332d52f7212a190993a3228ccb54ac4fb4d0a91a52a264691ed72424b92a5194f89f95e91103092122eca38c8cb28d527d588fb2aeb1c3d1961cf4485729e83e8cb29266a325214faea2e66bf4f632fd))
(br 148
(br 126
(br 70
(k 6 10 0xaa591527d12e893d43e8e2839ea2cc2eccb4e96654cf5128707d2c87b8388fa373d4491f52deaa32629e93d4c4459bd1f3b9670f73d8391747dea95)
(br 97
(k 5 9 0x1467d04891e4bc6d7e519c48c9310cb3d8089aafd4b92a6423cd63d5074394681)
(br 61
(k 6 7 0x3d4539ac929669e91f5cd075da54af8b6a308728e4a2e73d116871eaa3809254c53d0aa45bd52a99)
(k 7 12 0x202910cb4e94e52d46f51015485daa4e228d12a508b809434fd1f7a8809ea8b2ed22991165d81967a4a9ea4565845518988bf489ea8b17e4a9eabb11b47e627aa8d3252c90a2c5faec464f522a8d4b531212324492a255255fc6c4a94d4f57f070bf29dea4492ab74588910699054d0d7e7107fa2d3222c835ba557614e6b07d4e92e870b7a9a559624a4cd3b50ca3ddcafd4d025928e46ea71f52d4669))))
(br 122
(br 91
(k 7 9 0x116a5a8c45afc4ed4b5184d1b5321465d0ba36a66a73d0cb4c84ab2d022eca1a4a8b32cd23da744aa4a6584a9032513a4c8fb32d0232c3faed2a5d9e865a069ab10da68859205622ec8b4a8bb4ec2dd2d468d)
(k 7 11 0xb3464368379fe8d4a87b40d0c2648130cb18c8bb46a3c8f91950e4aa307b2c4ba0a3348f69d534e2102244de8b095b59ee4e176b10579bc57a04f649c4595e954ccf4458f6f70b19da8d1b0713d2e881162408ba9d8c884a042067aa6ac64e49ca1a4a4ceda3dc8ba6c651acb))
(br 70
(k 7 10 0xb67d164710f748c643dc999f69a15e8332c65a8ea627a7bacc2f93a0bf6d8da12a3ab81f69af70fb3d48c1c548b32c8a50f765aa4fa1feafbdce222cbb1165da1c714a9dc5b8a9255765991b2944ed5350cb33142546d1)
(br 88
(k 6 9 0xaa951525ba44106b74a8a3106a12d8a1a6974608bb4c96e519b49ea565f8fe23ca38c94d29a5b14d47b2ca3549f43b8cb478a11f48e0ee83b2ca33f88f1461a4f6a12556e9d)
(br 82
(k 5 8 0x232839a2f716626576bf14b549a2a317615299598b320d7e2a4d1519a45f946c3)
(k 7 12 0x8f22ccaa928c6d05d966f728cbf38a745b99651d4ca693a6085093b1908b7baa5961c47f0caa951850cf49528c13a7119516bf5b9a44f52a4f54b519074645993aa6d0dee7b17e548872fd3a51b0c15458e6ac308b1ad5230e6a2cd6354cba9116f099e8654f4a32321c68611665123599a4c354bdc3fd2b1955236afe9a24452d5d5341de9b437b8691092466ac35f9c53a99))))))
(br 154
(br 127
(k 6 10 0x8f28c4794665a0420cbf519969927a3dd3d4c9ec32d4654d2b5fb0c4644cae67a4243ec65ee8d11b5188328c54a3d7617647954912ae50c2454a127d65ac41ed7247e621325cc84265733d2fe4afd)
(br 139
(k 6 8 0x28eba57697011722fc32a8e02fd12546416e9701225468d20e4057e2ed1b2034b51b0c11e51d7602b1)
(k 7 11 0x30499838c38d9973d176063409335365a36a31462a509839598d887d6480c2596b1196234992a6ca32e024045b49d2028d83a9f4b518912a44789d2bd96b90519f63223ccb28d52811222ecc35ca667a204992a42656651a7c5d91b41d6655d468d296548fac37b861a3ca30aa84b2c479461768f28e323de127d1079c8cb28c659465b8c851aeccb52e13010a7aae0fa43196c68f5d86b5196365aa56325)))
(br 127
(k 6 10 0x1073b8cc948d8204a95197f31112388834cc86321124ccc4595165197e32def197a8bf11ef728c7bc6422d7e50d197b919424c39ea664b4d)
(k 7 12 0x13943428e32484a3869190bb28deea99285da8c99a7acb09ed6596f50a34f459bdd53254cd342ee0e27ab79084ed6e65d36324fccb1462a47d4787d977071767dadd062dca3538b1a4f3d1533365d361a23c950832ed2a4f602b713d80c644a88f28ccb9eaa45b93f11e519f63206547aec849eea311ecb54d364ab10b10b7495634d7a8f51214ec6490c048cd35fb17)))))))
(br 104
(br 130
(k 7 11 0x1762ccc342c6c474bf30d4a52ca3a7aa1c6cc324abb46a8c28ca58e896895a4e3a95252a59395743c24e525ca949294d52e6252d1f4267a1f32547e86a346b044f52d2b252d1b94c7428cbb8f8bb92be52a28ca1a4a5c9128b5283d91627a5b8da8c47d2550d42bb46adc8fa36578b9468c1116af23e98a7aa3262174898faed2afd)
(br 126
(k 7 11 0x30c80a14f52327abfc405320419674b5b9eaa346853b0cb3053a65eb211ea3d5254ca8c7d85dd65ea2ed1b9284c953253aafd3a2644ca8cacaa424d46bf2e4af15e52d46459f6b705f90699218972fc3a89eab8f7598faed2b1d0bb9e9462ecbf47420d4b51849d2c4c686bb5fc953a0b3a5c7c27547254289d2bca5a76a324a8ea2c8ba3a2fe4a43cac93d4b6ea97126bf8faed2af9)
(br 122
(k 7 11 0xbb4696f23147170c3468a35b861cb54314b51d362e7fa9450d322ccbf2bc2542647148bdd1abb83838a7438a4e9917e61a944ed6624707424a1c7d768d5191f4b42972d51a944b50951a356f290bb4c8a1a645991f5da34a5a954649d821161074b51a945791652c98ced461a4a182aa0eae995da556f1d)
(k 7 10 0x9596d3a8dafc2cc9d5f85fb0cb38da645f89557916b717ec1112304b74a9061c46096e838c95729f1b50e022527f20e4a24a6b8fa8c2365bc845ba4a8da8d4a1d451c942bc9ca368b5b91b3057e51a963b0d))))
(br 96
(br 126
(br 74
(k 7 13 0x8f85da028d8bcd44c53241cfb1167dcc5015287dcf444a64f641c4ca667dcc4839130120f251f643cf51b29065a1ea79892992c147dc44404fb448fb2ed7e203591125fca4e21d53a14b592d24c501aca65eb1d13327b4f5d86514f3d65845c9c8bcb52983828e967327c408af37b2e4af9)
(br 82
(k 6 10 0x11944413e7a96d2624d861f50122e8ebd4405318eae5174b1521c480996964951f4d48e9ea80a4b4b3e8a5a2d06a31355cc141f69627d267d83ba4c50ea68706f36a0d76bf)
(k 7 11 0x994740cb259481f465a5c95f23e4948f52263a7c96c9aa52132f58e9257ca0d4626aff4a47a8bb1171b928b724df71d24af95f853cc422cc398ae47c832a2c499a4f95cc960a9d1018e84fbe4549f2871198e8659f5f2a3928b91127c9733d20e41cfa4953113254c04ca1f512a39a92504f5169d92ae60a8d)))
(br 122
(br 91
(k 6 9 0x4588ba0d46a50955d946b111f8490958c14106a33692a12aa39d8929326d132955d85b28c92c3d161b4589394ac3df71d)
(k 7 12 0x24b050bb529461646d256b31d084a760a20aa728d025282554658964409628907d58c24c735029cc6b165a2e14e369eca321e51a2c4590f1b54e84b2e0a4aca322c9c932cb8ec9c4e86d146470f65d94661cd47b97e51a7532146990995f89951a763a28c26abb28e4a2ed0665a7562047a871d3684796d3e9323a20c8736aec7bb0c4f8c340a8c474de59422cda51c066a16cc32eca35898d4b19))
(br 130
(k 7 10 0x1290db2b4c40c3389b6532526ab91730d1961464527a494da2e61b353187b0f992aec3e64a86a2d6e0a3988f992c750d38a54619961ec53b2e1e30c929b44951661c3c20495988a1afe4a86a8ce21ec55d4392aec92a2c44a8d6e9d2128f8c30f95cc267a224b914681256622e443d72c38681c487a84ef290a350c242ed4251be426ac3ab93d87ae64a8d)
(br 134
(k 7 10 0x1326598627432a3547351092a51e419353e87d4aac410e61aa519588b14d546a5125197357b8abaec932dd7e17f255193946420e32a31068c88f9591b3bbdc5c88f146a93eafd4a112a31529c9c49d4ac74999465b8b12dca9438a31765192b3ecbb99afc20d358c95154bdc8c8a75b88728cc354ac54b11)
(k 7 10 0x495011eeb92542ec8b28e4a1875780aa45c8b9256620da2dbde4a176419c42a64a2a636ab96e027705d9c52a25455d26f792895126f75ccac50d260b9a19c4a95d946bf266518f730cabaeca322e6a08b3a8f2b911e711162965b519f55229c5f892cacfb7ba4c41aec8b061388a93ea8cdb19)))))
(br 126
(br 130
(k 6 9 0x13a5ad16a730c27e651fe77286bf4e8af2369d9ec942ee2e196af2ec1ec9f32e4a1edf29d3e84687b4eacd4f1f)
(br 124
(k 7 10 0x32e3f3d0d72511f41e4222c83b0d7e48424d0643d2c2dcc324e96127435dafe4a9d0b332e3e24c5393a831164e96c979090f0d66596c9743a1499a3a4ce1e2672125b178388b9554caeccb8f86b08b4ed2c9e85d4ea0c5dafe4a95)
(k 7 12 0x20e425fa745faec5291a2ec45afc4b9ec5fb0c1073190892aed7e61a9447e7a8d7fcd4465313ec6d262a9528650cafb2027d89708b4bc04a7bed328508998845c04fba7a964206945932bb0bba893b251771f15e4b87b195770102969f21274cafb4a8fb2a4458c38d8b730c937da741b5324cc4488324d3b4352aed7f1d12e5f8bf7d8bf22c992a244bed2a1165da254b11)))
(br 130
(k 7 10 0xe2911167f11abb1760e2911867f4e81ed3a46acc90a2d0b1b17622c7d1173d9595749e1b1124a458af25c87a2cc346861a7c4592761c842d67b2364a61c3c495624f91648d2b27b270411964b35619fd3acb0cb4a892a7a8d4587b0f61ed4eb3212cb28648a4287a2d3ab7)
(br 134
(k 7 12 0x10732c2ed32950bb83a9447846a64858d8b330caf2ee0e5b8af2ca929579aa7596b114a1dc589ef2b04ad3b3fa751e5bafe4a0eeb13dd2126a5bafc4e90a3d9325ba545d9f629e8530c8b2d8f74852e5fa963611e3bac4a3bdc3ba569565c743688b998979383aa7c7b1217dac4993f96e1f6459a55222cc3186a88c358a5c4647f4caed4b11)
(k 6 9 0x2fc5fa745f8b62334b2c449986bf4ea3c30c8b9588b2c5f65d8fb54c449092b1169d2a58624a5b0b6a95987f5dc6c494a959898c8516b7)))))))))
(br 125
(br 102
(br 124
(k 7 11 0x49ae4bb126af0b98e89b3161a43c5392733266c58cb044a9394dd2f5791d4652d99897abc1434ac76ca9387adc5b8b7315562ae1e4d4952421827799cb57643c256428357c1c4c9624fd6318225d633386811733b2a144667e8789711e4baac9310a4ca2e67355c94927eb1a670d15e242bb286b1c3c45ccd6f3d4a84b8fe4f6433f0b127e819ec3c2c50a5b89760ccd8b11)
(br 134
(k 7 11 0x932372309b3995991ac49785795c57cbc7b408838af8da5f234c8851dd633508b9985da6452b0487add261272f21ec121eb746d5f1d1724c8d222d3f3d89b5893f4193f25ef7498979633f0954dc6e464e4529a4529e45388526cc552b040ae34a15564654e4aae41161c6c31d5968e4ae9e59438c76a29911e4d8bb11eab1069b3bac66711)
(br 139
(k 7 10 0x475118d9364d5115d98c46a3a889cc9aa3a399111fa6096f1d5791d1333544576930e63f5254055e14288c6caf12557a227a9cd561fa23cfd9ad2458d5192c45760d31117657cd526811117e91d8089691d4d54288c6c42a6a88cfcc62bcf5057ae51b3515f1d0d2b1c44e603fc75827e96f4b07f4c8a54d5fa10a6988cfd268b)
(k 7 12 0x11220c934cadc838a18dcd48d8b94056e173017ec747a98a18a5d1a5424fc9ea844cdfa50d4f5d9659fbd53226a755cc4424291c1c2e4c691c6e6a46c4f501348933fd32b73f52b8e88da1e5d91d9998c87a669318a1562dc675d87357a04b22dcd25c84d1d4a7d9426d773d4cc862295))))
(br 90
(br 136
(br 134
(k 7 11 0x9b8699ec6d2118a54ac43f6428ba0c1772f0a647ac67e4bc8514eb18dc8c0a94ccfd7627caca64a8aa45cafc4b8fe628cb54ac6360f73513f2f13f3725e3dcfdeec30852667e3f48eaa5164bc5ca7c22e5e4f9f41a52f45aa50e2dc47516854d52a13e4c863133610c68534a2d7e09eab11e4c91d1a5522a48f31a2c8ca0dee1194bb04f711eab32c8daed6333)
(br 84
(k 7 13 0xb92669a9861967d58c941a543459961a48dac40d28545cccc62145dac6462148dac49f88999c24e63dc449431b2644bb2d873d04653d97a2e7e2fd3d486362545da37214f6c64fc5ca324a97e4665e2167a9a8855853d90a2e6618a314e24bd733f17e2e50f1b61bf48aa3624a8c9c6662aa9ec6d8646e56237554f6431d)
(br 79
(k 6 9 0x58c642c4852e8b13dcfa30d219eb141731727a7b9f6c60c6bf12f2fcf7389f66617f1b0fa4cbdd8735121b184d572c38d8854d666fd)
(k 7 13 0x830bb41cbc2bd06b10b1c95767eb0c3f65e3149ba2efd27a5c96e62869264c517e891325fae5fb33115509125c98aaea7a2e45c9a47aa672f7e84ca848913346ec2b98ed0e428b23a3151d2663192f418838bbf50a494f514390cf446e8695c756223a892e44c9728e9cc5c91d4ca0e6a95))))
(br 142
(br 101
(k 6 9 0x25c8b13d8d9ac4ca548dac461bdc5b93528680add322dcfd05d2dc6387d0d2a0c63bc6cf71014ca2d532126e4f68e162a9999338788da674713254cd5ef0d)
(k 7 10 0x10f3dc68a42345212153599a2c4345bb466612a68ade1e7ba0c8d8a5998c64851734506264909a2b75d8f72a586a105d6889534443dfb3539a461164aadcfd1fa2556ed141abc7b92a095419874b17e4ac3e2e1435d89950d16b73f6424642c632c1097a735387ade1a43d3921e29543a5adc34bf5a2f5))
(br 148
(k 7 13 0xcb057b456e609973d0344951c686af8385ba2c41d16a120e5bb469a3458248597150b130c3494a488b7589dc2352a20d62af8b88f2dca11173b07d5890f3dd1acb54c948385b9330f740d0d17079081cd3211a835babc4ca0e234b15baee2e2acaf2ec46bdc42576b768bd462a02205077a8579ea814d52a244409354a846a5506af15e255762ee96f58b8ab22c8db0d3b23690b2d52fd)
(br 154
(k 7 12 0x14c83a0c0955d9ee813887ba2f25478917ed2430e3620eab30dee156588b161c6e2e22c1fa8b4c9627ba0e768522e294bb1522a447c5e92c38d8bb17683176c383932a111a5893225efd4187bc1c9991abc25cbb9983b8c72f8d8b12646191a46cbb58aa5fecb)
(k 7 11 0x12112115f197e9eb171968bc3445e2a08591c6c4653222caf5bcbe1a25e8325e7ab0dfa16f212321ef15688af2161b232428a85d95e83454c33597f17a6a9445483bd642197154955210a579971b1825ba764fdea4ccbb6591b4fd5f4d86832d53217f88dc34316928c9498a8bb0b741abe1a11941abcbb7ad362eb1)))))
(br 98
(br 124
(br 87
(k 5 7 0x48597371970f21f2f111908b732d1187a0c45d073f89d9092f16e839e483a561e93)
(k 7 10 0x111436d2c121a8a897c353d22a9ec86229710d888930799ea1a8b6589b2ac5ca4c42526b74e911434255265b9971521a454f24aa2d824f50d22a86b044f6322353d8aa1acb4bccc1f4a99e90d1563998649a760e5244a6da84a4d6e50ca727a9327a8b25e4267a97658978b66309ec44c68b32c58a1a2de7a8317e4be1a5b5099ea4d830f))
(br 136
(br 84
(k 7 13 0x3f429d0e27ccc5392d3f47ea1b335f9a43049f8c6850a642bf6669f08d93f7bc8c18c739294f334f887348b10a74f9234cd625b12f3dd3e1cc2d92e6358cdd829b09f908fd2667ea7ce2ab21a43502348a39fb334f839a9cab27d62cb0fd3482e9a4fd8792f12a19d0e6999a4c29265cf4fd8790d4b42f92153cf44f642cb0715f90e90bf63625a86963424919a96d2db6590a144bb2deec3)
(k 7 12 0x588cb1ee5a4bdfa1425c9ed17210b13d99632d3f46cf71633d2e88d9ee99cd4fa4cdfa9f11229572092c32e430dee7b58c349983a94a8b26687a4d2a1fc8324c4a97e8b8b8a52c48b2471b03fa957e1367f25d633314af786b0496a3624e5612396a545352d41ac62e22c9f07b4494258cf642254a184ed069fb1c85fa04f9ed1741d8c2ca859fc8e1aaf))
(br 148
(k 7 10 0x186a14cc49c3ca916390897c3d2138abc87849a06422352f2c44089522cbb210bad157adc46d0f2bd621742466a7aa7457ac642cb24a959a20d297962a917ed19988b32c68a0c5f84aa362a9ea4e1ec10792251625c659ea8b236b1abd021ea8122c4a902af8b89329669136245272f0e265b0c4d92f0cf4b4989761a9552fd)
(k 7 10 0x489a359424b9122578c354a0421e7baad025488157c1c2427ba74a72bc97a427baa502cb1263f95e30c931175913e97897a0c93acabdfa22c4bd594188391abd6e1ef2308b9797f1712d4d88dcb496bf62f5960a940b991c8454b0c57c1d0a016c9140d3507175b8918a727caf9aaa59609fcf42dcb4cb54865c6c26cfe4bcce1b230fe1030f41c5d82b1))))
(br 104
(br 126
(k 6 11 0x932bc853d4235760f54c9729d2a587351353d51a0af49cbc4cc847a926bf4e80d2738da665dcb42dd76f50a3c5d769310649abd2b1d)
(br 122
(k 6 10 0xbf2bc949865781c6521214eb0e6a991294e87bca487cd5328d5dc1c8b91522e8aa6d4a143a59fc265764d84ba6d4b332b2296730f8eb042563a14b2914b4192b1d57843e871d22e87a3576b7)
(k 7 10 0x10f17e265871b2dc25e5ba2c9b999654ee1ec121e14387a0d6eaf0c34a60e1531d17ef9608852fcc31870708ea0d5eb711d24d7e187297bb054b1508797e7bc1c999a83066693236af8e9074bdf227e7ba4cc3236bf2dc8797e7bb045babd4b0d)))
(br 96
(br 126
(k 6 9 0x52c4054a9b4445291b4cc7acbd2b0d14a7a84d8c324e96a53c88e91d49a7449a957e0a57aa2c4daec8ea22731294755e475ea831291eb1d8aa4d2b17)
(br 122
(k 7 9 0x3dc88ccc21e99a6e223dc26e23338ea545884bd3625ea58cccc2dca59cc3e3a2325d9ee6d2467f1515253613658a96333388c344444aaecda4fc619622563b4b3f822d7e205634d0b72952f25ea1cc5164ac761f17)
(br 134
(k 7 11 0xd284d9646b117e7b85fccc54bdc5bc3d0b1d07d588935fbe419691c6c4e5270f12665cce3a2ec9f9fc4192f2731d49c3c3b9964996f337c91b3dc9b9fc5488b5b93622cce22950a4a32b1918f746c9ba729dc3c22c3dce29b9dcce3a0b74649b2da672f0bb26e66bf11932bdc3f84ba6cbb99ac622a5)
(k 6 10 0x11b3dc88ccc2329330e9630e362551987c5c949292671d95a2e13d4accca4a9b0f7c8acc8d290b996c445ca321c4919867d23a88ae5521272916311236446671d4acac2a6f687c5d4b15))))
(br 126
(k 7 11 0x950af9a92a991523f893458935da944e95e4b4af5497e4dc9d4a84cc5bc6c5fa6516852668d8af4ca545da668da964213a61c6cbb1324693e23493548894aabe2f1d121579321a4c3548196425fc554a26a650e699926bf045aa91d27c7b9aa252b11)
(k 7 10 0x27c4c90a5ba2c116858d96e48622a90b71969f5891716335126b70b190b2e3a2fc2fd26b77c89f16e8b20e22d6e22c9330d0a27c95a431d30e22a952c54918cb58933264bf2c66a4951b2dc7bb2e3a4950727e8789399cbdf210a5ba2c24d1e22d6e30c8b42899cae22a952847a232b11d10b358d854a147b8896e8916e26b252dd261525bcce22bf095ccdf24853388849996bb2bc419269d9ac1d2b0d)))))))
(br 123
(br 101
(br 98
(k 7 10 0x4b42c440b0d533515e5a8b51028b908a322cb530d2b86c142465e559020ab92a6e7d58848ac448a058624a1dc8161aa48b0b530e866390854b0c45cec25c8f0d28b54cce1b110a345a4a0a945c6422d5251c96864648ccf413d520dea945c9426c9723c25cea4092537a2d530d998425526329a9e825ca6a986cce56f9)
(br 90
(br 134
(k 6 11 0x598c72b5ca33474d48dd6428c8b116bb23e36998b395aa4349722e657051461328c88f54996361f44b91647aa66711)
(br 89
(k 7 10 0x87c648aca443e6b1107b2048d87a4f051532360a8e9311524c84cb0c8d41e53251324091b199ac6c9a89d3d4991073e9ea2a4718aa3652102939a44492750d427b252449473fd595ca360a254464baa12ac5c87f3fd528d0a97fa663b2b)
(k 7 11 0x87d0e0a8e98c49d434194650cc626aa1c44224812e45c9ea9da1c141eb59237014cc75172104251eb1234ab94a228a88b1573354ca188d45aa6a31535192e0bb3d1f48d45b0e6a232711873713b54e032109799cae3aa9)))
(k 6 8 0x2571d0934292b92899be499c452b0d05989749cae4e13a87acc30d3b2112ef9a1c148e8938292b549f21627d1868d15282a749591b4ae4a2c43e4dea999a561ac1)))
(br 97
(br 141
(k 7 12 0x294b5222c514a24a85444889378ea856a162854458aa914a20b4944482842aa63aa15a818d5250a5b3515929517054458b21042c153a24b3508ea666aa12522160b494456ab30899a98a5c8892e65a2144db044747d26a713d85453e599173732ad414a89518b108b34a8cb52a4b942b16230d22a2532d5298a034912a551cb451982a114a5ca160ad1)
(k 7 12 0xa9136c11077ca6a528c188c342863a05d1f5522e6424663a8b88841ab655c461ab508512550a8df229451a7cad95628d36a90a39ebe42ac9b428329a445a95470d88b1443445a8e222228b11988c356a4358220f2968bd428d8a1ac88aad6a3d5016085ca9492a0e88ad44d60e88b15521562ae2283ad56608528d36a53142949b11aa160c14518a34d8991468d5dbd5a323))
(br 93
(br 141
(k 6 10 0x11186a64495524461ac106343e1a122879ed66cd0b33b92126a8eaa4147354091d4d4f647532b350859c3622b521a23450cd56a0f69526c9692550a360ad1)
(k 7 10 0x152415722548166a4c86857a5a7aacc6891d66a4e4a990b35a99a2d446b460a1a305335f3070f987866a0aa121eaf3d4c614b0d254f520a7ac248a9ea82b445dd7e2feae87c9526c119a7a858a3ac1172b3095b054aa9928a98482666a712349a846bd5114c9194d48d51acc8382c51e772864a27f2588aa56a18281047946812364ab51074c8a3252244a39ac1d1af51824d892a8ca1ab2c146c15a323))
(br 89
(br 141
(k 7 14 0x10520a869162351d2c4a592a14992228291124516293054a455d433511d435722c4ff21f05a4a164acd22a528af1469f1428d82b449482964b2914b35092a7aa49a5461022ea6b493dc151d26a8ea654241529247352527b089828a4c96528e892ca4894666aa323a4366a9957846cd49abfc5c89f1fc1ee869a98c8097268a369305086a4aa921a95ae54b1d4282147b9b83e9ed1d9ac3622b5)
(k 7 12 0x1099487b8ead411b253d56a669492e45c87b26a712968da4ad42e5495ab460a2150513ad1335f30704db364a2ad6a26a234b195b34214469633566c247ab441c4a910a8d20a46935153253d54b4b35956b583883bd4838ab0d74b92ad53211a8288d4db454723))
(br 85
(br 141
(k 7 9 0x4ae3aa941452a0a88c345792318d424a9339593554c26c7188cce1acd26a162a992854cd5fe147250af2846951a2e0a0e245c3622c51193892520e8e9c5524c451c1d2a464c590844cd49d851aa6af1d0e24a95799c461a414af52656b5)
(k 6 9 0x41c9918b2511d3d51e88a0eb508f44423e6b07669072128f21258a8d8a07d84a0335445075aa7c4ae4a4d50914a23d632524b116280e2539fa568524a1de6b0708f92c456aa9))
(k 7 11 0x92a7c5295e13e9588c344960a8887d5491120b254f89095986abc2fe1b1145b14a98a14451615f074653e0695092a44c1488962c5050c05531d908ac9a48915247842aa54b1d12a4744a9a4ca3d87b0c5349528c9953e575171186ad4455355a85665a9aa958a24ab5948524d2b51495a959292ac9a58a7b12d34a948d1492fd0a4dc9b912c557a7e0ad1))))))
(br 127
(br 141
(br 104
(k 6 9 0x8ab0d7ea517e11b3d17ec3628bf8aca43f44cafd662d4bb2ccf60fd5da551a3f442885629fabf61cd45ac74a48bb2cca4b0d4250c39a34972a6bb2ce3f05)
(br 89
(br 102
(k 7 11 0x1428d2231920a2866a889c4a48a4c164a8e949225092e4b19a90921f49212a12e50146a144694e4654a4a88d2e50afd27624a9d0b148912a739827aac4aafd16b702354307a48b73f48d9e841d1b2316c388955bafe4a2928d2924ed7e2dade0229424aa19aa349aac632a3)
(br 90
(k 7 11 0x11124a8ccd42048d9a89ad4d3232cfd44495c74235520ff115c933354a8a9a0444a349951cf4464a9294999a880a7aa98e89d9bcab7ec844a64a23292a0451a943d986999a84ccd44caa63a112a5222997eafc9a829d124d5733d888444ff430f661cd5421293fcac30d1230c458fe8d5ccd59705)
(k 6 9 0xb11764052b90a944ca2229455a6642fd08d659fa149429967f07f4682da14de43c5b3dcd44585b3dadc37bf53b05)))
(br 84
(br 98
(k 6 10 0x5b47ac429d025589a935a99cd62cb2221f54a0a59ad4c92a5b1758a8c32e522142eb2c65ca4a54464225d7e136cb588a50cb9aa7a4965ab144546c3)
(k 7 11 0x186b9232b10c15d9175187d2e5864049097661ae63aa512a5198612aa35f8bb32c9e8a59089722d7ec35cbf423488c752a2548f58831c7d112857622c18c7346a56476429513554ce6b1658a1196b1116bf6185088ea2597314649e93b458bfa9c945291f44434b2dfa4c63b2126292c5d46b5))
(br 74
(k 7 12 0x3f49084acd3294eb1447d119088ec4656b50909a56e7e92b46a222366a4ae3acd031cd4fd5c88eccc8badc88a2efd12b8888398d433566831a571f285115aaec54d1d2bab1c156a314a9a46b590b2c5b84cbf56a4a51162888ad49492992a02cd06982a2294b162ea3)
(k 7 10 0x19c82ad43150146b3462ac450aec405255a82528d18d43252930166a8cc31215284eafc4c8bb30d4b217e94314a4eb0e0a147153f4bf415820a39da221fa8ea8c2e5fac365c856a2023f4b7909a4a10b94952b99888ae501a1aac468bf92a02112fd464b71fa5ba32bf90a8d9a8b)))))
(br 101
(br 135
(k 7 12 0x10527624b434e93d11946cec8cd0d6a1099ea32b53144c93d48e4a952868c86093b4392ac553350a32ccb15a8c527ab591c8462be44688d4e9827a84a51a952c44e51aa1c156a2aca7152c312530d52534c17ca4d8b2b)
(k 7 10 0xf921219c988ce47c25524750141d19a587e95245d2e42b5084907a5a42b154860ced4b7cb142ce0a24a8d12af97e92b3e58222ab307d425464148d55d6723106548812651659858e7a95276472111a548a9a5cad6abb))
(br 93
(br 149
(k 7 10 0x4fd2d12a669a2f511a548cd30c54c8cb59f858c76668f0b3152c35a88f1f2932cd9b1108d688a5a35ea414254b1a8bd56a4cd9b0712a24643d26958288b3e492a3a43d339aa559a3443da3a58a55eac1)
(br 145
(k 7 12 0x10524ab524acd1ea2d60e41482c1c2851a414d216f63275632520e60bd62e9509b232838a3929724a91d49536a56090722e9fc956aa913242496a12cd51acc23ab75a823542b78290526446c1cc11328e894a0b3f46addead1)
(k 7 14 0x1a222d8222e8ea55250bf60a0eb952854afc2fe2e7ca54264a590852c84bf54820d0714e429d7c8ab1a433a4d2ab90957c87cc1d2612af917f1d8fb45fa2432523a2c335838d14864aa113f1172192c444d5524762e475a31f5a88ea229512af904ad25558b8b926a3f4d2957cc1c45c959a133213048ba22cd22e265116694960a543f51a061a7643354a4609fb1d4cb45eb33)))
(br 97
(k 7 13 0x20a7aa6d830f09b2d4c554a8c20ac116a2d4c54bc467e3447ab040f73d5a98b1187cac4acfd3d5823167a1525a85d62c4462972265a27abf43f5725ac1e423f4c51113f516b508b7e809b251327ecf6228b5a98aa920e7eb457e3e49298aa95888baac7a88898cf962a6c50dea12192c448ea2294a42f55aa2d4733)
(k 6 9 0x334b10d1468d18eadc97115415253d5620c68bad4c54a925162c554a8c1eacd5b81ad1acd2c49b5181ed6a1c59b110424f6cd88c3e56b3)))))
(br 131
(br 101
(br 90
(br 130
(k 5 7 0xfd22c61cac8d8bb9c89d246955cc341a4fe9391a149948c39adb63607b338ff2715e45a3656b3)
(k 7 12 0x21aa91521f45daa61ab1023546a92cc9a4bc97a64598ee8d21a54ac577351ea7e9323d53d3f52b4a84a890a7b532433339aac61a2c2344951a7d0fb099aa8d522748aa568d3f44d4fd409234d51aa321e938fd8d819d23a9c6e6a234a995cf47ec85672916248d6695893cad33909332cc99c842558a1fc8b54cae7a58c2c52a45c9c2ed2a45cce1b11))
(br 98
(k 7 13 0x48d3322c91abc42484c6cc6a313388899cbd0227c4492346cfaa324a0e633aac6f99855a8d874d58aa44f91625284c8d5e4a44ac442be4648e1299986b154cac4464a44451ac66626a58a22a961c84518a9212af28d624ce2208d28ea9a555e4eae4c382c349e88b6195e55d460ce93079425267f0798790d3f4de8b1424d93e45b0422e1e19c9f55a8e66f9)
(k 7 11 0x3e491abcbb928f9152bb998b12bc4d506bb4ec342a66627b254cd2afd07c93e599fb25468fd16e939fb254a89192b59a357648cb59767ec9422e1e7eb0d3b051fa41499bd4fd4f888bd42349d5c9870595811a63518990fab123577350439eb334ac442757261c161a2c72517333414254a392851c942e4ca9599bf5f2c1)))
(br 97
(br 141
(k 7 9 0x62cb43165b210c596ac4528ada166a3165abf0b128d0a5290d15742943355a89a9423465aa362c8c0a38bb165a22a9ead4548bf4588d51b15432904fbf57245d0d628a5688a530419d1a294e2b53b838d24c13442756617e87a74a545ae50a16a62c849f0715aacc4a54946b454305)
(br 153
(k 7 11 0x4e8b15a9cc628f51ea84c4442818d13114f957445f2c514248d2905fabcd5ead155a8c5a8b531462bd5563d5355f8d1142b5071296422965ac50e2518bf28da21fb215abd6521215cbf4c57c860a9428d5621a690e2a95fb1490890b14a99e82f8ca34afe1ab588a2c43df245e2a1f2b97e83bc344866a58ae54a0fd4d5321179aa8d1ad17a9352c4a13d48690d54c456abb)
(k 7 12 0xb5122ab0f5339370f0828c57ab46ae55cab93ec514205f4e86726a5f4685f62d5dead1558a94da8c1de1a54850c14243354e90f09ea346bd5a2bb222304b52229ca2a9eae60a24c416927a8c13149ead6228b87882a74a53d444552b5046c15a25ad5c4e88b5296a7ac3d772b)))
(br 93
(br 145
(br 88
(k 6 9 0xfa84b04ee12ac112a9957c343e92545d334abd4aca1240432943258b9170ca15d432526b0959b3458e4a1de1a3d48d21ab74a852e9b172132b0ee88c3552b5)
(k 7 11 0x3345bad44259a1c5214d56ab31825c94a182f54cc34275ea5aa0ad109927499a94b986905688af2229aa559a434d12a49aa1a771532b5acbc4ca0a1f4af22f05608929254d4f54ac5c1fe2e8493538acd9a08ba56b392a0a6916686a0a7721a59bd56a25e7712f28e6b0d06dac848cd6964d49a9ad46f515625a83508f51a4a151c15a28d))
(br 153
(br 124
(k 6 9 0x5526ad12e424d72950ca1552a0ab3b9269d22e2764a43cab8fa55a227455926955cbf486a222647116265aa8ab13a559de6a2dc7e9a44e871559dd2acd)
(k 7 12 0x3f45cc54f50cd07946b45ea3d4cd17eb952d34206925f85a8fd2d5a2a3254f51eacd46cd42862a5361a26a957aac42a53a2852a7e8589217e9dc5b921a6a842c62e90bd56a45c90a562866a7aa559a0d29792f46ad446bd5a3290a95c8979822fd630d5290d7a8a9484b124295cf50d5a8a11eb1722e95a54978ab58c359b11))
(br 141
(k 7 10 0x4ac49566cd0559dca190a56071a49a45f99aa159ad45ab442965a05aa8e4a968a39ad2d1a143151562ae6acd43451cb5631714652d472e5661732d202608ab5ca342ce5ab18b9631671f2856a2544b5fa6929aac9465995950a35a305)
(k 6 10 0x45c1428d8290521e8d7ab4487ad424b053e696ab882a34f987887c35055c929434f514b46c15a2931a24456a2364a222b54a8cd4445655f87c157216b252e53205fc965288ad47cb34e2b3))))
(br 89
(br 141
(br 130
(k 7 11 0x4d522879fa8d0fd24e9a9fa7b9287e9bd169d07da49215c850d24b94062e2bca14a47ea9f4909d9a9fab992b342a3298f93927a3dca5425aca53f5355c83da9e4a6da7114aa1a9e21e45934a50e224ca6da8d04ad4e524a6c6a7bf692b50a327d4a535354a49a83d93e71b69fb495a850a8d1ad1)
(k 7 10 0x2d45256a5c92511248c059a22ab91facdaca94a8a2a296a32a2cd46cd428d9ab114a28da21fd6227b2527b355a95121365234a511726b0942a4ab166c8c07b508a934afd2126b3d0ee57bf56a142a52d408da4bf56b01046ad5179c9fa950ce51923578771a52228d6250c959b29))
(br 145
(k 7 13 0xcd105558feb50672742748d5593709668414ceab03393b05434e2548fe692356b0f052c15a20e29f14a4c8a52653e6b5a94b4ac1c51a9b66abc414f52356a4148d2c4a56689ac951726a8689f234d6b510d388f535b467645c4a51a58c944d51a58c2536a3)
(k 6 9 0xb541466be4414d1335f28b24a829a24a494a224a66b09668691ec8d0f7112a657d63274f61ea8b46c156b0f0958688d8281c54b05689212529514b389539387b46c156a20a7cd2c469253dc3d9aaf)))
(br 141
(br 81
(br 139
(k 7 11 0x19a4556a2a58b4d21ab119a608a9565054a58a315632d11a4157e20a4fafd9a4153521a92a2a9aced6a628ab31562850629a60a26481668cd1294a9a2c546962a125a293391a32d828b129292a366a49462a7c31a344352540ac646334d12523493e469628ab1556af)
(k 7 9 0x2bd3e1530962857a7d6b350a562852a7d6a314b51353e9532558c34929598684693eb53166ad114231445ad6421a462a344698b5368ca486862c850d9289514234a1a8b27d6a25a7b10a9f10a245428d252479a5a305))
(br 130
(k 6 8 0xcd2d4d109f668772156a73142242cd2d4d1a1a2c485422472545d8a1fa9f121a1a2c7ea42955c87ea527313f235a83dd0c6294d434e27ed4da2af)
(k 7 10 0x6724246abc2d4c59097e19c732bd9b4d05247399b351b35135428b53345ab14ce50d5eb109a8d190abd8a484955a8af21a6306748c5c57a7d9a23cc524a4fb34314a9428632655f0d58c8c34445c8434962a91fa2a68b34642af628952c4255fb215a8af18a508a190a2c4e89990a559b29)))
(k 7 10 0x27d52c53447a93eb50cd2d61a212b53155212a82ad43b9ea9d688a916ad133c3c23c7aa7d6223c9521aa92127aa7d6a08923d62a92ae55d1e9f628f50d2275eab513a9688f27eaec568a8c2556a252956284ca529566895b144ad2acd102257294aad4d2434952a51a21a810f54ca54a9588cd1e53e494f543462c1412271829a45193282a7da2af))))))
(br 101
(br 98
(k 7 12 0x28cc30ea40cbc8d95e0833d2247726cfa4f612b1045987294465e29c424c661a6d6218c978934692358ca44ce7b112da9896391927054acac14f2340845a4c4969a4a53a819784f62294a05860318df4d48aa56321109588c316a5c8f32301dd3ab949cae0b0d0c30852ba799e9fa8b98a761464c5095493c772321e67a8b9988b2da98a4c1e67a82c244452a58ccc5c93d0f2485174d54b0e56f9)
(br 90
(br 134
(k 6 8 0xa31324acd43fa56254c612a4eaeceeb11579e8a313d54ace76232a9998773d4549733d91c745c8ee0ef492e64627ab9059ae51a61d665705)
(k 7 11 0x8d2544ac44a183b96d3fa36470503ba352a1123baac224e6a7588892373d59d464644ca5411a7d9ea32a34591d099082a92251946a8c2251a61c156735046ca5114a8aea4a7a98c5daa5622c45891b230aeddd5f3d89d6192922437ae51ab382cac58a524ac9ea57253d622224456574d24a959ea9d82855174549a417631d0d12117434cbd63b21))
(k 7 11 0x2c51d26a26a7758845966854649993b48d33589de3a49499a46774ac348888b7cbf40c324e568b46886a2c4f52b92a122473d1550ba793fcad86b34e92b27a1fc8d95c952b051864052523a957e827562f50b992c16562a4a6a64254a39aa340fe318ef497aac4458ee264b17a853ccd2b1d061cae725cc161a4ad334141163ba7b334abf5f2c1)))
(br 97
(br 122
(k 7 9 0xa355c5c55c4488a2cb322244516c50a34d8529e505286a3458a32c51d20b2b48e1ac12462665e3f4c128c4bd3a21d821368113a42a3547239a852a8cc114a50ca1bf52fac8a32ec9b91a663a3060ad1)
(br 136
(k 6 8 0x2a52b92a321128b22aa95ca948c85497315166549172507f599533d95ad45492328d362fca345a3616213645aa57f4d14954cf656c5)
(k 7 10 0x13f48cb33e482b4426abf48d5268c943462a7c8d182cac4554a46d2b9a84d9a3251370d9189b434c53f5f2224b308d599fab914a7eb460b490f97e8f928d8a13a52c648914a9b21a82cad829313562a3a2ccd1828599162ce3ab54c8f941422e2e46d2947552b5152415a27cb154611b15474a934455e56f9050d2bb6a7a8d68c1582a1)))
(br 93
(br 96
(br 145
(k 6 8 0x454f58ba5422e95579ea2748d2943d69284ac4ef0d12b12552a6e2a136a52561aa91154753a1428d828acc75ead1)
(k 7 13 0x82a03173444944694b0d34486a555e3354245cd1a198c6891120a869fa7f8ba8c2860a12aaf2859a415ea068ae51b053348299a2c5ea63a18f522a828957ac5c66a0a7ac243350282c95272b1174ac0628b54a2e6888cd65f29d8a87ca4c7ca54a689347e3aa5868871f2a30d18e868973157ca7486a9449a3e88a55fa23b0d0ca95a545c92af9668b10b14ac4468c75eb33))
(br 104
(k 6 9 0x274928a19a88d9a63ab5095236370513548d1af515e1172fd3b2513a92c75ea991097a84e63af54a88d1525194224a694ac743b9ea50c156ab71325b87c9c4f5458146997ac74f94e91d41636fd)
(br 102
(k 6 9 0x4acac15e88c5c888f6b38dbf49290d45c5091988ace364050d3e49aa36b384a8c257358692b7c8af2fc4449e9b3d44d5272b4aa644ee024492341477869f22d5254343b9eb173e52ab7)
(k 7 14 0x16624caf86a6486a2e4751141566152a512a9999bf45b8952a5198e9fa52494a3a2a66a3dc6c20a58d262e548b14a9052469dac61ab73b91d15259a8c909054761ab70bf41566fd8f88b2cc59c7446d6654a8c23b1b909054762eb75084ac8ca33f426492ac52ab77a821e7aa923ab317e91c9421e6651a2e59c648b966f51ea212b33dcae22b5))))
(br 89
(br 141
(br 102
(k 7 11 0x13d92a344d61292ac41a54a4693558c5c9287b47c5fc966a16335296324956e294224ee57a35fb291434d54659501579294d63e2c42c537231594d4e24ad1a425367ed4e930508d508b78685ca164b1d0b15c8b59ea3311)
(k 7 11 0x1174948ea6a2dd624a91d5654b0d23a88bf43f51a16e7ed24acc7d3b0524611f46a8e6a7e89d146a58e88d146a582b44434d246846c36462fc3d91aa311a3b95efd948b9466221099aa14692861a343aca6a889ec449a2404959599eae4d142a34525124f5724d559689492e64afd8286910d4497e9ea1414689869a22667aaf132a14463ab5))
(k 6 8 0x4a42ba829ed6a2c48496a7b66c444756a6696212b92ad5323445a9a33b24a8492568a6d462744151a52b44222f58b8f5848ab1629b92b356f23))
(br 85
(br 141
(br 104
(k 6 8 0x1463d8a346cd45193d1123e91aa362ca4468af26aacc7dfa50d470502564b57578a5274b528c38c36771d)
(k 7 12 0x8d25c5294382a2c1cdfa9511d445faa9135445054a931404475465895b82c351212ab7434475114a87d25546a99e9118c8256870595ad498858d264a2fc9b80858a149917e4da061a4a51d444a19dc39afc94a3a889329b4ad2acd14658851ac6462c4a39a8a545cb711245d2a56d16a394845a8e0a2a45365651ac622c5))
(k 6 10 0x58a548e962a90959ea955a90d3d5621369566a645a98a315120c64aad4c57a8f5474468c541c95a2a31ea8e905494f58b822eaf28d8a28d6b4d868b554929414389ea29672928a34cc75a2b7))
(br 104
(k 6 9 0x4bd6a4c897c354a284b510a2db151b3500fe34d4e7a8d62ca44bd025249ed4cf63486952842ad4c13151b0516a2d5422955f1d)
(k 7 11 0x2867a286a644516b514a29c7d58b145393229c88a2d8a23aa91294467a8e91d2252a632228ea2d6b2116a16b050f6315369523aa9a989d95eb5315170d1fa86857a24579629b2fc4497e4da559a23aa14050d26a7ea244294288afd6a1d457a94424899aa0a94a34b14458b17))))))))))))
(br 97
(br 98
(br 124
(br 101
(br 84
(br 135
(k 6 10 0x574f70fa56c54486be919234a55a88cf50d12ba094b94bf4a1858a4e56998b10faa3a8933257150fe2b87f29cde2db2b499034adff3d3c93d48449c4d164cc9718c3aa2def4d)
(k 7 10 0x4f89fa58a3a2c84a7c1fc6f45d7e67130919164ba7e67070678987f9192327b13a5bfc9a92111725a684b94e6f109afa9e7f0c68994e9f05b4f83cc85360f284cdd2351bfe7a22d3d28f2b15f45ccdfb03081c851945443666929039088b89d7cde4cc4867a92c4cfe24b031258198c18cab51c4dfef7))
(k 7 12 0x3dc1e5093dcdaa122641606878ab7bae42b5169b88baf9f6213378189ea4b137b88b1314a6262466d9bc0d1e3ed0721313045c4d073eae53e445350f3232a303135a198c49a2e1e1ee09f9ecc529a5c4d4327a494ea2247d2b4c64fcdc848773cc8dfea3))
(br 129
(br 126
(k 7 9 0x12124e29e5229c35ae66719127a6a0a52e533106f99a0a8b84dcfd4b94c949c9334594d4953915282cc445d3a45cce9651c458df335dc4c27a4eaec4ea9c538378cf1399aa69a13f1320e3dc868e2b44ea9c3797ea94e6532b)
(br 146
(k 7 11 0x7b1428f0b12e67a8507b126b70da8f508712044986f4591ea10de3f916479e55abb1264593d4294f4fd4b55c2f89322cde1e4fe5fd4d5aa90799e85fa2f4b4588517e49ca9cde7a6d15f9e8ff94ab61217f4926e5fd35eea307f1a2a39ea66204690f6479467d13651bdd33a6847a966b44cbf15f89ccc9ba8e5252e2e1e4b713d36a3c57c47cdd365fa8e0a9d)
(k 7 11 0x95c4490a522a45192b549c69a2fca34ec1c40863204935d8b11a49318d464852912144cda4652144d764c498c652108928c4d3b4d5b92311611e4fd1e565dc4c9590ab983895aa49987d2e64212eff9598e233d13144d762970f21e4fc4d465353d29a22e269d2ed6f05)))
(br 136
(br 139
(k 6 9 0x3f5271fa86cccaa9fb0f07f4cd0d429fad30569fd330569fc8f99bf62624aad3f642bb1234e53769a1e56e4e43666a3)
(br 85
(k 6 9 0x7e885a6a7c869fb3f3ec4797e28d334fc1c48e7a8695a5f93348d3ef71f69193d2c4bf1768795c3c49626a19130d34288551c966625c47aee56ff)
(br 67
(k 6 9 0x51a6d071170f056cfdee87c8c9fc4c83a1e15b3f89aec4f4fd9f89f2fe0e2e49e9faa92ee1f2b05fd1d37698930f642b4cbb1625495a7f9f895c545dcf61efb)
(k 7 10 0x3dd0f45ccd2b0f744e665b0fb3de4a3de1a2a4899f6a39ecdc7d87d928a92847d1fe2eae67a13f4590b137ec842eca344836a8d7209b27e0e26def3344c27e2626d7f2b548485fe214a37bccc34cf64fd17131464fd764fda6fb17e29e1e2e49fc4cbf21eb14b8fb3fd0f5d88f152bf69cacc74d))))
(br 80
(br 126
(k 7 12 0x1334ac126699772527ab99585cc8667070ff9e8b94c54629cb917e829054b9774995c3c4ac99aad3a13f54d26a3a672b4b8a599c9d5193f0bf93a7f5b15387927828bf8ba4d3311e4f88f9f94b49d7f47459571ff4b0ba40a741028f176be87a2d7620499bfc256875fd1c99c5da713)
(br 86
(k 7 12 0x2d223cbf93a4223e664853383a2c22e2644d259995682bdc535234388155a2a24e0b0f09321e8b89a0e8a88b3de4aa920e5261e22c40aac1b51e75898a52274d8a87fc841bd264591f133de4a41c23eaf1311e95a270f82aec18c8b8985d3dc45d1c45a4cfb5f87d9435ad169310598c8e1e227314251521299c95fea3)
(br 131
(k 7 10 0x15b2e49aa730528e9fa6627eab17f2babc946997651a1e0ff69c966634d0507dcfd7623c4797e9369c94da44ca32b65cc850f0ab92ccd3b4d0a34cc5195399c264a28c51aac2132521e5d5fa2cbb8993328ca19b5721762ee572517627d0f95ae46992e28d5634ca33d88f5dc4eaf3d)
(k 6 10 0x11309d13f5d9a73d2fe266d0639e93d8788b4647d94724e26bf1a6485574cc99c267a4ebfe4aa309326cfb8788ba4efb14da589b99bfc7dc3d4643c87bec2760a55d0f22e87a753fa6c4d76b7))))
(br 73
(br 131
(k 6 8 0x939461a73f90a1efb13f43d164fd771312e43d764fcff69ccc1fed3ad90f2265ca5cd3958ff43d7757)
(br 125
(k 5 6 0x274bb2870f21e43d76b71fe9b8a6a7e4e8793924ea5c962ea3)
(k 7 11 0x69a6cbb92ccd2b1fb1714356822e9b3d5b8b2cf5fa55c2a5052fce253972fd95c3c21e5fa0452d0fa1aaea909ecfcb68790f27b5737aed5a22cbb5b845cf443d168bc14a893a27cbf2d70f45d348788b43a2e45c9f82ce48b93e2528bd2d7f25518958a34fa7495a7ea908b4fd527505d92f579593f2caa9c3d168727e2764f051160b65fd2d465dc5dfb13)))
(br 66
(k 7 10 0x2267ba1ead2665361eb724e43e6608b3de9b15a190d43d1345e723ed173dc99bfe4aa31a64cd4621c9ecac7fa8e1e16d0f22e55a2c5ca5c16cab4eaa2a3172d389bf446451957257fa1e534558a3568a35bcf44e94669c96261ec43d3a6992f2b0ff27d3a9a8f74ac27cff92cce9a27cff4ac999eeb90de479fe4fc4e7aab83869c1d0f12b1570f4e8ab4b8b969c4dfb57)
(k 4 6 0x91a8c24b3348d46ff11710d44c9d46fb)))))))
(br 130
(br 104
(br 81
(k 7 12 0xaccd4d72dad9762ee1e17d0f2022f9dc9f7bc8c508692ec1a6b2f79685d13d2ea2483a347b91294a95eb1b1230bf27c8b218714dcfea5348a72ed420bf45c9d091254fd2d2713296a7893d3492c8e7a54d4b24b4f9892529a91c6e6f03)
(k 7 10 0xa5206a715707142fd20e1eb074491b3f54e12992c0c7a9270752891a36839dc4c523a49238489194c0c4a60683a4d5ad3081a9d1e7e836a348901ee7f0346a9d6e4fc7aa4a838f587a3c46cda53436c951a4c53d2eadc98bf54220650923291411466241eb2790913dc255abb))
(br 129
(br 123
(k 6 10 0x14d4fca592892cfd378887d1ee462469b8dab493853dfe9b8d81de4aff27e46a3044bfd279883cd3d2ecb)
(br 148
(k 7 10 0x65a4b2316b2b49c2b5113f6924ace2122ad14abb0b638ad64b3f1119b9312961e4951b444fd112b79fa2c95a7e4fd5a4dd139c87fcae220a323cfb230a5136ff479113fca524d5a17e9b5bcfe4a4fc284a79f94b2b4c5fa6d)
(br 158
(k 7 11 0x8965c9d1b0f62d4912748b3491b053d64db273c91132c44dff1b2272744d341426d92891112b52126d1ee2214ea12d4b97e83da447923688a2689223095688b27284ab26d0fe44ad492aed6f3f24e87854e727ea9a6d89cc45a946224792e45c86d3cb2cfe2dc691467927d4e21e494ad1ecb79f9b57723)
(k 7 11 0x11e658f66925c49a8c9190f9faec09b92a2624c7f9b9b54644429cdb1b4bac48d8a52b6261364996f3f0bb28d3628cef230a33b83fa1e9fce5234da964a0a2ad3f424a9b5195a2ec9b5b9137e8ff2dd966d989e4989310d70d3889727288a36a39b85196f3916e7fc6c9b8bb9fc46264c59689))))
(br 79
(k 7 10 0x34c1de925c92b4494e1975b4acff1b14627e8b1969795889196b91a6370708f2dd07459111274b519a632c83a3665a2c9734e56296a314b519a44b89cd2d469327e56da656ca99fe371112ecb86c4c28e46044d6d466308951844d6c56cde42444f586a9636f7)
(k 7 13 0x27e8da5c8da8c488935cb4c27f5b5caec2fc244b92952f2f8dbdc14b2f0d6499bcbf958bf8d8a53d452c4456a4ccb878224ba4bd4b1b7b84b51e49cde9fd6cf743c34a928892f2fd1220f2d444cb5cc6c888ad4994a2228f4f5721a45ba4d1144c4e1a292a540488c5424cb7444da2b7114485f0ad225465ba92889fc7ea2250a3d4b1308f5d94f2fc9abd63669c1e2e8b))))
(br 136
(br 84
(br 82
(k 7 12 0x7da5c932aca78ba978835f84597f77898f54aca7a7efb4bc95c4c4bafce2fd10f0e3079a90722e9b9291526a4d6ea4d44953645c5e2a7d1253b91b3f9b69a0fe712241f8c67d03195733839374a4ab7dcd4a3a6e2fcff94925a6c0c8c8adcce0e4cd5b8994f29e5fd6d4729ea3ab67f7dc5e5a0fe5f43c87a268b7e8912248b1fe1aa3)
(br 46
(br 166
(k 7 12 0x161086712244ae36ab87ba7cff9087b88589a7c42bfc4291238afe66214449ee9b87db426cda48cbe2149305f55a2c878bf44e6687839a41569f2561c666bf83887236699ee9f10f4fc5f9573383a2cbe17d1332d1223655a26a321ecb1338990f95bf52e7d22a4fe464fc9f97f33839072669ba7e5f1fa973ed642167e1573f8388924c95a5dfe23695cf61e25deeb9)
(br 85
(k 6 10 0x25625eb643c42cce0f3526a99a571514753e362fe4e27cbf9992156445a167f0d1fe87895a670748c3dd0f9297289cfd0e5b4b990cf48a87d564b944e7efd)
(k 7 13 0xfb2520f350ff9992b8a9334860e9fcf4fd1fa3ec4ae1e7d88589cf50d1f62fe26fd9f9333dd0d0959a6859fcf6462db2b3dc9ba9e878ad3f67efb8a93f51d3324295c54878d32fe673514f99c342fd233ec87cae4a5c92b89cf60e870fd9f93f83883a930d4d66649499a3651c34fdad88b28699a6ea32da1f509aaab2ad3f62b17)))
(br 88
(k 7 11 0x87a4c4354e4354d49c5c6997e2da1cab07f224da20e91a6c893e881d3c8dc3e9a43c87c6c3de5e87bed0e4947dc54368be44cb44ce0f0d29e87d362e10e7d21e89a2556a30be44a7a206899690353c2366340d2b36c3e9a43c87a2556cb)
(br 64
(k 7 11 0x10f7729a9aa1a25dfa7102fa1c3591b4389b0f54daadef4d36843c6c21e3697c8c5597f07868ab1ac8721e8da56485f7157ea149992341e424cd03358ab21e7fd35eecb1167b97e2ec2fa2c6716d0e1ad133dc7ba368721843d0e910bf3de9af5428d31ac36a1c43bdd36ad)
(k 7 12 0xa7a1c7b90e850f527b2b10afb4387dcfdee0fd4b5f71751c5443d0e2adee8991365843e9a96c5c89c3547231163dc8ba8ec61f48b214cb7a88b1162fcad9f65da8e2e55cb50d3891310f4d9164fbdc7f8ab4fa8c3e889a5627e664317d16bfa68f717e2fb4c3ec3c34cbf968d33de1a711f634cab999338b84d9573386a8d0f07)))))
(br 79
(br 139
(k 6 7 0x2273383a2c7f07f568a6913132fd0ad30da4688b5290745491116a55c889aad1b16f8d947455a6fb12d89d6d12a3)
(br 85
(k 6 8 0x46c44e0e8b172f704351285899eed313383832d125d90a2626a2261a717ba5c1ee93a270d10799cd512a3)
(br 67
(k 6 9 0x48c43636959969704bbf6373f0fe46c7f4b89ad1d4629da6fb12e5189799c1c236535f689ad50a5195af7)
(k 7 13 0x1070a369bec1133312b44cdd7e2e4a590c0c3ed3351bdc99a562d93351e429b92d3f67f1314f34d3f7d851a26061f4a1244891642e8d2858991b0899b8859fbedee10b1310abf08da8d133dd4a9111b5183ea8deeb907d26b2d5197e89318869030bf8da7efb0d65fc4cf7a493f46c5fa27473de329112110b0d51a24899ee51ae4a34d))))
(br 129
(br 139
(k 5 6 0x1fcbf1162c5334dad48393f1fc8f89aec89a462fe0e3ed251726d22d4aa3)
(br 148
(k 6 10 0xad2d4879fe52c84478bb244b5294977fc4c3ed3723d1222e1e51c89ccd377fa8c5a9124088952afc3ea7a4fe4a658972d50225c9f9fd0f27a92bfcdab1)
(br 166
(k 7 13 0x11311a912b28114e89ac41ee634884296a2151e24c49a5dff1312eb10be7fbdc294d6499eebf40c6450897588972fc51a267ba344b97eb1489645397e588f75d85f9ee9b5a85fa448b1426d519a422d46589ee2568b5f85694af728cbf3886b3dcff21b6d2f8f725cb69227fa8d962ecb525c3f9fe479b447a7e5fa2e2689)
(k 5 8 0x3f47ea4a9a8b72267b9ec26e669ba8eeea512e518bf90c1c899ee5f9132d87bcb45bcf66f3f))))
(br 134
(br 69
(k 6 8 0x23cbf11721da65597f330872ae365fbdc23d56568695288d295720fe47c5d122448b8ad28e9a55a257f13)
(k 7 12 0xa30ab99a5c448a528d72bb34c9794f28ebf4be36698ab29469ac4ada467efb09b2aca332cbf998bf8d8a397bdc4fc55997330ab9fc4ca394e43956fb162226265f90e4fd4f55c6d2e0ab2accc10f2f8da7efb0599fc4d7623cbf0d24490e55cfd2f11b1ec42a1e7e97bec388abadc1c214bf1fea317699071ec92cbc4bd2e5f11bac9fc1ed2e55afdee81))
(k 7 10 0x9797c7ac3c55a245a8bf5087aa255a1ef0f55a047e9221ed4243c7ba0e8997d1241cab5ca9411f1b5088f559073f43f5f687cbc7ea0e92c847ec4d7610b150911fc9b52bf5a63d51325a7aa25151560ad9997da634c2b502534bb335fc1c908fd8990f51a951717)))))
(br 127
(br 148
(br 129
(k 7 12 0x53a274b1469b27a89aec9889fe2c53491ab6ae53a6dea2fcad9592d89c6c4f55a9184dcf4b5136a911246a8e9acb09b91923358a589854c8ca5588a55f937151afaaf2351c949f9194f45acad2e1b4a5996a998895c841ec9b32cf235cf50224b334fc8cd2d4afd)
(k 7 13 0x11a29abb5b95a7ed245abd45b54d7a8fb9689703aa5e367703aa6c7ac84bf8d89752490a7af59599dfa3d493136499d55a24a90a931b0839d483a9a7ea9643671ea1d4a53e88da474923691cb5222b47a94b4d44927175182472d3a88dc1cfaa34842261f2b65aa434c9d5f87db4cbb13a44cbfa6a845fbd60e29aa12356e12569a4c1ec9389a855ad1))
(br 88
(k 6 10 0x11b9ea5a4fc1494d9b4a323928a314a9fa2f1b27acb9ac0c1078b957350fb2526a46e073d113455074289b57d172ae4b2d519034b440e7a41e5a7526a95aad96a9)
(br 82
(br 154
(k 6 8 0x25c9d8dafc2a5a65f85ca5cbb34e430724a11216d731b4f8819f448dea818698dd348c9438d8f52374d24699a367183cb552a3)
(k 7 11 0x2423f4d314b46e925ca8e2e9f34424a41c49937258bcb546236770ee4999c41d1744e5a49a8dfaa90bfa49ea2dcf7232d325c8d8b9466962242dae642a34f889d24518f246d1331136959132109b3cc94489463b8b726295bf503198184ea2448c65a21a64b9772d1139687740e424654f0b91dd265d33bf48d91b3b92646d4b1ea52d3396a6e2e11399bf52581a8d534d))
(k 7 12 0x46c1ea89519253d503170488d34992b44518f78d8f76592f3dc32d56a34f91b41da20b55f8ab2fc5a94e55c6426c5b2fe9a55aa50b1b23210a9e91b5fd5c4e90af554c1c156a98da0608ca24c6a97bb2d0335))))
(br 82
(br 129
(k 7 14 0xa309d809f735038cb5297a89ba8e6b1b2524e5599684697ea317e719ac1c24c8f8387f2ed5a1e4bf2ed6e26b6d262948b89a2548db3729713968a99a994a591e5f8879945b2fe6a9151d345491980817f6da5aa2a39a90f246a394c945254f9682dc067244d4910154c84a3c64898b728cb650880a6cf339a6a52fd)
(br 122
(k 6 8 0x21eb741cfd0677eaa490aec5645fca5358d8bf9996f19c3f696454a7ca6367f7d83ca2d1911ba6aa61ea3)
(k 7 11 0xfd09ca3692a2aa37d8ad28e1e2b4b70bf899a67d8913ba8e1a27cbb22c2f8a34f89b54a4c26d46777ed24928bb9c83391f770b928e669f2a5fa129224fe5dab4b7067ad8932f844d1c68a4d7e22aadb447ea4aa93f89ad1c2e69a46e6b5b4fa8df62268b077a38bf99a8cbb1362a52645b4e0f2d)))
(br 88
(k 6 7 0xa110740bd447c0c8389b1fc83a4d5ad30f58386d11236d350781a8c24e0e4544b64b230bf0721e40cba49d3546a9)
(br 70
(k 7 10 0x1350a79acbc538fe81d64819035a85ca244da6a6d5da3c2265a7a8f52069143c7aad652ad21e17c898694b8a845977139690f7a86d4553343c7aad652b70b545a064bc36a3d762664f17da70720e0fb44e5a7aa253e1f61a60f2d20ef56892505f83a2c41e5a16f4d7ab465221e46e62d1103509b4969ea81c1c6889f38a266aa3)
(k 7 10 0x36a07250b58388951844926a3103489eab736d34535235196e1122fd22a317e1f69338aa60f2d2064265a28c96aa5eaad0b52a60efd16e838a15685fc3e4a2fe0627423d6b4d1334e91b11f035aab5ea1eb1508b7aa07077e92f40c48552f506d54afc285035aa3c1528b7a8bf81c1e6a81))))))))
(br 90
(br 123
(br 136
(br 134
(k 7 13 0x8c838a64a93ed33a888326d621f653054a1df7071327b2fcfc93a66546361f6532b24b9f67b9f9fc46c6ba89190ca38a64c29f1367d845d363656831a0a895191b44cf620e4dccd133ec8986517e6f1b4cafc2652e0894c89182a5e36119aca65f72f)
(br 122
(k 6 8 0x1a4992240894dd244493721a1acc9b8ab26e6625e7f8fe44a6e86c72464dd33639494cd374f4456ba9ed0e4210a568ad4ca6c5687f4c9435dc8c4f532948875dbee7ea9)
(br 146
(k 7 12 0xa544c2b5325cd0c2fcfb9aa7c1fe261373f1fe46b32322ae7e26cab998bb26e460b9a691a56cfdf63ecbb0993fa6c26576ada1b1c4647fa6b293e89b5fc0c3ed374f852ccd7e44c9fbee8e9784f4bc279469f9192315a8b0c74a54a4de062b51d91a6c9fa8efb13743d66cb3f821e7efb40c87856a667f235d89b156439f562a9)
(k 6 8 0xaea43152269bc749ba2a82ab482d24a1889455524a4bb2266b3d26648c4cccec711258aa67e4cc3dcfe064ce6b19))))
(br 130
(k 7 11 0x4e974449bc7facc35956305074d85683fd2deb431297a891a4c95075984da02c12b426d42a4c9426e930763c8c9a854d3af5a18a54f87fb2cf526a52d634a647495986f159388b117e8942cd4cb3d61b1b09ba6e46939230993dacc5fcd52727e165491f6469b92827e4eb321a92a6e9b8d8ff4d4379217fcdcafc9d9703)
(br 142
(br 101
(k 6 9 0x80c55312cc44d014c9662531b25efb0b1225fe4c54dafc4d53210c626459aa46f89899d355f8786397c3489a4a434549133d4969a14d4bc4cde18e9e052cff3154c4dff03)
(br 129
(k 6 9 0x1018ca7cfb0be80919899ec1be029b0fe1fc35a7cbb2469bab94b53d3f2967da46993d9274ccab93dafc8d472526aa584dcf454cc535aba4e13efb44e8e29a98aa4a0c9e9f1b)
(k 7 9 0xa943d1913f54c944d64a8cccc90c6c63a4221f1b54c4c3d9334d90113323242fb978c12642cd333513654cfe4a2643aa52a90929d5524ccd636a11324fd0d8c89495291cfe4a2324cc345892928c99359f6a99784053731937b6aa42f93216d9b9325f1127154c3636f5)))
(k 7 11 0xa948535252a11624687f59a42cb15290a6a5884d8bb26e46276373550859c6d2165853d464dd962fd33351724cd041fc8da6eaf291168d97665884a328d152a526e13e465fa65374d81c9424299a091513319a68ad48451e3665c0e52f5))))
(br 93
(br 129
(br 130
(k 6 7 0x91c9531524444ada487d28436ab64b3f02269aff9590f57e4607b92d7c88a4b351624c94244ade7f3d)
(k 7 12 0x11f4f504a9a7f29071949298d88f8392992bd4fd2425884ae525cc8428519a6c4dfa2c499aae23d6251ca43d87ba6a473d92bfc2c5134fe524fca7c8e7a15944d1f4753c2de7b3f868a51fea78ff53d16977ec44a79163f489a9f1b4b828e99c2546712669ec9445845a84ad4c9522dd1b44c4e9a23cb7226908da2dd029d29f1b98854d35250a951ae44cc06461524cc95130b71ec8f92ac67f1d))
(br 136
(br 84
(k 7 10 0xb18dd3d2f07f24a8756cfc8ba5e1325bc367f13086ac53d44e7e48cfb45499c365f072568c899a56b127f217a8ab4ac9fbee4a41d214fc509125ccae7a27f2527f3d89bfc46e42225625185cc5484c944fe2a998899ebd50f0f)
(k 7 11 0x14317d1304cbd5137ea6aff43c4160e528f594905448892844795ab98a87ed25190a323cfa5095b2540c5c0892c67ea89dc8ca4297a2e6613da7a5f1b2a33f7d83ba3c23ea3171fb2f0f65c9322647b23d1a3888ba256f3f89c343f5722b47192a324cdea4adfe43486cbd214160e4fc5cc544491d4348d47ac433c85f64949fa3b190992e48d928998e91d4155a02acfd1a8f86d444ad2fa8bf626c7))
(br 122
(k 6 9 0x8daa4c712554c3c63895a470d31e0f0513283851a94b1264fe41463ac51e45523146a52028aade1f1713216f0516e27a6642414b16389ea66a30834cac552ff)
(k 7 11 0xa52a29496307089478b72828f4683fa8d4a09b91a3caca9ab758c3452bf45691a7e90d5b87ea95232de0f050992b4fd638a31472954887a64fd15a7ea1e7d8fd89b1c2f88b5696e22546a98e823d47292c4a516e47c548392f52bf62e45c4952b247074d9137eb1e0aa1))))
(br 88
(br 129
(k 7 14 0x21c8f1fe9b136479964fe224fdfe5717e444acc8d1e6b03ec8e4a415111f44fd6e8989923659fc16f1332ca19ea32274a90cb3053651857478cb3f9f4838b726edea19289fc6d0729acb0d62dc8f21923294fe23c4dade7f257aca49298241c889fe8f9594927e1b6121fe7d60c953611ec165ccc5b88f8c91965847b2c2dccb3f91f11869072dc7fb2deb4707f23d072949ab064a11f2313647b063b01)
(br 99
(k 5 7 0x20e60d241f68f868ab2670d44c44959f6a1266305fe2668d8387b41c4fd0988a3c4bb05f6f5)
(br 84
(k 7 11 0xa694d5bc3422e7d9288cbfd0f8e8a6add070ee5656d2fc6e1a8504bcfd1b86892892a1b17a8a36a33e88cc749f8a32de370d44c440fa44a8e5e3f8898783fbec44c3e3a21e8dc95157fb2c22291a527f8da7e17f334fe0e23691a567f13632e573327f1d87899236b721e1fe361370f99a8e2e2371d08dc762f514f495ca44dcfdfef5)
(k 7 9 0x147250519f64b1111e3ed254756e3ed46a103fbecab8788f0feb78d860bec3fc6c46ccd46f511911e5b93351c5dea23d0f658fb2ad270ab44a0e8bccc17d122ad17479175357f1b88825e233314641495c4460b2cff1324e9fbec3fa2e6592f415177a87f1513f96f1388c6cef0d))))
(br 128
(br 130
(k 5 6 0x297130ff1b2842247f8dbd4132897f90f868ff0893fc3d66cb)
(br 142
(k 7 10 0x8dc84c745c9989945e36bf0ea236bf3fe428ba8c306662fc26d33218dbd4358fe8690d4be2626490a8dfecb14f8d846d3e2249d47d1c4c5fa8d9fe26262fd13acb04ecf51e2968f55d3ec135846e2f3122e2249da3a3c919f652e2e3ee8e9f1166093a48c8b46c5cb053e22c9d3fd3d464c4fd14f98c6d7f03)
(k 7 11 0xb73051b18252bf40a57dcd5faa1052e6a4d95d3a28c8f3594b1724ca7494c6cfe41cc113e8988b275465f88b3588b46cfea57ec0c2127ea04469fa99a089d2964bcd651a348383fafd4afd94bd4274bf28e6a147356585188da96a38bca5eaff)))
(br 138
(br 63
(k 7 11 0x1531305fd348dcd5f717242ff1125cc14224a956834a2d720a54daa4b9242ff9289f05650eb98d8852b67ea9242c77dc441364ad16a9888c7056cfd5263c45f62244d916a9056ca50228d120cf3f1465fc6d52fb8b894cdc44953217fbd43fd6621f113fd52cb)
(k 7 12 0xa32fc2dd5a28cb72b50252a845195a0812a69aa35294d4bca346bd422ea15f92108d7ac5d46ff21e8988da567dafc5196f13508a37a895aa4b365c745b91350996284cb59c148b9234ce1e4ce5622e2fd3d17f214598f3321e2a57f2b83846d3f5faa4c77dc447fa0a2062e45d05598484fb94c74146817e844a2c5085f448d6815b91b177a87facd969d))
(br 153
(k 7 12 0x3fd1732c129116997ec85fe2949f2062ef510744dfa24a44dfa8b24a9b7f8449ad2b14b2fcd64da56711824adfab911e52c9b5183593145a645ba057f2508b206327e96f1314d48c368ff4f2270facb2e3b03)
(k 7 10 0xa310e3fd4b51bd47e8fd1a62e82828e36ff237177a90f27a7abfd968b0ad3f57e8290717f1b7a882c3cff65acc8394b8c93f46ca4bf5ea28c8da96bf2971392865bd51313744cfea3a8c929fabf7f838a4a659ac4c519a3a8c5b836903313886d2041b56f3f92afc1fd6e8cc4e3a2dcfd15a17f252b4f53891b32cad449fcaf8cb938fd26b259f9ae0b03)))))))
(br 104
(br 130
(br 123
(br 86
(k 6 13 0x1092e5254f450eb74942a5a4b5768d0de1ddfe538851772d92a6ca187f27cbb9689b236931b24e48c7f49c9b8489bcff91a6e4a3fe370325e81815737a6e06428a32ee5b2541e46d3)
(k 7 10 0x4da1426e468db0428d366985dc6cfa990b59ff25818c71732f25ebb18e8793ea341c147258190749542c1918a72e43fd0f4caec50a8c81b06368d12d1466b1834b18e5184fcdaf560a6e46136a8851a3653258185ca144b6869917217cbf11a9f4489bcb5033d4fea310a468f53fb0636a5))
(br 93
(k 7 12 0x80a0e990ac9a52913f3fd0f849ec51a2444a530750829d1336a84988ff21f239e889c6d259fc0c92a0e080c6e7a6d7f90187bd5322069b20e49a06a312992884cbd0f3fe26a160a34246262a294a349918f07969494943f67a4a692ff25654646a1c1c19c771bd1a5bc4d42234d30fd95bfc4267e3fe9617c7f2d8df134992b48c91d4491a1f3d1234d96e2e49969a5243523a8cfe06ad)
(br 128
(k 6 11 0xd3107698f55187f24d828d18e3594e28cc15241acbf15193a969f1fd4663cb6263d4a71ea969fe36a5)
(br 138
(k 6 11 0x2261a6a734ae4958a49fc458d34f9263fa8c42adc1fe5ac189a0ea50ff4d96e69852a14fe09f51c4c0df4983b4d26ad)
(k 7 12 0x993f426606d321e2372381a8c50c7aa6c60cae1e3f4d3898c116e379fe26d519192369c94fd818b93f425cc13796f5716e379ff03159609594cbd636851a649923304a7a7e1b49126646d381ab413f56b4e5631cd37f89ba5725818a52b626099639831d18e5b9461a68dc0d328d0d30e2c127f1b81ab54f29)))))
(br 122
(br 142
(k 7 12 0xa33044b982a91397e881ca5464a48189f8fb8a99d52fd304ea9d087aed3a5b840d17539667926680aa5fa1318bc0c29d235dc3d468d0d35f87da07292a56e2a58207d225531540481ca546a51a640d4640c5fa42ff0929ac8b2adfe2ae1f334e81fc9d9ec6c908d39ec0c136799ec3c87a8d4e2061fc929539cccdfe48e1f3d0ffad8a73f53b2112387a8d7652c60ccc4bd213c97f1b0fe1fe9e5fc0e0299)
(br 127
(k 7 11 0x274929568b92f9a9ee8d115a689d9097e305eea5091c04f787883a764227aa7242bb7e92f4f49eaecf72668b9398dc069a46c27642485075a57f3309d29cbf8dcf4908bf87c044d9165d87d2344697e9d8dbde6a9917e7b9071525da64fa468bf2421c57f0711b9a9a64bcd62869ac6dee4cd211171b5fa653b29)
(k 7 11 0x9993351a7423c5f8fea34eca428e024d52940576266fd1523fca44ce1e7d8ab2fd47354ea6480887a367ed2d2f4e98e0a95b86d83a1d76083a76829accc267079ac041fe369783f94f4d368fb46cbe23e0f2951a345f907206878fe994e9823058e2647d8994953b29089a68891fd2594c5455925a587f8dc0546a5)))
(br 82
(br 142
(k 7 12 0x7f8abec3f92f5198e26663cbe270111353a84535292658e69a425f84ca2c9707fabb040d61f4b75760b1c6391757c8ba7cbfa5a8e2649c9a927127a6a7d2f22b17a5a8c4865e9ca2ad37da4c05f29c8f6095f92a76961ad8e29c4ec95364c5194aca710f9cc4c5f89d51c96522aaa7c6c5fc9451b060303)
(k 7 12 0x3e46991320e81a8d27291728c91981869c0e521d481ca5f2f7113266a5a0e96bddf30d26a52ca4c6c3f9ee0d7132fe92b92265fbee9a1a641e425fccc2e4fe54c4cfb4987bb0426c8b7bab48d8937dd354210716efba688d9fc5bb4d7e41c4ebec34df69351d2446d4653d4b14da59fc2dcfebf7dcb62e1eead0ff43c7f13a4a4ff5789894c4c94d0deec1094a4c9d89850eaf1310a96c8ca37bc95f315))
(br 86
(br 124
(br 138
(k 6 8 0x1fcf7212154a72885cd2c4fc4c91bdcea8521e439463f62628c3d917135d8757ba8428df67b8752dc439573a9fe2693)
(k 7 11 0x8712717a8a52bb13d8189389a1a11d4eccc4c50e89aedfa7522686887a268bbf54e7ba141fd4613d42c4c9ec0d4e0ff2849399c4c26cde1fca39487ea468711e3fd7cff99c0d3a2462569fd7d239ec0c488fd2dd421bd262dc6f81c4d7651d5f3fc27c7fa58911fe37a1445a86bf130de1fc4d9bebe4dc9b7fc0c7f89f2ee321bc9f10aff4dc8def25))
(br 142
(k 7 10 0x40c49a7451ca484a524bd32bb11e899135d8bb34cfb12f3fd3f5dc4d262e453449b067a4c52390a9c9fc4e067509b4084be66ff44c7fa1f575d8d32665da96abc4d2644c4c97644cea28d134eccc43d472914d48d4e5d89927e1bd82919d53b3d81c94424bb26e899d542146fb15294c4d2715)
(k 6 9 0x3f481c951509e9ef0310f177039ed064a8abfc13a0ea9b7ba84899ee937f8a344c91a260ce9b2ed1b7bbfe0625e519133ddfe9310e7b889a2d17499d62b29)))
(br 126
(k 7 11 0x1252664e60292c0c8524a8d099a653a41c524b960aed0146cd48190a40c4f54e850bb92a368215707132b929c48542bb4566aff2ca819354957644d03808999157d9254562693119408c1267193aa844988ca6289a9c60c04ea4c5011833392c0d3b1d09ec0c9f92b69c4d4e4cc4d62a596664cd0b0f0a399c1c92832ae4871d62a0ff5da672507b3a8bb155082e6cb331731542c4c428ff2bf3392c0d3af9)
(k 7 10 0x44c7da2683be49a89accd321ee99c1df32d0bf2be4ca8e4b0310a60949304a38b849542a3304479827594850a8c284eac18e8bf0931fc9f89a2ea310f1fc5d89f9385d24cff57899130ff572870f7b8a151b05f315))))))
(br 96
(br 122
(br 130
(k 7 10 0xa7275670f21e1a65ba466d53c0c8793f43e1a21a4e64b3f21f3d81aec8798e23b1b8bc04295362963613a9b2468d93b3559810a52ce6a29ac6e1a34c69a6f2515728c9b867929b5372316f4de6b1b8198ef7)
(br 139
(br 88
(k 7 10 0x11b40c4d9023fd533326626d334084ccbb7f9f552a311d446665d94b16e361598da044ea1a968acc6e3aa97d9fc7d8a59fd594d8519065b09d3fa6e661fd664942d933147154d9774d29b0d08399c75530f0a31513fa3df6c7)
(k 7 10 0x27d15087a2cc752c0424d5229d022ed014c854aec54c542a69a8ec054a2a452c04a7979e40834eccd014c82a4fa56c5456aee228714a14b4956c4c83fa6d02a72821034356e6a2863a9d998acaa43ca04408815485d56c441f6923c83f9f552a58a85b1fe52e3a1966a990a5bfc54c569a16e3a1f40d24cd666656696659aa9602a3))
(br 127
(br 88
(k 5 7 0x4b692b30978cb1c2163aa92326392d1124bc75527524a5983ecd55299)
(k 7 12 0x2a44058e53552a515299080d3480a655214d4754b0123a1ae9aa763cbc2ec9f99891a949f80933818879a6a5ccd8ea30a98e88e9f426d8e4751b81a94c609ac6d666387d54c44599522a4fa56a04466064649ca329b6384fc9a9b54a969a31c8e8a38cc0c9a8bb32e3aa93a8a9065da5013e86b4e93e59cd40ee51d363246469c94cb8ec0d32f7))
(br 136
(k 7 14 0x4cd2b10d5198eb121abb04f53258cfd5227abb27eb1868b163bec4ac3f9f4ad58842cf49eaec2467d43843ccd23a483ea1e571511d4289b2645da3695a1cfab15493363c3c8d8a52668d8cb2ee1e7d04f4da3fc8d334d88794336c8d767dcfd52092cfd3723091a161e9ac6d664bc2a65e4f8ff1b0be3f91b26d3f33868878ad43ccc9bbed8ef7)
(br 123
(k 7 10 0x8193e1e58e54a9434c792967220681085a6c36322141349d8ca044fce241a95525126a1bd3609e37a6d022c50a1e4819f71912f4daa54a63032e66494a79fc66060bb32e1f354fc3793f03549d43ea1e9f93e5993321e99a0e1a29c5f0da51a7e0699)
(k 7 12 0x46c4be36a917658c3458b1c1768aa7aa931cf20c64cc3499b1d46236b331c2c9122476917653d4533454faa958c3c266020f220253996ab9ad527507936a1e999e84fccc264759e87d176670f5188c98e8f047cce3225d534f09b998b73f0a99e9962671992c3d6303))))))
(br 130
(br 86
(k 7 12 0x3f60663ca463bdc3dd668b8f763829d36699fb3d0936993698bde065920621eb308ea6e7244a13039e84ae1e9314ec70d61373f5d8872254e2729b256d349c0e5231c424a54d9a698c0dee6d0d3498f7475121a6f75cc3424c5da8449b2e56246bb8387f24c5da8424e1ecb8983f64b2905d94f234d9fb3d8190348deef9)
(br 78
(k 7 10 0x93434839ee16f1311e41c1e7aa10f90b989c365a404bb21e89be54265a2c2e491a0e86c065a256b94991520283cd50d65a7c3f429e563e6cb0f50849e268d9fcfd9684fc9d073fc3fbdc8a8651c45cbf4404e2404ff559a9230e23fd7e1b0f65acc86836cc5120db310f90e26d4dc96520932cce422d7653a8429cda27d465be1e891fab99e8a324693a4a869b5ef03)
(br 82
(k 6 11 0x1b5270307c8f94a4da9b81bdc81836c958e31e2a21ef940c95b1d4e40cf95d892c0cf9136c77ba84256c720e9f9a9137c9eeb91728b93563c040ee4dc0dee2e6030d)
(k 7 13 0x49acdee0a324e266d27c3fa1eb30f72ecda4f915206f759cc51244c44d8e13695c96072920663bdc22d1381aed420fe4d526b312644cfe9f10f45aec4c53d8193141d8ef75c887acd178083f99649a1f011125caec1125cc463613e2fa24b981bde1a8d))))
(br 126
(br 82
(k 7 11 0x4a60627e2ea74548189f8bc0488849976a914ec77f85da025d8bcbc5687c90d8bccc2334b21e9b99c0d3a1175c95a938a90d21ef907d2b692929731721e1c5252e69f035d8a7c0c26a6581c5e02a321a4f88690d8bcb495865a5c0d3a43c5c97487a5f0d5d854c74f91f2a18a90321a8ec5e0313)
(br 78
(k 7 10 0x4945cc5657132324ce4a9a8a949627031354ad5224a8cc0d46206994951589bfc2e66a475254d65a1d51d08b438bb35508b926c8e832c066a53d4b92a8c92c4e07171491724d5432b87821f2b49942871a6a38393515f2528bd2d0e51c960613f3d4cc3a90e50c5626f9)
(k 7 11 0x1350cb51c942a47facd964457231cb316654a843ecff44e9a8bae527151254d60612681cd62f011420a38e8a37fc9438a025ccd606869034442e6964066a8ac5c44d425cbfd52bb2061f28b94b819cc87b2e4a21c92a0432d0394881a1ecb7c9d54e23a45d0394a348e9292271d819292071d8b9d41bc819290743d133abe5760a92cd2665ca463a2e59c740ea9332e1e19624cb67589be47dc462aad)))
(br 86
(br 138
(k 7 11 0xfb2273f4ac0d693468524fe8d252f72c5662cca163bfc43dee4390f59891bdd073ed8e18efb10e0ba8754c3e571118e4694a21ca30b62cd26b1a48a910e979468d294b196949494aeaab2f5662317123518ab9265099645c0fe5daca1e232b8782164b237b9271630f31c43d2624d4265a8df616c8798e3f89f2dd5c878754f9573fa4c438c6126a93aa8424e1e10f3fd164f994793fb2e26f9)
(br 146
(br 88
(k 7 13 0x21e479331b457d4f4d96c9d37894c3c8f21e878893f4dd3323269ca5ff0320687849c3e2213646ca5feb3088a8d1a43894c451ec710f23e06296221133fd77490a38cc468e24c87c4449c0e5317146498c747831a3e4e13f84becff11132cca274b71345c24df7273f87faec4786d378a394c0c839ff3326ea193f1dd11918ff99bdd36f9)
(br 123
(k 7 12 0x40c21a9311acb23213f9ca4ebe4653b03288c709f278a927e99c653b033ac7423566638205364fd4946bfe07290b91e45daa51a40cb311ac79485da350f111234d9261fe9309fa5937034e84090352a6c37a4e5227e94d2ca5d1c0cb094090337d7c3f93f4d977234384fa1443a849305b4cca38ca4f0320627b2ceaf9)
(br 93
(k 6 9 0x127294750d14152a522965b170a58b9130a93a9033d8e87fa46a344e53030554687952c4420e759e90e26691bfd46247191fc3aaa626f9)
(k 7 10 0x40c52e0687a1c65c4c52e063fdf2a3226226519d60612643aa46588728e068194850a8c43947031028388cc0d0e3fd462075f16e27337ca7424ccb1461b449aa44669a819ec0e3a32c5494a2a47fc65030394879296223fc32e531313f49e2609b9f85ba7c652781cf5f2a7))))
(br 134
(k 6 10 0x7f58c448888713b137c8534cb8c9442f97311266f97b8893e47cc24469a71d58a1434d515d88bc640fe5b8bbe5622e4a6c0cf9445eea5)
(br 82
(k 6 7 0xbb2c65b171195884da85117bb1c899299892916219dee818cc0c5888c96c7bcdcea8b8934de52f9)
(k 7 11 0x10f7dbe413ecb9e87baa66217665ccc99c3e33030fb3fe561ff2d8b98e43c49bec65c4df21f64254b8ca8c21e369bd4e29cb62aea94ecf47c90243c9f549a71381d548782d9d6060b7030f30f7c837c0c409e4409f3139990311ec71fe81a1eb32aa16d27b0863a3c938cbe56244c4daa42c69a3ab1c2a51a267192893d4c4eb031571d54d8cbe5ee85)))))
(br 82
(br 134
(k 7 11 0x9b99bdc9791993a1e4cbec2027bae539af80fcfaa9a68f74cc0c3ed62899ee4cbe44bd7623cfb0d254c4d620eea7ae4978fe992321dd734d7bc44405154997625e3faee26127150eebb51939464f91517c9528cc4446c639a63fbecbb21e9b3ed256317)
(br 138
(k 7 12 0x26a7ba84b92021194fdff2d1f651d2495c44fa28c87a5e47626445ef3f4ad72a92021521275d4d63244c466274da4bfcfa25313136f750895c74519ef5f146292ff899ef4d5cb1c09b91a9ea3a484dac43fa8d52808795089f0fea922249a8d7317063ac4a344cf7127193e8f721e7da267b9d5175c9130c663bdd42f9)
(br 128
(k 5 7 0xf709b969429ab1d170e22a69a27d358c9361e44daa49f23e9f03)
(br 92
(k 6 9 0x4ad1340c899194ae069d09344552267137ca06bb0c740e4a31c4fd2688a06a93e632226c722692be48dc0ceef7)
(k 7 10 0x9b7baa4898937bbe494894a6def030a9126f95d89d29c3fd46bb81826eaea92aef913f4cd37037bc64639f28894f4e43ba562c537334a41a691bfc6f4dbde062a50f40c7da07470a71529d81ccd291f26394f0772d9373f2965d936ff81bde327d13963a263e47db1d135384a626f95d892a324a5254dc0c18cb6948bb26e4af91374db1deea1)))))
(br 138
(k 7 10 0xa122553134d52b058bec4cd5735ae67e23ab9173354f846a52f744d66ff21e2930f438b94349328444a7c8151854a130d405631721a2927f2870f1ee89a5757126a33e8abc4cf722655e1e870d249a8d72233134cc2e9ee44d2b43c3c89a8d42f9)
(k 6 10 0x13733266f708f4cbec153133dc7ba6648ebf0f289133dd0f4cb2c58891937252890f4cc0c234b19a899cd65b1710f10f07107999077bc95262267f43c8988783ccc99bdd0af9)))))))
(br 130
(br 123
(k 6 9 0x292bb56a0ec70b332e4b0312265a2227cf99191b32e072714a0ff4ec6c4eb2d6632df34324622d1127e91c9606d3)
(br 128
(k 6 7 0x4d50d10790a1a63cb487a2e22cd343e1a8d1219690d65851d2d1b236cb4f88dc1c7f87f87b2d669d)
(br 138
(k 7 11 0x10f45c18e8d8887f6587b19ccb1fcbb2223f92665acc4291a5d94949b1dfb2b0ada766a13e9d958196a4bf5162358e31da72b4984e9fa56c841cd1ac75dc1c24dfa574839965b9fb49598d3042cae92fd63822d0ab732ca4a7e93bf5f313)
(k 7 11 0x83b4c25e7e1fe47033e40b732d270f26a46c2274b32c0d6e24a91c0c32c3d967f4eacc10b1b0fd2de1e16e7ed26369d5988d96e7ea7c46cb73f53ab381a9c41da643c7ec1df2125afa34569fed33f606bb))))
(br 126
(br 124
(k 7 10 0xa325655a1469a9444c43c0c89b4d0b3d20640c4292622c45a5e069945c8791341d164d6568799a749984ecd493444bf959fe165a3a1c69aaca10bf45a5622d2b51d0e9332e271513d92a2a26b073fd0f22b1726b034e87f1472674f81a2e53e0f2122e43c7f4cc4d4abb)
(br 136
(k 5 8 0x25ca526a0d343c0c43cff8dacd0b3d2ec4397e2425fcd45fcadf715)
(br 142
(k 7 9 0x40c9d2ec81a6b0125e4fd2b89c54274a32fc5fcd606206bb14b4d6069d3284ec0d0a99093265174e92116549aa4a8a5ac75d9134aca10a28ba4e2a2369f31c97a431345e022742635163a6abb05fd3e629ac0606a5)
(k 7 11 0x9d05f95983c0d3a2ec83a75014548aa032f46cd499a028a845a069d07f96aed01456b22069d2a2bb45481c066aa510a2a44b6568ba4333049c1e671552823681c952b11b51a43075d849c1e2aa51034e9035da666aff))))
(br 86
(br 138
(br 124
(k 6 13 0xa6bec3183fc4cfb43cb618c58d347da1e7ba1cde55a14939521fca9a188b4381ee89a2caa5b86554944464a19fd16549d69a8ba4c31d512dca97dc448783aa2dee44c4de269f43c3a8c655bfd46cb)
(k 7 9 0x24c58c842369ac710e34d625285193ea52c5271727e958f763836b1c8b91aa996895a2e4fd174aceaa9499971d1a65592f48497a362e4f92b3dc95a1c87a5f175485b112d308969a9445d623ed0e7ba358f11))
(br 146
(br 124
(k 7 11 0x10344c81cf4819233fc49c4c5ae7aa5a262dc0e669d20613a7f51896bed3363ac41be2644cb64643aaa5264f606bb093245764f98e4cc2767ea5c4d1612645a764e0af97f6589a228b2eccba189322c87126659d552f7)
(k 7 10 0x6598e81a647ba943688563ac440d4a4b50358c5c3de1a14e7b926a931eae2c4f76586989991cf449ac43d8999194a2c4dabb27e57d4a2649f91bdc9987b1b67e13e75266469d81c749194a40e7a41c55c8ca57b8a934c9920663a34a55d8d314a2dcd336c0c3ecf73f91e51e2e2350e1ec6d4cb1d6311))
(k 7 13 0xb1176a50a50f737a160ef911a31cd3588bb1a6f72c54b1115229cbb2c4da126bb7c8588ff5dcb4cb0bb8dc0c0f765c3465be626484f931df63dc7ca4ccb7f891a749fa631b81d94ea02f912755498e2adf2a709faa50d40cc73e4eaf7206275f228c7ca3d8eb142888a06c7103319a628c8f63ac42acee4f91611186a068b698469a66b222fb2228b63bdc7c8c78888b4987f11ac781aed4b1d)))
(br 82
(br 138
(br 136
(k 6 10 0x3dc2ee670713f28cf74d4d363bec5f9f611ac72a61f2b1fe839465f8f94fdeeab18e978b7908d35f88d9a696bed4717)
(k 7 12 0x28c8e9f23ee2eb70a39a92d8bc1c8b8c709369c85178382a4d33545c2a469b1dfe8ba4d462856f4d0b3a48a363851a4e4228451a4e2e34cb7126a37cc947b9f6958b71564591b117079a883d7c8dd34ab9faa48dacc5360ec77f83fd133debe55c95f24bca7a565fc951b1464cda663c1e2e85))
(br 134
(k 7 9 0x1ef2f0774ac4eafe4a0b65f9d45fa66370317e899ee2ec4b4c669ac4f783be48d9764bd1b41e6620f332ee5b1722618e69a146d08f1fd8e51c5d621471753c3f98e909633f4bd7617663a649f8ab83a3697a14998a9a092f69a8def11)
(br 123
(k 6 9 0xfb18c54a427caac81c6c46c22da64ec96064644ec95f211719116d363a644445597e85549a64cd134dd257c8bb3ec44d767dc647f8bed36391914f8dcc4a7c9606a3)
(k 7 11 0x31a2ef91fe445f6c7233030265269d9289318f5717e4862695cb5fe878c72c6224c5110a7d2d2b2fd3b2581ccc55888be5030fec74c88ba4c43e22f921e1e489888ff96b1c98a4a8c9194c525a7c0d46bb1f68b8c75084cb1c4c93329a4cc6d6f21968bf53c5fa64a5a9e5fc960701))))
(k 7 10 0x1664ce0e932147da262142fceb1b1315fc96061449290a990f79889f919d5971d12b2fe4a043cd469c96669307ba2e668583be4214cba68f759a6a588429d495d363a096d2d6e8d2c443c8b2cd1a43d62858b9271fcd30bf3f88b45da6a30fb44e9a44cfb439258baddf315)))))))))
(br 124
(br 98
(br 85
(br 101
(br 127
(k 7 10 0xfb4244ad4e4652b49b3495a2666bdc918933de268f8673de4a7d847eaea5c8d4384a8c52e26213354964643d1558d5115a66c26862268f9f4fb22a0faa358e432522698a4af79db1c4949ea4a6b9187d15d8a8791ee4d9267d90c9676d3)
(br 135
(k 7 11 0x11f29e564ad310a7426573d07d8fa1335a192b899312827723286b1c3f54d4455223c9766cae675f07712653d079ab1c49cacfa1465724df625caf126c737cec5699a25ca3334a921a669e66618e4b947510978aa0a7913dad9115063eaf3e89718e4b9e54e334336864e4fb0507154c361323)
(k 7 10 0x84a7c3c8aba7e12a32423f512af0a71f443c255ac72226386693d1599bec5052b3792310d094f9414cc48e129f51851d05332666f26684a7d8e24695933a79bda627655e466b18e7e94690c7d5f07028d219ed4e26135434df1f2262a61b5f998435524bc7c90abe562265491f44c88903253eabc486a6699258990d999be76f7)))
(br 125
(br 81
(k 6 8 0x1173fc57c8c5bc6b63cec4d49ca6a939dc3c568692fc4367292abcd60ad87ced1749c9c9da224ed11879070773595b2515a84c45ff33)
(k 7 11 0x90a5c3353d7fccc8699ac72bc9e840cf59b0f12e5798e7b21a1332ed431327715a19274cc9faec4294350b1e4a2429702ccfe42bb1ff3319b0f22a9292599b1e22ad24e878ad63873359761ff3f16d45cff9fc842b6da9dc3d2613f112833b27a66bfe670719a43d16143214cc99c3d7629489b3449c3d5eb7))
(br 137
(br 126
(br 143
(k 6 10 0x951f4a707d5489f5094ca9a2ebf18e5192e31cbb0b69d4089f1bd42ad13e2bc7fa8d3313faac846395e1a47d29547398ba2410e79126676384a99d760ce5b4b879518715789cc5c3eab298d7d3ad1)
(k 7 13 0xa518e699bc31cd33796e8518e5b94aa10deaf1179f98f1122234d0a16e5290325344a8c5d5e6b09dc3d162852b68a4a5462ebb0c744895c3d273795328caf31e4a49d3f2761e4712b695a4e89a0c3d1649c93abd3f3fda249c63cfd518ba4c43e5631cafa2e4e12e69a14c79fa9c1435f2770f1429f13effa5845a4c5953aa13784ed11afa2e8f2770f1462244094da69f0d325d120a6d34fbfd0b33))
(br 146
(br 81
(k 6 9 0x15d54c9f1fe5793e7bc6447e96939eebf12a5291f468a54eb444589f8493a7bab42347d8f8ff2b445a76ca2bc6895b1f9c863bfdee67)
(k 7 12 0x102ad0a59b53347aa424d3a939ee49cf79089da235f99a2c9f97e10e33bfc1b4e2bf838ff47c90841a849336cfd6e17f0d0c284a347b8de6d4784691e4cc52c8516a109c9b5423893140a4d5abb22246511212a14788f266ff42b4c46840d7d1e1024f9f4ae9028d16eae093a9c1cb790abc4989f2bd1a4288d22c4389f45a8427e623ea155ac7))
(br 136
(k 6 8 0x47d0914e84d5c53c8427e762e440b347b9a67d7f92b12e699469f0be8bafccc27f2b53a2e08bada9b1708f6988f4b8d3518ad23c5f45d7e670d)
(br 131
(k 6 10 0x2255a932bc87a42851657fa77332ae43c35abea7091175d9424a48baed5e15a38a2c6f28c1bce2c7262d145d2705)
(k 7 11 0x24d168492313f053e8932bc8fc362e890af23e9386b4443d169f9413460a31d3345c52a664285f2fc6f49a2d094489711ac727a50aec4263ea39188bc34a11574848f9f9094ee1e930931471786c7e72ad1264293a458ff0d14255a9c9174fe9aa127a9cc7d7649d5743cff13a84a84852731f5189fa4e8b45cd11099e90d68ce55eb7)))))
(br 105
(k 7 11 0x4344350513b3ec8d1f25092cec92c8d3e48d1f11051c5449c844da22f70f73e9472307d479464f6124f6233392bfc88917285113880718693b23aba14de2232b14288c8d1e48c4987ec8435c96ae4f623337f8909fb2b0d1408d6485772345d5f07)
(br 145
(br 131
(k 7 12 0x2bc7b95f6d1ee1ee718f909429090e2d157b344285d9a2950af68b3499bdce20e2d151a740b94295b0f28e82223413fe673d18e578c78b88fd44af68c14504e22b487a1c4b9765187963a1e71a88a323f3343d3a2971f8489d21252e827157c34ab9461c509638c72aea97b851d2c3ed5d5f25)
(k 6 9 0x27a4263f0f22a14f3d23f1587ab414e688fb3d878f745e0b3908f95823d2ea7146479f423cfa53bde7a86c446394615747abcc728c2ae889b51e51aa5ef25))
(k 7 10 0x87c44127257f89322a3891153d0e1ead0cd2991e24dfefd23e7e8734a97221e7e8da8f21a7e9c5270721298849c35435694d5b91f4edfa10f0927a84b362217c9a91184a3e0e27b07256243178fbf41e49d90c947e95a4267a27a8166c45ff33))))))
(br 91
(br 125
(br 134
(k 5 7 0x4bc4dd2f51d2c45d260ef4945d472724e54d5b97c3c444cb2889f1fc6321d2733)
(br 138
(k 6 11 0x4cc45d0645d270f10f49a748790f49a2c91a1e43cff99aec13f1926d3d2fe4a2169aa3051c9d37a689314d9ba8d238babc8795ecb21e91909212a33049e95a43a2e6711)
(br 146
(k 7 10 0x22e7f0a745ccc2fcda27e670311749893999214cc7f81a748b88ba0f6d20f093fa5e127337faec276423f926949414862eaf129849fe44d0997a2e24e89a2e84d2499c444eabcd642488a127f1091269d28a2e9f2fe8ea3)
(k 7 10 0x9ba670315ecb24620642bb20622622a304986b51c9e32112cd90d3491a062132f87897c644095a2059b1199820516cd9098c518cb103115d885284a9a5e931771187a1c4be1e4842be430343eda1b49d0af93a06a32a665c3e1329))))
(br 129
(br 130
(k 7 10 0x22c50d165d9972914b6694b518a74d89fa1f6b459963450945d0f4fd77311a23454614709146d13d8fd4d89ebf4849099ea43435d8cd0ad1b67b0965c7c4d9769b822ccb3f9775f48e7a28c519ec7e95e5193a9b143afa46bb13657b2e3f25)
(br 146
(k 7 12 0x1ec204ae8fa66a6a6c9bb2c9e879296ba5689bb2c9ba66579469b28699a2c48536518814aaeebe0ad45cce9a630af274a34d9215dc5c419463444c5a2a3a59333f4af274a5a8d3627e2757f6b22f4b458fd65847d099ea5460a124ea8cafc4d7729)
(k 7 11 0x2ec9b1766f2321e662a70f65d9964da4f091361365d94719a6b441b4cd2b63229c8b908bb3444d977092428baf931226d14ce9a63016e3f6b0ab9e59acb538c129ab6a62a326289aeca188da6b35a213a9ca0ea32975732e13290de6892126290a3ea723226e3ed111620d773331843cce4997e8b11fb58cd65a9e5228c107474cca78c9394ce268b252999214a5398fa6c0df13999139caee2efd)))
(br 101
(k 6 9 0x22d072660c682a6e1253c3c1e50922e1e43d132268d53887a2c8906f8794e43d1679568551e50917589a13052466350aec8789f4942153e07f318d73d4ac24aca2e26af)
(br 93
(k 7 11 0x11f14a668832b48bc361245e630f111438a24989ec7c9ea8493318485fb1f8bbfc1467a4260a21268c16624be1a424d14960e285fe47c86c462f23043b451a4a840ab53a1c487274d222443a9a8d8888922e9522e17c7f6891a87ab447a75264943fc2452d538792f82a2c3f52ad112553682909fb175789354cb389d5367f052962b64229a7f28e0a7ec5d4313)
(k 6 10 0x214af15f4b14e26f3d2fe1225e8f91f9b97f6b689092129f938bf15e4f97f0917e4f9295789f8fb46967b21e43c174631a52a44afd262bf332fe2245c8b9e438a355e8b)))))
(br 79
(br 101
(br 129
(k 7 11 0x4f4334de1c4fb352569b81f66e3eebea7cf6461747d92145cf4484fb35a398c2328f96d3766a4a2b333267114c5257e895a631347c51952ff29eae8a347c8e7a7513189866a9c54a2e321528b29c7d9087d29dff4d07d29e564c6268f925182a723e929f64705)
(br 137
(br 105
(k 6 10 0x1f4fb48c45443b789ea2a6d31d4e0a625a1e672f1255887d54bfc4955e4cc4ac94cd58858d344ce568d272566af3d3f4cd53892d34a5a433d548b12a429a24fb47)
(k 7 11 0x10e3592691c244849ec7cfa48e4a26f2384abc17254d1d164958215b1f8491f48c27305a085b4864b4757d2c8aa6e4549bd467626292d1c1174d8aa132f22a92921495f73bb79412bc48d4ec1043ab48991c26ae24a91a76af14792b044c525a3a2e96c712e639522182a5fa92a5e754ed1621e1221c929d54d29a25d0f2f116af9f64bced8333))
(k 7 10 0x8fa4aa32125790963c8c6393b458c737a464f460972cd4b85c91660a5dfb331822b54b8487d4948aa4b236388a8b10faa99dc95a6ff09d919213254365ea3a58485473b21b2363854c84849154f6433709ccf6228c94b86a432f6992f2124bd3b8c94d29f3b8ad5666fb)))
(br 125
(br 81
(k 7 11 0x13b4997c251911aa68d14ec1c97a67112425263215f2f4e6260eb2784897ce434cfb211093595a3fe273388cf424e4e45e7229699a4f3b2be0e4246921449d0969a4ca59a6af97869cce230d13a1a51a0af56cdd2327a56cce23150772fe7614b1757a0626f3b4bc81a97174992f277274dc9ec0cd6223090277172d9c582a55694d232294ee2957f491724e8a51a5821f4a569cec9ea2a99c468f25)
(k 7 11 0x2bc69ac425e664fc43ccda72f13d8187f0fb21579474bd212427f699471b50d639ec222938984ee268b11657a4e4a2270d18f1118f253d8446668b12699a5caf97ab491a2644cc78aa7a34c4f6267f089a465ba3b1e4a5353b29ab19990d13b49c9469a4649527899fc5fb1cf612693a2c9eb4ca6a7688cce5ec124631c9513d496768b9989292b3d8188b25c7f097254e24eccc8bc852707))
(br 129
(br 81
(k 6 10 0x44e7635b04a58609467613b3b5fc942329ca4ac12d8d7171ee3d9171ef25359f4939392270749697092328991944ed64949ca4b4b8b9171119e95a5fc4d1941c46a0e568c15fc96768b)
(k 7 12 0x53b4d3b14e69bf49dab4494a720b0924b172d87bced0928e82a9da64e499c4499a2efd0f7638a6bfc30ced176086f1f553254d89cc4d194447bc9446511496768bccc829059d8a8a4e33667194962efd45a3c8291314d9aa0aa726a4ae7b0960895b3484cf6222268b182249fea77e94d48c34c8bb79262bcfa2276f1f5ef3b929ec37a1209d37c96761ae2e495364645cc851324a495fb3b1337ec5d1707))
(br 105
(br 137
(k 7 12 0x43443cf48b0b616e764594c4291617ea12bc8529bf4429064453b45855d0a1fd432b08bdad4251e228b08b3490a4553d3f5433b29b04215110a992cecb61faa10c71114231d833b45a3c0f768a0c891f47f2142736f4ce2e2fe4a11a449a44491a71215a25b9d84cd256090b3b0a9a3c4516a316228cc134892ac50a047afe4a6d3f5424252525ea39477eb455e7b)
(k 7 10 0x2a44542fca592c3676a30a197a66466464354d4165649492c54295a22964b0d9db04137259185f8fb259dc441177ed2c7e9833b8c8a491199a6c17ec1298a9478535184eb043eac4f61535d4dcee4aff))
(br 69
(k 6 9 0xfb6b20b4ba3892dae2eaf125534ea24b4b82905979498ba4ca39ee45e4e27b3757e67110bfb7816e4b474de9657e662fdef3b)
(br 157
(k 7 10 0x544af17e11a3ab04af3dcb72522e4e9ee4955e17e691fa999192fe4a5b609848b8ada08fd4e6ba1a53a57911455257b9f42ae5b4e85b2fdee1125b5789d0ba950a4c550d494e2a50b68d125469a582d1)
(k 7 10 0x2bc579f4d117e274af3dcfa48c93d7c49c145697e97dae124bd232124e91f60931a6dac91bdda27b13a60868a750927a9ca4a68b04b62743dc250a344ff1d484c144e5252dc5d2641d39494494b7170f635c8d5f4b)))))))
(br 88
(br 101
(br 127
(k 7 11 0x3eaa4cd1ee1099ec0cde40d82242aec95a69b0cd87884cf49ab04cd81894a358ea70cd7da4a11f9e9d46695b2984a8c34df60eea3212d324ac794a4c8999a4950924a77518fb0933691a26cfb25698fb1f73512656c958e87)
(br 73
(k 6 9 0x99a9684a8c1be8e8fa5ec70de1f533425461bd8e0c737cbda7071333f93b4dc9d86d484df2f69bec7da528490982851bee770f)
(k 7 11 0x6d14ecd0f73ee42af34cc71093f9a663840d4f590b67d5784793d5489b23d9b03152424cd4d9090c6cd53c3c8394ed308d53b1c2ae87a561a18d1a26d9a4d4948c7150fe63c95053eabcdf23123247331254d6470914e99a131325efb518959fc51cbc998fe51c1c28e5efb6988fa8cfb6393314e99b3490813e56a736b4cc728c6998e0fb2551cedee87)))
(br 125
(br 81
(k 7 9 0x206879fc0ef5f578579de5e7b04a5118493e5e4461e87129a393b15b371a7398b8d3978634ed178795e930852529a8859db1c9ea4a772b8ad0779ea144ce8e56c9451da711438a1a97294ec929dc92c5d26ff)
(k 7 10 0x97126d331c4be42af12e638ff0933fced2f6987557c445787b21d07698af41d2685206498a724d2e63ab44b88195f2321e3fc5c92bfd3641c8a90f9eca499a1e1a67f43e6e24b694cd0f2dcec435153fc5cb4a66878bfa388a9a67f8b90f97d3526c1))
(br 105
(k 7 10 0x24c92a2e95a1c24c9b929ec4f50d84844d0f0915e1b5364a497c1527253dc1c4a8839bcff257094b843cad4e3fc7fa2f1140d3612f84a4a8bc1c425171f48d92bfd26c125e4bcaf89897c249790e49c960e8b93d15d9dc95fea3)
(k 7 11 0x22e9795e9322e7f86095f25424ff0ca7f8d71749d2c51d11294933183ea4cff92849d44af02dce61a653fe2f3b1093dcaf319ec1bc7f484f64962e4452505b92b05fe495171099e89d9ee4aff51830656a742415f2b3fd4e28cff84cf420ec7304af378608fb3b7fc942b484b068f0509b92c5d2703))))
(br 125
(br 134
(k 6 7 0x2224989357ab44bcc651c87a4c5d9272f8bb0434d338895e43d3349c1c4e62e4385fd1c43e6aa5cec49539a5c5d26a3)
(br 138
(k 6 9 0x28d8f3b09b28c45b1e76ad13663a76578935f8af568af51c9434cc73d93717f3b26f1748d462bc63a1cbf28d5b11)
(k 7 11 0x2bccd24263899a1c5793a9338c1c878af9784ea4c4ec0caf83a22a306395e8d04862e7149a760e13624e0e951a6276672f18f131361b49d49afd8252c7fa343d9268ba74a597e2fc5f9fe8b9dd3b4725e1fc49afcaf8b9ff5d5189b2fc27eff49a2281aec45c873f8a17f97ec70f2a31174594649abd5b25)))
(br 105
(br 126
(k 6 11 0x28422d0f2f01be8f2549c1d0306741cfe4187f14f33a9cc745946224a1438af40cde2070749c5ca09134466626c9329e8c98e4dced03928495073f90ebb2764393b37a6c83a4e2eff)
(k 7 10 0x31e325fc4d033fc8692657a723fc932be4aa31154367624aa18991517e4d9424cd27257f88ccd4368bfab98e7bc9606c125651c5f936ff929258b92b66899a1c97bdc28ea31786c44908d14e9114394710331a2e43a348ba0657a764a0d149a468babe0a2671722eaf24e1b07))
(br 129
(br 126
(k 7 10 0x12524a6f1194ad4f470668cd31a9e324ee429892129e522ec9b4ec5f9472992bfc226529d97654d3b4d853a2c2d97e41aec839465f91e9b318495823391e83a6c4a5393294e4ed331133933aecde136ac894afc45c66ba5d1210ca2edff19aea24928a328489b6ce52717)
(k 7 11 0x5f99a4a63e3fc49d5e32c10ff66c450711722f395693522f3960c142b85fc1cde1eca39194b272a5a8c2b5762b53626d4b51c7e2e2fc1ee6d2ba5b608bf4ea429b09b2fd8226c9097e9356aecae83ed749d5f95a1835d4da8dff25))
(br 93
(br 139
(k 7 10 0x4344e913ae9338a91343e0a4bc99c1e1ac10869be6648d333185095e6f21e261b482a265fa84369c48949ab41de7618c4e456c94b6878f90d8881963e7fd2d0f2fd26a310f31838c3d2647ca116c8fa0ca49218f9be662a28fa1ca58534197e931395465e13a81298a8a82a4a24b7a6739339be26fd)
(k 7 11 0x1434cca39d84365f3349c3c4952651d2f25e43e768799c1c8f8fd3784d4450e47c8f9fcbf106a931c31dfa6f1078786fa382255a6f97a2d27130a39287b5385095f2f21e7bd0c8aa32277439294387b04df23095cce22838c14462a29c47cc64ad1f44cdf337e818c879987b20c6f21e26672a421e26bf0c615b1337a4e4aff))
(k 7 12 0x9d90d4b1fe4ed0ec718e31a6692856a1c894cc2b50f4b8b91768c7ca58c79da3e18dfe2fd2522cd13d9a490a72106d13dabc52ea63198e1b443d1f9d98c7f8d63f5259db1cfa089194239f4bf63cec47c658688f994bf0658f97e7f96dfa47d4192d2e2e4bc43525a5c5c47c7f2fd8224a5b57ceda220f4b4bc63925a5abc52cc79dc3d1693)))))))))
(br 102
(br 88
(br 134
(br 125
(k 7 12 0x45c4d94669cec34e5e5ba4c43b2c26c7f34caf8389b34e2234d9675155196638c88b91749d44fe1270f2bc32a8d6e4bd3b12657d6f3369a1487a8e21c9698c99978215569d1466990a878384394f55cccc7063a0d0e21d5649cfcaf10ed3888c71fd0f2bcd365cd420e97cb50e5b92f4985d946631fc96ade8ea5)
(k 7 12 0x9cacc60a324cd6ebb2724ce6a4ed338c96ecb15e429174252b5989aa2e84c8c319365b93b45cab2dcef335d90945c3b8b725cab42ccda658c4d6564d6470908a2ec7f34d0f3365c1c838995d93526b3b0879accd9610b0714997a76c10a797b2da6f715628d6624c4152628e2f391268bc4452d334f926cb3f832a8c57b2c1962ebb5b8c12dc1f53ecb4441969f99cbca8c5da713))
(br 92
(br 130
(k 5 8 0x32c69c4ca78bb8bc1c65a0ef70ab2ecc697a0e24c8d133356584cb2d6f1f)
(br 154
(k 7 9 0x34c212a331bec5d95634dfe4ec4cd1d3312629cb669cae062ac58666534ac96a7e2ac69a1e67197dc4431cd34ca122563fe7a3fe32998184cc7c84cce1e14c8ea4287a24a3c65f6cb196819a634cab166cb15191a06bba786992f3d1a74784823c9943aec4393ecb12eab9984bccc438a38cd1df707)
(k 7 10 0x2b465cf444557272264f62228f3d83b4c7fa0616e69cce2609331b4df68c91f3ed19968d31a7071670f0b724e1253c0c32e062accb246d383909157270af31adc9994ed389d967a851f62131343c2a3438e863d0e5aff658bb3ec5d92d2bdf72f21e999f6cb8c8ff45d1312f89b2da634c598af4bda6132d34cd971313396bed6f55)))
(br 86
(br 130
(k 6 8 0x10945d6645d772b1322929b2de1e24c7f7bb2c53a4229c65c7e9303109127173f884b2c84aed6f13)
(br 82
(k 5 8 0x26cbb049aee2681c5ca713760bec40c1be92bb8b9f72d)
(k 7 9 0xbb40c207439eb2c2ed039e997070cb3fc4c24696d0c55c9e7afb0b753927545f640ccb8c8f71571f45d1996865ccc40d0f65c2416ecb81a9c2de6e2de26538b72267f65bee7a8507fc7d074ad764642de67072864ce324cd6f0f658b32ec196869332c9990a17655498a74cd97191965dade260c728e333b4b48ea5a43d6e25ebb4cc49a670f1fec78cb2df755)))
(br 140
(br 154
(k 6 9 0x25a6995efb1324cc9f88769d1df70714e214af3dc639547fb4d322bd474cdf6cb166222f741da627cff14fa3a673b1a641c1c9b90653b060641c9fc44838d388ccc16c9351d1df67d)
(k 7 11 0x29c5389fa1e937d831a1efb65a243fd4634d13838839f7473fd9620ed30d35bbec53a663fc9318f474cdf6cb428af28c83b4c2bdf669a14fa182bb34c9dbec9dc4c27e0e8790f539331fea317669a1e937db2ccb5516e3ee220d38898317266fb968fb1f6b722e7dc1d12a5))
(k 7 10 0x133072127d8d34cb2c838935b8ff41d1343cd3659945189b2ec57b4c40caf7da8c28c9741a2669a660e26c28d338392381a1f3534d96750424c7135196618df643c2cc9f7f9fd9644da644ca71ac8494e40d0f34d32cb2423692131bed6e85)))))
(br 82
(br 93
(br 86
(br 126
(k 6 9 0x43926751194362e21c93999c44a4aba48de2bd168124417c714995e990932bcde29c1bcce57c5cb689)
(k 7 12 0x1268bc4c8bc1c498a8c0d1f8b86f41cfb9684c94f1f48c4863f178291340cfb45c546066f22f1f20e7dcb4e3430b6264a7439263ec87a3e7dd0c7dcbcde9b09724ce24bd122261a26491224999f67196c64539118b91f4447fcb6660ff99cb5f60ef1f444484deaf89911165878fb2d896d94244ee8937d0e06b7))
(br 134
(k 7 11 0xfb4648b89b4b65ea31363d9461a7133ed1738c442670f44e76918d3978d38bb045793b23eab1332f45e26fd096c8d321dcab998772adf61fcd31dc919a655abe2f0711143d179990745e46106449472d4cdf611f44c5e26b7)
(br 140
(k 6 11 0x3043fd173ee8e8f8c12dc9ac1e662768bc0c9ad1c81c7c83a5e5596f33a7a4625a997b9c48b9f618d3243d3306f819f72d5b9172647d96d4ccd60e286a3a9c8b1034eea234c5b1be93174cdfa89)
(k 7 10 0x44c4598e9322e3ee5ea3081a64fb43831cb62f070c621f43818fb45c8bc14eeb70938989323eb781bf445e0e1830f2567dc447dc1e6a266ff43d0744c2dcab53c7c95a5244a73177e8a309981a5ab7090cb5323ed171f68b9c4ef0721e24cb781bf66295))))
(br 123
(k 6 10 0x599562cc83c0e5a2cd0382ab497a2208b88a0f0334e5a2ac899ac642ae26276c169c348194341d660931273b86b05a6d1)
(br 143
(k 7 11 0x18ea721e31ca59a2a314e275a30f91acc45cd1568a5c5dfa5b83055a16c5f8b6fd44c5c44a645b9518682da4e0ad1518fd28cb7254ad09d5196ed155c4c7e96e16d4650c328b3448bf4a95afd49a5614eb704494f198bbf42db2d8bc1d3703)
(k 7 10 0x69c348e90745e5a9ab4481a5a4b61ab71a62b556ab87db05262b49ac64558b77dc36221a28cb044dade06a7126296b73f60630483bf440dfb314a8fd14eb7304898af40d6e838d314f037ea263240c304b29fa911fa89819190ff0589a4d5a43c57c1c5792682c4c1364994ec12de8683c0da329))))
(br 91
(br 130
(k 7 11 0x24cb5c0ccb0cb819032bccb0ab84a4e26ad226d111743c87cfe06868af32e0e0774ea24a690f4eab4a6b4626bb0af0af8baec94a630f91834696a32ac3f95ecb0569dd3abb898ad3447ea6c287174249929d5a245131124893246a9da2bb1724245d9413fa64a756b2e071f)
(br 74
(br 93
(br 134
(k 5 8 0x1234cc1449399c3d1329e8790f43956fb21e4bd0f7da2699123a8a3e44c8fcceab17)
(br 158
(k 7 9 0x15f8fccc18e3f233fc9fa1e3f47eca48488768d7c3fef21fc5fafa663f0312340cd34c881c8c7fc466640c7fcce130720640e3a15f079092f24721087979ff3388831c752187bec4e8d32bc8b90a52444459a2a9ce523558b0cbd1f5e4459a657c853313)
(k 6 9 0x2071f24640d46909494c434d335599c1c90a220ff518bbec44cfbaa816e8703286fb2731368887aac8f9031712665a66631d21e4ce0e554c140e3e48626fd)))
(br 83
(k 7 12 0x2dd0e06d111f24ccb898cb8789981cc447e0645cab89bf4474892236599c34246cb8790f15743cf6a334c499a68b13f459a6ab0678795f4bda6cb8987fa1e931a6cb11687c45f647d232d62b4fd65ca41e5964da66073d)
(k 7 11 0xa30fd81a6c4c884ace1e0674b6826f0513fc2484a5a998191340d5ecb11d3f60652ccb42465c762614665857a12a355c4c8b937038fa4c44d039e8ab157132128b9174dc0e3e47c43c0c7da0f2d47422c28a6e0641da67d88b20ed355d96669d)))
(br 66
(k 7 12 0x172fb12655c4c83c344c63a3ee1a15645c4c45bed03aa865c3c3d911458d3658d31fe8b55c4c519a623cff45bec243474c51268919485275691948d0e3eccb4cc0e7aa709b87852e2ea38988ba4c4e8994494e9b8189d15e51c4d562bc29d670f0de20d3253c0d971f)
(k 6 9 0x81a3eb910344c9b1971f4990332d4e34481a3ea71029b5da441734b346067d903538792448f93365917899314a53d818cb7da0576ad))))
(br 85
(br 123
(k 6 10 0x49c465a691848ae4ad27a34e1a56a328527a9589c4469a9e11b1334c9ac8e124d4b286f69ae66707038cd61a8c91911927b35428eb0d4895a0ff6992b8ca15055c87fa233d26c7fb4c95cd52acb)
(br 93
(br 74
(k 6 9 0x8fa2e771178fb44102778f92696ab41fe43cf51a4ac95bfc38bee6b110874b51a266631a23b95e719a8ff1dc90abda7071174ecaf83a1e1272b44dfe13255272672be3efd)
(k 7 12 0x2e4869a25cc1c43d2db286f3fc938cab486849a3e996887fa4c40838a4d331f1fe1a31f4cc99a2e276556bf44893220f330912760f0d388fd10623e579d4e248877468af0e2774ec1da226695bfc998eafb21efd23e1c4aa4891a08b2695e993ac1d7335069a648ba3efd688993f57247d5b05))
(k 7 12 0x3f4ad0ad7fb2c10a4ac4493ab46394699a2e415a2fd8990f3fd971f08fc3c2470f44d058fd0d5a1a2af0d1878849a30f91c7d3383a7455e6649863d0e3e10b0f34c7f92631c678fc4dfa2e4ad21a23d1f08b99bfd0f34d723ed1356a149ea56223fc26a91cc5221fa46cf52a27a911fe4f6467956c3d96a7)))
(br 123
(k 6 9 0x8c8ad2548ca6d8222e0f0315a44c9acad232467f232256d19ad5d8248cd183acc0a742c34952268ca1a82b4582d3)
(k 7 11 0x4660669b0408560b4c6098e1474292ac169b2e261ecb92b4fd12b48e7ac109512ac1246ad9eb2e06a70a3918304fe255054694b2bcc17ea8e26234fd09535937078185c89756c4c8190546499bf55a3f43e9325520e81cb5095c84c879919fb0320a469fb1357a240792667aad1fac18187963a9d971f))))))
(br 104
(br 82
(br 138
(k 7 12 0x28e46f792acc609fe24c9d123968c105b47946bf9dbde4ad31660bf49a469d9572509d5c97e578bf49cbd461a4af25e4644b9fe769334d8215ea334cab5bc4c21d8e5b89344cbf6087f1175fa4d46fb)
(br 123
(k 6 9 0x1291fe18e51a6e47030ff94acc25a35c1d2591826e472581896c1d2569c1492a0e1394968e9da8e26087969832f0939297e24a9360ceda70d)
(k 7 12 0x69855b1e26306071d4346990d4954622ea32270d60a740a360a4e0609369bfc5197e30526fb14e5b946286932dc57982519173fd3b255fc0c24d4628d661ff0329c3f95e936096e07f60a4d8f138e857927131254996f0382ca46389d5184ea8d6624f252dc31d5a5baac2260a0b7512bc1c6a2932763a2735124e9d86a8e2613a5683aa2e711264ea6d825b8932dd471d24a24d825bc16071f)))
(br 91
(br 86
(k 7 11 0x9323e7da061f64a6267120621e26fd4a94b3fc5092d2be0f2305b9488f909a1d7d239ec0c4fe9a40c7724d0e9e893284af94c4e4a25a57a1f0712f9e87724d0e4fc9fcf551a6c4c27b3f9286f43e2655c84923438fa47038290f23e579429ec8c5085d144ab49c4c4995e96bee2abb)
(k 7 12 0x8fa2aa31264d94f031138ab4c1139eaee4a1471311f4994f0334c9189fa862648d250de87a7f1347e06bb82a3425b075d896aeda611d4a52643d4e15f1d8aa8cd323a9e90ebb89815f09b587b26e3e931164da9c44d0f21f1fa193f47e4abb8190f41c7f91d4562e3061f1f22e8a899c5e0ed31a62970534cab8a857aae3e24caf0ca55c7c8fa1d771313653889d1c4dccc44a724cd39878b71f5dc0dfa95))
(br 85
(br 86
(k 6 8 0x24c4553ab3226c722647e1e9291f24e2a226285ff2523e87c151a47489c5448e2624dff258c899c1c22e9d89c7c4e8df0f1269989389bfdfabb)
(k 7 11 0x47c2e4a331e3e5dc1c2ed4647c46aee0e95146146bb23ebf83a748991328cc78f824e3ea323eaf34d2a4f51534c1ec678ac4c1471f89afd3a47c82c3c43a26ff1178f8bf8388ac4ca38784cd5792a2b132fdfe9d1398f899c7e0e2573511f2a8714e95e818792b44cabccc8aa2f3b13344ccf1f7fa5576fd))
(k 7 12 0x2e5fa82c1c4955a82bdc28d3a2751520f057bc8c4555e455ee2b446c149d8c1a5bf422f279282dd2c60ccdfa9d2464961af707f18293568bf304874ed3a0afaf885a6dad4b13a1725b49cedfb1551c4c1665fbf43f52a4eb062a7f84eafc86b05eed3126608a3133899469326651a762afb))))
(br 96
(br 82
(br 93
(br 134
(k 7 11 0x4cd230de4bc832fcf706f38c3d273b2465b95e2e5269904ecad134996f051333b92614795a664ce76938392f12549cadee25e931de26870713f86f048e9e955b9fc5b946872d933226fd16e51a0f513b844d6e9512a715788797f3b2a34117e87cad1534d2717)
(br 146
(k 7 12 0x611726f2d90e55c7fcec26dfe6321c51c5e2a8d09b91a6651d177d90382cb47f89cbde0624cea47e2e136a7d74509268f8ff2fe066d94c7414f133dc7fa8c49afce224c8728d055ca7422e2644c9e518651c50e20c875f89dc1c2d97effb2869bfd03a7bf41366f91891a06638b89197e37c0c45a85fe1dc631bc5f8b66d1d44e4f79486f9d8a32fe2e71498a30a78996c37a4c91943378fd5fc0d0ead)
(br 140
(k 6 9 0x1335743c1d5297da2e5b0c29d0c6949139992d25f334a5f64be2e7114e459237dc549d90f28e661fe3b837cee06872fe9efd)
(k 7 10 0x95bec7dcb43fd15999474562e43cff45c81c7c8bc1e9efd04aa2f334ac4be2e99c4e3a2268d0bf8fa0e2fe2e89bf692a122e3ed172d8fb11fa1ac317389172232b44c45c93a1bee2a44ca723e89c5e0a037afc81a1e9f2b44dfaad087cad1f9aa5a4ad1f4d48fcb60a4acfb22e3ecb625f1738d5445d33899f64cd178fd863a45c919ee8bcac45c4c7fa468bbee2ab9))))
(br 105
(br 123
(k 6 8 0x2c29395c740a750ca49b93a998ec640c74dd76764652b276bf1fe4ca6e3a1272b1265fced0382c944ad119784da4cbf1365f9bc4ad264ac95a4a9b439f6770d)
(k 7 10 0x49c65251558984ec4e4a2744fc4d178c849c1c4f93b137e897a76fb10f0745e1b3308ba0e931fa17e9329ce303929031fa938c8ff3ec97c5d072267ea9d43290fda492f23c7f2fc45a4a9f9d87ec6444d162feb61471918ebf9d851c8c3eced37257f8ff25b47147171466395d17e9d4fcec4ed2b5fc45f715))
(br 125
(k 7 10 0xff4e489a9c3f98e1fc9f24c5b51ac42b5462647504998d5ab123228e4a9d998a5a6681c9428d3a538ff49c66531d1273f98e24d4609b25aa331ac49d1329399c3424e4e3fc7fa4c5891e9f088ac27f31ade663fc49ced17293118798e2c24d9a51113e5babc318a5d0d278ba4d4715)
(br 129
(k 7 10 0x1178f8ad4ac9b53d5424d1722ea72d9173dca73883ea8c51d5d3b1923e4acad538933dd730522e2fd4b8c8ff2644dc5e3e1947d23eb94e856a564dd251953bf45185b0d6a3588fd2dc9b5385f9c4ad276ff1ff394993f3fc89a9c3fd469d1461bc9f3fd36b1998ad17e9d117a5a4c4152616ca35890528d3a9b8f8ad26aa1afcff0bf2b676a317e4f8de574379523ed2e4627e9da875d7fa6def25)
(k 7 10 0x3dd330ff99a2ead1ee99c6415b1d8fbf48b9730513b45ea2185ee277330fa5fc7d3a1951758c3449d7e9490d1f42dab5620ff27e773313e20c7e96cee5fc7d3a4edef250d25786349856a4c8ccee6616c8724c91a96af07d2da325fcee4a0fa1f63256a4d1715)))))
(br 91
(br 78
(k 7 10 0x40d13474267076985fc7e262ec8181c942ee462668745da628c8b34cbb89885265177dc3487a2e23287aee4669849942a334c50aec8b8992d24a8c94329147177dc544f61e28576698bb1465dc7c5da862606d28e12509733d0bbafa464fe5228c3baec9b8fc960705)
(k 7 13 0x5d9138a8b10b981a4c4951350aee0a8d1255d9a6126a334c8b10ebb8996b0f64dc7c1a75f5ad578489347c8f9b64ab116b9e936a7084cf63e0db3f47e4abb8190709b8f94f0312653c4c89a664ce9ebb7e822a938791791aec5db4c69849c551622e775dc4c265175d87f13331a2e5b588bf8abee1a95))
(br 79
(br 86
(k 7 12 0x24b073dd23024e962048d1d4b72542424e2a8b51c4c589fe25c8489345c5484ac44dd8ea789b2c82a2e41411b3b498eb257b88f126fd24a8b4e865c74499ee9993b939334dc944dc256222c9b23a82a7acb53c0c24ca39292f32c6591d81cf54e21481a4e24e8ca149532e671d2063f94614727a391999c95622771332c26ecb89b1c24d1e65ccc1fd961fc8cccd2749a8e2afb)
(br 78
(k 7 12 0x3dcd32fca30a3899a681bf5050b65191334c92c0dfb191ee20a0fd9d927919a4caa38988ea14691254ce76f7698899fcd325a91a7649ccca37dc341ef2b44d6681847547277d9fa082ac64a8b9548687792c744963afb69a544164e8c88accdfa3dc4ed471359824d47157d89291f82bf606b9)
(k 7 12 0x284b99291320725284b9828cb029b2d72508a149c4cfb8a90d284b97ba34588cb22aa30cb588cb53b4e262122466d24d1f92ac434c9b246cb36a9e0627b2315728e4b032ae23b3b247032769392b4dee32c65ac44cd9622a9351865ac4a769c4c3f94e34d3358bec276a3898a724c309273b69bde1a40d332571719689c5445da64da9dfa95)))
(br 86
(br 73
(k 7 11 0x424659175990929c2d8fefb143aaac3174ac741f67fa1a324cc819b47bc652727645e86939fcde1ee6d0e72724e7f5f92f0b65194489a067d98c5d9471746c9459a1e32cb37f8b31fc59a34638989f8a39d98df6146fb8bc54898de539038b8811b61305)
(k 7 11 0x11a5b0ff92c0c23e4a8a87f3d9fefb03fc964608d51c95fe28e2eb307d96d2a455258c9052924362e3fdf6951234450e7f8df2546aec7b917878268ff929bd764944ce4a4cd2b2d0c64562f117d84782da672345cde21c999bdff25092c8d1737c16069b083c8cff3f81be1f233fd2a24a495fea34692f06f819154161f2324a40d1543bfd36cb))
(br 74
(br 134
(k 7 10 0x32cfb44c899f6d3057b2c65a1eb383865ccdf643cf72303bc25763dc42c1da64cd130faf765a1c65a267d8f7415a62a32b21299c1c5f8bb999053fc4c264fefba381fd577b9a7251965d9a7330fe69bee76931f65d9a717)
(k 6 11 0x4d9a6495497d96c998d39289b4edf68ba4c8e91340d4e55d130d389cbe121eeb322e1dc5b2be4644cbf49aec7bb2c0de9b91a2e49c0c51d0e8b87f9190317ef745cde40cb6c1d1749b4e4b05))
(k 5 9 0x699463fd17598a334cb3499f50509322e43c244d8499fd0f598935182fe268722e93699f53b0d))))))
(br 82
(br 93
(br 126
(br 139
(k 6 10 0x47e669dc849da072512b2763e99a2b4913340e932d099a5697a26328e9074ae5a4ae2a0fe37a4e1b51)
(k 7 10 0x17e9314e92a671f09937869d7499d244cd135143cbc47c49d45329291f4bc3ba1cab99c1c8f8994954f9dc0c8a9334e849a64a7a664ce5e87266aba8c3c10e2fd331f818ab54d471332f89947132a7d46560cf4f26a96aba53ea29913a8ac967622c6f0d34b642632a29911617c6f44aac2d82f98489a566f49a1e66ff))
(br 86
(k 7 10 0x11d4b44fd2d3fc9418e4689c548a8f71270786d441b65e0f79796c9386831a9c8b24e2a2345b2ca7ba4e4b1923e22e938187f22cda10336a1c59626819ee7506d4391749ac64a47c92bdd2d8285fbec558de8b8c71f0a7899ee7d96c0df0f45a4e2b43)
(k 7 11 0x21a931133fca68c90d5f984819269d06d434e20f749c363207b508fb3dd271d69cbc4ca2e0c72d7d8f72747746440e5a7b93abf92a8c959f60c6fb06d539167b22651aac2ce32388fe232ff1fcbf69a663a4bca307f2fea269c4cf786c441233f9a6999693a21c7f1ec7114645ce27713334c699c4be1c42ad44d33fa4e1b07)))
(br 105
(br 123
(k 6 9 0x115257052770d0ab8c8ab86c44116c725ea72fd32232c72fc95aad1e4b4932fc5fced47251165588b2ae0b07)
(k 7 11 0x18df711414428855b89351c94898fb8c9133fe4a44cb188821df72f16e21e5e89c4449c1e1a293172ac24e0e22dfe8ba75fb330859d8a14ee4a10e55a8444cedfa292fd13b7ec64a785fcec93aec95fe0ea2dca343d1d171473b1375b851a26761467f8b83a90e2dca324e2f61225fe4ed2b5fc45f715))
(br 125
(k 7 8 0x25cc704f9fcb712f328b66396a8c4b4c728d622772f14628e0f0d1263fc9f51c953b3314628c4fcc618c8b51a4d5a15a5ba2cc708b27526277192fe5aa39290f2fc4990e55a5cc725a1fc8945a8e2315)
(br 129
(k 6 8 0x28c45d46932dc999ef110a38f9ef050a35893a2744ed2e3e0c79da4c8b1439da8def2509f2dc5ba1c931fe4ecff2d93532a8d3a2a4a310e8292b4ca2e930a7828ff2dd328ba763efd)
(k 7 12 0x20f2d8fa8c4955249546f709d8790763892ac51520e92a754629655c95ee43cf795acc8a9ee43cf74e833a2afd41d8e20e23e4af722a444fd539ee975587ea65151178f85b2ae664ce1a1948ba25fa8ad441fdfa4287f8fe87ced052ad268b266829278693322e2a17f151269dccc5fc7e4a22f1f276418872dccdfa9d11999a2a8693b15b4392bdd4713)))))
(br 126
(br 85
(k 7 9 0x1332670f09da2e66ff45c2652e5195f1f0a32be2628d962bc8b43c34c8b99bfd178aa4c7f83fd0a8b899a6a70e2449054c8879fe8711f3fe2b1321e8f91f8bc151a24a99c1c99c3c4cbfc23e1a28c9944c5d2abb)
(k 7 10 0xaf15e45c5424b1fa588316e669d51c4c99892c5533898117159db1dfecb1053e9328b9174988b5393310e4cc7c8ba5424cabbfe668fc95054ec0c45d0f4e90f45887a2caf22a9521e8f9425fa754652c1962653a2e0640c4288ebfd1345d3b33133284af89c55a64cd96b7))
(br 86
(br 85
(k 7 11 0x11a86c4c49a271f0c686ac48ebdc3ed627ba5444e4e21f438f9ef050a70631b50ab124e863dd971506344d058487fb2e2a2271f49893a3e6358849667197ba8c4591f9291147c8ba4e2a4441de663dcb68f43cff468931b50d23f151ee3b8751ee5549c9632bb)
(br 91
(k 5 7 0x24a4154e8b081a7493999112bc45d5e938abec43e2a4555ecb)
(br 88
(k 7 11 0x4944f8fe2150d4552efb12525cfe50d050fe2dc960627c4be5a632668193a18c97969fdf6a32468b909264954992310e37c5c4aa4ea2096d0e128bc147d927150ee2d86f23c7ba192725469551f7150872d8913b927258caec22b133f8990de8d099919fe7f06f468fe935d8fb0fb439fd46cb)
(k 7 9 0x20a92a7416e4af715e4ed0549c547ba0a13aa31464ed4b5493b45d3a9392c0c4e82332528a7526444af15257a224cd2751a4e2afb1524aa0a28c974988ca8c91a66fb1fe848af8c89da46a32135724648c45cecfec7a8c4e2acb))))
(br 130
(br 91
(k 6 9 0xcb22640d1344a8c21f3d4b5962273d69ac489c5447c7f24e2681883a2640c3fc4e7ab1455a68d092c7d0f2ae0ca7b9391fa5a8e260772be7a8ac4da608b92cf43dc7e069d)
(k 7 11 0x44d1abb09921626d30af932bb4689f24c51aae4e15e51d0ab16992324c51a3e9f818bb1469f2ac5d92651956d37bc943dc9d093a74f621e9d95ac56624646c7c91bdd561fc9d0ab92a2e25b234ca35763dc53e468b9230c63dd1d5e28f2525a51c5d2653c499572545d0ab169c1c27cfe0de57883c8c933fac5a615f1f1a71518e31e3e5dc1c47e4a4fc0c2bd570f12655bdd1acb))
(br 134
(k 7 11 0x3ec9929e3b824e2afb34d7f2517699a4e2ed337d84787f2ad47137bc44469a62ae1e7b87f2a4d343c55bde562c50f11155bdceecb09728d5665869aadee21d760368ff47a8aec598857da5c65855a5d0ad358c1c1131351849afc898a87d86b8bb4d62b70fb4f9a64d5322eca334c7da7e4a12546aecd3028d27337da7e0e1471320e8bb4c14669a141c47f83a4e6626e93a674d8abed6e9d)
(k 6 8 0x3fe4a5988cbec8c8579271992c4d3ea31a653445a1e261274d11651e4a2268ba6a1c2bd4649c5df6b7))))))))))
(br 127
(br 88
(br 98
(br 129
(br 96
(k 7 10 0x44c84d0c5acdc9bde4f5232232466535d3e9092129532d1a28c49a9c53b2d9b35044cb6a324c8fa6e2e1474332e12444a326e672d052652a8cad260b68f0d68d5184a9527ba528f26a9ba7d961b48d252792baad1261b65a1bd09469292533b3e96d3725)
(k 7 11 0x53a132912b82c4453c6c4b55a45ca78d84659b35016ea2a33ea2f2d8888d936a315a4d8ad6987b8fa5b51da64aa516e3d6364152d136424a72d4f73d8892b34c568b69b92cfc16c6b51854a3cb70aea34d853cd44a54ef502d9ad462a4a32dd37258d847c944967a9692523e6a7527a0de3d9e64b051572ae7b92ca59723))
(br 99
(br 101
(k 7 11 0x20f214a4909824a64705087a48a78782b687096092183c9490a4a4a51a24b23212c1ae884c8d9b3526a9d90e48cab4ed054d430547293e882d7535119aeca51a123a4a52874855b150fa7a893848a0c4c7acee2a2ac9da8c4ad3ba0a4e0e0519f5094392949509b1c7e472d)
(br 105
(k 6 8 0x4651322a1de472524a44e5a454519213dcb5f71110a49915495354687b3ecab96c1c9a89392849a77353e8a4c55354951a11335d2c89a333b0895192efb96b04898a18a94944e5a1ec9f2ae4aad)
(k 7 10 0x4b4fac1494b73b25a7a8a311a464772b5472392856cfe22494ad4844fd2d90c4e0eab25a3d933838f54b436c955a4190724683c94928a4cce23091eac12528ba764ecd618317a38ab3d488a1c2ae0f2199cb546fb)))
(br 84
(br 150
(k 6 9 0x10e4fb4c8daac46d568f09f25c378873ea6c9d9f69369b0434d1b27c41e6aab3e91b41d1124683c85f622283c4c48e4a0beab83b4c49a96fb0fba4a4b1b8ba8c559ee3ed216989f24d091f546cb)
(br 158
(k 6 8 0xfb2228391305b3ea3e36ab27ed31077d92969a3644c83becd3042c1cfb1b90a8c8a92341d21a59232472b8789b2a6a327c95aae360937d8ab3ec85a6cb)
(k 7 10 0xd38bc445584ed36c16987d85f8da1c83aac8d98221e0f3b5192905f8d9a67baad97350f75589f2ac9aa6da63dcd32ad9626b3b2371751c9423f233d44ecab45cbb1504d95cda8a89d9f54b25518929ea4966aa307d929091467d9ab4d8224b231299ab049493555c55975d)))
(br 79
(br 105
(k 6 9 0x608c1aa8a33054b4911b9293f7dc648d9824451baac247d92544d192255a1f5191117da2546464223133e9f68965c845685b609014963615a8cc942258215b498ac454717)
(k 7 13 0x7f6092efb1019f892c8dee21488bdd6a23689a1489ab52eab226cb10744525898445125cccdf65547a8b6a52d63624b137b83ea12cb1092e4ea558a53696f668b9969230beaaaacfb1b25e83a22848872ae36fb9a9133ec4b5115c915a4c6e2ea3))
(k 6 8 0x60a4c9b23666aac60a2a406364d60ed30b725c43d26c17d92927b091218391388a5d562132b21ec1658949125cb2c83819e5a9b60c5da695)))))
(br 102
(br 89
(br 105
(br 146
(k 7 11 0x32d23294ec4f507488cb27a8ccecb30110a4889d8feb732c14e0a7b4e83d93b3ba448551ae420e61a3a364ec36aad1b4291b27c9aa069d9fc48cfe876591b51a8451d194f67608b494868220e8d8f73dcfcbb9a90720e7b13acb28e0a7d1961b4558f637d250a0ee572ac2c9ed22ad)
(k 6 8 0x196b91218fab50125aaa9199a856c7c8fc1d01829f442a0a247079ac2447d1940676466222ae0e26b4913baac063717))
(br 91
(k 5 7 0x4ec3d54e9d8a4a9d970f252496764a50924aa1a9d97030a3358a353a1e45c48a9cb71b)
(br 70
(k 7 12 0xbb095ca53b2ae4a14eb906d328b325828a746deb11109509ea18e87cac53c0d72839011434920309464a4a6ab98da1422e92aee5a246bb8489195c878da8c92a02c11ea20a9aae50121ef5a088da03054d48dbd54e1f49aa528ca844d672445358c8639465da1c63aac3ea8705a4895d75491463dcff3594964559033f98e414875dae64acb)
(br 63
(k 7 12 0x41c929ea4960e7b206a330460892ced4683cd4608c195888a9c508ca244b21655b25424f74312d4258e414f5293257ba1e25a928f5949ee0623a85081a4683d950e94c9488bd42a6a16387ac960705a884b50963a1f550c192a12bb1427a8a192ca66acb)
(k 6 9 0x3d4528cb49c9489a4a6088565c748385b25d822848921597350a78882adef114285dc5c7b93d12729818935dc955a21f2b126bb60843a8441a7450dee9112b5d93b63a4d0912242a9d9647)))))
(br 99
(k 7 10 0x15a20f3549532bb12356a0eab26a4d646cb0ad10e995d888a4b3f48d075589ac8d96551112b47ac1d763d44a66a27c82a4a87a8c8c9a93f07659fc32d079aa0a445071079a926cb5c91d14683997358c8bb176559195188747d2965c8ca5106285560aea151c1e4a1770732dea8d)
(br 79
(k 6 10 0x28c9aa06cb0f746d5648d9651c644b6428d99616ccb81adc265422ad5a132a1156ad8987ba7655a37358c842c6cc1808406767b15656cf67d0f64ca843d956ad92892a3e80c8c9ab0596d3)
(k 7 10 0x28480a24f5468f55ba8c5095a40450c951a22249ab56ebb10556a02d30b53d946658528d356c145a9133d0fa2ee7e529832525244982f540919069ab69305172182bb28ccb8ccd41325aaee7f3d1765b83295d460f6b72ee7e1267d1a6ad6085da845b9a6ad52c94db03))))
(br 90
(br 101
(k 7 12 0x2469b23648d76b720e60a2624a7a9fc4d8febb91cac4a53b2ae2a8388cd2d0f16380a3237aec16e4a8cc6e460f78ad742ecce54e373d2471d909232472520e91bd47baae56a91417aa4a137258f8bb2751b236a99e89492a9b464f560c0c549152473515325464f5ae87f09941aa42a4f54a92944a9c54aae3a1565b21c2c9527d46481bd51ac7)
(k 7 13 0x953d5820368b27d252959288cc95eac181a6c494f58b84dc948cbd606a30f5888f583aac2de3e889421ea8d0f546a3c1ce7a2469b2364a8e88dc8c8d7aa644ea7a7a841a663a247254744a506f58badd2a12a3ec9454d1792c7c4487d92a3311095a7f294693316f3f8e883cac8893248d6f3f9ebd55244492a3a996391b44489adc89c64f51465ba7e1f4f61062a536a3136b752c9606bb))
(br 96
(br 122
(br 84
(k 6 10 0x2cca31661bc99a465b5d947350fb9285264a9b2cc4cb2c3eaee6a9d0bb31d33266a33ea2f2d10a4a8cb539f628cea40c51c6cfb07d92aee2e1665d996428fb690b32eca33ed85331d)
(k 7 12 0x1173ec45e92bb13e24d8ecb11222ead274a8a6a7da4acc255122cc3fa1e954c892acc206594e853a667956891acd033ea1c13337c94b24549193337c955a2ccfb3b26643d1b4ce221652d9ac5e929b17659a06b707d0fb69818499367d2768ba756609d92a3a2766ab38789a9359dacc3de4a539330323a52e6b1751892a77033ec56b2d8f19))
(br 86
(br 105
(k 6 8 0x52451acc9db1c22f1359a6e45e331d2130513e24c4ed266d8184d9b494a928b9fc46a8d6627c4aacd8f25)
(k 7 13 0x18ecb2564163623687a0a6f65acc213255d824d2abb8b85d94725818a4a8d8e22e84d24b0a932559a344a52a585492ce2a40ca745d0982865bdd3317651c5c13b7ba527b27e6e4248d14e79439573dd334a4df032528490f0ab5fa4ace4a9b14632d8e40c81c45ee2ba28e93032ccc794a2a24b031973712992ace3b19))
(k 7 11 0x4dc0cc717651936a92548198e26ca354c6463a2f012320875d93651aa421d4649b1cfa13669927490875d9a649aa52a4647dcfc8ca7c4947da4a324951994acc92a03174ec54136599ca52136cb2cc5b9370314f8198ed38484eb4c8e8994e91ab31354e6ba8ec5c69b1e0305)))
(br 130
(br 105
(k 7 11 0x9724a20e918b832d17569331f27f250f6559175d8bb65c1e42952366589fa65178984288537a124cc6d118f87d28e9ea3e99196909be0e1f417c7748907214b732cfe8d0fe3794f0cb3d0d232c1cf69d92acc359012228395b1f3d842a54a324d96c7)
(k 7 11 0x14c9fa0665929eccb4eacc659465d849636b313e49566cb4ecd445d760fe2daee062ec2471b9aa141ad2e06548a1c6f5da641bd76cb59856a0ebb0f683acc49837cb4f71e566cb63a345984cacd1f819032361331b5993d81a7546b7))
(k 7 10 0x13ecb28c49aec51977031195d92365b1c499568b85d9ec938198ed311a1b4c78c96e0fb90a54c769881a8c2dd465d89531da675166638fb16f1b5197628cb724da71752c7413ab732c3ed26ad698bb15ad38b8cb15a9709d9a9172756ea34f88896e24b3b45d0ad30a49a7259d8d38ba8c4868228cd39291b8ba75661f683b4c88a4aa319669ab58f15))))))
(br 82
(br 98
(br 129
(br 146
(k 7 10 0x31cbf0ba4fcac5f91b1ed3ed31191827bafc2d97ec79d8a9a868fafe36a308d1ee561eca30a79eca39abde3224ca49028d5681e52641a8d7ebb1825193a28c5749d9a881a6bde3206d4693b050d2bf28e52304b728c1be528d14e379ecf23447b9bc3dd82479465727d529b)
(k 7 13 0x94a6c949ec13f4cd76a73469ab7068d952b498a33d9194a5054d8468f7054d6ae153311498ba272d4a428c9317e51a6cbb8b9a21775353c669ac10b982929146f58b890a0a632629ac8c25d5a16d829b5389720a9b68c6c29e6214f314ae4228f170da4f902a78c8a49494fc5c5263f214c60a13651a247b0cd53d9652fd1361264fcae6631c5f912bb29a26e5a9ac662e13f2b13566c654f11))
(br 105
(br 104
(k 6 9 0x4643f942415eb1b1f6358a6c65293d91f3d556234fb49c1c498a124e32ad17e669255491b44c8d3ee520f643a841b6967da4e32c1)
(br 99
(k 7 12 0x4548abd50744c7a860cd63e0b949a470744c60a0f1fa09f45692f44d8224c9b242ab83a2333136465138891f283137e824e8246aac9b83c5c3d851afc5f9ee761ec8d5583eb04499e4a94dc9445d1944e5a2864a2672d13f94bd60e4ec2b6772115b3f0bfa3cb48994951cce22fb)
(br 84
(k 7 11 0x49b0444493a688920c6b96a8c83883ccd17609bc47cf58388ca4b535044b937356082fd0747e5a26d1f92d0483a764cdea2ae3f3551883cd435a0e4cd372522e92841c9b43d4c9f99d3428ea38b90799cb6227d25a4989f24d825743ecd42233531849d062e51c934fcb546fb)
(k 6 8 0x136c111311232559494dbf497a4a3ec96ae60e505fa3ec5cc944db0494869a0bf41a48d94c1e2e9514666860c6c60947175f88bbf48b9117da8c51ab51212260c94fb0fb51c5e329f))))
(br 93
(br 99
(k 6 10 0x12e558b92347d498f70724a45c236325fc96261ea7922683a4a88cb666444a7a969294f88cb5f6a3096a26222527f25c9b50888ccdeaad1724496517244d4443aca44cb626fd)
(br 84
(k 7 9 0x7da4c99a3695896a235320f418b899caca9a831733bf40fb112a6f5438fb4cc7d8df234d8959bc97bed26c125e16e8216cab24a99a36639a9410a3a9e6396cd5f613322a235311f2db113e92544dfa46c359372344cfb96d062ea3)
(k 7 9 0x2b4fd11a2dcfd464d33b1fb1f17e94a3220d1344c44539f620f2d3c92d3f488bed1207b96c1cfd5c85cc1c4ce524152d5cb04444ce949125cbf656444a084dbf4d2444fd44d2424d8250546b91464b48fa8e822dd07112a346ca62e95)))
(br 125
(br 81
(k 7 10 0x1251125cc44a491a46e831724a46e6a4948dcd6ba5045854f888ab8dcd41274ba0c5e5aa9282a587ac6c1734d96d2e422233320e41d2599a741dc5ba3c6e6a9f1124ecd69984ce52f53c92908da4ccd8252d434ec1ee96456766b14d8bd1c4860e88cce5ac7)
(k 6 8 0x49b0424d822a49b8d99c094cb52ac14d9fc3d64213f214995a1a2936089b4d4b91355ca7ca988a5c4ce0e046ca66679568ad286918f599b0536c7))
(br 85
(k 7 10 0x33a743f6521e47eae52e17244d0446e522251a52d1b2668fc8e831751a5441c91a331b4bb448d9ee46d175189721e44e36445ee8f1138dbf424a8fc6e6a12596c8d1b8ba8e82a91333c9339687956896c1d25518930a922682fd2b42ca933c92d44a8e26c7)
(k 7 12 0x4f8fda587e9261194fbf4b74b8b85b24c113170bfa09f4b73b6388f9eb49464998b6b917f2523ea0a4aa917229e8fcbc89a3e92d05522a44bae5253d45b4fc849484b4f25cc8e822e52934a22107494f5359155248c224d6bf0a67a912495525b4fc5e36a3))))))
(br 104
(br 105
(br 123
(k 6 10 0x11f82ab41731f828978d6b98ab041b53b4cc36c0d3612f23536c1136ad638992a47b5986b27699a6c7b5f86b22d7325)
(k 7 11 0x13955d831d11b4757ef50b32fe4a20e8dafdea24a83afc4659a8294b2363a7db0527291823349d928265295fa75ea3042b642b919a89828b90fead2661528d2e696c10b33d95626d829d8ec7c24d5a2969d9fd6e1427a9332b45fc950749ca45fa0e5ba24c209383afc1eb4b214feb70fec17d87f07d3483fa669d2b6828512e2ccf655c7c9293b978c73ec2b6cb3383a4d7315))
(br 129
(k 7 10 0x13a499371f22626d7e116a70fe46a4d9b29172304bf31d2646c26456ca6867b598a911f2918ead4dbdc7b8bf46cb794bd4304d216b1b50c60a4cf62964dadcad24d1a0f71b24c8d9829b8f88dd0c306528d236608b5304f609360ca51a9b7bc14608b7458bf4d89b2862dd1aa713960a4e5227460a4c6395a5b89d17e9360a6e3f1d)
(k 7 12 0x2023354e4e92e224a763856a5c4c95a5ba2c4993256b1e262d48288d7aa3a47d9b0116a66a9c5fa7636ab20e16f158987f29e1e44ca72b4454aa4051545c1d8e08fca50545686ad7b88ea2a1ea8ec06428290166a2c80a5225315898b92160a7f22a19a632666a828997abde36b30bf7a860a4c4d97e5b98ef594a0214d45adc4598e2dcab0b790a2e670711345b0489c6c22e0e17f3360a4e2afb)))
(br 102
(br 128
(k 6 9 0x22cd22ecfb44adc12a45add5617e694642de3689518a11465ba048ea55771717646546c72322ee0e43d6e28c42a2e4169244a3451916b70a192c6636b3)
(br 140
(k 7 12 0x485126091d568a129c893da2c4e93544acc3f512c71428186f5987128489143114758f511a622c5fa4c16eb545a9c9aaee0629c569bc449473559822d42bb15aa72258f291fa2ceba2ee221a6b331c50ebb038e89d2848d8b35da266b1f0852b566244b5818992b58e18e44e2213faeca45f97663d460725368b310392a36a10b38da266af7)
(br 146
(br 148
(k 7 11 0x2fc9596681a9c599825fa4c8b823461609329395869838613f4d35faec2dcd3888ee1a6f71a6bb81881bf481b4d26ad0c7559a62b566256b353869afc40e6a63cad264d4699271717f031fa56b1c4d57e56acd76a1)
(k 7 12 0x2ccc734c47d4e2cdee116a125451acd7623eb34e8ab1466990334d1b598b355c7c5f90759859d94388bf8196751508bf47c1ed7f354aaee926914e5d89595aa72ee920a69595aa70712b56623e7f4a8ad63aecc22cd3a790c7538a11c50334dee206d30d324d03bc85fde52a4d579485424742fd2b41389845e4875f81ed7e7e9a763535421031706d28d7f030a68388724c7b5fb1ce3515d8559dd3a99))
(br 86
(k 6 10 0x1170304c9132169822643134aec220ed33f692bb23a34e82282bb242d34c8bb9c8ab4442ed1305a4c7cf708b1ee061165dc0d6e40da61ec5dadca7849aecb340d12fd14288a3e49b4e9329)
(k 7 10 0xc11125b9831f05fa0ebb60ca48fa3617ebb8883493388aee0e2eca760cd455845e6a895d855a9c2ecd3174463e2ec518f68994bf4498c11671b539a612197c7d2b26ac11a61866b075d83063e306667da4c22695bf51b59894c0d82a707b839356092b256a7207332a294913177eaee92a1)))))
(br 92
(br 138
(br 89
(k 6 10 0x23325312b2bf5110a334d6f232324fc89465fa22d6e2769fc9455e9290d060f1324614642a0f418991f41e0a23aa0a15059fa2e4166b1b)
(br 99
(k 6 11 0x27d413ecec24dfa8b15a518a32b497a76fd89a46bb2868997622cc10719a9532d51bec41d2e0f67da254629e29b047b2b5071fa88a2456bdd162fd07119609fa83d2c8cced26d3)
(br 84
(k 7 12 0x3f469a662028ca4aa32de774d24b411a64edf71116a4591b55871126c10c646d6aa35d85fc6d071468c933839f483a2da60a34293349c1c90907225465fc45f73507ea228941d56126c15d85862733485a73f15622c932224b6828ea8df612671126c123aa35d824e0f4b484bf28da717)
(k 7 10 0xbb3ecd31f62774120f4b69a8c4d54669c147e907444b77d93b2dc526668ebf6262848395a930ad7d856cce0f1169c847e8fd518fd5d925112fd15b416983f96e8da46a3093608935687f51aec28cd28e925304ada0b4e2e9513b7e89192e4651f2dcd63611751adc22e0e8d91b51cd5f69f))))
(br 130
(k 7 12 0x4ac4d0311b95a07352428187f116894a98efd20e485170c32544c90c1d2a41d66d314628c16d3ab38d98e4d41fcc2fd26a58dfac7236525fab35d849caca1a4a14f497e9ec59c6c46cc19a9474c44e913497eaee0616c7e95a838995d89944c84266b65fa0ec714f41d3a1fa6f44acda71f20612a45c0cb3a1881c8490c7c9094f81c95a6f716e13b8da8e4216663aee6b01)
(br 126
(br 93
(k 7 11 0x44c24cf60d26799c848993199aa4b32a254626c712a4c64222f1322f334ad2646d134ad1708b45e2652e57339692b8f898d45332634781c7445e92266a4c6ca4c5e0e484a8afc5fd263e47d1b17f039892f484818a6958ab34e0e6112681a744988321e06bf92cd4464558935fa5f2b27631c95a886745c4d1311)
(k 6 8 0x21d170311b9093e45da60d6a32428b81a7413f358d88925ca9558c746d6652caecc498cd6060c244a544ed26c713b4eacda71f))
(br 142
(br 123
(k 6 11 0xb316640ebe55a340c64cd752548d8e2ce56176631322ecc66d81c642ce3623681a8d165d91b44556a916690892a268c95a8b6385da648b093aba9e9fc9606d3)
(br 128
(k 5 6 0x51aac5198f1325e4954645d82bb242484c796bec2144c8b342ade431b)
(k 7 11 0x484c711363c4489a430305ba2c5b9174d53ea334e5a4ad264c48b1272b81a747d8c799863c4eae236951661fd8f573054218efb4ac95a2751132568952a5833396828e6afb243132a299cac7d893545339584cd4626c7888bf51c9091b5fcd488a4ac781aec598a35593345c28e46c72cc99982a95d91731da64ac9ca634b06344e722b4bf92aee071f)))
(k 6 9 0x1568fa0628e0228c8da56b316654aadee20622e235d116508a988d348d5d89aa8cbb2cc41d671f26b034e869c7c519a6f7095498d381aed5b25)))))
(br 96
(br 93
(br 84
(k 7 10 0x379c64a476029b1fa28d138e9351468fc76020f7206bf31a6c5f936a31412572f2da1e4a7d1467d8fa45d1a17f4112688c5428e9f297e840d46499c63a951463dd365faca28c51a6c9513643afea626c18d36459467d132889f651a563af5)
(br 129
(k 7 11 0x879fb131198981f692bf44dfa82856c4c3e95a1bc874dbdd0510ebf9285393534c9b92bdc2d2994e64a53c15ea6d046cac9b2fe4a29c519f4fd8c89b11a4dc9505252fd56a043d48e8d37aa0b393c898c7434d5a5f8574dc94fd9484d97f250bf7ecc4a0bd53295)
(k 6 8 0x7aa3a829e41268d82a3a21e937eca48e9ea7ea64a4a027a89334e0a284ad142fd8985197e7d464ad4087ed0488d248ece47e86324d1a8eca52b17)))
(br 105
(k 7 12 0x2545689550b1c5185ba352a2b53e1a58f491526394241d2a495175689f45c20b574dc0c508e20b635984994a88cc74fac78f89f2928cb1c3ed2aa98aa4c40c5fa7c21d365faa64a24d0345481a2f1f8c84cc0c99aa5ea9d09fa6d524650523a8fa32f505b0a79eef69d9b53725818f51ec8c87d4cdea929ac98a327a82ba6456a3a48c4cceeba6192a6d8ef7)
(br 129
(br 123
(k 7 11 0x4ad1941431c4696e5725063ce4e25486d31e32f523a8c87b1ac1ad7f1b9291926b1b7aa8c1c455e524ca5453c663a47d1b4645a9392652a46d4f1d7a8a70fa3786d31c5b4994f290bf4c8de538379b45b499341357d4687b27c7d236ba09e7b27d5a2be5b8e98424619c5baf9de520f66d2063254a764a9b)
(k 7 10 0x3d47d13347c35afe4a132fd47dea2d53547e32a30b58c8bf4164a1532517e54bd6664963e9b16e4a5fa3d43c8fd4753294a545455552d4394c1536a72261524ccc63a2b4bf9291717f1d7a9050bf9292a4ed4b56d9420a9b92ce6522fcad46505152f52524a662fd1fa46cac1ed8e33a6e3e93))
(k 7 10 0x8e9fa23256a4c8ec06960fd3e8a94aa4d8e1eef54947ba54919253d53a4151d09fa68a98ebd603178da8c8aa022a666255134591552d331530f4982049527e923d49354c55015191d3d48994715099d262a9692d8ec058efb))))
(br 93
(br 84
(k 6 10 0x206fd29a2dd118e8a98bf1b40c22e8f137ec650104da8cfa2529b3888ea8c3ea363e09ba6a3a718887b89b8d9c4b705f7ba8e07251219988dbf4e25351d4c9215b91b29aa991b3b23a46cc546f5)
(br 129
(k 6 11 0x2dc8d9055b8bf05197d132897e897ecc45b9462fe52194909ee38a6c41936bf4cc944c83da3645c85fa47d6ef50bf3de9a4fcf7928992dc17d3aa38e81ee2651d1dfb19)
(k 7 11 0x20ca32728cc7c389138cc442dd06a1045e26fd449193e8898888ea641114cccd1390bf542069225fa5b87eccc7ea0d33217aa2c48d138384d9432522217f3348d1350c75322324c88b4492150c4dfac7111439052fc8c97f113d9212fc1ed7f1b07b50c4dfa17f254051923689a25462848fa2250c948cbd4509ea88c74509217abf532b3)))
(k 6 9 0x9d3dd3e3ec405131b3dd52a313a09927ca992a6def031018d855e524cc0c8d936a34e92b0893dc6deeb322629d0103da664b034d8f711388a9c3f6268955823efd89a250120aa711388bdd66c7)))))))
(br 91
(br 104
(br 130
(br 93
(k 7 11 0x4ed2f0934092f1ed223d5124cda42b6762b67e20684cfe3a15a932865e610fd26449ab5a689a4626244d045696a4cc76073d0f547da60cea12969fa4e26525670994a5eb3f29b179181b67f25277311675053b92a26a4ca49d87b2267e91cf491c7e068d)
(k 7 11 0x44c2449918a53a348fad55623453b35671b08d609092360f646ad687295387b26d8a2cc9b8fc0c4f84c87e9ed3e55a263e0cd8faaf1b4f4265ea42cfc4289166a3e254cd07b16e368d3fcee022524c49f252486629ea543f52a56d24486629eae63f4b056cc62a8fced26d3))
(br 142
(br 122
(k 6 9 0x2eca5aa47da066091b27a4f67f0313d54a724053d1b533235d89fca424cd217cc13aaa49969a5481834a5576b5)
(k 7 11 0x89aec44d7669c7c8a93122a4c9129cc4d76272bb272d38fa54598a113d36a2a936981ee269ec0c92a4289a849293f8992a3ee2a935dab4459f64cc5693f4ac4d764fcc169855b4c2664660aee3e24c3da362347545a9c4f55a11291cf532bb81b347d921254418f7135d891a26bb8f819b2945a9c6693f536264fd4d0d2a99eaee06b5))
(br 148
(br 102
(k 6 9 0x46cb3126bb11f4ab4c0ea7b569330308fb15562545b40d7640d260bb46e06a70b38f926ab4688f88323606bb4cc948ba7e265a629aa717699818912549915653a3636f5)
(k 7 11 0x22cb3276d313344cab25ed349942bb176698bb50c5455a0647ca11099ea27035d82b576a18aad45588d8189b609250db4d126ad2ce48e7e81cf497a26819039ea3576c516a25f1b9e845d3f91aec399671b05dad52b032368fb4d1af5))
(k 6 12 0x2ecfd119207255db3417f1b80bd48f869cf5ea1312633d4a9eabb7e8929eabb47d9a11b236abb4e3e2ed6a4048dc7d9a1571b62c9429cfb87a0648d7669bd489a062071b127135dbf51b41))))
(br 129
(br 98
(k 7 10 0xa72d42ed4e810955396a09d9ea9d027b09127a8127a9553865a056a690bb254919b54e204955aa3444d762ed9a2ec5199aa70813d8818c912b5a6899a132d49583111721e44a89d40ca4b95391f1314f6964f4cda1ca56a48d310ff1f8491729c8922e53ae491c253e26d1702ccf55d94ad40b69b3c972204591ea4d9b652a717623f234dc251b05)
(br 102
(k 7 11 0x444534d23ac749908ea24c149517330b32d8f648d964c93f24b4d266c1458c115a8c844a2c997ad2d264f4892b43a96b1927e2547ea9a6da5bd54f2904aa4d8228cb38d8a723a82a4a506af2365c7c2524a49991cf52a1fa5054d2351d4ccf5122247b081266463dc94a4c7d5a4744c91b2527eb58c9050599f88d44ca4a6aaa8f9419ea65eabb)
(br 90
(k 7 12 0x1ec44a325fa2c2ba6c2de813d8b7a049598a46cb1130408d28989bf525459373313648c43d3448d13059e89b28c9510e52d234ab2e52a7136474a5c15236591b14e449ec94a3a82a6d831f246153319d898c167e1131399a3e11220499989194967f6f12a1ec44e1efd448957a94408720c87534269aa082f8c6898eaa67abb)
(k 7 10 0x47d113f48f95a0f6752653b1d14623b4b45865a973148e3f0524a4c51922626d7f254e9334448fc748f913294a92514b9889b92a4c5188926d2aa709b92881234a8aae9598aec2349909ba1c264a1335752e62296256827b5cc7e0a09d519172663a5049982c7deac1))))
(br 139
(br 142
(k 5 9 0x1f6b540419a60c4e66305760d37dae62b2d04a99a60ccd764cd4b69c7c5d8bb3ed82f5)
(br 70
(k 7 12 0xb5334f50a5ae62a7e91f5a9ea44c4b5254aaec899094aa8d8a3150123f25112f566d047e8f55a85d96a4b54695628c511f92a5a95236f566ca4315462d4c589896a548f883a5577253d45d946c566c443f95651a260cd598f551c063628cb0a97132be508b67a903235d89512b01202cd2020ceab8fae5a705)
(k 7 13 0x176b5176cd3d434e3e1133d512b53357646c9b28c53502bb62c4446c4ea8c2760252e3ed38288f9762e4bb47d3b0512afd3d58228cab23e496227aaed6a1fb110895d88aa0ea38dc14275564457681628991ea811ea3150244d1f3f5253d52ac10f5408f534a247a9053d6028facd9b411fa7a92d4069a46cd38888a89d336031b20227646d130166b4e0a9f)))
(br 144
(br 98
(k 5 8 0xfd1fa669d43ecb59491233573111768d8a791c1451a0a9f)
(br 102
(k 7 10 0x1fa569ea8b0cb9ea024f43a92a22d0b015cc742cd4e14983a55763d6520eaa75cc441a659bd6520ef1b27cb380845bd51f11b4596b01449015cc142557616a951a68d96af59484596b050f5458955aca6021ea8b3ec51ad512810f55d8f5919291967a92abb8392f177411964b5771d23a4b66632cf594a2c8f99669a7d1299)
(k 7 12 0x42bf4698997ec4444cd38a8d3568699d449996994ec7409980c6d464051f69c1404dccd1f4ea8e3628c2754645ccdf6404a72529d14b89a2ca9a3e2248b9491d80c6d9623a690698e8a098e0a891ea8e93d2468dbd4d24f67f290fd3494154dea1fc9199c88cfe3a990f5b183d5313f90e44d4e36444f51eb1d9faa4256227a93b52c8da03532971365a2d76b5)))
(k 7 10 0x222b98a9ea4cb4c7a844e3aa127a89c444a53d91bd56abb11346911265fa11f4ec6c4eb4c16e360d68d46d16405a73f8292923645626fd3d41429d929092e62a1329d23603056088dc048dc7c8fc4480c145fa1e4982048db7c6d1611b1b53ca446e221272524a9511653bd65214f1b1fcd31228b80cfd9ab3)))))
(br 98
(br 70
(br 104
(k 6 8 0xd31ea5d96a1427ac8d9a495013d5a71b25231cb5928794260aad19a1eab53390519b354b84fe526d0cd9accd764d44fe526d699354143c99b4d3d58f07)
(br 99
(k 7 10 0x50c6489891943491ee8192ab48a9151a67b4091344c44496528292919b2507d94cb50538895ca5ea44ccd1e69a0e32d19c94b4c38c266b071f6538969ef358c8d314267949350fb2d3dd1219b252ba7d94f29123a4c14f2cb)
(k 7 11 0x43d1b44499c1c65a2283b3496a0e2e6229713d888f765ad47b91b173074b8334b58dbdc97196d30a09f65f1c636658fb1f73388a8e6a9f09d3361e23c8da2219e0e955d836c1da629e1c6a219e13072244cd1388a7d4717)))
(br 136
(br 79
(k 7 8 0xfb1531b1527b98e3d4fb4bccc2152e2253363c4c7d8f7898a6c847da3f358d94d41c5c9093d5125d20e29313449a666a328eada3e47d17153259d8ad464a922e8989854c94568531a47d44c4c90bd666d3)
(k 7 10 0x10725c518fd242ad0c25d63a244b8b544a047d890a573d5a9072569711e8113f4ce0e4492b4b974faa90b520ebb28d2b4a834d0f1514707549074fc3f52d44d058e691f64fe2625cbb9594334c7da258e7b))
(br 130
(br 79
(k 5 8 0xcb18e4e9466923665c2432cfd698fd4b88dc5d468900f45ba0c6c9ab2c8b9a546b9)
(k 7 10 0xcb0b983a8cfd0cb28d125d15ac70b22b4f244b4419afd32cad3c8fd0ad5ab447e95a65b1e5241ccb2b449996fd44a046987d51972236fd1dc4b976b9958b50773d6369706750aec3bb4da234d2324632d2a791a691a058e7b21e43dfa1eecb5a844972fd5d907172fd11283a8e2e46cb52468d9698391b0f644cadfabb236839fad368838ca489a56fd1073f52a50b2d8e69))
(br 148
(br 52
(k 6 11 0x83ad45dbf42d60e7e9253f547171768d85a91ebb34e0e4ac5ac6dfa4ad0f34d9648d0753491c5d46a91095d9a68d8a6aecd311ecd83b44969ea38913334a3a694d335960b59da56cb34dfac7)
(k 7 12 0x19644bf4568ad242fd44b1c56b4424a7d5192b6588dcc5faa91fa3f4ad2258e142ad689ec9287ad353d83824e1e7aa74cd2d47ab1d5a34c23c67959a6933d5fa4ac4e95266c3cd31fa66b1d9648495bf42ecd3336ae3d56ad109b569fa66b1cf681))
(k 6 10 0x8caec3492e5a9527a99a2627aa7c5493a693350b1b2665358e0ce695d8bb2d4a98d93d534856991b0f6bb34d3a66c1c4e99a2a4b5336367b94169869c84f73358ecb)))))
(br 102
(br 70
(br 89
(k 6 10 0x11b42996d30858d99610b1b256cb30bdca4a1e838f7285969d1fa65a4c9f8c743e5627a94cadfa3f480a2e2e4a13d6562e5193d66a285254f5013d692858d89aa56f71ea95b1d96a7)
(k 7 12 0x478f68d93f889fa83aec46dee3de6a9f1764160224a8c9eabb9189d12a5089543835a551ebb83c5c82a0e44489bf5074a865976539272b1dc50c1e4a26abb24665bdc20ea19296b298c853a5d077ab1c34d331a7235d89d1ea3daed32274a711e50887cd5eabb8d88f88fad636a711947d2ebb7e89d0879aa9a4153523d4218f352369998f297aaee0ed1))
(br 105
(k 6 10 0x17219c7aa267b2670720e4ca5577210ad918bb83c5c41cfd2529924a5091b7a9ec2667a41573411431d5db444152241d2a48dee197351971d24248c153ab3)
(br 126
(k 6 9 0x94acc63888a2d1b31e7e254d131d2e59a9c486261a31395889a54c711d998b589b452e44c89929999a60ebb)
(br 140
(k 6 8 0x3dd4d1a2196c7345332907bb1c5db45322ec89bde227b0f5247357b889bde229f2564b8639a3139f8d131e4614e852d4ad32d671d)
(k 7 12 0x22248c27636b3a0a3b1f10f599a28ec044444a4a18798ecb2654e16691264919669524646d66a11424cbd5ee1432312aa317246e7a48c7b928951ee0e23f1b41da241cd122d4112a689edea995d863c449d09d598996391b68c7c204999292b344f58d83dc952b3d62205a98f77a893a34525446ca6983aec9587b48c8dace4a7abdce335)))))
(br 104
(br 126
(k 7 11 0x10f47c4753a539151325c96b334589347d2e23b1f63c4c7a82e4994bc163e2ccf52d54e2fc8facd3b1b095173058f91f23a4151ab94988ec7d3ad308d9a6953487b5347ad05321a6b9132a1113412368991f4eda65a9a60a22e8d89389d048f869c1e2e2563735226958a18d86746cd38fc151a224225ea8fa0a2249347e268d0d38fae63abb)
(br 86
(k 6 8 0x34d2646c90b4e3f410d31a7133d8bb46ca449c5463976495a623244d2169aed422ec49666d349c74a19210b983a4da705)
(k 7 13 0xa191a3669aec236d3266698d391a368d5dbd411abb7aad42ed1b6991f34cc723e47e36bb4688094e4ec6c12590a75018db4c13e9d8dafc4cd1a6989e82fd6c953e93a2451b3534e36bb7aa644691f0f69d8a82ed7e5ad343d9212fd329d2968d7a8952d4d31263d42d6a34d5da360b07)))
(br 92
(br 130
(k 7 11 0x950a7468a75aacc46d4648d1b5d82ce371f404a72ed6a222a7236972ed1b35113458a38f92611b4bacc89a368b5388d23a3491a955dbf48aa029088abf444a028aa8c8fa0241cfd3492541e821eca0a2533214a865c043f52a46a2566d3)
(k 7 12 0xbb34c34d1b1522e9092169c745d8f729cbb0958bc551a2ec539768d9a8899667ba9c4a952bb0754f66a5488dcf4f746c56223dc2ed17519ef1f11f3dd12484f75389505d47aa57711059cadeecb8ead44994e112955d813e599471b34e3e20e955dcd5321662cd135aa9c2a56a4aaec46c562244d1f16644e2a9316aa724254889a57214aaee3afd))
(br 101
(k 6 10 0x4aca92428293a53acc0899e91b2b12ab353c3c8f91f44a42a32561dd2b12b8ea255208d2a4ef2b59bdc545094490515194a1246a554e0ef2b24a2a4898ec4deec7)
(br 93
(k 7 10 0xa946454a327d14644d1731dfa89236928a983895cc5077ea5451a0e26483a568d20a4ae524ae3afd4a846bf44aa6419e2ea3548ad226fd15a83a358f1f071224ad458ad63844cf51d27a4c9128d3f52a41c243074a9133d548a311d63c4e33110fd9091708d4492b45d32fd4a844a358e146246954cc745188f95a3552f5)
(k 5 9 0x2470544c2231d3f52a474fd9091d3f626891137e89515a7ea331388a9c89859c7d3246622f7))))))))))
(br 130
(br 91
(br 129
(br 143
(br 101
(k 6 9 0x14ecd0b9a096a099668515aa246696a1cc5a9ed3aadb5cc41734b9289d06d4d95a42512cd2e6ae27b2513a84d5d6b23)
(br 93
(k 7 10 0x5ad0c4496b4118a5a9a2264b51a6d1a3cc429c56a64da448a71ed8a34d0f688224449b5076b0da4498c7b5acfcb590fa188343e7e29c2f8de41a650911ad1a3851a24449dcd10be2d82dd5c41a8e226be5f51a1e95a0b040b5b1cfe4b23)
(br 77
(k 6 8 0x13b251a2b3129ab862963290f70992b044b54160a622d48ebf67f17052b044693ecd16a9d31494a12a4ac64b23)
(k 7 11 0x1a331212539ea29da2c12521a36b98858c9646a3125304b94e8d12e4689728d538731732558acc2d4ac972d17e8255a28484e92b0992b06be10659c964642405b53a7566b90b31477ecc546d106f4a894972a7329ea146812cd122e4c5146890fd2fa4da2c1b59ec9b9a2505475dd82344a5305a60c1538c1849a27b02da5582668379ed1209eae54e5b2fc609bd3a16c6f58dad671b))))
(br 93
(br 159
(k 7 12 0x9524a2661a448997a9b4434f54a8f53686d538949b64b5721a98a4a9ea530f087a26621b42c88736ca64a2661a20c92d44928db297ab34538791664a13a91849171362cc941ecb2a71230946b14a8a523351228496a542ca5284ab4f626c94c3e3a48d295a486899b49b43da4494889849fd0f46b442b3234761a89a621b498a46890512c91246c40c96127b474b19e8b795fa1c9457e4a0f75fa1bd652b5)
(k 7 12 0x50d230b5a191da691d6090923446a2457b44b11a33d918c146c9695f238691d45c213233d9172132346a3a8f9889cc752911b3189d1c2473d43446cc4989a3139d89ec75250953448d1a27ba8cc6870f))
(br 98
(br 88
(k 5 8 0x147109448b5659fc1b612932429ba4e9f94a3348499acb28e4626d82a7)
(br 79
(k 5 8 0x22e9296426c8b8ba250921293860c24b9929259da473d1164248b4191b22e52d268b8999747)
(k 7 11 0x6f5353b48c1fede3452357cdc32e4a5352624f4d12565c8cff5f0a74251e13aa7112b5345093f913112b524291a52d124668c255f4713d8989326e4a48d6b5391b495234a5a216c4f2bc7f8491315f9ed0c9b5acfc2967e22d5e2128929ad10b93d8792e54a8b24a27a94a62895ab2cfe43c3d8b59fa1e8b26c98a46cb5383d53744cf64dc24a708f60b44578c187a2d268d)))
(br 88
(k 7 10 0xb5cfc53acc3d5325aa1223a7aa644a88936c252653b045a90f16b3f53c8c3067a5683067a4d8b55fa54918939fab64a2cc9fad5eb2916a1bcb53d844a8cd38d8b56588d996990a38d996a7196b586853982b314e4c83f95f235ab2deb47)
(k 7 11 0x344b93048d8c12e4f68ecfc6588b32e4e4fe36434d12d43d9162db063b4702e4d159d2c5aa6e7f230997a83fb2d5a1fe4a4748787b91b2d6a0f7252634760899166103258e8f6ad10998a24848894587ea556b426622fc8d2843b97e4da564ac12963d89f983434963a09babb051ad1498894250f11b2303d9b55a265eacd2620f6959e9124db0443ed68db454f29)))))
(br 137
(br 104
(br 93
(k 7 10 0x4fd1d1574fe932f079aca124ccb4315424252a3051a25b091fb1d4488d335337908d9f842546b521e95122ad3b91f4fd2f49a1c52e620b244a128d968a137837d5e5e2b44255a932b21748d5652284a867e0de91132cd1324547b48ab55f4d)
(br 105
(k 6 10 0x1c4f655d5c4352d389671b0952369259bf4112a52555e14aa33f42e4894fcf64f9fd0b150b99689fd5e3a28c4fa459a23e4ee5a8d9fd1b0112a46a3655847d3f46a5e6b22d0aa7)
(br 81
(k 7 11 0x22f1d27c4f9667b07b2aeae14a7b506366315e21e7b27d0a2cc9f8f85d27cb5214578bf27e92a53fc5422c5fa1e7b12a5291b1b3f9474bd270af4bc9f91d5cd70115797a1e5088da35170958d98e3ea704ed3f5715f8e9154fd2d2a49c2fcf655d5d9a27d1a931121ac44c6c8b97893284af3d91725e9347d1a0ba28a241451246a4d3ec5)
(k 5 8 0x3fa3422c7f8091f53926cd1265a916224c50fd4a9326b1174fd131f0c544a4d5eab))))
(br 134
(br 93
(k 7 9 0x59c4454e335322256b3f272888af24d5b1718219532222895a834e5e88a24ad8ba54a3860abe7e34e5e4c51d2032f87a2c2253a09d27245a59a71722d822444e922589645e69a4bd39808a6a233f8ba256a77)
(k 7 13 0x29ccd14ec11831b1722644ec3d9a2c4995ab2c5c8896285ac8d96af196122cd304b5808b543c98b2d8a8b0448a71944fd5d330147d8214e4e9649916a4592f46e3e896682c90f264a742c04183414c94f1f5c85914e4c9942cd9a892e56222c45cf4bf14b8b91145a258aa314e45ca722e32d4ecd3060228289304122772ccde53ae63ed3))
(br 139
(k 7 13 0x2258aaf0fda092780a2c11a41d2aaf27d8a172652263e315012ae4ea302e64b4b2ae3e4e425676c10af9cb3602d318a2975b1335156869cbc9fa5b1d448a0a5e58c1c9f94d98a8297a3a58a24169a6a351d2c67ead949446a20a65acfe3ead4093911a891fa97887468898eb04164998392f44484c7d12b50fe21c9d5aac52abb)
(k 6 9 0x11f06728e3f1b0fd378a52748d14efd8fb4c5891f56d5f4ec3c16b33c7e3614e84c7da6424a787b348783da9cfe2127f60847d12a7669012c488a9da60933fa1e9d0b94262a80b043fb35173f))))
(br 131
(br 105
(k 7 12 0x11f46c47d721bd6349058c95414a916202979632566c844963e48c6f58c3447d72202b98d8b9978bb202cd23eb9468bb25a0ff2d2be9f1b58c5c4c8775c886d04254a5969fa7b2351212a52a248fa5a49ae62a25a952b48ba3e97a648ba3e8d5d9294fc8d11f4488d8089523577418d857cb50125e57aee46d1)
(br 141
(k 7 13 0x282ab45c5db4455a1a2eda28b9cc8795e27d9645d7723132404b915ec54588b27d6a19a5c96299276a0ad61a15eb907f57a34808af62a7c0f22cc94ee358be5c835d3e46b18b8bb10d9d896a1aa5a0866c04c54f90146de5a2a3066c044c8a368c7d12294b911ac13f892b343fa3e47cdeb94e87f29290982669bc51a6562b3)
(k 6 9 0x87c3487865ad64228c8fc3c58a64b5868af8b852d5eab28da210f5456b0d15e8f8a4c7caf58c5c2be5a47d2f2be9615f4921b5187b457723)))
(br 101
(k 5 9 0x11f13a2254ecd2628aa46454b903c9b498a265ec54584eb356721126335660994eace470d)
(br 145
(k 7 11 0x2c48b8c586892c7ca768aac404f52027aac62e16a770b53ba047aac48b94e790775a95b8ba242555e7aa661a2029eab71b11a4fc998ed0ca4cbca490e7ac95a2bb2928893a4252558858a74454b18bb0494a02cd3f8a4a3e9d11ad10b64750d4a89f9ed3ac10ab8fb354eb3)
(k 7 10 0x1018bd0c3d5018baec5a98a31516044bd6b6c508d2c54a60c062e3141dd7262d347aa3ec10f597a2f5b8688fd052f474f5294a0846cf54186b05a2a3162504fe53837ac42e562346027f08968c7e76b3))))))
(br 85
(br 137
(br 98
(br 104
(k 6 9 0x2845aabc16a639ad5e499c45368e19b294c5178383da8434a548f93e8d11f34a964aa321e24c97286878f9094fab42e82f88f8df473dd241ed6b593492d1a68793f4b0af34cd26f47d12fd)
(br 99
(k 6 8 0x14c6732cbf11a4b88b5084699c33a2d021433f10f1f3cab4204d645d2614145e72811e69a0de8ba4ce307)
(k 7 11 0x2125aa3ca3909ab96a7eabcbf17649c3c5794e24e9fc4497196d32ae5a9faafa3a7c939259f8a717f25ab88899656a9c5fc94da2b44bb2e1e28e8b518a3172cb444889972b08bacab4895ac342c5122255a838a51a657c1c272a4a2c8f3493f34cbb2be82890d32bd1283a7dfa2fc4497e9520e47d1144a7d4717)))
(br 104
(k 7 11 0x11f29c579469321e2371f5a8a763891a371f10791c3d7611b4b97651c7c5da3f0fa1a3447c52abccd31d322bc8924d462d45b11a9356c9c47e365188faed5a19a5dabe0ed301bd5f4729c9fa4e2a34d1715e51a4c4a8af28d6a898f9651315663eb504a9ecba47d1ab92ca8fa641be1e54d178fa2576fd)
(br 92
(k 6 10 0x47d2229d6b3f0e30f23e47e7f1705b4552a12b58b34b559a2e22c43d2e51ac48d9970127f1f86c9c2562a1131f598bb8bbf42bd762bd0147e2e27f0124a3bc7e1a47d66d3)
(k 7 12 0x21eb321e47c57d1e4f0d16213258c34ad939fac72224351747a1e2651731e3e132c7113177eaec6396629c69a743698ebb18e59863a5747938b369ac4fa2cc639669318e93ac44ad8ea70994e5177eaed4210959a2eb129271176fd11f8bb4d5a4e51f0ad8fb4e1a4351746c8698ecb0c7388d38bc1e02cd))))
(br 131
(br 105
(br 104
(k 7 9 0x930f5629bc9592d3d636316468f0b98a891a54cd8084cb342665a7ea55764a4969fa952a6434fd4b4e24aa258aaf0934c92e25cde3355e0eb592352b8b84c8d2244c717d1b2d918484fd5ca4c234fd5ca243888d254f294b16a71f)
(k 7 9 0x494a0a4a45c84929170d14f91b1c0be798f83f503391e48957c5c1ee62d4cb18692514f589bd661626f0692c4df1f10140abe2ecd11fa9a2e45c6f23d164ad232b3171fa8727e24b5345e3e494993f55f214a837ac566b9))
(br 145
(br 104
(k 6 10 0x57cb4668b5334e21ad1f43d1b010f647c21ea30f46aec2eca350a3e2ecc728cd223c4ba7e36564f22ec4fa8c4fb1e5a1e496a2496ca55ec5)
(k 7 11 0x28eb121f1f3dc8baec4f96680893a6a9f2cc93a3ec7588b12ec43deeb31464055e4ad357ba7c3888fa35625db1e4a09f80c6caf202c72ee2ecd24247d8e28c57a1f2b4344f95e546520fa8d3cb1e4a28caf0dec78bb1447c638c766c0463bdce213f012c4a5c7c27d8ef74d84f9ac296971f18ef721ebb4688f2ec890691ed2a4fae4958af63ca58ab5))
(br 141
(br 89
(k 6 9 0xb5122cd28e6880fd2f1f034a5e3e6f5aa241ed0f13e9166a7451c33c95171366f66ac46690f27d6af7)
(br 81
(k 7 10 0x2e42e6822e64ac516a2e66a7e89f504a0a4b35116a52824593f4762c84589355c8f73891a2fd5954cacd1d8b0d0389fa46d1d125d89f26a94d4c44ab24d553948d34762b445c88d809625d8694b4a125a9abd435abd8b17)
(k 7 11 0x90d058a5aa5447e6a16a8911f4bb145faec3492d3f682afa3b44a38af5dc5c2563e18d01018e3e8d9aac4f75c81f49b8688b98d3eb104fa6e430113586bdd9a2d4fd0449c56b0168880b444592e43c8f9ef2123efd5798c6593a3f55e4f83eabc40b364a51c87bdd163d47ad1ca0a531f5a82bcbf38a247ed646695b29689cd8b53)))
(k 7 11 0x344fd10fa0b1421f412d52a8b84a9a48fa1e8d1598fae5a3430d18a90f31d6213b0f0a9a24b15c9a29731e3e2e5eeb31ee578a5c7ea61469f21e21ef713f1f315470d0cd2d61eb316a49c49a356228c9362b1e76cb))))
(br 123
(br 145
(k 6 9 0xf58da22a71ea34e5647e23090c53d622b51722bd2d6289ab34b9256274b59fb153e2567a93627d5acd13e5cb4d662b49913627d5acd07d568ad51b158f25)
(k 7 12 0xc6b531418c7787c34989158fb1c868c54f827e222964b3b8fb4c2c49f6984785ca3d4ad317eb392866a4c2d4c78f94d57d4c90a2a5c98e2ae9531e3ed31a687acd972b21a4f86590d6690d5c98c29cbf27cda87856a5c89296425ab16a611293c3486cd4b907b2948b1129f9089722445a961ac55188793eb524e4342454ef59a8b5122bfa3b35671b))
(br 145
(k 7 11 0x639a30119a9d2c4434b331d961669d292b166895112b35c863c95a31f19632c65b1d9a47d115c863a36992b5a2a71321123b9eab52e4ad0f58db451abb0a13d5768f84ea055a18e68a8c29e1a63b2cd21a2a32b4568c765c7c56996a7468a707763b2c63ab463a8d62c5)
(br 101
(k 5 6 0x4ad0d31c4e962b306f4a98e2c49d59c7c86837b35664acf53158e93)
(k 7 11 0x47d15a1a34a1852d4d5ac5286264531eea6fd08fa74b124d5a2e466a4c66a9cb18889d1535ca4ca77eacc4ae6a255fa51917a1838895d6532405370d6683f52b1f40572434224a514aa34a8a386d4c50d7653851a960228eb717628a33f48fc04a9a9c284f5469fabb08f28d12234814b847d1294a8d4ac5688469a221c6f22237a5d6b1f11f66a7447d3566ac4669a28ba9d671b))))))
(br 139
(br 93
(br 49
(k 6 7 0x12d8fc8d0f11291966254cd83a645263e1b4919fea2699431073fb4d72ad21a264a3ce64a56c957aa02c1)
(k 7 14 0x48d2a9910219566a32064364624b038fa2a48e029b24a7aa1a47c59bd53b23f039a87a9fc63a3c7ac3c83c7e462068320689d7c18e8fafa2aa8a3f231eb0f88836a8d4a8d09540532d30c72cd32207432e48d26c59b4d5a21e3fbd525405826f0b366884acc6d56843e569560892a3f034d8a321ead21a80b051a18295c1da693))
(br 105
(k 6 10 0x47c2b451e72a30405479ca7e76c12d8990de59ab4a335c4c264c60feb328c31abe3628c5995e6f21cd621ca4c550147d3611563cad2707)
(k 7 12 0x2b51f314c1083ced8a4b64e0c14690762a4c9194a1392da942da4d8a9fa58893051f08948cd6c58189f1016684fc8d7263103319112953ec58da8c4c98e13a9f18d4641c87c6c05b81d44fead11b3192716d1b4fa8d9a0fe1bd1a5b0b6879463d4ff1b60acc8795b45421e6351c0636304a3091a664a60c7e069b)))
(br 79
(br 129
(br 101
(k 6 9 0xc51096294e8fb043d53226a93b34d3538a4b4d6614e3798c2b4899eb4cc560d1c1f66e18aa329e7f29ea79e8959fcc534c69a64629a6a7a38c523a9aa5a25aad92b1c173353ed5e3f23)
(br 141
(k 6 9 0x892b4cd14ab91fc9da463facc424b9494d651e26c5047ad58a3dd1f668bf60a6c3f8c112a6295a3ec4e8e255538f8318b6ad1472db054ed3)
(k 7 11 0x1fd9a62ab48498ac113224a424a72dcad5a24a265094a94f2b60b4c2959a6393b6098a8f11349424b4f35c8d8a495131727f24ac59da8c222b918e6a12ac124b3b93860c3460c4c3de7725698a313984b0495c4489a469da5725629ec29d092d58a66848e4acd4c81b4a51ee4acd569251eeb547892a7691cf49586d2d29ccee4af717942523abc7d829b)))
(br 137
(k 7 11 0x52e1aa30a5a8c59c6e1ac131c869072b58ecb20e12f538d84e4b992c3546125a39fc6692318d5ac724b0d65c9c4250d609474355e41c36cb4af305096390943546c50a32b4c113960c94999d9470762dcbe5647c86cbca485b95d1e36434f6454a68c14088988cbc8fc8c12a992247d95d1d96d3)
(k 7 12 0x1351fc9a96ac524a49e4626c295727f8dacc3043ca76a69184ec8e360fe831253fa432357890c9d35315460c649ced233158ecb0b56283f8c64d6a71b1016081f537251370966c8d6631460c050d0ad26e5e0ee4d6b67b2929aa6e4628c993046294cbf21a90a92ad13260a6e772509194b255690912725608ad14e4aa4a49526c197cada6f7)))
(br 73
(br 129
(k 7 9 0xad0f5435826f17223a95434f560a646093f9493f15a23c772fd72a512a5686f2cb05ef250cd264a729b095693b49c93c4c4c91e23c7b57cae222544aa1a7aa646295a7a8cd95a9c1252a12a36cad8a7ac258347)
(br 137
(k 6 8 0x848b6bb182468b9304cb9398b0d0cb9386f14792a127f5d8cb1bc9987acc32e8e468a316ca3c352b182a6a8ecb9386086f83b2d8ac7)
(br 105
(k 6 8 0xcb13b8fb1c183259dc34569256099611d2d30960a5421286a5582c797cac25eb99289925f25959258685c9f49906db1c958f07)
(k 7 9 0x1333b42413646a5582f715a255324d4b198f5f92c1c2b46f2661e0de4cae47b90f5d98f2583acc304fe1fd461fd3b5d8b19bc57cfe314df3b6381b4dec120e25495ce5830d2cc12a7ab05079db1dee0e65dcac182791b58ac701f9fd6663866982b318ac73790d2ccc74ccee1ecb))))
(br 145
(br 55
(br 89
(k 6 8 0xad18e47da6cb23e60a3618e8d34d97030659fda66388d9fc6697265b4cc7a7c1c5da3683996214ad32d9a0f592c05830f)
(k 7 11 0x60a0e90b4c484c18791343d215787f485a6cb092c1da643d760b94aabcbb14ed309b29e930f65c340db256692d6092524a53b1453b05a62b4c10a89f61e3063f255d93d47c669fc6087d5aa3453976254ad334b58fa6c095224b6a726e3ed312a1295aa131f4d88d2543d9f54e47b15970318244ca756a0e0ca992b57651c839fc46aec34e5e18b4f8185369ec587a9d96c7))
(br 67
(br 129
(k 6 10 0x26c5aa4abb34d0f0cb0f55aa1257e4abb468bb3dd368f0d3151a7c362253e362cc56aeca39289e8f34f659fc3d66a11a2e66abb09928d9a4a50960a6e4a16a9b29e4b64a849fd971f)
(k 7 13 0x4c8f72bb0f8490723ccb2656abb226838839fd96d311f1fd4669852c9ad5e3f255d83faecd38987f3149b2a2bb87c344fcfe6980afa8cd33ed2d1b929fe0e123251471f0b992a127f7b8bb0aec7d9a7d1ee5da643d582a787acc629a628c1dcad46aee1e07f929ec4951abb34deec7))
(br 129
(k 7 10 0x2a33f5dabc4fe4aa89fc4fe564fe4af702766b57658bb15e55cfecb92c7c0fecb2e53247e1211e3fb2d6a28c32cda4aa6cb304d9f50247cc73babc12a969fd96235768f92d7c5aa3e196b542432ca2a73f884a34538c7a78c5434f55ab2d1e265092d488a0486b1d5f47)
(k 7 10 0x1fc8f29e1ecb34c11e8d1fd6abb0b9929322ed6a28cbb15ed38989b32ca8aee1f0d15a15a86a4a8d878b5838991019391b0f65892c1da6c723e2f8c719af70f5335eea71253d5ef093f87bab65cc95092be9919a60a9e1eb3))))
(br 67
(br 157
(k 7 11 0x837bb2c4ac60c3d0731a26bb0cb89b4c305073185dc1d96544c50c53bbdc4099707518bb898a7a56f769c3428d96196c58985fc4da6c718e1f4fe1333f69847cbf4caeca30bb296a33e9354fd1b929fe0e30447d9a5d9f45da661eb308dbd50d2e4fa2364367eb94c90d13f949ee9b1371b1eaa35a8b30b59fca426e7e2e54af79284c96b3d16a4cc34878958dbd4b4a5228cd30de9b7bc958303)
(k 6 10 0x21f094a825dee87a54c618d0d8daec4ac839830d31deecb21a3158f1303eb2e56196958390d31e26d3))
(k 6 12 0x29e1e4adeecb044cb687ad51abb20ed30cd2e66a4d91a629760a7a9bdd0f658cb15e519768d316260def769c343150f0af4cc1d960b957c1da6c7))))))))
(br 129
(br 98
(br 158
(k 7 11 0x16246e6eb54948d91ba3bec44d6a2266913e46d62917da24849098d85ab351316a44c25773f07da05379489bbecb6a2c66a9e9a4cc8b2ec2066efbaf8b5424fba3887bec348a358ad676c1045d4c5fcee4a32cafc4d3b5a892914bf8493312b3b51df7071362ed969286593f5dd8c9fd656a58c9fd654e0fe57d7df723)
(br 134
(k 6 9 0x9b9ba7ea71132c69a2bc1474d3da2eb2b526e0ff3b4e41fe772da3bec659363056a4b4c17d896a7eaf9fc8f07566a7d163ec4490234a2d7f33)
(k 7 11 0x65a771922683a2c4d8a32669b2ee3222cbb89c5c4cd4783c24838b144c9d955a3a8d3e277174dd5e41d7efb14a08b48d359a5f860912b5177170cb22d3e5fcce26051a7c918997e891124dd36a528e9d94d99a6ec17dbf4488b12551a41d3f66852b34aa1625350789a3422cbf26e52cd4087dc4cbf12940b3452ac55b25)))
(br 88
(k 7 12 0x92ab423ac14a84f9834729d4b0d0a7264fb20e7dae4af94e4cc36ca46453c354a07d9975d8c9941b64659a0eb91a62469dcf5293d832ec70f27c4d9773f3689f24d660fb3b9e54aad92b341b4951f6890c14fe7a32c663a2049fd7436a841a4f63691a8ea564a3053f27f1b17660ccc60a367d97665d1e1ab5)
(k 7 10 0x15a4ab3434d5a5290d13d26d2afd6088cbf50d1f64dcf491a1ecb5a887bec87b2c92ca446e7e3053fa393f43e473d66a9c528fd27b0d4a9134644fe268cc742b6532508923e8e9fc348ea1e919638389b9f844cfd0784cf56a0b5136a58690729551929c4524f20da9992884a042f8da995a84d9e54aad13f8693f545299292310f3f9e899c34a8c9457ecb3d83a559abb)))
(br 139
(br 88
(k 6 11 0x51c4d1b34c254ad8a99a29489a36b5869eabb0830cd60a4e1e24d5e089628b98a95b29f23869297ac6c8ac3d46334968638dc3494bd5155d8cd455a6fb)
(br 98
(k 7 12 0x87a8caf14951c6c1254352a66a3646bb049eb68935860afd33458a8ab73f4cca328246abd561fa83a547ea1a815dc4c3f5124095319a4aabd2f5d8bb0fe4fa5e6322a5c982529124696f0c75b9795b48d3ea38d94d2947e99ac14561efb)
(k 7 13 0xd3868d37ec7c22da62bca334df71511a176a58682a972950d353976a57e91b3ec4aaedeac11133ed4e3ee2a08d8aab491bd50d254a090d3d51aa315a7ec8452a4a8aa1b2f0a6a25fa27e0d73f8fa261b135dad41571346cfb5385a94b0d24a4bd4aad1825447586883d452992a549192260a8246bd576cd)))
(br 134
(br 125
(k 7 10 0x9912325e2268ea358891d3d2f5d810e8b97c4c57c8c9792f2fd1348e8ea362c6c5d9374bd62d315a5296a6689f1fd8208f66d1d2f0a56684f5ad3d764b4146895a8a352c6c4f97613e334c66526e953fb0427d4ad35885f89e2251b304ee46c58b053ea30bf8da5a2c4589dc16c6558a7d827f0754f9073f8c15fa2d8b33)
(k 7 10 0xb548cd305a9fc8b6582450655b34162a99f916b55d88b69ccc28d325a8cb13f9ea2c8da8c5c99a2a55ad35385aabc6696aa314ed35882ad6aaf16a9392d306668da8c4fcf65298224d1214d34a24c15fa2d8a2bcaba4622da72f236236b53bc7c528ab2659a2258a15a991228915a1b45897d12474e2a95acfd7713))
(br 144
(br 125
(k 7 12 0xad3f451916699334edfa34d5b1514e1eb1b2bd6221e97c6c50e1e97a2d76b50a4a7a955d962cd044a44b9294bb2be5a295fa4f4592e59a28c4995aaf4f85cc1c2e65a7a8f57ea248aa0e44a04409723f52d44a9516c5)
(k 7 10 0x11504f5eb1b5d94d1171548d96b52361131b4595ac50f58da461968da9d66cd13d4a8a75c8a711b8faed6a224bf27c528af2d4832acbf44a2d8b1316a22c45cb58a116c51965dad55a32cd315665b149993345aed9b07))
(k 6 9 0xd3091a55ea27af524a48dea950897aac492a7b0714238a9a56a3b135aaec13d53c4dfa095878a78dbd5821ea43e4ab12329f8cb1eb1b87a9d9ab3))))))))))))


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
