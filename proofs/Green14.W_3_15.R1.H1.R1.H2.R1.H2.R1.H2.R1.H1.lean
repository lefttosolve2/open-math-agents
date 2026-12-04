import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` red, the next red cell at `p` and all cells strictly between blue,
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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217 | hxm
    · dsimp only at h108; subst h108; exact hr108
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
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 4 3 3 6 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR113 : Nat := 0x20000000000000000000000000a1000000000000000000000000000
def rootB113 : Nat := 0x1e000000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 108 ∨ x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 < x.val ∧ x.val < 113) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 130
(br 131
(br 93
(br 144
(br 161
(k 6 10 0xa712a5ebec9695922f1146ae45b853aa51a5e857c452a2548d15ebdacb0c4aa5a26c2e96a955eb5c22440a869211250d654e133aca7d72cd18a1869b2869215ea15396f4fe0209b6aa04aca7d731d)
(k 7 10 0x12f15e669722dd873f08d2044d9524698b5918a4d952214c629299b5bfe7efb2b2a286baf682264b75151d2aab089ba4973599f8cd4746ba5466a9c4fae525a3c6c6297a1731f4683157b557f84cb159b33))
(br 89
(k 6 9 0x5ad6351c9695e5acc58e9af3f22e29d5e264b545dae4b53f43e3b4303f63f49435325a88718a9f8b84b18a5d0c54f95e2e4ce810b54953e3da967f3b)
(br 67
(k 6 9 0x99c043c90252ba42ea545289940a0248a2430e8643d395165e496770d0c592a3e4092552be44aab24e44a91146d152d5c89928dae21a8ca9c2e90289102b93159a0fa2e50a4b07d428c54cced4b17)
(br 34
(k 7 12 0x2e4c3232ff0e9406b24063a465fe23ac50bf1923283232952328ec06c61d2a71014c91a48a6ca289f48a544063a1747b2dd2289a4af49f9f633457d147d98692d651d8d91d16a7d94ecd0a13b94e4ab0e8612ab529d259dc34a282863f596191f495ae22501314a18ebe41dc9da3aa7978519dc61a5e3e18acd132d73f8b91195097262b353f17)
(br 177
(k 7 13 0x8ca3e9b13380a24458ee4f87727e3e9515e4f5497f8671e25f618b90eec38f85b93e7d26661a36320e9418c34acb4f105f19d2a2558a1f4d780c540bec5a08b726e031d1867d88927e67195ecfca19f63f54230d8a27e0bb3d3bb0e3e142c58ebe418a6ba04ff5a92d7d92f4fd870d11f3b85c8fcc34b8bd053408968d19a9908525a94fe284c525466a3a6aae53f17)
(k 5 6 0x8da5e9dc344958a46d42f906ba64a53f862b34b917252ced3f17))))))
(br 105
(br 133
(k 6 10 0x22f1b48435d7a8e8952e68b290d74846bb468f2d10d5a9725e91e578bd2cc5c9665ec5e9f391663454a2d45252e5e96668c7417d2e344b337d3d720b54a9674516624c9968c755f3f)
(br 141
(k 6 8 0x2421cda3474fc90a72b91555e9474e5f3130c57c87368868abc5a8715ea6e7f1d2ae4841cd5ed1a385ca8c4dabc5a87b5e87b68ade7ed7)
(k 7 11 0x99b45215c92d4cd3f5b9663fcbd08aa7ed16bad427e7d27ed768ae45c9ae35df28687fccda23fc68ae44eb5e7eb7ad9ec5e88ea94ff096d75a84f1bd668b25e7ca1a152b508ea04ff3b92d47541494fe1ec71454f137af67e25525080bfe42b51396b915273217faf41bd664957a2f642b9a98f1455393e6269b)))
(br 87
(br 141
(br 159
(k 7 11 0x8b30c6899b4519a35cec334bd344b53586291b5945b5c475a25157a0a72547148d64449a250c75861428b1429f09985b459a6f06b9d83eaa68ab10d52dd8a4e48ab5caca2b1d5157a1c4d5264fb0891f57a40c959a9b)
(k 7 11 0x1ae731ac4953619d45474d7908a3a7725868bd315f223c9328e9d9bc5e99ab16898c344a13145098b378e95718b473a847af45e9a2f9435225053d21a688710e24b1bd7b476ba2c1ad2a4486f2dd474d86ba3ab9282a3a3ac51e254af45666692b36423ec9dc961a51c892548eb15f24b54525aa299b4718a5e99b5928637c744b5e2668815891937ceda29f))
(br 125
(k 7 10 0xa4a6ebd8aca44ed436893b86cb41cde64f88315962a7e6f211529ca32928f318635d8a9718b3913e419e6a90c328d066b95979b36423f4cd2f4d113e2e859937633386b22c9338b1417653198acfc4553e314464c54f862c5522bd378a9152d1106cd58854b3428b1941af5e733)
(br 133
(k 7 12 0x49425ab54949b92da3a2d7b491499d8d796b4496c3422e8a33441af52db18a0d8e872123a434bd1665092a2a4bd3e8c545ca44fa3a808b7356aa404954c8cd3151721a785d1bc8b0d61ac9b20cfa47516bda09290b94068b212026287186c756a4852d106cd0aac54cd37c75a33f)
(br 77
(k 7 11 0xc71350c94a4b532770d484464a9c557a7c92d8682f5676b90d8c2a49f6692f227470cd92a5f5350d7b0f05cacc71949615b6423364aa1853e52908f13364b53bd9254851d0b7629155e88ca4abd2659a8924a2f63a2f51d17acd90ad6d617a388bd59c5453c64274715e91559c745e98a2059a1c4b378c96773f)
(br 69
(k 7 11 0x20d4268b3488a1e8a8f396883404f390aa44066e99a7e23479952bd33643191667c99a3a4d75ebf444d1d3a8d14fd221c5ae24b3f79b149ca5aa380c54f8eacd90d4e6e0cd688ea48ca41070d548bd336321ae7162c846b8d766c945491d4958af39f8f91423eaa4d11199c8e954af4509a2cd0ea488f979b16677b)
(k 6 9 0x266d11a234667493e50d0fd13338c657a19a71688bd45468b35460defd59cfc315f24961a4b5a24e50118af934666334c50cd315a25e9c462ace7e6b))))))
(br 141
(br 97
(k 6 8 0x8ea1a7ca2e8f242548a768c3c5e9a22f4f945d1e0aca257a6f1a254a4e7e67086a929ea751e4e45a94b1d14ad79f82a52a6bd246bcfe1e8b)
(k 7 13 0x68a1e22d3e43c39a769f58b3466913878cd294a0a429b8eaf45e9a2345223461e26c688cd909cd3eb910d5a89fa2d7a204d11a2b507f68ae54628c494fa5094750c46a8c8b14a7f6888b0e645a058ab50abd2438cfd16bd159788346b35751ce63f546b94fb5c68a7e898378febd23e9fa429f1224fb4572434f9172294d62e546bd1155187f57c9f39b463a4fd0d2f427d43399461aca39fb45aeb7))
(br 135
(k 7 9 0x6697a4fd72a721a5e9a2293334b5522f4d111f4baa67ec32cc899ae14a54d5937cfc5e911295a333095a49fa24341629214bc62a1b2d54dad868b1528683a62642a2d7a475662d4b30a99bcce54d16bd6b8a92cc5e966672d69786f4bea689a2d869b)
(br 153
(k 7 9 0xb918a25aa5688d15c8f914ad135adc909f247cff68b0c3459a0deb9334ff5e83dae44fc9f9db456ea30d14948c89f68ac59a11e4fb344fbfd7a18ab51a28c8f97eac49f88cb451a7e8f362a9414f4abcc9e404be4e5017faa5868b)
(br 159
(br 69
(k 7 10 0x1bd4a1bd36b317aff10d5e890bfd627db344693626c929212eb153e598b324a1eec63153a389193164246a7d7ad70a518a6f1fe46521494df53bd8d71668e949908c592bced61bc8ca4b55119529197f915acce4314a13454b1d05f52b5eb6c3)
(br 81
(k 6 10 0x25a2ce3aa508d5a96ed71155993b22ad120268a949b8e89b3edfebd1a29d9f64d8d18591f54853d7b0b1436b97afb909253edfab906f588fb4757a0e28127cd11a24fac44fae5aecd)
(k 7 10 0xcd0fb90ae426d6a242fb5cb5c3ec408de9b5cacc1ed2252859d04b54d9210fb415c87f9727b0e235ceda2b70a9346b614ad10b28faa6c658cf92a4b31ff214d92d0f32ec8420c5321a4a9a2549ee5a0a6418f65d152ff90d8df6c3)))
(k 4 6 0x96b5c4f8d127d6acd242b911ebd))))))))
(br 124
(br 126
(k 7 12 0x95a062fcbb30e3635c5dc2425d1b2ecba399eec38fa54819372562fe07498e81ce124258f371095f8af5d987498d8a4c74d713d27699d2577091333dc1bec6bb9e8f731c95a5c58d2abba4b0e3ea10d781845b5cc395a361773d176d71333dcbb9ea52c38f84b977510ee45a6661a863ac5176628c723e59aec309e2c552848c6d866b84e54af18e87129491236388bb4aac61325)
(br 121
(br 98
(k 7 10 0xc724abb09e974718a82e8e2bd92abc07f55bde3e08f5793752af492a7636c312b07195abe2ad71169c845c558e152529fc8f0feb731c5e91aaf8dc4c2ec9ece4579c6a23031b4cca48e3151339ece54231c39c6da31d)
(br 104
(k 6 8 0x6b98630e660854db0def1f17a5a96e63895ade671d18e84c4c26d7a638bd25a9a936a56190944c5566e2aaf19fc756f1b)
(br 94
(k 6 10 0x9691f4552125b1b4da86951ee23af7272429771b4d8d75bc942bdae4ad2f8a826cdf2f05da447d23caf5bcce3a2be2701)
(k 7 13 0x7da541424ac7c4d9672552cec4aa7a92c241124d966a580899cf446c05431d16e5291d44e0222aa54251d212458a98dc4d42c70b78e8fb27e7d9292b14247cce021414fd6e9aa864b3ec4766695a270116e3c4e244e022731d47d433d4e82cc771f5e32523e8d8176931d23e95cf56ea1227015291b0df3f0fe47d2e5dd0ca91213893d5091380cd52ac3))))
(br 91
(br 141
(k 7 11 0x10d26ed1063a75225d89fc368ac308d2743e94a5995847d3b251453eb449cc3523132aa5d9a292c2418737428c3294b52124ca369228ea1aaaf192826d4e3c64a1e250cfd869d0854e5424fd4378ad61a4dd5113261a858a0e64f8ff430489c51e11a714f95f472a2a4cbc434bea4a4a15e4daf4c538cfca496f496b222499aacdda31d)
(k 7 11 0x488613c4854dc744063a0aec051e62c764b331258ecac30ca323b3313e95bdc315866ba12bba18bb0ab8ecce4b1f24a50c509a24dcbc42a5e4bda32b09b978a1a447d26e7f258e84c94e68cac9ba7f256bc0c057d3e729b639254bd2b6986b07d699ec8f95eab9984cebf25091498699f468a44f64dcbe0713))
(br 141
(br 98
(k 5 8 0x4ea7c95b0c95a7313068abca52d93a2bce31d0c716a4f9255da6e3a99)
(br 104
(k 6 8 0x14a8f8e8a32568f27da6b522611f1d4d89b4f89927c4da954ebd09327c95a3d6a1224fa8e9b0fa4c91ed35eabc4749926d7a4748f5290ac3)
(k 7 10 0x11abb122bd08d5f8af2957a61a3c27cbb2957a991134251a2aa8d8e8aaa351d6391d5d84dc7586a103c536c32ed4a1a67d4756a474c72128eafcac9599ca3ac34e852b0c9da268ea6c5793eaa89147b4d7b250912ee4a27efba285f98e7518e92a462611abf132bb1a6b5125488a778878a9ce2bd8e8a2cac2ec4a94e7f4287111d4e9fd1f431261365094f1d42cfd870d)))
(br 146
(k 7 11 0x1031ae61976849fc212fb9f9ee1b51d1f4bd81a6c2f4bb2bcd611340d36bd3e91d4256644c1bd7b036bb4c99852bdd139c97644d1d176d781b14639a618a63a951d425ee274275865e9c452a26d30a578b166617a2f5a662c4d091175eb5c2d5e268c76068f0c74e97a0d74eafcbd14abb3f8bb14ac71038ea26bd4d863cec296766bc5c55468c76669cc4da6a3)
(k 7 13 0x3ed214351d1af1718e5ec4c1a280a96762ecbf6b846a84d10bb4697aa717e5e9c435ea27bc063a206bf202235a286b1c3452280af62618a6f1771f18a9ea031505dc85f6af14640d7e4ad335788b26d8e344c569c4c202a55e9035f88d6387ba063dd4abd14ac74d8b369881881accce9b6284da84c5405771d0c590b5d332f))))))
(br 138
(br 98
(br 137
(k 7 11 0x1c55ef31561235d57ba4798e935479bc656a909b2ae1e30e36132c32fcab458d569899adc2e8e2f3081a0922d557af45b8b74891b3545a8dab750c0c9c8a929eaf14f5794a8b798a7a34a9748a524448a827d5b8b71e68dd0532c710311fa4c6d6e2d4af4b53521e8ed25d2d1)
(br 155
(k 7 12 0x2c71109f9f8d7458fb5793f40cc74c86bc0cc7095d8d3f4cdf6af33bf4579862bc57b1c6395ed18eba43fd5ed50ff35e064758e17a639a30b57adc0d1a4a829f9d85e89b68addae2ab4109b3fd263b1b)
(br 164
(br 142
(k 5 8 0x13b46c2ecc734e771f15e18e9114ad1749fa1173f79a372b)
(br 102
(k 6 7 0x27c811aea52342457e205762053e99236999f68f8a51164c8c72bdf68195bf45d8af9593f43cc30717dabd5222c9914a57bed8ef3)
(k 7 11 0x8da7c4abcc5b8bd798897eb5c7e8952057a43cf3256285762a4b32f5e7596185ebcc24d2a50902fd142b76b8bb3f5fe5508f408de5b85e9fb592dd8617af3049cadf6fd1a2b76b8fd7fa44244689333b1a247b5e362bc5e9334acbb5927e8db5c7d9333b798d122e0ff177893d68cedd247c5ea073312a1fc8b3edae9dcadfaa5)))
(br 74
(k 7 10 0xf31f695bf48c8d195ba423ebb4c9fa74a944fe362669faed1b8f839cf474cfe562444452e57cac479fb0f12b57bce9ec317626681cf51f889034651f7ebfc5867a2bd4115e40cf73d888b529eaf038d5d5f2b0ce2e8e33f7989ecadfad7)
(br 65
(k 7 10 0x4cc90cfc6a8c779d3c9f86395efb34677192761e6a52bcc3222ff998d5186e98bcf49aa7a2ecab998c734e7623a61ba4f39fc7c1a33b5293f3449fc747e9e74f57887aaeb1cf5390f3accfc3cd5e45d3d8653d39272fd1574fd5e63bcd9b2b)
(k 7 13 0x2533f1ff3346c0fe45a945b96a972229f3e8e95851e58539508a530d672b1ff190f3a79334ec59ac290cfe3e152f108ba7a068bc4435e22d19e93314a3fc79b34d740922689673f2764fdff1913346e6a35cf13443463ab39f91d35e2f3dad97c9c9ae798aca3a16a7d9a33bb6abc5f868a4d5e3cd56cd0d35591b4f8af16e4fced3fb6b5e5627f6108da7daf598f88eabc4fbfe7a71))))))
(br 104
(br 116
(k 6 9 0xdaaf0a996b0c206d743e7a42c9eb4e3a1f4419af3d4758620c914447d1471d1a681cf56ea514a5781f53b8dabc1a65b094fa1e1f45596f2d26a5589b34d4a5bcf5aeb5)
(br 136
(k 5 9 0x994d87d54b0c15f3d21e9b20241aa5862a495b4d6640d1b4ad6ea508f26d4a47c9acad52cd)
(br 141
(k 7 9 0xa526424c9f6689927d5ec70996695e335521229927a8552b0c8e94a525ae27b095848fa7b410d72e90935d1d38d253eb508f619464ac8ca455e4754e10aa54f8a71c4aaa15aebd1415263a5265a0bad707326e6e9f9e90915f2b2931d14156e7a47692d75a8556769f22691137aac74b0aaa9ea8223c8913691a4b5d7ab7)
(k 6 9 0x57b34b50af6b8c71531780a94226d38ea02bd2c68ea1e808a54f47f9f44aeba9e97495aaacd5492b474b30ff33af5a69909b579a68f869d9e26819031ae52b4e56b7))))
(br 116
(br 90
(k 6 9 0xb71746d9e90b16e4e54a6d25461aa4faa108b52895d14fa468d79ebc4598fb44e6a1a6af1162cd5ec395869b5e2f01)
(br 82
(k 6 8 0x40cb31113eaa47e91f4ad3e4ed52284d727b098182bd327dcad2f59aec234fd08d9ac5d2a25c8d8f19f9fc2e912af54895abd66c3)
(k 7 12 0x204bf202b31862bc35dfabb03e9272b7eb0d2a206b76a835d16135849af1b4f88ba1245b5e06bf05fc5d16c32124fd095b88cced3f4dc4ceda7ea3b494d55ec746a8431d326a8c74687d07d46b1e263c4ac9228092d88a54808fa5545bd25220fa2bd3f41cac91aca3586a9)))
(br 128
(br 106
(k 5 8 0x2857e5aa2c4edfe8ea7cb311926e2622c26cfa7dcfdfe2269b3fcb74655e0af95c4c99bfda6bd)
(k 7 10 0x23e2623c34ea67d7faf4469175d98e13389cd57a17a9fa429b0ba5e91a30cbb2da89b1cfaa94ccbc4fd524cc26e7f2f5e8d31a6bd1365eb1e26b708d619fe4cd2b45c59a568bb0cc752c44958af14f2851a8b15ea999890a6b2f5d9130a7c4e5a8ea958e18e12b5757cac15f4f9acbc3ecb357a3a6bcfd7af3))
(br 140
(br 94
(k 7 11 0x2dd4a890d54192b4ec5567eff5392a44c84899fe6b8d32bc47a2c955293f08b2bd1e2ec8b2bd4e44d47391fe28caf89b54fa8115e66895c4c9fbfc5155ef30fad7538fd334ff35cf37d9c45f9f64ccc33ec5bd05123fcbf4a93f4e44cd4657c6ca2bcc35d13a0adcfa91)
(br 102
(k 6 9 0x14ac7282a925e9c952245394f89f4bc52ce58ea30ab14136a844faee062858e1fea11f6819037fd0552fd0a0a2caf4f952d5)
(k 7 13 0x1ab4518e5fc4c5f8fb1fa7d5dbfc7eb0c31c57a126b9095d98630d8f1b1165d98ef3469450bf81b5c81bfc47d8e4acff4ab0dfa2bc598af4f9f457afdaaa109512a9f14e8530c508fac78d82866abb2be97a76c77986d0fa9f2cc235423eb1ca95b86ba0495aec59b0c177419db1dfaa5)))
(br 80
(br 158
(k 6 8 0x26b1b3541f5aefd0994d63612f4dacde635c81bfc46e0659a95fabb1352a63627e9aacde658c3eaa49fa1eb37eb0c579ae176c34ad524aca3598ff0dea50b58e9769b2568db5c9bc2606b7)
(br 164
(br 126
(k 7 10 0x11d63c2c6399a35d6f0316e474d75f91d63c6c116c75286397e8d578bf6b88b29c63a659a2bd1b12b632cd872b176668c74c843a7ea92ccc761c7c6392b4fcbb6b9634fc9fc7c4ac6d862eca2a76c7528811745dc0c4690252b1d9afb)
(k 7 11 0x1226b857a7c916396115e995d84598f612658615245b0c84895a76a7c4edac7798ff2bc912ddaa8d16e31de609b1cd6e8d8d881a36b76ac745498e2642958e9b2725d9ae4fcd49c93ea98d89f0719ab1c2d4fb408ab2eaa5e62449f2bc9b0f357aa5aacd))
(k 6 11 0x226f346cbf8596e7d18e858b331d6f1d2422ecc331e3631de621303212c74856e8d1212071b4e5464ad137989b9b52118f0b4cb343360646d8e8fa56fd)))
(k 7 12 0xb08d7389e214ad79689135c4ca957a0a563a34639872d0a5858f12043ed5e719aaf5e63fcc31ae7f93347eb23c68a3ec46df6d730cff48af4799ae47eb247d764ed8e2569161a95fa3cc2fc6baf4bb8d852af5e67ea042ed322ec2e9a6d72663617b35799fb41069af6266bbc44ad170fb47dfea95d9171fb2b08b46cb2a961c467a95)))))))
(br 89
(br 159
(br 107
(k 7 11 0x13b11d4b96e3c5fb2b0d3132bb928389369779885132d305d61a5dfb1f1d22ed47170674d9a62ee5e27485174990d14daf49c8bd4d9a68107b69a95d2294950cea1092a15d2bd12625c2e99d563c4f6b97ec3c34c9dad652a8e4a4a49d8d3b5c952b14a22ca75ec65d224c9907b53ae445919494f6bd7e83450d9dc74b5a77251a213a932d92529cd13dcad6f03)
(br 97
(k 6 9 0x62a4c62a952f091256c7256978f92547c4dd0d2b87bf4458977dba48fa56b7063c765e8787da5e3e25c7ea2e56f3)
(br 132
(k 6 10 0x3dd0f4284a86f3ea65762a268c76072525290a3a2ee4af323240e4a43e5a8eba427cb18c892c0c929252563ebb4d95e10f4b9772d2422dd4310b1912f0b40c7572d5048afd0a31c8fae52efd)
(br 142
(br 82
(k 7 14 0xe91d292a8c494e950e1e858b9428379392fadcfd18b25818f318b253a5768102fc94a78c8b71033ba658a74a444650a5da845b977010fd5ca021a501224b992885a2cbb34dd2f105bc9463916f315e45ba5e24bc2dc9b51c9606d1)
(br 92
(k 7 12 0xb51e6c512e5a8a742aac629fa9309f1129b5793a3cd2213e912054629c699466f42af429d3a3dd0325d8a27cd327242a8c29cf7035eadc09b42d02af216a39c8a313e4dad60613e4da05762245b926909f48b94e28cfa5aa052e29c12e3394e812dc6fb8a85012b2aac850ad5)
(k 7 13 0x749fa5198e4e4f140d6e9d07712e5da065f1fa25cbb749e69f40845bf4f349885a5d035bb143ccfd258bf0ee5f4089f0f6f70be1ee4b030f6a35baf410b9ca06772065f4c84890abd16a9f258d510a99344971a231cbb4c97c5da7d0243d0331d2617a62a069917ad15b885a8c459a6f11aa971aa43d1f4caec9c9fa204a11c5aa92c0cde9b0c595a1e08b5eba462bcc498f345b549ca8e16af)))
(br 92
(k 7 11 0x47da297adc176f18f89d10abd90bcce90fb8ca2e45e5a45cb52f642d504fa84917dbf442e7225c95c7c9cc2d6e04bb153f170ce379293dc3dd240c85ce447e5b2b2163dc3daa0914ae921f5e31f13e498ce378f13dc3dfa4944295278c7de74f24a485e66aaba2c4a524240e4ab74e8f123292c0d7a45d259683ec7c27d397dc648196278c95fb3b)
(k 6 7 0x11f1d21a6a77ec643d8fd519a61f52d5da072505b28df63cca3858993a4fd17a80bcc749e61d5016ac2e8aaf))))))
(br 135
(br 142
(k 6 9 0x2729ed3c4e50b7495d0c0a4672aec2e4b4728ea4aa21374909b92d44d1adcbc17a5ca446297297558d12e6162f43da94d55d95158c25dd24c90ad721a68a6eb743)
(br 132
(k 5 7 0x2b7113ccfd2b7251fa85c7c4b897559211fb355c89ea5aa5689351f52d14a9abf57743)
(br 107
(k 7 10 0xcf5356d2b2b2578e65dd0c56d36345254f5a72f03db4d4b1121634e56256d39785ea7b2b0da4e8a509d2bd37595ec952da1ba48f91f4b4195762457a5cc9686089a4a944e542c328248af4126f19294f538274ce7b61ae656fd)
(k 7 10 0x3f495b5418b2b6a84dc9462cadd27e99c7e9254b5d225696a5c736ad0c4ad2d748a934daa25371444f17e9ec5764af304dc95113f6a616c4b62212e5b19eb2aba185a66a62c9426a9d3889d5498b1114a0f6b988bf656c3))))
(br 129
(k 7 11 0x1391d27ea73190689e3696995f53e732524a90a5e1f68ba771909da7c945196e6ac853eb90e99d9214a6861aa9f9b89dd3d3792c240ced306792ba4fd3789b92109f25a1c2c8ca425749d34e4b3b0f65bcad3e28d111254e88b5eba495bf4b75fb5c4c9a253a122bf4313685d3e7226c4253eb96a8459492e69f2b7e8afcec17a5cc2cf19caa34f928c55465f1d)
(br 123
(k 6 9 0x28d5f1109cd3e2292a871726ea29094fa3a28ab930de71f1e69c9724450da28a4861936a1aed6e3b2f1fa0af8cd14a7bf48f921a7add722152514f5b98af33f63b2b)
(br 105
(k 7 10 0x4842c5219cc947e8d5908d71fab99ccac2be42969d29c857c850992d1c3a495b5425ca633885ae547393793b19c4ed4f85a8d3e24b3b97c5c24a88b5e429682469299495fa132bb42c5764a294957ecee131f)
(k 7 12 0x25a446423f656fb11d485639784ccbd1117284b54425aa4b65f6f8b921052d24fb496a2fd4b46a840a5448a95fb098faec45e722e479abd0d4742dd725792f4ad869d9083cd52c315e2dd722dc97a6e92bcd869d0912e56ec51179c8d17992b888959e74f18a5bcee4aa596850a77193ec8ec2c5155ea7ac72b47dfa26f0b45c276bb7ec7e12c7))))))
(br 159
(br 82
(br 133
(k 7 10 0x2e4254c54f89921539638953449957c6c8f9425e8fb42572149a0c758afd0518fed18e880af4c557850a0268c758ef308ea5d8a4747f5e8b512eb96985e9a31b4755ee9074d045c9a3098f85ececd14263225cd340c80862bf539a08b984b1c3a6825a9014caf4a18a487facd0cba1dd034c8f174b463ab7)
(br 78
(k 7 11 0x2dcc331c5196e16240adcfb191862a5035b8c30b78e8fb9daf64a891199ca4a4e5255b85ba7c42b1d6224a7b17a8524ab778ae41f683206913c44952278bccf61e6ab11d3bb1d321ee78932bd272c713b35e4b035bb145a89f2a5722acaf206b7244f1628af16e8926c51a0c46e7281a9c29c5bae63af15eba43cc2a61ee928cb75e87dae58f01)
(br 155
(br 141
(k 7 10 0x18eb710a63a2c63a8c4f9e631cd18ea6c6685ea2463a84c518ad18eabc1d262bcc5910a749bd161bd5e17a468faf318e3a57a68c74fec3051a7cd612a28d3eb93445b936bd12ac33f8bd0855e92c2fb0d16d7)
(k 6 11 0x2069b1aec50fb5e88eb15566b95e24afb63bf429cab30d16474fb57ba43dc30e568b18ac78ebcc0fed7474b9688893459a3fc7f2bd7a24afb63a8c27281404d18e868a8cc78f8af10ac795a06b7))
(br 177
(br 143
(k 7 11 0x1495642d8d14b97612a28da32da4bccb08c712aa38c87f28cc7334a93c692fd054adda627c549dd4623278a127727d760d1559764d9dc549094f91d18695689ec2e5524a9a25b26a3467a3463a5f4b8fd424fee9)
(k 7 10 0x80a7a505fa3f53d74cac405462033574c5c5b9fa16e798b79ca84d19e8a09e2bd45c959e2d17485e9a34317ae980c7408395bdd035b8a322c9985bd0656f7256fb40dfa0bb4f8bb3ba545b8fb578fb45c6296f034fa0c7da2e5b491504d18197dd319))
(k 7 14 0x8ca2478ae422586474d74dc6c3edfaa18809a31d978c72bc87b0e369903fb0c6198a6897aab1594263e8ca3abb256afa185ca9caf23abb23ac3978af1aec38dba46395e2b31b47d8613657c6dae236d1848af18abb31c12e9917586d18ebcc47d2e35cff3b91b5789b37a8cad8d199a068f8bd2a48eb46562e4c526c4755968b5e36b7)))))
(br 68
(br 91
(br 142
(k 7 11 0x90aec26d2e5197681051afd3a244b926daa3dc8d9fc30abc85a5d8a3ccd5242c55da7ca089c9ab711ab4117262851a6d3a818c84c96af18689b1c4355224da764b03103518c326cf33a52e0c2af40c74a5d8a14657936714956ad113635cfe13a7b2ac3090a9b7b8ae9848da17395784e9ecab12533a6e062374140474a923a682264f380d8c3ce0295c8576bd)
(k 7 12 0x2fc6c95a330b1215d82ee3e8dd655247d2b46da2c30d32ee3e2740c7595ac345aa8253af4d18d89ca831b1413ec6606d709104dbf6827d8c89c9f642ff17a9c85e9ab418f93330c2a53a5ed063213b3b9292d2743452e54a34276724287d54af642b911913b258192d495a309))
(br 127
(k 6 9 0xe94e4809391aa749fb4195c3c668c52f5d26a8b9314bd7ec6480946116bd21a62aedaa3149caf5d2156c52e4bd7ec749c90a66846db576334bb10d5a8a966ce54721)
(br 97
(k 7 10 0x7729c349fc539523f974388fe6f1529323a1767f22e363164a315269911b47d1d5e91a23e3c636d723e2f48d8dd6446c266a14e57b445788fd6576bd11bacaa4ba3448e976bd37ba433552344d22bc749fd7a1a2691a274a343b9593f87d9a52557af66a1dc970bd559fc1fcc55eabca78772bc7facaa4ba254d118a4e8bb4daf4def3)
(br 107
(br 73
(k 3 5 0xbf206799fab91e6c5)
(br 64
(k 6 9 0x66ce4314d326e5e50c5ea6cd31365db163699055b456a2357215f1b6297af31194e97622c9d2bcbb5eba4629195c8ab2bc8ca9d7afd)
(k 7 11 0xfd1726698a9f08da06b574a342bde62bcbb74af428d7e1fa8da8d723f4f3558f31035f972fd11b40d7ee9468a727ca8a828cbf457bcc1c6da46d0323695a2caf2eeb2504d18eba57a4b2064a9a22fc4aa42bb4c879b14458fd51afc8d9f646cfb5193579ae53e1fa235e6b91e6c555880cd54911780ce4749e646dfb4108b4f8fb5595e4054f190d32ed3279c857a5d)))
(br 102
(k 7 11 0x3545191a4f8a0aa5aab90909fcf64d84b45af44f92619d2f46d32126a12f445a3622e169f119a0aa5fa0717b8fe7b216274b1a86328b6a849a2c4190b8ea04a92768da169f51afc519e626d196a89f26ca324af30be4bc814da6642bb1521acfb5e846a169f5184fc84d125e8dc3424e1e7dc9532484459272b0fb5ec95e6af)
(br 92
(k 7 10 0x68d0e3a2bd1d49881a753ea317a25e3a3c4a927254af55e2428d5dbcc18a714f97a29d4f42502254a927de2fd1393e9395e8539464dc75022544b63e38a7cbd1464b9174257681b0854cb462c745593654af68245c4fc743f89b42af602d5)
(k 7 11 0x3a4a30e946cf362a7c7e9e6465d28d17e5d9a2991fa858a914f392ee3620cbb79af41469f4e88540daa5d8bb6283ccd55da7cab5e84bb144e48540d4ebd1164f862b550214e5b4857abb4d8bb0f3458f34fb14d10e93090b264f32e2e99c8e913646a6576bd57c744d95e15f5d1228523a48c0d7e2d44db557709)))))))
(br 75
(br 91
(k 7 10 0x475aaa11062f85f7fb1442d8a68abc9598a18b2b68b0c849863fc30cad0ba78c38f91d242ff40cc7629032323ce3a90cac61c7da27d10918a5ac76066385a88ead4e31f68a6c0fb0331cd18e85f31c3eaa495a169f34632212a7c2c286d14698a6acae420c32ebf43eaa4a0a16356769f13679b463eb9)
(br 106
(k 7 10 0x2424752b38a9e1a2164d916af50b3440d36424ff4aaec7f90b3fd5ec528650e529587d18a46d8ca49c53e18abb09f8ca3b031771740881c6469c7c1f72db1c5c948fb96c2d2a2570f103171173ed3f190ba40c7d5206f1f58b2b2aab0c7c80c2d1907a5d8bb4fd0e42b9)
(br 116
(k 7 10 0x10958aec7f9ae4d89b2bc87a56ff08d95a3ed768ad45792b4651d7fb142548eb150240ca911f45e5a952e89d5884a952531fe9a9ec2a4a63e94e5d1aeb54689ac5c205416291b1d0bb2f8fd4d5af1f4fae450cf38f83a8d246c7c2acfb8b8a18f9748ea1affb189ac5c254d1378a1544bb1f11d95bfce2c3)
(k 7 12 0x5262e85b348c98e1fea911947d52a123e176569561827c5d4aabc47d19669fe3fd2b4651f61aa58a2acc314e7dc0c5590f47d86a905d8fa1ec726684851c7df69f5cbf423e1fc9b2a64349668a96181763e17642c34aa0211f66ac437b0c0e31f6bad5a214342df72105491b6d276579aecd9090b1a28d3f63b2b05d6195226ca926a8d6887ea6ad74fc7d72f3))))
(br 54
(br 102
(br 106
(k 5 7 0x14e4d9c44d94e5488b13e9b58c642c5215d95e2457e153211c54f0d)
(br 121
(k 6 9 0x2429b0338fe57af53671242236c79b89f0e249b1c57986a9a4a845791f4953e2acc324d52c518618a8b08d24c992e9fd56d1)
(k 7 12 0x61a8450a7c5a8b54fa6c4693638a9c26e4a4e451c93538af6b88118e81a4d37253885d937494344693642eaa86c6d4224c7b22c4a52186a6c6394e57c6c538a72bcab3890f35d372568a641aebd2c4e2244b1045aac9b1aea75e952589c63220d3947d0b2373723e38863a4cab9bd245788d24d8e27d63195082328b2e902a12721fe49c6537a0aa58afd)))
(br 127
(k 7 10 0x4daf4509a22c49b86b0c50890a6e02bb0a1548a75e92b4658afd04fa6d7a0b645af54e1368c89b8eaf55e619574bc3f8954fd8d76e908ca6d7a136af6290d475190fb215db54748e916b03688aacae421c4346071d10338a732b4861a176a74242449b3a6067bb4632b7)
(br 107
(br 91
(k 6 10 0x3e9771f24a136b5264a72727d8683e87748c957a132f110da8a7a8568c6c345098c8d11324dad5099489d1c4a13463a1224daf44dad41f4f64da764b03)
(k 7 14 0x4642457a62ce44e97a2fca72bcbb469562ac8b2ed334913e538c50494e31b4faf48dafd160b58da7da61171b578e92361f8be90a657747061a84b12a85ea1480a349d10a74a54d23a45ab0e13350a1a6440d3ae95f84cabc7eaac266723fa6c1ee1e458749fc8b8d87b81a9d7a27cf3628993a576811035f98a93))
(br 132
(k 6 9 0x2bcc316ed10c331d421d2b76887e9d2c31d27eb1d2a6a9843456e1ee45a7c915f8d161a1424c92a369f24a6a9d2915f8a134425a767d24a4fa6d6f03)
(br 97
(k 6 10 0x958c78fbf448ba42be6a37bcc95adc0c7a4a34fd509a21d29b3f4de3f5262ec2753750b1c8db456f1d)
(k 7 10 0x2a5fa79bec26daa315fa7990d4656f0b15229e725d8bb929393461b1b0a71fa40daaab1037ea857e285763dc3ec0c81a9c8197624c8363a842f97ad15b9390b5689426117a50aed5e2ec5086ac35a668ad48f9d2465013442ed5e46d4ee94086ad548c8f7929f51f15e5dba68ebd1ee1855e1f4993458e47d1b4857614f1943450d7a3893b2516ad181add371d))))))
(br 78
(br 92
(k 6 10 0x29c931194aca0c948ab71ae61a546196ea91466191b3ec87ba43fb5d4e46ca75baf41f66f5e9396188d9bd0f498a95bb1c29cfe1fad712528ade06272668fb81b5d462a492b358e9f)
(k 7 11 0x81b5c5489f6b874bfccd35d56c508da06a74d892a1aa7668819c487aac6998a4a8e29f236214cd8793d81a9daebd152c71017f8388fa7fb15220e248af4c74d869a7cbd0a11c63a959091f64b036badc2152a1ae71254c51aea75e98e1c47d254c528552c3))
(br 133
(k 7 10 0x2fc6a9a2b71aa5b8b768af42856ec518a5a97a63a6c5f96e5ac24509a222d8a1a2a96386ac35195fb342de063ece9354bf21268adcfe11a7d2ada62dc9b1e67ea7d8e2434f122fb3447e8613457b490fa7e94f344fb5e99a830cd4f98e53d7a2d4cd68c7546b9)
(br 144
(br 102
(k 6 10 0xbb46a9c63a6c869f6176a1152d118e5db163635ca1c3cfb92a642327fa9d16464b95db545d8a92d454cada231cbb5c8990fe9b92bcc21b3b0de9b35e367f841933393cc5a9724cb5df6a3)
(k 7 10 0x2dcbb05ac6d018ea6c629761527d3156e14254adcbb315aaff14e4a9423147d21aff4c8d11529510a37a85e6176a10d1284539067d46aa56ec304747d5da658a4b51d146315322156f0d5a8991164cce44d8953f96e85132bb5eb5c27d765490a2a4b717654b565a2163a2ed1d10a54adcf33551a0c74da144d93ea92361e6852a63e7da8d7ab9))
(br 56
(br 102
(k 6 9 0x5a952a72fc4f23a24c999585ea6c40a664a7f14235d564957e2564b35d4e8b10d46552c721a2fc7daf63217e913cc5fb5e4aa3)
(br 84
(k 5 9 0xfd1f443d4e7daf48fa722b25d24cb7959e623e869fe1ec318a6196e356562e4c387a32ff)
(k 7 10 0x434c716ad117224499618acc6daebd18631d72081265ae61c356a1469b1467d1ae991722ddae61a457b390b70fe9b5e85bb15ae3148794ebd618c7122bd5c85b1fc11b1b3cdae8b5abc42dc9b0929fd4e4956ed75e895bfc3463a9b10d948b795a3a264b792b5d6a17a7f0bd558bd5b8bd4fa44b513e50d4f5ea8d7303)))
(br 143
(k 7 11 0x549e2c508d265ae16ec548868b5cc3508c52f4b53c4a94dd242a58a509aa27cbd2a5d28307f2ed8616af12edae9517a1fa5ba8cc71fd3e31cd1428c72129f5d85ab544b6b2e90fa309021fd42fd548f316ae93f5e2b9)
(k 7 10 0x1865dbfc5dc0c468ff548ff629d26acac669ae156d75e868aa58e3cc50bf586152e913655ca46a850957297ecad730f1e22f5d2808a1adc26d7ae96889919a40d36810e95253e911d2d1628d117a68a3487a069b28c95a7d7216f0317e6198b0d16ed150c74334b95183357a54bf461addee3445b8bb629729f0c37eaa5fe2ac4faf4b913e505aabb21268ade0719))))))))))
(br 82
(br 173
(br 99
(br 146
(k 7 10 0x27cd32dc4fa6c878518f642a7572471761fd72fb2825e8bb408f1ae8ae97678bf478b4d2a575367d11d4ed4f3d843aed32274bb26d6ec50612593618a4b1ec9b4392d4251b2af3943e160c39c99a910c324ccab14e94f4e51b22e958f322e599dbdc58c3cb68f)
(k 7 12 0x7bc641173347c4d0f08cd763a2648f8b9011173311626e0234d725098b398991387cbc1a262cb626176a116eb91514c9512eb449cb163a13e8525eaf97430d3b393dc4f91f098cbcc95a1e1ef2f8cbf442a1e0cd2ee82c52841dc8f66b44ba465ee047942cd9ac64478bf2b10b374f8cd1f6b91f68e84d6828f89b141bc6d66a86731b))
(br 104
(br 141
(k 6 9 0x4750f244b6a707b95adc4746f23d161e31d0ba44cacfec321e1fca318a8b2e895a6e7f16ea322d1226ca322d6ad72c62f9361fd0b11651cddae9f)
(k 7 9 0x10b44d17222425d22232d5b94625f133fd1733074c74d71327496f2b89851d1f2d85b4c25e95bce3219a8f3164a5152d2021ed3f3345c80cbe22f714323422e4a9b538316563165b1123a4f656e91093f8c545c95560bd2d51e42c942147b9ec445aba5a70f))
(br 139
(k 7 10 0x1eec321ebb0c3508bb5cc6c42c55bdc6bc6d7a1ee88aad8a22c45c6d868f10f628244d78d9fd8621c6f236849fd769911e13e97d8c8482e8c2472a572875d85d9731b6ba8c30e6611d35c913fb0e360a91fd56bd3161ee9)
(br 94
(k 7 11 0x44c22d1d97a56bb07495262c4d164bc9f474ff5dccc496164ccf12ce35d162de573989b4c699fa6292f14e45cae32f718621d766b8d74f85d94e6ba2c4765e771258e9ae9fa486f1ae9f23c8ea266b8bb244f1619fe571b25e10a47b5d4108b6bc064a3ccfd17680a6425e8b8eba4474d72eea2334bba0c96921af1b18b250d7a4a82fd08f1fd565dba6570f)
(k 6 9 0x1772f062ce5a7131ef1907f619771b0bb8c8f79285dc245c98ad70bb5098acd8da7c3dd6e314b76997612ed309755b14c31fa87a36bb4a887b14b71132d51e16c835bb4c7faec5d87f8db0d532b)))))
(br 187
(br 149
(br 141
(k 6 11 0xd74f5450734f829aecfeb907f31d3e1e2549328b09673272669ad5f3711e2bcb730d120d6af06b1cca278c9447c4d8a0d63da7d7215f192e54e9d1394795f5395f5b8548e68f24a4abcd5e5b)
(br 126
(k 6 9 0x2bc5f0c347c9431d2e13a6b2ed3eb90ab172a7819767b92514ebd1769557d0c539765b8c5176b94f8b94958e4f45d987415152a7d0892f8c34a972a9)
(br 156
(k 7 11 0x2848bb1443d5e315ee698af859f44595e7b88169cf445ec69b8b72d90f2be16bd112508f30c7459868f15263a658acd18e2a58631c89404878dec54c8ab2bc62972d3748f7222af31de614ebd2e4c313ec518ac73d85395ebd31480a3262916c334c9298a30e02c74787fc646998f1327a81c456e9d)
(k 7 12 0x11d69ba41a31979bdc8e825d6e6390157c75e623c689e2c51ee57976b792847b4c7faec6993a9723aaf748d32bc6897292a335d054a2caf6889f23c47abd8acd0972edfe57cf623330fe31cb92ec5d98a9918e3fd767b8889f2acbb7486ba224963a9f1d288bfd6f0308f62a1606896c9d4051f3505b2751e13aa93dd0458d866bcf622055b14d34ed046bcf5d30f))))
(br 139
(k 7 10 0x4ce7a404b9a1aec29cd19b943928c32ec50a7e7b1b01fd2b1f5d8d750d0b18643d565db164a2ec287254f4fec38da6443cf792861cf461c96368f13d5d93712a5ccf6360c747c650121653da627e861fdaeb99c8f72362f4d1559767f42e4aa31438d91b22d4e2871b5184fc6c9cc2da62065f1fc8f27b0f558123373fc6d86e9)
(br 129
(k 6 10 0x4ddfe4fc6428e9f8c87da1253a7e8650e721ae7f074d050925a7e6f1b1ae35e82a78669725dbf45d9564f8f6c52de6616f0911b3fb5e6e1fc2c5518d9f65da7e8725)
(br 99
(k 5 7 0x2730b8ecdc3ee33332163ee6e4e44dc3e263ecb71763db1667250a98c9599294789a6f1b)
(br 104
(k 6 9 0x15e69c24f726a2268b54d0b92c3c7494647c519dd561d319445f60c58eba43353f1118b2545ccc6b90f1e266b5d1611629c448e63faf50a112af51cdd3f1b)
(k 7 10 0x8f176878c38d9dc999d29c8bb8da2c3ed2599a1e1fa494fd99aee3e18a28d723159a4b176628fd275727b8da7c92a3e42d1f217258781e5771f43c8f9f69f22e663a45c9d31f2664061f251ae878bb28e9bb5d1611651cdc3d984f14fc6e6a266fd078cd5fb1f26622cbb10a5dd450187c96a6bd))))))
(br 149
(br 133
(k 6 9 0x11eab2dc3f50a4c892af468ad51e4ed3951d4f5bb4c7e9033f53947b1c3f68e4b5390e7253449c8b17ea3c99ababc578bd47823d8b417e85cb5dd30f)
(br 78
(k 7 11 0x1ae53af4c317a54ae44fb14c71864057a63a142f5d21dc971bcc762a64618e9153015e858c949c95301638a952463c4c4f98f2562a3c53972628f6314d646c8514e5c9cd015e87d5492540430cd62c4fab911135b158eb7)
(br 45
(br 91
(k 5 8 0x3fc5c8f73ea043e98a6d2a46995e4be36404c52e5eebd20257d4f62972c725a7ba36d1)
(k 7 10 0xd32ec4a8515e90f68abca7a1e538ff43d76254b9639ec40d0f538795d98e1a2a78d853cbd1b69a141a6bd448bb31d2a2a4d36887fa1ebb21ec762a645a87ebdd1b5e887af47ba1ec555853cf74ab14799561f6539a496bd0e98796357e36d1578d712555af4749a2b56992529e495ee9527287911a7a4ac534454c058e8f))
(k 7 12 0x628c75bccc4296f0308f639772d2ae2648f2de66af1a288868ade5a7e911344b71a288a3e06d31254796e4cbdc68a0227c6f1fdfa12e7715e4f9cc3fd0f4192a6d0aa2c9edd217663c043f8deb9428890de830de954c868c043f89f398deb9088b44da378ff3dcb2835b8d12dc3358a4cc47cb5a24a92d80c440a240a0d8a4652a5cbf49993d87ba45f63))))
(br 139
(k 7 13 0x405250b99e93b92c6c40539898d3a7853e72b924ac72ecfa07fb1866a247d43aee864ed4f7d91b2369f1764b51b4e5727f6ba8c465019c93d8d8c7232c3888f70ab35d7a6198e7f0d75e93b63c2e4a8f05dcf52a35d431aed318f0b9290f236d768a64236d76991b13d40b4d720ff3b23a87aac81b5d7a1433fc6d86e9)
(br 129
(k 7 12 0x122878d39cc4ca4a868985c90e9f4be7b1b0c59ec743a5119a91116e5dba66614e8f0b97d9175f3fe731905b91eb19da5e1765b89dc74d747d7d0f23b2f53cb631c43cd77eae48791b6baf4afa1e97aed0e27c50d3b4fb5d0f2864c8a0a7cf6518bd47d3e1725)
(br 104
(k 7 10 0x3dc44c66d16221cdd33310143d1388cb4809f63de3218e6b9e72d4ce262269b87cbc4cd3b7b8d789835cc5458cd286854d94f55a1e1e3346bcb50f85c9444e5a1af192bf131d243c9f42cf51a494e90a76b93e855e8731bc879dc978998796c9dc2e931b)
(br 99
(k 7 12 0xa4c6c4c88516e428fb395c91b0d6b74449962c4c51e3644e729d93944666236c32273397c6454e5e99c049983f8f64cb14789f49512a2c4f13ea3e764cc89cbc6292a28cc526c8f28cee923ec8f1fa4eae447b166a1579cc4c4290b47c3ea725)
(k 7 9 0x43c3143bba5865cc6c58866cce231917223d116291b1b5d3131338c87dccd0f92828d2a74aec9e91a7e9aeb91aec58da7c1d2fb3de668e8abc96161439a95953ea725878c343cbb27c3d91e2e50ad71ae47430b5d1647497b5cee1af411fa929d2514fd2636bd))))))))
(br 75
(br 180
(br 149
(br 135
(k 6 9 0x4b48d61853d0d9ad11862bdae1c59ac514f6199a35cc3132cd62894d3d72fd0af62896a54851f49d23572e919a18b394f462d0572d5)
(br 127
(k 6 8 0x435110d174a3a2a4e919ad12dac588ccc7e9aaf70d51f5762247d1223eb456e3f4d55c8b74458b03)
(k 7 11 0x44c2c58ecd30c3159a3a499a3a8bb54b75c9ae9f2723ccd51ec8f2de5a3351d18a30dd313999131aa5bae45ab5e075f23a6b9862671d2268bcb572096c5d1d69ae5aa1731d7e8c535c62b3499b0e2213334cfb1330c7bae56f4f2723cc89ba4d51e689c465a0b985d5dfa22257dd31323af39983145b68adc86b55eeaf)))
(k 7 11 0xfd3560719212949034354f8ec2c4343a51168d0e5a94c3c968d169a1e4b539272152e9136b796d3c74c3d8e4a51d81c4c465e6316227491343d8e0d55cc642e5ab1d81887bcc2be32e90f343d8662880b0d134691966c45a33311966868b3421a4a91aab3ed1ec388854b1c69ae4c3748bb21acd0fb40ae5ab17))
(br 135
(k 6 9 0xe9688c531e731d11116ae968a1b2919a3358a5c8d16b9761625cba58f2d0bb315fe3f5116688595262b545d98ee929efd5c9113f5af2b)
(k 7 11 0x63c2c434d169874d3d8f131863a6267f93e638ff3cc8e9fee91727993f1168ccc798d39c9577e82e56eb1b1cd30b74462757968888b7446bf131d28e868a3ce913ac588bfe660c555b34b91aaff7bcac869a2628ab5c88f6189f5d83ed72c742430d1f33748cd25a99ae43165a84aedab17)))
(br 93
(k 7 9 0x8cbfc3353f1b25e7f8d73348ed26364950187af419a8ecbe363fca1a5f1d87c342f99a23b2f61822d3253cbdae35e1e11199d8dff2b2a288843a228d518619ae43c6d094c8315231d282436a2cd425ab17)
(br 135
(k 7 10 0x3fcd7a08d18eaac698d33453626cd755ad42ac9f9589f26c79aada2b912f4e4928899726f3fe72d34d868d2499d44474fe458d7476a3391133f95226537415383f6832b1aa35dd32d28226e3a5cc9434cd73fd2234d728ece556bd)
(br 141
(k 7 10 0x30c5b8d161c742f66aa092fa4b5c95861d0e1a08b4eb0c545866baf66a851721aeb71aeb530e1a2dc9b25f1325ed70de47895d65353fb0d7b390c32461a18717434d18e92b17262c5c96a3ad11354e56b0d6bbc43cd2b3f9351865fcac48c3626a918613d4e29cde08b5ea9c45b0d1e2f53e13e7b22c2a4c509719459272b14662a4aa4c5c22ca34fcd57ecd)
(k 7 12 0x68c4c336131709f668b7688bf8b8c54242457f130a95f97aff09f5e8d53f5255fb345e93a508cd2f632264e94458a54b0d17332121ae99a129cad468ae44e61a4cda2b70a95ba66bd899fed319a618ff4757a1872d19b256882dc45b0e732f8682f672ff2e426abd3fcf6354fd5fb36562f4b91162e546bf2125caac88b0e2ef7)))))))))))
(br 126
(br 94
(br 97
(br 74
(br 128
(k 6 7 0x107107a08b3176c19ac3c17caf5d935acc8c5666653e464d65f15115ac857acc95a968215ea515eb30a55db066b27)
(br 96
(k 6 9 0x9385d5dc3c564e67bc6c2eca58dba428e73939768395949e1f2507911b49acc5450d22244bba2a8319)
(k 7 12 0x1f22345dcb61a2ee0e8c8d71670f0f67caeea2711438ca5a14b491494961e86d466a454b19767b41cb3948af35cf324aa48af2ce1b0f23ea8a369690757aeeb28122a15ef9aa857c8c59ca4bf8c8599cc5991e48cf648ec32714a7caee5a9121e5d8bb8388cc9c94a330f598acc6c8d9272ee5b0d7cac4495f21ae5b5289194a49d672587927246bf8c8fb24e91a4b59122bf8a8acabca4aee0f41)))
(br 92
(k 6 9 0x1fcf7539568d10f3dd56910f1404bf3dd4e1ed6621e63c8d0e9d1621633f8d891cbce96389199c0cf199fa15ee9b)
(br 98
(k 7 14 0x99c1d1f46c389065dc8c4e5414c487ad931a484ebc454cc4e22943892278a74de2bcbb13a47974a221eb31273c53a23c7148abcf32f08b11638c6d520713c6561c63a9d22a91a455ebf1362468b548bb4c845c651b045cfc8dd05031d52ba4266824748e97caca3b25408b321a2ce7f254889d26459a44e2f7)
(br 116
(k 7 10 0x23731083406468b5faa48d84c4d78dcd51aa71065d8b3328a720d0a2cc599772392a642edfe7ba3e23e7faee0e474f710680b1c4b6deabaee4652498cd435ce33f8da6c5393f23a80bdc3fc6d3610195abc1cd824ad5f2746d1e22c8eabd66a5)
(br 128
(k 6 10 0x59c9c4d9672309d529365986f54c8a95991c3426d1a5493b354385da9cb32ecbc93845abe46bf09b9194a2b6294a32f49d66f7)
(br 134
(k 7 9 0x204f142a9c3dd0a9b0f957a3c41cb340859cd52f19b2378846d4e8508b5faa49797e9998994878b393a362a6a1c3e462cc54cc453bc65e2622bc8ba29d431d1b43d1e855889a9ed0721e2648553c8d9a29cf90af4bd2287acdee71)
(k 7 9 0x9b0cd328f2a723a6bafc335164e55e5dc1c2c6d2166f711ecd258b34ae4e18259d64cda9c3c295662a5362eca9538a92959a2cca77b8bf2735352483966851fe91891afc2cd22f7949232fcf78ed1417745949274ac6697f3f8ec94e319)))))))
(br 125
(br 107
(k 7 12 0x292a0a03152668193f49e1a0cf0329e22d3e57ccd271161c55f3f8a89f21a9aabc57cfc878dd6427ea727e52abc52aee324fe1a1174943457cfc8c85797741a4a94a4b0429e6a52cc6372f12f8da7e21a8ccfd5640c97a7f1b5392f5d8714649fd454157b342ac7b23646eb28b237359f84f93256c94852062a63735989591224492a37d0498895a08af80cd62abf)
(br 102
(k 7 11 0x236b90af8592b0a2bb8dba424683150aa8cabb3ceb214a918f38aa5440d3f4da2683250bb4092227f254ac57c8ea30d10347a1a40d3f4ad4e236731223aa2c45aaca7122a35f8454ce8daa4a32958e47c8dcbc46e5ea7018e372f53a257731123588af15f23b88752c4a5244950c7548af4bd3f4da268319)
(br 92
(k 6 11 0x15e81c1c4f95e4fd450a35fcc58e93c2c26a9f3d94a48891abe4e146bf256a726a9f98c6c81813f3f5189f6395f3bb38910e657c8d7e28b237b93149e5f19)
(br 87
(k 7 10 0x8ca467321a314a58caa4b794a48a022048ca4aa5245015193f4354949501acc541e475568e946495c951e418bb41d151448a976b33885fc542b64651115ac88c9d646b31598aa32a54888c9cc4ae368caec4a5594ac5583451624acb37b8554f38c90d4d602b39785053b37c650b4d425719406829aa95d25253f18aaaa4a254c5226924d4c74fe03151120df0159c36b327)
(k 7 12 0x81d652f0f747aac9792f9182651f0dacacca0a5e2ae8e1dd3f40c25aceb291afc81a3640c81a36bb9788da069f9bd4624b0326b1b09f45cfd622168b46c8ca37032364d63e46e46c71238390397a3e8daedd29b24a3a6327b881c951513f1951925455196383b91e404e6b30f3256327495a16681a3e02a320246dd297aecc793863ab427d5aa327e46d4e46d772f0b33991b1533f459463051b5dba662a5)))))
(br 83
(br 141
(br 107
(k 6 8 0x4c53726b0f0a53064a86a5443d3f504c227f594d4e2cd1825293181a1a2366a2345496e7ee9262a4a1a9fa572f)
(k 7 11 0x13e5dba456976176c1a2abc92a864d52574ae4399352524366a92d644493f74d061e2c49abc53e3c4a19c576cd17e24acd2fe8619b25478f11827888929683351821e54b4974c74429324691d43c46aece22ec730bb46a824b4481ceb2895c82ed8c733343c8b6e95290d0e64497626a712161e2353ecd3a4b14d82e4f6459e429606ad13eaf86f97aec2832529692869439ac3d0f31))
(br 135
(br 152
(k 7 10 0x4bc328f27313f429673bc66cfcff5b2823c9625043ccd59b2b021e6b433c84d6865b42842ba438b34feab0528aae9334fe103434872f27ee927ecd42a6c50d2f439d22249aa1d82bb03b994792365e26c294ff9fa15d23fd628b)
(k 6 10 0x1254d5291d248d075892f4a5352952378b34959599492b266a194343d64cd9a9352a2a0cac5cdb492a1a80d665ed72527492386860cbd298cbfc5c916668adacd197b94913642d0dd31d))
(br 140
(k 7 12 0x48d9a6b8d57fcfc50e463a4962542359ad53a536474ff3cd23458b12fc2cd732f12338b3656af077ccc4da773f8393b7fa8c919fe518f11fe919c59a748cd182a31ae8e99a98a365ebb2624acbb35e52a0838b34bf8e8cd19a8d2e47fa8e7703123a292b7f93f2fc42c063af7)
(br 138
(k 7 10 0x3fdae3fe7e8b0d73fd2a554f12365e66aecaa8acb5e4a1ae8186887112cd2fc9d8892b4c279112568e28d988a0a951d1355052ad780c0c40881a09e21032f4ec436af232c72bb493b21b23334bf25891a570d23b0146abc9893f4cc3349b4067f3b8389b27ecd818ad4349dcc5fea3)
(k 7 11 0xbb0af19a8b99a7e22c9b4ee06195764fc28e770380c942ee0e2770719a4fdaf039284d66244b34515f240e62ff95809673ab99a2c4f1a2abc7f945578a89c4f166aee470d20e959073fccd3a57626c6692374a2c9c99a7fa8e7e28c989d2ff99878ae41ae719fa8260c940b68926aac9c59a4e473518ab11238a2d7f310e65fc06061679194199851dbc859fc05ef1d)))))
(br 76
(br 146
(br 160
(k 7 13 0xad314a98c5378a35b8bb28cca27e48d66f728e3a9b0c23dd6e15ad33dc8ec3d660e68f404ad638874bce95d89551a9444915a9879a029551abc5794a176a5749232952acd2164ac6f2a69fa6e1e19b3f4ae3613637d4c669d25f98606d70579670f958892ccc15d8a32bcb70f6bf8da1727)
(br 50
(k 6 10 0x11d35c6bb042b3275794a10383d65ae26caf35e3b011665d85288b6bacc43aec2ecd69b978b32a6bb74845b5d7e26d4731)
(k 7 13 0xd715e6b99a7121e81a7e8dcc4c10d21366695f231d2b72d8c11629899c2166258d6501378951ae57afccd262e911b9889560d647b5515e1368dd656e428b33a46bafd8a087ba4b128eb3312bc5f9d2d713e5195ecd15a43cd774a96d25115a608314e681c7481b5c2564652b36a218a913342cd8a2cd5aa513b46d0b4f8a559893a070b5bb5e6279)))
(br 134
(k 6 10 0xa49473b4bc9792f9cb5c97a56ff1ae668cd3fe2a26cd78dcc449e9219b5749e529c92b11b290bb46c8ea224e2be47454e5e249d1548e0243c5b9cc4db1c2aaec1bd36a32162fdfe91a2e634f)
(br 152
(br 98
(k 6 11 0x11b1761a7370e2bb176b70bb4d922b335863a1e43d766f10f459535d9950e2dc4590f39accf32f16e63848d1b4d9fe6149d76e90837f90b46daebf)
(k 7 11 0x48c4d94159cbc8a966a31aebf091a6d7620cbb0b73fce691d54ca5544d96665428518b35d9954ae90de5b86bafccd4289b3fccd8a8bf335aa504aca82511954a890879189b1a65dbfe8a21cbf2dc5fbfe2a2ecc70fe459762ccf22cc32aecc743cbc93ba54aad))
(k 7 12 0x11f35c6bacc29582a0c542fe3a8a91d14a8aa4449e2b41a4ab42951d3de921e45fc5497ce45fca52243d29039cacef1da891d23ad712bbc92f3de9327a0b142dcbb918d743d665160e2aa62cfd490891cd23247453298a2932752d04918ad52bc63ae924e23cb32bc176b31ae83278a93f5454915e4fd6f55166a3123579aebf14a47966f709b9f90a4fd2752ba63b01))))
(br 69
(br 127
(k 7 11 0x115246858bf8a91e4bcbf6bab487a3ae92523e6562ecbf91c34589ae4f8589bc9f0e256a1d765188aa3b035fcc41630b22a8e9af375690f475d226e2a7378a887878a32fe16ad23a2961ee99893f29495a4697a6e8914652a626099458a56335d22a273550bf8ad255a28cbf98898c3c98c75d333)
(br 107
(br 151
(k 6 9 0x4dcfc1c55f330e64062a5492b15d37d4d6621498cd44054a6f5d86354d370f12b136254de26d4b490a998cd6831b0af9588cabe36f3)
(k 7 11 0x43c4fc6c96a0241c3050141e670f17624ac157c6eb2952322ac92abce226c28a7d0d465124d5290cf414ab349ba7e8389b1bc92a961e55d3713e4dcfe36494608de959489fc6e3a26e9c89ba0a04a0a96162ae81c2c27ca246a6e27e7f1b9aba404b9fdac475662a6628acd606263352829acdd470f62754125cfe36bf))
(br 102
(k 7 10 0x123150af4492a5fc948e94a91c6446d151c64a2948e9c6328f092a6cbf388754d4a523685a7d133112fac8915f92b17f0b15e1c67f23a7c348e8a0c660613f3115e4fa245da96362bc9bafd3f85899aee0e0c24493354afe46e9)
(br 142
(br 82
(k 6 12 0x22426e9294479b49492b3312ccc2ad0f2c5267010479464a8ca02f71ee1e4911841d465479672513ea7cc55a1846580a8c1765198891ce4732ee82608ad9073f53d3778a02e9)
(k 7 12 0xb33dc92a0256a8c46d03258ad27e4609671314a311591ab4debf2364fe46b58c52cdee2333f2d72f10337d3d462932f53c30901428b378cfdd29b0bf3886f3051220e8d9bcaac8d5a42d461e280875569134724a80cd480a051e2fc80902f7216a35987b97e910b37ba058a2242ed126f20e314965da048d93f85cd5d2af))
(k 7 12 0xbf92834a44791e27162c8c4a91e628c1748a5454bb92c6c246bf5698a928a574c2c5255a2ee4a1226f1e58a4a5d3070f741e5246c52cae8291c6491891d664b0d0791955a4651b2168dab546176892b2c510f46eb2ad0bb28cb3288cb019790f2ccbb7490f29ea30612ed0356ac483a1e85a3691ba48d83f21e462b44399474946569454a2b4b315a494e2bb37cbd3731)))))
(br 146
(br 55
(br 77
(k 7 10 0x16266c8ca30e93355f0f3dc8fa0e97ab647e760c2954bcadbdc97a0eb191b4c9d8a3989ae1af3751ce61dea38a99b1b2360ce6993b4f26e274a3a7dbe77030ce1674f91a3646d2d8f8b13348dba61e081225676f2a70f40e5ebb)
(br 93
(k 5 10 0x31497962ad057cbd6646c579a660a5a80cbd0ea519a9f0c14b52252966a3)
(br 141
(k 6 9 0xa508735d5a4eafc528bf4eadc668a5334b99d8e64ec39cdd476ba7c22435d82953992735abc49d3515a5cceeaa2bd273368e23d3179848afc38a3e3aa3)
(k 7 12 0x4bc4f9473317e1d27ba949d5b86bb4d6651d6c528a50c740d1e5ca756e1af0331cd33dd3e14b0316297b4d6616266c8cf726707578af334a510ead14a8f20eb9101529075cacd473b093bdd6e40ca0c9d7e1ee87a7c87acd723dc9f1d2b7206879a6b35289f29ebf6b8f70e9528f743d3a29f0f4a9cc5fc5420258a749136c9d5f2b))))
(br 41
(br 82
(k 6 10 0x69c2c98c6d1f15e8f8a334cbb838878789f28c6ba1e37590c711ed35b89da56d3599460d69125701578d72bc57acd772f10a398fe46d4657976e910fb4a3222474a548da3e82cd)
(k 7 12 0x1a64c4c156b5ccd202608ab44962af0f75f9765b8cd2ecd3276f755887a0e2cdee58ce45f91b54eb3152ed5e9115951c9606939cae465649196459bcc60cd439ac67620eaf2cd7227e7baad9a9503a63a892c55e1a6856b8890e6955c8512c4952259a564a38a9c3eb2ab11d2e5ee669441f2738dafd229f09f259025b90722b1b579075c8acc1d9aa3))
(br 77
(k 6 10 0x31cbb91a0c2de068799433a063f8cd639473f07fac94641c98c3d772d1ae5b877d0477d64ca334e914658d64a31b25e4a96204fa150e588d74ad649621d2f28d4ad309f9d99a0b39a95b9fd063af7)
(k 7 12 0x2dc46cf73dafc969626697e1f26b2cdeeab1761ccd32ed661e4bb19cd33dd569511d0ab87a067b9038dd6572113310354492b41668565413cc0c256821eeb31b236d36ba7c1a6b32fd226688fa16b313e43c1d72a31a63dd6e3dd562dc7b9dd662b4b908fc9cee3fa55461463594444a82794f87bce4a08b3acc3c2ee5e43d0334d1bacb5c7bc050ea5))))
(br 55
(br 160
(br 128
(k 6 10 0x12a28d4b191671074bd12b357c548785dc3d4b311124a8bb4892b1d2bb52c9c40d4a48893a0695a457e7489b295ef1d20e93a1e13b3b81976d7)
(br 140
(k 6 12 0x3a515122c524e95081274a5418c127426d468132826dd22bd9b550af66c54334e91d906a5448bb26c5d95ee926eadbdd8a1e73b33457967274adbc4d8955799ad50af4492a24e9531522bf)
(k 7 10 0x41d0f2aa2bc9f6bc6c8d852c9c5fc769226f151232717f1daa8bf2373710f076bab4878d3276af83b1412aaf2945793e51cde368791d206d72be0ee911b528611e44d93e916285d9a69b0fe3ca7d5a17e9111b66a7c5b90f6391543da68d8d346d76a50698cf158188f19e1e3a4cd8da6d1331)))
(k 7 11 0x7b48ab49d0f7488c535c74ae53a3bcb94044ace6e9202f752adc2fe3a5c99a2fc4063af7958f79d8a5334b935e369f232839271827317f15958e90c139b5e3622b0746c8acacd6af1012b49512aa5334b93d967555312031547c4a973199d8ad19a9514a3a60e98ae636a3098a0274a949f4489f6289110197a368728d5abb))
(k 7 9 0x1523150152a1c54afc418b920d522254ab71fe1febf8aa3e0a54a9dca1a628787aac47cef10ea541d724557ea323628e2a1a6d7568ff236d74758a4d539475721ef1d35e02224b9236c5172a3172b1172cd1fe8fa468dafe629f))))))))
(br 124
(br 98
(br 97
(k 7 10 0x2468da3ea925641d162ac83a2e661feab938f34ad5e0e2a10fe45a64875dcf448d021e67938891c1d1ba09550f395d062214b3d50a54578578e72b938a1252284a93a9332b1431d8dafc9388317d8fbce2214a50cc63a4745064a98bce36f7)
(br 76
(k 7 11 0xc734c5990ebb9791b2b62a683117b8b316e7914f88bde3a9b11f2b488bcc379273f93149dde8faee7a34c569e6c70a13f8de1bc6543aee5e13d4e4caa0c45eea5093a072b1372f256f75b8951515263af7558a9257035f95134d2f0c61c53e87142a0a544191f48d3e49d2347d0ebf5dbfc24f0d47d119e8d31164450ebb978bb25688c0d7ed7)
(br 69
(k 6 8 0x3ccab0e2a92848da0e3c51179a9421c3de831146d4b310f3529ee5fc7497a224f4bf8192921e0ed7)
(br 62
(k 7 12 0xbf2cc4f52f28297bce5650636af0d74e95e0ff1762b3b46d0e2bd2a7b91b5fa7c2b52b7f89f6b89f2749b3189325c9b9484dbdde6b725e7b86396657cbc92a62a0bdcea2765323c609ec4fc6d0e3dc989e48dbc5e6a5)
(k 7 10 0x50adc6b88ebddfeab16e254875d87fa3e87254f755a946b88da4ca09e28910e5588dbc5e695579413c4799565990e795289f1033dd565ba6c3dc872d89b21cf2224f755a94c3251ae4d92b3cd5e48c5d95f333cc5792a7bced3e137293cd6e438979ee3acec2b4bb9791e4960e870bb99bcd4a6f)))))
(br 97
(br 74
(k 7 12 0x11b133230bb8f8bb1ccf78d91f8ad2411f88aa51549d064cd276b88fc4493c55e641d2b0ff84c9c21ce6284993cc872ec7c3d8af0ff1f28533235dcf4458f38da4615f3349ca3a5679c6ce623e91b048f95eb15d91b236f37bc9438893cb5221331154857ac6bb1173f26b1b0ab5d91f2d5891f48d2724f2b28a9ac6c4b9fe57aed430d)
(k 7 11 0x8f29c7b97e12b3cd1f1b4256278a742375558896a36f35282fe369d1eea511628a9fbcc93cae36b1929f48d9ee5892346d2b12265091328632ac515627538cb40eabf8dbc53b0d2367b895a47450ea55cd61a4d67a2128dcc44593f959768dc3458cbb8692747e128acf48d91f9e91b86bdd0a23a8fa36f71ae5d95679cf54aa1))
(br 95
(br 74
(k 7 10 0x22a8b132bb9190d9392524b4521c2c68a998dabc1ee5d92b81cf62222cab27a8faee2a1ee93cacab0f795a2c53932bb86bfc4ad762ee3e2571581b5c0e6878d84cc6c6baae4e099a1c9c47d0f1b2864390d4cc8d7709)
(br 86
(k 7 10 0x35c264875da06ff23e8da470912d5261a8e88dc7447606d717622d1d81bfeaa75081bfc81b5d164754e2ec318d75590f2784cd43e8914c848d5e8dcdc48d263a1414caec9195740e6e8b7f87d22daf150934c90e505564ad6646d278e846d0ebb237278483ac6ca09e2995785b9324fc0daf25)
(k 7 10 0x554fa555633108b7794e1d5630d0ff21e1a07332d2440c73b1a6f558e91d23aa71032be565d8ff21d174f8a91b48c8da47452468dcd612a10a78ea129e92725693bfcd71358dc261a4ac51e36af424609e31d35e4a9d)))
(br 96
(br 86
(k 7 11 0x24cab07552956a3125529ae4964e7f88fa7b2723ebb84a1c7f92784ac44a95e638af2552625e7515e63976f3528a708b52b1cbb58881cec8b24a83a3ebb43d3c116a5538aaa2a8b12535a955e12aa52aa2967a92a1c849feb15dc8c2848d849094b92b2ac84ace4ef7)
(br 74
(k 7 11 0xf35392523e92ced76a50bb92a220e67bd2493977258d91b24a236ab230a2caca0c9c1f51a52c8e7af38aabc0874cc7d76ff0bb8f8a58a825de71128246853a66a0bce7b152e857cac3793d3ea348fa64e6d72365988b15e59ced1b3993b4b9354946bcf64e23e7b11f9e9748da4e1fc9913baaa1e3e730af92c8d7709)
(k 6 8 0x10947493a06d70798ea56147036ba9423ef784a3a24f099e88b4bc47e12f7073519354550f5522a6ba133d46847e128acf54aa1)))
(br 99
(k 7 13 0x16e7d509521dea33dd324748b246889117ba655a9b23622b3756822e474f8692712fa09e2ad92abc5064ea4856c442b4bba0c6e6227d1d236f30ea4f97679a240baadeae96d123ccbde246d62ad92a94123a292347eaaa1589254e816e9f3ce6e236f377cc458c954a23693a8c4394ab13dd5b09)
(br 93
(br 74
(k 7 12 0x1250559c5165391b27b2343492a1a9ec9c4364688d1532af14e559114cb5c9e8b12ac86a1d1653850c551127aa4aa31f0a9a2c3532ff115a48f32667a50d1f24eb328278b5e4aa50ab21a779fe21e3e8d3892224f3d49496c7d4a23e24693a36af21e1a8d21a8fcb43fe468d89b1cc878fd55622522967b1f46c2967b2748d4309)
(br 86
(k 7 10 0x1bc8b0fe5796645a645095622d1a3fd092bd32264a152cf48495652a8c4bd1122aff28659a95322bd1b538ff48d1b10d7f85121a8da36632f45888a348da2cb384a1c4888b4954a21a8b7f8631bcff0ea38bbe12b1)
(k 7 9 0x3fe8a7158c344da121c48aa8a5d9796346c77c254626caf28a58eab0958a842648b869621de53cbc1de668d8772ccef84a8cb150a14599465b46543837acc2acee4f966a307b23ea3ac883acd0397a1e4a29c47d67492c491a3e8acf542a5)))
(k 5 7 0x21a474d792a74a50ff35cca8a8ad956ff22ad74294aa1)))))))
(br 106
(br 134
(br 102
(k 7 10 0x28422d0721e459b4978c89750a9c5395120491c452a4c87120e7d232a75888aa474f13e9750abc4c89f50894cfc538ef50cc522bf2362ad161f47158931224714c84ac84c9d2f5b2530713e4cc8d2abb)
(k 7 9 0x29cc50b18389f8d8a92c49997aec0eebf4c897aec4aafdf72702557727ae8bb176991323ecee9eaf0a75b8a7262992468b5f82c50e8b29ca8a62995dbfc948af919294c57616691afc9889da86b33892748c9aacc94a5b074aaed6309))
(br 119
(br 83
(k 7 10 0xa316243d1b43898c6c39c667648d1b4ac8cced5e245fec12364555e4cdfebf069cae222bc51b4e3a4bc69cac9d90f338ca1e10f31087999cc51622164aa9b662851462b288cc50ea98dae422a9196333458459c67e24616657191431d578af8783ed044c96228c735ccc4516322a535988afa08732e4afa4a8636cd)
(br 76
(k 5 8 0x202236a32ce62c10959ff3115f018a88b46c7fa8ca4a8457c063abf131475563fd7ec5)
(br 69
(k 6 8 0x1234b8a18aabc4655eff0b37991b43d0e8e8a0c6d114755ec50a18a8912525595ea18e88accc8ca2b037fafc2c63225715474a0c6ca0a4719508afa5243a857ecd)
(br 62
(k 7 12 0x7f92ec1146b914a60962232814048cb0448e32b12d891c64d6af05b3c8af35929519312771958adc1ee3227c8da8e62bf0b94c562668bf4ec961a64455f2b358b91a649d46b3146b72fcf6146b74dd3c09b46d46a15b97e27643a958a16ea527aaf23279a36a36089399b1923669947315888dafc2c48cbccb64dabd2b41)
(k 6 10 0x14ac10d63d946b90a17f93b5289728d72b70875091b4f87b46d46bf0a35c96e2849f0f6a35f84a962236913348750afc2c53652adc4dace826f)))))
(br 129
(k 7 12 0x18a30603151012ec5b67f413e9f71918221e5dc645056e5d8bb3ed670152c9c5258a0459454a4caee0207d9d97660c0546133015fc7422abf509159e91d26711628b712abb12a8aafe32ff0955d8a113552543155fb348e93f2fc9f8c93b2fcbb0878887b4ee3b4f3e92917f1916660c45f6b9)
(br 89
(br 132
(k 6 9 0x4c42fe462be4f0115e25d7242d1f49d461e687ae5625fcfc4fd078e85ca5cd305ca04a525676bb8f82bd76951324aafe4f49)
(k 7 11 0x264b15d9a628e7e132a38ea6c4064e5189587847e769f4750f6990125e5892b2b25e1326f938812663f495da945d835a04959589b42c5f8379e7414acacfa404bb0f238bcc75475161e687a1c8110e4aaed4e27aa4a8495a468ea4f014cabc949119591923b0748c2ad6243c3d4e27cb104fcee32a312f80c9c95a5e93aedf6b9))
(br 84
(k 7 11 0x222256a78c88cc8c959e71541c4190ea750abc449423dd4eb7043cc5121f6a515e52cad2abb10f3dd4a2557621d5ec50ab9588321eab9f827e631b11b6691b7bcac8d8a18ccfd4e2ed2d2571b3dc8c91953cfdf6b9)
(br 79
(k 7 11 0x13750abc46d1f10179c8d2abb21246d0e22a8da859abf2461763fc6d4e24701237318491f46df6b905d9d4992ad7e1eebf2dc5898a4aaedfe276285627badcbb5289522a4452a475eec5578af0633ccab999f6970ab4a88d48d7e3ed62bb5c8bb162a7464890f746d7e11535cdd5ea12368c8bb2be2295088cc6662ec7353ae59b2b)
(k 7 10 0x1275f8a75dbfc558ab5da948887d18c799bcc54b8a52fc799413e932c1938b113255a942367331b05235dabc12eb15d9114a453de66f5784bbed56b90a72ad7e48ca55d885a2297232a5222a0c8d5ecd)))))))
(br 82
(br 154
(br 121
(br 92
(k 5 7 0x4450f42431cf278d643990f4252e47d773d0b35d92563cbc788b331cef18e599bccaa3)
(k 7 13 0x1e2952b477a84458d753850abc2ca6250a9ddec114e59859d24a73bc9793351c04329e3254484490eb35686b10977b354246d1f3ec8fa84c13c51118250c24426462ce4f014aaec5988b508a13051122b014ab0c7d884ab4849f695a48fb1eea1093c269228c8b9bab66248c93bec5092ac324e2564709808811447919487bc64ac7))
(br 85
(k 7 12 0xad23ebb27e7f9de8fae45c88faec87b0d2b6724a304ef2ce0256892c3c819dea35c8c314387a3ebb4ad6440d826188f9eca321d762ec185769523e47cd72ce1eb922a2ce1e8fa84bb3d0c38aa3a8fba45692b47d2acd18660966f7)
(br 157
(k 7 10 0x237494f5010f780860ba531177018a87793eb930443aee36a708acc58efb11b49e929e89f13f1b98a03090c72ee623dce9609623de0218e5dcc47798e4acbb35d2ac115ab118e598b931d6223d8251b484ab3459ba5e325)
(br 67
(k 7 11 0xf2ad1125092a2855aaf2068783f9469f8d8779670f166d769ae446d4e2b50177b042e4954f85ccc4a187b449732587909162504a3251594b63efb5688b26293c950924693bee02c70ff3ec81c062a4c4fb2031597909938b335d310b384a63438793d40459a8698c3ca1c26463a44a91232b5c4494f318d8b949457e3696bee3ebb)
(br 58
(k 7 11 0x1de98861304cda4ab445466c6d0f1767d9871fa4a5448d8e43d8651842646c730def0110322d821fc9f12a5b5d847ec62da558648d66e918219b1b63976146c111e50b1cb3059c952abb3085095a4aa4a80b1c5692a9289f1fdd2bb7d8ad26e4aa0240dd2c106b5692a47b1cbb23a87acd162cc599ef013a44be9246dd22570f80a55875f)
(k 6 9 0x4042b48f6396725066b1c9f8d9271d31b5dc2427d092bc3b93f1b5d8ad28c8f63bec3a4a15798e3a4a1609762071d43d6605f63966791066d2028ea2a27e068d9ad5a8b))))))
(br 99
(br 142
(br 102
(k 6 8 0x262bba48f12ee4a89119778993ce92a115d9b8611e6a1a48989e2f3264459464aad09bbcd163ce4a22c44936144be50aed32c5)
(k 7 11 0x23c95c9449847974968b11ec3125405024c525ae92530e927526292ceca8a9e2a32540847b0c40c96922bcc11267922ebaf3022ceea1a49250ee5683b50d24a4c04f299079cc6ba262892b6924643e8993cd13317790311f1b4ec78bce4a217495c4598fa9924e97bce0246c848c13c5313ecec4be4af35ca8c92a0246491c050a24b5b4ee72216563cc56e623ce325f2764ade6b926260c96baf7))
(br 136
(k 7 10 0x12b03aa658a21c6d56cdc879e65d94751632568f34bd8aef2564b612504a2a5afb28296cac97628f38ca541775d98853e624dd1fa292d9ca1c95bcdf661ae453e6249c23ccb314c87bcc5457d8953cd8701)
(br 160
(br 76
(k 6 9 0x8ad24958cd568ef5d8f73be1f3125e7b92f254a1a9250cdacd569761128119b4924e9587c948587bcc52525f27878f72564621ca32562b01)
(br 67
(k 6 9 0x26246d238ca4a9f24a51aec49e1642cfb22cc18a8b8bbc93d2636ad1278c9490f6ef988a1c0d531174992c3c84a3292a6e97a463ee4f01)
(k 7 10 0x5d8cd95c643366e93a5f150b147c3c5085da8d1227d1e22d5b1b12f8c8a11f4c5494954f92511984a557621237d24256464c5254de2a3f1253e9125156cec9b92b50d2a46d8a4569246c669ee5f28f3723687bbe624ad2328c81a1f2f21ef7808954bcf71464aa5e7bcee4a75)))
(k 7 14 0x4e52f4387dae4a29f5e6272fb9dc64798ad2cc8f2327d9dc948095a22d7640454d5d5261f2509ca6371569762ba92cc61e424fb80c8c989495692587a030b4383ecc498c9498aec57485d2662ad24a2562a8583ea049591c0532314224b97dcc5251158f91b98a4a84aecae9254a92542692ad9d8a4cb4524ef2e61e526373129298c541446521e4c61679ae881a4c95e759))))
(br 119
(br 102
(k 6 8 0x496b20f326692a18e92b14639c6c918a18da2c8e9ae82af282848ad282c522898d6450a3262a631d037a654262d06c6bb)
(br 93
(k 7 11 0x27b1147499a5693d0434d332f1e6133115052a28288cf5463cd62146ff4251d14193a3a9924e8faac49e228ebcef2450ee504fe4591b45484c7c47d194b67b112368c8ea55933414a89f2122ae827712747e12a09fc8f881504fa2c9bd4650493a3e88a833d4643ccfb3158d8c92a3a8f8519be4e2b2a0a3a939be5e23a8fa7ca723e939be76b3)
(k 7 13 0x10f222ad1471d141446564ac83043c6ce64b0f24a87f439ec194a143a2d4e0f38d9cc975b858cac8da56730a19b8aca827d2850e8b0acc8e026b5787b22a81a2c569e71b5192747ca31425d55b048a92d8889393f1513f1b10e459570f29e2a495bfe83119e88eb4c8b0e6b797843a7691116ad11b4391b9da7d1d127888af8dbceb2c5)))
(br 129
(br 142
(k 6 8 0x5d8c54085159cec5b845b1566495495d9d4608b36292552576991012c92540576144ab5ca8c538ad286929284c916bb2ad8acd)
(br 136
(k 7 11 0xfb28ac523619a6d164953162b3d1274bd7660c044f5ae27e8a938c126e8b29dff190c51b66e80ae214ec112f3e9061b4979654e2b30f4be02bb11b539f6b9438a71fe8b558772a4a2cdc36966a74053331)
(k 7 11 0x9dc94538fb0b2a711e4f9f67719216112d727e361833d52497c043153e0f33b5985f20d53318a843aec5a5ae878b93050e2870f55c2c4c4c16ba033b92d649ea362767d8ca4a66931276264a1a1e1f2513e83c6469a661424acf5251170197c544948a57d2f43c6d7607d988811ae599ec5422dae4ed4e51d2b39c6449e56878816bc949d895ceda60bf3b3fd760df256ba558341)))
(br 149
(br 142
(k 5 8 0x2a21f6bac50fa504579458a5c8b95dba445892bcd5e29d76cd27e34d3f49dd22ac92b15eeb3)
(br 136
(k 6 9 0x69acc5698a27d72d73fc35e1e4c5a630cbb2bd532f15a2e5e6b115a1528362b34968c5166bb264aba091f26496bce7a95)
(k 7 14 0x43c3fcc33a9e6167259dc64254fb57a66698c53049cabcd325ccd13a314c34595ea99f8cd2bae9938b70c554aadee0af305d266c9cd3858162c347acc6695230c5d9a65b42d2a1bc953dcb13a56675202548c321862accde99086ab878cd176668893155218266abcbb30d2a752663741)))
(br 89
(k 7 11 0x47c92c3c34e2a4550993cec93a1e43da70b0d32ee0e85901314bb939254bc859772787d049695e69a4e24b5b87837aec5cb4d4613e9dc2d2725e426870f74c7424b3b518a71bc79a1e495312b7198ebdcaf0f3978f73a63a91a2d8609f43e828ebdcaf1155693187915798244ef39454618ea2d8a2468784593253cc62b5909dc6646839394c61687d044ee32494ada7719133313ec75a73f)
(k 5 9 0x46d720838a9e6af236d76289948cf361d64749193a48ca55862ac559ec989566ba658b41)))))))
(br 88
(br 74
(br 96
(k 7 12 0x2cc43afc8d897256bb8c91925c2350b4665673256bba29253ec5dbbca2a6a88cae4eaf0bb7490315e53cacbb8cbfc87879c658e4d4a0a530f44428a75a0a531995b0c2452e43e6a26b25043c8d27a091b9aba51963849e9e2ecbb3d4942ec65df09)
(br 89
(k 6 11 0x10ebf1357ba4e10f9a9164ba1c73639295048fa4f1148c91a22a09d5355dc244284b8de852129299c8a494ba21ef13ec4f977099aae49f8c749e56445e626ca9a86ab4ae1ec3)
(br 75
(k 7 10 0x4650925a3fda620e91bfd1649df626653e4e8f927a1bbc938af21e464ec874a60f0d84aec1e67324e8f85391a1e12c71199f8fb43d1f0e93ac8d8e10f9aa533f2530721e488eb2386929435191225cc4656c3)
(k 7 10 0x57b1c37ae449b0cff2122bd8e3a52561d0430e122ac9f5ccd461892d453d2ae31cce31de75d94927424bb30c84b1e822bcff4ec3c50eb917e3a433a1d8f099a8ff0e693abc3fe6a2be1abb13222de6c71763bc5db1d0e1f6c779ae45d8ea31d2b43532c32fc8c24b293fd0940c928af94bbd7623294a2c57a1e2c7295dc358707))))
(br 66
(br 154
(k 7 11 0x1234f966732ec84a46116ad285095dbfc53877a5cab27c28ca222d2ec712e36a9d5a1fe4faaca748c4246e43a5d42cd0a7869311065387518c874bc34848a787acd4214f1b425d2c3055a84da212ef1f7034b92b25655c3c50aed66b9)
(br 134
(k 7 10 0x9f8f759afc9d845c8d7e20eb34a441aaa92a8b235dc245f843a2c83c2576ff08b24aab2629192ec75682ee4694d95421299f9b495a5c8d917071172353b3448d11a2a4a49c87acc43e533f13f94c1c22d1ba293f94c8ecac3)
(br 84
(k 4 6 0x2ce8ac32228daaa3fc59b0e327d1fe46d86e9)
(k 7 11 0x15acd1722e60f03091c7d5a1a723129838bf34e47713e85197707212975cbbc2f92ec71194957e3be121e68790f959f4e96188c8fb88d7c4651f9da5291dc572b324a74866a5d420ef8c8779ff1995aaa9741d724248c9d21e6959c64ac32222ed2b8c95faa89dc650792ae5668115a31c53bbd723c64a252b912b5084bbbd035ccf43e8b978c941f5fe84853a12ef25eb35cc66ca6d))))
(br 58
(k 7 12 0x4d4638ef31ca93ecc4516063052377c649aba417707554fa4fd4309738cb5550714ba47358488f21238933231234bd7707a2861cd6630d2123047fafc51552c38ca4a425d2212c7246bf0849c65aa2a6ac386a742a5558c88c9c44ba0e8f86b34868556e221ebac724aef4345992725d8e31cb33bd77358489887d21cbf86a2c9f109446aa2ee1aef7f886a2cef27c98a4622d094bb1d9aad)
(br 146
(k 7 10 0x10740e76466476505d27d0f5993bb2c3457986849232cd733509f26d722e66e1e535388a09b50d0ab87cd6622ca9aa7c77a6c45932a7918ef0af3cc360ecd12719b07b293b56529228949b47dae8918bb838939f567594a61a19a8b20c22ce2504da870cd4d8cd439e66aad)
(k 7 11 0xb344491a621767186841cc5097489729c4b976ef31d72434849f661ae53a29c9ea621448791a8425c9f3c85da073d4688d2aae59a33417231d9a97388b9334da832466084c6121b5f7694b4e2870c7438975ca342cd1e4684a4ab98a46cd458c719a9f48cb30ef2ee12c1439555b35)))))
(br 76
(br 142
(br 119
(k 6 9 0x2922eaec5d966c50b35d98ea305b1ec426ba36aecfa2b44593e59b15222475516691c951557afc578a09e3254494921542143150eb554955a116a112746e8250afc4f96350aed8acd)
(br 99
(k 6 9 0x7d0519f53b011465f90aa110348d36185ee116af5fab42469b5693ae917692841aecaf748855087b2926f1069ba4b234455acd1662dc91acdee74850aec37a4688ab59ac5)
(br 129
(k 6 10 0xb30c5399662d936b7136bb03e9bd82a32622b4c51dc9f2924ad6eb324a809b5224c50118236c94aaa4a62d25aebf0bb449425246d27d5a11650afc98aaca4aed8acd)
(k 7 11 0x1152ec5d8b748b14f70d7459ee3fd76bf0af448bf1554248cff4455a1ee4baac7b916bf2ed8acd17e6184ba4e78c04e94e893afd5a1164d8b72fce948d7474a058a4fc5da4ebf1a649d3ae92a2a2a82f7958e91943dce63064f25048c9d7ead0ee3a4f72fe4e3dd3661b1692b3))))
(br 136
(br 134
(k 6 9 0x8fa562bccd3de4e9723e1774597862ce480ab74593acc1c54f66a4e2bc2555e4119a63986334af5d9c68b2308b2ed7e668cd4d8cd638bf2cd0a22cad9df1b3dd8b31)
(k 7 11 0x12f10963a545990949e4644afc424d7598ff3362a334c319a61c54b318640dae84b052b3d1de40cef19a3bd035f8c32fe367baa4fa2fccd0435f91566c0c4bcf74d99ac756cc493a620af5f8af5dc9dde1832735e062bc545414ab0e57011316692f08dcc552bf152cd0d7aaa565635cff4bc2a5fe4c5aebf262cd0ffaaa56062fc98a7aa0bfddec5))
(br 148
(br 98
(k 7 13 0x1f4cd21a59d44458775b9521d23a4f32759a442ecab206bf16e77869de434b7638bb1e65d92387a6c87b0d6627f4f48d1b1235f9949fa365154cc4599fe6bb042369fcc48aa3749548c349c61a4f0f598ff176cd7789190f42d1b54b358f410c70bb98c365e35cc34a8d75f8ab2ec2ed0a2eafd9aa1)
(br 74
(k 7 11 0xe91c466bc435d7e45523434c761976a10cda894917663ba68217663ba5e25f1522157e21aff48d763c58e7b109a08af35de243cf32ecc34248fa12d750acc1862365d6bcad0350a4a1667dbcc8aa1ec730cff1032e91f39b5e92c1)
(k 7 11 0x2a47794963a84e91318ac342fc789f66230c810ff4257621d870d50a1486863aec8aaa6625448a9770315ec774886a149884da4a1b1550b341bcff5d97e4959a0875d9254557f0d45884afc9290d8ab35de2624c6464347fcc62abf5484be1a3a646bb10d6b90b4355e84afd6619a1ef315268a750f74d8f15793121b2366c943a55e66c558ead)))
(br 74
(k 6 9 0xbb3055e2cd862cdae48d9b2519a20345334ea24a9ebccff18ec32ec54778c12a6b39382ed8ee94064709)
(br 98
(k 6 8 0x35c2ee1e8db348790f938a4c3d86b30bb8da1e21e8daec2f8de91ab59ac71660bf4bd77157f91b2fc4cd278aa36bb66bbc8589f9167bcc61e0d72ecfd2b3be3619a7fbbc2e8ff77cc42ed262aa9)
(k 7 10 0xa2ace4e91c044fc93d256663a072520659881a1c81966e95d891a1c48e12e96392709f2a4c798c6c5764693c24599de48d5e4dcef7fc557ead05d9527d11b18f2398ab48198e548ad84ba4ea5244fd063e8ef27cbb44a042ecbf31cfa52523569164a4c43bcbb40a92890ef31e924c552ad13e5d9496386d4c54977a862acd))))))
(br 70
(br 154
(br 97
(k 7 11 0xc1246cd1824bae44a931454c1509591e72f236e95cb1c33443dee14e21c6d0f315088dcc5d251493a46879ef3180898c444a8989ed0f0f1e298a471b5caa455898a02bf25243a9c9554887a1c2fcf79892346e126d26222cbb849ed430d)
(br 96
(k 6 8 0xd72bcb91ae5cc0c5cbbc284ad3a5fe5784755a51c0dae8b24eaa8a39892346dd210f0f20223e7b270ad9ec6ddf09)
(br 92
(k 7 10 0xef27c4c61e4c6362ece9918a14450117f317785fcc491ba58f09057c2d1113f5787b5fc6d5217f1b3a53e4bc4bd3f5fc6e062c33f237234442849b6689f5fcc449e1227e36e963bec4053177931818ef12f81cc6221573f19a43cc61e35c5d27c819524fcc41fcbb2a662898d8973c487b349f0bb8daa646a7)
(br 102
(k 6 11 0xfb29e62e91167d8ab53881a7e8da468b246639df0929eaa29d3f48c3eca7549164cca74fc567aa10948d73da85115f81c4a1459117dc55235d84452e91a2b3d21e8d8a13ee2b492368aba55e95)
(br 95
(k 6 9 0x21d4288850c54abcc5163dd4eff23a4067e2848ec06464450123aa18aabc9fa2a0a18ec545490342d1b50cc5164fd1514940553317db5c0fe5daac8744891c053a0ef93a36919442bd766bca54309)
(k 7 10 0x48e9f313ed362469711221a714ba1e12ad21a509d222aa145889212e912a74c55f6af0af539314492a26cc715263a8c7f9ae2255e43480a228948e12951168493d888a7a468b988a922e02875690913635caf2ecbc951ae84a8d42bb))))))
(br 136
(br 134
(k 5 8 0x7db1c5190e4a88b262a32545391b4bd168756aec5155e21cad98afc4292a48d3ac3)
(br 119
(k 6 9 0xa32bcc11313a9e6bb15a5d856c749bbfd315f8af60a2c1fe955d8af5f891a628551572a713d5c89515a28caf4acf5820da5fae66309)
(k 7 11 0x8d976bf33448c85cc498c557e66aa46b889578ff1159eb5d760faaf608c1618fb30d722335d4553d66a5430e324c457bec98937aac255a42461c652a28b31252968c1a28aed1662fb10e60a62c35cb1c18ead18e669575554f2257ea91522fd2f7d8a7a154eb998853d7ed725e2667dd1443d3d7e35e7aad0959eb362a10c9531d8303)))
(br 142
(br 99
(k 6 8 0x3a451a2b3118225f312bd5a4fd233044a66f1550a2c40874cfc5fc8d420eb493a583090f722acd2aae91828ad25423a450a1572c3)
(k 7 12 0xe622d0a2e5768aafc22aa14594ecd10137828e02bb304b92fcfa33435d46c10a1a4a324fd4f22a56d26621d4d780afd162e421572cd0ff55afd4f0302ea8452542a35d8bb176a75c8b94c41cc852ecab5cc04aa88b2bee258c7d14e3ecfc8b14e45abd09ae93f454a742692a15f898931426aa19515a488b5795510932d257ea12122aa8553ae59aef))
(br 74
(k 7 10 0x7b5dc36127111541d5e41c7b0f319cb685a5d72811496b98e2bd9af118630ccd42461ae4da4247d2fc45b0c3f976b93da842e57e4257635cb9568ff35d4630cfb1159d9f5452667dae484bbc9390bae8fb8ab1d5ec1)
(br 138
(k 6 10 0x3046198e5b97ea90bf608cd28a9d9f5531918ee90c3638bf17eef17ea9488c3668ef1d2812a4faa10a95f9d2ad0915f88b0bf45a442bd522bd8e4c5174f18e5fbed5a146bb0fac727ebf30d430d)
(k 7 10 0x524609531918ee91430d10d5489156861a44cd0bf86c25423ec46d4e84bbc61b1c619f6a95ca14232a7669722fca72b48c8a798ae4a1119ae8b92b48ac177860a847ba92ad639193c442e4630e0ea10ff5f99a2fd861e65d0bf7d986672471b5ccc55345))))))
(br 136
(br 58
(k 7 11 0x31c5152abf18e24e57acd7e9d1762bc7bc258e0bb3e91521d16ff22a59abc40e2a22d660e28b98b5d7ead1032ad5a15e7d4252ac12061664fa544ac0c4a92f2569eef3e91d17e4aa1a81b5d16206d77db14818ab8687dc344cdf645a4622e62c554891c352a4ad031170d12a43516ab1418a90d918459447998a7d5acd)
(br 64
(k 7 12 0xff35cc304db1cef9183ca9c156871e61e7bb0d66b9101618b330d0a9d172cd031cbe57acc559e697618bb12b4babd0d668ef187231f64d61225d86b35c83eabd091f6b918e3ce56c360a544a8af2edde81895bcc874589799a4acac7fbbe821569533455c0e66156cd13e86a06d77d8cd156950f793a4659c3586c5)
(br 46
(k 7 12 0x5398e54966b90a95cb3459a742cd722ccaf1ae87256f360a542bd167db14628fb598c53362a4547db14a22fccd2745ca5446dde86b150e12ab933477b15e69f0b9548b34a8b917680a558e12aa92761a0b94acd44652d5052b2b79b0c45606868b9548c33053a21a9d17e61aa430d66b9428ef43435ccd458d77d92b61aa58a31495ae45c98a891ae49d86b314162c552aab)
(br 154
(k 5 8 0xc72fc7dae456b04569762b57e5c91566a7c4c57e3ed72255156689d60aac21af73053a4552ac3)
(k 7 12 0x18abf18acd18a40461ae47db153a08afb56b1c539335b9154f8bf2dc9899a9f15a5c9828aa1cb20b942a1ccd36c0c5393d247454e891afc8708b454555a24c5fa7c57a2d8aef19aaa8c331ca3236bf3dc61c8d0a2b4cd8a857bec669ee289315fa7c459f6ab1235fb0d8aa913a1f745568cd30d0a152c362c349190d6195628caf4544ce8a84883439e68a8b92ed2e9f2522be1a4a4f395b0c8a95)))))
(br 142
(br 64
(k 7 11 0x2ec25ed753adc3a566c30ab539de142c3638d32769fa8c84a7ee927ef759ae43e81be4f250e64bba5036085ba6c92a4eaf6389c90a93acc4650127f2559bdd869d0a4aec4dd16ab30d423a48519442d544fc9572cd0f24d95e26c45a4cc3598c35089f2e461abcab6695112f4916ec715d545418c8c3a4acdee5c54124a2be8261acc4d95e5cb1dd2c5)
(br 58
(br 79
(k 6 9 0x18e3a4711f57e9d1313a4a36384591b51b5d7ead1220c250d742bd1250923497b94974b140e94c54930d0477a6ef1568bf31522cd)
(k 7 12 0x282a78fa29ea345afc2741174144ab4a15fbbc3055ec718a15e7d15e8b6084898b0f31dd2305ee2bc81a2d7eb3166304c533516ab1461f57e34cf71ae4d85f0fabf48cfc92c0c84d256628c31522bf77850abc3a55a4e982509f47493a609430963adc2029d5082febaa4b149fa569aa8492871286922572780a7566c3))
(k 7 10 0x2e4288c6bf0af6693115a62a257eef1824e893a0695dc572c70da202316827d4258e2b49d315deb713a45885334da112bf77aac31cb9156bf4e89aae4504a24d602c707f9466280a06bf568494e9a0ab45fa459a0cd998efa0dc58a9f)))
(br 148
(br 58
(br 97
(k 6 8 0x15e87accc10e24ad824355649ca4a3274b05669510e388af21c5d8bb4b9c52a2558e4d55b12e4ace69559a847b90d246c55f90d0cec56684983dcfdfe58646839c52aa9)
(k 7 11 0x116d71e2af56afc6b8d7518d75990928b4925719578b33dd5ac1063b055e26caf599d24347da84b311b60abd7ec515e548513c55acd1154a8950af35df6a12b57e6086ba2c6bbed8a1fe818958a8e94c6162173f86a2d0966aac18ee93dc6bafd5a1367497e6f1f58ab7))
(br 98
(k 6 9 0x639de4592b435f6af21e3ee4eb30a12bc9b378973eadc33516206b91e6af35df6ab0cd54855c9d0f24eb1aec97a0e4796eaf8689725679abc489e72743d66c3)
(k 7 9 0x2ecc31fe848b2db50961a84488c39591b425761433d176e99a881a7e5461e7bace4ab905d9ec95976972cd861567b207072127b9869715e5587331c42a5d86b35c87dae479b5d0912b578fb4ad66c360a5425d722e55e1095ccfc4a943155588f0a1c35569522a43a8450aa586cd)))
(br 102
(k 6 9 0x61c3457986e9037a2461a5d5e0c3256fb86a5c61c55569514115495578ab5d8436b68515643c544ba5586a11f6928a327eaa11f9fa469f13eab3c8fb42542b9)
(k 7 10 0x13aaf13b09091c252abb0ab74886c25421668da47094a8952850110e55c344aa1a2cd2380d640f6a186855c3d67094eb0c29c873cc439e6c30f361c252ac12123050e425e62849721c14d0950bcd3e2cc87182f361851a24b324e8fa5d5630c8f8daab24e8fa5c4961e8facc84c8d0ab9))))))))))))
(br 134
(br 106
(br 102
(br 87
(k 6 9 0x2168dc8445bfc4c94346ddf232764e56a8489fc2d1b77c542a471958a723dfe48c93ced0b77a5c9d86b2168b1214f8ea9b5a8a92429b42c9683ac2e42efa7890d1d3b9283896240cee1307)
(br 93
(k 7 11 0x4ec5696a53d0d190e29090288a6c4a893a44b1b18912c5922649b38919103358a8952644aa7c4a67e97a769b83c0c91a4e24e6fa792312b275f951465271921fce323102588b1254715597b359f9354648da7e9b49e5efb1219f89529e762133b14ebd9a844a9c4fce2952c63215a438f69925ca321251a564eff)
(br 95
(k 7 10 0x1df2711627cc977c6c938fef723723077a8e4e0ad24692ef8d884cec50cd60715216419561edee42cfb1ec50922ab3f82b4a164cd45392a50c648dbbc545614c55a5589950c2d16216890955692223298a249d9ed92fb23685bbd473f)
(k 7 11 0x5887b26d923ed4648438a42b12528bb2427dfebd45cfc1de7fcfd093dc3c0c94e6632f15a22d933f7d851af44291245926b510748d16b177c6c3689b22e7e4ad2e08e9c4f645cfd7a26a9d9ec87a5c26ec6474e33f1353d836cd53e37927315a89f942262b54492b3509fbec8b2569d9ed1b98aa592f708f4b8fe12256a5c8b0fea39f87b27f158190f23c588e33f0538ff6310f9a9c67e7b10f38a5deeab))))
(br 132
(br 100
(k 7 12 0x569633513e25d620fa4da5c9f56cec21d165192e3dd6a27ea1a366d1a70725d62a709fc0d3609728d36811ee58946404714687148a7e76b713b7ba3693a4614e4aa467e2462abf146439151fe8fa5c908770fa9f58c1d3614e8d244995f93f27ea1a770712218d3643a5d2abb14610f015681bca33990f2711f51a6d3249c9dc0d6227ea1aec51d3b50ce67134c8fa6d2ab3)
(br 90
(k 7 12 0xad2fca7059c9e8e0b351c9c5dade7e236b7102538814b9174faee860a723d464ba04939a6b316e0f631d65a69f9d9f42885fa2502588a327c40ace4a0e959a7ce209927d774317e23d665bd0355d3f3b8092346c5dd0c2fcbb408fb4fced4e7320e4062a4b966af15a4863a10a81c84749037b9c481ac53e27f0344d2380880ba43fa064fcf24cc841de0e4bac5769b)
(br 93
(k 7 13 0xbf21c25d5625d365790743a541c50eb30959f8578318b695246e928d373f2a61fcff5189f46ceea2146b315e43a564e27cb30e94f8730fe9b2bd2b2305997f278e95b41e7613e3fba4bf0ff2191a0686990b5a869511fa1a6d2e23269a543ba6e0e13b83a1c699f48fa6d66b1)
(k 6 9 0x50c4f93148e0248a345787748c9c9fa4659ac44d4c28a935818b393ab44ba068d8b32068320691246839664ba069f9d8b11224d9c48d84bac4719da7c4bacd5ab7))))
(br 127
(br 125
(k 4 6 0x51c9c4fd312a2919689fcbe4ebb)
(br 90
(k 7 9 0x5444dce49c927a8939b69549caa226d3b909a449d15808e922aa32c6721d44daf44fa7e91cee427d1428093f9083d27cbba8c7422dee49cf75b89b42d3b519273dd7e324ad0f685a76a32769f10127d7a9da6da6276a3116b12fd7731)
(br 83
(k 6 8 0xbd9dc544ee469889acbe2abb064ced462dc4c8fabb1161f576bd90cfc2c5161cc47a5e4c6d68b5e8e92329acbd770f1924b8b713b3d916c99883d916c92f67ef7)
(k 7 10 0x4fc4b97af72067bafc27d6e10a39a6d7ad316e25f394c44fd2b2169aec9ea629c9364c5235884192aa79d483a1d763dd2325f155f88728c9f10ebb22a85afd7a8b0f749d031464595f155f897c542564e7d2729127e45cc44d98a93c757699))))
(br 87
(k 7 11 0x13b5a8612ed7a25cbb4cc8d0f031a66462d52e42c42c794cc944990b1bd1d4cad5672722625645c4e5e55e764d5274ee47151219fa2a23b2191a1e43c878acc2e73158989f9b5158d85ea648a9672527655ad64eef12b5bbdc8d8a1264b59091b4567707)
(br 137
(k 7 11 0x22c5b88aa2d175e89da8c9b5ab4c98a2a2aca393939116ab878b709143cc998a2aa78d8b527646d3964a9c8792d49d3948aac53e2a4e51d5a85aaa5929b69bbc2457e5ba36458a7a6da703064ce54e23d0f558852a5395b821ea953b24c52dc48afe62f7)
(br 142
(k 7 11 0x1765b93f5fc045b94649d7eef08596e77cfd461164cc0445933515fc0c49d7e2acd35e8bf6285e9572529d6ef71a6858d3778bb83848532bb16e28c9fc856a28d7aef8d93b4bc4593f928b34c816f2f9fc05215a9e44bd662f4a12444c97b019fa8e062845596ec52f497a364b93f81ad5ee9b)
(k 7 12 0xa39f9a6ef12d83a5e28e7efb1924bd762f4b7152c977c6c6296e8dbdc5b976202bb1debf4c89321c98ac443962bb162b70ee2ecbf22abd80a0677a8c7b88742d7eab928808e64ecc942d46bf2acbb8b88f07f1625fac85f97aec5255992a021fd234aafdf727)))))))
(br 94
(br 131
(br 87
(br 120
(k 5 7 0x51e4296c2c8c9365dcbc96ab22b2ad0f938932bba2c8c48d6a1aca30e98ca0da33b)
(k 7 13 0x4a55915994a5f152469d89cc94fbacc6c8da2a19a71968c52d6722463ed259da0c234e25baec9dc6c1f72919b0b9fa5f15b0a043ee5a4b5394554630c9dc9496beeb23ee5e912463ecacc9636030c94b54d92a7116ae90c6464a942d168f96ac442d1966a2a56cb18d73b42ca3ab31b9cb444d976346162869b2ed1b1a25ac2dd22b254a7c9fb5c4a52f2872338aedf721))
(br 105
(k 6 10 0x15a2d5932f16a92c8c5192128d371d1761bd360ea4895a6f21d162eca992191a6d6a68bfc5493a59843aa42c67a4a5599fa55761bcb549536d7)
(br 93
(br 97
(k 5 7 0x8b09f9c536174e9549dc54a1c8d88d1d2a92167ea7)
(k 7 10 0xa1ca477cec28c996496f2f25a8da1f2315a5191b28ce915553a9e5ac85371d1319d845c8e423bc8b0714dad4fb96bfc22e4ed6a7f4a848e8a7153842a9e3212290902850c61ac63a1a644bd0e4bcee4bd232f864cbd3b48cfe714d8a325297a769b1367722e25a7f9da7cb199213331389e2a777b346286122c2d4e2771fd36106b13a4589c445c8487548b523690a656ed7))
(k 7 11 0x5bb5c496768d89db5d1b5b825e9dc0d9a7b539251d2669214aad491a3a98a068da9d367f0b13895a246858e8a3a469f669fe43d1d5987f19a38a3cff1bc4c49d1c5219fa7c85acdae2a44d9527f9dc418ea489bd0f28e9fc6d868b1193bcde3bd6e46d3f23c7f6481df258d89fa8ea79bc7f81a6e3a2a49fcec428df1d13a264959f88f8db259a3edfea3))))
(br 116
(br 89
(k 6 7 0x9f943879ee9b12f7bb0c1ce4e48e1e4ed291173525295a4f5981b5c789272329389527e6b2b7b89abc616af)
(br 145
(k 6 9 0x12714e4bd434dc3c5a89b29c99978b55baec639762ee5a3fcd7878992764f01226045aecc7a7c753616abb09b8791d8d822ce34f5da9d9a13f4bd769b0995da9d86f1)
(k 7 10 0x4043fbc45d8d17b868aac4cafc9aaec9aa9de2cd04a932bb81b5c53853c75eec32722ee4e4e412c9f92d642099a544d157cd445c75ee43c6197657c9d2d808d73fc359363fd16cd08b66a0216c8ea6a8b7f94c4d51d7f8ff2ab1d80aee7e89)))
(br 141
(br 124
(br 97
(k 5 6 0x274950fe9b15f3fa7ea70bf91a642fe3a44c951224dac44a92d589c68e8f)
(k 7 11 0xbf2ec4aa8c3892afb146d10bf2ecb70e2a3acc942ddee11e713bd4624f255fc74acaaa9c859a2854a2ca2a72a3a38a7648c9438b72fc5f8ef5196f2507b28d6ed148c4c588bb58cc9978ef1bcc92aa64cbd47898a3a5f131e2f7063a3ebe2ee7e29cd1979dea38ea6c3c86f1e52248c93d1d62515f625eb748c96aaa4e64b470a75192512d1e56d65a2af))
(br 68
(k 7 11 0x2551311398ad426d6ed10cd4f8874787321d7f2526a3353197a3aa71a28b89b2bcc30d147b366a5463af70af1929cc4c928c92ed6acdb095945d2227c8999a23cb75aa6c4d99aa707f1cd925da6662ef0cd9a88f26aaf939434fc1af211764595f499fc8c136c90debb246932f22a1ae5dd6ea335ac85d93f5b09f9aa5e4cd244d67e97a9e62fb)
(br 61
(k 7 12 0x68cbc9292a4d99a539596bcfc24a53cd6ae35ca79f91329e5f313dc8e871216624c5320c966d846694e2153647546325333192bbc4c57e44ccd09b9fc754e29c1c63a9b064a6c715397ecd5a89b3345bc4c48c42cd59aa76889d2a4428cd2fc962c976a761bc451d7e334c335c6b8a764cc65e30c64b349fb5c27ca3334bfafa7e26cad1aea797cc66afb)
(k 7 10 0x9b29cad17e538d74fa646193609f42b354ef1136ef0cd5667eaf91329e5e09b56c4c4091ecd09b5d93f31245de3bd27277130a747b0de2135abcc498a463366afb11748847a449aa6e62ef13b8988f61bc4a315))))
(br 146
(br 124
(k 7 11 0x8b27644d23ababc5f9473f0d189b4c35e5e28da226cd358a632d11d4ae8a9692b44c89ade72f712f54d4725b59488979bd320af5a96596d1c4e9ee578f7a1857cecfb39d644eb251e2875925a77d1c48b254635c809a2af169959565da456f27)
(br 123
(k 6 10 0x2d31d26cc3334203695463a139579866693924ead43d644e4cdb4c76b6890916184ae6aaf04b2ad1e97a8e919394911749eb695d449f8b5a8c063ab3)
(br 129
(k 6 9 0x56468a02a8c749db5c978acb4e77152d235d1d0aba1c3cf226b2f4584ed1f4f1224dcbda7310bf8e864cc4b116e9a9928ea8d3616ebf6b91d4a4c923a64a8d9b3f)
(k 7 12 0x17634e2b2313190c2c97839a2b5913699619234bdaf0f0d3274af43a422ee5e5f8aca44af51c9c485156389b3344d95aaf22c48532bb0bb4da8e7e13a8f13a13a8f599ccbb1322b2b347abc2ccaf38a8e4efb25248d15ac842d9a4b4c72169cabcd389c549dc9ec25885652257c9e020bb938ab2ee1e7913642d472d27651b4e62ef))))
(br 151
(br 76
(br 138
(k 6 9 0x11315b4ee52ff1a2f905bab50f326be0f75b93bc44fc61a2cafaf8bb4fcaf93c044fd228087f19a6f4fc989e576ef)
(k 7 12 0x2ee93271a280ce42d6726891d8085b26c8b06f7daee4226c87976c335c669366f078b34d7b589b7db24f73f0bb1ce4e475277ba0649dde32485127aca3ab580accaf878c068640d6e778939de5d202779bc26cd79fadeca176fba290f324d711617cef4d966bb5a8bb176ef1df0362cc4a2862aee423fcc587857bec2be02bb93c8c988b79c8bba28ff474429e3457b898aecb50955dd164ef9))
(br 86
(br 125
(k 4 5 0x2bc80aecf740c5d87b5195f27)
(k 7 12 0x7badd227b1012da3c404efac9661de6f3da8c7ba267791580a6c7f846c560234de2405ee4c6068b08b2ed032be2a5890f26b0398885247351465d8bb28d364595f158088b21caf1f28aa469b78a9c09121d473b2d8d328cd61bcd721d7635d17170819ed220b669a45665386b0d68f578226d337cec7b518d31ee80cd5160711ece47f9ee851f24d603150f75ba46f12628ac0d36d1))
(br 91
(k 6 9 0x699ee7b0917cabc579ee9b22a59a8c3d9766b86b9ac7b4e94628cbb40c80bdd36b50ff26e0626c6b9e5762029b7ba9c245460b6af1134891580a8d36d1)
(k 7 11 0xbb136c93fc5dbbc7f9de93c047f99a48848d65353fc3c4e2c926b014d9442767d95c87489033bc819ef1d4d8fb57acc19ad616a7da6c539f6876485d9012bad4fb7f823ad1388914ab4c4fd3626d76ef2765d9f72737be421cbf0ef489766f3e8bf334379929b5a89fa071d09527592cd44d4e22701245a23345fc9df67b))))
(br 156
(br 81
(k 7 10 0x40d2733481a263be173111327f0b45dde4fe0608f5a94f3b4fcaba7e34d3528d3dff1521623cef938f73bc324e277a463a0b5a3a6b0b57acc8f91d47e2647d270fb135a857a3f1368877c749dc4e2ef9)
(k 7 12 0x2bc214e2ff22e7f91722e3e55f27aca1c29c2daae1e8192d26d8e1355393555c3c7cb1d1623c9b699153e55f1312234d0a44c96bfd16b10c5448f11a2c57c848c7495abd66f725642cd72bc54e2a55512ff9088a9f2af31c4ec0c15e8f5a9a2d3898d13c44adf3450f968b15eeb7))
(k 7 12 0xbb48527202f710190a4e405ee4fd033ded69929c47ca340cf74d95eb515e2bca3938798187cbfdeed1028c6b8b9f75907b598875196ef71de51c75221628ec3c8ec0cf74d8f728dfe40421e46f11e280b4496bed5ead)))))))
(br 86
(br 100
(br 77
(br 105
(k 6 8 0x12547d130fb1b0c73dcbc9aa4648e26979d44a91677a0684ca4589461e3130f2b128e4a263033c65e4c491bbc4fbc6373b)
(k 7 11 0x454b30a9539670f10e277036690346d2a27c956b9fc66a8623a29e633b4a60e0c694a9cb3878b144e069710b44d23ab88721ed7206b3978668b13e8ef3c98c97a1cd78da2c8d9019f8949ec6f818a75489acbcf94588723c4067e6f59a8c17cb3a292a2372325eb32724e5e2f93292322c40e629919a40e6325426ae264fb20630c24495e27db34f6212610cd4bcfe9923697a2e2ac7))
(br 102
(k 7 11 0x1259ac0c4fe061c64e12e3ed0e7154a8c40e2278878ac284a54e246c1448745bdc0c6439b663039a81ef5f388719acc48dc45521e27b22c48cb64fd2345c6ddea722677a220f67f2168b7889f1fca30aa15512368ea496168b083819eea998afc9a87b54892a7ca3456062228325444931444f7257d8929eca30f7271170b788495e27b12f9193f8da2ddec7)
(br 107
(k 7 12 0x146fb3e5030a33a932264b556cbe0f29f22c69a8e4a25ca31a68b8990334c83a5c549a6a31a68591b9aa2ca20d35392e45c4c2a51545cbc2a4fe7f9354fa8ce33124e8d93951e07111a65192eb112e519164ec8b46d525b90f40c9711b5fa2d8a12eb316a23c7f8ba8e4e27a97a3b5f1d423ca392cec4f89f1fd464e53f45c5da6f1)
(k 7 11 0x424bf07f1ee973da9c4fa12d30fb3a9014c676a316225d1ba296a0d340d16b1929031457ba9cbf25e5fa2c4b93e45b4dfe2068b1454591b5491b77a9c40d2eb70830ef9d98c8b5392ed31314792e51c4bd1477ce516c7899f440d163dd0328c77c6c1f552779039aa2d4e1473b46c8b6387b93181a9ca33ec97a2dfe20683a36ef2768dc9c1ec6d8dcd42552e4c48dcd52981d0e1287))))
(br 88
(br 102
(k 6 11 0x1512172913e4d9263fd1653cd415727b2965928c727ca79a8bf3107193a1677a5214e68bfcef3ee6a17ca71fe71176efa18f73c6229710f46c8b53877a2d8e26a8b5dc8c22d368589b46c8b2eddf07)
(br 93
(k 7 9 0x1253ec92be44b8973e4deef1353a8599964a9b116254ef4888b3bcfa3ed2743bfc4890a1c4da34d355982ccde9b21e4a25c874ab5c3be861366f21ce950d6649c43d0c43c6df21367795c7798cb7095a1a1e0f09)
(k 7 12 0x48a9c6ba7cb302dbdc1adfe6bb4d0a2069b4b814681a1d07849036b9c493a064d843c0daf2559b4484a362dd22244d79f86b21d0935d664c4f92cdee46d03237093fd16bf06ba7a2e2163590eb3236f9929257d84b1ad0b0f185a2c1de5bce5f27d24649d1b7ca1e2620c951f32512924ef9929f4949257ca461b503286979aa1e12c7)))
(br 124
(br 93
(k 7 11 0x84d549da5f1514e388aa48b5c18d4e27f2f37a6c378bf3a8a7424c6af029d232f94adc84a4e7f93f47cff2fdaeab11d287099e91b49c4dcc492a2a9197892a23272bc8d92792a2a915fa644e55726b2f8a8d73fd31968a1a5e99939274c63649d0746c8fd0e1287)
(br 99
(k 7 11 0x758dabc146369b2369389cc4cc656e52b710926e8622a713bcbf2629dbde362bc68a6e5e22b2f1a29dc6e268d1361153d916912bd7e26d1b4edee1228b2728aa6e269913588a721375b9792349c9ac268644d098d85d18a8aa35231f668cd67687)
(k 7 11 0x5193b4a5ee9b2ac4d4ea4fabc579ee2bc7ba64ab93acc559134b82dcad5e44e3626c95ca4997badc7b845bdcb34391b166f74d88b12f276b88d22a23636630f123713499d47da768da1d5ec51256b913212495af3f518f14448acbd5e2bca915ef17b8929f42dcab92a444c848c965655901287257d9fc266562b3257dabc3ed1a1229555a8e4e44c5b91546932910ea22d32af15e45a1e36bf)))
(br 136
(br 76
(k 7 10 0x1250b395a5e1eec598c0c949512beaa2ce4a314951de4ad542bd6725a18929e4f798c9c9ea631b11b44ccd3dc4b98e2cdee6562ce425dee8d90725d9a22c971eeb76288b48d7e1551b2bc1e4af83a547fa2d763dc5dc9c93abd6649c97a4eb32025f9ee66a273109b22caf78c8d8f45)
(br 70
(k 7 11 0x26b1395a0e53cd1315352875d98c0c5d91d9194398c6c779764d62e48c959569768c9c9198e4d9553e8c5488c71eec598cb431d224d8c73450e18b0311b45bdcbe2631347c68c9c89c5d2e29ca7bbcfb1de78c5e4615ec510e8baee0f45)
(br 58
(k 7 11 0x50d35286329433ccc4aa93110eb39289899aab8b8af15eb312eb72ada3272631b29e2ecfa1febf44c4dbde6209b459f74750c7dcd59b2d0b79784d90ec57b83450ec58987db159b39236458ca26c873c8c722e5a17f032ecc71ee9f2f889a2c8f8ab93b44fb0f166c5d2e3a4b7918b78389b25e7babd6745)
(k 7 11 0xf157b14bf1ae4b4f157acc4ad1b669ae47d2346d0e3dd1b1e4d78ba7c939273dd8a3fcbf3166235d66ab081b44af6297e3dc49da2af598c735ccd1a27da068d98c919ee81a368745d3e494a72625564e3de3625c9b9691b12e9ba2b456e1de3be2e68c9c4f92759bdc7d94e68c0d5669))))
(br 142
(br 76
(br 98
(k 5 8 0x87bfc1e53626e5e4c62635c915f9512d33141d9b0309b4f87b63966f7)
(k 7 11 0xd11e291b1c68a0250ce978acc898f149cbb31dd249d033c57e2cc0f2975b92757b443a52e59a46c7a29944bd43878d1404a1bc67e8d94315e5d96663cbe4e2fcd13c6aa31cd14042bccd4ba46f1a29d45d99a334bf788899eec71e2cd3085f9b4d10f6c70f15face4f2512f4d82dd2778b5c78abd7e13685a2c4da8685a7cef3fd9ab5))
(br 70
(k 6 11 0x26d2ed12ec63a8c0f69177afc9f8c52fc5d97e7b48d164c4565def1639270a35abc498c0da32f17e63ba4288c6207313c56a849313c5a22262f1b18a0af38a5e8b5d89740da307)
(br 58
(k 7 14 0x7bb4ccd19ac520240d1b98afc4595e749ee5facc17e66dad471397b9d35b1d3234ac5fc6ed21372546ce9262cd308ff2870127298bc5469f24e4d89b1a2cd9c909345d23449b1a2cda1aac1e4b5818b57b90349e022067ba4eb54254226cb57890344c9cba474c9da2b7)
(k 7 10 0x31afc5fa02ef097a87035facc25caf5998a5ab4424b3140466b44f22fccd314a211b7bcc4d15aa7c25e7a4064e4c50124ed11f9251c459a4493b465229c3cc2498ad48189793b44c6b71035f98a5a9030bf26e4af75989743d2727e334a3a1c0da2ab))))
(br 148
(br 76
(k 7 10 0x62c9c5dc25152d412abb84d445f8f740e4a4ed392aa4bd1b618a8a91f6c72cc89a2d8a911362cd5e1debb31cfa41e1210e85a2cc73bd9aa117650d7e2fd6e2ed033dd522ecf75992f19a5dc1d164bd2563cc4578ff87857a5efb9392735d133fccd0cd44d8e2dcfe5522e0644ccd495eed1)
(k 7 11 0x17f311a6a11093dd66699133dd093355ed10bf12581d0e62508e9206cd68aac2d606849ee3dce21ee7d4254244ce909738966f768adc22eef15efb938fb3460631cd17b8bb31cbac0c7798e2d57529da297848ff35c913447d8b531dee116c581cc453dff159787fafcc72463fd2ed174845b14508a94888b9889584aec87a1281b460e8d))
(k 6 10 0x4d95f4518e5dd444d95ea109b2bd77011ae34cc79187fba52ed12067b86390f3dd03459a28797829da29b35e373122e2fe464044bb45d2087639c4a13463709)))))))
(br 102
(br 76
(br 100
(k 7 11 0x444fe9504fc77c6d8e9b3a91b8a883c452aa924a3ecef08b4ac6d259f88b46e4628d2f46e2abf09527e0e1033c513251d49186b18c7897e7e83a56862544aa864e0a78387d3d85544c949f9214f60e9577aec1dc91a2d361ee8d91b93936c311b93897a18ff77aed120bb939de41ce3610bb28e7e2ee0f211365dbc52ab5)
(br 136
(k 6 8 0x1032629c95e55bdc62845cc60624e97b15ee511ee4950b177078184babcbb939e495a4e858e22bc25686bb8384aa86bb1434aabe46f1)
(br 142
(k 7 12 0x988f211321346aa15f2f2ab1b123a2ba5e275051908a778898afc539debb14ef1448bf0ff29e0ea1a4e4c5214e5debb50a142bcbb388f71e66240da20e33f4c457c8de3251691fe2730746ddea15d956c52461429f838f12067bcbd1b958d70bebb226a12627bb143785d9bede35eb217681a19c4f61df2f0ef5dc1dfeb5)
(k 7 12 0xa185a1491ad492a0e0eb3141e5e0eafb236ef91d943be2a2450f2ec35e7f0310f4dbde4a2c2509a36318a77c8418a911d462aee0629def311762edfe142bb77c565e24f2314285aca929215acfd157484dad4a730c6b8d13aabca1850a05234d98a4252177aee0f29))))
(br 100
(br 81
(k 6 11 0x1d4912842557616a5fcd492cedf67fcfc9d9f68da4a40cff27efb5d93f40cf13fd6a8913f7fa12971313ee360c79fbee7292c543aa4a2a481224955a82d4fe1ed2a4fd0c4ac657707)
(k 7 12 0xeab530c7d90f40d361ce36a7043a56861fc950ea774d8b112e7577aec27d3626ca95384a67e976184ac644a9422554eef5d81073c6c34326d354aa9c1957e538bf31d2aa9889ec6392714ef7888b50651d5625488b2a49f5acc4afa2f158d877c6e0e8f))
(br 88
(k 7 11 0x4fbdc78c8c53a5c2ed4249877a853e116ef53c6c22e36639de27cc77b86ba14754ba3c969353bc94bfe7e4b622a320614f3b8d8633bcb5494779d55e21ea724a87896d94eaaf13f3a8b54db5c508871df3b48d114daece230c22ddea71193bd42bb428ef42c429033b1766bc5c1ae4fc9485ac9fe510973287142a1c548e2097471bd114d9d54707)
(br 136
(k 6 11 0xa915e9711b18a51af85dc1d1f46c78c8d0e2bc41a2c57b44ea2fcbb8ba7c5388712e83a555e3a49ca527b54b0c7d9e244dee12ac33464e22ef122ef709523d8668c9eb611622d53033de62ab)
(k 7 13 0x2fcbb15e4b8af8aa3c5a97627cff9f8bf2ecab3d92e46c508ef5ace62aa31713c576424f15783ab0d52156c3186bb50ba45595e2fcb525c9cc554613f8aaac5d95e95176a174a0e153070955589326cd15aba4eb29044a8d7e5783bd123aa8d6a17e5a877aec2f9deb529d0b1b12244a8c1dea15d95e21477a047545d6b0724a428eae94f874aec47abc47a0eb5107579075a9d586494859fe4bba5571d)))))
(br 98
(br 76
(br 123
(k 6 8 0xb30b322e5ec31fe4193ef92629c9274e5064f88d96f3126293acd22187312dc1174561acd931123609f28c455631c9f5b898c9490cbcadc45662451146d7f1d)
(k 7 14 0x9731c41d237f8d73fdf6bb18e30c27f2997bfd771512b2ed862dcab2edae5642cce65dcbdf617691779110ef5dcbdff270bb7fc3c2dcbb97a2212f92aec16e5dcc4b39791d929e49516f134d8b72cd1322a59afd224fc2aebf98c9498c444ac1daf030acb5ec2247599089f2fcef98851daefb122ef88890a5e89adcbb2fc44d6e5fbbe3a30c9f2edf31b))
(br 91
(k 7 12 0x9d20640e265f9ee9109b35e061567117e7b8851c642750e2691036b8f757a063a2bc319571d11b7ba7cbb7c8d720640e4244de29b64ad48184fbde2249c8da7e1c5253cc0e3a35c4adee8d98d292adf2d112b9387ccad5e27a4b65eff3e5763e63612fada36631d5eec3)
(br 71
(k 7 14 0x1167b95eb30ab81ca48185ad6d3b2adef1d32444da6578af15e69aae4e102ab7bbe409f254bf46ad5ae578876182356b318e8565ae61ad5920eaaf0955a87557b0df31b08e992d75a986474c35991d57c1c4d95e558af2aca6244d78b86baad1615f2f21c4fbdda22ad1b24e8dabd8711)
(br 131
(k 7 10 0x6489712a8ea7daeb5094a552e8db0c8189b69acc9289535d6a2849561aec2d5ae5991d1de8d5d91b12e43aed8685021df6bb7f8a92edae22c90a1e9710e12ab54baed8611d90a5e7524a8da3a46cec1bc754a8fb498c3176fb46ca430d769ca1e50d454e6224ed1b7ca1d5e71)
(k 7 12 0x9b0bf4fb5c54942afb0c6189f5ac744f9762545d9fc8761be427c8db5cbb10e4c4f96ba2c40d1b6bbec3dd3ed12367bb0d5227c245eec35988726c69b5c3fe4e20deec35586885d94356c45d3d928761aa4488f74d843bdd86b310e3ecd14d8d322dae1ff2724ea7a8ef761aacf711)))))
(br 90
(br 100
(br 76
(k 7 10 0x254598b34ac243592f2cdee23c1ef6197a367f4ab0c8d8b744966236849cc8b4a8988952ad851f42546d71074bc89a5f0307f5d9173f0d74593f1b35835e1e734545bc0c3be624be02bb3c8426430728a485013c6b32f1e31b4a84a9fc599bc97909202ff9f9dd469b)
(br 81
(k 7 10 0x9529c8ba06938958d8fb42c83cedfe732361c672928971fc92a0e6f2a437ace762547194913405390ef25116599c4ea9b15b3ee7292838cbc92cd4ea1273dbee5256cfb2b71b8b87b0a79ca2469a3c3f87147aa4358e21ad02348f6952cc1ad2a38a7e76d7)
(k 7 11 0x4c4f14bc539253ac846b96184a4278a541a65d9e53608acc4f29b9789f25c3992e9b589490fb2916194a7b094a9c4399661ec9b1e28b87931405a634e0e1133ea9c4fa6c9789f78b5c58858be52ac38da3c46e123e51b226d3276f73e91b618ff30c7ba5d12058c6ce7091ee5dbfd4e1023ba7469a9c8193b69a7dae2aeef25c4f9de9787d5889da7c41e76ef3caec4843bcbcf258c0d36b7)))
(br 142
(br 76
(k 6 10 0x4ae4e6b24e97a36f714241cacc6d432032f202b74d85bb0c59b5c83a362de7ea18b797a6cd6224b335c9b51aec49d032ee5e4fcf740c4ade280c9e4a2bc78b5e36bf)
(br 91
(k 7 12 0x13e2ec73278d67b9c47789b3c4714f84dc0da26927e9391a41d461473f24b2341c7e810e25088d688f941c9735cbb40ca49c90a4ad3b28692a7230caf8d964d712ebb4084c60627e76bf24ad13498c689021a4819c8a349d032ee86ab202988bf2aa89186a14291b52428cf64ba0f4538881c4ca31e2bf262f792877c851328e7275)
(k 7 11 0x776992661a6c35d1aa71a66b9ee35d7e9f127699ee34cc344cbf3dcea30c93abd020619c51b3109327da65f986f98da3c1c51a235763bcd61270397861a14618c33a9c643071a634d3934892afc3eb4ca21f2ef34cea344698d3779f45d9fe34dae3a9c53e2244da14688f61ee361a3473fe0e71468af35c6bc9556a3)))
(br 124
(k 7 11 0x2bc57c6c2bd25808ff4fa8c49e568dadc4bd1b4055e9908d26cb3428f7162494eaaf478af27d463fc22abc7b84dbdcc655c049f5bb44226b75787ba268f1fe89a8cea24aa32de022472546d3ed32365b858c9cf741c7b84da3d6228e995fc6cea2fcf72de02c31465b8954c88512a5891aa32dc929de2867f4aa66122341bd1aa32dc919fe3fe5e994d8b726c1ee0e4ca5586bb)
(br 148
(br 107
(k 7 11 0x4bd02819397fa8c40e4a3fe5e990bb28eae28e7e4c438cfe06b709728c8f5889507b4aa168f0fa6892aa3097588bb4a94671468a326d6e16e3892abb4cc1c11a7d9f8235a33f818991364a9a426d62469f60ee9)
(k 7 10 0x1033dd6eff30c7496eaf09b7488b2bc9b588e95590715ee9699870f0ff4da123fcaf5f8f715f07136e91fe69a1257838cadeeb7688b724afb15e87c1ce92629296e74bdd86750a3589325b9250e64d96f078492f12e5bc1d862fc4aa8c3e93653adc458459c5362354e2c238a34994ac1c3eba5febb))
(k 7 11 0x24c7b9868f264b716e74a5c4f9d23bd3b5b84bb5c6b936bb4cc8c2c54e5f8d14d8bf23434d3eb16b8b1618c30713c62a346628d2c4619632547827e2b1b3fc5d9629b092aac8d1a67544966af22e929158d925559621122073b3dc6d1ad75186bbc42a8891c6130109f8489fbc5096bb443de568b8bb9392745c849b67e1770991ac5d335)))))
(br 74
(br 100
(br 76
(k 7 11 0x1072771543cf7054c85866bcfc4d845acdae25f214050746d87590c3538f72431b548f731d6649cff5d9f44d888c6d52202c33fd762ec485013de5e8da22c33d87bb0d67451273bd763bd2748501599238d84ed3d7793f4f521a1aee0f09)
(br 81
(k 6 10 0x4549f9f31b41c59a0efb20f091f22449b5d90935c9b59c944ba0e20f0935d67292263fe5e8d859b5e4a35c94a4a88a45f624e8fa0eb3849d411e37c9d221259fbe44facdaf17)
(k 7 12 0xc7252c329c61aec7b9ae1f4c393acc819a60734094249523095d84a67e972ed86212972064fda625e12b312ec311b6183be8e3be7ea1ca4a1ac32d2c33d84aece3070f734c398a95f88b1fd871b7c8539531b8a897236c38381c65a69c94c3425668f)))
(br 97
(br 136
(k 6 9 0x41c80b1c46838c1d62bb046aee0f210f64c95e1ed3a275fe274af4b5f3270f6157474892d4bd2780bdc1ae99919ee2edf31b)
(k 7 10 0x11b09723542e91fe7ba4a49cf7748a922d0f1167dabca188d26552bb83ca4939fe7b859c9cf7929238d89aa533f12e59bddd2252fb1228b163459f6af43c4ca2f1b0979f8ac9c55e4a5d227f297faee0eb12023dc2567347c9d624b52922caf11fa18a19527196aee0e155588a92bd4275093d1d1e2850a9116250aee36f9))
(br 93
(k 7 11 0x4a51112384a3644556f91f2424f98387b88a343ed07579076b8e941dfe848ff03c55323579ff452868dc25f2242a8cf4ff49c1e32349d5f4588a6448cf98d884acc939e27fa13230af46e8a84be532132d740c91bfc9196709749234953b0fb265520e2fb266a24951769b5c116713ee5aff13e264715786543831abc9b21c8c9ae43a14e94bc260eb1)
(k 7 10 0x54a3459c440af91c45529915e3a445a66464b88f1d30959ac4468fb7c845bfc7c9f6af40493b5d322cc404f151be44595e3e51eb1928d70af35d3291ac44fa2e3a90e27d4627d32f98d92746c991ec2464e40daeb31e244dee8d89993be622bf))))
(br 100
(k 7 12 0x30c43a9c212618a92c68b1b7ca0e061c6df283ac4ea2363bc3ec9d8e83ac64a8f08dc8d7e152c353a646993683846a6a49492c6c92bee4ef95fa8c40d114e54e618a331d3211b53a123e4145f31b61d7c48d4f3b2668a20f214453906b3ea6441e5e31e46c31079dc24ea2130748c9f90346e0e2c469a36939f48998df35f0899fa461123ec0e0f3b0a3838c344a664ab7)
(br 97
(br 136
(k 6 8 0x4ac485f67cb1c26abf7c87bad84ba147b55c9c25f0124a915984dd0df245d270b32d9172fadbdc7b89191935515f31b)
(k 7 10 0x25e92bdc42c1c2ce5e46e4643d1b83d943c4812c4758dcd43c63612e63966755ba0e3448b12f93c048dbdc5b85bacd0af14cc743de860fb58c9d1e4949598c995b826caf22d633f83913135af9ee5fc74938af95ea19c9432b32715e5896f5f286a3927a4bc64a911478989b145a3a3d621168f5f9d636f9))
(br 95
(k 7 11 0x59435d47350ab519013c5321569135d6f1d236444b17488b1171b4c8735bc8c74a4a081d96772584892c0dae9a84ccbc24e992260249d0378c947b90b2dc9da169993ba63a06b16d33271274cabe22b328a938a1c9e4a49e5e516361171104ccac58bee4f2522692c6d1e2362664f4527655cd445c992ae4e46c93aaddf25518ab46c93a3655c956ef9)
(br 99
(k 7 11 0x26474a2212f3a64e914cacc20248942750a2f93e891a76e9494f98491d24532b72367d8990d7253ed6603ace4fa48be6261f31b3a493a072584ac448cb324af9319233e50e48cb31398d9093ed46f93a88f2248892637acd32af)
(k 7 10 0xea0751be4f454cabc3a525589077cc2492a0e24f257c9172c66ad70718392f478757493b42d4642c97947274cc748e9f2485392731d3a87d2cd110d759ac4898a255be64a0c655be4d711baf9232ce7655c754eb7))))))))))))
(br 138
(br 102
(br 121
(br 119
(k 7 9 0x992f4a485b22e8252ab43e85ed0512504a0c952a23685d055a16a1c5168106717503416293f4e5410994d9174950abca79219f931ad92727c50abe664744c97b590c58ea52812960e205414c441e7e2948d9994993a8612bb)
(br 99
(k 7 11 0x5e94b2511a54ba4504bd5790b26a85cc54a0a598a92fb54a24264649c5f62bca52770b9282924469e8d9aabca974a5442c46935a4bed5e49c8d1c4a7bed763ec7da528d1f6c954a8453e224444fd170b2a5320a19a9fc4c67f0b5287f2a44c67e84a5c7d8dea326285a2d92ad15a0fba7c44a08a299549112227da04445f68d578fb5253128a25525a7c454ac5)
(br 94
(k 6 7 0x9fa6c4da627d13e618a526c9f5d90b57a2424771938719a8c949cb0cd50ba089aa7c5d9473f22c2d4e24c90b92abe4295)
(br 84
(k 6 8 0x1165aa8c85a229f1634cc1c62f0f0ff3f62aac8790f129839414d5f73f4b96343d3f3fb0c898aaba64242ca0bee7e26afb0c53a69f119582866aa0bee92af)
(br 79
(k 6 9 0x26c5a8bb44826aed4228561177113a52a4455b35088a7f2b57c2c45d498e840aacbba0898aacbb42e6a4cc53d5f2b0955dc5e22c5)
(k 7 11 0x12508f52942c30971fd42071509fd8abb08f2ec93aaeadac69f9fd8aab038ab438a866a8584c94abb2669faad8a142bb0e94c885a651227f0b50abe428b2224453f0e288a5d561d3354a411b33a7c455e2d44c89752b0c41d1f3faec11b119e846cd52921662d0462c469e5aaae2e116c309923492b267ebb23e1d240a5e7eab11a4c945506229aabe4295))))))
(br 129
(br 141
(br 159
(k 6 8 0xa115938a6c49495285929f12623292a8e76bf0bd3891964a9c18c7b539362948cb254626b373253ed7)
(k 7 11 0x22eb7cec5ce8a3be822c6efaacbc9da82264bdb08a72fec60a5568ef4cd06ab37092ced3e0ad438ad498734f946370a39b88d9d93d7e4ec325521d47d21c7b519194944986b43cdd2212230c953f4563d7c4dd8e1d33553856a6c33a8c5ea9dde2f435d7aa715ac747898cec928a39b9df4127b1115a988b5748bb2d4a75098b354f839cec4ed414d53e4792c4f88b08b8ba7c96265354997d7f57))
(br 132
(k 6 10 0x26a264a524ac963ab45693e4951e1d29f2b4c953874a344da169f6bad47489f2b5aa88afc41ce9496764d5193be6614aa120471232c9354e94967ebb)
(br 159
(k 7 10 0x12b0c94d54e1369977cc450532528a35e91964c941933b4f87124ac94d84da32bd136c95385395a3bd33631c48c9254db2577072322ecfa0719aaecbf7d8978ab338813bd46bf50b5462a1615681948bb102bf6a8a5234810fb40d841e489528d746cc66ae9)
(br 69
(k 7 11 0x27a2fe62495314d69f17052993251ae64c4546838d517ee941ec737092af54e5f89f5551d5588895a749ab571fe779ec77c1d773325227c53cce4d6aebf6a8204992357f291564f9575fcd5d213f5f2629ad3e232b15a6495f5b5355f84cbbc48532c51d250cd42b4d5b69310f25a99325a9a6d772f)
(br 60
(k 7 11 0xb52b43255a9b1362b4325370726ae95a92541d7aa70c94bd114c89da7ca16a8a12169f7489f22264a6a8356afc23e1e256222b4a16a840ca51113f3574aac979531df4f3388713f0715a7498a6a9ee660f697a57612929e96433a5e9bab92f1319dd641ed07999079dd2497d4c77a6a4dd3c4bc88caec24ed361d2a79ad5eea4c427e0f3b13574a232b05092ab53f8b54d93553cbec6bb)
(k 7 11 0x2568f1925fcbc284d55f9cc5694e3ed2f5f8e9355567f1d2889aa3e9328b92b2832f3faec4aeae4bea60c9a9ab36f26249683579d8889925697ac727685afc7798a4d9314451a50aec98a4a234a19aaae9e2f4a09327dafc95a9e9b9aa45cd174aac266568b8952849b97aeec667))))))
(br 125
(br 99
(k 7 12 0xa19fb24af14a4fc8b64ab457845a445d95b41528af28d7a2548f22e4ee7ea32b5932526e325599f8525935f146193494e51f598b847a44bb18a4dab4bd1522ee4e2ecbf62a6451a324d8ad25552c9a0850b245d94964a8c64ab66b1b1522ed422851ae913746c9babe8a2944d8bf43ab4af25699a3ea6176e9152d126aad1323db169f11)
(br 94
(k 6 9 0xbb176af23c8ba7ea311949c649473fa09415662e254d1146719ac6c262bbaf93b8c89fabe17070ab29e56131224719fa9d76d5)
(br 104
(k 5 8 0xa3132af09957c6c205464fc93b0c9c828cad4aaf7483aabe3735099a373559c4e667534ad5f11)
(br 84
(k 6 10 0x1fe1926ba57115fa2c74c9c64853b25463260e4d5d215a64a9dab3f02c69f99d0335749354cc1d256a6462aaec72b88abc06722d93419f85f95e2fcafaf9466a22ca323c9aafe2f1b)
(k 7 9 0x284bf1d2ab0d75a91b5fa8c41d4211ba0a658abb11a64a223153242ca085faee22c50bf8d8ad354e99fcd62e8b14152851c859226a18cc5a0c5e36242c9839170a7aed0290cd5d213747d57632c6af1771723ea9935a7cae2295)))))
(br 127
(k 7 11 0x64aa45791f5dbbc11e476d68b2a70b57b445a93e325525e885abc4caecbd77a8c909a2484d13bcf63bd194591948456932ef5dcbc22d4e18b3f22d865188ea528b2429f93f68c2d5e48497a66ef5dc1c4f91f4f55a30d8a13e57b16422ac54956c308f4be7a1f4c59babda311048576a75063213545aa450516ef5684d6769f216ef2e2525de133439664257c56a66879aa2d42d5)
(br 119
(k 7 10 0x1422d4a5688af4f8a4a34a527aa0a65761d450a6450a955b1b0675788ecdd318d89931ca094b251419bc6d5a1a24cabc1f5a2bd1558e8af2f63298c6c5284ad55325557b255189295a50abdab0b012e2e8ea2daa28d7a14268d6c5095568c6c46d42265032926e2d499132d19fc2d5e0965ec5c509318dc74908a140ca57707)
(k 5 7 0xc313b57b548e857a065230cbb10b46abe2321054a2d871723a5288b15ec542e22d1))))))
(br 94
(br 128
(br 81
(br 147
(k 6 8 0xbb11f3b1662d4fb478c12bca0d84fad513f8ba822be77250919f8fe123597796347853e6afb4ed5ef327e45cb39d8ad2cd772f)
(k 7 11 0x1fc8f20f2d2325b93e3fcfc5bb042925c67f1983abc27eb327e40d3f97a6dde4bc79a5e9b9acc47985d87dad9414dcfd3727f3b838345373529e3993f4dbbe5f1d153ab8979f58e07d8ca3d8246497cd5164d48b31d5e26a57cdd3b11f4f69c4c998ab9aa5e55cd31a69f2caaea924e52faacfe7627e9b0671f4c19989fa9cb51f65ebb26a8c8d53050769a2ea6ff))
(br 95
(k 6 9 0x1fc6731c8b24eaf206639161ec8b4893557ab439adc618b76b9273bd5957c9422d0e157272dd222349386b77a6477a455ed5)
(br 74
(br 121
(k 6 8 0x26a235869fa2c61aec89b1c77a325654f4ed139aabc598529fd76558b326b2b0e6fb2ecab2767da0d5f27)
(k 7 11 0x1fcc707f52aec91a6aaf1ae52b245998657ad45653557a3415ed39d94115f219386ba4664cf493d045d927578af69ceeb32525a459534fc8d3bc59977274c846aec8f2cd5a1275dbe4a991a93d9452cd46496a46d658246490a7f27282469833557cbc4d89f91b2f4b5764588b12530676af8c9de3fda707))
(br 67
(k 7 10 0x5052d0d39d8a523e4e90857bbc5991ed3acc948ba4649e764b452c66724d452c645994ec9236aec10af93853a2cd32be2613f3b09ea35195dd4dfed5069ccc69c4e8234e2e2ecaf9dc1c2bcd6206a72ccc73d88d14f1915b3545859d4c9aa2d03192c74d864a329acf464a322b66b5314a4c91754d5a265672720629cad225353484c8faada9a35772f)
(br 53
(k 7 11 0x6b91eab2645d88b6ba7c81976304fe45a94698f341e7e9b0ad4f87d1aa814d8714792b16f2324f3b4cabc2dc4ada693abd322ec45b5c5babd3e55c579a7372af3b16e79a0f3f4dc84458ad26d8e2ac9ba9e9b69895b4c458b730ccc8cd5d2757c4c5b8b323c63976b752847b1c9a87f93aec23576b7568ad24e9124e9923d5e4d4a9aecc7131a9ad6565559dcfc6393b5dc0d372f)
(k 7 11 0x47936c734c23cb64dabc4d55a464d3608a9a6cd3838c779a2c4c54e116a723269a7cfa265861353cd16a7135459a69f6b80ff3b53893a073b4796c1fd4a2b4b34890324e63cb51e7b1274883eab4fe1f48953aec9a9fe2a47d2cc8f618a96ba2e5e15693a067f31c2ad1ed31520719aa3d5616b351413ec654e2b58e69a2e265d))))))
(br 104
(br 81
(k 7 11 0x3ec839f6233072728cc0c46da6f93ed4b3b1de122b7819f641d033ec4893eef52cc47c9f727262529221de833e87ca52a09753956c4c46dde3bc47d554891b3eadc8da723ea95f21373d44c8da72ef818ef2bc20d22b706f77a960f1d)
(br 151
(k 6 9 0x22c529222065b47881a447ca06a53dadc698a581acc22e0e22dfe08f6996c89a566b22df2af0b63d87fb5d16a7089a32af34dfe16eaf46c6bb4df215ad32de069b)
(k 7 11 0x13b57c1c35e0614aa2a3af93fe7228a52be64a35c4f93557bee373d05795653bfd8213e4dbfd6e264a71169f037a54997dabe0f21056b4d362953910ec15583be06c11fe3fdae8b1af1b53857e367f0fe4cb4d6e0ef4b672ad1530fb577f9f2c12724c9224dadc62c6c858ef54cd645c1d5f13)))
(br 98
(br 144
(k 6 9 0x3e47c9ff2f07fa16af4f9322ec92abd36b709b27dfed5152578ff116d72aaac91d468deaf4f83fcced32bc4beb32515f1328aaca553707)
(br 120
(k 6 10 0x18e579764d9162ee1ead04d98652d25f31b15e618af97893a94176824ae9eaf4a8c70ba38abc978c7a7a2e26f30ef4ed4a8985d06b3e9174f57887a2cbb2bd8707)
(br 152
(k 6 11 0x6997707052aec45acc9b9788b31e26f305998e4796ea526e5e35d7e2dcab24a9b12f5fa2e270317e6997683843aec69a6e5eff)
(br 160
(k 7 9 0x63c4c1ad5e5dc1c2bcf24c8af26e5e30c3f956d72b24fe4a184baaf4a8779fc8b31c2da16af89bcc4f89b0af2ea549979889a6c995b857936136af3eab43ce269928be4838af47e3646c8da2c93aec20d5aaf9e84f83e9025d57bcd2a2b4d51866bc6d7efb)
(k 7 10 0xfb4db549eab29cc1c525594a88b0e29cabe26f30af7d88d9aa79bee4e2b2f36b897aedfe07d93be5073ec5f8f9979071564fbeeb2d715641d2f5d9f6ff38d8451473948fb3fc89bce9232454d5f139c92541c354f3a4beeb21337f9f74914f94ab30705791713a4bcc2be2739b88818d57dafd2f1492fdf7590bb97bfec291)))))
(br 86
(br 120
(k 6 8 0x27b1d1171349c89a4f0f11d44eaa44e9285c6c93a7a49e1e28e165054f29e71136c918e53d5f0b89bcc54d0e519492164bda7315293b5783794e42d174928285bbe2707)
(br 152
(k 7 10 0x14ebb24e4d8c722e270f09f51c2c898bf8584be831309e97f578d8a52a69b97a9e6b0311b93927237359e885a949aa6d464957efb13f5d9534fd4644d3f227534592f938a9a76a344d2f698459f6a385845cbe6aff)
(br 96
(k 7 10 0x1f228df7591471d14951a7a34e760faf908f51bee4ea510ba490742dde27a4bcdf277c81466facc9df6af1163e4fb5d88b3e4fb5790353b5c47c8f778c214aaf0ba52a8cfa34d0b4581ec5b3ebbd4f1327244c5dcbca792d9ca8ec228ca714689a2e92ff)
(br 160
(k 7 12 0x28c20e833c91622e5e24afb3bd46a51f23be0e859257dabc448f23ec7dcdd0b45b5c93a362bde64951b818af22d039b88b85c4c4d8af44e1635c44e16af1134595e51a6de627aa51363ec4c8989b22e7ad781845b5c85a4eaf7d984898fb17ed7207135488d86f92be4496b2fb9391348c51a26a585881afd135b81bd471d176526372715646cb685c4dde91)
(k 7 12 0x1de1f5f249df6af25a8f8f93ec4c235f2819597db5c354f246a5aff0b79489fd75f23beb24a44951b294ffaf9135b8ff44ddef9aa90b24a49c46c4e36f924e22c6f5188d4b626f313244cd52170745bfe92226ef2270324efb1169c855ccc45d3cfb94bfec291)))))
(br 74
(br 146
(k 7 12 0x1591f3272522beb2ef227191e644d2735df36124e4d831c9cd37c8459a687c4c47b5e0624e89d550f7785daccaf15e7f46419d227ca7e9b42c236a32be26ef79d043cd5e27ef313b79abe4e85851be50769c8414ad36b8a0871acc9df635cb5166c914a6bb4df249c878af95c4ddec1)
(br 140
(k 7 10 0xa0c9df71b252246820baaf9d8a728caf8989d8bb28c859fbedff07071578af9d8fb938a311e8b2be26f318630d66276a544cff518c30fb133fd4e29c9a9672cc408de919f682f321e30ca71f576ff2768d94179bed5ec1)
(br 164
(k 7 11 0x5dc9c579465dbfc30493a3d1f7c8389222bd83277dc6cac830a647f9c5361feaf8582969e99bfda70725a9591f46e76304fb44e6a16660d64d726a91a8a1c4d7256b318238beeb2af23e0dec17da26910fea59389129616f3)
(k 6 9 0xbb50449e1ef120678c6c9a9de0b357c9e42788713bc5194a1749929e7157c9df2f32823c5416994177c1c69a6a40d2734c2be26efa0853b5c4bd5948e4e77abcb08fe2edde10ebb69a95f2c1))))
(br 68
(br 152
(k 7 12 0x26c89c6cbb42c538a929cd726e4243cc72ae8b89bcc8992541d2f2362465e46cc1a0bbeb227ca710e89a5e9b648ef1a7131762eddf2f528a73066a44cbf1764dcbd6f031aa57e3609b9fbce4226b1b5fbec908a7608d32fdaa34e0e09969a6c69a2c4d9327793f53aee5eff)
(k 7 9 0x15925e1a6f93ed5f3b057a457e176f9978af90c9c81949485e6484917c927236b734cef1370321e3bd5e638af93bce83130a77f92554c9294f550ff539f64235cff1f67fa457e22c79abc3ce823cd3635c4b539f45791611703a0a9454d418198e54d16505271fe22e0f5357a462719))
(br 62
(br 140
(k 7 11 0x1073cc295237da16af0a34d96e07960d052f52cc420e4864a24582fb57881d04813c4c152cec528af29452a8df727282484c19d91b41cc17d857c85e6d713628e1641de214653cec4796e5288b5390f4d93951d060631c4793d505164dabca379c4c9c8bb5b869d4c51cfc2ed4f21838a31ae28d76a76093f28c5da1e9fa9daaff)
(br 146
(k 7 11 0x14142c4be62d310b98a6c57d6e69c4c4f9a62829f5b8a0a1d36d708b4394693851c9e16fb0a39396e4854185bcc89889ca45dd658249c8da162af391a657c3cf315e914dc4e822ec518f397a269b2a70b98bbc528a32964e44caf5042be56c177889ce52b2429f35da626c48c9c34eaa798a326d23131224db5d6ef9)
(k 7 11 0x13e8797707226f32364d94afb1465d853a8e7eff1138188b20e27daa9b7fb4c7d9ff27041a94ff5191b5f8d389c2c26e0e9c9aa60853c4cba29ca310e8991b41d469b378bf28c0cf0b51a6c2727b42d47135b8699e68da5e851065da64c15284fd4641c89b54b58cf2f69a6c8394627ea797aedfeef)))
(k 7 11 0x1165fa44af1e6d71035190f26e2644d45578f36b88d176a3045cfe633d7fa9ca4953525452691b41cf39ebec518aca049593e5d9e690a655e4e4a311e8fc4c778d33beb23cd6e3ed0364cc536584217034fcc942cc440869a4f4f4ed0b596b8ef2763bd27aca8c578af598a34dcbc2aca347937131f6649036bafd2325))))))))
(br 86
(br 100
(br 107
(k 7 10 0x444f33c47d8acc6e6a9f0a35a8f3538f34591b4ac2fe633f7daa428e0e22ca379acc4cd3f4588b5190f14669c1de209f2fe7e8b13e4a952a37dc5c445255f853cf5134b85329c99a4e92bed4644c7da2e79cfc54a6a45d8a4f5e73345be483a2226d3506722d1b98aa54622c22e6f112aaabc6c4990b4592b255f93b06f2fe775514e5a8ff57d174916e54d062703)
(br 77
(k 6 10 0x7da7e69aa425e6f458404df3f519076992f4761eb31165191d425138dbe44c44e67ea7dd5463fd0f53e2622c5190ea92029597c0c7d8fb8d9094a812b597dc7d463e5019790929e87a5e8b26626c7)
(k 7 11 0x1413e444eaa28e63031f222ca78186f2643ce028b639037f9033e498b1c59892d658f2713e22d1b2fcb327e7a13ed53ce033584a1c4b8fb4c5162628b081a369f9893d7d9fe6a0819e72f21d8a8b09523c3c6769f85a8d661167da1c3d9464c51345a344aa5e5987b0de47c6cfb51c9c23c78a7d463ce270b63822ca7978a789c0da6a5)))
(br 82
(br 99
(br 137
(k 6 9 0xd326c992133b18af30d65181d5a24c9fd36404f945cdc4ede70b1de858849a3353150b358d12653625ef126b012363be5ef925ea7bcd1687)
(k 7 11 0x24a8d9e7491de4c5f680cd4929de4052523749939259dbe47983ee5b098883dc7d0b3c5012364ee4afb08f3ecb3938fb859def3aca54a09019a8d342d359891f53e3a255494967640d1f42c3ee733b3cece1bc77a033524a809def906f8b86f79a56b2a31e6505318181ac7b16cbb93c9426e77377c8872dcef10e4ca6c5dc9e032f))
(br 89
(k 7 11 0x85818e92072f42d1621d0b5789b1418bc2d46d101e2f39f941879bc874588f0f2f31a2378f13ca1d5ec50de244a9c050e05f3ca1c87a5e6f4d8f12bc489073ca1d8a10179a5e6f77aec689de116428b73ccf44d54268a22e91419dcbe0622ee941de2d3)
(br 93
(k 7 11 0x4452f091504dea324a8b8a18091728450c067a1367914e4dcbc4c5012866ae90404f32f46d3687819110f63f9372f779b46ba6a74949292c51370327a97be460a033543a2c3f91f77a060967f8b8831ec572064c97c8091f8b9fec63cc7dcac849e67dcb44c9d27dc043ccff172d91b13c8b40c93c5d0e95)
(br 91
(k 5 7 0x57bbc69939525416ac0c7c9d29f1567fa020fe579ae5e2bc7f1a70b898f10fe57c45d2d1)
(br 98
(k 7 11 0xd122c4b88745a7c25cda0ba899d27f68887a1c4d4f2e92071345aac8884be3a9a92f88c0d167784c8e9559fc8b20e976893ed310e7488710e8b7787da3645a1c3ed2644c439e516f37c8359133a5073b2167d8b627cd645a1da2af)
(k 7 12 0x89aac438f6a320645e922acaf7c88b9e47c9943f8a13a55657a366a28c51c0e160ca87226ab0ea7990eaf779370e955c0c9794674c5da68b1173f9413bd4e49c80a1642de72b3bd5e207414eca0c5da6951fe969423ec6b24c7c9f6a3146ab938af28e1621c44c8745abc43a8c8986951aadde22c9728c3faada6d1))))))
(br 106
(k 7 12 0x17f091136293d424ff1fe875d913424ff143355f8c52ec4da2674adc2dd22bf36c0c5192374a0626b3d7f8af6296e20643c24ff5fa7c44d3628280a6dfe207132bd6e0f6ff157130938987d4388745abd8a1428722640d0136961524b29107d45bfc22e16af5fbbc5f90e12f3c90174b4c43aeca34d8f3216ef27695a469ac055eb31763ed362de2625e899d2f35785bc4c29d76a30fb22d035da1dfea9)
(br 70
(br 124
(br 96
(k 7 12 0x43aec81976bf11b8496aaf06f6b87d9c55e951133e9f6c713d1ff375f9092aaa4bfcaac4d224dc9aa4713292ff4392f113a7a92267134bd239e8639bdbd550ffafa6a51578798f34bcb643cf499a57492aaaba5f3715e5f93397d3dae8b)
(k 7 11 0x1112dc4b92f45b5c3e96a7d8979c516af222808aac7d495194f11baca931f4050e35cb0c7ca794301978a13c5011364bc8ec8d5ef309947d337f88b0f234a9dae47c6b90e57cce13119eaec458a32ecaf0fa8ea2d4226e8b488af808af08b4395ea127622e92918d8a7aab370d7475098195757cf622bf236524f34454627e9ba76a126e910aaa2e6f115f9379788d9f49914248c249b93597a2e26c7))
(br 154
(k 7 12 0x12f3fd0115e35caf45845a1c22d3657ba53ec525e11f3cbbc954d8a9222956b888a029557846d2f45cc42a43fd0fa7a2e7b111524bd170143aec3f8a95d888bfc40eae8dc25162228b3ec8baae4c5d288c0dae08b809f6a93bd5ebf0af37853d5ef3459318489b2bdf6c715e13d84b5c84abd2a0e957c258e4cd4f3fc3594274c24798bf17ca4a6ea7a1e06d723a84abd16c1)
(br 136
(k 7 10 0x2bcbb2fc9f0ff2be7aef0bf27e2e2ec4266ebf818bb1099b8ff2be7abf7787d917376396435c7f9aea3206875d8af638ff21622e6ed71fe7da16af5faa45787788fbbdfe3bd5e45daf3d5d88b1deaf206d7207095f89bc258e95)
(k 7 12 0x1073cd036b903899fe8b15e4d8de45b1c6b8bf3fe06236bf778e96396440dae1d2c778840d3f84b5c5aa127dabd8295146438fb638fb5f96735de207b5fa448717e7d5090724c5fadc5fbfe62a90bb2fd224f45f8df4f56479d25ae4fd1b4be063148dafd3e292bb091a4b14109a4a4636bf7792f226f33a4819d279d258f1d))))
(br 76
(br 142
(k 7 11 0x25ebb2fc62976424ff4457e8b27c1e4a13c5d25facc74b1c89a5e40d6e3bc77abc77a069b20677a032f136e95d82debaaa901a4ba58e1fe80cbc5bc6d7e6d2aa8983f916af25e9b3167a5553d2ab1b4457ef90794d91146d5e2dcb331c5b98eaf0f29b978c709b6991b5bcf62642c2be9288c1dd2d1)
(br 136
(k 7 10 0x12f12f81b4474b1c3e4ef5d97e63c9c3e4953bd763a58e1f32713d7ca1d7f090a927cd36290347c3ca0623e7977cbd762ec97a668b5fbfc25e91cf52b3bd7624ef924e8dbbd7e3a491a4eb36882da552f116bf3a58eaf)
(br 124
(k 5 7 0x5ba7a4953d97c9c2de7a2dd7f0912746d7e13645c8d8e4f5375bc4c1fcaf22c3be3e80aee5eff)
(k 7 11 0xc72fd3d1662cde75d25e3be260ef57cf57644d8e42cef206b75f9b45d916174ff3142eb1d0e136c7898ff46d7ea9077abd7e48cff5d8af24e57974425667dc8d8e9505d9e880abd273fe5e136d30d385adc80b1e26d11d25d8e96385ba44af3fd095f8ff2467f98a48d8e8718a504f163c4cbf548710c774bc52a2ccaf2272312774adc4bda65bbfda329))))
(br 124
(br 91
(k 6 8 0x12944d3d252898d19ec74479365f897898af13e799e91b09b57a3713b29447f92f5786b1edae44c2ed232f46cc64ad1b2fc495232f949e65d)
(k 7 10 0x4bceaaf24eb313f40dae44d2b46d5e236565f6af93b04282f321c2246d9a944a0a5222697d05e65d57b143048b2567dabd8a28caf77857cacfb9384895e9a944579d4a0a6e9aa1e36bf0a3598a363899a76af2366b9fe876285192b1fe6bcdd171146d7e9f08b6b8a32ecd122caa3149b8e8bb1debf488c11aebf3a835e6a779febb22268b144d50e7fb04d2ab))
(br 58
(br 136
(k 6 8 0x1352ccef15ec710963a54136d15bcbc9b97626d8e136d15bba440dfe3fc99beca7c0dae2cc8dbbd5ebf)
(k 7 10 0x1393a4f31de688ef34672ff0af1d2b3689352cc951666b9a657b45823fc4594681b5c7f9f677abd7e9310918f313c457a12a13685a8fb132fd523fc46d261ad362ac9b42d4313136e968adc3a66a7f863ba48dafd3e0b3979d2d10a36b95e3a56615f2f3a5a2c110397a36bf498a127cef2cc74b1c81a0e57e362069b9790774b456f1d))
(br 136
(k 7 10 0xa9123a2a82206d712643abe9ed11e68193d28dde57c5794631a4c7494657cf29f0f274946ab68c742bd8a0955d9833d166e95593d3a53f350b334495608959de505a2af628599df271df1b10b46e83035f82bd0e35de2c5095bcd5ec715222e8b6b83ca2d0ebf4f8ef30493afc2ee12871378191f779a2ff0955d98a68b5d565d)
(k 6 8 0x62bbc40d3560acc59aaca0903988c774adc74a7c24e06216a3839314a4988aac0e52939789faddd2d1)))))))))
(br 106
(br 142
(br 98
(k 6 7 0x45c5593e2bd66f33fc8995914a50d3e7a13d52a2c89a7a5fa6693030975b966558f31165fa4441cf345a855eef)
(k 7 11 0x1fe17e1264fb4cfab577cc47f851adcbf7784fbfc2ad6e4dc0e7a3bc69c1c45bfc22ebf4885bcf54a146b54dc0e92a117e2949b16ad34584bd36bb2fc97a7e1f676b7818a3484c9136bb2065187d28642b72fd3e1ac7d26d070c655adcbf779272fc5ba949b93d28e7e97a6c5092f4ac698d56aaf59c042653e5f9075b8af20e91a6ca11e65ba9566e9))
(br 158
(br 127
(k 6 8 0xa51f6324bb53aa44f84dad5df012024f9760d34faed323bd6a7d1364f89da7d6e2069f5f992a11de5483ecec3e9f6870715da653ec5)
(k 7 12 0x3bd4ec131480afc2de0629dde7d20e7d8264b583ace022d5de40e269b1924066a6998a18abb4084daecb73153e3ed52284c11019d9522853eb7202bb09f9db16061560fa8753b044fa02b7156c5778fb176f33bc9f93f9ac0440576406060fa9f69cec10ebb7d8bb2de032759a949d9de4d42dd429f11e3ebbc247272573b3eace0227c3e98aef0c59d8bb93acde6af))
(br 150
(k 6 11 0x2d4304b3528fb54c641f6bb5298211152acc30626ef928b31fe8b8f3598f377a8c2dddf131de4fafe628909b9888bc1cfb54ba477844d4aab098aec8b52acc3be26af79854967277d89f3bdfec5)
(br 70
(br 174
(k 7 10 0x9f3bc2dcbf4f8b72fdde7d1de7d913818bf43cf33ee62a10874251222cb72fd42116c1242bb2dc77a063fd3545a22bf329131825d96f213ec041f602213035b9095fba4458ff4f848c4e06122bf2dc52aac45abddec5)
(br 182
(k 7 13 0x18aaf202b515ebf20618aef17f2b859fe8b821caf5fc04e91135595ec518a156876095e3257ea19aa2c3ed03406767f8c9284c53a47fafe6a9f12f26a97afe022dc57afdd2207494c58a6d20289919405fe404e984889cd46326af314e5aced17a4a041765acc512509d2a9)
(k 6 10 0x4ed133a45d9830152889c04e984cd49085f96497a4217e4d9aa2c9aa429f8091962d143254e5f87fd4e422fcd33147fc843a56a5d97e62cd53e224913fd5243d01156c114655adc55b1480afddf31)))
(k 7 11 0x16a64cc42bc7f122ef5fc04549032dd4a2bca55aba42a6621e7315054a2067faec81adc77abd22c52724fc69977539893b2027da067f90b40e27394085da643ce42b51f68195e5db045f9762dd3e2ecf3598bf2c69fadc79b05df310bf2ec89ade06e91fe8b89f9d8a9b4d272d5761fe59b4c57bbd822429f2cd6f0115e7f8b37d913818af79b16ba7d)))))
(br 98
(br 142
(br 116
(k 5 9 0x1211671709159844d555e52b4422d562ec95abd3e2bd8e22e6397657d6c4c95e7113252d2566f3)
(br 121
(k 6 8 0x5dcfd1b1162930f598af77857b05f27918e4c56677824d5ec17ccbc46c8b578c32bdf229429e8b2eabd8f13)
(k 7 12 0x2420af50b0626f92270316e1a3131225dbbd320bb77a4268a65fe4a4116d711aaf5094ac10d14d8ef5da65f32f15e4c89f45c2fe929915f5bb46062bd372fc6198257da24cc4df31b2667f933818f91a27ca665e10a30d1aab266958ff9b9de9990845a7c3e586ab10348986995fc441c45a96f13818590af8986345c999ea05de40cd322caf1865b95f13689375644fd335522e1ec8b26cbb4cd3e4307)))
(br 70
(br 136
(k 7 10 0x3ecc309f988c33eeab370c75b845cc556578af243331f65792f2fd162bd8735b687d9e72b1565dc5cc712a5fbbe5b4f17e4a87cafc1c55f210799c55e95b6d1447dfe4ccc32656e1f61a666ff116d71e64a8f345b0d563bc5dc6c8bb4cc11562567f27cef79a2d4a3ec839fe7dc8479cac918f399899bcdf6f93bd5f3d)
(br 124
(k 6 9 0x176990fb578a5116af418871a4af22ea55d8af22ea56bb04528c157a271b15e97860b5cbb1612e8b09f4e2254fb22c9d9f582af9e8c708b60abe26f3)
(k 7 10 0x9f2dc4092b0712b859f64c606c108b7da064893ee90c15f8c325c9b5a86d3bc4cb1d6e20687ba48b9def35585b582f30fb748bb83c84798e91d2f37db1c304f345bbd5f290585aeb5819f61065d8a56bc0cff6081a5f6af1f681a94818486c6af7da7dd22ec619ae89aac3a49ed84f1304d2af045cc5612e89522cc7608af74a95e735206263038d91724298c0e0e0a55dc5de6c9)))
(br 150
(br 82
(k 7 12 0xd121c1867f0fa8b2ecc7ac92f44cf19abcc4f5e629eef43c448390f31d61799179c877d0479d664a10268cf477a2e2bcfa68a1c7f94f79a56228f1de205e6a08d188adc2dc79abcab2ec8b778fb68889bcd8e31c31c41abdde8745c4455e63bcd2ac1)
(k 7 11 0xfb0c379d6461a4e7d9f4598fb3055e3a5865ba4461a267f857986f3accd44d49b9787db4535748e94895311e79c5c9387b3ce9e7fbbd35548af30c5d95e832ad2a1de79a447d94f4ad3579b0cff40c44599527f84aacc368e24a8c389aa5e6c9))
(br 158
(br 46
(br 82
(k 6 10 0x176ef17683855b44ef88bfc3a55e3a4c15d8f645e0e2ecaf27e36fb06f508e9116c19aa23030bb608c18b90e18250aed32f909f2cc95aca6a2bcc17ca22f3)
(k 7 10 0xe915e61bcc1deff5da1e11659b0de6990995d90f558ab25687976a9618ab1e22ad1ea96b877a1cab1e24ade69557c44186a92be2260831a856e20c9f22261aed322ec7889f22c97db542af79be441c34d53117f89f28422d1ea96b822d66951163cd66991164a932a917645a8586c9))
(k 7 10 0xe93cc35cff4c50e1feab2bd2b1111e5b9e634be410647aa488a54d2284a998b248396e4c5e63e6725064a46c7990e7b1fe257556b9e622d928f88931445d2a51e64f8ef5d89522e4f8f143aa43cd862ec9f7fa662218669c44b31e6af09b4caddf24c4c11de2ed3260d0420cbb4ca2e3ed173bd0e3bde7110874796e34d322bc8b90ed7608c179be54a7d))
(br 62
(k 7 11 0x12c1d33f61bec7496e15efb79d747d9033fcf3ae9273eefa25eff226f3a0a642be9e2bc9f2a4951398b9036ba0445d867fa66fa15e6528af12ec444f8b76b92f05d57c4de64fc5ace41af259f89f3044fa666e35e5e44e737d15e46d116193e6b9134bd3b4fde62a4b59c976daf91e24a90221cb7264f32766b8fb79b05f2254a2ba46bcbe2235cbb4942ed0fa09f32f0c181ba449d3f989137cbcebaa5)
(k 4 6 0x4d4913e435c9179b244c45d495e63c5d2a5))))))
(br 90
(br 142
(br 104
(k 6 9 0x15b29494936b713d5b9491c5471b28223e9238c1c15e69a4c69a960e48469a07134f56e40cf951ce46988dc9d0b578519f53b2369798c5092e755b95624c8b44c81cf444d013ea8d4ac1)
(br 128
(k 6 9 0x408d745c5c3a8c6b713545966c124e206815b9de5993f40d36991768ba261372f818b31365bc0e77071272cd322cd2107d779664fa8c1fd425393659cbd7611a8b2cd82f3)
(k 7 12 0x8d9fe8396641c5d97f1b17eb7306064bca32fdde3fd0721627d6e29d1369c0c8da0e2de72ef3ecc444e062944da65de44c7ca06a30d73e4ef5f9033be271b2164d849932ef518ef89c1c77a2630546f3a48819f2b72062fdde7cc6c2de43073cc5191b5fa640fad37cb06aa0d38d9825b89b4cc0c5b89945da7071162949b4f89b29c7159bce7aa1)))
(br 70
(k 7 10 0x4d5de890f18d8c9839e6186f33c5322127cc6d0713d84986f3b083cd8643cf3578fb425af4960a54458d71f5094d52a1f24d0c1a2a545b982a50af7c9f65e4ec98c5e0e1c4f914a84b25e70113e54835cf360a5434cc16bc0e522fc69b5c4d8d75fa2c2fdae61aa426a02202d75fa7c84a566ae9)
(br 150
(k 7 12 0x3cc79c04d11a32912f1f6026884b8d32dd467d15e799869560be427ca91aeb326e0226ca3449010b36b986c14ab247c84796e51aa6623bca322651c951223c2ccef97a262ccbaf31f2b716664a8cc18086bcbc5bc4c0a92c93e59cee026ba8da2a5)
(br 158
(k 7 12 0x1f61aed184c6cc11822843fa5586f3136599424a90928461c04ba990d3819822ce0245c69c0cb35081a6812a6073b102549671718240bccfa304ef45c81a8446d256b9fed11a23bcd15bc06824043eda31b202c117614f3130606117b69b602e914230602f39aa940c13cd16d7294152d730ca58ba3c41d3e9b085264a5268d7294bab38088d92f1599fbcd1b30509938d7699752ac9)
(k 7 11 0x1aed14c4295f32514af314ae90d13a89b2a586204a910326d2113713206e93ab456e24b01186f32722769f519822a69798d295b8c379db5f222e74aa460a2e304a33a9e6f91ae344c1979e6928f327ca974d754a7d)))))
(br 158
(br 100
(k 7 10 0x1e6b30a723c9b4589b4f9521524dc3c8b05942932bb1574fd272ca8d67011e69293222ebb1355d9fc4ca6c35cff45a36a98886b9743ed763ca3443a2ed360a543cd1641c9907f45bcd762ec8b34d661a6731fc46a2d82a1)
(br 96
(br 74
(k 7 12 0x15e2bca30ded36b976f90bb7c8bb2be032b0bb468972eda7032567c9a64043ea3ebb77a64619ae4066a938bb778bb1f2d769c5c57a1e2be0234dae22e8fbe44bda646c0d76872564ae221765792cb190f277c87f0af50a3e30dae8d9a845abc8faeddef3)
(k 7 11 0x538a78bba434e067c9f4329421f48b86b8e8af7c93721e6aa146a320872ad4e21e875091f0308f50be5a68b0479660210e43cbba096421e32813e4faef0ef2ca0224c8b21dae0e6428ef408f51e0d640cfb51a04850fb518d24c90a4d10a4c975062147c975422827c9fc35c8381a02b728245c877cb4c5b91b57bbcfad1))
(br 93
(br 80
(k 6 11 0x41cb71a65ba645bbcc4fba4539e63ce2e20e853a4990bab7818f37c92b790e93cd3e1d2ab0fe37a660612a2ebcdf3631d249cd34c92726de6b3)
(k 7 12 0x54a3a40877a8cb72668216e6995303117264f3bcac659bbe227d20e7d8a7cee064d6c213553a7ca92ce620f30388ba4798a0c5d25519414c8469de21d527b1e68ba8c77a6622950875493b81a2e45cfa22c469311e67d7796e7926a873a54e27ea32761f48b9790343a147ca0677a65364442ebcca30f39387d77a652a2bc49d461373f49de649cef4c9bc8c8994d9272649fa4ef3779e56701))
(k 7 11 0xf926440da7111f6e91f627f0345c3791f2780a8c1259d9327d3a455a86062adf225711057c96028ecec3fda64fcaf80a647fa0228cf6404fe2bca341aada2b7087c442bdf6e95588f11b7d88f1fe02e98b80fe556895245a0c5487f15f2b2ce4f014c90144425c8b4688120288a54ff171114a9278088b2bd42f911657acde6c3))))
(br 142
(br 116
(k 5 8 0x23ca714646a2c3f84b8fe8d45b0c203355da7c939275d9a6b3051cfe162dcb3699e2d1)
(k 7 12 0x4584cb4d6663859aecc777cc442932608815b845d7685264c1132b7358b3166bb1dec72dcbb011de808579174f2eb44264f32258e1de81adc469f2c110b4c89322c6b79b1d4231e020ea55932b7305a3130f3638b331c63976ef3e83e93e0f337cfd2759aec8b932888b379b1cc18083ea6420d0107a7d4c8a0a253955adc8b897a4f014caccaa91e132b734d0b3eb05a2a3))
(br 150
(br 74
(k 7 13 0x2cc80a4a176872ae9f111e22ecacb1e4a8885d992f12c2a4c05112ebcc34d92292f32829dc9511638af22cb3040cd5e6649fc88a35868f101445924449f325011e280a22f363879c051113e3fc9576a315e31ca488768a56638fb8b9e7271e680a3e3ccd1405af353f8873cc46d0e79abc4b8febb7787dced011e641e2f49469093fc92be5a6c1)
(br 104
(k 6 9 0x35d1721c7ccec4056e60c4c4fa0221644d0b41aad3b5b92f217172723e64b3b5984e6768989a1de912ea0c808f96b9f582a3)
(k 7 13 0xc1166888bb25ec70b32a5865d91163975e624ac70ef3e64b2f0f363c4d1e3bcf918f135b89f32477aec9ca22c71097997664c642ccef5d9923eca4bcd8e4edf32551a243cd8e608a92ccc717688982ef51a268c8ef3cc88d7435d82f9929f447a7e1e64daedf277847c9d8e2b7270f35dced6630cb713579982c7898a93bc9f32477b0493a76b324e89889a9f2f79b1d4701)))
(br 70
(br 116
(k 5 8 0x103041cd51615f3b45c80cd52ac12564042029522552f39a8b6d24525e680cd62ec3)
(k 7 11 0x41c618872929563976f318e464f14c576a30f251adc808c9176a38d8c33260e404f95b93109564d244a9015d8a1639f3617997418663c4c539173596e61cbd42850c35498e15277aecfa045aed0e8bcbe03111174591e3e8f913557c4c57a1c3e65e1ae26c75089ac044ec35a3ef39ac6431d0e8b8794d4f979d252ac1))
(k 7 13 0x11144c799414452a4654243cf92831168cbc5d85d96f4f88ba49292a0cb313c552272a2aecc130c1372f9c8e94be8a4beaad1888609e72b0c180cbc80860cbc9dc4da33916e4ec35da68760c95f240cf9176ef1760ef98a32bba09f32f282176fb1a65bc0c60976ef98c4485a76608ef5162218313182d77cc944464a8c93f2ecc73051198bcc9d986277035d91740d822ec2ee074588ba6ba7d)))))))))))
(br 142
(br 124
(br 98
(br 123
(k 7 12 0x1310e231d422bcab608ab5bc4c9dc5c4d84ca6dfe2ce2f2f0c38b8bf2bc31916c389c6c23d5622c529fd860c35d2a285045aacca22ca530caf50ce626f3081a6c3ba94f226d6a29583251e62ad161e6b72bc5295eab998ab045aacbf23e97acc9ba7e7b6b09b1ed6626d8e45d3d320af4e94af30a2ab15b3196645a658613228d164b11)
(br 144
(k 6 8 0x26c81a26b71fe89b0426caf89c6c15f553a88b30d5653c4da3434cbb358bb5fd5533111a645869cdd134d89b30caf8d89f2d42fa649b3bd7707)
(br 95
(k 5 10 0x12f4951103e916ad116c11fe999788b25ea1a2695a662209322d5a2ed324eb5e4b031871b)
(br 137
(k 6 8 0x23d568b0a545b1c92a229cabc9887b2ae7a4acafa9eab88a5c17a9b2958e3bc4d91ec71fd6e55460d245a9433957c6c26da629453d5a9b6386346c274c65e9ec97a6d6e53d39266a7c455703)
(k 7 9 0x3cd393fc2ede67fc4447a72546862beab2ede62adff2727250d824ce221c60e5a64a0e307494f30307fa65762dcbb2be6613657b4499177178d8458f25b9256384cd2444c9576a50b5344be34e4a1a2ad2642dda3253ca6e072f)))))
(br 86
(br 95
(k 7 10 0xbb25ea1c0c48a131b236a18bb3c51b28703aa9d46b9035386312788aae133524e1f606a18af8dad47b8bb3c67e1226bd0c2dd2227c934d4b76bcfe062ecf18d85eabc4c893609e2d70abac84995665aea464f25)
(br 123
(k 6 8 0xfeab12795956b322ec909b4050a20693c054a49cb792af4296a246d494687d2941ed228889978c956e4bc4fa2d0914a9920678c9536c7)
(br 81
(k 7 10 0x49c9f15e4dad44d5161167f529561af0314a5ab451ac12ec929363c437bcdde4f888a0c4f8df370d188bbc99a371346b1c6b9369d9250fe37a962ec902be67473fcea14e9b272ff428af2069b3264a202689fc9b0de809a278bbd4abd)
(br 137
(k 6 9 0x11a5593d193114b95e1ac77a2d8e1ecab5bccc52a6a305563253625e9b6394709b97d456f0309b235162f4fe778672be7f5b8a13c55e56d474dd8f1b)
(br 151
(k 7 11 0xa509e8d99a360fe7b22c64a6e06a709b81acc8d863264bd24a5aa6e06b723640525939e2af081c94f645881acc404d68f22d4a5784ca0292c0d36c70a711a8b6b93557899a4f254889911aa70f346a2c4c8f353a4a1124b49e2e7f5289949480ad453932928b35a9e536bb)
(k 7 11 0x182789773f1096095e3cd43495772716e25c8520c8d22d7657ccc22c855e98226c1fe86a55dc0c222bb848d73c46496e9708b42a4a52aee6629452d0c5797725938116bb4696e29d7a4fa142ddae4dc9450cb659a960679))))))
(br 90
(br 104
(k 6 9 0x798d35996ea50b781a6c8d9276086b26d6eaf1e634caf6091b292a3abf035bc4c4a5174ecf32e8a73bc4d95e3ec4e7211ea5226af202899f5820899b8894e92759a944491e59abc5ea6e4aa3)
(br 128
(k 7 12 0x2069b3042adfea31922157a0a32069b42af56e2cc9b2fd3216ea124e5b9f5822842cd32a50b7429329b5dcbc51834d329b136bb908a2a9451521429214ca6e070712728cacaa2f74284dadd3208b57a849396e7d608f749d8629c509fca330c9b5dbcc579462dc4fd469b818bb2bc57a8cbf9385b93685137030af47847d6d4759c9def25)
(br 80
(k 6 9 0xb72273925e6197e44da69911646d0344edac114a61850cc6b730d0a30c4796ed328e7209f69a6c5bb0d333112f69913618ef4bc69c4c69a8cbf4c90329c359168dcdc90c4d8355)
(k 7 9 0xc30a3978bb40e0e17a9b226c38da1430e362acbd5b8c951ce42fcc3338a32fd76992362dc18449945a6a39c9f48d9034d8d33089b2dc8dbbc8bb4d4630cbf7885997e51c9c9488f5eadc29489b254e59b4d8217f1b40c6196ef7192a31467b97e89bc51325))))
(br 94
(br 146
(k 7 10 0x9b46ddea31e48da063ca2410a3ea8e3628e07310fe2cca369913236793256e24eb327453a14e2c11462864fd36a32fe0613a4797e56c7d51da64e1663e93b53d1f697bc0440eaa46d03898655192740cf2d1)
(br 104
(k 6 9 0xf32942cca7116af26e8a2ccb72bd4b2f2668d89b0feb781c4c4dd133ea7aaa8ca46d031329c99420c7d60a732d1de4e47d89bc54aa3)
(k 7 11 0xa34c88f2dca32654a1135bccd030b789c6c63a062dc898f2a78d84dcbda6554aabc5467d42cc422ca32ec51ccc5bc0d320e2f313a51b04ea40c28e075501aca3aaccc3ecb56e93b054a31cd31335b903839274cde62942ce0699d565e6b1fe4860e49de62aa7397a8c2cea22a29fa6c8d79bdd0b01)))
(br 104
(k 6 10 0x60aac50a6499a4ef3035b1caf14ed360823c9969c0c9dc9d665bcbc46cf363855a358226d1b3ccab5bc4c6091b1945bbc53223444e36b724eb379844e6e892349688f46b0556a3)
(br 128
(k 7 11 0x304b71e6bb18211f69928c1166bb79c9c5b9322dd83030af6084cacc5d1ac9b6385987942982284b32ebcc4da6693a65772f0b781c4c40e4a1925d983278b88f1828d3bcb799a8c5b8a1608c116e4da64ab888c1156b792899a4ec313f50b05e6f7)
(k 7 11 0x1869924ef30f744d8e3dd86f124e5b89945da6c11a60f37ba369b6187ba36f35bcc416ef76191726489bcd8e26477c5c419dea35d8bb1fcef2dc5d8c916ec7899ee2ecc951cc4818c9938b799c4481a362ee5e2bac77b8b789bc64a890c72ed321dea4aee2e3cd1b2ddee15646de6b726ec132626272ab16e50d76991763b91634e2e4dd56c124e272f74cc95c9d8249d095dbce7aa1)))))))
(br 116
(br 94
(br 131
(k 7 10 0x2aacd4dc8455616184cd4d896a829b5196b0de184cd4dd6d0b45cfc4fd4e13f539fcaf4d89fa14296b73945c3c1c5362340f49f90a6d4e22d862734118ad157c6c26471205361e5192644d96e62d3cc318a464b34dd067e264a7132b7085085aad0ca250cca9b31642bb)
(br 127
(k 7 11 0xb727445a9c5d9169f2169b24e346724e5213445550a5dc067e8913e538a7458adbdd3627ca75dc8c2ee7e0b5a1516a728642916ab2d6bb87853aec8b28e673127e0b7ada873f9c927a489b2acbb22d3398861c9e021564d91945c3c57c9da2a516e2955e5d846b4487a668f5588b23d462867f22c51aed4ec1)
(br 128
(k 7 11 0x26c46a14578a7c8c45c2d3622cbb2bc8b9fd4af107ba7eaecd51a5949fa47357891318e26d772342eab210733c4ea48c89a468b136c39acb42248f1c66a48c5394657cd51a2bcf12567314a44aed6f3309f966af4c8b335c37abd3a305462dc4ad6e730aabb11ea303ea3e56af2d20deb72eca3a0a2e619fd4b27)
(br 123
(k 6 9 0xcd57496574c341027d74cda09e2a548c1dd4e5187d4791ac1147296322cc4094aab6293f27e9194b411652967ef1485370f)
(br 133
(k 6 9 0x9b27c49d6660a8c45abc43d6649d3f57a043064eb70ab8787d6092768a94116ab2de7e918b95988b08b32a055e43c7f21e55a2c45e4ea31e611ed19aabd4af1)
(k 7 11 0x26259a7e9b08b2ec9fa6ed66f04498aaf1769b9f9820bb2beb697a869b59a044f94e2ec5db15372318a4d893a669222cab2ec50d76b39898228693d5450d3a45c65a2a509b4c93a26cea26c26e7ea72ac4dacd0a2acaf28ea1a7f1949c3b85b47c29e87659fa6d4af1))))))
(br 82
(br 104
(k 7 10 0x4fc4e5170f186628c3316723159b1b08b6186b11e8b5793343c5bc9cea18657c9d3213d578c52352f3313928a870f55bfc6692e22c5bc266630e361670915518228e7f595b9670b9389c88b2727f62aac49d3a4e516b387bcc1fe7e02f9dd173f49d66264ab5788593693ace1ef1)
(k 7 11 0x5d9d480cec62901247095dbcc7ba372b12e558d342d4635c8d42d3e29c23deeab2324690f23ca3859a68b6082061e11e817baad8a1562da5c1fd56f746c3f93f4698a8b61c5c42e7e2ecd31075dcfe121e70b17709163479461bd7657c064e15ec34fd2b45dee0ef5d0c579aec42ae422c2448162aede7492b685c5e1eb3))
(br 106
(k 7 9 0x2ecbf3145f853946b92fd03171235ca1e2e4b7222c57b82ee472116ef78094356c75265fe1725d96e2e58b2183a7c4844992eb9878af1174b89957c9e022e50f1761bc994d8a12749957c860e26d0b34d2707980ab49d0af4fd364f8859b52e42ae612b3)
(br 98
(k 7 11 0x8157c9d6646d336391b49da31119a22cbb63866aada222c4d9769f2aca1a7e2ee924fd369959c3c55857aad16136ad2bc66a642653688add8e2e4af2ad114f84da64ab2431159bdc2ecea5585b977214c89984ba664eb709fb36663049787aac2669faad1224cab60abda2ff0d346e2e22c61acc2ecb93aa2e9f17699908b309f9dabda307)
(br 102
(k 7 11 0x3fc57c2c859862fcab40c5c858f72ed0a3dc4daec8bae4ea0b99f8b98dc2c234755cc243a956ff15af79aa7c8d825dff3f5584ca24265ff3f41d5ed10d1265365d81d51156cd4555254cc9c449095ca35e64948d46456cd5eec7)
(k 7 11 0xbf05bbdd7e9f13528a4066b0945cd24249b3a92734c849498790193aed32b30b9202849e29b3a87ba02849a480949849d56e574a4a22f31595750a26e6af722260a6b0946879a135522225e122cd2780d1532c71322358e41cff5b8971ff271e293a668a1828d9a84ddae46c84cfd375518f454e52720e849fe973c4ead1))))))
(br 128
(br 106
(br 129
(k 7 11 0x7783b93ea31372f5d82caad6ea51762e52f3c8ab0bd3e942b77b89dadcbb2e456af54612faa88b50a457f3f0bb2ac5a8fab72f8de17ab72aca347850ae45ba457ec1050cf29b059204ba204f33b5b92106b4dcbd770713f5197e1de5bcbc8593227c8f9da8d4a3bc7796e9f5c8494f2909473b1473f0bd92cbd36b3)
(br 147
(k 6 9 0x51afcbb035ae55e14a5aae5562aca15fbbc5595e1568f7b88f5f8b91f4c151af4578f28b89924c8f928ef286af908f342c8f07d85abcef518bd978479262d5234cabd7eb3)
(br 123
(k 5 6 0x2fc648735fa2c9a9362d5a62772b5ba7c698895b8b3c8ce64fc4dad50abd)
(k 7 12 0x27eb345c4fe2ebf11659a0e0f6a322c4d885936b351a143e95e4d8ab3cd175ca5e7e2e45a973350995789f5cd0cb727e7f9434fe0e4fc8b2ce5e9b5d9311fe732ec42d2e5dc1da7211a65c97e2fd7644ca34bcbf14269c85162bc732145ba5cbb22ea3048912b95d8e6bf0af508b75cc853e176579acbf08f60a8d7a34caf0f6a317e51923579cc5f87b51a142e4f679a5ddf33))))
(br 94
(br 123
(k 7 11 0x81a56b726eb27d063da582216b68f0a730e6a429272069b5aacc919272d33f0a326e8e9da7f5d3e88cb0495a665454f8195b0b72ae576993a951e0852f9373f11e2fcaf23e572704597c9b9fc0d672510a27c2dd4aad2e49b3593d53d4116f3f3e8132f1a894f93a951e15f2b10b2f1373f49d66f3)
(br 81
(k 7 13 0x24b034bc4289126e0693a5e40e4a42d2779cfc344611f4854b55a40d3f26481a4e2ee5aad97877ccc4c95b277989f95e4ec9c4ec0e4aa52069393f49e4a25b3f11e4ecde5ac9de64b53f2764dc0c45ce65ac9e5eb31039287d2068f15e47d3c479ccea1a2309772d0fa45d1f2711f0352838abc1be0623e4e7d5ab04a789b5a8b55d8b5216852ee424ec4dc860707)
(br 95
(k 5 7 0xa714e45ab463a664fde28187b93a64778b39394f0b7489af3f0b748ace0725)
(k 7 13 0x10334c22c9b97b1c1af3f09b9fd0c4dc1e061665ba742754a8f0a55b95639976f30b34c8b34e91f43938d723c5b93e5597657d0c45976f399a26264852d4c118226e7e31cbb4fbcc50e0615e214b54dd0d770790848d16428af78cfc6396e57ccc5bc9d03044a14c15285796e81a665564e8924eb34c8f12352d56883c84264b75acfd034daee5e6b))))
(br 82
(br 123
(k 6 8 0x2cd2b40c40c5c608ad3062f3504da6423eb623cff1763c945998e608c73a9561d44da64ab81c445994527e4ad3fa89fc95add8ef3)
(br 81
(k 7 10 0x214bb9fa4eb3093acd926086f1fcb327d771724e1f4559e677b1966ef0fe12f3793b4facd9216c7727c9386f9facd76165830324e85911b889b15e7793649d66814c81bc8fadc6427e870b8b9374bd3f16e77ccca7a172779b1c44d56799173ce664cce64fd334b88ba5ac71e677ccde24ed2f25e9dd1477ccc55a773f818a086f97cec79c2c778fe1fcef3baae4ed1)
(br 137
(k 5 7 0x1e25792ed125a99b1c1fd7222c9b649826395f4bd6f03)
(br 151
(k 7 10 0x1e33f0ef45ccd271163b8fe4cc64cfd277784cc9d66bb0b7264ad7887b9981fde68b932bb93b1c4c982265662cc9b638c14ec56c5c995d96f03063bc48baee7e1de45c9959aee4e2bcc71de8b8f345e6abb99856982c715a6087f4caee066b11726ac399a4e4ec77acc68ade061350ff5178a4f5b638516062ce4f491165388b1fcc18b83fb1c96bbcb379cd5765d)
(k 7 9 0x2ce0e8baec176f38b879aeddf331de494f359c9c50c2ce77075d8b760c0c8ba7e1e6c31a277abc3456e971debb9988f3bc7792b68d0c4ada2779663bcb35dbce4e0ad9faccb92222b6864ee0ebb306066b)))))
(br 90
(br 121
(k 6 9 0x27c578af15e9959b044b907458f749d66c30fe485160fb17083a6e7f214f893a5d3f16e27a7d2e503077789959aec6b92e102975185ba5c182d746a8e662ac6b98259a8e4ed1)
(br 131
(k 6 9 0x3bcd125c4eddebb27e2edde8b85dcfd174ed470913242e7e698619361664ddbe46995dc84468fe5b9a634d1611ab935d7616e994d851cfc68d167703)
(br 146
(k 6 10 0x578995dcbcbf78cfc77ccc778a36889923d2f1264cafca359c9c50c4d91669d3d33988bf324996084dcbcbf1ae4da8e7f0313e26e064d55d5989b4c8c32cd02f7)
(k 7 10 0x1332ed2727e60c0c9fa6693a066b2069f89b49cbb91826566af60c84819de4f9274fda2598d160a8c4088b34459b2481b04a228c6898293166c32dcea3bcd12044fcc168902b7166c99d88d2cc2ed72ad10345b062e1871740cef24eb30b3908b781a6d332f))))
(k 7 13 0xb331c79bdcbf28e49e8aa18b31eec779898966bf0d34f8b726d8e26d66f792d7493a0610310346aee5e8b27cc70eab3a2d244c87b97ec94284caecb34bc99a06126b393afc2fcc18198e49d5159bde4a6d1035f9822fd662fc5fbbc8b2cd56091a6deec7206bf4f8bf22c9f46897c0d933516624e81ace4a48cc127e81a4eb33592716e91bc42cd3703978c7266af0c141e8a7d8989f23546d1)))))
(br 120
(br 136
(k 6 10 0x464b910397903898aeb1dee177030995dbbcfa116c72ec5d9d4ab08f2258ef38c8752ac63bcd72a51660f73cc50e4659a66bb256381b6261b64aa527a50e4ab38193d1465fd5493a8aaec95dead)
(br 129
(br 146
(k 7 11 0x53c4c96f3f09d519eeb313e2fd2626cd75b8bb2fcc717eb31662edae4dadc4c56e59b4532166d726d92ad0714c8a72ec2cab59214650d5ac998b349da9e0d626cef34cfb690b664cc65e136b9324b7276c78985da24d11de369a2ad6689da9ec72cdeea5)
(br 141
(k 6 8 0x14317e2b59b5506b9ed6b3d0cd44d5a44d7244da2a5058dde9ad545e8a568d465e13653af4b517abf17e5c87153b367f31)
(k 7 9 0x14e42ae477a944fe62b50b34c57e2945ccc59a17a859eab459a625a9135293127459af48ca62a551885cc49dbdc9da8e2969e98c4c136855ecf55b390bd5692b1765c8d14dcf67e2645b946bd1325bad47796e176a73bd32a51724d8b9136a75289326ca7a187b8f29b5b88514ea569ab6632f)))
(br 133
(k 7 11 0x2d451b441ed8e5f88b9a2c751ab4052b453156b1e261313a94ad16683eaf4598c2c7ca7c5d4ad10d12871752c648ba3e778a791f53e2ea569cc547391175c9a21de5ed545559ad19b80ad3aa7c99668b95a8ad2657abf98c6c8991356898a8d135e851af489ad449d4f51a95a210ab918ead0ad27eb963cc41fd4a0ea9f13e1fd4aad63b459af3)
(br 135
(br 86
(k 6 9 0xf712f46a863364b1711a4bd36c722650c9ec6c1775d4c94b2566bbc3be264c54abd25e3be26264ab66826cb7133354ad1)
(k 7 11 0xa56397b3114ad12267b8d145c2addf1318ef7528b52bca52ac2edde388ab68a659b2513e2bda2132af7792119a27ca798c5c2ed9aef3456a1766197292c5c66bbc3bd9a4cb454a286a73445d93e4d83bcfa8553cc57b1b0bb8b9663dd1363913688bb2e489b456a2949a87d52c649a8ab14e9b4294ab90b529626264f2d15e8639768918ea117a63ae46189acc44d8e33f13aa555b459af3))
(k 5 8 0x69a964a79c5c4955a34d192dd250fe5ba32f352b1c7989cc654abd)))))
(br 132
(br 102
(br 104
(k 6 9 0x3bd2e750ab3f8eaa514915b3f07556a95df1b049a8d12144ab52c9452c44568a30ea9f2ad7212e3da7c12f430e2d79faad6a116c730d4af308d2954e276a55798707)
(k 7 12 0x99132a50a54cd25de31c8b93e52cf44c94aa4bbde645ca496b030b54c84cabc26642bbaabbe0ea1088879a967b354fa060ea4c94af31323cd4b496388908fa1a943cd4a23679a9692a177ab40939fbbe3625cc715a9f11a5255540bbde6889033bc9f839031433f91f4da7daab90a5509036ac642e58e41c38cfe0614ac740e2325))
(br 106
(k 6 9 0x2331724eb30ff27d722264b030b317250d3b3eb045c89d2ad831981afc8185cdae922769f9830392bdc4f96612e4da060f21)
(br 82
(br 123
(k 5 6 0x8b8c730632f313559844cd479a775d6393f4ee0725)
(k 7 11 0x15b41172810bb46dde81c4446d0781917176b379a8459a2e77883d3ca1a362848183aec55b06063fd0346c93bcda26b17681982177073cd253063213e77dd459c94798f392b1d1222ec91de444a4a45e6c714963b055a11b41cc3412048188dcf5df110b78198ec15c91b45c176164ba4eab0a28b87f23cef55c0c4feba4b859cdd2509f3d93bcda2a3))
(br 90
(k 7 13 0xab68c0c25da23455aef17e1aec13467e132bf099a4a25df1b18227d721165da844fae490a2e973047b9761773f50e1e1c4b993ace7a0b990d2459cf5de0ef93a8c93cf5a2f322e7784ca84c1819173bc5267703206d15180d34cd24e22ed4e77a841d53605da1a3450cba9f5dae4459038db4643070bb79840d2479cd566055cfd462cc8f7b8812657f036092740c224b3938ab81a8da325)
(k 7 12 0x6d111819de4fa5c2e4bb81c1c5d992b330446b44778f3688d1558c73453e1e6c718e68b051a64a8c10a36c6d252244452593acdde0db430efa1accc112224566325832581afc7990331c91899ad93f81ace4af7)))))
(br 121
(k 7 13 0x3bc5b88b468f74cb1c8da1e4ba264cd2751b443dd6695889a3c29ef744e6a8914f89ab4b9638a7a8c93a7abb7791b237132663be4ea368a942ed3e8d8ef31e2629457a7c9ba4eb37bb142622bd1b95b14b94f83fa944ccc4b909f266624954ac563863d3d5b14a2958aab1163f862a8a992958ead1561e4639d48d4fae5a2cd)
(br 129
(br 76
(k 7 11 0x1925d86492f5dc951226c3ab1da2a50daae895a4ea1afeaa53d331b64a22697d746d3353649492a2731638792cc8999ac768ab44e69e44e6620e654082ec9b83d56421664d9aca38c7a7a8b13335a2c5)
(br 85
(k 6 9 0x112a53341675f1834f92ab499b142fd5a3054a4c59a44ccd62a2c609351ee2e9b6624d48d6688f0db310f76099a592cd4aa718a668669465952866cc536d1)
(br 58
(k 6 9 0x16ea531444cf792ab4518ad275662cc5da947ba429f21860a5c60a8c8ca74b22eca7b15367d182668c152889b04a290ba79aebf3355a1664f97f4f62a2c5b89b1265bc4ccd5686396f133354ad1)
(k 7 12 0x166c507b24c9b1ee9f92ab42ccbf498bf4f8b328c9b27c599edaa2049f2cd8a34cb318a9b25e51aed4a7d1662cd4a44d3d11e3d8bf4993f2556a2c5691a2cc9b146c752b4419aa7a1853a346aadc9f9989f20e9d24a41d1668ab6be63))))
(k 7 11 0x4cc62aac56cbf18acd99cad211824f61e9392f1a65bc4d4a4cd2715e55c858a4d4c50752648f57a950766b4419b255693326725628a549d66166c590919494b914f45a4a0f64dc9532ad24a458b34cb158ef711668a1e8d8b9314ad3185f9f4b91765ca945197e45a4aad11b8997e41c9727e42c514a44d5ad13a8c518a52b455649c8da948d8ff90b1532ef))))))))
(br 146
(br 102
(br 136
(br 82
(k 7 11 0x10ef7266f313e7d8af49de72b08b5687dab4a9b150e3244d8fe574f6ad31532135a19fc1ef433fa549ab15e6c70ad0c71ee1e87265ee1fc4ae9e3de87690c795cb5e6d107f3165a1fcab2ee4e53cbb13af1878ad29cc30c579aadef170ad6395621d760f6c72ac4268622d5a74aecfe1ae87a1c5da64ab4d8bb2ad8b03)
(k 7 12 0x3dc7bc5c8b8b914f79ab6ba9ab1c1b5624c84dac4997bb445693e286a7c3d5627d621b46bb4532116ad64c0c4c850c9b42d5a993ceba68a56176f143c5388b4fbde2f23096aee2e29ca3132af192bb9089b192a7266a7aee0707))
(br 120
(k 7 13 0x3cd2b247292c4a50ab9a8d1176ef24e485362bcbb77d053248d6230c1eddea71de63a6c4caed92136c73bc26d8e18e55937436889921dde254ad3a455a3e2f411172ad1e4c5e73552c3c2ee7e35d621a29fa4e522c66a2ec7b1465d8995a94326d2756cc5922d23be633b0c73f8c72edde1af1b1d247a870f4dd04628bb74cd54b031de27703176ef64857cdc40a1c26e0677b265307)
(br 116
(br 82
(k 6 9 0xf73cc84a169f1f608162aacc37bc5c21f417b9f646d0f85af443d7a244a0c3d5629c9b216a0ad5ae505770303fb0e121fe1e1370f2d479b0c87a56af7b90f2562761eab1365ab5e06d1)
(k 7 11 0x1a23ecf740e83350d18790f2d5ee1ae5da1f318184fd565dc3c93a36fb0ab2be562acf38b8af2ae1ef716a5dc0e829909f5d95648d3f4d931859231362bc9fa6da30f7b855bcd1942df6504a0cd48590fac828a14d79acc606bd27e4fe1e4844d53f095d90f5789f2f5177b8959e65daf5f627cab2ee06d5))
(k 7 12 0xf340cef13e87869568c779b44276ef8384fa1e569e6d1528ef1a26393e77cec68c8ecab11e68387b29452bcd8e2628394b3b81858a95dec913b9fa0e2945fb250b81b545692a137071933f818b52c5a232468ac5df2913e12a4c55ad51aa56ac4da28c2ed2af32d4d5448ab1e65586bbcd3eb91564fad44c53ed50e2908ad98b24f623cf310eb111331087778b579b454b35))))
(br 94
(br 124
(br 137
(br 147
(k 5 8 0x30cd347847b4d6e11f4157cac1465951f47a0c6c479e635c915b931304b55054aab)
(k 7 12 0x48ccc44c841ae64aaad399a36908d33dc314b7aacceba610c715663b14ef256649ae1467daab4e660fa2dd1e3458b457b93b1595851f478da1431e8e31d1b3dc478faaf5b855bdc52b1c18682af62851c6caf7788f3bcaa9936f09b3e91e2bd8b4f69ce4aa9922fc9b2ad8a1929b27a8f698a0a8b5f0c94acf64dcbd6f03))
(br 129
(k 6 9 0x559768dd64b7146c92de27f533796e10a8728d929b1366998a21c7f28c8f46e4e23c4da8c28d9280cbe62a50bb338c54793b4cd3f838bf27c839bcc92de42d7)
(br 131
(k 7 10 0x69a6c26de6af15e69b5c186c53bcd39995926cc38da14266c5459464ed5e2469b698a32629b2b2a3a76af30e373909b588c332462a1eb215ed3262c51921e55eef998af34cb72c4978ad1c52a439462b47158a6e5a0c53cabcc335e42bb)
(k 7 12 0x11b778f7628993049da8da646cbb2365d9fc7b8a55db1586242d36b85dd4c1fd3a274ab4789d23dae2ccb12b47797ea316656946215564b17656d466f48d6459946c90fe5987b9fd561772f46d0e21c59cbc4e9833d3dd1e1bc7f176ef51a964f17))))
(br 128
(br 147
(br 82
(k 5 9 0x28c6197611f3d3dd56519fc2ad0e979d30f08f3693a429534fe5e4acb77bc650b)
(k 7 12 0x8ba1c5dcbc479f6bf3a42ae2ef72569aabc5785796e9d28d7248cfc9797e558bb216b74c9473112f3799228c910de5b9932f42eca274a34c66a186578af5d9570f176518c321d5717acb044e9221dc87878735f8d3061a56567d9cd1e07d5a97639a54a30b65d9f67bab2912b87ba445c9229d3681ccd33db5caa8bf3de82914c89156423ca38ca168106947cd4519bd5eb3))
(br 107
(k 7 12 0x20f3f15e29f0b6991741d77210d32ee0f330bb97869d6422d32609847325e2ac9bac8a726cab9aa14608a1a8297d4d32bb4389b48491a864cda62bb234d8c19ad652a2467f27e14b534fe5e2ed3f91a6ca1a830b74c3c5998283885294b31a64d61ec141d0e2dcb326ac14fc9dc1e7a10b4ccc413543d0e1ec141e4245c5b937410ce459829fcd422d4a599830b7488b2645bcfc9dacd7f03)
(k 7 11 0x91ba50720f032dc51aaad32070b0bb4d8f71ee4388f39907305770facb0c4bd075d8ef9985bb053f819ee1219fa8c83a7f033dc59b4d721df2d4cd3f4855f3b0bf858698d321546b92169b908ef9985dcbc2ec858ba6a26b439081dd773597a1c52a164fd36e98793f25f512dcef10f74c2c4fd513fa1642d6e69ae49090f4fdd24fd4655d4f22d3f2a75197a6e0731)))
(br 129
(k 7 13 0x10f055c3d0e5bb04237354bd4f4fd3943e629b2a2a089ca1e9b0f29f9892b43c9f59ae42ec43d4e51085d3d3f9ca1e9b13f9c92f57d3f95ade82145392ec4bd3685c3e621665b93f41ce45bcac5994f0f68847add82a526a505353d88513542d0a9f13542a6c93a165ba666213a45c2c22e6aac9c4276769fa6cb75989d0852566a5ba9d821a27f28285adc42e620ff0b68845ad49da0a6d4ad7)
(k 7 12 0x2b69f2bc5995f272a2a0885a944853f429161c5215da6e622bcab15e45a6e2693c3c47851b04a59c8af959514e468a9523798ab26c2468b5395e2955648d371387bdc6198a3dc42cfcaf2953b8ca165d859932c3081aaabe85abc599462172b3cd5e5da964efb))))
(br 86
(br 124
(br 147
(br 87
(k 5 8 0x244c1344294872657695c440b69395c4c316271b)
(br 82
(k 6 8 0x7b8fec113255adc3c9eeb30b36487f2ad82a311e4392f598f623c6f3bd46c712f5b8a3378953f86f5986f47cc50da47d2f639fd0ebb)
(k 7 11 0xb10c94787b4c87f42526bf132b311e46de62827f31d32b718e49a8c638c530556304c72fc4a932bb0a363966c984a1c28ca66888a21c43b45662367dac58e25eaca1cac9bd761768707b6387b59a64819669312688aad7e0f71b2ec5faad6e910bf4991e16e49932bf3f8ab2543fa65762c4c92ad46d7)))
(br 132
(k 7 9 0xaf192639fcef2dc4d9ae3be665193f8d8b3305ee851295f9ee9e86099287192d79a85293ec7162c94d86bca56f0307f2ad46267113067a28e91a22995f840d7e305118fd0d0e0de9135c37a6c8fa1d62bb)
(br 137
(k 7 11 0xa562abc3bd1657b1c26d8e5b855bc58af7064b5cc72bcc622caf31dde14ac72bd8a2527b2ad6f332829c864bbcafadc45afca390ac72589b2beef51c6c6498e5f94a6b9364bc6bd7d6e24cc72dc4596ed716e63a94afaa6a7a6d8b03)
(k 7 10 0x62c1c3bc7b976c58b8a325abb838bb28e3631c9b1a260b1606a50f7638875d8ab2ed6e4bcf762841d772d20f3f3dc51c6c9f851cfe37034dcc420e8baee5a3c4bb0bf62c5e7e22c4590ebb08b62c1e6645c4d96eb126e8ba7e296760a24c8f2c5a7cf44f656ae95d8bafe06d7))))
(br 120
(br 136
(k 5 6 0xc740c638ef57d148b93d81b5c31c9552881bdd672722e7784da958e3dd414cc4dc1e0713)
(k 7 12 0x579ae95344938d16bcf4bf17e4c58e68c4c46e0e8188b9de9fc1d0f0875d98f039785b1a28198a43d8e8789a948390729483cee0631c50c8f12ad752967030b73bd7635da707a0ac48195e40dae24cb789843d036ba266d083acd5e6ba546b90757a26d14c8c720634d66d758ca4638fa28c63897cc607134d8b30d359c1c1f566116bf98c0dae277032068ba8c878a34a90f63cbc28d2a34c9b63c4d4ac9))
(br 128
(br 100
(k 5 9 0x40c4cd0a28e06a50b3ae89b0a521d3e59a166a4ed3581c24639662952b27)
(br 106
(k 6 10 0xaf17e5da2c0fe9aae4af308b981a7c206b97b9274257e6d02264efb5f852c0d27424af24e84bed7695085abe4e20657afe12b3)
(k 7 11 0x2622bd67270bb779035c9174d44f9370398863cc455b044c8d12569957ace4f110b3166ef5d9273dd8e20693b1c10f0345e867d966bb4a830a822130349cf2c704598e7943849d0f439e566bb9a88540c63c9c4a855c9c63c0d0e7b87f1ed464e4852568bc9d0335d0c28cc242a0621ca393acda2a5)))
(br 132
(br 129
(k 7 9 0xb1aecec4896285b54998aba98f744d3d2869eb0507afc44988529668717eab88864a944795643acd622aa87155a79eea510eb110ec960cd44ec5fcdd663dcb5325820da4a9a247d7caabbe0e16f3b26cc91925ab5e7f29)
(br 119
(k 7 11 0x30a4e5daccc10bb5884aced8249c85985a2a518230487a4eb358cd4838b159823ac582304b35dca418e45a94b35888760b248fa2641c55b048f857accc185a275d3089ec3cd342a4e47d270af8795d93d0d7711)
(k 7 10 0xc2b91eebf14ac91aa3de52a4927176f3182f79aacc2c4a55da7e2b2a52c443936c9ae8c910eb19a9294d4296ba9ac4c58a6a162b316ea5aed65e64d46096253d4710e4dd0e235d7bb1c31cb38886d21e93acd62091639675906163cd54a0f660826eba7559c4459ac49aa95eed1)))
(k 7 11 0x226ef57477aec9598e4acd131de733058cc5e70f0688bb7798ea518e5d94642d2b57acde72711634caf28a9b598b734c9894a4ca6d8e18f1349e6a50ca19a6b90bf3151713157278bbdc30507a7845a9e439372f3de6223c59982bf0a54c4b61e8f32f3de4e1dea72dc8f20e60d5434535b4aaa64b153189859982bf1a2a7a0f3d2564588b2ec4daf03)))))
(br 106
(br 132
(k 7 9 0x39a742c49927e6283896aba5da5583210993cd5e698bf21679c84fa0b148576f3968730732be0279c9d3ab313e5b97e2dcbf608c12ce0242d2926ea1a7e17eb30b75fb053f9dd74fa2428993f74adc60afc20f3b5b93b5fc042767d5fb253b03)
(br 128
(k 7 11 0x9b122af24e27cfe255a64dae47b9764fcaf40827cfe40d6e2cda6b9246222ef6092159abeba7d0ef2cc26582950813ead55e266306073b1022bcbb4a8a31cd3f16e792bd6727528a513e8125428d024aacc81966242611cd032ed3e1fcd34a9f5733d040adcb38187796673578ab2dc8bafcaf0bf57ace4e9d)
(k 7 10 0x2bc41d5e69cb50f49c99bec90a2ef714a176a53e8599f53a16e55845aad4b2b08b1f53ac98986d14a24d665193e7d5cc0c4c5174861e4851143c13aa56297e29c9da7ca32ad73177b8a50fa96ae42e567277d83e8dab904f9b572b313e5591127d0f5989b2ac58ced6e1a6870d343c9d3b5da9606e9)))
(br 98
(br 124
(br 78
(k 7 10 0x22e819e216655c5e4ea50f383abc2be664ae4e3ce0e1e72711e5297f1b04f505e6f78bb0c2acaf16e5791f2bd56679c88db0ca52be560d13c672f71572728251de31b79823d16c32fcb764c4c6983c676af83845ccc5b8f3579572789a06d7)
(k 7 10 0x10327279c4c4dcc48b86ba72c13ce26a51ee8d88bc84f714a57c4e722367bad479a22af0a2bcdeea57885ba6c5b982a58189912f3dd4b1716e3054a304f357c4eba7d03dd86b32ac788f38984f9e6f183abd2a1aebb1ee819667d4c91345c272c189a23330af689828bc9c3cc0d4b3d))
(br 136
(k 7 13 0x3dc4092b0f1e33304da94b34ac0c5789960857944c983c845da0627cfa428af41c57accc13252a1ee5db0cd74c8f34ad0f3dcbb40d4b3d10221e871d4f32ac9f2429b4482bde72b3bd1725677a2e814889f08941cc1438c13a92b79abc45cf393acc59aad2a0af31e1655976ef12a89cac31c55bdd1f1752cb40fb4f5c90f22ef7618f71de90bc42965664c0e2640c3a566f30b379c2d5b1a261aae4e9d)
(k 7 9 0x2e47d89fa629b81ca47b9f681a648790f45dee24f41305f6554bb26260cd606a5156939ae35e06166579f42ce1e35e073d9492b1172751f0f41c7b8f313b47bdd3b355284db0ca52ecb340c40dae8991335d2a2749b90c1d92f1)))
(br 124
(k 7 11 0x44c2de0640587312943ce362c457c8469c4e721e6c3325e209f47b4c89936b781828da661c5c304d33a9e713ae9f40d32ed36753cc5dcee0e49cd330e2e3ed3b3cc345e7270f32c52abb84cb440cf728cd316e34d672752907578999ef0108f8bc9d863cc6193652a3c4dc7c2c4c10c6b7958d32fcea29cd32dd9249de67d8991b3447549c12ac12c6bec9242589212c64e68bce129d)
(br 132
(k 7 10 0x2068127687a0279b4426da2778f32ec9093a9f9da4630427cf368a96b2b108116660a55de4ee0620e59bcc609673b90b245d9a21f44ab249f93f9eb5e07291866b9923a4f3368c9598b16090134480859a7da33b2ac2cda2f352860cecf314a30c9da8cab608f63cd67271ae648d760c0d3b35)
(br 128
(k 7 12 0x27eacb5c79b0c5d95e51ae44a8da990da43c6bc0c5b91f2716f2f28cf7565023dca30f728d3b596890349d0f0f74798251a766aa512196935528bb07347c9c22c9b59859d652b0f61935097a2e1e28e4f1740c9885ba9c83a6c9f3ec85aec9)
(k 7 11 0x49c529a30f0af95852b45e626268a6caf2e4599a2a587bdc162c32962efb0bb35d3226c98b5c23daec15893d4c429da6b111e2de5634d0b8788b6bb04a08b32ae5642e1e42c47cec47c5daed152c0c79a5626cb91325b8f6988c959b5c35cc94ea96064c49a9c4618c34c94ab30c335e6a9d0c335d3a22e8f166f33eb261e27a26cb74ed04598fb2913a276ef3eb260ef1)))))))))
(br 150
(br 106
(br 132
(k 7 10 0x13b3ed631943d230bb4d8b57486d4c5231435dc1d7223e74a5c74c8c3cd5e47d76c10cd579333a51911174d0d77074ac849892e4f8895f8e94c4f355856cc5771712e9393f4653549d7616290c6451962ad091aed27a49218ca55e648d174ec9daec93bec568af4abcdd2b3)
(k 7 11 0x11727e0892557abb7f8bf2ed9afb0b944dee48c54cc5fe1162a56a9b0bd3ce8aaf2362d536b9136cd0a919a95458b95aaee0f211ee2ec98cadfe33466a2698bdc89a62ef15a74982838ef98bfd162ec5c8bf2ae2617e5caae62f78b829ebb4f97eb91765fb34ff05dd3d7266cd41774553d7215a5c96353d2abb66c5df711))
(br 98
(br 136
(br 121
(k 7 11 0x3a4cd2bead8c7a7c4c63859c9cc74780f6c7a7b34d74f927335132269387322c5b4ce9e9557cac19a8b29e8f528a5618a511ec359887334a7a55761669893146b0cd733421e1e3f87f22d1ea555855b3445b5d3f170af439274a822e9eaf31e26ef)
(br 125
(k 7 13 0x7499a75166ab13e11a3aabc27d1abb83967210ad7b88d2b5771715e6688d295aed10af66845d3eb913ea52be8a29457976b925655b344b8f652b5e9e256af13e60a56bb7f9641ee429b0a7cccf74b9663dccd1ee7b52cd42bc9f2474f5c99ac7)
(k 7 14 0x4c51321cab34477a5655bc42b516186bb3245794f5da340b327e9ebb26cfa459d64222c27ce2bb8b889b4c45abca7a2ebb77c1c5d89527e564ad355584d89f5dc1c3183daa44aaeceb2b2164ad76ef3e84acf6a961bfc48e42294a78a589a2c43d56c39a8b71ec5b8af4f98c4f8b356a1da24c4598a555a3c31cab89ab62ef7)))
(br 120
(k 7 11 0x5b9d22bde6bd2724ad1779846cf3acb455aa515a5bb24226d15b8a52fc3454a2bd7b133355a12aa515f1315657b35e70b0a90c39eabc5795a549d43bcd1568ef57a365211f569e6d108da7cbbb095aef0f3459131a35956c5d4a2266b8a92ed8721226ef18669977176484fd868b34c3bd4a61aec909de5ca260d67d22e9e6184f9ac8b68abd7b07)
(k 6 7 0x19b197d9197fcd4167197d9fe3443a9772183ca4247137b893c65f6177317f8a90a990abc26c9590aee0ebd)))
(br 90
(br 124
(k 6 9 0xf3187071e7091862be12c1045cef3ea8e73311e62be0e45c93bce12d12430115e47dfe3043491a93b4612ad)
(br 128
(br 100
(k 6 9 0x121136ad146398ef21eb34ba4ec12272f1363bce61d53b4b8d328c529867b1469b548bd4ed77071ae0d72cd2e5dc84ef848a915f95a5e26f3)
(k 7 10 0x44c599765d226a305d68adc2272f5684b97709799d20e939c243992eb960861bcd020d768c4c89bcc28d1368b054b3504db4c90aee4620e799832149e162544ab046b8ab112bb7f8af0ded7a0ba61e28c579468f0e29b136610b7529562955e51c9c2acb74497e2951e28ce94daa626bd))
(br 132
(k 7 12 0xef344599de1ee94a5da2ad1ae648fb15656992ef4b85f8d62b556ef93b0477a2e484d145c4ed92ef4b8ef6685c92a4a4e321192ef5dc1c1c4669353bd768122ea085d90b244bac457a4e234b13252ec14a8578b33bd2ec1568399366ba2677a5c2ad1a5888f2cd4b271620e29729556cd68bcc6089392ed76884ba4f172469389f3ccd74bb4562e9)
(k 5 7 0xff3cc4d92e2265ca5c83b351b291ee7d89b1af137f84db34a912a3fcb74daee0ebd))))
(br 102
(br 136
(br 82
(k 6 8 0x31c3ce2e31c7da8c6198e8f8ca544a83fbcc7b9e73545d3e3dcf33ec4d8ff3163ab4638832b55e15e8f2b5ee0fe26c7f49d1ec306b4a89547b1de6d1)
(k 7 10 0x2b4569d27525653df644d437ba5429f337d8f3958b91864fa562e186f722efb68d6c3cd8e27c5155ac71e62fdf6a93acc45c95a2a5d23a5171d2c718e57b468a12b4fab43ecf34ae7a27da27b13ee94ac8c07d3aa7d7230c3cce94693eaf27a748af27e86bb4a8bb8b843d52c309f4aabda307))
(k 7 11 0xc91a33518e779a2a511268864d84d11c52a2544d586d15284c58ec916231da2a556bcc5c95a5889564857b454b0715a2f4c7345e6345310bd68bcc295de2c4c92958e8b89168ab61625464bbc254ad5dc5c52b4445838a55762e4c3272d157af60ef107fcfd2312a8b9a30794815e2acf62ad2f094aa04465f67f8f348cd184a366a43c22632fb3fc1652ca9b90abca3328bb28cea176f12cb214ac1d7ae9))
(br 116
(k 7 13 0x48cff0fb54a24b94a489d6435c2ee0eff152c31016b9233045dc1dfe2a6267d1368391343e02465f64cd0f2edff3122683ae6ca75123305fe056a6d16518791f55ef118613721a0aa420c71525214daee0f451137b893c65f610f57976c17f8ff49c91c4e020d157bc48c8a2a6e923fc579864dd1642bb83a547d861b05fe0d2af09b63c8c5594657b060335)
(br 128
(br 154
(k 6 9 0x2cc1a33989a943dd2f8788f89ab428cf757986485ae15f2389863a4f1352bcc484a324e30e73133485d8ff51d9c5dcbc9c8c393c4d4ac1)
(br 82
(k 7 9 0x116af2ed0b0a30fb51c9cba1ee93b467231c7f9ccbb25f2760c644e4bb0bb97c9d5a254459772f60c3c798f731d6e41d4618ef328c5198eb72e8579ee63adc59da2a39c895abc859368b1163eb1d5a49d8313)
(k 7 12 0x1473913a51b0428e0e28d827c89f26ca32b49389b2a4a3898a91ce9e7d1ae7f8a9256a9ce6268b18254a4efb12144de660b0eca751435692724713798b311353e46af28c9d8a32be26f11fe61aee0e2bc7ca458295)))
(br 120
(br 131
(k 7 11 0x1a3391133eab43e95a30d7275051cc4fa2bda2136d32bc266b751c7d3aa8d7244c26da6b9252a092368abd5b4511322e77a8d193e8af106d30de1f53e79906a3688d31064fa8d721a65dcbc3bcd38ba8c69c4d5aa51462cc25ea79bd4713699760efb097437ab43e9174f143b0b455e95)
(k 6 8 0x519e6d10ef49d4aad15a478489164dab457bce47132265c91b3ce621e656cc5162cc519e65055aa58b8a34fd270ef52cc479c4da30b))
(k 7 10 0x79b5c46c48bce929ec9d2a272a31a2f31de4c451b464ead06ba569249da228cbb779a6c152c5c295a22bca33052a15ead4c45794669a9434d4ad19c8ad548a5058d24e2082d730c34e474960a5421caf7d93145ab57707))))))))
(br 154
(br 102
(br 136
(br 152
(k 7 9 0x516bf1b2ae938a923c3c91a9f8d8710d127d56b987bcc5d9578d8e92b45fae5f613eb913720d3ead84846b149797e22f374fa9ead458e90f23690a214a79ed1ab90f2418529e4a7b24daad53c0c588fb5485faa5d208d63aa45391eb1688a9628639c43eca736916511565f8a56389b4f9e44593e638459c46d53b255af7)
(br 82
(k 7 10 0x99857bce367bd6c6195e2bd3e15e55a3def192063f87ba7cc7b0ab48b9162ad1722cc34788b21c7baacf646d332568bbc46192795da5e6c51763cd5e61879b0e2e07f7d94f4594f53aee0646d0929d174f8f72bc235e6c354ba44f8754ea121d55e1edee42456abcf7288af11657aac57a36fb0f6f7a08c7106af0eb1b0f6ff11e20caaf78c887aacfb07b8793ef712b0ff5b61bcd1ad1)
(k 6 8 0x1ef130fb628d73ecf3689d32b068bfe1e51c53d0def19095bccfb1d29588f6bbfe669393349c55c5def5b)))
(br 132
(br 116
(k 7 12 0x1ec55a5c4fa462152eb912745d2e46d171e655987219f8bf2ee46a10d155890a333f4c523419034644492f172631b48d3e0b998c0cd16b82249768ad44f98eb9242af79a345d95a2ed2a1164b9131727e98c6c79c8d3ed5053aee0646cbb2bd3e30c93aed02236bb45c8ba7d4227cf311924693a37553a86f23c8b9fde6c32368cabda2a5)
(br 106
(k 5 6 0x5da0427d62ad1e6819f6b913b4fa071915a3dd3f31)
(br 121
(k 6 9 0x34450c8c2e51a52cc4509315c85aa95a25d09f3bd4212e815c88d2e43f8f6c368a142e4a23456a12f6d1ed4213f68db41a2c39fcf53146992710ab6881d44b9c662c7648a13454aad)
(k 7 10 0x4c4778ab36912282509fcd13bd4b1713e3dcaf68c8c5289f988a513e64cc51e29446a248c9a20b146b5e628f2e8890bb46931649ece20b94667e13e5fd5e630317e56d555dbbd0a14e3bd3eb12469893d4c4f6c90a7818b1344a177a955b1b))))
(br 120
(k 7 10 0x14145e631b0b92d45ca9d1a22e9f2d44f976a75e85ec667e29cbb52ba43463227c98a8e363449f957317990309f2d52e465173f17a4fd3ebf0d18cabdd30b26211ec3262a742868aac42cf455cc5e70f)
(k 7 11 0x15f3f04a9164baae7e2f48d578f38bbecff0892888b2256a17e830a728a7d1b0327e58d3f0832ee7e1a2a557ccc3a8af5292b112bb5ec6df6028aa49f988c729da28d0af289420eac32bda2a50e214e57a95a2bd7b84dca75fa345f82266e8b4f84fa154ebd06ba3429d1a9f5f97626c8322442912a7504715ecfc14e9f0bb53cfe6250a960719))))
(br 94
(br 128
(br 96
(k 7 11 0x6891647aac47a8c23dee8792f81a9c518689a5562ac8b06997946bb53bfc1bc8b10f5aa556640c4666681843dae1e8b043a5e654492abb53b5c2ed1a3dd4e1cd272ec87d652a1a4730b395957274eb0c0cb590ca69448732ec5ac9d594a85692a551866946abc518875d9de17655c9cfe0ff278987b0c28b2ac4aaee1e31caf28e164f4d743d033dc20c8f2cce632a5)
(br 116
(k 7 11 0xaa25e677d96a45cc440d3f27e8b27eaf908af2d64f0b15654863c8cb318e3f9473f5c85393e9f967030b52367e8b6b8a32067f18629e063f9465522c3f91651cfc1fd86f752c5c518a78189b63852ccd03458ab26d231865393349d6aa57b93349d5f13)
(k 7 13 0x11324293acc899ec11f1311f170de459a3195291715f2759ce414b17519ee23e261ef2327e7b97317a1851ae429c9b22c43aee630f24e91a631397ab49f86bc5d23998b328c4794a4a9462cd3b3d4be4e30d197b93f0a335c9b9fcc6421274e54af789bcc89850c6bacc8cb35788c9f73f1333ecd3237f89b1fe4da3444d0f0f14727988ab29c539fc55936d31199f89521566a30952364659abd72d5)))
(br 120
(k 6 8 0x1190b998c6ca791b538b35c8a752ba48d813eb998c85e64fc68a94b90f24094aaf74c2c0619e48753a16620b926ce229c55936b942cc5e70f)
(br 140
(k 7 9 0x2bc3cd5ef70549773f0a5ad93f53c6e6217654b0caf1a2a5a2bec4f9523ec9fa9d765794627ca7272c309b22d4ad17bbfc9f931528a327e9b1412890260a94de4fd3744c6092b9894aff1524c53e504c152b5d163fca0a622ed82a523654d57458a56085b22c7b9fb5d4f03)
(k 6 9 0x3cc26c9f98c2c5c8b949c2a67eaf85bec6b8d76084fae42ee5ea7a6c4f8855389b27d6ad798c0c16a53c0cbb28e62918a329d82ff))))
(br 106
(br 132
(k 7 11 0x2acaf60c04e910f59901818af1fd3eb92328092a136b6c056a17f190955d97f016490115e7110181a245295e95608a72022bd829509fc05565d97f0317e25e421cd0325dd29f5ca34166c1206bf8c82554e59b042cc599ac91a2eaebf80a745f976404bb12e87458d312774aecbf8184492eb929481c6c98a028b9e7234f8fb4c49188793ba40f244ba64e3a4bf91c0566ad)
(br 128
(br 92
(k 7 11 0x10245dd29726c90a7c3ca54216668b8855a82ae1ea70ab87ad49f8d317097408ab12ea14a93f3322e1a69527e668791781a0cbb3d04fa5d5627d76177173792740df610f0f34c74a5c90aed4e44d212ad5f1313a50b8bdb56a8d1de21e91ccc3a5565197669c5c45e4e81bed2a45d0343d3ead)
(k 7 10 0xbf0bf45887a2d4ec110389a6c28c4ea9d8218291cccf749d7e2549f5dbfc4ba4643d27598779168d60abc7b92759899a4eef08b50aac43ddea76092f12a8189587a4f3d24e2ce1e254b322c798bab576a5))
(k 6 11 0x3fd0320613ebf2edfe40d7321012a62a9583132e60630464889a2d1762a942ae2e32517317b8ad14b3d09d2b57e5da2c6090f9592b5da9dfe1765fc6c62bfc529464b8b3819318dae5f711)))
(br 136
(br 86
(k 6 10 0x4e5331a2ff0c124e81be5ae3ed337f91710ad1899a48b88787a4e35c9b8d8235a29b7bcc43dc49da2ff438f74d88d57d147d8978b857bec4bb448b1868a26289a2cfb1eea0c5cdaa5)
(br 78
(k 6 8 0x2cd727fbec2acf352a2ca284f90679bdc31de71352b447f9ee3e50e3ecf10cef7256f9558f78b847a94b327a899ee504f157be5e6c3)
(k 7 12 0xc13468a43d27186f798aaca2abc7d986b9172529034cc52c6cf72bdf610f6baac40982a50e2af458459eeab0f78ba94af61887aada36d1312e5524a8ff156d715259b0c3c586b94282acaf2cd2a549a41eec354cc43c586b936843d573113e4b986b94687fc3d1915e3993343d2e1e71b0f7335da068d22e45e061868f3ce1e1af17176f38d83b1824651ed7999b54b3d)))
(k 7 10 0xfb5ca0440d564f90327d728d1311fe4c6073d52881cc4af0c1345ee81a951b1914a35c5cb0d0a24e216630f798b9294172ab2bd1b0b74bc48d93340c2bcab508ab68ce42945693aab9cb043253a21cb53455b1b15e558ab116c3256a0916af7b85aabcc38dbce26f9)))))
(br 158
(br 106
(br 128
(br 147
(k 6 9 0x48d2b18212abb102b752c0c4cc995f93b57956ef0f62dc5dabe462bd82bd040aecab5c82827f4aaed4b1710f5a850e570fa09f612e51a047788723caa4ea962eb3)
(k 7 12 0x3fd130a0cae26bd12e4595e07357cee32ef1825d93714627c8d5d9a6875c85597e8b34e271703eb4c1acab43ae42ad1aa58bbdc2bd16558b944c5ebfe560b25ecc45ebfd770f15e102bb1a7138b869c4e462e4ef2cd3117257c8e761a6264f65bc8c4d977077fc8430632464242bba7a767d2d4558d3a78b32043fa9677175c8b717e6996ec141e2703))
(k 7 13 0x10f0a919abd7dcfc9399b1714a2959a7fc0c26293ae5e6818bd2bc27e365053613f2350576b913e8795e51d235db360e1772313e5dc1dff2119a22c731ec1724ad7d2e630bb31c3dfe09b2ed7266c1c69976ff908fb18a29ca32a59260855b1469b254a13e56afd9a27ca31acab5cbde2e3fd1b43dde254b90fab302369ebb3ea2629e952669f66c1e0711))
(br 98
(br 136
(br 129
(k 7 10 0x16e5594b1314ad72cc29e7d5d89b2de2627d9a4cc5b93e4cc85af0716e5f9564d87d3449588d5da65fe27c9998c90a65176bbe445d52345175696e45d3e0da2eaa485558d122d1752855ccc4f9766bc5c5b8a53349b55b451a0ff42bbd3331)
(br 124
(k 7 11 0x28a8b256c312b3ed3a3e8fb46899515761fe9969c844d95e48c799931f6187b26cab7f87b26c7995aab0ab2be722fd927995a8b89bdc6b94a0ad3cd16d74f897116a96196e226a50978f91ec306d2351669b5c35d2eff5588723e7fa0c295ae19dfe955d855d04318fb43956515768d3cd5f33)
(br 119
(k 4 6 0xb95d9ff212630f0bb2bde71b)
(br 144
(k 6 10 0x12ac97bb0cb90ab5c95e7db0444dee53df7231a630cd72cc9f12a4091aaf4588b30c994d81448d4f9aeaf7d82eaa49911a710ba6487dabd1a950c37889f46ae57707)
(k 7 10 0x10f15e6ba36fb13e16652b0ccd87bcc15e8327cc64c8c379846a2c57986fba9bdc52839d7d2e25c4c956a58791b7d86ba7caf0d74f95f337993330de32b0c314a4fb5df627d1b0ab5c98666c3c10e9f5c91b4aaede613e4c556cd156b917e304a52b4f355c4c5495620d32528a7a2c98aae1e12ea51f621516a9648a579b0def17)))))
(br 124
(k 7 12 0x1feb70ab2ed5a22cbb798f7618bb2b4c13cdaf170af35e4215b039782955657ab455b041ac9b2ad5e7ba6681ade7215f273dde7130bb778d38983e9174f30d0394851dae8b10ea09862157a27d329b15e6bbec48e8a98aee4307)
(k 7 12 0xfb3fd071035c90341d1a41cff4cca4819fe43ca0a7cbb83af40ab68a365243d17529171ee7fb443fd3f37057b45fe29606835ec643a4b713e5d8b9176e9a0c1c689863a4f341ee3195e8a0c1d924bc57854a15871b0c359bcc102cd5595e136bd24d66e916a35c234ad4daacb32dda3032421664fcef5d84daf55e7d05155aaf5ea2e9e4845bc0d6a234b30c938aa4bd61c1e52f1)))
(br 136
(k 7 10 0xb12352140c41e06a92421927f4647b9d25ca362e46429d728d1722645ca349f5dc1e060d753a34b112e53b0da2852661ef338ba56236fb22ef715ef3918c30fb46abc26d9229efb13f4346aec2128d5dc5c0be7927c1a8f68d5dc0e0e950af3a5528791b7d91b798e90f361976952b62e2b44d95a4652abb8184190334aa49b0f361a347fa066188f57c65a2a5)
(br 132
(k 7 11 0x3a43bd6a990ef27e3679ac477b2446de664857956f346e533f077bce523cc56bbd927b252649d249c87a7f291299fc842ee4e94bbc3252a504a1ab7293248d5ac5de69708dbbd21b282ed030328721172568814abbe522529545c4a8b525576ef64c1c4f95a46d76176a0a5458ab5de2b2f3688a11a23455a74d647785dbbd5a74d062ea5)
(k 7 12 0x20f292623fe465542a54e48d36b583af4246a91a2855157a10a34b4443dfe7ba074152c6415f296897a1e68dc8d192362331b0b54d88553ba57a264ad14e8513655ad5a214f1b77ca61e15a2d5d28dca41a3294c91b28e2328da9cdee95ecc6063248caf417657a6d7a13264ab5de28632536bd5a82ed36bd61ca60ef1)))))
(br 102
(br 136
(br 104
(k 7 12 0x294539174f8af11a62a7e4613163ab4f6286af4b88318a9f0caad52bdc2ad5a0fead52c0c1d4a5638579d463906a59c87b25c2bd8aa556bec99a0657c1c25e669384aa5ca912eb111f7ba3693a958648c27cb12e4a93a8a927cb946cc444d3746a958ef3)
(k 7 11 0x3ec5d93ee90fb13ee93155e3a4c55dc1c3cd4a12abb8388b2ecfb11e4f92af78c854bcc628c54fbde63171193a4c54c46292aa57b891ba43dd5a5c8b93162f317984aa6e3cd732315a26d733118a4aa95f6c71d227e322fc9f0ad6393e5f9145393e5595a2b4b93d87da6d4a5922e4bcbf7d89f2fd168daa66225e2569e4faee0f03))
(k 7 12 0xfb1325e9aaff2166acc485c8c2bcbb4c8852546515248d36b51234d9457a13685abc28891a6d6abb6ac1c345e648dd211797cc4e9818ad18e4abcc5eba6160a1254d1469de4515e5da1d0b83898bcc4c9235eba474c0c14e8b9f8629df2f4a494cfd76216bd1d32957c1e42f110a1ee7b0a77dc8c5e851548691d5a2a51563fda20a742b457b297494112157977070515ebec5dc0dab19))
(br 132
(k 7 11 0x10114e48d7e9d14e5d95e5f9f425d724e89d93279c8d073ea7c4b82be1669b06ba950bf808bb2fcfa176a525d5a1f45fc04ae92e5d8bb25d1ab90d34bab53e15a5c976971194e91ac111a69976a54ac5c4c434e2f01ae8429164bcfcaf4e91747c26d7669c8d5ab31214b88c96f33528ad2764d95ab711a4a55abb839214a56703)
(br 128
(k 7 10 0x2cd1324e49ddf1114a4e899a068da483ee4e9d4ac645f9073062613e4a9bc5193e569331649546c45723bc4695b491764e96456a554b172162bd66176539fcef132ff2bd8245c2ec85abd2ac1286978af2ee0e2548b60df51a3fcaf41c5f89522dfec12cd3b21)
(k 7 11 0x17f4181a742be0e7d9fe3fe06bd10316e91bfd074e90b40c5da46ff236818a9578ff2bd77075ec842ce063bce92067dae6ba14eef0b94ccfa45897c1df70317e5da324a8ab2958a1ee9f1f6bb5cc5d1a0b381a5440d2145cfa2ad16c53a53a2624c5164abdcef09f4ccfb22d17529663a51383c0d5b11)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [115] [] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
