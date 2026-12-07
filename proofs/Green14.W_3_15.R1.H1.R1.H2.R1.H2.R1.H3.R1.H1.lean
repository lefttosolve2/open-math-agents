import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1`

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

def rootR114 : Nat := 0x2000000000000000000000000041020000000000000000000000000
def rootB114 : Nat := 0x3e000000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 108 ∨ x.val = 114 ∨ x.val = 217 ∨ x.val ∈ ([101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 < x.val ∧ x.val < 114) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 103
(br 135
(br 106
(k 9 13 0x2d44e96aa71271fd42b30bf4e8975a94b49c9756874a7479ad498a024644bcc5e6ad39c24508f774839bdd0309389889bdd038ea857e0f30117f09094c0d563ccf749c4d5a911219e8f307d5abde621662856af3227038c9214f49aa7a45e76849e51313b8bbde024244f5eeb774a9424365a3a96286b22860a122f349413a52c85e719434ba1432543428445d0e021661b3b101a5953137b8485297bc3519125465e72711950892d2e43134a8a19dcb327a9593d8ea26f72869291350cee1029d29496a3aa18c93b0a550c9e7af374abca8a42486263de62223031565a88954bde4a09925d6a1c552f786889a423c92112f314abcc8889ea56a3038c8791354f5324c47d4bad48c88d4487d9ea9602c320a4a919528869c482a244650d4ba55524941ee7154c34486562a67aa10f34689ebce8624af354ba44b94e0e94ba76131957881c64389ef0d11a0fb054253a52ba44952681a856e4941c4f7a8c34a8c6489844aa4977bcc4416a298a32a15a911222f70a74964226aa78cbcc5389389be421a8ca5e42898b73cc255aeb)
(br 134
(k 8 14 0x3dc849e47492a35c5a96eeb3d5093cc8c4c5ea3d62ec90f25a9324edfa07b4c91aa725c132975a94e5bbac4f53244d1ad70971fd324685495653a352a14e815fb0e062a2d70a998ccc579af3b11ab1986eb11a54855a36a3137bca4264b5285d613a5a98d1313246b45ea16e53b4429c9797a8e1dca725e87130852c8c93e89d235a260942bf81890a743092eb5304578932ddd6495334da849d84b91661926590fa508e26f26c50a166212689ced33a8aa5ef1d099a6e3a898f76195114ec12929ead5ae17ea12528eaa4a8c5ca195950e564f91a44d438ea9c6090154b0c13d37d25513898224f51a6ad5d705)
(br 148
(k 9 13 0x2748d122528a561c7c9693a46c4c7ea2f3d2127ba063cc79a0727206d74263e1229eaaaf90fa598f92354e5a838d5612f389ab45f852952570b53263a9d898f316af914a35d1afd4a8979eed71ee7eaca97a9435dfa8d04695cab89879235aef956cc45b96a8989d13ab57b84eadc81aa4fd5f8f71ee89a655a5450b3f52b250ad2969630ceb4f5130c34e95abf22675852d5d4798a560614a759867926259c4c52a3e29c52b0e6259a55e644c4e89d13ab53895ad711a0c3a5d753a4f46494b5d4a91756cc5ef1917e5296a49c52c742ac46a9d2a2748d5fb0c2d446a9d2a2357eeb2a29e94e55967138190520a054d2ece978993c2354e599745691a11a52c652e4bc8d5388d2944e91aa761a55e62cc3d830d071952839ab51b317bb442ccf34c84ba0499a343f502a711aab6084753610333415ae7588b13279235e6b71274c925265aeb324e2b28eaac4ca34e61e69945cd14babd3a1173345c93a3a46b4434477859337e88ba0e3246abc45a2e22d363cd4e1d679d2c4dde6733b911204fa27af711d234e6f368adc889224652747420e169d68acd4ae9)
(br 141
(k 8 12 0x1869326c4f919498f948d36eb126164559bc9dc2522671a292931618a6a84ad849fc7ca0aa68a530c52b5e5a232eb35cc346a2c122b33b88ba44a530d2630d36166d730cb61f252cc4929d31d1fa8e9f30935c8ea62295aec345d2c74a62405863a47cd0cc37593513b05445ae48480cbcbf41452ba6121868ea64c907d3456e5991961a946ba12889f2adc09314742b5f309166c30b58ea0ad7a59cc8088bc050922e85c854a3f5922b4f7262235a2fd9a949404d14d4758d1849873d828a12b5011334251756cc5f2494469933116e8996641d132797ea10a55084daad825fba63a851d2808c93e42d5177ba9662142989a30709b2cdeee98e8284a5cc5ef1d262f98982ad660fe45ad445a2ebf23662f7618187318ea22f723a4c51a88bf488c05ae1d230d1398c74536631140430d1398be44f60274c15d6a9)
(br 155
(k 9 14 0x42c7a9a2c31ee7e9ea8d11a9789b85b2435c37abe162a4d2305864d521524509a274d651b0524e849591fb51133556b87ba65871107d26d3235c90a6b13568911f50915aeb30e921ae26e26991aeb730e7a182a7132b57abe42455e598972656a464b8ba4929d31154845a223a6921f4b33a6b2a915e598b32bdd2996887491a7f1666f1328b0bf42a4a2dc8b7498d431d20a2bdd22162163a8284ce9aa12b5f26f186976b8b344c3e51d3793123ae93bcccc37baac465311a321528fd08561bd479a12485ea99131484f27a8831dda2a59a8f3648a14860a08393ba4494e931a845f8a57b8a5748e9899337ecc48997e11b59295d2d11a23d50a2ddd3218e8af1364f1063fc9c3b8c33f916a909b30de69788a74468f5979f242c7abe47ca12771ae8b99827e7a689d3050d7b293f1120a3d5ee2bdd30b1427abe5063a49092f3f67af989888a6ad1116a712e46516b51d61f4e945adde629a9abd4494d13d5199abcc4a9ef111217abe5868111a8e8992349097f1d7a91d42459a673115ad7117a1bd5f215a57d0c889f23f63b330a524a8caa516c31ae61acdee2b45b96a828b52b5f3430ca548f55294ec3758a8bd4545597aa55050f53b92559bde1626c8ea9c42d4a469215b9dc4692e102b530d4f671521647d1ea7c94aa75a931242829647d5ba2de61564696e828af88a7417e689d468a363aa92221e6d18ea64212778588ea2e831a27d11d85921799dd6e59a95d273)
(k 8 14 0x1d3212323f4e945e6234497bd43c91ae990a9414a61bcd093f6263444256a5fa064a21281166a58c8832347929cad0f2b32fdeb3505b9d721928a18c9033de62c9030ea3139e9d30520e2fd0917ec326a40e86eb92852c9c9da86eb8c89da8661bdd0716a30d2a2dcc33c8a5bacc35fc0e63110a1a9505809ea4edd244dee49c2554a2fd87311f31311a8ca4a48cf99e9139a93530d173e662f5818c32022032d4cd4a9ac2c224959884cd1742cf5422668bcc55af92869ec143a666485053a687116b892d2499a775511381a022d4c3345eb431ee8c84cb0c7ba4449e16a5809273de2642cf91a31d7aacc1a31da191d9dba492a3250d3b749351f2910f913ac3a1c85ea1438ba944491ab580b5efaab))))))
(br 130
(br 117
(br 134
(k 8 14 0x29d02bf2bca28fa2363ab724e8b837c754e22e9f30d2a26e4662ea32667689b4de464662eaf46b044de464ad3720649c9d4e24621502214debf226af0fabb2561bc7b81ade664ac56656f711b372b23ec9dda49c5d93757c6449ade2ea111b4ac9ca373723b2753849cb69b8b24d97e2273737d45119984b89749c9d3761899a7b3928a9cc6440937219332c9334dcdf514462ea91113e834c44c14a893c0c4dd275f98d4246d1710246cac1b51a1423e9ed0327b08a9246b71294aec28d123aba67172669593354bdc3a8d23550246cdc86525393049cc0454a268ba462fe4f5111a4a5394b52740d84b24ac9595199c5c2856e404bf4f55295d1c8c86a9c6a24748cb554260cdcdeb5)
(k 9 15 0x5aa549ca1290881b092748e6e8da841928f5a9510631c56b61408b529d82584f912fb0d442d4afb09f249d2fa89c45ab041f4af0f6b538d252a1ab3911d8d9aa35c879787f26c8eaa45ab566f4910e4bd538d88722ec92951e3253a0eda8cbc35e5e939ecf9408b56acf543130a9a04d58b8a74f446d164e1033911b61354c19b8a5274548a75285396e714ec9eaa1525ac9c3245aa0582102c14687129c49ce2c34ed142067a4ddda1dd3729d12a524e60c76860bf2dd3a2755223494d44c95a9c49e8b5468468f6b576a040a793a2f454ec44528a5368b528ca5468c92963ac147857a94399114789c8c6ed235022042065e46a3aa316d40a5ce2b51022dce29d6b96111ac127254cda4dc9bd85da5151a8125e44cda2c32f768a726f173b51a12652d4c52cdcc98ea3c2d4c13691a76c6c474e29d11a49d174e8478f6b78eb55431924e12f89a461f64eb54092b44c2a67b11b2b5a8a561c9d1e1f493a3449d4a23552c312796a7ab58dc0494a3644c60cae6625c294a92bcee2a4a15f96f330975289754b0c5b895add3a464b750c265e204af2dca50fa44ea2a908d3794a4b5025f96ea10af998a3236a56194ec19b824c8f95adc5093abf079475821cd7ea709714e47906c15289754b0e4e222a911a4648d2a50211aa96a89ec653aaf1374f53a27499a85aab711e2be569b852c9e7a27aa526f1d8cb062ee9))
(br 107
(k 8 14 0x3f4af27a950af409571910b40ba48d91e24ec315f1755c042123ea0d665796e29c4f5067d206b74090d90a7485871468319093fa267a0c646a0511081818a5a36ed4754623cb6a052e4e9c632484a6a72217514a9614e4fa811513ec448da4e4adee4e60671869354e53d12789a168f11a859ee93aac9692742e729ec3455847cb53d5294f1b80ad412a41d1d46c5c4a8f721b1d46b0d4611a4ac5d5e30c8bc0442d1e8dba54a1029723286c0d4e23a52c64858a58dc04408714692b0d5ab042be267b8ed1ee81cf44d69644d2e20c63938a318d139cabc272838591981aec938af899197bcdd022330b24e42d771324e2351d8c88d95c0d1e52c849179cabc226af74c9c8cbdc4656a4f56f034e889abcf75582ce168ead4519232dc6f116a55991981d3c535394f60274c5c3a6b22dca24f503091618cbb636a1)
(br 123
(k 8 14 0x346430708d8b91795c0423542598fd2748da1c6445e8645e56998a168c3486895688fa13350e1b1721aed16186a027d14242d2ad13290d4641f53a50c1cf645c8ca022561ab51f440b46563444f65f1920223da32b52c9c508b53044e9564d8b522cab52a863211a5493a7130499a84284c12a6669b86c742ad4a2ae4e9b893a945796a1cd4a4ed16862a4a525488849d14e29d5988d29493b541f5522ad4b1b8082ad1a28d2ac112e1bd1a1a52ab514538a7449a02888a1a6f5968aa61ac3)
(br 129
(k 8 12 0x2529393d4a54929211f1d94b463e156a115747b44449424796a475a24754f278ca945089749d4a27a2dd273e83e56f3d43a844b94210a4badd4ad18f93d2849ea942dce250a76330912e5164e2744ed84c127aa89829508d53897528a725d52d18f8b52745293aa71353a85acbb3da8a5c5292a234978f8a9a9488cd51f1728a91a222248f52c9e3242ca947c1c53a4ad6a445532786b0c4e9293249ea05115a840d4511548102714bad44692ea96883dacd1749c40a9c1c49d3a8f640a5d4212e548a726a76a5d3a7114f13393c353b1114653956c11564a91154b4586112564bf53b04204c19ea1a8c9a2b514e4456a9d24e356324358225f0d355661ab270c72f5fa850e254a88c3889831923a46a842350249c8d55b454b13)
(k 9 16 0x345091374fa2ec309f9b889a6ed1187198bccc1a3377489bba61220286c5c3a582294a31fda33761c6c8b92f45e2628612bb1573b8749dd2b5b8b50eec34ba1225cb72464190930d2f578f83a5565193913b3541d5c1dc9aa0e87338b8d110651c24344eec323268a1a21c774246088722483509bdd3339babc07d40abca9083514faa5040a5461a355e11ec352b042be2e2be1214589906af2ecfaa10839988d2966a294a91527f10eaf9bb45d212e7d0975a952c328a26a8d1f69eaf0b0cae5aa580c9c53d360815d91529ce6a5938bf12dafacc3b5423e8b5202508a168ace367f10e4093a0ce812766618c68acd538da8c5093651c95d7e366aaee2645c599072b119345fb230fd16a549c4c19ea32869a250ccc68c741026a9426f9987c92d46a04d527697130832341f67a5ab56022a719344a12470d76c9d5f072122a441c648ccbd860a92dcde2626f193a50926ec39990925e2ce8e1dd07a5c4d7623e81274121a4d163e89a54849aaa123e50c5aa671f408652565215299d14b32853a274a9254a16ac64204a111d4598627612979786acce3ee95786aabca509d356727d26f090c34a9512556a294979aab540861a55820fa8ea129d4dc204409f55ed550cf4294b54381d56a54b0ca54b8633988d2744693a65256257454ea24419453aa544eacc6aa855f1910e2a5862849f1f4a5408529872b478a739b443e89d848bb1767d12ea708d39b454a0733552ea909739a95860faa508152ca429c7d50b544193d8494e9d57ba64ef3)))))
(br 100
(br 122
(k 9 17 0x11f0911f13047cf613170732168f46c6424f09287179e8fa7e91744c57c2d1b2904bad4b729e062d5ee15f3385a2f0d05fa8c3eabe6640d4e0e6a32be2e4a4bb4a90929b2910b47c756b511173e4de45d1a11b0353845c86c0e5e40cf785a656e4348ba166f29c8190d85a65562270d10b89893c4c979ef0b949f45391729d468d579091ef1920628cf785ca44bde68b92724e4ba728d899538384aa264b5ee9725aa385d441f50d7b899a870d1f6064bd0341d13799f22bc7d25a4526e4ba86478da868fb2f3e48ca5a8d8bd856a81046ca54640cf75b92f1ef0b47424f133dcfb295791d598a72862fcf73eadc839ee4a6063de16b33988d11981a9ca18bf3dcfab707bc2c4dc4e863591742cf922697c244be2685ca4faaf4089390b7bacc859d67badd1e11751a270b22e369438e91729dfb031322644ca3e2ef755a444760623b0323b0704aafcb52354653c5ce61e7090b575c5d1e23b0355855977171768d24e55dde0e323818717bad61b3121645c51c2c85ce489a2ef925a7ec6502495171f31306b579470b16b1904dc2d5e519944760e3ae2e0faf7859ce6e23b130a3759197bc5c9396a5d8b57b89bc5cb551c2d1e1fa244851ee898ec0c23e2e899197bc2d56216539f44662e22ea385a5491a3a11f4985ad61ac1)
(br 134
(k 7 11 0x24e1dc9b99c4c4098293a1228cbb474518a15dc2491a66af1763983eb04a157c9ddb0713b0bb76c6c549768eccd361fc5a9cc50aec9397627a97a645597e9d39c6c132735a9773384bbc29c9c87b93a5c524bf939114a6be8789828646871432f142bf25f4584c0c2a44452eb52cc5aa1e262349d264a911a4e9525911746932549c44a5022529960907099a2d86227d26649d197691328b198ba855ef7)
(br 140
(k 8 14 0x84a2e8e889a5e50abc244a157cdc2fd462855e9d09b9889d286120e6b348c6ddb070ed8d9762fdfa476161665fa444592e5da8612ef16a1dab53888b8712de5eed13b1d50bac849094b8912950909e2d50e4a9ce4e11a89a6c50c24a55d9130e68911a6525e89ca476a3e484b2425429d5784ec9c2865f0975bcc8e931424eb8b89d0874ec2445d1a26288ad53aeb156246531da59174244a51a2ae8b4ebac275d60daab48c757e29c5aa7446ca43f6a625c9aa8d1b170ab48c7627031664c48f2cd6a2622a51e475433325a9e8a32a447942ab8989d2ae3b170fd5582ae971359bb52223c50aac47860a85571722cb5528a7aa7132260c63bad4388ca8ba2d0c52922b30de4586f13a4091b138b9daa15783047194a3ab52a7170975a8a157bb44ce8a11eb5a584eaba8ba1c45d6f7)
(k 9 15 0x389f21daf33e5fb131177e9f224f3746e3b07090a23079388dbe4ef75885c84f93b47b9f33d89a54838ed23477c2c52a270790889bdc778ab89c0c3f95e196363b53b0720f3d8e88dbac46e3b070fa29e3a455da4dd0729c7d3b6aa4cd170e24dbb47d9ec4df242c76c9c85c7c90bbc4ec1c5b9277989b176b723679c9e0f3d84a84849e646c4251d5fa760612e5d9525abe43b57675bcc3e8a749e3624eed5588ed1c88d553b0308dc747d54a2e474224f7115a8a5a4eafc6c5997f430e36176bde2622e5a94f52cfaf709d2d44a6ba2fd3a7d88a3b03252a597e978bf8892f0fabf50c25de49cf7222769f3330ef8b92d7c8a72d47b9f63a1769b49cef142b776c6c8b8a6a861217ea17685aa54819f6220b77b9f63a9d83cc41fb133ad4624f035584dc1d0b226fd578b3089bf61645e06ab428eb4756a15f0742c4e52757bf45588ed45110c7315fc0d3a3ad09089aae064d93775c745b898c6e0e1569121e06ed1f246c226ab489d703176819d6f9769d45b9e6778bf28c8eabe0e8581d57e9116e8781a754213a76c1d270bb76a071309d3b60626ca97cbad2a07376c9c769fa49c3e67afd9b9134eabcbb1da2ccb7182fd44df31b0af7cc2c1768dcc60e85a2244612ef2122cf13143095d90944d0b2271193888a1c938f9a5c4d5ef323e4ad679388baa4b77c93726c5fbbc97ade12eb09929e5215253ca4d64a85ba745bbad0e2cc7e952a78982dc8148a9c8eaa48e90940a7c44dda2065227e2227e3a9d5fc0cfb25))))
(br 140
(br 118
(k 9 14 0x5a85da05432f12725d3a26e93a5c8d56bf48993b8f93552c2b4e33d13f612a2a5b562e0e2bf294408a5a8ca8a5ce2b50610d2714b922ad0712895d4f502a197bac475362cc4853a4b93351ad4ad6b85fa7428daead03992e93a467a122ada5a95fa2ec4bce65da4f3b1762855a58449cbd6a28439a757f3327a286ca0e6b52b66a24e5f1b84bbc5764e9b89b91e4bc9e2615a25d4b2709793d2d137e897a742dd2e2dca528438942b52b5d73715a14e4b9c4815ab5612f31662cd6a2b453ad4bf15a14b3b5ac6ce61aeb5212bf10935d6a599312867b1b4584e5aeb52722d4bf2636f0c62b8d726c9e2625739d4e969d0d7426670d046a855a1cd395ac6d461233d0b39b9aa23ad14ed2c1ab4b888d54f52f44ca991d02b5095409228d23a8690249d3a49d1d6aa855e13ea12469d92398a3428d6a254792355a26d430d11112a46cc55a2554ad55dc1c50d5e1866baac34a3a48abc988ca23a9b292eb38adc24556b34e8b0cc4599354be4a910e292c75421025d12998d849aa5228c971464bc35d6284a325dae27497619c498a9e57686256a24744acc697115a8a311aaf0b38990d75846d45116b9a44e92f54dd611b51166a16b92b4dcc41134c53a44d564fa592e266d73ace622e55cf4445576593a455a50d3d1a2a8d2c40943612a7390ae3988d55ab44a42cd4d1d9890218695156ad48bf44192e26259d2d43279430e74b2ac4dea2a596e9748c454af7)
(br 106
(k 8 13 0x25d875746c12f09abab43991613b46a7aa55d82850ead2355e12a46aecaf2fdfb0708b4d8b345d3321680ad54aef084ad5160aac9d5b094b8a514ab55d83f5094b91a21d6a71145568694e94a25c4ba7613212125496d4f56a32852df44bcbd2a74a0452d274760e49e26a157bcc102bf4e8b54250e0b593cf48b9564056a50c4d4a22243502a30e2971464452aa913d4492aa511f2550225c4bafce29d61c0c5095a5a9e627ab5097618975ac7c23d6a9ec9ca9aae2dcada5889d153d50c5e060979c56a48438cbce94ba7445d2f38890a5e9730ab612eb)
(br 136
(k 9 13 0xba30dfabf10728661bdd0b41abcab1133dd561ae22d22a312eaf2acea434fd15e750c31e67babd2e5f9752ac10c334879abc57c5cd13a8f73a47489326dee533442067b975869555861a1a691fa8e88ebdd36759d57ea91ae4ee620f653bac4babe8a1ec85aad222ac5f9033dd572528a3ae1a55c5ca594b16f454b956d134ab43ddd65987bb455e166f7618eb1a47b9d68badc3cd4e3dda2af1d68188b7bb0d2e23a29f2751d870314b51d4f61bdd563bd0712522cd222e3a286a5c5c8b61bdc489d68e847d3d87035fa7486842c7b7babc40ca1bdd1f3dbac8693a25438a74bac3a28d725e3dbac81b0c4be1a7598816665a2aaa3cc61c0c98bdc7ba3eebaea74b287bbae8a20635def29274abaeab47595d54421d15ef0d348479c421aeb38a7447cd21d66e898ead4475a22751240cfd11713b07458894756a13a811a51d689874b12779ba4475165a86942da24a49d25a4ecdd86f7418569e44bcc3489035391d749cc1e6859ef43969fa811de5a88b618e95ba3c74a752e146ef061cd62630e970316a12b5161bdd56a5)
(br 142
(k 9 14 0x848715b891558f50f740d173124e839d67ba06915fa74458932ad1208b5b9c53ab51223dd563056a17e1a2fd4bcdc7b8eb40c38bde622fce968c34246061d2917baad523a4818f7858a33acf79ba3c24b137ba06ab09cbadd30d508f53a4578af2267bb0d2e1368b30d7e1ef0d5a9c43a57e9116a9c849bde4a74a843ad03899d241d035fb453a7520e3aca7c0c35d5e758a72ae065d898f541c41e96fd055e534b38a4648d47378a13066b03518f53f50705d3f53a2752938871245eb035f89108998922a90e2b50915b93345d5ea114644942c17b90d1defd14699c2c4889b9449154857c5c8b5089aabc9ca8cab60bddd28d1e68386095691156a12260641e5e41d0310740dfa9130422ea3aae8f22e83a0e06d151899bf460bac4e88912f4755860943471431747c0e260a2309372ad13310e640d56478b32668ba3dfa9106d47b0460860c5d56a17b8d13041273dd6e619cd2222f0b609272af0b68a0c7e8c37b88f48875608eb68a5c60a8477a1613ca915752d226094317122c37baadd2a5)
(k 9 14 0x3acef13b030b54e93e23c819eeab1ea819ee9d61c5c30d1e27cc34ebcc8d91e15a791a2911c8d73dc55d5717424d128c2c45dd63bceb808c309cc4d57177b88db5c439867bbcc44cc33d5562fc618ab48c4ec317818b5182c3344688c3489eb712ba4e69e3d6ae295a25185a3413aeb8482d52e5dbbceb8087aa3452e261ae8a4eb0dee55c51a7ad713a3acd73d51a234b0a7587178182a586f70a14ec2461c0de61175296a61a5e899533d5457bcb445caf30e4235cf597a26186af7495353d453d5ee8d14657a0616b4316ad77ba761681186538f742d5e42da21d66bc0c7acb47b9eb0d5a93b24a858d749cc37ea06910f7206d1a1861c0cfd8f9d34517e0d50d5abd53a4cd0b12f3a55ef305f95b27488519d3336b8c379bf430e8a2466b987579893116a56b5c6096eeba584ba2e93b0c123578f94593bad7e28aa1a0456abb47143538ab48c5e2703056d44d134871216c11825696ed10eb609a28fa285796e9d182d73a4689aead488713a55d3f4a3c34a8ab450c9b8695ab798bdc5b95e40c81afd1644cf317f035394b40d8640c2bca73892230ccc146af1cce230923175682ca047ba064bca8bde1a715abd51a2ed273ac308de688695a89d618304d1aeba51af7266345de22f2d15b337a899d75d250d5112da8bd4304d1aed3c56d15ef0b13a468166699eb44ba4f58218420d231729c4a9064b91ad156c0c40d17a588b94f4b22ea3569332ccf3167034a93345dd20c21d254d3cdf3345dee40c5992a4cdeaf761bf54b29)))))
(br 145
(br 106
(k 7 12 0x5b92e426ae24499284b302b52335b3a5e4f010974d8e93f422d178dc054a1fc9793bbcf31094f90926c48c9cfe16e54a445aa949b4588090146a944c51a9b5d927234908ed1da7f93a855f070b7509070999ec064e2850152848c950d0a4ad65e9ac061225c5ac945468e93c340ee8d5283ba64a30fa975ac0587030a1242ad2d61a4445095b1f0b750c9451a7b0d8185bba45bad612eb)
(br 85
(k 6 9 0x49c44c51a66f59b90d26b0113989bd64f0b10122af54b8d78d8f51229793bbc445019389391d98bbc93c054a097779179ad3c405325a88d6897c4767a5fc9dea25498c5c9e8bf86c9d8703)
(br 78
(k 8 13 0x4b8af2d49124ed17ac2c989a24682be962d4bf93c75ea4e51b051a6d7e46d445fbf45f86357c9ddb070977e898c1c4dc343d57e10e6b93d6aa3998a51371d21ad78d87696a7f25e4eef0b39385ac4c5bc252e4453d49442642f52855ef31a290a4e4c4d13a4b58885ba152711132899afdd2ef868ad26c7aa4aaaa622b4b56bcd4428533d42ecac97a6ee94bade12eb095548ed1a2995684c5ea56a1d6e2dd1a3b51d508f523aa112e3f9de294879acc44694a43b444aeaa92a1a98c456a1ea6190d3d51b290b5989225089718648a35a31d098942878495749dd661bb4aa8a2a96a79f64a8694b98c457f03)
(br 64
(k 8 13 0x952bc81adc3bc77a16f540d46434f557b04425a23f461ca5ea4b4fd26c7d80830d0985bf5d2a5111868a344e023ac529fac374aa494a221d67aa8d821d3114350154afc3a494c358240552252f51396196e28e37010c38092742d354e5fae952a34819d621aeb5d9015784b92d4f5762ee3701529014266a40c899133ad7657c352121b0976a842a6ed849079e8f33bd0b425a23cd034264a42481a17297a8529af3546e023d5091d651e072912e8fc44518a325cd21464b9c4a1a292784bb61ab5)
(k 9 16 0x4250b0d17ea3426642116a928c9712e99688749330941d431d0aa932a184bb41fcaa9de9793c445495a40d2a0fa992a476a5477a16ad1de4f4f52ce9eb46063d4e985a952e4248fa4f03087689eb0b5a8ad4c4d11a2f50fd28d8242d6ee94689721c7eb0c2d586ed1864b4ad85a6481903569a2749ea8d32ca426d525685690368bbc6882b6b2fd474ed98c1ce905934445947171168b8a368d654b014690740480d5d6a1016ba12992071d20e22dde81a9484bb54225aa92b440c7ea3a76c1e628090b2a47ea95d28d1013e8876b9250ed81cc501abad440d1d46898c0c8ec1d4a425daa1248444d18eaa4ad0a922476a1d463b52a3bd014cad41de81c94e913645a663a76a84a49d283a028d32c6c10a68838c0cd14baa426268bad52226754bad412e657585bbadd2a18e84f92ead0329a48b9a2754baa48f8973aad6220ef978971e53ead0c34aad47595e2fd362bceb4f84fd449793f273bd0ea176880a22609f4548b781b44859de5796e2bcc354994859de3d606759574be12ad21227dd644d27544759374524e4dc25da40c839d6bb44e3aa123675a0644c7ac2c89c74de1d683206878f8b749e12b54c875c84808bb508eb68d65453d4759de1a250afca3819d31d081d5e623bd033ace94c5822af0368ca415b672fe4e49c8ea8b51137318389b77bb51b0d)))))
(br 150
(br 90
(k 8 15 0x475298983d56f177c80c67b17f2b93c4602eb08d9d711868515d652cbe02ef0a980868a3481186d5868ed242206c268ca51d8990d1f46a9a22acd59294b3566230cd58693c476ba11e9924d3593886cec3ed0d134b8d53443ec9501a58c326ed75499449e4a4ce1a988c32bc7d4c686167272a6267b88bdc939de4de564dc1ee23272963548f9588f59bde26f31ea28a52cbca29ee2276839d144696ef57c852cdc5283ea966268c6e3a12750abca56ac1c1aaaf2ed664de561a2a52222ec9790b5dde25e1ce4b4515992b0df212f2123a6aa8424f451f62325020477acabcc36a943514ae90e230d0815794ad17b897d1461be430c93abe8b352ae93a22a580860be4aca029901b51ec19b95955846b4652a50a5ac8a37c92f3dcd194a05eb0b)
(k 9 15 0x346268b88bab5f244602eb0ad4ae228690d3d62eef0818991354874c5c5489968c3454888aa4ca1ed0313579110f5445330d15252c5d6e1a30d0654c90d68a231321a6ac5d5af70ef1279bcae2225e9b9dc2b66f2b89bcc226af7ba02203270e6d71ef13568814043e94ac17a9130f744d5f0d14618256d4626f58b8d52942a5ef0d1135494b0115e4dd4af561c2c225da88a02226d124af90c3518acabc7399bd486a267c8af44c86aaea37ac5c7a8f554e272785845d113c92b2704064e8b96e91202a510b48b5ce71b216a3778e9434265668ea264d8996b874a1b331aa8e94b88c4d5e222445d28099489a2453e229561aa44491744488a26621871718648c2dea80a941330d4c5366b8991ea98c5d4a24b0b2269984f2cd33111ea3d513b3a631748ab5eeab107768c326e221227a936a31367abbc4dd46eb608eb1ee8ba3475be407f89bdd22d55687488d68c743e53689886ca4f9445861f4e98ebdc7c846c7346b463b0754afc3dcf3041aec9790c2d01528485aeef3dc44e4f019a8eb42c52a4f072423ac89913acabe1af721624aaf898af8abcdaa0d53a626f708bcc4d18d9ab078e961494a4b544d8fabf2cc5d893abe6e2ccbb146c114a469665b926362cc3fadc93abdab077686ac1c83c74858d583abc48449616f755b5c8d8b76a91b808938bbadf2a1))
(br 155
(br 90
(k 8 12 0x49c14725618ad286122be264bc27a8c51ccc89c9deb0b21652d278e8730f585952a316eaf7c8732bc3f9062fce72776c1c49e228e91d8584767a4455ad786899c2c93c75ea28c4bc85dbe36999cc768bf8ec9ca9a3a8594b399469784bbc3be122a52b899099988ea43071871111e53850c853d3f8ef4bc2459888cad2f1393bcc4688d8e8f50a392aa4b71314693154c4df23541bd465f88d89c749ca4f293b61a2b444e627125e8eb443d51b399e6b725e51a3aef84bac769f22963a1866a89776c844f531769eb2925215e2cd0ead9a84f98be42866a1ab3154c76261eb291f3251431d859514752912e93bb46a91a6188d2a6522a63a47529859be1a1ae3ec950d3442bcd7928af1f4a56894b4ce628693c688c310ead4764a8699622f7)
(k 9 14 0x26656be42255e25d5afd1f2345ea434998c1266d1aca2ef5518d13f43b947338988ea8c16e8313a469dd5f3314a6bc6dd30b068c450d07956c264e08d76a223a6163a63a738d884c2d46ef0f992856cc5da304354a999ca4568ad30ca26abb61a434f53a46accc74b0c9c89aa34a9749fb1d06f56be4608d59892a868a52629b2455aed8991d4343d6523a63a86ccc86b0c187350fd5495a6f488f90db594d582194a88c3ac94503258589b2a44e9522a4ad30c94899ae4764a26e1a42c54c75d29923a1aead7c83bd5a916abb41964a26e1a2943f9124351d3baa5d2c388bdc1daad2a4fe3b51b4cce6296fd4449295a54be54649c4c5113463646d3349d221fa68c6d271fb3354c744ce3af52528ea22768a3266ed56c25de2044eb0c898c18ea34435da4358626c9123582ab1220fb1346ab4899137c8f930e223a43a8c346cc492a6661c463aa97b8f50794e9530d21b091333a4a9152d13061a8d0b74e889bdd521a260c351b1d212ed113548ed16e76c5444e6a5bc255af975afc75a1642e1225e8590b3ce9b09529093ccf79a92120f151ee75c35aa16eeb0972ce422cdd2519074257eef2127585bc25d289bcc898c69a93315f0b15f072725fc4cde4c41be16e952bde3a54c8d15ed50b38dc7421c93abc8991a44c98cedaa55e3a9b7bc34123273f85fc75ee49d5f07093abe0e20d3310eb3779277989b2ddd709768d51bced2dc5b9e70916f17059bde4a2bca3848f76bc2c2dced8d85b936658ea123555f0710e3ac961ee8da65099a86d10a4cc746a9f457a349a9ee42e668dab4de21290abc7593557cf50228a8ea62a19311454b90b619abdc54c5798d3618e86eb76c4df2a1))
(br 95
(k 9 14 0x44d113b4a3a3e1f45bab49a96a8d8dbe4849aa0a193c25da09f9dc9e22ef0c38088f9bc7aadc84b543e9276189d849270d193a75ea8194894c7c86894a629d2d63ec315129c8797898cd4569832993c4c4e834ca55a50c25da3d44090f131224b93543929758ad286120faa961c7df210e21c9d759872f091a289f41c9e2303089c9c5164f0388884aec89a130326284c6df24cc21e0693c4c95a662ec6ac9e770976c1c0e641c5c41c464e3551180846a53177a83eca451c441f55a50bb6120ad88c0509040be68e444ed93c4dd62132944498aa63b4b78e88d0ed46902971fa872de531f1162027acd4ef43843986ed2043d63a8d5391544477c24f54744691154b0d2e13a21c7356943090ad2864aeb23af55bcbc194d12864a84854a6b2526b016191d4f447953250d1469254f553294d62613b1d1fa4696f2910246cd5eb1781898c6c2de069d23a10f033e8695688ea63034ec445a9524250224d3b12615a735bcc636f914e5a95a4250247426c8750c2426d46475164bd53474e7314ebb429c122b784ab429e4eb539828cc484ad4a145849d26ad5db560e3d480b0c80b542b498a7426daaa192bb411b54b0e4a16a548a94889116d43251523556b3189be43a58614f46bd62e2a4ad136496623ebb456bd6272924a1e53624b337589b2440e2ad498a93d9f62603ec953aa924ab561c4442922468f5494e91d3111fa5b91b314e847a232513a3e91b3126288ba55249444847aa4fb313d56a41d0323626e4b1350c75ef4b)
(k 9 15 0x12740445d279482bc8725e8f131eb177c91f24f11808b784bac928102d5929297ac9e1213543abc9703dd16221ea7b94c9e26f3050ce246838ab53176ca4928ed2b662f9054cf52550a631d8991b0c39ac5e02344344ad3dcc449d354c55b0111223c4495a7b938d109ead5b87d54c9622f71aa206528e9da3ae220f788c95312b444d0ea108756c044462698917809c66a2b48991398be4f526b010fa7a96d3d5a31d46913227311ae30ceb7cc043ad5b1107d35d424f411e8b7bc6d29988558dc89a5da31d54868c74398a11a31f43c24eb35c8e87bca62ef55bc0c4988ec6c43b5576274d557824daaf347511262ed3987ccc47cc843e9ea68c751a4444c6366ac7552485111327123ad10f57ca228111d3b4f93991d49c6c4751139a74275313e95a106af50b556f070f58393526a9eb560209ec5d2fa6a9497cd455917b0a6256841b5c8750bb6122567d404d11313492597c241a55a4789299441cad3a6abae22ef)))))))))
(br 121
(br 99
(br 82
(br 140
(k 8 16 0x50c5c8bc446aa4e3562efb0ef1fb0f3d881304d14687b21e9da5c8b90f2bd164eda253a362211b3b76845a76879849da04969faa16aa54234839be9e3f5333ec98a22ed355de3ed0715b114f8fd2235d879e445df628eef8595552e1e2544c62f2d2b5aa24efb76c844388d55850b543f5431d234de2848d47846a9d0b51d5e14f6acd43451b2929eaec74469ab4787c4c42d1e4f91d11d509673b8387b14e5791e8d11ea7c74498d69f93c142b4f255852d4387cc4f685830d0c5791f130de4795d87cc51a0af43d56890de0df4f35a863af713b769262bb0f3c89dbbc8e89cbb57242d5a474b84098268a5429d026896468d0c2b5ee4a52b311a2459ee6b23d1a544d112d355022b5a35515b3169887c4d0915ad501be275d46c14368de5756d35c75432f)
(k 9 16 0x10f7d8d32360f210fb858fb469fac12424861e425154864e4251d778469fa894ac21d1a474f97ed3e2622a90a134d4b45391620a96a6e7d35c760e42493a1646c4c44e4249c93c55214269a1e46b96c1eaaa122a43e4234c1dc7b4a90e3cd562214990c3c97b4c97a86124244692d3cc4425ca134e132122a49d0990d260e4248ba4e9b899a6f0949eab217d87d9dc871426306f969f70b3f4578afb090f0df4f29e928d89ab4475422c32f82a1e212a112f84b4c90c3dde14d909e4d30fa76c14a183849e0b6122a25e52c1083c2e2aa106f21e1620f0b1423cc9d3f217dae4978a722418c8d53ab61e29d3325c4269aa112e50adc7ca3a27e5a2ee463dc9587a344988acbd4ed38383b52b1112f69c242552e1ab2d4754269c1c3c8fd1ec8d3552b0f7788aa2e870ef2528d8aa5477a1e43d2741d3e45d0743df3210d52347ed1e1f137dcc442c9686991b31a683b8e74d93c1d1324e285552366a96c3e422aa50ab425f076992712777c85f74d84885bbc9710ed304a9b5de2546b838ab89a36220a10d68d8389777c8487c4e3a2128e9cd2757c8e88f1bd1b4f13b85cbcfb27643ca8d2c5ba5e3a24c9f25e4f0724e8590f46c4e0ad10a89f53123e2e68898c5cd110977cdd5616f2144c96a542de4242d2aab1a2346424aa3460a5a2cb27988ef14e8d909e61e22e8789f939e487a2e89bf44b5294aa270b117a58d18995f21f3590a35f610f98ab242e529552c87a2a1e61268a632f12f84857cbe0e174ad87c85a6f5))
(br 92
(k 7 12 0x83a330509d2ce1e6992e2743d6826890274a5c3a502a18e8f7768a795f2b0b34ec644e87d50c1e0ab7074c24da7e874a32971d2a18e883a5f1910792824683278a9178cbedda0d153e4efb13b190ed4a93a509272428ea4f0b3ec1e0a9f)
(br 87
(k 8 15 0x15a3b52a3a48ba4e4a887a0e93d564289ab532fb1ee568c5076c66428288174a748c8fb90ab4465da82a553e464213218cab5aa830ed415f67494f49c8ccbc9510288ba58a2327dbb55a41cad5b9193a4ad6a812b55839217dab413a76a24839f27d909214ac94e94cb4c8c8fb2927dc4c7d9823dd133ed5b193144ea5e5bbd4ba11756bec7d98b1315a62983192327dbd50e4546d224a28fac14a88ea228911162c548cb05d28d13a305ea305d2464fb23ae91daa19f64751174a751249ce90348a289889029d1d21eae944e2e3a5f68d628912231508ba12c588a252aab24a898810fa991054d62a8d355d207d4fc1489be420e6344cfa56a644c907408e99387f20626d52088d22a8490b20e8d82a644851983b552a42c8aa2e53e4efb07d4c9156a94f7cc944ca0a7c9153e5ab1311a2360a6ac650ea1)
(k 9 15 0x3b455c4485a0e15afb2562a156950ef5596ead316235922a3b60e4661e1da53cc42acf62ad3f2507b235564f94e27ddb1988d2c92a0e8ccbc8c82356f293561e13e46ade22e91662cc83adcab07f5596e83a841430f55c65ee1665b957111662351955850d3c4bc644ba66d15bc3dd31d03f69e87508a7244509f6875687f1051f2475830f3ea9c0d182cbe5a25d2220b270a1344df0b314fab30fe4b52f4b83fa1d421fdf625c37a461ead4c85687ca846a9f2ad3f9113e58a0be61182d146d3c15a7f93a1e1bd0fa5a4557130fd55848a7c4aaad8a3b43ec942ac918e9233eba4a08a0ba63ac54c8ab16e43cab48acc18a74a656612274c3d6e1a34d4c468a269155c9c5b8b743a5d3a07f5b956e912b5b895a32b728c1441d6e25d0e39a042dce620eb73e90ef909bba63a3bc748feb723a3ecef41e82bb3ea654228212187bbd1334aac9f21e4dc39c8448c4d56174874fbe44f956ed11321eaa48513558c52827d69890c1c39c9448935a8c4e1e0e355242f9505357d89a9e44de6a3be828750a6444c5d92e794c93e20e25c9987c852f3987b4bc55c4d2214f93bec4fa5f1943b555b090f97d9a6469762436b4d48b9f687be55a21e21e1ae2f2146ab48e91a41da69d5b877a7422e85cd53aa6862c3d0b60a0429e87a25824891329cd14ec741ad5a51c535312892335205f6204915390b44d0f68a344690f45d8242d1316e46c5c90a270f56be556f5))))
(br 123
(br 135
(k 9 15 0x30e4b111417594b191863ad1330d2e286eb4ed6f21099c763209159c764a989470c5495193e66a98d2e26ab1664d890be47498b1d8990515b211495058b1d1418ec95d63e47d16a59bad923e51d23b135588c9d35d11ad10639788d4d4fd464dea70e92bb19345668f528a5a9c495524652e8b1114752527444aacfeb361cdc1f2ad899139e8eb44da206534586b33ae4a0b7a5bac75c7c296262dca5275d613ab72963ab38c8a912e468b761a74325527e8529e4c914c52a6d6e7d15d8c8c3295fa9509ec654a5b8b746b444d96e4688c9cd4aad988b315e30536ab11a85868a635d2c6a7cf632a5040cf51927ab57588e91b3109da0c8f1f4d33d52addd32904c51259a3c9ba5e3a27a8ea05863acb341447d2e8394b59c756e4c51920a30e9b2113d296a7aaf5d8c9d32920e2de7a286621833d11e59d444b9172e88ba5c9f318c898aa4b726ca174c754ab9031c7c90c4e7a14e44b0c25d527eae48b9137cab6621fc50aa64a054c752eb90eb9289790abdd2d5)
(br 140
(k 9 13 0x9321c5b186528a55c852cac5cacd6e83052e62ab2e6265051d3248ea9445a06c39b8e923aa110261972c117307064d15293991d558ed4757331a79bc61850966ed5c8b92cd4a0e64eb0c4ea954e2e475b2459a524e972c3252285024e8a15ca952f2f0a559875a74b3618730876191d52cdc52903619bd4e3aca2a94ad8691d5661536381b0d2e2069b20c988ed5c9172cd8628b5b8ea5c4a6626f5bc7c2dd2e23a55876c4d9291598ab09d889da46a3ab7122c99884c45aace9f1d0972ce3ab70ab988b74b8b72ad66ed5c8b908d8badc5b9665156ac97588bcf4459da68d941be529aa8e7b16a4ad6e8d24e285d72f12d5745a9db5189a8b0b11f4bea2a58e90a940a62b90da408b945a869f1d52a3c95888a83454762e22e0e4cd2b45dd6304235822d52e810952a5d625474a35822449559ca47588fc5d2e20d669d61875a444f60e2c34b75a741666548ca43f5123f5223acc1224653151a4ed159225460ba411b176094330d1442e8612e46d75d222430d2b4323ae9a2a049e88d4a87b42ec216a8124461a2a3c16d129d52842eb63a54a609dc316932b23a60852d3d1d7486091d52d3d425151d25c85a3aa547c5d56af)
(k 9 14 0x2cdda74abe2729226285f32506f18aaf23e261ab515260f1d1a24760e252af08d47c4dd223a8f09d6188ea3d6e55abe4b1109d2e5117487c8b98ec0c749a3118f8a2b14a91667cc2c47875c9d3b1103fb0d667cc0e4a314d12428ea74474fad51aab9838b340c9385cace9f0b1f31708ecae164c62ee955d0489a3a21c899bc3f51d21c6f4bae5aa06acc626fd227210c13791f1d52856c4c182ed89ca46a840cff0b61c94619aa7c92783c84486262960f1d0e9438e952840e4a749fd87115a8166509fc2cd728f92c2c2456630e064751e0a547c75d31126214298ab4c57c83e5665b47830d665b3fc4d573715e5b868adc9bb0cd55488f91e6acc45bb454a44c7c99468a2e7322ed5568a5167371168b91312144d1d45876c9cc70757b554221c88b0c2656644e3e74ca44458a132af929a2810eb3a6223b474c46268f15a474a5509d2d55a823c53ceeaf92c443e55e74c5c2854a22f5f988a52447f59c4d572d0c5619d698a061f4890c39bb16220af2ddd72118b11839214b4123357ea5aa12427c8f9388d53e43d9aa7ca85fb3d0afa9e3e47cc47e8872bc2ad123e69e8f88b1626c91721ab1d18250cf4d10b78e85b65ea52de42b9838d528ac30b78ea846187cb054a18225d6a52d45124747ca95433d08d5285395225d4a7361b443792e2749b0de97619215284f52ec31661bd2f415bae63f05)))
(br 119
(br 116
(k 8 14 0x2bcb913a2e4af55ca49395e8d094c564e991450b34564f0f57825e7b0f0a13ec5572d524e49c93d349eb561e5150f8590324ea2881a1f3149eba27681a4e831f6af9eca451d3342d5e4e8819eb56323045c93d6a88f2e4d57dc9c4a61e4a4d57dcc62aa5099598b74d8b749c6996f452ad5e43c2bab787ced4515e3d8d14f96a0faaf46c9d4b1123223e9ba5cd349e221664badc4b919234a139966a50975b846add4b2914114b3d918578e699294d1a1a6eab04f52e81174a557b54204a51f53128921328ab10a3e93d40a5e821ab4150ae61f1d025e1eb9137509374badc22b176984bcde1eab8e8c50989e56e9d2d48e88192f374eaae2216e59cdc8eaac0b3aacde229d4c82d5a2157213466b3d2229d04bd2f21173277d91749d2f6992149e1e34d33445279bd342e44b94337878b94dda64dd458cc754b09)
(br 67
(k 9 15 0x8891141e626b22a233177e91583ae4235418b835a94c983bd45647d9786b26aa0a862f090a13ee324844c5da6ac660e8a9373ee13332329d8fd27290c1d11456461f721233458f91514f85a128ca0e8aa0c7ec8cfb999194cc14c577d9ea2833d1431984c5c528a14e972495216ac1e96af0a15c95a5a941283094451521288a2aa3d2d561926aacc84ad45ac9e8ad286836384aacfe5cd6b2224250739cec4660e35476ae62a889495349dcf4569565cd06136322a8c868d661288d2d2e55447e4b4111592a0e0a199c55f75925a91848bb43db24d58c8810fe917d92341c84cec55c96833d10791907494a1a0a32535157dc8442507356674b57c9c8b9178484ce122251988c9ca3a67171114e9276ac1d5e0d552c64939217ac1c9d88941ca593c4476a0e52c256a45cfd2128390745445c93a6c265ea504f663154860e45dfad55cb4c51d564dd4747d335284cacc6aab488a32a5938fd0d3458fa76c549490b528b56ac657249494c2c55c54282b522edf197a8a0c65292b30b04fcdd41ac8d316a55d067b27142648a55accc2956a64cbe1303)
(br 74
(k 8 15 0x3549f12eab09755a6c69850bb53e1f6ad2d4b34c82052eb507d9491eb364840d0f39cdc69c5d2703ccf5112629eca61e9755c2425d569488a966ab167294c84b91eb5087c9d1eb31092830f42d2eab64bd4464fb093a85762852e9f12eab7688ba5228662fd07725dfa25c8b9e89776c6434e0e2634d4f61f216aae434ca13991134491938c11830334c698fb5caed3e1193248d24ce68b0ce4590b244e70f3b9434ad2f47d0b26c76c9c2ed026a921425195ccec6a8530f73b5ca7ca2a1642d362e6766f13110e1e85aac85a5e2e4d55093750c345726acf61e3048125e85ae4d59d92d2ea516694911274b94f8770c588a241ccaf151da88a5d5642c90a228cd148c897859193d51b291214451a85aad4a092c9e428cc3c90c2c286324cc6991b4590c1daaaf)
(br 60
(k 8 15 0x4c93eb30fe15b3d4baac2849d5b9569b25243e4225e2234cbb2dc978c8354ab56a5c5095a9f938b7274ab98a940730af372752ead2cd322d43eacd922b53e41d152ec1ce9703036a6c91282739ba530f15a4e8c99e87d1ce96975b87340c8bb4d271a243d5a97558989f45b956a125e8587b42d56ad52c241dc849a297558972ccc11669b8731827715a9755d0411627a5d5a25d67294c8b30c13b90945d2eab6485d956771824093a45d0b55a5d4af504b93f3510b41e421b6134d13efd408a6cc4849ec3ec35927094bcbc2ec9790c2c8792725cf62b456d647dd362a9f5290740ca0c2425d2612f2740d3f2f156282975b893c251522f194fd2dda252fd2c224d4fa0c5493850bf44bbb69625c59d067b191174bc85aab9)
(k 9 14 0x769aaad0817a86a956b52b55e11d55a043e902d55ca5c59d574dd562b4b55b8b56a9929b0af6a89b0f6af649273d425e1e9b24a7dabd562d476902971313eb256e9d07d2b6b0956ad8484ea244a5f6699927d08bbee526aab55e2cd0716e4e9570f7aa642ae1e5d8d5106d332444ad444aad5e274d11aa7d1aaad2321aa7d5aae52e1f45ac743ec2d6ea50a5325762d4b32ecfe2cca90b59392769a951e2628c9ea8d15ad34f8ad11956a942955b0923a8c8a584ae447a523049d23cb952bd52e16e9d1294bab45696a7d15a4e93e23a68c3d5643c7d2cd32f51764f839c3cbb5b86a9f4126d37d9093ed566aab52ea513e0811f6825ac745ab547d96aa54bae4205aa558ad5b85052eb94f8a2ab4f54682cc9756ca53220e6a8e74b24683c9c50dea4d63245d093ee7a974e83ed1a6aab444c6455bd54aaf90974295762ecfe2d4b91a6a54785da342e64ea14f88c9a2a51193456b090c92756611ec92956af513e465aa212d124ea5c654ab94b85996e49d56204d15ac2412381aad0213ab32dcd312381aac424ba40e3ab54c855c5d92f504653e5bbb47eb552e34d2740d56b90c9949aa41d1545c69c25ea2acb52ecd344860c6481aacb534d721275a9a70912f4bc0da2a59e8b32dcb50975a9565b9cc4e9074cbd45ba4e52cfb5d9a635455bd45b93a55b44a14ba9427d02284b534c8ca1285a5d4a6aae6426b)))))
(br 131
(br 106
(k 9 14 0x8fa548e88912f7590e718c8a50d71d50ad41db191f5d642c97a131923e3fc9d0eb32321368c91769a950f98876a964e4c469d045147da0a2f212828b8ed2965f197589b1fc4c5a68ccbc93a330f84ab48489b262d39091934c465f624f3d47542811f65085f5d92185a9493827c9ece9590950642939783b4a8c5e7b19232a0c54a0c146996aa0c863e27b1923aa987ae42965e998425f67f25e4894a9793859c642a4df0523eb5758485058f8a597a5c2366224e8ccbe12fb5d91d4248ea4f210fa4d9094c50e4841ce5f3152aec45d2f52a2a4be12424eb116a590ab5a61d63e94a8b05291b31bd849bac2788d2e9f4a590ab449cfa52ace1ea710e11976a85d6143195292721c8c92ea526c42493c861e5048d284790be52a5e32eb568a525c296320fa44a96628d5d8791da8ea84a90f28b1261da7927a569da718c952971f623a3689576c652ebb5ca7c1f592274b91f60a3241f573050814e97207b9194b1934d5a42c4bc9ca5b4cfb2127892b4c27a9d234e225c915c84191b2156c7c5c89756acc2d4c9416922464a12f27122d39e9f4ba16a5cc852520b0b2964bc9cd315a274b222e978f967194392514169c24a491f13d5cc9e8305282408538de8ba063e59c642364e5051f0de41ace3224e073a39668b5527a7d125a2a4f1f69c852a2749e9f4378fe52cf71311769876ae4468c2a58c853296b318e4e8724e96a4a18d0b0e631c9e423b449dda96a7aa58ca5542af)
(br 92
(k 7 11 0x2168ccbc43c82c7cf643d1f8e83e8baa92a2458a2bec82b44be47542d3978ed3ec8ca0b1f85a948ca1634d0f2863a12e50a97197693d3b49d11f49e7a7d09d6987d57c2c2045da089768c760ab7121454f250a3212e5d8e893bec8aa4a43892c2d2aa11274b9d625ca19e849a2efb10e4aa869719769210de4cd4a2ecf4a09a31d266465d62864eed2429d22a285619c8d14ce422a43c8bab7a09f60a9f)
(br 78
(k 8 12 0x4dcf4d123af511f6494b19047cf569c8443eab114cab443cf54cacc425f6505114861e3acf5475a62321ac35b4da2b5528a542488843cbc7b84b1592a724284a227690314a24433a94f32721e41bac3e9d6975998a9f12e475a614a75c448793f093c849d23819fd1f438eb475198287ad7cd31054766eeb47c49d2e75a7c3d682564849eb414766f0f90adc9c83da5f3d1924650e82ce6a249484c5e8218a5064b6745e220fb84a3a8c91982d444191a3d4c54650341246628d3929178cc468a3b4c9043a84c5649277dc246492f44ddb190c54669669c444bd199c8fb2845067a7d93c16c2254899ea50a1c1f59229d4a2353f270fb14a83998b7a58b3c9c97d2da64f1f6515a643c2d48d1f68ad35b850c25923d519529cc464a16488d1ec874c91f42d3e21c735ba5e42af)
(k 9 15 0xb511f568414ed93bec4451d6282ec851156b4d4e096a56aab54141f64288b4c2b6b249ed676bed5e991822171f4bd5a2d51923ad35387d9a6951f669ab44758288c655ea51ea45d5a688a52363229e57d2c938afa5c856a29e57d2c7ccf447d323454b216982354ad182adc46576548992956a0ed7d91d69a64699a220a8d23f1d8ca954e25cfb34c4492ab507ca25a62351d8ca955e232a512a4b91abb11f968ed7da0a47632254d146b0446b153e2bc474af5a94b190f95abd443a0ad1057d2d6ac55ba043d4a15a90b59884cbd0f0de735687a8609bc9ea04fab52cd9215269a3285cbd0f14787a5e85a054a23ad3206759bc5098a446067f0f93e95a46a3b0f0ed4f521a092143c828c59e89b90a266f21df20e70f2130310240d0ed3978f546b248ea5e4648e9a646ad502a55389740ceb15a50850c94a0c24f94767a82850bae427f24aa6919504f99e88d1eaf91665096b56cfb412b71d908d182c3d6e12e7d284254d152b0450b153f37))))
(br 135
(br 106
(k 9 14 0x50bac3c942a50909e54a34ca124e790be52c6490c7dd6ad0a53e852cf52a5452512b31448958cb0c1e6323f5223a552b9098c855a5042e4eb27ad4388a0a42b3a1b0e7a15a5c9e423f317ea12957d8fb2871717256cc45cd048494a1422ce833d5c9e40ba49ab5d66194a1665d263172b573211d6528fd22f3d5c88f967215048f8b3a3cc586958c899424466124f496a7aa0c65d6b509bc2cee2d67ab974a5c464649573114290a627f166eb899310fb2518652c640de7d29642ad27889ab4234c94488d56cc45a912244eb56c94262ad7584b8e29d61898a254b192e8ad1f4eb244908d33f662284978ca947ea429289732490a36620fd989cc9085d1847198a5e32c34a8a11bca514a4f49ec65d6b574a9c1725d9e882d052948494a433d4a849e43552433d89921122276425d0eb90a564a1025991e899093ad152951f14ab390974a093d52dd6598a127b2152a56320ff430eba3a2624b85a19dc4f8de52a2b4f1023f84cc55a627c992045a942a593cf4475424e8694689ebad02103554753d52c65d2af)
(br 148
(k 9 15 0xc12a4b324e7e8c32aca5a4852bf67a950692058623e9b1fb3d52ae44c931528a58f89b23455a94aa87da4a6626ad14a09954a2c3a9564cace26132528c32960b1f166549565287d2b53d4cc4c9e1525594b274ab44574ad528b92945c94ac33c91749cc923e7587523662c30f6468c19798685a952a04ed1d862748123d4a8b186b389c64234b926d5626ca4a3a8d42d4ae912d18a7d274ad898ad24e628c57d8998fcf44893a559332514a89c64ba49c40a929e90b52bec9394a61c7c61c944b9863047ea228f3ed1f2cd0b52c652a2348108d609dcada9f171668a89b75a648b8ee304912047d34e7a1dcb345e32a574abc4d8f9235222128f92189ab44758a44d5b490f956839be58b3d226d11d72511d8a93726cd175ba53244c7da273d4942551348c641224dcf52a4e8fa46cc5921a67e91a95156ad12b191193d85d8e91ad112727b193da3a46ba54a13a3eacd050992046f4294a14a851947112e814e86526c529933d3e93c7ea4a8c89923481629e4102529933d938c962a3249519232a57e8d14c4eb46a5586a7172759862e42cd3ac33aca58c8b93ac488eb2e682989a45994ac3262f99ea4214a59b460a3450b2343149d59c749b12eaf0fa25d3ab903ead44653d4dd2e5a9253ca74d21374ba763a2744dcc44593752cef1946bac2d4794e917484d19e88129e8b29e77468d153d3b8584bb446895d29f1748903191a28d8ea95d2b7)
(br 155
(br 79
(k 7 12 0x1f440ae48ca5a93a947c98252a6c5ca76234464f54e972976187d0f56093ac3294b99097449d224d840b05ea1eac10972ce6a88a7586305721128c9ea9d1214649eb9529e4609323d5f23f460a044c69ab95289b30ca514a61a5e2295266449864d9a2505730516e3e81bd5640c741e53a55c4522102459348f183055c9194445b9531d222a6c9ca68a6ade7a14e3bb063a810fa3b88359a7485ae54ae9)
(k 9 14 0x478deb31d2505211cc8f7aad4398f526a90bacaead13d1d7190e65051ef55a93d46566c907323dd24652f42c68a2f1d5c931445191d24793b651532f23474a3f1d1f8e91d28f20447616b937a9484a4221709476320fe859dc68c0c46c5c68a6295137217aa2642c7aa34468fe85c75d2ab05c9526f1fc1f3473893260a2e262a4b91355c8ff3d08f4591159c6411eb52e68232bd4ba29452ae41bd125c91168a32b33c8c920a851665c94ac12127ad35114ab0c475661f49b3d51d608734743ec4c8ea42f57c82b64282d043d642f90df1d758f513625e12305eb410e6898c17acbc48936398f540be47aa35923e426481a0862a063a34cc57cbd4599f246a3a9106491b310df1db3a069b55844e6b1906347a228d1314f62e2cc96234fd3787331be40e647ad4c6558fd18274c64df1d528631a3050892048520a90a34ce2353d3d459c652e2cd033f8f5464d1399742326f4b8a9315193986f3248d3fa541eb35315198188c9bd668b87f319e586a7186496827c911466962b430d3a63132d123aa5159618b324aeba0aca7c9e42ce828e8ad265f24f908b9099294b959b460a0f246a743e9225051d7a9729723a11f1d5cacc0fa99a09414683794246a9c3f91f5b8ebac53622486ca4451a8589d0ee4185b47aa42b6a6a34a18b9cc85a5c8b8ea95d2b7))
(k 9 14 0xe975c9c5695c4699c7a85775844e6a908314f34192bad326491f08964c944cacc92bad863451113646c8459c654aa71f6899136894174861c144c99252c8448627099e830e27351325291b217a8a58ca5c8ca0a465252127a9d741119529274652575c45d24f5190539e5d72512e4694af547e42b7064c95199e890c654a4b468c8413b1112ac953c95864f52126b19064d354f250a59e8b725d3ae984859cd459a5e2634c7f1364a99c909f2999154649ec9d2149682304f952d2144e6aa724a96a42b7064a833d9392352c59c4e6a0bb3d3a5139693527a2de86f923642977a84454ec342414ec388a5459c8464a3a14b2790c64224ad2964e53c9092252c9d2afb2824b88f314d19e84bd044792e53a44d14a92352c5293e12a2ea352e5bd0e42f527a0c526e4616e4bc8d1b417a891d042dd328b94e26da252d0c6293a52cf63ae90ee4d53d50d4b4b8a5cd54f13beaac44d0b0da464ba7eb0d2e0f524e60cf4fd26cda790f28c9753e3a47491f61a5c12e4d23dd29f03692f6b0b3a0a3dd2b78e85d141938d14ba7cb7187131414f53e4f493a3f415bba60a22ca91198b8a993a0c45a84939272389b338ee792629084dc5521ac874a3f3d8281747961d1c3c8fb2ea4c4f89b3451961c7e6a3a49347e3a4bc8fa332111990cd6169711f90a0a27d0b242989431d74add4ab9))))
(br 139
(br 87
(br 116
(k 7 12 0x1ab0911b110eb4c91a42446b055741097226ab88cb4274ab8e8973ae222670b1d711468468899ea8d55cd51d23a93ca54a4248ea7aa53adab1923a4569e4ac4ebae224ad3d84b4c94860ca48acd51a4d52945532455212960e6a793ca54afb)
(k 9 15 0x50be4859f2991457585b8588f7cb2423d92252f54652ec316a3e542d508f3568e85aac2b491a5af52948cb0d2e22d6a08f7a98b5114f3ea3262ce4759128c8fd1f5ea22c8f2758b4509d408c61f48f354e23e58b3d1ab4b6490b5592515614af55a8d53b49aa96334323214a9d4191934d131f1724495a23230dea814e84ea7a8913af528aad4cbec7d97224efb9e89f2743ada664a664a2dc4ba64a57a9f6424f1f2324d39284c94ab50c52351ec97a84b98a25d1f098c8f507360c9df628634cfb25097224a584c643ac732ec8ca5e8b1f09ea334ba284c94b4b2968d7a84f94b3d4964efb90845ad452e4a23c4498a9d112eda288f96860b0cd53e67ac90a2bacf97a88b23e328d1927e89d2948d5686192d4a592712524a4f9a2a35ea0a52da3e325ca5c1524698b4b4491eab899745c8f91f67a1f33d509233e58a3150b2266284bbf67b2d27b238f94f115a784c95a52aee7b2724e5c98a454f99ed2df62832748c34daa5c9b40ab88b16963251169a2431696225a6f916e2858a69bae4a11ac91924e9412949724767949f4a585b91b4b648a0ad5568f16a24696a827ca04c155846a4592c507131490a3696fb7a897bac85a5ea52965049f236467588d60b145061244e163adaaa11d71f093a969ead89711aa5a5bee328714596a46698f948c11ac5889ab2d898d51f252e2242d32b518a2231593aac769326a850b55f2d3928f948c53cf947cb47e88146d05ea3b476c85410f54f68af90f92967a295eb297d8c10ea758fb608fd24485b054b290c389c4427a9f9192e75885aac46a5f2952bb44b8eb47a3e50b563295))
(k 9 14 0x1922956b4b2ac204996094a30d1efb16a64a2c17dea236260e68f619131eafb14b191868f93a5c4dd19529864951926e4c53797bd5923148d0c39b87aa3682296328f55c0c3e47d4243e48d47bd592324fb4654a15f98a4ac906f52c644653152bedaabb046a94d55a85a94247c8f46a9446b0c2d51ed58cbac2fa3a3e4649ab2f849311312851d8c9d34f09ec25d2354fb8ccbc3991a6a8e98ec7d4a47dd6d312e1eaf93988e972e9758e91eabb2122171952a2a7ca6242dd2d3a78325867cc9475c64a5a065d9d64dc469f34b7a8a58ca1c5592e8e8b532497618c9285f33d0b54664e465154c60614b8ca6e8d7587aa3421b0d1d42d2ee947846ba4bb11d528a55cb4c619413e4c398a3a978fadc2e4c321e322e484ba484c6450e827493d7da33274b8b9424a1a6e30e964f49ed05ea4c484a233774aac5c8a1928a5424b9748315573d29a9eba5eb2329e6193584a3a4742e4c19aa942854ad59e9354448893aa5355d319818fb10e8f03c8fb4392b1952b54508978c9277dae57603a56e9d354ab93a448cc24465764e9190f2ad6aa95a6514d524a3a63f2315ad314a2a2a0d7d57285aa74a961433306b3a52e50d6e1223ce988c65d69f))
(br 143
(k 9 15 0x2d51948c23289aa4bac90d574b4c5a91a44d92414a2a9482b55a6216953a41bd9291c4c22495a293a648b511a5092a6f6a93d464d5274b94fc16ae672ce1a7113ec6ac5642232295a71113e52bedd20b32b8f6fb89850b24508b574a94294d569a7c6a9726084a9cc95a3d4a304d52e53e4782c9c324ae34cde20ab524282893a8b0574a649388cc45d6c3958d506a9bc754a86f1d632c315215b134850538a65664643a6221fb3d828c33b6329d20ad50ed8c9413b60ab94fa5c829d6415f23f51544488d05233ec4687d8ec3891a89938a12e53d2a2889f2897ec16ce2c6fb0fb42cfd4a8c96295a244a58cca4b920a8c91550906415193f52ed559852a0c20c978c8a2a247d82a74465da282ed1f60ab920ad54fa1c2d4c98893307352c9e0a07eaee2650606c912947607191aa44d1d515763048eb566681c14de044d56264be06c9207191455794a25745ab8c32964e23a59e8ac381c152e09788839b0ca582c9c59bac64a624c4f9528f975987039b91926289aec5155f330d59a831cf4ad9481927f9e88d285d2d58a8508c1a2850accfa4a54b3d829053b4c935459a9633277d8eb1154155ec908aabe0ad50d54d9d69f14582a06444749a3054692f3a5058e84f51933aed3e103193f5aaa569a9c4a5fa49c7ccc42d5867ca1e0615a68c445da4e464b94b8a569c2e424651d294918a2a956a4b8af0d1a6919a2a95a71113127a20ebaa594c0dd20c34b8a959d142cd531d29409f8ca964e8ea844555e152976189f30c4751ea113d93a6627e8a8152ba425e3a25d8623b0311d81a5c5351d47b4d4ad114a106a545468c8e06578a5275a607da093eed05b93b0c8e93ed14bae60ab7)
(br 147
(br 87
(k 9 16 0x1090c92ad124ac44133115a8d564acc355a66488712d889da9555c5434cc98584c92952b4c4c94ab527a90aac9e94d4a65ec984bd435476c452a186c9294d53b5099e8ed2944eb24d59781ddab23908a523476a542349d388972757227d122ac5a986295da474a94f4322a8f10e539aa35656184ed4fa845a9862954eb382c644a54f438f54965e29292d36420b52869a810aaab53d9495591a6491966c9016652f52b4a14392aa5849291927694b3d0b36494a91cbc649db218c894972b32536717229446d9e529515a5c96755c862a040d853eb91825844e95691d44c14487b2ac9f50cf4294ee274b92953e27d762cca553c660afb2223ed0544532529aa18a8d25ca58b34b87b7dca4b90eeab6089d294318ae9902b519769dcc68d0ee1ea99948ed5bd3a5c9ecab07f90942d5918a504c95ab34b99246ca4b9256ab0ad46942d58ac4c4ad3d2860a3ee324662216a94b0c5a887948974ea64a513a21d421dc874bb556642c52bec4088d6191d2348152c158216ad311a52bec4094a6ac242956a69c444ea9e11a7713a89a1840a74d59e8b730cd595c169a06d50a948d06d50a642327352ca4b912e6990550b562ae9)
(k 8 12 0x44474c2c8c852b4dd305050ace6e26e2cd93099e89bc94f590a0a213232161a29788cdc948b33ae6e12f093ad3b05749fc88a2a858a6a3b090798cc469614a81c644b94a59c248ec567a29452853bae3a2beeb25d8719829410a18ec249b8a5455a70b11a5292e5a89d26498a568ca95a711166758a516a4c94ac39e859c7632234c32c2a2c2e570574a3c4b84eb4c296229ec64f21ea8ca74b9908137509a74d52a3b0914a2966f0b097234a5b78d3478d34653b11748a523c5287925cfa9d12eb913a6194a274975cc660a9f))
(k 0 0 0x0)))))))))
(br 97
(br 123
(br 95
(k 9 16 0xf5156952d48ea5286aa42ae2250d010c71f15f93bee0a47453c9c4e8ea409c45398c809d28d13582a3a4b622a98b8234c99093580c5c5c9f62a6030523e74c742045495c48a763e74c469a89093bee0a49d214d46a8a2a74d59abee2e1db354b51d086c462729113434152757ebec4f45cbf45cc369743949439ac5ed221b051d286c44688b75c929868b52e5d27ac5c9b929445d20ef2786868c15294763f031da13a5cc7e0a4d45cbf439a362efba6a5c2d446b261a2a4fd0b92a5fb1b29b032ae0c69d2e454cfd494eaa92ae8e116512d42247128aa44d8933aae455b26bf138e84ebf41ecd199c345196a1466322d3a0c68925d722e495225571323ab0a9a2829d282b992c0dda112b521a8d25444a74225525a8734a88918c8f889a59453b4d1521f56a1ed2a4cd1a40c23666a397d3b2913a4aaae221d4215464a844cd5274e98c5397225d6a09325ceb35355114e9c417c974eadc17c896494e5a9561031cce26897c38a5c53a253a8d09d3484ba742fc342fc74ea2368697d1a07d94a368697d92a98bcc41229d14d4a52298aa61a058652815a89398d3b0d76898a549d20274a1a5a92a4351f4ed348ca4a51e6249e868fca62209baa4e64dd274e973190a92764f010854e972445530d82bac1f6621471f4a83e92a1f5ab3129615f3ea6e07254056a1294ac7c8da273125a4c5114a88bc6d373ec9498c0552f9)
(br 135
(k 9 13 0x2274f50c99a96132b5266ab29536d71314a69617321a1a5c8690d34652434494cad526729afa9c89844aac9b8d8a7a594714f2f1373728e0de519b95e4c498a24fea90893f96e850c14c54e44d3757d2ef663105a18809f488d0c82a22d7529111728d8a1a25ab01434f5a68d744d1b13a8d86bcce531109d3892a44b566211988a0b4375894aa44a67a324a92d663131316ac05f28b2524e88cca50da589d2e4ab51e261fcb50f53fb26361a2a7c6c5c89d2e60286a5f43829292ac62a6244c6df24654328e51d4f54a971b8884487f0f273a789968c942534f4e84bcde3b191413465a9abd616b3131388a53e87d498a5418d54344cca1cd5524347da1b29a5a0c1f5433ed4a7c9cd5e29f294bd4d42c4365e4650d94d2c98a0a4c5aa4c61b434b88cca50d129a5898c36869714f8d9679988ca9486d3492a32eba595910b31a19cd4f17)
(br 87
(br 125
(k 8 12 0x92ca4939273465f0d12f3b92f59c64274eb43475c665e16652c64599830d9385298244a3268d4c52899254ca0e3194053ab38fc140de16c7397a5c68a3274a94ee4bd4f2524d4ed92cdcad876a549d265292965e4966e7359c2c11b410e22a5d642d193f471235832940848a74ab2864a696ada5c4e929a5bae6a4648ca52eb12246b05921025b102559dc4e902559ac2f892559411248ca425d4ea0c56c4abf48c9a2a91ea8da08fd4654e2ac7e91b29749cd4b17)
(k 9 16 0x86c5d1f22343222949434ddeb0b1da1a238ca4889da650de9aa06d3131014962207752c062e86892a2ef51ea86cb46294b37858869d27726b2d89aac4962249d1f45e0224a94bd61624a869ea62a047111f4c92a528b3296de611125990152c9ca1897a86f585961446269796893ba48e8c176a230d23a314e9889f3130c23a52e25c74a4b3559c2e6e11d3b6a21d329609f3130c19485b9c4816a8c18e881305db0d1f22053506b3a66aa58bc04929d245d2f099bae1a92add27117a1b16c218a3e94b0118b250fa4694ae9a7c4696b504ec458a222598897cb162630494c5c8e9172ce5a2ce530b7a8949298b84a6d277858915851189a5c4455242d3252d22b30654c92222e65468912262c32794a16993eb061ac904ba443a52e812ccc1899d647d274dc6089d899d6870694a8fd528b33ad3a2944ab04eb46ca4529821d27754e26ab88825d671316620d4b4311f86badda156434ab4a52e529dc25c831ce6e43891254a527652b385935444c923a689fa10246ba494a6b43b4a5c4a897255023a88ea6ae94351ac111f4e939297294461aeb0a1a3e74a0c8d3988d1d29707717dd20d63e8340805dbe966868fa0d3a5f4a78eee955a962f190b329452b04f92267a195a209d8bc7cb30892754a2948d2768b43046aa4c19b9432cd3aeb8c8559ab331822354a24eb34e8976ad0e0234485a5c4e95247d3268a16b30a29951a4ab0499bae1b05))
(br 143
(k 9 17 0x41acc819bc40d6a20a759f3373ec3b4c9988b53243ecddf303518889da64a5488a069b9f6505214450182a75667f0c9818ed1464d983055c888cc4435da52e22eb262448893060a2634b889f3531d6a5875d2d3a51c5c44a6228c9b60876a6df3035a88322276ad4429223ecfec9080a1a62ad622315929959a1c4c44ea96a681a2e12ac11a2992744053aa523268a9a52a34529be0a414829da651aa76852d160a891454094a2960a3addb197d8f92bf311f23f8dec520a27662105609961a1ed173e58b610f94a8f9409314e8c13e4cb3d0d520a7c98c7f9ea62890871bc8148952294891ed3b1964a9c52862a64a5a7441a9457d4181a6d6a2744eb1459c3519648a9274f920268972a50834c93ab382adc7d90522223499254d12d42eaa4a582d44b725a82be48ea1a828ea254c57ca324fa98254e68720a8c9a48698a68a64828ca868ed8c9a27525a2e60a8cb5c465da2c2609a2658289d88a25661458cbad532c27da5b132a241439c668b43111436c25b51d8c94f29f6194864c64d11525b94b61968f914e54b245c5faa52de7b4b07d254e63a86a972a2d6c8cd0cbea314e5a9720d52fa9d1a2e58a1cc7523289a0552898b8f91f29896194d2c9e8f932937411dafb23a44b25191aa464a9ae6823547d2e6c2608a0d356168c160697)
(br 151
(k 9 15 0x1bca9294b709d9894aa714e16e9d5985ca95ae14e5b966990b75ca9459a7416e53a74d5a19ae8d1ae6f808c186c143b94652ca9459315cc49902465db5f4dc20701466be9bcd46f04f889da40462c35323ac88cc53b4b43837a2c9909ea5a74a55b90b2824360aafc9c888b38d8b385aa42549d59a63033fad4629295987310e9d988a4a631d1670b7a9610a5abea9274be94cc4519434654ec12e64c6be0fe549337314576d7ec224c952449921848a9c54922b7a5ace1ac9077518a920a262a9214ee81a8c648d1255da25490a029d82accfe274a689d9891975ad47687f1cd9246d0d1cd32b3438812628d0be4490d46582c904ec64bea514a4484ed14be46465a8c1486a32ed19245d1252b554efb016a5b9669996a6f117493147496c2dea2971725b1102766b210a54e9aa5cc5e87058085edeb291722e60b211aa409a23d6521ccd513cea2529324280a046acd4468f554a94bf177d95f193171f6485934d0c1a2a7b050c132896a4432d66c20b748d84c19e9ea3243abee632920ad1868ed44475953054340ea8e9c511549832922e538955988b9352954895529cc29496a7b298b9da8691145d8a8ea04598ea225164e4529617a90db6a3b4b22c47652b32f94322c6bd2c9e9d085a96528e8fb3adda14a5f0a5a1a2ca1966b782ae63297)
(k 9 16 0x4e94b171db1b0e952983291822354a5989ac5e03052362ce2626d35466061da82a2294c6c7cc4c3e49d62c5e96127175bad452a164c4a58d881a971742dea2cc4a696afa9e26c9094aa48ca962e41459c661683166fb25264a0a514b94a6321733181846ad440ae49a84cbd652a91724689d2e552a57d8908f514ae994bec52a531985896a949aad490a74388fb6894313ab38c92d235d32989a5c94a0a466062530d4143048b8ea524360a81cde6621b0514efb8d82e4b0ad662485191a28cca54aed1223f52e4644889744aac929aab5326631d18a137313156a31454cc592f98981fb31304ed8ca0b330fb40dda0d78c88b80a94c182852953017cc6c26ee98e874c7529528c916a10b1d55b15f313094a5c7a9f692d34f93b855c951981c2e9e6f2063d45ca523a448acd5725858c90f9809d2ab8d81f2a9379571b1da888ab59c4e5a0e960855c44ed59844556c57cc4c748f9818e909155c95670b9b809559ca626ed0b39482fd3476ace430b7d9291a217573211671b054d4e370182859ca42153990c142ce53030fb1f675bb61a24b038e8b94043b9519e899274b5306c268c360b2710d2d44c5eac98e86887798a4afb1a30d768c52d5017c832912b9166d125a9cc04609a30d82c6c2cc98ad42456698cb63a21ac10975ccb42253a5c8856089299566fb0d5988b943582b5768c5262b57cc4ebe7f))))))
(br 107
(br 135
(k 8 14 0x22cb525c1cd2653bec4c8b34e8975a898a754af504ba9d825c96a4e87c98d323ec5593b011164e956f55289913252bd455be49f2113dab9fa26462ca42258aab7cc4c479014b901908ab29c992067e93d1fb411134d8088329deaa58ba2214e3f556c50fd55a95f2790f54547ad0521529320a5a4bf652304a511a52a9e2e29b370ab98bf6221d488a65171534d0a99ea9a15252cc53d7eca45367a9682967b311532b7eaadf2950a58fa5614a44b067a48452b057286886956b52948b9164d45bcf5669d13a1fc3fa256645ae60305)
(k 9 14 0x8fa32b92ac49d2eb526a0fe47ad4972ae23012225585192f5f097a3bb5118cbf48f956f92024e58257c438b34bc7e961fca9c7d2f8d88fa5c27ac1af9fe4f050769d294932283013a4ea9721a76ad4ab21a12eb52945293ec174832a74478e94fce54180c164e254e914a8b87f59ad41129f2757212a4cacd82224c1132b35a94b0511e4faae370b08cc165e11b151297e91ac13e42e53e2e4be47a962e1154fcdc43449c660b2f4b85387b5aa3c8592920286a645294f050ee279d65e172ed173054fa5c4f8b97695f2d42c3155053eb9829fe4e16a5594a8f27c4794f294aea31024694aa716a225725385cd3cff0509d28c9f13e7f5c88f1fd6a28d4aed8dbec2a4de4f874aa4b93f94f85854d2c7ccf4e98f89504ba054a46d0d54ba41ad3e3fa3ea34688f92989c742962e57c8bd3c1c63b1f51a2608f8ba94a0a22a974a36321324694a8f0fd5291a9f040cdd8a07f32cf552f97d84069f59047a958225247a3682e914b29a4d54642532878f846cc4749eb4d23274a951f1711e898998ff5f182988ff4f26291c7d471d26e29b374793729a4ba3e9f115a843519919194356a5c9c48c88fa5cb311ea574825cfa4e90b47d4a515cd04b7a9e52c441bd4a1a45d4491d2963214e6f14f1f27c37a3c42c46cdd1ea574837cde1a23ea323e9727c8e9faa55cb060b03))
(br 117
(br 135
(k 8 14 0x3ed172bc8ca02325eab7202356322e5ea9707d52972265155796e21ac5274992e4a54b84e94a9745c9922e8d538b92dc528d55ca5c43532a727c844e9aa4648cb5572444d52943ed196aae52e13a32a7b03465015b868a652927af911913b25a5a9a18a812967b17539e493a2e09eca54d7ccdca3c5d5e27af90a99ea32d5444535f22a50d465aa7513da690da3c5d2e1196aa7a4c91b290814b93d534f246c5d4e9514e2dca78d8174fe9727ab75c895a5c1c67a95adc95a9e1b052220a97ac74f93a82a52af91531b14780a7448c34b9a691111a4652aaf16e7d88ca1ab781a744dcfe7d9f2a910246a9e521525653a0fe9d5cc060abf)
(br 139
(k 9 14 0x10513538a32fb20643452c660a3d5197da3446889195197dc7c8485cba60a09eb532449a5dea13b0513ac914a5be6e0e288a7499a5ad49747adc4c468c34345531f236464944091ef5648418fab927b0d828a514a1a27a9e57335262689ea86a344693a29438b549d9e90586aa5f606aa35d30312e64c2412aa5b248d20d1e74c14889334e60b0d14ea889ea4ca7a989728b27ad8c94d696fb206ad8c944696234c914a64c26af1f8ca7c2652e2656a253614685a952f5192c57c91f0e2434e95b98ab5047adc479c4c57ab24529aa23e47a056a2c2912759256c324e24bceb1f4bc661214e99a3c2665298337479aae9123584e2609334ae230d829410d72d24a68a3345139648a71ad03612524869a486822967219246c852fa296420c549ad024654a3d424652c52531964d2c3a5522c329628585934b56e331f0a9456b64dd29a5cd5f6af)
(k 9 14 0x12a4ea3a76c245a952f9236868a974c1492a9a7c89d1a2a77696143454ba60b03088a3a82a06a312a44505464c2af3b89d08d4653ab54390947505203114648d192415727f4b91d4445051111b013b82e5d27f4bc15520b9294992327aa764709133010a913d84a74e2505215c8d52e5d217e95c6e03051ea4691d1d3115a8f56493d82888a3aa90478fa7f92a757f035bcbc9ea5e4645ac45d22660227c25d728f0974793f0d1321fc7d26e8d5484ba3d6ae903ea7c4f53a5c9fc8fafc060a29aed2331124a8ca1b1d086a9ddafb13b0116a2e49594135a661c54f194345c8e21725db0a23014e8e91d34113a74a1b11041c453b0154c157f271922ce6e20284ad484b2484a2afb13a6a89159c650e192918ea1aa76a1c758c8c962c248c9d3011522558af94b91d4452908915262cf5f22531976bed4e40d092325a9922520baa92d4ea97252a781c744e8b509f438c69d80c448c818d3b198485ccd4506d72781bb418d2a5a8a6c0d1b0fb2954be57f1f)))
(br 125
(br 135
(k 8 11 0x464296329508cdac7ea33474aa5c5594e2d4b94bafc3f97e4c498c35014652e40452c654d07f1cc6f288bf31cc54f2f08aa9b271154acdd3e404a0bd51914a6a94946652950954a4b92269b214bc2c5f9434a4808bf98b552e46c98ca44f64298d0d4e25a8925af54f418a9725aaf1eaa74ad366ef904492aa52d8a510b213382ba555e29a8121a8c9ea172a590974a18d55c8f51fab91fa7d529e4296863547ea04a5a5890d3cf546616954b89704aaace64a4d54bd1c5aa4d7e1125fcc49893114b593c898a757e274a6a96433513da694a544a0d35ea236623f4a9236b2850c6294e6304894050dac921505357ad2d4f17)
(br 95
(k 8 13 0x6aa9caf0753b6329746c538a74bc0c13b03296af4391b2070515e81bb454be54e08d2a60b532523f5da7cd2c416a22d4a93a9f3034bc7c8a9f22449d2a48d5784a4e254a04274a64a53539a34d53e52e2151511a7e9cc29ce6a98d9354c42a6a6a58dc919fa2449d9a93c54d4b8f88153a5e07170fe2a4f613a3b8c913ad527aa6c14ed539cc768a7829fc2a4a6a9e0a7699d121fc24d474b8a70ea979783faac3fa7646d516a4e8f645503448b94bbb692244ab0970feab6a9dab90756aad4536121aa64cc46aa5e2e40d0d7694d8282ae067f91a74da0c9345124a93a8aa470513a68bb42349d3991e274d623494a9a8153c5d5f27)
(k 9 18 0x115304a518215d4b450c54359246d646a9355c89d3542fae4575287ea3341354405193f6826aa049323268cd47ea32a53e68a21a7ea04629fab9aca5c82869689352945724ece2aca53ac9c1e54a548b929444aa66a20aa91a27a9d2a542862a4ca5a6a2950a5751c6c8aa627ca96455194c50a1ea98ba66a3a489262952e4a50c52967a4653a26b4f7ea8cae3248ca9452d2c1726d22446a969f3535864d2c5b13c978fc0c3f46094b27768a9315f22a30346d27828ed3e4c11f301314769828a8c57ccf4ca26a93bb44f552f927a9a9454d4a8cf64f0544893ca4a2a4f0523693bb6321eb15304205fa21a8c9ea5f9788d204a58fa5c398609f3611833d4c464a6af527862a1444d146495246cc442a6af533c6c2e90252814ae94166e6713d3e4c465225198f84f15216d1a62a5e5f0303249939b049e234992952e19d3e19c4c94a49519649cc4ca5d1f278ba9c85919769f29483a68a974de0a464a912e2058af93b696182a688cb0652315f28128a29d2e8acd47c88d608c58ab24254e91d2812755248474c043b8e7193d51aa58b88acf51910e3bc343450e89843c04488ca68c365e2751518a929a3419089916a4694a40d352974c2c9e82ad12c1928590fac18690d4a63225c8912e8aa54a514a3ab05a2ed0ee2ad3e20268cd4749a3093f877224d10a5b1d85370d14066b4f858868894e8cb6727a86832a645d3256660d454e29b5f5dcaf8c943acc9f8fc149190d344919834110d4652e52d8329409150912363229e1ac10b28964923454234fd16a6b80a424a5d35b9a8ad94f190d7012ce3ab4412652e952c5e4eaf)))
(br 95
(k 9 16 0x7688f88c948bc043263a3b61280c7c2d622e905752e524653d4d62e23274c5cb0ca43ec466e444a4c351d12940a9e5e47443486c765e9b8e90e70d939fc938e9436528b91aa7202868a09a545828691d3459495113a5aade123463b1fa6a5c26694a9ab71eb354686d1f48d2329d6489747c5acbd171412d4b98fadc94a1e2de3e23eb74d62e8d1298fa5e54e2ec98e864aa48e88999873435928d11a15d2e950ba45d1d4cd1ab524e16f2f45d37c18c911238a348ca4e515389ba1c31a9c9b95c2de5e5fb7887a2e93a26669d8892544449511aaa832714193a6a7ec7c49d725a84385f31a754e2e41fd1f3e8e29d5bcbddb3113651874a1aa39b8fd23a6a9fa9113749d22ab08d4391745a744f62e4666ea3092cd428d466e27e4ea93584ba8c1ad0e9d0434baa44eadc4c53a20ab94352e5bc3c0870d488e99a8a6a230d152e9a8cdc1ad5213a48c3557273f854a7c1ac3599d220ca674e952ab26e9b08b8ea3e9fa9f5c96a4dd17202b74e9170ee33cdd528b1318b9191524c632519ba8e66035a1d3a5496e7f0749d4874da5c23491358fe2ae7495d124ba8e3f231112229523248d2f86a45924646acd4ed0fa26e754dadd720d12e8fb0512ac921a3463a7512e5b90d87a3e4466e47d318ba3553151173ea622831f4c52a0fab70872de3e29a76cc5119ba6d6a24a9e87d98c5c445253ecdc4487ecc52a504585033d2da7ea3b313ec7d52f9)
(br 91
(k 8 13 0x10d4c52326258531868d548e0253517475ea971417a923808ed98ad49296186886d351798897265eac9068cbc68a331f4b82649d5861a265eb2f1368cc7d9221a809237a89d98cbc48d319ea324dc7d6a87119141444d19289bc452998c3c8c89b464d18484dbe4ed98c7e9647c76a2eb5119405aa7cc3e7a27b094c488899275925ac94d114d918d587c065e791175289b27c8b21a434eea91fe461724f5ab2f282949ab1f0a53563f194b86a8d546aa42365288838cbd1f6aa5c8890d91a6423e623560288a956ae90b08ba97a085c8b32c29738c7e3248d2f23f1d2a32712e91832d165f1186847cdc2e53e25d1f270ca86a562d4a929423e12999ecbc5288d548a9264fe1535108fa6d052f1f7480cb2346aa41fe5625e1a23a3ea5e3e9908b4788f4688f4ba95a305)
(k 9 14 0x9b8c19eba460c643f5ea355d24f4898f85cc7e0a1125f52a16ce31f152529aae9316329720214a8fc15d27a874a24c112a23cd574a96328d2027aa3220223632505194d5eac14787aa35199888d22319628c50a94298b3d1eafd0c12266e8c9ea316628d74aac4487d18a770c555a264a26289254c58c93120425662ab7ab24435295051914bb78a23f4faed26ef96488c8a574d0426a9d324e351051b6a3a52b048e8a9379277694ad18288d18a74a7c304a57e91a4f8f5a78fd235d3410c14088ea6a29e5f88cc51a08547aac8fa5d4b190a547a3e6884ba3c46aadd223ac111ea58cc148c8c592a624943e88d9889762bd65e102c51f4893d5194f865225198fb262ea70b32ac92893a26028cb542228992a327acdc529196aae4f2233271f288cdc3c9927aa33174a8b924f0d8285cbd45c9530d2224f519949016a84d9f54a1363f98b3d55880a32d55c9e423f31ab88cca68e18b2916a5c9527f9793718b297cc4c466166a9317c8ab88898c662e465134342a69a4c5fa6ac7e5295172346261133d05da0ae4d18f85aea31f86c152e26a98a8eab23298892a62ab4ac44a68fd31556f91924e8fa3147d274823c86f4a88cc753d1e495a3ca44f4d194cbc9885b18c92a32734a8fd3149ac051918a8c8c59abd42966a46cc4f3170c19e9110a9979bc46a95a286c154f0f)))))))
(br 106
(br 117
(br 91
(br 131
(k 8 14 0x18d3b13a50c845a8879de9324a6350bdc3a90e49d2b0c92d5ef31af877d2c970ef43e967924a86bde771108cd7cf22b3372bd5f43818d42c97bbb4142318a5284d6d3579de3bc9f3c86b2961431937ccc50c0c1026b57b4e7a0e6a10a11ad5ed390c5c5b53d16b55389315c8d322234e435516a22c7f69cc55a24d0307324e4a98ad420639a764ac914192aaa27662d33e85697341109569729715a22d525293ad3325661db3129298c7421e668bc841ad3337c641bcd33f84f2570f34d2620737091274c6498a6598e74b0e6a58b2d343c95432f15eaa9661c5114cc38ad61a12b5aa4c4f4fa1f437a154eb315e4fccd420429bd674113e50ccc12f6da09f57305)
(k 9 15 0x8ccf4465115aba40fea15396a444a11374ad3d4e9f44e91a50a9cafad5d227c50a9cb58cc145681acfaaf50a0623a8f0792867b0313a1cc5c93b03478852748d11e42c7543058c8b51a64b871445525c855e32a8ccd43058682a49d9ea3295b4c3788c90d1f3309f6988f99c248c82e47d82d7e7b0374c5c08f35a84d38ba12274b50fe43a860613350c545ac448b85090c8bd84919be7a2ec9395c146996a2765709748389174cd431d2e41c53a56c26332f04b94a4e95b0990903464486130d3c8379c4b9050d4e71a8ad49ea42a18289b8b5a19dc205421f6a21424e904b91f6833d03ed05272b1253ba568c85716a43081529220fe4d1f5426f9ec0ca184ba763295c25d30f024c9b2b697115a895a4d432861e09b92a86b528622c6345e7a45d2995c3dd225699abc8f22e2bd4225d6b2d28614254abc6f99c14b9a56a1c3e1af715a98a4a27a92a4c56d0e1e11756a348ba5c918ad4662ea107314210d1f338b8e991ad61a141444f214a5491b4112f88ad5d25710e4f511476824756b4714286a328ecce06ef))
(br 79
(k 8 12 0x15a2b62234c9dc66123ecd353c7c74a4a7d905539254345292f57ba45060ab93b8e94c52520ab94493b8c82ce3ef9059c7df33b0849e64a2563f2324a132777dcbd5b0f2322b62225cb9222ad9188cae45064688ab6060a3a0ab449e332f7dbbc34d1f414ef9e8a915271254a18c84abec7dcc42a5f72543423512234a74ac657643482a2481a0b3d27a82a43195c850c942347991c7c84c3425e1227b1f81c644f6460f325297198189ec7d4b4187d4c546fb1311da7d295f61413cc7e12d356c5c3d8d6414c93ec7dd6c7f3192d1de8c95333296848a5c455a5cced06475112233b1f6234a1568970fa76a848cbed732f03ed0573054987da228bccc0a57d943198bcf47d911568a15ccbe0641464a0b27242829df470793262229e0b3b0fa5c9923b54240cde50515938c977864c2454c9efb19250bb5418ccbd6707)
(br 139
(k 9 13 0x2d45087da8c52e26a9bdd6a8f13220471459134784151f196491320b2323c8ca8d422ed1f4188fa0b1920a7b939899470d1eee9468339f40a51bd2e3e832ae1f50d3a6967769abc26ab509ea574d5a992a91461d3333dd6aef479031cca32463bd46295a6b92ed2e1a628e3281131899a651a3444ca37da0a234a58caed4e3a46056da8895c15d28d24a83a3e27b1d2354227b05748a8c161aa923e41d721227d92896a7a9ca061a4ac8fa570974b4c22d525288b20d421da814a8a2a55131d250c151b19579bc20d033891a2a66320ca37b847c8f8c8e27304490932a0632a321ad35389ea0f1926274c444b8814453151c35de20a7d8448e2b523632a75d8f71f646a331f048a82fb3dd46ef568e910574848d451186a34164a183888ad4a186bbc2b441c7d0d141a2a860e2549d28aa1828bb1847184c644652a2c84c9115060f253e8585db2524a4f633075085366f09748a186b4d5e87)
(k 8 13 0x44567070a109eb55387f1425aa9d671f086a12b5325198f91f028566eda58a74ce0b1983abc2ccad1eeb588bbc828fe07dc14ad3fd7dee0f75697259a5c414e95a84b942711f566a715a2cd0d167073ed2e4a4e9254868b59ec154f478791d21e21d6b1121e7d9ee8385ac450e41c94c343dd5a5ac452f3b77a4c8c9197d83e942b522a8ca423ee0ab90d346612ad13d8c9273e9055cace0e4acfb1521f6ad3fc1dee0b32d4de15b412d52f071291d52efb7788cad449a06ad109569215087f938849da718c8a169acc3a525888938392104f5ac455af7050d0450c960e7d883c64496c28ca0f115a8909418cc1d0307d2cd1f5ac44a0bed5aef27a2d55a849057b85084bc7cbb59c643589528292a8566d383abd0f2f2123a56a56874ad4de4344356aa32827d8fb56886ad4de977792509784c34256571f3bd5f23))))
(br 119
(br 92
(k 9 16 0x4544ee1e69c7487c2c3f6624f60290c8c5f84ba4e1f2921e40c7497f0f8e8fd16f0d16f019187ba1e932dc5bca40ae9727c5f8f259ade1f3b20e81a032f1317ea0241c8a9d2974f84bc056f23a7a2c5592616e918a313ebf3ec760648481c541be43230b77b8a10c67d5fc760e206bf15d9d9562b46da6c8e034116e5053e13e8b11e27d165194441e164c63a16e79919d48393785a1d4215e7b0ea3de52931270f323474ea9da7c4a522508a7a768b4f8754a536b710394a1d7e1ec93a0e93050c1e5e8769ccc25e1a17f3b83881bdd5612f0d1a69994134e4f071218393d2b6025661a879790725c4492eab9188ca84a2a7301107498b3438874bc8616b512e8691549c5fc3c86ced261fa86cc48aa455610ead46c9496698c344ccd34393910f4b4b869a1c4ba4e4f199787f09f51a368199c559354fc9c3d9562ae06979188aa1c4a5d30f3de16fb23210e9720e7d93b4bc65022ac21cb781a5d222071d24f0d1235f8fbacc544cd275fa5e0b725d0739cee97195082fe4e25d278cbec93848aad238e843d3e2b031035f8872fe2a10f4b2ce3307a085197e1468749c93a5e32fb1421b5562969728e32fd17e8c96a1471924e99afd430d08b24e919fd2a7b97e266875a9234bc1e62ed0ab295ee578a523c4388793898a25eeab2bc11d4c65a6f7ba96973987ba2caf12e52890a630f5b9272b70f52d2142d5673a182dc8739a8443ad4142732bd0e4553ebf998af0809ae96971d25fa8a4045bc6c254af0fa789f2de762fd5e8b91843bf443cccaf1294b5217b91557d3c2850f311ee466171d518a32bc97242a50893b92eab22a28e622976f4b8a1838fd52a1da717)
(br 87
(k 8 15 0x14a91c662efd0ab14255d2c4ada6978bc04918d323280cce2f0726e12f21968e91d2b58c876c86470b1da50cd311186d4d5650cd30d3506031520269a962e1570113a4693250c843d956bf2324855986a56472720e28cbf8c8812a499192918690d06587a330b74899c3455a16a314a83bdc55afc1950f46616e950c7452e1a878ad43e1621686a0222ef742ed28328296a4e47e1e2dc86a3e87b190b23a88a02f7b490b3f50d22f01a69cc45e0245e1ad34b911232fd2424a95a43dd28cc2c5a87327ae9879214f633015287e94d40696872224450f2743c7490f0b5993d24e2562249c9790c344cd4b16b279e94b2971725d275fc064621e7ba5c4a896addeea913e17e7b9650f270ed8683d90f33087398f7478c92380839d1cf788d2e0f3b)
(k 9 15 0x10d9d90d438878b9522064cd035fa1c7b90e4ed295fa4d5a2fc76d2cf71f7491124c52a3ed5a6d265561317b9d2ab0c926218e0ea17b92d1ee87a85d2b7044aad9227c37aac83a076b06f2ae62fd50afe3a9104ce0ea15f93334c8d9ee935a8d331cf70f776c6d5631c9dbdc49aa71b20e285ee94ccd6e2dcb50a32fd425496b0d12a24a7688599d54635fc1c5fbf6461d27baac3253a3a4f750adc51849956a925d037bad41ee81adc7ba06ab4e8b75a899c3446646fd236919a70724699c0d42bf8ea6c48d011a68dbec91c3d071a648d42c7236875992311b97a1c3dd1e4b8d309e39ccd0f175a87bcac7d87ed7cf776c6c0c27da558f231f691c3c879ef17558fd2d50f1da7ea8487887a668525e470107387ba441a8243dd23e9074bd1750bdd6e3247bad41eeab3242a5eeb598a24978ab51c6441e422adeea10a12ac9787899c3deee98e84f849cbd2345d2ead08bba4d34387d92e69cbd26b50f2498d34f85a9f669cbd0eb307398a7a3ed5a0c31948476c452a31d4212f2345e024f531405eeab938fb0c9598735a9571b0b314274ad4ab3ece7270735582247d27cc4e94056af734c2ce1e458fd69a7c087809f44851d3ea856a1f650c65211ef1108bc861e7bc055a971019987d2b44294b39a86364650115b210832847d39ba61e07d87c045aa1ee92b49691d3b47d98a85eeb721e8387daad122367daad2a2427bc754215576c455a1fa8b09541e9690bb4fb8cb1e76a5)))
(br 123
(br 82
(k 8 13 0x4852d50c4cfb0859133ee2f394a5fa142b741e3a20f2d90ae443d6e3262e0a15bc760e4841faaf7ca86267dcf47ea5e43d6e0ad5bcb62e0c78790f3b0b549cbc20e5a2846320e1eb78389da84c9126b519317136549fa478fd87aae262b5273f5f731039d3d3d878097a3e632de96879f6bab5888a0aac85899cf56f0f8eba444cb6c5e6a9e96d1278bcf424e8f266af8baae8247c26a9cab51a18e4e7ec5df615f3d22e45cab1dc892b66a8d13b8bbf422e832565362e739886322e730855362e839dade1f01)
(br 92
(k 8 13 0x21628cab8bbf51d4142ae2e26e0b01076a6d6a508fb13b54c3c894984d9527ec751724e3f836c4dfaed558ab15a4dafca15bcc445d0523ae9436161538fc1422c4f9dc347ec5c7dc2d03439173b4fb2168ba8c94a3b035590f41442e564ed2b52e2e8310d96d4c45890a630f4162f4340d6e1f63ee5e4be570d25621a98a2d2b9dc3c7dc2d269715e4b8a0c7c45bb41cc6393cbc96921829f70b4390b4152f1275a92f49e0a4ee1e46d277d9fc54a16414fb43dfa9709b49e76bf49933116970a1a08a176afc45c3c4ac8b1f68226c42a84a91528b99c156f07)
(k 9 14 0x4392626211f173b4a786b256e2b47da2431a068f5591110788adc4c622ab157175f8276a149afc43d122fe1a74aac4b9565f9070ca55883d2d3353c359211e319fb31126818931ee7657c87cecc70750ade3a910b5869d21d2ab4482856b0d3a52e0a149ad450adc508a140d6ebf838bf152b514209e875a831a84b55fcec5f831c749d89e4ecc6ed5089993d6ab70bf57e3623cbf99aae629b09b5a8a1324a5a768788726ebeb50468fe912969b9dafd2615afb12743ad4c911abf8b85aa3c449fc56850afc3fab4f61db4b49cfd2a4929da7f44a445f8a91fc42afebe9b5591121e5f90f3b42e0e43cc912685936217371374b43ad4a58918bafc1128f5a9923f48f1fd4216b310ed5fa85361428d3b49ea62fd2b522ab7cc4c74905048ade671d21e82cee1a808e985917404458fd8bc350b16e8590527690c36a72b22e47c2a65282a2f2b5ba16830e9858b521a8b21a93a8b175bd0d2e1ec56a1c55a2e0ed1be6ea185c949592b45c4d542639dc045a9928ba1611aa155c4df2018e971f3f431c9e768723a28aa1828649253b542730b5504ed8fa5a8ea4a839d8496d74b99adc92844e5b492269bc95421cd3386c2e0eaf)))
(br 131
(br 87
(k 9 16 0x2a44387d8bb4e7a950a5a3642928b707d90b4e7a2dc919258bb4c90c2d3b96a841c4592865a4862612e5aade12ad2323d80a18a98ec614a50d2d671949d0e296444614b9427310e835b850cb52f8589da7a830b943ad4868fac9159858b7a5a2a4ee320a09853f4b93a841428d43afe6611a9711abb42d1927a2653e284c72791896c2c43c9c10f5540c648a94b4563221e4ea189bb4274a9388a98688125a914a8829f448d2e22e9525da682a0445ced96a457222f3321f3b24642d23a2a3a9da5c23b49465418287b22e6f89aa453949465db2750bf448d322656a28449cb39e9f48f8fa515428d0815a897115899bd322cc31a7a7d4e9060a12ead2745162ea12164ed335bad41f5424c85a92f272dd3b052164f5338bb4c7e91934cfd849051333d93c8cd62748d11a919bc4895a49d427b5f8509651f20c7ea4eb342c93a971324a93b4c13e8bc6696142469fb175f94569ccd0f01)
(br 95
(k 9 13 0x1ec939fa930274c727afa2e127271164eade7645c3188c8e2ad27676930814b89325d5a06381d7d1724e9992545e033b4eadce70908b40cd34e9111f49397731568819fc515033b6327ea2c8bb4d420814588b45d034bad44be4e45e3226681a2c975bab416793bb67606339c9e5e25e2e1fd172de069d84a1c1ccd34392627c930f7232027c89ec5dfb134754224e7b088c9e769311193a1d5a28445d42fd0509ce66928fd53c9c3e87340d3a02cd3606792075556c256e9112e40c975b8388f248cce9f5d88d92e47606b74e90312e7b21c4ed769311b3992e81add6a1faf93b4919db130de768b704319e822148b31c8e071d50a6c40d0e49893a5c398c681a2e76a1c7690348adc464637d871505da935686f25c3f50a4b9ec93903102d3978d38b90376a1c22ed3439253b4fe103173b52eb71f682a3a7e93312e3fc9dda93508425fa81c8c5ba469987121d7681bb53640c464b78a91781a2c8192324e4e40d6e48dfa970e24492a48e4e254829f5fa48ced4daed3eb9)
(br 79
(k 8 13 0x97bec2de1e971f65061e791325b893a5576c912f7d8950714aaed92870127273e942795ba44568ad8d8792b58e818a58991f646c95da6c649422469da3681a4eb3338879f4308fb8aa06ad45824f01919f481a845b92652d2791a06ad4b891a66a107931ab58e25e892544a8fb2307d256469723212a8d98bec4c5124ab2576a508bc0c424a29d9218bc8d2e14b8bbf48d93348e4eed22e8e92324b4176c0d424849520649cfd919e61e2321174bd2dda870978c92345dfa2132393a5454887a5cbb8c8972ec849fe4f2f7d8a09277d9fc8b1273e891c9df624efb48dfa971234baee0ab9)
(k 9 16 0x1211a65ccbc26cb9918255055c8ec93c2e3e2d47ec261e7b082a6ca591a0634c6994b2309991a2f095696611f4dc8c3f6470f1fa85a5e828a58bb4d726f10f9d893a1f3b8285a91934d5b091424ec9956a941e6763ee0ab997a4c1db198489323f53938516131904f49c9d5a12f7d9da49c64fd23e13d27275c89da161c65e935d88c8ed8fcec96c2c2234b8f85dc665f090fb9787d9761727598859279790b1f6a58bae5a647c69886b4e1244486c264f2f81a1c2ee3e167273ecfe20a6f20a47531255059dc3d2614a972268c9530f16a2cd2f2712252b4c212fb5d859bee4e22c4249e45ad44361289a4eb369a1e5e1cc8b25cbb1224f5312b54a244a5379092ed0ed38ba9c23e8d25d4a28434e12990f242da625e9342d42a55991313625e9752c2c25d171a72f84917899bc4aa42859ed5ac70de25e3e22f4f1221cd4a40cbb31d363b46f4bc7c888b9a0a770f23e87848bb64e16701282ed11f4bc5d733d3c87d25c498389cd2ead21e24a793ea7434d4e56869ab45687518d43273ca445a9a62768b25d5a2344ee1e8b0fa35a5e0250a944ec69a07174b859d050124493284a0a768ba5cf2b99790f42c9ea9b2313d919a71725a4da12f990853876cc545509bca5c9c5aa2c59a6e939fc26d6a52aec1cd0b2ce4e0e659c7e969704bc7c389932f8491112f2f93c0c8b8a5378fe10d84c0e5ed34382827f50895d05172827d4bae60ab7))))
(br 125
(k 9 14 0x24e3994624f1324e7328d5a44d762ed2759a1c49cbb59891276a569a7c3e6261cd1349c7ca328f93137b4d4a0a39d9a6939194044a8d344cc576a529e9d841d3c41ced2e4c47ed3e361474f5d91922a8c9159ad3e0648d0393ae53f1712f5689548849d3b3cab54a0ff2745d7224cab2028c8911fb314652a27b274551974a949d852ab4b397c249da5e2455713538ab24c40497c650b56a94858b397c248b90b4a859a7c9397885d3dd2b94bc3c4547740c69c5d0e2b5264050d0a769c5d234f91548d172470355845df2a108ba3a4e8bcc497a2e14769c5e4e8a89ac6d0310345d42d37ca1c22c77a3869a1ef9539239390334e2e918987ec8c4f92f0f08727e7627e472708914ef925d2634c4bc9c914f92715a893e4819a69743cbe1221e4f95c1a68997a1c819a68c881a1c9f8f838a7c9387a5c18d03438ad25d261cd031fd5622a91aec49a5d3f2707328d560aea30368de9e93aed3e40cbb34d0e3f4299c469a1d2f175cafc5088756891afd560df1742c5686f236939fd56911478b8ad8a8a126aad7c88fab48fa856687898ab1f50d21e4b8ab93a7443d27558873e487a4f59123359d93747c37c3e1649c37a3e93a4646ad8491915b1713b42e4e8b9273f4142b39dc663e8710b84891cc5fa45e3295212859318a86991a8ccc62e277190794f89143ab63ea30519bc8f8b94f08d56c7d0e1bd0f55c4d4ac7)
(k 9 14 0x1730512ee92023a480c151f2714a5c8a52b6132f048ab6122848ba5d723b4e952c7c20b5320b2b076a3c80a64ae2652eb38f8812423bbb4416462648759c064e20b0d40493a12e90a18c9d2a5454508a180be62eaf1274788494ab314aad978295da1ee129713252acc25e123b54ab78f84855a2544cab64a24e918689d25632ed3e4424998f84cc164f0157b1c2d6124f44cacd15579722e431d4a5c95e954145cafc4c557137e855cc429d573d7c84c87356c2474a2613f3b1f24fc5d7e91093a74454fa99828b3455d21427b5fabc49893a455e1167b454b35bae6030f156405193a54a8e88116aa0a167b16aab5c82ce028c9d2a525e749233a95682ae4464e952a3a3a51923e29632ad84905495011279eba44f54a91c6573174f89748c91a0b2f03ecf4ad26e471f12332aa211fa0ae60b1d2324cdd21cc7c94191a6c4ba1d0513a528a0c8d36e98f820a4b3e97223ce6970e9529dc245a65aab65f09048cf542569097489ec0484c3484ba6461727d13a56c256615b2f0508fb2380a3f3d16a95a7a8cba54b275b92524b1d056a1e5e4062f0911f848b9233098b897c251d49c48c7d3e23a939fc2d63a4045aba4ad84c7d6e9716e3b5139b8b915a44d42870a6a82ad84972b79785055a74a03098bc54122b756856cbe4a1a6a114317050cdcfeab89be44355616e378c6a116e55a463a49cb716e49d569109d5b9194366e9b8488c9370c727afa0a465091fb4f49e2e9f1164dadc49d374893751876cdcfeab5cc8d7f03))))))
(br 100
(br 123
(br 122
(k 9 16 0x23c489524cc352917e478c14c636948c186a4c8d8a9244c646d0d9d90394881d0532b7097a08a516a892166250499127276fd206b736a9d2243c4e61b271024891242c64879fc4494afd60aac4d63216e55d2c47556a53ad19489192948194a75cbec20ae75ca45792e23a4ad1ab523a3eaa5d68f0b73992f4751e17e47c74fb55a445795650d5b4b88f1194ad3d5851eb52dc58626af75a06a24ed0350c4788f3ed56a512923d5eeba094111b3e8fd47c750d13314b417ea3a86c658212a46a9c94aa4a5286304bf5194a12ebf5495c2148d5f94a5492f47437d4d4e1b44bcfa46aa56e7314e548535531b878a72a5f68f2068d8fba683beaec112361536a64b45b9de62d36822948924440eae8da163aab98c5c558732ac2be521f4b5478e6a08379328f25aab48da52e11e24652af08f48aad4a282505331d16e57cb45b95e2be930d8385292d4cd044b52905b9ce5b414ca456622efd1465595e598992831747c74266929cc35830b)
(br 117
(k 8 12 0xe68f27a629298cabc88a0e18a1dc8b8ca8c838b53eced8cace5e87226839de2d447acca93be7a25247acc22622b5988fb1f64151eb525247ace329308e91a8f8c93d11f195181bdf28ca3d521c4a93bc4b93a25ca947cc447a82989f2c510e2049d4b8296af29093abd1449a836114b5347c656a3bc4e62623df227642c508f99946296aba362644cc63bc8fa9c655f1708dcf63a88876a742a6632663a2371d76a8418ea6c58383b51e59a4446842ca63aa918a9d1da8ba8632b7)
(br 87
(k 9 14 0x20a7ccee3e89a1c8e9f2545533e5fa77c5c415177daac8983d8de55c4d2185855c4df2828b71374cc2c89aae3a12f3e63f050b783c748e9f3130fd7d91d899f3179ea8450cfb2ccf64a63a41d6e1131d44c76a3c294c18e9daa13ed5650c2368a47556890961bea65588f2ad42a527a8982bbf68a44c23cfb32d151a23c55a863ac18b93722e8f22ea12cca1850a94c18b967450f6379571385c643ee9a5163228647d19a9a26977e883c848ba5afd8584ba0eb71de83c2d1712e5348bbf512ab8e90b22f431174488f0c63da76c31f0a2c5cab449671915659c4c5353b078893b1030713d408a123a7ea2557137cb1493a3a4ad330ef4397890cf52b2fe7642c4a67685d8c858878b8a742d2b39d4c444b55ba162de2f431532ae2e85c4d2e4bd1d24e8e8a19c86388cec4e52d9dc2e0e2a499244a121c5847d1ed330b5989912f45e969111e4b932b506f859450a332a57398ba3446877ced0e20c6f11350e5257e72638b88ba526f859f5830d)
(k 9 15 0x8bcf4c57e85bc7d0714e4793a55cc62211a7ea9ca9956ed27aa2896d866223455cf583178c897accab1565bccc5b91a97a9c4f4995356e55bb45588f2ac8616f4312fb097f534b8ab60c5ca2a922ccfbb0c2e1a2cc315463e497548c546460c354e21a8fa9cc71715259c2c46e0e9ea62284b38c839b043062ebf86a4c06383d7e369488dc1c46e0e98ced175088dacc971671f063a9c1d8a263174a6321dab341c995348da66a5cc499c461ab70b323c29d6665103609faa18c86586aae3a9111e5a88f598c12857e2d48f0f94592e54afc23662475827ca9e2e1373ed668f8584eafc4751e3e57e60c5c2cd1f0b1313e4de1da8ba3a7c98ca94788ec5c2163ac13e57eab488b32d4ab276ed04e91eb52ae624f5193f50d23583170a17691a7e8a745c7eaad8af943c4c77a0a7c855bf4ef4491720a89aac7c8f98bbf5420fb110ef43cec8e8890aea25de7d88cbc2a482b0a222748f44911475831711247a4e5491177aae6247424cb393a3b2f11e13d4a9cc7e91a8ea3d83171174751f0b07786347d4e2e858a712242a3e3a444914a8a0c5d0b14f1d50aae32a5))))
(br 119
(br 95
(k 8 12 0x10922f1b09b4ac347588b4d87d43491a2ef54b90d1113e899c8e1a9b4884d8734c49784c3441e12445d621475c44879d681c96627d4eadc4f8989f4444fb0d8e84ccf7234d894cc421b2998c8c98c5dea28240e631d445d6a910d4d9d62470d07321e5e0e72f1ee77097689309749a67098b89f24c8198c37839cbe134d24a769258689384cec24d23178ea844360e8887aca499952488575092f0d20e88849d424b9654b86a1e4628484a1a7d95b938a11830d99a1e2eaf08ec5ce623a931f6849fe4e24c2262e7348e1e1f6893043f6c624b0da5c8d5e1db3130476c8e06ab)
(br 67
(k 8 12 0xaf3ac16b4d7ac0c4e8b59882956b3d8ca4a2043fc6deb0727a9287dc9c7dabe32244c1505eafd0ab3064a34d6a939331824dad5ea4cd2752d5f0d20e2dcab81a4e3ec4667691c1c919659dc355e266b70b38d8971078dace823dcec9992e818975a8429231b2530359cbe12ed0f57e884bac506366990975a4c75a1286a5d6a20e7ac6c970a1278934b9332628ca7a9384bad6e3d52729697095314a184b4d5643427a8399883a59a707084baea6314fd41d0d698fd4349c8c53d50da5c1e677d24e295a64e469c85d6fb57c5c20f3118b0924a8393b86abe962bc49aac39a4a8ca1ab321b2393841e973109b86cec45c7d2d61b2718b0969862c2636263077590d2ac2de5ba8f313e931495d74b0b5276625292575cbe0711)
(k 9 14 0x132b79dc248493b16f1b83c743d4af7e8910fd48982af8684f92ef52942190da5abe0f2305b93f071a697848b5262a92aca0a5c98899a0aedea20e7ea2455976f55289727cfb16a52c25d654c9f103610d24fa44205ea3e89162d055f1709755a0e1ea52d05fa2acf526e1a4350976852957310b725e13531095b84bbd5561827d52d045b8f5558a55da7e2e45c1eb413b90d3d52eab2121f5258888bc249b86a7c25c8dbb61a8890d3145060e989f61224b1175ade967924e75894a9576142b324cfe294f514a59c2488a1249c9c0bb49c5e12eb478b3142a522245e0eeb10b435175490b5991742d6af50399bc935a9031cc9359c252e23681bd4c11031e5a67593b2664e2652eb32628394a23dd6bb4f90313d27ab31770717681cc4fa41d311669928442e069739c242ce360989f52f2981bd48e91d8188124499274a18492546622eb5bcbc20e59b15320ee3152eab10762add3a4bd0b25c98a9a83add4220ebb07383adc25ca14caccfa216b51a64baac4c4fa4cd238692350add3648d1713a55a248d956a15288baec4facc4c94212f174e89d3148ea8612b775888cec86a1e7daac4369a1f5d683adc2758a50869a7df634d3383c5c8c91d2760e2644f1332725e1b2312eada0e2656625e470b57c844d820e4bcbcf64faec25e5eb38489749c84c0ceb21275a4c3ea123ad329f888459da972cc9f91888baca92947594abb1825287318c84a229375a3c9709711e86bd4a53ad769f8b84a5765295d3b567092825d9660e64b9675dcb50d60bd616445171274f8859ccef0f131444ef03093c25da8bb4c425da4262e426223d50985a5d5695)))
(br 131
(br 134
(k 8 12 0x48c16f1baf93e177335fbb4536222dddb270a69332f2fe0626276afd371d0bf0bf4dadc5b9764d93148a7caca622d44aaecb712a50afe9a879193d8b8439c4b32ec97a9c1f5769f1024e88753542bf0a692fa5a76622fc9b1cc87508a5a66536072f48adddb0918284848c24fb2d662262912d4998e87d8a32ed329f8593d177318bbd49986f9c919a59330fa1f58339769177e821df72342c1f53f050599797e305393e8a1acbb64e4e63a12746676ed2424bcbfa6ab32316e7ec5e121330b45deaaf)
(br 78
(k 8 12 0x11727c8e89121e2ea710313169c5d0e09b43a243da16951d6c54bad40eb31a2e45e06a143849dda45d1d7ea85261527e9f43ebad3ebf0fd3e85394b4e66f1d235426282860b53076a860b0b0d3448fa1a64f5098b2f3d8928638cbb51120a88cbc93ade212fda9c8c3f64a47cfb236323f58b17439272a4fd27aa5a426311a7ea247db153eaf23a48941474ed2128ec0c1fd2f438ed3c87318d7eeb14b54d0388a3a24a7924abf76cc4fa4250b4751740c1ae3aeb6283ebf50942c75c5c3acd645ceb40d7f1d23a75c1443a0a47439c9d3323b030c6eb5fbb542b7)
(br 141
(k 8 13 0xf9076a3b5f37a1e930fd1ea98d7cdf170a14388ed4d262127a94650bf4a98bafc21c3e51d39afd221cc9324552484c510ef54c89097e7f17e73081c74e69115f2fced414feeb22e7691a0e6857ca1d420e66f47c82c3cbf1222fd0a4f4dadc7c8ed4da4e0faa58e876a5421cfe2fd0aa1848f915f918a98bcc47ea7ac17a95f182ed45dd62344682cdd7052fc8742a844d94a3b5d6953147584d99ceb54850accfe42445d4341485315d9f4920ff231ea8ec0c7e8f2930eb4aa8c3163a2547d84aed029f)
(k 9 14 0x1fa8eaa462aaa1f626b51529f1ea3d5097ca0a49d097694b49d0334c4be06c58ea9c3f53d8492727ad340e3a4bc97c0c97b4dea24c6b1bc9f2421fcd71d75adc283038ea4e27b0524b1d7587d475eabf11d7a94d6992123482bb6aa49492bb4399464e62e82c743ec84cbdea4858b4d2325b9a634cfb3d2689ea1c3b5327b8989dbe50548c9cc5ced31899a72a344c1be33051da82a4608b338bcf5faaf03e98a875a840cfe87539031eac14f87ad544b9527d0a325c7f4d94175a857e1430926c20d2e21e062468769bd4628298866f1fc6b18d42eb5b90544ca310651c5c418d6b7089cbd233b8fda98b727ad33f43e4c2c58ba1c3f50926e462848d1da7e9ea2a64a7d419469f24e3e5055ba461f47595223696a111ac58b98d5e1bc45d4628c9b50afc4c9154891a1ac6291b4b11a629fb3320a416670b37abc699174bd463f8818ed75a857e3f4ed0ed489a4143399e850c65db2f1fa45e2a8d57a1c6984f64e913d4fe21c9b0634148abb5427f75843a449926c43a855eb73283f4a937a9c998f581afc998c6af1d6a58a7939f223262abcd33ac92a2303978b51a6a72fc7d942af8ba1d0b0a924498a34e225e5fa9c3e51d5fa6c9901754f2f2fd222fd37313e8bf5548ecc5ea2349123a996285fa0a6d23457827bb50e1db094757e3e51d829341db097c9052fe3a6311d829094757efd50adce737))))
(br 117
(k 9 15 0x3d926b52cc8d8f510511aa347c647d8a9928fb8c84a8fa931193d51aa347aee2e9f10e9b88aa32877d92313a9f1238ca1e1223291ca61e2a44e5f621d42d303ebe5522247d274f969c9423d424f5224e887b092544c44d2b31a3df224446922a31029493a877db144e863478c51c65e25f5db089d139584da3293aa111d31a3e0a4e446d15f71906f21d224c951585524685491a48b14fb94894c8c43a0c52cd6631f6a3116518c5318c52a4d7134085be266347bd62eaf084a4f450fb54ca44b839a5d42226f5119998fb050eefb54cbcf624a89a3e48c46c4e5eaf24e4bdda48d2f8492f81889a332f8288fd7df2a143846e0b193d451bed0343c8ca0a1f5ea1764ec0c637dc9c81a124793a8dc7d3ebf09d97894cbe1e13e5798a214579f543177c90f26e2749907d4c87f4eca6572f1294e91d23a9d50afe0643c21c755093b2f11e4e96106f3991f2f50c5c474a15fc0c475524e9272132f23b1750c163240d232a527094c76062449984cbc4b9328d91e46c8f5fc3c2650e2bd3d1272f35c5deab7)
(br 125
(k 9 14 0x2ac46cab8491b7abe44f44ab054a43d1b40c81a8c4c61a28d1ebb7ac5c24482a953e3e446d663e57651cf4769f2894650e0fe62aae1e454818e6c120617649cbe4e60892c0df31308d34d1249c50bf4509124ab4e7a34d0343d278ca941476f4be9621c978ce9328c7c9ce3609f2f8185765e7307397c0d1393860a550387bd62ea715640c559cc434fd36a4e2e126a12a4459268ba9c7c9038ba4445ca745976878990f10e53cbc286472784819c7f55c9c8da1ef924e24e952354e1033f5224a9cd561f27ea44c12354648d1511af954c5deabf14e52d0e1bc9e9129f29c9794d295153e4b39d87e93f4522a8cd8e46878f90b87853492c54b3438b0cf5194353f3b13e4342cd4ea6c14f72f10e4a4fd434f62b89d233294344250d99976871333da82ab3b8875993521b094fc8c92a1a494b0c36421ec7789a0b0b938c1294893d52344c28a7ad4d06464529ea86a348a9f2c54389d4353f4b1570f22621abb91c9c9e89d9294a4362a4f5257cb4e2eaf)
(k 9 14 0xa5125466124a43e966997aadc898166655096148513250ef0d22f1976892c5df2828ab0b34ca532f7aabc899f22cc4aaac4fa1a89abc095a6aadf2a713e539322bc9947addeb0f216466522d5238684dc348992af5558ab1314dc3455bd413a55a464a21ca58c9312049889517c87acaadeb174f84ec1486a0a475570f132829ea20a7d294f53d846a12652250f2f22644e62474a5c4e4a3044492aa58c8939fa7d236232549bce655cc43e502989313e922c57ac5d4e47d092628687693257ec30d9383aa524c9f44c9cc27c9d264fa869de132f08ec7d370503b94e5853184c365e20b191f298a6e3e8713e4b88ba9d222cd3213253cbd0ef55b8ed46488c351f21a3e9db2308cc5d4e4f93148d6e435572723223298a748fa4f0d4f929233175b9272331755825d6f1f4dc74508989f44e93150a1e2e3b448a9d1755c4c45cb73ea1a1173ecc42de1a8cc8d3a27c6d25c55be52a23a47df2b70735b886a5cf943cbc4f8c626d27559254350f2345d430916e5585bcdc5b846a9d0f2f7c81f5029f152b72ae464dc5491a6b0ab999774312a3688d956858e87146cc430531538f94c5527d8bbd57f03))))))
(br 118
(br 85
(br 119
(k 9 15 0x51cd72fc4c6972327a4ed5348e972723a14a2952ac79894b9582952a21d7ec71234b93c4435e9648c9ec664e69c5c8ca7a0c74aa966227d72504989b4b795dae0b9346b29e9b64e8ec6ca59a652d15918b92b28bb5c90a7b1d8d8c1277372b6a3d2c54e3719126d3143a5931304a1a467a50e422bd7f2393c344646bc56464849cc65156386389186a2b6321a4568e8b9ce4e14663a94b911751b5e36fb1212fd8e14321255a6254b735c5bd6e63cec21cc7449414744a95d4b5f8d94b17e9eab73b93893c644fd2c4c5124a95a50b4e2f09094ae5099ba4e4747eae52724e27a5798dbc5cafe4622221e2b3149d1da3c0c0c1a5c34b1a32fb938286a7319584687726e833121b1d13149cec1133110a39a4f195291d5c88f1bdaf538d9194c48cc745ca7a86a322944b69ab998d4e2e237311f6a0c9c929395cc7606f712563a060b981cde3640c4558e4e5158da075911b9bc252a1199aa7296ae45c94248da28cc75095188cc241e448cf2ad63b5c46512508a12649d255a2af15a31da21475746e32a5909252731d23a2ce4b1113992a42fb24b4124b2d1398e8b36bc65ef0b)
(k 9 15 0x2bc4f84492a50c943b9a30d57c9c5093e34421e4a8ca850d57c5c9ea0a304892850d48c4c4f930537134243691226d82b904353ec15cc9d7e15952d3e5fae4234d3a797f138bc0c43485b455e08d8c8d1a2abc5cc6c89973038b840c975ca7cbf117398a6afc52c85132c87ea4aa122a82a265fae48ba2685a2ad19aabc112956888960868d652223242da2af52b1e4efb1a628cd3479234544cd42f95784656ad30b348490c66364b88aa4295243190914aa432569d3c0f2ad6383cab5a69f24a224a12964245452973392430d828a39dd1789abe1627c4f84fc669f1b13f2726e2248a9218cd3e661733593abc98895529212420f32130a7d5ac77db5c899ae2266bcc6322e51335cae0fd98c66822945c88550863bf513313063a44df22a68ea9489a069b2dc485f618341928a58cc2e9e24e8595f819f649e1a9120686a6c5993608550acc59ab4a9a06fb4b52313094cdd2d898868b389d7e3a85ae4fe2c288ad4c110b50493bed82910c199a06988c189a6c4492e44662d70fd8989bc4cfb9888b8a3a3885a9a2418d0aa18ca948b9538c89892e59c66824dd1953e3a4952d06d60ce41b4b392d044bc6616b9479170a1a0a5b0b0a135d4a25c509aea585c643062f0d1278684498325859278c88d14f39d4e2efb23223291233114b8b92850d3ec4d91b4b609f31357889256818819b47b3e626a1050c761a14b95a06a189b048c9421f689a248687f1ee26a160abc44889a1b535047e8eb1d60ae57ef7))
(br 91
(br 123
(k 8 13 0xd120e85ae4598f98b8ef496162cc498b3398ff1b0937789e31897d2d66b983a848ea624a55a1de8ea6c50abc4a55eeb86ad481a3a4c61a5a90723a41d0306383a8683314e89d12518d3b0713a10a6350c35d6494a9cc44bca450c752d092a760f415cafc5989d46e0e2bc31e0e23c469ccc78fa95a212b508a146bae1a14ad12850b11b83831a94b38fd057305024c9ea183885a5d660a0a46a707047d4ce631906a593848a74a509748ae431a2ea18e81cce24751711e853f54256a443bcbf99894ccc46a52a0c6ebe9b05b25ce65992f2368fb9933073a9c6cdea52c27e97e14b5345d064a52eb99882bb2fa1a2d2b0975f86347849a3ee618cdf53266a586f10a37a3ea7170a197acdd719)
(br 131
(k 9 15 0x31c8e94ad116621cfa52ae41d51721e963189e59824e967914b398fe878d84b95e875c9330ff1b49c469f303073778f943d2c4b93e2cd272a6eb40cfe1948757cf4578b37587307f31a1e072f9ba84173533a9314b6be53d1f25aef9da2e2e49d2767b13324cb35cd0445cef39a350e075a5ce23c90d46d22ad10d47cb33ad2eb915e1537598c4fc5cf22cd0ea19e8569729317275acc1c53a45c8756a344995e5da4e21d17998b32671754dd6a197c642ab114c55a1cd424448d86911212a10eb56cc44b5de8baa7192630d3c83cab44b93647532712063590d10e7327a867a2229b911207314eab43ad2640d0ea1111286660e28781843d2d270d97ad409f759c61a08d42ce62cd8ea56888d9cc4ace727236d7027d1666af24e5063624cb3329274e859cbce6eb5089d14a4e847d3e7d30d044b94ad129675a664cd3d8c88dd8682a15cc148680e34b40d2e730e620618ea6791333cc461aeb5689712b84a3a9992b54e4e7313610b09474e7030c640e1a23b030a2468ea31d4ce6eb508959270910e4ad5339c9c45ccc2d67315a3e8e25098e13031114952739873998a9ad6730a13f98e06eb4e897040cf3315052ead12b54ceb40cfea11261cdd62a6732569393a6624a8ea85310a11464b4181a7572bf)
(k 9 14 0x26d1f4ac97cdc86ad459a43190b3236a58ca1a1fcaf5cc1413cb3509278688ca1ad71664252e4b54b1f9091f0a6c263ead3442b47ca855e2c2a126ead6bc9428443acd4a2cca56b847a84ad84c643449122ea15789d13ead245af0d9790d0c752b460ad301cc8f9ba844dc39b4d43258b85053d8ccbc4f50d5a850c35a611f3d1724cd1f2f8cc5e122372f2e44e94a16197c6d4227438ac2a15cc642745fa8450a34215429f93899a7e2f0d82bac4c4da4c5094b9f24f54a4bdd61097cc7c0c6ad849d72f4384d90e8ea8456cc442497cc50e75c356a2b4569a29126215b315293d0e6ad0a12b65f0d849e449e1a876989384ec44a175c349e9a224f415c8a0a7a4da86131f82813b318fa6c0e3314e88fa5d5a0e6439441448797c35430915a4dd421433786bac5062a125a0c7c4e92f2f45e624bdd6b95fc0c5ca1629697a427322a90abca5a5c50612346624bd0b43c0c9791b9091b7ecb542485330a12ce771b142989ae5ca7afd0ad29690cad2e237412832112e295772f50c245d98e4252e4249da96430b8c890a5c2ed4a52d2f092630320652d034bc356a4cc8e89d10ea1849155cc0d7eef)))
(br 79
(br 92
(k 9 16 0x14b8bc1ceb07ec8e0e8590d232968fd8f91950613071fa77c0c84a1a23f0796a330b438fd3bc48e0e85cb411f83a1a7175c662e97125466160c192cde064250326c5d88bc248bbf6971977863102acc5c7d027d2dfa8ca9481a4e3acbba59d438a4a52dfa25c67528af40cea8710b25a91c9e9a42c97a6e24c63afc9e4a4963213d91d7dfa9583a844cd27869178491f7584db1c55dfa972128c87d7eaec5dc9c638758a84d9d4875da4f3312f8ca4eeb8388aa4b411273a9254550f2f2aa509090a192a1b5110e3acc6ae8a925a0c8c4c4f2495431781afc49cfd839278591b49e1a142952fe2a4dd0711f41cbfb1b1c25f1983bac51a5ed713597c9cc642c8592f93c1c42e0e1a2792fe4f0d20e9891f41d4231cd741d4629b4f49cd741cf24d4ef49d7f1517e3ae0e0ebb7cbc97d2dae93c64ea49d1911f46c8cc1d1551a0679206a118ebf0bf8ccbc96a6a4cd038f9196390349c93b1d7f2318e93c2d0e019cea3950c940db4f5da961d6bb49e4b2d1254091596ce43c94249cefac9275fcc475a4e08720c9396d3d2713538bae97198bbec638832855e4652e27aa4a831f8192724e585398bc65d64545089768c7c6091522b17b0ce48a9d64d5396ba4f192368fa1622a75b5e3212e60b451993d05f642c968fda5c7d1510b49c48dfa6f1fa83409833926e99a7a176998be458ea819cc64126d73ae329392d46d331072785d060f05)
(br 95
(k 6 8 0x13a8684ec9e0e13a50c5dde2ed333bc569430343c24246bb31e0e4dd07262c181a6c494d16090334d4240d1f49d1e47c5694750c9e1a3ed0311984a071f2330720683a1a82c9d3aeb)
(k 9 14 0x83bac77a0e638469313bda71b2624c5f6c74aa94243311a719529d610246e32a526dde3ed0548c52d3d4154a4dc6c4d9d70d83a8420b03699d6244a50a184a1c4152f8cbae0e10621da6a512a46d0ea1778225a61fd431b0714b8fd4144aa0a90c2da69d6bacc3f48fb4e0a2343ab4c839d67da563241c6992b196384861686b4d050eb6992e950eb45d058ca253a2949d1de9708393c1448dde21b2785b4c2960a11252b4e2e12f8cc1c69c5dd618e831054494ad393beda241483cdc83883c16164648d8ba0c7ea1649e0e4f5214660a8491d42483c9e6e27a92becef2962f8cf07a2c8c4263e7d83a8db178cb4c8fa2e49df677869c5dd649d090efa5a4e4983c3542af1224d88bbed057590515e49dd6fb44885bbc29452a364707041c9d4b05063c9d4a20a755790d75beda21277d9de4f50521e0ea520eeb1de75a3c4d95e45d0775c3542c11ae41e6241c878c82948784bbc9e93645e124c50943c1ceb107459233fb5d4241d1749c51e0e235358bbac54c90c8cfe1214bea6634587951b5df609993bbc26290bed4a0f242bedd71714754cae27a798b932d7699092bc77a6293907848976b9d7232124c4971e5ae2969ec5dd71922e93893a3317758711593cc848c91a57cf3316bbec508d73acf23ac97b5cc635c97071518f2eb8bb4e1a1d679344425d71912749521465d61e5aefb22e3ee4e2331775890c2c7e8f3176bb4d3a21224a9945daed31ae28b0d4c51a272a5c5e33070d38b90e1e64e11b2110669c9d5e1c41e6b3311178c90b45cf3216bbed8ead)))
(br 73
(br 139
(k 8 15 0x859f6971315696a232975cbdcd309735c38ae6326996a44c2d61aeb35d1a4c50920e7bc4c53bac4650528572d7a984e51b52d47073de3a2e51b31c828b98cbdcd7052bdd5a5d9ae1c50b5cbecd3a79bc09785c1e5a1d71341d0d828eb29cc7075ae4bb50b5c89a967b82e4e2a175a5e322d452ae41eead20eb93891a97176d70c125e4e304a57ba9df631c4355ad769cbc3f50b5d9ee5a9134360a041a9572f7172eb8c8a7119235d6b52e4bb7da3c508952854a424d71ae4854afb097849156bb4d5a14a85a5c939ee3dd2f1927212d4c52ef72bbed7208769c248d91e46542a50a18c9317dae56aef0972ec838a12b49d7b9f62615a51542d323307848fd49d331fa4ee324666628519a5c1c305075d92e93bec60a62304238e297a98c18ebdd72bf)
(k 9 18 0x7ea32975c8b38d88c9bd8e21a2e44651d5cbf486a352e17319759052ce364644654a5cc158e6f14244d1d5c9135a9f6284689726916a50a360a7faf863c248d10d23ab95d84b66286ae58e9b109868bb22c975c8b963c646395312e424ff5f31d7243c9d7f0710d16b131318da4a8ec1c41483bed723055a4c5075a9febe16a2367f5c93cc7a78a12b49d0856090d5a907435429b12786a2644c93c1e3ab95fbdc17ec746c5fa33278485fa332786886c9df64450d7b91927a7bad47ba664248eae5762828793afe0eef0ad0955095a599055cd3dae0fb5057243a2682c9c22682c9d2f4f8385a90d82a327da3c828b92cc978c9054845cc65f74f7b88eae4295765a9732d1ee43a77190d7998b97bbeddf0b0bb9389749d726383acbb25e3209d59972eb82c4c415760df056390d4652e2b5a70b045cccbb232eb25d275cbedae2e456972eb1024ea1a8d12f0b1d61aeeb1ae755c8bf0ad849ae1c5722e5d697a994b1af3386c645c9765382b53a5cd9c7d8ef0d2322e60b534b8b90971fd73535fc9c2945c94a5989e37d7e32344d724e8cae60a1274eae57ec7838d72e45cc1c35d5a35c93a1d4224ead2e52f1910e83a4e2e50949d2eb5093c1d722b4b928612bf1ae35cbf294b51aead84b4c6b8a51724ba630d93bedde20eb91312e60e86ad44392e3acd70e24ba1d2956850a944c622eb5a8af8d7a58a541ceb37a8443a52975cc648c919759ae1830d20e584a175c6573051d65290d1ae7590e10ea594c655a285190878cbad6a0978cbad6646d0b20e68c3413d1e22d4b438ef1c52e3ad3153cdf195cbedef2f))
(br 82
(br 133
(k 9 14 0x11f3bd4d07ba3cc796a6449d5e24eaf8fc143bcaf9d857c4cf72553225c699ee47d1963a3c586328f98eaf82d1c34dae34d1e234d3578ad46441e0ab94b88d246971a28cb4d8f2f1414a9155c9a24846990a4192ead1eeb91a6d1288b326cc70f731e5e1a6c78f896bdc96a336377a5c12a7328df628da64babe7612e47839a255ea115e4b8d33ed8ead15e7d890c7cc769b453212e969f6b91f669b44234d35784aa052122669a852e28c41bdd1f198b95c28b0710741434e73178ca055e20ad12564bae48288f2724bae62f197b91d16b09484a0a2e9dc65de117579771923c59c6c4bae5ae1f6ad20ab90b328e76d12a6a38d7a8a0a0e6af1f6a3112b39dc658e6f0d36b9ee34c8b966f724293a2eaf12757b1df62e48a9bc2e5767bcbca29024eabe0e166af40c415217db1e3e4dd414442068da866f090c7918c77dc845c9a32d7787b9ae770d36b94f4ddeeb30b334e5e8484bd66d39db1c3dcc725dae4be1218f219dbbc2ec852b6a24ecd39cc5e3287)
(br 139
(k 8 12 0x2b440ae546d7146c720a49df63ecf78c82fbeda631cd38fa9c414f75088ea85724247dcc49ea848eae4759ef195aa3c20ea19e8d3688d320c5095d2f1431d053a04a14aa3632af0f7609233ed5a2b5a20f7176d7a9a3ab907dabc5db5ea6285f33d7e8f72467ba5c7daec919f6a377857a245d98f31046bee4218efb98ab47d82065efb57b45a62629ed5d3920e7e9137bd444166e9498e8d226518b97bc7444e9e4cea244d4b318b931e772f2723ac98a9e23e2675bdcb641c53bae6e1d68131e43538c9bc7d87da8dde14c9891e6b9f6a32a3138c884cf5311f7196982864294bec34e062b5f683cc463982d113a478fd9498f1946850bf412d285f6af9eb4df287)
(k 9 13 0x4f60b130af5092f0722681bec83849e27297d8d182a34758b9274c72ce0e25ceb166af7d8632cdef191f6ef1277d856a5dde09d89c142be32fb6b98ed30b9938b98f8b91a71f6b84aa0a2365f07638275af130c793bec9e9a28c93a63c1d5e1278195a52d035ca5c90abc234974a9073cb1dde23e7eae426f1983abc3ac8dc1c57bee32415a6d71fa3f451a0b1983b1c8d88dc660e18f3127a25cc7a5c65fa81bbcdf2322622a8cb1d277d846c4dee46c279674f0632364e8cabe0e1f62ce0f190a37ba6c75a0e2b4af3198e8d06331d1a7ebe63e1a70924e7d92d4f5fa52e0f192967e857c660e88a3434d197e8c749d1b848b5464d38892746e0f41778fb2327eb1c7c9197db5c5c8812e4de1fa9740e3e4649d57c1c63a36819318891b28b11838b331cb9131a5a83190b93d91ba0cf5faef918f740d133ed07073274b98392344c6340df7272364cd270a189dbc9392e57dee0e0932d7d9331f6a31427dacdee2ec24a22af2b450acdd7190889f3133edae63b4c49d2d7d88aa5d3349cf783859a84b51663eb4e1234c30663152631116a4f5a70981bbe5e87)))
(br 133
(k 8 12 0x96c4c56c9c21a9b5a825d1f1359bdc3dd0d5aa12ef16656b1c2128f25d4226c32a5e1a2470d0f947a36a15d82ee1ab528492b4d6625c242c74b9772318efb090b1d2e47c6f59b4d5ad701bcc7609945992144b4e4a2344685da26c132bec909830516683891c44c1484cab586889c4489c8c1dcb331e42fb2421de26d35691342444cd347d4c3dd170e70727967451ee4bd05aa91e45c43ace27372263de861ef133e927226f7a8927aca430d50886a5a9188a9f493d651d9ba84519154b43047b7bc84e6898c744c7393bec49d178f8879b927167250f71f63b4da2af)
(k 9 14 0xfb44c4e5ee305df0d22a3be1b0722631d277d91318249d5f0d7b8afc6d2783846d6b0977d9444df626a5ac4dee46d2d83be4435ee6ba0e167079682974386a0eaf166839272ee26d720eeb829133ac56b5c3f90544d0d46abdf624efb3bcc71f627626d7698ef1a30744c838b31d713213039ba846b90d7b9114b50d8384bc342b30da5c25deb521a81a267595149e0f05107435275791b434ad2edae3e6265850734490ab5d6fb04251b59b5e26176d77d8b377b4d0f2f11a10d84a1e4e07793bec4d90d4686393c1d5e4252726caf083a34d149d5efb6387da0f3d2845190949d2e75c347591141c75c250d31d2ead12969acc928fb94a3663a1abb26e9498e3ae1a2752931c93c34f6af6b90d03ec355f2712122291097569f61ad716a50a06869a31d77c8c31d0d469de3ed4e1f429d0e75b441bcef3e9d61bc8f6ba857609741e12870d344b5c439ae425df0d5a81bdae8b0fb5da1c6b9d649ceb489153ada6a70d384889a34ef43a5d5a246fb0ad5a87cbdd075098c91aa68ebbc09741ea29144408677a28fac120a7dd84a186a340aefb3e67a3e64a0879793b54caefb68b4d5f17)))))))
(br 124
(br 85
(k 9 15 0xf515f13050ab6122b456a9e260de53ab5eb0307f2270b235422bcc17a8579217aa358a216f5091928399fe430944d5afb057c96b282882abc46b4e9e146445a68f27a6286f5086f44abe2611509562c866622a89aa48d11246b166eaf08d5098a0851e6429f56848e42c5a7b1df6d724a2be024047ea0a6997f1316e48d3e5fbd60613e5fbd44c53d2fca77ac0c14a8d242c57ab1c4698aaf7d86291a27b1399abc7a8fd5089f56856c851352d8ac712a2bd4211aaf62b4daf170c7294bf98812a50a954e0a152922a77eb4e264f513262952fc908a78987729d2ad37a943314568a198e4bab54a57863d0deb2121225dea57a543d686bf44df63d44f50aa113242b144b85394b4342ab4508992158a27aa1315fa037b1482852455b1320212345e7a27a1543051fa9ea02235ea10a36d34958a598bf5421314869a6d2628d0932de62fd6282dca548e7b410b7298de44d4f3110b3794a5bc8511569e44c931888a924295a62c5a6859cc42666f426532b45dfa2169744442cde9156a55af0f045c2dd230350afe3a0c53f67651c5c9ba5b0b5791b2670f1174793b87a942362e21f2b18b179dabe022829b925afc452b15e4b64b0b0b39587ecc50199c3dae23c8091162abc98857d372550afc4696a9e9114f4fd4a8afc7414533353f5420ce7f2fd5a21c29d0e7f16aaf2628e93142d1d9c9fa6f62cdc8d93d1671baf9337ec3e26f7)
(br 91
(br 122
(k 8 13 0x48da70712e09ba63538bbad6a12985a0ea9216a5265a61414c62e4cc3c94a2e23d32972524cb4c1f487a068f30881a9c47a5d022368388f81d85014cad4bb2f069a665e25e2e2469722e2ec3fc6d32b5132d3838ad22ea51ae69a868da661f210812368d9191b40c1027d97c2c90a5a8dc1da607d1268f92a631742c4dd1e9893108153a3c569f65f0314b39a3640c1d6a8720e8191a40c81a5d0222e8d2528b9f55246c8dbac1fc97a6ea739c0d5abf)
(k 9 17 0x1327d03ecbd43094050f0a6ad6968790e0fab55f89e95b2945c4f63e87528bf8e8a6a842b456a656a17e7315a8750cbc08139cf42967a56a1d422b4a6a6c56a1d6a26c4d91e39cf60a07d3991e26c7340a8425c22a44e6ad5fc7e1303082cce023145a943258e88da2ea123626d1eb51424dafc63c3e62f70b50b28d809050e6b53e98a20b230d71718c18cfa46b1c4c88d909330fa46b4e2e73508a121c31cf269896d7cfd29d4227a969ccc78b8d311f509cd0ea59888d2d52511b31e0a23663c14f74c88bb1e6252d210e74511769cde7a2fd172664aa116ac58e87e9e492ad44b96ac514d87848c0d7e57d4d242b510e39afe3625d8ead10a3f809631cde7b171fa871faa6842d3636512aaa6a3a29699a0643d662bc7f318db379ea64e61fb2516334e564bc39c5e6617e738187f0fed3a9cf50215b2163a861307137819ee11e57cdd238b8af22ef71614c94256cbd6a07350c5da626ca9040e6e6da6a849bab57e48c50a0a5f92b5ac6c8892d12b97abf052fe36f716a414bfa0c3e02eb0eb40e6e9491d2073d23c12f3991f17758849328bcf447839cf63e0b38fa473d3fa1e0737509210c68b92f4853d4c9e427a9962827a7348a4211a73989e55b298787d404a507f8391e21e4c89f8b9e48591e42cfe879ba85a600feb395c3c538feeb23e2133d4acff039ba860ad7))
(br 79
(k 9 14 0x103212fb1ea3ac46925918bb0775dcf5a6af7dc5c236462ec8ba464ce02af82840d237aaa57e152f57d84daec45e6691abd4214246c8d8b070a9838d37da4a42c69bedea41cfb42c85ccc83a4a7ec8cd3508579ae953d58241c7ac0d7e21ef51a681b5c7d90f3ee6641cfd919a6af62cdc8190342dae1f68297f033ae3e17ef587813d9bc0dae759eac11d6bb0f521e06bf8ba3c828ad7d87acbcfb0a934df68fbad7e0a775c04698a95fbd425af5a3bee1e3eceb11a131485768d7d88d2a57ef58b83d5823ed5a791053ed4a6088b29454bd55a29c7aa8cbb62a34177214d85dbf50b528bb40a844d9097e89dbd43aa6d52bf83c6c315ea15e24b2356b5c4bda6f58585f8a13152625aad3f4c551cec51c2c878a182ccc2fc8d42c26d7efd5083ca6c528a0a8cbfaad450b21298bf55a284475468d62c8e0e1a67d35c4692169abc285ae215eac10a3858f5469a6a50a12355e246a3485ae46d1728c38c85eac510e18c90982a39d88311aa357891a5c50c561222a90ceca1c5dea24721038d1e2a2362ea36bab5f6c7)
(k 9 16 0x4dc2ce03050892488180ad4182ad878498a11fa85b04ad37c1c5a95b1f0ba45d2956c3ce63045da843e977010de85a1ef540a5c34cde16a829bdee0e6f73ae3e2cc82d1d298793743c5aa02f73ec24902569768d20ed397889404f520a7daecad037a060a87bf4284895aa7ad38ba9c29ef55d95a3f53d079879f6ad608fd3d4415122468bcf5424153d80aed02d71f61f6c1568549a685985ea25efb3dc508d343c1c2a450bf60e2a5f6224a169c5c3ed5a47d0750917809174bdeb0b3986ba570b2170724625c6f8b837b5cfb2468bc1da6414fd087828969be2ed34480c635a662ed322efd50cf40df058590b2362f011a623483b4e468b88ba352d85bd502af0b57ba1e15ea1202b512e3dd6aa92524060a2bd0e2bdea8d1aed39784ad82d715e7b9132bdaea11054b5af010d36bbd6162a4fb3dc12ec115ea17ecf41ee829f74546a7b010b0abd1af58ba3c809ea42c9b5690b8290708bc1d5afd1ea47d0f56c2d2e10f6b891a5b3b45e0e89ab487bd51a44c89a2f314048b8ad2348bbf6264b51f11256c4e16d712345dfa41425cde49cb6170750889a3e15ead918f58ba348290e4b60222eaf43dea4851321c4693743abd0f56c2df64b4439f40af3e9fa8789a0ea125e2524bd0eaf85bd5a6c7))))
(br 91
(br 130
(br 117
(br 92
(k 7 12 0x1090fa5f8a110abf83ccc1750a23c972028b52850ba507404fa23290c5c90943094ecbc9188ccbe1240c934344ec65078b893c043cc1e669f09b06118c6b978b341d3337a950a3a483a965a2942ce7a852e92f43c4991e42c5c3a8a28b4e8b0a4c4ae3687c0424e1e4de2ee910a484b396885b6c1cfb41)
(k 9 15 0x8132c748d0974091d46840c751eb529427d1d13d97c24e29d28a14e811160bed35394b4c9c63a2647b1338390a9f3e8379f499887b4c6f8e8839bd3e7113e4694b164fb11549612c2590af2d8f7111073dd5e41ebe5461e15e4d9f51a1ac998f7579174794387d463a715ac340ca8da28a2a361a11a479648511b9e91b83945436566f3e8979cc5864e97a3c3e91b1b0bf938718791b49d23272a2cad1b0d5a9274bc7321e43d1a9793f1b24e4ae5e8f52883ccc5f94583a1f2b21f231452954e4c87b0f269a7cfb2716a4c8732d4b2528fb2f4ec0445e1a49d174dd1a12e47c9c4455193a2f0d4dcfa0e28d12987899979cc95a4e49d17207374687d2a48d2665e8f5a86f43c80a3ca1850ebb2f8c87d9591743c1bd1e3ecbe7a4bd1d2366e8152895c5c5147d3c9434ad33271094a6568ccbc878a09e49993c0427d2fa2a3a4bd11849c48e89710f53b4c4594e849c67a14c99c248b0bf9387387a9c9a27ad32fcfa814eba44665e8b82571d93ba43dd178e8f745d1b190fa998b339c1e8a2142967a6d27a2fcaf199f44790210239a5c8f0a89033d849fcda1ac7f3ecbc3a4a520e74a64e641d193a5021cc6347c7445e320e68f2bc819fdd28d9b92f1264748d39859d04ff072665a883a7cfa266bf41d2b46c049791b198d94d4bd1b5843196699a2f0709b214fb011093890ab0c6491a328b840cbe1211735cde3ae94e895a46a8c7443e3b6b25640e3a2cd03b5a9c93a4648d038ead449c5fbde3a9584751e3dc9e062fd074fccc49810c9347cce3a1f48541d194fc5e1aa1))
(br 131
(k 9 16 0x21a1f48dafd2350a6c25cd33e8d14356a16334c37ccd0b3ec04d14dd0d54813335b4e8b011234b83da1701699f53a52ca2cacc709b91f42e8b2b3989d86f859cd8f63068d15028693a63c8c31e4eac8550864f184a0a164acc7468f673a2ccd42af05d92e812324663610b3ebf68a7316691a66c75092b42d3312f95a66132af859cc42ce71b10f399234ba74508a125e4ec78084bd14d311d2368a731171b11ac768a944d94a1fc42d667350a1a48d0f07d80b4d3ad71ae58485c8485a4669c04fa0bf49c6c49b1c53e16d38b8525197ea852108b5290a2e9594e95951437cbd0b0f29f3ec06664743c92ea5214508d322d4a142999a659cf50a4d10a1bcd320c97529741ce66195169d0a149ac64f56d9991b285665856731cb385927217672172b13342cf442db6027da088e9d49310a97096a368fa66fd3ea7c459066987d4ba95a2b9)
(k 9 16 0x10d9184ad1e3ea662aaf009d9dd05033d252d14add2a507b479261ed3a03ecf52ba0ba54ab91721ec4c893d053ab30b9a1a468da96024ad151424c93b230994eacc5a95e1a68145516505014ea95d2d704ba470122ae9132d157851429d851911fa287db0cad024a5a2e9528a924c8094f101a2a82289032b3ea5c2894f5862e9d097a3e9723e568c9a2a55c8a525693a36b32e42742ce6ea1264fe4dc992d42ce4e39a761e45452a0d5e295761029d1392574140a95a6e907727e461414b4ef0f12740a46af2ed4a2367d26567016bc2c5067a4dc47e8b2b23f3d74829d3e46a86322350b4bc46c7da21325fc7c8c9192531f68a963a2469b13a40afc4bc998a88e9675ae823d9ce9b3d0f659a2b6113a1571d27543191364b91d29a4d9b4409f54223d2f14d4292f1f52b440e66d1f5420e74d5a8a291e4f5031f102959a29ecbd4a25e14238cf4bf938a11c4bf26e3f4d24eb310e4dc8d3ae98483e89f26e463a51f52a048b87d27612a116627b1749dd2274611f48ec563f411524d92e43d2f12f1f52b457248c848e2598749f6469d094a6e4a537a0a05d2a513a22c45d054ab92124f63e9588fc6c46a162ee85a0cdd4a4ac5ae7a506567f11f3da75661418fa3b3d4ac8ba161f68246cde2a13f3791a85af0304d9c56a809a21423e9a25643469b45a1abd1d0859f4d1b18811418b9768681ae52e095c0682459a2b95981be82b90f6469614a6162ce5e31c9ecbc9d9ec6393b514e681a363ed124e23f3b49cf60e6a2b44a2cad1a22f3d34439cacb397c042ce5e8587b2350ba2868d753d1a2b393881166a18ec654af7)))
(br 136
(br 123
(k 8 13 0x4ca2e2b55620cab25d072ce322b49d5f90f1d2ab1d28693abf0ea4cd57198ea442ad3a5a886ced2e8383ca744ba06b51195685f957414e89713d035a9a421ec7998ef2fe7681a36629b15a49556344ad5a83465a8fa33532520faa92d4ad68d0d2e18c4bb460eaf04e95b171de4595315256d2e2e8d8c8809d28ca3450dd298a3292a748dab61e50c47ccc45941a988b998c69d266ad5f845936bf1164790c74a621f61e7794b47a4c466a622c8f26e86635abac4d89d8390f568ab133a68236374d98c3c1f53656cb60211f5a92987a6dd21cc77d0c2366296c3c98a3ea687d96ad5a22669b29c96a3a8f2cc8ba1e97846b451e23e4e54d1775a3b7342e32a5)
(br 116
(k 8 12 0x46b5c9184696a4eb4e4e87c2c25cb512b47b4c57d334eafe4e26e1e27495c5ca1c3e12eb21242485d8d5e11e86ad576265096388c9095ac5c2d4a925e1b237588d07398a74c716fa195d47677092762871d55825e13699ba530b87bbc1a337528a9a168f5a8a514554d4b50d2b52d74fa16ad717e3bd6aeb86845ebb1929a57652559dc348872cb4487a6c29d2b2fe9a1a34d52c9c2baa52c936d7266266a1a3329528879dca592ba6a3c93c356aeb4690f4ac8bc6487a6c29d1a264a76997e4ac53c654b2701fcee4d9a4a69c56a5fc2426d1a45e322c32f3bd6a51c39dbe1e5bd0f2672715f3f87d2ba672f5fbad3b03)
(k 9 14 0x26e1e84c0c3e87d5a883a9e57256839cc4ba74ad5285a9f4d11564b8b347d3252ab612ef22e8384ec961e24a9d2b4b577bac4b95e2d5ae31c5dad4404d152a5dde2b45a8ad4652e275a7071235ac05d613a63a9443d6ad71ae1f4ad52bbc8395a16a7d344ad849012b54b0312d5a85ac051924e43ce681c953a56bacf32f09d8387334e4a8691d31421a7d4b875a5c75a64f2ad10955884d54c54352e9d0ab3c89768a94869a28d1a286a0e1a286a6e4652ad5df211274be0225a8124e69a760e41cd124e8f0594360e2b4a5988d12b42b56b2584cbe062032723286c5c21ad357c1c2d4ad92898ad492b4e0e25c96ad6028ccbdd61d63ae9681868c0c86bac4eabcc791a34819096390b1a32357aac85a3e48d8e47c629a28ca1a2966323a5a064652375a5c8f90923e8386b43646afa58529ce360e649cbca3a1b23758eb4c452a130b81ad5de8721215a4ec9e0e12691a2b1b0b54d89d2b6130f7787d2344ce0e9d07d274ad9990753c9c538b54dc744e95b09819254344cd01a6a3486a4a7d08d8c84dc94fa14523c9a8d808a712e4dc1c4bbbe1ab5069aa7071295865ea9c0e4a41e3227699c1c40d2392bbe1a20e97a2c40ad493a9c97a4f3380a744250d488929f4b52ab094e90746c4ad3b83a670d46ab5d6bf)))
(br 82
(k 9 15 0x1a681d06462073794869abe5af523693a4701236949238a8f596bbc284d102b5427340e6f0915aaea53197794145cd1030d04d6a1a464252981a5c1cc4251e3ec0e8223da2b5047d062a8c9419694d2cf2d9492d0a2409a34d0c2409a32908fa0a64d622a50428b469a8f2cca08c72cda32d12da09f50ed37a825c81ad53a5155b410ea1e44b9753217663d9d0f2d12e3d50991a1f4d80cbc4b50fa685c88d9cda20e6c756aac1cd5e638835d9434bcb456c640b23e8ef4339929418831cd670f18e5782ae824cd8d2f2377c842e642839a20a7966ab8e8ab94d04599414a6872d7a8f529e20e8659ca453d568bc7632f72028483ea862a242516029d15340d178c8f790db44ea335d22e91bf68247c69c5d0110f8f90391825d02f593c2422e4c9b54234da3152460734d8ee9d879a721a684b8def53f4264b54e91a48cfb2122e910fd3793243cfa8116a3e92740c732451ad19488d25214e2e4ca5c578a90e6ef879eeab1ead30994b9a625d5646c844662e911374c91934e2e102af55a842ad293988ca0cab5790f69b463ae9)
(k 9 14 0x242ef439197b9d2af091c065e74b5c40e2e31cd3359232072f4392d465ee465d2f50d34550d7487b9d27348cd3579034344364696c042bcbb91a1e69c85ae1dead12f91c0436887acc974eba6124b484a4496d85011563a447cbda6d17a883c047b9d24bce980abc2cd0790897c1c879a6b380b5c043d352e59ab5de25f232ce02535230734eacdd3090d3968b52aa47a5c358fa47b4e5e5349d247097482cd1e68cb5eef5a0a6440e1a12f377a868c8c81a5dde2e5093bc5a9034b8a92124ca5c4cc544b532b369bd65e07d4bae4919664ba648d90843cd33a8fab92d443cd34887d40a746b893a06b5345ea8d1de1672f454275a7277aa65d22ad0f3d443dd286a3229b417aa5c7a8ab5c896bd532b37bca425c8d2658a8688d265a22ac8d2848a97658d2e091599cc4a5231515659aa49ba5e1eef11f45c8d1574cdae45e128f9d54221e995042354143d32d17ab4dd241cf50e929eef4b966ab0b526692838972cdeb2d1ea4b94f59c3c8ba0e29eab59c65ef1d))))
(k 9 14 0x5089568c24a5123509a23f4a129ad1528a123582af0b96090991afc172c121268c8e06424a50a12750e206851fd72bf18e398fe424c7998554d1a68a1345fb33918448fd68d554f10689d8616af7dc9c1122054a8aba50d5784748f528b94f8c15fc6414b3d27612e9818a513eb924e49e16af7dc5c2bcb980852a2aaf29cc774894b0486c74899d2a522e3056a1fa9768ae6070f1464b9a611d52913170899ca468ad1d5e16ad318e69a7c405a74f14222e52ce49ac2515749234852d53d1749e02af8584fc9c5088da7b1c93891d3c91c9e16af7d8af31c972d4a71417e901699bc80a124056b230e9406864f52b69c5c2832b7495b4ed431353ba2f4f80c2e1ed708f2fc5fc35360c7508b354d1711750c751f1913d47a1f0152845d1ea508f44b044cc46c5d82a12569dc040a2c5cca8d285830d10d4867693851d3c528e7538bbed5e4044056a8916a970932863249e02a52cdae1f721404808536168cc85012e90b464fd40a5c53cfe17495a4f015aacc0bf42c364e476324650d859fac11528ca16504939fb5345d194748cc2d1e87a9572f7)))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [101] [] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
