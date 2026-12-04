import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2`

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

def rootR113 : Nat := 0x2000000000000000000000080021000000000000000000000000000
def rootB113 : Nat := 0x9e000000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 108 ∨ x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([127] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 < x.val ∧ x.val < 113) ∨ x.val ∈ ([115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 94
(br 125
(br 147
(br 83
(k 7 11 0x29b5514679cd47495b978c14c5e683b946aa0ef901ce2f433cd2f9e8e93cd2f9ac04485d213a609cca32edab190e5305aa28d2179839946d509539946f30d551b062e355073cc2ec4ede67390b04c71503054d2aa8daa2bc2bd5a609cc6485756a8e864fc9d1f2af1461dce62ecc6c197864a8c31aee0f0d)
(br 87
(k 7 12 0x163431154355aa3b38a390b047ca323e48795a5db061a4d53f0a59a982519de032f01828db3d244689320e7f218a89aa7f1580bcc4981076146d9c948234ce8328c93a6c862a24ca2a9a12a91a49ac3895a838692d29aa2a930d15a72cf5f3070a59a84fe6aa6a24c1041d548d2d69b0790929106ad8cd4ad3632e9)
(k 7 12 0x671d210156d9e5e525450e55698e0ebb1153e4e21d70d488eb41c97a9af99095a5ca8c4550135480a1b2f14ae939956699151f2839830d0ee8bc054632486a3274d34a69d32b14d6a9e7175da3c09539d0d5a1cc399a69322a7ca028f6a84e9ccada028f0b12b50139a4dd21ab153ac1230d4f52aa492f80be546bf)))
(br 135
(br 136
(k 7 10 0x3154a2144f94ed575cf462858b56621cc9b3cc5499a8f52847aed824bc4dd1c4dd0dd72d10a17f4729e22e875d988579cc576323ccf468b349893715aa7b4cbd4a54c2e4cd96d0c2be861dea6a3cbdd73508b5ca0298a7a53d311af3d998af13e4d55e531359e9559099a679b92d12a669695f93d3ccd68715)
(br 116
(k 6 9 0xe514395a5f3d18a798a69cc5f94e8572c84989311a2a59ec6494a9a548c1338cd758b15f8eb2a4cd4dd5e21d772d)
(k 7 12 0x17f1512d43c042da4fecf35808898688b1cc98c342ee5a214bba6854a2c732ee6b0156cbc485ca10b21098a15634308c93645a9d0a35ca75dcbe1a29d434862ac10bb29e56968b1176872fc22e8697a9e628a843aecbf0bf989629f0bb1cc8b989828aa9e3229c60a54459a64bd768709fc654ecd26a1cc85989338aafe02d526a13f3126290a9e2af3)))
(br 117
(br 138
(k 6 9 0x988af80a1c80a62a714353856a355329c9aa7e2f111462ed0e525114c54ed526e5197650d3b22c4de4353579435393f07)
(br 144
(k 6 9 0x10e4ad4e8bc444d62227c4698ae58bba45553e649ca80a6e2bcaa8c582a036743cbc27d0a4cd3f5d90554945176af629a707)
(k 7 10 0x34e5ad5404809aa27c87145544cea77492d41c96ba62f0504ae86a7608870a39fa9daa4c44cd524fd772983c3414ed59ea1a829470cea79a898a6b171353550e4ec51cd53f1f05da1caf153a3afe9f3893d5552b2fa292f4ac2acd34f851973355fd1c469a7171474f9472a72f43aec5fb365b11)))
(br 153
(br 138
(k 6 9 0x54e22af0f915f53889aa8706728daa4d6224d5e60d282a2e86a718227af926a69a7e22485e6d70a728c79abe8621c90a7ca32a6af6284190e6304f4386b57d4da707)
(br 136
(k 7 13 0x9521c9aa7c2b8ce7996f0f27310e7488982aa49ab34c6a70539ae6344afc589f2ab1f21f2ab458f93b93ea320e0f20954ddb51a0ce8d62c1d3e3e531145adc1d0e54c21d1a632adae4f418e0e60aa30d27aa8c1452cd54ebb20e5f85fa2c8f26dae2142ea1a44aa44496252aed0e56c869379ebe53120a35e7aa54fb4c14aa93366e19a5d95cf353945534515524fd4e0eaf)
(k 7 11 0x101538a709a99d4ebb7489aa9de63160f0510782c7c202a714ef38288516f72a0abb20aa914621c9f5db1441552d383c8418d4e35c53ab490a2469be65e11691a9daa05dcbc5da8d36a70bb34e5ed76089b15aa728c3188718d5221d8abb18a54abc548bb0c6a994b4e0f0d)))
(br 159
(br 138
(k 7 12 0x18227e0e4c5214d5e6d7182335aaa709aa3ca76a8c525498a3de626c8ca3c2247d1c49590a7c535298c92931a9e0ebb20ed3121609e620b29116499064d9e634cdf2183abc1c69280a0e0ce80d0d07578d526290c5c8ca6223643074f871119a69214c4a1c06ca69234f92628cb554ea3)
(br 144
(k 7 11 0xbea334c26c1ca714d8953495b3ea360ebb09b9789b839e66992f41d76d71822a4cd74a0e3a48c95b232809a66a415372f14953537075d8f9304334df3b24d46a71462ecad539824dca7749017990b3144189b33aec82aa479b360eaf)
(k 6 9 0xe923c5499ad72322c49f3e62ea32ba35552d31d29ba0eaf04fba6323548ca3e2e09fb18e30d18620d5e1c53f19838589c4ad136c16baec414bb918a934c8293580aee2ee5)))
(br 105
(k 7 12 0x1f2d50a313d5dd4e2e17e8929480be68e978a39bc444a92f6bb045254f51d5221d770710e4ec9bd6c4ed3762be622608c52bcd72ee0f211ae4c51f09f8b89f6bceca9aaa57818a6899e8b214f815c67316c69f51cde2240428d0e405314fc5c518a34fcddaa21d1f14657cde0f15)
(k 7 11 0xe914a7cc444ab0488cdc20d5266c1cad9d2799f2608a94de0f2120e444a9a9c37c1e76060a7b538cc1e3e13546aa6458298ce51cd53f110a99ad8b079bc540e24452b174f92f6b87cc7c529f260c5c27e8f07b18232953165a3ce6b174ac262a71e69f8b9079181bd36d7105a89058ca9e5f6f909351199e8879ac7e2abb)))))))
(br 85
(br 116
(br 117
(br 142
(k 6 12 0x832fc9f10644a7222d7f3726ea1891d0d474dd864de6648d37689dc3158622c7799bdc62c5c4da6a19c234ce77034a14cd46a2c9c95d4e61e7fa1a9c272774fd4e4de2eb7)
(k 7 10 0x1350672de4618b3d8794539446cd66f2121f11129878438ef572de470d1119888125443d168d5c8c39c89f2dd7630c9f2028d66cb4889332ec61c449bc3e524e45396eb511a29d633309fa189fabb0e464d5514e49fa5aa8a73371725450662cf458d262f05))
(br 96
(k 7 11 0x13713391c0430dee8197657c643dd3391a1e14e852ee42e52025697610a9c9a61f0d056a1ca781a464c529879032ee32fd099a1e872bd6240539349865dcb4729ee29d233093711e4d95b2d0a5409123ac66723dc7b89b87a32a74288ca9d771d)
(br 82
(k 7 12 0xa1a2f054648b9fb31206d120a91a1e4162f011ca7ea6a4056a68c2c99905464fd29d760892991e7757879c65eec30f735d1635cf7618879fc8b2ed4e1465dcfc5197733047a868b6ba2e0a2852ed4f0f9890f8885bcce020fe5793945c3da31d)
(br 68
(br 142
(k 6 8 0x13909b53a14539fc9c8c33f93748d1942bdc35cc24fcc311e699c95530c309a50a8b13f26e1de863456e53ae8e5484d19cabc6b93f3954ebb)
(k 7 10 0x4649ba7f214b445c2c9f95e4b5ee5db0c316426895e22c5aabe163dd054645d9ee57c85861ee99b0e234513622cbb61843e42e5b8861b9461cb6233113590a623dc3b9ca7f1063f6668b0e5185862dd6aaf9c87b98490a02e5428611ee5a93a8d3960620a613957669))
(br 145
(k 7 12 0x19aa72723cd9a1626754ccc98a4222e539a29d0b982a2cb59c89520290a359a22d172d5530f13e19c339852abb05490a9b0cd53468c74ce8d8782a4fe4750a9b0858e99a8d7b9760e55ca7c7b95799afc28a714288d119474ce8566a9d1651)
(k 7 8 0x25b1726a5a9194b5173f0b14391a3f48d2a51733116475114788b117574fe32bb26613efd3966e20c68b163303216468674e92d3f4ea13ad113e8ec5d8a35d6a11a790b54698446c0c234ce47aa5cb0f))))))
(br 126
(br 104
(k 7 11 0x4448cc5419e6e91be41d433cd6623cd4323a989319a99e465142eeab3126eaac75f2b123287a6e2bcbb1aed30de9ac3ca6232871a6d724eae2ede60ff032ec46b4d6f1323a8c822dae33cdd198a88729c3599e46cd0a8c75123ccb719d4319a5dc66464749dc644fc462b05)
(br 97
(k 6 9 0x1231eec108f529826517e7b91e6090f2c4cd3dce30d20a7ca2a43d231f32d868a58ca5412aaf3b847aedae215053388124685255eec50fe0e2d745891a2a35c45cc61ebf14391c14ce4b51947deeb9)
(br 83
(k 7 11 0x4546ba46a48b121e93c46aaad0ce454b112333b3433c15163f882cfc9bbdc8ec3daeb92869fa562c64e4ac60c9ef2256f70ce7b91538cfdaf190215158794381a2d7e0c133c0c2161e81a2d63311263368622d7f0d)
(br 153
(k 7 11 0xf91498f86721eaa6bab4a48a3aa9498f9156bae41131da89f247502c5085334ee9392d51c3421cd7898a35fcc4468ad23ab93156e4748d1eef96b90d1f27721b0343851622c52e428d7f3121aa4973353353e6117e3ba621dcf747931454a4bdc8ab3421535298f947c4dae1d4cd12a56a1c4551a7c9155f99ad712d7cbde1a8b)
(k 6 8 0x25491ae4771434a4334a57bcae328f27e9b93f43e564dd3f27e52cae32d715a2c5723b9374394327eabc4daf31)))))
(br 121
(br 138
(k 6 11 0x50d1957a544595eb9186c516a61c9c465015aadcd71724a9273f93349d7643d3345a9c262ad314cd4f65a1769f91888d0cc52228f13e90cc61f17)
(br 130
(k 6 9 0x12111a4d845b5ce31d31490b44879334adee1af2110142a731d9fa248c8809a288cd58623280a148cce63aa508e4646bc056a3dcbb538b9404c5999a323)
(k 7 11 0x1fc9b14d8bab491a1eaaae42bcef2dd725444cd0b3162c741ef23061ce5ef199a92727f13968bb13f4cd275d9ac4b67e99a4ea326623e4ecd13544927538a5359274b51e27e4de66856bbde3b011213dd122b4d16089ecc53e394c1589013147b9ae8b0b1879197ba9c2c4cd87b463a1019a89f62bdc183357bc6423d4a60927988f762cb423d4a608b198c3d8711)))
(br 136
(br 97
(k 6 9 0x10d35d27232bb0fe5293d8a8bf98c3c4dd19ad94a7cbdc1cabf98a1aeb0af449360ff374654ec12ae5d8cd18abb4166629a5dc643894780cb64e19b4d2869ec5458cc61e8f)
(br 104
(k 6 10 0x11515f3315f2716f030c181c643066a2ab3719b358583cc553e26a793363a4d4eb58c3c1e53e4691d27c62a1a8d9086096f1d3e48d89962d328a52a2b05)
(br 83
(k 7 9 0xbb2e47297f31133a7913152aaa1a624161aeb0799a8fe14c75a6267428f73351e9f0e54590d609434c50d75ac43de6623e4e4c52baa8f740d2724f159bbe4939ee2b48f2885fc0d27aa94323c5f963318789ac3caac9c6bbde6e0cf2b26b0f14b273de331d)
(br 69
(k 7 12 0x50d2b11e7c91b1721a5684cd128f2b53e4c52b1a7334ddf253e176121a608bf35c8756887a6e486aa3cab43dce28f4f833d1d373dc47b5e3a55c11ea58cd1cd71014c61f4f85cd43ad723ac7ba3c8786311ed323666d78e8405316b90f0f10e14a98c3daf5d8582566ed721df235c871ae439c4894fa1407596c35f20e28bc35d612d33a6e1c50ead10a9aae662b1)
(br 139
(k 7 11 0x4c4912e475a1475922bb0aa2ecad488d35cc54cd1a65d8a334cbb98862a8cbb34e2a9f17623487698ad609d6b10d39b9311770d96be4988ad2a99a4348aab522434c543931588435475f22a9ecdc86cb5f22249531419dd6ad12a62a8d3e61)
(k 6 10 0x35c3160695adc81a1c628776b89ecdd2d25b4d145899ee9ed7d6f1d18298ac41ddae57d374b50e2242be6ec55bbe434dae438ee254c53384299d5a26f153e5469f))))))
(br 96
(br 134
(k 7 12 0xd14396e2aa879dcb755e2630cb57ba24428d1439ee484f73456e9b045a3424e654565aa343ab44562e5a91721e852d56221e7716a8bd5e264048cc5cb57ba3c6190e232857b96209b1a56a4650af7a682dc3e86a7)
(k 7 11 0x1151cb211179894e555211ee93aab1d1168bcb5f21de89a3c2362e45a1ca78aab444e2ad108946947190f91a5ca10ef928e2a30c5191eaa9a66a16e6b11a72cc44cd1747a8c234c39a8858ebde9a45d1549c8bab68701))
(br 91
(br 166
(k 7 12 0x46c5462be4909ee51c74585218aa021227525a8c90130a04518a38a91f5d9311467bc04c269232458e8d30c59ecdd2d7cc5c8a9f25551990875a157e4650d7ba9c8c8a30e2f786ad410e692462a23642d1)
(k 7 11 0x45456a2a80a34454853cc748b879539a2f90c2539d6bf11d3e62e5aa8c99899c062a819017590108999851c062a75951819c475a6640ea2266eb80a163b0522a1731543652b28a309186b461624251ad4224ad20256a1e4627b372632db58a33dc868f780a1ebf1722643b45f24f531151349021fc8323d2228c5cbdebf170eb27ebb4091910b0d7ba9c8c889112759c61ab516a8cb463b39))
(br 86
(k 7 11 0xbb3dd0b3bc4fb4c3adde10a45b5da76b1162168b439171ae9887186a2d3e45cd13fd5c34d0b8aa021318b9a253c9df2670d31172d488911ee969a669808f95890b2c4d368a3c4b5378592713ed399898cb44fb4e2ea309f8a9ae21e671fc9ba8e2e05fcc62a8099c7f5387f689174b48ba1e96c0428d0a58a031d0989554e4e50343c3419c8751935234f94767a2444d52946a161463b315fc551743)
(k 6 9 0x45469a2e5abe4204715aa2f1926614b058b9154fa164b5f30120224e8bc35d62329b9c4d30ef34d3f178a896c5df29526210e2a66e69c56662c51d22a96a3282a7e2eb9))))))))
(br 105
(br 93
(br 91
(k 7 11 0x29482a644c9f43948cc55055493e4653140438a029f5a889a0b014ca3c8aa322d61a0d543aa443a948aa66262641f62a9f9089f25e4fc6422e9f9d84f9f4919f89f99c060a8913144501484fa11a838b846c543cc748aa232f44c20eab214cab4828fd23d5a554fd27a3c92fb4843c06ab152468e88f97c15321fa0ba7d8acbc44c84479455252144c153ed1)
(br 67
(k 7 11 0x131a9a64fd0b14ab04d51178aa22354c18c8c135602232d52ce2fa7c3f5a2b19899c6287cb54c18689545826e2a2c662d521ac13e88acf4c50fa27c8ad4d8b314c888a0a993048a8c18ca62671054c9f5a32f0fa4f48acc5014c88aa7da28f12118666688528a5214fa4cccc4cb44c62544ce469b458c5224a51064150d4aac62f07)
(br 79
(k 6 9 0x1c62290cc5191113e9194452144931475217c88f87d90a32d5232fd1f22c66311ab99c14c673e91222433a55ab17)
(k 7 12 0x1170c70710727b330a9adcbc4a8959999d1627a4aa944467a90ab4fe26441d32830a53e95a8b13358a6cae484b1304fd056932608ec71a99172f37b5c26cce8388aa4288ab493c05074c84aab447cce93a650768abc3890da48b5778d12d488a2a999e88b27699898d50d14c65e89ab4de8f))))
(br 77
(br 104
(br 151
(k 7 12 0x3ea76455d65715e4784d48588a0a8ad6c88bad3e67103478214719ec45194353ef7067466721f45c99ceb87875a153e8715a3f582414e216ac13088ea94b59c9194450a2de9fcec3786f278b533d6e2ad7)
(k 7 10 0x2b93e6bc548e84051ef721e1a35e2ac121e35e664566e21d05234b110a9fab93d4c51f093adaa6456d737087a9a0b333393321e99a1c8fbdc4553f0547c4428860a4eae4648cc151e1627bcdc416a71f20b331398fa3298c8ccefd))
(br 90
(k 7 10 0x202571ee2b9332f0f7868f7808950f70fab13892b0d405aec111d13f1598a323de1a0ef0528cf780b5490a2a35e1a80838a0321a9856e264366643521466a64c51940647391213be669f9194c521406a71537890d6d2707)
(br 76
(k 7 11 0x47dfa4f448e7290c1e0a19d078aa548a915908456768986ba2e665727e22ad091d2529829491ee89d463a8a89f1159bcbd079089f13f3388b1481a1e998d5103aa8a362c75f222287a1ca32c443c4dfa41c41a1e4f992878acc441507918aace4e541439b56421aa83c853320af78e84a96b43a2651cdc9b8aaa0a47d4e669fc1e2b01)
(br 153
(br 55
(k 6 9 0x6bbf4809237ca1b071826a913415317ed7424331a389f7b886b05ae2a7551fb234160f3904595f6b25e48501306aa4850182d4e0e305af15)
(k 7 11 0xa4ab50d44c899ef0135c5ca0222a6ac06626b86586a1c1ab2198882a3e0286a7c4c622808f9444214cb0d406724051120f0d548d78a8a321483882d4d2f88aa45191677c550e0ae27a3c4462a674f9f46095e182b16b821b05549fa7121483a2a2ab0d315f252a8c98a0286b050e0ae978cead25e3153133bf53e61))
(k 7 12 0x8726290a02ad080b5cde2070d1f246c550ec1090a2a9f339ee207214550ed5060947153792143c1c839ee6b9052c53e22a1f64286dac306423f446c1cc18ad4d131832343821e335b44c988f721cd797a6e89dac23e1e27c572228aa3298a1c98a32d7979214bc58a7c8c87d4c62a879bd4c1626a9fa673dd3e43c8eba8b)))))
(br 117
(br 91
(k 6 9 0x27d0d16a1ad3301049a7e2a13f1541602404912428ba7e1a892623e91d03c91b3735c553254c90a7a7324e2ead115273053962eb9)
(br 79
(k 6 12 0x8aa026723e262891551f67a2aebf98a3ead27a98a3ed133c448681f67a8fa62ad254ced508aa65124a8988fa38c45a24544b4faaaa3e346631156cbc808ad98a1a8f9310579da0c5f23e86a562ea3)
(k 7 11 0x4748bd4cae9533dc9daa7398b9fc122d58ba1c24495234c621a956a95a20a20b394552b01083c850135ab532454519ab0d147015a84192f49ab4869334dcaacbe2b0768abc4588b56857262b55192f13a56ccc1dc879893180a6622bf)))
(br 133
(br 104
(k 6 7 0x11f112b486a2b0725efd0ad86849cbdfa08389a94998aadc2b4b744642262b14bdfa16f2126e45cbe2a9f)
(br 90
(k 6 8 0x833545f8b727cfb1515e24d6e4f87d51c6441d5e474c9146835b93e13ab727daf0d0bf6a8a3cb60e28e7301)
(k 7 10 0x21c2a6422ab3948456cc62ab724248498c565e4851d9ca7c3f4a3439150ce455216bab48688998bf53e21c3f50ebf1fa44632809310fd98cdcd756a7eba8b09f7ea2a22b4911590a2355568a322290a7d8a22a2b5fabf0d72b5fa11355324ad8aadc88889146c57e8b725f378aa7e6248490b949fa4f1d13eaacd60299)))
(br 69
(br 79
(k 7 12 0x22b2144488b449088f998d53f647311125191e35647190fa5191e1ee8f35e660fad591c0480885988ad5292121a88cbd128a87d2223462b3d0d58e9fa889378acc4388de17ed721d0b0d0d7378d74751542c066625f0d464389073181dac4c5124346bc555a2328a91e7125e91ab489086bdcc28a9314050a589f5aa2622263286885455a32f11568cdc416ae1130d7ba6e26b696bcce235b)
(k 7 12 0x21c23b07a9a3c404465139ca2a6f479154c50f6b266464f9227310ceabc8c56c55aa2273115b231af157e88aab44565e10e6bc548999c44a783ec84214b187cc6ba99a2ad50ad6b8b11576bab662fdad92f1bc43856b5c8742856bf499a2ed5378fd354ad58cc43f52f37be6d6bf))
(k 7 12 0x1332f10e49b546a83ea665eaf1325a8d12234708ac05aa346232757a3c4de2a5f91e439112fe2ea3024d6a4ccc57e2620e32f3563280ad51e465010c1868b58ca025921a8ca02853e85194a7d5c880a6497a0aa568adc6b))))))
(br 95
(br 117
(br 116
(k 7 12 0x2d4c30b14195e20d6a9d15220b014389bdac31a063bd5c4156a6741a6482871404835a92d14391bdc42a166761a7c19ce53b93e0ce8d2a527418a196e7740c91a7ce6a710f27c4fb962227e3a474a727c3393e639a92d40c26271728cf5126e48eae27e5f3521a5550f888a78ed0d1a26a874de1648c90a224460b2f54a2c4de429392120a5163a99b5893c451f42c2666e93c76ba4056aa3)
(br 136
(k 7 10 0x13d4c52b2aa21c8531d0c10e8b5490d4f92d56818cfa9f5bcccaa8854d5159888b20aaa9ae0286a644748ba184fcf5012570d8283392b50d1651a34b749eaaa70ce0ce9d2a50649d2b50d4e4c50d5553e4c480c144f92786d5532c3)
(k 7 9 0x8acc4c513545505554d70126227d014c88ecc498c056aa30918a933868a31378aa2c454f2a79888aa2df215e9909a98cce40480a631543a2e5ead13e202a9215320fa9f202b521a8e8852d555a6a9ce623b4311598a0286a648693180ad546b7)))
(br 69
(br 138
(k 6 12 0x465aa4c5fb0f1011533188898cdcd77ecccab84c4d723e22a94d498d0c98bf66646421663433f61f5b2628788ca630f43856c3daf0b)
(br 124
(k 5 7 0xd521654cb4abbf486a22a1952435faf726e9e8fd4de6303)
(br 145
(k 6 10 0x86c3c85a86ad10d9989ec850d21b311579ac061e28705405eed5101a88a79a897c05524051d13e8ec65ee2c4a1a16850c658aa61ee913143666434e914eabcc61e28aa1c648cba5eefd)
(br 152
(br 129
(k 6 9 0x53c3426ee5a19458ca6a35c8785c449ba564d5cae90b944c5f438a1a9f0f227556b8a6a86a7c3d5553a6efd)
(k 7 12 0x6a8c327dca2163a20286b548eba511468e928a4b5cb11548890a7398b5d550b1d11d44c4d0d7eccc2254e569620e5436868ca16b128735b78fd23285a862b4a77e90c4468685a32286e57eac44bd4f958ad2e68735ae8d53a495cd4576231923a21dab0b1ca8c82fb962286d0cb5a6627cb90a72f9ae43ab44fa26bafd428b11ca5a5fa85287350fd429119aa25530f))
(k 7 10 0x1871120221535889c43a6422d61a25a9f30e22a913781842a6b114061f0b23a8690d88bf44d53743cf7428b51ee81cd5d26a9fb191199a89790b1d8788bc051d0c654c466620a9926e82aab112324dd199aba642464abc45fb5b)))))
(br 133
(k 7 11 0x27c3a515b1a0c24d3224d865b0674f88f355064984fcdc9324e5b8c5554e916f3133a0d321d2835ac0c3e5154996a07499e4f2b0e94bc8f939dd86af24e2aa99262b58a827e07550419f66280ad5f2a3)
(br 53
(k 7 10 0x1f28a91541643032622de4627caf16ea38accc5b8aba7c8f819233e5ee3551525af951c5c648aac4505454ce48c6abe5ee40c4fa0315202aabe54622b0157a645b98649c4f99e062032d4644062f2315a5b952f97b89926e93b0d233e55f2b)
(k 7 11 0x28647ba44669b2f1195a94ed510d3960731222132af28d0397898b945195f016ac541f49988880ad5aa2a4c551be43a4246227e9d28912259d4f989f3034187e95a5ba9c4f8ad35498bf54f0f0894c54e112a75bc9ce63f433ba488893748937ed3493be55e2c4a71113f54e8cc0c1328bac497a9d270f15e3f4d5538b52650624e879eea71d27eabd268908f16ab7938b581be4b72b)))))
(br 100
(br 83
(br 93
(k 7 10 0x1154148a95f43e233d0fa23d15408e229622455831920e49d338e883a233316e83cfe0a3044652a3369222e7a8f24e2dd2f41e7f558ac04458f25188d2be8c9c497a262a30449e227d57dcb310de87a461e437cfd46416221e53f48e0e61d232227d0fb3f5b84bcde91d1444c544be1e91a55830d)
(k 7 11 0x1275b9e625e95609cc93a1e49d0343d2f4c8f76092740cf75b8478c7111eec125e3491ab711a22a609650e234dea39d96c2b4829caf322ac1878ad0874eadc4352ac1819434c41bc43d7d830d2328688d2327198c0c8aa32a18e5456621bc8aa0e1b3f51a6c4555a6084de66638890f28c43e86ad21ec1218a32b4819cac1b088725438c5415d2a22b2f43b040d240cfe1aa34d91103e9a64705455e68b))
(br 91
(br 90
(k 5 8 0x8913d4064e4047d5da3c819768328c448fa2ee261c475c060a12d41c349fc05469b)
(br 76
(k 7 11 0x2b6aa628f71ef23099aecd651d56031d2065d94626c918732ed8265a29031772362c34a8a22293231d73790b941829fa6e02305120f2eb56828d234926f112463ae6f2113fafa6f3162c542d9033ae6e18abb27e9b9192118b5117675851cfd37018e88098c40d073b1d6224c55dc8d3f05)
(k 7 10 0x834f9462ec35e7e8522ac14dc044dab43e54625b1126e41c8536c508f54891aed3e47511203214143ae0a60c0c3061a8284fc1602435214b4e521ac1a7aed367d11e1aceb568315ee759ad3a1ac35bac62aed3e106bb3ad4717)))
(k 7 12 0x56c0c48d32f7099a0e2210b8acdd5a8b0f3908f38a9012429ec450d242979e7159990508b52c4488a42ad10d4aa42c187921416069b0954c8f33065a1a50f25e4b51539626518cd5a95c4d860c5d466f47826cc597a643e92ac118a2643ea3c9ea5e7cb16222660ea911747888be50726488c5d8aa34384350526286a0221d8b0f1018298b234ccbc4f5313148ba3e1f1112d18b3391c1d3ebb)))
(br 90
(br 93
(br 91
(k 7 11 0x13f27f05137211134d91f2d08d539054789fc141a4719fc65365b1195192d89919749193a4d108f9987f9fc060b5f27e4fd46354f2355d228c308e24fd5374a6e5a45507202a51aa8e87d90cfe0a830a54493e15374a65061a298a42749e4869014653d4360a54c9f74d448687d90a9a74cfd4e20268a429fc1421b21449133e93c54d3f4b51213c4f8d2673eba53723)
(br 83
(k 7 11 0x9f93f2fc6441a470726228ca8b361a2249b151829272e9467d11acd8090528c4488b234e2cd8cb54909a20fa713443ec86325449da4f551213ec8e02f30de949274a5214c61e242692a69f9bc6aa0a8698c4150da8a6a83a7e4616b34c8449cc64f9c44f92734b4632e9)
(k 7 12 0xf328c74a0e0e280b54f3080c8ccee92028cc1d360e933a0f234aa7c2241e4a38683895dd3313e68e3e48cbcc98a028cb562e264951018a9f2a39393f4b42b9861152bcfc675f1623363261a0e0e8f2461170187823e5aa9464534719f92390a6e0e20d0f106a51314844cd3f91cd5069925454a328f20e484ce4a891a0e98cb4e5389210df2380a6dd2d7)))
(br 77
(br 116
(k 7 10 0x2a60f2118275c34839ee5bc4c839ae20f334fd0389a3f051395789f35caf28e7e50d5b44dee106b735e071914e9984b5394fe02b77586bc65017bc8c2427dae86710d609de721239ca530514d97c354e4e51948443583291019fa462a73960cb472cc5af0f)
(br 128
(k 7 10 0x8b2bc83a2a4546ba2e7e29c3eabe6635e1e27e3ea1ab775c1483887c358241cc13ea5427d3f7996e1dd82434f354891cd49ac64144fb212ba4867a4cd2f1af23a8c750af70ae4fc428673ecdc8aa664567e835b84fe428cce441d379fc54dea3)
(br 140
(k 6 12 0x5ba0e6a983214e427cf3389a260c54454c15ba8c4554e6b86896260ce43898315579474745898339455473f0d7455830f0829473f5b8b735d830316e2a48579982f7)
(k 7 11 0x3ac48e730714e4fd3e90c5441cb728e422670735481adc5ba8df22dc5396f1308326e675ba8e2b3116e19d0f12ad713744d5eb78a91d21e47dee90bce0ad11d69186aabcf728cb73a8a70a751b541c55f07146b74189cbac6a96f2d20e5bc8d3e4cd033ddae1af311395783bcbd4e1ee8f55d2f6bb061f0d))))
(br 117
(k 7 10 0x3a507202404e9ae8e92243a60a21e7741e1a959c8a335477c1e2aaf0e94c482c0474cdd26b71a241cb128e620a38eadc8ec1c8eb0602273070e6b7272d516f231ab0f8689ca5213e5bcf54326b0191c149ca528788391c35d2a7)
(br 69
(br 83
(k 7 12 0x8ac05aa40dd25b10d3a6669fa0c958f7af93f41c6427e858388ea6b0135ce560866c053110166a2a7d6a91d153213dde6207171e681c6479897d6e6b2174cdc9987b90166b5480ba4f33183e9d33f0fa74bdd3f2325e42a6a5883e9158ca625d10d98a32b16a9394c4338ae4c5234fa148ca62b174919455e70f)
(k 7 10 0xf33a49f106999194c48ac061e8f1d2306324dc91d5d0f0e23a61641cc18c93e721d337186773990d123799ab0109f4066ee92161d2389be33076687d11c1be33078aabc3ce6e3cc9ba7ee94190d4044dd52e90f33a66f3f1e6465d2f710d4049560c3d86d7))
(br 133
(k 6 11 0x830e93989b9cc8381adc11f1913f0187b0c3b844cdc809d30f20224274ade329b96d2619a8934460a5487ba4e613e712dcd501a51283c8632e941abc465064066ea3)
(br 45
(k 7 10 0x728f710703749273ddaa1831951a9c749358092382893a87018a86a9f30120e1a1df394548acfc749aa79c9e32af03ea4c8d0a33de028553882a2b014792128d0513340e627994ae941adc466066a8f314e6f14e4a91e63101465e63e5aa295d246582935784794f031d3271194151eaf1de80927539033dc7cabcfa930a5828a574a0d6f2b)
(k 6 9 0x44a4e736a89360a9c20e06b70339a439a645ba4dd23a54a7c8449374a9cc5ba1e3a49593a4d82af)))))))
(br 130
(br 117
(br 91
(k 6 10 0x27d1722e47532c513e27e2eb91d21cc934fa9c4f89117701242889d280985361d254603234c8e92a2c52e62e2e44f9770d23ae92a22d71d9fc054e8d)
(br 83
(k 7 11 0x2a6809539b93b54e1a6f2aa5547d50ca39ea0257c4ced651a0e1b111395ca562a27d9ea8628d4386b5444501484fa4a51da186f2668386c1c3966a20c81c4446c3e5226a6750e462d73f4cc4fe028d50e3ae9)
(k 7 11 0x2352b171d28390d41d323162e871439b8455219ba86b96a9377488d2029b0de3a48daea553218c831bc1f4839be0286a64a1907869435c89b20e6f62b544451d418dee999abc6a89528662c1c46a860de9123b512929bc858ad508383a6ee95789ac051127a8688da1b541c64619e2ee941d3ec3)))
(br 93
(br 55
(k 6 10 0x1191214fa2428c9f6ac5c2c5325194a8710f3f4e952b5c3a4979aa87408f33a491bf5a24bc5465f0f09935491ba53646ccd3f8090d28c8cbcc8cb5642a7)
(br 65
(k 7 11 0x41cd71fa4651d48dd24cd3f6a9332433f83a9c295ae43c478896a9fa74ccd3f539234cc8ca433f83b0c45e2a225532c62231519345fa0cf2374853a2f156a933044b55524852d46c5e0e8708bcec80cce2a83a464b5294867e4ac9cccc74cfe3a26d170e59987d9fa9daab7)
(br 70
(k 7 12 0x1e70124299a1e3ccd59fa244452a08bd25236148511628a78c88ba669f96c6a9e627e6b5bd7c889ab0f80c544552d2533fafc1c80933838688f3356026720290c1d3e6b8406a28941c68bf50e45c356027d2421f48980a644db456e20e992a2544b61f642d52dc9988c9f6427e99d4f23)
(k 6 8 0x1d2a54fc6a9d32312a444f3688a774cd44787d3450e48d3e3a51153c6421d5e51b146291144a2e1f4c54c89927da225f032be434e991ccc90cfd4eb7))))
(br 77
(br 55
(k 7 10 0x1ee99c8c3395e3ccfd3a61e35451a94264d579c8dee29c6a9d279abca39fd745193741d5e0ce59de7237b823e02a51e64053229dd323879073dc3fa9cb5abca39fce429d07578f33f61e28c57c1c41cfd232d557946a79fc547e9d2519af03)
(k 7 12 0xd121e7b8a705b19d4f0f13d595a2f791a0e85080c75191e674c3e7e29c7ec3c799fa405aa5bbdc3144c945e66a8995babe475d2528cc0c6b94e24606518b913e80a9cd74589927ea72225748f80ccd5f151460d53e907869d26ba2c5ad6ea39f8518e933a9c9fadc44a462de2a2027d3a50d83abe664546bd6c6bbf49fa6691ba45795b4549ec8ce953bce1e3f4e913b33b5c9d93b9fade0683))
(br 69
(br 97
(k 6 10 0x294a911a41c88cdc839bd1222a8d1d2839bd7241a7c7491227ef33b9ee234489bc224e22ea0e0eaf1074193f37a1e8f13f4f88326ef707f4c91e7ec3d4ad7)
(k 7 11 0x214f32346f20c748ee1e7194049bba474b454a2865c9a2fd12ad50fa3bbce468a858a46418df331158c9fad183abc43dd23a431926fd6b83ec8c31ccd0f798fd3a4f341c7e9d30f0fa0faf341ce23cd07429d3234f8d1354e9267070d738a422e6223cd6b80c54748fd3a4ce41ce94f9431f4e979c8d1a27c749337998d06a7))
(k 7 11 0x27e4462b03202f71aa1198ac0d1ab70b73ccd591a2a11ea72de7eaf062adc72a02a78aa8c919a28189f89f4fd06a30b940646f75b85b86f83ccc41d2280841adc5262b074fb455e6b2066181ccd53f6470f40c48ca5878d53f5ee35468bf67e5b5386894b03292344e613253c8ca52dbdd6e29cd11ac5b8f32da24539a22dcf735c8c7e87b96de606f9998677748835ba955f2b)))))
(br 135
(br 70
(br 93
(k 7 11 0x15a628eb3052a5704abce2e9f182254b13364e254b13362e8f1fa6a856cc582132305a3679781f53188a03151a280a22890d11f486345172db051e87089889fa5249544c4391eb160b5c669aa7e83369b013f466c451e2029f0d5809fb2321a889558093f98c543367e2026f578f2899783ec548aa55e6a7)
(br 97
(k 6 8 0xce9f182af06699d5e0f26699d3f0b08aa7d724a9ae8b08f35c9e8a8f7429829b1522c4953dd5e4051113d88a6286b553e50c9093188b554eeb)
(br 83
(k 7 13 0x24c4c5fa335aa5b22a4e898a4648ccee90e940646f742a6c689aa355d24bc3c963110712150e58bf4d51aa13f6b42ba442952f3988d53a4fd1d23a4a1bf50e851aa7e9d2a99187e9a44295a444e32f22279222958aa2c989216a92b0cf3d4c445d0e220d59e8e59899c8ed0dd2eb)
(k 6 8 0xe9338e945b0440d82b10b9405aa40475c455a23a54badd21d280c2c75a2a4aa2c3a495aea2a9b4c88930419cf730a2a9b1828aa2e66af))))
(br 60
(br 93
(k 6 11 0x1271630d04d533319e8439a2ad1319aa644c8a9cd582a786cbc13f5186a32d51492433d53bcc14b1910ec59e8952629929486a3aa793ba49a847cd6324d66226247cd4adc667b11)
(br 97
(k 5 8 0x7ea9c7ea7caf26213f31888d77e89f23cd78aa2c47888c655e263114fc2c629826a93d4c622eb)
(k 7 13 0x294c19399a224a5398ad3a439b4616758a5112528c35d08e43c5516af09ac365e1820e6b198cd622445294d531263431114498252a4dfa10d474b198d0c72a2ac110a729319aa2b1111942ba497872cc5352c44494a8526a087b5a14b198c0d15a1bf491885576628abcd164c53d3a422a9f474e245d0dd6a7)))
(br 121
(k 4 7 0x22a4852d74aa4fd46457872ac499ba54e9b)
(br 116
(k 6 8 0x33ccc4ca5a0fd99a95ae0b1355533147aec22488a3aa59988923aa523aeb68abc5ae324d97624e675add6a7)
(k 7 10 0x162a71a2808893ae1aaf1ae578af162bb15e6bb0eae27c5dcd42be6aad13e85298c319a3ad62a7216af3385dcf45db3485ac51f110abc8d153ad5e2a45899b1923258a2c9ea6286bad4e08cc551e872322331547a9d76d51764d515465a261861a2c9b0c235ea6bb89886c8c5d94f3158868abd0b2ed9afd)))))
(br 140
(br 65
(br 93
(k 7 11 0x35c12ab12960e518a55b8a36ac5c839fa26ca57491e2c693a1a90a7f0757b0c839072555e2469fadd36d102bc8b91b56424aec63a45b9d28916ea54560641d21112478ef83b348aa8c428b752ba64e4e486c1c66946d510a9a94a6aba67ea7)
(k 7 11 0x256a70d716252a3d860fa5899ad5162fd2d6e953a2c4ed4ea3054c1c335fa65294839fa79c549fb554e0a76ac54799d2a513f2572774a244fe1626f6305d58cfd17076185289f26e2ab719a13f3b42e2b07095588839ad153162666bf4194958392b52ba5a2af1164d8d15b8339fa19dd20f2855b9473b0a5888b1334a57ecad4f03))
(k 7 11 0x872468a982af0e99f8f38a982d70f75b9461828711ea903ea3d82a327d77171ee8183a67e609ee9b5b87e9829b085839fa9f5db446a9d2839ae9388ba0e9f5d891a7dee20e6090790a2b0b1828b24e48e0ebb57b0c404579ef2b2d8a3246f740d362024f89f7ecfcf70db031ae798b5cfe03151d23a5ef234589fc1c4a8cd6aa241be5e3bc6325f53939073567f150ce839e624238b35aa7ec8d76a7))
(br 93
(br 83
(k 5 7 0x4a8d566c040c7279792183c34979e64087d0fb0d908f327f2f80c5486a62fd)
(br 91
(k 6 9 0x3e4908f98b827cd733809845461a29e9b9089b21e027d202899154067a474691f44fa6e42314f25254d4f4a2a7aa6d4ca6c5d0e9912f8e92786860c364244dfad1)
(k 7 11 0x5692a3360267121319870706722a3349580bce2e242c512afd83a7c809f207d80c550d4c88a9154d60286d5c8092786cbd822af3125f0d7e90118a93c349e8c12b65a304993468af9099989a2fd83a1c568ad115aba5e9b60856cb60ed7)))
(br 87
(k 6 10 0x22ceb2022c4954d89b3ad4e1fab9115b09823e642ad2ae3de863dde70145d74869d61013e9cc86a02610a74ac553641c83c042b54e83c35173318a29d078686a87d60a5602c3)
(k 7 13 0x4063a9b0e9115435016a9fa83ccc749fa80bdc45602435aa4750174bad3ec3042a6dee354fd3a4214a9335d33320210b1d74bdd1621ad51438eba5d6a704c9ac42d3227a74a65a273938576566891d809ac80a6dee15a545213a54d4fc5c2027f56a642b62e3e8ad314e94c9cc404e9309213dce94c88553a6dd6b7))))))))))))
(br 106
(br 93
(br 79
(br 105
(br 74
(k 6 8 0x2434d3e43ec8c3e6423ee328709dc84fa3d83ec849dc7ca697082a32868f99e98d962448ca94a717)
(br 68
(k 5 7 0x98a323ee1a870fa8089797c7162afc46488c34be45d963f48d20491a489922e86cce0305)
(k 7 10 0x4144cc85ea6299c0db214ca663165e8716a4cd0e23a997a8bf4144ca1d8a4ed3380a3c4653131642868bf314be415212433d3d50d22e26643316591721c4ed394fe4699c145a93321809f44f5212c4ce23286cbd0e264872332f4792f2a443a644f61a45c9921e62b1659311178ca02b51217a83ec84f998a657e11b212427ca2ebf25a8ba42454f997a1d8a71)))
(br 95
(br 98
(k 6 9 0x909f4264812250e1ad23491333ed12242674c97c43a2e454ce3ec91a3612222fb12e44c2517969c48b9191053ec84ce24523969233e61295)
(br 126
(k 5 7 0x912624b93143ac425651a69335260a22a98ccd0eb927a7a951868869f66299)
(k 7 11 0x65a5e4144ac050dabc8c4886b1c4535c8952e4713ea5c4890947d0ef91115c90d42498c7d0e890e91f6749c4b1254e61ea6d434a98638fa34b1438e921a890c6956688bad52d1034bd121e52a630539d845d5e2e4bc6743a35733503dc26769792e4bc48e436f25f0f5394d4c495c24b1c850fa388d1f440d213e97226a6338ad6ae48c55d9a43d2d5ca243e8a651a5e2f19)))
(br 75
(br 74
(k 7 13 0x12312d29c5d070d63192d29c7c105909f4ce388c61f4d6224811c4a68d1e68791f434e9968a33cdf73520a4351f41e5a4250543646fd07b27e533890f318308c71f23f070c26b23e8394d1b1925a8c896a82fd3e487a5b1110230c667a4652d748c31f4b90839847196c2642485232429197c586430726690a5b1f4260ac5)
(br 92
(k 7 12 0x11f13d72c8d2d1413ec84969119e8969c4969ae428d1d217cf2409120f25d43cfb0a72d2d4e23ed032628f8d7573cc66a425346cd498a562c4cd918b14f65a47c9ca227d82bf40e32d9e9094b5d21f435838cb4a68d908892428d222a0a427d0a62fa060ac511231502484da1c48143caba1f213e87126acd414204ce298d638c851b19)
(k 5 7 0x4049aba49a9fa8ca02cd20a9089924448a26922247d2f843cb421e5b2112b87a4696ba4e2c5)))
(br 125
(br 70
(k 6 11 0x4b430c244b51929b0933a0f5121e9fc044a90e4b53f8ba8c4c90e5389543c288a72554b3f3ae2e4cd3f83cf48092d86a224b6332f2224553f1732d8b93f22a88ccd4e3ad0e4cca0aa28ccfe0f05)
(k 7 11 0x11f1d258a0b191d282a9c9aa3262c5c8fa5e548809ea6d1f47a8e226c714a8e53ecf6a222e9f9f49f9b487a129fc36324350f06799a7f154258ac91d22063280873388749c5014d87d20a815c840c1491ba54eb525e9688741d3611243d155ca1c4a973179a85292b3d08f5a92b0d16a529354fd724acb63279))
(br 135
(k 7 11 0x23245c0c388cd4488b3cc535c92a232792343893d3e91a5053d3c98ca39314f6b63169e6f65846b2c71233012551f171194789a9c572254c523286a3d9226a90bcc8f46a1c7e8a92044fdd2715a8a90cdad86da9c65922549ab3499a57051e721232405194c6a245cbd1aa7)
(br 145
(br 100
(k 6 10 0xb54d88d53884c04fa44adc449051f282cf52a25426c8d3e8cd4ac846692b0980d449099a4a8b529d099d8a74260a27ea7224318ce958bc642567e30c3892b1796a12c5)
(br 90
(k 6 8 0x5bc34e90e95b8e5839c44860f0107d808809f50d829216689f9c5d2a71d24bccd3a48ba0f21a8874a9d179a87933632b9)
(k 7 12 0x32cc510d3f532a71074d9124a84ac5e325b9e432d8a415724a8cb2e5012673d18a0ce815ca03050fd425195ca02cd0d629cce233413090980a569a335053f4262892562e5bcb5ea1d61e4a33d18a1448695d332f388808e29b2027d07d8b94e83a541c56e1f50983b146186d8b9054bcf35390583ae6428d)))
(k 7 10 0x12130c8fa429914e6183ea7f2147e0a8d12d0fb219db248f896c6483c545cc8676b50e25c89b242c56483691a758c8fd3151f48444c660a4649fa5699c154e2e47aa024b58ac905cd358b050cd4490352ab608d6594e47d4dd69fc662e6f)))))))
(br 84
(br 83
(k 7 13 0x9aa1ce90da7ea1a21a9f9b5d3192563a4da544f52469186c1486890a233d3d50d1e643cc61e28c45d1e22e6286a1e32505212327aa3ca8a430d82a345c85cc55059e88f8c851adc5ca366228e1a21a909edd2b508f9e89fa3e327aa6248441c642467f2343e1ac911a26441a358611a9510d999079fc14e9319174cc87cbc72c9d0efb)
(br 91
(k 6 9 0x7a95a830f54495a1ea8f64882a248f699192b43e53196bd474ccd066110541b0c568a3414e94488c96c416568b9cd1eb5)
(br 67
(k 7 11 0x20a9925a1b50d1124ee0f2d8c90d1b60b171ea4c48cd051225b195052a43d3243d168d1ea4b58a3d50d4c916c91ea3e521628899888f25482a261a48490bd4c54c90d254b94590d2e498a2a7c93383b1483a262ed31152a72d3ae3e45497c36664bd0d879412bead98e4e4d472a2a87cc44348fab50739083b5907a385ca627c9054499c44a3ea72d49e2efb)
(k 6 10 0x7dc1c58c5c8c91a649a62c4d332516232812c56a1134c62ad322a3a6630f4c95c89a1e8c869a64465d2b5938d326499a269fad444da68b839ec2548f4690610d91c1d1634d3212383a0d86af))))
(br 74
(br 67
(br 139
(k 7 13 0x7dc9d3520e4b893a9d927f14a83b4c3087cc9e0260a34c510d3ee4e324bf16297388f341c97324fe0d214eeb1f707294b31126a99a4f011c4c1469194b58a3b2129c9059990129b194364e1f68d50453c666a17e46ab65a89)
(br 129
(k 4 6 0x554c9242d322290a1b0f41449e1319)
(k 7 12 0x1f421e8d538579f48b29f094bd3446887c0447e1319a690996b044b4a78cbac4cc8b4b9a707041d172d8990720ed39087da6c8d20afd8f90117e64c44a0c24fb93b944e61e7da0a0c69ac26321f687a35053247da1319a6811b3b84c650543cfb758849169734c99a4efb83c3490927a0a1210d84c9c84c85a624293a9d9221a8b23e86c265a4bc96a131f12f21b0731c9df6f9)))
(br 75
(br 49
(k 6 9 0x8b2048fb0c2366a4588184886c1d86af091848f51c486c851aad1098f9f6222c520efb1fa4b5f28ca231f9e9014451974a94958f39a90993a32485d21ec9085348a061aa7)
(br 61
(k 6 11 0x811a6691c490a22a0a322568cdd4cd10d93c861221a8ccad4f3b109519627508fcd51990bcc6994e18b2147d4705)
(k 7 16 0x13f22c294fe4250146852a36331711995907117579192110d84cb483c8c5390348c409630d84c667610793a4709257111474ee5a91c3462c847d90d41e13193a8812c4529fc1614f51e7d9a47d2e85865a8f1f4fba7a4686a3452b162e233210fba49019ea33177995c1a642075968758c9c4414a68d20a484eac55784ad3f8c9c49b2042da354e0a683c5c1fd198bbcd4ac3)))
(br 83
(k 7 11 0x1027f1c5192126098c3d88123287860d547d4364e7b31afc91a4221b23485364341f8f67f1f6aa8e59e848b04e54261a639386d2564f6429f9f422c7d212fb31b340e70940c3632c910542484c364624e9fa063221286a3271a883fa947d21281a08fb2564fe47092268b88b19e473313f42551a6c3c8ca46979e683c9e024ac9590d31ced051f687c5e22246cd43456cc6758993d9f6428d)
(k 7 10 0xfb18ac91d660a34202694690769ab4232c938ac422c8f87823e9946c8cd3338849868787391a34d393921141424c68d21a90a0a0c7218ca0ca0a4699b4e0eaf1161827c99d5e18c8b2647d314f61827cd1c51c5caebf))))
(br 114
(br 86
(br 105
(k 6 9 0x2428d2fc2369a8f0691f47b5f84c612889c562173171ec348fa8d90a5c2c43ec852e47adc44e025547d2be4299)
(k 7 11 0x8fa1a98931348b15297317097a3499486820834d9414bc856eb508d5b8712124fd0980ba438ac4aa9d223662505179390945d6f214bc8c18d0e25c8f0e231a1e4e404732029dabc45a1c31c9ca08a68e3094566210f550e33188a035f46afc10e31c7d234d91522f019a8f321c4b88d53883a5f5b4398e4efb))
(br 92
(k 7 12 0x12726296a124c62ad328c4090708b89a0ed311599bed0e9b08724e815f8fd829157da9c4f6469693d8e92d90891ba496c84989d27d8e9969c455d7e475d248d2d2d642639a91d05ad5ea681c7c3a50258c8d364847493d38a04aba42294b59e8a7294b57498e4e23e7da042047d8aa9482a424c63ab16982c6632313d91a5a82c7dfa97)
(br 128
(k 6 12 0x11abf3ec1123ea3490a469b8288ba4ea77d9a6991177da9413f89cd5454c44d9c5214693b18c909471722e91a43053e8a51367d9e898a9c414fa972469b2661ab5)
(k 7 12 0x53b044b936848a726e3ab522625e89b254ea517e23a46a9d9229c53afca35a9130fa4bda67da1d4a8903ec84fb5386497e7da8c919927da6c272817da9d82113052fc4096ea30b7908b738a6c5f92182a9d6a23c828972dcea4c50e9b58927121476a30548c93bed330d17e08b3ac1491bed36137054c8fb528b742426d630d1364cc856ae9))))
(br 69
(br 83
(k 6 11 0x1210e940890bcc91a2ecd4695c649d2173355f94a48443e4695a5e99afc9f8aacfe42cd4698c90a0a2d5d225c82a1b2366887c8c87cac11b4d4161b335f9ec4bd335f9f63cc86cbe1e87)
(br 75
(k 7 10 0xe2b51fa4d519434e2b10715a845d0e7158afc749621630d1625ac8666485053a486ac6469b1d24351966a243e57e4d9212fc5f0873ca6c9897e406428d10f988cd8688ba1df6719a917434bf21ab10fb2169ab43e94f35a0a66835b4c8ca5a71588875f88aa3b3d46431a0b2b819232623ceaa8d0633ceaa7492398cd4468ad236aa988fad3082cfcfa234b198c6642b9)
(k 7 9 0x1d266a6460a1a8ba0eb113669ab44848aa4357131698c7174cafc8784c91a7c88d86c8e0eaf0328e2bf4c86988d196d38bae54a32d0740cf921a989535f92f7dcd55a28e6f2aed30b9435a67dcbc649a67dccd3687)))
(br 64
(br 134
(br 83
(k 6 8 0x43c84946fb0af31afc4dc148c8b0a467e48612c905190cfa1473f147512a8732fe12b51f621e8728d9226a634657ec1)
(k 7 11 0x304c510e1927d192c35ba6c3ee4e3ed198b8808f7271228ba357e20d6e112c93ed0ea30f21c59a5f8bf5790543cfb43a6441666416561f6b120ab5968c32bc829869b8e858a6cbf08d4dc844cba61226c415365f90680994a4b15221fa8f1f6969c45456a89668990bf84ad45fb04fa97))
(br 129
(k 6 10 0x424c10fb154383dcf47ea0b1f4bae452932c50848fab782ba432d0e1825a8fa8f2dc3ea1d4623c51d0e6f16f094d85c9f48f91f1742484ad52f19)
(k 7 13 0x14641d3d10991a5a82c7c8aa0afb4b93d20a7d20afb53ae41132d4f50e1f441adcbf1d660a3d4620a8925a90ae45cbec8f23a82a7a7d4b88e93f82a7a8f2428ea0a9e9f482a7afb53c64669f6335053e932224972fd0512f193ed4623464a328793f82a3c2369a9ea7efb0c93494d4f6327d538871ac5190e7d0f29fbed4b0108ca1d4ac50b52942fc52cf62afb8082362a7e88d9ea958af9)))
(br 124
(k 7 11 0x29c434f2991bcb7131435a6435537da1c5a846a9d9216a9b18aa52629969c4c25aad988d37ac843143ed0f275688d539154846f09aa5f1549d21a9a1c90a4e959ed32bf0a74c81e5927dc054a10ea52658a1c44bcb44fe0efb56869abc4c9f68729e5e2d44d94e8d1a69916a15534c8d2d4bab64215e8d1121f6872bd091f6849a55a5aa5c10956a5c5553184a9cd224e84ab50e47d0d57a657e63)
(k 6 9 0xd316a69a3c3a4c934d1943a942c60a698de27eb75aa6c5251e3a4f521f0d43a64465d232458c65053382f9bc5b9f43d50da4a64f221ab14145cc85a697))))))))
(br 95
(br 129
(br 124
(k 6 9 0x2169d12a7a884d54c962a8cb50488fb371ca48cf62a21caa9f642a1043d066a07d50923371162dd97418a92b49d351173d8893b0999dcd53d08b7ad0485d5642ad)
(br 96
(k 6 8 0x10d4541ad2e51b245561ae5034972634b87d42486972b5265272b087359092d44aa652651c2c4386f21e664bd37858b5122a12e6568b)
(br 138
(k 6 9 0x285924255a18535233094f8a172cec8ca6f0b10e51843a2d421b443a2d3245c0f245d0e2f354bc3355a424a1a2d720433cab4a0ae4fa1328b50cdd3ecb)
(k 7 11 0xa105bcae3f052931d12747dd223f4156c2422e9284aa30d04fc25465a834ceab522d431910d8493d43642426320d67d15a992828ca42b595824cfa34cad1622c8ea1a90a64b526f098590915b1113f1921223cb75a93b2228cdac8f358670ad244b984adc772b093142349726395a2c86909938b58c92b8ec2ed297))))
(br 69
(br 138
(k 7 12 0x197371234b92f4dd0e51d5c54e2e2f69f126b910139542879bb4c9893134dca34d0b90898d0e2e10ead24280a651d099a1cc49086d43a2eb99ac3c18cfd53a2e242d33bcfd9b90107b53882d0d3eb928669a6a2834377ab49b8631ed4e43a2e11ae54850a227412af019a91737a86b614f0d06353b95f733)
(br 75
(br 133
(k 4 5 0x2872d098d1e42d32430f)
(br 68
(k 6 9 0x4651713f2311dad8731a65648c84a23433892369923435faf70e584847cc434c04a9a86ab98e6a45d0d8c8997ec3c21ab534909475014359a5c8fd3bccd0c68ba0ab94f84050d31cd58733)
(br 29
(k 6 10 0x4852b02b6af2339972d31f61728526295c24abcd51a5ac8ba1b578c8e51caa12630d7ec3c3999a15a712357224286a34fd5ad0e26274a1a8d21afd618ad0ad416422b61a8d34cef14286bf4f733)
(k 7 12 0x1d3212432b1437bc5c56d437baaf2308eb96869a9fb0f23290a569193713748e035b4ad432122062e809378887d2569bba6428d25628646fd7b8fb1433711d1f5424255b2369874a025ca349abf44762e95c661f8d))))
(br 102
(k 5 8 0xa790ccc0f6a71d280ab7179987ec749ac5d0d7ba2413e3da9d1799880c5ca8a867ecadef23)
(br 66
(br 96
(k 5 7 0x6f8b94d264ce539214450d43ccc29cd23e972485354350f0f)
(k 7 11 0x87cd450877d56433314e879ef2b2323f66a3a50143cf78e91d43486a3b0121f19a6a241ca8719d09698a691d4c99ca721a90a1c0de6e69c5e6644c90cddee172a727443ac4991624c9b4539424c9ec4e87d1ed424ca261f3109f8486745c8ba0a3da9e661dc9ac5ca787874943512027a8b5989d250cd480b4c4ae13432561433172bf5ef23))
(br 57
(k 7 10 0x2428e90e8b856a035791b4ca19312265634c80a3b35213433f52b91bdc9aa5621b2f4ac80cd5124ac2364210ed33f5cb5b23a2b4319faa72c4db439884acac34e428bd6e470f11d4855a474875091d4854e18c5094e7b988f70c6a745e461fa77a84ad1353bcfd414f6a74486329c90a1c31c5d8333)
(k 7 12 0x1334ac15ae98ea1a8911d4866e225ee13e898bcc44889d0fab122e7bab68a2bcb14ac8c275a62b5eef905cc75a6c1072a1b23849310a12c662e5123aba17358784c622e53bc3190f0d99891a22ef3946088798c34f99691343c4269b2326291c6491bbc5361f0b908911f4a70954890e3eac43dd328b898c3499c4495c2469a17213e91748ab44cdde21290ab5a621f317eae4869f21bd0b91abeba61))))))
(br 75
(br 133
(k 6 9 0x4048334d270fb4064e771093d9278690930e429513751d01698424c3a4d3430cea266026495b6193be4ef)
(br 125
(k 7 10 0x88a6a9f13e27d8a31c345361a4b52b728589ce2e465154c454439d3e2f110ce84846c05cb4d9ac3c2548aa02c315a8098e2e12256a03615361a0ea4895b4d0ea8095b6118df2096d8474d34da4269271115426b64550d21509a198dcb27127869277c88ac7d2772893a5b3b5ac4fa8e2ed3)
(br 149
(k 7 11 0x404b95b8849f58a425faf70f70f05aa64c645c41c2439ad56e50438c248ea12b74984ca7c318e55bc9cd6210c65acfd4f9095b8ad24cb7938339052e56e9f9989918c425ca932da245ae420c33a9324dcc63f60a6718a779fa2568e7b99862cde1e2d4c310d44472d36aa2b4f27e9ec6191d5a95f84ade4e3b)
(br 157
(k 7 14 0x485194269a8a92b0d3e45bb9451886a056e47c5c24e4eef08f21ab78099249dca630c677829946262809215cbdd275bc5c31c25ca133350b98cc249a85b9f446a663e5ac86d8e12f72125b909629de5566b334f9ac3e86920c8494e3eb249114e4269a9586880c9cd30fa4f14e5a95a637c8a72d44f21263728c518a4b66b332461f6428fbdc2b6124c8fad34f9332228cc9dde7b)
(k 6 9 0x26225af78f898a7c1353e4a84ab14770d23aef9993319a3e98a18b334fc8430cb5426465750993b9499bbeb67b)))))
(br 105
(br 138
(k 6 7 0x45c4c942f9043a84578ad36a6596ef07da3c935683e8f73b08543bed42e50b59d90e26e792849890e9965851c5df69f)
(br 147
(k 6 9 0x5895b0921a2129321a50a1df243480be48496ae53bcf73b212869017cc2c2b4a68eeb5868992d5de8bb2c0ad4ad361a435ca22e86a842552280a8df2fb)
(br 66
(k 6 8 0x13b21ccb21efb1014a887b2d3f1710f4cd421ef3b32cfb4fc3421a8ecc43dc0666ef0d6285093d9f6e5)
(k 7 12 0x2467c89f28c58a766213a49c75827d13130546b91477cabc4ec77266878692d778919314b56a489edca48d094b5f21731f21280a1aada245787d32d3f23202c11465796a48532f9132568775187dad4264f6914fcc6ba61027cf7214bc27d6f23ad92109327e42b516e65c5c568c52b4954fc267647c394f9a3cb497c3c87c5df673))))
(br 81
(k 7 12 0x4249dbdc7dccc3ee1b272764edee3945ba3b0d18a316ab213be6614e3b92b0d3be4e7b24e49dde24284cecf70f67dccd3e0eb3316f3b3edcb311017d8648a748c350227685c85174a90b7787d9cdcac114e5ba2e778b73edca172b7084adcf7570cecb3ed3f1511310962cec77b2eae1facb13e27d8b3b7b865d5e2a1ec424999bc2c5388d3152a80bee4ef9)
(br 87
(k 7 10 0xef489326b15749c86cb2761225091b3b72843932cb77c5485a5639424e6f4a9272b398931de91264d6c114d4f6422865a234ef42cc513eba25a84ced2b39880b2c42ccba99df638a84989eaba86c04c73b1414249330d1f2b12661c2e4ef9)
(br 123
(k 7 11 0x7ca3c305cab7084bf5262d4b1479413044e926f95bcac3953a3e5423955a24448e76730fd91b353e6b0b128495a9cee0a760c8493905428a766cad2a0faa12b456942b524e6090a20b2b39a9dca101434c24064eb50ad2664e910c6959cdf2574911fa3f60a314fd91a1448eb6958559d9cc7eb353e7b0e616b3186884a227ea252a23e95a2e732d5f2cb)
(br 135
(k 7 9 0xcb0a7319ec4d5964ac66bf42d69b353da7c7d93514f2714e50bf4f6e50c158860a4c5352a1f4fb729ed4230460a544ad26214f6e55396c4852a0c75b7293521c72a6aa74f853c342046353ab7176588ad3429e624269b0d29a98a2ae513e8a9124b535286adcc4db177d8890894793f1712a498950ad36a4e9b27232aa89529aa8a24c6275057ea9e5673)
(k 7 13 0x60a543bce549843bbc4ad175b8fb43b95221de874aab47290d3bce5449172d4fb7c8953bca091d5a9f6e53d8a088eb956a7b25a86926fb60a843be762d5091f2b71017c92a8f959173944051ef97d815b1743a25969d16e3b9de135534cb40a74748ef8c8e53261a8925487268e51dc3956f2b0f6efaa9fa103090dae514d8495572a244367610da6992890f695958a1c344492b4d7db04425f665a74c6a7)))))))))
(br 91
(br 105
(br 139
(k 7 12 0x20460c350122a8094ae50f79889f869311922c48772a3b3d2423e45a8851f672e59ecdc7c91d86d2542424b11fc39a7d5a28c97244ad0a3988a32722e9fe7ae55cbac164857c94a1f5014e937081509212627cbdcb15492d1533d262f752d4c3dcb154ced06105429226320d3ecb)
(br 90
(k 7 15 0x54c3472a84998a6c84226909f60298be48ea42e51277b9630d416b609f56c850320264869418f71e55a162519f53f0d21a80b96767b1ca869030da54c3486a02e59d841a8e9b0b13d23b317285697c5693b4f9c61aeb15a25e9da4c4f53940a861a4c50d405f215b414e486cbd374f606cb)
(br 132
(k 6 9 0x1014140fa9f5894acb2249d89da4c9ba629da5ca51159ba628fa8dcab92764ec43676f707d1e676659d7214f80f33b4bc85caad)
(k 7 11 0x1151725693f2124244521568875c8ad80b9444d01448899eceb50be4758ad274b11633945596050c86769f14228cb1414eb4fcce1a1633b26e2a7158fb2e062145196410a7b21aeb9998c4cd0a2949d2ca1df22b4a127c4f9063dcfc45676a3139486174f0f62e5d68fd05ca7d))))
(br 130
(br 129
(k 7 11 0x2e46294220c975c9ec5cbac508a1419156593d4ddd7171624e9d22349d23a916293f25c8d5cc2450906137374485b23a2149d959ec8ea6e7e27c4fb1472a862a126206765b1727b13722b3b40a6d2e23286a7a71256cb2324cce59eae449899a84c737759f4395424490612f2b09738906899ecfa274a165828b2b8c9c495b2c49cddd64fc41a6e9f21ac914d86a7b1d39536b5)
(br 114
(k 7 10 0x7ba0d151729722a86cfc8b8fa1f52e27c579471510a3ea5d726b11f48dee48e7e27ea3999ec41a461b55e1425cbdc869425ccfd2f2b22a919462b71d20286c845152f239f83ea1b2147c5ac8dee2469f12142cfc50c56669b08e9c5395a9332be4bcac998b591a6ca7749332468ead4584e228e6f1707d908931ee3aa75088522e61cb445e7a5d282909f572eb)
(br 84
(k 7 9 0x21b3321b3f1331ea5cbde2e6b1727a8f7868c3244466c617672b99f9ec7bb2c1729748d3e3a42862f3d4884ea859286bac30cb99f8c3578f5106b97b9394854528a8f16a1ec5f1dd8616d4e5ccfdd72b)
(br 79
(k 7 10 0x62c553f41a8c4243ecccb54d99695abc48676959394047b26c39cae46f727e9983ec845c95d3ea1a909ae76079b1bdd3318684838906809f4b93dcfe56972422ab392e4e927228692a8cf4215398b87d90c645ac36464ad494341ac9a1da8435a5690ae52eeb)
(k 6 9 0x23d3f4b9465b13a519accb0749cd3a215424b82a9223e9733751bac4b8eb518a32bc16e7e973e88e906f7538af27e7b9f49cbad6a1473f09191bacef0d)))))
(br 90
(br 139
(k 6 10 0x1ca5391e29ca328497202a541829d6274c9cf79596c7b88f74823e1ab114d8492b4e54d8cba4e625d3751bac3a5d67b8731d6819ee5b4793d15252bdd06cb)
(br 157
(k 7 11 0x27ea90ea4f907030835493f21242083a6c6607090ad0fa9f90a071513d9092177c0491893a9ae98490115b4d4f52d90b9430672163394c6be40d270b73f29a752064b946c927c5794681a0e323ac731424d96c3dcb1389de970694ba0e8aa6283968a726c1fc9790ab44bb244ba0c999d69f202485ca3ad3f7d136658e574d36470d)
(br 166
(k 6 10 0x959034cd36ef24e27606cb1124551d5090b3ac4de0677a42758c8753249fa6685a0e1aa327a988cb86bdc1c5ca2a450c0e32246a18683953671246a72564fe168310341b2e42e9)
(br 58
(k 7 10 0xe925b2109b2d8a340e6f2f196242af3dd36435d72312d909d24dc86c6484a3286cb6a61cb09465151d321a08a0aaaa126c86ac420e164ddd61433f1de594da8cf78edc447515819de133519ef1d3a501728b8cb425d62519ef311d23ad3f58ce61b5f)
(k 7 11 0xe574c25151cb010569c44bb24f625b434e4b62c4e991c34529038a9d62327d256658af4cd034dd4c9bc76424744bc348ea03417b83ae1b192321f64341748e51430d15e4648ed0607131ca868e580bdc4061a4250d72ba6be63)))))
(br 100
(br 139
(k 7 13 0x152538b1508a9162974190129c54a0d462c44192ef79596c90a7a1028951841cc4a6ad2971ea80c8c548894bcadee6b286adabe4560623c8322421a8354be5eecb1094dd495684e92f2128d8a11aad10aa109d2354d4b5f272bdc62a8c3eac6622c4a38c84e9627d031d7e221fc79165f2ad0afa15f21cc7d72a8425c98a74a37cb167aeb)
(br 97
(k 6 10 0x978a728643270c5085318eaa190a5c22af93967a314a190bac08fb153a47d42637c9ca1970d5493ef7)
(k 7 11 0x4f5f2a11032a622ad22228df2c513f0107b26e427b8ef1ee3ad0ef91ee47542e5242569ea8cc0e8248472c4490a26a6a7af909b488e64bc343992f01999f41cc2d996872c64e26c549cb3b5195f48c3190d7296c869f2cb7ba9c23465a029d3e89b2758a40c75a7c1e46141a0297569192b48192f0d589010ee41b154613ead13ec540420ccb96c35ef09)))
(br 80
(br 139
(k 7 11 0x436728083dd07234b5ca49c96bde565b05296d239389ba5b334b946294973e496c8dee6b1523e5ee3e606cb0f94667a8e923869151d30d22b374642b49f2e29186a2a72cb6c23e5154343e67a39643374650a0971cd031d25b0d21a96b9562eb)
(br 97
(k 6 9 0x11948c973ac22acb5792e48dd7211ee859d6246eb4e6423d49192efd95aa425e4e4fdd625ceb0973aabe461524b9d49f2beb8a465b0d15e90a267b91313b210f78fcb4c6f9)
(k 7 13 0x3ac27e42485de1cc7b20dca7cc8c779154852b5491d48515729f32d09b22a72a8e6e4749ec548ea2a811d2e51368fa26f923b2115e3ddf20c69b4fdca29aaac85de2433b4fc8e662328ac0cef0fd147157783393b192271d456068112e3b86092ef5779151fc974fc84536424f49fc062a4563ef9031a073d8a825dd231c749ec563ee5a09f493872ced467b91507386c8c33c65d6a7)))
(br 75
(br 140
(k 6 8 0x103484474588e936a0e06242c514d90ae53f0910d1d6a9748a927e42c3090a7cd63a656314589d45ca7dd717)
(br 150
(k 7 11 0x12b3bd213e462a1a18b1118a56bd50db08b9106f54356249c8fba4a7ad6b0bdc56972b19584f9cab906b56972b175c5c86898a221c642ad7c83de5628cf79db141c4e675ab43dce995a42b94fc245c8c513e72ae6423ac72a6dee0eb4f9cab92a5d2c3)
(k 7 9 0x9ebbd213e43ad3e7b90d7481d5373f1e6427d10d395d21caf713e549cae9a6b0c7c8b92b456972b109b9f93775ba5ca1ef3b15a5cbad3f0912115ab13dd2b358849cab916284ab456b1484ba43c9d258c35d717)))
(k 7 13 0x77a94a9086c2517ab89b42c4fcec53aa67ea322e2c4a384c0c51a0640ceb4f82a5d3270e954bad03958af1de4fa8e02405131caf7152e918a5693313e569caeb35872c9c549caeb749ef4d20203fba55ae51d27ba7e123bc3dd36e52661cdd6405ee9f3e8e93dd4f3b0e5848fa2a43a4f728a7d86750809accb9389589f809adee4ace575c5e468d)))))))
(br 97
(br 87
(br 130
(k 7 10 0x4a91e970a946480a564286c1c5388b9185098a2346f4ad3462a873f1e60e33f47a2d2f2b2ae8a897a463166f2183b2c8c939119444a6974a84693b19316424cc3893229d235d4e423e569989f1d491a1a5e1a132e9255ca16c3b98c7490d52eb)
(br 80
(k 7 14 0x1e68b32c7e8e94b89ba947ea3297668c125c91a1e939824bbf487c0466a4e608cd4b9d7194acac4b9070759cc8dfa41c66a5ceb8c8cd8aaa425e561d4951de1641c41d374fc559632d0712e48c66c650183d349aa644b98241c978cbcd1646447d2f8ca6f1575c84a19162661612725e564598c9960843e8695a66631ee909d49975c34939210eb32e7b159b8cb21a4e5fa999189a98c8590b8f9d65af9)
(br 90
(k 4 5 0x44ce91d2eb232336028b1d2869f2cb)
(br 75
(k 6 9 0x74bac74a3c4fca9748e985886bdce90eb2175b141a6161bc699588b2428890d4861e20c9f8cbacc61d70723cea12b8ca2de695)
(k 7 11 0x9508fd8d3f28aa4ada4685ac62067ea512a4349d54bac899ee2a59a4a8484fa9f12b5298275a54f30f18a485ea4861a30515808eb22c80b2c6690d42486c8472d2441d1685c052b4d03b96c53216734aa6646294c13ac51053906a9749274a8714042468b2aacb83c845166d34454c1908c195bce328d)))))
(br 83
(br 117
(k 7 10 0x106a9394435ee394729199faa5d213f8caa50d6694443d1d98a1a12187c352a1f650c359a4850d1431d74a644f5314361e21acd3a5f60ce29a04a9509151f71143472ba51a21e4fa549f92e54ba42352a5493ecd8cc5c25e563949f255433f9214ace54684ea7c4ea563248c90dac418e543d2b3dcfd5305)
(br 123
(k 6 8 0x12121286c9d0f13f90c1482a3a3e593231524c8e54850d82a6c50d1787a0a1f27f21b271f298aa592cb)
(br 135
(k 6 9 0x27298c34e527f2113120aa15488d142a966905334954b8952a46694d4a9ece72b08489d8c9cc3da5e5b4a9094fc9faa59afb0cd1fd3e20b511421ce629d54882a428ca750948d2acb)
(k 7 10 0x4d8a94665721121649091930d959097db3448d367d9cae907499cc9549ca25490a1ae52a657052468b9352a4649e695908c9256a96689b7489b0f72b0e9435367990d95aa60b3323a8c89e94d90a5454a1acd648435214ba548c90964b365613aa113d435521fd2ac96584f6028ca121ca53612731ca4896e1a9522e29b0972ba44555286b35f727))))
(br 75
(br 92
(br 130
(k 6 8 0xfb2118a7e9369503ec651648d15465f64854375a7c2e921469fa3cc50ce5190bb414867ea9096d84e250c90cfd365055247dfae5)
(k 7 12 0x22c43e56465d69f202e51ca4451931919798eb8ba544667a8e8eb9689599d0f27c5ab9472a569a2a53546483bae2e1ec87a328b2669b79c84283214451d31848dcb090a572c74918811a65b21a68a0c851d798418ce3cd5b9fa2c9fbec9092d84bae2ee91ca0d2ad9fa6750c4de42f345921395d6f7))
(br 84
(br 74
(k 6 9 0x414969d4445ca44592504ea2429b1213ac2eae3f096c84ea4889b3ad9307222326328790d43c64c66be1b469a68a48a19cc3450c65213a88f8ec91a32436433f829ec47e0a8c88cba642f3)
(k 7 12 0xf54345063286b3420b0d75bdc7292bb59051cb114649cc34c653535435452567dcb49a4344f907199fba464a5a389063d4544e2a4a460a20a8ccfc28f3f7d93f95cb5d220c86a0aeb7bb143a8ba4e91f3ce0a12226cf445c3428e95d14913d67f2d7484150dada2c86badee2044e9c4414763b974799959aa1069649e6149919398c90d90cfe0a4b41d6433f7491f1e72148dee9b))
(br 90
(k 7 11 0x9bab680a844062e909ca43d3309b50872d44e33f86c148088b868f943542404f9202e543536f704fc65421167dc5e02324a8902834044084d612fb3ac8b38a3c18d064fa861acd202418236033543480943214590d4853e26484a7e939c44fce29b21a84a6221b2780a25cae9)
(k 6 11 0x7988b3ae2e45df2a1080c5d42cd0f9508f962bdc7d8834593e26dcae9232185ca3ac3ee3ef908f3a4fb93a3ee50fd4250187a324de232b31909465e611a8b21e4064efb1098391947bae2e95))))
(br 79
(br 117
(k 7 10 0x1191d28cd343a66a3a4cd8cc5c3361a10661206324d430c65d2414e93887bc34868cd8bc6542b508ba34b5416ba4667241d178aae43888374866c650520a8d44882ad4a6a0a4650590a357219b0d414318ef3f20e8b20a86bdd42a9)
(k 7 12 0x41c83a0d230f22a4b9828b92a5d20678ca859b371234dd4264850973173c8b99092397883a462a66ea166901035cdd42a926e83ae60b33119404a52244492f52a8445642454f2b945839cbc22e7352a55f609bc54f28b0ce45aa43ca95970f0832a44851d9ba8443d23a19fa4dd0f48d52b94589bad50516a4c8a982c8d36f7))
(k 7 11 0x26280b961e2229540592a50cd458e521536b51d63ae0a1215ca1a98c3d1a3a50d5a886a5592a90e972860bed2a12a27b1780becfe20c41c649fb25163e48b89cc5d071925e66909445194ab243967a669d21fd2afb7584ab94464759173d4ac5e1e1ca1ca733883a4e6fb809972721a4c498c05cb0f0e93361a7c905132e972bac4fcde4cc465433f418e587a2d6a8f)))))
(br 101
(br 87
(br 124
(k 6 9 0x8b3ac455235392147c9cc4c1175758e6f15a0a841332156a1a48e02b513925a911378aa7e5e25a6112b39406460c643a0c4c8999ea7c5ac0642d3)
(br 117
(k 6 11 0x2332111111a62c1656778d313d699864247d3b4ac90c8c84cb61b5d25634e4277869d7458ad61b391214353e48c21e7a90cdddf151154361e91a322349f8290d4c94ea9)
(br 82
(k 6 10 0x10f34e129f2329684c8cd3a69b370c6a78784250131c3dee14287a564f2b0b59684590643cde2a34c992d64eef)
(k 7 12 0x8b1415450195957909015355186c3c4a92130952d308d0f2998688d0ee9990c9c8495249dde117672ced311a4cc9c45d5e425121e2866e28632868a72655224f0124ef3282871a691a6e997788d1632831f419a6872124c941265de22c629f49990cdd3f150ad5566e9184665e6f19a54cdec62d64e6991509bc854221c9969d04b57789dc261b07))))
(br 90
(br 83
(k 6 8 0x10d22a86aa449e1a41656204f93395aeb0818687319d5222a98c84468a990a1ae921a54ac5170f22e549017c8a1943a6c3e1af7)
(k 7 12 0x24f01206498eb51c343c890b4d2651898c850311398c345692d86a02f97b9fc8a893cae324d42c5d687c6429602296328122a43c4199287bae32a98b8939a7157791542495a12e914da393d4e62e3a53d93c660624ee93dc93a1e4b50f7bcc51503cc9ebe379271a7398e9094ed310de69ce4ea4ecf7418749ef4d2a2a6c9c3dcf63dcc74387bae1a40cd344c80a1a8ba8c86bddf28f))
(br 83
(k 6 9 0x4fa56eb1d63994611d33632eb23a869fb0f45a8446516435527b886aa4a393b241fca9111485528aa2e1e1fc4a91a8b2a450d1654bdc8687b54c9d92ad)
(br 88
(br 79
(k 7 9 0x41c5e33030f305f8cc5d231198ba95170f20a3a51915305a090f4153226d19848ef20a64aa43c9460cd37d4d164b55156c9ea5b5741c662eeb10e4bc9907d84cee624bd1f2133b75884cec9921b059193b48c0be3ea0e762628ca2ea6eb0fa88a962ed3)
(k 7 10 0xea4ca2ed30c9939ee4660622e41c648cc14819dec9759192929e9178cbad071274e4fd77cc449dd683c35a6871273dd922a61e40ca11eec9045c64749eaa98bc3d4a11d276838bc648ba57051de2a44092a54c662ec922e465164f52a54c3dd68f))
(br 92
(k 7 9 0x22c51b4c34d0f415d6818a113651b4dde7f0ef51915818405169b11577a8da6871194188aa13232128bc648bc15d645484a2f191069b9d705818791fc3c9f466c244ddd2454573ca2c418e913581a327945c5e1e9f)
(k 7 11 0x7ba5a8f14669a7c7b89d8287bc359223c9f69a64484cd28d426482662b372424be2b07698f90f7031a6484f99ba1e8b7b8f9103090a6dd7159ba2c4551622e0622b3751b250e24222e2a21d1722290cdd930322e20d9206777c5e46eb116484a53366e19b4d3389d26a792428b8bc3c90a1244475c868e24721444529321323cc84fb154266e2423cd145f13a5194522b3d3c9f44f4f244546a58bb4d3ead))))))
(br 87
(br 90
(br 69
(k 7 10 0x485e71922a22b3751c04318a14cc34242c12784fcfb213dc1c46990ba52e146ef13777a3285c862ab9050c566a8c850d05190f38e9238ac05de20d3745523119b593d40519ab9e6971194f91937c1e421dd1541c3186338a169720e53c8e1acd)
(k 7 12 0x8f12e8321a80be433602ef12725d4224d72e511a4b8669334b98cf34181f52f433cd2618c1f54e5ca4cb72b1013bce61dd4613f839d50606daaa02ad097305cab949c2c8689ebbce51f2a14650d6988ccd451bbce55cbac24690a2b017c8a30a78ac4ca3aaa809e64c8f909f0749c84b17787130491a66730b160ce458a5dca0f210e43150b14148ac84ce1c53797b4d3e9b))
(br 102
(br 69
(k 7 12 0x4fc75210df1522a838869df334dc3a64286cfc4250d9fcac56c2d2f2d08d2c9064844192f3f13f15a093712e27d073f84c648c90713f1990a1a1e623ca113eb99fa5e57050a6ae4a14153e05380a5499a84ae1def30579ba1b574b87aa0282a132b7b909838a12c49592b80a354f23)
(k 6 10 0x4c94ea912f0d1014bbbc84a0a3bca5508632a47e9528ca7cef4b9ac235060d641bdc46a9e46234a114e83528a72126b4fc4f926828ad256121b48d1f54e2b5323b4bcac8789748e130b))
(br 96
(k 7 12 0x4a886a55163cc86b948ac05364ac26dde4abcc4a92790c26322550922e1e8d0fd4a8958688d254c511a4a88d6284dd55193e99c629d6424ad013e4e543dee9722a476728792b3ac4652a4dd0e8b53877a1c235374b6421ac87728fd435374b5f26312d35a5448d0f979154e6264dd2d90a2e66164959fa9503cecf1944dfa3ce2aef226f908d9088d1f62a8eb9682a1)
(br 98
(k 7 12 0x20a7ba5c4ba5441c469065cc5435a5d3f2106b246eb69bbc4851569be412f059588aa6c4152f2b4f883c8456c55f26f1de10ed37c89b1ad3e0c69713e83097318a34396c438a14153e6b1a6418e93e5214b90d43bacc220a4164225ceb41e1a9510656a56f90d64750d48483c15154da7cdf3309b1273f41ca50c2eb0ea86a56974a883a3490b4df224282a5c4192e6b26d3f09)
(br 75
(k 7 10 0x4ac9f136e51ca485de7d074aa5060a982a7cd63bc9f3e83395b2127cdf3320a749de2570572a9c4d8634195a18e56204e923a7eac48f893a1a5705728999ac9a9218cbad3f091e64a92b484e94690614c74a34299f53e4550125b113dc96ba448cc641d0e79c855a8b)
(k 7 12 0x20c45c3cd308d2d8d64d916234b1142e5212999361e4b141430bdd169f116a928c8c25a8c92182a46a945c1c53849936d31395047d43a85ca136a134dde0f282c1ca720a395355092187a1d162844ccde9b08787ab68b4fc54879ca888a78c8395a75d8484fcf4790d37293ea31418394f218a95d09f236332111aa908aa6cd3268ba27ad33eb960aeb))))))
(br 83
(br 96
(br 100
(k 7 12 0x24221286a54b17dc9c50cc695bdc21a811fdf6a31ee48d213f8a314d90c3e3212b2730d4a9cc86a8c1f52a25ca386c848ea1af79393310d90c9dde7b04a90e58c35de4bc9528c7a91786ac67e4849521ab110d8aa1e1e8b09d9330d519134551d1313ec841cc6f519214bc36669b)
(k 7 11 0xfd8c86586ac4554ce7987b22e1e1027d43633211363d88687d729ee1ef71de435194a9ca49cf721e939592722649d2a7bc8c21dca464fd4352b0f3d91d21f0d7591324c87a5ea50fd52a54a30eb9ba1e8745a8479858a2e2e778454fb017c9014841f6631d7287b28c919ca22e1eb186ad486909444388fe4dc345362e43e1b194a911455173944da321025593c35460e24dc3562fb))
(br 92
(br 69
(br 102
(k 6 10 0x8d27c8724650e0a7d98c919157da0a7b22e27e46f72228c94d45e2a4860aeb202145179b84b9426727c31a0e322024650995a3428a2e9f15a808b52869a7b9192b1ec9311a41a7e0a4651545df73f)
(k 7 11 0x1114850f4744b9b4ad09fcd62e4d4f390a345689f2b67a8e8a17e9213f51a3f4a4a428d82bdc3ed263da8c7e8851fb398c81ed0b1d2427d0f69cbf54210b1d23282bf46d2b52eb11153dd427d83e9faa11218aa361e87))
(k 7 16 0xb53ec2d821d053fb943f5e63f92b39482cfcb6a93dc3c3a466a0a45c18eb7217499c1215062a19e327b669433ee0a1edd33f5485887b66cfdde1f63f61eb121ee904dc75219fc15ca9721e8292139536f7020a8ccfcf6a99d8f720b3f4d84567ea9395f6a32228ca2a4648cced3e465de485ca26b2127a9aba519102a38b82468ca427b9faa40f73f548ce3fa7c90b960aeb))
(br 100
(br 88
(k 7 10 0x4892a479069d96c1cb311cb2739946fb13f4b8970f34bc3e32254e5939de33412ecd1a67f0d549ec4b856a3a2047186a5e7e9b14a3bca998a46434a97b898c64a98790d10d474cd8cc5c3687d232cd3dc167e8b)
(br 90
(k 7 12 0x9d2348b9889727e8b3ec842a5171310d1f4f643536459019990d4061f050b67d886aa4f643446c041f43d94a46964898087b38cfd16cd0e54488b469194348cbed02a3054cc50113b98890aa527a6c34f620286a34a920286b3516f7)
(k 7 13 0x12f3f43ca3246f7a186324295a1a9593890ccc4ec9dde24e21ef798c351524e879ef1121b21549ec1f3273f84a9530f1524ac9ce651bec25c90952a39fa6c4dd5f89a5e2952a5183daa4ef6688d19a9f24690890b34a27b12a425216698e7e45cf32561e0a29f10991854946be799edee3ec9bbdc86a4254c3d0e8b)))
(br 90
(k 7 11 0x4b98d0524cb10b6465d6ef11a27efb21a8cbad2643c2b67f1541487841a8ceb43e7f192a220e764860b0d3daa40e9464a1a6c3c8e90191bdcf64150d07d589431975a7c3889ac54464b27b24c9f5081422c8e3059fc643e845dd7392c8e30d5888d3bc91bdc0f659508e33f80917282aa98d05095c669a3a62e10750c650d82cfe428b)
(k 6 8 0x13f1193d9ee75a7c758973ae32ef21e7d86582890c14fb7a89706d9fa0e32a90ad4b90d484ef3f49c8839084fc15179fc65428b)))))
(br 79
(br 90
(k 7 12 0x454414e31927e3adef0d22b010289f50d90851988919ce023dcf64c5017d87bcc5d6ad1f23d88b1f6f91627b9ecfa2773745cf75292f2c486bddd6a12028a9154650d9783b8f9454ce79909094650d5889f9c50d4060a4c50d405ee9b)
(k 7 10 0x202f70fb210eb9098c5290d203213e9f612f2184cec7b9311f4eb0f29b90a64909017b9467d9491ef312233d1062fa8dd71724288a328690d15a86c267622331434a13ec22c835692aeb8b8424f6759f69582ac40993ea5e4212d9dc25ee5c490a0b5b265524d8a312d455464b5338286721e8797aa5f6c5))
(br 75
(br 92
(br 114
(k 6 7 0x2771f2627e9178eac48e88b2767d8a8eb8bcf41f50e1f6824ed1d1034d8488b162eb8bc8427b23aa8fa41d497d8fb4ee3f05)
(k 7 13 0x6b45cef1024a89522e8512b2d269173ecba554fa7e89b0f7509628b8e86b1428b45c4ee7a45d3b90bbe0267096c247d22e424247d8181747d9da043dd4a63058cb5f6878ba0c0c71d445de8184f62282bac82bee2e9122247e061f51f778eb3dc1bd16b18b88b23e3ecec84916630d658c5e42ad))
(k 7 11 0x222eb8b9117787d86cf44a9524251127f0d45bdc435312630939875c5c4346b4ac24d222d3611a3da2cfb2110946482a131f1168b93b84c352a22d0912a45c355a10f0d50ac4988877a911528f53a81f74996c150d488a521c75c5c99648869463ae42ef2225190d445ee26642a956b141de8127647d1910b3ec84ea8ba55461fa21c9186a5562c1))
(br 81
(k 7 10 0x26c132c13dc4c6096aeb26e3ba2e172eb1728b0956088b1d7175cce4857b9fc628465028344c729f3011d6ef5a8953dc939dc8088b89be493bbd828f21a43496d1c4c9f6c96287d26c759dc89a1a8089ca2b13405428b2664587d40536435d6ef608306ba8a9f4969018a9152667d45c5c45a2e7daa49988accd1644d334dbbca687dc5c7ec4e624f49ca629ea827d8ab957287)
(k 7 10 0x132b1116b924258a26b50888ae83b255a22d7219c44e2b07206f75a9fc22dde2655262864c4cf7609194552f0f71323286a030523a80bdd6a8f26696a2a4c84c4fb2120719435621157ca0690a1ac940582394609de4cdca6f1cafb1153f6728091372a2d7287)))))))))))
(br 100
(br 114
(br 91
(br 98
(k 7 11 0x177171d65da6c888e2a31ee4d84766f0951a448e89121e2e2fc874351d4f612a11094341eec3a6c74a6aaa3de6311268559d71711d485d6c32f875c84485d70977a744d89d9785f1c44ba0dee4c4469c546584174a3419374d90ad4216739391d7b9214bd761fd0325ebb106a38a8a324291aee0e22a8486b8ecf48e8d6508fb2112b8e93b4ac5f90a22f74b848e5f1d1de8391d9bc85d699)
(br 80
(br 62
(k 7 13 0x43427e2ea0acb0922ef91d64cc743adf28710d43cbc819d6bf1ea4e63a4e61af713926e8523a86b04c626f392149b9de979f8699d6871d64ba64f3aa8ef13d772127a25f559082ee5f2117648d2f9fcf6a22462ec4fbae2f3d15b4bc367305)
(k 7 15 0x911551d262a0816281399226d1465da34e2272eb9b86d2350611a5dd044890f3d3088ea1a2167a9122c5c236428288726e1a13d5250a731469b8ea641ed0e49cf72ec9d39a9c1cd7e908bf21d454543ae9b214694d4e890d36621cc4d2744ac69a4f3b26eeb399b67a28c9d9365dc1c1ed465f92390d361b09))
(br 122
(k 6 9 0x2ed2f16a1873f4b976b112d95956f70bb40d6211ab551a6c359563e986bf046d36624be3a2bf3f2ab270e24098339868911e697a362aa7)
(k 7 10 0x4752f0f675bdc445524eafc4ecb63dcf627c8723576a72124fd398e88eb06429b1464e92e4244eb0c39ad51e176c316260ad5362046d2229d176afa354e30c7b97699186bf17624486444c12c85b28c7358a9c4e54381939305769b3289910b39ad41ee5196ebea712e25c4ca8d1a252b125296a8d055aa6ce220a7b9ed0b25e82aec549824bafc3d93f1ee81b04b641576a70c15d9054ba6cfb0d))))
(br 96
(br 134
(k 7 13 0x12a899ee970954bac43e887968952864e1bc9777aec5091e1ee89a5cef1868f12e9b5aaac116a122ea34681f8f6a12addebf0f65883dbdcfe1ea2fcaa3e8bf3debe879ecab12a5f8fabb176484bf4bcb139bee4e2422fe5e732445d8f67d57dde242951294ad0c909f536a7)
(k 7 10 0xb3b0c5194f2111a30d4a53c540bb46db47d9085fa362a1eeab2fca78ea841f68d518899eec3475565394d1768d45431a2e5f89b5594f1d508972267ba9447542bb2fc0f752db62218c9b8ea9cfb3114e17e29def1714e5fc3e9a29e2a226a52c489a5c89aac254efb3a26bb24e77afe5a1134da5c3dcbe2ece289a3c50956bf25e4be4e4da9e3af5))
(br 121
(br 93
(k 7 11 0x29c4451a8924227e970a7318e32712e49e12ef9ea5449c8d8aa0a2361225d3629d4a25ca727b09414faa113d2c652162ef29e6222f2d89941282a18abd41de4ac9c4694d4b541348ab61c5d1e1414cc5511424a0c5d0ec5)
(k 7 11 0x425213d449e7a5092743deab122e8aa22137212c425d0977cf52a1362a60a21e2a849ecb15081fe7b274b51324f15282968b198c3dea1ee7b2625062a4f61228cf7889a58aab1560958bc3c7d957274787ba24389362a515486929516289bd52e109455f72727a7a86398c3c55bdd4ec3))
(br 131
(br 93
(k 7 10 0x1214bd3b1134d87da54d23e9092d47d264f68f22645e461f44cbbcf612aa531a5c7787d2948d2562e14a3ebbcf61f47da543e9f72123b0531a9c93a123e9414c84ac249e28246a64a73184acf458c347c946c58ba1c9d88d3bc3eb152e4250545c62c544d8411f58b217d81c5424ad44389094ab16469f)
(k 6 8 0x3dcf48491727b094aac4628b5a9843552877da16a312d43884a5c86a1d622648ea268f5aa6c1f4f69989b2428abed4627f3d484b13ee4ea7))
(br 136
(br 98
(k 6 10 0x5187d5f89f25c4b9ed86a911e5f90d4c50e2768bafd2f4f84ba649691343c5d46bb09890a9f3e4429a62e2aa98a761225c8f07f3dc7ba5e6e856189b92a899377bb0d32ab)
(k 7 10 0x89b4c89bbd16ab13a4685da34b24da9c53847a94a79393611f2726d56c324e7b94e44cf75488f1a72f5d85ceba23e5aa95f9f45d97e2fd861c49b15f469654e2fc7b95b938b24daac2650e25e5fc9d4ebb448bb116bf30c2a5eea70ab939ee5d9a68f0bf898bb1565f8b94ea398893b0c4d8faa724e7ba3c5da6453a8d2f0d))
(k 7 10 0xb5075ad51e3aca94fb0c7da9c4351d47890a2a8e99d3e3150d438869bcfb53aec224953153e3150e19cc518a875d88d2a47db157e4748ea2b4313186a2aa95389d1571d2424867a950759693a26e3aa123e4567a2d65a10238ad444942ab8ebd44a51f2c55245c9721da621c972a68e962a74dc3672a3))))))
(br 134
(br 96
(br 74
(br 67
(k 6 8 0x12eb11168b87d4db4c58b2c65881bbc8d45afc26c4dce61e4650f8187f0fecb93a9c4d9a64684bd4591a1f2712fa9c654ebb)
(br 49
(k 6 10 0x30c9b14361a5c4b8469cd42bf17e4baec57e6691a1e4853348dde27e95b0d538c90f232f7a1841ce6fb0553d42fe9b093984c9ccfa7b0e6cb0f62fd9683aee4ea7)
(br 76
(k 5 7 0x30cbf2ec5f9aea314d3d8519ecde1ecc33f87377a9c28dae0df332ed0343d4e9b)
(br 139
(k 5 9 0xcb2ec2ece2b12344792e1f67323c972867f40883a5d1ac30fb539a6458d3658d33e49da35466f)
(k 7 13 0x879f66f2025f8fa8d1335393325e95a66a7515098088d1557e24ea73e9ec2ec7d9393646b0c7b8a36b87d4b87d2069b53834d036ba6c69a5cbf23293a9c26d2e7b91953a0ea337cec518cb2ed4e29d360e64dc244d9767d4687d1767114e4ba6d620ee4b9af0914f4311abf17e539767d3d8cb26c34d22a32063dd961c4ef1fc9b539f422ca346afcde0714bad4389364bac493897a1a9d8729)))))
(br 90
(k 7 11 0x26c4dca44da64558773bd361865f3bd2e0776b96e9b10343d36a73cc8429cb726e062ac9ca3c9b6987735ca7458ef26cb7157574bc4c22d1e1de8b5383e91a7714e8b4d881234469c52eb102dcfa9703ea5e9aa73d83ea3d9625cc355bdc0d2ab448b726d3244c7da9ccb408a711a3db5d16a3)
(br 122
(k 6 9 0x26c2fdde89a849d90eb124e24f2f8c87bd352f9891321c1eebef79ca9c23cda11e4d92f494e5de14e5197f4d45c9ca5aab14677a1d16ad)
(k 7 10 0x999cd391625f9472714e5f91a26721b2c0c459a61ddee4fcd3156f7279330eef7398bf19655bbc2fca37d8a36595677938b721c9b2fc698ab93bbc9989998ce6266ab3ee4e772ad1429ccb26cab779094587325c4792ed314e8b90e8ba2842dae28d0e146874d89735c4da128746a2e2aad))))
(br 136
(br 98
(k 6 9 0xab26693a8c43aec45cc393a069d0a97d89f2a666d307b5487c8d2a95584bd162e2fca92249ea8a974c5322a4ab61bdcb6a268388d177078b8a916e55936970714faed872d)
(br 74
(k 7 11 0x1273dc4394ebb24e999ee972060f73349d461ed761f4fb07b9389b99a9cc34e90320aaf937334588faa43d9575f465ef4d0116a955d7e66938bb09722cbb468bb38ac49b96be420a979984bb0e4e24e791334bcb57707)
(br 130
(k 5 8 0x16e7d13940d5640d6e89112972664cda70723229c711f5522ee0ecd)
(k 7 11 0x34d2740c7c84dadcfa1ee4caaca31ee939a68191399add124cd270d34f8a745a24519a622ed34f8a73dcafa1d1731568999ee818d31ee69a2d5b3116229cb799a4ef932d146595623c7d26d6e49cf740cf925d7e15245a5d9a40d33089d7e661ef313346b8cd55a5e5a8b3ec5b9a634d2e778bf266870d39994344d0b96a5d17452066990345d555a75))))
(br 101
(br 132
(k 7 10 0xb523e958d391d142eca6b4e3e1fca729a8f12a62a1e4e95cf44a90717f4d2c4e63e5ee454f95189914d93a0e9512a4fb15762d4ad1ee2ed0e9569cec4a8bf39849d2b4d87931818568b52b69a7b3e5ee18a7bbe54743)
(br 90
(k 7 10 0x34c9b2468b13649cf24a9fc6995798a2a0b18b8ef3187897cc49528cb193a3c1cd3a26496a6d762629d81854a3c4e4ee9d69adc45531818b09e4a6a764e50d395361ea72c21a47d908a3106b71435351a45a9c29aa93ea3e624b5f2f7)
(br 97
(k 5 8 0x1632d1fc5f94e254fe9d08b27c22e868f8ba4e12a9d53c3c2554e49d1f54846bd4c5989f2f7)
(br 139
(k 6 11 0x1073e51507cced5316e4397e91d5e5abb1628a8509632d5d9472714e50d7e22a82a2d3e48d630f0559628727e461f258a1c8aa7e7627c5d96287a9b4c1622c51aa97a98a25a95315f2f7)
(k 7 9 0x2ec7c8aba1e46b110ead1018a8c5988952b5162472140462cc53a1ea62cc5ee22abb22a98c0c988ef0f156f7b5a642a4a356890c55074a8a1c3c98c0c485614ac9cf24552340c5694d4ac3d16535052630320e1dc59a29074ac9d3a414f52429515b54d2b4edeb313e5eea7)))))
(br 131
(br 93
(k 7 12 0x5093e77b344b83e8e22fa04969a6a947846aa48153899addde3bc3ca6ca711e3d9f448e12969c53eb51f61a74d1233d4248ea1321ad854ca5314b44fc24e277b144a51549d213c83ea3c4662e3ea5c4d962fb9f83ea1da627c40a3c5888f28d2f39034ec34f3e9865d051d5ee24a53b34d23b09c65a165b0cb47dcf49d9294ec8f28ec24cd5448527465233ecfa8bd361295)
(br 105
(k 6 9 0x2127b4aac41f4f685ab45a8b53b92a548b585a8c415090a92c6b6b53d828e72b585adc03ec16729d0fa38a55621f4ef0de955689fa9a9c88ecfce2770ee1c4de950e247bbd6a9b)
(br 81
(k 6 10 0x5acfd0950c5392a418df3316e16e8329d6a4a8b7315194f85b8f73f4b5533b42c8aa129d95231443aa66649d170b54092a54cfd4efb)
(k 7 13 0x2c485adc274952d5f6a716a2d45abed4e7f1525b8b713148505348faa71622a494c659a4860a4a5214a884ca521adb0c2d4348fa9512a1c56acd5389d425872716a4a8ef2a59a2a60a3142a4ea948c69515262c15865bcccf62dc9fb0e16314b52544252a5aac521243052523be7a18a4b52ac32dc4a9dead9087130cb782ccd3697))))
(br 91
(br 166
(k 7 11 0x1772f04bb0d8a3bd6b210c36296b0518a14f215aa8c9f880a8e661ecab938991deb520aa781a743d45dc7cfa2430507744a8d6ad32564acd653d0130c7aa9c484a24c4e217c8329d02b53d8a72b4c52d556f70754555a156f714e38a8d6b09)
(br 156
(k 6 9 0x12d3dcd32be1ee8314eab3f9171f52d3dd2e69ab48c8f9476beaa8ea0fab126e0a9d2424860a26d4658905112a32c65a28d212044dac53a27482a3c4e87751a25a6b5)
(k 7 10 0x2d4c321c988bf539315acec4fcfa9697e1528f69ca4698d325a99aee4630c7d0f64d87b16ca326ec2b59fc1481847d8531454b65f8bb91a64538b65584267695c9ce6414ada025fc9c9e90182ccd2e22b0915733157274fd464c45892982cfc98a74539625fc2606146bf20238a5c4c55218a3e9c5014b9ac25cda256974096def43)))
(br 86
(br 161
(k 7 10 0x5199a939fc93a061c5462530345a1c28c6158877b149b1014a9a67a2c484c059a9708b8b92a2068b77afc99851ad5f69188b25e7921cbf28c43cf6f798839becab22c999ee91a1e43115a6a3b0921e9b80827e694ba5562a7)
(k 7 13 0x4aa6c3dc953bc21aa4f63bd162553658a9c4e92742c96bbd2e4fd2d45cfe45aac4aa4e8595f3ed52a31ee26c3da8dae3dd132a4a14784ed467125455a76f70953dd13174f86926c26e6689a2c44d213a9f44ac5d2ed3146246ef538ef1f6a322d7e3dcd726c9da7da72f))
(br 81
(k 7 10 0x21cd7152a710e9398a27f19539bc22d5209f9dbdc3db5d6ad30d78a9162a445a354e1ed154c532bf0d34c4334a9538c52a5af3f908a2a9243a9af91dd3f93bec47d12508f95885894f3f11654c559a3e47b27c34d3e858a1c5df2ab4a8550d2d31c4559a68f0be4d88926c9596a5c1ecab3897d535521ed36454891124a9eda6d713a4a952388de588459a45540a9d6b39)
(k 6 8 0x9b2a4939167b87ba7d52c321e7ba9c3344aaa516bf18a234c5438ef53887254bf095539e4478919f69553cfe4ebb))))))))
(br 122
(br 124
(k 7 12 0x5bd463e2dccb8bcc44b8ab51855a6c55b4d8217e55d54306669cd7e060c67b2eca1aae4f1d06999622d465f9867524eab8582c56aab8e8518a4aac47d2abbabb040b14197e91d5d76cb8bcb42ae720bb8ba348525eb55b88b96b2d2ec97c0cd3658379f64bd16a10ab939435192f50d17015686988faecfb93a542ecd3177270ea8ba8d2b2d10b1d24e0dea33ed274a897d0d0b45ab58315)
(br 129
(br 96
(k 7 10 0x4d9f6831f24e5bc5c24f418b8bf87d3436ab453885a5c9b29cfa1b4539ee5f946571462d4a77b9ee9b19232408a728d2a34d0b27228e829556c542ad1729299428a732c9b5a8cb26cfa14e50d7f5d0bf35d5a35cbf42d251626d022acb71275f87b2adee97a9cdb1d)
(br 101
(k 7 11 0xa89417bc744dea27bc643de3a14ef78c9ec34cf7a092914f1d4891d2872958a949791717f3717f434be831512fae916132529dc52a8c2fe1e710fa4695221d4ab1ba88b15236a9c1f48d5f96317a88b7698b529cae941a6c5c97c75ef31)
(br 91
(k 7 12 0xfa8bca51d07d2d5179489f244a72347d8c8a11f52f147438ecfc978a7264589a67b9f6ba2c51f45d5a4be3b3115a11b752fe864c54197c543dc1ee63a49023dcbf36c745fa5f154c8a30818cc141ecbe41bdd6a4ac3e8f75ac6497c554e23aab2ee2f4d)
(k 6 11 0x4f916bf17e14a5ac7672a32829c89794925687418a93f534368bf99a2ea12c450d1614330a2e922c92a14e5f984db41948a33dcd72ea7b90b45afc27e5ed329e62ad))))
(br 119
(k 7 11 0x89852c5d9645ca0c4de62fca0c4d82bb2262831360996d31a6116bf226d35681bca099a58a5e2ebb7985dc5c5dc4d833301cd827b538c15f82d5639e962f3304d35581f632bf12d8ba32f35d858c745dc5d9727)
(br 139
(br 121
(k 7 13 0x4c493a7f3d12a4cd4666d340c55596e4bcf4cd15666a8d02051976c1b3a7b274ad04658a321e8aa2d4e28d6e29ca914249ca6c8e02955da3425c8b1764ba86959e89fa5e262ac4589555942285529766b0c54a3249e52152a53042ad522a48d4aa5e5ab1)
(br 101
(k 7 10 0x11a0ea46cc55262cb448d3e2a460ac491a7eae48e2abb1623057e11e955d8874ec60d0d47271164c54e4149889522cc1428c158d0d1e1633148c58d0c95a46bb1528c9052c6868b4fc3c8c885a1896ac4c3091a6a34479b55208595a5a4745388f55c664f4d4c512262a1c649512d2b956a952919055c669a8ec9d82f7)
(k 7 10 0xbf28c43cf75fa2c19e1e4a91543d16ab1464157628c4fe7abb8a820676a1a8cbf2c64e13251d344b88528d02535526b23aab7badc4669a968a1aae3a16c51bec49e5a5352d8caed2a058c3e3a474ad8ad0c2c55396c6516c1)))
(k 7 11 0x9f29cc309f35da67d92d33672a30a19c90b94a0242cf74be62ad0a730c7d3d8f7415131a72f2c6764651544d762b52d85adc8983ed4661b5cb78abcc5d93f43cee32cbb938a5304ab7b90f2adae11961b04f34b92703e9277dd3583195382c56ebb4cc29c8b2ed970f15a1cc8323e975bbdd3e1e73f2273312e5396229d9b2715a29d970f15a2d4a70974c9acab1cd6e46423c8b29e9b0f65bdd532b)))))
(br 130
(br 129
(k 7 10 0x4ea8c90a2a7594acb09d152cd518368f74d274a5658a714e84d556ea10a54e85596a53d0e3a45c3da9e221f49da569fa9c6b93647512063a6a7cfab55b88494f4d2d44de2e438a153a944494a29b3775a7597190bb4f9462743dd362226e9f6589113e7d24288a742d4f645d6d24488a427d4fd34a8a92546862651954521a6c756ec5)
(br 139
(br 98
(k 7 9 0x2ad2e759774d0d62447d5da7c5184bb0dd609f99a5b5112b215dc1c4552d3dd0f256eb478a32761f552d31214b6761f67abb4fb2c10e47aec7ba9aa8aa4d22ec4baa58620f2d0cb5293383859424d38acf428cd38a8a32accb548ab4b8871fc659b47d5dd353f11)
(k 7 12 0x41d432a447546b70d34f829d86a934d96152c31869d1772d83a545b94a12f3343c28d2ef74fc4f883a7d7617699619fc30cb19c8cb18707a88b120e65b0e22a913e2eccb58b4d2b3d0a999827f3d549a6bb83808b91cf61e7baa4d36583ea7c10b6b535031d5bc046687d5b8bb838bb34d9625c34d4acb84911256b72724e54acb7b9111864fc1c4793f535114eadc4e842a7d42161a2a732b47b2dd719))
(br 144
(br 98
(k 6 9 0x4b9771141ccb28ca682650f2f1964cb0eda07b97a64cb3eaa4525525d8fb518a309795d342f8fabb5b8892649d4245d9f6223ec7d96d99aee0e28cd32ed969f)
(k 7 11 0xa33cd52cd19a1f56a2d53669875a669d1f56e0a7328c3509f69d0a7839e6cd1233ad962ed3f798bb4fd4d839f553011070bb4fadcfa1d6cb0f75387daea127720efb1121d73745a8d3a2a50766c64618fb41d764b42ee0f014d8cb28ca726465a0e174eec33ec30e0e29cc379c055232d0769829dee5dbcc4e8d33693775b2c61869cbd3f7dc1e3295))
(br 149
(k 7 12 0x8899701197190bb88996c5097808eb17675c056a4cc39bdc84a5abb62adc35ca7879d62fdee30ca73f93f1d699c452e14e53596f78c8f31eecb1771162a549c84b94eb11f6539864e8c366a86923cd296284eadc29e72f78c87ba5ab712d87b2cf380862a02404c54bccc4b84593b4d4b60262c3c6192e5bbae22a9)
(k 6 9 0x186cd113619467da5491861c1d22588b750cf497a9294b1416f2d898b7918a53362b0119a3eca730e0e2d4c31f56f19)))))
(br 138
(br 129
(br 86
(k 7 12 0x4449bc843052a0da46c257e668698d642d166d9787599655adcc534e42424c112a65d04609a7218f8a0cbc1b56e255a73989d542fc47d3ecda193f2266699cd32268b508859a68ece64212a6f286a72268b60d2450d7e0ce3d8d639a665e099979e4d3908c550cd30994256e539a753444da54c97b4c97c2c55a5e42cab18d7f43458979473f2aea992f2fe8685a2c97b4d5331)
(k 6 9 0x224a10cb3051311aa38cad428e3232d1136860c651a95222cd09bc85314c92f658914748b9214ca345197e466434d5b94d4c622c5))
(br 124
(br 86
(k 7 11 0x2d49ec2497884a1e6e8b13989a7a1219eb5d16202690a22a4d2a7276559f6d751cfc80a2626c62901a1aae7a286a72262be9b2a67ad74588b27ca1a349b2a44fb150151ccc5f850cc73d53a16147437d9494f5572716e0d2671e4bf7d96a27650d541fe822a68718c9f45c99ade233d8494325e9bafc286879bb2d16eb)
(k 7 11 0x59e5ac111311b5560a842a49b888d350cf41434dd1661cb46189b3c88526d173d8891d0c34acb583011969788f26c9560ad4a093d5052f0a112e50a049fb1851cde7f4d5b9092ec26ea15b90943bac8b8879bb4d9647411aa37d9a74d1762ec5292b33848a569cf622c5))
(br 139
(br 98
(k 7 9 0x7997ea127a3ae3a2ed424852eb713d50e3a79aac4b99625e422ed0e5f8870fe43d04a09a546a91865184ce833d5d8ab28c3490ebb799414b48765830ec74d4b45192d5dcf622950ab1f6a3a18fb2827daee0e2ac4c5570f12d559f6a326e9e956d323e90a629692d21296a567abb888a32ec43b4d969f)
(br 86
(k 7 10 0x32ca32ac809419ec9c28df6758a365a344bb4c2fca334df634dd62fca728d96a90cb548a3698d70c621ea0cf4a355d0e3a0cb43a8c90a9cab88798e86bf46a2c7d9d621516658eb5b851beccb19a36898965092ea2c4594628cfeaba184a895226433913b54ca59ec45a69f)
(k 7 12 0x4f9530107994665a35165488b50cf427c448c1539af2114a17ca546a3aa380ad42a50715661bcd422a50715645893a3d52f380b34939465088d60811a8f61bcd9a44445a1241ee23ce82236235f14284a22a0d0c59d76558a0c25972734e7a08d79a87450a3a694349e7aa50a323d4349e2224ebb24eab79b360295)))
(br 144
(br 74
(k 7 10 0x13d5544bc7c28a4669af353becd727a468fb1525195545a6b14aaa3e3cd4d7d90b1f727a291f21654b5c2a4bf20beeda23e9716a459f6d769ab45f9562ad4e5d8c329c53a8cbba988cc2d3e2ac2f67b539fc5a8ab7995a972ec539ae7da8e7e4e4992b5113cd16cd)
(br 69
(k 6 10 0x8ea328925f01101224a15193279b344fd333ae6e35e1e7d93735d014c46b93f7d9534be6f6d548d78584dce64da5ca6a2297b5da6ad)
(k 7 13 0x1370117e20f0153861bcd42cd0cb4467aa6b1429ca30aa29cfb43d4ec62dc4c4fb3d936a79f841adc9769ab42244ca859a20f4155443d333ed525b8fb8599c758eb5b8fb859e43f8ab35d2e51cfc8f9ae3788d5a8d77d87326d32d356844932a312f32e1e25f635d8aa9f64d4de666713197835b0c9b1465f83cfc4c844bec998888765b4d8a9f)))
(k 7 10 0x4041c5461164dcbca0a8e02b528250a02951ae535295044ccc60e05d51b5de6c51164f5f6a087d9a60211653c4c699172f0fb6b94ea398ab450430de6a12b6928c83d916ad2767d956a314155bce02cd)))))
(br 142
(br 98
(k 7 10 0x1035f9469f3bc25c5da7e43071338184c956ef2564f66626e9741caa976894c88955a7e431120e88856ccc5d99651ad465b0e9a41c1eeb799c444fd339097e7bd34c62047b98d3750c51b2d078b917242b51eecb17e27d474309ea6e9d848892149d61c4556f9)
(br 90
(k 6 8 0x1468104fc1e42ad0a33de9a44c5596ea39c8d32dc819eecb3e8a32ac29cc655b0418d6e469473156be4518ab66890a65178386bc865f01)
(br 82
(k 7 10 0x32c4bab4f7232808879a6ad21e69b2d3f171563e9420a7aecc46d4255a29cc128ccb8cc0c19a97c055a34cbb8392f2c59629cd32c43e912bb2ae22ef19656a267b88f28c51d0ccb41e2e284ad28c1fd474315a29cd73ded64247ba2c899eea7af8ad267013487bc04ad31c4556f9)
(k 7 12 0x5da851914628c50aecab42c04446061970712149dd7117793340c2de06ab7c881c4434e43012921ce029f13d8885f93e5b956eb25e02efa282ae16222a1a5c31b5e068ba2c90845afc4f612ab888cd2fe02ef1de4c60690a02486121171115588955a1c25568ba7c16f3327b093184c50131ade2e5255526250e7aaa9a49b55be50aad))))
(br 102
(br 128
(k 7 12 0x9f49c50c9f87c4493bcc759761fc8d79c845f9765593e267113cc57d77074a846bcd075a8a321499c4493ab54b171333ae2230e0e41d6a1568f28d4aa9099a4e7b22d5a5f8a722e8f3cd76ef0bb17661bad2a286972fc9f569e60955dc1cf32b64217e47c44ad41c55986f35485296a284a579aeddf2d1174855a2a4a097661c5de649c93a962345)
(k 7 13 0x3bc61838a5577071dead0a0a962e779172429512eef7984aaec254f67d84b9f6955dc84242955dbbe0f3d1d625ceb959273ad03a29172a4618eb9583d94ac32564b55f3ee2ebb3f91729c75afc958fb8b839c5ebebb46818c7b2ad2e879d72b14a839d71754a567a3ac156f74b52a254a512aeba2c5c29d4a75c0e3311))
(br 98
(br 150
(k 7 11 0x5da43071a651976cb0bb9f9962ec5dc860e41ce2950a53ad962ede612eb712a90aee0e4855aef17e5d8bb4a84f97e5d92e7d1e6c354812e7d5489f5dc1e42156972ec4acab4b8cb20e955da7c8c8cb988bb83aa62e0f655afc658cb42556d30f3a78a58481167a5fa7ca58baeddf11)
(br 124
(k 7 10 0x127267130f73acbb5b8bb83854bdd97170699465dc5d96176952b5311966995a25d6e7d83c845691f45d2727657e2ebb8393b10a759465dc7c34ca3429771765c243ed761f5a634c5288745d1abb848af9ec3193f3b32c8fa6eab7b851a1456956970613ed4630cab7b9a6a91174692a3ecce69aee6711)
(k 7 11 0x2ee0e34cbb65c5d21052c5de6266bb0975dc860e9506d246c21146d988d315aeb20ebb14a5695727a085b89727d770790bbc2be9ba5e6635c4aa5e1e2ecd343c4b9762acc35484baac4dd2e6b2ed3f331564a8cb54bde2e1f43e841424549767dada5c3ed7669c1e422c67d0a5b1c241767d90b4ddf11)))
(k 7 11 0xef22e7783bd8297909f412e714f9de1de9790ab460a0e18283a3e4e35c4da2e77c1cc11aead4b8f31198b89723c9f77c1d76952422dc7bb2c7b8cb51a72891ee51996ad98be4978bb26e0e44de62dccb0974a8a97bbce5609760d5483cc46582ea5de62dc9f569827d20e2a48b7984aa5d82d7908bb1772f16e559a64b9772117655a55de4bc28cea9dc1df301)))))))))
(br 88
(br 130
(br 117
(br 116
(k 7 10 0x9f2544f833a54e543a6c1f50ea90fa7287d5aadc47a1a468712568d4a8a75485ca5c38a3c8e88d8ba9c25d1eb772b0c8c8b55ba6a4ad522a453a344eade1a4a45bcac19d0695a6f1981896a5d1112e4fd0ca915d4b522848a0d0e3a8d09735899c4484c8d1d399234bd3316b2b3daddcabf084c65234f8b79592d11696c8d2b2470f86887ca5190ce5bcae0623c2753e8ea731921e8d16ab727287aa62ecb)
(br 134
(k 7 11 0x14ecd1323954e99a5621c47c5d764ad17618a92567128e9593ea766c442329f22e875d8a18bb246669fa344b94ea96184b883539c44a5212bf3953aa59b070912ed0214f2b5484e4beb54f8c31864d0c34797e5f1c450d7ea772adca184f14e9f9d84fadca79187943caf2869c8def72869ca8ab79589ac3c91a57451113e97666cb44b4f722ce25496e69ce62ecb)
(br 140
(k 7 11 0x1215dc1c3eadc83b3415da194547b2e562dd0732d3e710812a49f5b92b28a47c5caac8495a6e476870314384a2e9f6584fcfc9fc860e8519634c69adcfa41ca72dd031a7179e865d4d038e8a714ea314e47b2c6587d47aa465a7d9b392064e62e50c4192e66ce65711)
(k 7 10 0x20695a2e4ad176192b5fc4434e2e90c1c4e8bb96903286425454e54f2b0d33e88d47c5e7acb09f65a06728c32fcbb177072428b91781b2d1a32d360cb5dcf44767b031498e9179ea7c399495db956ea1081a2f3d50c538e32b88895a068b2bc9f65869c860e4ac9f12342a5a4eb956eb9))))
(br 131
(br 105
(k 7 10 0x1211f65d8714d92d22f3965c34729f6485ae242af658972424ce1a2bf234ce2e875da5412e8b2ee5a2ec9d256422dc5dc7cd707196bedcab901f532bb03d9d67e4a8b946a5e422dc2dc8746a1abb99919505fad1)
(br 93
(k 7 12 0x116236af2d0fd579191728d3f52e344e50be41cfd6e21b334b4fd4f91423c9745cd13951a23c9f54850c5cd111d45d42475a2e55b9fb6305491a959988d3f5a221b33246fd1f72d7282551b3308f4a8955487d5bcb62e870cd4b93e0994aa1c5ca5d1a48c4cccc25cce4ccfd3634420d5e955488ea848eb44998839f9f56f21)
(k 7 14 0x4fb2c619f60cb66c64a8c75a2728cd19b2326c91b2c68937669f64e4cd2a5976390abc908909ed9a345ae5b811ad1254a9adc848690d3a5529b071548cd90bed8626c3349990bed5e3eccd5187d8909ed4ecd07ea0d1e21b2d12a50a1b214bb0d173f1361ec86a6d2a09cc34f69754917173211070d458b9057916a754c359a13f0d334fd19a7dabc20d0d1e64f906cd54866a9d1a7ea2da333)))
(br 145
(br 91
(k 7 13 0xa1ae44f4fd235e68e94372a6da33f0fd68868a7d96af2327a972234fd07daea8b2b68bdc68845e7ae5345720fa9f65b4c2862e548524c29ea853e1024fd06e9106a4a85ca4fc3ed153d25e20dd2e51214ca344ae8a9ebf5a2bb)
(br 101
(k 7 10 0x1dc68a7c418f3439374fa2c5f96a6889f8b8235162362e68d5d0ebb13e27d1622c4588354a7e2e16c548de8b3b84a99c1fa951dd0a5496c21539292a93da2d4f0f0775787d1dc4f4fb174f90d13d8b8fd68a1abb4e50ed3)
(br 116
(k 6 10 0x234fd2a5cabf21a5f8f3475a221a9eb449b8a97a91d4ac4a9a2d71f6e538b0e7e971a21524f5fa43a2c54aaca89fa549ed7f0f0fd4b9671a3574383949533a6daebb)
(br 126
(k 7 9 0x2125d99aa12e45d8c38caa4618aaa84b9878cd2e5ef2b2665d986424bb50869a6661ce442c2572e515e3951d4b89721d762ed1d669434dc2f29712aafa1cd545848a1aaa9728af70ceaf34c4292e33aee32d1)
(k 7 11 0xbf33487d0c16cf75384a9cafb5784361ebf45a3429d865f8a72bc9f68aa49b2422550e12a9b6baec9e88735da2d31ee2a59a26cf709b22e1e7ba9c66952335164f51d13f389328d3352eab689191368ca5c8c9ca152852a29968a1d76f3)))))
(br 82
(br 159
(k 7 9 0x17666ce4f50d36bae43dc97688d14d952f3117b082e6871d05b68c650a45d3722eb913b199cadc27b395c8c33dc69a7e32fd0af15e1ac7b4badda245cd12a426e3ae508395abc234fd4ba2d8611d4185b3eadd76e9)
(br 173
(k 6 11 0xe93343f4689528bba52ec32dc439ae958d72dc898b78eba5ca32e2ebb1965bb4c689ea25ed145c6596f2b8cbdc3a5a226dae345a65d829cb72f4dd171527ecad970f)
(br 187
(k 7 11 0xc32323f63e9f1761fb1f44d422dc9ca7aa1bf57209f8fa5e99aedd2e51a61971f7b8e932e1e11e3d93f11186e92de66d1146272d729cf613ea7658659cc7b26ea488eb2e865b5bc0c32dee1ecf33a487b2d1a19a65abcf729c5ca5dfa30c43cee7bb2d52284b934499abcf75bcac5c851c64d311ec3888c374895bdc8f21e69a7d9717)
(k 7 12 0x272cb7bc5c336227e96e29d970309ac3c43e870365bd432d0316ee542865a6c6b9177291765b4c106d325e2e1f60672ade720974594f03286e57eae443e564cd0f8b8c322626e3abb7285b9aebb10f978b795b2e06e912f4cd2b3cc87b2d0a4cd2b1034cd2b41933699f49590f65a3429cf625683478f740d0f65b36220b795c0c97c3c5398645d2b5bccdd2d1))))
(br 75
(br 159
(k 7 11 0x2e486952cd12b1865c9371d6890d284b99cadc35d432a58626c4ab0ccd508a91ae335f7217a929475215c82a59b2114338c75a2f311e5091d425295c89bc75a2152c33344dd3ed18cbf44e91a15e712529b23447536b76884d96e5b12af55d90d3f41de1a54ad450e1a26ca9969fa952268b88516e4d9d63ae523a4256a35c94a3ae586a3586e9)
(br 173
(k 7 13 0x256869cb390d795a2e8c899c5c6b9f7215c86b9b4a191e23e124ad0f1f7335c9096ba34879f61c51e2528d6bb35a217666ccc90b5e1b1123a475ca908f7959aef310d474469525bcac30cb795a3b1799868a6ca907b22d7e8d87ba426f1d6889bc75ca28488a12d13a4749a30f3de56fd)
(k 7 10 0x4ac23dee9cc5c35d1a5ac0c79bd466895b956e798e540c4293b2b7eae4899ca818fb07555b0e2e30cd716e7e93aa4839934fd35ce2bf1fa4e91ab995ba444d9a749fa3a66621ef311a66c46520e24256e6d073849728d21e79b345053d87bf656d1)))
(k 7 11 0xe2cd30cbb08cbf59a5d9a69f087aa58619ca315222da2fd66a9c254d18797669866becd30b58c8b969ce5467990328cbb74b5c2743892b2db4606465213d5761f4b91264fb45a6b717669853b0cbb868af2eccd509213dda2284418b250b341dd9a4ad1919b1d53b45fa2ec3355ea135cd1798af0549dca757b0c6baedd21064d83ea0c419ae7b26e0657b44d307b5088696d214d8e941aed6e6d))))))
(br 122
(br 96
(br 142
(k 7 10 0x8f038ad51e4d93c4b849d7ecb8b897798999fa6f11ec329cb555a041c4fd26d2e12e4c9ec7ba4e81b2d7e0cb8b933435a89d26685559dc45d1e538a75a8568ea42a3ca755881c650b3f57e50c9f9e62fcada19c472bf49fa6d2e8b)
(br 154
(k 7 12 0x3f421d16ad13630cd72ec9b4a8d71ae21d175da561a4e80e317abaeca75691312a53c8c8995a4d92a53c3dfa9725a4284c9dc9b4e8e50a3388be8b56aac43cd72ed2a35cbb2561a2ac8b43cd74e87112eef282950e643d3343a2d5a22c459d440d169d255fabf)
(br 124
(k 5 7 0x49c5596a576467daab2115635cbb4d96e2de2e2bc9749e172d)
(k 7 12 0x394293277d84da4e5dcc49fa4f4991c3425cab919f62752787c842764221e8b1ee87a4e5d9f45da561a25cbb1565ac9dde276a72d6071908fa175d818bf779ca1ef173bc5fc0c8b895a2c5f99681256069d8c8ef26c2bde71907535d7e2fccb938f335d365ba744d88fa5ddead908e51027792b197e8a496f2145c1563ac2e9221e9b4ab965b41))))
(br 124
(k 5 8 0x3ed5a81afc81cbc579762bc10e8d2de2ebb968ad22eab2d606cb)
(br 82
(k 7 12 0x5484bcb5ca7b9334b48bc3de6474af23b3322e72a3af774889894a5e4614f3187b95fac302b50e5bc5ce53be521de9727ce58e887a330323ae52a5d21354c61e8ca1cb715e48d16728e596a5dfabb24e22ef749c4762f031033dd163dd8640c4791d74bde2e838c820d1d8bbdc8b8af77c9c9895794c0d6a282750eb3513e53c0c9a83b9168d8ec5e1ecb)
(br 75
(br 126
(k 7 10 0x9a94e4c9ec8ca52395038e95791a2c8694353e070b13e4a9ca4754121a89cb51928e4c69f0f0e5436af2345aec48e52a08a78cb348790f9f8a0a32959585d9324b5313acd4466565dca61a26244d0d9fcb49488325683231234ae8298c3dcac3)
(br 116
(k 6 9 0xe53d91d2d71725323458e521f177d894c0e16bf08d8ea1a27f1d7b8810ea8b2a435cf39fa565a26e9191348e5af725a8684dcb63b3f72b0c26c9fc65164b49b4a89693f91a6c4b646b749dcabb)
(k 7 12 0x85c0c1733f72b0c45c8bbec85a2d7e66ab413f5ac8c61c3e4213b218c8ef3942b4952de2e11b1789cb42b5365b9df21466820958b85cc5dca77aec4fd1a4fe5ac315277b365213e45aec4fd162870f2873f72b0e3af3)))
(br 145
(br 61
(k 6 9 0xa74fd270a766986116ad1cae904ab9682fd5f89f16c54a2d970f094b95d2282e57e87484aafdfae56199af70a12784cafd520bf234fa8735d2a21d164d51910efd2dd3ebb)
(k 7 12 0x538c3859361fa7499d561569f65c3c4dbdc618a1ab44a5ee2a61ee91ee436aefd5f91765a2c4f8f332d0e6b84c93eb55baec3edca30c9b0a91d27eb94ceab13ecb87854861b95faab26dee2dcf310f4f952cb0cb19aef39682fd578fd3ccb71d2235faa91965b8851f5fa9f5d8bf0bf4ccbc3dd7e5dba4579860e533d5d7643c50dcaf721b575fbf43f4af08daba1d76f30abcd4fd87b2d1651))
(br 152
(k 7 11 0x21ee522c43d4ea924e3a472bf5ee22c45ab4e91cafd87afc2787eafd52459494f9192fddebb0a9938b52328b232a97b88eaad19819031354ca2c29e6aa90ee53a7e1ecb07ec3dca43d524583955a74855b95fb0f09f3dbdc21e7bd0d5a3dd0f7491d3dc72a6b0f7ea2d7e1de54c9ca1a5650d2b4591954bdc4f85a9328f3f5524ad5b1328bd0d170f658e51d27eaa421ecb3f68e1f50e5ba7c43a2d765f)
(k 5 7 0x3ed0f10687bf54ecd2323f4f387916c321e27c958c91d43de6bb)))))))
(br 114
(br 134
(br 142
(k 5 8 0x2dd1116f071091a2995b89997893d25d234c54532bb83c8c0e343608a4b05d30f)
(br 136
(k 6 10 0x93bac9884d95aab6088d25425cbb8b917313ad7e3ac11f534bc5c3acca4aaad872d26614556cb62e276a2d55a2d3)
(k 7 14 0x24eeb25ed324e4c65e83bec74a5e11b3160c3c45986254eb41ea212ac141e4298cb4a292f41e4230c458e961a469250d2f41e6209510e9d9c577073f4e984c8c5f9a643d86305f62dcc13a56a1fa16e4bc8dd2c314f7e89749dd214e5bba5d6bf099a4ebf27e9791a1e26df62b495968a1994bf09ead46b052207191bf61221f2f16a49d2343d1ac10aec8d0f46bf66329)))
(br 142
(br 104
(k 7 11 0x1390659cc1c4bbcc4b931889fa25cbb74aac284ab578b70fd3a5573f157274b8e975cdc26e977e8388f64ca5e0e234ada5c9312e83a656ed309f29c93871a1a5de64c5fa74c3c83874a5cf6272b70b72ee62fd17619c4febe7b2dd2ee93a8972866712ee9558970714baec5dadde625c5091a41aed3323)
(br 116
(k 7 11 0xa325c48d3626ca74b8852349b29d56c109b1367587b28d7c99116959d644d230b73f4dcb52e25c91a144595e4b8af25e5a29c979ba468d55b0c08b20d864d9d4ab0da45a865a0995ba842650953ce29791aec4a51a7e95e4d4b712ba0a62fd7b845bf61e24695916f743d2e56e4e12efd49d7612e4f92945d0ca0a6a12ec322ca7a1a34b718653c9dd6bf)
(k 7 10 0x12f27b0713d8b8eb4cadc8388b799fa97897a0e79c8c9791783b4e7a11648d33071234ccbc4cce692bb1fabf0ab9c84c4de45ce5a625d2f1a7395b891aec22cea2ee2ed38384f92f2343de61a73917e4b90f116d39484bc3de629d3726e8555cc5fab9)))
(br 126
(br 104
(k 6 8 0x55cdc4c6264ed078fb4c4ad2e2ac5391ec398c3c839428485da1caf15750e6284a5e6a41d454c68323)
(br 116
(k 6 7 0x14e9722653aac25c4bc1c4bc2646bb0979683892985a5e46c313111729879311762ed0e43cbb55c8e12bf)
(br 92
(k 6 10 0x8b69a47394244ba1e18697216468f9239c9272872384881afcd31570f0d32ed0e097849b48555c8e63351238f8d312f230711b52e428a729ebf3cc3e6329)
(k 7 12 0x107918d352d04aa888d5491cc5564b450509aaa625b8a08611a61355117314bc8d7648d1f12984932b7698459571108f87ac3292b6959f291c2414e714de522ec81a1e8b439233dd57315fab484a3e47c96c4c988954c613235d9413e4878a72268b43cc4919562632343c257ea1))))
(br 136
(br 104
(k 5 7 0xeb24f314dcae8a53aeaa29e630f08725c39add1a4e91f4c44bb5c83a6e98add5ad3)
(k 7 11 0xaaa9e1e26e22d0f31559171deab5d91f4c44bb5c1ae6e45e62b769848c5cf92568fbac3bc93cacf9848d34592b47dd75511e4f87120c9f8486b2ac43aee2e1ec7327d4e4b45590e8d0f6d345cc57ead12b2ae5a3ac2552f2d618ad11729e1e7b899a35165d97cb59769592b49eb69714111639d551a20c7196bad7ee9))
(br 124
(k 6 9 0x8d20f2d08b90efb10ed383cf42665e123a2a7a96aee0e21c9925a9ec5d6ea11f62455629445cc50922f2d1176b893c1d0efb5d881a4f2f0ab40d2784d0d7ead)
(br 132
(k 7 10 0x3ad7eb93443d8972ac48d2f296887b08b8ba52971569abad7ead11a49e7a2ca2ea5d724f5313ec56c8d7643c5d96f2316a43d165d88d4f439a46ad4bca5a2f30fb90a46176a12e4484875dab6822ec93a2ed39ec1c9183ad6f1727a3aebb1f0e62352e5dc8c5d93a2fd1a2feba9ec9e8223414f3d5a9174c57f271865f8bb56c8e6ae9)
(k 7 13 0xc146d152d1de3bd7634e0f3d1465b846aee0e16f072a85dc1d3598a845b891d1461a745d9655052e87cf5e608da2adb4183b449c96e11791a1f3d79845c8d414b60eb917e1f6c1b6923136fb2fc838fb2cd541a677d5576d134883c8cc108ba0e972de5a554972de46bb20e45d6ed32fe8a2dcd325f359892d5545d92ea7d043ecf383d94919a63adf697cd572ad)))))))
(br 126
(br 74
(br 140
(k 6 10 0x15e7b97634cbbaaa8a2ee53230cb5797669c1caa8af2ee122be8a6994128b295fb0495a469f8c15392b618a71a24ad869717e29cc34bb062383)
(br 160
(k 6 10 0x17f0b44c49c6597e69c8dde21e5dc8cc117e9795d5410ebb32d4a83895c3e473d05792f2b618c12570f48d9612f2b41d76e921e9fa0e4d483d1646d1)
(br 150
(k 7 9 0x4ac51d7688c349fa462fcc12ee662464baac749d5863a42ceabdc64610ead2ed830d84cd45d845a12bb439562bcd31869720e20e7521e12bbaa8d310ebb0915dccc25cea49cf755b0c43a4e2fd2e11e4b9d4ab0e2875dc261af9)
(br 80
(k 6 10 0x1a691c353d0a2b4647391a653cd14266e8790f2569c97745186b92950991cd420ecb9b8f32ee464361f29)
(k 7 12 0x246ab2fc1d646d31f24ae1e4bd2b49d7f112460e984c8d2e0aa545721334bba61323559095f9331a4b9425a73512f34c21d772386884afcd30fb239e8d305d954b9558ad2ed0f2309717ebb898bf8f8bb918b987d448795593834687553a4619765f90f0d91c266a27a2ed27aaafc9ec3e222fcd312e959e643577231d286c3e528d)))))
(br 82
(k 7 11 0xf32ec32e070f1033bd0e21d3ed31865d8ef69c64334b732c4baee4610ea727e1e27cef69ab4879764b853c6443b4e0615a5d90ed377ae423287b2c20e32c354841aec94b2c53c6606e919a5d875196879a9192ec21d16cb08745b4e06116cb282bb12e43b4dde48c81b2c2dccb96aec4f90e9eb4df2a1)
(br 66
(br 154
(k 7 10 0xa1344345f2cb176819ee3bc81a1a8b10e9f4bafc4ada230cd1156b99f9092ec53a12cb152c317665b46630f13e26299a128750889a6684bbd7227c8fa5da2d31964245590943a2c659a64c6129f568bb4ccc312e5d8cb2ed3f09748a714ecd21c5d89f66ccc4f9766689f43c244b9f2c35097206917d7620c9961a5c958f6a70cb3a9329f1a66588d5da1da323)
(br 170
(k 6 9 0xbb43c50a5c65a465f93f29d098c8ad2844b909408ab36ae5a6ef2230d21243e7234c69c1c5da4e9d92795a5e3243c87a5c5b93e4bb4e22d1061a5c50aee4621c3e90ea109f91b45a6f9)
(br 162
(k 7 9 0x4650315a3347d8cbbc446321a65da7c8b91c34918a730e3248d7ea91238686189f5dc8c27b234fb4d42f90bb177070f34192f118c85b93ef714e8b12b61a5c25c7621d164faee460831d8ee56adc4baec8c8cb91a7da6d1)
(k 7 10 0x286b91f4a13a4d10f9509a286b4c4fdd24a61a4e5a30f066a85a2345d23bcf9142d19e83c8ad34d094685dc25432986c8c5c89732d4e48cef4ae124358625620e72f734c4faec5dc1c95a6e9c8f34ecbb9ea5da319))))
(br 58
(br 170
(k 7 11 0x334cb0bf32d5a74cd432e128c8ad997099aa230d17e19a5dc6498afcd33e893b2cd32ed421825d92eab48c8ea22bf12ed356bbc32cbf86857aed4232cbf089a2d0ebb56be4658cb2ad161972341ccd57883c648495f235d891a62834dc98b2e1e2dc871765699c9196e5d9f5a60774fd2bad99c4ea0cc1bbd373352ed1)
(br 154
(k 6 8 0xc3065cc49ad11a2e922644e66335162fdd213ecb087a1d16bf988cb12343aecd325da2ad21e212f9968469dc8788d5da1c66a862fccd3da5e470d)
(br 162
(k 7 10 0x12346469845afd2f0307d9888b1f632ef17e8c8bf74aa4618bf3ebe441d238c8ab1ee5d916bf25e220bb46c8d2d7cc3425e2632cab9b87b8b79f9ec4ed5e20d770721a4e87b19c8f66a5e321568b2bc2356e1168d43aec8e91d3349a1767b2dcf98689f876b72ed5a97919074650d47c4f96e4390d47d2f6f1399196e5d9f5a6d1)
(k 6 10 0x27296c4c61942182ef40cfb191764b93f5492946606e923225c2ae4625ce98787d699444de3a87a26a146672d110fa7a8643e7e29ebb32ca1a8e9fb0e5b0d))))
(br 154
(br 42
(k 7 10 0x40c65be41bcab7caec5dae4e9047a1d76d110e659865c8a143cd32ada29d09f3455687829d56d10ab4f90ea191b341167baad3e2ac4fa657e234bf0cd45aad4e1772343c458bb68aac5d93181afd0ead)
(k 7 10 0x95a1f314245fa0684ba429d524b90925d76d12065d8aaa1e2ae46674bae45f99661891b2da22073148c5f986975ca74868d14352e11ad143646cd0994b8b95f95612e691f24b52e7113e559b5061964d9b44c61e1cc972ec8b9188b4265a71439310e643c244bae51aad))
(k 5 7 0x17e2fccb2ec9d50be49188b559a64e881b2c8b34c32d2343aed1ad1))))))
(br 134
(br 90
(br 142
(k 7 9 0x851c4991d68192393893bad3187b2c38887c5c4d94eab2cb0448c87cc532556532f1299f8cb4a52384a423049993c1c2849d24d6e6b8a1a7e93bac08b38d4dd71719660aae3211e5393629c9b35ce2c128ea1877adb2e1f39)
(br 154
(k 7 10 0x1d66bb4c1af2d3ece229dd6cd087ce487cc5332f2565d8a1d5e1e2af0f1772791896bddf210687a3c3dcea87d0c419776110f53ce5d6cb08f8b88f55871254989661e25ca728c4aa6daec1132758da3ad3e25ceb3a8558eb1948e8a4b475c65233488b98245dd69fc641d52e4f9ae5dc8e12e9)
(br 124
(k 6 8 0xc11065dc24a3a565dcc41d72baa8959768d1967591d148396e1d59660cb42bcb7af90b1d4659f465cc65a0972be4f0b34df739)
(br 58
(k 6 11 0x3888f26ca32f92743e632f2ae27e519a6d70fa2f8e2bbb08d11dc8baac1c93a861c68ecb1ee1767d9fa5aaaba48591641c83bad5e5b92f39)
(k 7 11 0x8d1eecb0972bd1ab71515558217e7d749574e49887175d1d970f16e49d5743d2324e7ba2eeb6589f91a7d748fb334691092bd866999a452aa8d83a0c32e6223527758a92347183875b2ce95f8cd26d2e42496a467d0fa8d5baec4792a4084da16774c8b726cd33d8d107d5191e4caa44d8e2699829513277be8952644aa6c8a3048389b28d827d0bb83c251ad7)))))
(br 74
(br 96
(k 7 11 0x5395e5d9c4539ae9b286879f62869baa8bb12921d234345e321ae22ec328a84a1d767106f8387e3d90e9b96a5c85a32bf06f24dae1ae935f8d7245071f60ba91949ed2e2135543c26e5a426aad726a939091f517a9aed0ed315e4b8514e6bf1369717e87568af0fa8f2768ba5c51612184fa875d873165a4a529ac25ae8d)
(br 101
(k 7 9 0x1270a72d9170f2128bb4c4250ebb14e2131948d5e48d76425a70715245c878c94223c2b8deaf25a2ee468746829e32a90fa22d0e8d5f88745da6eb09f21d1717709918f72bc7baa4bb9689692d9cc5da6f9)
(br 93
(k 7 10 0x6ba462fcd33edf32f1d63e4eb7d857bae321ec5152e559c49388f8bbae5b111ae49c8775a4626d2ee9043a3438a6d2e2128ba3c872128ba5e322849728a5556584a3646264a92128d097849c44d9529391a877d897035e664f3890a8ba1da707)
(k 7 10 0x42c8d1f32f24e4ac11a7b96d1c96a4e22c7346d55d7112461ef19049cf6ab96be411a8f4183daa522eb88894a5c46bac2533f4b92729caf28aa1a5dd71912b245094b9af237490b3ec8b11a7d94eeb246265f6af13f6ba2e232909ece92529c94f28f6596a8a713aa5e0ec3))))
(br 102
(k 7 13 0x272fb233110e23ed4e1f651cd6724643dc3c9abee5f3f25a3ec53a5a7da8e7213e4b81d4e2ab186834784fa154f1912e45d1e53bee2210a3dc8741c644e5a25494e4d53f0f65bac5089729d2f568bb14eeb14f0f0bb43c9d97230594e2754b8bb266939769791829dd65d95e51a0c68a3aaaa5c3ad3e518478e2d14b9d430cd14250630d1742438b452e858c89392d3ad95f707)
(br 86
(br 154
(k 6 8 0x53c8d0f1de21d16ab12ed30aba6d2e425ae1f687cc50943aec43e2e1165dc8d0e0e6235170f53b2c1cc8746865a7c48ce68b698eb425debf)
(k 7 12 0x3ad2334c25cbb34dde6d08d2deaa25da6d10bb9f8bb998d19392787929525a67d869a7c65a2e5a04bc751b230bb45cb68a12e45afc43d16cb1debb1de4f9164e5114bb4eaa751d61a29727e4f9a2eb1a2bb1de8588746a2e4634455d0c21d168d878717d8a124c970935b92ed11ee4ba2c88a7da685))
(br 154
(k 6 8 0x111047a0e22c311e1de595f8716bb0460a46758731a61e49cf76183bc3d2309f69a1eeb6890f07387d5e12cb)
(k 7 10 0xef32c2fcd33ba445f8af34c8b90eeb48d9683093c450621d961970730460aac2fe3a993b85f982305a64f25ddf552ca0eb74a22bf08f25e2225e0ec34185ba229185f75afc759a687b2d3e0d34f8ab3bc743ed0e1f4fb3467655d95ae850fa15e5952f072dd860d61ae62525d6b712d7c8ef75c44a49d6e95f849e474524f551a284923a4893b45234b4938ef0f98d9422e68d16323ae5aaac459675))))))
(br 102
(br 136
(k 7 11 0xab1f6286eb55a2c9f10f9e8eb968fb0fb5393eeb9aae42944f8eb54d162e08b4794553bae0611e22d4e22e9f5cbae6b1926e4648d52875a344e49f75c6420e321970f46a967a3ec87c6487a349ba1e1af3343df61ae7d8f647c3e329713d50e1e17687156977d8a1a9c8f0ab1167ba5ce3398cbae6a4dceb08f4192e83853a5c9da0c1d51eab75c668ad1)
(k 6 10 0x3d9f6a725c68868917239aaac2329f176ef5095a28441c6423e870f6888b27c55e6ad191b2c4744b94b3d8b93e24f290e31d68868a7ab577bcc909de969213bc9bb463b07))
(br 142
(br 90
(k 7 11 0x69ce441e423cdde045b4e430715b90bce7a2dcd31a6852664de7e991967796e27da7391a63bc459374fb4c69c1ca2a669fd0d33557ca84608659d65dc5e0e12e608db173bde7190eb838eb40d0f6590f79835d2ef341ce24c5234de72d1)
(br 82
(k 7 12 0x27d0acb30465ab45084bbacbb8c850a5da624f1934ddf0704dd0a60c662e465def32323bda679c4448d5a16e65cdcd30af659d432e6e2dccb69c5d42f9212879e614e3ac9711e8b6189cbdd2765c6449c8d65c3e2ee91863ad0365847b0c4fb2e1e21ecb14246a9d164449ca4ecb1298cba4b716e659291072774a855e44488bccad1270eaeb8cba43a4b69badd2e15a972728b88357b2c4badda6d1)
(k 7 11 0xbb1324badca1a4ebf17e8789ec45a70317e698a1afcd336bbc083c8536975d996515116988baec75c0c2ae22749d4468ab889d2855fa2c40c4590b0f6585b8e6818e94452e75034bae22855f855c45a69f12e25e6e08d5baec5d9563aa5e461965dd5488cd61e25c1952f451364996e4f8ab2268fa6e754bc45a6d1)))
(k 6 9 0x799c52e1c5768b0f3508972ece29f20e3cd82950cb0a32dd4265ce662f9212464b715684cd53e4d55212b2927e759272569784cd62ee9))))))))
(br 82
(br 130
(br 104
(br 91
(br 129
(k 7 11 0xe532c395d28891fa6cac69cbc9f888cae8623ee5097aecacfa20c97a148fba5119e91f2232ba69ec16eee0e594a77434bd0a2452b35ce5748d727b2b889191af1f2232ba6a340ba7f5592e09155974cb2d8d39789b2accb14972cae9b1d)
(br 123
(k 6 7 0x45d2347c9794d9fc6448ece47ca6c8d3e13e6b32e2e123a69ec5b9fcf458c94a825bae96325e5b9e9414669b2b)
(k 7 12 0x2864dc748e88e96e569bc2411b4d918990da358be5ed5b2dba63ae522e8e93d476121ad371e6475d25b136559154ac5cc75013d88d0eb1d424d74d9fccc8e9631969f4fe2a27695a7d1d84820cd72b23e50d018eaae66af09188f9f6769f9ec9f87d72cbd1d07d9d87d65a7e2a8483e97241b951d27e66d3)))
(br 101
(k 6 10 0x22a9f116a712b43d4f0334c23436cf48f8f34ae334d2025b1e64660287a9d6a61bdc1753e809531069f2a6c66989f34e12465014adee334d31439aaa61eaf)
(br 97
(k 7 11 0x45a6474c2441ce9578fb22cf32461371d1372372ba52f3f20e47854ba5075783d9068093f1127ef31e64f54d959098eba52f33137799354ad372573d88c3c21e6b92e41a144b9067b8892947c22cba42c65e6f7)
(k 7 10 0x83a5c8f27c819a643c81ba4f33f8469098eba52eab26669847a5c46536d721e0f7230ba22e9b197ba9de625c87a06d71ca3cce599a1e50d1981a9dd2b50fe266ab4584fc24d74b86ba5da6266a712ed34289710a8b266d38386b94e4695229d0a8b0d79f90a9779ae47d883202cd8891d43d323950f0d29f11d848ab87b15d2af))))
(br 114
(br 97
(k 7 11 0x1e62444b9ae35e268fd25fa88a544bae4a18eb4ce2e8f8475294bcfc57ccc2de3aeb4884dd5e2ed4e5bcce22e913526c4ad4e4bdae4b9ec399354188bc55564ba3e220eb91ce457ccdd24ac99c5495c5c5c9063b9334e4b24dc8d6f01)
(br 93
(br 128
(k 6 9 0x35c6ba2ea31064ba2e5392f6bc4435e46e92824fcb59da5e99a2e10f3391c1c97a669581f4c64fcce2a4ce462362eb7)
(k 7 12 0x26cd3246fd40a229511d79a0e4f5617e93941e82b914e14e8d10a25a7f3dd460e23a9729de623e9735ca77e9234aca0c7c8b91d505064ad2f53cf43f6124c91d53d256ea11068e8a09f491cf494a7aa0bf49f8b79983ea6ca7a0c75021330fe5b9367a0fe5bcf4fa4cd097ec7c4b9ae5bc8c58d337e95b29d495bc75422564beda7d10695d3622e9))
(k 6 9 0x4054627c87d051d0979f94181cd5d24e453a85fa283035b9073f497a3ab70fb1ee0e41d1f5bd05a6b9)))
(br 129
(br 91
(br 142
(k 6 9 0x84922309414fd244b8c529d221dd425912234c917a93d234a1b2d426d0fd117a487d9ece67e1fac5998d397949264b932e8681)
(k 7 12 0x27ea1ca53312e8c89d88a132b1962edd22ee9b1f1965a8b65d8cb2eda72f0b8a526d509094883eaa41a6f5308bb509b682119a6cad331fb294bc8aa261974d8fd05024bd3313a4f6132b889ec419225346596ca90b2629426d5d8a745cb56ba344269a4262a4dd2b4ee32266634ee2e4645d9971fa092b4de229f))
(br 101
(k 6 9 0x2568ebdd172324642cbd4e9a0942b5069d3450cc7351064e9a7394de2e9f13e45c899a72f47d76870b21bc7a8a8cf65e95c3d76a7)
(k 7 11 0x45b5ca714ea17e845bf4a111a9ad05d225c538959ed16d788ae435dfa748d32ae22c514e1af395187d22a89a325463e8727a4593d46682d70f6a8a9dfa1ae62cac4b8439f57227d8a0f67d538a31edaf3d12e8b9ae1ae7b53c662217c3ec7c4f8f61be5e872821f4f6d72220fa7ecbe2627e7b8ca9dd2bb)))
(br 139
(br 97
(k 7 12 0xbb35c25cab9fe6a54c044bb143de322a572850978098a22e1e465d68f0854584653e54a15761378ca15d70708f4581647545a5e66424a72924f5064e52a8f20e47a7dd6e91165393e4aca70a9234a1a69114ea7dd67bb2c6581425d0d651a6c8d7629a52450974a4946e3237584de828d1fc971767ba0d52b7)
(br 79
(br 91
(k 7 11 0x12d4e40d365ce4a22ec6b0d6758d36586b5d9d41ae7274944759965d976e3232c2276727489734c83a695d18b2d4dc9d1074d8889734c831a641e54ba3a4314da548e9aec449693b39035b152e6989728cd341d34a21766994c7320c91a6e419ad033b0cb3ac7a850a5cd3a6aeee21a69d0d34ea6f711a74d8888305d9fd8a9734e8263)
(k 6 9 0x146b9314232a18391f0dec53ed46bb18a878a9275d6699190d68d14d318d6a10a13d4c70f1ea464c5a69bc27a7d2569a1f51943b4d76cb))
(br 70
(k 7 13 0x34ca32ec28d8a2e4a35dc442058ae9012b414465a875d91d2edd6445194ac40c75017b8bb23e1ecb03ecee222ed013a4aba084ccf79ea5b6b2924cd093de7a18b1196cec6b9094b6c218abb35c99c04315766b8fe22425d2404d71a64baec315766b8fe9a1728098b1126684ba430880984d74d29a4cd09748e557411d21ac61a6c7502b7)
(k 7 12 0x74869b5d46b911e748d751b144b94e5188583aec53b2c699725d99634cc52ec629a6cb14e5d9966317212ec574996ab1062ed2e698c6266e9233392664cd09749634cd439cdc4998977489fd254f50d519cdac42a3e849431ee591ef1f1d25cc244f4d55add031d))))
(br 84
(br 149
(k 6 10 0xc31f55ecb1963ad86404c51e64cb0c75a1ecb579dc3a5116284e9ec4ebf44466646511759419fba4f361a5c5058a50501202af65bdc7b83e96a895d88895e5cccc88bad86b7)
(k 7 12 0x5d9ec2e5167d96a9f18b5113951844e1e773dd967e91974d043ed8a25afb0ba1752ec35ca324cdd3111ee5d822691b2d5e771d2972867993265bdd87010c52e4b72ecf6173392eea6454a49d3231f7194f8b72ec4a8b78c91974b0c61932c548887c4c3cd8a74c8c5a98719a88bb20e5bae47ea0ec53a427d4630cbb748c54796326f392ed6f19a08af07d5baee033f))
(br 79
(br 149
(k 7 11 0x30cbb2e499a1ec512e628c331666315eef304790a4bbad86465762ed0f62ba425d720a6af628a735c4ea5d865dbf41dd5e2bca77587729e1ecb0a1314cb2c699a0d5e20dee424c3575d64fd7656d0127e20c53b1b0cb91414465a99874a236384b152eb7)
(k 7 12 0xfb4545d98b1918a1192ea844ce2b016185ca2d093ec50a5c87a9d76f304da858614ea15d8a323ebb5cbf45da3e1fabb91ba45049bb0c9ba47095788494f235d90146453a0323759a60ee53a049ba84a1c061ecb10f34cfb25c879f6a75d88f32c75c646591f013a5862668b28c7daec618a399a5d724249b9064bb0c9689799bed8b11))
(k 6 10 0x8b2221fa74d74f725d5ec506907b986ba8d57b2c2235d2868c9fb39578998e6af222eb53845c3dae27ef326675ba49f95efd4bb0c1d63e9ecfd748cb3f54e3f488cb5aebb)))))))
(br 102
(br 136
(br 104
(k 6 9 0x93893a0deec311e25665c9d06af196286a725c659d64ea3d86256cb57c3c759094b8ad25447c0495a0d5efb10e479394d53d3f93726e978487729d3a4593343c3ba6480a3c49d06439273bb2d5eab)
(br 129
(k 4 5 0x3144f58a29dd30f1564594f19)
(k 7 13 0x35d0f187192327dba40d7a0aae6625a8ca0d862bdf6c521e30e329f07d9970124e87ba55e2ac7dabc7d98697628eb15a9718a53c3d3e49c57cdc758af93c642be6675bec4f93d1d7353c88ccd55e84c3c5d8479e6c32ecaf418af558bb30d2e30dd72d4acac43cfb147194a847c3cfb11f1919643d1f01133559f6e9618fb25cab27d5a0fe5da3425576970fe11e814688f61aad8b17)))
(br 128
(k 7 11 0x11714393a168b9a277ab42d51e4f893c55a2454ad22b398b9154b45d95f2777b2c43d3349e2ee911612a54c3c7bc66560af65c65a225d3748c4bd771977832d1a77a32bb1d247996c38bd34749e63a5374662e32c51996af20e6589392ea179aec2bd42ad77893b0caf3cc75a4ecb2b5a31d)
(br 126
(k 7 12 0x74c0c4252a315532b18a13232e12ef578ad15281b15573728250895b0cbb177412b4a19e84b9ef2b3bd8a1769f186a974c8c5c46bd044888f35e83494a835e064fd055a4254914d95a929f40d420a195ca43c92240d434910995d058a424a919653c0dd30f05135d763bc489033bd42bb53877a861212e50d3494a54a9618c50afa1a5503176ef0cb61aa68319)
(br 132
(br 104
(k 7 11 0x34a5ca12ac5688b8ec1c0a234a0e3227c4baac8b9f625e463de32c3232af9a8459374bb0c22c838ca1e1dd56af8eba412e8d9aa3a43cfb61bcc579562bd6a2be4629b033dc4f841d5e6a8eabe3250ca1cf42beaea1cd61ecb)
(k 7 10 0x31414e4494ca332d3ee913e7d95625681aad96610f332ca0aaa994a91d2467d84fa2ec32ee833574a0418cef5788b232bb08b57976ef83917474568af4f977357489aa7c5d93761c5c5dbbde643c5794e4fcac4d51d7ba1e5dc5c2ee3262c0c8195e5dbbd96a1))
(br 138
(k 7 11 0x1326195e95055d84fb79932c52324649962887c0cef56a4422457a54c551854a249522ec565897196a198b1740c57bbd5b4128226e8b659e618b0712a13ebb12ec3a4bcc5d93e45b2e2e2b429c9f3c91945b2e061d626ead45b2c22d5a7989ba4f4165abc0de4bbce9232e8232e32bb77a842327db0c7dabe0e12345841916a1859f6af5690f2325aa2c5a9564dd064dc41c66c60a254a0e4e87abd96d1)
(k 7 11 0x14f0345c22cf76190350d3481945548819b481a55434115e16a61a2e9f1770350cd4939174f9ae2ac6f8788b186f72bc75cfe520ab419a461956751563dd8657ca68a15653bac9d14e1658681a2c65865a0d86f7106afa6858d2ba2a2c22d4f3f0ea25c6f4f8eb4ac95b2d066bbde6ad12327ba1e186a10c540aac479970f8b8879d6ab13745a8a29c9799a4e1fc8b25e7ec324e32cab87abda31d))))))
(br 142
(br 116
(br 104
(k 7 12 0x13955abc539566183b96eab57ccc245864e55e48d3732ca74693318618d1957ce5424dc578fe1fd4e2329b9dd833955bac27d2307755cdc08d3baae6e30cb791b967e1dc3b9d49d16f371866296f23998af26e27319579397292b48d3784b0dd6970859fd6e0e561982eb5384dc8395a1665a855e0b1b0cb78ccaceb4bc9c2752e2ad5e0eeab1360c53a9dce5235569760842e7293abd970f)
(br 114
(k 7 11 0x13914e97117269365093353b04458f73f92eb92ec7587f2268627e97215820fe7ece4a1a140f3439fa5d724cc3ea661cc975b88b53956c150cdc28299aad822ac2ad724fd3697618608b956e82971ae293091f56ea15dc8c3f9560ee505174baac3f43ea6d2e93a9d830f)
(k 7 12 0x61cfcf71ee7589f9d6c34b9763147b9d6c32ee6b191d67b828b0cbb9fc8d0f172608eb3dd022345397262a052e44c4bd0e7218b333ae6e3dc4bb142c6974e442cfdd64fc65ce5ee25e4ec308f5592e14f3f45b06321190fe3bd0d56c13146094e4fb2e1f17)))
(br 123
(br 114
(k 6 8 0x7995b5b8f344cc45043dcc5fa26d6ef506326ef34d94e5090f136b514e47aac55a2616c6353a85eac114224cab26d821314b936c17989b5196eb9)
(k 7 13 0xc51fa20d6f2b18a31656f302572d7aa3280a056e9c91979824e96a1e8cbd501a6a728165c5c156f56085c9eaab658b712b26d6e26d4e29d56c114e8bb2e32226c12dc5bae42d5ea3e89ea627d5bb2da70304e5a6b732d422dc5bb0c6992b96b2e6232e0225f2334d8af9))
(br 137
(br 129
(k 6 10 0x7f2ddea29c972de227eaac20c9706591ea7a3aae220ee4b9ae8b17255a9dfb1911926d82176a7978ab12f539aebb7e87728ea7a9d970f22e53d1127e1ee9f394b8bb6b96ed3)
(br 135
(k 5 8 0xa72b44d8fac132c544d34c8c109fa92d755ae5fa25c45a9de6e5)
(k 7 14 0xe546472a333912e6b9de8bcb4305ca41d39688344f35794e3cd56c10fd6bb0d161aeb52ad46182e534485c1c395826287ab9586fd18668bcd2e3e4e50e59cbd5773f139579764b52e4e56a05792f4168c4472bf557330d72229709731a658a5087516e633e8a1142b512eb9728a2a92a08c5a7a22970975c96a5dc1dde196af35cb722a888c12de729768872ce62ed3)))
(br 81
(k 7 12 0x2e4999ca779318b9334e45c9974316e659730311150d8a49d96ef1435cb96822e4445dec59baac1967d988ef22e93b2c9b996c17a9032169f05db5cfe4db94a0a62ef5c89bc5c65bbcf980ad47988b286b5197098190349c4b93ebb778c51ae4faec4793ecb11640b062f19055996b940865c5d3e18265bd4c57c85bbd435d0298ae5ca23298ad4c52e5ded3)
(br 151
(br 105
(k 6 8 0x8b2d465b44779ca3ada34d1ae395035aa663ac9368ca45b8c515e5ba85f216ea1728bb778af2dda299)
(k 7 12 0x196af2eceb3bcd1075b2dde728eb688a7196af2ede7230bb999862bcbb3acef346321de72865abda34d1332ed4e68bcc578af2dcc31f2bb3c8af22cba99918993445796eeb9ba843cd0a285322dc9b1ca79a9d82405192329895180853a2da3231a2345d7372ead47984d863659315da9e0614eb930dca1868b3ac46b2da30f))
(br 53
(k 7 10 0x3ce5675adc57b2c2ee0e3446898c5da656e2ede665c8c2be4e5d842596ef45cd175a07191e615a88b14b1a7e99b452e31468adccb579111f2778a172adcf35d8cb81aac35d3788a0e1722ad42e50999538bce542f93456e1a2b7212939f268abd96d3)
(k 6 11 0x171508a1949ec62bac81a6cab2b430d16394ef22c7c9ca9b6992748d76314e545dd7070f9618819de7d5d8ef40d731118a49d1922f0f61887c5cef39576f3)))))))
(br 126
(br 105
(br 114
(k 5 7 0xa18fcf488cbc4b9ae2247d43c4c5092f569113eadc98a3e969134cd099a8b747cd74c652b9)
(k 7 12 0xad12abb10f28315172a0c651f9e85ca1cb79788735c10e5bcbd331104b9aec1131439aebb2dcfb4189c0c1423e91947b0488b14ea12ac1196c54893e183291378a897316274127a89c455a07b89a5c89c1d76ef27a25a89b5c35d3284a846ba627d5b86ba558221c898879e9ae9527a89a85764a49f1338ab5c4f6469784ba648789aed8af9))
(br 135
(br 114
(k 6 9 0x4c498cd529089a84b905fa0ba55626a949ec50cbc979ee74d054ec122616d4e5254114f317a80f72b2ae833d08f35e8235e53494a9354a43ccc572c3)
(br 129
(k 6 10 0x1ecc512a116e9558594c68b25e9b13589929749ec4a5d2ab53b04978874c8989ed2f3e8a735c3ea1d161d289b5c6b9d298a9e3ea1c97a9d82bb074d05823a53e1d3292ad4ecb)
(k 7 10 0x12eab304578ab53b2c9e87f1cd4e6b92ec30fabb097619762ec9755ae45d9963dd113a8cb2ee9a2e4979ee4a8a6a127acb0879889550aee6a9f09b1ee3dd32ab628af11a8b6588b2bc45b5d7625ca0a629abdc418f742b5d86a9)))
(br 140
(k 7 11 0x1411ae1ec9b35d2e2bc8b3dd0635d56c325e106c37486bb0c9c952af0c129ac374a5e7e2bc61ba64e156419aee949d7629c62983417bcac55889aae8e958af798a36583e8df4114625d2b0912aa75dbbc35d824ad760e91d2cba38cb2de566bb044589735d2737aee822e4899133a5226bb049392a4ed478992774aed4f03)
(br 145
(k 7 10 0x3e4f30957bcac5097257956e50f74b9de256977c856a574112b09578ef3cc7bcad56c51563a506254a17c9714f874a5e56226f512ee91ea25dd2950f70a2e94bae5cac31134f55ecb08754a563a42867a504a174c1d13728a131489cc44896747d2a6285b50cf5f2bb)
(br 150
(k 7 12 0xaf3dd13089abd87390cb848f961c9c4a87ccf52f8fa26bb2264f4f70c554977139989eabc2bd2b27176d71af130e589bdd860c5779f27bc9cbb84aac88a3e3bcf909495695284bb7cc7c2edf3119e862973117b8bb4cc1ef2b3bd8a3bd77410f3548b972b0e2697)
(k 7 11 0xcb2565677cf440dd30b0f79886595a4cd8b3d95c446b931b390324ecb9ec543060640d261965da5435d865dba4c554c4c85916226970b735a17270735bc0c22daf15609031033e53284adcaf629151df271f2f70c12de8253c0d9622a88a2c898e57b8a7226e574b043de1253b2c7c9133dc6fa0894c2c77d04519eef94c8973bcf984b155737))))))
(br 122
(br 124
(k 7 10 0x2ee5a4e5f669b042731569b2c65a4e0ef96b063e2347dab44dd962aca1ced832d8a865d04fb1832d8ba8c45d6e455973d09babcbb34d036585693aab1973748c3eb4e731304de72456822be5ac1509154b4cb5a9f649d291965b9832d27272c4c629966096e0fac16bc55a72f)
(br 148
(k 7 11 0x3dc65a5628d2f25f191470b9faa42dc99a7ee93dd865d8ad4bcb769b945065a4fcbb34e2a32e4e44e66ef07f5d8f7658b7053a444aa85e6bb24e7bb2d1a156b71cabb1eecba0899a5af332c99ba4f761c5c1d2ab28d8a5b99616e74aeccba08f73a445d1acb8c874aec5d9061668240b2d6a1965bd045bad5a703)
(br 154
(k 7 10 0x2b47d9324bd5a43ca32bde63dcaf74b14286262272d4654643d3d21f13799d2bb0792861e465132630f798f774b0c939177ba0649e4640c578ea30d0680bde32465a627c899197ba0429e5e2a5ef312262a5ef0187b2c5763225e74a848bc6469d74da2267baacd34e8ab48cd3266a0c3c55a831756917176879a69526e4ba2f134be5ac1)
(br 160
(br 114
(k 6 9 0xbb34c749273bd823a493d353d5bc5c26d830f0b761977010bb4bd5a45c979ef1f5b82ed4226e1e9510e87cbd832d0fb285821723eadc1fdf62b556c1518a12acd39e8c130cb734e5f15)
(br 119
(k 6 9 0x233270c18f8cb30633030c1176cb8b8972ee272d15a2bcbb5b90328cbb10e8b24693abc43b4d962ac44e5abb15669913a48ab34d134bcb24aab58315)
(k 7 11 0x3dc2ee1ee915a32cc18c8c124e7bb2e5a9512d49c808974fbdd6e43cbb1ae5da8c5dc4c55bdd822ec2ee7b2708d4ac3c989615364e5865af765862c3d2713e958cb938cb87c65d3171762acd32866b9a65bcdca760855c5c3b94e9e8bb305d30f658899ee74adc899ee205d2cb0b2408b51bca73686b92e1b5575d32b06322ec4bda6b714e4585bcbda6cb0d34a8a72dc6128cfa42cd356b062b03)))
(br 140
(k 6 10 0x509a6c116a77a0649c2dccb0debb4fcb62ea325628cd377cbc2ecc195a2e18317938b51768b0dac181ba45a986182a72d656040cad6acb14ec1818c125a54c8d95b2e2ef7)
(k 7 11 0x48c32e7b0f09bc0cef8f874c0d273de2e3a4f71d2304c332def1708b0eec174c0c26d8261b961f31069b04cb15e69cbca3858cb1f665cbcf7878a9a8c95996f78bcb425ac116e69a85ca25ed3818a325a658a362a442565ac1a485b997230f35d98295077cce5aa31ca77cbe0315))))))
(br 138
(br 158
(br 136
(k 7 11 0x2ecef0ef31577171038b8bb3ae3e22f0135e663bc99c5e5a0c57cccd039baac45dd645d7625cbb2a63cc9aa8d3eaf62bec458cb5788d1e53e14e3e9aebb31453b2e0611ec332c65a352d176659e62e1568b2bda30f032d3f171970308ba7d96ef568f945c4b9af033bc43b2c5193543a2e9f62821d97033bc32e8232ea7175c92f21c8793e6bd05a2d3)
(br 124
(k 6 10 0xa31a21432f5dab4404d19188745c75cdc5d91775c8d42504a1c8d560858bce46bb45a6b7101758a198a5bbacbb0ad9ba6aaf508a0c0d561174fa844fb45a6cb)
(br 160
(br 101
(k 7 11 0xef23248dde8b08736b4c878a334d3e45c875d92457a4e819de29caf878ef22e0216e43c5c69c0cef5d87597681a849ba2f0f0d15b90e8bb4d3e5d1221deaf80843b4d762be1e9910e28669a2c69a7e2e1428729d432dcd3818ab22e57b4dde142af34da2ad)
(k 7 10 0x2d472b4c619033bd7699045d0dae21d5669855bbc579a6d1628d340cef5dab415a4cb4d7634e2e0c556b4c2674d3d95a2d532bb77c1c2061235cad69879424d3818ab3ac26d6a4192e55aedde2b456972ab091c9d76a1161265421ac792655a53c994bcfad37284b87f40d56e50d61ca5d55abc5acd7358439ec6b97b4da2b7))
(br 166
(k 7 13 0x46a3261a549196ab93144a88d4658a910c32ede643cd36584aaec4d576659868b424839965b93ed38b8bb2dc465168489f69b2e063cc1d66b69adc4aaedcaa10d33155a26cab097728ab57c8c20c9f8495f191ae21cf65596b35b4d6e40d2726e91a2c3ea468cabc5683e9853ed365b4435d0a569195184b956d15b9193ec798e55bc8d7615f2343d9626472a2e6b13e8b9ca43d19459758701)
(k 6 8 0x12331462976405332f09f28caf6289f1024fc5c7dc05760fb6ba7c4fdf71761bcc87853c0c57a1e69a7d4234c69ab4a1c3da22aeb1c3e02cb)))))
(br 137
(br 86
(k 6 8 0x3bc60c0c8b17677cb45dc8c6089ab05ca26da30f182305ca11655b05f234c69a2c9caada243c5bc0cd365cdc57946688c145845b45a70b)
(k 7 10 0x21ecb1def321e778abb060632cc134df22d45b932d321ecb1291a3416b9cac11def3ae9f4439012ec5db4d6e83880be50365887cd5e624421cfabb35c1f5764d5e6ef3947287d6ba02f960a3442e0e42d6e35cf332e6a30c5ca6ac1729073ccb71e65048b5db05df2d))
(br 151
(br 105
(k 7 11 0xb5304b713e6096ead0ad458fa36ae44cb1440d3ba0877a66231f088a82ad77821d734172c1ca0a6a77c64548b71765ca1e06778b710ebb72cc443847addae515553e49b89f438e55b9af5d3e8872bcb710e5ba7ce5172d7a682de173107f22e83070fe4d87f4989f45cdd5ad1)
(br 90
(k 5 10 0x1ae21f312e5019faa4182a713e5dade63031965dbbc4ec9980be42d98257916d1)
(k 7 12 0x40456cc432ca798c0c5c9014c586e5029d0e9f3ce6a2edde16eef1de8708b31582f91355d9ae79c644d54143872aec5bbad3f12aafa6c06464646b8f3538bb43cc44a90f0187a34459d629d763050f818d718230d161224fc653757d343acaf1968b9bab5a226eb7404609765bd05ca29c2b58a68abcc3206504d157b2c53aee6a30415ec11d64595ead438b74cc8c5b9d630499116ad16eeb57cddf2a1)))
(br 81
(br 179
(k 7 11 0x21cfabb31427c6f5d9828d0ad60932254c52345c92a62cb443916ada08f9234404c5468a69bc8756d049dcb62eab0fa2a4ef3063227cd75c820e6a8d4dc35e6a305f32d80ad43f9275d87ca54d7608a90af9aa5a9fa7d8afb22e7c88b9f339418b73153e07d4396eb9729371319c982314b988cedae22e83bbce511765a7d5ad3)
(k 7 11 0x4048d22e6bab460888a7d8a18b1723e293538ba66ef5d8c522cf93bc5058b1755cb4a0903a1860c0e760fb419fc648384fccc2a572628f960cfdae4fc46b045252a4fb162efb2765b87d5c8d711788a7d8a60885cc477b055ad3))
(k 7 13 0xd335c6b9a6ad15e34e0e1f6af79b14464d33ee0e07b93a9c46a1de6bb02352750abe6e0ef49d5e5da865a2ec779a2af918a78789f2b44f884abd0ea110749d5e56b45a6cb25a0731fc9fa1e8b539535055e5dd348788b32d5e0fa7f5dcb54223293a9c939a27cabdf632c8390ebb1965d9167dabd1a35c8f1ae5da1da6c1)))))
(br 114
(br 136
(k 7 11 0x15abb03dbde024ab0c468d11eead60880bdc4cd1ae961893d9cf7206153332672b61976e9a08ad1168b9aebb0f78088f4ab0e5aab262235a23de020f63ebdc257554a9eed10992627b7bc05870f0873e96e44c99932b7569a2d3)
(br 124
(k 6 10 0xa108bcf542b725a255012865e2856e127809433d22e439012ecb60e2272345d2d10791a5a7dc0449e0e97a26a156aec80b0c2ecfb42e5a44c97cb5425255524689cd497cb55a2473512f85cb602c1)
(br 128
(k 7 11 0x45dd251ae41ee93cf62eb70f75b83ee7b2724f1774b0c7482e95a4f5d24c90f0791a2ebb1865d9172ed462ed5a1278b91ac306393a26bb748a122e25cbb2be464be1ead25e12f3989cb583350af609095b8b73dc25e12e9618b726684c1d7630c7badc5b946bb27f37046982c32ddee2dd77233ee2e14e428f74bb061f4d)
(k 7 10 0xf32b47d9a6a308fa4f412d47d927a0aee0e1a2c379850d045364e27c50973418ba52d35bcf449d5e49d4e48d6e5341cc75a5e2e93d0427b4112e5785114f433fd364efb04192a97a6c8d8616f411417dc9ca6c8d76e9))))
(br 98
(br 124
(k 7 10 0xcb1135d9136bb044f9063ed1b11099345099b8f79192f7dab47d8a1c8d6e1f70935c93a12bb83881a7cbb6587ba06d708350aed322069393784a8457b455a2ec21d77333dc28e667ba07371762ec4ea5c51abe66fb12f45e0627cbb99b4e233d)
(br 136
(br 150
(k 7 11 0xc3146fb05da8df69f22615e55c9cbb25d2b2b1ee2ad2a2ac55a5cbb1762ad2e950ab3ed4665aa68228cb71ee69b2c3f92e4f50ebba98953dd863dc28d96d30f75b946970fb51aed3f17127519175d91328c5191789aed2e16451c5c51c25a6ef)
(k 7 12 0x55445cc37bc6481889b4cfb9992f3de1e43c7da8c3ed5ee910f6190f8bbde9a8d0f74f8f76884f8f768b4c4fbee8a43c8bb4cfb36ab497a263ccd343d197ba745d9637d8b1bbcd1698d109f69c5dee4ac8ba574104fb5da21768727e2ed309795bee6627c699f611a7755b440ad23d1a97559965dc5c152ab2edd223d2a1dd972b8782355665c3c27e2ed3466073d))
(k 7 10 0x21e156ada0ccb7bc5d0326e40cab1549d3dc93abd06d128a30cd17ba07350f332c8bb052a176c10a1a0eada08ab4a582a3778950cb2ed3f1715a49d07698ad32d56ef0bb2462e81832da6917787da1ef368ca67a27ca121e56b044f9424ad0f6089f3bcd156d0c2bd8213ea13467a30546345eef30fb25d3e608af11a9768ba66b09)))
(k 5 8 0xbb8b8bb77a8c79996f72265b9461eecb958a37785da8c779eecb3066b01051c2e02f9)))))))))
(br 97
(br 130
(br 117
(br 84
(br 66
(k 6 7 0x43549464e92728c8a72de52a109da484fc1cb78c8b71070786c84a1a3221e9d3de7a50d2b1564197f33869d311)
(br 154
(k 6 8 0x404c52868685fbdc5ca5ca73dc4480a22e925e4064658d67959213166e21e95afc95abc9f31a52cb)
(k 7 11 0x4cd2b15e4fc1c3dc9d394e62d8b9224c6b7057d150f9593ecb0f6266e539823656af4fc8bb94c6e912b0f70d88a0e2570127d96234226670d5b9012445b94e3bb953916a4a8fb454fc1dd5e5067e8d7490ca1872a5e564fc9712e71838550ba46a2c91a2e88b9453cfdd226e9592b41afc95a9c4acc69f658891f43eb944ba02728634fe569d12b9990d4068a40642464b9282e99fa356e59)))
(br 114
(k 6 8 0x16b0113386c444051a2649f2468ba129738842c5d72e9242888631660212b478e2e94056a27c9727572b7)
(br 79
(k 7 10 0xcb0cb3a67a32d07908cb86a346692e538b0a228d13a5a9c491a228586d0c43501334b98884eae5961fc4ba3491a2eb574cd41174354238ad5d20859fc860e214b93349d65c64484e65c811f01434e6bf1125ca5d3a3a456e56a128a9cabb0114238c356ab7)
(k 7 9 0x142cd14248b1425c9938883508a196f2b48e02b513a19b1921a4555e8d5089712e9d5c81d6328f20e2bd9650a030d5aa2c7b8a12bca76582be329712e53c345088f48c5dd229c971434bae6221392ee533f18b3308d4b94f1709d234c5578bb53c860e95))))
(br 93
(br 131
(k 7 10 0x14efb25a830b79684f94ea931667170a4a84144999e94510a4ca451b5112f1199c349f8fd31411e854188698d2e8d99b449785c91b579195b16e830d12e4954698a97998b70d1314a72551a31572971524d89729c9f428831aca926cc54cbee7f21)
(br 91
(k 7 10 0x62899ab66350a5c5258a101469ac234f5484a27350c8c53511469334fd4e27a85101358e64fcf68d509234cc99a5b172c72b27274cfd06a914997a669589727ea6a44534c21767aa113d8a8551e6669fa658a48c95a472142427e464b91153513332422568329e9b3f46b448a92e20e4612e4d932e94056a29c46a0d52e5)
(br 75
(k 6 9 0x23468b343d91ab90f64cb142028fc844d91f46b46664f4fb44e7ef3096cad2a27eb5869336891f27e7f27e9b72ba450896a56567284fccca6cacabc8da2fd)
(k 7 12 0x45557334fc749fb2318a19d122a6adb148947c5c3f47dc865e3f6462a72f4aca89fb2387866a649526c2d8729a2637990d88a34889e674aa495bf66626aa1344a911d72ba67ea709b90a463461e3148798a99888d11324fd36e5748e52568ab45fad7))))
(br 123
(br 101
(k 5 7 0x2a687cbd1f054a5f5b90880d0d5b8b93747da289)
(br 173
(k 6 10 0x121444202f32de43330852a5132f0e509ed15b9fb2326e999fa27f2179aac21b39394d71ae86a662248dfa8b10d728b790a5e22c68adc72bf6467b)
(k 7 10 0x9f9114aaa499a7ea712eb70b92a486ccc7291a4bd0e227e89f93f50c2357254cdd2f6b79a2c153379f84f96e8921a1f50a3cd533f1fa23ed17996e97998b521f3f1722e5fa429199fa5e862a4549ca465a2fd1ca405a2b791a6c314a7c35121cb237e9371124bccc9ecfde6ab)))
(br 135
(br 101
(k 6 10 0x27c4dd2b0b92866b234f880a932322b37548a12a5a26712350d1648c8b4f91547c5c43517a18a9959438a8469fa9d254d116e46a7)
(k 7 10 0x6ba2c6b94f2b1ae53a6c2ae7a26cab9b94d13e688d1729638bc56860a96691ad13142a6021527b5c81c5569762d3657110ab4fa6e4554e4fc22ed73713f549ca68d0d2ef317229c9e81ed2aa1a4a5d521ae4bae5ca35c9709544e82a4c544b94f23688b927e3da8491b441425c9ed2a68b5c628d70ce45c45722923aa543ab5d425249ea927168a5e56fd))
(br 87
(br 159
(k 6 10 0x3cc79a5c27cf34b84a96a669c4de41c1c36879a24ee314f30c5344eee90d138a3d2eab18a9c99a3cd529b94e20d6e29c68a3ca191ee93ccb74bcac749e62352918a9f18ad118a6f3ce0efb)
(k 7 9 0x27280cacb7096ba48fade569709f22cb70c53453ecb9bc543466e0df2f2433765831643377dc1c9b92e8aa46247218389726f1548d56454236032320e13e8b91c840514fa849966b45975726e3cd2e244831bcf3838b7099a68f345a5e5618a68a6f151391e6a93ba243cc46ba5123cce94a8713a58a47a5d5733))
(br 153
(br 75
(br 85
(k 7 11 0x12b0f623f2b46ae446b449a91f010b24f9230d0ce424714fb142e53e50c9b20288a352a132cd13f8e94388a3e8d68868c443bc7d52f316a46901868c54b479a028d4352a07b1dd2a629748d12275548c51228ea35a2e918a2232b4a8e93155248c38a7da2fd)
(k 7 11 0xb52223ce42950769faa486907ad83bbd955474f39fb442a532254b52a5d219dfa172202e95a94e950fd53b449693a9faa4f72b1fa26a9d3f41c53e8d5c8809e621b51406867110174a356a256fd14595ba4235d33504ac84eef354a2c5c8f34a874a02b52de1a274692027e92179851749d5520f34a9a47511d404f35ca35a29b))
(k 5 8 0x45d3721a234a120d521c5730720e1d31722afd55a3c808b94062228444a46a9749fabf))
(br 69
(k 7 10 0x11aa119ad112d3b91ae9095142cd68bf40d790c6426e4227c4bb5ce30d83850cf5e6284850e29774ad450c7d2352e235ae1e68d0e29f35e0e25c7d12e8d7484b93a9f095a3a91a352ed17eae4524ab4dcce8385093d3e8adc861b391a217542fd27295ba474bcd2ea9)
(br 45
(k 6 9 0x1226ba5455b44a91561ed435a89b50d72287172863dc8d52e5123689cafd2b6b70a91f6b68ea26f3)
(br 177
(k 6 9 0x2d4a90ce2fadc4852a16f216892d1e72154a567b135464c550907908e908d4a9a3075c8839ed52fb0b911ae5254c52a44750946b45d2ab)
(k 7 11 0x20efb18a5caac2dc5252948bf4e95cb949592b538839e67ea35723a4fd55b440fd4d9f69d9c826e46e9729e63f4e93ce56a906bad41c56a5ca5435ce95cb943f54ed11e63cce995aa4f60fd3a63ad111374b943a56ad74d86bcac95a6e2a48ea56d138ba454bcd5643))))))))))
(br 124
(br 95
(k 7 10 0x86a02b531462b9472bdc435015a9ca25672a5c958c69d2658aeb1ca11f2d3953a2832713755bdd8b111527a85b952eb152f75ab2c8f91fab84ac7c62c8dee21a9d0eaa112b2ad3a4ad4254b145588f1ec7395a564efd)
(br 90
(k 6 10 0x21a93abc75b2c2ee5b071367a89526e0230462c760e314314ba834dc2ec056e2549965c843d50d4b96e839214549a90d8596f39578f541d7641cb799c4c72a0260880cb596f7)
(br 125
(k 5 9 0xf72786a9caf44409993c355f0713a62893a5493b160f3d08baed8a3d5822bc4f8954baee0f21)
(br 85
(k 6 9 0x405ca9d12a4c93a25caf0cef79bb14908f57293ac105092b37629eecb14148d3a49d2362888cad274b49ec8d2a4ccabc8e2644d2d13d5091d62c8deefd)
(k 7 10 0x2747bb142ed8b072427293a4ab0418a7518a99899ee4f4754abf43dd5209b7ebdcf54e8839073daa4c14acb42bd966085dc1e46305234e890a264eabcbb226176b790b05ea4dc26d2e5793d5dc1c7b84193e8ea9b3757b2d8a0eaf705d20ebb318af23ebb3dcea950bb899ee9482ed2f133dcea3dc5793e954cc8dfaa1)))))
(br 136
(br 114
(k 7 11 0x4ad5e44d76c509b7b9d2a9242405ee254759314ad2e8d74825e26892a495113448e912f134692ac59686098b2112ee9152306027488510b310ce9762bde6eab0ab608a1bae5612ea912a7baad8a156f7988a6a543ae8698bde030f12e4487118cab2ddd61d6434f70112d3e9414b4ba0e675a0c44ccd1b3114d9b8a6dae5ae95482dd2f2b1ec19d0a1edee57aad8abf)
(br 98
(br 75
(br 139
(k 5 7 0x336c64b4f74f88523e1eab21e7da323349508f4a99a89a065abb)
(k 7 12 0x1ec6ba641d28d205561eeab2ed329f09d558cd3dd3243d092ed1a1d2669ef4d266a6d116e3d8ba2044a9ed562a4770bb2e8fa9f4c89d266aa21e7daec7d9324cd3755a7d1a13e18c9f5dc1e5b210ab939f6123291ae4faae5b0d2425365a1573d04c9dc8f19c7b55d042569a1ed572d9986697e5126458d9aab93854afc47a5420ca910295a6b361f2b))
(k 7 11 0x57c9c49d17adbdc7ba6227caf8ac3c9389f2bdee27cbb1218aabe1e8d13e22e83a7d7610d46c1d5efb10f3dc7ba7d5257afc2a527579215d88ca2735435ee1522fd2193abcbb26a8ba1af70d75d921435ee7ba684793ebb0854f95b4cd52f7989274dcd726e9f0ce57c843f8ada7c8f5dc5e2aab))
(br 102
(br 74
(k 7 12 0xaf0539e62a75c3c3acbb538f357bec29dd6bf0f33888cd345ddccc6858f325a7b54a5c7d935a09358c92d4648ca5e9a11f178a92d465d6ab12e5784b52f4d45423e5aeb55a048a8bb3adf64f61e22e3eca1c3da315a0a6420d7e4b88f1dc4788f5da5d561769741d5e4652b40487a327daed4e32c47aac4bbcc2be6e87a653e8d)
(k 6 9 0x22a8f5594f17202215d29f1561d6ab4e9330d11f8aa6e3ac29e8715878af7d88793528a9ac65d6a72ad3ad115e434d14b9d63a5191a29702aa0dd210f53a342aa0da2eb9a87db462aa9))
(k 7 13 0x15649ceb09f4b89127d5654d06f78c87ba2485a5c4ad278c88522d27aabad7e17e90badf61825f9572d20e25c83982af2acbb9388925cc17b854a5cbf1528324eab75c64305760c64ccad1775bed2b0d06ba630f5c854c640ab46cd48587ae45597e2325cd352e60a56563dc9513a4aaac304974a8957bc64276624bafe1a2569512b49d062555610af72552f1925e7b9154ac3da2fd))))
(br 142
(br 76
(br 135
(k 7 11 0x4f4c53d42fd3a6698a4bd422acbb3ac5fb2d6b0d0b5508988f3509af217a865ad45d12ebf86a2c4dc32e7acd3f5423f4cb629354bcbf3dc4d99679c85ea17e66b2e1a9f12f86879505217a8ab62b94629ca31455b94ba39489bf4f227aaac559ad1)
(br 95
(k 5 9 0x11513513566ba4fd45ccc48c85a5e1b2719626acd315d27ebdc404e94f94324ecb3a61aeb)
(br 145
(k 7 12 0xab1eaaf28450ad4538cd3a52e2bd425a883a5d1612f9fb14b53bc3444d2f869414844da5e5b9faf77a87ba5eb7628972ddd2e5046906bb5b89ab354e1fb130c57eb34234b772ba52e12e45b355ed125e3a5215b814ebb2cf3990adc5dcbc4b976e99f890adcad94e2d6032f998cb4bccd3a5d6080a6d6b2f13675adc98bf5ee9f)
(k 7 11 0x334f50eb25dd2c51424e99a8b0e9668bb243333ddea1094fdd2bb3dd8a9f0759fa754559a1764bba58ad113d6898a25dd2e518a7a8f78087bc04f509750c85162427bb1475a847bc053e315cab50979f921579ee6289aa2aaf6683a521999eef51d268b344b9d625cf74f84bba5a2c518a0c59fa5c4252e42badd2e5559333ac6ba428b121998c5116a19f9ee9f0eb62b956b37))))
(br 64
(br 90
(k 7 12 0x12e75afd2f24289ce44f50d9092721aeb5f95b3adef4d27e45976464bb19aeb8b8cd86c1c43cf73ae2e15f2743cf71eeeb86b2c23c45a744f51eab0f75c94247a5e2e11e3e8e2509728b0f75c98aab202bb4f850d2eb9315caf3072c4d213ddea32c87c4c65bde1a2aa556267ba5d72c1)
(br 80
(k 7 10 0x1151ee853442bd9612e755b9137ea7445de6246857b8853f4f3459394555e4fcf73f48995b90bcc7ba6614e7d9fba52ef524e7e93748c799d2891d2799166a24ef31a2fd8a90f1d2bf0f6919d6ab42b3497875cbc75afd21a68eb65a0e455e61496689789b45fac5)
(br 78
(k 6 11 0xd125d073cc46b2c26ceb32e1e13665c3d27196f73ae32a71e63149b4badc4b9d613586bad96bf1ee538f77e88bc3c5fc9cf7658e5182f5315e6ab)
(br 98
(k 7 11 0x4fcf74badc25d6ebb0f74697e42d2e3cc839fa74a5d769f12241c75ba4f34694d41c89bf48cba52eaf1ee2243362f15798bb11eeb1214693ef71ca0ce47d04d19994944cb996896a6f6b90a5dd227dfaab)
(k 7 10 0x89b445b90a3dcfd22690bcc909ee9fba52ef51e65f8f33a5562dcf32469689b1f682e94bb947a85b90af521a4b6267b84dcb5d2e54b8e52bd1a1eef50f77a88d8688f21444a35d2e555b0417e47ba447b4556cd)))))
(br 70
(br 104
(k 6 11 0x226fd1d64cc62cfd2ee91ca6687580ee679fb152eab74cdc7e84bba44bbf67e334e975853bac74a5e4f1914e314e5a6866bf429dd62cb3f4bba557230cd395e6395820ab6bc4dfb0f)
(br 114
(k 6 11 0xa8a8298c3de67ebd44c4e2485e6b529a9782ae62f779b144b8973ad5e25ca6a622bc97a098556e9136558ab1370f86844aadd2c1)
(br 79
(k 7 13 0x3ad073f4e90bb3ae0e3add3170e25092e8c8f725e6e4c52187bcc1d6a186b3dceb2ee9b175b831643151d6cd6587b8a13159a90d347a8f74869a5d7983de6aa17e82bd42f51ee2ad5ec574d046691657976435d63344282bd8b218a99b0f3ad964fd0f4bcf7202cd0cd5096b21798cd7e8cd1ee57972f5090aacaf9f9217bb15d251)
(k 6 9 0x2bc3ad0a3995ea12d4c11e6608712e53a3a4f3558bf5085095ecb17250bcc5ab045099ae99087bb2ce93061a8b))))
(br 114
(k 6 10 0xbb05fa1a5d56e915e5fa442868955b04689565f875afd6e9d17e3a556b907b98471989e62e582b5)
(k 7 14 0x48b144d92eb517e749ee4b8b757a84609724e90109b5cc8465c356a8b13a2fd722e5015a85da5ceb508a12d53916a9cbdc7b9d6bf1d666b2c17262cfd6a122c566c1c2fd223dd42fd1225c8f550ba6e218b213345f99acb19a90bcc2ed8ae9142fd288a12d47abcc3ad96bf0c579bdccd3f42ed2e5c942e9a0a7c1765793f4bc4dfa0895ba5cab7484bbf4cb2acb94e8892bc6587ea325564e8f48aad9ad1)))))
(br 148
(br 70
(br 114
(k 6 10 0x10d1d6fb0eb4aad4909ee1eaa921aeb5fadc2d5ea44d8a68bcc10f98c357e4abf444cf7868f72ada221aaf4ab044c89b4b84d9a24a98a975594e3055e133270f70a33f7a87d27ef590a5d6ae9)
(br 134
(k 7 12 0x74a5c2dd2eaf1d2eb0af3b8eb2bd6e3f4e94b87b9d6bf1d683abc74a5e8e751523f9163a5d67b8b73ac4ac1d5e831ee215155f875adcaf62a4445874a5e667bb5c6096e0a991adcd6898fd0991c55e4bc1c5792ec14aaec29d2a7b89560822d7e991aec197854982f7255fb0f)
(k 7 11 0x1c490982b90255e69790ba4839a24845bb45d2c50af508a1839a214ed10975594e57c85d2cd1e61e6cd9f883982b9284c59085bb14bf1423cd8acd8bc5448d159081724aad5e6973dc255e6bb8b85dadc7bb2c8999a3ee42f354bd49189787887a842859a7bcfc4fe323349587cad52fd)))
(br 76
(k 7 11 0x17ea98ab1445d355098a22ea1152c515650b462a2843baacbf0eeb574b347b8f70f78bd34da45ca93e850c5c62c859af524635e1e48c62c3c43e56bf54bf4938632ddd61168312e4fdd72b14e838e95baec9fb5e462fc213073057606583aed5e957d8629fabf14268b34908539eceb50847a85829587c347b9d21f4a721aa9878579533d12b0d7d90d1ea6292a74bf5560e9a6a5460c356ae5)
(br 58
(br 102
(k 6 8 0x25ccb21a749a217efd1d245596630ee4bb152aab0cb869d2b5048a5cbf18a677e9e62bc48afd96a9)
(k 7 10 0x2e48ba427d1728c9d32d083cb52a4b5d2c50955c81c4e94ba55421ef4d2269096e65cb552f51724a96a3ccc13e8c5172b7304e996b945f92a2dc5fb2d521762de428997ec511e5792e9550825ce25bc84f729a28596bf13638942e95ac347298225cc12ad2a12e7711e5d95e4b8bb25e569550895095558f52552e3d542f70cb1ed2a1ed222672b4b9194341c4cf3145afd52fd))
(br 102
(k 6 9 0x688bb2bceb1e6974aaac5858a7a89710687b2e1ab5033bf4f3628f565aa432d526290f7e8973acee11e65abc75a16970fd4baee4ea1)
(br 90
(k 6 10 0x22e1e65b9827d90c5430572e50f74fe7a394f3968f7a6bd45b8e2418b750996898cb7b94d24675b2d7e18275b2c6b8975dc1d2b0d)
(k 7 11 0xfb4645d8912edf6af176177074ba8412ea124635e1e4650f4bcad2afd1ee578f32149524c799faa74b8973dc3cd2e955c841bdc4ad2eb732c4b9f6f31e68554bd43444892d3e9f655ba5823d5522ecf727a7ba5cc115696ba47592d4badc87bf572e51214b95e45d6e79879abc977a9ca25cbb2ac3ad2a4babdd20e2af2dc75a4e87b2e1a23287cac5d95e2852b0d12e9193d87b95fac5))))))
(br 154
(br 76
(br 90
(k 7 11 0x17e4b9764f84b9776d728bb1573cd2f3f2bd9ae918a12ea132e7a9889f106484e2e522e508fb08babcde42cd74c2490a12335091369f5090f27e623cc4de5e9f62c546088948ceb7484aa3498a133d8ac044a84e55187a54cd15187afcf76587bcc449d7e7bc065e2669fa4e2850184c8dd30d)
(br 95
(k 6 9 0x45a7e1ef54544055f0d0a12761a3ddea143093d50d66b2c4595e35dee628eb13f0913f2166ba43a6821eea99889522c4ba7d42fd)
(br 135
(k 7 12 0x7aa746bc346b942fd25e3d44bdeae51e697b16821a2fd15e4f8d153cbc7a98b21468c513e89a42f5509746591a1970d628c5405ca32dea13ea17ebdc1a2a77284c54f2f305ea285fa790c1868a135c69425fa0f6a1142c17aa543c88aa5427e2ac53d6823164214e57a543190b2acce39a7d4228457a5f1511e86bf5a2cd)
(br 125
(k 6 12 0x12122f153a4af0469ea669ca974bc689ea22e9766bce423362b3f22a2924ac559a2030d9782be12cd74c9c335d2eb)
(br 145
(k 7 11 0x3dccd68bf431441b355253ba42edea728af658c53950d1764853ecd7490d3a44fa542bd2a29d9ad17eaac25cd7548628cd3a5a29735d561eb0135c4365ebb5384aaece512b01578d122a456032f1162adee335d6e932d3e8d18a2ec90abcf77a8af12abb14e4ba7dfa25c2bda26725e3392e19d5ebb0d6398fd33a7d9aa1)
(k 6 9 0x25d3f09242e5212cd0c190bd43de26fd079cfe261fa9f32e7a29c5793ea1314d166c5415e4bc2457c559a12e75c2484b347ba4e848f390b94f54555737))))))
(br 64
(br 121
(k 7 12 0xfd0cd509730921e2bdf6f52321ca7aa9e1e43e7e7b18a72889abd3f43dea15ef54259a890b91d3097290f44dfa45d0f27f210fb9fa32e944dea1422acbb4acfb4ac24fd22e87bd59a970b9728b97e874a269724289aadeac11722e5ca224a109f46ae56a27d2f44d8a25ca735c9ec5d2a22ea108f8bb159b15)
(br 96
(k 6 9 0x8d0f7869d23a61245c4aabdea5ca5c5c8f72561ab510f2ee1a4cdea11ad13d4b97e872bd642435ee25a7eb95d2ab)
(br 101
(k 6 8 0x8086334632f704ea9e570f0f71ef0f7a90966a247a9fa6690193853aac4f9171787c8c2fd3a6290d66847c356aeb)
(k 7 12 0x25c29d3a5489b2ec4bcad430f13a54897509d486a568a8f79690f44d15a085312e53d0c419ca5d9ec29d426791aac1ca975c8fb465523f46bbd45db35422e45f9193352ea91eaa13a8234bf549428b19afb066aa4b94585c8b92a5ea669cb3f7da5c53952eb8b8968b991bf43ac975cb946b95e2a5ee2e52ef508d9084bbd65ac50f73d84f8ea5da552e75b3556e9))))
(br 121
(br 52
(k 6 10 0x2e4e9908c598a026d15e2bce62d64e2557627d9a891d22e533909ca44dfa15138ba56a12a713459a9712a27d8a254b990a03151a2345cac1)
(k 7 11 0x1214242a4bb7a92166a248c9f629e1e7b1ca7e9217a8d166a5c80c542e52e2555ec12124dcfb909273dc7a8f77ec3e6239468bf4748fd68b352e404a14862a12b153f4e5608e422e89bd6c24c444deb3f2e8f71ea974c43ecab8ba273f7490f13154c4dfa2c69f1af2f44c19d42cd4862a454fd3958341))
(br 96
(k 6 8 0x2e4950d74ac544255e2ada2fd031abcab808956b88ba55770d136808e957880a2490b44b6ba556e5)
(br 116
(k 7 12 0xa1484d14042d5ca809a26910189a321d6989c4d1404d243468c64435194856a27d9a939a69a63038a5c4b9ee75a7d6a509014848cd0552750a7939ee2e4a9285162e52b1473967efb4b88f2a4a716a66a7dd71707b6b8d79995e4fc54d044f952897b9410e562cc44a9a46b93e988c513f47909c45ac047e99a7290962a66d14b94727c4868e710976299ad1242e5405d6ab)
(k 7 11 0x87a84d1123a8a62689a41c4a196a821c43da844bb461e63131388a96886b9ee5f9ed42750b93888b5083352f2368891b44d20f6a124619e26d1a0aac4f8f72bceb24f2b27c8689f98a430f3892743cf724e4c61e7bbf427c8b45e1f1550844cf748e1efd68893a1e7b9a421ef754bd4b545602cb))))))
(br 160
(br 76
(br 138
(k 6 11 0x31417eb521e5da4e950cb8788125576c59e8628a12567a4cdeaf366c5c49c972dd1327f2f6292349c57a4ecb4bd9ad125ee5049cf366d252a509a27a8bb3949799683a7d8b21)
(k 7 11 0x9f2ec20d2e4ac2442e8a31612cd246314a696e979e6d10b539a4e5d92ee99089eb1490a54759764b8bb29b275aba612e521e3dc7bc062e48dca1766589f97b14b790bd4256160792fe62256132b878d11e72b89887a132b2aa4a98ad10e984b9646fd))
(br 126
(k 6 11 0x44e2b3110f35e2b193a49506d50897284cd7a8e9145559e665548669533f48c9709757b052b2b21e24e95976559e6651277499a7b9d4549764ba5632d1053cc61ee5)
(br 114
(k 6 10 0x455170eb5f9ee2fcf77a85fc5521629a34d2128a8d190bcc156d190b04969178085b62e9716a57956539fe4212eab12e75abc80ad612e9)
(k 7 13 0x2e49512b20e89bce42e91d30109579909055bdd3f2112a0ab4ba7e432d74b1468a2e18a5352b097990948454a2e4acf390cb5d2cd16e79845a1e2ad3ecb176aaadcc119af39085dadc5d8955aa4213ec52550166bcc50e1ecb3062f15266878bb1eecb05d99a1e898808ab1965db162a9f25d9a4b5154abcc1e697999eee98b82ebcc4ba2e19b3f27e9779ba642f5))))
(br 90
(k 6 9 0x1ef170fb668c50bb49df6e972c840fb90ba5cb0913d8b85baaaa113e3eccec590c543ad274fcbb748a8a132724f211074f9af23182a88d790a130f4a857a545ba0c4c52787b2d7f0d)
(br 80
(k 6 10 0x17643ccf210d127d1f8a92184b348791568bf433495879158bbd427dd64592e3d48aa4e955784bd6e6b3a45794e955d841ca723d7649d0957a55f64bc4795e53a561e3ac9712a25ceaaf22d7f0d)
(br 70
(k 7 13 0x43cd12668790f7bbd472c05091ae728a75da0249c938b7405772f358c14052a7492f255f64bc958789121f314057f0d1822fd2f80c5422e2a869151d2cd176c506b8098a0d135ade1a74b964617668b34c50a797b95f612b0d12ae53161f21)
(k 7 10 0x9f23c86a5698bf43f5ee1ee90b15d245474c8509668485ca62bdccd87a5c7299a19a62945763a4cd57bec748c51cb211ea7298af73a4629a2cd288d131462c84953a490b36aaab21a435153d45461a90b14a218b210b79092e93c36aabf)))))))))))
(br 91
(br 130
(br 104
(br 70
(br 129
(k 6 9 0x3e9732b11e4acfa4d92b0f795d15092571d4488ecbd330fa488917287d245ef2b3dd34418932333b2d88312947686b955841a447d5d838ca413c9738a9b2b1fa1734338891a6c74f64a519475373f)
(br 123
(k 6 9 0x45e028913e2026b8ba5c404d6232913d9194dcfc50e02358f613ce510a9fc053723090d350616ca2a9a73918c51fa38932629f49114d35ae52f2b)
(k 7 11 0x13626e3a5ca1242484cac5caac9b4482d84f3d901359f43d838d0d563ccaaa872b474d6b92023f4e98e94379a6e7e9725e91a56264919cc9b25e9d9f64248e124247e8838395447cce22f512aa128999899036d3506912424069a9b0a927cba3cd327d9faec8fa4684886cee42264729178084f5daa425d72ab27e662447d2e67ed3)))
(br 90
(br 142
(k 6 10 0x41c16cfb3f08f0f69f25d02712821565dcfd034cc9b8971b47d9ec25034d07b29abb4f91529b034cc699564ad5b404af1f4b73f479034fd265d)
(k 7 10 0x849092ed3494a4227e9a27d2f1468b0d1093684f9366bc250a454550733dc24ba214509234f9543993f0940cf4499361768226c809ca970a6cfd2e811ee4fd2e5d9ae48d211c5ca4f1425d3d93f2469b1334867e7b92f14d2eceda67b115484be80aed3e7d))
(br 98
(k 7 9 0x15e9f1768e91d41a6c57976ab2560d67d4f84d9d63a971e64f4a0bf4aa246fd8485792efd8ea844ba5e25d3e22abb25e3a99136292a0bf5424652929a7ed04749fb1d4b87b91557a0c7493d7ea5d0240c47506bb13e8ea5d3291)
(k 7 14 0x4ed23176aaccc4f5432b276456660fa979591991a7c4ae064adee545760fa35a65a72f09b8e91d48841a7c27c7b9fa5cfa4289e9745161a751414b9f55202449b4bcfcbb40e3b4923a7ed04476124bc40cda4bc76a223e6d07336c744b9f68281149505093687ed250a504fa5150895a3e6d1fa7d0d6699772f07f3e92e4d85d2027d5da7c26e2a26e065247d13f53a926d5d8b1a7e6b4bc7532e5))))
(br 79
(br 98
(k 7 11 0x6b26cbf2d41ec9b7b89fa0caec855e485466113b90933959cc445215195f15266435219d9213dd331371c5221ec6b20cfa505331fb095ccfe56971061073b8496a4dcb54d997031219f8849ac52612a12d64608948d2411f9991f9dc853f3e97d2ebb)
(br 90
(k 7 10 0x2661f5ee7b27a8c9ca15474a0273959615450186bac0e69d9c61a809231af3f7a8512050121a584859fd6cfa4fd01435d6d31a656d3645d0d395421cc289212e9f48f07d91a6e021512891a27e7d40c8d4ebb)
(k 7 11 0xf53ad7e69a1448886954af449d2177177aa34246bb206836587e9ca7b32ceb5f89fbd501202eb32c80aeda67d07b32c84aed0a25c8490aeb0809f52e5250191aedca3ac7595ecb084901525326b91aed1aa117e25c4b9eceb3e84cd2e6b26c81b2c4ccd6eb46ae410191bdc5c8fa975f8216b621602d33d8849ac869d23e8a4ba6127318c4c90d46499c04fad37589184c98d7eeb13d4351f3eb4d969d)))
(br 114
(br 92
(k 6 9 0xeb8ba3e9d0d68385d4b88117445759f41f5a61f5d72f1362ac9b2062a8392f1d09b2850a535432569ea8685276121749d5389d3aca325ca0b4cfa7b)
(br 80
(k 7 11 0x207151ec7b91d81a5c8ea424851d2c93342a12eb16d36899a568fa04453e923978a28526564d849cc283094194e809f4f64f52b1024cd6c9e941536561b532a706d4cd263a4252112d48e2e5366629e430d13253a1349117a6c051abb)
(k 7 9 0x428e27d256a703dc44fa44475afd4ea92c22a2832a29ca9cb214e599084e9ec99bace2b5041d056a2069714e849235496aeb5fba4428bb14e594688d34cfa283171f53a25ceb4843e91b171363ec8d6b01)))
(br 84
(br 70
(k 7 10 0x13f45c3f5ee758a6bdceb65cac91835cbe4228aeb95899b4c4ba9a91bde2e0fb4d9fc047bbcc50886a250e57853a8488c349fa2e3ae57012a90d22e53a85224fc96d35ea2569f96c466829090d88911809643da26435971f2469fbccfabb)
(k 7 9 0x256eb80d14799f4538fab90e63a53d2a8fab51a6176a7202994285fcad014e92b4044351216d1e3eaed6b2f0a12754e40d2b4fc5947c853e8869cc8090186954868daf507bb2e562057616485809f56a7b))
(br 129
(br 54
(k 7 10 0x8b9327ba128505395576424a748a344ad1d65a7e4ad1d088c2656cb75a7413a7b3e8918b8445228d84b141772fb093d35c4ece6ae58539474d7a183e9131d212a126e95a5f6112f4ce1a8cc869a0b32b1eb1d08fd353f7a94274a0c4d9ea3eaee82b5)
(br 64
(k 7 12 0xc52d45a93a4acbb978c51965dad455a763a474d74ac33aed1a274b51768d266276571d4b9092743eb141f5066b8699f576b53dd344ea5e35c559072b2ed1a17c5d9f49b2e44d82fd35395da263a13b0929c5c98a4e9f46b82faecfab53dcfc35c1f576a14685d9f56a2352f2869fc758b15272314b50fa9d11b0995886ad497b15765349d21a9ead42d69a4cb163aeb)
(k 6 8 0xab1324eb2c34d3a628d35a9ec46469c744253a5acacf73f12b25e65c753a4ac86c756a45c4853a4ccac50ce2284912d69a4cc758aeb)))
(br 134
(k 7 10 0x7d5da3434e5e29d1a4e53f12e759a7338ea744fd338e83dc4b97733a8a431d4cb1499a7e1f67a121a6cacd74051a40451b5c3eaee5e29b3310a0bf4d5dcfd398ead451a7e272b56984e56ad399880ad495a028d16a50d33399334fd0a9cc75d677)
(k 7 11 0x5b45d9af3d509ea32c5192ebb3ead47b9d64ad2e1424c9547d24576c50e69c9399fa0e7587d4ba74659d64cd7632c8aaaceb2eed64b52b2668ac04d7222bb9d8c5404559ee165d72b35c29c973e98a1cc7d50aee828d04bbde5612ee94e49cdc49cdac7b9a74d559962be55d344f5423ead420cab12297a6b157646465a84e90972cb15d71d)))))))
(br 124
(br 90
(br 95
(k 6 9 0x634a493d344750da685b7b91d81cac569322b48326e779067da6c2c419ee2849969b2c4569a2570d15b15089a1c7440d34c6314a19484065ea18979bc7532eb)
(br 123
(k 4 6 0x91cc5012030d13169c742a5972d)
(br 81
(k 6 8 0x2663a72a844c9562acb301202509ea131a6a242ea865abb0ab45e02202418fb0b202eb50b4c4f9ca14d5585975c7494a3a90b966ec5)
(k 7 11 0x20315474818b6698e5474ad9bca48aa5a4c5a634d0323aeb9b8f515a80c551d4c8f54b4d31423ad0349cde525d1ca3065a534998e850b4c699772d3966240c8e9ca1a49b96aed5a22e7d3948ba5f1d4b60234cbb32c1ed4269976265965d7a841b9497bd4aa931ae92f8ec8c4555a5b5ca8ecdd8b210405969fc555e156af9989fab460bd51d818691239cbd5761f480a72f52730d13250c75a713))))
(br 98
(br 95
(k 6 9 0x7b9d6939273de3f411ee4b88d51c5c4ae4e7b855cde060c12863a235ca56d0dd70909f4ad2e27d4626f1d2b5d699)
(br 145
(k 7 10 0x1d68507184a743f5767ba641ca73938849455e3f51d7b91d132ad2124cb95d64843f8e72f22e6893f4ccf576a11ca3f8ab4244d9f55e394428fe3cab5d6475ee227571339e8d1a2c1c27d332f5da34838d14c47d7e85dc1e4289889bf5ee97)
(k 7 11 0x29a449b493a261ef0995bf449dca9d266438f22644590a26ad0e59893d454d249c997a895a0c9ebbe128d27a3ae3a3ae2e27b171fa8723a9e916122bc730e70b26681a6da228c65a1c4265665884c0d27859cc28e069b12f8e91d72bad321cb314749ec2429a511fa87508fd1031d4492b35c88a9b1d3951a61103899469904752f332570389b455737)))
(br 114
(k 7 10 0x4248d24280a66462644cc8556ad11796885235090459ec5c80a5e9ea6646a111a7a88ec8c9791d90cdc21cfa8bcb542c127a7a92f22f3d3e90126222f3d486027d4e91d10a7d246406428e91506b9ec750a9910a8085908a39a167b172421773349e7b0950b4c0d7173d498a3e7d548eb3d43dca2c9e2f014e88ea2aa723e236c3171d62aceba69fb0950845e567322ef709b9e557031215392384bad5abf)
(br 122
(k 7 12 0x60a5c93849e3a9945e6e27682969394b576a1176284c12b48a0c19bc0cbb53903176939aca34caac275562a4993048ea74ad9389d2b44a5330b15acb81afc1ae87a7893d346b93f2f24e90897a7e2b61115859967d2268e93185a7425ea18a8a189a1532d3)
(br 86
(k 7 12 0x40c47606bf13f91a5abb34468a3a4248490955c74fd1fad191a14425d626509578cb6890925e5a34410ed1579765d07332d5e5da64908da2ed3d68a5c4fa36460d24caec3ca269098c4dc5dc8e7ad15582447365c0c5053248d3784bad7f15)
(k 7 10 0x1465da84509a28714268aac68a64609092469913629cb26550891a649197687226ab68d148684ca6c4cc7d431511f4552f27f13688438bb3dd32d19191544c89a124f443a27554c843c8c43c4da24bcad9972347485c4cfaa169a144494228b23101939ee75afc164eb8b8a10c68b8a27d42b4e1a9d))))))
(br 142
(br 76
(br 105
(k 6 8 0x80ad4758ad3d6429f131226fd508cb226a49b55a183274fd2f7ac0c4f45265e9e9aca350b945549ea5e89c5489c7d5a4dd3d4bdcad1)
(br 95
(k 6 9 0x95a5c86c9cf7062a145a98b09778314b53bc9ca1a668586bac4555a5a9ea16a6296c5194d4c5070b21a44aac558c6eb06375b2eab03)
(br 145
(k 7 10 0x1423cb14b515e759dc3a52e26dee6587492146942c5202b55da7c4bdd6ef1767a9d2485490eba49493c94974aed4224274a5c3ebdc90a5e74a92bb25e4dd4974bad8ae50e94b9761062ed2f3f12eaf5683caec90a2674a5d8a25ca48e941aedcad1)
(k 7 11 0xbb1ae41d8a176ef32d43210c5418c577a02a30bb77a071318a65bdc3d56a3cd8a2b48fa86f58185dab42b4895dad475b15de3d4908979e9eec512ee972823f153f9155d93f4bab43a5764bb1495a7a74b95a2ab0eb628eb7785192e3a5d6c5728af0f2314e574a5da22b4f524e4b9d6c512e25dfa8a89762b4413335c85824b8c151839b14e975b95423ac9f146ef1972112725ceb62b956b37))))
(br 64
(br 90
(br 121
(k 4 6 0x1273dc3dd8a68aac7bb2c25ca190a2622546bb)
(k 7 12 0x1773f4dc4ddd685a8d1327e2eceb8bcf43d9d649ceb40d15215561c4a7518959972721665c0c94bad7f430bb538eb5183e9eceb50cbc0d755bd50d908d145c86aae26464f543547391ea68a32314918bb32cd348d433d07d91c36421c4a70eb50b4c4351220c8ca9c39bbd42bb5191943469bd412f2b2ad06c521acb7b90d053c364e7b894a4c6381cac81c2c7ba06cb18a86bad7f4d))
(br 98
(k 7 13 0x74a0653642ab1291d27bbcd1a5f896a428c89ba09d5294b9f45f8eb2ed2e41c973ad42454bf2267bbcc758b94bba41d67b9fc9d2ec97a08f70fe7592ee9968f78cd35571711a24e99ba52e13789bf5421fa81a671309799ba556d1)
(k 7 12 0x14e3ea8442ae4d10d3a7a2e538970cea75c8a72068b97e699f582f51ea25cab156bf29dd26892d1464bafca6ace6b94125aa0a8cbfa19d2ab156d35c8699766d25ceb26e8685dd05d213736aae7b092723a682318a32fc5dba6be2ee2e5053d799f43ae6ea725e5053774b4542e514234cbf25cfa4e519284658eb5f943090eb55a9d0a3053f12e5f94f699f45f90355a9dea2845590d212e975afdca9d)))
(br 70
(br 104
(k 7 13 0x16a0e574a84e655c9c8896a314f30f64dad45558256a9a88aae424ce2615a753944d956c574a5c7296a27f138cc0c242692455644e320e590bcc979091cc9b1ca6990d3646bb22e394b5a69569e8fd899214a65ed3)
(br 114
(k 7 10 0x55afca721a185ea1e690bd45da533138ad43cd3686855c5c91a827d74b04519ee9097e525d23cc5fd345f9eefd292c11173cce693ba682a129a798e9558e91d3293ccfa157212fc18556e98485f9ee90d3455ba5371822acc174d062e2629098498a427104dcde6238b056ac5)
(k 7 10 0x1171845fa9c29b21448e2b504e9ce4e4cd5e29b2314e55afdd62d5a645c509f45fa9c90982b5819dc7595e3ad034bc57c84a0a22534ab909658a2d5761ec65957030b25394d8496aeb5fbbc62862d750d18b213e8e9486120e3215a880a4274dac4046d43521a99a42ee0e1aceb32c48aee9a315d3418b89b32c0fab590aede69f)))
(br 58
(br 104
(k 7 10 0x1829785d92f4112f3774a8411948ba52e1d2975592113f4cdfb1350b144797615f3748d4250434c8c9bc4c42490cfe469bba52e0d655a5c55a4d2f12f1369ab42825d4193e4dd264b9360cb4993729978930675d95e9b26641d399fa5e26b5)
(br 90
(k 6 12 0x227554c5190a6a0e30ab5313164280a7c28e623164280bbc7b94d0bfa6c8e428093924e908bfa18a32fe9a9cdc434cbf3bca5430d1364bcbf12ec13e8a11c61a09798b058ae5)
(br 114
(k 6 11 0x2fc55b043ad7e9d10308555a8d7e245a6b922e4c539262909d33323f17b893f3f49bb0539263751469c9832123ebf2727ebdc93a6679a124dba682a1)
(k 7 10 0x2acbf13369a748ba12a114644c60a8d566983ad3a7d5f82adeb17424db030ab5687aaed42212a6a23212ac84a858a09d2c9f57eef04465a425d27bb152e32c1e6427bab5a6282ad2e44b9d69d0cb8fa443590365c5d7e12e75c5c9f9a63dcbf9989b9cc5dbd4c58bdc412ebf568f762d05429f))))
(br 52
(br 90
(k 7 11 0x1713cc75977170e2608db0317198bbc3bc9f35ca69de4fd555a989292ad2f3cdeb2127e99a067b89f698d33894d0bfa69572390828d564d9dd830d0714e9211364b9c49c93731136c13eb948b84d9f489a69e61372997a261e69325e79a6cf2d1)
(k 7 13 0x214779eab90bf29e060eb31a2ebf34c216122154eab868f317e55c5c40d56a77aa745f941699211214b576ab084a15d6bf7788bb4c75a0625e2ebf4fab44f90320675bbc9f5f830c0cef55b142ad8245c45cf34b9f5722ac22e979595675afca0a2ed34eb941d2ab628651032ec9ba5cf2ab12625e2697b4d5ad1))
(k 0 0 0x0))))))
(br 136
(br 114
(br 105
(k 6 9 0x2349d17e5188d4393a8bc3445c9d5fc04999374c884a2e8d2aa9990899933426767b1099da66eb5fab44688d569322769ba5c83a349ba6642d1)
(k 7 12 0x14f3a4c129ec515a2458b1715a8592112ee94681ee6162c5e5a314688992358b2108d62bdc5693a25cd146ba682ab07d5495a40ca34e86b2ad1a404c52b62a28c7bab41f68223ca399aa4f61014c53a3dd035684f9df4145d0962cec8490981cad2e11b013147d608a71d23eaa484853ba501a0a744ae121ecab1cc69a088d99ab5d6bf))
(br 98
(k 7 10 0x28d3e3dca32ed1b173448b9a207599a129f095a772184bbc4fa561024f9f489a45771796a5c242ef8484ea048c881a088130a362e4c919089a657657d045da06849828d68aac90a1a12e3da569f99a4e27dee42606bf)
(br 126
(k 6 11 0x12e4cd7ea9141988a926f0b26ecb059576ab2b5f8996989d304a78cc0c5055629e32257035fbbc5f9a62fd4e49d330d0a2c4d1a1e6f71ee858c87ba5e89a6427e3e97a349892f8aab5a6d1)
(k 7 11 0x2ad4f192568092740cebaaafc8093e32c8d27e2ed3096a5ceb5f89f45c999331e493a6697da499913afa368a24f214beaad169ab41df210f248479a0b455609997b4459e3e27cd19b827cea4cb46ab21698698d390a7c45c9969aa57f15))))
(br 148
(br 70
(br 114
(k 7 12 0xfa1f531484699c56a264b52465f9f5830d0bf3e932538a33dcbf5abd4293231de4f908b526521698d30f6970d63daa44acd6559333d93d7ead07aaae8291a122fcfa4c9374bc75afc86a9b215ab144b96a40c21c7d2452e75c5d8a13755c5cb52b69b9f582e904bd550d9084bc8dd2d1)
(br 104
(k 4 7 0x12740d091ee21295a5c9fa12bb91849d55a70d)
(br 84
(k 6 9 0x4c4486921973720713b0a62ad14e5ac344648ca62751e7153e87bcc5322fcf753bf45da7e7b8d312390d3d322fcf75383cec28120695cc42cc856a1767bc8e2ef5)
(k 7 10 0xa7132f53147a9d23058a136d738ad4264419aeb57a8c17e8579d681cac81b5e1a7707d8185cc5dea25c7d6286b8d781bd4518af25c839587d5d838a8daf0d5aa04819762072b3cc8ca5abb7e8539330311796aedea3acbb2068a9f49921a90c258aef))))
(br 76
(k 7 10 0x2fc7715a7a90d5a9b42fc56b4dea4356aa90f73a64669b948686b2acd372b441a2c50d190ab62a315fa1dc810bb819b5ea31490ab4d13a5cb411ea40cd18a839607375a895997033ad7e15268ab4fd0cb81bd4e569cbc34cd11a2778bf819b55a141408bf3695b037a85766f037e89749ceb24e9fc8e1a21a518d174aac74ad456b4dcb0b)
(br 58
(k 7 10 0xa915afd39412ef556c5c728e54344354321628ef56c241cac52b4a94b8a93d54228cad1633ddeaa93957e7d085cdd42558932852f44da622674a5cd38698a3a4ab15286b4dcad104c4a136c0c50a62a92424c47d35e26d18a8bf1d25fc9c7709b32cb65f9a72f17e53555938e92fcee51c2e1a3a4978d185c35cab5)
(k 7 12 0x212a114e284faf51d26884357e7d548fd1091ed0b559360479ec247bb452e6d1153ad4627abf4b52e7d5cb945092e25cfa1d2972aca168b14314d10bb40e265f9467d8a8d17282dcbc509ee4ace535d7e1f52f42d474d869234bc40e7b6513f9ea5a5d0e55f9467bd35eab5))))
(br 160
(br 70
(br 114
(k 7 12 0xf725cbb8bcb45d9d285bf45d9d28587bd34e98bc048f87b25c55c8ceb5f923156611464b9d6bf74c244b6ce1ec31546ab13140612eb5f91f1d48fa1c9997c540bb84d345da643eb06aa2574d3cc95aad49569ea26497a0e7d3d509629092fc3eb05d2069a6c9c1a47d83aec4d86b26cd2177073ea5da321)
(br 122
(k 6 9 0x1274fcf71ee3ce4212e7b9accb242bb8ba7c4b53f519215784fe5b1313f79c8576ef23e8b89d2d6321ae818aa4303)
(br 138
(k 7 12 0x17679b1436c0c2bc91509722ecf36282d4c5a6a2e31556bb40462bcd02ef25e1965ccbcea34ca32fd3228cbf17e7525e5197e99146f37786b28cbf8b85797e69972ad0fa5cb16429f0fa2847d7e89945c358a29ad314c94e5a90c6592334d771f3cd5aa9)
(k 6 9 0x3bce90752acf3549df010b9908f33a5174843ae7a90bbe12c523213236c4c32c660644c819134bd761f583197783ce621f63345549231e71312e5da0624ef34ac7d7b8f710cf332c65a2fd))))
(br 138
(k 7 11 0x10317eef2426997e9f0478d64dcf49ea84da34cfae525e3684f90236bd4a19ead42ec5da05de27a55aeda22429728cbf4f93d2ac7d72b14689a6344689ae421a6a91564b9a6d189834b449f1a72f2932124250a1e9a32cd30bb36bbce50695586969b441f5a6a912e3ac41b2da69f2e8ef06b75a7c69aa57ead)
(k 7 14 0x13e83c248ba4616d36b4441a7a4eb142ee7a26d1fa68eb10643d36da2164d9d618d770747e8aad12e699f642069d2642ad0ad90a7aa127ac50834b8a6c8d76e984b9409f1766d8b87d10b4fcdc60bbc6d8fc0e622ec0da568fabb79c5caec0e42f50e542c20dcb09918bb1a281a6c68bce26fd)))
(br 145
(br 133
(k 5 9 0x24f0d454a12d4d31d6bf212e90d186909345cb21)
(br 151
(k 5 7 0x5dbf4688d13960290c54284b5578c5394438e5404d68d2d5770d)
(k 7 13 0x2025f9d30d0bf80c550910d31576345cb211d61ca62c85763d4e5698cb3ad7e514c53d49e9d243b954232cbb26d6a2b4e531472b4c3964274a8475afc659064dad4ae344e534c86afc748e543642b5348af3acef0e950b942b4d727f013591548576a91ca7e826c7d90aee1ad146d4c9f88d99850bac3958abb0c5508eb2ed1a6b908fd3d4c57b84696af73ac5096abb7487e9eaf734c8abad7e9f)))
(k 6 9 0xf510b81bf50948499a061f64315121455275190b4ad2e49d2b75c3481a022071f7ea121426b28c6896b2f2fe2b371a2425011a280c85ca2071f7a91740c28c8750b9421c7d97b441ad5a3ec862ad3))))))))
(br 85
(br 124
(br 101
(k 7 12 0x22a84b14b52124552d8bab413e77c566e1a2952aac525a43672b5ababc1a262a1e7604ace6ae771a262a1e46344f523ab52124863ac59b8c58bb4c29d5a286ad05692aa795bf428c913396a60bd682698345092a87f0da6750cd223522ad16a484c156bd44267ac50ad3054e2b49568bf66f030952832b7e8fd4b55a4050d5a818c779bc74a0cad8af7)
(br 96
(br 123
(k 5 7 0x4de3ae51fa72ab472c048096b0d26e9593744dca02352e9b33cde3ac5)
(br 95
(k 7 9 0x21d231770d051c9e1a9d1fa10f354688ba4e8d80b94939034ebd4758a71fa8722f575d88729c45e9253d04ab88722c8d33cde0650c7aa1b4d1eb41047bd62e53a134993ab42128d5791d23b27758771320ce6946cde0623c19cd28d21d76c5)
(k 7 11 0x23480ad4468874ea8410f3772b1413f50e5a93a6eef2c8a1c5d16ad16a538e55088e93a9b285ea45495a6ee5137aac74aa89721eaef55692b15efb08756bbc3ec99aaaaf3762c8462a1a246a7142e511d7a9a286ad4868a77aa74458ef5da6681946ad9c846ab442d5a62b944853956bd50dab88ab44c5435fb13)))
(br 126
(br 98
(k 7 11 0x13d44d5523a4c443a854619c8ea8cc3371ef2309f338d33b84fc45317b8d326e4c646f74d823a677b947371378eb4dae9917669888a3af79b9454c45dafe470928623b1333913475a62bc5da1c9791b4494a4e49e22147374f62a25c7f19c9b1ee6f8985da4ebf4f495bde1341)
(k 7 10 0xd124e539136ba846ba26519093448b43ab44ad13a090996868a1ca72126791a542661a4353a1af414252a29c9385dd5e261ae552462b410e5938d749d7709509270264cf3749e8250d4f03246a4923a0aed5abf))
(br 136
(br 98
(br 70
(k 6 11 0x212d310e2ecd222a5d9a6134111729a9eccda60ce9b21cf7087aaa8e6e266939ee8f1ee26ea1c25334fa8e826109513ea31465dafc3f90af734936992664ad335dbec819094aa2649d0ed1)
(k 7 11 0x4c499c4c6bcf56927a2754627a69568c2688bf10a4f4a6c77226713e27e3aa31035fd0d333712b5d8bb4849b9aea399bec9b92a569f66891d4844866f03207434cd549e92b132e54e84264289a5ca31124caed5b41))
(k 6 9 0x3949a91f4d4ef484e5a0845ddf3d96ab4405ca4353a3acf71221231f75c5490a5a4b6aebb1cb03091a6a861013c922e5a0c9d5abf))
(k 7 11 0x15e44cef0d21a951278691d89a3c3ed2a224955aaec10134a5ca7242d70fb389a2871ca4b52a5193f39643270a396bbd760e225cd73c8eb438505de5928238a7d46c51178a8475374588b48c55d61de17e2ea3938a30712f90e8b08d8a9ca9181afe86ad)))))
(br 142
(br 104
(br 102
(k 7 11 0x2d54f0310553ccc3a4fd5388b2edae0a123d5efd1aef336cfc3a4bb6b846aec7ea2d4e19c93b2d5f2306724e7f22e86079a088b9bab49ba6622117374e54114393d25fa19d0349caf65c543aa2a26e87a658a09aaaa6435d0248d1ab9315fa10f4fd324cd3f46b15d21053887ec151ab908d4793d38ad5e64543cb148a8ca5a9a443e2227f4323e4e7556a5c4068688899a7e1e49d4bb15d2eb)
(br 116
(k 6 9 0x1d55a13f7e922974687ea5c4dd231124dc3d2e8d72b044b9ae48cfd56aec6095d3f9d61434dcee89579761e4469029d39491a661d489a367e9b09d40abd2ec5)
(br 130
(k 6 9 0x69a06b52662d4c58797626687a7eb913fa694343c6ba873f38ad52ef32565c8d72322c72b20635c6b4bcfe92b9468579dcd711e4ca5d8afd)
(k 7 12 0x48d4109bc555b1124e4b8b5394c55dbcc246bb196d3569113cd8a6b1725044bc8c86ce5821378a92e5dab45566e86b044ae8225caab066ec5888939fc9d2d59649c60a5c539554baec5db940d2ad306aa6bad5e72110d5a9ca658cb12e75568ad3944cd2ec51ca62b06221827711a72942a7246449334fcd68fa5c4688d5db5c2edae2252ec57e8729ae9727ebb0e54bc3de713))))
(br 114
(br 96
(k 7 11 0x11a5a9a4a094e1ee9b2bd321ee8d98a8450a861433717f43b68b51d662b91ee5fa862fd4391c342e5024c9133dcbf428bf0be89a3ca1142a1ae4ea286b9272a1a244ca6d6af5093cac95a5d119085aabc97899175f8f319c45caf79a231311a4d14140ae5eec50974096913148539a79a50a0d2489345f2e4ea0c5299431722d1ae9)
(k 7 12 0x4c5eafd1fae92825051a50509289233add2a1079c9d5e13199bf5aebb1e6b5050a15a61ae4254298a15fa798bb13f6b94e242814ba15d2b9085175022ed322631710b375189fc5e2613d4093242d443dd05317b95117e7bcc45f9ef4142489941525ee997e91310af70899bc244dd464ddee89a66222bc75a047b9d62255e61089879237b9434ddd6852ec2e50224214e82b98b9372e6124ca5dd2c5))
(br 119
(k 7 12 0xfd11f4bab451ad424296c5d27799137e844972f35a879c8423cfd3cd114bc4ca356aec424b540c4e87f5ab4c5aabe420f593a2493c5546cb22e32c29b4193bcc84c467a3f5118984cc4642c5141425d649d036592710993ab4c58884c94e84c9dfabf)
(br 79
(br 98
(br 136
(k 6 8 0x26ecd2b6f725b212569093726a4de435b4b9358ac241ef3548682485a61ef354861e1ee87a2b354866e99)
(k 7 12 0x51cc5414244c9038b882c0e86cb08bc559a4dc2c7418ac5d4625b2b45ca4a633f7bbcc3de62848a1186821ee66cac33657494c941292cd282f740bf49f82e4cd7b9fcaf10b9fa8cbb11a4c8c22bc5f25a14e7eb940a5e824fc28c978bcb45769af798844d044ea2e8105184a349fa464b8972ecbe4da6642e9))
(br 102
(k 7 10 0xcb4447990d88c0423ca7488fd28288a43354c8eb46ba479885414f63dcaf2ee461ae8d32cfd8a9d6a11221fc82aaafd4096a4d5193a89a9fa534fd9f8b52ebcc3aba4cb46ae488a0250874d0474c8487a6f119a89fcdcd725e1614511285faad)
(k 7 11 0x206fd1d63dceb749037ea744447bb5c7b9d669428a33ae2a14f4381ab457898c0d3a48445e425fc0cd322ea356b2c46aec90a0a25dd2658388ce8b176a77e83f92e6905fa43154592e8d14340d167556ae45c94334d5a3dc5caede6b5)))
(br 129
(br 96
(k 6 11 0xb51ea3ba2f1327ea7a828cbdc15a6297c9b2e6421c45aae5ee3d4b51a74f18b11112fd89a5ca091113afd8984e96b197ba9c49d5a4cdea4cd8a2b4c5888a77e84cc9c7ac5c56a9e86bf)
(k 7 11 0x113a09a614ecd11618c6753afe86ad14e2269729c7bafd5a14f155c8b943453c659a424419029962c4426681628b9102c54b9275f85099d05142cd133989151b489a1afd4efd1ee539052fc7a98af74494351c2653a1eea7568f75a9b6620cd53d0e2acb))
(br 134
(k 7 11 0xeb34d1e6bad462c442fd9ae914e7ba46cb12e5f93555519538973dca322e2454f277a98a1134794e595ab042b4539ae75a157e3a5115d939246e94459a11e56a5c488b534a9d828b0eb1d6e94e96a3ad1113375ba59a6287b95e9922e48e129d0f798a46b56585a88d10a5ad354313a44d6b39878f413645d098ca04694e834c5d09629132869ca74518a39ca86815a9658277)
(br 139
(k 7 10 0x66ae422abf33686ad1724051566bcc50d0a5c99ae908d5696a2869926aa19a5eac11155c85a98a9cbdd960d75cad425d155ca02cd02ee92cd8ab15e60613f88f758eb21e96867a0b342873f33ae52ec57482ba8f0a69774b1431682a88e98787498b41465ee1197bace8f3cd4393bd58281)
(k 6 8 0x35c5c9aead0b95a95a34deac105cd54ada1669b5d5b111379a8aa93fa8ae466a851af311a2fcb942d5a5549fa469bcd59ae9))))))))
(br 130
(br 70
(br 101
(k 6 8 0xf743d2b257031a28b87bae4af5491710f374ae06890d11dd1719aa78790169c8c5493e29e0618a5c99c69c062f15)
(br 121
(k 7 12 0x3dc4ad218094225cb506b4ba7c95a6a90a2d72cd08b4388ac7c19d0250a03234f825d5e43a5422d0e4bae499a9e427285ca5e7ebb05da247b9772305d8890e6bc552b4fb14246b999853c8e1e19b3f08fa86713a4d266ccc25291a427e8e3499f921224909fa38cfe66b94b91f1124bccc4cd0e4cd4f2308f4bcfd76d1)
(br 116
(k 6 9 0x43d0309734ccc548af44854c3e4614e22e670d10991b950375afc4b8af22ceb54a06b912e172978b9094fd0f27e878612227184a5d3e4460643d0311743a5da2c5)
(br 126
(k 6 8 0x81c64959ca81a84438d750aec103aa9b542cd1426b86714303538448714bcae12b91ae35c978ca3e9192b0b944c7c4cd5733c8d76d1)
(k 7 12 0x12a668af449018a8539333b2033375afc4ac8ac5e022bc3da1d2a0c2874486b90e891329768aec117334b93b50d3375868cec75a06831162a4d126a8b40d0e22cd14b94353cccf6b9176a6868b34b94b827b33426ae6ba6e90a7d0311e55d5b5d9ae4f48499a5cd04669734d4fc5e2ac5)))))
(br 79
(br 76
(k 6 9 0x1434e8f55491548dfabf10a22a91bf4d34aaecb50aa26e12505217a881c7c819768948c0bb3588a831534b140da45692fd5087eaeda248c33a6f150ee2fa5d8acd)
(br 64
(k 7 12 0x2eccd0cd9aa868cae45d9723459a3445499a8f62c444e9525d92d255724f49d48c4ec0c5793f4b9772d62ba4175722a57613f5caa59a12b7ba1e446674d4fc7b977230ab99cd79ac558af31a614e9d448314870f34e46cb1a21a2955d99a28633b448fb35720df330fe5d92e66b458afd)
(br 52
(k 7 11 0x2568fccdfabb17e659a2a913375903749fa65a745f94e6893a54b34282f3444d16686598c9b3f52ab90e22549e99ab929a66b45e6345d2b51fa1fb3f4552a27ef33f552544e22ed0f3a44a952fd6884eccc45d7681a2468a6a548af4ac5622c5)
(br 46
(br 136
(k 6 10 0x66ae44e98a8919a62831576955c8b94b854afcbb344b9172c544d34255a266884a5484a258b151722e59aeb)
(k 7 12 0x121173170d1a19528c98ae90952e52226684d35235093b4ac66c8da2fd22a29c69c5cd115f2ba689ec3cd391b2c669195c8819d6bf2ecb9315d22ec54ae42e4d154b3495a6a68b15e621c81946cd206b91a2af6591f09187a332b2333f45450a12668a7489335c9a3237edc45c8cd8c8bf2d43f952b9315d219a7f19a5caa495a7e8ab15e61a634caf40d134d0a166c559619b2b054b367f1919a62c55fb41))
(k 7 11 0x334b93a487a0669a1268b2c284c599a1212f2b27e314cda1c8da2fd19a23ebb12b4b69ac515262b35e60d38ba074d455962d475ae4a93149d74895854b367f19455fb410fd32cbb345524e9013459a22a75b357225c84a258b11)))))
(br 61
(br 98
(k 6 9 0x133111728a8d721d761fab94ba549aa429f9764ccf74fde613f5ca5c798cd7ebde56a90b94bc0c2ed0e2569faedae1fb093352ed1)
(k 7 11 0x14254b948c9a6246d17e8395fa45a1d52951a24c8fd50b34729fa66875bec3a4ce3f5ee991ca1d69586901669d24ac857ea2d52bf0e97291926cd34a8799d2e509731872b455269a54ba29c9593391b94a904b976121771f25c95b5da2957e9030fd48b444392ea966ae41c4d36b8b9172cd09b35cda35cba23d9ad17989594f0311f1532ba6bdd961c45cc04d709734b45d2b5))
(br 52
(br 160
(k 7 12 0x54b1462bcc336021527eaeccb4a8cd19afd0a92649557b2da21ae2a59aa332d72095479971712a4c9fad162c541a2cb5a85dc5cd1628b53165a315fa32d034ea243f52a3a4d15a8799fad1668f33a474a54cd5ca5c6685cb3622395d2eb)
(br 187
(k 7 10 0x8bae46bad49d1528bb3440d7e4f57210d4bad5a240cd162ba45d8b52eda26284e5ee9fa42a90a94bb459af321a958f72a30f8b91f4ad158188915e95335a2cb12e5d95229e062e5ca1131f45495c644d8bb4a8ee2ed4e254cd4bc8da2fd)
(k 6 10 0x17efb103749fa425969d0952e9fab91035c88f434fb54b3454a06c520635ccb408f332e42b508aad4c5a6a1a176f327a4ab2cda12354b15fa17c79996479b47ea5d9ad1)))
(k 7 11 0xc533466a8c628c54eba46698afd1a67b95e81b2c628b9334668a962c454618a971caeb275d2315090bb314ce47b45fa344a940c2bda221e0715659d4668a9628a6ae4cd19a5c98b11518cd19ad12561dcd768b15fa314205729713a45d8aeb748af15257c55965d1722e59a2e454aec549a2c504bae48ab155268b35e615281afcbb3148bbadd22fc68b34959a2c57e92b45cd12a5032125c8d166c559645)))))
(br 136
(br 70
(br 98
(br 104
(k 6 10 0xd30a2b050f271370309f11260c5d0ebb13309bb064272d148bc250e43c87c8489a429bc0d369709ac3c9d4252ecd)
(br 76
(k 4 8 0x4fb341fcee22466c553e868f73a5ca4a9a49b)
(br 48
(k 7 11 0x4348aa56a28bf35c8798b944bc0c7b9153490d3966266a7c9695e95a4286bec958aba6f154ad214f93725419e6e9b81890cdd2b4c515728af21ddf09051b5c519769f0bbada9a8a9828f0a0a3c8e56dee7f348a0b949512ea6a624c48f10f198d343c876b8aa7d0f17)
(k 7 12 0xbb2bc84a5c2e5094ba7c262a38a99a0ce695d8cd176b94b8bb49cf78c94d0b94bcf472cc61e4c451c54cd0d2bb0e95ca5e821354cd72971ae4baecaf7d82e52e2e66253d578acd444c8445e2a951214b8d24555e34d0eef11534b961253))))
(br 102
(k 7 12 0x3a4b9344458a7256d75da5445d355c9a214c4311e25b2b6ba3e4cdf6bb1f6af1d23ed763ed5f5b4aa5c8ba6a4d5d28090122e7da3ebb4a87da3e956893d21e5d93f355cbac45d76658af4f87dc850327a65c5d724ce0315)
(br 114
(k 6 9 0x15a86c844d53344a5a98c4c3d9d20f7014c498ba5163ac894e87b28c43aec3d84f8aa442f8f64cd0e1ec99879a1c55228b266eb56afc1344cd16bf26e0221b1721a99449331228b5690d44da2c1)
(br 126
(k 6 9 0xef5692abb22a4a93154afc4495ac11de35c9f3dd163bc8ac0d4eb908b264a75d97e22d830d0972ed2a0d7a0ccc5dd1626d1)
(k 7 11 0xcb116bf043aee7a16487aaf355f8b92fd3f170a1a2c2ccdd7e34c5d9335ca2e7b030c18b92d4dc5d9a71f9e9435fbbc22d7e14f8bcf57695266699559b84fa663e22cbb305f7210f71ee57a2493a067bcc429c994e8f722d5aeb5f8969d65515e534eb2aa557608745ab5830d)))))
(br 133
(k 7 11 0x26f033bd2134468849d32eb5f8fb3447dab5830d12b40d5a4ad72868d315e9568bf411e8b8095a21da2e51725692a688908fb9aae52e2e422caf9bb462a50c99345d6cd2564b466cd5214f9558189740dde26e97455ca24219a979ac3df622a6099c182679b89daac0c4f941424e53ba8cd312b4344ad213b9034166a5d32274cd40cd3242a69828aabda2c5)
(br 79
(br 98
(br 138
(k 6 9 0x2645d21e4f5f6aa8cd27a5d1a3355366e510cd9a8cd4c8cd4088fa636726a778878bcf4cd19b212ed045362e4de6a335032d)
(k 7 11 0x96ba49bbdc9bb3434cbb3de6a3de1a4cc4d68321266506434526a2667b0923236ae487935a0a32cd4bd6c96a1e266a32ed7e4b5d24b64223e8cc5c997b895d0469b44fb12ba092b96cccf6485332bc2b4a0a325d43d147dae44c93368b352f4d21a7287bd15330852767a9ac3c549762eceb2d8b840cd238ab49d849a24dd410f79ac3d3331))
(k 7 11 0x85448154c68575afc34d96ad0f740ceb5f9769524221337819a65192d1e4909d5722664ccd4ef5fc542fc850bb68a569a2b45f9d4266895fa166217ead2e42bd2ad18abf4434e921498a742668534ab57ee52824ae5a8c82334d31a552e1431731f9ad044366b2d23e2e66b19758fd1379aab490a2e5066a8f9353f66eb940499a862be3e26b43878af9bb462acd))
(br 160
(br 98
(k 7 10 0x9d2549a8d768a2428d52184ad2a52e176ef2a4d1448909a289609d46091e30497b68535c8d111f1566a045492a1f6a93bce53a9024852b226d30bb4392f336889589790b5ccd4c9ec4c5322ec7d932a99584ccc4c110228c4391ebb4ac562e4ac4ecc5ca25aa911ebb0519fe2e43c543cd465fc9dde43c4790e4aaed2745419e2a57b35a269)
(k 7 11 0x1033bcd116334cef5d8d365cf477afc2a85da54ef19660b44d212ad10d7689d573210306266d3bd5a115479aebb29a8aafd2a13189ab435d769568bf45492a3a55a08f2ec04e926274a743bcf61eceb34ab57e2fd2134582e5099b44ea4852b4a826aad689d47e8d71d4819a9171d481a6a552e1a3450d1568755ccd5d62429aac2ad10254ae454c042cf439393322f6322c4aabe6a2ecd78fb462acd))
(br 61
(br 178
(k 7 12 0x232b91f6952741316598303879f62671517e5dcb460887266555f97275458d368ab4254d15492d569822a453ab57ee509aa554e6892b7d92b12a54bec4850d9994d95a2e5acd25a28e95a5df626ad34ac7dccda2c5)
(k 7 11 0x7d9a31f49c8692d72ccc8489568ca42561a818c529dde728cd394c5255a33b0cd53d4e19b0f1522745db35172d998aaab4c5848c57d84792ead255a33519a3362a5552d728fb628e52549d1a27db142e47da54c596b366a8126a8a9ca454cd315f63f4cd316323944a99a4cdcaeb4565a5d))
(k 7 12 0x22582e510d21b335fa743ae5acd12a4353a0c132c65cdcdb033bd5a2559aa70cd9084a952cd9586299b3386bec3953a2559a20695a24c162c246092a0fe36a24c16284f51ebb0ca7f18236a5c4a91e4852e795693d26695bec4a8954bcdd9ad1))))))
(br 148
(br 70
(br 126
(k 7 12 0xad2843957f313a421d7f0d0a135d2a3dc99cd4855f898a1abf26a13743ab5cae9608e9254a1668d748cf75ca2c5192a669153dc77c8c98c357e43582990955d8855f87494303669153bd72a70bb304bf779ca2fc56b061b09)
(br 116
(k 6 9 0x1ca9118ab90c1868c5305ca850d243448b95823d5723d58a970d25c868ad4bf3061a21ec172872cc5eb03048a5ceb8ba06117231164aa5c62bae4248d3f1199f8c587a5c3390f5abada2cd)
(br 121
(k 6 9 0xa124eef3467ac52425098a4857212f3768b341a55a608608695dc85a262b948ba6612366c5e4e1772390bd43d4fb908c110ec5728b921c5aa8d21095a0b362e49ddf15)
(k 7 13 0x519cac521ad103bd22a38a8ef938e5172439231581afc2fc4b66f216281134dd0f351732156a2c087aaa2d5aef8a8bb2446888745ab61a286bf2869b2262273117e89a46c210d43a2e92ad26234b141a642d172b044892743e4640cf743e622d487c5cd1608f749c45e63037a9033bc81d8c5388f8bc3e2acb))))
(br 133
(k 7 12 0xb51ea86b2c29ab972b0486ba486887c8d961728b345d2cd0cd3168239612fd10d5a99a3bc5f99a950d75ca2c66b455a2d466c2466b4596043a2e2aad3145cb9582394ad16b0d1165a9a2cd7489bafccd19a19703394df41425fa750c53947497ef5a68cb2fd5a1d693c8c2fca393bee1a1d29730487a4e81afdfa24e81bd4c5116ad0ce7595e6ba8425cd7458d74a90f4fceb3bba457b459a99)
(br 52
(br 76
(k 7 11 0x779caad314b0a42f51965f9830d15a43d9ae921a66b443a5ca1215a9746d7a869bbc95242e50958ab455a3143ce42f5091cd642e926a8ab459a3a42a58b31305fa3143dc7787b2c629cac118a548c560afe1b771ca12a68ab4cd8a8c51de4a9caad11581b35ea31472ba5fb41)
(br 58
(k 7 10 0x3042d4d165c345f8d3425de19c974a88f1fc86a5da2ad0e949ca99084bab43f92e3bba5a2cd21e868ad25612fd1726099a394ad435f631612334ad5a850e2a86ab46595a74b35a36518a608c53d4e99684a95268b2c549a2f33a59a50cf513669a547aa2aef0cb50e2ad1568ad39474a329523262aa5fb41)
(k 6 12 0x2e4fd0799b4fd5cb9428c977a9fa68a547d8fb4d92a12b4d27a5d32cc13a4fda09a2c518a3ddea3dcda18af332e7a3ccc196a1ab521a1ed964545062ef5799417e85ccd4fd315d2cd)))
(br 61
(br 76
(k 7 11 0x6d1ca8a9150b532e83037aab41d6e95d98a3dd96315821ea5f2457f0d246518d74a923749826288697c915fbf48685d9af0d2a4d10bf3ae1a3ae4231552455a377919212b50d26a7ea84e93461e3f44a98b0945481bd682cd)
(br 58
(k 7 11 0x3edea3ed0f2d5cb4d0d78a9eaad0d1748d165c34998f784bf45492221ed72d23ba5da2cd0ad5f99a60835e2aad335722e490b14cd84872ae474b14c17d8cd2a474c84e55a90d0b98aa1aad21ecd68d94629ea18af3172c13a5ca2066888777c542e516f5568952a4d16683bd5a4aa2c77c25fb41)
(k 6 10 0xf31746d5cbd43cce95c8b960b942a9ea3d46d5cad4659e625dd2c5074a1484a557262bf43dd96454f579868cd4c57490f505facd)))
(k 7 13 0x45474b142e4c57998274b945a9e674996f518afd1ea65849e2ef57987592ec5748f5454c57eb3472a2a45481cf46d0fe4bab5ea2b4e9212c57e8fd18a68c5449e2e81bd59a9918a608e93d65a12e81bd55a02bd52cb5c9a31546440e868c98af51d6e96686ba54ad212c53a5fa32c72b04315ca96ba43459674b3440ca19a6d1172ef8a8ef7aab484bf46675)))))
(br 154
(br 70
(br 126
(k 7 12 0x8713e91ae6628b123a88bb2fe62a725a9188ac3c5cb069209195542bf246cd246b921ac1a8ccc227311524595f231af155f9310699ea6315143135d8e908729e4613f3d8aa859a10ea12b489ba583411319388b21caf91931285762469566891d444fcc57215a5dc35830912334c44e624adaf0f5c88721a9712ee960891cf491a3e87246cd0694b9ae43c4d76d1)
(br 116
(k 7 11 0x1214057297172a90d20d2d1306130d2120af50c257e12f1340582e50f72662bdeea91cb035f8f740d96f50e5988af84872bac43bdcb90f722eeb439213acc157c26ba10e34bdc72bad0a1ca68c84b91caf50c22e53e1d6617288768c252e0b99bc8490c248ba131981b1425e2e504d1097aa9a3238482867f410a727dd6d18c8eb13f68a5c9194775a0c13229b452e75a7c578979fbce42cd)
(br 121
(k 7 11 0x142c109760976d10d17293d098cfd3ef76292128491b149192325e2e90ae44ba46d166c25010af6598a43d3d44cad8539a647215d92311791c859af5045ab50e1124aad44052aad348af65856b958225c53933439ae8b0f24aad5720a34f99c5d898a8d3d34c5c779094c456983418ba1cd76282bc8735cc34127f2108719d5ea12c253642a0ae410f414fb159b15)
(k 7 10 0xb9087282698aa121df154267ac51311aea3142a087998a2e2a40c8aa2ca33ae12bf056bbcd150d8a1debb4042268745ab62a44c7b92ea1c04bb22e21d1668ab61a52531484989a2a18d150cd30172b0443d033dc43dee49e024c56190a6481a9dea07f3dd4f2724e878877bc5cd1868a709f23e2e3354f0f14e8bc062acb))))
(br 76
(br 133
(k 6 8 0x1011d2c524e434eecb1a2728e534e2651b04578a15569a43515a1903748579dd2735dfabf27215f271dd965043b9aea1345fa242973add2cd)
(br 79
(k 7 11 0x1010f57990d748957eaec1a6ad8a9eacb02ee47573dd0f8690343cf77a90f47d150f72ecd3237eafc5f88aa8d9624709455e60ce4dc850974b149190f0fd32ea3238684bc5c3a4c323848f33d43ad3fa0a6e91ba642284d148415ea1a4a430f1463f48fd5c87ac7439ed04628cb3f5421973d68cde2acd)
(br 61
(br 160
(k 6 10 0x7a9b462a748a9153592a3d6263d4f332e422127aa42bb7488b5fab4254e9349ae6097efd24648e12142f52269fba6422b4a131453b462acd)
(k 7 12 0x2b54f0d21a909d22ecc52fcc17a97c539237ba6c1d2ad3f576275824258a314fd2b57e434975a9a490a1e3dc9734cbb91b5c48493c55f6285213461e35c539ae952a47ba2c539aed191b3472a0235c48dd2e5848a18973592a5fab62a44c60c3dea32c65a549cc4cf7176e91ee758d745976bf8690f48c7bb046b90934afdfa3ec508fd68a430f10d544d7388bf35d022548b508e9908bb25cd768c8d9b77))
(br 52
(br 160
(k 6 10 0xb53142fdea62a746597e485132fdde3a5ca2ed2a1fcbb25da2ad07f74a122b4c53462acd11548c54c4d76227311d3235f982fd)
(k 7 11 0xa1cc521197011fad10e5458eec10e54e8bf569093a58a3459a510d17e8cd3ec5dc8dd2314ad3450165982792862b4cd8a88b9a2cb3061a345fa2aea1cc613691218190d4047299b21a79f6434cd6887eafccd48433646e984d5415b318a8cb306120eecb3061a24698c2466c85d2b5))
(k 5 7 0x11527a4e95b0902faec9756bd46b8d75f982fd1d2524e9849237e8a7284c53462acd)))))
(br 126
(k 6 9 0x13eb90f53a58214e7b27d721432366ccc44d3a0d2bb4a8795c955254a166b4430656304cd938a13450d1825dba647090d1918955d9820f59193d8aa8449d134ba468aa559b41)
(br 96
(k 5 7 0x5cb943a572c50b9394da96bd4628c52d61e5dc340d30f868a71ee6344dea9d)
(k 7 10 0x6bc345aaec394f52eae44fceb868a125aa0a547dae62acd0f57b8f51a23dd6a7ba6886a032711729dea27e1b0f21a7a93ed391b2c5c8c57a8f518a5cc559a2d49d22ac50b98ab34d22e4689ae5cad47bb14848b9254c58ab34f63d417572b522ac52123162acd4fbcc2e5ea2fc2eae5ca13ea0cb58a12399a2e68c34256470904d314b9256822e4578c54ba565a1ae7b50c859ae9)))))
(br 160
(br 70
(br 126
(k 7 14 0x1766686554884aec48e12cd4acac0ce658cabf3d61e32e26304a78c93103295a912857f3725c45a1c5f99aa78ac0c5f8bb142bf17ec18c8bb2fe2a304bb89bbc0ad21cc43a647095f891ba582e51d232e2612379aee32d1)
(br 138
(br 121
(k 7 11 0x80b346098ae52264394e2c73d93bbc6086921d8a0cf2728c24ea36297687b38b9266204b91026921cf2c50ad4890e2049534aee7a102c52845d916b90d71025aa3c8725e9a4ca559b1715e29cad34893abd96609720af93a54b92859b21)
(k 6 10 0x7288777b14778953bd4640c9ba2e6b93ceb45afc29290ab462a062e10ead81822e9222e42ad778bf1f64f22ca1315cac114e579524f887778a78180f29f3386947c3e2ecb))
(k 7 13 0x952e479c04908b954ba490829a5e5a3cc308af2e52ee9254609e6ef84b142428bcf4a1314b92268bc05e645d091a3191065a8d162c8412f0995a2e316432d74b342a5d224615e48d2e6162ba6120be4db14d1176304bb68bcc304c54bba642e51213bc51c5c90b3498c0d9645d2112d40a2e72840b164297263037484b59a203334b48b25a6d255771724eef394669235dc85e6f5)))
(br 126
(k 6 9 0x1ea62cc46297666c242a57e66854afccd858ef39613270750f754b16631319a18ad1988c5254e584c8c336061e69ec9dde09f62cf493b35a315)
(k 7 10 0x4bc2454a161fc7b3ac3ba5d8a254c584b345d862cf45dba6123149ea12bb30642e50bf9397618a93c5cef0cb4e893afd5b039880be9f3958a9717665897749e7230d33153ac190bd412a62a8cbf4869a13ec51012556a62b2e7a2ec628d365cf42a8d27ac844bc4cbf56890ab490a1654a5493a16a10792062ec528665b459b15)))
(br 133
(k 5 8 0x17f0340468a62fd42449d7f0d19a93c54314cd9f8cd6893f3451a27ee95a8c50eecb336ab21)
(br 79
(k 6 10 0x2a5d25fc3d0113187bf466c2418a314855fcae1e2545dafc5dba6470d0cb3161a1d2bb72887ba59b2118a19d2a315462457e3149ba2ea126ed166a4315)
(br 70
(k 7 11 0x958a32fc8593a3e202bf3a6470d21a72c2448982254bf80c5495a027291533460b95f6434c518ae987c8440e1e43e2e43dfa808e5848f7254e923e4c6562be4ebf868669234919761305018a90f45487b946290f66ba64377)
(k 7 10 0x42486c7c729eb1719b154843dcbf868a33362b69262848fd4263e8a8bf8690d394cd90d54778f78ba128a8e98690f304e990ad44293a3a4cb2fd5a48d154858a45521668d7242cd508a33a5094546b8fb43dd3215a92722a90b4c8aa3e4365693bec2fe4e304bf45460b94cd9083a56aa917efd95c3eee7b)))))))))))
(br 79
(br 124
(br 95
(br 126
(k 6 9 0x22a72a849d3140fb579189bc0d2ba698c4dcd322b413e89d1eead459d41170b8197687123458a911703958aecdc98b4e163144ac7d2b48d7699)
(br 101
(k 5 7 0x34c4552146a5af504bd1653c55d6141a183c9f66f151219bbd606ad)
(k 7 11 0x475152827d8ef4dc955ad344dd6b3b0f5908f54760622ca318abb3ac9bb4e2a990a0c55d64d4c542e06095246e5849232842f9de53d062aeb25af710922b0b9b875a1715a0c0e86ad12d3ea024b43ea02e54e884884aae979684cd0c84cee2aeb3dc4de2a72c0d5a2133b115426167db4c50676f709dc24999ba17030fb449414a89da1d32424732768746aed8b11)))
(br 90
(k 6 9 0x2ec4789b6289bc75424552ad307589babe2b2f3dda2ad1a248c96a544a91d62c8577072427d82a3177da55761de9b9f48aa544550d21b174ace5a6a3)
(br 98
(k 7 10 0x25e7bab4cb1097e9093455a65abc4b9ee41c3ea1268ab4cb578fd12a4854246c1c46b2d772312e44499c552151890a6651c4499a1290c1d5e0692bc9ec251b1113d848a2a345093f46cf643075dbec4bdf642dfa1639bc549bc25963ec8aa649ba668b8a34f531a093d7dc448a87d90b2d523f4cb0cb91a2e9511765c84484ce44468c34fb43cbd76d3)
(k 6 10 0x4552aa11ea1a29bc552ad314355dd610958e6f1514355e46eb05527a7d4262b0350ab46987da247ab4d5220ee524669838c8e7afd508468488aa84a85fb233ec21b237eb4d2abb))))
(br 93
(br 130
(k 7 11 0x11a50899a35a2405195ac8c5c8fb43c7dc5434909344a24ed32203332029911928b46af2346a1c8788ca1287d6e460e5a6c8446643239d955524234a97dd6e66a72764867e3443451a5498b339182a48d7285ca3643330a912a5ca36433f7dc1c1328d9f8fd335123355b26a8cc054246447da28d3f52a16a3ec641f6aefd26a9fa357297)
(br 136
(k 4 6 0x45df645d213361e8d1a27299a97)
(br 142
(k 5 8 0x11737a8437ad4234b553c8c5a8ada42f5314cd8bc3c172f52d447d7280b3666394f54d67e97)
(br 154
(k 7 12 0x2d45c99a0bab93356b231fa62a330f0a75085c9b56a62bec5c99a9713d8a92e1eb3d142fd142cd919f618b15334fd242f587a644062a9686f456320b98aa7f177d9338790943c2e5164c9a223280c54cf5722a7a834a24a12e6423d52a3d59b171eaa791866a5466ae52e8d)
(k 6 11 0x4558a0ef3ec85ca4848abbcc57a915669237e901202cd314132d190b944b44492f3348e2e26642f5232254879f691c5d8a1bc4ce3e9777c548ca1e91bf51b41)))))
(br 101
(k 6 9 0x20f19041d5e2a83c14336121ea8d41643230cd3452129c3d65e236428b568a122a82a6a7922e68a347aa2a82a2d7248c48d15abcd55f0f)
(k 7 11 0x1af1d12345850d37237ba1e2428b091a0cf64bbddaf050951ef353d88323b37458222ad2865a2860a132a10ef4cab6468b57b3411a9b22e1e11b057b882a468b5791d0fb9fcd4469fb051fa8a91d5a92b82a2c5a84856b3b829f6a323a2868b82bddaeb908327efb519351425ac7511257190336467b5ac15ee1d24fe0a56a6c4d63282a220e687cd62a83bed5ec5))))
(br 93
(br 130
(k 6 8 0x1ca87046d255211aa725da217c43a5499a9dca6304ac8d0e3f48d4b891a3a46b942851b2183a2c47a0e3452f3f)
(br 125
(k 7 10 0x2929546c549084aa362ef527a9791546b9466a2e45d1b1122e6684a98a3149566c5c56c862a22c284893052b177a83e95a5b51b2142456a7b1572d0462a5e25493ba4aaab721063ada02874bd5a254d112b17668d10953692e570958a8f5454e58b91545a1c1a4cd4b98d1b35)
(k 7 13 0x4496c509126f1ca22a5b22af5778cd8ba3c728891a456942cd77a5c4b8cd3d4d12a4e53d88ba54255eaa93444a9a2e54681a55a66a5d2f12a7289529d52688a715a68a3e62a1e2e8d9a884b344f62e4a98a11f56a028d54c544abd4fd0be292629a2874ab968211a3352ed114956d2ee58ec8c4d5ea1f52a19a62c7445bf5a2263153d552050a2c47a562a62cf4256828ebd62f0f)))
(k 7 11 0xc10cd22d172a546b503dbf472c75421ca9b879f6a70957e87ed051d7a8fb0fa9aa2a7ea3aa12828ebd5ca254ef12a82a472b22a828ad254a892a11ddea191a2caa9359f9522ab2108d84a2b414452afb66abc2b5424548f5a8b5415ee23c56a9e1e11541d172122aef08b3be2a8ec8c455530f1154a92354c155ecb)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [127] [115] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
