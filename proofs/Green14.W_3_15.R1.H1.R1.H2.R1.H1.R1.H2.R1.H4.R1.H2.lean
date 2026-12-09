import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2`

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
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR110 : Nat := 0x2000000000000000000000000005000080000000000000000000000
def rootB110 : Nat := 0x2082082000000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([91] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 < x.val ∧ x.val < 110) ∨ x.val ∈ ([121, 115, 103, 97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 133
(br 119
(br 81
(br 114
(br 142
(k 7 11 0x1428d0e64d972810e9aca92286822848525cbba69d42e50226d632910210a6f50aac26d422851162a648c945748b91253e9d29ba09374fd2d0fa3283e9d29b40d0622bd11a2948d9488d5583eaa43ec5532d1)
(br 132
(k 7 10 0xd190d342ad1a1064daed0247d2f4cd04978993166e204ab27463a664b1123222a8fd040fae9a2c65254093726f2588af40b28352932082992c2815e9335c8b31321cce25c871b094c4bd0a21ca59cd327711a4cb8d8a295a329)
(k 7 12 0x94ccc8ca2a9081d5827d22ad194d3c0993ed062a26438c628eb4f609f652154a52ba52d5d96a827d88bfc968c59b88c9bc90a22719154860e8c9f6824456a4441f683151418aa232d0c13eca5321823ea64504a5c44fabd92bac132d196a4a8c821e5f154b440c9468a4a4fc3eb462a99a08812c49927e4287da4839d0d062145d194a1a5e7d4cb4652f5)))
(br 142
(br 94
(br 104
(k 4 6 0x2e49b088a4d6a24c812662a7d132a5)
(k 7 13 0x2654916b192eb0928ae91063e883a15724da12425457491329e89a941d4675fbac419ccb922a4b9065da6c99a1224e8ae940d04749be1fe5cdd432972bf4666617edf8a8999689b24655d3cbf8dcc498a124dc03cdc5152ecfb75a7cc636554468fa4c84b9768a9f49b4086fa14811f5734129e26d6a6fcc67e12f5b2650917e4dad48ca26df96c44215724d8b96f89b5a85fbaca523696a6d32f1))
(br 85
(k 6 10 0x314a107a9d5424687a9a32d4c97c22422686a9286a15d884d3d8a4b51b425a27306fa1502214a193f55e268b3aae42825925abb449720ee50e9f216289692da0a24a1a1237e5a9fa0da2a5)
(br 76
(k 7 11 0x1234dccf1b16a8a99a22a66cdccf3f03eafe82294656883e91232b44972d0f1136689e66626dee31c75b14d1334688cd26d03159f8a0b36363c51120e5287741d8b410cd8a94ad1968f47b92e5488166866ba45abc6660e940b3612444f119a810cea919a5d4fad18a8cd20e3368630d04a1cc47f98e40c446694af10fa7a839bd4ca2a4f152b465a5326698863b465aed)
(br 148
(k 7 13 0x555d9f420cbb3e99aa910ab90e9494ca3eac42850a214f53169a315d28d152408d12066e2a481418a910619dd2814ba942334d3a67e0b929d3d1926e6638cf5a18a7ccc8ca9f3f378a6ccc6299b3f0b240d0d0649478d64e90b926d02cd9b86f1ee1ea99a865a7d1022cb7d094b810b4140ae57e75)
(br 58
(br 166
(k 7 11 0x25a7d4241e572df0f11c57e71936b525a48d374b56b5b282222b537d419f881434f19994137e5a2c44cd7eb90faa521a71ad6423d266968c790881398c725ab96f90d31d76294b578896a128118e78c859a5327e22240ad65b19)
(k 6 11 0x33488a2427e5d9f5021cc9b4293f4dc30cc62250d311c7591ff5538ad4a0955389d2b12823890a74a847882067ea1cb5be37d092b2aa9d28b6693f50ca1c8d371bc4cd3f6fafd0ab9))
(k 6 7 0x4293f345ea1f4733358a8d162548cd9293f4b5ea0dea117eb9428689f44491b689cc5f9a244b356a81))))))
(br 93
(br 85
(k 5 8 0x83226874f096a2483a18892fbd444512eb077494535418f873a1cb512a5)
(br 148
(k 6 10 0x204c519a212814dccc6290a2347895599a05366f0e63b8609f4424a6734685e9d427a34814dd2c204fa0fabd0b6814da5c52896a04304ca4b5027d1112065aa5898816692d7a82a8ea52a061283)
(k 7 11 0x3d50aed2c44193639a347599a810c7294299ce121e32142519669d62aa98d2c295026f4d840c2478b350651097448a611289d2cee31c0a66f5290d49562814d8cd3c48499a81419d462868c24eb12f133e878a94528e7094183e861989d4848a0a227d9788319c7398a343a61222aa29f65e3ad099290d96a0536bd)))
(br 79
(br 94
(k 5 9 0x38cf10f29bc24213314b5065286b4cc8aa5b113ebfc3fc8aa5ae33c57eeb0f225cfab9)
(k 7 11 0x609cc399e2f518ab907d58b345fa46eb05ab44e618a7d7f9d65c8f9668f153ceb11937a46204e33fcf141d8c96a123c64355529443aca5ac959768a538c40ae45cd5682465314cc1067360c243acb98894b2d0789bf4f5c99a2fdd721a68730faff12d60bd45a982eb162cd26690a5ab9b89d42aac53984b509aab1484888b165a445418a9f5fe4b5ea4bcc175931495090ff0fa81a0c54aa8f168cb59a99))
(br 65
(br 163
(k 6 9 0x454bd38c2a5564b54d78a94718a555931495ee0bd3ec366628aa5788434fb5710255cfe2b1317a2f62a6f91537ca5558851a2df71c244b4a6d150214a4ccb5e2cd)
(br 159
(k 5 8 0xcd3fc689114557a1f32d4552166a042f65a90b8c7fa62849a24854aab)
(k 7 11 0x14b4511f4a6973124a94a631514a4a4ab8988158d9b2114b9894f50ca2a8757156399034b94c242f68aab8669ea3d4cd68d5e863b46687fd356a811115a9d43c902a50f198a127a99a205fe991e29883ea65febda5cb4528a5788f18983b9a273848469323a9cc96bc4296524c92d4a426653153aa059a22a769d43b87ccb51540a641d532458b1294b240ca44b5e24543e94b2940af5ff33)))
(k 7 12 0x4646fa1aaac85150f15e92d2333317af121a5ec55724cc76c8488cb490a144c98edf172638b95ec55373110d998a5c355518a99d76424c5e226c639f4b90fa4cd4b98af62b130a69bf3186a4a283234c5252ba6f9e32d88892c4478d0642166204fabd8abac3e9724d8b90a6c7282e3378b9a593309f4b9b8711125310e759dd5709052c86b248481a0878c8478c669acd))))))
(br 93
(br 137
(br 85
(k 6 9 0x12506996d5c4961296820c842a941445172dabb5c8488f24ca1a5e5a10b0911eb59fbac3b9061bc7725c83848444c28925e5a0c325444e9111449063ba5b572428ea224c52174cfd16a5)
(br 75
(k 7 11 0xf11832114a76cb50914a2056b1129e15a8b4b4c1998a584ca4a1aa6a79214b529a5886ccc3cbc460c843e8d22d50252cb6af1711d5aa2a8489b908c125278985534465a17d261eb293c4848cd96d4c2ae8b30486cfe4296a1311419d41032d4d89b1e288a0d4a42474cc474a044a50d96c44a2b04fabd)
(br 65
(k 7 11 0x5ec54509361e54b2d2328483ca962e26ca55ed144b6ae9fa3c50888cfc4fe4298a5a752f5370d0b1668889314cdd2752f53615d459d498a3a1765b172f54af124a888a91b92550d0753e660faa12962869e9b21296933167aaabab4ac34b3ca95be455454cc52a668aa2cc115226cf51ea7d5091152cb6af29)
(k 7 11 0x812f5295292950886af475214811dd361b4792b492aa44b64a5aa124307d5e8969f509948cd1e21a9b21a3c54a3c55223cec3c5523c54b171825889b35d5a5489b1365695c9091c7752ca5174b0206128d94878a52a5458f52b4a9478811b53b10dabca5366f))))
(br 65
(br 102
(k 6 9 0x2945894a8113f90a622965af1192468f1588f152cec8a8b1868a6aaa45c847488b346871d4b5e27508a9eb3f22c4dc956222cd156878a427ca2c92a054b29)
(br 116
(k 7 10 0x3b4750eaad2c492a66bd4c43c57a4fc77396521cb214fd5658c732524fd7a9b988f154c4a476d864278c449088b94b9676a509b5e8ad4788ca5692af42c2bda2a950255c249989899519478549633386872c8509559332c4a124299a9652d7)
(k 7 11 0x12903bd15427312950b5c2883bd14d794873559e272a94508bd1da3a902a1399296b85696a692042634b1f8be754d896a4a22f21a2a048ca12509022062258472d1488b5e432908a459316fbc54a791e2494e59493f4ce1a988a7d145167e459cb2929a88a528c9438ebc54a1cb293c5ea4cc99a3c396670d2666093372ca5aeb1)))
(br 73
(k 7 11 0x3acd7136791d69716a31d29508ab398ad10d1beaba3dcdd62d50d2845a9430f4d92943c72aadaf212523969a988b54c61e1c47d7a894a6dd64cd0f6bac4204bda2a66878ab157154cd0f6b9314bc87cec4bccdd621e8f20447902bd1ae348ad284891dce6ab84ba41e2896288926c26c89a6be56a344f10da68ca48ba52f95683ca1e9b2b4879f562cd)
(br 57
(br 102
(k 6 10 0x14378ab4206825651d2374d2c74590890a3b432428eba5e2890fa9f282242409f32f4ae9a1be7625a98d34469032925a3a61f3ba9881234b390dab9bc648ea4969a94d2ca6c3e669b)
(br 116
(k 6 9 0x2942b54a8b14511f4ad4384aad4a891314bd3b2f6122b4a199a3c204b64ed4b2770fa985a942ed16a509d4810ee1dd0272a9442492b969687af6669b)
(k 7 10 0x1d60eea184a7c568e575a128f18a54884a35422842ae8689528849cb4b4d8514ee40a7c1ddae52a2c5154a2b47755a34bb21088c26963b4752054223ca1bad3e1bc29c3c15a4491e86224a74b52895d353b4cc14a8137cbc494c909eed446764bd2d4c43e64a98cce9a2cf3394d2d3679)))
(br 153
(k 7 12 0x252204f144a943c4a7ca50f52a2c5887d2259a9f0b175840ba4ad0e5a5ac5ae8f03aa526d0f28137872a045e9628f22c4c5254369a3aa521d51e79a58cd1e2e987a6c8c8c5908b13361a162eb18acd2962e30445536b119aad3144c4e94d95aa5948409e32f0fa4087d1e48152ba57a97)
(k 6 10 0x549f4ad07952952891029f0f53348ba52a535e961214c54af187844512a53a5568b08d19a71117529e55a3ac8bb351219a63a52c53ea5c6b897758f21f4d73ad628f))))))
(br 117
(br 57
(br 100
(k 7 11 0x4a4b0c9492c44728752369911f17153297a87946d4b88941515371674b50e132f212296a0b95458c8968549334398a3c286b34c94350ca5eaf7129a29315044cca5eacd28a2c34316192d2d4922f453c9072c250d0e5238d292aeab21)
(br 94
(k 6 10 0xd72b492b944b859b9484b5d324f95a790f24455a445096b909445cb2f11d50d2584a1af725237d450794bcce3a22460a6e4a4744dc9612e9)
(br 102
(k 6 7 0x22a90d54928f59888ad5682991e28c8ad0f1a1c3e42a523249536116a924240a74629ea996bca426d6a11a8954890861a09d55a3c4a1c854a21aa1bc5311124d8d756d05331d)
(k 7 9 0x11525e9089d74ca4a1a83111210eee99482053b29212996b845509a0a641c51a40941133aca053329728a12aca520ef7081528e54cba63ac5246839ea444749424dca4889374be127aa65ae1371109ba3537291419292f52e2294a65cac1))))
(br 73
(br 75
(k 6 8 0x1cb452272d29ab0cc43363a37c8cc24f255e533b10f1032d6691d2330f23b0974cdc56945274629eb296492972cbc5e9198e95517b135699333)
(k 7 12 0x9f8b9299ea27cbd4d8c97184da0466a74a3b8e4a54c4a68b334fe3246d294b41e27996d1c172533ca523dd1f3bb996c51c6fcfe42325ee51c3a93a549173b74896a7f1d32492a7e8b89aac9f89fc852d1d329a4947929474fe630f08ca12c99783c58a8b2748ac25d2262456829921a8aac4c9276494e98b8b52a481a693116af14cc74369613a502548d786ca59b37))
(br 89
(br 69
(k 7 11 0xa0bdccd28a3c65a44663470e987a3a6495a434cd4a6af3f242396523242ae4a94dccca4c466d944a592f77a84cc3c4cc749495632b257e2832d28288c955b4314aaea4aab8436235d19a5fc94ca242ab19272a5cad27ebfa0855e326f1ca56aacbf15278c3dd33b1928e915588f16690dac929474529ae264a58eda494ae494a328ab95d337)
(br 75
(k 6 9 0x12d3944765a7b92f445ca7d252878793962a21c889f4aba5f4196a641eb4d879921ee2f65b4d8ec5c2658a25e9964894a5e851f51110b312057b09)
(k 7 12 0x19d824ea6c50466a96a3c94434d8334de434f8cd33a042843d5ae4b529495ca99609528704f4c925264f23c53a3d43eb95528f14a4c84ca6cbe4953144d213789b358509bc5090d4d91f2511e7bc24929ee4753186a649e1569b23c4793f170d70923a6494a4852f4f9bc8622a7ba649b13a25e21afdc678a7cce85)))
(br 113
(k 7 11 0x4eb148f0ce9f22a90a5a0eab5264c58e9ca0fb094b494a772164a5c308e55492d3952e294a91929d9292f1928ecec28643476f89097f4312e5fcec89a425fd1e127b10e58a524c842ca49964867494c12d57a9b1474fe2627e991929d5f91118b1d13aad12ee51364bb2642ab)
(br 41
(br 69
(br 161
(k 7 10 0x4852921c314b94691d32512ab1923a5be7899a9d08aca5ae72846afe3a3d592a908990855c8487bc58a66a94669923a4e243d1d324ca58472ca472c358a3dd1e43cd732466c7512991624b43ac56824752d7892d496223343aae4f114a9faae42ad)
(k 7 10 0x2ac8acc455cfc2662a2c4e95499a334585ae7295ae99b8c929a4e9d49898a748f186a657e2654d2b4c94bccca68cd5348aa8ae99b94958411a52c85d288d567e4948690d4c557110a52b4f74d18a454e586a668f23))
(k 7 11 0xa51caa90bd978e50bd56c26863245eab666970812a464b364a252d71d4c96f8e5125948eac999a743dd1e21c8f5a8d732447b95521dca93c45fb7d3a15a649cb434baac4ca6624b23434998e9929e2669be9d25d021ae729724e899b9583291310eb295059a296e560a64da3944451533867448613c50eb50ad99a5d7a9b))
(br 33
(br 69
(k 6 11 0x11256cdc3aa52bf26e3257e6b19a434cd9b8755fa6c8698a74a82949459b93f358b90b24e9524fafc52956892b6860f1b1cc44f9cb0d3a537231e2252a52a63a6b84fdbe66a74a96495b13)
(k 7 12 0x205424ec94df042a94a12a49d9289d84864d2dbf13129378ad32430b96969188d5fccc214893785a9bed7394ad43aac326961ca4094b575455ea144097ac1918334f73a8e59485fc8cf75ea1472b06661ee5fa1464c4e121934b10d3aa521d57f336f91347443ac4a51414c4f14359a750a0a93231e33326689cc50a5051144af56a9b))
(k 7 11 0x494df10e94a849497aa5129929be9d22264a522b4c95492952832912c14ca2c6b9ca648da2157a49460b5c4dd4949582e510ac927842d0464c9421d62b5086b95829912f3dd0a3956abd2d9372b4c945a6c13ad71191dd3ac9948975e89497ac94d8d7324424f63725d5621a2fde2992ac504b274ab455b5c9492550d3f55b251713)))))))
(br 113
(br 111
(k 7 10 0x15b1308327c90b266253d3f16b212c63a9b23a4a51da292f23b1396a36a503a8794fcb6220bd96ab49f7885eab49f8a84da149f8692948196a5e3ab912d8f947928c1172569d525232326aa85155949924fb16422b4c989897081305313ea6495a757f09)
(k 7 11 0x90d34948ea7d0753e93652ad426cb99097f090948698ebd57e89a6421e12132bf7a9212c5361eae532425309728aac25928ec84e71b12d4544dce7095692572825aad789caa51a2b922a92bd65e0ad68c744b89b68ae4286aba84e62ae730eac514339b952f0990a26c7))
(br 89
(br 69
(br 114
(k 5 9 0x11143c60925a0a234b21ee904cbd4a7c7682f70a6d3d72426228e99252c84b1)
(br 92
(k 6 10 0x19b2d22321454296122ab114a44a51162d369e76c3c2a4d2588a9529490cd4096252d3cf52c8cd3ac74528a59089d668ed2a448511a7a961ed7)
(br 136
(k 6 10 0x4cc3c42b241d5363e8ad969e3130b12369fa65371d0749cd3217f0f4e87356c244c95ad7236788aca1c92c8478c4d8ea5)
(br 48
(k 7 9 0xf544cd726c6691d3248d9d536b107ab24fa252c94759aa90629ce1243d1d3253630494b25ea6ba647a889a64c94d9ae4a49091ba0b24b166ab4425216389fa36cd1ee78a42c78e84c5ee57642c7878898479dc84909e2cd569aea5)
(k 7 11 0xf5a1cb448676c70f1a19293c6770f1295f878cb51d4a5ea3c54a4b452c851d0f1a7ca59a247614a456bc5373f2ae15252c852d7b8a1bc61e31d0d14a26ccd8a9eb291325886952bc67e121abb2452e8ec7094b26863269e19b0d31cf1a3bdc4ee5214b4d78c3c7a929a1831d4b2119b1da6cff2a4b0cd96aaa4c4215830918258bd61e3349911b78a9466ac63a305ae334f51366ba644250ac12c59369)))))
(br 99
(k 7 11 0x10243decaba5e7319b1b0f564852bd5ca26c978e9f42a49d10ea17a89d668509d51d0e63c99ac94d8ad43c8dc754b250ea4e94a284ad294c2102a12b62a26c40a759a1d52e10225e9b3aa8492a9a88a3a21dcaa50a14450ead39c243a89b296422b44994b4d9d4ab7b8a515252c3cad43bb4328849cc87568f7060c9626326634b14b7b9cd3699)
(br 75
(br 165
(k 6 9 0x334b91ea66ab44b4f54c92d7689f1d4ad84d548c936668aa9d4c5849310e640cb45065a84ca5eac91378ca4229b09989172643a98b0994c3c4b5297a899132c925288af612e5)
(k 7 10 0x3957266d3cbf2b41cb293c5323ebd4408cd3a8811d4c906142902bd848b97690c9f896ab4849eac91eae5a187ab965ef71ea3b572334b93d45cbb43a6a6a7aaf09218bd19a8ea1298ba474c4424298d3d721f59a7a9312b4f584d0ce70f))
(br 123
(k 7 12 0x23c9310f4b1364b484ca484933312532543c3c5494f42c743d51ec909b8e894a65257ab944e89d24c72a1c3950a66a6e366710226c49a122c64acd3c852a0c87549311ea8e8a5a6cab92984309024955643d1d5cc2447545928ab908c129662ed4290c98a46569093d52d14a4ccc61e4bd433344c51e26652f5648f5728a9a9f1b13292c8e3a73)
(k 7 10 0x274931ca87064afd0a9b136cd1ca32444612e513a4d932d73c8849eac91364e932d70a5a093252612e597856a846b9ca9d0e5609929b9089d1729b669cc40925206523d4a535c9b0c5a6a4a5352594b353a335e2136bf13721336364a5254c494a4a98c243c9ca264a184ab28714a4d93b2113ae9040ae5363c54a3e5294eb34e70f)))))
(br 73
(br 111
(br 137
(k 6 8 0x54ca6862f67e9990c2b49d218ad45afc3366654ccd5690d5554521acd6489918e868b1264ad94b363a97)
(br 107
(k 4 6 0x13113a55a1b5513a869e496845c552da1a6729)
(k 7 11 0x16a8327c63c3c4e90ac9055b456b1d1925e9a209d4d8bd43d1c568e95597f3b92864a843b97e4da64628ee4d97e9d989292049d224bf3445f9122f5a256a1c4495a689ce8709119998999887525e98a643a63b3baa864d84b1192588b57ccc4f210d44c74ad0998e95a26592bf20e7e1434c45a9323ad563b1b31da215b430e956a5c4c89d265923a55abf0a9206862a48199a0c98c3e52cd)))
(br 99
(k 7 12 0x2622864b0f13b92b9484839a2a0e6754bc26563d509648990a184a5dcb2f09711287094cacd1509ce120e6a12753612f1d43ce52e6879d573210689d443895a84e72584868aa468873a0a4aa17a8e529b0f5c8aeb94ab07d4c69a51e4b0f4dbdc0fa752f4994444cc74c94b889314c955c4c3165229af9878929a2a98e90d274ea24a9b6483ea1a890738a8851d6621d61a9b0e24490f3bb1532cd)
(br 123
(br 102
(k 6 10 0x1930d29b19232869d31d2863ca272d075324995f90621a755ccc450532435632517e56843d36992b4b136883548929d2831f43aae503292621d6528ca5a4c5297aa4ad1)
(k 7 11 0x9f16ad10f15ec743252e21917130c228440ad52e23c9d15a8717a68a6d0a2b4bd344e70914192a5a98a5228a2665a8123cab23296a631b026503434b90a54ca59249476cb42a5cb2968bd421f09434909e298a831d428f125c56a148e8f1568854baf68a4a496b45ea2831d345cab9))
(br 135
(k 7 12 0x1aeb108127425d02878494323692ac48d93b31262f17a93625a525598ad0c8acc478a1276915424ed88d5572bf03caab4329a2e343aac6d29849296b9115348a9f52910a214ea88a5309292a1a9b175cc8418a9d18443a5c2ab11629ce1213ac539494c55722524e9cc45572a96bba4089a1c761229b195891978821d4da1d5421e873f908730ee9d46c45df24cbc4b99884ceaa62d35251324eba652cd)
(br 141
(k 7 9 0x2a4c92aa16dca2a5932f056c2464a6c68ae4b60d139c249b0ad39516b955c843e84fd0aab5c82390f55568f564afc5889b338ea12c44936689cc3b99d320992f83e4e2d123d0d5a08eaaab49b276a7afd92cd)
(br 75
(k 7 11 0x17e72a64274813c57e6908196a4254d11569ca871024e83ac451d22290b958a4bd135e8bf3d513649f4848ab2f63a0b271569cab92121d54d5a856ca4568758ed35161032d475291034125f3123af14cb34112c5358e923a949a5fe2049d0c52f4d6749cc4a57e74bfc266aa264e98e89964c4cfa15b2919256c5c908e22d5e2409d4b48f125a659a25656a3b1718a1665656ca456af57333)
(k 7 10 0x1722a652d71d2ff14f23aff047abb5d9a09d3a95acd2e4d774cdc2647527913162ff3e89d27cad24ac96687527cad5cafc1293251da1b366e15a870ad5cc4d56454f123a50d5ab9132948ada6b342663a334b9223133a9924f0c27899a899dc55432a2b4356a1d7f3f)))))))
(br 85
(br 137
(k 6 9 0xc924a1dd5a26592c7252909119686926d929719214b1d1d4c92b58e184e97b91d32456a1c344ea3c5063455aa50a98e88ec54ea56ae67e8b)
(br 57
(k 7 12 0x569aedf09731d5a6b8a0a531b49484c45cb4b1ca53cd111aad143a7b94c911d506aa39652d78d85c94b230d75cd0dbe4742b63e11a72a84ada1c24ab92311268d0e3a1425d50d5a72a958f21035e8715484a1aaa52c25bee92564267620c9b98872ae464bd4988c596a8b1d2692b3d4b91ca9b142ad20e52204c71645057a28289284b31d2b4e520d4af7)
(k 7 10 0x17f1d0bf8e9d43c50ead040b95722945688172ae5d243a5c448ad43b1c0eab9052c851574b5d163c50edf17e1d2ff18a21d5aa515a5f8752b5d2b99f8569ca876385095aa5152484bf4288745ae490b5dbe2627aa1c3a5315a8613964a9b7bc8c3c4da4295213136a6c42a94d76f8d72951683)))
(br 57
(br 102
(k 7 12 0x23490a62f9262485d2a511d46868cc440ba54a2624520521435933b192184d1528611ae513451a3a483324d740ca4277555663a4c59221a1d33390a2c5c9b45ca0455636d19495d3c4294c25cc843a57281232294b998b469a1a2b908dc8d375c9ac7d0c240b5c2066690ba6827525a949254b529b091d4b48ec35e21f5a2296c746c8dc8ca694d6bccc8dd4e624b515424df4cc4963af72626bc6e8299)
(br 116
(k 5 6 0x1da266d739652c11294766625dee495294c61ebd)
(br 123
(k 7 10 0x474a515a8794a2b5da2e487a56a51a2ada6944285064961e8e95a205cb2910d4c5721f5090c325509411ca7aca43b5432524a5297331689d498a1248e3a475ca2523964af51ea928eb31688f539582992664764614599c652547909474e53ea1abd)
(br 144
(k 6 9 0x267592ab7118e5cd041726bcceb24cee27909725e959e6c653d0f1a2c7918aac251d4c4d799d346894a0fa29481508c9496636323a64cccf33b246474a523a84d54e518272b5e6729)
(k 7 12 0x31c971322d57b231926bccc3e6c6424993c5be8d8d721a60b266624a2965b1115aed2124952d88b24569ca4c47d4b44b4d2ed1f8ad43cd728d34262d176992565314b6227507da7883928c9182d73966620e13291154a452cb5fe6b92d496123246898e7598a669679)))))
(br 65
(br 69
(k 7 10 0x14d3a49f8bf3a666ff1825296229b3348cf7989ae22a66a04e508166bdc8a99b2374ca42969a266752d499919475559fb35d2f10889d56a53472ca582454f10eacd5886f9e28a9a478c74789be8acc48ab35330d)
(k 7 12 0xe99987498498c5485334b7290b5525d23a662f10cd19a81948853361a0ea36ad4d178bdc36866a14889114867e99a62b53061a44c4c94d2656b31788529e502df10e434cd3a90914252b7c7d4090d4c4304fb1325a184f12069a4fc425034b88afc95a7e1d4610c2609948199ba57a97))
(br 137
(k 7 11 0xbd8e95a43086b2696df050ab47ca1a9087996b2696c723a56992102df0da408ca52cce524390921adf204ea4b464d2c4b6af335ea5c748bf1d255d6252ca4998e92325cbf17f1d13f9190d5f94cea132e95693f081949334b0bf92ccc8e93286b7d928b)
(br 145
(br 33
(k 6 9 0xc72fd2d1824299c4a61e10285335ee3358f2519a1822f50b31879317b8a163b448a9e25e99a8787aa3a98bc5eeb52ce4f9ca4fd923fcf119a789d457652c99889f394c98683aafc998ad9fb35d28b)
(k 7 13 0xf53344a5254eb5c4e90b3109d92ba45685e96dcaf71424c5a24c532c7282a690d3a65221a74c7532568f54c5114948e9ea66a65928b1e23a5251d2c10cd92a74b62e4f111d4959ae911a4f836b34f13acc5ee474cd09972c34265923c4cd3acc58e3fcf71fe7d1924ccbf52d2130a2a4559b550753099a27c75788619290f88cc44f99272c348a9e24cd3f66ba51653))
(br 41
(br 75
(k 5 8 0x11d2b4c9040b048eac4ad8a8e952ca47b8815f8ad475d2bd)
(k 7 13 0x98afccd2622f529609e2e90752b50f3969678840c94752d59af71251d45551b293690d3043a9ae9d40b7c4a4754e8cd369554c4728ea4cc34f2434cd9b898bdccd87b1c5f84861a98d34e91cb2541e96131a6a0e1964b4b0eabf0ea4c872d2d0f2fe52e9308b10e95c95a58ca45f9d2998a85696a529313fceb4d3a5e220f4b0d74951da6cdc474ea64afd9a8b))
(br 95
(k 5 7 0x9f1932906fca4da2e531688e91726b459d45a88dcc50abd)
(k 7 11 0x1af213dce929acd29a929257b919495bf4b1625359b37232424cd929194a5d30f26e3dc78ba61e3a52e670813964a35d55394279be66c945ac769a52c97137a6c75151bf253a8df182d111eaa915989ae35d0f395d28b94d644b81924f45d2c979094b43c977b8ed43c9716a4c4f152d352909763992753c8c90f2a508da1a9bb5d167526e86a059b2d))))))))))))))
(br 117
(br 89
(br 139
(br 79
(k 6 10 0x7358b0496a1e4bcbc71c3410a52d343069aabc76762965a274e32e65f190ee34d2fa288f38e2a2828acbdeb3119a275a62949d0dab98c89d23d5a304cd7a9c725)
(k 7 11 0x5044bcc45064a1eb53989054a4a59b9cd0d182568793dcb164a3c86a62534e915252c64f5085a6b8e3a514a53d55a46d933f0932969ba3c7aa5d921cdaf2f24a52d53a4a624b515243250f1568f17acc494aae74a4a23d291e2a5a6c66b60f1a6a2a92877829ce6f0f))
(br 135
(k 7 11 0x12d4a49fcc452a5a98d0c14b29465d33725a4dcf19885fba53194a644bd2da4a3229ad79892d23c82a7482a431b17a82ae497a62969192b64273a19053a4979d2ad2fcaca5e3960a749ce6f0912da492f14b214fe32465154166eed17e74864a84c1445ca414bd17a94cc44d95aa129a4c97a94b06925ccaa8f252d6caa8f2528b9acd0e4325)
(br 151
(br 114
(k 6 8 0x52a1447b8d371c68c9297a9f44a5419ba02505297aa646497a28294bd5332524a8c84e9729491e97a1847ab43ba32569ce6f09)
(k 7 13 0x2628ca7c2a5da34ca94cab423e26132f542442bb6622a4858cb24968669526fa0a13012028c9297a896bd5053794d5051b2828dcb52923696c0435e53054c9da1ea82b5c415af19848649af4b0c92b4fe426de3264ebf0e34f88f569aed392d240d31bd722e5c7059282e53e398c36717f438493f295db21))
(br 159
(k 6 9 0x28a2a60a475054c9da5d2523c4ed8ed9476a030d10247a260e5b0acb059b8829c7013d4fa405311459ba62e92235d0e544e0a809eb414cc9c4a68644d310e53250a47c655627c7ac74ad6997ef7)
(br 95
(k 7 11 0x1324da1486a2c4153a7f1211da4c97aad242212972928b1457aa6652c9a190d0f33111ba48989d61b25a3bdc96a2a4a43a62a8dd96921d4d74061b371523050a1eb494e921524fa3246495a8f27c2052182a764a2026b1dc7a847bd64b4923a808776bc353327)
(k 7 8 0x529750d21b310e556cdc80a623966e4164b270e9a0a4a869494dd2520292a6f41729492b450deac9286466821531d1569992b95ee8f13a5ca1a099a1cc5257b8829ea7d1ea3d4df250e5525a6101729e55a11f497aa664e9f))))))
(br 114
(br 113
(k 7 14 0x49c286b282cdc8b8b193a3c929258ba7c9b890a14a9838b193cfc4ca1296a5223a9958bfc628c1508509524153a5291f671424e946465533f1a69f3e87f4fc889dc8aa7d3227e4a40525465295a8498e72128325283194de2f2f)
(br 107
(k 7 11 0xd3056ba5a7370d39988ca4b414ce2e4cc74a0ad3938531d2829cc496b2465d2d39ba3c9193b4cd4b49896a6717153a0a67273989d20a8f0ef0d69a7c15a8b24e763a474b4e6e0c2429ec749cc2e47374a0a8ba1c3c0a68f5d84fccc4fd0ce621c2a4b52649e8f1ea9f698297418cc5c69a7d272f)
(br 131
(br 105
(k 6 10 0x934fc829dc4b916530bd2c9d24bc8b92f4c9fcff35ab49291797915475fe14c909172663a6b9fa8474a5e282e93a91149449ede97a7f4143888a3a92a7f4b23ae94bd3213f97d04294d645cce0a8f)
(k 7 12 0x35a2ca5a6c9f9162748f27e9b22e665313211f27a08ff9d88ed2ce99b8979d50527c8b23a96a5e9908f52e3a96a5eb5a181dd1e7f93f4b4de667323a2ee5a2647d2a617c409ae7ea108b29ae49b12fa5a6e77a089f92a8c1254651127cccff15b5862f2f25a8e93256c90a5b614362e5acfe961ff2d4bd2e93))
(k 7 10 0x14cac96274961304b1414e9999cca6925aca5e4750174b4c5593f1ee8b2984fcbc949418ca4af725e2c49996a4b0f39d0c48d3e48e7e4852d1325ec961e26694c3491a52e97f87323a8a8a6a931d14729a5bfe6e9b))))
(br 94
(br 95
(br 81
(k 7 12 0x444554c445ae48da1a71972409f44c9be848b5494dfa982d4e214c6b409d4674584cc9c40933373b83aa1438a34328ce990e9a096a849be819fc743b96a84884cdd170113f42871cfd3237c1de12852629ba2caa21291a14424d6814db243b86b3c4e33897206ba1bfcb938cfa9f)
(br 77
(k 7 10 0x651d623532024fd921e29f54c4a50d3c53284cfc86850f12193e18486a0288a14f19f8531124290ea6b51e26b992103153c4ea17285454f11323dd0d468d7408ea539989bb2443101574c28a94e461e275326268b)
(br 69
(k 7 12 0x1071ee27cd727a7f4310da3a6e3fd3f0d23255337358ad15a2a89927ca93497243a1c8c548d78388ea4ae99b86fa1b474de460ea6baac4bab45155d3092e8a91d2b5e299121388d64951d268d794a7ea9a194ca988ac953110749553212670da392d4366e19299192a92b67f132623c53e2529bb5d324050d1af070ca5cc9552d3)
(k 6 9 0x4dcfe3ba7e9916a9f0d71f46ba1d321331d4052e4353ed32666f87bd4d1315ad34b886b4ce34f9ec849beab))))
(br 77
(br 159
(k 7 10 0x2528ead48496a25305446ba4f1019b909576461030560891a269bd75160ff74c056a611d289887a1d6af111126f1d83921476262ab2f44d05486024bd1327c519c689ad6622d5012469f86a1491a1e89a0ebb)
(k 6 9 0x1231cc6493c9b9014264648e427726e7b9d23b81d57278d0e424dc92c84e9a9c3c8e93748c84a14ee3dc94a6691ba51611d9ba8ce9a98f74061aff10d42a962150d2e4d7919262e2f743cd7399c69f))
(br 113
(k 6 11 0x1170ab202a520a993f9054987d51cfc518414fa99648992d6021e31756cbcff23a64826662f156b7c20adf919174bda69f)
(br 107
(k 6 10 0x8b484732969ba4c4c94a82b4c1a687529324dcb949cbc3a66e486869884be03494c4ee5254311649cdd124c4e94855b0f08b15a9392899988b9898a92661adf12324cd344854a4c569cd729f)
(k 7 12 0x2245c9e2ad0ad3f87f749dc152932ad1224cab5697c4dcb9448ee0ee2fbc55b2f1722ed122e4ee1233b92325cd6f156b7c1173f8988b0fe4fcff45a9499116972993f3fc548f74b97cc51e28888e25cd6515d2ad0856488bcbcff4b93e7d0e95693eb94981967f412e5461f51d25b011264583fbc4ff35ab5a707)))))
(br 134
(br 79
(k 7 12 0xf70857f9be132ff3dce69b0999bc973993f25d2651c1c9194b48c41d37333986fd2d261dc8969b5c93a7e1ec92a22a6a0a4c9ac222755a9714748ebdd474fd329b9993b1db3f0b53b4f61daff3dd3f35d0d4649d3f0b593dcda6bf17ee3)
(br 107
(k 6 9 0x24cd3126898a8c4c60ba4b199876a0a9d1daa969a3c8989b999a61da43b4d521a6a92749951cee11529a27471a73745afc274a92666226e6624e8edf)
(br 93
(k 5 8 0x4fca927e27ea915228b05509dc514ee9fa6dbf1313347a7f07)
(br 128
(k 6 7 0x23c899dce31115a8749dd3224e8eba66ebf0b517e998e8992d622ff1054751620b3f899c651c51a2671cfd7edf)
(k 7 12 0x839c73f37c518ab1daa33b853146589ec889951545afc3b82667e896f8a1204c11d289b4d1e1524ba2c47a867318a9327e9295245875264eea309fad51750b4e0e3fcdf49c5a9bf3f051cfd8a77718429be7722c4c96a6fb353613b4a47551ad451a64789624a4994fc96a903aad5462355227ea34c9dc25d6a588b154844a8c9b8e91967ea90d2748ca992584b9e2b5222336a278a64b13aa2d7f1d)))))
(br 139
(br 113
(k 5 8 0x105494df0b14787f6998b1d0472252641556292a139b240e6f541592a90e625cd625f31495a69f)
(br 137
(k 6 9 0x8eba67eab08f37e3a252df6b85f23d2f37d92930936b8a52c292a84ee25c92aad1ebb1ae35c7bb25265d9a6a915d2b68241c2a4f18eba67e35d454fdbe8b)
(k 7 12 0x14c73182264c1879924155293025ca947aeca63249f398734bc13d424dd8b3f1925d9528f27d2647435916ad69c1c1528f22ca6296a4c54464e95a890bb4e99289f43deb53398a9a9a74c3c94b7c4bd3782a4a4bd0f7a8f541e2a811ea43c8b8aaa43a53a52d1e455729f4993749531153a49253a66f0f1532f1054ea7da6d7)))
(br 144
(br 79
(k 6 11 0x1532e4879cc2169a828754944e9e25cd6c4e97343518a2a4a1f60a9d3c5a6bf09334cb7a0b2f0d392c9d3a5cb5c296669291509b99a4b532824cd16f13a839d145064a99ae60b0724a8389fc15bee3)
(k 7 12 0xdf176648de0ef05999053264b071bee3076a74e6558876987749b5c06b9fc14519a6ed44905495eebf1be0c574d345cc161e246df899014c4454f343246a18789d6273f123a1c3c898c541686748a1c3cad92bdd7e0f289afc2ad26df2762a49d296870f6b8628f169cfc4a48d89d2e4f1a39d4d72b68245555535292030599afe0e8b))
(k 7 11 0x1372370738c83a5e5dc4c12f46e8abf4c8bf11b4c8856fb8d92236997acc45f83ebd5925dca42fc3d65e8f76a5220f414a68a48c56cdc69c1c47d0ce3a68bf41ce311ebb0fac90d3999be1ac8f26e699c67da0c060b1928689850a8c9313223d6ad38391350ca1a4665227413a4194a6d04b274aac4c4ca20a77194329ac7da086574a8c4c9024f9161547d47b4d7f1d)))))))
(br 113
(br 111
(br 127
(k 5 7 0x13f64c345593f41af43252b2d8c94ae472f1f268ac4549a220d7b13)
(br 128
(k 6 9 0x27e8309963a8c282c751a1c4f8aa9d58e68c243b93e4fd090b59fc75a20979fc744fcea5cd333163a6c28b274c50e89844cb52751a0a24f4113f51c742ad4643cb5a2a5)
(k 7 11 0xa94345094a4d93b1ccb944e56495314f843d052956b1c27e221418acc53258a0ad10c756846d3f68933314d8832b456c4c20d7a0fe42ab52d68cc54a18e7b18ea30a35ea0c689152958e5eab4628bd98a7d7217aa315a9727c16ad19fa6c44d7a44da2a58ebc446d6a639922b52b0851e55a28d0731528a12748510e4ec9420d46a541612f9)))
(br 105
(br 127
(k 6 9 0xad4044756b0d04fc55322629f1275fc75015aaf4213234b53e4b602f92aa8ea5e84897a15fa4be2ad12529692d3f468c4562277412d48ab443b25a5062a9f20e86cfe5ee5)
(br 122
(k 7 10 0x4143f4fb132263e57f370bf415665490563929505cb1f0c73e6261494cacc80be57f2704cd244cab56650423682ad6384cd244ccfd3e456567c8f94a4174a23a89d28450acd0f4125249d15a0a65cb2f)
(k 7 11 0x3c4fda391780893a0c4189720e56fd127a7890a5b073f67f013ec4c24f212fe3a1031731ce54c8bf20a39c7dfa10a4ddcaa124eb57cc2412595c9d064f84b65f2772895acc5091e4be5656b1c3a91f4967682a7c9ba3e84b95fa0ad89b1cf915a8ea640ff2d56a3b1715594a324fc9f2b65a8eb45e2a520a9798e2b5a24152972852b1ca285ed151556a3b170ad5e94a8eb45e2b9)))
(br 99
(br 122
(k 7 10 0x78c7c3e89f252a69bc1f4df099f81d47d84a5e3ea307ecdc9728e3e075a0bf67f1313f10f5d2d8a522a751432915d93a1cde14daea56a5252c908793be64a10e4796c58d1e6f237378bcbc11f498b8929c49593e4acc2a52564fae4c92861305)
(br 120
(k 6 10 0xb9252204ea2032f43a942f51d5c9130a2a5a7356a032f52c5c4383cab5011471d52a644bc8ecfd36475724fc8093e56cb54ad1)
(br 128
(k 6 9 0x97a644ca2ea527e82a431d096aa65e1ac4ca8c51a9468a6e7f131462650e394bd292870e69925ad145d4b270c92648989993d94ea28dca44d4b09)
(k 7 11 0x2b4e54dc3455b1f14a8491f72888ae53ea313e345724dc93d252b4c4569ca9915a546ba95c954b2f111035a5e7f413a85754a6b26d5b13282929724ae260e69f12f3f142344a139895a852f1f84c144851b9789ba14979f92f27d4a4bce593893a949b3262626425e26a53249b92726e32d2e871ce3ee513739a7e12f9))))
(br 141
(k 7 12 0x729f27881ca8f39c5deab12124fe0215a8eae5e3210fe294b99f8730509674f9b9fe2e1cb093d63f051f2648b32f60212d45df2ad1f29f81fd7b4d4162f010e693b954a39572146c94fce53e44a5ca4dca2d8423ce74964c5deb2f0f9849720a34c84394699a4acc549671709d28c99938a7a3c8d21c9954be5eabf)
(br 147
(br 81
(k 6 10 0x3ec3480992a92f48e83ea9602d10bd3463a424f56493c4c8f56488723a7d86901325f21f421ca54197e9914a3ead57a4fd1d16a4b54b01689dc8e84cbd59225c6f2fe02b3)
(br 57
(k 6 10 0x3e4fd68ab5010d6509664788398a4796741a7b945e8f564852af4b345e020fe9924a4c9dd170b34cc8c1da2e29499599bdcb2f0b9275e280c847c8a9192b33e4479fa92b9472cbdea2d499345feb1)
(k 7 14 0xf940480a0e4cb94202d1132e5359662f435a66461ca4690ea910ea1274809caa51ca2f55a344e565a64b72f0d12f55a958d114abd80c4c345562e5423e53b2115a22e405f264bd55244480be4c94e9011f4535418b9f2f54cafc3e8f501f597417ad847ad362e0fab50a595b14c97c8265fa3d69abf1eac954862a1b4f484305ea5cac5ca14d5fbd472ae56697)))
(k 7 12 0x5f8e560c5c1fb315fa6439582899175f9fe691f25f8e5828a0a2a7eafdea7f88ba0cf92a6267d13ea512172a6c4a5fa82a822fd058491d3d4e58bae427de27a85993f093c4f58f89f26ebd3942f56b2d12972c25fe4249b1a2a511f84be4549a24d94a4a4d15c84289f4bc7e12fd1823e445532a95fbd45285e9ca9b5a84f929475cb3725c5ea0cfa84bfe7ea3))))))
(br 105
(br 107
(br 124
(br 82
(k 6 9 0x97ca4aec445e88b949572526288a0a27c54a3e4b2722298c3c2ec61286522864a2ac8726662fd041e8298984a14392921d632d041e0b614e9565865321)
(br 78
(k 6 8 0x131242e5282ac9413ec14099a0c164e3b65af514228531262b1968a12c66612fa5d85539089f0714fa645f93282a3e4f25)
(k 7 12 0x2148912f4150a9f05f99493a3c739292f729298287d26265224ff42a64414ca40925414fa20a7d4f83ea62734cac44a44ca3cab36921132558fb25729ea4bd13099aa9eb31132479572542a8425f314283ecb5ca49d291db2d7a8a14c4b1047afe632d13e4c92f2fd1f274864aa9)))
(br 114
(k 7 12 0x94bfca09417aa9e2832d117297f92d494928a196a52f5406b28709da0a222644f2229f7f9192645a933291425a9274e89d21496a4e734cd05eb2f4844456a4cac44ae822829d24e9980c1452a2a16b4d23a999388a89988a3e6650511809410a526503297e8a0a94878408fb4193a760ae9)
(br 122
(k 5 8 0x1da82a7449d0221cc2a520a43d2929f1b1024ea53275f91b4a65e9920b2b)
(br 118
(br 134
(k 6 9 0x2240695fcc50a9f04ce22791c53eb52664951b49e624cd2f1cc8fa5f4b20b2790a7449d332cd3a24e9d45441ad493c153eb1046c55621f5152d642a9)
(k 7 10 0x2fc43d3b211274e814ab196a762e494a5416429f13225e89a15422154a0a4d2e4b2d22652c853ab30b152a3a45d2b8a82653a55cac4e9424551bb0c5e4a10ea523eab14b1b90aa499a5a496a24ad5314a61a082fd3e850f244c47afd0aad0c23ca945a839c9d2d46e4a999895388a42bd))
(k 7 11 0x43d2745424a75264a594bf44c93b0511515d4cc3d163f51549d3e54cac3f54a5064a4250f04f903414ec9e0a41440ca62b170ab8e89d9488b10ea952c848a9562d53e081a5bf53320b274e899ac5530d)))))
(br 122
(br 124
(k 7 12 0xa1152bf17611e59cbdcb292ac8392509e4fa3c72b2c3590249cfa39ace5e24a94a364b21eff0b541c9c13b274f823d3f54cc61e7d5f92540497c26269924e14a5491f075d82a57f1b0a92757f2d80859cbc23ca15a901505332d1672928250c95ca152bf2b25fcdca68b397cc61e8712b52a3687892a82a524a9d25240682a2a664f05)
(br 114
(k 7 10 0x1ac68ab28c8359d682a50a49ad960da5d478d159ca484ab21ac8f2cc47966d1948b323c23e4e47dfe4ac4f2cce66ba0a6492919529274dc92a4f0706b9f899478c723d962e41f632c7265672fa089932c4fd2f5294f4bd32b394a1c142752021ac3b89e7da0a660e0b93a9334110668ca63e252a50d197a6566a3)
(br 104
(br 76
(k 7 13 0x3f906f13fe8294c4c23e6294bdcaea4e4a52d0da7f788831b48d54894a0d0abf0da2a52747849afca39b90514b8ea0b494c63613f312271d7f9f43f88b214ea21e93accce3fcf114642c9d06a51524de1e4b602870576832743e0a4adee73)
(k 7 11 0x11eab283051317b97e82a142271d4acea51ae4276a32ad2940ad423d7e15542ca51a4a60a0fb2d0db250b392d25daa91fa1ef2b9488d44e3a44c4dceb250e63ecb4157259387d9692f8ad047b90f3176a848e93110f96a1c8daaca0c16ea2528327ec20a7ace4e8324e1765a9f24e96cac55a0b1da6841c9ca690f31257294282156610a75479074724f1d25a4a5ee27e4f2b0216b2b34394982c3e4aa5))
(br 99
(k 7 13 0x4c5050ff898ff8396644d1e49c28e0e294ad898a559cfc4fa560d67556cbcde13f3dd138ea840a340cb4fd3a90e49e0aa53ed04609422b495a86522e443d2728a74a98292752447cc449e8261159aea854b250ee47897a8436ab65282895a045090225e8fd04c35d08159830cbd974952c2498898b2ce24ad3111d25f2ba09854a52423e62f7569515484ad0f4eacc43d3a4fa3d82ed)
(br 89
(k 7 11 0x26282a5246d4d8ed3c23b293aa0a1e35d5289d23a4bae4a123a979faa540d044c6ba2028fc9c97c4c80a1e82475292528dcc69e991822332f4e9318dbb449e0a29f531024cd149fca5ee4a65f2b172608c1283294091b43c21502b92a60a11e5590f4eb05da28d0f087309092574140cbd4a4ec3791b23c9e33d3c4be832724ea509f23d0f7b9cc93a1e80a1d3349)
(k 6 11 0xf713b051310f7a6c7483ca4a8a0305a78694a441a62a55a90127c98ab4949018f92d4a60e834c88f2848ed45da25e94c4c50a624fe52f741656a9))))))
(br 92
(br 114
(k 6 9 0x1de831f09325d6225d27a0cac45e9a5661a8a8a09d4a0c5e3a5254524f4182c1c565628288fa0459a3eb194bf43463e4b468c748ed060eff)
(br 120
(k 7 10 0x31c8f91ebd14ad10a5549665e8bd454a58b8a5688b11d4a52f6aa8314d8397e5481167589d058e25c89a0e41d115fa2d7a2c4bd4545ea962e11547af496a95a2ad18e9993717e9bd343aa6ee9458bf535a214a9b97f4d3a62f1d)
(br 116
(k 7 10 0xa2a2b0723a9292b828b18a88e9fb07097a0c144ad071540c5c24f0508ba5a4e758e8932849d22c82a5e570d10629ef78e8979592512b92927a7a9449e4a9d8783aa75154149381fe9f0f4ace6a58bacc0ca818e84092ba0c851d52895d060aa9)
(k 7 11 0x12524b4f21a24f4f929d423298d3447c969f1d13115325a7c3c47ace346620eb4f868bd116a992afc20e4a7e95a0bf86c963b1320a465214150611ed15685ecfc63d052513f47a1a8b8ec1c2f9253584ba0452b4482aa50627482a5c41916a95f892a0c3aa7454a2c204bd4288182a5d672b))))
(br 82
(br 89
(br 120
(k 6 8 0x4c51947d551198b93168a7c4c8f74289929a94c5cf2ad05e9534f9f94f9094d688a79bc7f27e2f1d)
(br 118
(k 6 10 0x1194ed133a9074708b308f7484e6262f742ab48f830a2eba548516124be62f742cac74946345324fc8f2647ba155622c858bc7495a6e8e88cac44ec842c4e71113a54ba6770f)
(k 7 10 0x4bd030943c95c9c0f240d76564c61e47d2b06194d3c9495a8f92f95c25cafd11749d3e22309728d112f68a9f318792f2630f0bd4153f2795be42434d9887ccc4569a32513e4790719a38a3a7ea7cc61e4c52527f191414c62e4c67e90d3e3a22c53d16612624be8a731313449643d4fa98c285106a909d4fc9e56f7)))
(br 101
(k 7 12 0x4ad190e693884a4f2b4752ee924225c9090593a75d29f22e959254750574aa4495313d90e4651e25e82d248c8ad98843cbe235d15a4f89f8fc85dac724a95a324ae0a3dd21073938f78c91b82a15dad112f95850cbd7611f318793ef9041cae0a1432b7c8a0a3a9094247d3c204a14b9072b465d2e5)
(br 71
(k 6 10 0xed23ae920e4fbc415b13889077b9130d2ed265e2bd10e8291d41dee27c5eab5e2c70acc3d0e8289f21de27bb445560e4fa1ef90d1ac868bfe5e7490523a84ba63e1ac88a328723ae94160ee5)
(br 65
(k 7 11 0x3dc58927829ef4f41c4f921929d241482bf5cb1f09f7ba0e3f63e1d33f29e3ddfa24f3f74cac53cbf07105a0a127ec7e8a81054bdc54cfc7b9d30f9589fbe4e9838e508172bf63f290d11166f1a27f9f890a5b3f49e0e27c74aa4bd8fbc4728f923a4fe5ae5838f91f28ecfe26ff)
(k 7 9 0xfd425273a51d059768f1688f15eab4345fee50458ff2b1f278aed123e495b1c8eb45423fc1ade2c707f17dda1ade2bd0ed3c4fe45b455b131ca4ac78aed1245cc73441326b7f94d9088bba63ae5508f1132e512e3c4d6bd0a11e26b3fb447fa2d5b07)))))
(br 127
(br 114
(k 7 11 0x132870fb2f1297ea228e911504d24bcb11a56a2b612445413e92f23ab168c7c9796223ab128b2f4c9114bc10699a0ac4d244515054a3ca15acb50e23a99222a0888ad54196a1c7ca3a88a82a31f227622445325ecbcfb07)
(k 7 11 0x10e9910732d32c70bf41d161065f9a532bd131b2929aa856af62a24d132fe3ad123229f1d86898b1d0d65a26f711542478c642fd3e4bd132fd5b315e8ad15acb6384f95a8547489897a7c97ab66315688348ea9f4761aed25216a65cc432d0a4bc3eafd6b374f8aacbc65820c7da6ad57f3187907099a29454c56abf44e02f9))
(br 132
(br 57
(br 143
(k 5 7 0x469421432f4cbf5052422f43ba7cf282bb4414b54f8a0a3aa1141535454cab5cae9)
(k 7 11 0x829ef4f2530f0e94f8e9879dc27d7a509323dd5a3dd0f0ad4b9424a472d15332f9581e53ebd1eead10224af73a4ed3aa843950e1f2e597a0a15b254c5ee74a669eb30ed3dd5a4a495a04ed25e43d2f95be5422cc24a752b5eec73e449dd24ace997b9532cb21e285ca3e4e5a590f4acf90a11fa995989947b965e45c3a9321d49956acc5051d5083f91e9956b95d337))
(k 7 13 0x1423953277132cb2fc1dd32b323e5f83de8b2b4bc74cde9e32c50ba4f79d874cad1f4de4e1464bd1626810f95a87c9da7ba7d7a2f4f9202e54ca3c5e889be5423dc72a5c97c5451c9d134cb1c5988f2fc47902b35e847aad6a26e4de1ef920d4229e214b59bc3d0129e18eb316a8f9bb953287))
(k 7 13 0x434f19f8ed3a49d23d3731c13b3f3b97e47942f111e4c5e283a381db3f47aa576133272fc1f34593d3c90905749e33f8091723a11f3f82aa482c34264bd9585fa9f0d8ebdc345320c2a94784452e2fd1622d532b4e81d52e458a941cac21475509531d08f5487750aee1aed28a274b211f450a995c350609d2668b4f1055160f3f80be4fb13)))))))
(br 111
(br 77
(br 124
(br 152
(k 7 11 0xad2743c839a7cfab517343ce6999e241a148d98e21eb53690f7885a9b47741a1c49485509554955a15a6d5a85fad4d20ef332aa929b5624cc3ba0d4b2908335ca9ab4daab0309cca35289f43cd70e72b4292b27c6d2fd6a99)
(k 6 11 0x13319a6bcb4a194f999af2125a35e530d156369292ae66334a28da99a1f29040d3d9aab14f4bd0f66a64e63dcbf28a86a522046d55b35072b03da869e1764fa18ab959092866d14a834cdaf25))
(br 104
(k 7 11 0x25e96c3496c4c3352d88a832b494588750e61ce83154ccc45ca1a2868b569253fd0d4f8ff24b292530d95bdc4c844cf7568854ccc65226415a4cd0cf2132798997e750bf3aad63a0e65191da1cc48ec4d4af1)
(br 134
(k 7 10 0x7799c043bc146482658b310ea1d445a658b2d888a7b252b13240b5e52fd1051d51607540ca656083a7cfc41cac5c9328b8e9050b64cc753ef705dc4e222d4998ebc4a8a42227213de563fcd744e5e2acb928478a74144eeb52362168a5a9878aa66621e4f720ac10aba1b1c546266b8c92e49da79de66ed)
(k 7 10 0x36ae43dd168105b1727fa2dd22e59a8325e2e5457b8e928af7379062e4ff879cc39a3a1cdda2e444e3a82b15ee2aa7514f3aab489ac45169ea511a4c50144d4ac5788ed3dd0523a315ee812e4f14fc842127130531ae91d908aecc51d0ed9883aab63b2178887b344753390bb656495311929713f5da3a0be754b88d294a59d49923bc626c7))))
(br 107
(br 73
(k 6 10 0xe90bb76c84142bb275da283257ec5c9784cbf6622a4999681f53a5493e264a917e9d3bbf4a893aed99c3490a5a4b61a0ca56a166212956d2c50a0ca7aac569624eafe4af9)
(k 7 11 0x898e941a2c7ea3622695bf50213141ca5f2a50ed54841507297ca8425249682fd8b9174ac989d22e474a26434320a7492d86a428345921089999062eca590bb44291295906fd54822642a50a542516e95e92510e45873428a1295073126295a4a4149099aad284e60caa921442c5c8b41d0482a4a21e5a224a111641a96434314a66ccdf2ab))
(br 95
(k 7 12 0x831064047e9d28346845c8c4c5a27ca0d3220af94eb34418ed3f51ab90768bd78ab44fd170109d868c97e8bd17ac97b9f6262049d1564ea1e122267e9d28090317064a05ee7ea030d10d3dd32d11298684cad662f966a4c205063dced8e90d03b9169986905265a2fd1056492780be59a3b478af43b61a121436aaf13dd7a75045c34ea0f2855e886a043aaf5ee76c7572a3)
(br 137
(br 93
(k 7 9 0x2b4868a9749da28a98ab5e2771026897a568ed2044696af154a0c415424155219231e0aa120aa97e8a1769f420c20e2efd408776384ed8e891299094b8b97a772525494b50cb0aa4818b8790ee8b5ea0de2a5)
(k 7 11 0x17c771fe7897a3f4e966ab4869da7bb243c6ce4fc86a3a8095b172fa5c12da5c34bdb3a9e1a2ff09986b34ee1dcd110e82aa4bd9f8f1205010ca25d027d8ba0c8693f53c7f8a578896bc572775e90d0ee3dcfa0eef13dd72bd172c714ad18e90d0891ad2ec7106d180992a3))
(k 7 12 0x142484b117ae9529cc4a494ba54a1fe5c94af70bd529727fba419ca5549a23447e9d2a946826345435557cd3c14a479fbfd16cd55a0c15a689ce123e59a3452b1a2ad5c8b91d2a51524fd2b7cb350620c3e506a12e63a4f917af19182ad52e93c43c8811950e82be506a55d866ba4f919a6b106bd34466972c723a6491d918529733f1e2bd19b0d2124a59af9419dd471f)))))
(br 107
(br 93
(br 114
(k 6 11 0x20c14252be642589d220c46d43233fd3c10681528e946d431f1272f1d258a861631750e520a92b5d23d563419394b0a9c95172d5eab1968b129655ba6661bc83ae6a1d2e5e8f)
(br 124
(k 7 12 0xc5494908b1284a592c5c998a12b4bd84899a4ea5cc47acb525a9a3c4cd364b5530d0a182a662a447ab47aa84a58b892936b11eaa92844da94c20815294254d0452cb44bd3647cccde0ba4151aa11eaad84866a434f43d172920a484cda7892c9cfd4b450c263eab)
(k 6 10 0x2a612144a9556a90a587845a949b9495347956bd17a136bd5a96254c345284692646d2d47ac552f515a5292d2431b2ad522ac13174d4ca254ce28f5e81e536b526649ac446d6290aa61aed)))
(br 135
(br 89
(k 7 11 0x931f272a64811fa7cca43b4e5429531b1da82932218ed396369d125949374a5025c865528811d24952d4addab95093125249e0a769b4949f252c8582925295db494e9fc528e54c9524b5311d3291f2828aea64a974cdcca264a51f274aa5023a5052924c90a0d232a6552bf4e8ed2524854a54ba5728b074af4b14d8f93d4e92aa42bb5422c4909093a4f5a4c14f9292ed4e872c6c3c9fb3727474ca53273)
(br 73
(k 7 12 0xe705163152a64ebd44c89693b177a9daa90fe399522a711485dabd24209954bd65a10a54af495a649bc5e6213166b14336570594be44ccee24a9d2e5298b8909ccff22a2c4e654ca656e520a4488110a655f931564889ea7cafc2aa6198a228a9cae94855a10e5fa153a11d5cba5528b)
(k 7 11 0x3b4428e688a422662672930a2ca9a5221280d4d6a7374af46690a4a4992f50520a4c93194b34e6243432866121490a0a7345be42d93327874a0a90985151d3331fe83459114052120a203334a5d2bd39b942c42653ae9548994dc26c39a659a29553297c87313b2114a4c93b05129252734eba5cacb)))
(br 141
(k 6 10 0x8baac9b22c4352176850c14ab0b14169e7fa6dca7320a9792f80897ca5311052c69e06f39a665e49d4f1fca3929a7a2d7f49395ea2631726e97a630d07f52c85dab3)
(br 147
(k 7 10 0xe91330572c8c4c93e830e9548235d2a920aa113794a0a9d10699729cc7693a2760aab0a8a94c1408fd5c8749ea811d2b9508fd252f53e5054e8b11828117a850f5418f90f537c150aa11ea4a5627c86d82a748283f6830520286cbdca7492f7aa64e6b3)
(k 7 12 0x66be4ed13655ba44dd075fc94d3df23e6264dc5be2eaba9eab74a3c3e4ed9089945d9a9f2029ba2e5545565315839211565caf4929252889d2a64288c34868675ecdc8ac5c5ca1b0776afc2529b4350141d2b7290d2aaf98990d5f92d4a59a2524ae3abd13a252cdaa9295ac3452d5d948a94a5418eb95d2ff)))))
(br 123
(br 101
(br 89
(k 7 12 0x252788e60e6a13f830ca55609da0bd52b4c428af54c905394f53eca4205ea3f5293f9cd2f4f14a25c21a0dea3d44b9534f8e8548734cbd5920c2f514ad172a3c1eac93952f2f12b4c498ca69e4c52b1eb4919a7aa1343256948479326198d3ce70f)
(br 99
(k 6 9 0x1cc939586f568f572cbc1ccb63b5565692b8ebfc286988cf334d91e2869b276998993e6868f3989924aa1a847aa3d270f)
(br 114
(k 6 7 0x4748c8a2a84a28de87a0e56a50a79cece4744ed04a7ca4fa28b1912639d04a993d1e4952d1174b91741ca686f5)
(br 104
(k 6 11 0x7aa0c4c5fe8bab411e738bc3c1262053643ce6851063f8e6cd0cd829eaa994820d32cd26e1a0855093652932879cc9304c9ce62a0a5221b27a6a0dff2b)
(br 84
(k 7 11 0x2671d1eac91923d45fcec2d57f292ac998ed4c20a9721e936688f43c53e3a87a0d4a474b125b19292a1ca421e7347cc5eb170a8ca5ea25c4b9ecab21e9321a08d988fb4f94a0d9a20d4a2ad0515194bd43e906a53982256a93132730529cd325aa0dff2b)
(k 7 11 0x26292c4d09256ff3340cda9afcff8e8ff648c97c89b1427344c42bfc1f652cd04c96abf66849906b57fc36561ea5298423d07271269d11e4388749a1443d26cd0a61ea5f498b0bd487a95062fe26971924a54514252c747ab269e3348ca94f5879ce2e81))))))
(br 95
(br 77
(br 79
(k 6 9 0x21ab50993691a2347fccd234587ca56ff4356a4f075316665abc4265e21d5055cb347f9e211d21c351a85)
(k 7 14 0x8117286a2c6897a5048dc84bd19b0d45896bd4589da86cc56675143689195e93348c7885ea0ab93fcf1689f22e4f190d0d1642496bd41d5623c5333159c3c429e2085334f13aa2e1a1d240a5c21a7545a7e8507586bc57a0e240af492a0a3aac4429e29959c742d48b3084cdfe86972d10ea33af4b30ce8b428314b940a0cb34b88b2cc4c8c246972811055cb459b2b))
(br 89
(k 7 12 0x4a4965188f93a6412e4b49e569d24264899325fa275472971d92c4c98a5a94a26938549034d9f8a911642a65a229b2d475254a43251d988c994d3c8ea53131328294946d925263b273e8a91e28512e81040a5ca2a14a394a36215e29915a24a98a65053b68e9d2fbd4948ab4a531649f220444d028b5490526238be493a053acd)
(br 81
(k 6 8 0x3441d4bd898f53fd3e1030d0e240af47f91340aa63a7d08b8288b116bd3a83a9e28b102a90859f87545af63a3b475283050973eaf53eb9)
(br 73
(br 102
(k 6 13 0x10524a74a0450ce93c47acc4ea07ad4d33315688dcc5924c4b93c53e25343494e940c5c3c4ea6493e495532e5030d0a6ad42068b05958a6932b598be4495059592b4c5194953ed1)
(k 7 11 0x1164fc34535295abe44296ad116a479252d502324f920b2b4e85ea1a7512e45cad1d10a45b26264745a8b54b8bd42cac5ea7dfe7d065a7a2624a9d3c53e3c4851845f44d024b5312c49f68bd4434fe4752b4292e20a2163a9596489a563c53a75262589e2514752c642ad4587f23a95a147892e494fe4252542ab57a688754947a8ea4ebc41c4389f4fd82a5d3eb9))
(k 6 10 0x4ac8694595a2c4c55289bd427502324832743f6568d1f2ad4591d32445a4a8354b345e846a0d523a52b2267511e1d4fd496624961a74a0c5eab516b9)))))
(br 89
(k 6 9 0x2968f22694a3a989564246897e473f08e1eae547cbc26c874b5ea928f932492a2ea6a943990e3c4f94da666224b0914a649f331096a3ce63b50ef5a189b1ce570f)
(br 77
(k 7 13 0x287234bc44e3a184f144c3d68689d2d5a1297ad0dca8f156919292142f90d4252d239ccea44e3a0e72344c3450991929a5d0d5a13268c34a094348e532b72bfc2981a2a53e4a2172ed3a884a34712157a213254c8812659b432d9074c495a0e7319a39ae4e591a7c24ca49cd42536622634d628bd2134d484a69f3310c5131aea94f52e47ab94e666cb44869a4c9da5ec96870f)
(k 6 11 0x1194f95a72a1eb947487c241b4f11bee6a58ed87bd4479463fd571303d5ca8e9f4b937823bd423ae52707)))))
(br 101
(br 127
(k 7 10 0x19a27ca974a0c7485aba61a689cc1cea62627732466c05f31b21220d323a5522fccd0bf336120bfa6cc56b2917e24e5e4b59a1e47aac496b34e6997c84cafcb12aacd68c3c133012b4e64983e5329387814d32f99181e5e2993462614ad115a8792d78a659ac7)
(k 7 11 0x127083689da13e20d32d17a9ca17ef58d9fc264ed4f8f51cdca2944f89f7cb3666970a50a793df272a6e461fc52c7d060cd7ca04e54b8f14faec24f231cd4a89889873b1cbdea54425ec67348c14db1a8a9f7cccd9ac7))
(br 77
(k 7 11 0x43ce51922b5e24b5da4cc4ccb414d3329729e476a6707296438d142480a644c9a2f1232ed3c8993b4a49297c8c986ccd2383a572f086bb4f548c9764886d2d237284b5dac939476a5d2383a8ca58fd2531520256bc51623af14c8f14548ed2da2404ad574324adaabe66713)
(k 7 12 0x15293334919093459a2965308ea1289558ed4252e6b51c7c2e47d1ad2e1ac7925e96b951da58c920264be491b94075394fa6b14d2e072dbcee5391d041ad2eed51c1c8ea0232435a5c504ef2351852ab5410ee9911d4495a2b5f333116529ea8ab455713))))))))))
(br 127
(br 113
(br 117
(br 114
(br 132
(k 5 7 0x47529192948a52863b3d2669ba570519282885236528e89bc7523a69434ae22bf)
(br 139
(k 5 6 0x2f450c7498a724752986bdc4e63a11f394b622b109ea7cb19ca8305)
(br 136
(k 5 6 0x9d2949792b9ca4e9925693a9c435434ae0a2ac8f10a9f2757f33)
(k 7 11 0x2033325691962828a7264535eeb5132b194c34a1882a86723dca360861136c14e48599830902bd17ac15394112747838afd2f434bc3a85fd055140d3451963395a895a0ea1d0449e1a1cc9795d4450d2fa28859fa4f490fa304b14786b2c4a350ce5331d1054d92f2fd05479051314faf48297e4bd47413e88d2863ea62bd5384fa3b05202a0cbd3315))))
(br 134
(k 7 10 0x84d0c50d6a6fc9d3f12e7b9622c4a182ccc274975f911828b558cac5545ed36669f84bd0d1127f4d958a12c67275256888778e82157e991eea72d57a28b2b4760b011ee5891d44491a5610abd99d357e09937e8b231115f87d69cce0a9f)
(br 94
(k 6 10 0x14e2aa98a16662a69fcbd435ac74236564f83ece6028b95127e99c063b05292b086495a4f9e44d93f2d34e62474969a75380c54959159892b49d4e6f93d4c52b9984fcf62f11)
(k 7 10 0x58c45052128aa0ac92829e915a4823d6a62bdc99c169b1d1194243993284c164625c424c68520a84909889cd7e4543e8a139c1442b2c3ea622867ad38ba7c22e9f14b010df1f68ac98c9230a78ccac4f8b164c5e0a8aaa429d396087d64864cf48eafe1217e994a49792f5fc762a4e49da570945622ef))))
(br 149
(br 111
(k 7 10 0x88b144450ad110a88af47c8b5688a54457a7921a8884c9ae732f07f25c3452f333593909d344a9afcccf7130d13142a4d12fcfd2e25cf6264a13e43e5424c8f94254ad12f4b6434f92a4bd55bdc68891a7c344ea9735854a345ca5cf6b1)
(br 123
(br 45
(k 7 11 0x1435342d4d23ec345093a4296a529235058af912929af98b84cca52d8689721453a34a52652f8e929405414e60ae50b52c526106855294525309435055090d415324354116252c65054bb44246734c8a72e49c9f526bd)
(br 57
(k 6 10 0x5494e849a3231f294a0a7e8a72a69abf0890ea7294a82b452e184549f44153b095f967919ac344a99d89d2a57ecb)
(k 7 12 0x2a4849a32313e1f552bf27694a0a52a5caea9a18a68d8d0627472a0aa95f941534a0a3a549f22a60b332128ca0a7c917729194155363119948e5a09f22128cd8d4d5283e94a5cd8cfd0fa5c94b4d82b452e6b040d3454d8d06cb29a338a52e52e57867102a0be4e50d6bd23e8caa6c6ab)))
(br 147
(k 6 9 0x2824e4737cc5c7cc24394bd33a2e68941a1c744c96a395723e886a9c425ca5496a972227ca74e6bf09d2828b9a28d264e62651707535b452eb1)
(k 7 11 0x68c4458a0a4c858c450568bf52d2126891d43562346264247eb460a44d0523a86a64b520b09097358e5498fd4e506d157cfc3585094a5e9acb144d0541882a2489a0a835591123a88afc88a7f3d2be9485ca24c62e4f622557131561ed3e5491144c46912ab68c152f33))))
(br 101
(br 123
(k 5 8 0x93b251d10580992a90638f93989be44667280b447c842a044b5eaa9648a0c9e028e8d12a67317)
(k 7 11 0x80cf45f962a905aac44eafce70d25e212ad4051d2c4e6d109cac56a8485acb5097c891c15090e694a0b1504cd4c9f8ad8c4c85291e4c96e5e20c4cc75632768abc80882ce482c0552295054553e274a12c49f42458ad61a45cb53f5097c8a5414899624455afd23a88a0a227414bd1d54c828f29f4cc5480a3a21e5e4451d58c9da2d3))
(br 85
(br 142
(k 7 14 0x12d4fc39646f720a518f920ad14b90d1519ea1a98b94f91ee82c5d0b331ee346ce99ab7270e543667110a1325f229460a6499a0a45d3f7b946a17291341460bdca35e8999a71368ce44fd2e5797e05c94ad19fa5c68abe0a4fc9fbbd47430f7414a35e8992344cc15a2df)
(br 124
(k 6 9 0x49cdf2224e62f3348c8b8df91a1c6287799a8cbf064c364e8f909918262e59c91f4c4396635ba69a4a58bbdc9f9a60a58bce5ee214fd4e66713)
(k 7 11 0xdf4e46fb245fa128fa334d03bce61a44da2778f772ca44046fb261a779ca4651144da365202424df648a544d056887bca48aa23331ef2321288c9dca779ec1855e2f4ef519be2f488b455a0ef0d266bd24ed1222a6c5e0222f4d060c35ef2944442646346530572a341eac90a580992a98b8a37790145425e66455010eb3969c4c80c15a242511133828812654715081264ba999a65fa0a3d5017bc5dcb41)))
(br 77
(br 111
(k 6 9 0x40c748eb049784e9de26c923af910625f394ce2221b394062644489ca44f93f80c162a4dc3ace5018c94327f1315f8996282cce3ad1)
(br 123
(k 5 9 0xf92328695a544c18e93f80af44667280b4468a464e49cc8e3ae51391cc2634d68a16469f)
(br 153
(k 7 10 0x82c344463af93941e4999e8991d6262530d4444e4eb1d588752c48aa660ad113720e262248d13e8ea660abd0fa226637c9137781d6728ea03132030568a5c13d923b8c97c9de183112731d455ca4755f2264e4c18ecdc9f9dea9a0d7aa3)
(k 7 10 0x43491b948a96abd13b44e52979130757eac44fc1646d10ee778418992d66f155e9152223062b3b72a8c7c9ca475152d57a11d729842c5133ace420a3c99e6e2dc55a23bc89be482b944651d58a2682b452e204e513b41af5473f))))
(br 61
(br 157
(k 7 13 0xd34e482c043ea121eea754b24519ee2029cc151169a7c22252963392228aab5011622960a9f6990d405057b8972468ca7d016fb442fc9793860c54b542427888afd3f33518d147c64a5282c35ee22b412cf292c42fd5a58c44849a247d7247cfb0569b94ef)
(k 7 10 0xe52d416339919394565ed125e39482b4646f725e4e4f943646df0f7648c97c9797288eb94a6be56a6fc9c7ca824e63a948b9828df23c86a74435ee5fd3489ca427dca2761b052a8bf44c86bdc34c7386c15133312d1df29898d3978b542427d2e27d7ef78f82a9126311d699be7723a1465fc769a9f22a8e90d425154752951bbe676b))
(br 157
(br 53
(br 111
(k 5 9 0x549053153f171925693ebd1264b8439264bc55095689925e0225d3ed1)
(br 104
(k 6 10 0xb121a1ca992f442a96023950182bdc21c44a7e462945494a6910591a329f25244d0d4466693ac506af0e54c91a0d3095293f115a095a80cce26505297b9113f488b95623948aa220eb638fa7e0a97)
(k 7 13 0x11abd394ef0af3dc3062a8fa8dca1930d027a3546e5080a3546bd3bc80a3e868bd8a8bf25e229f999f44047bb244152e5195e39a7e1a4cdde49c86a02f703393e7d5189f57c557a2847b9f488af4c121a5062a88b15ca990f713ea3649de2fc2fe4e972bc46a3e8aa8dcb090a92757e0e5a099288afc22280ccd3f052c52e324848398c92952e9f80d3446c142fd3e72a7240480b952e54d05ef17)))
(br 114
(k 6 9 0x4e9327d1174568258a8425d7e25c8d3e882a348bac54245c58c9d4e7327e4551145da67ba4c8f933889634ce2a9fa8c8091f49e1286a0a4551f21af7414b19c93d1630d415fa28c34a3e98ac62283)
(k 7 10 0x4342c50568bf4869de344efb1a4f1117a146bd162d13a8a9af4f74144650d68ac5073922e2fd05548831e52f1322831752bdc978f746c15a2132d320aaf07d93a2aa9a7ea322ef75ec0445d627b8a113a46c344364ea9132bd3bce62a446af546c9)))
(k 0 0 0x0))))))))
(br 105
(br 101
(br 124
(k 7 11 0x3d6524c8589fc50a5255932939bc743de3a295af171fa1ac4c9fe7222c35d327f879314e5ef1308b5481fcfa4250e8510eb55089cc049f087429ead74c88910c4f9164c95c4f62e8e9ae6b52c8c1568d23c991ea938e9130fe49cc61e2fe031b)
(br 104
(k 7 10 0x8ca1b5b47c4f9422a7394c89cd2d2f44d5b1523a24d5b1b046c75055491b20b0f52880c6c4bcea4193f1543d32f522e4655a434ad43d019d92911a5894a4cce626f70ad9488aab5da5150123698a52f509f98a5221c419a683154c84bd326b2fe3af1)
(k 7 11 0x1628e88b569ac2349f4767a26f1558a0a932624e5622841de72b1262509628fd4d3eed139476268093b16a52d4e6214a50c7501408a54049da730554bdc21d134c913089d0531529f5ea23e98a9497ab5da45c3b55b1f2628fcec1d501a0a3b137bb1c549051d5621ef1d4149d2849ca2a4768ab18ba1211649ac45363af75a89ca746b93eb1285db0d)))
(br 107
(br 114
(br 141
(k 6 9 0x1c5528f2622849d9ea9f170855195a50c2496a92445059c883a9443aa42060a9da09f42235b43879202872fd1eb510e0ece61f5465588ea0b073d45060b010e656cf4d699)
(k 7 13 0x1151325ace4ab14a4551d4a5523e93d4c85ea528e8ad88afc8ba2a8ecf5160818ecf5573305094a54962838b887222835a9054448aa2282d04fa414875591f11f9cad4f622e8acf42d4ad88afd0545cec8f8ad8490d4751f5a91547517558a9283152629bc7517458771f454a2a4de3a8b027a05465e95b0908db09395891fa0c5c8393d8ba3e2a241524718ea64d74b))
(br 124
(k 6 11 0x3c63a1468b0998ea2e6b2ae662ac4c9ae46274991ec475315493a8b0551a666ab89a143f62e8ea224bd3343d1145e6211733839330fb3f1fb4b1ec99aac4e531418fa44a2e26a514291a1ef5)
(k 7 10 0x113264475164756a4a51d4cbd44551b7aa262765724ca5a366b8cbb420ca927c89a2d4a5051d13ebf1524fac62a4141ad52b113f4d46ddb17071518714f93a545521523bce5630d129237190fb513888510aad10aa526662bd)))
(br 137
(br 124
(k 6 11 0x1123e87b10a529ea6b0a53d51a42aad4211717055389eb2941ce42862e5f8974e4fa1f48d94f9ca84ce4ccb5a2e18d163dce5071d0ee4e4f6098a9506478fb3945c3c9991748e724c4a0ce63701)
(br 139
(k 6 8 0x51505a0ce40a142bc6731d28a529412c5ee162a556a022736b8ea2c9ca021d4ad4068229eabce63aab)
(k 7 11 0x20d3220c96ab50145bc497bb4558ab2824c9ae0222e1e1ac8b568a0ce431a2d3b41aa48e838bc66621c8ea02f7116f5a0827280d04fa6b22246882ce511b282c8fb39404ada0a2ebac72624b87ace54a11b395587ace4d61f456cc51645498a5e94d14a0c045094a1dc3b9fd5620d1611a52bc44689923652f535ce6ce07520cfa98a2c4051d3faac3d6723d63a3d6026b9fb444e63a4bddb0d)))
(br 95
(br 114
(br 141
(k 5 9 0xb511a5e9172d526ad03eb44f6262a09f439ad446b451ea92620a3413e8735aa741dcfaa3)
(br 117
(k 5 7 0x1110fa456b7410ae26311476b6b513e5c96a4455b0908b5493e27d7b33)
(k 7 11 0x9d2a4bd0a6b9107549a6668b0d63f51627ca6a0aa911145af6675b0d12d6b641e6616b115345aca63e24c4457a5c8d333459111095eae423ed123f174bac498a824257a5889b9a622ad0fa8b929475a2a90b1868694c4989f6229d35d2c989054263e4a4b18688ba3e84af486a3f05a69010b196a670d16a4cd3a1e49d23563310d23ec7e233b)))
(br 124
(k 5 7 0x22c11198ad53e194f526e98ad63b4b1318784ccb44e93254cc6031b)
(br 104
(k 6 9 0x11d25c8da020ba34a3c8b2363aa92021e35506d22e3af534898c3c8dc74fa990e64c51947d27a6a224bc82c8c3eccc88cecf6465114753b1ef234cd169f)
(k 7 12 0x117013c4ed11d4b9464c93eeb0d61a60211d34a644467699a2de204c9ade298c542d66311034ccd160d26b4c9315ac05d6263150fa4c4d31976d4c4991f4453e8d9331452d662f7458a90fa9940434a2a23469a2ab4d7172965367621e52d3ec1769374cd0f1165ac04b9a7dd70d))))
(br 131
(br 117
(k 7 9 0x5060b0116b1d23a27a589ad5b1723a80888a2e849ad5abd16a5096209ba7275a5a863b0d1261dc8f1d91544446c1482c748e9deb64348291197a3c8b95b8ea84a6435052a2a6ac31111d4c88b2655a475434114150c5c2f53d998ad23aa197c24d6e5)
(br 141
(k 7 10 0x4caf42c4d7173446391d68bd458a02f915a28ca0c14fa25b73508d10a3a0c7c13b41829f44396256cf6a13b93d132688a92768211aa0a4e7f054790911d9ea0a99162ad0fa3e452a3b3d8b94b4f61252c8ecf532a114182b44d6e5)
(br 69
(k 6 9 0x72c743f88314aad394d61ad272d0fe3c4a8a821f672e5ad875404e51a22f4a0b94d152ab4d7232aa9e9017c90d4551114b3d28c5cac4505723ec15cb33)
(br 61
(k 6 9 0x3ed2d054343c64699b4450a5241a02f929a82a4e0b19cb450929a82d063e424d19193d2c441a8c5494a20d474d14a1a349505723ec1666e5)
(k 7 11 0x9cb943950ed11f22947d2c53d415cb330f5689334b47c83eb1e6668a2f39418295430914ad11424c93968bd63a31cbd3455a2945e8a1a09f4589415494a4455a5049ebe5431715a22f1d504f950c248aa3aa0a2224f532833f0ba9c8e717419414455a4247ea128ad042be468bbe4504fa4f62f1d50a6486a2aa6a0a14b398891525e8fc168256d49292998eb45cb4b)))))
(br 143
(br 53
(br 114
(k 6 10 0x9912f56ccc2960ad1082d04c7ab882b4482d06b6345414f6a71b15a3e8a12b6122748d0b14454156a5e2e142772828e95e2854b3d031a8682f528288ab5322345790554a3c57a646393d8ba5da34b)
(k 7 10 0x3bbb42b501a987715b5399a1215b5376af4224ad99a1219c8325ead76b1c2b51a998b127a2069b1d2829ca227e8bd52ab697172468d88d4bcb13a90520b5b11a529ea2343c8da9925ceb4b8e84cbde022734b46c46e7a2e4a597bc452a8aa6bdd5ad1))
(k 7 10 0x869ca435da395622a472d2e0a7b2828ea0aab1a2414b128dcb1b08093ef7868549ec5b1e50513e1da82a7cf6f76887b46c404f679054b46968dc15ca8f20a2b4a94343ea124456ae5a58a91424cb1c51b947ba0a9f1cab10ad6389e9eaa32c505729ee7683))
(k 6 9 0xe51294451d728947ca3a3969a7e974395d679156459d63acf247480a3abd1018ebe48eb94d73d0bd3461e4f9ca424d6475d72f)))))))
(br 117
(br 114
(br 95
(br 81
(k 6 9 0x23691923ae9acf7222475054a4f7a09f4888f78ead48ea5211b318da9c4291a91a529789d25e8513a214f2812768d3588d14394a054f09)
(br 153
(k 7 9 0x730e6850e655a34548a927ce655a3c398755a8b93050a9b088ac4e62b50a2b447ac62a2470543482a8315063989d31d54a2c1f53e25280a221848e9a662854d90510b0908506938aa6631d4544fc4516bd)
(br 145
(k 5 8 0x6b3dc4048ebdd174113a4591d4dad41ac35d0d3e2e446902bd2d4c1adeaba1536214b79cd3b09)
(k 7 10 0x9b12eef2528e8b92c4ad2f62a8b11d15a4ec4682475115a88a911aea2c15e2226e3ab508121536214aa27c40a6d7b09a198c26f1546c60a228a9f68211f1d15d6a263114748e93188af54e4449696f8aa36304fb410578888f15e3ab50bd45860c14bd4291524f114752940a9c2d4ad2744daf4ae2369d2b44b93ebd3583caf45e93a8153c268673))))
(br 131
(k 7 13 0x829d214e64ac5053991d4b49f88f2b4994346ca0cb5475f0156667b2991d56c9945d090aa5ecccc61178288788a3ac121215666c93992d475461833942495c345ec543e92ba6a5a4bd2b1f52d60c441c5825454162c75274b1159993345882a2c9e9d282cccc623a8aa4f53162748a09560b333981fd3f53c75473717a17a6b12f84d0cc62651727a97c2484a3ac53991d5188b9418eb152697)
(br 119
(k 6 10 0xe90b79cc2f4b655a167b1b0c13a4b194c3497899a0881137315ec5410b315e98a978c529d465884cb15d31d042af49b988a72b6864bcb13a65711)
(br 149
(k 7 11 0x14b105152e945c8c59cfe999cc445055361e3048ea0a2d69a4fa5a4c4e44cc3511504a9a47093590d504416bb237b9775955f2969babe552233f0858ea22bd9994d3a42d69a1f458ad6522967bc753282b04446663a6125aaf5269b1163d927a18446967921a5363af707b60c1440932b13990547482c44c5129475ee5051d8286d58b0526a7)
(br 83
(k 7 9 0x2369317b338e84f87374af4b188cc44989b20a7799c349e962829d22c5053a48a9393a63b5339852e9a9cc7547371164752723b3f23a204798aa2ca60949fe2a8ecdd461468293158c444cc7440b1487915a98992063a49d1d4faf4e743)
(k 7 10 0x22a8e8d62c4fe731629e8c1829d3331627ba0a979414a511415733288b2d5099e95b4323a9694127a82c263640505264b50e98ea2a7bd0451a0a74c26464fc4fd2c74aae660b55063b5b2528e91d9e96248d151831d82cce6e9b))))))
(br 119
(br 100
(k 6 7 0x48d168ba141f6821ae2f4507522e85318852bb5539c444f4b789735d0cc60f227d7e572de4f6a66b3993d4bc26c9f2aafe6709)
(br 142
(k 7 11 0x29c53a4c0ce8548d4e6b2664d84bc44f149cbc53a8ca2a628884dccca778ba4839311c4819ea5e1cc40a5dd2c51522a4b1459154c8318e75b5a9438492b22b230675188139c6d4e09b5ecc4a0a04b10a9458635a932f199afc4ca524cdd229c75264ad13254ba4a1932315d281a0893132a711649ab5625153f0815acf491933399462b527370ad9986d11a5953d0de2cd)
(k 7 10 0x163190a71f563154448a92f88af483a3222474a669b5e8992c59a750752c6621d4b5295d24f45f9d3332cabd14b3ca5e4bd272984812e753598cae8d6539cc979d29388cac8484c57a5169b23868752c4a58c88b933411334bde298af62a1474b25a959092d65ebd0992f65e95afe229f2368ba12126b18c866d04bd8a895a5b432aa1ce8674af622ad)))
(br 94
(br 95
(br 81
(k 5 8 0xed25f0122a9f20229d031d1318aa224c60229c404b23ea62b58ed4c989112063a29b3b4de030d)
(br 57
(k 7 11 0x11b4bc40c743e90a9f262205118e9338094d4cc49e9a88d0d3f0d22a2631d4551123b37999157684d92f1d40480a7d6a2631522a98c0498c4440531349031d53d4c76a12424ed7b826c9fa6c3509101a69d31d12e4fc466650c86a034d4454f2b)
(k 7 10 0x1928ed0c9bcae8a29ca934a2c215362bb4320e74a6227e9286ccd164312e22a949494363b4322b234594c42499a2444512184fab511d405ee257332568ed0e12854d90d455111014c61e51612869a49991195a469f26e918b522309a19113a41a52e54cac80a230d99c751663)))
(br 131
(k 7 11 0xea4cc88a2a8ed4d365313729642a6c35a5e124bc9f7689b92e4dc26a6117371534da5e666311d9fa5644488a7d2b2131da588ecfd2b079968af959098ed2c8e1d4ad404414e96093f80c766e4044498a438fa6b1d25f4ba4c29d6a52c404fa35c5435a5e12325daa3)
(br 83
(br 149
(k 6 9 0xf74142da6c405113dd0537d165310a4094d13f110df84a233d3c9094050d315ee0991e58288a7e0a7310a215112234b3c9014251d435ee183394460a93)
(k 7 12 0x4451d23a2229f99c348e88711d27d2654ce6799e91d74cc491a3a123b2c04ad475164a48795a80c8c3a4ad459471d9f91124e4543493db8a1d4d91c04519d31d11639c3ea610a27a511a517232968790130479919cd3f4320a1cc938795a4f4e9416024053927a7913960c14329364067aa3080cf452ab516224993988d5194549ba63b37))
(br 77
(k 7 11 0x45a34854bc97aa687084a15928ea8c8e9164f842c245a97e7e0d73da9c04406128892d878b7c25338eba4809053de1e476670d126518c51ae7a15f1524649c265e18280c760b372664ce2276911848ed12f0997822cc1426466b2369ca23332123395e5558293828a1a1b294748e8ed86d348296a84c8dee3dc934444bccc1de1a24d3388ad43992354c932dc25d32b)
(k 5 7 0x829d3231053a532314e9529094f9cc2b4a99b8768ad849fe961e418a7384ba44fc161e93)))))
(br 134
(br 79
(k 7 12 0x26675063959969194618ca35fd343dcbf958ea4ad314c85fc9c609ee3057f2ba6858b2e2eed05fa15820a6afd0ac12d4d219a8512666ad62e284b13a8bf334304c639946850f74d89b1dd7eb54cc745f8bf3350a29cb128c47b342867599afd6b110539da6fd0e4e3b49fa2e76a4e5650c9392f0727288cac5463a88afe6632c9945cdf143a2a7ea74ce4705)
(br 58
(k 7 9 0x2228f13a4cb2c23a9980a224051199afc66915334a632cbf26ce651ac4889110b99592b88d94ae11139cad621422fd6b4d13284d2449d0937e862fe67518ea045f91d156cd2fe664144eafc37d3ae9919053a49ba56cd499372fd4677)
(br 128
(k 6 9 0x12b046d365691c149390517e66ad6562fe671127ea282fd335350e4e4fd09918771d282a6caaa9abf9982d533512866fa0a2a7714cd144298a6fd36571d)
(br 44
(k 7 13 0x50c41519a1a9c46a0a58b2c918b1a1afc2c50560a863048b84e58288a26675b11644d0d4e49c1c5273f14630527371163b4c74383881116b1162a928445e969ba4d9648d3706b29d174308ba1ccd7f1d14d37d4e1ec2759a8b2982224545a7440a5c76a84c619ab5224972a476902444d29d1ee82a844b916b1399113b4b10ef050f74153a549422d562cb29a82b15272b)
(k 5 8 0x196931be8a85fd356a52491a875182a045a8bf3a493948bf334e98e8bf76a0a77)))))
(br 139
(br 101
(k 7 10 0x4dd16ad22ac915aa7232204a98ebdc748e94f54b4dcd64acc911f1d7b98c2a452a128aab48cb24296329f358674251508b589194fc154f2313e27d112570525687ca56243d1d20aa927ee626f1515a5888aac53eed44495a7a9884f9bc76a693)
(k 7 10 0x8ea2a7313d8e9059c8ad74ccc74a72932228e9291ce324749f988a9c3c9e933828f166c7462a0a8eba415ab13c51641583399ba9c918829fd33398e91d250c14889d2cd19ac54987b945588a18299a731054669a536222d4c594a4d4f2b0ad27e661d51d27c476a6cd22a82b24e6514589d31d28b050978eb152707))
(br 84
(k 7 10 0x6324c5590516a76c6466c74c7430b58e84fc64a1c060aa723a64c1c0df9ea8ac9196a5809414a47b96a52d3452bb63222c9493273252930cd3b8f72d5964ccf75f98e3a2868b14a326527320250e82285da2fc779998c65a4e0b2b)
(br 73
(k 5 7 0xea589db191d22d69b1d0e9334ea5ac445087d4e842a9ced0ee88c258229c889f59b05)
(k 7 12 0x5296a6fc65091194e54e1736584c1484852c650929aaa96a52c44a20fa4cd6a76afcea16a7923a88d55321827ba6c7bafc29479a1a9c88cce0a730c98787ba644f50ac93b6125047bb24ed8c8df2d45296a6f8b5389422d48537d837107ba850a5aa663a56c659fca599a5fcce2230511222995042792e1dcfe7bc2450982a0bb48e87788cce0a63))))))))
(br 101
(br 99
(br 137
(k 7 9 0x2749b24c91875a5d04969ee8089d14af79c94b49c5c46846aacfe284789297bab50e252f74d86910ea149b449191b558771567f06947556933a83faad5a474770f94769e9387a64334ea22289214cd4e86b14b5761ef7529232ba7cc3d5a8b)
(br 145
(k 6 9 0x25e66b44514f24399a9915a4b48795b313c8ad0ad404f25550143a665e10143a9441a644c9844e60e8d66be41d484c15422828bca484c153a415520e2cd51484b1484c1532e9)
(br 161
(br 65
(k 6 8 0x2bc889da4b5f2791524cb342127550952223092344765a4451d84a658ae91314b5414c862a8b1747df2769453d652f7)
(br 73
(k 6 11 0x25680a3a404e93348f5f152508f53b511264a13a93e26474a863b4b095c251d7487c9c59aab14288884d35177c8f9475330f)
(k 7 12 0x425394b445c6ce90ea25af980bdc0f7528f74cc04b773222116a526c992863a49d3e14a8ea62ed22e76bd4185da7cc7d5b4b1d2ab0999789f668997484b536f97bc3c264a13a8a11ee99808991314b484a2f295688d9cbdebe294a11115291d4c91d509d4359ee8f88b1ee8d23ab69611a4cb34468754cba556264979d2572124c92d7cbde1e73)))
(br 73
(k 7 10 0x25f012aa3e9433921eb9a9f3125a0a13a91cab152839c90513b114f90d4657f1d27ad3e1f3b1526889d3ca0a4343ea744c9a2a90ea82a85ee132730fa23a7539a840d23ed2c9e9d2a5d22524c9f50d3144453a4c9092229962ba59b2b)
(k 7 10 0x4651f08d8fab50f046ba55610974aacfe23a991428d7bcac669ee8f87a88fa65e2479d83c9eead1d2112a523aa1265ef2b39d4c8299a4448d21254cf24b50966a6452d3949e0aa120aa9748a12643b5568d11d4cd4dee212e92348891a76ab4236521a28d82a843a4cd46821a7c8d82aa43c4f28299a4c52b47dd242495c150d7ba667683)))))
(br 104
(br 123
(br 149
(k 7 12 0x1365494222caf52887c04979053d682754c8a5266a66328a389eb130a946932425055093b4a4508754c96c4c9c42650a4051952d34284f65891b0521ef5a18a908bbe50a3aa842b95ea507586a66a67303696413c474296aada58992d57e932123e4f543d0514b094668614a4c96d4d3d6623e4fd253092c3055084cc9c8d099768a1265f35313254d361a83)
(k 7 10 0x10d2b420e4e1ce3f012530f098ab45293d39c06a6262ad405271b0f98b8f53a919232869f317419171398bbe47cc2422ea6145469ce2f1956818e3f5f2828380a1f4326252c279174594a1e808f91d494c3e7313))
(br 87
(k 7 11 0x2264788ea534b4e542b50cd9189ec8d138788f0e6898da945089f4c84dc61a1d2d13568831425293220d5b4393858ce4ad8dbb41fa750ea9f588b15484f5131b10e479132711b35a27395285052993a728a9d4a18751f6469f4cbd427d5a5488e9d54219466822ea7438e9d532f1)
(br 135
(k 6 9 0x44ccd4749889945e3a11b479511fe873d82bd42650a26ca1338992951645d292469921845c8c294c64cd0cae27a214b64f517230a5334c64753d39d0d4e0c64cd0c4cc4cfef9)
(k 7 10 0x2c68488e9eb63424c7431674aec614e792c44754ebfa98348bf8e98c53cac86a0a8ed4509a19cc4d8a92c49b162691179c8712255595b35260fa0ea993498c1a556933f8f919b531eb130bfa194b2023aafcd23ea4c3d692474aaab5017cc8d16415412c4a1c745388ebd52717049d060a11b05126b17acac4a5622d57e29c9315b2911b3966be49e83fab4755894b16d9a1f254c04755fd4ce71b))))
(br 124
(br 123
(br 137
(k 6 10 0x5053d14538ca454c6121d6a21c95aac9945c9e8674d98d0a294b554856a14a9ad456a951731049956858b8ad32452c3d1739)
(br 149
(k 7 11 0x893f8a545833a15361fc5494a8ba998c509322644ca844cd4c8d42855933635288494e632ac99629cc54942528b52a69a2a42061276a9486ac2a6ad65255852886d0d6b2950486d4c5a8853348162d353252c9ea8aa6d0c23d4e2e831626681c66286aa4ad428450852a6621522ccc4c240d356a93)
(k 6 9 0x63153969539cc04a78bf0a539ab6a7310809ce3e116ad32431917018da1e2ae314b5296baa2cc4a286352ce62f43)))
(br 141
(br 137
(k 5 9 0x578ce64d0457a6412b55a5293338632acfeb525e19ca5ab6521fe62ed272988ad07da7a4e528b)
(br 73
(k 6 9 0x155534f519b010bf2c56a59043cc50a22f434c5ea17f434c56aad2627a9562c61e7f07aac4b20f54c696873355a8b1432aa62cad9a67)
(k 7 11 0x153136219dc5555a4a5ea33602324ad14e184a9a7ac454afe628b22e334b115256afd1611acd558286024b46290b31648ed2d48b29d5a5112f529426492d14f3156a1c2628fd2d5a99a99cc50896c1d434c51f5690f324968ed2d662ad3c92b15a1fe03539791f48c95845a949988d0c8089929c3594e8b56d4d9a63)))
(br 135
(k 7 11 0xcd31a64536529ea9c8b8ae3fa0c425328b9091c5639485a9e4bf1114058acda6a4c6692da693d1115aafccd4bcc64ac931cc9598c2965a8ea2d3256c98a3a202cda6a4c398c649cf62f430fd989519788b8794c96c7f0a5588615fa2e863367210a671e4a1a2c334793f95e14b4345a64294ce57917179ec8c127295a83b87f31abd3218c8ea64aead638ca51713)
(k 6 11 0x47c6320c88a3f631ea2969ca856a2850111230c7d4a08ec1d2b44d2c52b36127893d7ec8c7e88b48cab9ca9713))))
(br 134
(k 7 11 0x42458ad489942ed0af1cd3253a8a274af8296a27420cfaa195e9f76c9c19a993a9292929cc5c3ea3a99246a7829292c56b0f101324e64a6264043f8e6c9a189b1294ea4c4196c5a932539fc2289d8489d3e89d5394d4a51d4c9ce562649592b45e870523a4769ab554896a53434eca889d2c499a29292c6862d4a9a6864956a72b1299d9318985595a3516f7)
(br 139
(br 123
(br 84
(k 6 10 0x2629cc74536028e880d051d12bb9a3a406a74d41a94a0962808715363ab52024b431cc59229b314692958880cf40c71ba9cc63af51394ad26101668fa52d068705)
(k 7 13 0xd2992944c94b132971d08cd14a53d662292295074344e028d12b3251da088ead4f515a8e906a59881ce8299106a5085a2b2410b314f636a2c76035314a82895a27391eb31094bd505a1aa7492aac45053a4c9625288d2c5533982d4f5274bf412c52614a8b418b18791310a4ec64a9c25053d5922574d4f45155d95a4f41808b554c295171312689a163a81))
(k 7 11 0x1526b29c53926475014a4e629c54cd6539cc4c65680a3a935490132480a348297f1d17ea9856ca51d49a46b10a1aa73958bb5171b058c8d161628b0a5335d29f2191d23a730b13387aac51723539114a49f2871d16a7aac5270f06b3a5321d3411392ca1e41ac54a50c9ca4e8320a66963234f889c1423602475191332958bd552af))
(k 7 11 0x3fd04993354b107091061d28298c3a4cd4ca0a833fc9c6689958939828a5127110fa84c15d30f23a829fa1331d13305938107314069aa54161e33480c142d494a2ce27e9294cac5ea22741464fd1331d09941a948c8ab5363ab512d29b194a6861cc94a4c8398bd4a08991412ed0ce614e592852641c15eea9))))))
(br 85
(br 137
(br 123
(k 6 10 0x3d8cf2b45c98a1a8b08e9848ea728d8b83f682c90699cc749cbe4514f59ca344298a314d2994191d09e33a6536c7)
(br 99
(k 7 13 0x419f246a3b4b0f9474529d3413b8669fd5a1fd068b0fe3352646e3e0fd40444c548a4ed04d21fc4195b1f4692d46cc98e9014744294b397ca644fcfe0ee7f24d164ac3d51a7cce51da588d5049cbe49c9eb1d8db444e6828e929444e24444155594a344148a2044d9d53b412028bc75d2273451931d19209b4c90a56d0e3a94d55f333)
(k 7 10 0x3b61a4fc294ef337ca8c2f52b2723a4fda0c5cb28aaba63b0d0772b489428772254af99981de1a7cccc5691d3c5733f49a2c8f8648b5504d19cc7d5e27e934584767e930a0ce4d7a5c7d461d4264d649c74c914f8e9aea3139aa8bf2e6626b82d5a25c964ad49a2e36ef)))
(br 145
(br 124
(k 6 9 0x22edf11b779ae37e7a870994263e475de424df6ba8c4c886a648d0c2235a2a76f853b7daecd2568fbdc476364c462a3e2b4e598bf5eebf)
(br 142
(k 6 9 0x84cac98b947290d39546d7084a652b74886a6427f4d7bcad06266e93dd36c70e93454e6ba1a3a4f795b7c578b7d0546504d15f9d2ef)
(br 70
(k 7 12 0x86ccc7ba9c86b7c7b9d30934486a120ef68c6509529011a3194346bc26cb4d1de1a2ef9c8669d2df09b2fce62a506f79584adee74b1c78af463b455a26c74bbc8ba12bf345ca45c54b7c77a8daf291ca0d141cad8e20dbe37daf050e93f6564c4f5405ca4adbe2a4e56b8aa8e91faf795a0c7b90974a6d8e27e57a2efd0e55798e51c54569ae72c6ddf41)
(br 160
(k 7 10 0x274a13bc4eb94d12566b9093d5ca811ca77b2463843c6ddea51ea395463bd7e20ca71cabf7b8a9669151fb311465f9eef504dba58e3a5cb09115639a2cd4c8549cad731c3953d8dbbd4a4515231cb5344814d86bc5cc710922d7ee54e84ea04a931c7ebbc4eb959215eef1d2c717ea919ad10c7749eee54c8cd1cae93dd4a69)
(br 61
(k 7 11 0x21477984639de689a480a1235e32810d18ca13891ca778a168868a849b2748bbb8425ef2b1dee51bed7408ef136c727a66b454b290bf4594e849be424df22c29d165d948a7424df14e6f8e584d3712434c7394efb2b24729a226d8f05)
(k 7 10 0xe91d27ba6c5fa2c3bd4e6f8bf45b24749ee1fc72a053a31ce51fc729523dce9639a2834c88329cbf45ca4729a25685fb953a2127bcac68b94d74085fa2c2631b77a9cdf0e54ec25920e95397e8b16a7795e639ee9b5e8ef1ef194254b65))))))
(br 81
(k 5 8 0x112f92fc4cc6b72b5c5e8893d68605fa1a4ca19ae3a4a440cf45fd0c4c9adca47c4c9adaeef)
(k 7 12 0x53cac46a2ebf13d728889a48fa354195b5c96846a3aa09a26b9e91d5fbbc779ae0a745b5e0a35ca723d9a29c1531f95a2e72b5c29c72889649ae7a4248b344a75fbbce743042b9439aa5ae828d7669ee2f4458e6a1c5c5ecac35d161ae8b2748d39b957f330688989caf74158e9ba787ca9cc7a184294f82a6e5614f4f5318ec5cf9262e54ad7e394b195f1d14e4e9a20e2949a34345afdde93))))
(br 81
(br 141
(br 119
(br 107
(k 6 8 0x769334d29a4cd044591f19ca48891fa09412aaa7c76e23b499a048da682354f73116849da53d2e525b13f26e6645454903290c64cc754f23)
(k 7 11 0x57cafa87231da89962668f52ca922e4469f57a750ed49a661260b32953dccb617a2f4cea791850d6a810b940ca43591a49af43e96a752664cc7a3c65e98a657f1d09cd16ea1328496b1f1ac39a9e96273454f49e9ea54ae72f0992c5112f52953d2cb60fb3329298a826b918c11313ac7416a7598c441f4ea1f5022a4c146ca440a2224c8d98af57ee5))
(k 7 11 0x3e42a516e50990fa85728ed35a263b48ea0211fa0d2d39729dc6b8385e94fa49f339266c92470129e83b9536c72528a8b91f63222c6b16d237a853cfc5aa124c96f29d1615c2da9c6b9f91fa9d2c99a822e6125a882a83014cc8c8290246929445413e96a0ea4091b3345afdcad7))
(k 7 13 0x4fdaea9106bd00cf39469f506c713326420cf999b1cdf9c860bd4df8e8df6486f9db0d3bc4cbe5af4b1da133a59ddbe7c94b296ed1299ca3b33779ec6f9921dc11b3b41b1c20e722fe3aef9984c8f957646c77ba6c778df8e9929b8df3de463dd7e1be7bd4c2f50d6fa676b04699c5c97a5763ced06504ed4744cd065fc34ef129a58a51f48399be5ae8b))
(br 99
(br 153
(k 7 12 0x165504f94ad1d22a88a3a7cab4c90f92948d2f55a2b4633a992972ca828e925f0d9486fc363a10b1d4a4228e3557cc3c0e95e9e32941434c46ca4a5114151a3dc229bee9416821d245324264852e6e2df8e9553148e8bd94a15f283)
(br 123
(k 5 9 0x9cd94f9078d3cd1b288d3e68a7aca47a87aa0c7e87d344a17a9d672266034108a7a9331d)
(k 7 11 0x649f274a2c3264641a643c6524e5f27ab441bf2d11d445be689d4c94052e6b10e22b23458264d19cc3c7ca3a3251da0d2cc60cf391311d33987a2c68a834b37d0625cd60f99890f94d744ba474113187a728a9e2990d698a1ad11395065e9890f94b7c875b1061394c6ba9927253e528eb7e1e4752910a578f2831658889934468a36523452ba08df8e9d69693)))
(k 7 12 0x1314a5014748ec348ebe48698b2b14b2fc4194164cfc64906474a09928e9f50d5fccd1652d2320c9987cd05339cb255e4b4358d121cfd4b0ed3e51d318d13a97a21a7564ccd2eef1da82a3a22e026284e9dc988d68b6494b20a94c3c8310c5691d4048e2b4754b9aca0a0a78ccc304b59ca022d63a93101a090d2b52b94bdda2df))))))))
(br 124
(br 113
(br 137
(br 93
(k 7 11 0xa924aad156b5152559a42a51e448510f5369bc82975421573318b0946abc979318d8ef4be521a237cbe0a0df1b10a184b5216033f5ea6c938ef4be66849394944450144af48a425eaa525e31440a964e11ea90a5939be4a2371f18a1068152c9e122af1f4bc56c9da2870a912e79152d34250e10a2152e3bc6f419452135d3f914f51a64448184a1d4b17)
(br 141
(br 175
(k 6 10 0x1fc92ab451b24a2c04a28c92b4a2132519431d324fa28a2d6627f80a14144bf56bc41fe821325a9fe622d52556992a9)
(k 7 11 0x14177d5d1f03eaa68226cd39cd3c28caf1fd7a20345273554c93982a3b37078c76a2416822a51d0b0b1cfac905fa655301a28509bc3eb4c9b90ef1101324fa5a8ad4caa6aa0bd414a53d4fe24d5f2b2833f9ccbc4d94626ca323ec7126af9b889099578f6519f457a8480a3da628d7f47))
(br 105
(k 6 10 0x24eb5a5e7b23a22f3980aac50847a943ea84998e8a7ce44795f3380b2c1f49d294a113229543393f86b14a5798d2e12e3fa94af5585f8fe9928450bd4a52bd072b)
(br 153
(k 7 11 0x4b9ac57d464152e7b12ecb0853d9062ac9e4e98e1067b23a80aad461ecab2021be6ecb4ba944e827d7d0a0ef2f17aef518836392e9b12eb58ad15a80899416734115a41af536272549dd2b6589ca3b1f0612a50680d7d56af)
(k 7 13 0x2ac26cab9fabc019cfaaf9ba7f7b4d9230af9bded96c70f52849d2949724aa9906af958a5202af55c9c9ea729586b1ecafb2cfa4d91d2754a2bc27497a28bd529eca7897a9abecb29e9fa6ef6f702f48752bdcf60995794ac711751d4af76588325ca78af9b9012732356e7ec72529ca7ea38af91bdd36431394244e5def717f273d877bdc264bda9cfd361df393dc326a72710152cfd56a3)))))
(br 122
(br 139
(k 7 10 0x2a596c704eaad7edf04c952395014eafd572720a47926242ad4387315a52a143965e47aa5965844295331414468fab1648ad2cc59aa421c7f4c93a2d526df0649ca80a3d52262a2b95014e9cd7f1b0fe589214149615a54c84b19384f82ec8d432114a4f5430511ab139823642ad2c48da5aa925a8da950ebb)
(k 7 10 0x1211be37cc955a5615a50c84a315a52a1d76286bb256285770982c7c28edf9082ce62995f93914e6fd3426dbe630c76fa1c3ba561dcb35fa665e19256afc21e8e176a12b653218489c9f4548a163cdc649771f1529c93219c5fc04c953cbc272a16388927ea15db7e0b1b))
(br 132
(br 141
(k 7 10 0x5dbbd1f18a14f72c5ce61bd1f087919fc64bbd0a28c8fa8a57a849b5d8ad285bf211be29a9d18a9993872c9cdf438b516aad072946be8ba74e6bf087294fe5789d07f72c7c95c5ce65143fc7d0a14b1f5d868a94a1942bb325bf05)
(br 149
(k 7 11 0x82bdc4c89977a2e7b8aac7e0a972c6df11d4b62e4cc9c4b9766f9179381a3634b9771f8292325cdf157277ba946f87fafa4237d7e4cd57828df2ecbf778bb49c4294adf16abf267058b91f37c5693abf10a4f54552a0b172af237b9cc62a3e4a4ab90a0a2accb14a82b45eeaf)
(br 145
(k 5 8 0x23a5693ef71ee6f8e557aac1424c94a616389f69b2c628e5568815285093e57c1e4247e0abb)
(br 153
(k 6 11 0x398264e6c725d9629b4157c5794b055d85dabd571f132519553144d9965d88531d342eeab2990c1c105a094ebb39c5c2b51d4d95f2142bea68ba5d9632556f7)
(k 7 10 0x1294849e8cb90cdd2707d4b8c72bc4c8c53950e97658f7106a32bc5699287558a0a94114635694152a1d771f1ca7b94a324e50ad7b9a6cb09eb955a6291152aed0f171ee12f6315f4f98e738f87ba3c9f4d8df45d275591722e10b1764bdd9610e21e4293852a5e5307050cf505528ad2950f1f15f398c5102a543c5d7743)))))
(br 142
(br 87
(k 7 12 0x1257bccc14a68a260a55c8c23cc626eb13460b1b12926490d4e0e3c4df4fd2d8f897a644dcc6b5314978df9bc16376d14a509054c88d1f43e9a2a5284b52369983b4c4992e24c975889724d5a25d4a50a52484f75592f2c4f74c91b3de0b2b05d957114163e0c29b2ee0e20f213c493c05ee04cad6032f18b21202f70e21bc4b24d12345014cc1636bd)
(br 77
(k 7 9 0x4849292e09f214949963890ad577070b520299414809e2bd9782c4962f53f0d1bf01999014e50749646f71be4c8afbbd464a4bd9094748c3e8df868df80d7dee3dcc718f4f10a5dcfc50c42cde8adf828429764c97b0d17642a9a16adf2153211ebb2157b011a24e66e10abb1325d90adf80c165f1b)
(br 130
(k 6 9 0x11722f390df80943ac850a167a9c8346eb5912e6fd463f332a283a4a286726fbdc45d2f0ff3739856d4f3fa86722844c90223cb216d3725c050a5d9010fa4492ca1aedbf1b)
(k 7 11 0x1be57c992ac2ecf251af6671f1572709997c6c2143f8e69911e51af65e2f45ec6cdf7bc0446e4a68ae22c481284d14de521eecb46d3249c51c04d15ec1c729336995f9393349cf246cd332c509013c512bb13152636284895d9e446cfe63976699ae5e49cdf13ed3106bb0ad5da5d6225b2b15ba2a9f1b0e6cb07f9caadef17))))
(br 147
(k 7 11 0x48e0ebb1ef2b0fa62895bde4a2ec234b5266032f3de8b1b125888ad3950144525096a257a43aee0e4954525611ebd51602f7053d0e57d334580cbe362ac97aec46dca4bd769581bd772f3de03451565da3695cb42ad5a95844cbcb15dc94404e52b2afce55615641b7e5656d254e43598a509fc41942df5dcf62ea5)
(br 152
(k 7 12 0xc944497bdc2ecdf58a427b8ad2ecc90a127499a28a6b7d0a18cbd5ac065f1b0b120291bdc4c8872668a394bb7ecbe364b49c84e8f33d99c7c5895597c6e221fcd3266731be790bb9f92b9c901394bb8dcbc658e527c83698835dac425cfa1566f1ad0a16c6b1ca56aac6992cfe37d0625b2b32ce627c92a0ce55abdc3dd564b439bdcd3659764b472977458da1e2ea5)
(k 7 10 0x95c8c998bd16a5eb465691c340834d9967d2d6422825ea6c43932cb14abb9283e9062f5ca9b1a6cb2ee47070779b9de4bd059584e92f5a8870c730c154b39099978319f43ea660aa9132df808bd2a4a107743a943790120b0d6fa35771b)))))))
(br 105
(br 123
(br 82
(k 7 11 0xb321ecb11748d664bd3365c94878a18ec1c20e7223c5091f3d11e5092511f3959d3c5091f078e82cc8f65ca61f131320ce3ea4f052c317059c5e9e2ce5e73a288ba62a722e82932b34e94f25e096b320e9f17166a9948b34fd572b)
(k 7 11 0x5099e7223c9fa9eab32e0287939474b5050c761a4e51d63c9426656284998e89980847d3e73453ec4c256730c73e897cace725083c750f0593f93e87cace6855086b2fc3450ab323d7a2f54d127a6a048f21d6b09))
(br 135
(br 137
(k 7 12 0x2749913152bf452932cb14a4ea572710e23687599ae23665cc4fa4c53a34468cc54a4c53d4a542850992b863a52cb24294c6e8e0f71b0f72f99aa43f8610b2a868e771a2b38d8a52845aa3c9996a9d3d87b294a114a5aa3c478fe99658994152948cb5a522958f4745ce48691e5094abb)
(br 149
(k 6 10 0x10a242a75a93210b3d509cc949025d85dcf4e629d29989214f50593a94266aa50a1aaf2622a66390a0af52422ee7a4853a4443f8e68bcf5211272f9b90586811b3154b944e933051163fa9652d7)
(k 7 12 0xbf35c5fad45997ed10e629e6894e83a944ebd6b68b052d6d4e14252a9daebb098a94af63a1acb13717693c1c9ba62cb5285dc1c86b2d5e2ed372745094a65cbcb16bccc3454e5991e23e0e32c82c1d5e121a79a2a59885fcc490cde12166872722bcc62629ca9c52acd0f2113a54932bf01dcfa479674f9cc15eb1b)))
(br 131
(br 107
(br 78
(k 6 10 0x50491c94948a54cccc0a3410a3253e858a8278c95324e5254b5334f62f4b24e1f6821b4349de4a7b0d64e4733f88b90d829f420a7d39afd272b2a6378f13f90544d1e4b482c84909e238c957e8b)
(k 7 12 0x1334e656a5c5c95a667d49ac447865994f5949e29911d428b14a48f09922cd2f19288ea3dca24e90a4b5329e92ca5eaa9196256f594909252bb479e2a10d6484de3f8829847f2666b22d1e23ca19489992d4ca4a8b9ac1fe2e1071743aec4b51247a2de2a5))
(br 87
(k 7 12 0xa122e9d0b53993a93049c5cbd3e8bd4789950c7499863ccc24f53999eeb61e34722e6ba59336590d95a0ca6942548a10d6a98b846d453eaa48daf4478fa9d828a1274d1236997a88d9dd1726447af56b0101b5326b071a6a2e9d31d424cc9391d4952fa59ad1e29499256a131d96e510d23c8d5e88f5488f22e8d508485178d9e2892854abb)
(br 122
(br 80
(k 6 9 0x25a9ca267f0998e92f72d2c1cb2fa595b939ec275292f89325c73979131024e9acff2b0d64a449d3cbe44d1e092ce6bea7c843e93980c4cff1b2522be7f3991ebb)
(k 7 13 0x43946b511b438e6992944e9642949d9191b4ac4c92146d2d529014e9febe48525345535ae7e474e597841a029912572a02a92757e6b24251885102874154a4155331ce513f82c0552242e54048712b46d2380c153a20c97b9482a26398ff014c9f4132e592a3a2ee26152bf203132025dc16368f))
(br 82
(k 7 10 0x20c0e66f4196f5396446e3a7288da7f1daa84093f8d9e2bb448949e33f419ac3992e458a70fed1196539663a20506116959218da9c90a9e97b2dca7d03ea5cd64a4f62ece621d290d68ec5cbe4ac485cb1b031a062ebb3fa848e91d46dca8f)
(k 7 11 0x12746e020b547aa57625c99284519054e9644798e8311b2d6aa50539829331324e9bc8f1fe8b013ec4c1f4479ca995e895a42979cc87040d2d1b3ea8c39a656a0e72b2ec39b94438264d71d25f2b16a42aecb7b94e67f23643a3d4309)))))
(k 7 12 0xfd3f89d2ad1e264a12767e434f11335597a145885fa7e8b10e389e28f54832ca4ab10a22ccb32bc53223c9ebc442aad42166958ee694c455d6445c99b09f43c516bf4ec944c82a9393ec9d3b0515e8ba7e2bd3f16240a7497a4e8fb08af15645a3c7f9b850abd2f9489fa2c5991e652428ba25e2a5))))
(br 101
(br 123
(br 137
(br 169
(k 6 11 0x4c53910ac916aad12e14285265398e83fa649780897649f42d4998e8ab8095acd16a1572b22f3962abc4f447a14994e63a1166f27a9ca3e021bd5aa5)
(k 7 10 0x85294992ac4f539515324cd571d27a43d4a2868a214e22b4ab25d67290ab64845ccc55cf63a10a711252667ab327b0f1162952559ab6535f11621447a9492d7cc611f314950e4ac63a1e56cc495c75254c89326442a852510eb50635090e23d0f59a9653470714b8ad438a2a5c8d10e12d2e65869290de5fd150253caf29e6f6389ca8a594042168ac9478afccc1c55e43d2d5717))
(br 132
(k 7 10 0x11f1ccc715ac943c63a1a9ea4a2acc7568732bcad648a6cc42d5a30d19ac787ccc5689b4296a2cd4a2844d95e998689b4091704b4cc34215425684b1073d15e6152ca46283eca517528418fa44a94c54cd4ce610a27a85294e71f19a9494b4f0a136abd572b)
(br 102
(k 7 10 0x4b6031f15a07397d160317039cc62f0f1018f92925a94a62c78790d157018e898c3c2255f0123a98ab62f3312f80a3a266a0a622ce5b01308ab052a8b018b9cc934685fc3507262ad11e2944c54a733797f01a9c6c4ca3a8b8b30e717a291f45d564145aa8b171670f9482fea67321e98a4c45ace362a442ad43449654cd1418b0d14c538a661b2b)
(k 7 11 0xab41882a84c54351739cac8d92b868a0c052b8bccc95831c0431b952f8d8634a5470c6628635acbe1e0399bc8fa9c6c6391e558a1ab52b39c5c26517639332ce530f52cc45784069e4a60f533992653d664bc41854cbce622c55a1566a50ab418b5a65251631739abe562b53d0639ee0a55d3ca992594956832022253d4ae0a47d567306f13ebe31e5e4361e9b24a868a98090d11241aac7395abe671d))))
(br 131
(br 153
(k 7 12 0x4bcbc82a530f11387929295764a52e3145d9172652ea563890a5e6f25f0f39c2411a4cb1e4618f23378aaab4bb0f697978978f9594ac770f6c78788b21a78a5c534f6c74fb344a57643d16d71134584cd161a4dc549424b94a46ca452ab2a2c5c5494a4a51a45e8b05256224d7a8a64e6314a526482d151311a4192911b053db358eaf)
(br 141
(k 7 14 0x848877a9fc669395064247e96af07acacfe43c7f3191f1178ece43fa3f4b1552854e8f8a9284fe57c8414e6f9cb34a2afea6730f53f8f5334a7a1ea514a53a1d1631c18c7787aed3613650932632434157c8c264a13f8af97e7fa98458c6af132509fe8f1321e45c3fd4d7e93)
(k 7 11 0x9b17e8f9cc12f29b1aec2654b2ed1f39abcb59267a84c9ce124261a344d7426530f0996b8f529478a6d1652c6689fa2bc55e3349b21c7aa128787f2bec72921226caf11a87a2c346b8d12d59af15d850932e52424c93982c74265ca0f2a55dc2422d4a4d932cd63c8c25ebba288b9c8bb246af9fcbf1e2afa58994149cb1cf1062da539a788b26f09aa93718a426aa71a8ca61f13)))
(k 7 13 0x6543466953293c4de55d1f5f2ac949e28fa5e116a947aec78956285213c6960a59ba2c1988b9ba3cab99abc3369a335132271d445324ae0a14f050e6999784f4ce930e74313d629cb338b866cc523040a8499628af22d4a1274f26509828ad294992a5cb2b0629fd321536b45c4e5208b4d94ec52a4329234d829a7742cc6569920ab18685355a318cd4ca1453b15e30f)))
(br 111
(br 141
(br 89
(k 7 11 0x10f414faa10829cd0a9917e9d2b456952508bf4e882a142f8fabf4cbd45689997a4228f25272f54044cc7e0a3dcad116995e849537829ee8b20a7ba15a2a513a284b12943dda28517e9d338909ee8556a6c1e52624d522155a1ee8514e50d3753c55cacb256a2d4a1a4792048794e404de29622938b11a4813bd7c9595a8095d3acd)
(br 93
(k 7 10 0x133529431f12f508b17a893578a124297a254aef0284e685849434743c90a48d0f315287348dea21c91a965e286a53d60aa726295a86499550a2a1043d3ea73108e51e1f439090d127319787a92f98c3d62063afd0e0a9b)
(k 7 11 0x334324ad90850b24ad7bbbc8494a7a9ee202a53d60a0d29d2648d20295a159aa7105639056482366e95d55314344290246d0c4369f5366a6c22443a7592568ad23480941515434c59295a74e613b011314eb248499a7aab526bf)))
(br 145
(br 93
(k 6 10 0xa139bd4109949e506a521aaf0a32b482a8612579ea31d293c4948a378a0d4b1f1ea3c54a1e331424f543a9c569524a4f152929509053d42acf1448813c506a51e24090555a862ed7)
(k 7 12 0xf513e2b53921a82a1e7b4eb3435b5c4c93a2649d7a91f4a5052f48fa9e5b5289f2759a27c852643da75af4b14a0f7429cd7a508359ee854c83db348bb5d3b2b1ea6685ec3d0552822f2b2b59a9d2642f505539eea539a2c15b1f15f2b848d70a58e9af117787b97e66cac93a127a8a566ab42855e0814eafd9ac916313f3590b5d11a4294a9fd663e2629ec9c52c852dad8a599b5e2eab))
(br 149
(k 7 10 0x2ac408a12965255c24849ae4be1a35e530f050d14f53982c4ee7320d4a2ac8357844a94214e6a16bc5c35ccd94885294f59786b8bd8489d66a14336524c8399e57aa513af5a9839a141ad3225d62f5162a50bf45b5c2049d7a89d428a2a148b52b362e13a2764a0e6bd42c2442b344c956264bd07da5907292ae120e65b20cab8ba95eeb3)
(k 5 8 0x8b9571f11298a2eef2bc50cf28287998a6c2ac3b844a7a7941a962e129529e61ed7))))
(br 119
(br 137
(br 93
(br 85
(k 6 9 0x45d4b21121528d72962f4b1257ea4218b179c9254e696af11150c57c96be1133d4a62f09109388892d6433f11e519265145091246abc44a96bf1b)
(k 7 11 0x23f414c418afd5568298c6c90bc426e4298d142858a236a1ab4a1d854a22d0916243d269b18aaf388769a31b143097aca4408a57e8a5129a2a72af788575574bb3462abc2c27ea2de2a5998970d23c55e52a0c3c54a8b28a9293d51525389ea8fa5c5c849458d8a2c26f210a9b6484754549abc9291b42a6ce2bd))
(br 85
(k 7 9 0x56c931ae9ca8c498d751cfc63939578c722c64a72afad8c705ac255a972be3f4b15e05f5b15e938e88b568892144e95244abc49a2d931b09724a41abd8a5691b8e8af648854944594f54c20d1aaf8bb1672f7)
(br 77
(k 7 12 0x99a367bca44598e3c5397ba6451e429ea629c88594c3c4e6524e53f4cd0f7894f17f2f1e25054566d7e36139adc8d8e6719a2727d28652285e23361a1941847ba1682a163a0cb08c759868932c750ab4459456690a4fc434c72be8f4b46c2168f3329687a662be375f318972150ec90a2a4a713258e21e4bb1e124955e2b5ee28c64984f115a6493187a1636bd)
(br 81
(k 7 11 0x16b48c63a64328d13e98b2946ca589497b6b9981f55e7bca4bd9c884ca4bd17b330afa290e0c2f15e90994d2c4c87d334a594a2e8e8307d37a463dc948d15ecccf626729272994583e9bc3e89966afc4a68a7ba675f8dc749493222e7e2be8b99887282504d69909ca2d8a92ca696d7)
(k 6 10 0x274f66392f4b2ae29f39879435053d123adce452d15ee18e296628714a6ba4a91a649cc5c4c94a879ae1c55b29a5a2c5fa1e2a4856495a24c872658e14243d394e9ec93339290998e99256d7d171b)))))
(br 141
(br 93
(br 102
(k 6 10 0x449cc98a6c4691242a8c39842cc53643d2622484a628551d34628a7459262125aa8c7aa9ca2a951214a42cc50d4d98c62853ec2a5316427aca4448449cd4e4783bd3d2717)
(k 7 12 0x1395156290a5e632f4468bd4288524c43d0a632f56b3125e9884ccc655d5453e2f3190a94909292c521a2abc4c529398634a53618a5aa849b136a5978a72aaad16a4291aa12bc5395a4ccee156855094544a94262b531a6e4228655a2450c68a3499a26be979cc2897a9b51c24af95694849cc445927438b89358889215292ad46f5))
(br 81
(k 6 11 0xa1868d5646978cd848499ccaf213290e62355e52aac3995ebd2c886cfd370bfab89b2fccd9fd4c5a9da68842a6c7d10acd5389b999ef5f10a949554c5494ccbc971d)
(k 7 10 0xc905295ec58e95a2bc5690b0964c8419256c251d15af539afc22592988af4363af70ca88891c3d11325361323dd174f2b4458f742a6e3a21464a6c42ab4bf8489cc3c5490ac9212ad0655486526d4a6166894ac4638cd39d4c4e531878a164985eab3)))
(br 145
(k 6 9 0x44423a9b23aa588b1c22d9af704293aa73d842a6536474f545c3c35d464758e3450d3c5393f4529218ec455e19241abdeeab)
(br 149
(k 6 10 0x3f50f4b45a94a288b52962f090bd848a5a62509ce2f452664cc50abe2e0c549b5ccd8781c58a8d29697a842ab6190a946892f48542554e2ad25e2b64266a4e13292122c294c2642ab)
(k 7 10 0xc7319313457b0914d4a59a2f52112f2984c1c314b5a68a535d6223a631e34d4a59b0f0a12b4bd4292f4856a262f12c6909cd4a0ad4bbc429cad5a8ad2254a736683351ec51a25088927a55478a12c61b455790d1e240a945094d436c25351d435129eb15af17)))))
(br 107
(br 137
(br 93
(k 7 12 0x5094b1718a4954a8725e2b6628b8715e9094385ea14152715e90f25416c28f0c510f45a964249450b14e329112519255885ea2e850bd3890f2554c3422c5095a719483291ea928449ab4c508922e42a58b81e64aad314418ca5693f3b912a543bc493927af94b1424690529513275786715345d12af143098f892a12870ed1128b5290a2853992c84aa88ba1289628ad929c67eab)
(k 7 10 0x2570f139a9a2c0cd99a3c78afe7e22c92d2c20d4a234a14ad8b330614454a4cc8b62a255eab24e2649d5795f9f83bc7c4ccfcafa58f142484a4a9489d82c9c8f95e5fd2cf652c9b90d1335327cfc949e2af242496964144ec967ebf4592712752d333bc7c20ca19e8ca2149d294ee315133f04ec8509aba4e11a44c7c939fafd56a3))
(k 7 12 0x509cc934342128f8b97a4345798d2945c47af50733133308a1849098692512d52c5de32313a28494a74f64d88b10a45881498ff371165499b290a94288b4cc3494a924ca765645d2142410250b1527291624c4b149c343c54a509292f4a18492121d2943452bc54f2318a2f42569b25637a84a762d34f229cad2959a58ccd770f))
(br 137
(k 7 11 0x4eb145493a95a3a56c9445a36a32ac22d3a3f4c555b344053a5e9322f4aa18cbd4a447a656a26498bf58a4ad1d92a6c53d0f8d837af51b51841abc2b51e4e61eb34590f15a418994a4bd87d1d234d91d3f42cc59b349b4288ba249b2cd4a0af41a249b2a68ba3b4f62ce4a795e4d89b5295a8ec9556c7)
(k 7 12 0x93a74ab21aa2a528ba5ea99cc25c85848858ea6ca529a9490955898a82c52962e4a5395152782b340f645cc54a2748b6692b8490f132409094eafd360af41c7c95a4a425364c59abf55c8c04e95a8b2048d39b357e11d57c1c9b2fd461015185fd7dca23c50d3cbf8ea6c4050f39662a511e8f931a7898a94c224e9d5fb35671b))))))))
(br 118
(br 117
(br 134
(br 79
(k 7 11 0x28e9b125a39258eafc2ce8f2b146698d744a3295892a9af1267115f86317ea326669a575f82c9c494698c159ce6b626c6094790afe8650d3995c3c1ece2111499473f9287328e4e57c5f9627bd4ca99cc4febe939587b9623c57e6304ec957f1124a88c16670710799a564acb37b9270c19ccac83997338284ad393ec1483ad56317)
(br 107
(k 7 10 0x28d134142e64a54d1d5aa0b5108f5acc44493a54c8451c8d8297a2fd6b1113f2cc774285fcc46997e6992913263534cc44d335fa2d6a1d42fe4a9d2357221442ceca38bf9d9a48d24b1d54bc45a852d393ec1566b1)
(br 93
(k 5 7 0x28c79087a6d1ac112537e264ce0ea1136bd14e27e7789a561633f2be0ea9)
(br 135
(k 7 10 0x5994e4dc844854e4dbc4449254e834c95524845cc951d4ede21748ea654d58afc4589b17e47937433195189894c1d2b226829dd26495050d28ea1566c1082aa492a7642272a4a149d6081f5172b29abf13ab3588b31dd42d3)
(k 7 11 0x25c8b20a415627f1273f1114491a6992e10a8b4e91948552bf10adf05faad0a44cf712ebf5a96250842afd5215258942d320ec11524c888a2445a656abf25c745c9075e8b326c2bd3a50b2c41d2788a4249c3d9171378afe8e32c9b2cc4ccfcdf0bd2e53654d3a4c532bf2865613349de2bf2863a75)))))
(br 94
(br 131
(k 7 10 0x44d36c1504b0a8616a9910ea56b84dafca9c4464b044d9c4af291ae2135360857abf53126829473fa0c6c2a5ae4acad0a945926d712b3e88ba185fa2c936b986820fe3ca4c2fe2a8b0faa325e22b92a65f95a172932c8bb0a5888718aa7caa9498aab4d610a3cc5456a1f534fe86f1)
(br 123
(k 6 9 0xa18b959c3c4bc2ce5f2946c1f4b3a0ae60a1539c92f94972b387cac9291b90943064a157e87ace5313)
(k 7 12 0x22a90acc94c4c8b86bcbc6ba4297c6d0f9b887945979cc10b0f14adf9e89926c9397c6c9788ac44f25fae656214a521e8a915514a521e936fc6c6b912ab0ea25e6fc454ab989c245d91b44dae237270ca5ccfcbf9590f44c87cacf61124cb5c4cacc2965613649cae3644c4292e3facca0aa290a4e6e6526e1fcbb1ae93959cc4ac6ba26821ae8922695a4e22b997888ae53f05)))
(br 89
(br 123
(k 7 11 0x46427643432520fe42ca65f2b119524a1c865e46c4e95d586528d9732f95c1423a859ea629288f27e32274b913a5ca5c2153e4b8ff2f95c5c9e897d6e3245d494864a4bd53a184865f1b54c5756d97ca6570f2629295f90890b252ba0a2e4acc943e5217e3faac9fa3e3b13)
(br 135
(k 7 10 0x21c4792bb2a1489a942268560949588bf2c4a1943a9c853a4bca8c4c8ea32b11522167a9cc86365cbd454a2e0fe49c4656a48a512e3f9263ba76422e53e4dc888b99ccac9bc85630508510e1546942d1c4a5254e9fd7ef1)
(k 7 9 0x37e7a9792f37e43091be2c67e35d21077428fe49cae5f050bf0b182cfdae3d5056f9154fc1f6a22832b82aa41d485126659fe575d97c4c9091d06b399972f13a9f848498ff2b35c60942c90fa6b87f9592b9cac434e4a12eb995a7e0b17)))
(br 84
(k 7 10 0x49b5c39a86bf23a18e4a90c4c5f8bf29c8f58850a9ca1afc4953a8db5e424748bc648bca444c8626f512b539255f92589bdc588b19b94e48413b4390c3d7e50517899294dc698d3252735fa7469c6cb995c1451a4a4a4a0c951d28d7e1ea8ea3d4128d9211e50ca494a4af15d85ca2c5c94c8d93a17e8b5c98c4e972930b123705af89d3de5e544a8ca57e739584551e27b1b39b244552578aee2f07)
(br 79
(k 7 11 0xa1c164e50e1e9d3c44be0e829071530ef2f31c25110a1c868b054e8499d4495158385fc1e226317e455254455f999333995f49c15732b20e2759635d2b32cc615384a0a53cac97a7299c1ca9b5ce61e25c91f0722ad713acb03cd4d454e8a135d732b4988292b659ae9d3c5a717)
(k 7 11 0x26e65c250520ad70a56f8df7ac4c9592b828c90adafb2c55afe26f726e29c399e21ccf14eafe863c49ca9478a75af0f12b35cc989864cc5ee32ca71ea3d54ad7908649ac65c84f7256568df64c4c90a26d72291341ca715ecb20a173119eb5d1a11335d5a35d4b213c44787353b063a32c87a9c4cd132ca3d6317))))))
(br 105
(br 123
(k 7 11 0x9da328f88d2c5279584e63e95cee1ea523e13b213449791b2913e46b1e56344c716663cae1ef5020e76c78f9172f499a770d5f8a6c7c94a1b2f598a516623f3b63ab59617a639f4558cb2cd8ea529e27ccb132b3ab8a5748cb29c0c6a142ace5e7395c24308a0a3ab34290d0a52663a56a56b315ad16593f43c8f14b52acca9748830a3acd1752ab50f08b4e9572b0f1598a1868f154c764b13)
(br 135
(k 7 11 0x13b8fa56a5159868a594c4c4c8b31671b529214e8272774ec3562d71134597611ebd0a52b51ec714a142734350ab39d847d324f5ae47af4c710d42ace36264a115a4c942d7038a7d6a5555a27b114c92f509cc21566a595c241a33b9b8276772124268afea623c4867297acc82cad8e30497a84c7113416a2a911e9cb4421d1d508a9539ae28453aa49d59c8636f5)
(k 5 5 0x142b32f42c5662657b0517a58897bc53a277254bd530d)))
(br 101
(br 123
(br 104
(k 6 10 0x4953144c8dbd459a8431966a51334798e2be1a4360e831ea5895352ce44d88da65ea1171b16625e3e7331d4b2b2524a4b3c955e54c22ebe196965152f2913657bc626ad)
(k 7 11 0xaf3d50912e294c92a6adaf87d5fc4c8995e46a3a1ea730b28f58c5c5a9622bd9244caf46c34256b17a82765ead2a68f8284e6850e69d0e69797cae120ad3fd2cf129632452c76be850fa7aa5e26b309b958af3d6721074ae82989648f8b395d742ce568ec854a07139822642a530c255ac7))
(k 7 13 0x2cc1e29d1e29957878a649d45c349383993b4b16235d3f3346e2e52c2c4bf25c732bea7270a59cd6249c6c848a11458b8fab15792f15e4fac5af338684951156abca51333c69286cbc9982cccd4b0563849d5a2b57622c972ecfb131270ff1b4cbd44b91663a945694258893a9478a85064bc8dac6a6117372b227e0a9720a4356283998a12371d2ec78942ad89abda307))
(br 137
(br 119
(br 93
(k 7 10 0x12d514125ac8609f6aa7187ca4179324fb5fa0864d7e531b1365694237d4a164afc844daf6362f51e2b4b510aa12bca555c2422c50a4c9b9d854c94509532d47845c942be422865b5746d562941f5a2a914390ab41762a8487d9685d0933ed3e36a194bd4549620ea7750847ad4a92c5ae2c45894277242888429dd434f3e822a6d50ca438af446a4284a36242e987ced370d)
(br 85
(k 6 10 0x12149444b243db5c508c25491a831ea5688964a5c454ea6b99222b47a585724c35e6290a3b0d9fa2c8494728f3f419ae8ea8c499462a51d0d69f8898fb5d5f1b24a25c8b9595a15f1b64a3af7)
(br 81
(k 5 10 0x14b4e9722fc3dd2e1a3dc234b11ec58996970d41d1c8da1a37d154a4755cc7422a1ad7)
(k 7 12 0x1eb3b12e3dc3c498d63db7cf704e9edee1ad2f4b13a07d7ab255224c8ebdd0b1b282b28a0b05ea236c92e5ee0fabf86a2c444b94a494abe963a52f106649162f52f079989d2e5be4b48eae4a7ca61e2b46f0bd64d2c1bf5594c3e3643d4121e95ca4465315c91e4c525a28748572764b4b1a25ea165347475ee2bc3de8e831bf1d266496530f2524a64a4592e4cd456fb261a9b))))
(br 107
(k 7 13 0x3c484c844cc428f68dd1c8d9573f4bd462c5762ec4e972f145c34494e222e420da46aee1a46c8d85aa1de295a2ebb83aa44cd1e5f94115e7e222895789491b82a94869569310d288e28f5daf422e7637c854545089faad0b658485c9173f1724ec3cdf16222c7f95c6e0a1324eb7c1a53a4c9528b2c2116995fa8e1ab3)
(k 7 12 0x344bd1ec8e8fa8b09d45854a2ca590d4a553253eacc4ac54c764aab11651d662e4f168892c3d1d86892ace569b0a514a6095af53dcf19085461e8e89d64a6c4d83ecbd1750aec5d88ed0d374da2e1a21b1d3242bf212865282a1a78aed5221a788f156aed7a2b458a745887bcad3a7d07bcad3a9b14f3d4f73e9361417a9ef2b4e83aa847ba1e9d5c92b25f0f4761ac113225d7221e569ee8b52af566df)))
(br 141
(br 119
(br 81
(k 5 8 0x25f0d3aae4f50a125e9b84907235eabb1395c9521eaa126d7668c74486120fa54cbe1ad7)
(k 7 11 0x287094341926d1124acc935d0abd84cf429d163d864c250d3990943527211928ebdc4842954e8b2a6979534be1a9b318a9a6c8d0f33d0a11429b86cbc2d4a915aa54590d2135f4ed36295453d51b213992f04dad61243deb2104dc74f587ac526bb2420e6850c917ad742cf417a859e87397a1c4750a52c8612172753242765e90962d7868b93d486c75eeb3))
(br 111
(k 7 9 0xc721a212895ea9c82a6c90a0ad7087242869cd4e14f90b1c6096a50c353629452af4a91530d6baec3dc3d963055297221495cbc2f50a52c8487c16121532110a414ea2849d2c84da14a190b05ea10b2f484b1415aeb3)
(k 6 12 0x83a8c4761a9b12b2627543d7226d4f4ae3a24254e730f7aacc22f4b09b2b4a9a96420f29b2c61a14a4dc857a2c5213d44398d530f5d8a9a774b11654d3b54c354610b2f24a7a94b2125f052c566d7)))
(br 93
(k 7 11 0x15258c348697a2a458c35e33312945d5223d7a4fd0f958549633386c1c8490d6b8d709b638a186cae1edf0b18e88bb043aa848ea2eb15781f55e3cac5ae4a492a522c61a2c68aaf83856877509cc25e5e8f43c5a8a5186824548560894c3543078491d3d48b86bab4484f2a52841e6965765e29642739483994b2114252ba5561d2ad242a563c2656ef)
(k 7 11 0x1291524c9630d2e450a4258a741fc4eafc4c9428e93e6b8485fa14a518ef587b7c5284e94a3455254e1ec77a8c70858693a639f4a5042b7d560e234afd3a63a6c4c89d5f89d28a25ea9a1682c110a4caf5be738490f26c54e1e8b25e1fe9e87a4c830ea528a8c947586b7d72f7)))))))
(br 130
(br 117
(br 139
(br 88
(br 89
(k 7 10 0x1211732f2730d28a9cc4c2726538d733726e978e3324d71c6336b69f9f91d93822d1e751167d9cc6422b61435393f89713a499fe5e878a4a72b90fa9cc349ca5f4538d3f2b116585113c90f35c87b2c9395f116569f4e89712e4391e7313acb4e4ca1549cc74db3d)
(br 71
(k 6 10 0x9b99606f21b2d378c8e5324bb83ccc7a8cb9e8cb272d78c93f838c92c2819ba4c4e48713d729cc7d648729cc9c9547d5db8c3f92e5d8bb5491622e7313)
(k 7 11 0x4ea4c86a7c0e6bb838499cdae12ebb71a8424c4e4ea8b12e45926e527e0e395c627c3c87f408959f4959e53e936bae41772f4388135c3ec3d2643c7d4589334c3ec3441cfa9d0f2515393eb8d3ecb116256878814fa2e4622c9927ce64f43ea7c6bcfd2635d3d13f191cb0721a8793f2b699c6a7)))
(br 79
(br 113
(k 7 12 0x56e5e0a927683194f666293154e50995d7c5e90227481a08bd2e4b3908cb1fc95abebb509bc4841f54190c66764647318e6620435a8431c4484d7e56970b09f4c6434a6a8a7d399212729ec4481358630f26b1cca4a7a9c9fd432314a4461a5049cc450d15319243253e921514bd29566d3)
(br 134
(k 5 7 0x1a73924f5b1a656d673b48c8895b8391965cccac933a6853b068a4ce732b)
(br 92
(k 6 10 0x21f254cc0fa40a9d33399272b09749c1c5cc3f86b3cd2d2612f4f4f34b27b2339b5c2067a9287925c818c88a9e4a49fc9713b39a0656b3)
(k 7 11 0x69cac9192669b2c49c1c9e8a58c92f95acc102609432b53a0e56c97cad66730c18c933838932cec28f065c4424e77599a7419294d524658936b87759d06320d674b2cd72821b48160ace7a2569312765c8c92a3224e819e92795acc1f5964652b598556bb4ec232c65c643e92f59cac99c1e8a9d))))
(br 70
(br 113
(k 6 9 0x3f94197cac29a59409415ec74212a10df849239fa95025e890cfd52bb21a13254d04fa1418cccd1e12f95aed42e5)
(br 137
(k 6 8 0xb0883cce6f411ae35e6e2ec40b5ec33d0af4993f458bdb08af2c28b116c19ba1b391420df8ed04b233847b042bd52a10fa6fa057745)
(k 7 12 0x13741c86a6ecb176658bb83a562accb9b94c959ae43caf65c8c4f5ae32c3a97672a3e667311e72a1e43c9ea328f65919435ae2e497d7c9f91e470f25da5e0e14d2154f1d4e443d4e791522c8ea8f11d40b5e6e15e7921abb95a4c584d78684e52fb0b94d7838a2ac27d172e90af5c93ad743656d3)))
(br 142
(br 80
(k 7 10 0x9e8479cc5791ecb9b8af95ccc368d7558a91ae7f2ed0247a4ca283bc3673130851ea9ea5d022147f558f54ac16f5154e6f42cf47f39acc9c890a156625c73176429dc4250b3d4087d14d564e68511ecb27a95aedcae3)
(k 7 13 0xfaa9166478aba69d2a50e54c869d2447b954a2946b9a6991139ba4c4c9cc44d12ab132e35e849a9c8d8e6559d2890ba7d1968393324e6e89a3d5212e2ec9bcfd4ebd0fa1ca972f99a39a643e91e5daa42cce3479be31853cfc8f166df55a95034111b38e0e12e2153949af459aa422672a59bc842ad12215660ea42902ab4787323c5591e99a24498932f8e681538a72cc8f272a0a2532c1))
(br 151
(br 89
(k 6 9 0x24c7b8de9709d2848a7f0adc86924467b0f0851cd424c93a49b5c54881305114c94950b242e63295a7a10a3ea64a1295c739)
(k 7 10 0x729ce0f3317713172898879ca9d659aed30a9284e63953a3946ba26bd5c872c1ccb13ad70d79ea82a2c4d02264a91527318a6b9524dd411776150a04658e56ba743c8e583a2627472abdaeb922a4ca098a28ac93953a2f4c932ca0a227d2829cb15321f4c519272a7439682a949852a051e242c92ecafce4b0a42a0b9542e3))
(k 7 11 0x5594c7334cafacc658936b93d4652b598dc41c50accea1c67f2be561f4a1728b9166a1156996b98c9287f2be560755cabe7226f5d6bc4c44c59cdce39c9ca1256993749dbd5b6bcfc50913558a171aec58d3f9ba262f4b30b28122c539667f95849a042f55e8928456e369ba6437d3f27e89c9d029d6b84eb5ccb38c838e395a6e7f2bc24ca183a6f3f728a12ac4495250b8d7633))))))
(br 114
(br 132
(k 6 10 0xb92751d0e63a57a8d0bfa3a7e1725dcfc4c91b3791b5c2cd239b828902574e29d0a0a148135926b98c899085598e6a116639a749395cbc9e839c752f9b93d15588ca6570f)
(br 153
(k 7 11 0x8b2ac730a9459574dc8c27d7e23caa87d266cf2371cbc13a86a7d962cf3d4651e2a4ab1528f2743ea7d7e2fe572723257c4fe328f296afa6e866591b4650d50d7e23c4798c54cfc8c87d91a7dc62fe56f717e08590afd162a4bb9f84fa7e6f11627ce6bf9d8234ee45517371166f15ed30f64d8a945516bfa3869b8d4509390ae65f07)
(br 160
(br 131
(k 7 13 0x22b3745895d7c8f27d2f162549722e47d4eafce611b455215c9215fa2c5ca6e2a49d5f9f4c7430b98c89fcde3a27ea1ae460cde4257c9dafc9ccfe36a309fc644e94321a28478d92146d72930fa29c9fa5e7d4092b485274e8b0a8b2f479472bf2b0992a49d3e91f3f8d83ecbd2727f1b4ad72d313b4de3a1de369091514321979210b19f672d323a90aee7ee3)
(k 7 12 0xe650a860fb2f5986f25cbf71cac12b4650ab312b428c2d39f8a187d59afdee4fc3e8a9599455bce6275c6bf9b85b567371672b1424eb8c2ce6e7184129656990d78c850a147196669aa6560992748f599c7655b66e7d97c6c4f87f23d2b27c4fafc5313e4797e633e92b4c93d14f1905f8de9d53cada64f5194dca38ff2b13d4ac5cc650aa70afcad427d2864fc53a3e6e13b3f95a656727))
(br 83
(k 7 11 0x28a9ca86546771d15f9bc844de430f15f9c95f9b883c3c28d16bf9dc6c4f84c93b40a7da626432ac567271d288880a5288c3e56264b30fa4090d4ad1a58b4e4f5d0b37ba7e1c6bf9b871cdd2109390cfe0e0ff3f34c5088f58ace4e2769fb4c5452145d0e1f6b)
(k 6 10 0xa1afdef23111948b11271195c3c43e5650c59cae4e4353735c9ba6ca29632b38e462728887d94cae5e1ae83a6f1b11e699672726e8a9c683cbc49d0f868b3304e39b8329a75183c76d699)))))
(br 134
(br 111
(k 7 10 0x4fccd4311da1afc6293ad713eb30d72ce729b9272422fc9ba889b60c76870f1c624d4335ce34689fdcc90a033714e4dd0c5e932e38ec6c5da721827794893ce5333d899d445166f011334db044cea24ce0226d835f8ec4c719ae43c1553bcfdc6bb0771ae7ed746851a2453a2c388c52a50260a3435cbf38d43a8a663a1ccd7266a286b9fb8d3f23)
(br 146
(k 7 11 0x1474acf717f2728e93b5c95923a182998277a3c3c548bd4c8992f441d76a9408c52ed422a28106da8a65831d0c15fa0e50e1e18ca32c2274ee5face4e4acc141c9086fad9ae0e6428dabf1bd82225a7279d95143e469f)
(br 153
(k 7 11 0x12b256f717f0707b24c8baf8851725fa2cea1527d1ee93d16020a157c1d3f5da3422e7e3792b1478397e8b3a976b11629094553602215820d3304c63ba3c6989960afe4e4fc45b2cbf17ae34adef1d14e6591132c60d0d7e1dc609ccd3958a1a568ca9ca1a8e9b286bf121a68d39cb8dee4e51951e0e9f)
(br 83
(k 7 11 0x87c6d370ee6991959c9c4760e34c8e93eb3938d32ce1f3b0465969f59e4e2c45fc04d79bc8c2873b0d34696329166499a64a5399dcae1e0289032b4facc5f93ea3d0c1aece9593b36b4e4e40432d434fc9c9f93f4fb5ca6a870f91d744ed371a73f8e93f4e5378d84767f4311d3bb4cb393822e3b430909635b9fb4e1f6b)
(k 7 11 0x35cf70fa6288d54834e72a1c85722fcb958c3c878d711a9ca52f72530f95859ac43994610b450f7959f5669f938d719aa2a7e461ae19ab187ca458c9c9f9070ee89a870f08f2fd6727a89294e5824dc2fd672780c76d699)))))
(br 144
(br 79
(k 7 11 0x1a72b2563d4f737e872314e2cdbf2741c9592b97a4e2e741839cc8397e6b9662fd0735d164953324ea2d04fa21ecb35cb0cae1221e93b4d434cc93a1f3b1194ae9aa1a232353a7422e863dd2724ed78c92743e4a3dc84cbc928f784d86561432529d3383ae4aa9be59c2a64b4724aa3ccca1c8c37cbdee4ce0ee3)
(br 89
(k 7 13 0xd7054a057eafcac959ae1c7374acde26c931029d095a053a719f421f5b4ad729b9c66f9290f3dcb08a54a6bb2b848a114a9b26e9724dbf2f1020a39bc6c3066f27a091b4bd2b84871d0c3894a5489b60cddbf1d24e4e5113e90f459272567ac3d4e43dbeb1)
(br 69
(br 131
(k 6 9 0x10f494172af0c6bfa1d045f98333139a1860893959643049d5f9727535e835f14e5c90f4045f9d4fa50446c050f038d0e529bc758a1bc6994f3f10199afca1c3cb36b)
(k 7 9 0x8ea8caa9ccaa884c76862c6c32328628e53d0c649558e8aac754f3791b7c9b8df15e5057ea3a3b5c5788ea0295cfd4e5bd5f2359626701494586cf2b25664d0d7ef724a4fd7e40525ad9ae4e51b9588e9631b2e6862723b8cb46962931025896b46d0e6f0f))
(br 94
(k 7 12 0x1be4767f4320228c932263a24e1f3710fa18538c549c3e6e9b0e28784d9472f64a4a2671b80afc28e3623a46cddbe495ee2a4a30fa92a6e5ee311238d761732f9292f12e4db24bb9987728238e3b3f53c1c2e4af498bf4b9254cc399dd4a1ee631cc7bc8c8dccc8795e93102a2aed3614c5fa1e7324ce353cac958699947741c3da826fa254a176631cc53c8d3641c5ccbd26d7)
(k 7 12 0x3993f8dc1c34ce33e8e31bcbf34cb32b2ec25e9b9dd2b6592f7185dabc9497271cbe0e0f68d25d7f331762fd0f3d8c92e495cdce397c943dd0723669caebe2ab2b5f8d324d1d0e3469030110271aee7e2349ba871d126b187a9c9b9028d8a1c8d1b5f864c6dc6df)))))
(br 149
(br 79
(k 7 11 0x538d32cd0a24cb366cfc2046da0a4b270c639839afcb37bc243dc60c26464243e94e83a4c3e9d2d32cd0248d2741c1de132f39d1492a12459091ef2331733318f70f2a714e2fca77bc8d333991941d0f498810fb4121f2521f0959ae49286997f251573990935c8deee3)
(br 84
(k 7 10 0x2530f137516028d1194e66e71a52b14bc2c5015788b1ed7e18d27afccc8ea5f251767b8b31664b0b90de9d69964bb9f893a8e4b0e9a39657e04e9fe6e1a6a71fe37272724fd399b9721fe3707af9372e519167a28b32767f1306f5987f0fe7d2cc6e5f41)
(br 94
(br 151
(k 7 10 0x2255e429769b25c46cdea51372e53652c94102b34b8772cd4a182731121850ab910a4b976814dc2410a9b25c9ba365068a93328b310a9b1363e820a151525cbe934082fbdc649fce63248aa731140433d05c699)
(k 7 11 0x74c2501037a0536538734cb045c884b5ebe25d7e2e44d94f29879ec5382be23293e9115ca8a2bcbf57e664a4f72530f1833784a344d842a4cb338d4e2148b2ecde3f9073dd375789b24e35d0a991ee93a5d7e15542ae4e30938d9c7632cc83a369ccdebf41))
(br 151
(k 7 10 0xd7aea36a113649ac44ba044292e6f14a2d2b0a054b2235d4e943251721493aae4735094a524228df5d4e87f26c1fc6f428e69d24c4e9729740c24a0909a4807d26888ee9d38c7b9ceba0ee851cc37a5d0299)
(k 7 12 0x1273367e5fa0410a819fc24274852041153a7f938938f749d029d26e46dee2764e995f85ca2c329728510a528854c92711b4299a1fe4f653dc8a9d049a36d73dd0a2849d93829a748b66a067f4108b9fabe223298783fc9c93afc408fe45cfe82b1)))))
(br 159
(br 94
(br 113
(k 6 8 0x5044065f131924e454d06031b0c92ed36469014fc8ca0850e6701429419c808e8920683075d8519c4a8a05bf1d)
(br 92
(k 4 5 0x14111b0f093a08a746b5c24e1ec96229f)
(br 85
(k 6 10 0x6bc6d131239ba2644d236ba342348526e8153845a049ea156635cee0e28d28280a157e215364dd43246d744d131d)
(br 64
(k 7 11 0x49cbb23693b5c10a77598771770735cb3528bf518d72cd26192a3202649ae8521e37a46bb4dcbc5d894a3691a6dae8d24aa18c91c60e1332ec936fc4d07a29073154313253936d712523a4eb337e364cc459463f98c83a4c406ca24d136b0dfb8c8e6f1d)
(k 7 10 0x11651afc35d323154677080a6442a8d7e6b9ac528774cacc9186bd06729b11aa192f4764a10a46b04b1d060e19cc94045060e50626c550ca0acc59a4a6fa82d78d95912628c93b590135e468d0938e913809136bd066e65)))))
(br 84
(br 160
(k 6 8 0x26e8992c34e0e3dd078c8e34dc5f9c72f8988f2cc83b4c23c96bf8dc045fa0e71a7c38e264a41f63292b8e0ebb)
(k 7 13 0x50e469f1075dc7450d0794827a776fc8dc637d92a111341d7634c9314649966c912371aee5e41ca73245585fcccd3478bf41d321668f0ca93649c41be5f1547d6491341d76818e883a748f2769792f9286b91b8d3f510749f51621e9937d6657427ce98ca273347847a364b1c69f43d4eb11334e63691a3249c71c8d3e1758cccc38e2638cb38db7e5e2cc83a369ba9c22d7f33081898a78db7e3b01))
(br 151
(k 7 9 0x991be71ac471a846fa74a19398c8428fb197ba1e5953989d7469a1e505098dd24b0837c4c4ec94505ea35d01b0a664e5044393e5056d2fa64899412393e6f42837c4c88a82b0c959a09b608a1a8ea31d0ee49b5c429d256e830127dbe81)
(k 7 10 0x129495130ba92a1205cd948ad7a08205af4166850c95419c88b214265ae81132205831d1ae9cac5bf1b1424c85f132d7408a10fe2cad740a7489a72216021f49d1ea856ba648a21c8f0df6b992811b49c9ae9958836a3c2d6a0cdca8c95434ca063a2e436a3c9da053f27))))
(k 7 10 0x26f1b06bc560e41c698e6d78d9846b8d7193073d91b3dc8dcdc8aa8a8dc1e3a494496369bc761e1c6bb24ac943c46d364cb5e5e8112f8e87ba5ee39186b8999bc746b9c72f4cc9b8e397d06370124a28ef7054933412c57f3710110ad7378771c7013d5322ded784cbe364244266f1d4a484cbc50c961eb3)))))))
(br 123
(br 113
(br 142
(k 7 14 0x57af4e512f49676c714d48517998528814cd365659ca4a4b5f9d8184812658e5452197a4b3b46ede730a526e7e9984fd4a81a88bd166b99084793ebd14e40859cf5515ea96020de3fd3d072a32f50a1439472903179d88fc5c294f69f998429023eae472a96564ee0e972669f857ccc4dcfd7a29286a4b3b4f91b24b235984294a4c984a1638ab232a58bce4a093e59a1a2bd7adf)
(br 122
(k 7 11 0x64cbc65d044bac42c52f31a7e2c52f8b84e4fac934e56a92728092f9592b11750843a147328d332f2c592b3025c5d219d8971cc2893252952d395a7c0fa50c865e1254fc5d1f9d9178d8a90de144813ea743ea949ca8656c7)
(br 132
(k 6 9 0xd148ca0c5cc924649464c7e769f09d2858e5989d25c47d42731a2a53d841942c70735094ad1468344968525c2ff5d25cbfa1923ab9cd3f2b)
(br 92
(k 7 11 0x97c84ab0c745e7227b2f0811f5529cd05cb1b049a732f2d8469cc3e9669320c962734155cac9c846cfb1947d2f2c5ca4f820d1a49b1c504b14992ee512646af42247d9c92e2731739a7c234e64288d4bb4657450d1588bd25ec79c841b1c46af434c972ac83a0aa45395e5492ed19591b47c8f8a1378b72f2568fac5ca23ed149495a4a8fd0492ce4539a28f8bf92c853f3b)
(k 7 10 0x22f39068a362f0127e8fa5f2b1294696297850907418fb941ae7a4f6465063e92a7c63906808c72f4d195890a34b108d508fb2f72925485230fb2f4f90114b2b2f44ae02c71333447d2788fced236388311a7d95b94918978f83e9a3234d8d195a7e8aaf)))))
(br 105
(br 92
(k 7 13 0x13b41cb312383858c8d67390ad97f0d47e770f12154a1a21b3b22d7e8393f152c727655c5e3e47d2359c7422d6229c831292c9074f1451646b46962bfb38832a49d016c4b42a35a24bd52a70bd344969714eab8f92120e5353b90a728d14f2f1264b93a1cd3945ac61a1634f01ce9e8b58a74a096297a5d672b)
(k 7 12 0x4ed3e13e55c7c4cace5673608bf23c27e961ce56b35ec24242c7658b1598c723da225e47646b322e99b2e324ecc7065a04ab8ec5d213463e8382c9068d106b11069f18e7d0a0a04b1484d1a2a531f13e27a818e89f93ace56a512f5992f47d8e688276426892f639f468a3c548836389f68c7e762a4d11824053268ace462cc9f166c1344295a225ed154ca44e8d1548b352b1e56f5))
(br 101
(br 89
(k 7 10 0x7b2c472cbd0928243d019792743d624bca92c5a2cd093ac62e878a2c5c8099287d252197bd48e88f668a7aa49924eb122e909a32f7ac6c7a99a264b1132d1334a52f84c9cca53363e8789319a7f25c2c3094e9324b9ce5f2b)
(br 153
(br 99
(k 6 9 0x90a850908f23a8310639a35421bc8b1cd3212b4651b1d54abc4667254868d34379572139a944e8d14065e256818e92b47e824ad1910687b451acd)
(k 7 12 0x11d23b0d21ad1394689523468a86866afc20da254abe8f2b0d1399191564793c4b956418e68111d55aa425c831ce8ad15294111f1d23aa0a04a2b459a2348f1622ac8f8eaa4a0887a3c8358b455f1721223d0f52895a028e8d146afd9a242469cb2923b0d16268a1a0c29972d155e8b))
(br 161
(k 7 10 0x5fc34d13942364272858c861e8b081a285798c47d0283948af13a97962cd86a364a50d0d15797f4528b3b0a5729532f39cac3363620272a3c7a99a931ea6696152952295ca73978a5272cd242f5434459021327368d151a29452c9c9ca1acd24e8dbd42bd9241d156317)
(k 7 10 0xd123ee503e9431d43e0e8fb1c529322354212f3e943295487d2828ea85ca47ca29459da85a32b1ca3455e4850d45846a82ab8b850c7483a3e8d638d120454a3e50ca454aac4c88d5488d4251d50b1c152b12355f0d95a0c928e531d0d8e8d139447c5d0d21ec797863a2e405a2f509cc94a7c062e86b3636252639f42761266afc4be12a1058a747166c365693))))
(br 89
(k 7 13 0x8ba4b1d13a2744ba05362049d39c2434652a2840d053acd0832f84197c294b9199fe9e8f88fa1ea53d917265258e87f29e931cc848a52649e9b97b1c2a53913643916499169e1f4d197a4e3443ad05276692b1bf4757cb11a26fcbdea12f4d97f5b0a12c6924e61a485eb4f0995fcae3b1b05893a737a99a2c458a135d23a853353624b1d638458f6f54e43993a9f475bf23)
(k 6 9 0x2a5cab93d490a1b1d0af14f429525f8384347da7ce536c714e95a3e19a8b0cd4990d39c5c5c89366cad7e18f1f19a2f53610939cace546925293213945c8854dcfd2b8eafe46ab)))))
(br 113
(br 122
(k 7 10 0x142c71be4ac95b1e3e18e6f9769f25628577418bc249d8d3958a15d827e7665b1c54962df286398baa7e8d54962bb8bc84539be1bf2f176b19f83d93253cbe564ac39ac4152c953880d25332f37d662a5394950913a5492123542df63854c0450c84274a9808a95da34215029ea4229499a4c745dac62f1b)
(br 128
(br 137
(k 7 12 0x13f038abc5d9f67ebd25ec71374bc97cfcfad105794a991f57a137a09f5521527d958998687d099a2c35a31b17a6889ccbe1a18e6f22e63a3c2f4df2f3e89725ec7528d12d6c74748d21b2f57ccc8d87d978bb8b825e77a2ccd398691d0fa4dcbd8e21a1948da289b8e94513fa8a8b1d3ea648da95a2df)
(k 7 10 0x4fccd3f04eccd3e4bc2847d72a7d76345bf17117468d16f85d9bf171773f97c6c9786faa4a090d4cb1c0df3ecbd3237c44cbd4ad1a282366668c652146c4cdca2333f5e84fccd1b1454cc55a33b83abc6f8a1a5cdf2ee7e3c828e7e57af44ed32d10bd57c860e1a259cbc2f4d15dcfc4cb1c64b7c4543bb7da215197a657aaf0e60b2c729e8baf50a2f5175d8c70fed16fa96371d))
(br 137
(k 6 9 0x2832b1479f83ecde560d3aece45094abb4ae5e25ebb28a1f6832b46b1c6998eb3a7e47c1f542df28297d9d764de56d1)
(k 7 11 0x1764fb1d2b25e4660e2841eea27d8fb940b18fcad524448da3e95a858e143231631f728479430747c4465e8c9f42328da470747cfb4568abc2671f95827d432b4e52563858c6c99c7dca2922ccbc97b95071564b94925dca25c5792f3b4fc7da2b91ca31c2054a4e942e5085514871f542d1256176a17283da56a168a341a3335d8d39d8a10975cb451195a7e3f09))))
(br 111
(br 137
(k 7 11 0xc91aeb30a52857717176d116613a50ce4d6505164949ccbd36136a1136a55db1c2c57608180a3b1b59a2e21e811518ec6da2274a5139359365da8443d662046d4dcbc4e5362857645d068d10268939549831d63bd426c51952bb408b34ea2e4744c93ab326c1453bcbd42bb868bb23a5d9f41772f236ba4744e9832f86a6d8ee9)
(k 6 9 0x11f1092acb38b86b957177485dc5deb2308b31d1a474d78b8a747cd75d853c0440b5c4c95260c746bac4474b19ec5c2865e2963a58c85671b))
(br 107
(br 114
(k 6 9 0x2644265e58cac84c6c2048f5289da9d0923484cbd3acb0b129ca52529916290a029d9da56d31175d849a469d65851ae4b108b5ca942c62e2e47d4ad1ba0a744ad234e8478fb418da65a707)
(k 7 11 0x46cd345c844bc3f94e9da5f1b59c3c08d4593b0f658cb2ec2c692214739eace3717035d2c8b435a64344e8b186b2c22d722c44e6569da761ad30459332b94899868a124c8b5c84e6474924a84cac40cbcb14eace1e2127f34c8b13245cfc4589d69c5c558ab5daf45d8812c48b4e9321629d0af659469993c3626e9))
(br 105
(br 131
(k 7 11 0x9d3ea3a2a465a668aaf29458ae4152639f6260c7998e5a597651656a95784ae8aa90b125691a068ae552899c34a0b94899399190f396668b1414b8734e9265053345cad72e913a5c880c752f2032b14e4be4b215489ca427d12197c9429657416388e9773f2832b43c948a5639732113f4a5454692b132479273f8ec6da2f5)
(k 7 11 0x4ec849732b4041531343863c4cb1274fa0facb2a40773ec3596b15793b14e25e8114eb159ca54a2cc58cec4ed33a7853c8c86ceeb64353f89a2c4688d116b14e92f2c5272b5cba44ad2114997b457213292a3c80a9d2b0ee9294f2115242521528929ed3a4cacc54549478a946839d2532d18d92f07da7ce513242609a33b23e49cad8ef5))
(k 7 10 0x4c9521cc46b1d421f48bc8d334eabc95a364ac959cd0691845a0457a747331e66a52462bc9d958d131e1e22c94a8eaf1269d08b4ec8e42091a2d1a48d632131c49c5c529321f49924d6222c7f24c7346b4636f5)))))))
(br 136
(br 119
(br 117
(br 132
(br 151
(k 6 10 0xa5a6c649ca9716a8a8b62cac9396963244eb957e12b5caf4c90a1d8652e54b9ac214df4e97228e53472564548a96b3daf9292e52e9324a9e91e17a9b29652bb)
(br 137
(k 6 10 0xa1ca417b5357d0a2ed4a2ecd7448bb5acf46b88d274856495f5dd94b28b35296a10b314a521aa84ea5255d2e4b47)
(k 7 12 0x2535325252acc2747327a7917ae9a9c949dcc4318e60f33d3a6a65cd0c4a6a6a58bb24c92d4e7e38c71cb439a2b29a19254a44bb8e770725252e5a38c4fd2c5a94a94d4e7a0b5a9cf663172420a19c75f72afe6245c649ae87d4e7b1b13a5c8799484b9ac5fd1cbb0bb4f4f22edd3533195f1acbb242a71294f4f22edd353398d71af21172e94986b484a385693a73afafdc72b)))
(br 134
(k 7 10 0x25ab514b9dc945aa869c95f4745dd967e262b50bb9f8bba5c968f132769c842cc5395a86bcfdbf1b09b5a84fae9554c5be0996fcfe3a17b2d4f93b15d4d8a32d48553cfc4b5216fabb476b85767e98a6c928735aafdcb2323628e451d29f9695316b130e372ac67317)
(k 7 11 0x4e424cb348d4e2742cd0abd6f9235acf4485235391d5ad0c5288ed0d7f2524254c9ea732f4b45ec756a23b3f0b95e8e372ce497c545c9e271cb471c868248452e433d12625dc72d1c7158b85e84dd1cbb898e62ece52f5474b1592b279a9c3c54cd64a5533eafe4b07)))
(br 113
(br 132
(k 7 10 0x27a90aec54d5e58d771f13d5dc5c18b3d6f9630f6a0c863e83cec5193b639be14adf5dc4c639635d89d26439a344c94a7944d212fdbf2b2aaa78c54866e474c53957e4f5418b91313a274ad3994613a7372afebf1b)
(k 7 10 0x1398993b47d2bb1abc4ac89a6d321ca5792b5ca26fd68b1c1a23eac55e22f2d5283e8529f5fb5789aec8985c92b52cc421d8a52cec3167229577137eb7c396822fc98a645d9f69e2bcb944da244d3109b29c2157a7d0e699a7c761b1b))
(br 137
(br 93
(k 7 10 0xb12b44496223d5a751e21d52e0d26d1167555886a247146b145895a1e2949028351884a24bd2b4b555b5c5891b4343151a58ca54616b0d4b9f45895a5e8aa9450d2f50a434589f43e9d22c61a830fa68a12973a91b3c43ac356a9b1095598e424c713d84c6c22e8996bc48a27ef131c55a3663c264208e892be9b25278a0dbea5)
(br 81
(k 6 11 0x47d0654c930f137e462f65f5b47ceb3923e21b3f46eb71d2b68d8a9d5c46cfd56d709b0d14251aab9f83e94afd0c30914af10af294b9789fa849d69747)
(br 141
(k 5 7 0x37c1928ed7d268b29621adf19d7e9b126849a2344b524d5e0f1afa4d16ab)
(br 69
(k 7 12 0xc24292f5727a9db7c247554aecb3f09c9d4ad21ac9a58b09e286a5cbf2ac2e48ebc6835f9f8b93c49cc35bf5b10d3c6962ba308bf42d84ae9255750b0d166f19f87ea14f163d1c388ea638972fc4692bb2a3aab9f9be93)
(k 6 10 0x1a35b21a6cab07d64917ad8ad212ab8fd2c434f14192e48c434ea973c67e56c4961286d1e9632475494b5264418ea64c2556af29612e91dec3f68f4b4d852ab34755b1c25e763da962b64352d36df)))))
(br 141
(br 132
(k 7 12 0xe51ae10ac94989312654e3a649536b9ccd73d1122828ed8ce608e35d54c549c8445955314e515a275cb4339afc27aa5449364a53108d558b5294f33d4bc4f6c7213993d15a5a98b2149aec568930d72f62a9b2b65e909151261a51d35c9323a14a513a4d95a739e84293a935facc9ea2a4c4ab0bf3462b2f729156b855cf498d7c9ecbd76a3)
(k 7 10 0xa514a792c44f572214a58e8a56bacc4f4b1598bb14ab39d8bb16252b9458972d1988559cc4c94a97acca36bbf41274f5c8648b55d87d29cb572a6e62091d3e62a314faf95ba6aab2107d2d5372f1462d4df4dafe3a09c9ccb14cacc5a92fa7a8daf0d))
(k 7 11 0x1154f4f213641a94ad27abd74c2490854d12a574aac57921529ae24c1ce966b17a568831ccdf529e61329056ba536224909cd4ac70e62d8c12649d6f8a56394b51829e1e29e3a3aae4a54588e91d45cfca3b1ca3c3d361bf2d52c28dae3c4df8ecfc29541438df98bf55723)))))
(br 117
(br 131
(br 114
(br 113
(k 5 6 0x96a4e2731797d7c90a128ba5c998aaab47d23e5ed3)
(k 7 11 0x13e4961e9b0fe4f8931ce1e1cda6a732c4cd625e94d5aafc9fa862d4a52665e9985a88753683274bc4cc941d34d265a65fccea68f0d3939099088490a99c844fcbfb0cac53a869988f69c9e9a1e47328c4743c9d87399aa6bf0fa51caacbd5334b4e4a9d2760e669c9c3ecb44ca769c8811d4791c69b1d5a89fa74a9a645fcee4a4b62e162d31624eafe670d))
(br 94
(k 7 13 0x4dc948aa4a4722a8907d5fa1e6bad443d3f45c4dc248e9c8bf1d26bd4c35ec2aacbd6b291414f4bb27d438aaaa5a8e913e6b4b425e614d94f5552bc46b8a313e6312e42cf43f8f227d472d528298fe8b29c4fac27d13ed78a87d0a33ea7cd792ae4a09398b91723849e4a99d4c56c5da6e30bf99aaa11d3f9535793f4b146d30fe27cf242afe4a0f67d0fa9f27e9cc756b0d)
(br 134
(k 6 9 0xa6a52a38cd2cabf42ccd1711d2ec9fa5896ced33204a993b266669f5f86bae49d69c941033b519a62057625c50d1ecd2669fb4c5366651d02bf3a8d30e234e9b3f4e63a50c144faa324c5fccd3eb5)
(br 139
(k 6 10 0x12e1fda67515e34cfe455d247ab414a7f69b5c4f525455333189d2e52622b5f25ce625a8ad7c8aa5dc69f058d1cea25d7624a9907f69a95ae0d7a99cc5c96a2392e9338d3e81)
(k 7 10 0x29a388ee73054d7e8139a74494a51d4e64cd09494c6b9078b4e7e579254cd7e42525878789fcaf0b96b95a495553aafcaa909a1c3e8e50ca997214a7f1d452b5de34114b09af8a50a5a99c72514d4e8a5789c6511727189d1e2a545852ae4e33e98c42525a99474cde2719d53f21)))))
(br 132
(br 139
(k 6 11 0x23d5b151ae8a9cae9040ad4a56584cd533993e852d5ae15b1513ea571cf496915979157488d8e6bd09f40881468b311a4f9ad7b15102b5166a59ecac959765a847966a52d67b13)
(br 135
(k 6 10 0xe59199648c2f67b536bc942364eafdcb3103c92574d4d7a2944faa7259084d9e4e92fdcb432a22f67a2a72506b966852957b3d5c8a9cf6362942f4b39e9e453afe532b)
(k 7 10 0xe546c4945fa1643130b95fcac42842accbd899251cb5d09b2ad7abb91cfc5e9316b9c68d85997b3f898a738c45a4659cfc13ed72fe46719674795b7c9584c94b2b5994324ad7172456372b13d528bb5a86f976812e64b135e84ec95434adcb2f)))
(br 128
(br 114
(k 6 8 0x2fc4d89b9f97f2308f4c87f15a9f2668f7488d2743a902b511f335fc9c2575374898ad57f0f12b146e3528e35e8ad4ac91a56e34c852cb56a4b6672f)
(k 7 12 0x57443cdfa9a04e32364bcb2c9c29dbf1b42840b7d4a1c69910fae854e9acd305be854541171b11ba6a05bea595acc29e4e978b524f155f8bf87889cfc5fc9d5616b3f43ca344c6ba572f2569fa6635c4ccc56abf8d89929c4cafc95cbdc6bd23691a66334a3c4c27e7f235a82feaaa710a99081478aac757e0f240afd3eb593824c49a2ebf3f0b351d7e66c6c2049f5ac9dbf0d))
(k 7 10 0x2d4528b55e9674322f191ae2e4a5a18d78b845cd29d2645759a90a956725022d7e999f89927eb58d89f13226d6b3f918bd28ebf0bd57e7f130b96bc8dbe2aaa70855c93adf05fa7d3a0bf4fb35332508f266a3afcea2648f6b93eb59386bad46b86bba4cd4fc962f0d))))
(br 120
(br 113
(k 6 8 0xd32bc6f89928e0e176df89b1c5789f26d73210c79d83165aa55dc5c264df57857d1c6fce46faee262f63b0d)
(br 111
(k 6 10 0x22ed70d75d885274d70a32c63ea559c8c242a514ad7598bb17f1d166d786c6c434b309b5c94ac72f67207551ae49b8e8b36b86397aa321a9b0838ba957713)
(k 7 12 0x11316a2358acd15e569322659ac715e48c4e9333366c342b6966585554a92c851789b4c264a58d857516a5898cb16252acc27f1313f3345c1e421773334c2bc235573f1373aafcc54591d0bf40a8d6a17ea32bc99a7e8b4cc4e1a12699a2c8dacc559133351a29d6a5696244c8392f8c9128152aec2050752b4e2ed7)))
(br 126
(br 113
(k 7 10 0x68cbc93c342357e97b948698e7283eab2992c5a218edf22ad15c84ac91aedbec7132276a33eb954a13ebf146c710ad108d5fb96131f13a4c9be31495976aea944188395a364da644d976df638af1f41f55f39215a313)
(k 7 11 0x32c47d19528b198895cbcbf84856cbcbf6bb4c136b11725297e102a5668cd295622e4cd35c58a962eb3958bf12b52aec628b15c83aac59a47c13f1766cad4ab39183b906a50c5256a540840b153a10252cac26e8b52b5d72b334435895a95664c480906c525e6b4d8c529576c72ca12f4da74b9aa864a744d9761d672892044d8571a5169962c3626df))
(br 128
(k 7 10 0x57a26d30a58ba1a44c52aed7ad704e90f52ace5613ab309962b1c5ac3626df0a5939076991b09969c1daee525e5f898aca4e6ab2f869ca34cc70cb57857c9c3f9472d52b4457832d3bb3a1e4ee583853e373d8b8d117a689274ccdf86a146f9275e91b37d8f5509945c4db7d8e2eca324e8d9fc4cabd7a087578fe4b9bf2d68a9626e3)
(k 6 9 0xa523d7a72858ccc51ad61abb1724e8d75a85d9fd4a1ae52cac3fa266ba2e2e2d61a15ead14b8aae58e2641ce9aa5474478c712b4c9cd5a2968f52c2486b5dcad3))))))
(br 100
(br 139
(br 117
(br 132
(br 80
(k 7 11 0x1131c7314ac438b338ce73d0e3486623bce325f419b842a06260aa8195d144991d11b4571b1444e829792f5988f38d3e2349f4bc4b8873f8e74140bd4479c65993d40c5421596215c64dd0712b4dce72f12f27ce73d35839bbc4f4e70732c46b8d0ee5)
(k 7 11 0x4c45bdead712f72a74a28997a8a2a8299729f41cae34c93ac5141718e350471c84d6505216b91332c8ab5c90b8e62ad15a4bc77a5ead4b87bbbc7b93139cbd322148112e42b8d3eb315a38d1a28223af727d828511af52c860cf4c513ea091af52631536843a144687da0bd5154085866f4b1314cce64c5272f4f5ca8f))
(br 122
(k 7 10 0xd723cb36087d0fa8f588c116647ac63208f499671b98c3c0ff15398b1042cfd034108d2047d58ca52707059916590e3969b4498992850a23ccd4592d4ba06822a45491a58a3c9795258acc5d9ee57a865313)
(k 7 12 0xe34ac23cb33499a3ea9a2063a2068a728ab2758b1913a6084993f47aa49d9298a24c588b19cb8c30672a089d9ec644e98a13a9315327a827309ea0b8d432172827d0247a4c998a123ea67313e62941479592b25550b8e2b07)))
(br 113
(br 122
(k 7 9 0x152bb31c3057f2711a0e6a95f89ea04a997c6c2350e2349746d7f090a95dc4c4750a4b9521f48ea14c712b39a7c2af3d42aba8114d9892f08a852367aa980822a144087d36943412769f10e398da40a3612f7)
(k 7 10 0xbb89c34145359967d89bdc0bb6394154d1627010818e93e2ec4e93edf0bb4fa168a20440afc878a873145394e71b27a0e64fa168a21d8adf1131cd42bb7789f4f495c7427dbe2cc9f42d144f88d43b15ef09))
(br 123
(br 101
(k 7 12 0x4651d103090ad2a634a761223e261326557842c24428fb1340884a3a8559d1484846c4d0e57b1448486a3aa157b94264ca2c4fd4a4e647885282202738ea5e9911eb1599ca14eb12644ca1489a864a65e8e91a974089788196c649792f2367a11f1b8ec0458ca422c93235293995647cc552f5)
(k 7 10 0x9ea5a98bd477906af1013d57e53b342fd3a3d54e3d636514c53d6266911f3bd5e669ea336362734518afd18240942f589d045f9de10a62ce6271d21246e3a2570920258b3425e96474b145c4e8a44c4250e996283996c8b2ac4744cd0556475412c5171312617c7350cac98a5e4c52958842953318ec6deab3))
(br 119
(k 7 11 0x109129a0bd445c3c66849682cd7e8734f6121942c6523366222c739ea9deb1b15e3f4f527b098da2625c46dae7a8af89bf412f4b8986b5bc24c6b42cf63709a085fa431b44e3aab13e508e52aca72424ae8a485caa1398849e428613211fa86ac55e2c59a1cc669631b7a8a2c24509625484992f453350255bf44696228465494fa66c34848a196bd626bb)
(k 5 9 0xe6a114258abe562a4a189aedbefd0589ccaf8d82849929e36b315e126b187b2daef5)))))
(br 145
(br 119
(k 7 11 0x37c45855a2dee15e9922c409532575bd424a2cc9b29e9298c6deb0f18e71c1c31d0218e8b0737b92945850963298dbd42a6822368b58b35662848dbd4639171355bf44d8d73350f398cd22613cf2132793999a9b638ab5789b153133351615e6baadbf0d)
(br 123
(k 6 11 0xc746c212c78fa262f54e3d4cd5faac8999a265ea2643ab1e12b30df8989927ca944dea1ccb331e12e315e8484c835a14f50e6c546d170113e50d7b095f83d5524fc0442c25c6eb)
(br 117
(k 7 12 0xa9394274e34f88b194f54544767f411ae5fccd5211b5fa5f4109f6b9c60e655a2a62a2d7f335ec04514e61dc979acbf4e9c63150f37c256a1a6ccb35ce342a7e420c54ca26770ee2ad5ad71560d6851cd46bf05fcdce617e8555835afc92c3cbc885b0cbd029b5e89b0f2cb09d65cbc4f93628c9b4688c8a2854eafdcb09)
(k 5 7 0x63a6c63c4c4f98f090a1848868c743577136fbf407314f1b59c3dae1cb1b2edc6f5))))
(br 123
(br 117
(k 6 11 0x11f4972c1d1317a4b693012369582fd32b32a4ef2f6261def50afc6c3eb8d4247b94265ca38d7ac583d047782ad525ea14c580ccc599c68ca0e1668ca15de073a2a5271a1471b165709)
(k 7 11 0x25f0917e95a1a518a7a02f559c6c9497a458f54c8af518509524cabccd55c4c62898bd55225f093d566284653161a2a4990715493243542af72b2c4ee56227212be9d9330d2f49097a85314e53e84caccc744deae3))
(br 119
(k 7 12 0xeb236b1075ce6831312946d7631c538fabb718548434292e5d84293caf25d2609972a5dc6484e74175c1c395c609b2ad5e58ce445cc445a666fc86262c4395633919a5f9c62fccd17ee54dcc42673b4693372c86370d10a40875a157e6694218a4dbac9db8c2ace342ab43992e1f45d5d8358e6eb2ec4ae8ae3236ab42a864309)
(br 117
(br 131
(k 7 10 0xe306f4288f8a9322524cd464aa9142143212fcfa27a85848e3051a15432514150c269a50451cdd1b14150b8e76126399c72f18a0be8550a8d32e50499471b11281a0a4a28c499471b13681848a349451a65c6bd)
(k 7 10 0x16672c3ca485fcfd522fd135e85ea562a4cd9fc6c2656646d525ec9e820bf9faa4a68bf55c84358891cd7ebd99810aa30d68b5f831afe56a91365495aa6a7655c85bf0117e2fd0a4be5626cd714695afd7a4dcc528657e565566e8590937728bd4849bb961f09))
(k 6 11 0xad21497a65665492f3358e2fd7b1b097a658e28d7b070bb5e899638c76fc4c7281331b59c3dae132b331c9dc4dc6f5))))))
(br 117
(br 132
(k 7 15 0x8ab5ce51ae72a3459976729af2f13725e7b9d32b3993d2255627b4d1ca52ba5720e6629ae295673d06ba56935c92b35cb339cbcf71cae912e49957133093744c3b8d653d9c25ca772ba44f4e953b5c9e9ae9592b7bacd03410896b8e935cb39b85334c1ca535ca4e0e2b4d789c84559412354e1ccb94f84a6566b9cd321cad70735da274156cc459a1a55842a9c42ace8a12639a9d6ac1)
(k 7 10 0x29a930c549cdc9889374bbc27e629bacc235ae4f9139889f6088e9945d9454693e3a5138e9dce378c342cc929292ae3b137482cc57dc6a78e8b34fb061af712e14c9f4591d25af18983c54a0fead282e54c9214f9adc61fca0a42455e26b698b94352925e8121ac106b1f4b98a9d3410d3718e325ea0ae5ca395d24fc845c9764b515568b94fbc52707))
(br 123
(k 7 11 0x23b0d2123bca7528bf29e822570946c8c74945314a59c862ce5454692b406822963b132124763628a730853152eb9296561fc6b22c55a5680d04359171d89acc2ac52e9a3454a97848406822b2b98e9ae260e7092e57e22695d148ea649f09984a3a78a9566d30d655835cbc9f506765c86b101a0aae261acb9035a149e9fc7380a963ae3)
(br 119
(k 7 10 0x212df43c474d78686b0d67384c6c44d5e6fa3617e11a730818e9ca939ec6e12ab38c106f112e41abe0e0a724e5ed786839a1468a2452a0498829733a69cda27908f14a979992637cb1c6d3339cbe122c3333c43c55f0d08a6fc2626bb)
(k 6 10 0xbb728bf09f5fb5da644c1773b97893b944ed2797c6e7a49d1b8ea95c7010a5598b32ee1a14abb89811abba2abcb90a9d14d6a5698d32ad1b2ecb91a65d92f2271d80a95c6f1)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [91] [121, 115, 103, 97] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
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
