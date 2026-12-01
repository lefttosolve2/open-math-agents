import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1`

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

def rootR121 : Nat := 0x2000000000000000000000002000400000000000000000000000000
def rootB121 : Nat := 0x1fff000000000000000000000000000

lemma r_bits121 : ∀ x : Fin 218, Bit rootR121 x.val → x.val = 121 ∨ x.val = 217 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits121 : ∀ x : Fin 218, Bit rootB121 x.val → (108 ≤ x.val ∧ x.val < 121) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed121 : ClosedState 218 (rootR121, rootB121) :=
(br 132
(br 95
(br 102
(br 128
(k 9 16 0x34c7ea5446d574b89b0da85cec42cfd4ba4e7e5449592f4de36fda4acc26d3e11a699fa77a484ba05971712b42d262ab31217335054965b1c4dcf79d8a51ee934d89f29427c771a6368ba5f490b59792b4de52937e84dcee34ab49569c3431c977e91a4dda63f40da8da8a16145fa97598f734c7f2346bbec4d91a858637ea5d6abd0bd4e94a2743fa949ba8c294d61ad775f4685b2ec7f27eb50bd9186bc8e2a2ce4a1cc67aaa34a34d856566a6cdc99a7e9bd56165053b4dcaaa349f252a6a82ad69c0c2f5562ac90a066b2ed3e2ad2b1771740c25d261657625cd721af824d1a44a7c2890a5045144af4909461ef0d41a042068d2253e1268d206895e8934a9212623de1a81a0d035f206505315e8a0af50a40ca0af5122832f14197cfd2b40c1ae8232e631740db53645c57946bd19f03858435129f15e49a544c50a4493146af5fa204950779d9ee9bc343dd0226ea3a829b5e92b2b04bb2d0226d7b17123a0a6f0369ae4528a51129b34e0626c892756619e8522444bf499912d34f8bb4c41ee162ec7ba4dfa28c8727c30a94ca4dc69ca49bd34a3690937e9a7554a86d089a495590a7c36a167eacc4ad214a52657893166af1af03a6a551ac10815758e4560616698ab49d8ba4225c952aa28cd66bc0cb34682755e7ac5caa9ae5cc0c3f97681a543888db6acd364fc63cc42958e4dd6725858c70f546acdfac9)
(br 96
(k 8 14 0x3ecf714635d134f89322a94a1689599331174fe5b0b3dc8b9ee3dcee1860e7daec4d652859ee7d9ae934acc43dcee3dd5e4dc519dcf7498af28c28e26071408614aabe56936b86783ea357735838f97dae4898a39b912286649fcfd20657a6cd34a8fd26cd35c8319667d13e5984b5029b34d468916619513409fe2a1a68151c40c543f9fa4f91751a241de8f1309b4089f1dd121dcfa34c9b42ae441eca4491721cc2294730513e98c4990e611032bc7752996522cc2c8c3350ae32a6c57bf68e955d81aea3a053744a8c26d3244d0a4b5129f0ee43906292d332a959e262949944c90226b0324caf4a91369040a6d7227caf4a89f44d0420d321fd2ac97bc344cd0a41d172ca21cc3474a93112b2d0ff1785840c84a310a4ca7d9e33c8b94390851a566b3326296c2d3af5)
(br 92
(k 8 12 0x974daf426c9f28ea221e8221aa340c0c25d965ea070b097868518e7212252a1047e9a6617c92140c9b9ae4492ebd113579134dd464b8af6bbe6162f440a1c25e8186a5c7da564f8615e8972bca340b5e2a9324a4adf241c8197b25436a244c40d1269c36821518acac4568226751505a70d09f26cda206b544c950225c85102cb12b3992e9398bdc3d51a41d1211246c4c235f2f512e44c34ee3ed0d1a66109330cc44ba0e9487720e7b2090730c852a434f520e7e9844986165cc44a9073e89746c853e0ee7b8898bc4cfb12e8b897197173dd3645cf725da70d04dc36a24855e26b3316b516595181c1d02bb086a052681824d02d31ea49be425e95b4d024c92703568851a6f5069c85eaf9028f337da1a814baf5364846b9eb510999089398bf47ba6c4dd073d4d7a88972ed0f9888d90cd53ecf)
(br 100
(k 7 11 0x3ed134a4711fc4992e899f70b09d2052a38889aec40a74ee1073ed761f6514ea550a25489a0489a2a7149cc41fca34993a41d762bc4a95e83aed6621638cb48593aaf115388859ec4aacdae9363835a7440aa2bb20e8a90b59b5e072505298440c55262b4a5255ee102991433f849d1c51ca536955dc342ccc249424ca330a044b91b511666388bcfc63ca4ff31858f926442c949466238a5576f5)
(br 76
(k 9 15 0x3ecf7035bdccf3892d8581c6a31d11da8aec69b3c3f94338c5432e420c3215d869c0d9f55838f74a5151ee67a2a33d29aacd49691725b3f484c7aac2e2626a8aa5af90859767196899a173565b1df6ad18e818bd44867d44a8d244d899cad0385d847b8cb2f5033f9361f6c74ad0385a25021a6aaaa2136f742ccf6bc0c8aa1626e4568f0bb085dc0c55abc93a8b1ce242c3d87d1ae0ebb1aecf90c944953732cfe28c830ff374482acfef70634aaec5a97651a247c87f5d9ee4555a2ecfd1fd1261a080ab2d287610874ad06664b496d85417ba242eee24d943051d17b8cb4b5a4964ff151361ef254dc7bb2c9ba24ff5140820cfc25652a89367eaec4db3e430d17a41c97908f927e105f2939488185838a2f4122e51e0f215d84ea04289552466b46c859ef521a28df22247d638bd0fecb07163a4e2a214296ca772f48bbd49b98ecb12e5197a1fca34a830a547163a4c9694a18f1351a261618e8bc4c3f9ae1567f899dc0ee838692a851064a93b26e6e6b8613e48531e269318e4a55a25cc752b2dee2b4a3097569dcbd0971123ea8e6a1ae469f678a1c3d4745c4489f898514aa144a838c4d8e9313e41d294abd443df22062e1853e20e7f1847163b2d76214772f41ee359466acb0938983ecc6c7659f43b92627c31b1d96ad0bd3f8f92f51a2f616f50559dc7ba4df21567724c45686858fb44e6acb639c53b31)
(k 7 12 0xfb44d0d33c7a8a598c2c988529861af70b5869ea3ed073dccf12651c2d5b5110b8983de26969dc6b90b3de26939889bc851325a98c2dea9d20657849d86267d81fd5a931a63fabe1b1508992d7d9fd0b2ae3f8ee6792d7d9c55a04f936bd24e2a5d9ef410938a9ee20d37a8a061a3dd0b226679ee10b9faaf139d8cf26e6bbdd0b969dc4a90f7d9ae2ec7ea16a389a4c7ea1e85af441d0f5d8a57bb2e6289))))))
(br 124
(br 93
(k 9 17 0x4b6870b13156cbc25448912b59692f21626e06f746885cb4091469de7626e075f4e9032069d62b44234952b4a526848ab48d0f798bf51208f7b93cb30c5096ad3f90ec70a72951a1ef5f4e89d10b44a527ba455a779d82b6aa276623458a598ad274fd3bd1c449a23458ac724a52e62f74984693a7ea5446ae445d66ad059a3582c5578123294568698ab43de62fd65c4c25f45244c74680b59ad2637472630f07725d1b2f4984a55197ab59614985cfc68a4b2f147988a39cca7a8ea1a1da30f96bec7d89731d0fa185961e7bcd55121ed30613052ac50612452b2d0fd5c8f70ff514088d294c5608f72475148d24ee1f631e274727e3f696f70b2c4e622e5139487321e5b0f18e8a9492e68f2f49834d519dc3c9492d4a697171365284da462b2f6595111a1dca39fd2ac11ee1fe2aa8a048aaa24a8d3173513ba455f0d10b1f690c4c4e87142d1348b1e7e183552825068f23038a76872112a184874c84ed4753d45221dc4c9c53b311438584a9849da3cb61e28f23091a89414ecc43793685cb44c91a504f25b52d4e8a0ab4b6a744dc352d29e898b9a1a3523298bbd40d392a76930b39294762abc1735191a42556520d72992c0c16747309234c58a24521a889194bd51a3448195e4c52612657c3d319ab141c52648e0657c94244e6245253c8911228f38bd53a123294c5211519889394a434d20662c941549d388b527502274a6ca55148cd55a0c59f94b9dc9412a7f9184aa4652f50ba3183fd1c81544c2af296a8b2e1a4ec5291e578814d95513a21d128d2429b9f84aa6caf21e2e2bc2550e579fc4395e712425a93a9b59d1c0e2919d856b1c9f3995e2632543536f712a12ac1aa8d1adca65b07)
(br 138
(k 8 12 0xc530440922628935cabc31d222bc57a06c2182f728c6babd721461661c58e8d57b058b13172234c5608b9698c563bec6395e09d6babd021ee11246af68f5f42d2325246265960bd44b1c5e972d31325caa2af30809746cbc7f49ad449b4c35d264bd4e52d3b0ada0c4cfeaf408979929315e1972d7ba6c1ee4baf67e8b917578af24ccb639fd221fc40848aaeb9468b5252fb25f413ea4c2c8fa1f53626aaf9f51a62abd830d)
(br 123
(k 9 14 0x31c3bc8c12b313153a26aad314b95785a89b4b53b0311a4da0a50e5a9a9177ea5da32b062abc688d162c0c5c98a68af6462d481a3498a74a492298a42ad9a921a68890952da934ecc44e96ad196c1c6898a2e4c56095e2b4c5126d14e9293144995a27da2b517a252d12af3149a749a8c162abe9628c3da56236521473b9ab442f5a22be829ab1424d4a4ed464ecc4c31305eb5c68a958e57881136d14e84b4e24b493408a517ac3688d113d229d18a48abc48849a344e93f4368ad6962ac3891a34616931265e996c714a48b4c68a8c5c94b3e896d1d4b6b98aaf308910bd5193ad1276699266595f070d14e9232b39895abcc727485a049d89da1c841c4d60df4365841c2c9b6ba4406d47a869b5a812d4a830d69316a46a6d3a4ed46d181c942d69625a730c64ec9b9fa5e520afaeaac57d2c254833f87b468a569cec69a76a5b2c4dd4310248b4e765594365cb61e304af1966095e28cafae98455831ca56a57d2e261972914fa5cb62e122a53041a2469a494b0526b511a62abc1a759968d34d4b51aefda58115a6913f44d95e52cd2b5a8a5e570d)
(br 98
(k 7 15 0x97a6f414a424e83132362657b310fe185460c2a521aa344b4c24e266b8bd30925818730e292c0d120f54e849cdc7a9854b5d13b919cc41d379489d2964b0368b1c929074aea223444d3a61a0abc499ea1eb379a8f52be464dcaf9484a5063b90e33c3c9aa527f1267ab4c6ba8c4a90d46abe963d4af15e8d1ea2355f4108da75ea57cd4c22552b0ee41d5e275eb230a77da571b39883ca606c1)
(k 9 14 0x4c481c9418e8d3b8a1c9606d109b48896b458ef51a2608ad3450d6384bd4a43c35a61a286b1cd33b82d5124c87148b1c52932d36585291a9113248b4dea41d253d426d8225d230d57a9c11a9740da2184818c27121a912e55e3441f52225aa5275a27f14a40d3a71125434f54890744d1b40da28d638319f44ba345754b89b444a8fa1f4953f936254a5c4cb918e5192f3746c35822962969795865cdd4f87c35fa1730706d48bd4185725754b25d2221c30ae5830d69a4c494f548845d4a26f1b48bd6a226f2526e60b465215e38c9424d8ed115e50d474dd8ef54e8d302069e7f7aa26af0f557a741131313af59ba2e6b93e96296bd0934b5a24bd354b5eac110f7d89ba8c52a9dead313b32da21972f4de4a0929b6baa50ba9d7ab1c059d1e96d792849abb2f0a5d865f25125ae91735e974f7aabcc24ac9f93187bec4ea361849d8b8d331c9ba4652f54b8d716a5798e2745254ac76884398ed19b9af2514397925a785d9b8c735d171a7373f9251473728b4f4ebd6070b05ec4da28691341d252e487946d110f46e1a46df6839cc0639a996b9345f61268d2568912ba8a061a9724a83c0d6a12e9340c95a6a9689340e52d10778da569692bb28991468d94c3427642f5608a71232517ab91032f57307252608915e823523295cbd425d7260c35a6cf)))))
(br 135
(br 104
(k 9 14 0x42c86b3c24662c510b4292f2d14e4c61648d8a48d9ef52160a198aa59da0d252d8b11079aa959615d3e98a4d498b161b3b42d46f714629ce63ec9f9673b4b88599e831ec67a8c20c96244f67da5c56d4e3ed9e735e90b0a74687bcd6262c63233c23676f7869ec67962fb4287ba3c2791e33cfe33ce69d086b3ce6a722e9765ad4968837a8a71ee8c8b328d8a7718a106a52ac874ebd69607b94f0d9a83bb3e333b13af54b86793b4ea950b216b31ee539ed0ac113a2958a4b87dac4528a555b14e61621eca37b94e8588362d74588869ed4e9714a12b19588a32958a4750d539ce762349d12d3d9fab11624e8b314a7b30c2c296ba294e6c57a8952449d2945386d5893a42d4b5d08f5893124489539cc5287b53a5d96c70a74654f9a907aa907465354e833cb34693b35316ba41e3a11ab90873ba9e1a19e44a8c40a7c2ad1283a747d8f683a54acab6a792e91286a78c1a387da56ea50d5b12afb998a3d0cb6ab2256ab3583947166c962a1e5a25c4a922a71029d0634e92223a9a9c5729f6583b90f3109758896c2d2a42d3b5909796846c2c46d44c598b24244a2a358b230b14b8ab4887f25a98c2cfd4a862aac6286921e62a7468730e6874ed1c5c9655452251ca7ccd2a107a5a9e4d0974a9845c94f51469510e7332ac8d14e874e89d44c21d3a41d1aa762cd5eabb)
(br 134
(br 93
(k 8 14 0xb113e3ba444c8c2465621fe7d21d82951214c5325892313166639437b9738387ba0e4f27d724d4c5898a7429473dc46c4c4668e29ed37b8d3466a2b90874898231592a73bceca3a9e28e87a18c73de260eec11023f8ee61061589cc6094730a1ca190a27c873b8d340a452b2d15531a9ea1955b3a8e7b8a71a68cae6a21fc731626316248a9431a5c49881438fe1ee8131b052a11a9117297122a52522548d2068ec13b8992046498407f30d1d2ac159abc0914fa9ca7931a6a5666242b314e4d48d5c9dc1e4731863225aa0ac5fa95a382cf353bae6a2f507ed2ca6a63437b94b9487b26263902739987f27c579dd3350c3198e4f8913bceea2cb)
(k 9 15 0x4c455e96c11827f18e224952e5828d26248937254b960bf41dd7260b4c639a631ca8abcb9324c20c6af34d02544fd488fb2ac3d4af8c9fa7b0f57d98d822bcc72e4c90cb7e9a69109715f4b318af7e9a6c194a9c5a8cb12ac12be662f4cb2bea22bc7d839b1cf62bd961ec53becc7338c859e832f29b374b5310fb5e9966095f332964b96a6395e31d97297e8499dc9529a1063dae443bed0b3369ac42045e8b99d9975109da9c8332ce6b15a89329c7714e4dd3eb16989f04f94f4d69a1441a3220d3e3ec5c9ec9da0cee9760b3c1de626488dcc52214ab106da5a455e0ee3ed3f5129e33eba1dcfb4eea2b16981266d11e499e56224d235d1567d8fb489cd8e1fc830a38d2938d9f655a1415e8324cb31de8e2db47a083bd1e622bc8714e7794d2d82c507ea4d8222653906147354a9fc29cb9489825187731d068d3144a97220cc239b4c899353144f94a67b4e6e306865b9d8abb04af1226091398937a89376988da1cecf610ac12f44dd22a89828d3f46395e60b155626433d6a7f14d33d3158922fd049cc5623fd332633b52b4d96f7))
(br 99
(k 8 13 0x1074648ccec62af485bd432e4a14a59ceccb8c9eb21091196f714e58bee622749115e14b0b659847d8528f6cb8587d3eda6b19285e95eb1236913ed8a1845287b08798a94c291098a4cb31ee16b114a29522c57ad7425491539ee1a7071faf546449498ca6bafb588ab3ec7da458a7316283842d2a2f54e65bee621ecfb32c7da76b10bd4ed261ec9332d4a43c2e321c4cb0f69898248a9c9d1f68c9fa24c4b6ba7b85ac5ea970714c4c589a3241d1315d38a0e89cc4aea4285c943890748b144096290c665a0699acc439b14123359889162c4c989515bc96d6e43199d83f52a3f4fa2741c4634e9f53225a7148cc5250e61ecb152c65960a8cd4c28d2ba1c6422666146421cc30b262fd4aac42b49da8935243514692510f31858a562a45eabb)
(k 9 15 0x30460a0e7d9967aa9c3063225c91305ea1ea871ea5c9ce0e4c525172f5a8aec7d8f521c7aa0e915d90760b148ca4a1ea65c94c5489073d465c96a21f6d320ebb9884397319314f560b3c4c442b1626f72a285885b0483aee6220e1c55ebb9281f68549b04838c943aed8a216af13164962bb13185b05ea3d467ad46286146616af09f31871061b2c4caf3d9194b8810f27111a7e9850e1f457c95193d4a88ee1850ec564aec2ee0e1c457c2e3221c834dd13177076284ac2deac19aacc5464a19ed32bdea2063219e85b4e621a65792f0b33d721ee3ed9f254c425e1667bd49193744d9e83b152228c899f6912e46796250dee2bd8b250cf315222c424d22c542d5ef5089b15225ccc67ebd1765ca862bcd30af1ccc22bd66bb838cf13a9abdc0ee8d7b935a3aec7b9a632d2d5dc1e6251ca3bdc2edef4316a579a613e599f4af4b5770725e9b83d8e63bbde86cb9284eda6cf2624c5a6a195b287514f94354566bb7a8af34c5aaf4b317a34cee12e9d2c5670b166698f560b3c29a50e5a77a39674f84a88738877add1c579eb6759aee332109d658ab32d6234caf0ab4295ec1628bd1a657a14579962c57a97858adcb41ce86a78a5226b6cb5d862a444e86127491143409675185831a9497588912cd8aaf1562ae666288315b41a04b385b04b3aa2ad94756c1f5834f267431624ecc52a484a7887a3ab69559aedeb17))))
(br 146
(br 93
(k 9 16 0xf71967f8186872d7ba9430834cc32d2766232c8ca74fb070a713b07998f75196a4bcff29ca59967ac1ca489d9dbdd221fea533cf71963d51a1ae5a1ad3b0790a7c26e0e7b897abc839ee6595e9bb393b0af53cbc4ecaf99c1cf73189b0cf439ee26e0e9309b83abe7e59cff1233f1fea70879fd1c96bdc17432b2d22102af32cc3074a852e26185212d496a460e9325e2a2792460ecb4f82466a62cbcf73bc3450e5e12246502a533c0aa65244c55299e77b38a7ced3f09152d0dee0f248a6c9d9ac21c9b99a423f88748a543891e3f9265447d318571fc634d84d891a8cbd3326680a2a48cecd68183c0c2425a9965e14a578b543cbc578619dbfece28c40ad4439ff210618686190b241f6921849d90ac68e11540c0d4906126a40a349564849d45627f25e2368e4bc46a3296d1cc24ec841c53240ad60eb309d488ce1054b686b3a1b3313ac54390d5386716a875989f19681a2443acdfe1225a82367e774ed9c5a8489dd3b476789112d40e869885aa36928916a2d51a1363bcc53acf13e244f6c57b8912d44a9225acd44088f4ac644a922c51268186e3c855cccaa2ccfe27d225aa344789f3589332cc5399193150e9d83b448c89dc1e06658952649d6484c907499fd0b2067ac656218a952d44ecf546c1cc903ea4c8f254f6b111a409262d4b1968ad65a24e61eb351a2c50b3328818acbc4bd3b8c9154689962bfd0e32ca7c0c225021ece21bc7f21e0613a71185261bc7b25e8765a641e6021f4654ec234cb033d4c22bf5d4b4e2c91130cb2f0f599a9271a1a1628e9d855a4bfe32b1528fb1f64be5b431267a8a59793f1967ad460e7f0e23b8a541e06277077aa342965f0b14a499152950781b1522c7)
(br 99
(br 129
(k 8 13 0x498fa43c2c1bc2aa4d2240449c2d3343cdc659374ecd632cfa39bdcff0fe6292f1af3780857b2e664acab7bc8c959a62accb9992b8097712269a1e162ee9334c434d6916283458a80caccb0d1359461ad9669c2e5e315fe2c49d95635a4495c0453cd651b444de1669b2deea51434edee4ad0b1324896753d4358b2e5f1502c677157fa5e3166e06d43849b456b3785acc0ff2f1ef3711939ccd96167399a7455465618a4b1a28aa6a09357d63158c959244d1629ae7707)
(k 9 16 0x1fcd30d332e6f2926e17a2c55f23a3b1459852b2e6f0b24648d621622c55677162bd6b923578cb204712c465b454af71562ce1614b1906d52b450d9d89334cb32469d9ec1b49d3891a62aad0b5790721669a94b37a84dd0b3db5c20ac48920e898ab18a7b9fa457a2948391952c84245a70d65820d8a3eaf4cb20262abc9795b46d0b32e6e7b8898c6bd10655abccb9183fac5011aef7041a457ac59f9b43d44caf5ae43929344588bd62cfd22162808b162838a65ef2320262cfd5e7b1267a8c957acc7ba1634d130f7afb4526132d36590b7a8b142cf7578d107b58abd8aa5ae9849f9965e89fc04c514af7689474bc7dcfc96a463fc5ecfdf74325a4fdf6c528e97b4d6215e3165a5e818a9383ccc4494b2f35d6c4cd3f83aac53868a1a6d1ec4b589ee2c4d162cec7f8a597858cbe0ecb20e17ac59fbeede256d1024d8b2b9fac462849b16567b1433ecd3588932c4d1628d17ba94529622c55612ab1578c518a7dac57b23ae9cc5e8bd32c1fce24047149996a512d4995d434ff65a1c4655a465021a76750cb33891980abd3214a4693a93047a055a4693aaf648479324e92c9fbec69a3253c3892e5a9306d294ca1fefb448facb0e6464612d4fabd0fa24c9936871464c2102714eabd624b43f8d74351a8598aaf11a2758a44e16bd25e85b2d2315))
(br 105
(k 8 12 0x13b17218a94ab4a74896337256f71622c65e9b9ee838538ef3726707276f7868c52c448a9c48cdc2454af71012c55f0795a5429e5e3144f12d3d4cb489866e4344dcadee9f0af0cf9093c1b6031514657985321e43dd46615c87f0c5579b44489f3e89339ad445457c1d263dc734f9e5624dd010d6f713ecf0da5793ec509f4499e839841dd2ba392b7b9cd22bd19e091589b4cf979012c426e03230da0b1439b61662a966e0a59bac42033b8a94a919e426e021f562b526e1b49f5299e1ae46917b89910eb10a52c50e2536757cac578b12550ecb1234ad3736a6e0f03)
(br 87
(k 9 15 0x13f0612c54af712240462ac4da0e24698af752a0f4b13524dae42d012c4f75294b83c84107a8a0494a44649720c74b839854e29420697077b87ba7e812943f8e61328d309b6020da9b588b10ee36a458a25e6ba4c97a9c9da367f0fe17465488da9b8ac34404c56b862cfcf73d84d87f8087b6289f9fc4dccd62d70c5558734d8b140448b14f6f79187b2028c89162d2e0e4ed4b107a5d9c5383eac4b96ba0e42cc526def2b062a44b96bcfe2abd0a585ace26c2049b24e17150259c4da8d8810812b9266d4dcfdae314ab10236a6c4d8fa50d3b3693b26d0b40c54558c580996a57b88312f4d5272b17a1c449a347f36aac4cd2f3fb2c4ed2624c4fcde7f2aa9d40a6c6489b48b160f031ae9491920e718aa0215b1915a7130841e6a80a2a35e16714e846c5438a021c51a93086a34ad80b141fe2a8588d28e83ab60220e43a94a3a0e8d6298592b3)
(k 9 15 0x41c316972b0c59693549a7c41d2a11b014498abd10b49996091a6c9e6d136cf05b9692d49996a5ae83145b52cb4418fe5eb0c0d68d528cf6ba4ccba5849cec91af4cb13f4da8662a572d39b44204a1c842f58b014c8859f44db5c8a94b435886b50c32e867f0cf6bc2c5e8969b136c523522216d72469b11e23686574419375962a95a3031ae62a1a5e9724ed0b6892d16768cec4eda22b6d15ec8ce62f62a26f0d31413a91689379a835a444894ad162cec59e4620268d3c68d9e769b26f0b81a8c2c5012f435c9e9fb44b33f8811aed15187f15149a3449a7c4490b6791abd13e234cf2783f8891a51a9332d4a234cb5c9aed17b89f99e83a4ccb27c659468db448096228d9e34489538b133daebd39840acc2c5361fd2665c3424c9b1ae3f9ee913e91b1864dbdd12bd8a8205962ce0219e529670b68cbc4ed9eff1a221ccb26d621b44db465208759b46164d52321aa517ab380cdc11957e76cf41867c64244d19da34d6256252d19da3526103154042459e55603350b1266d135997193986b32cfe4543697ab12ab014dc1c9b84cc04fe20cb328c9125226e6685b453a15936a6d62135a7d2d2b4fd9ed70295a293a192b11227cda528d12e527432d93b101a5cd468d0cd62867f6581b506d719e23c47943969ad4ad1858b9234a51624890144af48090d35d43589b420a35d35121ad4a35caf9ae46d14dbde06b5)))))
(br 157
(br 99
(br 104
(k 7 13 0xa6a6b13242f51354ea9b1916244ccb5294d48d4f0d135948cb8584e889a4cdaa57b9290a33e8919b55f52bdc9f86d9bc2c8d8699191b0d3239a91348e62c530d7441d4e20e7f465624ac86bfc96c1d8a41d0d7b9cc8c9514d51999846d453594a5c41e5210749ac4498fea56290d7b8a326eb385c0c8684e95b46bfe321262da24b3898398933eac439ad439a5496a44318d69d0738c89389a360ebb)
(k 9 16 0x48aed07162fb1ee8a9769a8bb28cb3859290c6bb2c4476a258a2b498390b21669ac485d85f6ad1761f4bd32e2a2bb0b17a65c55f613f9abdc9fc2c32d5a56d57574fb1528e22a48c2e7ebb89cc43dcbb3266214e7d22a7b94e896089ba469896355e0f29141309f715115308f6f71924548acc5224558335051539ee5da2a30865196539f44194e89588fb2073748d44fe1fc8aa9c3dbdcbb1ee4c6528a8a0bdd1530b241fe2a1ed130f6837b97624729454bb53a44224938a95f0f7377bb051a3dc8a8a5538a7295eec124625e661f4898a87320c7b7bac5a70d13a274a7948971ec65a5ea54fe1644d075d90d13f49c2cbb252a76490b6083d9671b2629bc84435031c653432929f84ba4cb397c2d62f521a4d4398c930c360e0d69740d3a11230dbc498d343c0c293054b54d4bcbe160c2ad0fb1848d43a2453a267d0cb4e8989b49d499c45290d468ad10d57a354e4eb244693a21d122261a2bc5254a89a4cfac18a90d29d150c61a4f7070ce2d90da88871f4718abfc1f4715292a29a869851a29c954eb257614a59a1a610d6838a2ab423e8abd4b54d4368e0b621cd72f85a5c21e170310d838ad4b50d7faec4e8398db0d448870da309cd5a2748f12c86984fb3ec55631905e8b67d194672ee624b45d9e4b0a6a9d388834c486a1c464c63d8874e8a722aaecc61aa53083d94a44e6291d744fd2386a0e7a9cc3d9135e90d44d27151ea83c0c254a78389389aed222562ce36918f598d742573f097238693f7d90d839cc4997a8c8fba4843a461b1522a918ff5989ba4e0f03589352830d21a28c578b68389d749aa5a41e3a262a3a544aa9e1a14e4ac36ba730398faa321a8d49886a44a4a1a8d57c54255375193e41d494dd264dcf741c0d82c5))
(br 123
(k 9 14 0x29b490615193a1dd3f5dcc4aecac569215c88d26c4e97651cd66226a9696d8a9f1722447b28d8abd0734d53e06b56d248eae4c5818ad2e4c55ec1c536623148eb4e5614d98a6c45656d316a56946182a5244ee23c6b46cd411ac12466ac54f88aa3a53d2b4de6a16da627d368f22a8e8a7a8ea253c48cde6a6b0a39b834e566d8a8992963ac581846cd4d30919a9ac48e6a8a93519ed38ea3c919222463a0f6918ab157b0126e26e17a9f1deb7359184e96b352347b26aa6a5abb8385293e53d7424c9b81ad426e9332eba818b639a7482a5aa8a6a979589f0eebb1464e8aba369a26c42cc2a32ee5b3129a296b52ec919760c2b5cdebaa39a9f4958bb28e6a07b42a8cbb96b1626d115e4dc8ac4d460c25198d3f182519dc25a8319e6ba7883a1a6f033f881a8cb507fa64bd2054611260a4c4fabe812428abfd7341091224d1518d12c59f2d4d8358da39a6c89921af94d9ba949ba92a0921456a2a6ad441cc1419363dabc1ad1510a8ac4cc64f93781a8c94a5a90aed1a294a70e69f0ff372347fd0483982af25abb10a8aa3a1221a5a31396a8d8a0979b860d74bbb386327e2aff04b99eb12945b419370ae8d2e537030cfa78cfabcada70d)
(br 131
(k 9 13 0x32d030d34424e2a172934f915465015e9015988c91d80d2c2cf239a89d0d69f8cccda29708cb3c7f418a4c55012027f2031949868ca440c548cb3c24e33013991521ab1405361498ac3433d631923299a52d11559a858902689ce330135c0c0d69f09f8a88c98c9f99c348091999b4445480c6696b34b88cb3c4d48ac64c525a4c399191730d316669b0878c846d5cd13165246555526664349996b1913386d262a1559aa74b0a92aac76026b81b04292232931fe023058b4b599192968cc04c55e8304915244ceceabae62a9312b0c26098eaea70b94d9474ce32b126653b161a3147f2d626719b3a4e06af1015a92d474989ea4f1ea9d488324fec50fe4056b350b5568a8c8d194551a2d63b4959894a54a893f26cc54a9514fa444f95140ad4154638c84d98d2a315194fcce1a15c3888d8090d5c92a2025740a6c2d4e223315233014083f923294a92c1fe8659ca0a2b452a2809014362a814d98c99aa28a8545338ca2b493889f2663f96a48a06026b8181ac7318d3a59d350d70346c8c81a272d19653c346296a3f84f9c4c548c74b3a061ec86a9e661cc690d2555ac65a2bb)
(br 155
(k 8 11 0x2031942c5983eaf4d12ce3286ad486a024f90142d6612eb35ac6c86886a160221443602976892942c628c542e36610b3949018c90d62a174b08d1671980a169760a8c29ad1859354360209b498a362c34599364d491358972325b21b2b08d86a45270125a48c2d83032021835d25e561f4f531495a43014f8891724bb3c42b145a87d4292eb118af516a4d4c24c4c51128f428631128f4bc057a162609eb0b182c524660a9b018187f246910972e4eecf12a29ccf3bca4146b9246a6a44c228c9f21c770eea742812c63abcac9f0a733c96774b848d342d526c181c061ad3)
(k 9 14 0xfb1265189ab4446c352e3ec474bd4bc0443c356a4850d217015dd9c3160225d012e61a4050d5ad5c4ad2e3b895a1a9aa329714ea36885ec043ed2b4bb444ad2e25cff0d0d12cd464cd2b4bc656a0ada4c641dd7289c341de26d15d84f0fb589dc4bcada74710d4056a315195788ac657640c998818a99f0d69880c0caf21a8caecee23b0150c90cc4a186369c34404cf5e9669091586c64afa32859a72b1158093386886c0d152ee86858869655048ad657b338c8f50cf454b15ec6499c35a7674b93154428da22961a4355ec510d51867a03214ad0d4b8346ce86a56975a9154842ce2b0d57c6433d2b8c9290975cb3e1ad3ab91912ad32622024fd36327ac84456024555ebd0b54b9195181dd2f195db443f899c652e3149992e8ac654628c95a5c466b2a6c556a18a8cb04505031557852b148ac657618248a7ca69418aa05a70d53cbc34df628abd4b458858af503698b33450360b144b9461cc976996781b3c608af5985794e5ca04b15e96781c549885b6089515b49598a6d9e4281859e425aa342aa75a2bb8c8b3aec2cf1569af48cb44318fb4f9661225a947670ee28cd34f96757918af2cebb17ad317ab52c6a30af628afb38a359d5e33354ac17767176b38c85d96719a685dcc428cbbb3c666a0e6534c25dd9da7218088720290aae99a5c19eb940495a9d2eb5046572934b8978099e1dd8a1dc6353a8c59e2a26d624cc59cc715538b1244438eec162abc5988a98cb33450e11ab3167354b86353aec678cf4550e19efb4bb4e1aff)))))
(br 168
(br 36
(br 104
(k 8 13 0x86a8c7b9462326b87b29536a3428a726caba7e93067c666694a8ce65350d3f418e669591923b2b7ea4c44834c8d3620632bd252918f79588121e2ecb4bad498a46958f5246cb9b91957424c875293af514acb30895a4c52bd452b2ce6119ad858bf6568da4c46d4a4ebd42056a52b2d2e11283a6e4dcda4bac44769225d960fe43c366ea52aa9ba329d81b1c8696a2d50232c27e7f9ec874b883ccc8ccc52f49ae4fa0cf99a5efd11799a4694c350a534fd0ff7d90383c7481c3512314a68c58ec1c1de3a65bec83a2ef51967da470d48880a33031079988cc765e98b2c90a2e94bd53abb)
(br 134
(k 8 15 0x91c0cb518e35d6abd08545480a5c9b996f75a8972f4202971865629e369308395c0c3fb2d8e29c9f84d8ee7f91c055e4cc3fc8c24240d1e92932bc4fe4680c0ccb5da64328ee1fc45e66cb5d84191224cf2c50f232877449fd8e22e214cb91cc52b0815d92e4287f44ccc40c972154a4393737698d32256ab109322e7da46bb9f8a5c5d239986b1fcbb177310895e92381ccc34a072b05d9269f328a32ecee4485ea25373f80895b4c3da462be5677043c0e56c741849a7c57b1c949767720ef553816def2b0812962e5060f3320f236589588d4bad45e87b4f894a15031fa94a5ceed32061275d40e362527f65b1e6e9112b4dda62564d8f6af03fcd631a5e6625e6ed35e8839336592381aed3e14e7babc98a5624d239bb4c45e6291aeceeb9)
(k 9 14 0x41d311a629d5e32d77190bb25d9657c049787d99bd41075dc6501909010855a9a72b486ae2021ef1d49ad4316027db4c4760e405191de2ebba490745c809f6d365a7c4056a1179887d1de463ed051014cbf65f49192f55d90718b1925ef51174854997a46214fd95c055eb30d32ec8a8bb8ed24b90dac58387fcac2ee2e83ccd378c8bb46d190db291625cc85ea11abb41c8e8d336825e569bb4d5a4e9ac4fd3357b5c678914f89d36b1497a565dace0303012e3b07a48930fa56b2e6240d494c5073ed8a12665a5c65aed1526e8aa3b030bb3e95e1c485cde06c98c88195e9d1f62bcd78e842d1b4bb5caf7ea64aa8ad598ad989f640dae0de40ab4e6890ad2762a34cfb3163a91808fd574ad2528d038a5d5a485fa4c5214eac41935d98864d7636948506baad27642917ab1c6297234cc72e44ad2f698d331d8b497d9170972cd6267c85ea2bc22ac7539f463a24c50cf698a757ae6321ae972cc6b994c51336b99e3ecc535e460f64db5e7f1d137150d32bcf6468d33ecd742ae4314579dc5a9adfa18a9b1f6779fa448c94d699fa4ad3f256d313f39b1df625d661364bad43f556c76ba2602bd)))
(br 14
(br 129
(k 8 13 0x26f0120262897588c518a8ca1ab136880a34b12e486a029930862c1cf546464c053a17262c1c32e86a7a0ef518b0118a41cff0d48abc4c93e2c47f4b8a51627f4288ca02991ee67ae44de324ac4bcde1ab1368b93150120e3166ef512b838529ac529fe6e4adef0d48b4c2b59223c97588c5405324647723280a8d1211e4bac4892328091b2accb86a64c22ac62a946891a56a02c92247b90d35cb380a646893309721e9b378c92b4cc52cde1ab1368c53d4958cb99905534c99bc6448eaa64a32d10a5a795e2250e42daf014e865c1c83bd44ad063dd970d246a0c0452858b2d06519013d4d10a53fc35573748b1c53e2e4ccf74fe1a8c94f2cf332661fc9191cfc3169f2f8094309b31ccc4390a4ec844b8659f4c24eb1c9f88523692a19fc4394335a460ebb)
(br 94
(k 8 13 0xb512e810af0fa4bb4e1a8c8d362a149d08d0f7429a4815184ba056ad1262296a331caf19e7ba5e1a0faa32bc34d8a8525e321fcaf1465798419ed34d95e8514e274b5468852d63a16a8d1867f868771866b995fa9780a647b88cac4615783ed023ea5c67a15a6b909f16230d3e8569829ce7011ae9d63839ac4454f74d92e53c346b9363ed2b39b4418d2e0c69761891a5e95a7f1525d3626c9722a9aa74e7015aa247b91216b016792f4849fa6f1b0f731c7dcfe0323b78c54046984067eaf6b9ee7b16a890f56996acfa590d3d47bb2c5899e4cd2b7bae43f9121dc6b225fa68c052e4acfb24695c348697216a8980cfe2a91)
(k 9 15 0x8912ef71ee8598a910b1868fb22e91a6f0d48b4c4c8c5488b1244e61330106d8ca1ab14bb1c8c9724650d448ad314fb2470d48aec808d33dcbb5c8991a6b10b12d4ca29cd33dc4696a8caed72818684050d5d91262a4428dee10f016996321d76991762670d69ac53e2dab50c546aec34bf5a208b9a34d4760286bdc112b380846d23a28a78cdb467bf5a21325c9229b1ae7bcad1b86ad418b014f84fa448da56b12e61ad3aba145c8c94845292f17488b927da604eb4643070a52e4914f87f1929119297688b132567175d8a50711851a9d0c20d73dc2ca74b976c911e2052e27c97309215753ab1052c6e6e28d072367b308e61f6a72c4518f70b4b91b41ca0c5d769163bd420286c5d2e102976882461ad17b898c05190918b94322f3340c3497a0e868fd24435937338ba7c27c4fcce0e14e4e98c8ca7e5e10e978bb45762d49112297162176b92d44adee4cd769140c34435622c48baed229f699334c4fb12e1cc97528a52053ad111e10e6d4f8b51b54a1eb5d10ebb4553ab10c212c874b85518418d0e9d43576992623ee0223ab56892145dea1a421e6e7f86a458ecb0bb176b98389d8082766b4b555ea42d332ee321847ba644ac90c8d0a36ac4659768d93f9587b2ee469120e8d8a7aee46404bb9f826e2e41c9b31a9c5cac41746118c6542aee661965cac483a2aa795a061a435434ac86c8c9fa5e315194050d91886a033f04ecd53f80c8eba6111e73119435624050d48c558e4ad19232bb2564bd770118a4d52f0fe5dc8d2b80b2566af)))
(br 104
(k 9 15 0x3d62e3ed4f35e5e1af179b84b90b2f1ae4dcde3611267d9c234856ba7c4bc5e6611a62937234c50d7ba8c4a5ee13ed75e895a52f7659070f64493367af4cb399171fe6b89f3987f29c894dc6c4354a3993633daea31fe4ad366b89b86bdd0a0ae26a34fd2564dc342ccd236895bf4ca9312b4087311a9b448833dccf29cd2bd10e408818bb2d2eb514f8da5691827636f532e6e435195742cd3a55485cdd4af513a4654acb3084660e95a4c83a2ef50895891952b2ce62c413380c7529466b63f48d958a58da4c2349dad9f613ad78dbd42050e4e8408e31952b2d2e1569114655a3420e9b9b5264bac410ecb9990d236565754d11a3f90f0d9ba949592b32d0b9ba7606c70869e5624348e955122241351240b2d6a1fe97843a5cb38bbf465840a6d730d4284cd2f4fcca629f6194c583c7499a5e91a2efd0cb8ba0e7da470d488196428cae4489fa5a83fcd2b362d2446e7e838972ce2ef50aa41d230346880c0c1ad318b87121e5ecb20e0e3558bbd53abb)
(br 99
(k 9 15 0x10d176fd2324650e40c40b2ce6ad196b512b438d781a746b8a72d4e6bd1263d9762b4c50795690332d3a7ec0440d15569fa8ec644dd264de0665c354a40ccb20665c04fb2065d9970d4384e95b1924659a2a23cb330c041fe0232cc30d57931119435015787b20d7a6117a49a5d036ba64468fd2949d8083d967012322ce03035686d23646cd68594ead0619a9028d7ab243ec1b692d7569073ed8a40cfd083908cb2ed029d1fa32d03368d71cd7a891fa5e8dac504b4b8479cd7a1cc5da2a87658999cc8781ab6320fe99112b524625d0395a9218ad7206879b996791fa104893f88926e93629b61a17a81137529194098441907659334be9210ea525e6e790cb90a75eab1131197073ed5a15e1c47f6586b35e069d1a6bd10b369949ba8242cbd2170347a627dab6022f447602839ec8a93781cac83aec5ebed8a20632d760aacb5aab44de067d976659945d94e3dca72ecca8d2ba398bd32d2e4ac65cde06d30f65d92b43a6ec58689fa0e9bc3432e5e14e5dab49d83c8452a7e2960632d2e5dc5dea91)
(br 94
(k 8 12 0x3dcaf10d57ab430c9b5188ba6e853eda6c503290a9b51898b0c4da15a61956a455234343db5cb357c041fd6a1264b9cc9b6990d3d55eb119e8b885a02af1014b8fb67b4d5a34d3721a7aa0c308a32888d34c058a910970a73f84d29d2e7bc348a8c306b59b5c9b4b89d39c056a0e6852d451d2fa4996fb22e41a6f0d0914f96b0169a2421602435ee4643c853c8cba30c345886549b5d5e2627da648911a47a447da1a4351e8512b7d899a56f712ecf869e5a6b9)
(k 9 15 0x137434264b12b632325ea3dc992c61a107499c48b9ee836290b2349b1ee4db146b92b62b24559964da660221ab15cabc15b378c84996297294cf7a88d09d95a3c52a9a919ac9193247522c535e024dd1b2469bb14f70915398a28f234fd624adeeaf01855a89234855c84dd2e79215621971725665cdd22d30972950a1ee9fa2e85282699e572214539551224626b4b7a9971748aee1a77232808bb1a65dc646996a1ad770135e92136d7578af3dc12f558e8af56b4c34e021ae322b662bb658d77a8b907f245a65d89334c47aed730715a4ad0b4cd5e4cd771902455ad31ee83aecd606d8e91ab92945d8d62dab51e09b369334d51aaf1369d6bc0446e7e4860e67bd60617252d1b4ad2665ad4538f7256a74691b32cfe2c429cda29cf72eae536af20e9f8329731710e4dcfd0a48cee484911fd5e2670745d9641d3f81aec41e4655ccb14e5d99735197318b90728291d9c5c967579971799851ae4b10a35c962772468ba466e0b983a4ca70e64dbdccf95b4e1a8107dcbc978b999b5d1712380a1af75190143425cf75ca4d6a484629fa45d1a8c92f7d842c760f4925e8384ec1e422e62ecb22e80a0f030b12462ef5073838773d499b2e2ea78871cc9b9fc357631490cbc62c5c4adee15b313162f013d44d65efb08598a56998854491748c35a69f1324bdea04da250b015a9030e27da1a11a9b8390d2b56349162f507ad2e2e12eff29281a1e5e41c5aa1e7f015d822a5dcbce3191770d22e4867e2ee460da8d97c0483a327a91941d8a1b456e5e91857186568d11b9786d95a46ad80b255eb3))))))
(br 36
(br 179
(br 129
(k 8 12 0x2e460b1457652a290b8eb4435976292bb4688aa3ab94d92925715698aac7468d158b07246909434de52f528224e52224f75d949504b11625dca4609771526695a6ef74d81364bd065e95c5491a5e304a6ac66f296989fa963066f2905db06474962c34a08af5d835c8ca2caca6a5737698306671d4a430caf94a8b2b1225149357aed8a4cd2b4bd3f29b3785c0435a025d8ff958a6c2e6e3049bcac3052617b014b93a4dd17519ac344c1419470b13a292c51469d60a6c4753643840a6c8783aee6719)
(br 93
(k 8 14 0x404c71338cb4469a028cc8490a5e4bd410738390e9599c3429c9b868971ec90a2e874a9194048c84ba3603171325892f22f3348d230d4f93110f2f48d6653499bf5a220f3120e10f072334786ccc8694d436323163b2f49886c5c4750d9fcbc8c862a446099e7386c8cef49099d262e90917267218c9334bd3f45c97a46b3809294bc3b89098d2b2329210f074fd2b3386abc3f58e4062e2671d3f5a222f431a61fb55173498bccc69cbe1acb0b3346462552321b21838399364bcc46892a529664d92e294b31fa97a5ca4399195050e68cce2ef5)
(k 9 14 0x33c6890d4692b13e68cce324fe16932427e92367a02858951fad114e58c3666f50b380a1a26d193f5a2202b32568cc34d14987eb45964cd1546499b44112fda093f1fb33a4c057ab51022f50b8085949d99c650b688c518a4dd338ca169321a4e99e08186a2f338c92345d8a85bd582a31fa4c6565e94d4749f2f60e18b0728aaecada207b5e996fd0a3a491d5eb160216b4b1265e818d46859ba6ca096b2b29245497a0b2e1af722e7a8c186890bd44a97b194e890bd43054f0d9485cc1c90a2ef51964a5334dc356217b0729626e661fb4195c35ee2567b14595c64574a3a82972ce56fd80891af44dc5c1cd82a5c342aa952f56214a46926956095d516032b62abc918f7316564de16217291fa85c847ac64919433f50b90a535d3084adee8d14e1f69558912fd12f4cd2b80c6448cf67d93195b14e62528d1234ae02fd1f63d4bd3ed3a10e9ba666b3ed2b80c641eb3f258cb3d50e1ec936bc2d2e405194ad0b29280af4cb8ab1cab99651457996fd4a94d0c1539624fbf64240480d2462a02af2028a9facb8b891a56731967aa5d156394d454fb3d44084cb3e43191154de92246fd45682a6c057a4a4215366586b29e83232528acbcb5996a5cdca091512729252a0bde972b26218329aa837897455031713723a482bcda6116244a14588c14bd2680a5c24d0f15a0cce1ad3)))
(br 190
(br 133
(k 7 12 0x8cb5e06346621af0395d3c89a56525559987ad3e631711740e9a4c69628a8ca63172027ac0e9e2240fa9740af45db444b9762bca325e96b31ea80c0cadb1e932f096b441a2f731e5ac55547b89363cc62618b2d4c5ea262c77dcfc6985aa5ca3598912c480a057a1fcb53dc7aa5aae90aa36889f94d5554943844d25ae970d77b9975d6392d2b2a6c660737)
(br 98
(k 8 13 0x30457b1d0d080d3e669fc0c4dc40607338ed5426f0d609a20e6578c72f522609a36d0af589a2575830d9f88695eb11134deba86b0451b46972d18230501699661eac14062e26e9792f36c06065e9231eec11eea311799a5ebb68d14639465d848e1ad30a58188939b1d6243448d5ebd101699769f1ea9bb1d2211248b1cbb688912bc4f24631e5e234c7346567326697aec1f5321063bc352d4891b0360d246898e1774921a68a1468bd64628cd32ec4991b7ab1e5e1ee8518e26def2d18e53d5b5dbd62f31)
(k 9 16 0x90ae4f519e5362a7bc34435265d917435ee3d58f3115e2be2e1ee5da4d3e5357a2570d35e07012023dc2347d32e62bb4f846c06064057a4549720303202b5202af3de1a3ed0d12e81b05010f54bb3c8baec89a1a2149332e62f76888b8c12245796ab18682c52eb568ccc4cc4365eb345d2b4bc0495a2e3061b1510d58a2a20f3308d59cbe03032669f853c365e4fc206670d40e0e0b380cbd311124095b68cce2ebb2029892b2633712258cb61a48c65cc491cb5a2f7b6a6c539155191726e959ea11b01a4c6c95a2e24da20e66ba4d3f334b8d753ca0c545554d4e91b0133e062f4a7c349d12b5993381c055e25caf102449cc2accb81a741127335e3a27533aa92f4de9b0129aa0c558e45c63d3d312924368219681345415262f3329aa7846c0453e1b33a4cbd77191a286891b451b4fd2e0d1a4cbd763ec5dc642252e524cb5dc34bd1495a93a0fb4365aaaa92b54b87aa93175db46660fe1671b21a59cad2e157499ea8763cdc3f84fad4e65798e31cb32b627cb38d8b3a5c84ab9f62cc778d877a5c34ad8932f6960af59d26af2b4b9212bc4991a48933495dcbc3f98e578ada96b34b857cbd335dc5e0212b48c0489a56d718e5352368cc49b93189844cb62e0af60d06570d7bbf4aa865b1e622148baec81b3c95c563233dea4adf631cbd17a81cdc40d222b5025ecac81917999039bd54fb0ad638bb32e2f3180897d245289f5d97212e30a4cbb608a094197a4c852f5121e49129a98a92652e47f94997a256333131a58b929e9f1526299852d631d9b94195bdc45e6253e66506561824ba4c1ed22448892452ebd247039bc061ad3)))
(br 98
(k 8 13 0x4ac2067980cfc8698e214b121a80a457b372564fd2b27f038ed542ae4ab4c304b14aabe56256af3d62e4dc69ac57a2eda24ac95c1d3781d149198e4dd2f0d7235197626f0d0da4bd2b39b1c91abd6214b2f1f682cac27d9e31d4b3718e1ec8d80c8d220892963ac711d91aeda25748cbf50d15b9789b294911ee732be561de6f1d60d248994613f37295a641d5e2930d1074a8eeaf58821626a368889a8e6ba6ed128f0d083aec5c86b4c4356611a614aabc9fa929bc0d832d1a23dd8225ad128f0d45c4b50af75187ea5a9545cb2c35a61ee8bd24f55d886a2a930e6aebd58f31)
(br 105
(k 7 11 0x7d3ec8da468ab1c97a6e2f4c7839ea4de032124641e5e42caac066f0310b8c897808a6c055732d2d98c5c5e8bd6791d7b9318a843a251517acf8c9f62b5151364b9f71d262fd80cac97a564dca5a832b7b931296a7cbca7cae2a0cb8bcc52b2560d66193697216922144d8d6975e94d81cde030d)
(k 9 16 0xf72ee9313176f522613f5dc86035511540556d708baadee41d133d5763d58f3112646d133dc3463bec58a0213b317b9315d883aed3e3ecf51f7015e897202b523a98aec4b662f76888aa8c9fa5c80a2ab516280abc4c626998979bbde1a20e6bc048aa024ddef0d81867a0273454275ea9713a4362a4ad334be03030fb688aca9b0d8a92f4ccabcac5e9273f25e91c0e02b520e7a8b18686bc0c6bc34b380abc9f90d97886cbd3323b3f83aec5c9234ae02688d1988609231d22695d052d86bdeda9b18e5e825deac12824ad82af0d1224e6c78686bcac32c6b4b95f1712ec729e26daf034e886a0459b044cd2b60c0ca0a92c78a94707340d2640d2b4b9034eb44292934b5a281b059e2cc8eb44bd26695a6f0312e4844bcad26275ea4cd3781b048b93381a56af22aaa897126449ce3a55c8dcbc4ba0737a6b1e0251c8bcc440ca3c360e1ea8ed6e2f330958695e3ecb31820eec1b2c36932f5dc64a48b17a824e03493448b9ae53af56a04492c7326e570d2568b8fb588959f6d14eccc6893786b3c27cd12cd262cdea17b4128e21c449cd27495ac052e266b11ae4ad2386967015784a94a39a830d4c42649d4388924695a54e613f959cc8ba3650547959f68735d2f01639311a28bccc868a0c355e34430491869a36512e31d263ba2425cc749c06932f5d890844d2656d706bcb54995b449ba566bc041269d959134f8cb6391348da33113790a62344af9692d0c1b2d06570d7bbf44b444e5b4b8b88ccb490a2e63cc46392d7bcae8e4652b4c44b459c168e31eb645cd73ecb3a5d265e40496c4c96cac1a2f796cc4899eb5518efb9f84a966202b35aa5c8b96640442b456aa317a68bdc35d2e32ebac72b22d489a6c0e6f0b)))))
(br 129
(k 7 14 0x8ea52c50c199c6480901948c11194344bc051ab518a80a8e664a66e6b1a23447b99f0d4051a5153333e3225468a0c515065155f0162843682f769cac4550114195bdda6cb0da4e8c1628f54dcd619262c1c1b56235c362a1ea86ac49d1625554960b166634462c1c4ae829bc35ee9b27e115a0c3462c065e1418ca1ca4a0e86a6e66bb2aa4851d555a24a5ea52c99a7f55253378083062f330a5a6cde330b)
(br 87
(k 8 14 0x31447469ae5621ccb3242955d98b07266918b19489d1fab12ee42f509992f948d330c847e986699964da444db054e2449aa660c1a4ccc918aa05763058a5544a506a4b1497a66d326d630d0c16292b8a82f48ba55625b1ee66305214bc8692b335dc64304812466a316660f79aa7f2317a63cccf60ef351224ec8d2f4cd9609134e1a8125491a5e9facd7657469d6448eae29459ca69735166629a68cd165701)
(br 101
(k 7 12 0x8119e19e9199b44688773f60204da5e56d11fa4dc356af723a2462a274918084dc1e4226c25666f52163f53f018b9170919a9367ec8c41ede4bcbc8ea0e21e2f3368891bf47bd0c2aa9b8bccc12e914dcbe1abb1ea2d49d264688773ee02892027b8fb8a93348d76919a89bac5fa1eb2f4de16c7086aed722ec5d94e63a1b29489553ec8acc5121364cd230d58929264a71025ea5c7fa7e02d3)
(k 9 14 0x8ba4648d2239b4c858f7182c539a8c858e6c719e52c91bee027b9014846bb1e16970c75888cc5d2344886a4323046bde1a1a6031760852e2e476470129652e6a9790191c3522bb1368590ba588d4366627c7eb456a42c7b21a9b11748da286ad5ee33cc51194cc048ba32d108968ad48692380bdd464051920e80c5c97a46244539628199c35a646497c045a9230720283c844b8b927c95838f725e03171824cd624bc8bccc39c8d22304890a58ba46912c4ee183332c445e6a91843994b999c5469c05030d1078b94d9187b3fe32d15d86b1ae7b1a286a6c3f5a28c8fd80a1ab50cf6886b35d1980a8c529014352b4f8a7358c52d4f60d701434c551841656d116aa0c3536f7101466560d7018b87b8d74b13e9b0e64d90f2b86b4eae850a0ccd128c86b8e6cf081398b14dccda210b4193f3d88d35b5c44b0c449ce021232671942b44314cf8693133d338ca029919e912022750168ad5460899b94e4852326da21227b80ad499a2a2475b80a8dee0e68922a42d2e12a7b25c8939ac41063dc558a27e7b85a458e46442b144b91267ae426f0d3090b4499e2670d62a4427d0a3f5221f72f4ace621a9126c97a56734bac44c92222e914f835a9b232151551873244619234ace6fd4bc05a6bd1fa678fd80a1616248d3a9b99825e0224617174dc67a173f0e6192d1428614052f3307b808409cc9799a16c15184b8e72f1ecfb0d721d2e94c2d8e1830d4850b18f2918e91a0f010c186899242915eb3c17b2348982c56990b1a29fc8c1a291919355f50d90c1c42d012466212f471230b12f019a859bf49125c529661230b3f52f4b948254fa244a53993c4350e9799c5d76f5)))))))))))
(br 107
(br 90
(br 129
(k 9 13 0xb0c550b2421c4cbb0bdc204914869221c9765b3c858cb7b84d53f4b48c9094982a5d9eb91231627bcfc96da5365983da5d9ed1090bdc48b3e923dc48b3d9611d45bdc9ab3d7233da3070e26898208f5193a8113ac18a84eb4468a3c0c196a9b213aabe1622a8ea3c1a2974788332c9b5793e51d467558851b044eb444197242e662e65767147a48b14766630425d12b1969d49990553535408712e64220a8eae483608a4a5da28b67c645650e204c1518a0aa49b66828d174b102cd3f88311ecb2b24de8e9b11e6886b46d1251c3acce321feafccc369a3474da8d624d4834accb26a959972318258a6628d2112b3aac68f196784acd62534b4ad1623c9765aa432e564fd4f9693f252c15366e9b26e33e57357bc346889148451b466614b3fa04a5a462a1a259cdc454b34e8b368d3e1622c7b116a926d2122a4ea045694b8aa0e91a443d9464dd3f0f637c8d36d17b848a0c639968f27c68a8c57e2a3267e8393f4cd29346469b5884e6bf2b232aaabf33081244d13790b41d3c4aebe41cfc65c8c548a6aa5029092b195072b5221f47158894a8da34b67c948aa4a4943fc76860972cd070de89a0c764e282acccc51c8c9bc9491a863049799c7632266a5c761633ca3106f7051b3e9e0d74b83c94838cf438a5c1c897b867c6467a25468b9a8d13248ea4ab12422ca4553fac9d52558892c8dee50d3f2c448cfe896692c48dee8d15e9f836a0d371a323a7a8d3701)
(br 101
(k 8 13 0x10d97c5448535434b397c041358ccbd160baa995b3c19f0d19f2b4b9152248ca1a971868f1fc20e97809bc465024644bae642cf45ccc45919405494b82c63225e02bd11258aa51e494bd2028b2ccfe25c5392ebd2cc264d62a4ba174793f4a6a0b51405028b67c9c808b133e1a29d0113352e42cf4584bb244e99e9959abc838b94b99e19f2b22c25e56b919f2554891135a0c057a4cc67cdc4dcbc549369b98c8aa0e5c99e8b12f4b99f2b86bdc4bd2e4789a9c497a433308144c2cf74c92d2934d2567d913a4c5525097c55ef0d48823d530d1064c91547c647fa256223c93927839334d52748cfb8aa449c8b348e4e9926697a467d87f23e4e890cd9391997a5e02c7)
(br 87
(k 9 14 0x48e2abd33c90b2483a564dac448d27264c91074acf655a4eb1638cf32566710b36093a11ac72cc8aa052117a40831a051612128e668b3ab054e1c40e3354ac38c8516c16789f1334187b47b1c25d064793626cfabd58c648583db1d217b8b367845b1cb30ea4ea2a8112e7b93a25d4f2164842d153db1d22ad2a2899466689b4ad4b08cc550260a8d4e1c44ad4b8a92e9108ac4d1695b24a5b05ee2cc7110651916c16794b48c4194e4ac63d1c55ccccf38c649b58c3486845c5cb3859174ac1030d8a88aa05824ba2c4688d20946b353819b353da7c9aa1a41d2b466428b1162053e4cacd9eb90cf42d065587b18eab24e97a6a67a0e8b09f91a6dee45d1d16667bf49d1363f99f0d3c84c91ac122a10a9b59b244d5273f4ca454b333e32815184553a8eb1c8ea4abd4356245d2143448d3ecf11e48d36b109b8b859a6e4225c9b86b259b01)
(br 94
(k 9 14 0x4dbdc4dc54cf11e4f891d2491cfcfb4dac44c99e2742a5164bb3c44a9d022271542c4487d2249225cea3fd16a704cece834b8891f516cf608a71364fc6c958634ad12971063e8ff4487b47b1d63192426091311360a9c3c99a26ac71fe26898a84f91ec725c6387da0d2ea91127f09fa5df69b5891b24260a2c9099a46562976787b12258aac559f42a5164b91355a2499a962266e50656a725653a5a224c19ba6def0d09f9f52e25c9d0fa8b5386b3dd361ee8f29e839f4359ee9b4884dbdc3dd365988f2cd2e6b4c84652e8329c93a0e8ca3c4fa2e12e750facd4967e9b5886199e5991e4d852d5b7e9bc9a98d2e22cc7899ac31c7f42d4e42d2e5593f4dac41372349e2a4ccfd27f272469b8e8ab26c8b9abdc42d164353f599234351707f91cfd36cd44c04234892154e215360de9b19ea720267a7c44c9ce6166a72024d59e9f20a9b3f86b06b60a9c44cfe47c2c929079a8b327cd7011354f89389f37106278d74b53b3d161ac45a9c91a6dee09a41c1446453cad9e0c64f94b37cbe026b2564592b4dbdc4ad4e4189fa56891fe754dac52ed1)
(k 9 14 0xa325c1fe1a92a6c4d9464b99ead0974855a2244852ead66b1c42ccf90982b30f733e1a1fc26e1af724a9d38851b05128b19e3dccf07f4dac64a1364bbdc20d464bb3d16d10b12ce564fcf74d92109f31d3a31d1267b044f88f63ac6321949b113a092228d828904dc552244bdc60b3c19ea344a3227d36b1868649c42271545a455a44c3992b4bccc28c9799ac423d8f0b12ef7127518834b85491aa32ce4a1069bd2d270d6a91069745b3da25b20e0de4bc2cf729c40952484cdaab3e561165992f0b08195a9c83855cad52f708b54840a2d66cfa48224c1458b34bc2c9095259951455021154fa2d82a71524fac63219e8ba2c66867cd6ae9f11d9086b06b18e3aa39a828d12cf33692b3808c12c445d1b9aa462c667150fe459462cd124dc042cca78d9234cc45c6d1283b3c97a664be961168926e6ef718258844b04b1678a9244b11c4897bcb4608a0a9c45b062a58859a249b808ab28c9b7b87b20e8b059cdcca2cd131b14e4bcad9f5786880845c6d9e48dee82db45888c88b9ba9c9b8588b679ef4d0b38585194eb307f438d697809ee08b53c9d1b3ec4f9471367bf433c33cf72692380a366a2171321719a68a72244be02b325c9ba4e8db3dfa48cb126b013dc97a9a46e6a28e46cf86d5c225ee22425ca926a2d9e58cb5a285)))))
(br 100
(br 87
(k 9 17 0x12d0cb4e838b35218594f550e265c1c858f724329b0c4c2c4f7ae8f72c6da3dc5990290a4cb1668b305d4ba9dfa484b142c33566858f97bd86262c4a8c553583ae4568a5be4b3121599f275858969216688d1f4ad7cc2c52d1328d1a2059a56c55261f459a34ad538c73e4659f2204f6ad4e88aa0e91a04838e2c709b66aa563251074e899cad0311a4eb1c234ad45a06a38a913484a8c5446b061609d4089336c0ca90fa4eb1d63191050f999a8d4e45cf91666092d7ccbc599827cc1424a81599f24b582cd858910fa8ba041ed02c709b2069fa0d9aa958bd4668cdb69fa4e4459367ed0425c9f21182a30ba52d4729538710e23aaa43c94689a348c8cd9a88ba8d134688d2a49b46682812266691ac114e4d92f44ce25ca462a09745997332971314b55ce21c44d29d1a1f26092f415484bd05fb2b7b8418a7499074799495a0e1b5262ad2e711460ae3dd1cee9b2969992e15236d1c4bccceb1958c345892210d3da445196221a830f27bb2d226d8183892b43513489b41b4329370d48c551624cab2a21b5631508f26d63231964d86d55c1d5220e3de575110a4cd234bd074ad13548378f74730d05f2c506d4693a1fa930fd86a6497a468b9338187726e1a8d1064d9218198e9d3c822e5e99c349187f4eb1c27597037b84d9fa2ad2352cda991fa851164da2e28e7ba0e06296f526d668d13663a069d5189d26c4d93a36c0c4eb1c4dc35620812cd26b90f6558c793a1612e814dac4319263f8ae26e2e136a31b6068d09b1de0663a759b01)
(br 99
(k 8 15 0x42c46582599ac4a90d3449555886a6466a5566464d115695c35526f10b599fc5392f1198a9824bcad0b5492553d3f0979588c9be172f5995b15138a3247cad6241cf73343364f4f55d941ee8f24d5226421a66a4d32ab12f44ccd49a167baa44652e47ac4e22744accd54bdd0b0ab42e6241e4ab14a8952cca92742549d92ac5a20ff0b262389a2f726221cab1eda29d10e4a87b47898c9d1942d2eb156cb44a906569662b485accfe49459cadff030ab4ad522cc56a3c255265689759cbe1624e369828597526e6d94a55052322a28d3f51b4ae52232970db3785cbd4e21693d74cd8084fd825988cc6d0b4bcbc2cd2a4991b4b9fc28f274ad0b3da3d62f5)
(k 9 14 0xb11fd011f253b149699681ab48194ed10ad44df226b0144d2d68862cb61a818d13e462cb46890159bd5faa30b329e1a25d0b688972cdea09332e82f96294d146c53445689741da22ac8b86a4c56a7e256562ae1a0e30d2b5f20ef0d314ad345172d121a68f9968379261bd164bcc55a11e45cacf9628970de3b8fe4ad2e7526e99a5697be4308ee8b86b2dee0f75698af91ee8aa5cb30c54d99642cb17a91b18a94a2a9b32c8aa2e1a41c85be451c542b52d8593f8aace4a7f0a3c356248d8a435ee50519147258abfe06a90a6c05661bc909fc37c644593f59c0425cf7378ff0d498b11630d0a34ea1626d629596885acca32c47b81f5fe9b58c35018187c92a6f12745a2e7f0fd1fd6653c2c2556626a9551c044b94628c968fa9b9f8feb17ab04869ea24c1fe16f50ff035687704bccc7f7aaa41ecff03588612e4c115a9d086a4d0356c5493840d177aa0536106f554ac47aa07015184a95b2d0ee1137b9dcad3d516254f58b9bc368f5999367e8933d5528f5584a99c3d4de8b25c24a989eb2740cde930934b89325cde7fc0440d364850d0db3f3fd2e26d46b126e9390d49441bd481a6d620e30d13f81c962a14f81c948ba4ef58590311648d373f809fd66cd)))
(br 125
(br 99
(k 8 12 0x20262aac62aa451c7f9f8977fac4568a327f13152cd4483451ead8593f12a56c1454b353a0e268aac4f9337fa8d8a3150b07b479479fc942168f2589f1dcba7510d3f93324e225534747b34a3a66ff58cb444956548a39992949c82d1d4e1528f858892a460c149ba4e9fa8d8a4fc94a165d29a85a041ecfe24e9f9ed1f4758bd446c44c9e028589162880dbc9ba7c20d1208344a7e0262cfe2614e4f922c58299a10629e464cd3f7fa7c5485515139c2cf68f58af4449223d4890cb273fd4e18b4f0c54c9229f559133348118a858cd99a6443a269156913216cd54899a82409631073391a7ca4a6e4ce9e8f3fd62cb)
(k 9 16 0x9f9a2c508b49ae43167e22c85af4518fe24c438ff479fb15121ea5cca497c2d2e26218749689d4978c52e519172d1a58a3af6362f5299fa2d9ea9017a7c9be4ea7097c04955e9ea938869f26b254b199a7ce61a275093bd54ef93f87ea9c9f1faa912d436662049b20c41a25fabd1eaf912748867926a92f49f7e89f999ac1fa9fb3ca75ec142f6024ae161faf51fabd53a547a88592299a565619f3f42d1910b4aa027aa4433cc6958b3a6e7f335e84fd2259e669b4661ab14b84da2499ae4524d61dc4fd9e9b11b679adfa8992aa90fd4992f266cf7a92711b67bf43592b335ea9d16314919ff011fa939a28c8893451a931121d49362897a8ec51268b869f22669d13ec568cb409740c34d112e329fc314ca48d069f99bd546c108b999331fc9313649b3d821fa0cf54a5e669308b99b2d7209b23c524cb44a5e66149449728b131262fd4484c513335ca5d9ea91015caad7a4cc32e667f0869ea9799865ccc7acfcfea912714967886a027aa6e7e23c892e657334baf56221a5cc550107acfd3612d24e1a8927ef554ac546cd))
(br 85
(br 87
(k 9 12 0x969c4a0c04f513e4ab2c82a1a136f74a90b7a8f709ba0a5602bd2021f32749891c05194e92341d2a1f263a1af70c738a75963d4952164950d7b9c59a9923221a7ab352618f25091ccd9a20d2990bd424725639215059a954e891a0e7524231e47252424844ba0e71a0c35eea924624295a1aa9a0923464a3a0a1dd2b91bdc4568f0b3a866aa495866cad5246438cad169709154a428cc1c83a560e32b82be526b92a245463c1c434fd38be6820a3256f7a88f728c9580c8c7c9133dce34141572c50e2368c7838954b89519a4b9c42e52e83d044bc64ba26cc518a950da0e30d3d59aa9121869277aa0a2544ab165a23c978caf420e2a3db1e8e20ebd12a629b4928c55e8c554cfc3e9193683f83b1d2603dcdab94f92a2749924e95639c46688f4fd7a9b28e23e668c8c733431c8f99c6463c94e24cdea24ac74aaa42153e1b536266bd24aa9478369d5254ab1646b1)
(k 9 14 0xd13d4bd32d2942c45893d05f2c50893e49f11268a5a49cfd8aa30f97e98a2b4b925a2250ac54f93f18a8b18af916262a02bd10a4c52d629013157a9f4e9130eec510ab92265caf45e8852f572226fd484ee224c51f2a0ae69e6f1260da45cb58a4cc770db2b658b11415ca457a8f1133b972149918fda0a143bcb58a4dd25162a0b14a685da089148646b95ea7d52f70f55482357b01091be50a65846d057af71f259851be51e935c8a92f45e9528f1ea4d9522b5313d4a926e469f58b3420e68b145264f0113a2449980c848aa02cd25a9b84058a7991bdc53a3225a911e493a75053dc7bb34e20f23e60a1e5ee9912d4aa0ad1628949a23164a950f54eb34f754d3cde34444963153dc89a021ee89315522252224f4124f2358af44e96220ad12c58a41c66c5d3726b2780bd43c9224dc99d0431532449226f18a4866723308539ec99a6a6b93b2d3ec7))
(br 130
(br 87
(k 9 15 0x3dcb128290838a42f706f90c2d32524cf48ab436a52a094e4a837c5692588369f28d1474592622cde9560b141be161f24aca5411ee85a2a66d244f90b4a8f9204b130527572d8c509333d1a2f58a5b29271272a4c2d22161a38f7a19c4a4a8f0b9086f16cf70f9abca4a38f937a9cc57eae41f32907d2f64e0a496e569346c542464e7eb3c0df5795c2d724a45c8f948c543e4b637c2d5a4fcbd2b422d225889360cad8b1313a296378389ec9b91bdc598f937c2d32204a319e33617215c895bdd0b13a85af485ae42067b17a81a6e46c510b5c837907030de41af58acf4884fd067b33c314f640d9695857def034dc8d63250c1498f62f5034d89918eb1948b148cf93058a13f4d9972324b27062d25224868e94cad9e19e910bd4b99eb1256c125252e4a95be616f510b2cd722166d31d6225c67a168aae43698eb11fa3697ac19589316260c2c9cb3d2708363838906b136d1e0624abd29a6085ca5cc197c2c2768e5244bd354b97b3e4319)
(k 9 14 0x32e4ab12f43e50361996ad2067c94e2457ac518a0f9346475b0c57c862c8d2768891a7e9b81c95eea31ea12798a257a25c7aa06a48f765be55a12f49093a7e9759893a5d7b311234d93e40c7f598f71370341c9440d492d892a93033f892a4291c0d062ccbd0e3214bbd5622cc9388b6784696c8b3f5ee9f127ab9297e90b908f749c24d3e49d0b67d5c67a17212167bbf6569728d72cd0fd13e8d24227eae974988d8189f216b31ee2f52ea76898a31427ca396b462624c4f85c9bd1627dee2e4954bcac8590b4ac8449c4bbf48d49862a8e5ad110b112cf4b99a4550b45af66255c33d0b49c8442b44044d2d9f674b844b3d16bd0bd28e2a8593967c0e3227e971fc51b143458a4ad038c895a9e4ecf0599bc7f269a30b7ab042626f12b37a458a2549b92a41b15463449112b3792ec103db150b4c982bd0611b4974cb2c4890b60bd54e12a12f477ab0432e6212da39be16995982926f97a6f0b1ee4de166291a3dcc542c5e9f28b21662b2cb3378cb42d2e991ee8598a2467f9ed1a3e5151ec5ea2a8b3792e910c596847c2cc581b455a0933892b2b737479ec4c8ff49acc18a68a327b4793f232463d47b246cb62a32832169592742dea1c4a74ac24e5f0b8ca5d62c7))
(br 75
(br 140
(k 8 16 0x4ccfd0cf404da2e4cb99abc202c17f836a667eaa59e8719e33c86b2c6793365aa417526b95791b2930142c419728091b4ad9e2ce95af6162cc27536274d6bd4344eb4493570ba4f86b5e89f0cf20ca72e8d68b8686b68ccc165a586b225658dd248dc359e17a59d2602fd6089d167010d6a74ac80b2c2a4c19a91e4b54d3cc2d8f2f0cb9792b22ccb578a718f2f27caf0a92b53e57b2d3a1725e84fa65fa1bcff27d3ac12be024b4a93045e98253572af858cb13352d2b36ae49b8e25397225e8b65aa43f5164c90220cea20c714eb059f210c72e43fe0649b062a11a2cdfe13246d2d3ec18084f91b1f48381b059ea31157f99e0da8326c405364cd0b4192b53af490899a161a242855e8a39ecdab95782f59f4b26e53cac2f59f0b0b32d92d90896c0d4675608a725e7fd44979ff1b08f97c2d8eb1)
(k 9 16 0x13f333dcab98e30480af4d17b9ec5c87f588b1549465983d5a25e858c0606cf17a9f13eb3358cd1a27ab045c99a3dd1aaf3dd2c2bcc7809159a8b131c7aa8c2f4c70d6b380c9cea10d5890151b1cafa8867c3444c0480bd59b1b162538ad345ee19b152c5672b0194999e61aaf678b112167a02434adadaa1c0448bd562af15a688d118d034fe02f75e899cbc43562af21a13340ac5ea68b3c588b18183fac4cf7a84aac55e095539630d0b19993567bd4679eed12daa1a6a46c057a4914e4ebe58219e2cccf58bd45493a435620588ea7186aa59eaf1ea8a9ee21aa967832c34f5588b34fe02bd66a6c4c44fa06f54e8af94a2a31ccd809211e486aa59ecb15285885b056218e4cd9a7b9c4911ee858a967c8449d0b63893a16c766ac4638c758866ac6924a48ad259707568c719a7bcfc18ea9669632b19e859eef907fc85523fdee85899a16c131d629516285867a24859c45998e42e42b166891a7ccb7bab6622b466accc12bc2bd221c49b19a26d46896094b4bca3246958fe304719998e1d546cd54c540de49aa5960713aa6c9ba5ecb61890aa4912257af712132d524dc8325e4ad9a8960b3c83851b36969583bb043ab3c126da3c91238b3536b1868608cb4ad532116630cc712f49b2d5232c9357ca463a5e57c2c57844a8d82cf0ea99a1642c9f6787525f0b63859a6c91aa4a3c9d0b66ac5ea2b4bd0b349ca4b109baa4a360b3c588955ebdda32d))
(k 9 14 0x44af53e27cd6c113e43a4223c99a7d6233c1acea45a7d83030d1628b3678cf9988ab16060ea45d2c8a90322e669f1ea81b3d82a313a83a2a85840a759628f2362885b14a733c90a5e930ea3d8b32a527470fd6794b42d4e52d0b49a057214e49a14a928c3a9274708b40c51ccd9e44ca38a85d85a058228d2119e85a66498fc819038a99e4be1618267a6c67c2c4e93ecb99a04182a99094b86a2e4549b28c96c84969b6074758abc26499aa426f0d134bd1b49da890d2f49d10d4f9b52599ac596c717245489619662968b40d9e46c5993f0313e19ea926c1ae669f2ce5e27e268b608cf4046299e49ae44ce0e2e45cc2d0159881678a488b9ab3d832f20e2a62a17315173015984066b4b678cf2569360c4d5e182c508360c54549a260849b45670b08915257accc18592513e57b062b1363867a6431e2a2cd9ea918a598b340d9ed12664d59e14d3ea0241b3e062247d49824e2a8119e9b2cc9999e8357b05460cf59aa47b8f740cd61accf202f74d966c11725e833c6b80b05364550133c33c7ac06967f59b343d966c70cd8093a629ee6783fc6c4ea026796d6617ac50c18a8bd8098b13334182c59595af73d8c118a9524a40e02f719e80b3536af053b458a202cd0819ad52cf345661667aa029909b62a455e34467cc50d09f6299e27ccf8c8d114b35a7e030304db161a254b326e023144db3e32af60a8e468d)))))))
(br 101
(br 103
(br 90
(k 9 14 0x71579032929aaed0eb30899fd0b40922f91321cd264b853c4cfb48aa43e6c22b6423e5f6206599c47d91659aa60eb917213a569fc27666a8c9c59a5681c2d0220e7ba4f030f744af5220fb032f5622f440cd691206b111eb91262ce59dee9329d22ad54c94938bb15b27a4a6a4d44bcad524ce0625e5da4eb34d4b0aa32b40d0206b45d542b6a21c53ab390845c852b40d6319107359fa14b83aec2d921526462b697275981666b4c9632725c9aa56f75e89ac8c2bc8f21c970fe4bc8e6b2f058c7692aac9e070104791943a949312b40a5d722b421c45bdea27125e90c653209738cbcf70719bd449da521ef3308b7bcdea3215489922c7ba3c46516a758c343986f5c87f1f6874887d9f47da1d3a1bc692269d06b4590ea55989784783aec0e6ad1f43facc8f2709bd35529a8a9359273e82b5533786bdd264dc52e5e8290358a022f5038c8b1416572721a0c7270daa9266a5c0e4a49c86aa656f7479370b121e6e18c911a64652ce72710d39854c95191630d45c3d4e26b2f26694843ccd23a8c348692f1fa8cc9cd626e869c50e8b2330320a7b8f74164e1f50d43cad2ed1)
(k 8 14 0x414346268c8484ee9327e1a44c27c8f8187745c64243371674d91f334adee6f8283b94f0f7daa440883c35622e49109f86ac449eaa297213160e26a93c85ea15b59c86321733ba0e4cecea92b683a7c1de3238871a8a661a798782ce325698aa91362053eb90fa62ac60aaf1a224268d560e41caac9dea1559ac1e324bc9995b54677073de1a25e93c4d191ee6f8292f09110d346666597a1c2b443ac6662447f1223fa1e5e0879a95221e33330e643cbcf3077daec7d921243038ca1a21e7d21f194043c8a996881486322772187c355e26b0d464b3c3c5257a13e6897b6780a33275d9054045495117254552772a2ad2a2d187c35ee97))
(br 123
(br 134
(br 135
(k 8 14 0x1528f058a0d5e2c51ea51865a95e54a5c102af7c8c529aa8916c72ec3c992af52825aa4af4b8b1192a91522c5227b049ca5522bd22f90e20e32f4889194aa21e454b256262a94489211c5522a2935ca5f0a770a92c45a8f29125a64cc4f601bd16499c49194d45f2156c70731bd4ed32a24193145b154a48494cc4548793bd452ead0a916d54a4c971224bd6e9a24cc39b8698c722d534d037ae51654d46660b12a28192abe965443bd6d319dc1c14ac91075aa454e2a454a951e07b204e33b08b92ea2b51925291761aa52ed1)
(k 9 16 0x2ecad09138abc9b83aa44fd38a42a925a544a99b881a668baa4c709b9ba267faf895d054b57aac2c69a3fea2968ffa0895d442b4fe2a3214d88b283151d499a569bd44e299081a2a4b99445686a8ab4fe45483a2ce22eca194197c54974da4410e979ba96d1b493b50c26c4bcad1e25c95a0e815793526c418e2a941cf916354a5e5f41068be4a525e5e5452b12e9b29aa8b451f372594d5448f25c3469a2bcffa8d2c4dd0572b522e7f883a44c597845a9c8f1a221d169704bb44de3451f3514e3e4a5478d14bbf48a9fd6a1173729622e6eff07c9dd226f0344eac397a5c40c4dd868b308973e5073b9fc94852ca6e65054b9586d295a23f462a446d3ba3d5253441e660fd2a52f5b95d04a698a153414192eafcec2b4e22026d244ee4ad072b436883995227754852a2c8f2458b4b09122e2a40c8b5287129515958810a541a2d5a1169da947ea5cef4357b2412258cdd3b3f92b4783e56a1bc9756883aecc50dead52a442ed4a2956a116a70da45a5d5ac90e625c964dca725c63a3cc2a912b41d2612640c1c38a950e22c5255952e0e194b55293d4e13622d27073fac452836cc4814d8529b445c84914b94116998a829b47ae65e2b45496256cc45495a2b72f4dc544dc9b4389b47a95fed3))
(k 9 15 0x6f98aa447952c91f253cde7f896a9481be51eb51275aa5e970ad15257ae4c515263cc55648454c54f915e282f947ae422e9a7ca1e3fb456a534f91f2b92568a9f2c50ad8789d2a51f310bb2630f53b459313063aac22d2254902b3ad48aa42378b14865ed3568c90c95784865e97699f57224e378939f4feb505d9f66ac905d92e7d9ac3da218eab12d548ab0eea99ac3c484c797854b1e1ed32569a8d37c87f6889749c9692143e9a7754b26621525055e4d439d058eab22a9692b8e9310a79b90e919ab4c81a5a4c66ac962c1c40d9a40c910c5819fd52262a93147f6390331c54d3c63d7e5a11e911224c55277102295620a2a9988a8ad2910a7aaca3319ab1c83a6e11663ab477a1c842a4a56394e2951ed18789b24ca9036bfd52d11522c4a9638073308ee6d37aa5a3312562c6060daa968a242658e578558ad1b4df3129aa1c8552f98288109b4798e21ca19fc53e164da3e06891fe26c819fe8621c81a6c81a951ed112240952206a4ac4fa1fc5e855d36068f448a714a8f68c9c53cffa195e40cf93451eb95a8c72f463aa41fe6b549732106f56887087979bc7f3fcd62063dd35073e4fa0de9ac1c53a958a29a5ea2444a94f947a445398e31e1e3f9fe4bc5d3fc63a958ab11762c4b9459522e5f208f5494a6d156529627d26a7f94aad63cc5a7250c5639433f48ea2a4d50220e449fc8f5e9253f5a3271fab913550e2a4094322a8f81897c558e1bc8a9fc448894da3d7b415a9434c416a710fa47bf52e095d15fa9a8fda6a942bcda4e8c54d55b150ad389fa9745c5c4b8de22a9d25cfe29a7d09d2b69a15a6d8ad0cc557c0c3fc8f1fd3a1bc7f23d2ed16484c6564c62f4f12131e667f05ac9c8acad7a49e068f2429389b8bbfda701))
(br 99
(br 88
(br 105
(k 8 12 0x80a048ca4c2454e4053e53c4661e939b5262335b24f017fcc41fca722c93a7cfa29c7f1dd221f495101435227757c8c0fa9f93917a790d9795b08b56ced4f7fc54439fe3fcee43cff18a535153ea7e4e49cff7da2422c735387d13d260e70d8791540c733f8937f849e028698a9126694a555f070891f486c3cff4989309135927465163f1164650d4c4e70f53862c650d0939dbfd0e23286a1d5e1841e4fb2726215a6d62c644c63256c3411c5399bed3ea5)
(k 9 14 0x1270879ba5e495197facc2bd32315164bc8c9a27b4793f2310b2b4c52264a2943154a24d675d485ea27c8f688a520e2b54a59c86321ec9127c8b0fa38a4c24d6691a3c23eb64a4c5499de1b0f2461eaa9246c5979fe10d99aa4fd0ad869eac58784593b49bfc479cc8b9394565e454c57fa1c829020f6a9206b620666af8ca0c12257c1d02455fe23c86c3c47c654a2867f94357915102a547c642472f3fe8648d2f47c04d1b4848c86a322a5a2a547cdc5ce1a11ea56881c54a8f8ccbc3f5195461b0f258a4a951541c9ba1e8908b389124ceaa3591547c64a0aaa41ebe1fc3f9f4a4a3e470107d295164dc8949845a94895389686b8ea951ed193ad48995d43513918a0ccc81cdc6694f81c8e0e244892ab5922a3147d8383ed3d669329222662244cd80c8e4e49c1f4c22447d93c8d3e21a62c1c4051993a0f235788916686d6468a4a9898a1de1b2324a53e627aa424649bacd0786a4e1eab24a918d11fca5948524ff234a6c612c7f27d4f14a879994f57c99a2a456769f8388109d246032324648cb341d15acd2414ad1404ca1121962a59d646688ec656aa5a4a3c48933405020f35d0f34929291919331e54a9f9382d54e7b032aa47947acc839748e83dc2eba8111e1946316d3ea5878a0a86a4c9c3f9064587f16aa73d8c5294914fc8c1cc8b8acedfefb))
(br 104
(k 8 11 0xad20aab24282ad441d0f0873cc9eb225ca949c7f9089724e92ad452c665e9d0ab528ab2aa82a5d5a24e44cfeab4e90f2552d12705548910e235a94414e649d4aa70a99b8a997a4e930fe93a1d6b2913e2b4a982844d229f21df621e9d25a56a4497a1d2e4951941482d447fa0a7b0979789793a4c4bd2e875aaec2e8ad3c82cd0ead12f25e874ba963214b277d90749cff0a58ccbd6b01082a26ab2ce6e26efb0a99bc151e2a44393749823c878cd344986b47cb54ab5978a712a7b12aab2424aa961f0b)
(br 72
(k 8 12 0x56bec8695a62cdc48ca562a161f669c964e2250d8784352e7daec69b160e2949d4a487aec2ecf2177417d95d2f49ba0f0d69b144c61f0bb3a5412d761770d9687a8bb86a5c7aa1a20f51629e61e0935494a56ca45494a5687925aa57ac2c91854946621e60e21c5390e3d51e6b52b15a615a93c94296520fe878ac34838bd8a897868a50e2bb23c9aa1a7991c056b2f1a61254c64eab4e8969a6f50a987887b4d4f0d948d343e1643497a0f2d1434edea86c3c92a1ab55d93550c50cfe50d767922e7f9494c64ed380c842ed8a0fe4fc9d0f7d95615b0d25e2b64f1542c8aa4e4543fc9e467dc056b13)
(br 84
(k 8 15 0x23c90c3d2f262276433511e4a9bc17a8f85882a5d3a8112f69a3212e9d829514c52187a4c8a88ccbc98c158aff2ce21f6753462a5307a08a0c3e6210d7ca0e98c3c40ad48698a98881538614c51ed312d7a9150e2938688f11f0b4563297978a712983a547c93321f2983a4c85887c3652979088f232973e48cc5497856a9cbb4092743d26315ff31829cc479122d40c2c547b4cd63d525434c513a62d44f223d31206264ec43e1662977314a90f1eb291ea558f54ba747a9518696abb90a94858d3538b321699c3c416668312aab4e8ab09f82a0c8f20e52a558aaf26220a611e4ab92931185ea7d8879254c646831ea971eaab21e415ea44a4e5254498cb41c61b414141fe4ea79fefb8a825dea92cdc82abc4c60b2f1ea1eaab0389d5ea555129798c3e16cd)
(k 9 16 0xb51515da16ad14a66a2644d2f1ea8999b0f3b88999b3129455b14c244c5694acd7d8ad043a5e3214a6b24e8ca1d6b2f03fc8e4e559f7130a4a954108f1fd2f275a8a57db3602890712b56a34c972ec38a76664661612fa1c36522ac478feb513a2d55e41898bd2ec9d06f859762ad3b2513193a661f329539318a9275d86f85ab42b4bd1b54e1cd762bd3b1926244d31274fa4652b3e53139b160a1c456ca42f49d8c8af1f27f56c2c3890d3e88b25c7f56aec55839be55a0fb389f56652b1448eba4852f25f251078c9a649e467dcd55a4be1b013c834d4a610a53caec578569e4e22b5a7290ab34ec2908559b6630b0f22ce0a98b152a34c12e938aa02858829e58ab3097c652e274ff7daec27632494fb448fb8090186ad425f194b8813fc25e6f5dacc5dc356a12e9d2ecc582893d3cff7dab50e0e2ad15a4985753555cc4ff290fa449271fd5a2d531113a092796a0a3fdf6ad38c543e92a0defb4486f25c4b9517d9fd5a25c4555186ad49390f3fd4f41e6afb38aec7d85acbc44c3e4a15b0f98c2d9a99)))))
(br 87
(br 131
(k 8 13 0x9121a599a664ab42ad52254fa599198a89b4642555641aa44b922409927d99a742b50d4664243448ca52a5a87d1030d698ad1f27d2cc48a4252cd343c3592a72660e24acce4217240d4492aaaa4c9cd33e869993330a91deb63fdcc4d952544258c3558c8871eda68186ac42053e52d5b909f24d5195461a13a3ea1b7313a494fa26e1a816483dab4569334ad54409f4246961ee670d6992f0fa86ccc12a2ea7cf9434e30f2b63349da58649f50d99c841023bb4e1a914baec66840d929d334b20fe4faac2c51640ad44cc7f81b2495a9633502d33e85693b192d44d696a695ac959c047ca1a2a4952c55610e910adc752d388b121a9143a55a626c54a742c5525054b86a4592c5)
(k 9 16 0x4942ce164bd1362bd45398b190b32862ce5e56a9e4a50dea2cc972ec59a9e332118a7abe4295761e4952c58a129546ce714652e1529726694b24951ea8cac54f0d25e8ca1a256b125e2a6a240d63190791669521e82488775881de46b1a8c358a26a81c64a096248a7652d4f0d8a8b1166b50abcbe1a4bc869673b90b2486a4291b4e02ff18a8589508748ad489838d2d0ec912a3249143b4c3b96721f433f49b4b899d849b64894d2c4bccda6bb2a2505512a277388ab166795c94b505924543ba9522c51732e62a256d3252649dd4ab1868a94cca70e27eaed0b1234e8b962962ab162a884b94e4e9c4a9314b19992f85c3c97894c4ca5a1f2f538a89c4a944d76037d05f252cbd1314a8714a91628aea9562c97a8255214b837a054aa714a4b8794bc59c86a2bb11e54490a754a485670b0c92952330b1408f436a28152ac63208164c8c5748191862c0d153688b52847b25661fa69d9c24576774b9e43f56a8c9352665a8da713f45294b59b159269a1c1728b0d340eba772064622d4ab11565a89b25da6cd80c5c2ecc52b6465285a992ad598b385a2a4cca7c2c15ad3998952a6161a6912c58aa518a43e16b325715928569b427642bb14e4e890a9c9d3148e9fab1528276068f316473313b2c657158c8b31215292e32566bb13540d212067b91854a06c934d4a598bb4bca452458d3e4627464ab481484b152854a752f330b15292b4b897325670b7a82056253ad4c90ad648d34fc54538ad6482b96266a2e2e4f8ad23ab1336072313a7e87e9c4ad1f50e66a5c274ad8c84ea656a12efd12ead64ace0327))
(br 127
(k 8 12 0x1194c482c0d151491fdf680b3421a8ca1e0624c8f1624394b39a9c2ce427f80ad45c9031170d588a9478ad2627da1ab14f84351510f3bd6d528f1524892740d193ec439230d58a7d8a21a8bac48f19a5e90d4843bc8c91a631749d629f80b4c22432ace4a8c82bacda24662a3460222b4b2b71919b018b91929ed323246466c05a658d4b4d459a02d17dc9c49cf3074f852e1ab521a90b2490a1ad321a64a0a22b0d699f634e0f2f1a640444c6507a5c5c69ae68c8b37d9214d4d18389f1f6b38a88b27c7dacc4d60ed180c9d0e0892ce5e12f86a44cafb24241da28288143493b450eb504ec064220e9d688a6cbd3b18b4b86b254ebb)
(br 135
(k 8 12 0x5890d699172c59a10a449624c4b1488b152b4d8a45c29f354644e8fa86d44f3070f59a8796884894ad32322cca592935295ea79a8c9d769f1ea8c854552f58b9a2173074c4d10a966c3652262cd4641662257b3166bd6161a3311fb0d095335319a85cc36333b107aa890d4466a4268d55ea13e5e974cd2529534662255218cc9d7697131414de2c5924152e255130f93460a899bc7aa1a8c840b464e971224e83ea1b2114a3ec4c9e314f51230d122d12e90d24268a752ac95d890c948b8b39091758c642b65258c342c61a41c4ba9486a449641e4ed15a9173e4246830d4141ce8215a99126a90e621ac536b26623e51715b0d48a549d852c661610748c36532123298a2e0ee912942b4779894b3b2767386ac5a6a7)
(k 9 14 0x25cbd2e2328b25c22c97808a6a96328f93ad426e3212937b4497c0497c344394b195a88990e8f25e99848c4c87a59bd92bb12a9091d5348a837a6c58a1e670d97b4c2c458c66064059a454225fb014b8fd26680c9c2950f195d85454ab10b152b144cd76628a558c349090e13723589232259b0169a7c7d88b3f87da2c4d516689667f938459523f9232f12191843bee5eb50913b8a5c35f62970d3fb25760da48a55211924a55f589f2909fc8e830c84b12d4fa2548b2627daa55a4ac4595236923173e58a1024ab2439936a90633f8de911164ccb52786322cfeb186cbda615a5ec84b53346697619b2759a067f05e967011f733669194344ea943590ed12322334186c54152935ca1a49da3291725264e3594b59c056a086a4293549732906d5c9522e5315ec55a64647ca1a9090ed310e9b09b4584d88b38c3438acd0e0e29121a9b3b8fc21d667f5dcbd2e163334548084cd2791ac4fe49d154052ecd122438913464e49c8799843ccc48a2a2f667273c896a448710e7f1722950f190fe90896b4523274baed3f07)))))))
(br 103
(br 125
(br 99
(k 9 17 0xa50873aaa452b14588793354a30ca50f28711e4688d44b3552b309154937898732a44668e9ba5d62a70d3548b3898328b669aa49727e7f1a662b05195882daa49aa16a8ab59a09194a2a8cab4465671303991719038d651644b4e1a21b195990b10653b4c1069729e1b1956847522a72ba1e61a8b62873294a910f8c9fa9768ac44755acd34cec4c90521c44b355210e66a250211ea914a54a256219a89226a90fe548a9829352a6261330b11ea966a04828bb89a449f90d8c89ba5da6b15685293e20d16b1628a93144d4fc54cdc418899bc3c3155a54c143c9021347ea0ce622d4ab127e2cc83879771368cb411337618c18287d13b4c547448b7ced338c9cd6220c792eca9106910c3a890254523050971ce3226ea3a5da6b15689113e244419cd16b162af42cc9ba9c13f39c9522ad828d10915395a8309d68acc68aee26102ad6689ba7f0b25a94bf494b142ec97a3c6562f5)
(br 105
(k 8 11 0x1eb2f10e3d49197cd4122c5438934b65e102b966858c9519276ad11da4a7621d074de5ac514e4388723b2f414cd49ae656a90b53155221e42ae44d9494ed4ec1978ad0874992f4bae59a4cc62cbc4dd5b2d0399dd5a4d92e2568116a52a2c44a14879dd4f3b58c3409da1e1ab53054e21e9daa58a4bccd4142d53b9792b4be0a46d1543d9a9304ba365e8299af55cbe420a9120a9f0a93b93eb16288124440922794144bac55a2569ba0e93045b366e3360e9b2328d8453d6567f895b348eac66e24444aa28128eb197a5d72bd)
(br 93
(k 8 15 0x388b192ccc2c5167c92544d7b4716248ce22c64a89cfc12540922879fa1a245f21314a5333892544d22f97a8205012c67e8781e48da3a171340522770f30713f80a5d7aad1364589b7c88754843aa483c3483be44b8a9438328f246cbe0f494989f252f97aae48784d5eb0f12d4ca933f1324365a0e280ad498aa258996932f438a92c421e878689b7c9048992d3d50e99032ac4fe21d6b49a38669634726b4b21a9697a1fca8ad6932f83acc26d4514989a467e44e1e25296cfc87acf3311396919a4cbd0e4cca5c3c82923a8a6b3f1015e97713767a4cbd2e2cc8d87321e1e771c47aae4438f5136bd3bc4c4387eae5134d8874b4458ee43bf55225d6349a389aa3a96d2c2a51999ac4438e25c8439869f23aa9a4cbe0ed1)
(k 9 14 0x1190e6619630d1498d88787acc2668da7e8b14f0f498a725e4c60a975eae45252258b146190f3b9330ef0f4392d30cb94bb444b846be486c047e93e4152e8121a7e922a949848cb43f92e21c438d69154a4d5a0b186a2c459f2808a4ac61a8521e10f3346e92808a93e4549fb4948a4c8088ca927358af54e2144390520a51d0f518da1e810f22150f0159847906852f41fc678790f43acc21e664de36930834cc96c3c24d591274799a1f194392d1fb491334ae8f198284b53343e3221e9f9cdfa8358a5da2b501ad1aa9498f54f84f9f2831ad054b8a907f22e6e83a7d8a0c54646b5291b54a4c14a7f22e6e43e0e9f236464b52a60a97689052c51b1334fcba829628b1728d85497b6799a0a1495eccd62974d85a9fabd1ea7c83f69297868bd3e60a29295af45244652ef58688cd257a8b58ccc869f21f32f1fa9707ea5d362d5628ba492f12b8c9fa971fa8c8fd195368b5ec6c15558a2e1b0f53b042a2a4a2c4baf66626c4d9263b9fc970731fd02f90874992ea95683388787aa49b0875487accc8d93f7aa1c5ec1d368b1367c8f91fa8785399aa5264adea525311317eac425747998814c491bf46d9fa6d7a975c810a8736ae43f9fab116a7eaa4a396a7e854d1ccf1b044a74a99887f58c3d66cd))))
(br 104
(br 90
(k 9 15 0x13ebb0bd939eea304d6cf4b7b98e931162e47d498b91f57614b48d52bb24e9f24e5490323844d257ba0639a3444aa6969335c1c85a0e10e9795852a4c3dd4a39a7c89a8cb2272c712f0325af708d3f49f215ef13207073591d1466393b4bc6463a0620a1a50f194bcac4990a81c1c8798e2f493a587ba8d0b133e881a4c6390e428e69f09da166ea310e4592d1fb572427bd46763dc9090e21ca558c66569786a0c1ed525292249cff1ec63ced262765b42c8b4289f24ea325c915e94b3dc8507d5daf44be4a418bb91a3247519a5c0e0e25cf749c45a144baf45488549c9baa5ee931273dcb61529324e5b639274bc0e568f23a25c7328c8c9238e9fa8bb3845c74fd21ca3aa9190c722cfd589469713748d0f45aa61a12b358a322eda0d72128eaa8d11689bf48d88b879461ec5890e8b1aca3abc350a4952b44d3712b569374ae3b27097358ad23c644653744ece1cc755691941d2b0d3378eaa40d321aa846d278ca0e18f1b52e274d1275c92234c84d68d26e56d378ca26fd12121ca38c8a321c43cdeaf0d498809678c91943e1a735ea9c4dd264dca78284f9264046712646c1e96794142f53e31d27130bd9b8cea33e88f116a71fa4dc8394f4b45889c9d075da4c4591f035c93b1541946945d1c24d8f1308b226932272d63883d2ca5c752d939ac9b8a7c950125b3744e4ea3528a32a42a58e1fc7ea2e4e0ad51e266f06589a0f4b5da4c3791341e96216a324e8b9b89dc4c9dc1e1e8515251892a032742c2a47145cacde4650642d19a5c0d0eb3)
(br 130
(k 8 11 0x2a4236a9498a93041cd26c78c846b1deaa7043c95524fd4749c97a4f1911b255d8871e4b1206ad10e4991a21e4aa963acc26d52122c56388b28c4d97ac1292c78c88d2c4628c553936c17acdc498974d843ace061ee4ba6c2f52ea76083d522a712eb10a49062da3c9781ab421d26a963cac524ea8790f5184fd06a36089f1468d0c551a4415d53a458a93077968629bc2ea1c438d27549aa58e48d2716797d143b8b393d2d3f136598b35e9eb4718e3b8c72ca859de7e4c4fda3d257713)
(k 9 15 0x1370d13641cac2c4a38683ddfa830f21530d1fa8f58a2c28d829b9b8f72a44b5ee9b958358294b935c0d66a906b4f92144c5e834cc47d31676f74db04568a745852c851359b1c1a54e14e7baf4c14d93b49c9b5986b26c7b98e35cee26a316724e63d256603b2e5524e98e8f242b3073ad96635a7e0e1273dcd69f0de3bacc1ddee9b89aed1b2316624243ace060ee930ee9f13745a6d8249c8f059e6ebd9ca6ca72cd03518a310e10f2128e8e59e4eb30909fa4e9de8e2ceb393c4ca5a6625b4b48e43075d87712b2ee5e8f1864389baa49d909254dd46b3126618459473b34a9c2b693928a79dc4d8e2c4bd039af54628e06c10569a6761633b398439869d2c67215a4eacc4ecae06c74192f2367706b9db1c17b672370d588a36091b14f3b63cdc4348693a4da1c81a5a5e9ad8208741ab41a4d6a708334ac58f2b4bc6413e6190ea56093b276b1638859ea8717a14ac12f53e63ced4613e488b3a7c43a751abb1861ee9f6098e3d463cecbd51a0e2618e549ec186c131d068b05ea7c9d2a4ee25e9da7ca5a765693b549131653a7746aee0e435130c57a8832357aa32265191617aa34bb043990d18a83234d24ec97235eac7538870f543a8cad8a511a6921e7642c9cd6c2951b3b7ab1c56e262e60e2b67928c3bc4c872768990f0746aed670f)))
(br 98
(k 9 15 0x28c3dc7980883a2c44d7a9b48abc348e648b1c41d134f913578af44c9aa92f74d91351b043c98e2264dd24579468198f351164d95e51c358210d17b4758abc162af28e1a81b0410e8198443c0532206a32bd821ad3726f2325a86a564ae0747039a64a79dbfd62c741c640a68b83848b1d4e31c434e27908722d8eb159863c344c54631d62b31193d5464ed8e1ea86a1d83371667c97a27cb312256d5d554c2c79dc4d070f1522a44da56af1031e506c7588af40d821632b1065389158b1c18e83968831f2a74eb05ea3e48797a43d26a92929fa8e58abc235f2c108d608a3a0d622b4f524c499acbd8d68348b1e270517a1eebd80897a1cf7868a923611f0b8c8917ab1cf9021c8b5290ac12c4548872158221c8558d6e5f0d53821cc29924441936c125aa90917a8b1808914066abd0a5609622f60225e91305eac73e422d724bcf7071ac9ef5154842a9c9b136a33dd8227ca510aa709e22d529b58c366e2bca387d4b454c36b2870f5a884354e852a4c79892210e9b0858690d7aa9d832f131489830514a2953e172214915ec0536f7052a0d3e0a543c354e0f30d2f4439579b9eea94dac6561e4912bca92c4478a5aa526539ac358f5538549e5261e4b1578f92a50f2b17221a7106b96a45523d486a1d4e58a2c96858cb656122f72c57a116a8ac61a7ca6e0ed3)
(br 89
(k 9 16 0x2bc5798e0d71348576176b966c1c898b915ec720ebb15e41d7256aa6422248190434aa5470d0af908af2ed72f509b0b645a64f22422c34b5554989c9c90c1d7614e378af2ba654613e57ae59b0124e226710de51e46a5c8452e6a7f830d1cde26a7928e470103789f1321cda455011d4f2b95792741c2932393837a1e8e203354860e9905b484f2b95d90d26e37845abe47216385d98e51cc431caf978af8994681176a588b919722470756d3786c855222651c81438f2af08b0c28aced034c89d9a4f52770358b1d0719077669764655e135a8a42464b93cd2cc72621fe6a4c676cd07b3348798aa290913464b93caee0e26f1b08c830c66a299232b1638fd668a8cdc89a35533b18e11a77a3a0ebb119578464c2992c58e51c4cb1d762259a09357b1c44a1c8c9624eea277057ab6428d54d6e1a4c456d0b66a04296adc855e21d769910e12646d44f25d92166ae45ca2633506b17ac3c43d9a25ea3d25761472da055e24ebb10b49d9a29c834ea042055e66ae451ccd31e9241ac5eb0524e2329390927233215788529652d72af0cd919472a6970326a8c88c92fb0d2e2a26b4926a3cabc9d95f2f24acda8a048c9510a59ed5e5da6449aa55a1234588b2be965dd351d33573218392f48c66d448c91321ca3335124662a4dd0f21e2166ea310791b36a2810fd2b7193a826e8b38aa6522570715754a7737a8c861a49cbb2f43f50d52a145250d5297a49b34529466690f0310e53852e0e8b2ed26818438f31923a4ad074699b4b57ae44385924e71578af5e9478186b29445abe461fa97a1c5697b4717a2b519b3a57270bd5da0657c1e962f4859ba6602b5)
(br 92
(br 131
(k 8 11 0x4355e9b1ee26d9a8b19a81a1a1de42bb10360841a2c978a8cce430d5793340d0d48577190f64589f5d9319087a8bb98a35f215e66a0c669ec235820a75154a2c2434d2775146aee1b0f029e1a8d21aa94590d10f5da7c86a2c86aa5260f69f26a3ea2c2428b8cc355e17639c8d4b26a486328381ad4a3a5249515a4848536cd1264daf66a29c66abc1ed5ebd08795907033e8a9334850a6c852b5488d7ca4c2a48510acd4daf6623dccd10e535ee66be43c9ee66af4081a5cd440d256a4be8b0347860cd4abcc44bd33909634d15b97827a6c31aec8b99d2422e6e0f25490a9b0c6bb22e6626caf95d461ad3)
(k 9 15 0x26ca58d3ae8b534e3a66cac5d92b4b8bb26e3dd2795ad5260fb2b57a7c26d9a08b4d91f3715e2bc97418cd3dd363dd1f2b69af49a91e236468c8873dc516ce7719a7ba3da70314e4d8d326e8315e51d5769890b4e6e9b2c87ea5c24690a5e6ecd2ec3e54e2f4f99b890a34ad334bd95b4cd6093cce0acd0f99b84baf4cd95b4d1ef52323dda61363596297162af097ab6835792f1acb14bc6490ad425e42439630f02e8d6c12c4578c75b97b4d4e2bc8186099a9baba5c22d825a87726c3ca0d5e24210721818595072199d1cb2a5f574bc6416543a6c94a72a7ab94f7bb4e563dc485167bb04cd101484cd4587e952937bad409bab9fa87b04b597894a6c7ea32c110635ad6422668f1161dcf57ea0c5ea6d9a7ba5c485334d89723ca7319695747bd444b8832c442a1c6b539375795852a5c8f1ea2c676a71f29b458a92a294a5c1b4fd4852eb110f548ff4b91b4db34499213f536f73bb4e6f0d19a0d6935a84fa0c5a98254a4e1e0fd2a5270f121292a6c9cfd0d6a949ad5ee4150f20a5a886a361ea720a5aa1e931ee4fe0a878a75e89aa1cf74f846c3e1a832aa869ee8ca0a9b5784da4caf08f4995ea91ee579ea9f1217ba322444c4fda3be60a15279155579ea1ee1a8d879dd7713))
(br 86
(k 9 12 0x9913689a444dd062c60a1632b4bb3411a2c61e7789aec8789bc2c89c3d022270f2165d929544d7054890f0719591953a5c09d9d92b4bd65478ca0d62c70f26693714e3b92e1acf32b4a64212725e561e66ebd035c866e4152124e6b95b1d22d30c79ba56162bd4d8f728c1de26bb46895881cad06c78c84f98e2452e5784bd2d1f035a8cd3dc63a9c0f2cd3b8c33349b4f858a5ca32457a2f485bd58f370b5a52913587727cc73c89b0d64da5d6223c9f25d9a25c948f28323c5ea6def2b69c0431ccd058ced8f1941843cf64dabc3dcf6c7121a590117a81a45219188744d514861ebb468c71024f8871cc910d72154a4caf06b20d4b8a94b488499d52912283908a5a3ca59ae03035a8931ee66a3c23d7a81897d6d8e6b14e2d52619a8f61818cf2669dc8357cac12280c0d1e1232106b2c523233baec4b4ee2c4915e886a568c899c34e35119b31244a88731e4ea556532154a6da707)
(k 8 15 0x66abc4860ebb182579771903ec4d5e5d90e146b1146c19bc149988b4cd8217a7d1821c5630d578246bd08b91c359ab11239f848d4d86ac666c19ba5c2aecd5e845a0252b042259a51af66e242bb19abd83b4c2427ea2c319fabd6092b638af0891f57ac112b4bb1e322369f2370d0b246d3e46e1a4dc48c851363a4c2c58e86abc44c633e893a167d588b144af56a24244ad44ae6a63a1a1327724e42c106d1f495abd8e23695a161ab169825e1ab1162bd17a23287a6425e32b186abc4589ba2e1a3e445c361e10f9893a44af4f9828878c63f66ebd3e41464487758a6c8b91831d6e1f0d21a2f69699a4f2b4bb0422d3b08129676296569760895a7652a5d62274912762b6a34852ec105ecc50d4bac61e2164893ac12c60ac71322429586baa9b48c9467c9f40d73790bf432a329090a28d130d60b4deaa7)))))))
(br 99
(br 104
(br 122
(k 9 15 0x2750142c86a9cc50a720d629090d316267f14e9f083aa4b39497622ca19fa93ced6242c45b1441cb3589274dd4f899fc9f55cb42272d08f36a1b37548ab12b4dd528f226b385a0241c46acd135d94f29f274dc46d1749ebe9544c42c85cc50d9bcbd4e03ba4c8722d4a5990d4bcbc4354e1f50d8387d599fc3e90b3c92b7e8a554a3d62c9036acd5229b272a41a459d1d528d539275d8939ac8f2cc7d5883ec4c9ba3c1be5ea706f46ace160da8d26e898a9235672d62c144191e25e82a3451c354e1ec8329c2ce4e2ac869ed5229dfb475883892a8f29c839594ed255989d13b90a0a8d53d444789527489a354e22643a3567475d85da3c43acc22e8f131224591355a0c4186d244a546a9d8a2a43dac4549633706f23d861ceb6a710e5394392ace170f2521674f8985991f270a35494944d673f044cdd464b52b0f8584693aab0b343aa421c6b89a94879391cc37aa67e0dea593a8d8a27e93a8d05096c3d1283a541468d275664fc5493b4744c4d7614d3f64f312664dc43cfcacc3e1643e8f2d038b24834787b9fca562fb)
(br 129
(k 7 11 0x7f9d8f712f2f246ff95a0c358979ad2e07d4346b97a5d76404c524e589fd5707058a0b0b9b821cdebb20ac5a79432575131492c2c85cb412e565dc8c26f0b4389395c165e2ec2360ac57facc4ad625d8f74ac46aee46404c542c59a0ebb20e28f3b4bac63221737256859772f137a6a461ec9383ac43da16294f941e5a91bdd6a494628b385cdc3de4659cae0a8f)
(br 73
(k 9 13 0x37c9c86a1c94c4c16727aca4242d4789d245988747887b4894c84f744d1a0dea70de43acc16d628f93ad41ae26234a9419373e42ee5e7bc951e1ac875989fcac9fc4c37c1d564ac27693cbe53074bcb4478a5539662cd2b9f92149d3b8388da4e899bc4192959a1d2f1274790b97cee6e29d2546d2712758cac939ee485255dc1ebe26647cdc94a16b3093ac51f2b25e949ef071764c50d3686b529671396b244ae4e0d6539672741e9e42c42d533b27629657271769dc1d1e0975dc1c7311d93a953e1770725c5ab0458acc60883192a92d566202b34ba1c2a4d25350d1b49d216a9648b323c7d5a88ea1aa74ba965e0fa43acc4e8b35ac0441b144ed0622c86ced2eb17fc6456ce61ce3211a438fb2f49d25598b32442a51e2d566879b88f2a453931549b4548c52a437c9d4ec10ff53a5c4b95293ace5615331152b3152c50bb9898a911f2599f62705)
(br 150
(k 8 12 0x23d370e652c3c61a863166e4fc21cff3718a5d9630f7d92f43e27290a597843cfc5190f0f7d87b2c44e98a58a1c2c4f6a547c2c30c7341862976871cd1ef71f622d664791309528e4efb448ad2a5ee1ee2a52b0704b9129587bec8391259c4d761ac832cc5490710b9fbecf61cc971eea995a3c47a2c25ca9419661f65d87385994549ed1f0f588ab08f93a943f8832351f3b15a22d6220d461526f59839a0d562cc8f52c3d8a6914a7d893a2d0f899270f687aa459a6e152b38793f2327e9530f7dd1d622cc2c61efb10f7d8b121e9583a27295d841cfb58907559cc93a5e2cc5d9be1e8715643df6a562859a269bcbc599563e53b18b05277137dcfc59844d644aa7eb17dc3e162b49c8e6b127687aa48984ea34c983aedee77)
(k 9 15 0x3fc050b11a558ab0f783a268d5dc8c2952e53825e5ead2a5763fd6249c8f4bcff62c6498821d532f4fd669b885aa4bb89c149b8b19392714a58c041fe4ec50b1254a92464ebba7844cfeb13144154d8da4e2a49191aec7e94d93c2e7e2c5fefb08b28c975688b28d6225d1359883a55135d8a909753a043260e7d92eb1399051768117621b0f53a343d90d44c868634ec1d76c9488b13145392f3ed0f8598a43dee8d0fb21b1958a5c1672f5390f1fc25cbc7d9162a4f74758a164dd0744deec9528859ee5491f3726ead90b2ecc58c8f72ee270f0ff5898a85bed0e10f4dcf654a3c4fdf687acc226a356848d1e8354bdc3ed4626e1ed068f568a32956621c8f10e8354b14324a545887bec83518790c254a0c464f62a656c947897a95330fb4655a1fe478fe8316a714de1a21e8323dfb474bac44b8f6598712328799295838b524626bb192828b123428e9758c65052568ca4ec9479052944b88325b265e3dc9592186b243dc144586b2c52f197f85194590c644690645c4c23c912349623441d31589cc9745830ac4f728cf70d87a9cd33b)))))
(br 98
(br 125
(k 8 12 0x12711d3f64e3fd3c92a4e24ea321eb258a0b3f0a3938b328c9fab68754bfc2ce0a29292cfd62294b187860a8c5761ab124f057f8b144c2a4ad82a2657549435627f08aa44c15196282bfcd33b03ba1d5244d0507743aa4e215aa30ff519dd22116a544c559530507f9dd2212aff3986b1dd4aa3608304b387d1c244fe4fc8c22cfe56d3ea50fe5193e4fd15438a945506ff58cb41bd323c8e6161254a8c14e699224c213e1967e4fdfea380844c3c308da48ce69f106ff5881ac9d37a2c1b5fe26ead2467737a8c1ed2a448839bcd69f48af451a2614620c7143d45520a3c4cdf3f41c43d474a626a5488ab116a513a48c149fa6e2946f99a4ea360883a7f591234713b51e5a94a9562f5)
(br 105
(k 8 12 0x15b0f7548fe21d3f3b03da455a5295b0c33b2b652c64858c2f554a3c55952578a91625488760a7caf41891122ad2bc48a944388cd462a919051272f3de6221d270d72f25af752aa51f2b11a0e6992c6320df4f43cee24eb12a45487d58c54f911958a941f632c149891236ada1624e56b157886a9424df2a91221166b52b05eaa70b3d1551498a74585388f54d6cd624c9687349aa495a9c38aaca0956af4a87b29c8b0a5a78e6ab7b849d7a8b07395a4c2ad2a49abd6307)
(k 9 14 0xbb30459a8c29cb3458b35dcbc22c81aee5e2a2bb7bc1c57a62488b32564ad0745abd8313097a26bb4794e3fd6611357acd8214e21d5a4bc81bfd669915e21ca313e7fcee6210f5125e57d6c978af1326921dff3b30aa4978874f824d2a46d1d5ec10b31ea81984a392691aa51e1cd3e51d5e4ac0f26959cedfeb141c645da32163377a858a2c7a922bb898489628b11e2269149aee0e2ecff0f54390d49d04479163d50e2b70d49ac56641cb31665dc4c5d90744d7a538868c28759a645d9073d54e91057a545790f1359b051a3dc2c4f7a792c549624d5831925ef50a76092251c7a92cc22bc871ea4b54c4c245190a734c4e762c57a226c157889a44c115da3ac5ea8b41c3c2f51e4194e598b354441cc55223cb30da9b92b40e8e23c9f2be464adfe835890312aaf608a92c42a4b195a3c831065396220d53310a720e62f9054a0d62b325a488a74e906c17a8871465d8b343cc42cd5e0e241a4e62a91063d56615293acd1549851af445abe46b1023d166f15e5ea0e2a3d4579ea8328e918de8b14e4ad069336a442bd6625a6924ca3abc4fa8ef541b06270510518252bde9e21e7e25448d2ab11eec15785ea7c43cfc8293f588f741582af20a588bd3d47c983033e87721e9321ef543cdd060c1a7a7e8741424e933f886a4cf587ac56630422c955e92649c737aac54e1c50103fc9cfa24d033d4e657ac440e9e40ce648d2d0e34157bde0e294690b13069e141a7912b341e7e107389636587a4c49d1513e6158af480887aa5624b52727c4d68f0f60bd42468aac44651ac141abe26ab)))
(br 89
(br 128
(k 7 11 0x11949cbb0993fd5a58a5ccd28244c7ea1ccd5a9133352b0b53ec1d92335410ee83b24256fd4384bc9cfb199781f52f197fa4c2ae0e42e6e19ab547812c6b85a4eb50abab61630c8795b265f0309c84eb044eac52f2f8c8a0c9c93a3c49e833f15a4a89749e332f64bd449c87206793356a0b69914a3f53225f0349d267921c56a8c23d5a1c49352b3592af)
(br 122
(k 8 14 0xa4a3c29e1e1f74947c9c6488f41825a3d2e5588f7d88387aa44b889c9d560cda4c9df67f0a50c28d6486f3ed0f548c925c93bed0f5894f24f050b193bec8ba4e83b24649075492558c3ea2bb1f643443a62fb4155256cab4149f94afb5884ab34669445295a5491329cada09842a4ea4a87ec34fab164ca4ad8c12c52a225561024bcbe324fc3792e8112f4fc8eb127ec18282266d93a3c4681b52a8cd94ada27393789898258a54a74bcbc6192a2551337cfc978931028d37abd9210258a3c4c52aa48609626589cfdf629d251466686f126539126d5484a904254ea539b5933109d9292a2554e21ccd44a0453857cfd2ac10cd2386744ac61f0b)
(k 9 15 0x276ff8ca5c3c963232770f246cd0952c48d12e5db24fa66857aa454ac458b364a0c64b5032bce2992a44692e5aaec52992b156ca41632522666962ad9684995f13206b18cc544fd52859470cda3a173f3fd6229b190973ea4a2c55b2911987c2c8591542e621c51542c93a16b15689d2c632699d88294666854ab4fe1fe9fa8c93b35131503faa48998889409830b12a28c955294721e89d3c54cfd0e2259abb10f408a4d1ca3aa487a7f0b668ad0a94795d3f9954a53c92a92495528cd1dfeb196bec44ccd19b3f55844b056a3046111a54a540ef3b2072b97a2671648ab1fa1c48954d6c4692a3888d44cee1e06b64cbd0f12e6096a1dd920c2c952cec4aabd4e1e47ecb5231561b4a7bf61e932944ba063f8879b483a94cd5492b1dca51f5fac90c243c9740ccd3b89740e320c99d9847740c4ecff7dd44fe43cfb0fb21e7da32614a88ca5cab3ec49c3cda8703dc3d927da94958fb06ec93b887a4c3d92b25a3cca3ed12cd54d1d6243cc90e32d0b54b65e25e0e1135b1634f87a4c50e5f0319a324b12a4ee1330f49a074719a9fa1e43d2681d45762327daa4c908195e8d4653248cfb465522a489a34ad649847d88c8add0592879782795e9915ec92824be5a7daa62614ac910329e55a4e8212e5a7daa59a7107d146891462b72d464d68d97896cbc7f246af89b0491a5a649234b4c93ecfe4b452b245292d3ed9a6554852cbcff8cac62b0d)))
(br 86
(br 125
(k 9 14 0x3da448729c3f9271fcd34668eb12264c51987c2c9994619a712451920a89cc62a1fc9b92a89a3e161cd134145851993a1e7fa8d4e1159fabb31464a89158c90f3fda70d589a44e8bb2755244ccd4482db350b22666a744baec454fe4e976a910b454a7a7ebb8987ca6abb42d9a893887c92544c15c7f89cfcb71508b11c779fa1e1d48947c2c449317caed0222715226891469d2ec5d90f859dd223fd4f29a5564e0db5585cfc48c71a39254c64e51da623d3f05d3b89711e7b21cb70f85d74348b614a5b1a499a8ecd38a324ed4f4dda70d58cb4488810e68aa0a89aa54e2a48924444a0a8143e16112a91126111281112915d89128c44c4e0228f31283014645768e9fa1f0b1fe0e7413fd3ed358af4157274895225ca09466f1277c9530515244b366624e15c6f87a8c988a8c9df30524e21b3749edf29538a89c444aa4898ab1bd124fd0f49d2e52a45763e482a2609189a266e8f12a192611c4919486d226273f0649f244d4546466b2554c966c3e1609e3da830f08dd455f2a3078688dd467e7f2525753fa3c9ca0a8e87c640ba2d93b239ee1e9fc2d62f5)
(br 131
(k 9 16 0x97d4458c64538c929c3d54ed33989f15c57ccca7057bdd1a6992d072b0694e88f29e5280857ccc2bd070121e25e6695a9e424cc97262c908f64c55016688321e93a3229d4a2f47749e462672d465fe970ee434f55392d3d51ec91fed3588af047c0e6e2028f91ad45ea5a23446cc6770f12d4795ec90e6d37b9ec8a96212ebd09758cee3222a7ba03035a846bd43dcb1968a92c5017aa3c232b11fe97a07159da5d9205ea3cff998f522a4baf65f5b25e47cada66b0f54893a1ea9194a2a2d45e9ead3808b522a8d34dee232830f54b64e8ca5c5eb4d628b03f9a4d617b215383fbd6528a89aa9a4f9273f87f34cc935c843fc4c7ab360219b0d4c4669dc48af44fa9f037b8f524e9f2065e8ee44c4b49eb21dd032f6460fa9d649fd62ab0bd2a2f54785453b2f54e47c8c262f744e765e9eb0f4682050147c0d6a4b5234644c9221c51958cec526a28094e0ba7b25e4b478b535c9c232bd35bfd2e162771626693f899fd56bb)
(k 9 13 0x49cff1413faac379fe47c649388f3fd2ed30af9231511f235a866cac831ee51a9c93a3291a3d9269abc4ac8f2ed22588b12455622a8311258a5e3215f2b23da6bd0de5784f95f2b41891ad5191eed347c0c25cab5882c52f2f2be162ac4bb24d3808a90a99bccc87812d2f3b3f8978cac48c9a64647f27e6f01418a32ed3743cab11a64880d3d566b08980a0e26051e0a613daa482a4424f434ad2e6484ad2f338cac48c8952c61e89aec64a322629587919162c90a4a5e7f0534e56244b112e469a6899b8c989c2c28695a252e5047b42d2b648accdda701479132c489963271134896337039a5d5212b47a5d631911a408972428d548ab0a5a8a352214a9758c3c1a46154837aa4da244a94b92715691242204859be62a97cc148292e5289754886a5461a8d12d32ba5488f22e4e43d273d845a26589854a24f512a5f24bd274ec9792b9d92b93974949630d12997a56734bb254ef5)))
(k 9 14 0x1070fd8ca1ab120a898b1869fc16289a261a8cc3c4351951a0a2330d58bfc44d1914758c361e5750d7f9dc464ff17641c4c26319879fea32553220b5110f3fd470d54913448879ff19415132558221f0b14627d565ac9c4651e4661e731164191939bfd62bd0bb3ecd30f744d3252aacfe12f4bb045da44de23697162fb7f92b2564ac9c8992a518a32564f4f23c16260c9d6a4ada69f12e12e4b49d6a1f44bbf44bc35932f12e5abfd264ac5d8ff23e32972266087f58aac226c124a8aac64e2c4e6b518616244a3c9f93865464952c5fefb5e8b11ee4ad0b20c45c8d62b512b7b8930fa8b5887e9944c9b49d51b244a90b4ad62d357c04468fb4e889af444ca32361e7da74559a701448fb176828fb89aac23d0d879137d9a6a54893120c0d72fad88f85a5c56d46485762b6a385c3caa8a34852986887a8c42d1e35cbc86c851ad3097a1f5b4b92111a412a29488f4e9c5f242c8797685a349d27647976bd98c14949053e64e838afa046f2551387812df3131f305a3bed5234d1915b8c9ac4193a559a72121e7d8c3295a69515b20e1e1bda67da8c5e9274ec14414529fad3978fb87c2c49e2614a6b0de7d8c89569c058210d4b9d447a0a899314350b4a48f519b48691e458c10966d3588b89a944c482a2671574da1f30544cfa1531386a446191615b4acdac33587b12f43eb6973e54641c85be6268d10108b97a2717a688f2ed01ae83049b331223ed524dc244eb0769ca61a95648a308fa39cc08b3e9f6c18c898c3cfb7e8434cb190f70f07ba3bed5283086a96323f83f64f2b20e93a8efb47847af47dbf47ea330d87a5c4b8e6122609f4bd9389f24f0f7eaac0c1858c193d74fa0fac1294977e93b283190972a63298d1c25dfb2986b2562f5)))))
(br 105
(br 131
(k 9 15 0x19a5e8cd57c04153215784868eaf91aec324cd3b8bd21b034d8f709b5ec048ba061229b5e9fc2066b26d925d8a4c9c58a6d7b2f22e459013b890c04a289b22e92b15ebfd2e12f336062057b1512aa48917a8773d61a0f2812457a1232f81aec86881a485da46065ebdc2457a16748a542056af733607014791512a66c0443c254ef215483b9e431a5522bb57ab421ef94ae621372f868937f866a43013dc7b92617a86ac5164345eac53617ab17d9035dcbc8b82c6628b3ed7a4ccb12ee1aff4b89519a4a9f45e92b3e895ca61a9320655a5656c931364bcce1ab12da569475253566890a2ea39dcfa4bd4b4ce1abb57826e5f032f49792b40c4ad372f8aa4c5e84992a43d2ca3b36070108da49ea52c4592a2059b331272f868954bc8796acd7c85a9232f81aec868811dc9996a93a48ab12222d2ba0a6d7a2acbb10e2ba6e06f747ae428e9bc0d363d495a2f2d0b12a4879dc9b96899a6dff0d4390f3d454cac0f73baa65a1c4b97ac342a452952712e5eaf90a9388f7254b980818e5e7bab4a548c0c2a5722e49598a022ec7ba6d22bd478369768f26c4985ea3d764d8558a92f4f68f17a91a59e47c8712a24cd2ba0c35528721a54a024b4e21c486a1d229512a3b91725a5ed1d36b157b1460890aecfe22c8ecac314b1abc5c2e69af922a7b897a2e661173f8dec5abc350a3ec772423161a2670d7da1e8b242254486970d08eae5ef4997cad2625486ac44b95321081868f94350e3e448c352a1f50d90aec478953e8a92558a52ca5d5e1b2b5782b52236c948b1f70f0c93052b2b0175f6b930446b165ef912a117334a65f0d152152bb568a0cbc5cca4bb86c85eaa7)
(k 9 15 0xbb8babc4cd0e9bbfc043cacdf5742858cad5e22caf1163bcee1ea7045bfd2e07743bfc45cee81d3d362832f4cc26c8b9d97a81cdd1e1034f1124da4c29eadcee1e7753885283652f4a7a8252d2e55c8553cbca793ba88b4ab72f0db4fa0a3e56f713656cbd40d1e21c7745d2b10e518a354852a0c9b58843a0c9b60cdd3e14a8bcacb15784295f175393b23c772563b93657c5c153312c4c14389f2b68f26e6eff13158877608b9478a9282b92c49db050e27c4fa627c92d40d4a8f26260a6e6e26c1b69e2e5368f091478ee244c14da7e56f7129a78a32c51524652cde9246c7ccad5e1634f2ae2ed5e9dd6e1e117a7a6e30656851f2244c19a94a4ad933b7ba9e1ac5061a0c41b1462a6c1dd726285899b4f4dabe2e27c19a770ab60906c54fcaca790322e18b1581d3cfe12260b143058b374fa6c868b995893a473706d2455a48d1525d732b5e89584d9495ac8e6ead0a3cae2a91ae6068f7b84f962bd11743445af52e2f51eb913e1172145c45c34bd4b84ecd249c34bd47ab45ea2e45dee1354750d23d7a979ba6dfe060a7e422161a2768f1829f95bdc5d94b1bc9f6094f16a5ca04951fcaba7d0a28c40ac491a555f1753c0480882be58a176f91f32b5392f098982a94386d305462ec3eb052a908aeb1446aec4a898b160b4f18b377c9212cf3318a255775b86a9e1ef5058a94c13e58a3d42e4b125262962a52243bb06760875ccccc527697b05eb0d21a436762632718b2f7abe54e176b90adaa4914fb1415b278a91240444b153e2ec51c0458d252ebd052982c54f8c53b8ada2ac54392f4dc4b4a6af55b334bc35fefb))
(br 97
(br 123
(k 7 11 0x176206a99ba6c9797aa743c4b45596b374d85ec3cc953c34538bd07f2d61a62c0e6f0117a64886b255a0de87a145053e87af572116831068794ec968854cfc5e941549fc17b4144a7caf28211285989a30f15ec962c4c3b97a8185ea070d3153e0df0d09f5e95ec5a0881ae56a1526f27caf176d13165a2626898b2d0bb8698a35c0c62abd9217ab90a75db44549165db161f07)
(k 9 14 0x4851317a44deabb1764192e0bd2552ebb47c641fa9728c9b9fd825db24404bb8c9015a8f529c4b5a22ac977aaec96c5428d56c517a7aa06116b3b06325ac066a0c13d5038091329d77192d54a9f07da166288f5db465a0b985bec25c4a9f68f5db443ed76c55e82e49542df63053159a5c4cc5ca5d768f7a91934498a3268818d12fb097989f289b457609544c3499a16d160af49891914d98c2d8251d335dbd54f0f0c54f86889559a7497c04358b98a90317a4dd3381c66029f07dcbd2e3ee1ea76089744c56a740d69f23e07015a88795a12f3343dea9d12e64c059a242689215c92d2f45ecc468c3468bee5e9716a4b440e32b94b94124e9fcd5564fd272b72f7da7c9789695a5e99aab99896aac4b4bd97becc9489032f56a8f13e3451e0f26898a8f28ea75e853c8453ccc538bd08d4ab451f477ac3d77070b312e66c1c5199afb8a868a5c6882552ed15ebed7612e5d8a3334bb7d96abd808a314a4489f83aed8a464254a37db044ba0a7daec414fb6091912568c144d64e224c197bed76bd53bfc20c8f64913878b511ec9808c91069d21ebb83855e56c943c0a3a5c359283a1ef50974359301538f520a3d50d64a9c1927f86c543061f0b0573c90e15b27a585b52cb525c2f483234fd4ab06322648d11a52d5a7910d4695a49c7f5aa1c3fb35930159882a0c87a0aa721e82acc878b393c4c55c1c2962683a0a9121a23c7c94a77958f9538a93e6261c41851ead0f2a51013c9014365e406268d59855a1e8f234998f65d95687a1c54a1a9183b258aaf))
(br 131
(br 75
(k 9 15 0x2c4b6a544a9221fc910753fa55931728a48881a54bd3fc8c589222f4af91c848a8c13fa425a8872c52121ecd25e2c4b5a4a43190cd58852eda87878b115e999096b0d3891909e4655e7fc842591943c3c439fc60923588669fd0f64ca52a17a5259a335927f17a7f9920c62be96bd3fe472119a324d6b580acc18459c853224e8cd25623ed0f2bc359368b13143cfb7ca1a77090bfc870c6af4c8499fd0f3fd62b33884d83fa94c2b10319de860ef43868bd0c6f57d86330a452a12a57e062c499598550d63b8771acc6915ec8c5e889a29459096b1980ab48b8ad7ca1a3044d889319757a304c922ea2bfc51582af0bd609927f21b0f21a8ba452a435ee1fcff0fa4daf4afa1ef52023e831d2d6686abe42a71624a91a43d7a16656cbc952c42f54e17b1948d67212d5fe2b67913e6b21ef7276939fe710ff3c85ea769f3fcd7010bd21f3b3fd3e953e92f0d63dd6a48d3f3b1ee27cd727292ff0d61fe4f9ae47010f729b214690d649eaa710f3252d06b4fcd6767f8358f57dd351d3252d93a55221c4950857f9ac1949490f96db497a42ff388ff80acd0ed115e48e5e3ec52d3f1913e50cb357c8c923244dc8c4f90a7abec45d5e81c643082b8a72f3892310a7abecc62bc8f8cc3431923579eacd9983de9a50d3586b243d87b27cee4c497a96a8c34c72323a93863429eafb4887f8b350d5f2319aa6a1ac9085a6a8a2146186c664234466a2c43acc328ba9324226dee26cca2ec0d6a3e49aa3ad115138a32adc349aa323345d2326186abc9395190bd61eb9)
(br 85
(k 8 13 0x21a68a43513b8775ea9c304ee345ea2257a7f18a2e495172a94290f172a9498f92a47f25b0f3b887c3487922f91133f923177a8a4ac501254c51237b99ab981844caab110193a457a43c8cccd2721e3e903489334b49143d0f591269697a53c4d69f1729a9ac9dea3d52d43d2da28f25a4b63aa08a0b14d1ac8772f456e4289bd4398f543b14335eab925a43dea44c915eb466a2f489a4ef5314818557aae4969272457a0e7337ab46469f11a86891486e61f4cd0ee4aa342992a484ef0d21aa9a38f725573095308e20e2a96497260d1d8aaf)
(br 125
(k 8 15 0x2670d3443c90a49d66465a3490c5868589fcb559cb4334e23345eac64a093399594950f3f43440922f93d43c922bd5682d55293152f55c846aa44e92d3d549589c425eb5499eab927e2f5167c89d11a873d4bd87a55a201e4659fc95495892a3248d669fc2c4cd254961e4b992d0f0f0b9a590e66ad5668f10d609331e4b55c96268858d444896a0f246a0666b913546a9a8eb46922d4c508143922d196899b449126d7a24f5124a1233550468d652a534689372358ccdea9f1222669521d0a244854696a43c6491a957a846a557aa7)
(br 90
(k 7 10 0x29687a1c24e6b20243acda20b391c0d729f0cd22b1340887334e23360212248e0303569230e280a1492a02930fabd6884385d40aa40bb4b68a1e930f73347b91c0d728f16622cb3688f929ad11ef0d05d1acf791d250a3457aa7)
(br 100
(k 8 11 0x13ad129cb30ee1228f689672d054a451e2cc869358ba9cfef5048a05726288148566af1217f8fe0c53465a9147843522c519a2e50190acd5e4713543459a1af5538f919b35434629a32d12a2c440566cd3f89548bd51e26a7ca9a6687718e1ab909154b1419ab940642b357c8c4795e13b3526af9087294ee57c358a13b2d12d5492d4ea3da210a7d43498a4aa8bd4308d32d33421a8721a793368e24a79a8abd6608d2750e4a8d3352cb0d24221e6a3dd5b51e1aaf26a86bd54f0f)
(k 9 14 0x13218d22af282489ea9fa1a7c94d3d57a8f21a9287110ea94641dd52afa387a8a957c96a2b30ee2bc87a08bd48b140a9466a28f27d5b8690d21a9f7a82cd532128e9498aa8cd42a4f70d57ae42a4ee254b907143cb45c92af52f51e25a7a97a550ee96a053ed122e0871e53e499a85ea3c9f12d8b8c12061a5eabe6615a53bfc9f15a59abe4244c8b8599528713e499a9a34b13e4355f330b92b452d665cd1d5e4fc848e2a41fa448509b31af4598375e831af52a2cc1a4d61ac9b1f4c6bd90bfc40e5e2e4d17b86897a81cbc3997295336668f1519788b1ee26305ee1cc630c63052a66a6e6617a9b11622cf6274c6a707e3b9473d94352cc6b390951484630c131a6c7748abc6898a15eb931536358c5206b92cc922ccb93464229cb6ae460b444d5ee40cd6c548a7ca88bd80a5e3d62690881cbc9544c89bd58a101a6d249529b13226f50ad5797a2a5eb215395106152a0266a245295e948afa8aa4c1599fe462443095140a3c2457a0e2910eec1868872f43babc89bd5f2c509f9aa1a3e535484544bb0d57941544a8c85eab925a10e7aaa443a751e07d1cceea8c8c2267714dee2e6a335276814fb442765e9eb133341e495a098259d5559642af12a52a1e8e24a5c9e487a8acc4c4d12b52f4388717529898d12a52a345ee29b3b2f4a0bd5f20d1b2cbcf7868ad15a86d1cbd0ad5069621e8ef590a9e1e8d))))))
(br 125
(k 8 12 0x23292d94f5135266a57aa1c598f57c8bd68c9c21e1a1e487688b3344e221cad34498a4ebd10e4d64ef54a9191a3275ca5c44e62608e626698d1c93be42ce4e49d2a51c4c94a0c2c559d2d0e89cd5eaa712a62925548b39a899a1c97868a6c9da21a259c9c549a2529668725c4a98a5488725ca7868a721cb486f5188966c9d6649c8725da285a490d1155493ec5066d264e162693348c93666a5c11349938b187a1e8eb3968892cc24692d10d10ae405492dace4e8f15a6893549c23b46920fa489373124f494652a1674909f48cd497a9a9acfccd80a5c4b8635995218d05255122334d0ca4be334960a9d7aff)
(br 137
(k 9 14 0x19301202ad0fd548469dc55b06421227ea3df2b90fd548915e9f2c50569014095c405025b918671026f16e0a3f52164acc3d5562ccd11dc448b54666a34646bd23213593a7e8d91bd6022948924f231275bd0aab202b516abd296938671fc1acad9adbca3c9e4626b2307f22e6a22e534b247275587e87dafadf351f247c9d92f55385b28ead9bca530428b21167417a8b90def52b652628599364912a8b33603230a922c7ca469b7a848902f95c8f9628810af232426f08d4d8814796d66c91827c98aab57c5c21a7c92143446be4ee10d549de52b90717cb14315279486f1ea568409826586a1c305ea8690277a3acd5e0b3628b368a34689a41fad1435927708d86916628464866f59abc62af4434d10df211213451a434d1649368ef553c3c4a8bd5596a116af6484795f2356844a3c21a893e51e9308f27e92247495590d8787ea94f9435927721e26c3051a77918f964abd722f44da7c5e95e3f4bd2be8296aac3785497a89262f947c3c47a5a22d5ec96287b0ee4d92d123492f4d69f05ea9cde1362f4d7234fad4c90d25e8c90fa8d3bc3da2f7)
(br 83
(k 9 13 0x9196a64cec3dd1a828738787326d6abd060c3e6a2bcbd3062e30446acc4da5c2cc977ebfc9084bbf4569fa697fcec4b8e68784692e6b255febd68c644b956146b5147234650a2d4730a391a6d7a48c97296c9578add2d2325cb512a8c88764abc254a38c8234d6d191af5fe17ab509752d5ec97b89f10eb314656d0ed10c9a788d326b6771024892e102f71eec9a78b3061599835b2563225d5aaf0af599a2bd87c344b9921a2b514a4bc64a7c8c559dc4b992af16a53451cd63211b6728d2191af62e2f53b1466496b230b54284a947232d57b4f7f86897ab510d57b2468a427e8d13f521469922f56b237bc044a9218c9928294b224a51fa53d4613e3f95f5b90c8c1fcafada5c4d69e1fe42ab07f2beb618259cd43fa542543fa3566a3a7b262e51c346e64c4d108da8b25661a2b309923566c9518711313095268a343e83eb049a1824d86b252b4f262246a3cc5a22cea31fa51e32958684accc51cc62e51d4111b3b90d6e1ef5)
(k 9 15 0x10117a81bd49184babe1a6884babccd8091920323325eb1728e2e6975790d6289392abd688d149424493896d14ba549f912919057c83bc34f916230a54d14bae5eb0f2821dd9287844c3d8a20a224bd878872e56b25688d12f5411a2c915a3f4b568c8e02f71013d6462e56a1ea80c8c30602335eac9579674044359291bd52e10d406471720264a32877f9432244896a44c142251a5ac8c2d8de4b89796c342f4489fa5eb444792145d5e3453e8d17ab591c05ee9b0b919a4a984c10b94960b217a8fd12a66a3490c644851a7e8f566b260248c33646bd4b45ea0617ad15ac0408d66c0646f512f1c47aae6a256d6780c64254cd2ceadc86463359212a66c8ca7ab666b261a25446b3490a1a66b2602504adbf42d9e4918b64ba5417a4ad9e47218cabe2e16743a2e21da3190b921c5192a6697224d0f5b4b8544e2568b98c8ef4719a1296099494aa26143d3c648f253cc2324ca3f52e2a4c5095328b63c92f484c319a39294bd2d8bd6d5f0d0795c91721eb62e496d6c54973212b64ab0492830a1d92184795cd455e0964388db3d1c2251a8588da8ae4484b9a8d6d2ef5879270c582a1e871274f881a768d4392e43c87a1c97a38af293271724ac5c1fb4956cde56e1e8762c642f62e1bd0f4384fd6a31457c661f4745c8ca4687a5eb70d0cd19b238b868b245264f1917a5a80ab192da8cb54795f23b3c05feb3))))))))))))
(br 128
(br 126
(br 95
(br 102
(k 9 15 0x47cf30d2826196b03033e5f4b618692962e434bd12e1fd4b177d833cb29f5a89fa0d24a09238b98610d4de2ea53b89baac8187f3de6ea50ab8bc8c40d57414aca4468794f8591e4614a857a54294b2294d3490a53b9662bc576471f4aca62e254b37db048990d979419187b891d04de61a563a4dc5994b170731f07731e8e8ea2e6914a31cb3379fc2cd6a2cdf634a4e9240cc313752c5c12733308348f293379869515652926c711a3f94a45e462d526b394a848697a51c4fc8ca514b298b92f23737236638c7868f746d7aa113781846d2636b32065eccc5e8bb528bb4f8952f536142c72ec26e531b59c5cde4fd17142c72541dcc750c3459af49792a19cd35e93f4ad8e4ad1b2268dcbd172371f59d25f62b255d03a0a530d12f5d9634fe064b86791a6f24e374912986a92c72569792b45d2fa484bcfd495663a0671fc969b18e7ba4c4dc9697a0af56a8907b9036ba4c874a83da84a35e94d48d3e27c9893f0d1eebd3795920626e4ba4e7f1d207235a819c979586b92f319faf5f64745590f291563597617a9b449bc4a97b4729a27e7a9089594c8e2eb90a09f73f508a4d2d574fd4a1131730c3046f30d4635c47d7621cd71730d4a6d8192f23efb09797b0c5287ac8d1a1fd422ec7f0daa4a8c9744c5d6640caf0d65d913493ec8d887214891fe2e7da858ec9)
(br 80
(k 9 15 0x34cc32bc7b94630da7310617b88526f4b5195f13156156af378a306b91b4c558873587549b053261c0c5ca264dd178e9ae474d7819491731d26ad77b849c752e3d5314751735c29735899ae8ebdc265ea8e9af0326a6b8fb49a5d8213261cc43ed3661c748ca3ef569a7c3dd3f1ea5cc8c9ba3e8d9ee2667e7b5183d62eab206a5578c32367ba3f312363dc8da610ed317248a8c6b94a7a9726113f8d931476564acc246c8ecad4e8b9f6730a31ae934cc0d82184525174ae3a7aa9c6bbec8fab63dc9d98a3ac34ba543dcc335c8aa461498d9cd0344c756a30c8aa44619eb191ea61a643dd17488ee3dae5462643d9231d0c248ae498b0c4cbd5a626e8fa369f8993ec9b30da7310d244869488914987da6e471d06134e6a8c932f54baf43d62e1aea51af1d5a8d73d43f83794a7f6bad6061871d3d52e22e9bc7448c998bbd44cb5d462d4c316a61c7c4c93f5ab5c9a94a8691b44e471757acc94937a491525cb6a14b5a9e614c9f629c12e92b52b695a6f1714b46e92819974f3ec9aa7e9788595abe3a5b448535a5a2a9332c691f64ccc4598994762aaf26a524a4a7f6d428fb8a87dcfd314d49fa2f49a5a962644cb545c4c8871bc4dcde7f59c6c49c2c9b86121532214871ce2eab2369fa6a51d3f98bedae465131219ba9c6486b4de322cc9794c5deac7)
(br 58
(k 9 14 0xd730e07594a9e43b881a8c91abd2b2912e25d8e7d8bd5a85a9a64ba069b3d4ba1a62f52e81a6cf513d5a865936f58b8b525abe46b111f24dae45dea2d58e2bc4bbd4fb15eb55982462ef5129123595ab5e0635caf1ae1bd5e465eb1712b8ca9c6bbed2ac10c13494514790a46f51825ad2435e367ba063d446e6e97b5d8e1eab14bd64f235c6b983031ae978cb4417ab511b3dd3f5e966819469b8e8f728cc714663a162628c68b048f8aca5d7a56606b56ba241ddae619ea454ab1ed5e25c8a8b34bc7c4bbd49fa3e4565eaf27e1874b97a6f030978f9ea57d1c9640c59a069b0b345d466993f81bd47b88563a06d70b38aabcde40c81a6c48517519a64b8519671b26e2faac9f9a69b81bd45593623d8e4a92186881aba4bcfd1747d66af918d126c8192ef518e59abc5195e25e9bc2d8e2cd2e42e06d749a641aeb36086188b9b5af031177a840e6e9796d3d67e996bacd4622e42ccb4acef03117468d7435234cacd5e13a4cabc9b89997a52d73d58ec9)
(br 47
(k 9 18 0x1ae992e642bd0d75193e5998ef51726b8c76586ba64b95e842e7e12b378da8cd331deb5d05ebee5e474b92bcf591857bde562449fa56951ee6ba7c499ead18d8912942c4b94aabc44af4cb0d66bbd62e731ae0d7689671b21a6bbdd6a13f3735c5e9eb170b39b93751dae8bc6c3b8346168d95e6e3d62e2368bbedaf3f2361371346e8291bdd462f49199252c5c8bb143db5c45e470d22eb35788e9ea2f573372562e63af723a48d7317698f514689246b115e2167dcd5ae99146c913245d924c4d74351246d3f7da958e851ee519a63dd266582662eaf5988da567da94d732c0832cb253a2567b4cabd8e24445c7dcfd467b98e57a6434e626ba2435d5e69ae57b15048af46897a65a7e3a31c99a37177aa1a30c3c9331d22e85a468dbd5662f44ad2a5e98ea7256858b38da645cb0e624cd0b13e59c6dae11d5e852927498dcbc9888aa4daf3f7da5c8d9312be4655d21043a6692b3113ab95f0d2ae8e9575cb465ebb09705cd3d7695d5c1dc52a5c875dd9e5e12f4d6aa11a4cd55eb730c12be67670fe8598a4d4d74f8b90d22e4c96a6b0c1264d662bd66e4dc9bc6daf03)
(br 36
(br 100
(k 6 10 0x4cabc2bcd730d2e6088b9864cabcdb031324eb446b88bbd57622e61a345da655eb313a57857a649d6b9eac7)
(k 9 14 0x2634f0b398c7caaa825a8bd47df73f18e206d331d321af035acdc7d96a2d56261857acc57b1c67a2a5a986a0c0d332f17a30cbb869374bd8e0916bad497b0e061733f09d68acc98a52cf1a66391747d768908ea62732ee3e34443c5dea13f1d13ed781b06d65d0975788f9eac118647d727ab4c608c34babd2a12eb51867ab4c4babd7a16a731fc5abdc7aa5da212958bd44b89955b5c4cabd8f470c1998f54767e27cb331e6216a7bb445a9a657af43d53a4cb1e8e2f44f967212629ba3f0d0d72bd32c7166639ae9bc0eb2112a71729f10e40dae61a742ed7243897a06c76ba642eda25e8d32ed3e910993d8bb60966afb3860a742ed728d0a4ad4d317299a62bb8f9316597a8915e689151dccb40d3e455415ea444dc999039bc5c5da072f6087a95f2f5999e515032f62a98a66fa6f1f64c8b35791908cc7e0668d142ed2a4fcc572344b34c5210c797c640e75590a331f7a8fb0f790a329914d90a32d16b85ea06639127ba6425d122e53e63ad49b9ae6389f9ccd74bb463a17a4f8ee4dc744851d47da2f518e59abc2658e2655ed70bb2d53e2bd7a25c97aeda2b9a8889a664754195bdc3ec5d92eb91a281c766627cb398c7c2e5a6638f5244d72e4c221c85b5d2e216d781cdc3f8f535d2e4850d5d8b35794955cf52bc4cb5d8e3d51d2e6072fbea4c4f9a25e9670ef1f8187b2ac3baee262ae7baec4f9a234c975e88fa5e071d23e65cc536254d11370313eb509fc7ce64da629714e254bd4db4c23f334f5a28b93d81aed721564dc0c1ed2a689669734c6893d5062ebb7a88d12e4aac491046af54eb90f64fc4ac65298f881a6cbb868bb59a655f23))
(br 168
(br 14
(k 8 14 0x38a94d11a2489a4184694e86918e599c54ac90a72ecda1dc146613287da9e32bd1364b89713f8f9ae7b51b450a22e7713e6513eb548ae42cd2628c915e84d53e59c7c28f31618c76baf4c22e4871594c57ac310d42d264cd0b46d7a42c8ca631b8fb5c328ee59abd2e1a463a4caf5d86529486ae415d462cc3394f1f3dd175d89f69a6c59abc8e91746caac7eba25f1947457921519ef1f45eeed74292f4dd0d23a62a1a6bcfc619374fdae8eacc47e6a97b3c216d747506474eec10b39ac2ed2f1f8ec8e069909b4c8bd7d8bd1354f97a68c7c47d176897afb4357222e59aecc72d4464b58f84bc5df6b92825aa44638b56897a7311f5392e47ca0accfb8b9ee9b8e83ed469f11f5aa2eb32368e84bcd51d8fb4426c31a5d6abd0fb1de92498b55eb1c45e6a42ca6ab2a0c6e6e99c0dae89)
(k 9 16 0x439aec110e3066e6f1224483591af535d9226cd71ad73171925cb0c2469b8f8b948cd66b94f35e1a990d76091235c6ba8caf4c8a730c215a65195e5dd3c2be9f175c84e946224c1558c535c44922a79466b52c5c53d725793f6ba644bd1f5299ec3819dc4cdea6b8d73c9594885da948726c8b9f6d74489b30c8fa06d74c8f712f1f3d44ca2f0312140e5e8f91f3d62ea32469fa6a49ad497890ccc59e66abcd63e28a8726b4f8baed729f08ba6c5296ad74491721c9b30c4b94681b5c8ba7e2ee5eaf4c8c314a44b5cf564acc464695293a2959229440e2e7db5d1253c872bc107179a8699ba5e98b5d32c708b9ee34e629b23e59abc19e719aa62c30932367b9f96667a62d74c83de3a9b09ac756ad7449172443686b4887745d0aa31354cd2b53abd72bd0ca28cbb628974fc5d92f174d87dc5d1f22f1907340d822471f40d460d72f0778f8c18bcd5774f2065a9034bc44c5d462ce8ba25761a4934b93f45d371d5c81b52e67a8d8611a6908551976b91668da3ec97a85193a4bcdd2f24231e334711d448972153247ca35ccd42149d3c8993293f4be3a40e3293097224b31b5464eb25aed1))
(k 9 13 0xc1192176539b57231c7160a5c5a871578a72d58287060b5e3230cd76487ab04d117681996c943a743d4af8c8a73488cb5da21452ce2eaf35d9214ea310d579ae975ca141ea57c65821eed1348af3047daec21d7634cbd5198572951ee23a715a83dabe461465dd3c5ecc434d0ef51a6518d33dd2ec322ed730898ae4f521c6994623e7b1dd2ec30bd5a8bd4e9eed711f214f65dabe42246f52bc83103529035c91740dae579dc818d32edea57a1d82990bb0fb2ab1c9d2d54a534819a359069a563268d14699770d0d12f4ce9f945609a6fb17a99cc57218e7ba144b92f63af499851cccd64ce17036ba2420c774c830a547712a6597b315c85d9dc5193e4c9ac89a48af0c2b91a28927e40e96990615c8cb4488186b3de96774cdf4ca564aca92bd0a72ec6ba4a7d6a0d6a32eca72072923a8b8f591a642f5ee45d036ba268291)))))))
(br 107
(br 100
(k 9 16 0x4cc509fd2f4fcaea2a45546455ee2bf330feb566abc23f155195e112a31124d851a2556850a7c54c15181fd46c12ad9aa132c9f99a0fea329d82f50caa0a2a13f55c9d15518c11fd9aaf45c5c4ec26d2f1f518cd4544da5d5e25c8b94b97a3ea312e66abcee14ec11467712f51a4ccb12e28c2e67a4d9e62a25cb9304a566abd170d19a22c45a5c9b5a87f26a8ca6f1f51845a8c4d899c852941b355f0309709d2267e2263eab12f4fe7681855a6f3f14d4fd3b36a5e3eb9518a323e3d90323e7b4d9573f01eeb33f8f89fa8d2181a5d6ad11427aa5e22c93126a10fe3d51ec35292f12f484ba4bd46a10c197bd54e2949740d6a49c225433f55820c77909e497bdc53a8c52b355ec726e30445682cd9390348468c6c4299a335424de064d5eb1719a519a3273f89928c9708b66a4c5a915938d18d96d3d62e7f9f849dea5a90b24d9a8b1423452621468a4c66a84a5a3285a36f537b1c2966b6894ea321a52535436821eb1b68a5e5e277214fd491fd0313f49d3b90a5e9724e1424cc86064bd214bb044d8892ac9b27e975ab349089f9846d9aa3229e6ea38f88d49c26e429e92e4ed2f4f6be4be827913f41a8c8b89b22eaf8ff3d5a91346d171363fad50da0b355eb3)
(br 125
(k 8 12 0xb92d46696a608cd112a314e1753e4f52ac15088b65c5c2658a225726689da2ccb5a8a312e295473b09f9991505f51ca67e9360c34224974fc9fa4d7211d466764751949a8d8233c975ab444d52e2ea262668da4f494348c9744fc4c46e6249c978ea558209fa6d128b11d46d0d4fd129766af455852a256a0899faaca53b91b49c8b89f938a519aab28e7f7314a28d834f10228e6a44ca333692892721e4a393c654253d19052d24814d56a896584ea3c5093244cfc4c9821bc9f44a54116a144b357ac7)
(br 140
(k 9 14 0x33caf12e2eb046095f1319e4592e608679e55e5ac5ab3d46b32265064e06b529834b2964292f1b97b1c5998e081978a38facc5192ecf5a8a31cd2723e52cde1e5269760863cbd3306f27d662f58267c9eced10af33d162bd8e47e9a0974fb0413eb913ec14bb44598bd264a52055e22b592ca99a953e2648108bb2a959eb59d8a10978d959a5b04106173594ba2c5252e25eb29f60ccc6394631d062669b52c8fc6d2ec318e2cc9d304bd09351ae52ed11162654a09f2f52e2145ea5d671b4ec9b14e5e95e8bacad65f210bd638a331caf598cb1ea8fa8c7a94b658ab52ca750b1caf529271ea5ed2d83171474ec4bd65822b26f27ccf5a82cc99a7d063452ec1052a2c97378a5478c14f99e51d590a54fcee42b5358b311f5994f47c45b3d4a474b927aa514b594fb0422caca6cde4785ca0460d644ecd6a54f81bd16a52769f67ad433d0245c8acce42af3c84589b8f99e22ea54fb044f88a9be9e5663e4a53b67ad50e1728f24e20e9e2e4a6ab2c19ba7c4868eaf26646e6f1f05b25c83a3841a6460b444b8b6b59db3d4703)
(br 90
(k 9 14 0x1131571b081a64d18e8998da5c45c9acbd364c8899641be067968acc0ba359ee912c90d1369f2cc813cc54639a234425dee25d9abd2591723a89cfc468f643957159a84787f599465b09db362a3de3a2f5038da5d023351d22631e2e45cc725eb38dd6c13645bdc4bb357a293275988dcbd276394f81c54de8917a31c9fc0cbd14622cde4fcfe2f59e4e499206b94fdccca17a26acf81c749990d97c546094b171968189ca8479116b98a8c740cbd60903679be9e1971722a9f99f0329e294c13f85cc551e9f8b932c8dc0d9e8b10252a8230450972a58b8992e66a9f09f1fccf938939bc7f8bace7a12e51c0c65a1a23acf81a2c5192e49d2f3793f45cfe46d0367acc948819788122735308810d73507f668d74993b1c33c639672f35897c5424f598aa273527f1d7b88f2cc2591d678b337a5d9abd448891464facc8db3c9706b9c8f744af44851d4b88eb3d470368d2c09aae4b66526d3e1464b95766a25661495192f65173351361ed464bd6455936205464d47ba045193317d3b5cd652e5b688a3044d252167a2c67a7c29ccf5c93646ccf1fc5264e526366f44acc4d54944b1c3d92209b5999e7914689ac8970f6a35cb450a19a29c9b90a2c3dd1b3d9163dd369f01be92cd448cd4dacc328cd20c334de8b44b1d422725d0b325d324d50d2451d449ac26d3256489a3f35448898ebdc4e5422cc9b23a9744b357a26ca5c5c2ccfe1826526d3f2147c599830b112112cda08d10f24ca6e4226cb32b29f9ec6e0737)
(k 8 11 0x24d162066551ae41fc9b11b26d128b25d9abd1175049b2921fc6f8ba259ab30fa4c91753853c5c4d94f21458f722c9b5e85d26c1be2e8959853bdc8b9fc9722e4f535898cd8ea428b0f79aa653ec109898b3945860c5c51c6e9e2d68985eb362e8b2931b1170b448bd2424a946a77ab1c27cd11a2c551850af424d168bae59a224bd1bc68917449329f6384564ec722e8f0c78ba3626f1b7b88dcc51593a7c3458a2249326a0bf31336e6a1638899ee895ecfc4cabe82ab)))))
(br 103
(k 9 16 0x26e8f8f74dd36b932c3d5825799623eaf5ea1a63a9c1629b8e8bb09b8fb05ea29c9b136bb5cb442cca3a6e7ba6d7211622d0d40d7632c8b57ae69e09b578f74fae457acd322f44aabd4e0c12f5460eef75dc4c4e57a5dbd425d3649cf75dae5a28d14629d5e29d822ed6611362d3d8e13e4597657ae4b315e4192ea723e23e97296f597a4ec3908419974f12e59996c3818b949d030c3a5a0693a8c97a4ebb206c712f49c51c7d862371f126819038fb05729768c6423d161ef132bc4ee331f4f88cc7e060af2c84dd266b5c8b92be1a8b1168da7cbd2262c55ec75389ba94c32bc528939c55f19093a6e932bd039e819e76932bc93c0e32b915729e4e19ca79d92740d72438a4c9d3f0a5a4c6e264348da6f4914993a6ea366a25662f41728cc864e8b08993acc93893a2d2f036588f32c45a9c29d37acc7485a76a58cb8c82fa76a3276a4a728ca7cfa29d23130791ae4e7b843aee3e0e71b22d4e29d1f1167bb2d2eb968ad486935436460995e962c507ba148b4dae66e15e5189958b14578b115e33a55326196ab98f82c6428e84588525cef0d5c8c77acdc2e61a46d0b16b3b90c7d4ed31a24545cad4cd11519b1f5ca5e7e24cd109753af421d6625da2b50975e86759b363623621d67492f446d0e2ccd13392f1f5d85c8b99bc3404dcc67e975caf5a61823ca945988553c4ccd2f58efb)
(br 99
(br 125
(k 8 12 0xb34c91227da22cd0f132942946f1fd12cd14a668c12969e33462a967e770b1079a5c749a9394d6ca1e43f94e95a4c9d4a53c2cd2a28e9e4f89d47c9d8649c52cfc27d3fb99274fe928924f190c13e98622d4b4f8983261b41257392a2a0a6216649d175f0af3f11749ebe7f9cdcc4dd274ad4f528b344855c9cff4966a8412e47c9d4206945a259abd1398999a22c9d13a8713a459425889f3ca942949ca85163cb364ecb)
(br 101
(k 7 9 0x4742c632f514a296a55a956272a52be471312b53c4a51e895a8892534f91b34448a5cad6a69bdc27caf13e8907f4eb45562bc66912a7c8c22ca75794b19508438a11e489669fc4654a66a3c558cd232b191abd6b27)
(k 9 16 0x504475174f30caf23252e2e475190bd448a360c5e6e8311d26f17a588b30c499871d12735c5e564de168f15622d7a465354e54a484c929b1960c4c5588b2ad4a116a134d5e2323062ef50933c92a48d19589eeaf41822d5e7a8a7a2d4aa1478af15ec10be465824caac273235792b26f4f529ea3048ba9632a189b141765a956893042c59224d6a24d567d89986089304fa62cdcc97ab4424d6a64855c8c8cc5455a243fb05422928caac49d1222526b508b89926c919249e3221a9aa426124e979b89bc749aaca9ca932725f1309ac4e6e91d3d1649c7f55a854a2543265e970c18caf425f13b9a9e24235b24d39592b14a6092f2718230497958978dcbe32a16185891344cdc4e5299ba8444982d311e25d62061cbe56970c2a5509371632b14b41cbd8319097589295253552889cd582c97a895858cad071912b8aa4ec92363251d95c8cd357a9c648ab3250a4bc2256a649d526149292b2ce65f2b29237c65421419faac4fd2f49ad41173f4bd26c914d5052f95a32a14389922640c9393ad4aba922923593b24958a4cbe3214f379889ca7f2b139a4c66264d5395264ea152811f678192b50c9c0d6770773584a9bd4f1950cbd860a4c0d4a49ad4436824be5649c91a6f1707f1be921be1b4144a844dd274bcee4a44dd2f86d0424f4950c5d124bc8f95b259a08f8b8959168145c37a9c4a942c397c649aa5623e4e22f299f845d1335187190ba8c86f89d065ec97a88999b2b066cad432305724c8da9e5e24c53a864f192463365644cf5246cd9f8f51dc3bb365e24c4ad9b5f2372393b255eb3)))
(br 123
(k 8 12 0x44c4c47d56133134689b14346a9e420af46c4c6691b1f8b91f23e1829f89a35a32317a47d0d48572226892e5a2b50af47e2e8698a45c869dc25d238ba1aaf5391f44da2c916a0978b90d3ba9c25e3ed164b0c2257a22e9711249d1715115a78fe0a52262e812f4d147d2d6a057973454b88f1454ba2aaf45c5c295155783bced2f0d0c34e92ed164b2c4de3a86a2e11d55a3c182998ea7e564dc8b92e53cdf2b0a7cad1d5e89dcae1a8f5c90d18242943170c18e817c6f86d3d732b5384750d47caca7c5d962f51713e27cbd45e469b3342ed4ec32424ee1a1bc47a64c35e9238bae63ed3)
(br 87
(k 9 13 0x11525c7718621c9765c0c25ca79a879336beb30ee06d4c9de7e29e2a2e4539729514eb1186cd4bb4c2e4ce1ec4aaecee1397aa5e662ec5dae4b34c859b2d6a2c49553c8c30d662c44e586959589728e25e67590a2a56562557767818b332ca3bd45a8d353cee43190c53b8c34784ad2a9748d4e4ac6196a09550a9cbb378c34bc645059a12e7921ccd618971fd6ac90953351a33593235985256621cb18194790c648189759b248987f2c5332d4a7908cd142b127aa79f453caeb581c8d97271963356632d5614ebb32c44d4210eb95d8cb2ed02b314e5db0453849d3d50ac5962cca75da963212ea70974d94ebb19a256cd5aacc2767a25caba4eb34850e2ec59c9e2645562cb6494305ca5e868fbd54f11e4dac44d9165588b64c4c325360635ca349eb2566cd1923d49ec9c15e7293c4cf24f44e541abc4cab89f2066650606f50c93e91e50a5220683275881bd1ab90570fa9f2054255ac59acb918c513f48c835cc7c474cd8f8cda7a6c22aa314595ac5024aa9c58881284b166b2da717)
(k 9 14 0x17259ad412ba5acd6a167277dcd41ae3247ca17da9428493a5c9e93d5cc0e46cb04d8b968acd6a2cc4d9ac598874ba046596655e9a5a8cb4ba963226ab911965c9c4d53d5c9328cbd46085ec656a1eab955c4e462944894a609dc4d54948af48989d22e4ecb2731f7daec9a8c532e3a246b12259ad30a12f5f625c7f648305425ebed4644c294974e88f45c9d9648c91ad4971135a95624489295f612f60bec1ad4ac93bd247d923898ab25d86bd24e2468d2d4c989b2c24e999be3224f672ac8d9196753d1364bd5762af4f05dd3d8213ec150b0c6090a53c973054265c75a61672724e255f63f8b32f44cd1b8ca552e12f1917afb51b0c869a24ed461952a5585ccbd134689cc4cb95a852512b3292bd25f177d8c32cc1bd8225e9a91b44609331eb235186f25e5f170f549c4094b3b4b92737c863222a4ba475130d132470d11a4e8f544e46d117289891cd5eab364aec30e1a17317256a7c3562102b930cf5908f531424d36465eac10a3a852e2571928582c34ab4e3ea7)))))))
(br 123
(br 105
(br 102
(k 8 15 0x11516b1d509129f03b8d31d4a66e1928f27ccf9589f1253267e778fc349589727c778fc5c13e5a986811bc5ac8c4d99e4dd3e47da4f228440ad45093e8691f694491f16a8f33e5264c0c0a12d6569367867cad0717a5061a378999ae2f1f4b847e1a24e06ad2842572706b488db4f5e90728e919b606ab47829f2b86a068ba1c6f12b86836c9445ccd7a81a3c11e50cacabc3516cf1025a89fc3499c5cdf1f4dae42f4de23e810debd8b837c0c40c5d3a12b4089330cef0d45c49903035688f8c1869e4f92664c51f4364a26e2e61a253e2530d0999e53e2e4895ec948f93386a06c304fcae8127d37175089310347926811723e44ae1a8fa257a9b07b44895a4d02a110219ea13c9f29f5aafc23e4e8f824d6abf0b58aa3e56263330b92d51e5fcae1a136bf22a8f49d1f81840afc40a5e2e17f2b4545fc5df2cb)
(br 92
(k 9 12 0x23ebd40c99a8a51c5c6794e14e8911f7fa5e6647d470d09fc7d7a81843cf46597b4d8b8478a7379fe8922e14f3b8f9fe978691f3e423ccf8e94141e3f030bf81840afd9627ea6a063f17a2a444751f4d91f8b89721c6f266930a795a2e4e63e7786824d3b94c35f20995fc7606c105dcfccf22e1a197252569dc35f220ecf13623a8149afc48d458fa1a41c47ebb2333e3a8f81ad43fd962571f409170b59dc7d2b8692748c20a85a28439f50d5a96932cdb2b7c845cac4591f40d1423d1613b49afc9185b95a3e8f40ad4246265029b5f90e4ad1f4b895c8c4da051e6d8184d91f4b895a77515049da5769479b44797ea35ec546584dc34a12768ba5e7e25ccb7f8a293b82899d7e9a978f89b08b509325a83bced2e265254dcac988a3a2d43076789520c3e676931264d94e730a14697a4fd2b4ed0315136266560c6a79d91765a5c8f91f9f91f9daec9b820506b59dc0d7f21)
(k 9 16 0x40cbd4790367883aec2ee3e95a7d8a3e52117650c5c95c7d4e47c8f65847cbf32d32197272ec4085b20c6b5f99703b4ad4435170de8f93f2b13ebb5389f0d6c72964bcad1722ebb16b035fb0431e0e2ee3e31c6786b8390753d1e8fc0d5a40c9d94f81a3c95a2e81c7d7e20e995a4b56584aa926f0289dc8b56cd48192b40e0e8162d14958b58399e24e9f2ed4e6591722e972770322ebb5fc863a9119621486a2f3911740c558a3e44acac40c5c9f5f81128d4fc7c90c8d175d91713253a2e951324354e48e2e9f60845e42b110390a443ea064889f50ad45a942c12424e9423148f117b4aed222f58269122286425a87725583290cf5d96a2049519e9f5f9071ed15304cf629e4838bd1b56a2067f27cbf9085aaf48b27c519b62a1fc4aafc9f6088aa432317a8acad9e998ea6c0c14ca7e3e5d90d2f5174d91509b90cdc359212d5154d9771f56847543214351722e8908aad69b13652d3ebb8bd245e98e2ee2e908c745c4b977213488f890a3677151768ac5d36995f890a2a8fc34264a122e2abd31c8a843c56971765bfc5083fc5d374d8cf8385da448bb04a15382852f211215eccd17137035f846c0c3b93eab0a7b1aec2f57e15b213b8bb4fd6e3ec3)))
(br 130
(br 98
(k 6 11 0x12b246bd2570d27e958af0bd29daf237ca7423e6b97e91146245773f15f2b5e893a3ed7172bb1ae18c9f8fa8c27e3e22e9e53e56af7c92f4c457cad8f1512a4c5398686bce5f247499a72af639a2c1)
(br 147
(k 8 13 0x8d41c3360e3363ef90912d5f2ad27647c45abc4caf49fa189f2f448c7caf7ca9c4854e242bd83941304a1c8456d163ed11f25e96a2f42d4f948517075c890af5a2cf0775696b17743538bd284334ef1f0fe15ec91bcc62ed3ea77c943242c11831f68b0c4595608b27d725e8a76096a92cee4214ec118266ae4538930b74b4f8a1244cd45af42d86694cf619a5345abc2f4cd3793eab7c85ea7ac1146b568b5c3250757850e2aaf2d92b50d2e33425cd24c973215e84bad5a2cb)
(br 77
(k 9 17 0x22ab50a1aea2ac133433516cf32c9186bc6d232d248ea31d5a9232a31d6693b24605bafad6769f2468b8a8c1335154e65624acf0a12256a24aa147d9abf246459329289923a8aa256ad79faf42f4c32d5ae034932ff5e98c65a2c5da7d1a264c132cc326229cc38faecee1232530d9e304ada4aa109f60cc43193f1f5c8634fc8b0b56b9e42f50a27ebf32e2a1f53113f1f5da66a20cf45b2c22e2a4bb0c5789f6096a19e8b2b2634fd7ad727e48d164faee87210cf579762ed222fc67abc57d16539869727e25e86bb9086bcfcbb0c64aed21735f45a5d6a0bd47d2ec327e4fafc46d1fa8b5ca193f8faed8225e95da4658b1305ae619dc525398db3c8f996122811229f5f99eb966c345792330d3a35d822445fa7448d1f6bb04e60c6b533ccb24260b5c50e420ef5f8da3ec34b85ab2c48d822f642d7428a2cac95a3e67996b930c5e93f8fa46d78a84b8df2f46c4f92198c8c13e9929e4227d6a61a631f5d8910922f71f48ae53315a7d1ae65a2c8da3ec30cb4491f2fccb5cad59af92422144bb2c4852342b5d6a2147fc351f1fecf30c7caba8da52245594ee42d76091b48c9f8bf1ff5b9da872104bc8676a28b91129f7fc7d76d1)
(k 9 13 0x95abc92839a7e3e90b0c4a5826696a0f645af62a27c4fcec8b90b5c668cd8f85aaf62a30c264ad45abe42cb04fc7d860a166c1d8e23ec3688a7abc5ebfc5e96b8fb0d4e2f4c713b86abc1de3ec318e2261a47df2cd5f867c3447d32f91154c942c70f98f915459153e53363ad42257a869f2cd65850afc50932af13218c777c84cc34f94f8a1639a2c1089608bf578992253e304a4b3542bd13d3453e6690d1239e93f5faf53223f0d22a8b0a33d9173f448d164ad5ae3446894ec30f9484d11865a9a25b4f916d70cd4851545b2e867f20e0d6a722c19a778fbfd861215c945689dc48573071155149dc863ea75d84895e669ec668b9334c630ccd4f9ac3363e578ff6885cced3190aed7e27eb53351f1a24e453be4d13dc8c22df3156b87ca66b53351f081579ff216582d516b91453fd0d48516af0d12d891af4f645b5c3b9163450d7fb0c5e840c855e2f59a22a8b11525d72669ff2b5ab2c4860e3363e484cd2be46bba189911f618c110260c7dae112b517ec17fc346199a0d6bf132cb7f8609a460a469916a27d9a896baf429cc12d5fe2d5aed10635f99632d9a19a60c7c539a3236bbe6a28d))))
(br 100
(br 98
(k 7 10 0x44c30da230e071f14a32e62a5a831705fa568d578bf518c34e8a517ea30c35063e9d2464bd278ba56af15e2358703368c32fc4ad4e8b90361abc4e91753aed0213ad714e47996bb21a0a59aa3497c369e1b656057308f2cb56abd1715)
(br 154
(k 8 13 0x52cd131c5d94b5ab2c5a94b63890a9d767d23e18290a2aa744d8e31cbb1173698f152268f89da9e4231e2a9d21a21a7731d4e99a2ec15f88bd7c8a8bf17f21afa743191a93abeb565a944548ac4c4e98290aed4e3051523f2122a90c4c8f8f94e8819f2594695b455f87cad43688d5447945c542268b56e4211346c85f35f10322d458ad0596af17e14e5f2bcbf658cb898add0425eb6d140e3e41c7cb2d6a2acbb1573722e86d2d82176d116a1fc974eb2cbf17665a9c28cee50a07379088b52c8b98ea70c6112b52b4af45b2c8ba06bf8ab0c15e6d15d40c7b29cfe9d9086340c5593d57a2c4354a4eb1e2a28c2bca74dd237c98c519867717e5792351c0c1de96c76084fd46d122c57b1c358a34199645c0d6ad7)
(k 9 13 0x17663a9c3467a29c52b2e1ab522e639aecd0568daaf2d5966b88b21aa7116ad63c54579157f87b22d9a29d864848187b63917156b91518657c859645d5d0bf8bb342947d186ada6c84346428bcf423ebf32c31b5df2142cd0daad8184bd5ecb242d7458cd262ad63c56a27f22a242770a12be971722e90a2a8b6182428b8aabcad90db49f24ac6322e2ab56586f0eeaf23c5c94a57b2c2e56ad11178a96a90a9d760bf12e52b2e2f3d0ff2bd7e61898afca75dc843357e579ae29ccb19a57afcd711f5f9af033688ba3ca717266afcc335d020b930e5e7f9212855ecb35d1715a884ee064561aaf21a688a78ba0635d16c3081c5461c84c1206cd3587ca42af334f6bf0a72be2e45d0d5a8ff29a22e7ac314e4ed2eb510322e9a4f5f2af90b2c6884f55f21659312768fa63215f8b51f315077a292fa693b2be7b2153aeebe8d0f989a3e3e54e6888f95ea7619690afc5d3b3165877182a72421dc27642af538a768aec485f268b5c2953109d2d52e818b85aa95a2cb9e85da9c5385acf4ad485966ba2c478af30d4e0ca2e429abe7a8b6bbe62b27)))
(br 145
(br 95
(k 9 15 0x31cbd18e476067ca947ca0647e3aaf1f263844ad57ad70f93d8bd3e556cd0d133440cd6b5b48d73364a988bb0b998d364245d031324f5732122f490a135e7af98a93d1f2528bb5cc545d9833106b5d88faed3e5e88faeda2ff0519ae067c9a2d7103408892e53e2e57a45cb57cb36a28d05ead4f61cc7f5597648450c562648451a4a539034c96b1d44c929031829f999216889f40d6b3b52850ad45191a50b04345826b060d250a29231a34d2bb7f88ba441953246c843dad4c1031a662a1f27b5aa3c3e56a1e4993e62a12a8d60c7c4683fc7556a1578b51325a9a2a31a2206993454627caba97035a9ac68a2a284d1608d131c44af56a7b22aab6bcd450846c7e2a4e8a147d9a10a6bc84cd4a89d25c57a3ebb15e50d745788d275431515ecd7c8c12d4cd04ca35826693d5aa145a99aa14f91f16aa8a42856886b943211124bad428e3e45c9ebe53b1527e4fd1d99a4a3e4895a8892e4f98bb357a284c1454d111e50ad44e982244a3484c14c8bd16f35aba8f2851f5ac7428246c7c57e7aa13791f2856acd13a4cd9a235824f48eb05321bc5712c4b98d6a4f5a2d781a6c068a36a256531aecd41aec74c90399c75822848d14e8ba44819e44ed5e24b3b529256bbe45194a146bd48a662ac5)
(k 9 15 0x41d1f20eb91fed123e24521a1a9ca08455731f8b87cc7c60af54e3fda29b14e22ab93058aab13e31415f1390ae4ee2e51e2448aa2e81a42b92723fd138a91760b153623eb906b26e72ff12a9089b1ad8313688910d18fa748b889a1489abdf23fd135ec5429b5f898afa1c854e8d1a2344b935840d1ab91727fb451e3445ca34bd53837af43ea7c81a3c4f97b431a25e8c62bab94fc7d36b50c16285ea06136c12ec4da2e428d5c8a319a8b18266a6d42257151365788b26d42cd92820d5e66a7c4f8459070781ae56a44c1de26bb0899368d5dc8444c834f913519134db0452a4e7f89f89ad5a2cf0fe53847abcd123a5e87b57a9d6a07fc55174306327c89ab5160ff1355cd54214b132bc25656c56267f9158ea858ac71035789f31c9089f7c98eaf0651733d4fad44fb44b640c608afa97035aa7cd6304c513568ad42549f2848d6098a1ac35a7d6a09f60a3446ad5a33b0b51ae062d433c9f60a34c568c6d462f4c70af27e7ac10c75789f2bd7b4104cabd7a63c9427d8225d7a63a9c26ac146b449aa0629c9ea7c992257a1949ac1c8aa6a8963851cd5a2b53d8f92c440cf95793ac50994f9157c86f266062948d68b04a094e3052168891274999a2c11127cb351a09f9eccc40cde9d13f44a6692b3542bd08dc7515a4a7e47c856883cc54cd4f91d4d52518246a7a9f037cf56944af492b4606b54d8f919a28c9d62a7c5892211a9f24b3f4e8f91f28d053469373f66847a256abd0ee2751562b1d56d7))
(br 155
(k 9 15 0xb907cc8536bd07b23a9b5eb349e9f28197a0f73d4f88eaf48ea7d36c10a323a13e5ea6eae26e4251a6582494435722bb1d5ea2d9acf1f25e8c5868772b467a6e4247c45c85034e9274750d2973513e81a6d8266b0c35913458cd9290da8860c4d254758a11d44cd695b0445c866ac708697ac1334ee47c629fe0624e4d9bcc51034e983354f8c518a4857a9d0474da4bcfcf95eb35ae30c569431335c8199a22735539fc3062640d4a6bb158eab0f94f86b26e0609b7cc7c4dc0d7233449ccd49a0444cc3335429f1264f9161f21ae4286a4d1ab90fa9e852a0e1a0ae9f66a9ec4c89c35265eb459e1256692989d0c8e8cf15a5e98627356384da4ed140c93c4c4da4f210d18f97a2d2a581c945a5362771b2f4ac93e9fc7ea30d27e4ec9faf64f1d05097b1d4c91fa88509034da6643356bad42d4cd928c1335458f8cd18666a7d038d85c86b1ed4b3b3fe4216b0d0d12d4c6474b54fc848ea1a4ce429fa5c2f63a9287cc7d3ecd10d8d8a590c0d3640c81b5c6698f3147c568d79ec8429b034891f2f56a112a0c0cbd66c94294d73fc3db45821f33b5a881cec5ab0c31d6ad7334fe13e68b04b51127c972cd4dc36a24748e868cee3e9d27e7c93f186f98fa3a47e8a061ad8c37cc7ea2b51fe576265763a27cb5aba689dd038fb041ec831866ba8eb630cd7245562d47ca8e762d4d10d713151cecf63595618c9f4da650a1a25e86baf5335b0633e54e3e56a14a7768ced2e1f33b81c866a31d0318e68a067ca740d726ebb1f9a8ff4d531868858eb058abf)
(br 160
(br 90
(k 9 15 0xbb65c5c6697e6baf410f175db4492885334fe9ab1c35d1b11f9ac757a0c6d713e31ae61a28acb2e62e1968fae5a22fc40da2d7091659727fa8b1722e35e0695c7481895afc81b5d121b481a35730db4a5c89846c7d724345c92f1f4d98e474b93348e84bc75422e63e1fcaca6b0386a6d7e2060f6818fc3426a7b5f8a317e519ec8b2ad1225d371d6bcfc4fd031a25cc9d5192a6a1365ca4f030bb5ca4ed14d68a2069b0cb818d75ec9d358ec1c136a18e82fd866ba273517b2748897a6a93a2c50e06d722e8193e27ca19aafcf225e8ea2e86a2c48af49ab1c4689f23ebd4d91d2466abf4c8bf35c8b17e65c5c24e89a3f350df17658cd30c9b227355f893d253524e9aa2c55cfdaebd26a4d57e117356bc0c4be869ab1d122bccb47c1b48146c0c8195f9788716e3e40d2f0a896d3f1f4dc35731519a11e1ac878fae46695e11e45d1d0ecb2fd1a44d0328a5dc9450ccb97866a344699ab98fc5430c978938fae62a24c978b98f9bd762245f996b966c353629c27e86478878fae4c3938c315d8fc4c53c9e6af9)
(k 8 13 0x3158f130f965abc3e54663b5ca6a1ab90cb35d1a4d8b918ecba2a442ee3e17b1f6b86d2f4c765865a648fbe58a9d1965c8b9818c518ad7458c522683a3ec31425c8a362b5d3e284891276ba44b95e84cb158f150ee5e98e1bdf22f4c73e5ae17b4717a7ca4c5e8da9b5cb344ad175c9f262836d45353163a1a27c9c51a3e4819037ca6c30e3e40cbe7ccd4839327cb153a2069d11f5dae48ba065d8f94ea3440c53c8d5cc34bd9290d264bd0ff46ae63f510f21229f31cbd4c91f7cb143e5420c29d448af23e6d13a57985321461b46357a649d23aa13c90320658e93172b71f18f133e523358a8ab18e40912a111f456063fe2e7c81b62eb93e6a28d09f2552923e618bd47e2ef9488c34490309d44c5c9991a61af49f5088fa8f1722a7c91f9f8af47e2e6f5ca6d9abf))
(k 9 14 0x31c8eb0408981cce3a92a2ecd22e8e8f94e8890c2990ca911e4578fe4898ea18a8578ee9905594a7f86994358a52be1a7922e53caf3fd13869592663a4ea8583350f93889f45c9a94595abe2a27c3fe57331431706b4892952b458217a81c941c67a92a53176686baf26b22ebc9f325227311293e6263e62b354ea3431d0356a3a2ed1a14a7907752a646195ef94e861a6452986f92ecc708d11a817c92b3cabc9d9033c8bd4ca462a22a89a2f3503bc353331159508f24ec48cad33b486b922774cc7582c522e2b3159795935e4a4f50d9483e62b2f21a7ca2f250c386ca43e62a5664a35c5f9966ba6431d4235d7a65a263b513f832e57172561af2fa4c34a3865be47cd465f151a2276a533512206d74c886a2eaf21a8bb2c418a533cd7035c85f99657d15f32527aa294a89a1b294680d6a50ba529437fc5416d2e8165c5c45d2519f1d1321228f1fcff44c559645416c7147c7455cfdaebd20e22acf47be44791341d766b91741d96d193857b1c50b0c8186393f133591d0a16393f1341b3c899075d84f8a51f49f41c4d9ed117a63a9c9491d6791346886cec8ea1a89a4c4350635c0c9ea854a122bd07b2c9f28d578f9112bd40c4f99ea161afc8ba3a8381fd223ed24bd8a83e87f48af507939070318b2914c91315226f9468c30998aa4489be4d10998ec0d9ecb1131064e8e31d4c83099f1d49d129489f292898ab5e6ab5)))))))
(br 129
(br 95
(br 102
(k 9 15 0x559e448be4c91422ad0d3c8a52f481448a57c8999acad2859261059aaccb508a13c891505f229465a849d4488396640c95926f22e0bd4e9acb32ae6ec305ec5d12194891c46b23df20a344a046d07f28e4ab364864c946596353d771719247d1b7cd04de45c792d65254a890d659b258620e6bc9435c5c3987f35be424cd65db24358a12bd965d9bc8d95eb526e1ae2e33c7f2566ba4992c3afa349b891204a59e8102af1cedb235c8358e625a047f6494f47c47e8215e8d99b5c9f921495292af2399c1c4494f7c94f64929122f92365053a8925297a66c9b69331f31f2bc8faec3c85d8ff23a49f33dafc5c3e53a468a1224f9166c9a8cdcde2bc7cc6c6ba2f4120e236896bc8c529122ccf2224f94692127c935cd7d6a10e7f47c8f946324ff1741c2b2893e4c9a8cdd869b08330e5e15651c5ece4746b99f25a793347c998c7378c75a88761cbd3f094a94f997835a96669fc5eaa22f3d16a61a7e9985998359aeca42575932566103331b54b259bc2c5a837986778f93f1bc918a148d02b508195b0e0e21c9f112930f940b0c235365e90e1b5264093eb59b835a3e6f1f28fa6e8113e1ad1f4dc8e2ed3)
(br 90
(k 9 14 0x8ca163fcdc2750d9ba5caf84ba763213b198ac1c4560e13685a5c2cd5ac72aab39671703f965961bd3634d1926d27070a34e91a2055b1fa2abc4b885a5e5e3e49ea1ac1182a334c35a5e6e4f49ac560e495414f41a715359773542c69abb372160c6a0c566a456321b5a687a7885a333d1350af31a063285ab447a3e47d2e0c6bb42e7e0a536a1c978d95e8d09b264da0d64991ead40b4e8ab91159aa6e4d4a58b8449bc448fe8392ea51664ddf3352368c9a61732f858b33e66a81a290b13685a5c7c9666788dd052f1f2c64e90b8d8bd275a737acb0c12b50cd65e42d198f98e1366f27e4fda68ca04296a18a982305733514f59e1603fa861769aa894a67698ca962e2933d27660b3cb904f4d6732be962be77190914186b2ed1e242b497257cad26d305b56749b18b32e6be2d29099459cf6ae48cb4ceeaa9b83c7491a4a9d85cc941fd66274af3050622a9d146c135cee6a0559ea3a4f499c74ea1e49d929ac678b625c6093aa335cec599154f4d71b8c8529fc9726eb3242306ba4cd4f4ded2838594111211535ced8248cd42c519226da2bab4d3d5757e3a1ac2b8d73d48c8c0ff3d5088cc55219da94918af2751b8a9354f58242c90a751b0919eb066e264a58f82b90f1b9fd6536d7)
(br 96
(k 8 13 0xc724231e3a4de32f514f20e1635936d71075291942d72465ea4ed0b1464f9adae6127a9a837a6dae15d3693b350bb42cf937cf5ea157350775d936a518a2461631444a6eaa699354ce326f8ec5c2366a0d7379e935868aecdd0713b1526e83cf4978a52466f0d9d81aeba8d0c535a169d11b4688d93335d5e3219ca32453685cf4629369489b9aa160d723486770d6b88ba3f352329d22e34e433d7a848c2c529226bb1426d42d309b34cc53c8d326d432317655d3609baed5d8a2e49b69d54ab91f35e664aea3198ea649e929868591ac26c8d9dc357242d2113a4ed4b192764ee530d2364ed1b1ae328595728c91295373d6b91726f0b13b217a949091628d72a2c5919e44c92a4e83154a49d5d375527635e6695c663ad1)
(k 9 17 0x23b072371f0ad3162e8d95142c83b163ac710745d1e45d076284ac1c469074d9b63eaf26e2b26d13261c760e0c3569acc58b82b66e792344489930d2e4ae0f418fb4c10794bd48598aa515745da29baa93526e820c5b38994bc7c32535a0c5c4d683075785564a8ba6f0b1324ddf2c5639414dc25d5f1f1335298e57c1e3211245df22be0e6f1077a95e9920ec36986f20ec318e2cc639af2310235c1cde2cd076189fa0e28c9b91c75a2790d76898630cd7a09428915e41d864d5256b86bcfc65c1c1dd8a5288f1dc71579af238ea6413261c7e6af90c38fa2e35e4ac904dc5e3a7a827c87ab92ec3698f912b309326d23e8ba8c91a0e41cda5eccd5e3d499a6ed763c66a29d22e838a8ccdea9d85cd449d0f58fa0e992368e8546669ea6a79275eb171722cd234db46ae45d224ac85a4499a6e41c4ebe66a45e32f523a5e93a8da16d7639670a17c8bd59c944bb0c2f49135e9aa2c7c4be4a1559abd666465870708d7aa3a48d7a32d2348c5d5e41c83a3e990f95c9078ec5c4ad358fa6ec369c8425e8fb241660e3258e6f20e57e5e1929aa34ad8fa641764da04f2205f24c862d3d1f64c5c2660f3b5791908ca4c9b408da9908fd3d37170da21a48a044d92146a326d4caec20e8f9b532103458bb4d720a14d92281292a517669ae41365d9a7173c8c7449bc32d5e196af9a8bb4d98a53ccb26cb969a663a24cc506d205471b14f29f3337a6c99a36c76b84bc7c1fe9f1741c839358bb4d8715))))
(br 107
(br 90
(br 102
(k 7 13 0x17264c9457c541127f598af9d91d4ecf627e8aa0e649fc8923acf4591565d0c5789ec8caf6589f59835a94b333d0723a894586796d37055576372351c9c27a895995f0b0b1918919489ba46b13c88f2467f0da8d9166f4487f0f637abc8aa2d929b)
(k 9 16 0x20c3fa74324fe20e8ca859e8b0fe8f91967a5c459725653b8ca7c474de4f8d1324fe9b07f33d161bc65a171f23268b3d2e4653e12d3b4d837a94990a54582357a893453a8f13229699678893facc3055f45844a2cd147891344993fa6c6882cd3222d12609a26faf99e972364e932294484818cc6d7226c5ccd44cab252c652760a7e7a6b13e839a28c89f2bc259fd361a28aa344568685d74918b32be170d19e3f899da6321fc8f0c1a7abccf85c769604650b67a84378fea545b0c234de1331914a8d678a1294feb30cf4588b1ed664193aaf08b1ec3dacc9d0aa3e93a6b9385b22c48e4e6b4689d0f62d906cf1826b8ca7c3593a4795e3f93e1fc919bda29b9e9e4436d29e89b2433d08b2768315a19071128d2e490a0e8aa7f3d242cf9a8449fd4f47ccf8584cd3b8aad21729f33e976d060a6d1647845a36b92b2c14f8a3c6d5725d9f3d8ca1c247192853e4748ec9c8ea728ac650b47838d2d3b13d4f897679250cf51cb231ced5f1909ec6451ed26557c2d062331533c8cc8ca58639187b23232a046d18d06af658bd4744b89fb44acaf4fe0e35928e919b55e4b2324fda24553f306b25289d27e3cb44164f67f09631abc60a7e473d4dac44fda23464647d254559210291c54609ac4c9825ccf43f9944567645516891829b9a823b732d85b5992f4104f8ff3d8dcdc3582c9022e6ba68cf637239393513948ccfa788fb066a10299d1c5789da7cec5793b358adb42751e2cd3307d1757229f234d5826b4f93316747578b334491a432753d9f3d2669a93b4cccfb4c7632a3))
(k 9 14 0x11b0a3a6a5247c9528e6a46d0b9e84fbd49b90b048ba7649e36858bd0de4fb045a56337acd36cd0cf59a36314f63153627a914cc93c8449e42b165859c6c27527314f258b2d8e18c2969f35cccd10f249cc54a8af33d46a115e45cd1599331667d19e9913b16d9ed151a346886b468a350a6d8232c44acc44af41f4f627c3e9fd97270fe2bc9f3e85795f3fcf4de9b1f21bca327d825c8cf2826f06b4f99ea322e929fd6628c659fc4dccd5e8d66c8c10249ae49d9086d10625d332158867a8413b156299e835194d2f45ec845297a58943151469c841a7c41abe422c4a38aa758e16c16d3f331a24ed338e93309f2da66f93467a790cf27cb647c52a7e662cc9f3698e870fa528af13eb90d667a967a264aca857a5644d9ac418d14bc7c9f4ec84679324bac408ba7a0c4d4aa52a353e2648d13d5368e8357868af69b25230cd1a6c6e3e1068b11636a643e942c311a11b3b41b459ea360c641a2b33f8a58a87f4e8a3266588509074f2671923220e9e8b51c548b865ae94d2c4fa26e1a083929ec3e8ee9b4ec855e162216b326e4226d471f126619214d893c85666f09390845a354658abd82133378671fd629b07f45a8c26ca38f9374a52505b8fd04de4851724693a3f4115f4d8afcfdea83c94feb323650441c94f649616286b9906653d51622c908f9306666f4dabd9ac9))
(br 99
(k 9 15 0x1bcaf33ca7a5e57890b4d9ead15657b143345aabd9e13b4b3044e983191f260c842b6a2cd9ba0c3e53a8a88ed2c8a9f2cd3456a19a68ad46185ab3e4ed395869c2c4e96ac30a8a763234e16f5142cd9ba3c5e945568a5ad490aa26898b230cfa5a4262b4e3a242ad1425a8c555c754a11e7b156c55785dcbd21156699ac55b4586156699e44e83f9e55a629a7453043c9a230cab508a169c85ea1fc44ad4c90a88d67f55a859b07097ad4476425a8b54ec9d4a12393a844acad93b2424e5649ca5c1cf62b52743ad55e274938feab21693ad460a16938b53fb2449d3a2549d3595e15a8ead59f196184964e8bc649ab25ea49c918859bca09fe6ea11071272b5088742c8dc9d12b51270df0b97893a4d5e2bd2f41d3724b273fb259ab30b18c8569e4b15a9a648cd32bc57ac413a7f2bd6b2f8e890c64d37a857ad490c649094f3c85791eb558c8c2be4258b4e4e49c93aac49cf21073fa4ea157ad59acb)
(br 103
(k 9 13 0x93b2c529ea455215ca3495a0e22d0612790946a15994f2c596af23e22cbb839a2c124e10745ae45464ab346b345c92e30cf22e4c38a879041ae50e32d626d166a314720e7aa4e6f46907928cb2b493a858721578d11461471d4c890946a1619a31f08b5c98668c1d831912e5785cc5445a571d4789aa16875992f0af97c551d658a2c852507957973350792bcb99ac760e23e65a5c4866b070d1359664f47914a4851d4f5228b2bd97279188d96757d14a2a3a971211828d91a875c8b325d862e4b315a9eb2d5f4711d22d1e4748d95f3d5993d23a8b10eaf65c9c9ea3a6089ea94b94751621cb9276a5acca5b2d5f078cad4438972be8e162c50cd508cd18721a3ae49099aad3b8b919aad24eb547861b0492986910af3d4c35693551d73210a2ae491c75325aac456849ad572cd8f8b10489f4995787b2656ab9182579165a89aa2c2d5172b61a84484b530caf95824cbe47c9d235dab60ed3)
(br 87
(k 9 15 0x314d31191226696ad395a3c3694690846c8646484cd6482bcad6ab30f24851952921232b5242c95983d4ad99aba1f48b4ce7b2109e9f4a19096ab1242234a19996acd91b2c4b8918b1335a74f4d8c91235dd9d660ee18ac9569a7672422cf239ec9c48e42f50c57c94a274da34d23488575ad3c49d4f5a8bb2759227ab5275218c92753da68719253e463245ac652352ac45a89ec9d4f918919f27d285a6cd65c5c2c4cd658598cd7cb2d6a19a9b19ac310e51a4226c8366acc8a897a2915515554396228a93d7e42cb648b528a60a545aac4a322e6584b93ab332d87218c860a544dac4cd16266b2e4612217297a2a429528a8a836a43155c8a3c552365ac45c94145e2a45c65936b591b35a71f099a5c48572ab8c915484cd64859b052108123536cd91859ad45998ac928e99c6586274b509d9a8b54864ec913d5a9762853b19135325198a891aee4249c4f64e7f5a8b512790c8ca2ab31924ec94e9e44863264891c9d6ab10b91735116a99c9e46cd658870cb4c96230d1712a58d0492d2d23450793f8872c4db1519615b4547696438a29b562b5256a582c597453d68f2109b568816584dc5ca29f440ad572187472d44a68e7f50b35a707)
(k 8 13 0x59ad452d6660cd45aa948c83b8d6b98f9234d91948d66bb136d329e2c4275eb218c853d1a4f64f23668919127cb35a6cb0a1909338c847d66ab25e4663e9b4b84893ea13259a25e66a2c1414d6ae6b45a7c242ab22d664da5d6a47c464d71d08b1ae5f2711a27a7f4d93393b359619a24266ae53eb53245a921242cd2d53f2318a1861e46d5cc54b53351eab04d63f73a2a2a23b274d56a4845cc559247459936c11835124e4dc8646121a1ae45aa3c8a8952c68a49e431f8ca5d7623e659734545432cb98ec5c242958fb0c2457609eb0d22ad0bb8ea3eb9a28c31023690eb98a8810da30d027910eb95a82054761ab492ae44092322b4720572b566a3da707))))))
(br 138
(br 99
(br 101
(k 8 15 0x3fc4c9f32f0af308ff4bc89aae8235c44bfcb108f8b8ff53d165a8a4a2c57ad4fecd0ba2259a619187f53d173fdf7432262bc44a757e3fc52d12a3a9f130897fafdf73516244c45963235080afa7be4c2a11fe998282c5af4f3fdf6c508b21caf89844af490a75ae097a8643691326126afb7fc64122438fb669a54225cb521c45d2e7d96acd448874c89919a334d28ca842b50e588a4a259a19aa134bec335124cad453d19508874cc15164649115a991224caac56834d259aa1578a7a46a1156919f6890b121d6a21e0a9912590c653b2708ba64b113258c9d5e2fd4f52d232d6a5c9dfed3)
(br 80
(k 9 16 0x2b44ec1e966b0cd6486133e968b113a795a4c60eab19b2b1133fcd65f99e44cbf14e839ae8990e44d468b28230d133fe966b31cd4678b30fad74391d192ff26b1335891b5c64c1c358c952d1641d57436686b46c66a26ab5f9fca485991ef94e858a2666a2c89c6c66aac55856c4d4f7ca768228c53cd235caa3fa74224de27502388fecd648d715a2b5574311222d5b13028d3aa7459574f9194f057accd32b14f66b24f982c9c117132c44591e56a8e460915e8f94ed3c7cab5071395252257cae0a1ff334ac991aef95fb14618879587f9ac8e9feb18384cc7452636ff5fb4c4bd0753c1bc6b4ec9d8626b817f88b46dae53d4108b3788b4ad0622d4b35b0e260af9aab47f8b6b5e6614f35a78a30d651a248b23c8761a74d22b54a14f2f0d70714e59c9c5991b53bfc2969648d3349d563fd4f8db5caba86a593552497d656a49d474bd86a089d1849a91655a361ae56a7a7c4cfb1923699860a3713334a784ea3e3253d8a3f8ab5fb5e8e0c5a7a8c6bac44ad358eafc4e445d24fecd8b891923628cf1fe6b130fe329125fb5c22d9e4e4c92df493fb367e33499b4c990fe15b3169b25394645fa7208ba5c4e33351863054624451b069e135899fcd34493516251c8e3246cd3304915f87f66d25fe07f1ae6a7cab4cd1f221c488d257097349ac359fd5a54448993351935d4e8545029f95c6b27e7f66dccac95a334d344a32bd0d2304915ea3a05534a246b1167f66d264efb)
(k 9 15 0x83a4e49cfb1316a53632a51f682a32ff13f8991d939197facc14649cff589952b7da32c514a48919314d35189a8c534e66ff7dafc28d123ece212cfb3f91d938b11828dd363246451afd8ad70b552845ad6266291910eb51fe52b256622453c6458c1459b24839928c912b56b8a70b37f9ae13ab34354a611326489d8c98aa35fd5c162489331341e0a6983e64f0523243592a50c582833d82459f63264c4c08b3ed2d1b8cbfd4e16a828cd648cf8cc4c4394a112c966c9c8284b96a7d27632ff598628a7be64f051824ec642961a2259a4eb25ae1124c8a4b15231d18a8cc4c2658a6993549632ff24a2ae66d73357e9311e4890534d3244c834346988690283b34fe8f64841d62ab34c48946117134ad1958a0d8a2c428d325891e292959a4f962c1449d1958ad44aca34c92b58b4c47a864e95a256b186b254e1274cc140fa93608874cad48699a093b351e7f56b256618ab119a23ab13364eb512f62a4e53df30511b2ad6319162868a5668419fd3ac96b84ec6416b4b46d0248be44cccd4354a23d5a35c631fd3ac9095b4c8e9ed1e4656686a657eaf055a764e505052d4fa3ed052d4af3fce213549df71344913112c33fc619fe1168315e45ad6267d8c8b4becd32267fc6438c144c984559f61c60a915684654699156458d37f9192acd357ac422e268390628c899fe837da458a1fc559f67120ac50c51f3273789f7d862ac5565ad3d0715629cb1282717d893ac4cd5aa242144992e7d60849d357dc4d123ec7d97d2513e499f48f58c65ae0498f68f4cabc465621844ebed12d73344787da266a3ec7fa269962a457ebd)))
(br 105
(k 9 16 0x4ac66972fb05ac16562e5f6870bf3ed7a29c4194ea113b242a15c8b92849b29d5e15eb966be45091e4baf657470bf5c8c30c62c52195ae54e30c1fd12cd0a333ae4669733f172cf0bf4c9215cabc242b967866986892641ac63186664fcda2769930e42b95fa5d7a32ccd17ec317661a9d3f1f0c5334bd95890a8490a65962e42e4b595a3d9e25620b2b57be54f2724e0b97d97e45a5e1a32cc51f647cfb5fa5c7d83e9422ed332165c9d3e2bc8f07dccd1e8b4fc23cd6284ad2329f7d9972713e5f8a314944973331733f7da5d7aff1723fc95b3d426585fccc5fcd49888b2e4cb938ff2bc31afe672123e24c9b678c35f8b9334b54785cc85692d55f2b15e668cd16a449329b5f86d08d5792f215ccfd7b0713e2ed4e3fd7e20e9716b518fea7090a5c7f09729c7f8e86b1fd9b4940afc4d8c3538b57d860cc51d5f99a9f508b928a999e4b10a32c4cda7a6c4dc1c28c5a9632b3194f5da9ca7a8e9587f9191b2ed2b2563fdcd02bf5785d8cd4dae428c2e55a51b3536af29c2c6fb6195e265366694d51572bf0bf5d936958ff7da7e3e19abf2561b69eaf04ed2dfe8b1310f236d3d361e4b1578a2d2dfe15a792845d8ada2a259a9f65866ae48f8a37dbfc7d9964d8a12259a9f1722c4cd4dabc234899991d3344bae49a19afb19a8e8b92648998a6e7e0994dcc51d112cd3fafd7b17)
(br 93
(br 139
(k 8 12 0x47c7f97a3fccd166b98f8ff658a72ccbd021e6a93a2dfecba5ad42c55e0d648686a717259d5eb315ecb938a713dadacc58c7c52cf29096acb7f8ad11f56a3c9b1fe8f88d57acc4f95e4bb2d9b2320e2ae91bfd6612e47ae4b324291a9e3e18a8f08166a6ca5a9c3c89b66acd5e246a5bfc3e4a7a2c6d2769658836d74973cabd96c913d7f98a045bfe9693cf54e1369f0a4a34c151962ff3357a26aff14e4789111a872c4794fc9d964fcb13363efb0c5b38c926aff1f71da88c517262d9c919925cd46ae2e42e6a29f8cd99d0466840cc440cd6c6fb04886d5ccd533305fe5254166c8e3e0db510a5089266a2910f2b99a9369f6587924291a3452992919b44788f9bd1a2466a3e58a434c504b91c7d368106391acd5ebf)
(br 131
(k 8 12 0xcb12e6794b2974d12f2f5785c95a53d2c977fc6457849a5ccf08e3eabd725393365c146297210eb95a85ad2c4bd5c6b0c34ccb55c9e63229c7f97333172b55f88cb2c1f51f8c87d2360ab924a99afe429f06d15f214c899525211579a92590c651a1fe588abbfcaf4c86d5cd052e24236a64a7648a5a7f255f88947c66c9c97c84326be2feae294b9a5cd44d99a5290e295325c897335933f5aacc3589fa42478294b5a849cff4c87fcfd13051861f5ff194b8a731556bd)
(k 9 15 0x3142e50b5714eaf16357862a1a92abe7e32c4698a86abcc6f926290a1a498f908d4c97335435969f0b54385aa1d0a57acc10eb55989921a59ad57e24cbd7d9052d4232875a88ca1d32bf17e65a5e5ecf19627d72598cb2cd9e2d4991722e56a11ab94ca7c4c8cd5aacd7e2fc4789fbed9e26b63276630b9a09f73f5fbe48c881232b55f85ccd5f69f141046d06ae992d57e7dacd0e282bf0fb5f87dafcb9368b916a3ed9abf31be42bd5abd17e9f19a4154157acd2e11a13a690da48abcc6f908910544a5c6195e8d2d4c6bd0c32ae9d46d1a7d9729f09732443ad489a35122bc909213691ab98cacd4f1f14e08da5d9d57658c92fcfb13623f515fa5c2fd5ea714b898b53254e296abad4c9658cb7da2e1a31482b2c2d4990992d63eb99aafc829195a8505199ad5c86a6ab55f9f68726a8c9f623f0d4642d6af355fa5c315195f91a7d84ea645f9f69165a9d3e25c4b89f18c894696aa75e85aceca097e5acbc5aa0a7dcfc3796a2429a9be3204350a8da0a648cad57f571f61f65456b638f9412831916abf03ea34b933682233215ac7eae97044c8d19324afad4979d8b19bc9797a9d66ff064abd4e324ff12ecf6591f3ec4663f211f6c5242a710511a4ec6642cb4f847a3eb52bc47b142051e8f88f57ab4318a54f80de8746c643693ac94155ea77c9131228f3ecc50994f96a264972d59ecb0fb4141f643194c9051213ec658217512a75e87da0a894641333d4696a0b543cfe0a4f5924f49dd15498c93f27a66d25f6ff17249632828cd14a9927a8cae56acf0cd4687d504ad3c87c9e41e64b218c8990fea2be42e54e464ad4cc860a0c10a6794699b3d64abd6727)))
(br 102
(br 147
(k 8 12 0x192af1165e93ea1040ad5f222c908932bdf2b55cb3c0fb4ba257a112975083fb255e2927c84991aaf5cad59eb30a4bed660bd50d251e2cd2e1492ae2f234153e22e9089f0b5599fe92a106d8ba42b957b2ca08af2856a23447c659fd12b5a48a125c8b2acfb2d499859a5e822adf62bc0929759a256b495e8c94944f9165c992b59085593e8b28c599fc2ad722048b64abc44af44f8fb45b2c519f65a9566487d9fd4227c7da8d13498b84baf428c7b46abc28cbd112b32be830513d5788959b24ab09351bedf2d7)
(k 9 15 0x55b5ccf1ae678b559a5c599176585aa674916b2145dae64abc48dae2cd175f8cf3fcd741c2057e5ec5e9622ea111f8688b2ae2e791ae45d7ef90d78b92f45d2359b255e0f655893102a17dafc246b53d8b50b35095ec9458b57db5e7e15acf15e67acc7fb2c2256a2d56616abd9f84588b4fad4c9908af2ce2e2cdf2d7a19fc6789f1f69725683abd721128fa5c64abc43a0ecf598972925c9f2af658449729f12e5095eb30af5caf414657a371f5a91f7d8af8bbe417b1719e36172bd4b8b31571757d7d7e46cb52be1fe825acfc57a36999332d4fb22d3916a7da24245333e9f64cd16b99faf42cc8b509961fc5ca2d7a292a1266b9116c957c5c3ed2e47d465051f2828bc8d5e0ab57d7e66f96ba3483891c5d5e1255caf52b4850d11b2bd6af90bd5a8a08bd5a8bd7dcfc504fb518fb33ace8e3e47f438b930ca497a17b3f7cbed2f1f2670717a204cb47cbd4b84ea04bd0f94e9831f51864a8c4cd02a10f94eaf4fe2e47cc8c3c8a323d727ca045989d40b255f175f8459870512e17a979fbed9e2369f22c919418fa36b326622d93210f2448599e44f966899188b649f70d1162f4af99be42845faf4fe15d4916abd8d8f91639c8f27cc8c99b255f170f22d5127c8bd22ca3ab2b5828a11425a9332d4f2af27211a7d0ceb544af457be64607157ad457a2d9224c449f2bd7dcfdae9b))
(k 9 15 0xaf0af5c89744d424d87d4154e7db3c12ea197a2e2351757afc538a73f933266fb4b85f9277da4c468fb3ea85461f4539ec9b57b5c1578ca0a9b41c0e2b52864682a32a73ed9e3e420d4614b0d53b2451bec3eccf2d53614a43ad54e851193ed46464c953a4c28d927d8c920f051fe67c664224f053ec6793328e5f197ca841fc8d3c90d648a30933ec86324860aaf6ba2c12e8d5c95e46493bed4241c9912146a0a22e4643447cd68d5aae422d6a2d636a727efb678af284b909b147174685d50857a0c9ea84b926d6b231365c91f48c9ec9df30515e21c6b9988d5193d2764228c4eccdf31913b4ce1a49c28e77337cbedae119434f952a9cd745c22ea1172b5a58fb468d71726bcccfb8ca5c7d88362a323ec7db5d26a35fa7c4b84da5d9e0419f632a30715784598cfab50a12260a224519f632c3539392245088d2d53e2355e4f4894b89e99ea12d46b2c5372316a8984dad49758bec9c8b5448a129c9fa6df30512f9984d95e2252e63042ad55e4ba7c44a2eb21362c55e6319e35a2cfb196baf447cfe17a7f938ff0ff82af51f4b92711ac911a93c143ec655e1f63ed1711a978d8fb55d1751a6c8b90d474a2a356aaf5f823696c948c4d5871911945c8409a2ecf4a5a35924f4a723e93b0e0a7f10532457c654e24f238ba8c9ca3218c57a357227c91a5e233498d86f27c7f93a843f9371f0faaf06b44897cf5278caf6b264ad5aeb3)))))
(br 141
(br 102
(br 105
(k 7 11 0x50abc5695e0bd49a84af92986cf12b678137acb3e1aad09733d5eb93bc7c4b8a7abe2e0775cc94c367a6c4b97a26c95a5cad07725d7aa167bec7f890bfc4f895b0cef1fab8c347c285867dcac9589296b1f3ee7ebd16af9a38b525c8721a25d7b2b1214994628489619dc3c8c344a7c4356af99b8b913e2b435a8cef490894093ea121a5090d7cabc4484d92e6b136519bd727caf62ebf)
(br 77
(k 8 13 0x91aec2cd928babc958c308959ad6ae2d444a850d1861512da256ab30f95457afba38908b55ca7c5acfcb30f95a9f62d433bee7e1f6a321c225f66759d1c3ee563ed66978f8b31f21133f5e82d5731f4f96667256112b559a5e6e3245ea24bb1572cd42284b3578f97a97a9d2521ea917c8af13e40aec4b9ad720e6a12f5136d8bafc4e516496464dcc35f8a39bc51916870b9284bd45cdc97829391667cd14911f22569fa457a977db3c4696a435f6828bd3045e8b357a7448942cf1224089ba8505246b53ecb2b19c848542b39491711f3599f0d22f0b3c9053ec91ad49f22c5452f47d6ab31465a86725c8b04b5fad4fb5ecfc37a0a5f9f60debd5ac3427d427d837af56a2f57f1744857a2c82a3e5791f51acd92d7)
(k 9 14 0xcf22e2469f25691abc47d3eb53ed9eb907da1c525125c91f64905afa5dfe064b0cb54bc7c5dc5d5e48cfb147371053ecef5f67acc5c8b95e830d1349147579464bb2566176b932434d24af8b8b53ec5e9ea57c5df252492cac4bacc618b55c8b364c847d96af9166558e615e731ea92a42775d89735c5ebebf292266b916644d257a172ab2cca48c97aa8caf8bb5c2858e16a50b3cc7898c30f982b3e3e30c15c6b50b1df609fa92fb4388fa57391f7494bbfca4a5625e3e28ac95dabc574a35092b8293727a44d24a4a6ef926e4e60b2b5ab3c589423fccf44925574af5255a292ff2bccf958c97ab1d662bc67a2cab1462f4895a844947412d692b31251c68e35b1c59956077a49ea5f519493d53e2acc927b2357c5daf27025e0a776789bcbc64a0aaf10e82863a8422546b59bb3d662d4c7116af22e63aac142c74860a648af2256ab36b8c31870d26ef901b52657be4bd5acfc9b986224f95aacc2d65e9f9252d66ec70b9d555e29f294dc7c8a340d55ea1acf95ec5d7f0b)))
(br 96
(br 107
(k 9 16 0xd6972328b29c5f86327d2e46a8cb508ca8c973254e13d64a32976183fe469712ebf68893c756ab301b63339a689ba149749e3ac704ab44a1236460df3713e59c8c91c756a4bd5113f277d822d36538734f8f519e1553f3d4b9acb18caf42f56a7d9a23458a1f668cf45ac764e12316645c157b271f62754268b167220a6d20a5fc7482acc44af49e94d4f51d519230e63dc757e1331d82b46a33f05ecc4509f739a68b53eca8afe3a0fe57da41fc7da2c4aabc7da8ed32714e6897b519ec5c1a65e448bd2bc829928b8581a57f49628a5c2cfb15e9dc16723ec578d623547230a3469f62bd6b4b0b327c9b378772bc4f96627d3685918639ac9b52afc4fd124c9479cc16a30d063c2cba18f5922f3d378acc746882eacd425ecf449e7a8e8b331cd194d2d6a4c462ca49ea620ba9b1a24cb163a94d543798a2ce17375f89ea9cb11627717e63a848ea7abd7d8b31ac508d146a8c689662ccfebf15e5f8f5132bf0775f91ad151b145798e16b3d5993d344f551c9c345295f8bd346b24fd519ea6e4649c3d4bdaccdd3b13e579333d1623fa1a2648b5e89fdcd4f21662bd58f3907f25cbf1669fc7da253ca7abd8f2982829caf9ea2d0d0f52fe622fc93cfc3eabe7ab321693b1d935d16650a0a5f8f205ea5c6f68c14b5284bf4c859cf5920a59b879918d15f9928526e82867b464622cd13c992974d88bcf49eb24bf416161337ad54b284bbd6aabd12e07da4a5da34d246a3cf63321)
(br 95
(k 9 14 0x4dc5aa1d2b0c215c86a1d327d869a1c4d9573989b57a9c7d8a553a5e56951a634c47d1d69a9e422535d0da3d53aa73edf22948d0a72663a2ba9998b145cb4e1a7710d3e58a8c8f95d9a6464d33fd2e21a61246475fe991a64bad42631f3991f5da9eae23a7ab4c8c9a6979ba7c9b84ee3e734ad4e2e44f4e6a511f5c9fe5da34529ea7fb1429669264f9529fcee47d0d13647d3b46ae44dc74f511a1dd2b8cbfd2ed10974d84bb45ea574aed5ca392eb55795d2d4d151ca4a42235a2977facc18aa58e869a5dfe14b1d3fc0c5adaec68a6c4dacea3574284869a13652a5c8586abb3109d90bfc34d0a4b8d339c75423fc59d153d4344a9671d578b30b3346a29b1670b07f8eb15eb1712a3fca50c58eabd2621a9315f0b1fed34890e22434d0e7aa750d15e7ad74c212642d4b1d13169bfc4653a1e63af54b93153489c346998b1d232988ff3d53aae8a5869842658a8c9a67723a529317fbed0ac7)
(br 99
(k 8 14 0xd308b509a641556c5232465a214f26f5d45a8415e7ad1e72938d6ab62c4c89986529fea69278e8a56291d2546191d7fa8c29672939398cc4c489870550bec0eed361a2634cfb53e2e29e68d242c69a86a3aa51923786b27c9c8c582d3cbef50653d54219f4d8cc4c34cee3785eb3d2e22682992f520abd3fb0e6e11d50a948c992f5256af30c579ea30c8c8f49d508af5ace45a8b549a1497979053ecc525e908f5514af89c92e42a94d74d95c65fe1f65a99253d3982853c6982ce5eb5d20abd1599b8c1cdcfba4c764ea724e8c90e11d9386f97a85863452f49c5398739037b0e5f192bac97a9053ed273144ea9b197f9052d4c90b53ec655eb3)
(k 9 14 0x5ebec50b0c91accd319249cbd7d85097afb1eac96195f53c58a141753ea16992b484fb28b0528c7da0a649fc4165648566971218c899a775928a6f82992bb0c33d45da7e4286b4e3ea720a2f5177d8b3438415a2fb0d18291990acd2e3ec5997a971eac95390546493bec47ca182992524a1146bd7da9c466428285e9217ac6505958b32921663bd36431914590c163e28482acc953444ae32bd7da5d8609f90c7cfb69bfc3b9174d9053245e92b82992c35391914f051574c94ec9053c667229e56464978f89ea3e53cae4ec32471759abc4fa264147cc6461b4cee2468290f4f11d50cdc43646508f969a646984ac7d2ec34d8f921a9920a4366e4650595a2d8a28410a5ea6d1624c9b69cdc5288eaf5361e495619fe434f95ca5df620a28d6b1326e9b08522e6efb1769191f26e9f828a57d9dc0fa86cdd360b92969b190ee4dc163e1ff1926df6976887ca1aaf116fb12b1f2914851649c8b51a849593e29286c8d2b23a284bd93cdcfb45ad43ec7ca43193b852a6cfb45882a6c5657a3ec66569723e0dac349d1d958778689390b2b20a909ddf210a5d07c97522934fb4d4ecf))))
(br 105
(k 9 13 0x18aaf15a57b1c5789ca8a9125caf5c89125d86cf09592eb967857ac45cc142c4a39caf50d0244bb67b0d5a2bc5753261b3d73213bc7c51e7e4b84f4b1162bba7abe2e485177f84a905187375e9f2910aec7d324dc5d92f1f61c859e9b17a12ea12f5fe2e47c97a9113e13ea143ad59e2f4ad0875aa858efb12b7c8378634fc9cc326e224f9a7bd4af6385da444f64e8e82fd3d72850c34f89d1f2b5a7a84af8b92b31c4e52a29282d158e415f2910b92bdf24f91d2bd8eb50c32e4244ef1d9bc859e2529519e5ac345c8c33b8bb3249f988af0ad48b0cb967c863ea713e2bebed24af8b87da52851fe976387d9b42bc935ca35f22648913125e3f2b1ea265fec71fe2663aa28bd28663172622be8a24b377abe53a10f3f45c86a2e9f13fa38c39b9232262ebd0a12e69e9da8af915e7fb1d6a03ccad42c30af63cfc48cc3ab92e1333112ea14f93125d8eff10e618c313e91bd4c218ea7264c34bcdc8e9fe2f4a198c5c3fd9e2e66219e619dca73984fd5d762e4a72643b93ec34bc7e42bf)
(k 9 16 0xfb2c4a50fb7f858d354a579ea294af86a9c55a321a47d7f94d4354a579eab310d4c88c97d62d71fe578ab6baf4119a49f34d2162cccf53d2b938b37ad74fa2bc85a961aa106b95eb155857c34f550b141eb37538f9828a7315f622e82a6f0b15e21546498ad13e6d5db157e1eaa735ca12f4508ab414a14354e24f056b844a85f67f1af0b15e7d942c59ca442cd2e648c55f8c529cb30f962966bf5791941462a32315f2bf7a8c5057b2546a71ea5587928d42b307950a322bd92d717afb29e7a82bcbd4c992d79f87aa9cb37cc14232c57f8a12f5ae2cc59a155e1a2929e5193e5eabfa887a92ea72cc53a327aa845e82cdae57dcd421ae24f5d59c15ea7f1562acf51eaf950b16729d20a5099213a7928456b25662845ea5cc96b89d474af17a4ebd459b5d7e15ebf19251d7ed7858d1186899257f8bb7aab47f97a8522628459cbdea24b3729b2f6b9455352f48c89ce5fe9d8cc84578af3fd37598a17d824d2257c757e48505166bf6b857acc8eafc8695e5fb5e16166c327313166ff35c508d72cd3957a74ad17e25daebd8c8ad2840ae8b1fc6b50bec8e87c9f5265e8f91269129542246b157a9c579a2284d13e8a12bd3a10eaf568be95e97d263ab30a1ae868d263a464895eb5e4eb5))))
(br 144
(br 105
(br 95
(k 9 14 0xb5c1d3f45c53bd48b96a126cb4cbfc6786f3e4418d6cf48867a056a1dc51a558221ca329cdab926e1edfe8bb0c4dc8fcc5862624ed9f1f45d722771f7a891a64519324aae5fe22ec326e9d93f1b662b90af21e0ef52320d7354f53217a4a98c7745d72ffa5984256b59f8b548dfe15e509ea5acfd2b1425a95ac78385c98653a549f0ce3b8cf3054f5d8f91f262cb0813e5974b8b9cc7a9fe5c8cb31c7fa7c0d7239ba3e7fd75322544ae6e8f9dc47e762e6566326e7ab1d4e3fc8ec2c47d2a13aa14087ccc51d5ea6c556628eb2e2e0bd2393e9906d8f97ab9085a569527e3a8697a1cd3aa161a5c04ca7ecf3b1574fccdfe1eb332669296b3f838436662e64a53a547713648a7e3e081a2abc8e9fe98b2c12e36a05722e6624cdff1f8baec1175da7d2256481508999868bab49fa8cc11079292b618cb8ba84d21866091730d4295949074dc1955540ad4206aa98c5df224c7b21c839bc234a15e8cf2ec614ac9424ca140ad426d1a32d0e1ad1f40c5d72cd)
(k 9 15 0x1373fc0bb5ea659f1f0c34b99a1333f5dc1c5e8bd30d9e6385eb3e5613e4bb0c4b93f0634ad2ec327e9967af63e19aaf12e679f24caf42f49d4b92966b0e0ea11366389b1192657a43592977f89726d9e27e3d53e57b1c5a927618c320c9b1ad32cf9593f0ee264c29399a9f0c92f49f998ff3362e9703ba458627d6a15e950e67726a9f4cb3e3e1ea265febd23a668bd2edff171421bc6b939861e5ea07935a2dfec71222ed325a986cf0f26685da54cd8f839b1ccd50abe0ead1ea8b8de28b178f89b41c45cd64ed1622c459ad362860e1dd178fa5dfe04d9b67e4cca6c5d2f1f11724cbb4a8971843eaed221767d2671f36891ccc469424dc5d9a2056b075788b25c9f92345a6c5a8ce14357618b557886a2caba8ec34b89ca2c9925caf1395092ec33b9254dcaba4acd186974dcac6685aabe7a9888b49ccd50c1c5d82ecee955793f4d8ae9b4bd4c895a6c3ba56976196b1f67ae4619ea1ea9f1f2af9388ea862e474a13d44b9261273592ac12e4c77a9bc4e8734ac9b10ebb3e87312b2b50abe0e0c6989432727622c22d725096b7a9ae4e14b55d431d1730d95cdc1ea50a2c50cae4e08ed2662912e4af182304d6f511d6096aa1a5c1d9e4ec42eaa8112264894c2d2b6192960a544ed9e60a7c4ed925c88d2b426d929d0f54c972649b6624c53319299a560e05d9da7d82bb8fa9c488b3c8d5e091a464e205233e59a9f2ce918a77cabe2e31c973347f28a14e5dd14cd7c92763abe0e2f4a720eaf02668aaca5d5e9399a9f8f88fc945c9625d84ca7cc74e8b12e42ed329f36cc42ce994f8996396a8bc8c8b8cd5792763c1dfecb))
(br 99
(br 140
(k 8 13 0x14253b0c57c4c529624bd8245d0ad71a2528a75089329d82ff2261432f27cbb142cf6194b49d5e0a1a5cd42949733d434d197457f8a525cf908b4bac4bb256cf7a95915f355156aad1fe264a6ac5ae1f4812643ea856a44c2558644cfa7aa9c7a8fa85b5d82bd22e12f2f2f49cabd8617b1714abf1398babe26197254d54d2162bd57125acaf6962b32f659c5ae15ea732d4517a2cca72ad2b57840abca565c964e4e4aba97350d12bccb52d3493a56106b365d15fe25c5d8d793a7ccb1963e535899544b9424bd175997e52d4e6598dea9d)
(br 133
(k 8 16 0x9fa5e19a56a859e13a8e99b0757acc57a9c9788ea6b0757b5c5e95e44cd7336ca4bc68cfe1a4746ba26615a82be7f1d1969d0f96baf450b36aabf19a24a68a4dae41c6199ab329c86b5cde41cd73f8d72cacd5f8a72fcd719ab31af0d578af1af0d27497a7e41d5e1fc32abdae1ed7ecdaab244fe4e25e8b25cab1bccd15622cdec308b1cd42af15661b460e0c997b0c52e0eaf53897b0c50b3428f2737a96af59825ca12765ecd20e4e9074cabd962933f2bc99a7ecd5f8af4c457c9c4b95e2d4a73797e68cbdaf05)
(k 9 15 0x17e23b4b6b95920b6b0a4c755e6b9ff4b83cfc17f076591d334f53fe961eaad2846496ab311d5ab2c2b4bd7a8af1ce3a2d59abfadcbc3fccd3d60e6b897c1d963248ead50d20ecb5fccc1767d2b4b32860e266cd1565dcc57e2bccd132ff658539eccb6bc8c619ae17e56be44e95a797a8aca8448be4c966cdc898d615b1335cf51ea56a0ecd458bd1dd5615a68c7456c5c32da24dd5b130cf8ec1d6a196cd14d5755b1335c1a4a15396a41c2bd6aad4cc76462bc3bb0c55d66cd35d922270d21aab226928af32e8ab51175bd3f898569a31386c8ce34311359a0e7c91341d9e0fe5d996992f4559762646965a7444cf2948774c9f34b5f8ad274bd17a3d4bd3faac6191d3d62e30e0e13e8b4fc594fe5f93e3059f4b89a840a541d42791ae993e4c217b1367ad66e474ff35c5697e55abc2fd32bd15a1ff070fe53c4d161dc7f55a84488bf1e53268b2e460ad39c1cc313ad744c4e94544d5aaf64cd46893e3d43cab4b323ad13f856a0e4ecd422d3f1d508d719ab314e59aec668f2cb0af4e8a72cc4ca66cb3faac45d6644d074587f558a71fd96a191907142ad23a27441d2ba4c74b22f4af7ca9c1950734696d71a2474cd49856d2c5263b2b5083c9f24c93b4b57acc979fe2cd07578ff0f6af23a7f91b2d6a14e1fdae9d12559b34508839674b4ad5ead648a10bb1fd3107f55a847c8a8a84f26b568f52b5a3070f54e8c31f2f56082ae8b6b09d2bd3264d2e0e33cd195a9c669732ac53d2c336cb2b5094b15951d6a9c8ad336cb2b578a71424e4f325345eab307a97a2ccf957c9696d713a5a89d3c8ad68931297075087fa74a2c1c35caf0f27daac8d314cb2e0b27)))
(k 9 15 0x1170c959a3e5ead43e4b95ab2c2cc93a860a47d92c31421664dc8d7626c55c9d9649c998b993b2c5a8b57c9235caee0e9f08d5c98611a8296a25d92bb0c12867225d7264c9d660b9286472765bfc2c59626c9388d8bacc0fea19382853f27999275a88d49e2ecb9184dae41f57261acc24eb348c45a53075092341d6220e8b1273fd1abb5cb2e0a2047722c468814dae47fa4a8b88d1fd86b364abc5992750caba4f2b82893ae493a866e22c2cca313f49d0759a2c4ae72af508bb24e41a0e8b05526d021a51aaf5cc164a0692355e2ce4e24e8b9ba858602be562be0e5950acc285165d8834b907216831428591ab357ae56acf1364fc45d5eb12e55613e599fc45c9c99a6c4d840abc57a6c7f8bc8d4215f0b13e5799f2713f4594610793a857a58869578578af41d17275cc960a22eb30f645abc99a2e2acb313b3dabe4b2716645c1ed579e8ca8b57c2c12ac122e660f7251173345d5e9b6489113e5189ea855e27e8390767a851622caf4d9645993e33d1625c4babe16b9097598b30fe8b578164eaaf22d36c95ab5c2edf230c57c5d9210a40aec8f8818babd721966196a971338f864a74ab32e2eaf24a1273f5a8c923ec112e1bd02af16698cfe2ebb468bd2cc999868b9fc1231f6187a8bbaba045da462ef916a24d5e47c328d7175d815e8137cccb5177174dae41fc40a6e2e2342eeaf1730d66c9a8897abc5eccc5ea665acfc9985cad67f052665a8c32ce5e8396b9fa2e15eb95ed2e16bf)))
(br 102
(k 9 15 0x35ccf1ae7b3fc28c7b06f5dbfe0a41d9325192284c91167f6bd04fb0cf49a3e09eb3d175f508a0a2c7b42d5eb519215e67a863a2bd1f15650c76823258635c9eabd1f41c56a0e44c756a12f1d7dd2441cfb33d722e5410de50957253ec25d12b5598224b982a2c48aacfb15645912b56b91311632e665a8ab116a13ec57ad6273d0ab34c35c6544a8516618b335d6a284b335df71da4af42f4a17f8649feb34b8976588f698b519659c14c912e83b4d5e22c5c91d52d66b5047ae5162848b59c149c95a23d72d367cac44d766985ea5cc32edf625c9190ebb0bb1fe92fb0f52d5769f2464ad2364abd662ec59a1c2ae4648ca2a25a69f16611640cf646af65864abc13f2357b2c3d4fe22c7f648a127c2f4fe895aacc112b31125b5a87aa2d92193497da8c5e923578b348cc97aaadaf1723e5d8c9578c32d59e1165ac1c8fabc27b0757b4c698935ab3d723d48296b071179e91730d9241d6a5060aaf16acf598ab0af519175988d17a915589722e7f2aca30fe45d6614685235723eabd922adf73d15e2bd2915f4f458a37d851ae43facc18572afa0c15aef904951ec9579073e4949417cc1489a0e47b25ea1eb0512e1ea7f559f6b111d7d8935aa24a49264955e1624a913171024492b257ab25662f4c91f63ecb544c74498c92d44a5393eac55e4e43ebe57b050b15583facc8bac592f56b883a470512648aac294f21e49744bec5292214afb0ff2325d12b5659294e4598fb448572bc7f648fb9c92f33c95abe163260f2524a648a7d765248ccf22655a167dcfd2b9cc149584ea043ed164eaf51209bace57571434acd2cbac8cb9487da24771e42bb4b45956659f67f2ba8b86b1fdf669a4c7542c7)
(k 9 15 0x172a314258b1c5d91765865c5d733d0af33c8f28d7265af4588531dd2b3d52a4ae0a4151a3e4284af53997179e92b0a37ac7ccb5e84694682be43e60ac711d63ac458b2c67857b1d1f45cda468cf41e3ac506d1f4cf578f52bc57c1df2196af8bae4578c3678cb2be2e2bccb08b97cf2694158eada2a44284c53254e578448f251c7c57cad3e1fe972324ad5e83b14cb5e8fb15ea70914f9fe57b2e2e41c4148f41d8aaf1ea2045da1ca357a9df21eabd15e4651f2b15e2b60a2bc57ab68b073ec204893e5ea57a9c5595e43a0a2473958b2d8e9d09f7c87da7c20a8f57b1d5a10757be57245c82849ac55ec714612b3eabe0af95382be0ec765ad48f84baf4c78389f31df60ab838a37db1c475f69f628ff1f2cf5c8f504598e95b3e16162852862e26a9f8fd743e4de1423ebe59e13b174fcf43186f8b8c33d53e26a6b4ac5886f4ad24f563c754ec1))))))))
(br 124
(br 123
(br 107
(br 130
(k 8 14 0xcd49d2d0a762ce52315a6297231440942af244c153c55210a7b49fad12523465a91a43070bf30dfa6698e17ed1918fd21693b0e433117a484c14a8bf2f4c1508c1628cd5c848c54fd0c92455f512422e4c55193a66d04fa314c1131a7a8226cabb59bc2e582668b97ea044e9822a2ad2e59a2f4bf156b97ea4d320c54e94648c55211925e8a35c898a758afd0957e9724ad8ac15395b5ac3f4c5adb249098a1fa919ea629d30586244bf13d5c95b5fbf428d1a5ea522e453d4425d4e5cbf67ac168c7c9589934447ea24da169196939038a46a31f2a285ca58247c1fd32609229b02e69e9394c2d9b0d18e07585b1c858ea30abc6397b394889b127a0a7617a79a3abca3b1e4209b568c730c81afce29108b6187f5e98ea11863e94208357a045198ea162ce4559030dea16187120ea15e90b5fc853b25)
(br 100
(k 7 11 0x152cb9a8c33465b1f2429692d95c2c30499b366a07d2e6833d9084c55a6f0cb54b0c5f8c756b465b07242334a0c867a15ecd1a339283219a82fe6ac302be4f3d5098b41146d17ec4c22ebe49d8617e23c5cabd173da09030c54f4c6a7282c38f8cb2e4a795c5414ec117e57b345594e29ccb5495efd958cd15262ce49bbf63e15e65851aa63f418a8c315331156578c312e269c553413465b0d)
(br 95
(k 8 13 0x3166ac11369ab3424a91122a1345372d020e86275373b4ae4b21047e8268cd58266898a64c313ad118e26d3b25969412572590c1c9695d2bb411a2fd282cd05b48cb63e2a2a5b04265417eb36570d09dcd6ba4a49aa4ca0929285a27ba587b0c335908505575d050a76634b7e87ed2c3f5263d9353f5574166c4c4a6a20777e87b3458f294969630c508a16383ba853a18f4b2b30348c9410317b4193c7792a56a54eb465b0b25613ba48c5ad88d5cc7c4994627ca13d9353155713a091309da0c7d862b4a507d316829d2e426cc613663518ab6384da0449956c74ea84558d616e8617a712853618f2d85a464b15)
(k 9 13 0x4886f334e30d090a2c48a6290a6596ad12a568549134112a9186af49e8a942e6286b0cd102b5524ec96424d4638bd57553251399598efd858575824f4ad90cd4518bd2e51610ca322d4e2f4c168bf6262b32518653ca965c7c495522a4975e89b2a58632d8f070a3618bd30c56b1e4b1509b25c9333d7a2a5865786183bd64de49c953163c2e5aa102a6bb31a69fa335219a854cac4fc7c668cb54cc423f515489b11f28cd59a7ea461a0c52e5526698e6f859250a961a4249ca992c1c388c748831e9e7119653d86919ac344955f0b9682e67e334c52b6939bd3f1f04f92554b0cbd31e5a4ad2790c1c998fd334b3a9eaf9585b0712e5529128e3f0d18a23d1f5489d3348f88bafaa44e98ec50578ee45c9ebefd3793f1522457a2459b2715efd4984e952c327ec710a4e952c53366b13a0aac0b19433d6098a68a6e3e3164a1ac579ec608bd3166692a6c9698e314c7a08c792aae0e27ca72bc3054e28460b155e7b03ecf4d16087b50a8c5e99a6289fb1cc59a84eaba5eaa64aab898c52e4578c551957130f6558ab27c638f8bd2e4c595a9c26cab488a35c82b49b3f946a1628a1156ad63c962b23))))
(br 104
(br 97
(k 8 11 0x19653c3cc910b8690d8789ec7c8f9970d648bf1f482af68a911272b66b12e9b8f881a6d0b5f9076389712f0712e9b5dcb432cbf96850b262626d1b20a24485649354b57f5b1439686f82853a4592bb8fbf45ea3e18abd40d7e40c538a77ec7d9222e85a1ea717e07b87cd63efd5088ba16bf286938bf85c1c25d76358974d91b2069b5fc7e5a9d1139a92986889a847ec7e1e4343785d85d215373dacc7e0ac1)
(k 9 15 0x5ac1c40c81ad4c92be3f52a27afd53c163e2342b65a973242f94eb583aec25cfd0fd50a757e11f46c8c4e9fa24442d269d96afc47d45488917ec15769b1695a8b58685ac354e16b454b60e12d85a1e0c32d0be47d461ab56585ac7ca2aba9ea8f2911a42d035ac940c7375751a5456b0d10b9283fad49d8387f12e3092520cfeb586cb44dc7f42e5a2864da172d4ecc57ea5091a0e8d5d82af059890f86aedfa08d3f60b1f434cf1039593d3f63e282932821b51b3b86afd8247c49a066790b658cf10e49aeccb8394d8fca44d9034699e20e9317e2351f0347d7642c81a6d9725042cc2935f89347d762535d14b94d44cf282bb9d88fa575165c356ab928aa594543d4e5150f52cfe0c12f5470f24e8d9290d615a831ad2215a4f1fcfb35a589aa527d518488fb354fad59e21e4a4fd0b68d8d73550b04215160912964a33e534b499370ff4b43d96b5638539366f0ee304fd5c8c1514fd4da7c21e6a3f41bd4e27c9d3ba448f8b4aba7747e6a8746c3c11a6f538234dea727d7209f35d2d0f438872368fa7c4fc8d36b50ee26a43e628fa750e0fd4c61e8710e23e7726a98b2cde9153b25761fa93182a288fcd5faa30a12e5460a53089b28e3f354a5821d4106499f66a614a56a24c5051b42d267d17a9b4ed747e852a4d3a20c2966a286529360850e4a948a1434a519e7d9aa4d6b4b1317e886b0413a7746d140ee8d98bf52224c1a493aead4fd127454daed7f13))
(br 101
(br 137
(k 8 12 0x4345cbf47eb1c6686f6389599a6396e822a4628fec718a9aabe96ab0ad908a111f8ac3457ae68208992a44234fa868a95cd045799e435253fa8696b51fa909215a898d159a31cb50509f49163c542d53648972bb095579565cb36821fc3ea351511a18f253fad45066a23662cd13531d4298bf696bf055d4f37abe915384554e47c35215a86f23d5245409195c353d3f543390a131683350a19ec855ec9122314a9a093d3185aa842854186aa6522342bea145abe42122a722c428a17e88d48b1c18f415591acd14d9099a7e8adaeaa6630f)
(k 9 16 0x4dc5499b054b49ea5a11a56aa52d336630f28a9e93330e632121e43c4849ebf50264c155e152ad0a19c952c5163508fd408fd4acf58641494bf4416772114290a1e1534f4ee83155c88bc8496a44fd25a4153618d176190f3f5055caa6622ac5052b3d25aa8ac221e819eab48784ed2f418a84d9534182ae42ac96afe2e2a463878ad15aa982cc59b1f0a15785faec4c97250abc5cb4e422fc63a845cb4e2a216af18663aac8ba1645c50d770b9686140c2e51abb9086d216c78aafc2fcbb9891740c24d7f215cb4d2225aa12945062a90ae45ca42484915584dd16cf50b0c4164234eba33c67b0ca596cc55214b10b30a04fa18542af12250881216912844dd42a967b0c81a96ae84d9a71742e8a11b418a84398469c5642b95ac944de5a8f84b541549c44c897096798792d5f9474684b5aa44a38cf9aa845450f549fa15a2ca465a5456a81141548fd50840d05221856ac9099a886997f51308fd4b5024e5151162fcc32d1a65f8f22fcca29d1b51488914f45f863578bf63985421856aa52a212945c3c8797f418a9337e9291431522b4108b94a3e95d456ab99d8a913654ae458d37548a908f6997e23d6ab9a89844b4d3416a212b55ae425cba1fc8f2587f4991f58cdea9a09c42e43e972b51863892b5caa6821734145c5aab32ba8a045061e699415f84790eb95a89787f1de1e31c775fca51fb18a92ac2943fab47196b0c87a5e18e3e95ad6b291668a1069c3d4b2d17611e52afcbb96a444b54a5c8bf31d42fd19243c4bb3c8f5c8129999be0a50b3d3633d0f61aa40de47ae5a62a60a0eeab2a43fab61e504c3137175fb36630d))
(br 98
(k 9 16 0x3f469aa42ec454a13054ed322abf9da9453a56284813057eaf21e3060a414c95d9334dc22a8b1dc60952a12169ea7151549832b69ae42f440abca18a9317e84dd3621f4f53a8552c31fa4e9156095e3f50f046a9e1ea50a76494182c9c4da0a8790f415fb311828aa4650531878c1262fd828a73f592b95d9412850f3246490f50a7413386aae82435921073187826eb3410ef3182aa441850cf60a878b949c3f95b51d668315040cc61e0a15793a5dcf4549773182bf5871f1a65f9253c892b0cafa0a624d42ae3f0d5482ed5f3d15e93cd42ee770d60c1c17ea307d5f8555da745c93661aa42a55615255a1e8726cb95d87d63a140a937b0cb9558a32757ebd17217645a061e1c4419366f2e55622a9d5f89d082a928a8164abe821931f0bb5597efd0fd558c364aa431cbb30e1e135878fda0b0c44b1d5645cc364a16622bcc715e8799e63a746398631e4a43ccf10ec786aa457855d05468799e0c69d1360ab3b31a8d7e2832548d8f1511f9ea72506624f5414c57e17f3163bf54214e419770f2845393548d8eab26a454a51f63e26d424ac4554b574fb3557afd8313)
(br 95
(br 137
(k 9 14 0x90abc136b990902b51313e95a9d2525052986b04558949f55e495314e89aa62a1275fa07d50e4a2be1a8105ed0e4a24cb49fe1a91094a4a7f49892b3cf6a15a8576527d2844d50b948a53fc35834b14392a6228646c9531488286960f685a86bb2515e5090baec356a0f62eaa1a58a1aecf40fea10b59aabe964a6bb0d608539873d49413b3d509735d9082ae3e2acc12baa350cf460a6a1427d246830d23e1869d282a350cc5fa6108f92a624f52514149cc52223f251270d5a8b91023d8ef0d608772829319214e7746927310b9a093657d1b1f9088fcf50d07753a83317eaec5593626d6a294b95d89f608274b54d90d488fa5cd04b614f48c34b91724087d608b5495234b16a6089f98e4fc352221b353f4fa5cd05264ac28d5a0fac12461ac7578519f426d6a892e4485865aa4a3f49f93e9ba0a457a13685a8c4d96a4ea042d5032b10b3789113b52cb6859f5265053555b1c26d6a60a7c304fa519861827d16aa53d8c128c9d4d98d431511b30e6a45423e71b0cd55a585414a5724a4409228b9353f6828f0af6095da09f43f9fa11a9945d82a0c7e7a0559367d45d8242cfd48cf43f93642c9b48ca45a47d60cd43f8498ee4dd3f1b4adfa46d3741868fd07f27492308bb45cc3489dc2aeab27cb9a0a4e62cd)
(k 9 14 0xc153cf41f67a5aaa2969215068aaf13d948a196a42c315a23ec39eb3466a8a2d4488859f5834516acd94829e7b4590ae44f545504c3488a150448542c34e99b311724ec6394b2ed23319684094138a745c902b515e358af3ea4449cc68a0fb451773190c9452cbb04dd052b57c552226f5115e49d056a1415d8914dc7d2b10639877488772bcdb29608af3f425a5ea24c226c30a247b5088da175940ad47e8839693f8a89695f4b4569e9161892abc418529864a9114229c8124aa1528a15057211a4da172513ea748c5431c59489420c6834082352250cb4b8c544893730d454a4a420542a0c54528c616d3e4ad03515cad48f93551e529583e94e5ad44ae96b2914f15528408b546c7c8acac2547d4994a2d46d46ca572c19d8a5117a8e048b8a561a5c4daec136bb4c8934b52246c935c83992e9115d9b98542fd9888fb0426a7f1f53209f30cb5124acbd14f698fe4dcb52226296c5c4dc6e925f1562d5262f45aa4cab7e8ad294ab3f840986a5698a52d4bd4dcdc52c57c2c4c94a2456b3b94818d4a2056b3b42e5a05b5acee3e5049912234d02b595a0c6085a55ec14c69e25296a443bcc5860ef318b895b4c9b3f47eaacafa0a5446e6e3067a47c4ccac95c5c9ba56b5a88b50fac10ee49a46521225ac7d2b093489031b34e822829398ae59b0d))
(k 9 16 0x2a4cd15e3350644d26b508b1ae5a1ec5490da8a0d5e486261c438c353166b1c87846956914864a14a17d254889193a632d21e4b956cd485322632153890c4ccd5aaec92a4e19e8794982a443bcc59a43d270912a60b1fa884ea849bc9464cf6421524dd4426e3e2a441a461a24aa950d6450a86284d72719a5d90b2ed533196b0c5485eaa68287860cf5153f5423f5921faa11fb1f0d64d9429f5a88f2bc8f95e6f23e9f11e1226f122a78f88f1fa1bebea798c3c988a92349ebf6460de4988f578938fc9e82ab11fa088f94847a4ca0c7e4a90ad49e99a11b3d908539173d8a847e7b217eb25764850f25694a422864ab56791f1170f4945ec1443e7a82b0482a9a92ad48792114b45c956a42c5499a8b28a2a6429b82b3c48429d1b454964614598a428d8789eb0446c84cd82829e7b21648a6ca52111e8fc956abb0c193a4616a66a3ca1948932a442b36624f64240cbd20650ad4538a167c864ad3838c12d45a93330494ad4fd454de878a94fa8450552bd0c97e95103b9bd5741549412d460c15371f11f5489da3c379439789b44d074988941c37a6e3f415a91f2630b3f5924bd1b16a92c1c2d59b1f8290708da7a272908d0ef5d54853a35fb311519e9519483ba34a9a0c7e1ebb1522848da57515a8a8c1d13878cd04dd3e52c182b3c3b92f4ccae887a88818acec45a2e2a4cd99a6e9e08b50a941dd4e4596a931335096b259b82d526c1127513352583824d9a7ecc4a88a119a489fa93b287729eaf4f2a33b95b4e1ab9))))))
(br 99
(br 98
(br 122
(k 8 12 0xd346caec3d13053a86370d21e989414c45fa27194087d97f1b0872fe630f688fb0818cc0c416621bca5206330f20a4154e465057d9193457f1ba893726f0f105a78a1539f69bc6c1f653c6d422ac20e8f0f68c4e729d0cb20ca38ca1e938419970f10686c64c22ac51c6408141d463298c3e2e0814c60b0f08182b4d4e04fa1ea31b0a15195143c3df6a908bcdd338c89a8932a841916871068994e93a394d40c661e26f0f44ca6c64a693b059394d22653a741a2bf9b95b89cd47d889d15354ec6449843ce5425455d1f739528fb4bc559f71342c3636c1)
(k 9 15 0x65aa432e32fd1073f93721efb51859919455f70f4387ec646899653c3c53996d39788cc3c92c0c86b042861a929f7155fcec49453c54fd8c9454960e4eca17dc9c14ec1196a1182bf86830a0c47b2ca729a29c9d2fe8a21e97a0c4ee0aa72762769ebf8a92f7ea04458a553a4e7ea84419454697e414bf53b06322a432da6494813c97f450b6d151a5fa1a82b060eaf1f62bcfb1a2ab17a34526bf112509a3394e8fb1f657a855217f2f2327d8935fd1c2be0a508a6d3d567d97f2960931344989a215f414c4d1a2a74285f60209beca93a094a106ab32ca757aa45294126ad11f44592653a96760a324cfb41116a757b061e15e3ecbd272830d1022bca5509a3390459775746e5e197451a3659b850d1e4f1914e42d565f865c64bf0ab2fd262fd42d1438bf0c2a152cc5fa1562acbf4999618499204fa2ac2b4bf2d9168157d04494fb5495a2757e1543f90620c8d3790325196a715a8b5789d9854aa114a28cab3e88d0a545a8446a4eab14afba794f29446abc558cf49883579f63207149a94af11a4649dd05267d5fb062b1324a306321199ab057e8291312551856a84c189c8c56c14898a0abca192afc3088354822d4e44d5e8d15e8310b57afd0229aaf22c34a754220c20d5e7d142a760c644297a658bd32d5221502215824fc20c14a78ad9fa1ca313a9f946bf50bee2a26268c4c89aac94830c4e62bf050cc4bf0a198b46270526240c68a2f4b9b88352450951455073b2a28aa968b9784982dc4d3745a84ab93c65fad7))
(br 138
(br 134
(k 8 13 0x12f25f4f32c14f5cd267d608a729e7f5090b48afc659f651846542cb9783f97130a843fa444994ec15fa9443c29d2243c106cf43cfd42fbacb0c0b6a79c65a2249da9e7159885a457e0e2a915a5fa4596cd0a12bc57c8e5e0892b516a13061e48c56c3d961830f089106cf1fd433f7d8992bc5a87d2bcc215eb515657a36613fa844d4fe85a44296a0a4cfa143413ecfec15fc4c2f4cda09170fb66c8ea26489f95e126712259b4112d8b8cd91d45520ad65c8c9fa9eab065ab68e214bda787f9fbec4492657b242bcfe85afd2207d8ca4c8ca9c2267d49afd82d7)
(k 9 13 0x4fd12d72fc48dae9f9419382fd3aa132c25f058588d65abec2ad069d3d86414a36b89128e4e4fc4494e1f4ff278991335d7e4d4d749c94a6a2764e9fc4cbd1aecb56bec9fa160cf2fd22bd0a69533f898899469108948a764ea17d92d2fcd344c34d0b50abd961f6a911a5e95221d3aa1192274559528750d3c2bd521f67f488c90ab3ed0e51a853aad1424e891156a115a509fc568ab508fb2ace29da18a5abc388af50a7616bf6bc94106a189894a5ac32521469d30453a2e77138792d274bb25a5eab41f53aa1082d7d8652a9e4e284908a197a944688d50abd9618250d3c4ebec3e96a53a4b2f0264ada9ec13ea4c3e87350a9e76af14218256ced4a53d5e05b60a4caf3e8a10e240942af18250a945789da4d821271b16eae7d97c4d7e11ea50dea9182494939bd52529c497a5a6089f45a8422641abcbf609f450851c8d271972fa88a14584cd1acb1922f4a94188150ced5e214a512e419f67d60a9c5490224d0317eaf17ec13e8832ac2953e2972fa79ac25c83ac94a5d035cecaba79f6bf38851e266f25e4be9f6d12645946439a4519253ec559274f5f9f5429d15a508899ac872fd3a1034ed04921464b5f759295523f48b142a0a74c224ea32fc539972fa8a25af19))
(br 103
(k 8 14 0x5a8c313754c4d431b226116a16199b0f087a64a92d490a5aa157850c858666849d5e81d4420d5e61cb45784ea04832629161c840f27b1869da0e1e4856acd56c1c8c8465428787816c5b552175a68cd65428715a46543058d8a3a9cb31522734759a845995a15298cd51950c3e2622496aa41533113754c6e5aad66bec44cc38783dc150f3ed0213187a429d23293a42c15388cc3c1870f3ed023ed232d20a4c61e7db34106c34e94e29d23215684dd4e49e270f24a4591934c83c2d867dcb49389d40d278ca5ac1034ecac3878c349566165a5a2e0e30e2656d3b53c8542f520e15a20d3b1921e7da1ca307da455a24f2d50c158641d0514e2ce5b0f7a859a6eb541450bed1926a16687232839d9eb0f09d8ca0a5abf626d1)
(br 133
(br 95
(k 8 15 0x69925498fb41ccb5d9122ec71345254ecb44e9972113250bf43f8d14953a46c495772d4868e4650d243259785a8d196c650d10796a43254985acdc8cc3c5a9a32d484494fb3465a90d1cf65b42d6370d25a90c9481b44fb43cec243079294713a5a94f3b8c92d86abc1fc9345e965567e27f2114b4ea7f317ec4c13ca5a44612764a4c50d45cd17e8495273781b5c468af2acfa5e9254dc546325155d98c3c8c8d19b89192c0d3a11b68cd582244698de9d182156751acbb488ab21c6f4ec5c4b97625d3a284a592e43a75a6fb04dd27032ed221438194750d765d4eb465af51f6137969f6917a91b2461a4b4bd11238a4ccb17a2449d7a9971707d1c53a4488965bee62cd)
(k 9 15 0x334af0c14c65e44ccd9bbf44bcab83dc9696af9086698649d1330d425e94b0ea4e94e6f57c855b071862b421d1ea19385092d56896a24ad51cc428e5a4b58719025c871322b8de7796cc55acd87bec13b3741c9a89d8cbeea20f622ca348cdd07146fb9683f84ecc61efb66869861cb6673727e13a8728e1efb41d135088f12737907a5abc89826a26c98ba4b2f117adc3d664bc1bcd30973797c6c8c87dab64ecc456ea24e983195193182c3d4ef5242669ea3d5134790757882bd498a4a8cc849895e11ea97ab4e5e12d44cc457c6424cf282896a4456893549573166bd61ecb15a7a890cb542494cd0ad92c859220ea124e4965a90ab60a7d85493b1941450bf51e242a122615b2590b2493856d1e4b0522e29c52e4a9d90c655e3d53115532d42989053264a32c4ba9e332115545a6286bf65ed70436767acbe6e0b397a4e1224ecdd872516665a6ef524a8c8ad82b5e0635c9b89aaae7e4165e98c4dfa274c313a224224bea396bec9888d11a9d9c84dd468926e9d96bd61ed1))
(br 93
(k 9 15 0x15f24ebd1323ec8954898c3c92cb4fb0a8cc61f0d528fb0fd43d130d66acc92887a069d4842764c69e9d38cb453bf6321232d3f61a4648cc6c8cc844e93152bf62644c265fb0d66afc909fa49487a422430f17f31969fb1907144d3187c354a43d0d66b2c929f620e7d996914854a48496bed8616b0f045ca59721898cb26a96a1e4c64293c1c43e6a93c4c4c55138996fb66ab4839f60691dccb87a444c8bf4ebf62613a8540c7dcb4fd61b4459a260c9a79a2b32a2152669c44c529a7aa29156882d7d4e275a2fb1a24d44b6628687f1c5f75148afe3641c68acccb0914a62ebf819072cc4690548a9c27e2ecb15111a274e3438bafe4215a3448f242a7126bf4e9c444d661857e24596688914854e8d11e599962754ea91a2275055390533597331f61f61c51e9d6886f21c5f5988d2744b5214c4e2915f90d19246cc519414bf08d48c854e046cc6429120a484f2a965d461ef5)
(k 9 17 0x1252bcc333450bec26f0f4651e3344b90655c860e46505236cd7d90f08b9ba3c43cd396927176430721e51a0afb50bd43ed4a40d0761820d570f7ab440f5495572183835c96064842ae433526f2d0bd90c9632d723232c6b83a1a6b886b4c8cc3dea097d45ea4e9831903049d8cd6c274c18cbedeb0f518305a2c320eaf09ca844352243553513448cb063613b3134cfb93bd60a1970726e4dcd383a3215a544af5eaa4c120e4bece3ea6250a760af590a9c579864854a668912bc4866ac33355a22698c3c96ab443e2629f1b12da3c3d86a17d8af262cd3ec6095b2855f19232909198dc4d7e12390c4d314945fa9614b38a95fb196b8bf25e5fc4c21d8648843c4c5fa96760bf52c665b0f05fc65255298628cbf6bc0da223c8dafcaf121558b32bd1a35ca1548b329eab939a66f1063d8a1618379f6871ec6b91320d42c35495e45d19414fb5997e69d1c4de064860e486273516634d7e3ecbf4b5a2a57a84bcbf899f62447da0a9d20a97aa5eb1b15e528fb51861c360a0f73b2bd7e1c468a352716a1f583191f665aa6270f054c4d5a152ad7ac842fe3235ca32fe1afd538cd07157a2666c3c909134854a1134361e82ced5f0725a4ddfa3f50f8693b8382367d60c650d578fd668a5abaa14c51948498a331b89afc25e5fc35318799a3349116a8b48626cb2262fe1a2bcbf25efd8cb5c32ca71139092581a36bf48890b2d25105435a6a754889c6d2d13741e5b2150bd42fc5fb5e322322947d5a97f138db452729))))))
(br 105
(br 131
(k 9 16 0x46454b1443a0a0af32eda9eca459d5260c668ab926e2f6662bca194b0c53891ae4cb2f5762ed3a32d5154cc462853cc57629d82f508f4c57632e52cd19e33cc52fd8617667afc4f5762d59eb924a46502c5a2854923257a84a9727aca59b0307d8a92d51e1ec9357c2c29aa92d51e16a8f132af66aec609525a99acf5c8a927416b493d5f72f0c17ac142e60a4e8a1292509eafb60cf54e282989c45793d53a044ad4f5114e5455e15f414c438895abcf553d453a5eaa40a1529eb3d53b058b2710b2b2cf6189292599a46bb33c275866089567a85ea2ec38a1a5090d5dabd96334f515e285257a848a5d862bcb566c2c206c3206f550b3c48843c5c49a766243cfb2d44aa1a55e6317668fb3049294787a46997aaed7f2d13253a4a5552a3e8952bcbd40ca1618af6689d0994ea4cbd2ca67a7a4ea866229cbb14e2a42fe5a9ea9577311315db359619a50abc578912d57e9327a3355e1175fb2e62bb10b5794d4f542a727a152bd9885496b4d4f542cf5c8bf1863e95e28eaf5097e9d1722640b3474cb2cb95782d6929b68e91a657ebb0bf2ed3a1bc60c9cbb9ea9c1554cb34bb4d89b5c86b538a3c0c5f95f4b50b3deb21)
(br 95
(k 9 16 0x1452172d1175d91785c84449421b57229eb92862f1525a22e9d908bb7e843cfa50c5440d828aa433d0bb275325a9822d5432d12d4e824d769929dfb315284092e0fa8153c5459e8e9d84caed03a7c3c3e90b2ecc540c5d5e33cbb1212849099e5da069ab510f21e7d4994222f3d81b040da5ed9e5e51e1e16a579f4bd10e539b69f1521e9b96a26e9329c81b3c97aee9e10ebb8bbf5724ad0f0fd9585ec852d85c5c90850a765a4b862a169d81cdd8719117a8951137a8ced8226f0b16acf6685767729276c117667b361e4dccd0b5102295222d4a325d42c39ba2f0b16a3362ebb0a1618812d59acf968a72970b33c57aec48b0c45d7645d378599ecd186244cb2854f317e85c881578b550cbd0f18697049902b9182a543e76a70bd15e3fa869f178ac349792f8692f51e1609d4b850a5d8628d9b0b0a3a9ea548832ed6b1a249e87f0b687a3a559abb8b92f16a2f57266d1c6292d94c5e362844bae42d5426685acad73471425c99b178a88b93b3114f8a97a45c4ad1e5ac31354a56a60a2ab9018375a3a2e44cb67a8684ad1d1798b361efb23233e1a1433f1873785853cbe423ec9f09d438911429d334ee3058b378d86792585cbc618c1628a7a652513ac385cde0623260a5a6125b03262cd090a635d2590e21737619f6cf2a221d0360b142968e2b67da1d32bb15d2ed3a1973d262bb9091b3ec3f90ebb60a9e1ef5)
(k 9 17 0x9d23ca72164158a0c93160b2b53bd45d8abd3c4551b43abd4e2629b0bb7ea1a95abc49d823f455d730d4287f172fd5087ec652b57a9d8a1335d99a9f0a73ea32628911fb19a7abd9614ac525e50a2a0a337a7a4f54a851465aa864ea77dc5c2a29ed5c82d3c3b8aca1d3745ced4e13d9d885304950b954c169ea709b82ed3b3db9ab6870c35488114aa17e982951527e986ada8d4f196289ea5ec507722e16306324e5318d82669d4f53998aec4e8fa86b052a24462a7498aa44e58a86b060a152b9236c31514e53a4bd52c52363163286b049dc866e15290ae4143394e8a341552c52728590555b048289521e622bb3190aeeb6a77a898a9cb92bccd1764f52153972176629e4629764854e9557c640eebb3155e27a912a49ec854ef5658c332c50986182a3152877ab143b8a693b3143512514c1086a1e76b930e3213b60a944a9278a982c39e8c524450a326184acf5769d12a21b59438276a2c597aa449ca8cbe32c17aa9df70f060bf50f538a8c5656544c12d411642a1d4efd1365ab366e20453d4415ea726d3a26d7aa924e2bc43ae69e4ec57a044ea854f1509b1279ea9d72c1057cbc6088740ced4e9bbf429d5e1fa9ba6c43d828a8857ea9d724aca715954cdd870d629214640b5a2eba61c8542bd242b912150890a855e143215ccac25e4286a6c6084eb144f60ac185a4209d629828b87a9dea02d66ec3868b58ca8405ad65428725505618608875aa4c60831a1d6aa11314baf57266c6c095a1e8eb55092b16b3f16aa141572093b0ccc183474bcad9b15043b0d421427aa1d7211945a1c9eb0cf553c3df6cf)))
(br 102
(br 107
(k 9 16 0x7ac1415f2b5fc344164f1315a7a93d4c4f5938bf2b45fbd60620615eab15ec990c1c15eab7ac5e669d1562acaf8984c536c92ae2e3d432cfe4da660a02bca3a8c35328bafc86b244fcaf22573057e8569721f5662e5470520a0ada0c4c7ac153aab938504995fa4c3784cbd57e264ad828ad13337bd53a2f42467abf44a6c3fa0acb81c7c172c94148bc855e27a242b964abe661373fb249715a5c9ea8faac82a7a255eaaf938489bcb93d45c857cb5eac913da789b8bafe070b11f4842652d8fa43035f9271ea869728b829f6cf0fb518975e88122741598829f4828579c52164a2c326668b81e50248d248195ecba0c7c32d163255f1307f65bed5a2bc649568b45d3309345855c9d5f130a391a0a25ca3055cfcc12bcfa2bcde93a0c7c2ad1633d2e24e9351bed721832d07f91d0450526ab0a307f40abe82102af8bafc4cc8b4891724d8216c99916931721c55aafa0b245189128c499fe7e22c67b04b0cfc304ff4f99bee1b15)
(br 95
(br 133
(k 8 12 0x3f52d1638f895abe0e41d8644e2f210fd40ec228d2240ea28922a2368a9b6a25850248857c1c2beab1390ab4908bb22a90a2eaf89a0e7dae48ba0e659fa8d81c6ba10e931de7e0ae4c9c49f8a33b966899688121c449dcbd32e2efb87cc48b85ed2dfa4d52d0919689b25ea3370a39bcc6370d25a9491f4dd298b9471864ccdc948a398c5e3612212efb60cb44e992126409d49d185322d69927efb156519771748cc61ef5)
(k 9 17 0x56c0c87a371313540cc646d0348bd481a3652d3786a262623e967471226094f7ec361e9309b1371744d463d55e09ba4e263edea8d048a266a988895c9ea073a0aa28986a6e3625b411ea4ec8432c89c6e822ab214c48dd05325a80c295a3d0438a45f62ac55cc426556f5095a0bed3a0917dcc42ce957d9974144cd61e1873d2e44d6c6968b90feada8b2c468fe8d9371bc9930d174dbd606182af10daaa0a99172b510da8a62897ec7c868b944c46a6a86c6d038f94728f35031cd457bf61f0d121a3c4c3d6367e93544eae32cb91c4fd4b8a890343e6a7ed5c5c8e2912368792d3d6074143c7c4a5318788d1368112a659fe43074c881ae490c4c909215cc1c9aa364bd1f7ec356a21a968919ad1c0c68796846d2da0a634707f4c68e43c7e6b0f7d84c44dca5eb1b1eb0313d4c50d122f54d8890fe4d32c989ea71a8cb42e67a8fa622349b1fe2625c871224c9fc4c9229b09991865a4457ae4de8d7ac848986095f3d1966095f2986bf62ebb20609328e763d9773526ac3878b50b530e43030b55d8c39ac3e0e4fcbb3f49487acd642574c398c3c3b851cc66f1b899314d451c6c98a360a32ee3e94a6582fd86886d1c244c196a621664ecc66b0f7db3c5281c4c73d5692343ca8aec46abd720fd8fae49f8af3ea3e5988fae4cf4789865c5d0f0fe8983f92e5b23e87a4ce222ebb43d96ad09795a1e17651d45358f8cb8bae5f625e1f6811f5829b27e599fc3f61e2642e65eb53ed7643d1f32cfe2ec7f3f55e871fa2ccfe4c83fa045ca456a47d862870f7da5c4891246c2e6c6bb4d8a5ac7493fc5e1b15))
(k 9 16 0x60cf498a24578812261f0d04bc850f4e8af85c1c57a1e7d88fc3d030c99090f4eabe0ead21e45c9684bcb44dc1643070fb8f87da5d670f4e84f58298c3c29f0f59abe16f522e8f87743ca784f4e230a3c234deb3a0c9c64c5d5e0ab414c957c7c578777ec3c192af8b8a7c5c9715a8babe1eb38688f20a64acca88956091326703a090590c7c55848a6c59936af23e9791993170af5c87789891282b9478b910423572af15b96a4298c5d670f7a898ab4989224092760a544c63eb97d8918712452f2112125cc98b85292a7f43df65aacc43cfb2acb5488792d5025244ccc498c3d214b89757ab499a0a6496a23df613e2d51f23818af12ec18784f6067aa3448d1a64abc5789f2cdea8fa5cb590ae60ebb12e0f546c8d7620a22c1fd5a38a64b54baee0e1ea4087dcf50d3d5222266223ea91f68fc2c949dc8aacec63d4fb4f47d9dc3ed125dc5c3a92642c61cf5022d517276b1bec9eb0d12b396a5c569720ce96d044b89719d1b3144889cf50d8a88d1ea795da7e1e4b50f043ab63e839fc8fa0e7a89ea470747d2e132ad2e60a2b456c3427a814b86f46ae483a1a26b417aa661ebb57b2c2ee1e2ed032bd6a43c90ad44dc8a9474de36815aa1f0d59860a0d131770704595f3383c145852133921579518690f15f2183ad5724342cc2449bb06669b13645ae64224245ae64f0508398a4224246a657259c3dea1764bab4126979f84bd84c199860a5e3eb90671524da1ca88bd47d522f536975c823e71a3a6e1c52f514c55b1b1354c5154b816e5a7a8775d92e49cc55a03f99d2a22444a353a41d533159c3df6cf)))
(br 126
(br 107
(br 87
(k 8 13 0x2acbf14f85c142660a5f93a2428aa4f0553a8453e0a2428aa4f0553ae4455925f92714f1582b149088bcf495ae49c8819eb145397262d55921bc990bf4c93aa1968a1172915445990224d2a48572990b39e89749e56a782c7c27aa72e49ca82c56497e25f5d50497a57154e422ca09bc32542ab9ec9e0b1318a33e5a1fc3ea2651a4c4ba2651a9c40b15922569331485a457f0d0bf508a7b24fa1164c97e711294cc97a26998832fe9f15609f4a38bfa7a66b94992f20c7d0ab93c5c1172fab8fa1bc7d93d046086f22d475088340ccd8a40c6f264389726587d26ccb4b8b90b9458fa8141ccd9e2669b32c8992790cac49e57052760ba8199a0c41656304711cc5d9385d99a5d4f19)
(k 9 14 0x1870d26211398af453ae48ba2694a62c59ba848aa164dd1311398c9d8a25e3eab23e898970e28b8688ba3e4bd1350ce489d058ac905386b5cc5450b14cf1315e9864bd8a6599e1ac5099e875cccd1619e5397261c9c619315657a6583590e8b5cccd2e30cc533c61867a2d728713e30cb932e3e67c86071922a869158980fea786b2424ca1528a11ad7319998a124cb31421428b8ca7c04fa867b1313f0513e1f59f1945cdc648d11733d8289329c1ad728b8c9be4e105539731521628453ae41ae4e96b460b1f1159799e24c4ee5e0e6a4cae3ea707d5384c9a2935cb3e4e4bd1f0b945b3c529729f99c64a58cf2333352e770d4b8b6a9e6f27cbf0a13465a6489aa65173457e314b9172c30b99eb460b1f053cde68a6e3e2e53e1a31f5f8a79bc4f441d65371f27c95a6ebf4e882a7cbf628a927654ae59f1981b0432445696bf25b178694918262b451710624ca1608418c14bced728bccc5c88367a2e17e9d3166f030c153972156c511655ae51e454c54f860cdca767c9e3228f314545fb3ca098614331628bf67cfc829925084fc555727898b914ec530461cb44cd3629c27d822db4427d73339dc6424d8224d723054e05b9eb042db15a225d870509b8b8c56194e29c498a896d12b968b244c5a245c4ab453681afc24d725ad8a998c53262e25424e7764b15862e49d3142fd059fa4c2724bcfd274486b1dd3ac968aae3ea3))
(br 95
(k 9 16 0xb3d1c25d4e1c491b05771710f0cf60cdc67976d1060ca577178c91f24ccb1264be3e24da31b2330323286894a9e3e8788ca4e06c110e1f4a118248c354eaf08f9491b55caf978c125e9311a48d22af8685393229c43a941ed4e43a64c351244236aa1328d25632c11758c88d9e95743e6ad18faee9eb905398b172530f8c8cf28c39922af868b90629e5424f522af12e4e9720f24fcc295275a24d482cf468cb523598fb0c6790fa3a5a51c9729c5c90b48937378683466e53d741a29b30e36978f84640eeb98db45272f25a65c3c529225c8a790f1926ca7ae532236a72c60ef0f466a28dae5a31f5dcc433867659212431f4563647d150c550a2a4563f0f608cf24224d7268875489831f0934c982c510b9f9471a290a631f8d98442e6e8bd2c5e94f155189ea9cc5091285865aa829587b4ac97a56870cb2cd425c8a16299eae53c555e25ea399c14b578f8af59a1c32d3ea7086a630f2ba1833d4c6af1f5388d9574a91ab921a8fa364ea45a27712f4f6ae90c5d7713)
(br 103
(k 8 12 0x226b515e61c3c2ec25e5f3312e97c6e3212e4696b3b4c61e43cc12ec41893a9e0a29e1eaf11b3389099d764655eb589ae440c97a0629e668157847c29e771957a0c60c4e1e18220d5f4f4c42bd6653c9c3057226c8349d5e136a961c7c5195e60c4e0ac511323243d16b921e4351f4bb0d5241486a270f1215493b18a53ccd03195792143461821e669ba05731915f135ab2c87927196c3172b509511b3d5c98651c3c176969bc96a5d861773d938c50cb4baee63058f8bb019695276b2978f8a793b0c47ccb4b91a29c4689b4bc7d8211b3b4142d9272f5aae63229693a8c93aec304bd5186f5dc144f94e2cc59cec53af54607743a35770f146599393388327441a8d0e53ad626d1)
(k 9 15 0x2630f26c53a942561e22ec989abc57857acc11a779d85d57a9e1e0a3a8c8c57843947513054f1913d538236a260a1e9f0f8f8438ef1f45c11511b3d459833b87890a631b122c18fa9c4f61e2ad0f4c92311a48b2490922166852467a6f53864a473d8babe26b90b94c63e29caf89887a4ea70af93a2f1322e10ab953c7d562050d44c529024ec7c29d022061a45ca78fa26af64b1425e42a07195c85986491a324a38cced4eb98789520aa71053792e9b0a33b887598439354f5513bc3d3e15646cf43054698a7b0f12f9aa7ac9182204855186f25e5e2367b1923660c154eb98f87745c1dc8787c7c9189ec15238f846ced1f0ee4289f192778fa449ea3eb987a9e26d115e8ba1e21e4bc7c2370517651c663e1471f0a160c4e1ea75c8c913f190bb28c2757651b241c531146a14ec154f1f2268f8a30558cb318faed4f0f095c5c2854f278c820e3264a048c946324a59e92782a863e0c993d049ca5693a8626af6289d0ab5d94628d2f192364f5830511f4b99317166176978f8bb47e2617651c651313a4d5831f53c3da2c316a12b230978ca0b3144d7614f8caec9193f138b9312e44b94ec305496a8b53c4e1e29e53d7653a431913d5393d6289ec8d7713053cee7a17653a56323153d27a8cc56270f1429e889a8428e439f5433d3f832627175d9054f46488782a32811138b843cf586a1628972d44650248a344653d40a4248b2482a2629491a467aa153c7d5ecb))))
(br 129
(br 107
(k 9 16 0x3248fa52bf0718fc1451c6413aa162992216f54960b3909530864d2d052fce233c37a6651a754233c2fccf32d5a50cf48297e65bd426ccb8f99e52cbf85c95232d12299862a6ccb8f8c909b64a8c2453685afe4a1734f4cca38cc54958c9554b98f8a12fe7a2fccf32dea17293106cf1069d8c88f9bc82a0c6793aa122a4eb2485afe4b2112d7a833d969bd3419ecb99cb63215f0b3145855950c564a09d33d42c32e40ff258aa3ec94383d53aa10cb33c8f99ec350cb52a22b2519f1947d4632464abc568bd3264a7a9fc23ea15e919494ad64a4c7a94226625e3ea161826c835794b2564a749292532cb98cb3e42a9119485661ea8ca2c7b1ea835797e15e5fc2d1502664251a845192ed196895146f56488d28268a6d0b5f8f50f5858f54da645c946d182c7c8293d48499a429b28e3e1c4519f44bae41766683579214544d8b935ccd3e14f8a9f49909e96eae518da4ae5ad15fc652626c4d94642d7ea109f2fc9a2fcfa4f4bf17e7152c645181c63f214652e26d0b8288fcfd425fbd425ca39688728e322172d27a96c657ed14e91f3d4d111f85a4251a8468afc7a98668c14115519f451a8692242a12fce209d36d3cd115e51ccd0620a8d26690cf57319678a30de4f84dccd5e51c8c2669b27caf9e84cd3e4cd9e8351c6422d3e5788fb4547051172d9353693747d1751afd8ac1)
(br 122
(k 9 14 0x47c12f1f59c3c4853647d0f485530725a62b2c48e7a1371f908d1282489a22e4d1a1a3c4c821e2e95182b94bacccb878c127a60c8cc90b9255830f18625cc226c8fa55826883fa1e993045592e919ecb487956264659729f1670f12a5cc7d2f2183aec28c7f8f90f5988f12e87acd3a45d076286292a4857230c9918491478c911a992426f4dc7c26e7a48d0f4b52a11ab926e43071721fc4ac3cc2255820b9a0c9c235325cd1e42b35d91713d4862e41448cf44f68f2187aec41552c565abc2861647e4247c8fa9e4b62f0b4891741cc529e8d86f45d371f23e5462ea7c2d3a23f41344a09251174d90f2d68a7441c50e7b17087a1c7d33211a2494d1839292473d243438b8389413452b2d287218fa45762831928268a6c1a2ab388d14da748b923485179e8b90e24d92d43a563ebb0999a91f45d378cb1429f379a9378c824e6ed123e9bc5e5b0b60afc858914843160a8ca428395896a430f8388ca1e81296466572121e1ed2b96893a332b90a856617246533212459647ccb0cb90c644b521839661a32d28f2165c3c489a305107488912869dc853213b2d68afd764645d84b946a1359194146f1f496a329941c7c2ec62a2c8387c1c4653268afd82cf)
(k 9 14 0x1171731f30c93a2e49c6490f28d42c38fabc30e0a25641966af30632cf0619731f5d8415764156b1f10525cc18f966c308f232975aae59ed11195d89f12e25e32c3879192a446516b504bd1e3211996a5e3e12f1f1474392f195ab0d9e2d45d98b1729e2ccc5a28a7d1e1e53e2f19096a859e6282559f2d8c8a106350a467a25a9519d1715687a7c7d5ecb10b5a85c90b4555f2f0d185cdc8595e1734f5dc5e4a2a248aecc124a9aa2ab51355ab0e3e2ec24da210f0b5acdc09da7aee2eaf17647ca7aee2a2174545440ab56a14f8aa349b90f4de9e8bcf582b923e4548ba6f0b0c25cc7caba9e4bb3d6ac38cafc628d12e51f12662b0424b3b49a3e62abd7e25a972d487a422bd0f9e857c855a6891f5fa7454b15862e496890b2e1ec31861168d2fd3d5cb0461845d15355cad4599962854b5a841a2d3b06096a839dd2c20e66a5b2e32276ad116c528a9eae44f542464c5a2b2e1eaf678b910f15ec50978ca462ce1eb99eb048c8b99a9231965cc3c52a1e2e583199ed449285a92546cbd3d91a1e1564ba743453b594f633450879c6329290f4a8956584babcc3186a510f2ac93a5e7a9156855b0da32d11927b274aa4a2349765843d2348cf525568ad246558b35152f3d5cc844a98a2453d5c91927a8ccb4b534424529a2a5b259dafd7707)))
(br 96
(br 135
(br 95
(k 8 12 0x41c4c96a53c648f98ad125225e5a27e2afb17629e2a314bb344a7a8c344f4c583893314970a3d3ca3d6d671514e2568a45e9ebb8c9152ecc529e1aaf14657857c543da5d4e0ce344fb4bcec25c5b9da0d9e0fa27e76a7c644a62afb0ee46a9f0d499193ec3467a3451b1f0ee9dc3576b918a18b3d4d5428f8a794f354988ca4c7d868cd542cf12621d4257b16962e5193150d3ec26ab9435193ba9c4f535434ee4f5358fb45761674718a284932cc49a04fa5ad5c3193ea78ac4c12b0b4387f519413eca74984ec64689f6cf1064de3213a43b445a5414ea666ac5a58a09a21ed4e465f71f14e689197db3c5392d7da2e59c2d2e14f512a33d07f9e98b230539c53b2113a275a21b443a754f350993f8992f825d2252bece229e43d0c45cfba3c650b4acb576f5)
(k 9 13 0x7da9443a0a89bd40f2469c446a560e17e26af12a0ef3d08d3ba1e2610e41522771f69511f3ed2a977ab44235a2232a7a544651346b150d5788710a4c9174aabc3ed2a977aacc4993d41c871a2778f8a8c3482cf5ea226ab21a8fa2683a355e11ad104cc7e7a86c1c3d4d19ea1a10ed146accfb4bae4649225290d3155e0978fcf489a770d5c91349c89aac439224353d4ab244652a17b1f90a5c5063e86885275230d15998aa8c9e7b057aa9c1f6f54e83ed2ebb5c8bb11f1358fa55769f688accf4f525aaf21a688957a9fc464d10634abd52e9d5993d177074341455ec9e321472707b18e4ebd24eb1c7e7afb055cf50d8f93d42d42434a2c1485cf57ad114747d0b9c830c7c8fa766a1773542e7a5450b2ce9ecd48399bd54ec31192b2a16182768322d4eaf6283bc4cfb05da0b29b6c1ca2a2a46861c4cfba6c6422cbb83a273d0a79ea270d5c84894e07d9aa7aa12f54613a775dc4c436768fae422e0e25c9f7d90642d4ec3688a1146c5096a85165d93741d073309bd2c83a2c45c2d42c317613e50a2cbb838bb3b906d117250bec3d89cc7d198584bc65f649c8694262cdcfb45a9deacf))
(k 9 14 0x2e4f57daecc503fc4d2108cc9cf53785c9a34107f4f9a333ac993052327d992314d13d45ca535d4860abb8fa9c8f90d5c845d66bb25a8c8c329e0b1f7a88ca3e89a34ab62abc5a9134161a4345c95e89c6453c158a43428aa7619730516a8c92982c4da20a782b0d137db3c8688fc6453c355e3ec4de8a33d1f2ee9b1912629ccf3997623e5d99e09f1f53d46770d5c829d46cf09b17268cd6bb1f29623e4f2cc53a8c53abebac5043acc770ee9ac368e4a50d1a3354863ebb89826c71a8cb44dd3629e422a2d121aa72766a3ec36a42a78cc7c1fd664b94e4366e4dc26e6f2d8bc2c7d9324bd378c89d03b8faa39bb444fa9e6ac57aafc7d8fb0a37d852b1486ae5771f53886ae4828a78cb155e41416aaf89c6422d725394626c99a0ca7578a714f1f44e0ac512e6294e44d72fb678a74347d91b53c7c2d43ea9c5196b1f8c8a08fe7d0fa3fad4958c6a786abc16a8d1f65e2ec264b546a7e3e24c24d2e8d7d8bb16aaf05d99e8118d2e2d50e53cee1ab90a317651a4c3eabc8d90e3e95eb3a38c50c5579f4b5ab8bb46caf53c4d7e4ac95a1d130febf1f64da8c999275384fced2b27e99a6e3e49d3307f93a8df62bc49cc6a313e578fe8b89cf45f857afcfa117052fc6797efb46ae42268d5788d518a711aaf23ea3828a35f83cccc2354249cbf49a8df6c51137d8fb33c7f0ff4b4b92314ec9122bf5784dc8c4d94ec93ee6614f23136c90d249bec8b9f6bf51c344f94e2f5161f4b930ca74b844cfa935784f98622c52a5d4f2704b9f54eaf9087d8d69f0c6524832e53e970a73e8a75289f21d728b08b3e94e485061f49b0fa833cabe6647c6294e5c91f2fcfa9308d1f4c6598cf45a844594e25e8b2ccfaaf51c65af15))
(br 93
(br 135
(br 122
(k 9 14 0x224c517e4a8bf4f5322b5132d04d17d662331347919234c5538614e459cb51244d1917f2d38a7429d3a5c88d19628d0553aa420b2d6584b88746a754e892e4c22b42965acb08f29d52872fce3510995992a658995395b0714ba5425cc63888746a9c438715f86291a611c53953a653a21c6489d4a9462755182a9d533119626a62a7e264a94e0f29913e53c27eb31f50d3d3ca565a5048d0fb4a97e53cf28987da54a70ee53c4e722fc5fa9ea335097389461dc8f4384bc7c8f3ed2a12e5f21d7f2d4eb4450c3691a3453b3512a2757e6588b21646a754f31a289ebec9519f1332c28d13414da9ea1a469052353aa79c9050e2d104fb463e839f69514d85afc1d53d5fb2e5a0e2d109f06d98c5cd138afc86ae45fb2c64865234c95188fcd43b93f315f91f82a9ea29109930e0e33e2608b4688d9ec1c2bcef1f5c9432e4308da4e86d0e29d8c89fa1a657e15aaf12e83a8e8b0af8388b2bd2e9945d9615f4108d1e49da0a64439525cc5d6626446aa451d3a2345f51a4e95a91a8cc44e88d5c88d54acc2352216646d1e3625c9aa7a8d5788d2a446a82714ec7d4f21)
(br 92
(k 8 13 0xbf435131214356b070cf838d141c454c54f517132270d53a14539665f8232872fea2b517f15868469a223d6a45a1c770ee1b4b526262a3516a7898a92da8c8bf17f0da8ad60f3b107484ba21b1513e9111eb55f8cf25c9545b2c549418a907908538a73baa48cc86364542a56b0d16648cf43ecb34b94e3ba8c2634d4f60f2106d8a827a9e7b11a735aafea31f13d8390744d190ada0aa30d54887464539670d0599bc8ca1e831311936afe2a27b0727a11aa7aac4c89919235324f48d53c7e42af)
(k 9 15 0x264a711653cf49e8a756bec4f48f9f72d4a91f53b444f515629f615b294f4999f617f5156cb521838539962d57f51486320e24fb2c244cb5aafc48aa2a7868fb3147dacc2551a242ad2552ecb122116cb908fb3153aa707dcb52229c8c9c453b153abf98a941925fa9d8a0549228b152a727a71a8a42ad14e54a8ac5838a0a542a2993ca42ad28a5392ac5059c85325298a2cc8b5684f48d25e8b214ab2c4088114540a754e0e24aacc544e2408b390d1532bf8c88a9c4a8a2a53a045689528271599416594ea915ba897e545969186abc4b44ac7da21e4af23c13e47cb52ad1079a2b160e12d439c44e9315e88f2aaa789727eb2d196a55f62363ec0d30598b14d14ec7c3ee363453abd043b258aaf53b0c93a8214e61c852a2748b1524eacccb13abf9882754a51d2157acc5296a21d3a57afc4f94e0a52567b2157b2e322442457e2454f1514eb515e2bd962bd4ea98690d19f312d453849a1caf11629e1a91a0c544889155531aec855a13e2754e454204aa5b13a54a4c4668a8543829e2a8124e41d19308ad37aa55f410bd14f394e95d54cc58a27c4ea9c29d1a234c5077468a762d153a26b1f5aa1c9aa5232cbda284f9dc1dd1aa79ca45a313)))
(k 8 12 0x23ec518a5cbeccb1277d87d937131927db0c40a42a509d4495a65a4428d218c8a910b4154521338a32d45aa7e36b98fa9c2ce3286848a3cb30c93883fcf4ad14e2dc6502c5898136c9388978c95acb08d91a322060a13653a049e9c592c50a99991944cda136c94152290ae63eaf021e26ad7d87d9c4916591324232d2e5ac6489c1446d0544e8e4ce3efb5cb3c48632869234663e4650d1231f5791725f191022bd1748c3445d96fb1020a79dd0419d96578b529e7751484da1b49b087a8a768d48c7d724bc504909233d316af1f2822e45c98aaf339412829923eb50b52463efb43cfe26bf))
(k 8 15 0x41cc32431317e8383f95329242cf89a8413d7e23f5117f2923f157d854ca60e48626b908fa5c8fa1c599967f618cb4d42967665973511222e6a3291265393b44d1a284af30d133fc557e2e4448b332c65afd022a542c30873fc4d9f0d0a12bd5a42d6647d72242ad0bd61889a055eb31663ed8689a840b322d0222d2657a1ea2508ad90ae59e2bc528cf29d5f2f14e2e425eb2c367c84538af67c4d9630caf2e4448af27d73510af32c9f5cc84968c32e63e236b9498539cc22f515ca5d9625d0b14e9da171557a044ed13a690b2bcc3968c344cb90c6af8aa857f190b944e3e2e6162e422d4f13658428b38f996b925228cbd32e8a1973510f0d9cc4d9ed1)))))))))
(br 126
(br 104
(br 103
(br 140
(k 9 15 0x8d916bd2ccc51665e9e41867fa6566c71721029f172b324aec8e88f9ae975387d3144fc7cd75189b1029f2f62a2814f9169317625e36775cb0417629e4e87899574dc2dc9c45a9c93a76975c834a2c9f10222cd2a308b3493d1d502976bad412646b067649c93b5c97bed164ec3ecd28b62846daf5947430d2e458d7498977f9a4eaa91525d8a94b8a711f39b0487aa44bc58c3c8fc6e76971598f8871de8e234972feaebb5c85d91f519534710225ca9accbd8614612f2f45ccc5a96f518aca2d5251d2f16a5ed652f1b6b85897f5731c4f6770f7fc34638c7a3a4e2a4bb0a934a5c5dc4d360de4bc7c63c4c8f997270832fe5e938bf0773aa5e3f59618459a41166f25d5247c4eb2d764ed8f317f8a30bf25eb29d0a31064b9169dacad42367729d2ea96b89f24ec12a429d6a26f6554a2ca88d71966ba7c8d9de7649d3724ecb16554932d745a5c8f9fe12a469de8e47e4ebb5cc84097296a75a9773d0a7939ff650a92d5af33458abaec276264edfec743cee0f661c3c5c93614e4d8eec161a5c13c974da1e93a8c27586305723050e12e4793e59ae4ce0de91d5ceebb8f81a43cccd164bb5c6ba1e93899b5c9b4bb045392e12f3343d2761a8c275861dc4aa5d36bb5ed9c04aa3d771f2fc4e90eb313a54b2dfe28c972fc11b4954acc4cd164bb2d8625cc11965fad422c8f19697b2aa57210611a40ae49da66710819da0d2eb510e035ceecab94baa48fa4ea3a764784d3e8bf2f93b1834741a8daf03)
(br 152
(k 8 13 0x17629d4663c3449d76638bb26def13030d52d78d87f9365cc364697176588448c38fd54519954e3dd9609d5d947130f6458c351a9c3dd52cb0994398e30c8754853bd48751acd1a28c6394e2c66ef532c31ca39eea39dc4d070f12e27c4aa5d724cc47d2e6bc6c61996598ef0f5490f09f8fa1e97227475d830d529511d7aac49f8bba3c4d8efb07f9369708d4990f8fae582089244bd234d2236d747d33510d78d9ee5f0995e87d30c539ce3e246997ac3d46136b15248989d659138691f32ece12e7bc6d13a4a243a9473dcbe21cf74a84fbde26992a2b384ab2c855889332c21e1f1f4fae576bf11f2f54605dc7ea2a3a49491462f6cec118289a92bb44843d2f1f027cce60c7ece27c8b3de92bb5c93748ca5a4e60a5a1de7f130bb18297b3860aec9712f3f3a83bb053f87c7d5305)
(k 9 14 0x31d8612eb525e9aaa5af1b07fc6d7e46df617e4bb0c5f92ed79684bb5ca91aea31867faee0b1f0911f63635c6b0fa6bc6e961665dc6d7e17663c6df629ca32ee0a2d4a916a2d5ee63a4e2647da25765f96c4c2268fa6ea309996aed7e2ec54b1c3392e519771f828a325c3ec144892646d3f44c4d6a46c97aecc77dc7486a3e12f1f02faf5466387bd9d77139182b6a35988d53bd45c895619760c346a9d471f13b6394618f5b9682cd52519ec54b2c598f7274eebb4683d9969f1864ed8eb3166a33cc4e1e1968e9fe4f52f5c8a36bc7c518879f465d9d3a276a323ab318e6ba0e7e21c51b5e5b135a89712247ccb5c89561c3c8ea266bad443c2d5231fb390f44e8ebb23a0bb1ad0e61cb626c77dce44ddfe132bf0adcb48dcdeb2b56b8d73fc4ed2f372062d5165d8793fd2f235c8087acacdae5cad428c3ad65ae2d4b94ddfebf16a938a6a92a97f8a713f378792a4cb4bb0c28c975ab5eb21525d92e690bf592c573058f869176912e44196629d5227c20cf242a8dae18ea73488329d221ef3b5cad41466121a6ba15ee51d76bf8988fac419c775d84c9730d4bc8c4352e8192f4fc3d937375184bbfd475dafdeb21)))
(br 107
(br 123
(k 8 14 0x192b52e50b13e4d84f9feb52fcf626d8212f3fedb494bc6c2a53e608c1908a4d365a09144a7ebf13d3dad496a5c9f96a192b50939dae52e2e43aa775960c860b1f17e090a5b3f5fa8c27ca728eb264a8227ca727ea3a4ad4f6146b52fc10aa35a89154cb45496a146855fd0464ce512292b52fc5fc8583130a32e57e23e242b99da8ca964959324c113bac992970894b851a250a12e895ed056b0d054b14c32168db054224212ea78fb044ee3e2771f51ae60a47d1346c8589bcd63624ca389a8451ae57f31)
(br 98
(k 8 11 0x20a50a9c49ca5a4f2d4e512073a3afe6213150a5b4724e7eab22651ca7b263640e3e47c44d1f47692bf4489f24c8f9ec8da1a272a124e26143398faae7e2848d93351e4e264898faac8c93f8993f8f9598dafe62a309d986c92ae7227e8faae624dc51c4c45d139c891a0a3afb1397a95b47d3f8e91b44d1f98aad12a91468192720c98a3e8ca8e0a26c9327c27cba1fd26a37d851c7428e3b411321266924e995191b13f1354cc41264190e7322d4e51c9351c65422367340c2368fd1cf61474bd1725d2d034c90349a8d7ec1)
(k 9 15 0x16a5fa071d2564ad37908972acbf98c6c305eb1705192e5f27c5092681afd831912e2369761897236a15984bc6d92236970a3a895749d164ec4b8b959d2636852322ce4e24636a15a8b51371bd19939370fe6f8da841032f8da3297608b54c416a649aca386a32972365250d5a845a848325e32c199a9c5588ca5d8646c4851350cb45652f19598970ea7aacd9205fc6c32693034d95689093952891fe361434927606b30872fc8ec16921662ccd71b538a6a3a1c481acc653a975a83fc6d031274923681cdc539374dad48d89381c6424e07050738d812b05509729381afc4a9722cc44a6c819ee6e4c444d242fd665a14e992e429d325c913318293717e2f8e25ca4c3d902a78ca5d821565449fced2eb90f61b47ba8afc25cf62430546676c11925a8be17260c14b5226a482fd256a54572c92d91b1832d0b92d693051595a91b5cb252e4149fad48b9395467ec9558914c423a4da495b46d5532573515fa249b9375a8b5559515f848cfd925347b8ca741ed6a60966544c12cc8c99259c6d2ea751c7c3ed866487f1bc98cdcab0fe45897d25eac959837c0c45a0620aacc0ca72acbfa4a245663ea488b0de7f9389ca926f2fc9ca927f81acd6a26eb316a8f0c90a143cdc968a15a8998287d5b5593d5926f59cbc113315594b09d49cbd3759afd8e206a4c7ca4cbc47552818939392731e633709b296a7a4ad41726f8f92798c1463bec13a50ace3624d8e11f4deb29b26e9381afd830b)))
(br 99
(k 9 16 0x10d3ee7e4348932e625054917f315d897d05190fb9fce45d8d62ed032d27e87cc49c8a144919608830bea12fe634762859cdc2ce6e82cbc4c66e8296a7d84b6725f55840ce45596a264cb59272548fb1bd133159cfc96a4232e62bf85895a5a89242c110b22ccb9b8a322cbb87cc5ee4e44194643d172310a9088b2acfb9ccfc43d3f5097f310a4aac994490f126bf1bd3abb091967194290546526c5156275666090597890a634b5f83ba6e7dce420a93598c522546273374154b55d267f0b042977414e51224ca3608659430f0bba089350afe6210f588aeac5424fa2c4f942a391bdcfb1324289a1a4ad5b8c865c3c53a5c22e3265a0c27596bf98825cd669262bf08d98b2c4690eb317e2c4a965c341bd0f2fe63135d905293130a12ac342644feb6a9828a7508a15257f31034aa5062c49f2857e4ec2a32b4ecf669538931268759c658a46d2148c1f643052922465d9f6720fb2390c4c95a72306430d14229ccb87865aa60a284cb24289d257f317bbfc4c54e899272a32d7d8c90a7829572b20a1567f0be9d96c4c9887f2729d9688f49c3acfe92fb85896c4deec3064cfe1a2562a61a9790854c3e6211ba4cd53915b87cb5214c421d1212e895891b45d93515d88792b868bb51e268908ba26ab449528ed245591b5f8a3aa61f3108329c8151e1e1568921eb389ce58a12d59b2447a7efb12a60afc9b82266f64ace5e2ce1e10e4aa3c1bd928782f8ff137dace7f390a79b9564fdf610eb311337139225f6950b15091aa7162cb87886996695fcc616f5)
(br 95
(br 93
(k 9 15 0x117434326460bf2309796b261e0ff998871be8ec10c14dc8c25e5ac98bbd49e886d5e5e21e1ea3a2e4d448cb5ef130978b848cb424ea32f8e89ac6c265664b583177a825ea260cd4608c19a89196c744d5729ebfe3e04299c772ce3660cbd354b62749099ae44f5322cd9227aa8a5ca8a0ac15cc7dfe27b23025e7b234c88da5cc15cc5c4c9731f7a94747c9694760c5c4898291bde272125e8b82ceaf2f0fb4713dab8c1a3c5e2609360c7c58e3f231179183dc7c9360cccab92e47c9360cbd721c50332c598972ce3e196a723e9791cf459926a488729c978fcbdff1905c89d89a145ca2693ab825d3643a54233574db2c21c77abc4c21c46d329baa84cd460a12e60a6e32a7089464ce6081f489b399c4f84a9333d226cec146c922348dd543e8851f6cf19a8ae63e44c918678983ad25192ce19d3eb98fd5c475ea2e63f3312e47d4f1b7f9514b51f13acb12a254328652fa9d32f50589dea21dc60a1e3e27d96b98791f25a65a3e9b0ee57d571f49b4fc4c43e269192328aa6a93058fae5ef31)
(k 9 18 0x42c4c7fa272113e4ccc44c4c38c88dc8d177a89b94212ef58bc6c7ac3c8690f9890f45deb3353844c5c8bbd42867f134841dca713c85184d25449d4c8935c84dcb513318592d4348bc7448e1e48cc98b89bc742656717a4bd429d174293fa4c4c899871923610b89a441750a9b10a10a5f4cbd66e48d4787cc58a29c671133f1928ca7411248c741ed8ac3a48c527489192f59b8465864692269324991368953842a9c4c51d40cca64a25735113714ec3989195263a7a8a4cfe26a104e9129544ca713f59d12b998c3e3e3244152dadc7cb914e8f9365ccc450a6222450cb44b5234da37411432125aaeabe4feb73142c4deea30a78c91942c51897225731f8e89b2cc3da9ca32330f08544891075284f6692e6422847d0b928d0a89a4bde261ee9332d03236818971a5ef691ee3dd1f4bae42ce3681840e7ab114d4f6371f4bc65feb512647d8a2a23ac7c24c9b9b84cbd4ff3bb14a78d849ae5ee1731930845dea7f06721ca7988873149d1325ca9deb0f034a9d1707f8b92dea29d0f89a8c1f450cc5262264c61a937f8935cbde9614ef53fc8c92a3fe9246d4e28ca714e466a2935cc7c525fe20a935cbdce6224690f74989194e44927318fae41267326e3f1d0b92654e2e63ef50a4cad2624298a85497b83d926b91325ca92f72625ca0a8cc6e3eff4b8931492e63f1d13a0de9962890cdd26f502e692938f89362bfe06c1))
(br 93
(br 123
(k 7 13 0x196c914e65c3c30d2e57c4e5fe976486f25c1bd8250c4c9921ac7d1dd733b4bc845c82fae45354e3bd6cde1721325cbfcc75b4bcc60a2769acc61e1458bae44d88d5ccc6471f1fe8f95f0c135a653e07b1bc8faae8798a9c2a6629c9de1e06fa4a25235a8890de47d1291a9d9313)
(br 127
(k 8 15 0x6584dae63e1731f4799c899318fa1c5e996485314f498c9e3ea70cb439490993acc4de23f4914e18245d5d0f3189893a3c44c37c7ccb9891f26d822656687166a78c889a2e9b2cccb2328ba3c3386b1ec8d93a639d93d4588bace6b43497a0b1fa8a9e4611356d0eb324632cf59888759a9e1e8d10e163238f9414e62621c53c8c5390eb38cad447e4e2c62e13a8910397a1eb343893848cf646cb29a2e5660d73991c7cf553b2443486bd62e2ae4e9498d9265ec6491bd5662e440d733d2549cac49c9499e88dace42c92921324e9726b9e89f26cb329c1ac9899ea28d89960ae64227d2a2751b2b65cd4563190488d2a7182b99082cd325ca7c59a3689a4c163e97)
(k 9 15 0x4e521242486275f166609219891d12a43cc4c15591d08d214d62a28121546b927286b0d2f1905f5c8449231d30ea212f49484b38d8892443a91297121938ab97e626f60c1446a6212e468978ed9c51851d46ceb98cc8c898359bc3e972817d88ea265cad444d3643972fb598ab12fa8a3efb608a8bed1f4b88fae4f50f53aa3f13918f5226b50a8ae461d7e3e505eac91515c98230d2f1909ec7d72244c18984ba64c9485eb2353c5c8f8f5658778984651f3bc4c8b8eefb608898bef521c21ea2b9598cb4cd1f1ea5c9132e63e2e6a2771f68985ca27358fa1e621eab905196277ad8ac89f48a25194e52a1628d893aa2a3609dd731f096a1c10a5890f5b4c9925f7a89dc64f52069d9eb5116243a3660c7d72b312a438956184b6b698a6443a24adce40975944a72957a9473d572fb32d2e085438cb48c4c4351264bd421c61a763e0ef232cc91a2e26192b30658ed6c22e27237ace42a28521d6660c6406f59ae4c31124c8694abd52e13a275474d50f1f1124abd55610e4ea4447d3ac32a22cc879da3eb92ce4a90ef546cc54f0f)))
(k 8 12 0x3ee3e1671f0958fa5e1e3251f7fa74c508f9be361058dc7d2e2cc47e373187846e3e972630f5182e4991bc2432b39a5e3f050a3102978fc64266628c83dc65424c5ea8fc3d82a704b4a198c3c5494ec9898548a94da5c5391b4bb249f86f989522b2989bd821fe7746c1d6b27fa6d2f0543e3ef712e29e3e12f1f42c2629d61a9cb187881c7dfe21e12e91a464ea716621e0648c87588892cc4667b0f53bfd6a0c398c3c58b244488fc1461c3e62a9149898ff47d1344ad443c8bc7d8613182c7d0f5ca5deecb))))))
(br 140
(br 139
(br 88
(k 8 12 0x2552eb315e48d563ec7fd44af4bae45381f4814fa94ff14eaf62845885ab8818fa9c4dabc975cb4c295f611655d1c5289720caba3a9c29652b37a8578c17ad1c44d2757c8c4ad0635bfc509a6a562b1c475275a9a62eca94f87ad1d8e7f869a9cc71ea5ca7c4a855458da4cd390a1458a12d503272fabe4631d662a2a38b547b1c5a9a6a711e4593d41abc116b534d4e49c22ca74092b3d5798c698d323d8e52c8334dfe57a1c418af50899c75a69f52b2c2ad5e51d8e295a63040f5a8a94d608360bd68ec7172529fed3a58ff0cb8f8c199954295a65458e6b8184e936c91662ce7aff09d255ea578ff2e6a213a60bd4af3ac8c2bcee4f90f1735143a9576254bd12a52c7417b5b359f65d8954dbd434cd655d034d95b5dbfd2ebf)
(br 93
(k 8 12 0x439bcff10e8118a48596a50cb529217a9132555f23057c7d02b311f089a0aa2f553852a9d8a4842954e57c4c5392e4854a87658505ea57c8c18e369c6a290a957e17f13096afea24b67aff2a2f51514f55b43c97438715fabd66c910e458fb34caf43c91a669ea2d021a644cb345cf6421032f1fe7a9969ea5e871668687d92f1f40a8d21097294ee48d3ebfa8ae412f1f5c9f605ca56469f09591abc5ca5d3610e4aabc4a90e9f1721ff1f4aa5d6644c9793caf1f6bd0fb93a66f5097518d31023aa5d2a2ad0f1f538951728d23a5ca249789f99954468770b630912874ad1c1fe953a8f53fce23ba5d7ec1)
(k 9 16 0xbf2a45fb045fa5c6097ea309732c6092eb95fb4c47d66186a52cdae44d216584854ad732d9217ad731c1cd7abf15e40cc72bd7f231f62f57e475969724640c9718612f3d65abe3eb350863bd4b32962ac8fa669b818f52552ebf09f26cbf08b41936a399b5d829d0d38f84ba0438a428b34d962041c54a44b1dea49c974846593d5992e81578b322c2cc61206a2a32bc1f71f40b4d7218e890fb6192165a5c6195e8facd522bcc734c45946639a689021e7acb458952fd8e22c9488b9eb2d5e22cbf32c4a52a5fc75a6a510f45835cbd8e29687a4f2947d46226215279eb2d5eb31a661996254bd5f89eb2e4e7f8fb14ac717a7dafdea975089749cd30bf2563a99a4e2fd56475277d8d745a84bd0b9aba664d916af1424197e6bbd42fc9b578a325e662e4a2beda71f60a9c6b98e8795e166a31a6b92a4c2172d309b699662cd92af1ae638c72bd4a91857d6d66a9408d734c409fea3b1cbf0ff63d6c12aab22d8e40d2757a943fda6116a5638bf4f51357c8d4227c52e3aa7045946f57d8af21d66102a3bd4af41840bd4af53b1c51df64d8a3bd437a851640c5194e4fd2d06d71427a8f5a38ab2669b81afd82c5)))
(br 129
(k 9 14 0x10f33cc310e4b92b63a6eff059aee1e30c12f1fa3aedfe3fcb30bb7fc7c698c141d3d9eb923e0954bc7d8621eb32665992a5cc7d764a494acd8e09930d771f08358acd9ef517634ca16187fa3e9bb4c93b0d3e2e4b13050f49d33142c357834e371f0b954962b3678af23c4aacc26e95ac4fa8363b1421c97618c5142b118ac3162b593893a8450a544cd4a2d55eb187851d6253d768b15e324a14eb0c829622c55e1431f454295034743ad5fe14223ca158ad58e22ca7abc1028b4bad4a590540845c9e42a9083458875aac59ecb0c19584db04871ea8ea5e6629eb9246f51821832b3b92f1d4c8a4c756a12ea16192d4a44bccc32e66c38789ec7c2c4bba0c8c16a978fcadfe0c199bd41ad8a5363eff9bafca0895a2d1b3056a1965caa45ca8cc1998a8ae4a90bf50ad426f054f5664dc835f89bc6d464f499d4441a8536c18f85062ac717e2fd5ec92664ce2a458b31171557ae4578998f8599728b8aaa42fc8325715a783ec568227caf0b935a8c1acdabf99b052619641c84242a53eb242d4c38f81ec6f5a89761c7d6632c205465fdb62aa127a4cd465f9052fce229f3307d2d5371f4191f137339bb053a15e54a046395e82861c55464dd7ea10835f8b94dcbf26e83a785793ea32fe66c16288b26417c99a2c9eced0217c2668e8b13e4bcee42b513ba593b0712e5169d997334084cd16cb1164ed2eb990aa45f8519f497112b5236bfa48a5ca45aced332fce21264f96c22d6a61a66972fd7203c9474745ccc3e9164c9212f4815a88b2bc2c8da40a8e9f3b41b059ed7)
(br 134
(br 107
(k 8 14 0x59a5c454cb53a2c45a3629d6622e2aa322ac71024cc4c94aa790abc19f331598fa771b4b8456422052142a9c4852e65b3d162669315124e2a2d483102975398b3b0a7456371f5194f12167ccd5eb92568fa6623657c56824cc3154699a2c25d4ea7a6667c6e6212e57ccc2be2a5989dabd1b4ba9c99814e8ba3a76978db3e42a909b2669713299a8e3e0a0b1c8ba58afabcbc95841d065f1515f1f2565053e2bd1733498b91124cafc8f9f627c8b2be6683628419367d87d8af4187a8ba52a0d2f2f45ccc9ba8e28c90a5e7626ca32bc9da5c7d8a54ba2e5f1b6787ad2ca5ad46395e6f08b28e5efb0c79d92fa585e95e8b99a0c95a969d93b0934488b3e8a4ccc9ed05032f2e8499f41ed7a3ea64d613340bd49351a5d4ec1)
(br 127
(k 8 11 0x2ec65abc5195e5dafc6794b33d4619eb569cdc2fd46578b931461c7c58b3da67714632ccf5793b17f2f19f37698bf16665cec2b66f5994b5fcbc5a8de5ad7f1f5da1c6199e5d8c35c84bc5ad5e3ebb5994b4acbb5fa5c20d8a1634f314a7aec58b3d663144aac462cacbb5f8a90692956ab165b1c47d7606d4196a4bb1d6229659a8c3597e1468164aec50b1caa16265c3c9192e87aec648cb296f558b1d1625cc31170f08b978b525e761eb4b95b1c9197a8faed824e49182ad06776f0cb90a7a9797e2b665d06476343d5ea7)
(br 99
(k 7 13 0x304cb08522d434f065ac52933e1efb1765399e658a716250ace9e28eb1314a733df73b1155399e2c59628450a9d8aaf12f33d66c315253ca7509760b330a84a8916831318dafc9ba1f4125e0e6891c48d95e850e234aa4af8c1419868ea71510f641cb68efb588b128458837cdd4341059a156229542a73ed8a14e7dac59ef5)
(k 9 14 0x5365eacc6d869728c7a82ad0e205475111b4bc85723d4ab14a7aa5d82bb186272a8d3c958a7d3430521b3c549f3b0c1a79dd720a340ae430d2ea10a3a6b05ead30b95da664c96a34c2e4c90da4bac5a73b1925c9215dbd54e242255215491b236f550899bd582a70a550b1586af07729d82518a12c43d5821f69f50a9da62af3114e58bd52e284c1236b1579762e453bd429cc17a8b129d72d326629dea979b8a8a8c58abcd322ac12a21dd82bb15e69a2a4bb0c2c55e285a614e736089b29b1b4b8a75dbd63ebf17634ca10eec15f8a9658bb2cccb176284b169982a79d8284c12c54aa712ab3162cb5784b98a58b2c3b90e4ed2ebb1762c460a4cbb98afc2a260aee3e116d32f6623248d28c21cee21d16d39da9d722fc0c24bb057eb115e4dd7ec517e5044c57f473b8fb2cc98afd0e17ec10c2b14baec5495e1c5315d88132428d8a4494aa16983092ebf28251e629daed82a77a8989668707aae51ebb08151851a0592204a52bca3508b32bd52262bd2bc9ea531f26697bd582a761c3c22c539ccbb25d82196975482657ec14b4cb1a632d6a16a3bacccb5483b8d353b15833b52834d6254a9cb3162cb57865c3cc161857a5c4baec29da651869a66a7398a3afd7611733132bf25e4bc8b999512c4999da9d2ec17a85fa9c771f6a914eb513e548a92767da7d830f16a485522d49baa63630498ab2a987a2c27d8225efb32d165448b276545eac18785ecc45396a26e3f3b8da5c11b8f9bc8dafc8dbec5997f0f438c32fcee1f68b4bc65c3c60a371f4baec12ecb2b6a710e26ccb4b95b53bd6661826f26683a7abc29e7607325eb6a710e3d49cced2efb9793b8f88b25e45a9cabaa29c9de9e2949b29cb522c979bb4d72cf))))
(br 144
(k 9 14 0xff17649cb557b3c30e3e30c8f93659aedfe176ff146304835791b4cd2e30576305a71f53830460d968ea76384591f61a5c25c9ba0cd6276978fa9c4dd2e5994b1373593b8fa5d4eb112e4cd5e5d9a6b967bd4324a12d5622cc22e46a15398e30c4b976698a91594bacd5ea78f845abc59ad45aac449d8629c4bad67614e9bc9d16a96785995e2a48b1375cacd9e2858eb511f57893aa59ec3037abc989668b5499222cc712352abd42a77fb2c2e65e2e63e18ea725a27e3ec11a663a8427ca7609422ed329b0a32ee3e1a6b12f49f99ae469b0e6218f3789825e47370975e93e31d6234d9f2f0974da362f68f1f7a85dd1c9f12e46d46579764bc399974763a9c4f98e31cfa1f5825c86992e9f2cc24e8ec750ad447d2e5399ec314216652d8f15182bb3e9eb417fafc0fac750982195522e45cabc1bc9f1968b172af8aaa4958af458a11163c902b94fb06661f4638ff4599613b7fb1caf89a842856661c7c618bd2fc45c5542648af27c8b324a16588b0f541a7d83334e89f0978dbfc93abc22d2b578639174b08363cedfe0a39da0c4eeae971064b94645d2e5e4ac0fb3b4b9172f16a509569f2be4f15095b052e5193b4ad5e2d4c10dea91594ed66978dc7c4595e988a332457ae4418619969d22c26c8b9d9965cabd2ea98a8af1066323e57cac57a2c45a7d83335384ba9cb52b27a87129cc352a7c5aa622bd4a29c52eca837aa2c3898646d3b22d4e22d3b658b332c32ce28b5aaa452d1b4b89da5c20676af2965964e8da2d6a126a92769f16a32caf196b5278b2d1c1355e65d6460cecf28b99ae59ed7)
(br 149
(k 9 14 0x1429d3051b11b8291b3052a2a596970a5588c32c4b39457ab052ad311b628b565bfc6098a3065e099a8552a7182c5829627f8ab32452a8415250a9e0a2d4ab58b2e4eaf1138a9665e9822cc7faf43fd6629d332671f4ab052e315150a74ba5425d1558af55e4553747c0c2a7ab8b99b8af29c978fa546196224c7dac572bd69afc53859a9c53a05720cb4b9669d0e62ae87458bd4ba9d4229c8aa66408b35398ab90898baa759a855e24f1f4cc24caf40c5424e9646c4bc9e3e24f4914eaf8aacc0a782a5e3e8aaf5824a48a88b62d7c509168f22a9f3fc3054e29e2a29d5e12e9ba749b9f6c50af379f62e46b4ba9e372f15e2be97a2caf8ac4d52d714b2d4a59f52d7f898bfcaf14e5aa95967d94f3ec50835bfd2e5595e304a941a9dea0a5aaf1d5295ebf14e14fa5a55422855216653cbcaf2a562f509325ea7a58a11262354f5725e29c9350d2d52d7948a732c98afc197475089797eb53ed120a1829bcbf4980df4f50993051825092f2f53b5e2a14a8995e7fac452a844a952c12e29887a9fe57a0cd32a2bf588a9294a73d45f906455272a4de93116af608529829320c608950e68152a9c8a98229c9552a2d434f07fac6a2548f59c8d72a250bfe9693d045389f2fca76bbed8ac7)
(k 9 14 0x1eaa70af40b147fb2c6598acf18a24e718a8579168167b5c6795e33da634ccf40ae4618cb34dfe22aa322ad31fe975f8b522a53a5daea10c36789792f99899bed4ecf7a8cf0fb538f5083459334ba259f2f44daec115e3ed7612f1f116cf28c4f54e6292767abc47d6a7daed0214ed711f40a8c53d416b89ea2a815398aaf10e12e82abe3e5f85f94f4f24f417faed922ec67a2caf0c58f86bcec9dc9e2a811fe6bd05522fc93a3ed70d74ba4c5491630c2eb5cff4b91b51893a36d732d5ea750894a2ad73fc3155e17eaf35c2b36b29dae978dc7c4b8579272947c4b89749c55af270979388eafcfb8f89709797afdfebb60acc9d8b528efb45449df6c540929454c5a085f9af1512f5faec8a88aced524dc5dcbea245502a7648bf282d723635e5e93a9c8d9fe3ee4f1523a49e2a2268b3ed4ac550852e82d70a36b9f6a70fb93c547db3c28506408529472f4dd274ecfa1ec3cc6d321ae52ca527455160f5a5cbd3749e8251c3793f277db1582c7))))))
(br 100
(br 122
(k 9 13 0x10331c5398a4d57663c4c5998e4f55e1663ecf5822fccb2cd62166af6288f31489ab6b30cb4b912598bf2cd83355dc5c52d0f6095e13da615e8b116c199860afc1f5829fb1d6219659c3c3b8cb4b94e7fc8c448c122caf9189b96a67175d8d7123b7abcd30898baed8b0d0b959996166bb7f8509961d5271430f59c2c89aec0ee43a85860ef0d40cb387889b2cb393b155e12389abc24eaf89a3e47e1eb3256142afa1eaf102d38fc354e15ec542c2bd66334a32be1a81c7dae0815990f4bd4e3349f95f1350c2d8f390b34357669861a471f578af4fc8d897868838facc5061a8fa6f035f8af1431b166284a78daa48fc0c1169fd2d5228cafa0845a7ea327ea92bd230d6b85192e629235dafc51b5c2fcd7518bf5d8a525d23579dc6b8a525c206b165c8d5e8b1ae668bf5d95eb319607152b15ae21ca3284b153aa62e1434f3ec5269ea70a14fd864fdf70b0a7a08bf3ec57a9d6242cfb29ea0cbd3750c345f9660a538afd762cd122252f2fc71538af1465fa9d422cca716621d2e8358c5d8f29)
(br 134
(br 144
(k 8 13 0x15f57a9c9b91529d5e618771433f4dd9a4fe26c714e48d1f5dbfc5d83bb4d4e15ebb7f8972268b4ac3fd2e5d986777bae421c9712e25ebea75791f11525d5f3b15f5391557c4dee07757ac426d0ebb1422bd4af724648d5e7ba9dfecb23e26491579ee244b90778f97228d3331e6f636689b94ea32ecf71ee3de82c789863a9c9689115e7da0a66bb12e63bddfebf1066586096657ced3224c30522f7a089b15f0b19628e76f75a813dafabe768314acb99848d854e29c9b26426e2a60aa441820d5f334994ea52c85fd2c2958e266a56091f4cd4157a4c5796a1853752bdc6598e27a8357c9ea5d5e4a457cf582a73e8a513b30a5c7b95e296669325657a9d72d7)
(br 160
(k 8 14 0x44c2262acd50b1c28586186a922627e6d14e41c558626ca71dda69157b1461a1e21ca74f48999b175791b154a122aaf22ac316220d12508a79c41fe9ea115b9d8a1a7a26898ab358e25e53ca12259b154f5feb3045626af8791530d137b8b13dc7ba467d07715ea791a45fecb14248863c5457936184c13e922bb898f70a32bc9750954579767d1423dcbb3eb043dcee917f877049acd82890ee9127e44e2a256777ba859abf27e9797e559465495e15e7d608ab2bca92cc893059a304cb12e89946af5382be5f5907124d5228c9344b349f916658a3818a72267157a462a28c8d922af256b51522bc7148c5440857cac7738a5c5aa242a52625f3b46d2b57b05ee244af2a58ad7)
(k 9 14 0x32c57b5c879fe6b93d5799ab33143de5627a3bc3e3eb911715e66c7d661eeaf6293d16a89315af61047deebb112d32bd720eec31a6a721e698831dd86af62857c4c8abfc2e52e2563bb154a8abdd964fcf70af3b9173d0a3459ee57973151ee11e3bcec47a2c459f65f5187b9475f57b1429d16896ba4429d8629da61fc9791543946a725e89b155e12e4ad163bae444d8a53b0c5491545b2dee15f133345299b153ed8ea113b6398a14a116a166b1d663dcaf12e25d4e276a745853c7ceed35c8d33dc87a3e8babc3b915a38b34562eff65ac45d9a6598cb0d330469ae61ea707769996f70ada9cb307758b2e1e7babc284b14bd6657b1e763dc5f9ee29cbf87a44578f747cafb085197eaf31cf7508a760d3d863dc48942d314f29ea163acc3b8af18ef75087bcdc5086b2ecef4f60afd9a16a295534b16a54bdc2fd46578c54fc65bdcaf5487baa47da8caf3b88919681d35151467b8ee49cfcaf45a448f9ee3ed4b3dc45966a59f67d498fb52d4e14b4b91666acc459373ee7666a8ca744b05af29)))
(k 9 16 0x13abb1feb540b2c6595660902d7066afe26304a519abf7d94128ca0b349a92725ccda4b05aeb3115638af22a215eec790890abc4f54eb3025d4eaf909eea91521627ba2a8b22aa914eb357c4d9629d1b2168ace459ca4116cd2fe2a414bf85854a1d05539152368aaa5ef490cd2fd2626e65ccd3a7b92f1ee4151593abc9ebfd4f21066abcbf818bf415210bf3f92124f0553abc4c94ea30859fe2ecd5988dd24f72ab21335531f0a32bd665258e5489ec548a952f7a08a73dca0c55550af2ce8222e2f3d90c4dae152c32fc30516252c154b5c93893ca6162da5fb5c8997ea50fecd8ab1df6a10af5d8d37d889aec47d5eb13dd9622c8fa8caf6b8d7818af14e454a157c4c20576fb04fd2e57cae2a25e8b2be1625ccd103a894ea314eaf8fb5d66196578af20b1f598af19682c7e06d7166fb949032cc45533579ee166af538236a310646d2eaf53ace3ed707ba2ad72468aabd1629cd715f53976af59c4e42b902ee72f71239cabe26284af6b8cb14ed30b97b9f689aec455238f891ce626af408829dcf744cfb186949f614b3989c5c44d5e24eaf12252bdd972b25244c658e329529171ef2b25729257495062ad75485f9fe3fcfb12da0c4e2ebb14a548874bd022568ba4f4189abd660b19c9f45894717038a44eec3186bf23e05fb0d471f94b5e06c5)))
(br 96
(br 148
(k 9 14 0x20667a6434e56a711d5fc5c698d3678a763853c3d5e07769bdc87abc08f974eed35096aa7045cdda612e69a6ca7918a787b3d7229c45e4653e1eaf25e53d86c7598a11ee29cf7a59767710e225662ec49d043dd5635a64ee1ee8bdcc8b9ee9bd7447d37474a87b9e51f1eea125685976af12650acc3d8d65d9de9ecd0a597217e6e87a3466d05261ed0b4ac9ba1e7b9dc5192eb30d230b1d43315fc34868a143c69a2e549671f5384bae45cc359e12e14ed30e6978f8a12e61a294b98ba548fa7e8bacd7e0772fe5ac50a74a8a75fa8429d42c363bec08b53aa4b325ec785a2e40cf72a481ace3e242548c34a966a1133978cf9dc365a1494d56663a84206b39bae4a59032bcde29c53a258e52c2259f2d19f0325aaf45c356a1034995e95093598934aa8424d8e81b1426f0349ae459a0612eb31325ac0e5b1f025d32a159941216a163cc433526818b5a5693a090b968c72cc528cd518cd59d2424d9a9507749ae6970d5f824e7eb30959e93d6196b0311f59cc447cbf4384ac7d4f3785794e9514e57a2e8e2ccaf0de4ba9c4fd664aae5272b8290b1431b25e28451c567ea90953165a2a45194e9550c5c4a8a717ea31465fa958a29e9528c45e8ebf50b1c978a727e9793367a5cc728c538fe67a967628c6289722d9ea596845d2c22d4a548772fc4697d473f49c35f6d7)
(br 144
(k 9 13 0x55d1f31c5262e538579d43ad2c7ba2e8faec579558fb35329514e668998aa845d99e2ecf7142334bb8fa7d7eb9131638bb7f85dbfc4dc9729c7769bdc12e53a6e461dca723e9b69b3d7210eb926e438cf3ba645c92f48d33310c75a8692e54e1ef4148c334ee63d1d331304fccca7a48a599a4d0b298ac4a5c5491a5ea3a3ebb4c895bdccf12ea7266bb5cbfd7f0d10b33d162629ec2ccf47d8612acf8689ec2c26e2e619331f11f4ac4fcf54e46c9b7bcdd423344ccc433d8612f2b14227e3e6553ae60a27a9928e29d4b490204a79ea4453a96924cc344f84bacc9f14257a2d4e4f59eb95a850ad55928225449d04fa8b8a15ad2442ccf3dd2a1270b3dd42282f728293206cf86a64206996784fccd26b95fb5c22cc3678bb47d661329d1364a986cf6b8b329c1339ba2d3653b3e4647c91a9d4214f1731d1f55826536cf0cf2853233d731f0992e63ea769833d494a93e2ed7333069122b95dc5c27d72a711f579a651d3d8d8cfa58a5a364d2cc9f4b8cf669174cc9bc7ccf81899a8eff09faaa5b1f07f9193f175da657ef5)
(k 9 14 0x2fca917eb30ab14ea1638a70a787b0c87952cf5c8f70ee8f9423dcbb53a7c28cbb4cacc3dd0b4c94e3deba2862ac75fc4c14aab1fe0ee9952a858e678a7698cf21e30cd37b891a6d1367a343dc87a9da6a15c84b94f0f2168a9fe61b1d6606f5ca345e5334111a4568244d47544ef49176998bb4ccb45388931515a489b334639fc53a5d323dd155ca857f0d106598b334dfe10d69a6d9e1a65590f41b14b36391f21acf23eab28433c32aed122cd3247d5212e5da64a986c3c95a1a2258ed353818e698dd242863e42c5d92f1f5986133453aec58a7a9786a657ef50894b897868c3112b320a8d9a72b1eb0f5388fa5c22c44a5d4ebd17221e6553c359e47c25e3e95292b325e43d4e0cd878895d9de8f0d5f9490992268ea10bd5390b51d42c317e17f1550a946789510237a24bf85bd58efb11f33e361671f85a1a18b1b47d0b2168fc4c999ee47cf78988f9ee6f1ef358d88b2ccc785cdd42454c30978fa6425d4e24e6f25d3227cf70b637a2c2563e975ccae0a3dd1b1722e61b3311347c47d471b4f90b5991b236f71270b6387b9dc933d61a995f825e898db3c93c2d150cf8d93b13ea1112bd8acfc224b98a93329e372b0a32fd4285b1c97a1625f1b67899a7e93112bd8ac35f6d7)))
(br 92
(br 144
(k 9 15 0x33c974dc9895e4bb4c1764bcc57e2cd6a61c1412ef733e6e2ec5381ff3799a6c4595ea74b96acf9184392e25d363bbfc1372f3fe6e4ccc33fd2ef723e3b83bcdd36cf09dcae5e4dd9e26c778fa9da648c4c96acf16a34cf761d64429321eebb468a30d2d33dd43310551e52e296a75195e33da64bd335d9eeff5fc340598ef2745d5ebb0eef706957956a714ecf918bb3dca70f73367acf5a93f13e8baec4554657a845799e5db357f1304bc7da623e9712f335f891afd620b34bc5cd323e9989748e2ebf5d87fc8c2857a48d5e27d76bf23ed35383589b32ca786a5c4cd76bf14e8684594f0d9b8c329e3ed367bd453854a9494a3a977b93312ef709eacd46a750850a7c5493e35a5c4589f10a50a2d4a46d664eca1a5a9c117379eb3d6a1ee28caf99a4c40d6acf5f84ad6b150d6971294555e8fa4ccf0af3288b16622d2eaf95a9e0ad7)
(k 9 14 0xa750a06b50a97ba07370b3668599229357c14143238b8127056bcfccf48e060a340daeb548ca2a9233c50b5cf30518b0f5987b9616bad48bc8d051970f0f7659aea154c7c35d4265897143174a8a723687976cf59867a2c6b849cfd9e9114e126976ba8552fb1523ed6613261afe062ec58abc255625dafe2ef50f243d6a43cd7a590f19667a9687ad4499563bb4dee334a334cbf0cf15677699e4679aeb53086b97e0eebf5d8af246d35390f7ba3435caf45ad52234d620a7c3c879dda6a708bac4a791abc28cd3498a32bc53b4ceebf1164b83c847d3d16d352bdd430d10f619465d826d9ebd698f72ecd302a5ef0595cccc36588794ea922c29d7ea30a743cbf9aaecf78984f86559aecd3176174a3538bb34d129fc3c47da64f86728c8ab4ca70a3b4d1b8fa1e2c48942e7e975eafc455163363622da659845c3c8f9171b0b38784dc6c8b4bb34a3aec45b4e6a045536975eb34879163391547d2ea99fb3df623685a2c4f97abf04fd3d170509faad0b33d7afb0bf8f966a30a18d91b42d16454224cf85851d3c22693278aa2c24ccf8acfc5399f1b7daa5ae32c87aac334bb67bec4a932334f7388cf43d2340a5c2ed2abf10f2fcd33b8d71524bb3c51afc678ff26ecf4bb4d7a21e1f4955faec5f9fed326661bdd9651236246cf4583bb3e1e1970f7b8fb3fc3b8ffa8afca8bdc299125f88b29cee0eebf65c3d760fb26e8b4db3c4bafc429168790f5fa9c6189b32d1625e87abf3b53bdda68d12e0b128ceed3538a312ed37f8730fa9726e53a8c3e96253b4d7e21e8b30ca3a52bf2764ae5e29652d37ba861b31))
(k 9 15 0x3fc4fd864fd9a579fec716acf1564b4618c398c163e3dc4899a29cf798c7d4212e5ab3c5d99e53bfc899fe2629712ecf968a53fe6ef786b2c9992b2161d63f31618af0756199b1f55865bdd3325e8f83aa6dee67b0c2bd264dd417baac5993f13f3fa2e2a25c32d2e52a0c4b94a9b7b8975399eb5869411159388124e3a7fa3e9709366acc25e661fe9d61cc542d71ae63827daec332cbb9685792ea70cb2ce2e45d4ebb91bd469a068b89929c579a717628cf2fc5fcac8e8c552c5c32c9f89587a3aa127621e1fe9e8b50b154ac77d86791f51ccf91b2c34d4e21ecb579ee196790b3a794ea12d41e58afb6389734cfb1f65999679196b567a947b87b97ed331d433118e3c9421dc87b1c91abd96cd8680a965c5e46af21acf22e22c0be8386cdd422bd5614b3166e9fc34478b3a7841acc9728441a567e67974314f253d3f50a95f6c7055a364bc8c2cca52364bc8d2abb8b857964a085792f232962e958192d12e9194148ceeaf868a73ec1cc5d98c4b6ae8752c5d8ebf7a82ecaf4ca54262c72bd32a10af33463893c8d5f1350933142245a6a798b2c3358e7f85a94f1f16a69a2698bdc52b3c505a61422cc54cf2a56aff65818e595a8c72ecaf4cc4c165222ee62ff5fc3445c54a5566538cb166c755814b3753ca54218f4714f592469987332c4f55f238b89bb1d4f2912e2ac7b91848e82ff2474709791c5d76995fbd642b1))))))
(br 122
(br 96
(br 144
(br 103
(k 8 15 0x20cb910350b5c5dafc59e1a839051730766a6c919a634d06276839b9475660e24649e0a8c9a72b1a7075c848c81295a7373fc9bc1421ccd69c1d3628505465ae8b0a13f90d2f45097e558c8bb2853617f0f23e5fc0c5f936254b95dc1da699097a0a12f377f899aee0ed34d89713e4b9070f11641c40c3536d35c8c721e8b041a2c7b87cd49b2063aa1a1d57a31d0344d3b190977f92f40e561dc3ba5e3e116cd83b4d42c31278787b22c50b1c8987b22e1ebd13b4bc363222ca11ad271170f13b050a5172814b8819cc35a6a7086cdd428282e60b27818bf41c3d8834597743276274f629d074590713abf5dcd4458b95dc9e1ed1)
(k 9 14 0x12d334335034da6440e1a66ae440d324ccb2aab4186c64828a1505191bc17ecd2853699136d181b5c5e952265724f881a657ed304da5e0e12f076993741d8e12340cff54a329727e68a85ae40c3f9a6990a381c657e27c970c3549424a93ed31033fd5250841c0e3230c41a660ad700eecd4fb4d3240c81a8e32bf8fa74465ae5f93549c2f49d82aa449d3a10a4d2961b196392717e2fe5f0d15286c1da613a86afc5961b191325c87325e32545530523254a725ea1b0f09f2953a204a92961ad38f88fa2ebf030d3a97214b99aa4f0f08fae60e1173987b4e7aa721a10d82aa4408fa51e1b1953827d330310653c144147f8a386c654e976b87d0fa4cd0c399174b87d27a9981a6c8b93243cff40c8fa8f1796842a643990aa786c657eb109f2a61e2ae260ee9f2ac38a5e0e2ac8c8689de1e69c7c27e1e27d56282714b9a7075c8ff41c1be3e7fa0e970a527e8783b4d3622eaf1a29f24e4f90e2e516688ff49cdf051193461e465fe8b9073fe9222d174a88526572975984bbfc82c7c56d1f548b913b191327f5589e89d8fcd48fc9c2647d5ea1b194bc3c51c9d94743d6e1e1329527d0d8fb4d4e27a9529cb92b23357240c4fc5c4eb46867109929c9ab461e2cca3a6ad1838955243e92a998b9fc5391329d3220741415722644cea3492e5fe5040fe36ccd9a9929e0e14b3d1239ed9c2c49fa4973511724cb362e9b0fa07f8390e9523e9f4c90d41c4fc3d4ed309929e1e4b4952e4a78f92d8bc657ebb))
(br 135
(br 140
(k 9 14 0x2ec30d9e8fa0c116c563c4c858b4c4d8a25d76b30cf0da3eaecc21f58a31c599f459a653abf07d1769d43852c2ccf2ec528775dc7cb34a88b31cb318cbb5185da7d7e224c51f49cad29d2f626a717647d06216c31724aaed662ec8325a992669b9f57f030c563862b1cbb7d8adb1496c2c4392abb59845906b10de40a8c20ca585b0c4a90ebb538a7156b10875584f8da40dad5b41b1429e8156d6929d070b0953192d4d4ee4b49d43aed7f17176314cf4182552ebb17620d8ec509797962cf7d8adb1421d724aaed662b67dd54adce4699768718669a3e22c976795b47c7d897b4d1d76951a6284a9224c963a3e2775b678996284ca5c6f32576a329a33e6252c41a14a925ea2b1538318c28fa9c368b929d0a3e94f47c1dc7b21ed3474aaec51c995d8977db3c4ce6296ac43b8852054e29cb4a6506c50939b9063685dc5cfb29d0a45cfb29d0219e58cdca73ed457f0d)
(k 9 16 0x23e6397e9d0ab0c39ed2e6a93a9c44842a657ec51462cd2e1235b2553e20a5989a9e5278393d26a7749e264b5277da7c839664b5277da5c1875186a9d1217c59a1c7d9669707f21d8abf06f62a9d3209f21e1a715caec0c34a9fd662c44a966bb29cd386b24a0972679a62e49525ccf68885b0c62b1c86b3c6790b61c7d0602b2adace793ba7da2bb18620da2cf0d16788b2ac8363b162618ac712725d763158e4b59ed10d36789bb4ccf1475594ac762c35f62367da5c4fcea50d1f4bc2c4f8689f69f3b8c921b413450e0ff1f2b65cb4493bed2ebb08151ca0a4d8ac759845a84142a38fa273522626a8915123e7dd7d12c33f96731d1f192bb5484c90341194549330508b67a858a53c54d6c56e0a9ec6c2ed2b1f69c354f3909faa63e859a62a50b6393330d1f10d45c1c86bed9e2ec86b3c4e4a941b1d8a18a5492abb1865597707085b1cbb518c333c4baed2afb18e272a5216a367a0da245c8721a68a5c45cd1858ab62b1c0a3adb158e83064a5d7630c3ee7ec785a55663ecc719e5db4462862c7ccf2ecb39a8429770b176c5688bb1565db150b8b93514b41b161a99086a2f43588c70ff178589aa5576c95f8bd1762ed8a216173d1531d14b2eea221c32a8d4523a9eda44b8d1558cabb448bb13a8e97b694c85ea8c875499335216215861bcba9957630c4397e32aed3220cc32ed524f5931705d90b3d147519a8bb20a50ce58a2ecc920a529933969852d476190f6920a5890f5154c354f31))
(br 129
(k 8 12 0x15162a16bf0c5639ae678598d66bc2c528a54888ea2e5f4cb157f2d1ae5f826daf172670d58893acc64c1c545338ea2ebf5d8d7136bf0bb4b849a6d7eb9266ab9ae34cb1ae89b28c51a565ac98fd0428e3e14f59aec3257669c7dfe34d0524669c7d9e23a832cd8e19e31e172d14648c51c7d06274cf23f0b4a851c7d0b9ba8423e9585b2433caf85c15af3911712a999471f57853d66bb18621d7634cda12ebb51c7dfe106c518a85acd8e53cc315e2858e8315728d3228d8621c4aa5c37c16671f678af08357b142653341b3c8593a67a1c33d164c93761c1426c5793e67a0e6645c7d63ac4052a2d069f2be660994da0c8dcde3e08ba788b99a0d9ea36b88fd048589bcb63e9912d8f92d85c5c13aa3358952e63e141a8c352d9b9514b4a8a829d8bccd7f19)
(k 9 15 0x8ba0a7d89725592b3089ce542cf059cc6162f4b382b5c7d90d8f84fd5286a5e0e12b2b089519394653650c359e04392e813ee330d5f90b0fb85afc5fa0e41d167db158e12b6793f1f051b158efb0a92f4b94b99e3158f0705a5394ac2d1909d5486348867c64db05959072630b11d9c9928cc158ea793b4c3ed7618efb2fd8a1ae9bafe1609f226ab62b1cd7059b5e1610a690bb26a658abf9685d966c934c4b63eaf23e5391f6991347c4b94efb5dbfc868b385868a6f0b50823f3553c3422e1a59c2d9229cc57d85792f53d4f0b21ac582b5c34e1a7d87d8a1549a6a782882a9c97b5c6bcde1644c898a786cdc89aac4354ed3226fb116244811029f7d8d32ac49a854f0562b1e722fd3d0fb5d8ab0b1a8beca13254e15629da6c5638b115158becc96b854536b12ec4cb157f0d0d32bac92cd8e08b31e6ea11165998ec96b8598a54fd8e26f694b5a26927e29cd7689668ba649f9661fe2e21b374fd8ec95fc2c508548892a6a22f52d32ac5f6166bb649a61a22a2bb8ba6cd316628d8e345174cb157eff988fb49c1b576ff35c42cb16baf4186d78589ca9d8a045d1e5ab112d7fb15f6c70975994e5f9ae4bcbf638c723ec37f8c789cd469a0a579fe14ec547d336b8a73ed3326644d4e29df6c563cac26751538266a7a8c7c25d3f375f89f28c99946b11f65fb1499845c14da25d46a76b82a33715f4782842a957e97a9c35cbfa8ac4459f62154ec563c36331b))))
(br 102
(k 9 14 0x35c25dae59c7c2cc65c1d8632d238b8ff26c63a2ecb12ed70af6998e48dae1567f27c30abd97079984ca5cd730cb38fa74658a4c9d66293276393f0c79bc1c82b3c1233f95f0755d260635c83b1ccf86824f2357b2c55a46d7548265ae659fc265ae67a6c63aa432d3232d530f13643c45d5f2313e2a55f076584fc8c4a4a91529957c1dae0fe7d22d66ab11610638b5d32971076b883a2d9e31c4dd16cf94891a7c4588b93936cf4ca8642b1103698b110391a0abb06181b4d5e11791869a460f035f8244a169a6634d16234bf34d3303678658d35fa5cb315eb11562465990583a7c4160e41566af469173fd0f09982a1f1f10545c1d2e1c425e2e83a6c8b89527d3237a357e21abf47c47d3245c1da6bb1035f8af828bf142469770f08d5d95f059284b95ea115e8d4c883c8c3b9334ba0e93c151607b579764dc1c415362bd43250bb2860e234a181a6486a6e51d0d2860e8b69b3e42b917e166c78986bc0e1a2fcd714181a1eb315a6b98625ca0b5d66898f859abc59b5c5087524a890fe49512a159b1c5196635d52156d7206bf488af2fc81b5c2bd6683b1d43290ab2cdae1463fc5cb35f893a7e87ab42567e24a61a261eb3028e2e758dafd8f31858b315228d671b16647c495667f2be530322e89a4a8690f21e35c8f99c9c878b39fc2e6222eb342c44e93272a652c75889b097a08bf98a542e49587c344d92341d7f0310b48931085c6e629155b1c2368210b41e4e1f61e959888f22e971255264ec758acd76c9)
(br 105
(k 9 14 0xfb4fc3e1aa721ac50810d6a553b1c6397e2fd8b2d12e6797a2247fa5c7db3d8e24a6197ecf81a74132bd11f4ac9acdd7ac36784bc7c3fd036188b53b3d3b21135435861869541481c9d5e3ec44b0c7d881c9d96bb137619f6c57f87db0cbb11e7da5ec532c176871868986a9e1e1867da669d11e659f70b196295f6c524e2261ea7638771aca126cc718ecb1364dd1f41d8641d8e0af83ccd969d04dabe0e24e4ce0eaf65aec63a3e47e1a1224690ebb48e1e0e66b21ac30399ad0d97a1e57b2c51e1e8faee0ea790aa433cbf22e0640c539fe678a787c3481a1a919c88fabc40ea2ff15e4350e2b30d53c3c8294649482a9d5e4150383ca5522940ff1030d30ccc998fa5c5093322e1a40c92aa4bf15b2ae82978fc1c7f8770da978f89523e869b57e2b461cf44992e4c9871f04bcfd861b48b99c360ebb10f0ee4094b1f8691f063409162528d11640d04da5255154c360ea712e41d0d4a89325ca15e84dc342ba9b26e9786cac86c1d16116a51fe83a6c25683a2c81a5d7aa1618ad0a782a066b284569332657b1f488ad57487a07550975e8c381c7c9b830916979989761845a769753c34dacf90ae44894e14f0f1075d87757cb61a32c83a5c204a11432d428da42d1f31522af8184ad079695b0b21682a362ba86ce61ea763907056c155f1f0cb5784b95ead23d8f0b20e2bd96bb107478c357b144165686898a1b2f63898c2c95c164e8382a33136cd414643b16630d87a9d52c9)
(br 99
(br 144
(k 9 14 0x12e9d0bd61852e272516689b0c89a9d3acf0a510341d1d4354a915f86921b295391d2872d20e8d5d8a721ea512925a7959a859e1273fc1c83afc598712360ebb046c3d66cf08d87ce45091341d5620ecb5fca53ad10e24349d68937508ab21a5a52d83afca10bf32e665389368c14d22fc7fa064ce1ad732c868a581cdc4ba0617f335d8ad1750d32e97073c833d0d3ca52a11333461a65afc83aac3482960683ccc8694b4714268b3cf22752d0f30d949c68608b83ab483a8482b5c92acc82a1ecb28f490af5593782ca64e24a8bafc4293a0f2b325cab4717e10f3729cd710d30afd2e2fc2fd0b0d52ccc9b8839294ecf8cac46b9964144b966294b3978a183a7f2d688c33447fa6e2b60e20cab6b90515f0765ccd3a057957338394acb22eb321a2749f5584ac7432cb341c65bfea30d82a1ed15882550f2ada307099c1e0a5461ecb046b460a1ec7714a6f21e1eb35d89389d545ff0543c11a6b436a28794b13f3750c1c4a486d1e0a13a86d1e1eb321a2372f3fe3256ccb1fe550f6619969d25e7fc6e0a87a5d4ea9)
(br 104
(k 9 14 0xa55f889598fb2cd765450b24e859e56227ca52cca7aac52966bf62cb442c7dd463a3ecd72164bea2b396aa4137549f6a318abf21a4e952b1a884dd52b13fc58952fb11a62afe6635d372fe17310ab7d91317e2fea2fb4e8598a7ace3b0509d3788d9fbed5229289afd4f96ca42ad1362a163150b253139685dbfd13053ace5f0b6487faec9b8be4a5474fc9f89b15f7391564745f85993732e0ebfa8ca53a47450886cbd9225eb382ca55246d0b2ac5da16c99c825cfed732c6292f50c859973794afc4bd8aa392f50e524bcbf85acc2a566859434de52628a51748f58894cdc85c5d7f6926e12993a143f89747aa5622cccb2fd760beab2fd8a2cccb26e8f1672f2fe174d0c517ebba8847ac52f06b99a6ea1a76bf94c1c95895a856683b3e5b03028d1344cb5761e5624cc28f4f56d4396aec47489cb576894e81beb72d13a56e5a8962828d1207b64c2d6262cb421ea296a744e8829631d146829630da883d92aa712abb14a43b14b110e9dae89d12a43aec62c1451f0619641ccd4742eb2b196aa66223447996a907b54a9c4e853a8c9511259c4d1a21d3f12a539967b0e643a24b354aec226bb29c4e8f2b346b3c4a83daa66e12d54a1cada8c5665a8ea55f6658cb56d6625f5b53c2c21c4494aa37d8ab4188314643d6d6653896a36408a752d6d4789b16730f)
(k 9 15 0x44c4fd1785afc29eb349c1453e5a54bec8297e415514e95296c0c8991b5398a29494acc85a2452b14cf1562258a859685997b510a5c4d9f392267f95b4e66b1b252256832ccc367c0d3a45d030cf8197b511494369e43c8b8b9473fd0f7d88b28e95bed3a3ed1740c7d8c52cd17491f70d3ccb5621426b8ff59c946b89d59b0c4c451a0b5146886acd42102a8cbcff4ba9c12d58d1dfefb14a0c5479966bd44a1379512cca53fc859765290b599be4a18b4b14a59a4ab18b8d72cd870318a3ed1329c972cd421338da9cbb1065390ec510e9d9888f12efb21a2ed2f8bb2c62976b318a42cbb1ed1e7d966871662cd763ed8a1feacc354ea3a893319659c5c8e8ff8695945e5afb1064ba9d630f54c642631b5d962237318582edfe85cc41355daba6d236630f5388da1ebb098d756650c2c2be165d84c6175d4343691a416ba42e1b1b53a4672244a122c5595e157175f88159844c5cc3509513c86baac45e52bf48c2c294e242c8bca55148966bb21642d4635cb39384b12559c9ca642cad1192930b42acd16b1968d72072521a839ae1ed5a30cd712f92c0c92c3d670b0fb43e62bb22e45d6686ac42c6624e55e23298a8cb1a8898d45292a2546635d26243d13a6a344b8a398ab4286730d8da9d52c9)))
(br 129
(br 84
(k 8 14 0x43c9b1928ca4268c7c589a22426f14fa8c3d0e24e8fa4a8bc855eb3046c8d0f6899248d0f90c1c4f86489f2bc978c9a290c7cee11f4bbfd3647c90bfc8ca42af599294860ec30bb3155e10f57b149505dd45ff058c8416a248abe526882471741d5f291fe27caf87c656248c4f95e94c1c21b0757ac48ba0e43d072672357aee42cb05186f1fd86629632d6892d11a5688fac457a465b2909585836a3ea362ce59230c6d1864b95f3313327d1f61a1c62a8c294979986492f2d51ac6320c34b865cce469d17a20cd14bac642d7)
(k 9 16 0xb32fcc533c30d6630d9e9d04ba0ebfa284c916cf1232962e4cafc48d328b916cb96843d4acb2662652ebf10665b3c65a4632d9e9d8c92312b45883a2d066bb3c41d5625d36bf0d745c6bc9d199187d49e0e2866ba328367b2e42b10935f8c533e7241c2fe462fe0eb112b41d0646596928cb4c8832cc4185721d1a4352ecb41d16cf90ae48598a35c5faa2509513cc2c5097e3cb146b936658cb30916b196824cc536ca48289331672d716252cb162b2d22c9045a565a55a0a505235448fa0e8bcb57e2fc67966869e491899afd9e9d8c8cf41c22d2e9b10f928954bacc6781de8eaf87b2c41c91c5d3620e93296864cd2526757247178cafe4228297246829235fa4422e4f55187a5c4f84b91b6757c8c458459c52e2651acf6589b0ff4da5c25c871b5328ba356625c25c8d82a1ecf8f91f059abd2e46c8c458c33c93d1875146c3e0e10e7fa0f3321e8fa0e99286839435293d91c5d7f215c8af3fc32d2e32d055788b2cc57b2d622146d2c4296a223682615fcb45c92a4d8b165a0e2546d1173b92b2d5fa459211f1f172b325a9093acb13987a0a4150e4852eff08d25c4bca53a12eb19691f43e43071960b390a364611ab320e6596721878485631f32cb382b3c20e8d9291b948a8c9491941a8ca53a47d0f21e8fa5ca7c5c1ae762f84e9935143c1e5a23e9b08d5999e83d448b96667a0f4390afda2bb))
(br 144
(k 8 13 0xbf0b2b332cfe22cbf116cb389e432c65a74e20fecb2ce4e9912e33d962652545d7e25d2510f1759c642449d236722b6970e24ab3c4f84f9dd9f130b112e9d3b8a1d652b0708d4b90717c7d4fb2c276862ac9d9a83ba74ff46afc4e8972751ab33c8b329c25d9625c87598875fd0c2fc8d9e92217e471f483c7cb33c85398c5f94e4b9c53b351662cd1612ecb2cca74ec9d32d1116868a714e47d0d4bb44a888fa1b514884768686d44a0cf4a0c7cf29f2a29ea1a0c33cc1e868b388772cc8b0b3a09e45f68aaa86d2ce82750972ce8222c6894eb3429233d04fb2cbf1a277a18a73463e4ec22c774ba0e36d061a505170d24fb4436a9d675146ae42964a688d18f8d18388b8eea541c1de8e91a0eaf65967544a39325454792a2eaf598b34c44351f5793a26a9dacd07a8a354ea9)
(k 9 13 0x15b59d2f418681852b2d0cba8ab656cf30d5889dd6459c5c53846a9d2a2cc46a9d0f310a52ce2eb154c6498a6a504a0cd65a10b4f52b311624c57e56d672d8b862d04a08a731672918686594e911631912d22d1e5750d53cc552c911a5ea0a24e23479a8c953a2ccbf11e21d7e17c714ba749113e274914ba2420e59d1d7e2cc9ac1d5b4f91f197432875b4b9e441c6d2cd7e167431675b4bb265a12e891665f92a65a6465b242ae5a32ca74b5322fca329d92910874b90b3155614e87468fb18c5fb145fa34479965fcb5329d041cef2532d3e1b496aa28d2744ea5458b2d1e28c952a2c92a30553aa6622ce19689c8c3cacd3e255131e59f27152274fb5192a2cc9ec8cf20f29f11346a759e7726a2748d679434786297ccf8993113acf7d89f0a3cf4c542a64a959a1c3ec3c90eb3ad97226a46c7c9abed2a65a5c468650da86b244ba35224348d548971132f9448d4ea9e72d1)))))))
(br 130
(br 104
(br 123
(br 107
(k 8 14 0xc924e4dac44686340d36bf2b248cc948b145088d2067f0f2c556962c7036a657e4c59206d4cafd36938b12b45fc2d8f2124a8d89f8f91f4944f91f4852d4b9c68629d1a2fca78592309fa5a07252772142d062b2a49729f10aa711a93a5d1613f64c7ca4923a8a3492c9d461a47b2460c625d4512850de7f87b9f88f1be4656486da5130327e8f88fd6642544b6ab32d449694fc81c351f94a5d36b518a316362445ed64b98f8a8c8d1f49e622769740c8da0693a173d2168fd74276a329ea30d9494d085ca522276a74c9730d026a6ca7acaf642c1)
(br 97
(k 8 13 0x1360b937a6d771f11fa482a262a8e3f4920f293784d90b10362a16915fa8c4da0ebbac83b90b5fa8d932d10b8394e2fc29ea29393f4c4cf4dcdc2b264d6ea240c4bd453693c7d461bc97a86a712e1fea7468974dc7c64c1d772108d9bcff368cf314629de5a81896a249b95acf5093106d98912a706f45b3d9620c98a9c0cfaccdc37d3d372d40c2a2a7989594b89ba2c9767b2e1a29a5665a891373f29a136534df5b32ea226ccb96cc4484ee2b6778d8770eb0d4b53665a5e3e090c34459972d50d643d8a74852d859494844196b35cb5164849722d966f0acc3447d4e65d36421768725e5ac983aa47f90d15990af60e24e6f06fa684f94e0f351285365d9e835a7c90a9c37a6d7b59172264a90d64dae68298bfe3ec1)
(k 9 14 0xd625ab52f517070894c5211929529a90a9e3e324a708f33c8f2583aec2157e25c8533d8243462cb423e9723e96a426f0eacf56b2d5212e50c54b2cdf210de5fc2c96c8c2f952609234fe5a25c4c9be431f5da6c4ee1a2430da18ad0d68d2764da4eb5049a352f212a44353613e6b2769b46b063e4a52730447d1b4515248c9346c860e083a149b2357611a42d0d2f2104ba4cbb46a1625c86a2536b505d47d3685898a4293093489294c512409214c46342a6e1a1272b13649c7c1ad0d47d372911f43486a4e772110b47d2149cc51ac15f846c1c46a5c26c95a35274bad406b90a352ea96582360f21098a14216630d4db041172915b21a1a1693ad42b50d21b5d94a422144ae429332e62a967ae447ccb31ccf54865881da48faeccb4488fa5cbb32d72b512b63996a90b92ee3e1699589b5cafcbb86b0682192bb0a75d98e5350d65aa48f8bf86b066210d4ad529b256c709f1829b0dea709529cb946936978faec358f64957617699a8860a645ea1ab94dafc5481326d46aec46aa2a68a8a9cdaa99889ba56a967b2e42ff)))
(br 129
(k 9 13 0x46ae57630d971f182162a96588ca1ccb0a9534c14392125460a42b94bc7d76ff1215c84bc85fe046502bb24d7247c5dc65fe975a886a3e9126e26c938f91f4657685ae45d98a314bb8cbfd82bf034bfcc312a4b91ab9908524b956c7d22232ff143465727fa5c5c8a125d97275a88324e7f986a128c35ae582172671fe1bd865ca1c4a972971fe25d7225d86771517f94923e8cd15728f04ae92877f895a1d8623572b314552551348234ee8b23c46a5d7205d338ee8b21a0df2d8fa5d86cb54b3c8e89baccbb0a959b3d862a2cb065aa6a3252765f9971918a152b367cadfec712d589236285face1628c9b0834b9462471f2429491fa4a3246edb474dac41bc7f2253613cb49fc1bcfea159c2c17297a191f23f4342e9222d0b49e521494bc6c4ba2e32cf5a89fafc28ea20b650a6d271f09b8f8935fc2c4dc9bc7d1951b1441929465421071951b3d82d7)
(k 9 15 0x17b3141d1f24e4698a23d076191f2fd0720e33d0e27cc93bc4d232d0cb4591f41e7e2cc67ca6ba30c428c38fa9ccba888741e5aa90a732ea22e4a7a192d32e4a30c4ee3642ca99fae63e0a7a1b0c32ea32783c84484f63fea2858b9658cb1ff0d24e5049fc85731f08759a5313172949279091da8c1d7649cff196b924e89ca59eb509f4890d5c86f0731fd564b86d37d658606f25d4f1f2324863ebb7f9371366297694a331310d9d90b4663eb9256908978cbfd7e0a725eb25c9ff1f1f68987729c978fca4234bd285865cc659e54493a32948378b34bd463ea704d91b1f286521b632cf16645c2c539415453f05b94d7546c56b8a742cc513e2429f8397e899214354e27a8694140ab313439137f80ee8d86cec2a61b1f5caec52e52ac92714f3117694c4d22153317f90d1771f5cb3c8d91b4ba165d850a0d9e21aa123a86c7c4c93144af54ec387b044acfb49c6782a59f49628cf94c4d220fb3147daa26954d24a88fb197f92b44c2ec59a9c10aa75088d599297db3d534912967cb586284c11295252e96ac410a50ad56660c2c25aa328582c56b907152b122644d079390754aec608ff54b148e883b3c60a9c5dcb58612233d0ea918296b16272906794e9d99751548c533d1d0a962c3582192a892244ccb54aecb1152c596cc61e4ac56c1c17707256cf5492b938a4c1e171d20e5247f59855974c95d8852169391aa15384a66e83893a86566f152428b32a65a434ad13383a565d50d659ec301a51b07a8a4e25665c9d190870cba89a61aa958823632bf1518cacca887d25527072322d4992a6a2cb5d8b324e99c1c8c8a7548ae9a5192a6932b67bfc9382ac652758907116264a759842acc53b05272f16655926bf85b5e42c7)))
(br 144
(br 107
(k 9 15 0x93a16b91630d22b191724cc7c8f8b12e59f251194e856b242bd66b98592514d3ec656224a56632a11478695ab967ad48686597b49435314c8bd538cf28c33e722fd329d928bd1027fc94859370d5a856d242752b31435921273b32c4ba0e5e95a8b079ae883a2d6a988cf92c9c51ccf9284ba0e67a2d6b0b5cbdc1267d2929186a4a266621f4ad64864c964e17f250599f491868b392a634714e2bcbf92a4ca4a0e24453ad61a988b32970792b261632c932969da56a7324929262bd4e24a9d64c2c48cb342d153ea62b18cb1c10741a164dc344bab491a0e98a853241c9b2164dc356a13626e7215ebd0f6c74cd1c9c8ab4ca4cff9291f43442d5ab50fe4d857962b38f8c741c58942b385c959215eb115e20eb545b3c24aaf8f8994956249492a2d9f270af92c2d72cd0c367829d3a5ed64cd8f863af429cf733d0b50b0e62116cf24ca71158e8cf66c9c8e99b0b5c929264135ee67899588991c48da9ea29b14e172852052e33d162c4b52e4f24ee530b8682d59ebd15538a753113a5e8bd10a4e8655eb1e62a72e632c1)
(br 101
(br 92
(k 8 11 0x17f1f4b916cd0bd0dea922d2e25d7ed307d8a89190b83abd9a2fc4c92aaf69ac49297e2a4d30af93c961e2cd157f833afc2a62aaf0f2579a6978f8a912e4f95245c542355e45b34998ee4a95225d16d383aec50d1945a4a25c4652b4bb0c3ba2d5222d255d82055ea121e9325c95a3283a2d6acf22a116d3176bf21693abe0e184a14c45497b1f0b52690b2a4d39485ea570b2a4d330c352e13386a4aaf11625c45c1d8692aa450d1641d2b22c9754ad59ef7)
(k 9 17 0x2bcff04e96b2757b3c538b527446a9dfec707baec4be0e14f1f0bfa3a2a5dc1cf798b4d3645492a332751486a3223b494660e5159e811428ca1b23578651f4a1092b3dee81a6c9887d4c64b2716a1a5315d8b31a53163c648a8458fb4125ea3a4f250c73d90e9983821c9f4c93b2598b4dfe49c83b4c12569bfcb241c47da6ff4ca7c8384cc1e4a0ff4cc1e1aaf24a2660e28e99858579074cc964ec766ac441cbb6388b6790d284a89ee6f5383de1a5ab1c7b9762856a4ad0745b3c4657621b51639317ba9cd234c06f98a9da70721a18cbb98bdc819a64c5eeff10d4c47fc95eecf4d88e91d5689d29d43551668399e5087b9151bd766784bc54d353d255b1f041e664c916ad5d9622653a16650b1cd353c6453a9a918a77f891a0eb12ec4a61e83a9c4ba0ef7266cf8ec34275662b450a74ff838a13fd9f255788f93a0954bc64338ee4bcad9f03067d660e41c4a88b50b3e4a4bd370cf9b8cfa1d64ff8686f0de6398bdd8625c9993b072aa8a93330d3a41d2720e3fabc978fab42cd5e638418a3ab2af50a74b183c94578c7498af31d630d66aa4153076988384a95aa998898aa61af76184e94eb516a262a754bdcd321a13aa74a90d494fabb7f8b341c2a4b38fab43e850a760e29cbb59c9429d5b191ee3de762c4f77fc355ec9))
(br 131
(k 9 15 0xc10fa2bd4e4aa4abb2d65d8fa22aa129d0b12b50b3d8623267d2c9f8a7496970b57b1c19ea93249b93767a858613a5891f13aa12bd9ea93264acd024cbd69cc431cd353894c356a2ec86a4d331d0bd0995da543db1da6ff5884cb34255333111d3fc9723abb335330d0bb7f95f1960863bfc42e1a18e599fc63c2d42cd64afc579866785263a4d9497faec465fec724e33d362641e69263a2dfed3142a48d3928c74cb35620599372557b3459926b50b526d9e26d4e24acd57b4c539157f859c2ccf2759a42c5994e7b57b1c3b90e4d8c721dfe34c99a55255789b3fca29a6af53aec538699dd9e34d5e19ea115e53b4eb208357a745791f69a9c6395e0d6a72669b69b3c25f498ea621ac67a6c8bacbdcde19ec734cbb7fb0d522a426da6ff09b6992593abc0eea97b90b29c9d6388fa9caf69b0c1fd7e0fea124a9d639a624a9d24a7f57b3592ad0262a78aa1667c7467c358208349442d664fad42b26f99a6d5e0bd24637a8537331661be1a50d4b52542af45b3d9a21a5ea6c2152a5ec2c495360a64daa4869498ead516cf24e2a4772f6160eaa94d854875186866f45b0dee11a912a4cd0cd9890f0c6bf33cff868ff4748e82f8c6972fe1af7336928508b2d63a568972fc8ca7cfa8785fc2c92c9c5ad0dee9311942c879ee8da68f72a55a8684fcfcc166c7ca195a4684b91b4353919a087d99a4a293332164d91b2566abd7612eb12eca715266b3c2fd5a15a8b2a66212e53a2cfa5244bd3fb294d99cc422e66ff86a4c2832942c177497fcce1aaf19a504ee2ec61a5c2ec9761d152a13337a6c30a5c99a4aaf2be136ad436b2ada9d531f1414b8972a45797e61131308f23ec552622a66abc97588af24a9315248a6c4da1a8b67af5a6b9)
(k 9 14 0x13a5eb4c609768a8c18fabcc31a660ae42e6361829bc7ccf8191533cc112eb1698b5277156389d2b47d13eb95dbfc5384da5c53b05ee3049721e12f437ba9c0ee3c9029b4652e12e37a6d1960c7d7613b9fa5c9f81dcc33b2669dbfd2f1f13b8793b3063ea76991912e3fe3230cef1f0619de062ae929dd5e1ff03077ab96acd4b82be16837b8af1869769cac0eaa90df252869b9fe8b0bd2855242b0dee55c4bc7da61023a9bca3957a18851d66e8b66a6c6092b47da6a7678668af334b98788fa5ca77faec2b55251e0621622d36b91164391b11b3ba2e6ea966b3c2b624e56a96787fac47f8cd9baa6a23fe322573f85b1d6631c5267e51e4634e6242c33d6af727f2913657a46998e833e92d37fac49496a10b5789bbdd371d1625dbfccd4c842cc4286531d3fd4ec10b12655e26c98c2d223fd824ecbb26c4b98f0b66b248195e33d820d6c17b97614ec112e6784d50d82f74d82ed0ac18c817697a39559fb34c103b8d634a5ccfa4877a689712e679deb2f7858cf1831f18267a1c60bdc9899e60a9c1ac5f4899a4ac3dd9cc29769ae57f0d))))
(br 140
(k 9 15 0x6597260c7c60b3c7d97e2fc5152758b3e5647e1a1625084bac5aeb51fe62aa45494233caf16667bfcd758cac2eccf6189cac5af0d638939af5916946ae447d4e5c9572bc4ac7d7f4523e618cf5c8132a7226a36d14e6798ab96bc35831b23e16b1f838a725c7da0e4bac5fe1feb10b9172978f9fe047a2d733383b4d7a0c399c1c5089c8fb919f562d70a73ee46ff638af18a5cb3cbf102d71596baf430caf2e59e0b157973458f8cb2e64ed318a5a8a13e8cb16260b1433e2693a855e618ad2744986153a844788fa79f6b11025eb05aec795c5467830cc74dd5260d45fe16a60bfc4cd825647fa5d6acf5c89196660c9c494c354a2a60bfc2e4c354982cf12b7fb1d8a45425d3a58a8f451668a92eb51239989d314b1368b15ac9c314b157b1c2846d5793a24eaf05d93b0d522849717258943275ab3c8a86d5153a514af47c629762bd6691d451507745b3d52314bb4558e23e5dc9caf31c8fa2a870a143b3d6aff65830ac430d969b923495377fd444c8615c9864edff15172284b94ba6e2ed1f33c91a77157fad41414f502b50874092b334dd724ed414ddfec15f83698eb114630c58acd23638b128c62b1e729d08b51895ac54130d8f1521615a818a89c88b2be7a816791564808b2f9f4bd448cb4ec549ea5223b4913e592f4534fa4ea0672cf5094742c1f64acf17a8eda49eada1c457a0cfb1558ad45084b946b544836a2cc323ab5388858cf91d3c4c96b1f4181353a62e066e27ab52ae5189cb3d6b0d5cb05af03)
(br 100
(k 9 14 0xff43c5490f5998f131766989522a42d9aa163bec315ee4f485b356649527256a4a4b0b638c515f0b2172581b5c216b36386398253d5e1834f81c2cc56b8cb2a465b4cc5878d3186c5152cb0af6089162b5def0d0fb32c24e83a56af69b15520d743e7ac110f839252d5aecd59833542142c30a950abc2a542cd56c1c50bec3ed4219b4956896a2b4985a4ed76380a159abd965fc7c8598a334c130cb58f89fa744dad49fb364ad78182cccb57986a917e47d3717f3f6183150b57a44b56bc0c5a85c9ae912d61654bdc10762a45862d572d314e3dd8689881c2daec117e122d74d9522fcc735c5c850cfd4f5f8c16bbde162e5a6cd86ca4618d37d883aec83b4d8a4547d9866bb04050bee2abf35e7ecd598cd08aa5a66aa60ed30c5305ae54bde5626631587071a634d5230cbf608d32ccbf66c3c9d8bf9698254869ae4d72fd9af78681869d22a61aa55a1eead24e85a859b0709f95a27e7f66a862afb22a25ead3de162b492b364ed705dacca73dd5269c358f31)
(br 96
(br 152
(k 8 13 0x19ea918a6397e61c4c6397e22c7f31d0f33485b0d662ecc321eb35cc1c0a13f98e5ec551631c67912bd3dd86d70b335cc7938bf35c5195235ccf5e89d2f58ea119ab98abec6b85c94f070a94b98a19aa95cb3c40afc9397a204bdabb5c5e841bed5244c53b5d8ac78a91f2fc6794e83ae42a65a4ce3ec5698bf099aa4cf5c9335f8c753c1c4c862b1d4ed77bcac7fa0e5f8cf11341d8e1dd76c517661acc669721fcc52a2bb4cafc4e6765f9a65d90e2ecbf7f986152629a7575ca9e1e35c379514cafca71a619a892644c98133666b95f8996b95753a4c12e5c946d713720ea2bf4c86997e933fd4f3b136639862e5295fa85ef0d)
(k 9 13 0x3fca72bc57b3c4f55e5399e1a49129e9588353abd8ec527a628c5638b512295113123279ea16a1053ad67a15ecf3dd1a40e16b914e14e9111ab94598ec595b5c18a46d72cf0c58db5e5612d285aec563bec63829d770f31d6629c3dd4e63867bdd362cca757c7451d8e29e1f1362834d4e29d8b0f11387a06cf067cdca7c6d364ed4e2069db4e56f75c8cf29c67a5e578afa7c2c57b145a99e28ca3ae4a3a658a0df4f85c0c4ed374d98a8588942cc58d8c595bddaf0d1f633d8a1730735d660cf62aa4172fb67869a557e2fccf2bd8a315af1b0a72e5aef795822ca7579f614f2fd0e57d76264ac5089d10ea1aec55aec56385091d4a90b5c85fa658a314b916ab31b44c86f61a563ed78185798614eaf334c319e1754eb954855d5b53d3b53ae5a618e22c50a9d0f130bb53abc6785d9dc8b53ae58b0f0b3578b9678b36384cb34498c737c757e2c4931264dd449bc2c518a34cb15af0328e4ed0b34c4aa6e3a1dd9a264c31a62bd366f0cd21e67d3cde6194ea9132539861bc53a4da6775c903186638831c4ef511034a98f0b6bbde1b29))
(br 92
(k 9 14 0x3dd22d31f622a87aec47c8f2bd5a47cc58eb4ccd83855d9e41c67a8596f795aa487846d2743d9ea124e87ac59ab309729ccf19eaf5490729c9c8cf669dda607748a5ccf0af32ed2b50d39f869a460e678cf19f0b20e67b4d16cd136478bb30cee47ccb2b2c34b8cd8399ea97bc34679ee2d4a93363e0914b9a6f733c8795e4ad9ea917e25dee67ad42cd5e5f99ecd8683150b4351557a445192742d22cd1ee67a4e85ad5af030c52a61a1f608783a3443ab5533f8a85d90b42c34234ad8399630c4da56cf21e99a56cb86aa5ee47c67a1ebd04aceef7067d3d2b7ba161b39044bde1a33c9fc1d0fa2aa44684b99efb4ad5a33cbf0cf3fdf69709711e67a2e6687c1d7b1569869af41a72b1525ecfdf6cf05eb3d165d822c9799af5a70713f45b5c678cf4588f33da62eccf11651b5e7f270bb83867aa45f99ed386c3c32d5252c6b97e49449d3da6910d3a7d5c548cb69c3c4988b1266f4d840a6d7e17e93698a922d973386bdd9b31)
(k 9 16 0x18aa919ab3152939a64b48987d95c558ac70992d5af0318a35e061515ab5dee35ccb15135ccb7ba6ca966c348995e18ecb668c76b92744caf093b1d96cd2063158ed73d9132bc24ec765b34818cb3158e26cb566b5c9644c49d9662abcd7196599aecd22657863b2d9a334c76b92c31e2624ecb3150d578b312763b2d9a31cb5335ae630bb24e96b1e263150d57863acc49d8ecb66819b252d6069b315af771392718f1310331c7765abcd71aecd22618e54b2cc5579ae434ad669132bcd715a86b36ee7522632cc54355e2cd9a31dae6922618aa94355e2cc63b2d9a24e62b1c63966cd6b9132bc598c765b348198e31d8ad7bb887c4caf0c765b3440d3662b5c4e7b22618ecb20663b150d578b318ecb668cd1066591b7da4e62b1dae4ba392744cd71aecd15e899ae35d9a4b24e31e262d5ae35c93952b36692744c81b5c599aecd1392744c5ab5c6bb349765226578b56b8b335d9a44caf35c6bb34966367c8c698c532d5241d0f3356618a29da70f17e6584da62cd6bbde1a09d4557e1066d2cd9ad78182fc2fcdac58a849e2a7d335671317e335670d115858368fb1562a4ed713a2548aa84c58ea5a276af35d2d86c1d8e93)))))))
(br 96
(br 107
(br 123
(k 8 12 0x54537211464d98e81ca4344c72be534b0e26891f44851b451a9a847d6944a52d14dd0409346ae6622a28d20663c2e5223624d3246da3311513f8c72a27b469031ec6898e938582b8df034dca454537219b889146d11124ccd424d035195e1ad728d3146893b4195d3352a9ba0afc5195e9ca620835f98649a948d95f9da8c3e8e252d3b41abc5795f9da9e6a14e29c32d05064b099519864ad4e6b549030a55f94e932be16c9)
(br 129
(k 8 14 0x27a5fad42e6329f16a9b17266aa42d6928c8bf30d33b689f0b98cafe9e465234cdfea304dafc3da8e3228cbe4644f93651cf44dafea23259b1f232464b53363e12eb326d7f0b112688b327caf13e57d2ca323e47e8223e6b999a29715e2be9690a0e3229e6f1065199aaf14166c7d922772913b137b6cae528d26e41c4cd4f3ec56764dc57ae657192663e9a23984d20c94a555e9b1333466ea7c2d7e9305fc2c8ec650629eaf0af49a161dd36c913b49a164f536bf3e885a329721647632bf4c8418e33b0a7a0d5e5fc2c9fa9ea38af51a7a9b5aac4335124852a42d0612941a8e462350b5f8892fc4486d2bcb12d4a791a31a8cfb491c42bc9f5a89dc852e5fae414b4f858b7d9d0708751d3e76838cb3c4c9a23448b28c1ad16b90af9e96222cd126546838c89495e6f1066393751a640db29419372772951b457ec5)
(br 141
(k 9 15 0x5195ec5146cf2168f9620b1a4a559e52d2f44890a5ecf688a725e26e42cf19ed191a5c2243e94e23ea7449fc53845cbd1319e8fa8d133514e58a6c22e6e14e7f2be970b9c8a733cb92970b90ad44e59e588a4b3d9a19ab12931529e9c88ba4b3d5227ca31467f29c66b3c2f536b1a8851c8b52ce445845a94a346d258afb0a36782ce6ea4d44fe1a2cf09b492553626c2666222692b3858892644dc954d8771a49951cc58abf09b5891f538bf16651a3e8923e57a9e6a4ed4f1671f14eaf2b6a4a7b2125ea7cc616c913e27d7e2e65e13659cbcbf8589b16a9ea5c2f85d5ca8e3e2aea7a7c294a93b97a8b26e5c97e117332d4265175797a42970bfb6a7627c8b26a8c5196a4bca3a7abd9e26c9f2bc3454aa3172fb1461dd4abf6287d4c45aa945f89f5a9371c52f3b13e5192e5f58895a5c21cb15a86f1ac59c7d2e850b15a81acfb2f4baf426d6222d9237890974b14babd4f19)
(k 9 15 0x9b99b3d0b13685afc5893385b2427719538a926e958b59d93b99c65624bd190de5294eb509329e5e1f55ec90d149afe16c70c94d94e29d7a136c93ec3ed36cd548b513958bed3e2967f33c26cfe49b244fbec678b94f8a727d061729f26c4654b35a9d6a26c49a9d921e44db35f73345816d6645d0464b0c679212fcfe58ad427ca93fbec598599fc3f96a89a484596ab3388c30bf858feb53ed061f6935c89d9172f3fd4f4b0c94d8fb2324dcecc64651f9592d59c9fceccd5489b20ca75e88c9867da245485acee327da0c46526b94f8335f61f632cf16a4f99a890938cae47f88cb3cff2ea9d17334b89b11acf1f645b144f9223ed9a892822044d94ea964a324b4c927741277192dc7c14e6526c22e7698a244494f4b64853a6c59ca64604a5519da256ab311241a2e5a0ff3328e7f9532d7d9a422c7d25e3229d921f57e2523fc4c44cfc5498a8cccdf6935182ce53232525cafc8588d27644e967f0b3a5c2c58a6e7229ccf2ce5233d72b513616641936459fcca2cc8b19b413889593645aa4a52454ec909314ab1a9e4219f3b2cca70fa3c8b940a2d46294958459c676cf16251a9d6a06341cec3ea6c9d9369f4ac528a3ae4f214e5ca05468b99c655e1468914e46c8c8996252529538872c4a744ad428d123fd4e29458a9d6a276a34684bd4e5a8933eced071908d41849916a50ca9153897ad449ac449a9c30d1a8ca8d12c910a4692908349c64fa24ca344afc4488b2c4328c544a8cd214e46506b12fd0a5ebed8f15))))
(br 95
(br 144
(k 9 16 0x5c8fef71fe1031d3fd2a898d323572bb13b4dac43dccd2e6762e469972f7137298e8b91768ac65fe3dc236cd8fa2a7bd7e26930bb0b928536f78e895bdc5caedfe6f0578f751d25024ecff6384655e51a4c46a32bb2c52a10b464a340a4c818c6bb5c88599e951a6b90a164915a48bb3dd73310c74de5234d731d0f6359763dccf2ecb94d9a6ff37ccc5ae7e2acee1ecab4ed8e20c41956c70f74558ea1a8833cbb5ccec679771319e5dbfd1a4fc67a8c47d1366a2a83abc4ecff9b91d3fd63030899731f4391d4c4952e60ebb04a9e5262e5435449f42a0615f48c4cff47436ae682f74d85d99ea519e47d76b919e2e577310a0d4576588b98abfe3220e9fcc44ab351328e9dc6497a0e89d2e16991268c848936b124cf7a488ca533712e63d254a12f1527c4392ecf10226d3ef75c840ca11f5ef3d1ee8590b2cac44dd43291a685ae63a33c4dac4a8a2a67ae5fe1fc7ba6d0b89ad47ba6242e3a23b291314d9fef714a7f8850d2974db3e6e42ccf3dc51d32bb0a57b97729898ff23e4dd1d3fe0610a3ca6c21537417ba4c26d0a398938189b4bb3c858499fe854d87fa764d1366d46aed72d11921f46d8c83e8db1909b8ca16ae194c9a494226c69ae469ca44f52969a167bd263a0a0972a4d7dee8fa6d0b89835d2cbb4ac9b7f93717743324102a3af8d21947b95e5d947414ca522d57264a6d0b031bfc9b3e86d0bb36a6425ca3b58c647d76815c82a9cc398d63ba146d52c6447c679a5290e647cdb195281b6320f731a4d6a815cb4e76a7)
(br 140
(k 8 14 0xff11f7fa76a525ea8818e3453f37a8a944dd1f3bae67655c8590a42d334bcde631b06d2152d1565da3f1d05f1dc344b68329ea33b5287db14cf14796aedfe2c4c512e0aa7ba5a36a70fa5b4ff0ef1d4a87753aed5e2ac871dc9f25c4093e3ba4c24c831ed024f8d33b8daa707720c4ecaa7b4bb3c27cf6438852bcbe3689f2d94f2bca8ced1f3baed730f10e9b85dc1c8384de9e7d2646288367b46a2a510b9b8cf2a2bb83ae67655c264d1a8a669707d344ee2cebb4bc3ca096a68c1e3a4dcbb27695b3c282b94dea31f7fc0cb694e16a931768131c9589963a9cfa26c8325c870b583a7cc710a18d5e4f87b63a9d4a20ca728e7d90631d4ea5988a79f73b2827dd24518638793e0d73b3ed8ea77f89b149a784392e5b9dccc7f85398e76b523e8191f3fecea30f67d8bb40cbe59d333ecb70f13343d1a1e4815aa7d7315)
(br 148
(k 9 17 0xc70de3bb341f55e898a09f5176683e86b1f67d29d4b3b44d8f151765785d9dd722951d143313f8b92665aa4ccf12a3baec89825d325a8cd4ccb69310ea79d8a73d853d2acd5d98c3454a988834dc99a2ea7a559a899fe6a2ac2ce767dc544985b4394a57d2c5794abb6285da76a51f63bae45094acd1767dcc5a70f13626d32234469367d0c59790b9b90b4b891cdd0735a6431d4a5cad44d9074dc46b3c4dceec552b46761bc43d8e5060e9321631e665a8c568a963b0329607f3b5295e2859a077a8aac286274b1225785461e9bd1c9bb3d4b3b13b1ed2a1ec775095e55b34fe4dc9bcec4192aaf0a59acab2ee9e9dae48aabb13468cd14a66d74aeb44296bac740c41853a4c7b14a57a0d2a4ed13126b968829cd73b2bc49c4d8f4b8584a9a2930cd4ad1c24eba6689709f5d6882b8decd81cdd3606f4aa6ccd07749ae4638a74aa95a6f7)
(k 9 14 0x2ed030b4a6e6e53bddfe2aebb2aea3922c547c5398a5a5770f2d2f7898bb47d0f136499770306b2ed3e10a81cac498ffa8c7d36f75c846bdc48c547b848d7e2b1307b7b97611329d23154dbfc5d9ee47d153dcfe2ec2262e41a27154db35934106999a161bcfb0fb58a165dc5d124fcaba7c5c99a770c5ab853d5e2f3d09f0bec79ba2e1125cb4d9b3329e16214ac74c9935d08525e92a5a9f699bc2c5258e22444962629a455d0a50a9e2e296a522466a666e0ef37177175cd463614b33532649fc16d3222693226539dd925caec4b8c93f9655a55751d76176d167cd466972d30bb7f94b2ed322ed735122e28cab10ebb68851aae9dd2c42aed32c5878d129d5711a6693729d13335436911a25541498775048d9d8aea949b2a24b8fecd50a64a889b334bb8d8bb8b9575a458d762749126a089726e771579ea1e45cd1a8a14244de245a2934687308d39a7c7750ae44994244eea2573b3feba0eea166b25ee45cff2144194e55e2693147969f62950624ca15395d2835789a64a390b3ee2e3fc4f8b2cf1122c98efb42846a24a389ba0965264cc518feb331d434907d94e551652611346b1d42c911a1f4851268d40ae62b31))))
(br 89
(k 8 13 0x25c3352e43a3f0f066c5e2a0fb4b91315879fc578649fd1f8d823655a24febd47c8dabe1ea71925391d3352e2e4cd2bc66c562e32497192324fb3fc5466c860e21c68a3297057a359212eb928e32334a37dc5420f519199214e4b9f44552eb98cc85fe21c2f54e4c5132728c9a249d6d0eff08c9e4438ee8d4f94e10e56dfe9dc649d9fe8d4bae44f92ecd17244ccd12e46ae4ee56e322e51d838c95395b8b80779cd2d72790f2951479ca5313192cda7abe1ebb12942c55a96919f687c54908b53262a2c5153161e87898c943cfb314878b50d645a3446b24d21130f48d193e834ac43fc4df7157f850c548194f87a163fc8c8e34f21f138aa4c90a1e44c4ca8e2aa703ca4e1e46b155e2552125e4bcfe5387f07f96a2627150a13265e4863a89c2d86c7)
(br 104
(k 8 14 0x5cbeca71ff031fe21e260a0a6a469de3e9f20e7da5d7221d4f0f11f5c89f8994ef721e85883c0c439f689c3d761428cc7c13ca35ea3f0f5391b4c52105b0eea3448c3392164d94f2917a44c830f6a750c3deec3206898fb85828e770f23a898ffb2885a44509194a56aa59dc854e14629e5ea53fca388752d47050ce52d43d6e1f136283f93f1306f858b6c3252b507b20e770f7bb1c7f98610aa7528973ec51cdc4ba9c9b9f62e53b8c89714e9ba84fb98cbc8f8b923ac32a29da3a9b9bc84272a19b8a14c5f7138d877187072465a92eb914a5ca0e0614e4188b20d7261cbc5c8a530d0622d4f210bb8394e234a9296767fa1c30d4ea30c729c54aec53a8eb7138789da0c908c33fc3dc4e7244cc312e54a6e52a11519da0e4c49dce52989c3deecf)
(br 98
(k 8 14 0xaf232ff207073dc29e3e839eeab0f75ca2627c45abc8783843a154f0f22e8394efb1fe28e62899131473909b28e72f79b90326e53cc64628c418875c8a153ccc4de620eea52bc45ae69e53c6c83c0e3212651a6451a9c4753183829662a153a2e1e23a89c6c3fd262e5170f7db3c839062854e29cfb52845957070f750a9e623ec40cf7509f6a510f8cabe3a41ca712d51bedfe246a0a367ba848a8a17baac52ee6a094e4b44e5154b51729a7c3c4884b4a13fce54afb89b1c6386512b290db19538f725b0711550a9caba6653a0e45533266a76792b45dee9b98851b1c9ca7c4f4f79ca9c8b99e7b98e2851953a945399e2826f272a77ba6e3a45d2b4c47d8f74db3c1ae5e41d2f33d0e518a307798a768787887294817ba9d721770710e7b92f266873dcde9b25e96bedfed3)
(k 9 14 0x25c499fe3fd3ed30ff2163fc4e2ac708b34c8da1e69a5d4a6189b30c4ecee61c3cd397863896b4d2ea510f4bb0d2a51c3bc3cc789899a2c549329710f3b854cdd2f3966b3c2c60e8b852b3e76898c70bd63ac4549368ca8dfe0d39ea6317226cf8d91512a51b0cff0c354820e5ec38caf42a452c658e295a73b87a9c8aa0647e1e1420eea14663f1b43d4e5043b93e12e53aa42d89b519dc1ad229f9ba844fad48fc3dee1523dd213bc7c90c1c26d5e47d074b92153c8c29dfe40c4b94f150977fc863e25487097998f3150977fc860f1906f8e87b9be9e236262bc25c9f3897ca09de0e2331f1163ba5d4f0f09749bed762ec6188b84f1b6534f4d89f86ba7a6e56093a7ca4a0cc60ef722a23ebb9089b09197cac4868299c1c99a42a0c7dee136f71214daedfe97146ab897c860e1024cc506cb2b37d3c2573b40cbdee58c94a0e9ea1c7bd3c438a321d161ee94ab6873bcee1e0ee6b11b3b93b46502a33dd218fa9da62d427cb6f7066a5ca78dbec7d8f799843a9d6ad322629c77548fb29da70f19a899ee919337d8539ef570f7468f750ccda61f68d0ee45a861f311f68185b2d5ee33483c0c26e665abdda60ee45a347d94ea90a8a2e0e7d94ed387ca4978a7abeae29e879993747c5a48ad969e14f159dcbe36107332ae5aa3a83cf60622c3bc7c21d765451707054a2d0ea7276fb87c646189f5a9164ac45a6d2e4dd2b41ca713745a6653a6e4630ca714e77117078785a897539654ccec81bfe3241d1f12e3b89b1de6e83a2c81a3e0ee9722d42c32d48e88716a8129676a769c859eb9))))))
(br 104
(br 123
(br 90
(k 8 12 0xbf33c65aa4c907f41a0e2fca8c1d8e65841d2645cdccb2421a6a28367ca42066d41e821371f40d7e22d9e52d0f23e97253072524a6a290afc136bf21d4a0da38ab7214bb2c22d0fa893790b3e76b91362fcf631d122fc5a43fd757e24d8ea5143106a596b3e522fc5f9ec15d429a57e65a94549721529320ccb52b3e431314e26d7e40d1f5d9962fc22e7acb17e9b0bb14acb5cd44678cf65aa642ff1361a49ba6d0bac97213645d6433e7751041a9441a5ccfaccb55220c8b42d9247c2fccf85c0c8195252d2e25cf627f3b51854a8c97152cf45852a2d031734193b38cfd372d948a7206a316981a6c4d9034188fa1503af9ec48903b4a5240d5264972324549925cc7ebe40d06970f645c1e82d7)
(k 9 14 0xa548b0c3162661b1c29d864ed8e44c2b68746a9d7665c3c538c56b98e2e51321e8f86d65a9d76c91362f62609ba1537310abab33142c4d7e56c4ba6c9b8c9a791b42e62bf0bf3089fafd0b136182268926676a0a52bf262a0a6a5053162b25ae2445fb5cc314264889a4ccb1cd035f8a1252bf42a958e2fc648c54886d1e5371312e64b0d772d1368989b2348994ea1216c9618c96b89935ca50c989a343f879214c681a6c9fc2d7e30c8190aa5187370a529d1b0f28685b24216b16b9071ed220fe7340c46a154abf63825eb22e4a3c4c53bfd1b0f1222653620e36d0572bf216c95dc8426dae658459dc9b13645a0cacb2d86034cc5373719ecb1fec70834392e4f8976788f88b83c948332c63c4cde26c45c1c7f9ec658ea970ee1d4459a53622d96cf9bb0d4246c7b226cf1fe33d070779da3e8d5caec2854e25a8b41b0c528975c8909eca533dfe14238b3ca70484d28baca5d86cb87843c4c7f84de768f52b1c2942454e47cc5fecb12e0d64b9070744e5a8186b1767714390a72a78f84690748a9c43cda21f293a87598a5d96c312625c85a4c85a0c920a79593185a4cea44d3712ea718e8308f258d641a8e762429745b5d92a9))
(br 99
(k 9 15 0x21cab6299ea90c514e89cc52954833d4b19067acd4aa9a88a320c438a914ac5518a9588f35b14aa72b63c917139ccec5f8ff2457614ab52a562cb2325498a0a959ced9e0a5a78a5adb144390651976cf8988991354b3d872d2261531d44c5ab5eae2fc5a864aa4b55997ea544c544b3548b142d6ad79d854ac485afc4c57f3b10f17d8b130a344d9ec317e42c3f93ea958846a7cab1563d8a342afd8ad796c6c8e9376180aa21a0d1f196b9fe46443ca56a0cf8cac49b9af1b0cb7f89bac5ae799c84be5267c1c5d99ec30bf858bf628a548ca8c1d62d796c0c17eb52a63a899ae276a530c49a76d72a2ff12f4591d30cd7a8ca54e16aa50f25ab5cff226226b552d0c5a87914aa3a15ae7fc6429c7732c871a5fe12655c1c55acca8a069da5a5a9031dcea976b89752aa56227f1330c41d862a5ff514657630c3c96b5101ae76b5529874309d93b5aacd4a4ed237f8a120e9ba272d61aa42d6764b5596192b16653cedff19679070cb29e762cca76183ca4c8b2d5af2f20e2ad660992a4fe58cb6273f2268cb3c898871ec53a2696a449da26855285990a99244215662154a936bafe1721)
(k 9 15 0x5454a8cac4544f68da9c478bf17e4ed4a7fd4458a2d4ecb14e4f81a50ea74586921cbf4b8b32a27da0ccb0a9438a790a2d4a32c2851622d96a58e82a6b2538a943a8e261219d9427b32c2c6324eccb90a2dfecf09f29cee44d7a6587d8ff59a1ca31fe6588d316269f0fb7f9962ccb123572970b35184c972b343a9d0a10ea73fd131661593cae60e4bcc953846992ae9de273b020e873cae6b20f35914f5d89c7c44d1613eb93cb2d5221c538bf21ea2b908747d4e22c43ace76465fe4e529116a789a14898b3545febd113458ffa8b2d6a41c772268e91fac9133c93b1963254f3d45d0c2b7599d9867fc641dc3891a9726291ab6a79d898a9d8614ebd32e3a2fca714ecb7fd46420c55f99e871f6097389535983a26c396aec41d86234cf143277518797e2b29767c85721194397e23eb94bc85fe087ae57661c1c21e875dbfc7f90f25d861164bb0d9607790c8c43c3c484d665a5d72cf0a318a838c824c6b5cc7c5cb3c8f99eb14b91f07f59c2c1fd46c503fa953614a7f5187fa0c714bac592d75485caec2e5770710e11f54a328725d76ff12d42e324fd07949078e84ba0e93136bb42d727fafc19697106232834ba0f3b52887a328710e359195fa5d721532113d45c65fecf02248f54a8ca3847c8cb6cfd460f3379ea6d6214646d2e28d171967841d1c6f1373f8dea512d20d4abf0de4951f4a5213f97eb317ecf85b5d6b03)))
(br 100
(br 102
(br 107
(k 8 13 0x8dc7c6392e282975990347d4615a8b3ec638b32b516579c526262a510224c8b38ab4ff152624c55a5a941578b48ef4118556f7044d051b15f218f8578fe5a9c48120657a2e2a4fd0346c3babd629b1465993640d165055e25a9f95f21207290de458afc964208b2bd666510238ab6827dc55262bd1b242a09844b91e40d36b53ed62266a08d69322c44c832565225e82ab7baa455c5fd2d4f7ba0623f033dc4babd622bc5a97255a4425e367b8b957ac67213353dee934b66224c9746c3a9224c8994cd2b2d09397a2c589254d8811f533498a54bd1625d074cabe430b)
(k 9 13 0xd307f8ab1c2bdee098c5d2e57c1da64d45095e285f67f2c450a62f7142988af909f70b63ab41dd5e7b9070ee40abe6a85840a42af4d8bb20ef720e0daa0aadee8f1338388fd049120e8fccdee97090a5e3e2672183abda6b911f4488bd0d7625cbb838bb7f88b42c26e829094abb578818e254ac4506069a8b154ca450830ab489116309f6a13f94f25a57d0c7dcc4e221c8f0719695e7f2769589fa37414c69e9354c5407750ce53112b21978a14a496cc461c867e2849357c2d8eb312e63a068f84c6530f47d261035c92b414c57612e30a85ee47d31091185432923e30e53031f62442be2e81a489141c542f92a52d3b41bdc81859aae3e24b3140c57c8481a42955d8c713463a4c4c89990abc31e4a31d5649676a13ee2a2528bd2c98cedef433f89bc0ca0a3690c7c3f89729317518995790324d7214645d253ecfea159c540afa0ae5024c4918da061224ccb4af90aed360eef727f030a325c4a9fe5a5789125c4a9fdeea118e31d4215d49cde36091a7a669312e3fa85ee1dc8128c40917509fc3aa465b3125a2cd5e2bd3f3b8b94b82bcee3fc953f638494fe5dcb452e4aaf83c8616bf))
(br 138
(br 99
(k 8 13 0x3fcd31fe14e44a8d8627e912a48b89a84284539f6697f84188354a85862766911647a26a140d4a2b32157ab42d526508a1548439c451962439b44c65e3ec8b58a433b1219f8b59691713528fb1f6a10e2509632d089349428b7f90311654a85860e2569535910b464c254c8420c8b538fea157acc7f8a144cf74647bc846d5282347f50a324ed59226a5908a114359a09855e40c558fe42e42af113498fe44e16a148afc3087f24d21528932bc5196653cc51a2bc714856a3ec612d44786d49c2d6224c498d257a0c8f0933ad0449c845388d20c8f9686f29d273154898a0c5fa4d0310642e4211735a0abc55895a4d4e3dc7ba6b41579c48192640c9385a2522d7)
(k 9 15 0x47caf2263c8a72bd62cb1867f890acc21dfecb57919186970999dc1d7e20ccb24325504a0a42489bc8598a20491518ad2e6428b08728eb25888332caf0f2579bcc30fe579fe8b90aa42b3414387f1125cd05461367f90844a8c1e5469b58ad5af0305cd057e485ae2e4cb618c52e4a721646d3b2172157afc256a75789ad056ad740895848d05213295a9a94162832d045697321283355ab2c2458a40c6932d6a29e914845c838cd48db15234157b5d162262bd1f41b1450a9c48823652916190f4e56222e424bd0730c459063f91e83a468221ea723e62cb08b908cb2be52d2665a9c65b0e6232c9323c8b53c65c1e82d754bdc04daa5fe871528f152a710223c87a8229a9c9b10fa0c1d22af6281555e24d03242af31522815f8bf26c504aa98bfc2c57e53a9432a3245c992091311a792a4e229642af59890a64a9116b110f45a443de42a50a78784f61e8b7bc4c83a1e5f9ef311314c9362328722d4a137315488f1eea731522ff658378f72dd05191ee1e57e9317f0309b3785f48abc20e8f25c87a42af3cacc3fcf78188cbfd9643d211369157a2c3dd4f41cbfa0a428c8972fd9623283a5cbf818bf0c54d6834f24258c655e6d5caec838a73dc32d533152887a9d5e2b47bb144088ba5681578a950a9d863dc9720e4ed4eaf11e4b95e7915e1ef3b53ad43ee1e4ac43e76cb7ba2c6591e276f74b84bac55e242f72431f2bd4e6d5c87b92f1f0a94792e2a5362b69b5794307142fb1175791e43b2dfed3))
(br 144
(k 8 13 0x58a9c3b9960825cabd6647d7e122af538b329d522cc5cafc57b2c57a9e32bb17e17f3b578599965faedfe2325489b5aac48f96a1662c54b4757c2daf031fe9d85faecb115e61a2729a1830caf94acc3fcaf4cd62d7548bb2c6322264bd3f6191357acc8993b44d22bf04592656566af14a4b922bfa389714e8b24e5ed785b1c6386b2269d9ed7e184b56584bb2c9dabc5fb1c579071dd72538a75faec4ed7e206af659fe8607757b2c89986bf12222d5e20d6ad785853b0c29dfe20ea722622e5e22dfe77618ad276970c33ba950757b2c25483a3a76a09474ee1612f3b0af419413baac25e064eceecb07752a2ebed754bdc54a627f895a0ef704fe772b187072771f7b8bb3dc5dc7dfe97036a5e3e83abc9783bd6e1e838771b43694b3b8fa9d722bc0daa752bdc4f54e879337bcc4579767bbfd96d3)
(k 9 15 0xeeb932c3b94f44d5ec50c532d5e42cc52c5af0311330e1614e89abc478ee5794ebb6288d42c53b146292e1b4629dd4aaf6588fb149aa162958aaf6bbdc0899abdc57c2daec7052a9caf6282b67753c3cff12b47d2e4788b5392b47ceef75c9311eeff65b4c7f9ae2c4cb162d70d783862ac54af75782fcc5438af7bc4cff162a55d9410d785ac58e14b2fdae83b1441d9631462abdae3157ef70ee45d2a40d9628caf40c206bf5195ef762aec469131ef31858156899abdc4497e5595e58c2daec70c37b8bb7f91741d5e1ef311627bbfd96d348cb418657c2d6642c57ac5ae12298a3d07083cbd5944d5eb31411e5132c55ecb04656683a1c9157a9c8995e5d9622bd4ec7878a723e3da5229e6232ca79cc3c618ff658ff20e58abd8b2d69883abc5d98ac30cb5898aff0de57a3e8589528d8a5053958b5e062261ed07a0a624c4ff6987b2941dcf683d04508ef3161b14284916184ba0eaf12e83b0c91a092b25c2767762962a59c84cd0f47a941bd1e4e54eff1fe3f90787b0e62cb16225ca510b3a8cb9dc1e5a0a562d8453ac6724ac5587f0713aa459707a08b10ee65b140e253cad2620d2b3b9975d09a628ea0ee75378c50ee75619172d98b5deea910b6b8d7588a731c65cb5a62cc9eb2c57922a7057a8d4f1917265ca434d1f2bd722e461a271f2bd662bd1365d0429c45abd96b1878c3083aed2e41d5eb91865788faedfe3fd2942d8eb30b17fb2c85897112a326d62d7818528a530d52cb19619681a5a919a844cb44bac616d723e619a625d0765825c81a26d3350ab32e0ea96bd05eeb5))))
(br 92
(br 144
(br 105
(k 9 14 0x9b27f2b136cb1424be63071362c4bb2769bbdd9624c27996bb83bfc4cd6228261cbd1f5d82774195850b0e0f3f141958c35060e4cd4165cbc3e9871f7b8f71770713626c6b5dc7dfe970ff6587f8ff99a5e3e13f7fc9426cbb7fccc49ad60eaf0af83848c94294ff4387b4bccd6225d0712e83c542460f25107309078a8bd4b89766ccc3fe0eb5499034fc771fe8fa5c1b64a0c281998815ac1d760b5498b54dc1c4ad3b40c545188140d366d0f25aa941fe6199986977bafc5791f4648ecad2e838931763fcf6975f8bf47c54c1cde1424ab34235366d09dcacee24e0e4daa64a4ec9faae7ba6c77276276973b8bd284919fe774dcdc99c1d1641c9712e6d022e7f2b3b88b8384bd37acc643a8b2a3f3f2ea8536a9618205428722c9b84adef3b5fa0e935ab3c5f84b91a36cdd9e122bf33d0f11641c46b3d532f20e97867aa467ad6af1d4982974945c1c83c3cbf04666e959ac8754b3d4241d5e15e95c544bcdc9595f5fbdd0f0b5528a58ca1e25c8b12643916a99bb3e760a98ca5c54a56a115b4b9dc4ceb60c65da062a678b552cee3ea7)
(k 9 15 0xa92324fafc4fa9c3c8549194f9ecb39d85fa329f2ce3625d9611b3b32c2e238ab2a74de76565971941d16cf0976b8bf20e935a8d717e465ae35e4683ac44ba0e20cbf6ba4d5e22c0ee83a2d1b0f46445986a912b54a86858ff56632b567c0c13653aa2ff297075a8ff41e4651c266979dc7c2ac9798c1c65a3e838af5388741ca75a9072ae0bf4781c7d2eff8c857a469b42c5793f1913b545fe83c0d7e27e4595e61a5c9f916b51253ba0e790bf29c7727a29e2aaf898a79d85f8ee53ceea28d05751692abca73b8af83aa4988a74bc57d1dfe12e5f8ef6b0afada9e771987aec41d7657848d16a115e4592eb5679070b55dafc2657e0de4ce8e4ce468b50b3d3623ed70af4cca8a5241e468b5089325c83a2d6acf54897a7e8392f33c5acfeaabf85b340de35ebea9838a92bcda1af3f47c45d7c1371d958d79f8c326e3f514b8bb23e44e8647c57b2c7fa268fb0d371523ea1854b2e562146d11d378bb7f9c5369713f8ec1d6a3fc2ae2aaf14336aec27d5f498cb2ed027fa5c2060683881ad4a1aecda234814ba6d7e206a8afc33e764d8ff19f3ba88cb136bf116cfa1ad452a0e29d2e47c8e9bd9625dae1accb1869b20e4d9fe8b1163589722d96b567aa66e32ca08773c96abb13e32d1633c9f22d5e2b73b14d5062622c779dd0d768d1962945052ecb116cf3b8ada86bb1413b916cb83aa61ef7))
(br 102
(k 8 13 0xbf17e6bd046bc8c41d5e42dae678a127f0b26d7f031ae32d5225c935f8cb1264dafc116a91169b50b3e6e32c4aafc65aa682f719f0f0b54557e544b54560e162af126bf878999165aa8448d16b167883a1c97142cf1424596b5912232e826f16a4b88b8a937116a167a4deed3024d564b946d709722e66cf7d9331273f13685a8c65aed7e10745d02bf266cf6985da16bf35cabb3e362ec4bb3c2859ea9045542935f8a167b4e1e266abb3c23d96a0aac658cb54c3c5592624d421429110228523414dafc558a1438cb3788b9dc5f91ecb08b67a850229e2fe4a2fe66a11960c2955fa574149b4def31)
(br 138
(k 9 15 0x8d19ea919e2bd7e216bf6bc0c2ad5e67858bee0e5f87944ca8a342bcda2bcf2c5057d3ea2a987aec29e9d8d732d53515a853e861bd368b186659ae55aa6824ec4ee0e8989dc1d96a987bdc4ad422fd2f43c95bde764ec83a1e932bc579073dd27412c45794e6787ba1ea733d16a1a7b4c282d745867a1e876190f28cb109387d0410f6783a9e6bccd5e41c7f88b6bd0422eb222cafa085fceca7a7729a8c3d6a129839e4ac8b59d90f94a1c5663e9188797f4f14687a9c47eb2b59da044f91b079b3afc97ae64ceceaf8f94f10f5915f678788b2bcbf08b2592653c99d8d02798382c697519635f95443a2c8797eaf0bf2d60e47cb2cbd0f4395728d0f4b9e5ff4112e0fba8afc973690f0b332c7187a2c7fbecf2b15d8bf43cff13330e3e3edfe970a0a06761173b878b1afc30ac49da8ca98fa9c4d63e5065e99c1da7190cb5497e038a5c8f65aa61e19e83bec5592e21d1b0f1577f88b87c64a089b29d1a8cafc12e46c1cb38787f99f4741df6122815fa4c21dfe839077d8f7878915fb2d7617ebd032d0f0733c43bfe663dc53a1e1e8b07ba054e2f57ea307fa1c7f99eb1102bf998a7116f70a79da1c4ed02bf878a717f173dd468513314f9dc3d0e32dee45cf722ea751aa47ba0e5f89710ea72fc21d364792f57d0f5397ef79d88712e47bdcbf659b5a731)
(k 9 16 0x14e29d133ba442451a3cb14504ee5456628c87988791469712e8d4087d9669758c648c919878659670f4655f0312e5299667885936915581dd7691176c587bdc8f9175791f7f87d96d33678a533c8ba56a719e45c7fa866333142a08ff98a8dee08b478eef71f6cf13b296324ed16224cf3ba9e1e08953c3cff1369591729cee23ca74492b47cff4bbdd22d311a22457acc2b55f5da0844a34569293bd766220f3b27caf2761e4ab0fb36c66b28714ea3a88a72a255d2f98b3c6299e246a733e5223e9da62a733e7229c7da0ebb1f6cf14ea3a8c3da60b38f977410b3949fe6b99e8b1ae67b0c12ed79990e35d464cd0f17667a1ca34590f33ca361d460608b6b987510c38399ea106ba242e9ae970df0755d041268f1bccf23467a9f69a889733d4253c6f12f47d2e83a4e82d309733d4225ccb41e824ecc32eccf1565ac67ced17070ad4b8778387767b2ea30f12e6584dccd9e11ecb1464893ec30de49d055610746aec22e0ecf0978389712e46a2ceecb87841d1a852b24ad174ed0f4089da6dfe7714e8396950656931fe8392b2669b67a843792b47b2da7317baa421d9e4ad4e08728d675119ed314e6788769853cadaca1ca3a8aa4598a71268f996bb33d0233d42049c1d3ebb33c102a7698b341c59a0f3b20e59c7d76045a9cb33eeb33b67a1c23d7653966a32f68b83da853ebfa8c661e17e6bc2c83aec5fa7a2fc51e733d50b3c5da0e5797e1ac872fd9e42ccf6bca60604bb2d0324c81a44679a6a1b489120e67a84678cb35ccfa390733cde71a8a2c65926508a132c65abb4720e4ba4e8214a83b4c83a3ec312ecb23e65b5c479ae11e45cdd96cfa8aa5eeb5))))
(br 88
(br 140
(k 9 15 0x9da9c18d5ebf08b5287323c7fab25299e8b57b2c33c5aafd4a5784bacc2fafc22d6acb7f8ff09990afc3ed175283cd6dfeb308ba7c8b529594755ecb87aec8e8bf25dfe22a90afccb146909321c43c8da30a0ccb99b5d5e08b7fb2c6593e5792e28c974cb5d5225aa5474ff08733dfecb057a0c71136cb12b4deb3212b32d3a89f22a528a59691b1e536bf10b51d06af12e5184f9e4af41b3e76d75ac0c13b65a36b50a79d9968193b8dce49984cd2643916cb5ac84a7a3625cfb2d517151425f8da5482a61efb08f3ed96b59dcb54a28e8322aa721e8aa464568e08f87ad54acb20e1b4ac8933e8cb529862abf4755e12e990f33920f2d2d451e7215f4714f4fa8c6c3e94e48d3129666565232956b21041d3cda2bd1b0af41d3d333091b2bd4e48c2a28f25d6423d5e25e8f65a956a2774f46df7156b9392a303131a399f2d052d1ccf5ac846597e7d8bf3e86b996b525afb52c55fec709f33d522fca732c65a426d09f31c6394f0f6592d5fa1427d96a91f66599e12f1506d43ad57e22a6d21e852a232e429c9151fa36b55389994e5aafc4bd6acb3ed8f3b5281b6428a96abf16acb0a931e2a6786d21443ad54aa75786597e539530f15e4b99e32ca714eb552ce63a2fc65a2c18f074c65b172724c50733e5a4ee2afb10e6399e2768325aa8cdd7e26c932bcc713d52a2a8765ad5fed3)
(br 144
(k 9 15 0x8eb1c558cf50b343fd8e1166966acc879ee2d5fe12265246839f48ea855e3fc948a12d5330766b2c2d67631c4194e65bde3a0cb9d9f4295234fd078ea855ebf1325387d099568fac75f8519f49f8a56393e715ab5c2ac8b6682862652b1c45b356633cbb334568eec70c733cca3babc1dd5ef765852c0c4743bc4cf2bb13f899291259da267952b1c52bdc639768e87b18f1548e76af5f8cd18e22d9ab319a29445b358e2ac63ad43b9330f5782661eaf2d5eecb38d0c5f833e5acb2fdee0793e91d2627b99e6d24532bf5d8ff2bcf71ee40e7abf206d75a90733c2bd565ab5d9a9b13d41d5e18ecd0cd63acc2bdee2d4ab63b2c2652e25ca526d6ad7968aaa5abb14a9893facbdc474d744d6a1ed5e4fd074949fc4cf24fd1335eaa2bcd71a4910914ccc41ed6aa596b1d7f0b17621ca56388b668991ee57916294f27715f0709b7b8cd63889d1d2341d5eab136126cd29449bfd8e41c9b1ee45bfd4e67ad5960e29929c968cba0891a7caf63892a833f126af66aac31cf70a54f863ac32d3dd2e6541d065382ca8d36b56baa48e88b7f99a16a3692f3f0fb1548c1ee639e64a244a1538a48fa509e4639a49b94e595aa942469331149368f22bc9153824c9b83d24a7297375ac743c9223ebfd7e4552306d102b5538872fdee0e63d90e650f2398c2bf2b58ea515983b348784f61ea716ac70b55397ef75290f918369534126e97a5254ad60f1d05fd24da4e52d4899a29c4da7d53311153ca4a27b2341d15459314567227c5ab1c7754bfd96d3)
(k 9 14 0x7db3c528794dafc7d8cb2fd6a2d483bee5a17f2d899512d425c85a442951ea97d8a942d6b2d6b8d72846bad4a894b8598abf57b1c2fcb332d7657822cc752acc31d4a33ca541d5ecb548911162854eaf0f2a562c3c2d4af6388390791a1ea5678c72d45292e83abd7e18a2cccb54c3c29596b58e8cf18ebf13625aa585ad5af0312d638c715e2bd52ab067abca554c3c26d2644e2a8399e42c1951ea926d4ab56594b4b45295f5118e296932956a16aa544e5b0b0cf9696a9b5f9331522a58eab099c2e5abf10b638cb54865d44a8d2c2a5063d883859964dcb54ab56bbdc3b99e48ca14b50b63881b3c508a181b1d0f59841cfe22a83ad65ec71478a94a31e46af083aa55652ca5c55075abdd0f6584995e4d8af25aa0bdd52ab13631ca58586541c818a565a3c40d469b08381a2552b56bb342a62a17465898c3d4e5fa4c2fd6a9b8e85aafca722a0a15fb1d6a43d4f5919f2357857b2c65ce433cc7508bf19ea73ee771511617e67b1df72d14e276c70f643abd960870fe76c75fad54a14253cee8b32d9ad3)))
(br 84
(br 144
(k 9 14 0x538a76397614ed333d3657c74454cf2ed8e33da6ff1a634c9b67b34061ac87b9bbdc57a6ecf5091d3fccf5aa1e2bccf15b57a9da6c312e5794e2330f29c24a7741ca787abd76187031fe2b347618c328e839bd231173766a8421e0626e872569ba0e8b66ad48da762ed19438579fe66c94ee53a0f0f6793f33d0f23216acf29cd2ff0ab9289310e715aa9419ea19290b33c33d0b32a4d6acd096cbd3f8581acaa8da854e2d4214ee43d3743a859ec3119234a18a919858c36784aa854eaf63acc25a45b360e878cd1dd07578af42d8e11d3352f0f12ed31a68992f43c9db4d4a5452d669fec749812552d1cee83abc2d5220f30f2d54ac75d9232267f8a157b1c278ff458a125c9557c3c8793623e83a055ed35382d54a6195f0f097a670751c388ee4aa5d867fc0d9e44cff14e4ba6cc323a89aac1fc974d83ba5297618b5529fe26c0ae31a6d16c3186b567cdc4b99e2bc25d4acf9d8cf898cf7f87f33cff98cb4528af4b8ff19eaf04d1864aa53b93b44ca3a9aff1434ecf667abc45b0d5a30e0f0f12f43cde29d3631d4a7fb4deecb02be76a76384cb2ccf12ac314a5e87f9c586f721647d0b15b334999ecd096cbe1653b1d2e2bc25c4bd055e930af49b1c2be8e57e6e27eacc1c65a5e82f7558794fc12ca3a5a2c8f8ad41d1f3fc2c48a9c32c9b8aa0e32d2e12ecb52bdc26e38a2d665389f21c9756b3d6ad7)
(k 8 12 0x9daccaf021d42cf59b0c5398ad707dbfd0e2bc559f6878387fcc54e4c4a11fe29daea312f25f4f599f64ecfb7f89dcc51b29e7fd45ae8763c54619f630d4e18e62a94af0cf568cf41d8ac323e67bfe5a29ccb14f1f25e4be630718a7d996ff8ab4c30d8e474af30e0e4742556665b0d9e32c28d86c57f8c732cc511f4b8832a2a0a258e67a1c47d376198a67a8daf030bb33c9b90631cd398b1498b2d4a31cb332c5458e69b145999621d4ebb33dfe2ec3b91e4192a33d4ec5115a098a2554e678955dacc3fd593c9414ab2d5e050a559efb106c523e0a1aca1c9567acc67b2ca8a36578fb69a9d870f))
(k 8 12 0xc311561a0ec522a90b3c29caf628c30c385afc83a62c5968cf3fe4243cff0cb5fa3e7fa5c30d170715e27d86a78ab4c5398a19e7da94ff18662a165a18652a9ccf908bf21c850e621d1629d0b3b0833099e2944ca8cbf53abc51883679210d3429aca353b0c34c5f94f4b4ecd64599614ea314ebf7dbfe2ac71a629cfb638c734c639a7151a6a75f88b40c21d66c734d9e14631d7ea719618f394550359b3d5e2fd038e8b325c166878787da1d8e43cd35fa2429ed331e2a196bf4b843accbf32e06cf6185f9970318e5f8c732d27150bf87a9c31c9728c439468b878bf698cb81b3dfeb5)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 121 (by decide) [106] [] (by decide) OMA.W315FirstRed.r_bits121 OMA.W315FirstRed.b_bits121
      OMA.W315FirstRed.closed121 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
