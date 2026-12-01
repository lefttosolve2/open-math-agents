import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3`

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

def rootR120 : Nat := 0x2000000000000000000000001000200000000000000000000000000
def rootB120 : Nat := 0xfff800000000000000000000000000

lemma r_bits120 : ∀ x : Fin 218, Bit rootR120 x.val → x.val = 120 ∨ x.val = 217 ∨ x.val ∈ ([105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits120 : ∀ x : Fin 218, Bit rootB120 x.val → (108 ≤ x.val ∧ x.val < 120) ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed120 : ClosedState 218 (rootR120, rootB120) :=
(br 131
(br 94
(br 122
(br 133
(br 104
(k 8 13 0x176990c9938bf0832ecc9b2a3e6695d244064e9583fae63e15e47b24abc7d2b868a34bc254b9b38529d57f338ad043f45d9a69232c8327ebb4ad3217c24d22b764cc44ea02b494d124c13f69247c1d51f2b24e28e3f015c87ea3c7eabd9335157a08a59f89bd54a0c7c2feaa1a491b4cd4a9aae13a4a9fc8fa467f752e851d549590d1f11fa087f9fdd4e228c5da842fcafa9a569fa44489ee284a366cd69a404488f736a4c5fa5e9d26612a8f2bc879faec8a9674ae664052b9f9fd332913f4bc7f0b391a2694bfd0e17c55bfc871fb2f3dc21cee598c32045745a8d1e22c21cf749a029128c8f82fd4e527f5b8953348da5e89899669fc97835c0626912024993a2759aa312a20c6b9786b89bf55f39)
(br 97
(k 7 12 0x16722cb908b5f83b9e43b9651ead14597a461de362b6669cc34949314a4da4e5297e88f4e4bb0b936a0ec33f02fa84b9978369fa59478a51394f6aea1678359241ae8a7eab55f2b1392f9330d533e52cd2732f41939808a92028f202a3629015f88328c418ea8f5ccd489833cbd139ca022023aa3d7227e97a2c3aa3d5ac7)
(br 125
(k 7 12 0x256a9a969f96532c4d52295a764f3105cd35225687b20ca323c51a4d924bc8f10eaf28acf95c34aaa665567e5568a0755cd153f8f88731d3395c44a98c79f86d292a331e4e27e7fa1c9fa3ccf10e56afcc7998cf2bcc795c5412695126bfa9a5e17d2f1ee20d42cf25eaf9592b8a864863b2d2349938cf3dd2f2aa56afe662ec3dc955d92f254f74891f56a5c872bc56afc0aead5fb1e7f29)
(br 76
(k 8 13 0x59a4483405fe8710135a3e28a7bd3cfeb70a3419724f5391074559b3c4155a59abc9891b123459492949d1fa08673fc8799afc10f29b2859ca6d224c87043ca6cab6ade8227b114e53125e98d069614548c9c64cbd011228dcc43265f11456c22dc5796f418fcfc43865a1cfe0b31324c87478933355e4f515253454cd9f2b19e33d2a5f8bf658952ec94a0d4210e7f27295b3c5c9069d97817f33659736722c5f82ea0d0199a852735)
(k 9 14 0x439264bae45fa94438be3f8c96293924c3fc057218e9108163c057ea31fe4bcbe25e9763849a5cc73f8935fab4535355c88724c3de6a959a44aef2b4c467226b4f26a24d8f4d09363d5652a102cc45351fe4acfe4bd8e67a841fccf50b36722fc3a97db3ab69221cb0a926390f2f0c543bfc62a3c2227b21ceabf548cf1495565e3f9fe9711336a3d9227e5791e135809dd56404c543aa45597645475568912b44959d2482a9a1d51f9ace49c862a5c488fe36a3e6212e4aaccb8a8ea9aae7a11ec14e66ac9a78af28c48eea88a448aab456b0469091628ea348b332d0124ce4a598e24eb39e9338a8c59c9e42b67e97a3e3f89e9b51e6393d157134bd5ec9a09f424e9fa72c75697e24e8f1fc6391ec5252bf348871fc8f15ac714656afcf224e97d2c5f9461d51f3514a56b1d7233c358be47ab480a261ad13405024f51388a8433c80a8672690be0be45511899fe7f568cf126a10fe23d2f226ff63ab672790bfa98ada48c52866a294bf11e5f8572f9fead2a644e9a44eaaa163ca42f9012b5fe43480cd51e5faa48085f33d8a19f394acad868751eccf26a5747ae6664c5154a53921a989279c867a0cbb8ad8406b5bab4b3a4854ade1b4b01468f549730119e47ce64e4cc4a942bb4043dd433994cd69e8b)))))
(br 127
(k 9 18 0xbb1158099f530a99ae0267894a7b1b5dc8432c46aae02324cb2ad8a6788da469fa429aa34d55d8a993a67851a86026b16ecb06321d1a10f216aaed3233d1506f31e5313135486024d494a6b215dc8d174f08fb29aa1d4c55183a8ed260ea9d40451d01548a364b141e4612f8c5404fa1547d3aab44b85fd6d019a9659f8bfa99012723ea4d8ea1358247019a8aaca5650d323909dc678b2aab214d4ea498933eb1c0dec5648d580cfc2e539324ea4440b2815195a75308a9325393e90119e80a8533534d8c71f49a98e8d5589b15a508d53e8a14cc84508c73509b6acfd7612150b3c3553a26cb91aaa167a0c4d972750bf4e9110d550c859e910578aab4a6a6a2468aa6c5cb1cbfa98996ac04243355089ec551312e43ad72110f234daed17332a61436911665ae4ab54e8e4bc4c92b53648b9236244d7390791335b32d07154a526173214c455a3f3911e8fcd432e5e46ca53a4a44c4d655b258a0a5cd43fccd566913b53066d365232c999a8b70d633aac559327f9ca36022531310e30899286d269123988999088f2666a244899fc91a268794a3576d117610664d4e3e4d4a293a514b93258b2f888a32fc5197e690919e9468d27f2f94851d2436a66639466918e31e928d26221d3d2fe67538a82ce52791a419d9e991299e84cd4d2f065a4e5f29aaa445565209b24e8aaaca58aad0e23c9354a51a4a4d2bb90bec2859e11f151aa3897321236899fa38ca447a5267ce4ea2b62859e8b1559999e9b242fb4191b252c5568a3c841ad461ac45936cf90c8c4d52154c90b1d3617f4912f212433517250b1d160ea9731d573304b927213baa71b8089b19a89841a6642a1106af246909334db3c99a364d43499b494f64689a3d76c3)
(br 145
(k 9 15 0x25cfd1fc2852b6a9d49981bd3733828b76aa443784d9a27d578689aa434cd1e4d63e09b47cccc30de25c8f34932d54e8265aa6f0de2fadc34592424996a8991b48b274a361a3c689323f682123091fa90a65aa61abcd64a48f4cc52e8221e662355329b3110f414d612c9282998af4c8a4a6a9533612d53fc044e4ad444c946821cfec9a0875244ad3265e4047561848aa4565295055a796a8b905ccccd1829aa910c39ba26ad13582c0495a6a4d4fa2ada2c947891404c907b2ad2b3c97264d04519725487f28cd53c8d548c241ed92d108fa387bad89d35b0d5ec51165592f244ad40536122b3116b926c4db545b956c9a08871fd4916e438873f91ec91562ad5a2024be566f4db56121ac9ac052b16ec9688ab26d2f61bdc53d093451e21268a3d4f4396e47c8f2b668abc98a7a52e6b4f3d8b708784a9e7f0871fcfa21d3268a3c84abd1a1650915e479e4990d155855d333e9fc4ca3c599a2af438d15bb268223c2cd32af08f3e88f45aac84addaa1a221d8aaf13d3c8e2274ada48a4c1602516268f61aec132c9a58a5a4450c05162344c8996aacd7612250ce4bb04597c771bd225248d3557621c979fc7764a6e6610135a8c3dc45d9522244439469980acc22d4d4d602a1066a6516b9091a4864a02a3a988f202a346847a44a6a6ac928b2b978bb245aa9b8484795f2b1724ac4866b0150a2c358be47aec45a562a6a380847a84995da6d86cf)
(br 130
(k 8 14 0x6aa1c504d124abc37890a374f3f8c78f87d18ad15788da3e6f0b31f48ba78c1689fc43a268f1a2afa3aac9589b32e6632c8b13665ccd8a4adee324ad1229d133648489f4d14ccbe226912b516c53d863916092af264b995d0457a56d10873585ca44ad4584f17c87658c90cf674dccd272f2262e449e025dc4e825052f237214c8f72ed012372968adc908bb08b34a942229145a8c348b25d9114899223e7123d729b99b3c1724db3cad2ee22404ad20d3f1072f13a56a02bf33e422025dcce262ecc557d2f31c8f056aec38b165280abc5cb3e5608f99b149ca564f53980a4c5789aa933347aee36c3)
(k 9 16 0x4c430d422b4f210f3318a7bb0d5247c56bdc1e506cf4cc847b99e244a92b58b0917e2850e237095787d9966f4ac459f665d1c45936265099599626df693978899d4cd22c569524ad5306b7bab4afa9ecb489bd561eea913a57952c52fc23d8a5d9ee484bf3dd26ad08b5f845afe8e17f019a8473dd26a1618cb0a989a2c515471975348c245092f126bf3dd22fb5b84f60297a8e8b2ec404a115e9b9083398ea16189b09941a02a184cac192a36292b2ecc94853605fada4490861d55aa8315b419ec2ab2141a6c498ce6acac24c6790aed433308312abb2a66aa5e19d2a5fa468a4dc4a8a126def2b8a850a0c174f74997e911361ae3e99aee42fb67ca45f8fb1fc8f1f665afd0e4e5214ad5e49d1f18a8fcac47ccc8b2668f8af2826ad7e56a9c2556296991ef2747c8aaa70909ea83218fbed6e13264a6c1d52e57a745c9921933d12f5b17264d86668489fabdf6c5084b1d36f7192959964ccfb4e87d99747267390da488ff2b0fa7da6651b258a32d39196c97ba1c54e1210ef77dadc2e516455324d61247c57a643f98f099585f292ad9ac5fa2c5f98e9b05693ece0be912b51663b2e664ac9b266244c97ba1c5191f4a642a2abdf6939788fa42fb1362b7354354333116526121494dc2656122434a141a2c56e7264a6e662aaa52844895590a66a2a1c9599248a6ca2922af7dcbc26b4b515f628666d567810ebb9fc84314f756cbc5dc4c5088f1164db3e724bc8f2fd5a284a4a268f12150b3d773318e31e5e4782047124b155e3144e8f2b918e5353d4e6aea167cad8711)))))
(br 98
(br 97
(br 71
(k 8 15 0xf3330f21e5772324648cf248d119c89fa06912ec33cae527c9c48494653535257455f919232bf40856ca509213353c9052130d0f3354886d2732f1233aa8c1fb3997a0482946691194a48d9f93526b19998ad2ee46792f879c34791467e8f3868a38889182ce495ca4a292349e7a28d059c8672ee52f938d6c3e63695915206858692848d33e574512b09b352230d35a465e0aa3e68a84a84339e64255a7909a9ecf22845135a467a142529d4f30f2ad11135a457e1e70d3e442cf39aa2d47372122133d95a724a519146a12528c9fe9b92b859e55a234811f288a84445429b42576223392524e623034ad2313266416462171321694afd0595a0606d5f8acc8d0b51a8491a72919ac049582ae6a79085cd68ea33a91328d058089d13b05082ccd567909b99a16a379842d0ea120a9b10b9aa8d22b9)
(k 9 16 0x4e4bb139509365d93c829f26f202275765f0a61ecad972674d8750a189aec9e48cfb4ac5ca02770915ca029b3781d9dc7d936912ec2acee4d9ab017f885a8c9992fada166708ba6cab26b0ba7855a16a37fc046aaecbe9715a21ce21f3211225dc4c48947010f63e50e7129815a80c8cf75b11a48885245470b11a1c522bb3b88d1464bc2cbb0bba2a4cbe2029d2722a481152949c55a808a595a4c56e6e4fe1644c95c06ce07b9ac043d93552ca4ea9135abc0f6828713c9dc8087b9b8e26b4884acd6a92740f6a93a8ce808389ad22a14395b1531b122fb0a93b8a12ae33aa424672af35cad262844d54301266f312d0ea15467489e7330e23cc84489e74554880d6d2b509dc0e2f3203210e2915494a243013cc6a8e291509ad160f3999013cd1622e165f0913ceb62728d244468ae8b859ad4628c458755490b2b09c9ee579b8855ca445c88ca74be978589ee779b95795bcc9aa9a355163552254d47014db3c9a945948338ee6e4a4e221c54a2e261459b88722e26a109726cb28519c3c926459c6560e29ba8c4bd3f4aeb60cea90be812166e9b798a99c5371371c50a93024a04798c847948851bd524de128b568338f7351ab1315b51d3dac93d5488b58c8d917474ae527113651d16f70f642d4d2b44aeb31135c352226a91129a99ec245260f74d355364ba0495a0a8ba1687256908ac97e6685a0a464a94266a28e4726f6594a2e02bf))
(br 132
(k 9 15 0x919feb312333e561233dd1d2b9babc55a1c4d849abc89a6c8b9b92b44d0ea904dd2e9b569377984395f7995ac4899962472b45e6e911111374da9f17a09172ec10ed5978871762f2b3ce8b1519e2ec4bccb21657452566490b4119e97ce5f222ac907f4ce5648a14ad8b8b2d3c33d1648d1e33cbf1f2a323c8b26e6f454e44785ca3caf648bf23c5fa6e6f4179c3409256b249199265a6ef3868f32963ce8b2f2c62bc4aa3e962569f2314f4b99e12a35d3d1e12a6b57d1e0651c9cb3c478b16789b5f95ef30fe478952c46b578de678cf32c80a3d0f2395897d1488d2c33c872bd2b359294d8bf33d175906f2ad4b51929429aa9512328f4b51ae453d579ca67138bcb4458ea1aa931aacf95845a1422d62d580867a2ca5284ada8c97a6cd5798cf28e67cac4aaec4692a296a31fe58d5d0b0114754dfe1e46b59c3d8ae8b67a456622c7510a6acac7f9aa9519e4ce564468eb91aa7fb2c918a5a162e10b4b7f845ccc916ac050e0cfa9a6c9788da475b51abc91a2f4f095688795cce443c4453c9b4b92f53c754387d146b90d2ab21c97a6d1e1469b678b94055e8564cd45c843cac4395f5355844d1e58d3657c0c57d4c2fd3654d2b5797265a4c95848b2ea6879792744cbb11f2b2a6c951c1367f23c1ac8fa3abcea5d8479769b2bd2626caf6492b10a952e4afc4c5d992cb43cbdf228e64be47c87f23e571102cd033d91647d1e22b96791b2ecf914659511488a36495a65d4dfe2e465888a3d724509b2be6a7c89b2be56c90a326d9e16250a6d7e244b91729b47cdde73d)
(br 127
(k 9 14 0x45496cfc91a163cccb42d721230b3ccbb8ccd4558ab4b8bb3250f21192f915a648c94a4ea5582e6427512f2367e456a6c94d826ea61dca9a6ceac9156324f31d536b93085d93580aa479ae48889ba9b2496a6a5c992753e82e67ac910ebb7cccc43857519554993158464a5494c04379012459e25a6f579011f2af439193e5274b35837ca494ab44b6c24569a54cf9aab24aaa9a2ab3352e6b0127e5fbcd3619d1f4cc7f0b996a8a4066a55652b12023cd728d3e55624c6aa5c599aa7ca1d771723232499a6f4d23290d14a2ca62a2db4f090cdccb48d54a792fb0aa46a997190a3a3ae65a0fa349722e50ea32aa6a899ca442c669e21d96910cb43aec5c857cbc96891a5a7632f39a8c92bc87266909544d976176872caaf9faa610ebb7cd142eca34392e7d13f94a3290897035ca4e287a7a444652264b2e7afb098847ab4fa528d248d3447859a450b358c856c8455a2b316489fc145d92242cd42357745948bb4c5f2d1)
(br 137
(k 8 13 0x12f41421d76f912e43c2c2b2d591a0a51cc97c87b1f290a729723c2ec7590a1e167d0de4fe0a4852b88a5e15e6f13d1526f57c86462561ee7e9704295e5663a3c59e569fa1c4b98e214c74797e8b8587e9bc28eb99e9d4bb2427eb25f34106b3f91e1ec2ed0ef99789727ebf0753245f1ecfa8f08b4fcbe478176aab2a2d7e8785ccc439210a335cb55e48ca7a8f293260a50451cbf43bf5f24b428c913d8489ad0eaf0f65950ebf85b44555165f95555d2e53c4cd0b56a5c3e9724e5294058e7f0973594f29f392fabd560a3579ac5c9228b146282fd3560299a6c94a66589f2638591d5014a55eab3790b05ca6cea4899285216a313951c14203194e50a51bf4554ea48a025db550f17)
(br 92
(k 9 15 0x8b3e43a8af489170b12f9c88fa392b7c85f08748a3e1624c9c90b95a8e8b26d9f3309725e87256af8592b2459efb23e47c4bc2e72126245664db3c8fabc5663e33a5e56116cf06729a1c598a6afa3c5c5185f4583b8be8b1169b678ab4cc2fa2c9b4786f1264dc5c4365efb57bcc42d228086f648a326cc7798ab3e464c8d0b3cc4acf3256f9498f34db3e6646d0b26c9f8f28505197d164db1c499164db3e2f3114648cf347c5784aa451e599970b3d8af1e664a568f5583ce568d84897e173932d2624679aac79cacde48cf311f0b45879b2c5f1bc31cf6558ab4acde2acf345a3c3cd161ec8b47b3e6612264c2c57bcdf72726a968f947845c2c4d91f55a17179c89b1233d859b3c3f99f2345c14a3c5c45d0e11f2315e478bf353dc2d2208b67a470527e479fa17c8f9a8cf23d170b11629885455054d89b7ec5e020fb5313654cf72f13d3f642f907b11eab3ec8c3ed661bcfb4db3c2acee2ad1e3ec9e8972460a7d3dc2c259462cc8594d5633d37176488b0a64db3c0ee952355628c3ca342fa44f64dabc1ec81aacfa3dc4d62a9194c4ccd29b45a3de74f)
(k 9 15 0x94c8c95a46f912b38bcc88911799214e616486467c835633233cc8ca430b06790be69e7d08d24e5224c8d7c8379572942cbe21a690e2a3a1739035b568e85c645597685a572912ba38591c652f94a83ab3c939bc5c388bb7c88747cbb256938b8911f2870a95697695a4e161c4948e24a69e91678498f62f8934ac2c95a5e4adf27179bec4e52997894a54a33492b177234a5f2d11266784b5f91ea78912ecc93e50e22e6b1e6f918e478f367a2e6e216a333c8f90b3cd8e22d9e4acf35f92c3c9f26487b2acf3638b322d9e192cf47d3c64a1d2a14d8baa70b22e2469ca2d9e55463ce6169121608b63c2cf2ad12355a1667b24bb2661595954d349f33342d8e4cd7e2668b67bccbe4bc8097664c8cf31167987f64a02cf1e648cf3549f21e66f64d04829f22a4a13e4c920264aac64a1c4895a6f919052fde648c959f2f33259f33122799f2548cf648872fccf9b8bb0cf34a442159ec94a93f48417d9315414d580c5d37310c740cd67d8d13ec889eeb621d961168f1a28720218e8bad9be46116c71969707d3ed2e22d8e5f057458b368a3c4355294afe1610b9f9465f1bc359468f798b30be0dea3359668b2562fc9b9054d6b65f45ccd9e24cbf21c33d194a522464f9798a325d92217612174f0be35ccc47b4672950bf8588f798479e68b67cdc918c997a1624485ab58e1f455a4685a2c91939515f20a39aca616d14789492668c2d7e11e8b67d6d4a48d2b256954041ede69189baa417cf3393249ebe61616251bcd23808ab2024bcf9ad9667b202489ae9e7d094ab44892651b261628c49a55e6fb0ab829f223ca3049389393e886a725f48a4c489f28785b455f27))))))
(br 92
(br 103
(br 77
(k 8 12 0x14530d3145ca2c444c5fb230c391a2e17c6f23e67050a5c5dfa10a4abf499a2f05488a51868f3ace43a94a8a846ccca2a7ac382882cccf74f441a950a28b3d27b351ef154c8fb25f090c7428fe48cc51f2b2a69a89aa62fd424c391a0a455054d62f011099799a4849508596a6acd2a91727aff22ecd21af98d8b399a99274912467ca2e859890d1226f06942c5e0ac908f9992f29a548a542ccc9e2622a48586ccc82a3cee09930eaf312af090da23d2242d165645495a4745133212d6528cd47ccd16f3)
(k 9 17 0x1053e4de175172fa4caf1324e44ec34994991ec30b38b9092656222f4522f0507fa289524d0b0d7c833a4d864b2125b9094790941446c5c7ea1a82be52611f4f0b19a9f30945d6621c7f9f282a3d871b07f8b848a1d324ac3c93a8f6184e94a5bccc5f8a29755e0ff4f2bd6f171fa3f53a51535488fe991421e4fd23d3a2754ac341c2c24566478c922a9aa07112caa2be43e56647d3d32284638ee3cd052fa4c79afc63a3e66236f90b3a293d56e6a8ac46122a48690347a7479a22a1619ec3249aa45663244aa44c619248acc324f38a89aa4442a94ea4b488d2497a5a95d35354e98d1e4453509596875a2a6a9122a2be6ac93ccf621d313fc4c5e664c8413a5d9aa44fd10a48a5617c95abde7454984a90b95891a3cb427479278b330d65338915798f350799098f0d0799089d3689563c5425b6330d478bbf506fb0913ce8a1a47b3e6622448a962671d4508f3869117d8a59897ec64452f41448a033109e4ccfb29d1d0e1f67514a6721c5297e9e4053925a8aa6b47414829f2b2cc5fe0e2a11e70d17e8f6187b84f4b11d5f3454d6328a8a12ce434724226a52cce2213b3382841b0e2e29482a6a91041a961a479d6173918e2173514b059c9057b8c70ee3891e23d867586cac4860a12a5888f82ccc7dc8423def2b8a92f29aa2cac24e92a78b72942fa4e9b3386bceee12179cdd471173490958cac52de64062e5f22221b117d91148e125144e54598c15154362f631154866e8ba46ff0a58f3a6a3e13271233ccd22a447a6616245674f17e106851c61a294fa4d49588379c54a550905256bf47b0c7e1e6530b19c8a18092226aa1274937997c5b8ff3190d7ea0c7e90648acd1a8b))
(br 88
(br 130
(k 8 13 0x3f491126c70be418f215a4ccacde9710b26d3265a1c99a2e21d0b4c9fc9e96d1ee49d86421ec2fa4e160cf2b4050e2bc3fd8e5fa2cab15a428ff65a4c65a1ece0ceaf1fc5f867578fe990be3f947578cb164de2ac8b7fa8c505394f64e45e8a93bc9f44285f888f70be3f8df331270b9c8318be2fc7f1bd068595911267237986118c45d2691a4ea797c5f945999214adee6f56c349784dc8cde7f90b1f46f1263797c3dccb17d2637c9e82147579f49911ba3a026fa7885a4c3f4de9b0de26cce2b4beab8bc7c53cfe404de0fea3a1c809bdfeb3)
(k 9 14 0x5d48e1af30ad96bfc28e123e4959f26323e599f73f9689ecac61c4491a3ef3186a7c2e1a48d4712386bcc7e93f96bfeca8524653e8e282b0dad13859478b94706f24e8ef926651df7657f8a7c2d170c6a7bce1a4b48bce5fa9503d92f2f9c9674351f568bf618c327f195b4cda392324661cac0f6af256bf3e94259d1df22fc4597e7d256a110a2ce5f56c342fd162bd57471360beaf55c7e2e17e579f42fc351f21a7ece4918651dc5f49cac53cfe1ed7e22d1730cbead0654bd1f4b92d3f4fe21c23b0cfd5f87b1563d9f55f478583ea3eaf0be0f691126855f88bc2d5e48c5d18622cbe854bc35e74526615eab17ec39596b4cc5fb0c3ed7e57c268e3f52b15695c7c7d95657845afd86a7d1c2ac8ba7c062e2fc9597c3288b4ad7e870f64cabc20c5f9797ec31861965f958bf15e4597e032712e619213f68e17e034f8588dc7c61c2c30e162cc7519d560cea12cd166586f1d4837dd1c32c9950966116999fc05ff350bf2bd279a8a7a0c5f95e75a3849afc7f17d5a11d4f0de86caca7c04a689329321acab62e3ec671b4cb1d4212bf65cac30d7e47e92ad88845b2c7d91665a0c9ac04ad7f8fb26d2f1371f11fa297c284fb22e92ff1324e8831ed2e1e5264dafc51a42af0a1586227f87d49b1de715))
(br 78
(br 130
(k 8 14 0x95cbc4da56f3236b70f748838c4cfe244f311f01a7a2c4787f989ee28e0211f3111547d0b9890b9ad3c489e680d049a4c47ba3f4f32893da4b722ca99f2a31134ae624ae3e1270b1ec8b4ad1e7f9ea648597e5b89321d961bd362dc7f3fc328f334afc4d9962fe5659988cb26c5f3343d996b78f88719279a5c79afc93a9eb78690b4ac7b2364fcf625679955366f0de1ec631bd22809e68b47ccc98931868c94ae2a13645cc41fcdeb38081c4de9b8f85f03bd8e628988b1fe9eb705998a1a8785c5c435e612b2fa14b23fc436672f4190e4ac95a173110b0d5f93921699cac0f75b53e66f311695c051ec3)
(k 9 14 0x42c991f2b2ccc7c9337f88b30cfb85842da27f0ff42e92325f28ba8d0a42d330ffa3bed1f22e7f8ff8f8a325c872628fafe168316d47b254a45c429eef90a4a15f23ec64b46ca0b234a1cabc9c5bc4e830b4acb42830b6488fa674f799114ac2fe624c546f3428649214cde7654a92b23e85a0c47b249c94d9085f96f4d99bcd4b0d16e8b92b324b71928f7c891325fe45cff8fa022629508f64a9496a429cd9616fd0c3888a18b818719a7a4e8f798445368da3cfb7f87d9371708ba6e72ff0f64fd2753df625d964cc999bcfb4dbce3e11e5f8bf61bcc9f88ba798717186234c345996ff8089fa965f25680a1c9fb0c90a3e3265e264d15797e2643a8d2c30ead10ea348da8b47c9c809921dc871667d9ed5e0d12e9ec871e69ca02c347d3c6691622d22465113a8759c8c317e43b4602ff85cd465911508c30bf318deff4584d51f4f29f17444459f665bfcea49c89d34436b31744656061a2c9b32e9aff8085b85f5793153d1f0b2167d88765936ff0af5196f17648b723c388f230ceabf1ee20d7e6d0f64c95e22d6e20d7f2114f578a3a97315f8fb22d0d47a8de715))
(br 73
(br 138
(k 8 13 0x15a79cbcc30f23a8fb344e30b149478d125f338f947988ab22c51bec4692a42c046188f4c66628d217dab5fe284619f6751f617e7198ab4a488f17e62c9858849f72717e47ccc5198e2bcbf23c5f85cd438943210ff26e66485f73f79d945fac611e5f8bf2fd365634592564713242fe9a2feb2ad8b87d2147115aa68e3452669589b97c25e70d2561367f31cfb8889b4ade625693afc8f1464ae8a5f85bdca9a8e2b4c9979474be221323087d2f9a32f2564ad5356afe1607997a5c3cafcc779897d347d9a36722cc718e2fd4dfecb)
(k 9 16 0x1331f73514196a1a21a75a2a6b171272fcadabe42505170ead186bcc595fa51e6aff0cb989531972fa2879d14959e727a08ad235412429915665b46ca157312632f12f2de667b24f413092706f79a5e7f96f339ec141221c438a95e70da28f32b53925e3fcc42648b7987f56d160a1224cc1422cbe5290a7115a4b64e2b4f3a28851a27f989943ecd1264c39a93923e3f91e2fcc60a7e83ba64c311f82ab43b9f645bce8a4db285fa94955945fcd447c9c966c30527e5265e638fb578ad5fc349abfc5588317e5e1072f5f8b2a0aad17f2b3f820d33355089117f2b43cc4c23ec7dbfc568fb30cba3ed97450fa2fcaf7d9863464e174cb187397fcd4526ca325399a8af21d3322c2f95b1712b5f92b57bec5fb0e8b0d3a91b49c2fa5e47827b2d7e7f895a4ebf3fcc33322c4a8ff23e6a2d727828329976ba2a647f84590aad5f91ec39ec2ca58ca429093ecea3252b7c8750bead4aca2c9e1632c3aa2cfb1367db0c95be42f8ee17cea2152b0eead1f6619d68b0b25e12c25e56659165f26e8af38689089b136f38f82fcbd1f4f65745047d86162a71f6585fd4e564ae7b2782bdc1a285266a09a295859fa12b27296469871713345cc34d95665bfc578a15f8854794b4fe6223c47ccc42b45ff0b9a82f8fe578c37f9f42e8be4cc7f4ae368f25a9a83bc2e831f14154e662349930e4210f538585f5ac9ccad0b8bcc60b01))
(br 63
(k 9 15 0x52947156ad14155a124351675a2c4448d5648d2f9582cd0e2dd9625cb68ef909b2ae5a9c8b72ac55a6c99a4695a1e8aa7c14434652968a2622648b45e9ead09998b260a0e29121aad15a4869e89939324ad98a644b54f3fe3e263054b626d1b2844ecb3912a52cc4439fe262ad89895a1d2a262ad52cb44a8a7ab54b0d2f250539a7891ab52b98c1464a57353083dab4a110e26a912b4850bb05559f425505488954155a8b2569f8954155a999e93d0a50a589d04fa31d165162f2d29e53cd17fcd4958a5569162b62e22eb716ea515651b245ba2eada7c34eb0b2228b85bd4d1316f4f858870e232d06b7213111571711655996ff0964584b5091353ca7cc56e0ae164976711731568a3146659f4459a28f284eb0ba382cc8f34aa6ab097b2d0f1117e4394d5661b1722e4c8ab2944b21e620f752d36270b958993450b16e439564dc5ca98a99ee5e2ac98c6e2e12ad1264a4c5e174f0b326ea65054d8bc242a7659888f91f3311e4ab469232e7aff64c5429e8528295969fa9a8a094facc544d89b43957358b9234b4b292154c32d1aa9a1e9b1512a4cc5754d462ac456a69b32d0f357f94f3f43450a345414acb4a588fa3e9e345ff35858b70c23ea1c51864aad1e4c44da1c68acd0a21d326908f96647cfd6e919ec1f45f5596e17d0e22f1559a3452d3f4393f4c5394f42e96f418993926a8fa7c2e0b01)
(k 9 14 0x4244be5629616214a579c344adf21dc48a1cbf85cb44590e24e9726c95a5e8b79c5437861a5c52a2cab146873e897a5c772fc2ae4e959bc64a5687868a30eeab26e3f051e6595537f8af23cb2986ff969334ad2145c4fd2d147371464790f33a6bfe2a14661c5c28d1e5fbcc6397e4790e23d86ff9a8a32bc3442fbed6e2447da8d7e234344fb2f8ee91579ec1e5425188ba8d7e254a357a0c3fd8e5fa2c1427dd1c9e53cbe22cd11474d5467d3edfe2957e106a322e68c3495bed5e87122459f66183448b9396f2fe67491459f9166391c1e68ba48c99fd3e2a4f4295867dd253910a30d8f4d16f450af2acf22ad22459474f868a322c57bec5fb0c5183f4590d7d8ab688a528d872711628df60f248aada22fca361bfc22d566191530d474f9aa3e161963ecbe5fa8c3ed865587751a1c21679adc9e3790b5fa2c61a6c22d6e558ab7ca464ac29d3c8aa4e8b0de45a6de629e8b85a3dee75))))))
(br 104
(br 138
(k 8 14 0x1013f95f4bd768705ba655a24d92a51535592b2ee5e5156eaf101359012b51b4ad2626576c30b74c9922ed5e0a5a9e9535843a55772f16e2ac6b4386b57d4e1217ca1176831064acd6af0ea80906bf61c5c0eb475f8754ac3eaed0e0fe832b459d46c90a34797f2710e3f97f13528b4a0a51a3c47916518a352afd8628c51c9c3e9671357c2c11e69a49650fb4d4d632256123ee521d4a10ea50c2c5f96661a2ccb3ec2e92f1a696458b72cc5babca58584cc85f60fea127597554188f16e4b92157a4c32e5e858994254932ea67f5689d26ea4996308cba99fd924dd350d261cce022668b266870993ea3642c21cd335a59214166620d5b10ecb97da42bc87a589fabc8790bed76ff)
(br 128
(k 8 12 0x254af2828494d1476566986f315e2bd46255222fc4396eaf2562614657a148ca529566c2c0958ca72cd272c38b85f95f1333616fd0254d6ab2fe160bf48a4251c2d5e10e8f0fe5f91ea32cc8babe121bc2664251abc51a3c22d46bf61885abcab0bb2acd2122ab2be16952fc4cc85ff350b72ad2611eab1565fc2cd642d5e15ec9247490b71bcaf2ce932906f2dcaf35843c2cab0b348adcff418984c9a42cc99a7eab34ca459cd5fe28c4795624695d9d5e9111ead26a1ac93a0a658611a11e1ad672396d244b953518599a51a11e51975221fcaf216a342ca59b05)
(br 78
(k 8 13 0x216cd1e6c315e618f920cf366a148589164848abc18471258decd7ca548fa524cd062bcbf23c2fc8f8c932838588f3344797f197999223c831944797e3793342d0623de6717ca9457959099bcecb193e5861e7592caf96685950648c2c4797ef312342d1ec917e49dee99be54b0d10e42d5e4cc479315fc2d862ab212668592339177317fbf423cbf85817d7f0b1e62fe17275283ac2d5e15e21d7f0b08fa7a4ef3668484cd4be6657a0c4666649ca385a3c99883257278591979afd86525390bb20e42991964c847c2c9948c649091766947216915fca5ff35)
(k 9 14 0x10512b0917e798c982a9482abc48939264cb9aa0aff15e8491b3ed8630c5fa42ff9a861cac7fc6ccb82ca4121414c25f5790d05f57cd4b2aaa86c15224a482a1a9490d7cabc43522bf529050a361a3c28ca1488a31062fa454abf9888324424642fd7f890d942452b17ef37c98529052be4992f2b2ade624fd4f94b3425502122ad5b830ce529529657e92d4c52982c4c9895519a48d967246d214a66aff3f85b956579a4c90d650a263feaa66ce49399b0d0bf7f865848a551eff55893a3c93afd4a17c830fd47a555f353ac2c479454d4ad9787f4a5354a90e05b9fe531742c2556e43bf4559315b82ceca94a650f0589851626a10754a65e4a60a8f61905113828b1c7de691d947514259ca42ade6918f93a8872acc394a3c4151e3e50b4a52a25532b76691909546ca44689530866a8b393a82350e44d2266ce4284eb21b2bf4266425984ac2cb3478952cd0f350999794924745469330d321b28ad308cb1845264665a3653057f9231260d6754ac5c5165e9abfc12a6196889a47651264792275255fa3fe6a19aa29346144e0b470ea8292644d324d50520b134889ab352b0b0ad264653368a244999a85d0ba9106117522ad2660a415351843e646859dcfb4aca55ebb0a52ce522b4859f61c51335a943cd4630d5a424f94a81ecbe4bcc335bcc64c2caca72f95298412a9132c91aedf25251330ccd2aea585ca65a2dca530c2fd86669393254b0b25e6698653d390fe51d654506b4ae8b4d52bce1a252618a511e9128e4f0b1968490b6685f49d4a284bf61bce6a17e611e66b15b35a445992952b347997656b0e0af7))))
(br 86
(br 97
(k 8 13 0x2fa8c7fa2c4a50535835a2cde4552d22a2460a6b7fc042788b03cc860a94a5e6b3788520a91a6c948f24e4c28b2fbdc46922101524d6ff2168690a5f5183b90b35bfc359bc4662a82842c668a5f45ac4105489ae0228a77264418ee915d86f20a8314a8aa02859ac217455497d26af1394662605789d2546508a3609453c860a8c09948cf5aa8a8912660a6b808c12146d25685cbd05216a34989908cccdaa7913f436b6222c1212889e6932f1fe266221329b1236ac269a13f2b8ee5985c4c4c85d489233cc15768f11e419163cc425164f522d51224cc147580888a0a85a2dee0809ad321fe88a171550a2d622648491750a8c278be1248c97d62852228593fad931286524ca128b0838590a1070b4a54a3dd010b236ca5aa59c8b82a4526bf)
(br 87
(k 8 12 0x7d079a2c5c99192b386b5bc245162e4c87b45c325195293d0794192b19106a9a2beceb0b0fa28e1229e4162e91324991e67fa2a6ac24fe0b7a0c8cff45c3fca6c5d22484ff29b174cb544cc2cd7010d642e8a2528aa6446e2a8087d85c9e822528a85f2a6519ae17458b91542c8aa7aff0f33fd178a835aa5198590b5943d97653457d88bc7d01202d54548bc36129310b3ce9e2dc2a506938b92f45c33c2cf327e97bfdf618cfb0d73f45c9087f4a8b738d15134c8b32646aa2a7914a535aa91122a68ff59d1612bb)
(br 127
(k 8 13 0x1023aa2c4165222c993ee2a266033f21222c82c5d09809760de45954484df45292a9c2562971322631535602c712625cb71fd76589174050b2127dac50a18d0b15637ac52a2c48cd94baaca42d17a2ca5fa42c554c2bb23e96aaab11f6485333d0d684a7b016a8bb404359634f06b23d173314958a031782a44a984c9175597884d255345c90a124cc54595f729498fb0999087922d09a493f213495bcbd761ac3ca3231e528b05da0c8b1acae49a648c857232938abee16a50a492f2f5da022ab333ee1622cc758901132486333d0bb9e88b31d63456a84ce7abb11a6ac042ad8eb182945217552174d119a284ca230b2c6aa4069a2c6937b0fe5893d2c50bb88639acbb1493c9327fa6d3c4592f25f4d63b2e2a7d)
(k 9 16 0x80bcd17065bdcb17985fac4bb8bd14a48bf8b811f4f99a4e32e5f4d79c541e6924552748c5fc5c589ee5d9272fa684ade68ba5f152c68ad51ee6aa0a11ebb9790511ed59185597eb107f82c062e0c94bd4f4b97c82882a4688aae924c9fc524f6bf0be3d86aa2b33504ae8f85c4c48c4cc2e0a1bcbf1163dadc79888c36164f5018283791e459573d253016a9adee1e685a14405ee97b542fc147d8beb708585885a660a2647daa645ca5aabf4986f0de5f1233790548cf342cbec70d54984ca4e16bf588b13dc94c5c589762ee2e86a544bcf72c5e62c5298bd148fa52968b13dc3dc6b23e461acbf8bc069ad5848b72ecb15545b855d1417d575558a03171675556e5942bd9cadaceb7a087b95c30aded62de2e2cb39265fb0b10b1293790b3faad8e42d7e535114bc5dc8c4cc2d1e404f70fe2f91ebb5bb542dc8baccfe2cd622dd760ba7f2465f0be45c5d17cfe30ade170589a441bc818b9e64c8996490507f828996ac8c3fbcc8aa0b1780976415264bc558df2306f2ecd5948d541603178987991f4a62e954342c51f4a62e2c447a5ef779d149786f31e2e2567f25e8f79c54589ee4a4f72c65a45d2f8a8b1246f70ae3dcde49cbe9ad584a6c5ba2e264c9799555262609b2bc5c97bce1220d2b10d97c2456cfb97c9c8ba5e5f0c951a3c45e523cd1749d321431543612bf4992345cf321279cbc308834c92f8488ba126b898beb75d822e2279c35ee04b14535a656f4f29e7da3c948f212e3fa4d32bf099986521658a97655984f26497c6396e4a531434518d7494787dca4995fc9c525292649ca522fe924b3f8a4a52b323c45e5255532bf2b94923294a2c829498a9f43aa53172fc4e16a5))))
(br 101
(k 9 15 0xf923f0513a22ac7499772f07f80977232665d9335fbcc2852e20d6e25e5e1f485bed0d0a17d9011ee97c2cc73ecd422cfb508fad52f9110fa7d89ac05330b5fc9c5d8598b3a4a627f2fd2a4cc7550899c144cc2e0248c3a9925dcbd360993f97f01116a11337c87f2fe16951564cd6e1165b9fcbf1bd2a22d42d54887c9fc3560323087589772f07b4b90ea79113e52f1574f3f8755fc2cfb1307f8890d1fdf24444cdee28576f95b8142b73faec6ac06463547cce418e284fe9b498f743cac24d2e5b90ebb21ac99786f21a509fc80942bf17658e2a4558e2acde53cfe12b9eac5155f9f43dcfe2c4a15fa6de7090bb9792b21a8fbccb326684aacfe29e285327f0869f5563cd42f72667d93279a7421b331ee5e1429953e16285e6bb23e08b1f4a16ac8d0ba7a13014b81c6667da74245ee5d93a3fa5402266b7ca173d3faed2a995b8509f64cc2c26536f308b998954cadd7ecd048cf56216e83858c78a8875d843d1d53808b11e7151312cd2a2556ebb13a54a6221d43010913356e2c46ac2c4c49ebb142a9a6b0143a6446e8e8a8758586b42c7f809352c49b26576454349aa58c058e7da788b09497ca148a4c5d8958a89566845aec9348adca39475891551d26246161324ec644892f90a557687162c77d9534a44e4f39eac479c545089ea550ebb1154f6a605dac646879ac0612ff)
(br 95
(br 128
(k 8 16 0x176172720a85c4c42e26414f31430b66854cd4116a99a975ff330cf054d2159ed69a96f6548c2e4e0a122d0e16548cfd6f0b8988dcc44d9172122a9accdfe990999a60a2a40fe5daaa662a284996a88b26c35632fd2670589899a631515398c14a5cd5fe29ad54159b1706b9092d1d51526685cd5462a645c14388d6af4886b1227e9656245c204873591e4921695d9c478e232a2d324d4939ac2ed541c60a20c8b32cc552216336528b9033f4eb551e68bc544991e4383dbcc40a6d2e4a533458a386b49ca522d51334590b9392b24f0b9892b0f66accc99c5eb33550b0c799fe508ff3ce5a3cc26c5e2a4cd2b2576714b7fa2c176b25990e22e5da6a866a22e8126499a6294a2f4d07f59cd5ab09)
(br 134
(k 8 12 0x11730c9399a61c2c6190516317999178f9057b87522e7dabc294d63ab0c54835b0ca6bee932712a4088ca152652d8e169122a3e59e618af30e1622e61d64678838590b1073361aa48ac250b2b03ca4c7f8aa3e45c49bee1613f2f94d8bc2d1529b330a98a99e9b9890b19efb09ba4ccd9a4cc3dd0b9f88f1524890a9b99d241230b9fa56274912a6668325614a549474585cdd8611533e5e99a56429144565e22aa199d344ad9e7bcde12f3)
(br 80
(k 8 15 0x6b45c51bec3da2f1312648529a2a6e3f4a33888f1ee26c32528a90949858ccd2921315212938b82648bb087f22eaa870d649a944c88722e52cd85931133438fe22cfb33b349a94933c259e0e29309d6a8e2870fd4ea3c5653a4b849a74e2479d45899e6761cac948cd2ab13858cf227296a8d50d538a4c1d626127aacb53d514e30b26a51495cf4e2cf61a124dd1f0d53fe6611394d562e1ad869d0534ace22f92a4ae2627b5b255f64c5138b84e8eb551ab3d4d5870b26a0c2959892b0d64d9171730eaa22cfb30d099eb3cba4a52d1f285a22252c36acf467a1661cd5ee91155968f79aa7a8a888a427b9334853a4467b596681fd353099a61c2c3f9aa9aa7ab2b3c45d334d84fe173761a744c93661c566226aa498c31a4c5969263a2e6b26dfe0f79bcd44ae924ac5612f3)
(k 9 15 0x30c2c5194a9eb3c89851b3d0614a5f79c543598698a3e5953a51565859ee42c85ccc99a5285c5c85b0c8b9333ed1b30e5225299c5cff30d3a5949d186750eacd8583ab359e91aa885c5d3330c529173ecc34e94567913116c37ba4422e2622c89c2e2e44c94c6c2cc2d86146c31464b54548bfdf675a388a9373122e4bdf6ff19e7b89eccd3ac3798a528c911867fa26a90ea1d6168aa4c548a3418a91473ad14598a93acd5221477b40de6cf0991750651c89907551162ecd52220ca2a4c9ba6de6b107c88b85b0d13a389bb0de6f73ec645899e07f97c4e822dc5bc148289b94b3c949322c516ff998ff09333d3258a6e2e2c4690fa529e54105d89c5c7f87f5299a99858b12267fa2c3c96244cff335330b1173ed9a45e263edfe75a39173fcd51aa3dac42c4757da2f0b13626c7f8bb3c8b9fe3fd621357da2f551f698be44ec661646498bec4a66317679746792744e16f74882bd096a9477ca4c4e96249c5c98a9249c2c132a598917252a566b3c67bde56454b11330b126fb2168a89d4dcc4525f607f67a66428bb348b83552658d2497c65f6ff04c914b18ac25e695))))
(br 89
(br 128
(k 7 11 0x15f0b09193b3c85aa64550535642ff24693891a168f20a0ba7d859fe260fd4cb54204c9266270b57d0454cd53f8de414d5678d52730589815e26d9f23a6b542b2899fcaf13648b3e730566905139829579ac8c2ab3982c6dff170af3587d3f92a9a9652c49eca5150b191cd59e33d158b89ac8c9ad4dfe099948b191d343fc58b3eae3fcd5ab09)
(k 9 14 0x1569132495c544788f1aa877faec5d8fe21683518f95153541522cf19e2bc7fac48588b3ec9cc2d4a3ec45a94cd4e8a59f6a993985a9532cf4183ed1e9d2c420cb19a8e2cf488ff33caf23c334af85852d3c4e922af678d51330b7fa0c7fa128b93242d173fcfb1311e09943c2d175788f22a3e4d59ea1dfe2649114b31242ff3359e715dc64858c123d0b45c47b3d7609b3f90b51c5c7c99a7d6490b1ee1fca311ea567b266e2563eb3c22d4a19efb66857be44bb34fb0b4191514a6695f0b192f70af85a2ebb14a29e8ba95761fca319aa564b3ce30d10b2de3e42c6686ac2d2989c5c8b96f093f90b0b17d8fb85a0c41a26bb7f87d45c4899a5299cd508bb368a4354a4ae2a6a9c43f93548cdc7fa6a4a511216ff8a8cd59494d4c93833a664266c2d4a1f6cd6aa0d9ea112b3262e7f87ca52911f489d0489848ca50f178588310b3fd1e1f68f1fd6e914e848c2422e7da1d22ff5888f1fc3f99c23df285a440f7093fb25ee19a84a3c1f51f0b45c5784cbe69e1fe1222698d04fb0f95792966d3e1614994abe2e871f61238ba1222e628d0c1a4984908c6fb0f94c88dd3cfb6acf50eff5d84dcc464c9c9ebfc869621764911a379e4a9a16c93e67a8a8949154d616a51925dbfc21d76af4c90b1fe8306791aec8592991a45174f2a619c7f8593657837a74358ce216813f8df29668bb0ff1b7fc5c268fd26c919888c9930b13d48a42f966841993211293e4c6917fbed9e95))
(k 9 15 0x1e65897612b56d86bb19ab1418bb4da5c1e63cca69524e66a0c9b4b841a456f1f10e42d9a25e83618cd09aa8b2f41b0cb75d93c7b8c72de162164c449d165e9731c4bcc785b0e5630c5154960c2cb75d8a6ab2cd1599fcc4534bb2714ab731de65f09b21ccd888932edf251c456564d68e9d222bb618a51319fa5628c919eb0e161466692b2d17630e164ecd4849862ed9b3d1335d8c385c3428d871579a3c9e93a1d4831464e9268f0a2a7a6b2692a24d221aa932746aac50697a389d27ab11629e9491874d9096e4fd1e63c55e653c9a9354867b5b0cd60d2431a5431a2e4991741adc969161233d254cd9fa3d76ff0a5891a3a9e831fe95968931864899a8f1e65f2a63feb62666731e9e831657fa566a2544399a831213369e7baee8a45463bcc8aa6abb1299689119e8e079336673518f2d0b11e667157984597c7723c479166699d774f22a668912ed86f7a484a8e2bb22a456b266ccc22a9a8dc677991519a955dc8412b1579b1c6aa6a5144acd4ba91988418834dd360cf2b20d0f091e61f576ff2561e46790890cd495c554536b0c959e64d440932955db343fd0930e6a30daa2132926a6199b117ba467a31c95a5e444619372f908cd99aec53612668a530ccd908c363bce1acf)))))))))
(br 106
(br 86
(br 99
(k 9 16 0x324890f655a6442d7e7b8894a4d6a113245d2355a6c314a740646415e632ca1252fb1976b8586f2231f558954bc65ac56e149458ab9294f1140c17d561ce163cd0b35a854b270cb94a5e3dd01918a11562aaa1459224dca42444096f4550c062e22c4c916a10a132e668ba442ad42659f6171306f65a0654e3e2a71f8891f23f032a7115b9131963fac447bdc558a4bdd371f9183dcde5fb2c4ad7e7bc0de647d13116bf8b88b26c535252927d102737996ecb97c24358f642cfb3983fa653647c26e4a22e933342e220fa84917010f64d9f71f42cee0e641bec8b9317d94d233450c7493e9ac464995262a266024b5450af4958a2c8b8ea4ca6d4256d2f47d0b0831fd327d089a427f459015ba448098a9b65bfc89835a2c1d67e1d46ba4a3e1611e6b0d70325242d1e4c5457fa86024145565e47c454e0a194d3c98a4a50a233f1432f7bb0c6493245c3992965bcc244d6c35388f2547fc7c7f9e68b949486467f1e661a9c7f8952462e6b8089145c65936ff08d65bcc7f9e67b628809cc3a9ec35a9c234e71711e5389135b0e16af0fe29e3e53c95d7cde18a1fd16379e4c9829331131f888495ef05196379167dca56e41444ca447a424ad3382c048894f4fe52f761845bdc3589b7bb0e5e4bd4b1f699b1453667017f830d5264c1454d347d88961cb455c4423cab3785597ca5458bf0a9359bcab5385f92a4b1cdf62bc97a249fa2c8f61ca616f5)
(br 144
(k 9 15 0xc90ab7ab2c2a4c94d89791124e3ecb08b62a964e1bc5592325ecb379e437aa429e91a5e6f65a65ea163190fa216778bb2437a659a45c459e437aa48ba2242ceec911659a65fe9712264986668b2b147bb0d2644cc3334c918a61aa62212f61aa5ea2464a5ea8999a6f22666a1655d3c458c64d837aa4997a99b2f658979e63262e9b12aa5152f51174c992cd8fa9c8b865927454c5161568597caaa3ea732c494ee252cbaaa621fd43130659651654bfd2240ca152845bdc1651653ca43dd294592947d4ea97a83ba45191024a83b99653ac51629c8ba5277252cb489644b92ac96683dd52f540c45922771fe988d60bf2f3fcb2930ee2527b42c6b54a8586b71173f8a74a92630c669870545d163cd174889307a8f6c345a844a87a81b47e5993a4c29327499ea3d513659bd169194822d874d3cc22d43178c90b2168bc4c598cb45bfcf5116c33c8931428188b32ec6cd3d44899685c9c65a2f130f559926122f54588b65bfc818931ea4996516c34cafc1ae0230d8a19b172de3e5d88fd04808595db0c9928e8fa02f3115529224059a26519a2c5d022dd1914e29de68ba52591458b9e4968cb0b2358631acf2bba28bb0df0b22f1f66a652a21618dfe7d0c9a094191a166f11f2ecc64647919ac937c5caca8a4e8ff5da656612e4992332d22c509162c94314bba2c5c4e9260d67b24d76990834e98a1752620d7624c91126489bcd6c3122091659bc930dec335837b2e3e09137986810ea9362a9d52af)
(br 129
(k 9 15 0x10922ebf0952a64a47e121532546457a4aa0c7de651c51e5a2a65ebb0c51ac58cc6bb5796f1f8b824d4754b14524a997aeca4956f7888890891e4714596749079618b36695e590e26687b9bca52dcf29513661897aec9357aa652246f50958f89597c248b8f73790945e3e1f68fc2445ca65eb712a5d8f32dd2e30d1624a84cbc30d172949afc3cd178f8d62a48ba058a18af315329498a912f84a0435a6576af24d141631f11fa2bdd2f849234bdea16249ca497aecf7073848f74bdea66c7d6e44c91913a3a5f092ec4bc44ca5eab714d4a5ee2dcf35db34629495d929253016692989b0d1e47c84a025da3f17095c04f784bcc6187dbdd6e3146b3dc41aed4a30cf549ca57e6d23e22cc323f17a48b73cc4795f2322e918f5a0c7ca49529788f52646f7928a0c94187499ec8d17808c5123a6c04969234be9af712d8bc7e1229254cf455bde221966f17c2f87dbdcde106fb17c20df6659be3eb70ab2267b5d92f176cd44d861567da247da742e8f6bb5ba3c35a26226bb132619ad52176b74aabc618595b9263ccc32dc1f8593ecde2fa4cda1626f116b74aafe52910f294895495294053248d171018ba5e91c9445e931108a48d1759ca4264c95265a45cb4a93233264b4f6685bc9492cbd171255b848d545ba262f298991f494a49013de4b232462de262a6b7145669ef234be4a7dca5ea29aa2c8c3de4679c94588a4c8dee50437d24a4c5e3f2d1474dd221cd134494551d372c8bf44c8f97e7326cda127474952d0b77ad147996e1cd27554aca42534553436d464a1ef4d545ea2a2bb1e6f70e31fa4cbe127f)
(br 139
(k 8 13 0x25453a6c359762ece625d37091f620c735d8954dbfc224fe13655ca44ba2464a527f4a85d9664d9fd02cd04f45866a66ff4b9093344095345538812668b5f8849365299ab319a84a04fe1337fa2c48916bf2122c4a9a2a5ca71fe899fc7f11064c7e0a0b78fa54a2a3e47cb796ac61217685ade26415864041bd371f7f94708198c045bca44a68b1110b4b922112bb4a50b3fcb452e4a16e959689529c48ade8b1f669dc2c59a102a52456e28a3facc669fe61a2d7ea12925492d40866c952d4a84dc7c399070b136c515240a9c2dc9954853a029926d022530b1024cc052a6b0994a94f031cad2f84924794089526459a3552bba288d22a84884a6c99a28899364ed265a8125247d011e52d84932953f94518b2d0d662aa45ba5522af)
(k 9 14 0x12f47c294f5649bcfb25f091ea06f97cc596324a5244f533455a5e91c263ea712629455b35928f0cd658a549afc9288f976858711665280d15324bd233ce12af1ea3edfe3cd3624d4e14ef5097a3c6f9994e9b64913222ff132f529d7614ec5132bb5780e6a736bd4af07a9bd1244494bd485c7d4e915b842cee5902cc15264a47dcbc26cdb057a8fb88a9c10639c2e8a17522af618f309332e8b2f126314cb378a71bcbef51265d86f25e8fa9d969118a0911b596a7498a724c65a646f25f0979a6c18a4154e637989925f09498cb28a48b14deaf037c167e3d65e0bb469324bd0549d144153d4a4d69157b0e56a90af918af858318b137d25fe2ecfb1327d8cd1dc94bd4af37c2c478af918bf2bcfb85cac7f9233fe3e2dd233fd0135882a52b723f233fd625da1749a28ab19a82a46336166f20a66bfc9591f17749918bb177497f87d2948992af585a3c7fafc6693a334a55889d2c51f42e7eb7368889fe892227fa16c92172916e7fa4642d233e9134b52929f23458b729e1f6264d95f2322a91a36ff929231fe9198c58a22ab84d24feb3)))))
(br 89
(br 128
(k 9 15 0x48c8f97f170854cb3c1b50542c919f54e28b292dd23a08a4945949fc4dafe2f1309d379134c8c921c9384ad763f4d76ba2a661623492a849e92b25690c2e8a996783f48d4cd162eaf0af13f369fabf85895c859e1b4b733c5bc1494837cfc358c9264deaf33ed70b24323538b70fe7ec8e822568dcf44c93b05135254fe20a4aa3ccf36c8e4af519e2fc4db3d62254b123e67a242c66a2c69b233e8af33c8725457c4d1b0909fd25575893f4d53244ca49330528b214684851ac90cb368cb90a644ca26484faa1a688d9fd250cb90a667a23cbf23692882c6e2e7f0591e45d9a62e2bd33214ebfc0df5f4fed612b2146d6e5252b6793f19f2b4860a0df3f0ab21ccf509932185a463248da7ea28da28b034aca433e57233fe4a51c92949a6c8cff8492b40c929fc948a19889592d5caa88d274a1a6c8490a52fd2928c8852342ea8439a565220481a5494976a5a574944d162ecd)
(br 100
(k 8 11 0x66d4465cf4235763f8cd4f42be2e485febb2c4fb2510521e6218e6f17685a3e261fc82cc53d7f89708bd248bcd63ea766a2458925468ff42c22e7f7faec92ac65a22f1f42c1fe2e5387f92ca59a0fb1f4fe90bfc949561fd0acd9ea5431e4a31d2a23636c145492b291321b5124aaac5bc8d4e132af236919259fbfd763ec8288d2544ab3652a71fa9985bd43fd2e22e8d5788d21c7aa5c91a168f12a42d1e4152eff368a724a4a9964bbfc29d2546abe4226c4691796c24f524211b252553d8d9f6ff3f84bbfc89bd457a95fac5)
(br 93
(k 9 12 0x4ac2426a731f52af53344693a32d254d4f948532af19a14e4ab34a522281a1cfe294cd0614a93214b29818cd0619699aa588a1d7e2a2952949298a8d264a88cd94899928928c3514a52a25296d3d8a8757c5c2fd4a2fd9a17ea51ec5fa65ea2655e29f1314a4ab342a54e2562e46532af2524a67e95844cfc9953cfb9abd50f0b09525a7aa64f60f699ab889a468d2468993f829ec4aa268f93f7aa651e1a4f509d23499254d2634b89ed5d231524e9ec4853d243474fcf6995784f622495eb3f0cb7da620da254fefb96a4226496bee7f0b2424852da794f45c991ea8b27b259fc4c909214fc25454c966b57579210f244953253ec92a65ea2434f55c90a65971b43bfc9e917486622bc9aa62a5131529fe9941836aa445a949d13a7d0d2528697f88d848a566a269224244a9490a65ea1455f99aa50fa4e84d59a8952ac421ce22128710ea544aa4989ea3e68a368ff3d6429992896a94a4890845d24db2d34bfc2948722e81819292432d28b2534b34123a7cf53226acd07994d162e48ccd2474592abc23efb14b254492942d2b24b234cbd52acf)
(k 9 14 0x528958499b1f2bc3d5093791f588659bd4f2314e478c524e3999aa78faac3363e10e895f8a72655f0b1324a857a54ba3d4929ea4aa94cd1324aabe4628a63a94638da4abd450945528874ab3512cf23e53899578bf13a62abe2e196a718f1f0cd53a3d562fc479f42751ef527e5fb34284cd43a2e4cabe1627a71252952bc495322358b09090a764a3ec94c952af514e4952a496422c4dacd6796453a3e14a40ccb66cdd1f9494b3ee2e2a71f7f8426224262f4b066c7d0233662fb678ff0f5336ae23290b3e969fa9c4d63e4d632948b721ccf0fa7990d3c4fdfe7a91966bec578a5afcaf89c5e162268b0f5829098b92526a7cc251767d2c669fecb1fe6694e284a50ce953359e334ff33cda33cff3fbec26a7cb345299a6d8c94f9083d67e57a9c3fd12334dafb439210f598a9e0a13d7f9ea96d15214c9132be2f0ba382963ebf2bc112bf2be26224fb6693f23c6f21deb0b0c77a850ac4a56684cbd50e57b3e5683))))
(br 98
(br 84
(k 9 16 0x136a70a720ac339a4c23e263dccf61c0c378799bd367fb2c4a586f517622711438bb262c94d833cbb10e49d1e8b255792b2ec4b99e33e233312e2228b26c936789724d5f2161cf46195e30c79a6c61abc6791e1774f438de8a4fcff07188a3c95b3e6625ea7bdccf9080a73f61bdc21d768f0d64386b4987bcdc37c8536cf06f92867caca394733cd70384881a6a6b6187726c33e9e6b8babd2226c8f24c3d91e1ed3632d269110932d2647837a555ef3638c318657a5626caf79894c0d1744c79ac45d8cf3aa547d9177994f4d57642ccf95a1c6f450ea479113ed0e4ad9f3307fa1e220c94b9bc8b10238b0cee1d59f212468b884a4c8f12aaf79b1c9a17d214ac619373f08ba7efb5dbfc4bc3b9bd264db1c8f8f53fcc34acea1d4cb1f68b97d221accb0cb378f7619dd9297093bce4a3252b3ce128f09326dfe24c9b4dc95a1e122569b2568761b3cdb2d14e0a7acb0d9e5784d996ff30c2553626d1e538a71ff2d43ccde617d213fc43a9c21e668f06b529eaaf5d91311eff30c4b94e26ca51a51f331fe61925438c34955e2048753c85929d)
(br 124
(k 8 14 0x32d0e84986a7061a4b459e86f22e61a85faaf136274fd6190332c369fa33a3c4d88961b3d5621511226cb13a4289d61a854e23cbf14281bf54a2353d0aa42ccf48ccb3c8592049345125274a1a6861d167b210a7509174aa26fd57cac11b0911ec355850b0d4e49ca1186a2a4b03528951fcc711a40d155ef30c31964b9bc7f0da7ea3d5611a4ec4446b2d4e27a8d2127f13d4693d4ec8490bf55ec911e2354e4443fc0cfd5285389721cbe2066d47b0c49bfd3a1fa952748b94e84879a2a355ebb)
(k 9 14 0x1332248f88fbf54b2914ec91e66794b270de23d562b294c2c65cbd0f132524a68228b2992abc23e57aae46798ab17e57bce5b0903c922af091a467aa79487eabc7ec04998f2bb8c8972ec37aac49d139ea9d923d44f4bf33d22284cb2fe2617ea161853a445397e4b59ea17aca42858632ca15397e67c651721050afc970d6af14d4e9faa72029b0fd2754ebb8c8b129c26dfe4852d89abd92244fd0bb33cbf61a2619eb184cb417e94d562633cbf84c451624519055a6e3ec90ab64cb4116bf50c4c47cc94d89721d76ff0ab8f8bf2ec9b2ae5b0912b7ea263f63211b454b612af4ac5c33d621acfb4954a11eab45e262ec90aac67bedea1222fcda1e6bf4acb4a28cf9a8930f336a6c3694551d2a9796ac42568a3266a0c97b9626d2565aab8484bcbebb1227986d5589d5da3c17d164792b40556cf1e63dc81488f340467a0248a2d42bf618928c39e9459a9e41f5364b8f348ac492a2e0f28d08d3ca45872119e7986324675202cf3cd86137198ba041ad9e798a2ca64a8b9173cd2d84a555f03162212b13e88ba94af25284ac65a22f092341626d94d345295e4a44ac25632db18a70914b884b2cf5539033d54a216952455e6f2622bc94a9dea848a507394a9e169314e24c8b528a74d90957b3c848de14ef52949b6792924a794255eab958ab2bc49916b11623ed344a61691a2efd808a71262354e1fd57093fc4251a29d25a69424950981892a12931621a52a8b96a9484a9a425054692545c1c52b0996abde6c7)))
(br 101
(k 9 17 0x4250e58cbc4254f1f25e21e16425e6bf12d4a5322ed2947e822c43cd42a72ee4a47e12af12209d24d232f3fd4225e24d7e7fa7576164252912ca756e19aff1fe3fd9a591135f81650f497f9f4669fea15891347c97a167f9e6334913cd4ebf07f252a723e2c8f247e529d488ff64adc4953a2525910e9113a9ea8af353abc21d7e578877f8ff2bd6e1fe87252b72059a3cd133fd924f4cd28a66abd32bb27a2447f2fe2649c9ed155e464c9265feb14ac847a884bcd4e0de8fcf45dbfc5dbd56e1625d93a95176f528423e6f4a9ea50cac4f52a3cc995d8f53cc994e89d2354f2157aa47a8f57b840bccab5882565e875d8bb3cd7e0f523e95a0d1c2856224a955dcbc15695285621ac4ca0602424991f577231222c68e3f92f1f57640448895a2d3d258fbcd5e11f48a550103fa453af525280880a4494b36aa8f9432519a153297abec4b52247d293352b095bc0c14f31378fe2843fccd44812a6f98b354e50a4453a127fb256e1222569916e9166a9c246267fa857e08d988989f6871315ba459aa708d1b50e42d2366a642f96e4f5fea95d84f4cd4a8fa50a643352a10e3ccc73d3e885a1cf350a9c4f45b90f250614ca7a7e89966d552abb57be47f8a15b8ff588929254a5422fe634d1263ec9985894a55632d0b797a3e176520b17d9332d85d552215f0b25e5897e9304dcc5098f95eab9584bd522547d58c2454bfc4c91a4a8fa29d42af798579f42bcf27ea8448e12899fe1f43ec2491abe9a7eac602c7)
(br 95
(br 99
(k 6 10 0x14b7fac42865a8b8b17f87ad342254a589432d85a445788fcc50949891126a52be172b04cabd177ec043dd153e8932265a25a3eac4498fb96a96122c47d926a17f850cb4859f55ef3)
(br 124
(k 8 13 0x9287da9292bfd315da74265171f661bce167b8aac5d09494799518bcc43fbed76a50bb176635292b2ed3b110f31e6f75291322e79a9577030c330491538255febb4e8a9ca49106112a9998844d15f6bb04a92e169494e92a127dbcd4a931764e8f328e8ba5ebb4ca4a42cfa28a84a4c4f6aaa742c8ca128b899184fd4f484a2ecdaa884a1d1ebb4aabc6190b3f5fe898f733c8599e0e63ecf49ea75872122e29d8685bf65627426d3a3fcc5e61f67b0f6498a72169ea750e0f67d2745565a4967a5d67a2d22a1)
(k 9 15 0x4ea24a689d2662763e9b15f0b418b125a9d216af7984e9cc3e8da4ea25771907fc7caf4e8af66c0412da2d25319587dbfc29d3a334ff3179898a74cd80a845893a2322ed129d1f6b19683eac448a76224b4cd3f47e8a4a1c8166c044049d43a4542264498fa808cf1a5291fe997aa747f8fab10cd978cd85894a758630ccd678f710e9d0934eca4cf4887abf43d873349fe33d02cd10e4990234a7602a190a2c27e164895ba453a2450119e7d588cf1ee26a5d67a4461a2f01508cf1119e8cf7acbc5d9098fc5c90a124de32f3186848cd8bc05022267aa7412f3ce1289a245da2e799f64a42602b11768b90979a523dcfa3ce32093949ee67a44bb7aa94db030ff49925578930cd53abc7a8f599d9cb224c244bb4e9a6621625dbfc9327af342c859e6f73e8f319e799ff3320a46c67aedfe335e7258f85283cbfd371f0bb52a4cf511f3d576cd28a1865a7e8438c692aed9aaf4c83ce4a19a7f4c9ec99c2c3d4cd67a1633cb1265fe8b5090914e5d89eabd09498a5424af8fcbc4a53a52a4e13252ca59acf1134c69215f2d4c8a54b666335f70b1324f54e51d29928a5988a12bd9a2be12f3958fb2364ae4a7db3c94a3e4acfb67892b3513425772f28292852c959a33612f38186106d8ca12b123e898fb26b197fa74216a1898bb1167dd241774b8f81a4dabb10efba3c65fe14a890b2349478ca76622c44ccc2bb84cb4406565da16415471f4a18993347c41b3cbb7fbf429d012eccf4d91622c9b14abb2389722c85177030fe4dc7d1233c3ed21425031f12b439030112b2ed0e2ed4b2939b362e95)))
(k 9 15 0x2ec256cf5789984cca52395b3d7695101325563255e5d8f72943691ebb61c0c6495e47ccf55b1c31d2631cc37b8578fb29a9accd0eff30d7620c95b0c7f986bb4eaa412b29928954c87ec0ca9608a95b880b3c4959e19f2b9492112167ca53580c0c7b8894682be5625caf41c853aa9618cf25a911562524a6270b6182faad2530d9f2b4058e0933cd2e3d4ff26d9ec10cf4093d21c9127a4f522cf54b0c7a88f6182563e6792d7bc0c21c95968cf92a7af948adc1ea61b3e562547fac5e6c77da84439ee1638fbf52a1e63059f4919254a2e63c7d36244c79384450ea91119792af931e12514a91f33d145279f24bc48cf5528718ef76183f63244867d240e669a4a3264c7d2b1718630d1728a48b3cee88be59a3343eac442d2366a845888566848d62cd50858c244e90a50c4cc30a1249224693a26e90c4dfaaf40c5c8995e47d2744caf4e913176af9e890a46524af2862f137e8a14ad23142648c995c2c1bd8248d5e554358ff1f5b9931766a545886b21248e26b111350822e471309385a56af58d34fa48c2c616af30c8592191c4dfac7808990cf7d8cd3f53284b048f88785a46bb0ab668e611f55b35222ad6d36b2440498b3d166197619e5bc7c1fc9d5b916a1948bb4cc845d8c92ecb7248c39084a531959f6c31f6c91f68faec1ef3f5ba451a30c61aec2572f3596e2568f4fd774d36861cad2110b4385567e95ccd2161a0c9a89ab0d23998b748e42bb4eaa41acc342d5264885c4c64bdd053e820d132b094c4c7dbdd8685b251a42c50993297eb1deaa7))))))
(br 100
(br 122
(br 99
(k 9 13 0x25ea514e8d1f6951133dd861b59e14f2f1eec3266cf868a72dc7ba5ec3468612dcab14e979eec356c4437a3e5b8868fa36a4e5e0fb2524b2b21a5c90d1f5373367829cde24ca714e9b978a747ccd870506b26ca99f69525e26cab8987b3ecab4aa262a1571315aa315a6194b44cfa9b2825065a9580854d373367bfc8992a12a899f556255f6147331462559efb1054787551b0d722bc30c6b528b3add2a2a4478bea32cd1b29135868912949528c529fc388f742a4e5b050895291f4aaada20a31c65228d9e8d06f2f956224952359e30c4a9226b28c939599ca828a9c4eb0d25633e5e94bf54e4b43ca275522a5665a6b27229c8f28c95a0c3424f0d53888cbcd7490a09f6a3938379acc3958c396dc48992f5186b2cd2a23e6628c39a55f628c7353844a9ca323d872906b3789fca50d5380c34997a7e8f61c14a09413e94e61aad5b0b)
(br 104
(k 8 14 0xc510d3f4d6a716f1f0bb2ad2e1471f5b851a348fc348f98afd5397c5b8f68da5640451b15563f46d0369fa6943d2cf725a955da3c2ed0e2ec1f52d3db15224041ae5ac5518bb283010a396b15faaf06da685d8feab2465b9ec7b8af28d8b2f10a3dc47cccfa4cc6d28d8ac39687ba9456cbe534a35395938b161b050518b72447f28edb294685987d174939b495558c34144aaad468f07f4c967518489463fa651a23c9128c7f4aadc1f4a53f82ec4ca4c152226459a94c551abe5a15f414e431546ab13faca6a32ca798c161a11aa71132267557835889d055946cb56e9922662aadfb0b0599fd1a1b4979fc2acda3fa670116657956c5112489233e84b8db1346aee9a18a97a5c8f8bb92859d062a992adfaff)
(br 89
(k 8 14 0x2268f47c929fc3fd4c1b54e3f9538fc4493a7e8fa0ab7206a9880a365626b254ae0a52ca3cae22cf0f753cfe2833d315012646288f11a4a9fe0309438bb156a71762548d5391f3dd2925aa6c04ff096681ad5e2b48d254ff0115e1f49507da089946abd0ebb13d3e99a4a8a90a7d2e7b4943a9e4a47c849fc1fd2a1ad1aa75b852535a5a9c66c249924a958a70e699559092653753099959355246692251c2536265768d67c8c44e8228c7f11e3f87d43aeccf9293d2ed277d824577251324047f2ee4b1b18a25248a1d764f4cd3fbee7eff10d23c7f55893d2424e679ea559e28c9511e3fcfe1fcfd37aae820de5ba3437b349fa9efd03369ea337c14434cda7aac336aea5823e6a492923366afda7b3d4e0fef728c538fe95256cf7d87e9bca5aa6cf0294b92b9b4913f51e0739ea559f672dd330b)
(k 9 17 0x4bc27a7d23d4e2828f55c8c1bd5a15a6f539570b0993ed7221733495560e2913054ecf11f48e025d80fa6b85976af6590b13d9186f85933619f430e464449985a354e055a3c87429f448a66424c351cb42f8a7c2c65cbcc34b8c321c97b2d4e0f7234bd0b479b58a14f0b15ec34cc2bd961968d5392342d2f62a4447d2f4b91f1519ea9b2f5392342d2f479b6560af7f8a75bd4c315220d6c529c62a6e672f1ee628c529e6620aa712ec536b0c4b91e266488278de2fbdc2b96e264de7336cf54e4b5332aa30e5a6d56c2e7ea90fa47d6e679863ec21e5f3312f99b0d5211f33ea610e5ba444996e6d4ae5ea723e3f89b13f4b91e7b21e5e29cb92945d9829567ccc9e93d8d8ad18a1d54ea999b0e0a2123e986bb10e21e124bc8f2bd86c523e30c27a1ccd998fd11ba98da7e9d4cd0573eaac99b0c2fa9e2369693ade7aa7266849094cd4ecf918a3122a714ea914e49d6e9511f53946244cd28d5e7714e28d5a2b493a5aa33b89ca9cad4adc40ad37a5c37a3e6652d6b4cc51a660ee4aa8c6d2f8712b4ea669bca78449b4919fadd4e28c7711e6d61c1424ea78f8c3578488da3f8ec9ca661f64e77a7aac1dd4e0e651a9d2acf85c344bccd5389515a4a9accb07ba5d5a4d9844387f558c54055e679f44d87f2be02254cd5d86b7b99e9918a7bb0c8f84a9ad9e3dc6b1ee7d435222b50d3f8cb18b6d5350d10e33cea1c4ad2f9acda2447f1314a55630cd66d668a7a3e1ad9f4b0cf35cbccd7ea9e4703))))
(br 98
(br 87
(k 9 14 0x4d49a8919692345dfab10469234761a4f210919e74f30ca59e709968c321261c8c95a3ef309161c2eb2424acc2e2f0d0c3969fa24cfb2b62ae1679b0e1a096a71226b1221265f29d017ed6448e029bbfc969fb138ba0424e1a9e8a3c9433d633528f3d468633fc4688d9a86b86a7b093f95b234a388dadd3482a4a9d172274fb3d908a521465886c26368d2367f92589a744490a4e9dd462729ec8ca3a4248e7a4e53d61d3c32cfa8b98646e4aff15b90a721f67a1469e9ac4ed1c91a2e65a9cc7137ebe444e4a435298489aa1b250a71f67af94386f858859bc19d768726a4890e46d47090d61acc61ac9b1fa96c2cdf138b8fb0fd89947171963ed1a1eca3a364b211fa2e5091f67af97f829f1b17292d4d4b3da6ca527ab392192a4414b1b928436368d84a8d9eb312530e0a27a96a0485589251f33d4b6261365d1f292a748994f8089b929f43e87d4b87b4eb2c2f87f9ed362166f1ed2e49d26ad9090520a92d343a9233186b67a0b3d2126191310e359c45f4964626c43aec6ba78819ec6f65cb4858f38489e9c5870d48aa426a96a3c938285354a569254ebfcfe112a52741ed2e49ab6424149d0d64950e44d2582cb443a0a8b8359d438c16170d48889214439174490b48c343891256c8bc6c8bc2d2242c8da171742cb44250aad0f655a167c86b44e2e9d51890a5e9d2165391735a4442e5a27491909414e42fcb647590890d6854b88ba166f2ac871ed3a48891a5e8ba16852169151c4ca089192892a749190bfdfad1)
(br 103
(k 8 13 0x29c0d72549aa48b94f4963e81acc3e4fa07d8fa5aa925a8face4a55ca38b94e9b0a951847aa4955585192325598952cc59a069153c9c4e84e8f29ba78ab29e061269d136857c823e668b9f69d2668b8f945d0aab10a9b4a8f945ca71222454f270de3b91e3387b48a5a1ee06217353e50b4f59ae459936888b3266ab3b821636a31524a88d42a6c99842cb562ab8b9252669ec45f2ff0915388d10a489472d4f4246222c48d42cd5664d42568f3689b489472d03ec466b3d548b6a34214a346c9449828cd68588cf5f226c8f24c529fc4991ea90d249a8e1b09)
(br 71
(k 8 14 0x29c428969a50b36aac14b0b9392d446123cc96bfd1325b0b23e3fc93bcd0b96892bfd13889f4a79f885c9c96a231324679a5f0995aa48882164b137f8969fb4129e1648c4b4fda0c2e5629e92a132329f0b9aacc3789b499232ac5394b0b939334943789549cc42ce460c72342cf38fd3d7221cab13655c7c1de5af38485595a519dd870d146498f312d24d4b0b26636946ab93855cb428e5af384828e0a930ad2ee5e2b60a48c34aad1b42d472d619fed12166193d3f55623630eaf3117261c9c97c25261569730d1324aff0a91e661956859ec2622f9)
(k 9 14 0x2e4b3212ab156919230ee751765f96884986f9226a92ce222cc55946f96589b1f2ab1f33d156fd16690842a6cbb09528cd2ab14642ac44aa362f2d1259f93f485f612f9ebeca3a669e9f5524cc7da673d7cc4417e7a1f6827d89128e27a7d5da564a3f4215664d9564c5473d7cb2dfe870be17e3e45e0623f231bc9686f8fa07174d8a920695156d1037996a92ce16919390b216b34346595637be44a9f3331961de1a42d66819031facb7cd3c439464b50a10d55c7c85a1503a7c5d721a28b97c95899b2df28192d8b88568cbc2172d8b8fd7ca0642c81cbd966f89846cfef911f8687b0953a9fe5b2314f968854550d12a2ed1a58cb4fe2ecab26e3f170cb869a221acb7ca5613665cb50d8189b8bcbe1226c889372f055c2cee819bc49a222e50a2ee065f6192148d0b0f6a0877999a2504bb162ab8bc7c5853d549f31111b2ae2e689f2857fa5c8595a0a34a8fd68ce45593685c34de4bc42e1a7c95b3fb283695313152ad10e24c51a1d532f1f27f8892f25f250c397bf42ec9146895bce1a30d137e9c44852f1fe4a7eab6061c468ab41bca9518a956a6c9296613703156b3a7ae45c891122a3859034ade7270a58712b49ba0c362f098f92f0bf2312f86a5681bcc46be443c9c818f942cde3e50397c4c56879a5ef99e843c8c2465e254fef386c2596a7))))
(br 102
(br 89
(k 9 14 0x5dc8c4163eff1058d90510b3525646cf0975589567c2c46d6e1f447a0a91294955591112a49d2348aac4450538cac2460a4d6062355f1b6790d033d13619aa1b4f4445291aaf85a9c5292a20323959f233c0fef7256cf4292af99e92386886973230855cb3e6b09222858957f90b44457a3e42a233567bec5d99e9a847c854bac42563e9695f0b5689688910a8fac693050cf42cd5722ed0b10b82c7c3ba060ce9128c399367f42b3e622bc5665a9ca6b1f86898c16031711b3ed6e23c8d06b7f8ff3fa56022bd1715eff5d8ab05d9a50e55c8c2dcab8f95f530872be461fca3146af8ba354e0fe3ecdf172ac3f87f468855187f48adc48851d250eff5891110a07f91a1a710d2895293529c9a915224a5234ad944d8af2154a0ce45033a148b4947d220fe9491437d5c34c7d2b531032be36525365da5606951c6d217f851a9f714d62e2af0140c9594a34484fd398a53f8b94d5491152252c34c6d462e549127449733542ac59f25)
(k 8 14 0x11145c869258b8235318bc9603031119e8af86be44950d8b89aa1b0b24a86c5e3e4950d81a544153a404aac2d5e13b0b0f747cb73ccc38284dd25338b8a70a7b2917aca743784b4eb598ba5e16778691722e8521a9781bcef3316f1785cb492a1a12c53a6e5e45c86a9e171f4a81fd3a1fd2ab723e80abc8684c913179292f4aa9e06ad0a7859179283dbcc51c2e6a3cccf2a73315399c5c13a48d662e4fe9f0b8292d09b2ee2f2528e23e99538af132ab132a767cd60625b0d07ba165599f3196898ccc67c267a8508f99a127d88f5389b2bc5399c3ba3c23d564da159f3513a22e99d2433d57314295e2aca72933310d9688598c5cef057c88547c48cf9a792b3e6663e6121463fd462f2d19e858adb2c348f9178587b11f55a3d760ea216668b932ab1329b67cd43f8b74e97611e3b8f69d1fc9b0d2ab0d2bb67c952ab9))
(br 126
(k 9 15 0x86a42a509d29cbb68a1a4f6e32515e4792e2ed0e67cd4869155991f33d360ff1526b1f22a9ab3df619e8d4bcb10d258a5e875dc5c67867cd48529566265a30b0b39086324b1758832e66a3ac4a713a52aed0e10358c944348f92a744da159ef913a23685a7485478cb3e83dc7ccf63847c2c47a24a76887f0de588ff0b33c85a9567052064be1a2bc42d5f0d047c2e7e97a46c75684e8fa4292347be41270b9fa4697b1d035c89d25e2bd2f4eaec24d6e538a797905478489d48ba755f0b26b016890315e2be1a63a06ad09d215f2638a781ae43588f0913aabe161728f0d685abd3a46c2755f0b53845e5e81a7576d1a7b0c2bd5a406064040fa7723c23cd6af5688f5cc2d8e10b579f492853cf453c94fa214539772547ae5f24144957680c8c80c5c294de4786f57c2d6642ccb2ec5dabc4e89d439222b491a2e85a755e6b1f48a88510aaf85acda3130bb9282be2a26549859395263ec75684789d2cc943e90b26e3ec75c8829f44c9158bae48a9621f49985ab44852354e3e214cb47d6227b1b678af2957725598a09495c8b956c544553255c2cbb0b94283dae4bb2ae3e658a0c948aa168fc843d87d54cd72f57a75a2ff)
(br 130
(br 86
(k 8 13 0x42c8f196a7216c70ab1eccb9892f12e639ecb13ebfc97a2e0f631e02589f5fe14e4c8df1f32c9313a498fe639ee629b0d13d8c78587b22e6898e3fc2eb224c7b18f2f42cfaaf14e8b8a749d261fc85abd660de6b1ee7b10ab11494295f0b6384295e6b24c7b9267b10a4991357c2da2a50f61564dd3d6253e164ad0d11f2526442a3e42d6f174a8af23e98a9c24d972f126454fe7b25a0cba79fe6228c7fa4c2da225e6f26c969151371f3f91f589ec23c8537931524e63dc2d8eb908f518da27e932224c526a7126af5487ba14998af2ae999ee859f93197a4da22bc53a6c15f2b538af85a3c23e167ba158ec3)
(k 9 17 0x1ef2d09724c9b2166783ac2d868f9688524cfa29c3a8c28f06967a6c30c61479369386b1c96867cb46394f1f3e8429f4859627ccb5721f41fd766787d58cb64a14e8ba4b1f0d257c2e1ab30932be16293153de9a2bc42e4f1f86885826c550b5c9fc59828eeeab10ac34791f2270b57a242e61611f0b9392b31caf04f3e8da8f61a4e5ad116652a4a21442997255883fcfa26cff8facc494998f899495260fe99156599f50ab91314d9fe2cd724cc7f1fe6d3eb2e7a063a15622c59f4f042ac5fe216cf98c5c28eff8097649cf91a59e49d632512b899217fb2c2ccc76796212b37a16662ec2cd2b31d0acf12131eca1cdf258a5e6f0cf31d627d9292f18e3fa670b4c88945444a270b1495850ab18bae42dc939386b2ee260cba79fc7ba168fa2572d1968cf0ab33e4b1f14ecb1624e6662de2e47c3fb3e4ab986a548f95e125579f453a267fa5457c35960ea5bccc678f685d3c8596f17127b2a6667c9430d1e23d264f55e1fc47ccd0a29c2e90b332621761b1708f4d977253bbe411e86ce485998b72162e196b716e4d976cf0bb7ca568f92a55729d))
(br 134
(k 9 14 0xa357a172725e0eeb79390b57b2c0a355c2d5e146af61b4440cd1266689dcba888750ea4cd0e8f32c3aa8e6a8a8cf2468b9e63ce664859e770f31772f478f6658cb51b464ab910b61a1210b3e8932beb2c3028d8f0b938773cc28cef0ba7ae4058a6d4f1f8bc24ea04eae49b30e9af313647c8c84cbc13679a2f4f5ca131f928b930c8bc24cb18e31c84a8e2e08f205875914b97c25e6af8aab432d4e3cd1799865bce2a6790b938ad21624de74110ba790b3ceea7d097a1c7f6589fbccf949bec9791f9185dd3de61fc97a6a9d67c948a84baac9b2ee3f175c83fa5e931ee3fa5ecb0439fd9650426d2db2c963f2314e32d2d3a9414bd627b92d0b13fb2e7a25e9309721c7f97b2e2af30b196a2a4563f1784a543dc61a2f0b33d8e42cf76890b24685b3d660f651ce433e1642cf33d89755867b1d366919e3fa5aa093914f418bc24344a75599f278f84798eb92cc67a1655a9e22424f302fae4d123e95a9de6f7106598c153b3e062a6c10a34a885a3c8b99e9b63ae442d174aab47b92f256f747de64551f8b851c5cab85b4526044c5e2a85ab467acc45cab85b455ea5)
(k 9 14 0x13a49aa4b3186518c397b4468849b0c4eae6420ff4a8ff68ae4feb70b13f879c7e4208d8bcc5090849fe064843fc5e3ea54a90922e799094c65e9b1268892181b0d5240ccb0ab52c7da2a711f90829642ff4056644c8fa0321549233fd2f68abc8b9562adfe48d1125e2bd2f89ca449d2155c7d4e30cb92942ccfb949173fe3e8d256558a5a4a1452972955890930caf23e98c5c5c98657bcc3595648536ff80b1c4a92d01fd9e63c5e5a950ff23698c5d1a226ff45e5b255988bcb433d17468cf1627b92a7f28e5ab30a37d91e4448bc7d1a4d42f96642d1e6d16d4ca4a9596b1d720c71fd5eff0ab5191b52e829786b618449263fb1c55a3caf85cb5a215e2bcff65aa43fd9612b79c945190b175ca542e51e1332128d5e2e4c32be2e32c264cb90abdfed14e89b16ec30b9498b93fd9629c8d4bd0b95846a6c8524e2e9516e84828e1317212f33fd3624c88a9d86a91174d94a1fd2126ca57facc5392f8485ba14935c9862dc52a3c619655ca4c3fb2e161334792e254fe8507f4ab2dfed112f52dfe12f47a94b914d54e4a4bd4baa8a530e92ff25f098887fa6c44c99bfc6fa4847c2cff68a9445d0ba48de7d91742da2b90859ae260be89519621e655cc5eec342b1c4bda25650908d42e2eb3061a174f8bb454611a61949acaa485a5e3fb443face4242ca72175b13f7f9fca5ab6a306b85c4caa88f1ec6b68a132f63abd5b15)))))))
(br 102
(br 124
(br 101
(k 8 12 0x2fc3ba56242b95dabc3cd361e6c5434aa9557d932ff438629f6a32324acbb3cd72995790d314b321a62862d1c86c165e8729e1d49137c2d4eb101a30b3169f393ccde0a795c34b934429e5679b14fe13d3e89568c2c4f53584b155e42cc57faac3cd2e53879a143fa5e5f9315c879aab2968c1532232aaa36a71ee3450d3f83450d989fd4e8548848a1c993cc799fc9489944d299ea5a86bdc28e633f93137a9c4350e24699a1c899214a68a2434f96a64fe515fe25efb3444b4fe991a32957aed2ab7)
(br 87
(k 8 13 0x42c8730c4ab3c464954c8858fb5da554abf21628e28e878b9c5761f6832ec25286c5cfb40a559eb30f307b3ed1d624ac45e1a7dbce16112264ba1068586cac93a42f3679173ecab0fb4692acf0873ec8f4aa6576b90b31326b5293a2647d966a509921d8655cac619552af050928752a0c555325554a3f8997e9d61611e4b5295ba549ca5a8284aca68a59d553ee6a995db4423cc62583bb0e1623c773d828c8553ac49b8fd94a6aa5358589a2a70d15598646d9e7d21aaac5c8b87dc5c8b9a30b52885b4453e1717558a52367da1689618a722e7da559e679c838a9428e8599d4a8710b8b87123da2ab12e2523ad1d1e23c8553b0c3b8fb424fe1fce2254cecf9587b145438878b9c48b87ea55a2ab052d1438c8512c35d9232475b07f28e7228e7a0bb31a968a71146a2ae47da128ba55e6c5)
(br 129
(k 8 12 0x3445cac47d8aaa249512b55b46521f7471f6b7256ab1123a8bf48b0e7aa709fadcc31565296e5f1315b9fd4e2dc275a2c326a12b2968aad1e22e79a957ebb0c35f8bf2dc918feab16e55cb47996e55d15722443ccbb5b8bf2cd4b4568bdc3a87b5d8a2afde629d620f352a3c4291ea7618539fc4d576445234a5e68f55b142ed3a23697d549ad1c44cad4e27429cca42a448da563ee8e8ba55661222568f2d2624ae8f3d0b79887da64959f6a7a3d148da562ac95a9e622ed477d92b51d67355c89d2ac4866a95a9d8acf)
(k 9 14 0x2dccf19e4e94a28d6319f5519efb2ed331914660c345f91e3dd5611910f557dc2cf75b89567acc28d7e1e6bf10d79adc52acdee11eab5db447b95616747678992ad76b9047aeda23dcbb5c83ed22a76187facc86ae5624145cac43ed22a709568aed6e12ac111746d22b30bb8ba5641484cd636b96787fac44853a48b3c558bb5bb447f8f755834616915b8992968dd1c609332b67827582cf5dae65a7716e4351921d1761917678a70aa9d51b4ad4ec32dda214e913cc48d1e48d2b7baac5594e3ce1a7dac451d2b8ba36cf5c85b83fcac9155a9c48d2b3f87da45feb11562acfef709393533a463645e56cf598c312220cfe21683216917badc2c4cf418cf5183fe16833f885bfc42e2e689f67f1f6cf48acc3f87ba456e4345bbec3ecff48acd6207f1d53655cac23cee319669167ae65a216a706f2568f53b0c256cf539371e6a30cf959193ba9d6219c4799f2b3cd56c5062a5c3150d85a9d6246d2b67825a9c8f33cf355ae41a27f7b94e22e7f3fd620673fcac3f88f53a455646c93a568da9c95c245553148c5d9eb3aba1409ad1d22cf59899244a55f843ac4b733c95b0c4792b67acc4894abf86847cf50d0972dcab33e1a25c33e13479ea147999e3ccbb4b853ac4cf2cf331665dc5c29d6e67bee8f4517e4785d9093ee8e870877d976ff588bb558991e65514e4256629c857dd1d9f355c85187f33d4eb126aa512e5394a6189729cbe22ea52acfe4799f3918630d4e29453aacfe2ad1e5f85ca6c4e50aa726a9d67cac4685f23d02618a2b04a29c54abb11e26aa55f8a367bcd8b11))))
(br 103
(br 89
(k 9 14 0x2160262854e8a7e914a7c2d2b170a9a160309033c24fba988dbecf62447da0c272858b8a7ce5f69585cd48595651cf629c9d0bb929eaa1232629ea92a44d2109418ca42a844adf6f5122c540c440e220d030b1ec694e90b1ec5393a695c885bd4a49f446cf6524d325216404d31716e2233927295d24d2a748c14434c5888912ee062971148d4245c86c450525729092d2cfb888912ee461774994d94d2425292245794339129959f6831253490a50a46a6242a73ec96a5290a6a912ec516b24348942cac28491121a799d4e52d4f54df6089246af1f214112c533abca18bce616a524a1b47f23e6a29e0a272f53f4a9895d5e8f250b3058082e66b0b2570510185a5729418c52d67e8f23167251c855ccd47a8fa4ad351eb395264a315018b85198d4f051018b822a849ca068d9664a2168da84692dc164d68553ca5221359292b1b0b99aa3c929c5768d13553935489294d6064b4a140c9aa23093ec285fe88c94f641440d12a54041954a45e0a22d034847da374992a456e2448328f1118a86882d251b92905316026924a41a02a1518a129c26b11a5893c36167d86d49e568318a29d1229d72912125390911653ca6068b90920b17a4c050ab1)
(br 129
(k 8 12 0xbf0daa70a748a563154d8b92f0d645b15e6a5092c8d4e51422e47655c8772bc8baac91a9d8ab116255d865d8116b9315621f6a761d1c5f8775caee2e186bf0fa2ed32b979cd44c8995d891aed016184c99c9116e215630153861916a106d928bb4aa644a8c3958835da957e29419d4a58a2c80a564aabc0c34692b4508d61d1e02ab122a762ca4a392f51d2b50850aec509872b5f8fb3cc5454597aed2b0849d67a3ee8a10efb9ad1d7227aa73cc478b10dac345cac23d8616b3ee8e7353a458b11)
(k 9 14 0x1330b09985cd44ca661ea57a345f95ea592ca4264c51624cae65a2647dae42c972c5888c520a2fe222fcc594a4453a24445292ed7e990fb4c947888c582ae5ea0b95d9ec62a8c5ca643d576589294458a44420e8eb15c99c6198a21691b152558c0440932bf508af284c5046abd1213957bed023ccbb5c8f31e6b91e6bf1ea5784bdf77b4cc9e184f545aed333514e315fa27aa117695bd533294ac84349825897e2c49990b055c899156528c121562c50850d2ab26e0a589354cae65a2c492afc3ed320e72f3a8fb58ae419c755893948b162231492a64a285d253233fe4ab114ea5149a296348e4b110b9469624943b8dab94ccd5421352ed4228602bf1222be6e2bc3f672ab388ab136af80b15022bca125a4e55e4b4d2c50991465da957e09cc2ccea51828d62ca49cab22ed2b4c8af2ed022ac95a84a3a56af172bb469571dc40a144ca8450aec5c85da6632aaabe17354ac5c28d7e4e49cabd8a2fcc320c4cd095fbcc9caed4212abf09511e459a5e6c508b30de6a117e62885986f350cd54a15979a8453a2e9589bd65e6c522e9a8b721516b9588a710252512bf099d45e63d4af9cb14798b15665656d595d89cbd41a48599d2516b98285c87958a6c9ba5699a7416261d665618759798b15da84609862929d2957e09b5295739628fb30c7d986831f661bcca294abb50a04608c12c54e2757e3cc52ce58a564833cca294a7aaed421e66910ab10b2ccd3a538572c536755ca2e230d)))
(br 97
(br 104
(k 8 14 0x2ec24aaf3d576ff05fcb50a1d5eb0b14e232ff25a8197ef3629ee17e2248357cb616a514e29d8a29c4cabd762fc48b14908995091e57aedfe2844b51e28d7ec514af7142bb7983cc9951afc22ea517e99508997aa9c5194a0e6338ee35a9d32af85cd45f95e29c62abd5640caf5d8af156c515ebb7f88540de629c6b2ecf33fc4794e40d6e7fa348b835c0de6a5928bf23ca329c5194e3bd243cc5d9e74f2f8bb478977f851bcd7ea112b53851d561626576176811d58aaf9a8992944b8bb5797ea123c4fc8f2fde62db3f859ac2bcad3b94a46b165a1428528c9795e5fa645093a20c41aed32ff7aca42ed1e11ec5528f3293015188926456d24ee2fc2fd4a56bdc8590b4a656a742846912a728c11ea795899a3c23d4f3f5da65ea25285a9495a028597689035cae16257454d53f5da655f05)
(k 9 13 0xa1085a64ee265eaad1424be22c51328292551cc58891112940932a185afc3b858a851162888d1c244ad9694231623331430b5f8bb06b57ab4998a185a02bf038a85112152e252a14457e4844dd013b8d74527294bf55ec540c5c2ed423dc5190b0b5f857bcd39628bb4cc2bd76629eef30a1ac9170b528771394bb14a71173cd2e53a848b9e653853c2d2b3cd8aaf588c52fc2dd12f50912c442d6e89568aca4489629de0a22e43a84ad0bb2452ec516256922a718a5b8a13150e53cbc205762b2912ec4fd3334bcd8a8f0696297658879c2cbb2b49cb1502af25648862bcd4940afe230d0494da9aa9caf5d862abe8e12f538bb57ab456afe5214594abcbf8084783baed5f2914a14a6d206522ed5ec509aa047ba9536bf798bb1472c82667e6d5d88f48a9c24a99538bb29d5e29cbb47ab47bafc429221768d252815797e252349b44dde6810bb29cd29147b162303))
(br 88
(k 9 15 0x1f6b90b74455a2dc7d5c85cc458a4040b34f5694f80add970515a2e453b162221ca750c2c5c94265bcc53d5594a92166220ea51d3382cb43e9257dc45720ad96a02975089490580add96ff06b5684da02970ce26de6af6288524a4cd0ab914e414eead0ff2666f122b73b85b8fb055c86f2158b2d0a4d142cc1453c955a0fe7fd1c3eccd7262c447994e25aaaa8a9aa5dfea145c5c658755c95f45d5a1728714eab0558bf396284291739539960ea5dd3c3a9225dc5c8b5ccd422d7232c20d425c92f65a1df62aca7a1c8b5382f95ec52b4214ea4895aa71225697645ae62f59858b1d248529285831c462e57d0b5b9dc444af29e72c514e176872de6629c97a2e72cb13585855c462e42d6e28b112233916399d2516b9829114bc1dd36565967f212216b22928b4255a415729711622cee5c89d65adc45eb232d02af79c348690d539475c84593c869f67f568cb13643525659fc65adc4868e6598aaf79c0c1173ed727f4891f22e7f56844e8e7f113a39bca7c8c4365a27f0153851e968dcfcb187f89d264ab7149a3a024052d3794b4ae3f17828429558b837c4cfb96843bee233f252829f6173598bc7c45e1a37891a42949fd42415454d596106569bc94a0ab78fd3e1641494a2e82a4484a2f0110545a7e47e2e22d0545e92ad25a849f62acbb05ae27459494982ab482c062e971477d88dc945263717222fb4897645c8daa72580a1dfeb3)
(br 91
(k 9 13 0x1a2bb172568b925aad8b896a0c75262f568c2c2b40d26b7bb45e60aca062ead15e952cc568f33491757c34578891a4af0693fd665ad185a94569962fcad7a8f31970b08156865c2d335547d2a0d24951acb818ad4044054f0b5984056628b1f097c4d37aacb55a0b314c2655a6ba2c7c47ec6aacb52b0b8b83a91b0115e659eabb0a523f450b2358bb47a3f653486b12aab0874aaeccb46bcc489464fd1f4a8f3528a3254990fea5aa9391769925e17e9e46d39a9841a667e917ac2da3291ea1655a5c842d32ad3d4b97d8bf12597ab4b98b856bdc2e4ad7b88b539768f15a15b2f5d8ad7bbee06234a50fb7b8a3c953a23eb913fa3c949fbd54e9128a7a94aad5984ebec22d4aa70fe2168b3a87a9d53a26685a2c792954ead1164ea16f314e2055abb86c445c8b9889ea17280a34538895dcbd962ec5ca3425a579dd5a5cc2e2e3dd33088a9cf74589d659772f19645c4489128a9cee172f545c2e1a525013dc077929ea9d29d2227f2545e028d21a0917acfd4e1132d8bc2d6632ca2a5a99a7f0111e48aec3f976539321e6f7147014283f923470b2cfd32bb0b348947017a8b3a65968d0f545853ab5961fc4cabc4cd214cb2d772f0995799627e990feb9132f51214cb2e623cca311a56522b903bcc43bc7cfe2ecf34489fbcc3fab4d69996899d3c7a88fa46033f94c2da305)
(br 85
(k 9 14 0x21a819ed0b2222be064ab2c11e09990a555ebb9a90b0ee45aee22b9109434fe2230d172948692369e1c613034788d08d1a65252a5417c7f5162e8157b143b9962363e096d3c8747e6a4fc534d34f27e8794aec2844a8be692128d9a84aa4aa110ea69a652c547b445c9329485dae5162024a58a8d8b8ad092a8e5946c05663143d57685a643cd8a2bcf503e91f694c972690d647a357632c1d4eeaf85cd44c8c2275333b84ab142651e5092abb34862bcc47aec8f996165eb014685dcd6172968bfc5c98a2e54e216ad21680ae41723ca34ee348236727157b162e176629ed0b0c53d8a732e167904591f39629a41d6a615a5da5e1642c79d3d16b98689d14f4b91ec525a2e48d1a4fa122691223fcb28d54e4a42c8fc062e7f0b924488996594691f14a670fe36a9290c04388718f91e9134a9d661294ce028d11a1a460a34fe3a9130ef3f47c8fbfd760f22ca358a9708d0de997a837a65961594a61634a448ba8e9583f916a60e67f85a644ad473893265a363ea70bb4043fa668fbcd1a20295a35ea51c959e6c510e7faec7a9298f9492e65b0134a3c28e8f5da0242d4a2567511ebb4cabda305)
(k 8 13 0x4a457c2c5c976578438f6bb10f0b143295fc849295a4d485d5421e16955f82bd7685cd573170b923ecb578f75f82866acb0879aae44395594a548894f9ac95770311f4157226aa128d7e10f250bf658bf23d4335197055db442657656929628991424cca57e122bf2b45faec5db162e1f71f11f8d9f646cfb56b149488343c2c3d87b57827efb424e31143aed6631485acc8f90647c94c2d22bf07b2b58a2528385abda22bc57aec7b83da5caf5d89712aaf85ab41fc875d8292bb9788985c5c5d9ee566170d408f72428692121e6a1852594aec21a75ac88ba675594c2d2abf1095f9254255e1364a52abf0a34aabe2e26c8f2fc1f75942d2aaf8691714594c944dc713fc2606c504ea5d8223efb0d67d9a4509ee7b1062850f0b5fb45e6a5)))))))
(br 98
(br 103
(br 121
(k 9 13 0x1f42e6669d25a57cbc2bc9d3d82785d3bccd367d86b4cd16c32ce30cee4b5170b07b9b82854a5c95f2fa68a5212a72bc82ae51a142a514eb92be16c70fb4955e294b910e4da9e6229c88a2e4e116b125e58aa6121c496a0a8915e4ce225d61cac848f60b1a293d52d22a70b135b0d1615e38c244894e1ad1e29a3bac516c395c0c4b60a24a6914f2b42c4cd2681ab28b5292b15288c94fb5784154ec729b330b14d91622d8f4f09b25e9322d4a29c8b58d157240d2f4dd4f28c0a9b5c4516979032be57450a9968a91528b88ccd860e32f137aca46b110e618a32ae96cdc8746cd6130d2664949aa34428bf50888a6d624454f3d09b95c361208540d3aa713524f4509b43cce22a911142a8cac93a86a7a22d4642492ccc9ec9cdaa1618a727a254879aa845151703086aa68a13b659998e9313626d621869d117451366d43c457228a84cbc849254368b2b21695c9d5ef9)
(br 128
(k 7 11 0xa985d3d1730ca79868b8618c38b9e67240cb384887255215ca34909033d57e0a95fb0e5a29cc37e8a32127ad6429cc37aa5b2146ca44551a2e4c3a6885c5c8bae481b0dfa42cff4a65a47c85abd0327251491949722ce128d22e3e97261d344e6132d9aac49a85ccd51a2e4a926a95abcf5a68b94ac90d3c54b0e5b05)
(br 72
(k 9 14 0x42c3592b1720630e2efd0929c606959fe486161c44995ea38bd3440e7a11751835c5d0b59968ff24630e7317247037e8929fa8525b0b1464b52542c5e9ab10859ea5a2a4af29e9a10342cf45190b2d5892512536d3445d472d5289c8e3212b69bcb428aa75981ad0aa781cf495a2e81c951a14af530c7f9871708b538bf2554a30d63037eca43d53a1b449d62a9484f5a68fb30c4bd47619f70316252d47171626191f2b9688b30c8496261cac58987039ec449894d92a720de9b2222e5ea8b14f4e546234e2a711145b0c549475ca73259092530c29ca999a4a619c65610b98a8c4c6b27111138ce62f051522a57e57857c95661f62c6131106d58c96aa05f4958eaf2ce72102b30a5152814593695cbc7b2663d4a153c2c5293ac3479292a51913b2521285c443fd09a59098dd1c7a92a2352d6388d59ce54629c578c354894cf54e8122e958af7d98e053d2cd68da567daa50e4e444d549eca616425251fefb59ac48497228e16672a794a350b35)
(k 9 15 0x2b2b9204619eb29087858f59785595e4dd3d549725d61c444f5862bca784886cd431cf572f91862bdea2e440926af14254a1c4ea1a1b67ac388927172275861fd5f3d17257c35f224c44552c33d60a7114e1a421d42f984882aadeac10fb968a7c2cfa4a45ca127a8f585cd58e0fb94a233d1268f9865c885d155e4a5ea8d102588f552bf64254cfb46c7dc46062b282a12a51664983e8d2a5234b1458829a4b123556b929a968fb42dfa5151aaf0ab29d0254d0b45b0e2e08792a34559662227d53cf449542c30953e9272167d9767a2167dd151a7eabdf2222b90baa115e950fa5092ab11ea43853c15722aca7618a714d5e8d0859eb354151a1c4b9a684ab1e5aa5152589ea24d722a58624c8d5788d0a982cb54a8910e7a97252bde56672122e4c34265a46e9a2e49294e4b586a90a57aa2e421727f87e9ad5eb11728d25a46cfb9ab0e2e11e9eae44467aa781857bfc92b0c998938d9f645ae47dcf457bf5f22233d3f42c6b222d4a1472d2bc99bd60a117333ee230d2126194d4f4fd538a788c0c1faa74092a51572126af2148b28d86436131710d5362e484acc361642c1ad5f1758885abd09216b93d66a2664ddf70d88885a94a7ae4f582b1c0fa11b217da4a8bd155e2433d43492bf5860c7111270d84be672434b14d492a7a86be442e1a29d629a9251f6538e30d7cabc1170d889722bd1111e4995ef9929054f44994a117055cc354f2709ea1af9414e24b50d1733524a86a7af942b0c1c4b18693721e6a2c53d8895710aaf14e29d421ad5e1ad26819331fc6d88cf5f3091053895e1c54a4d445c444d987055c9114152126a1b48588a0b0d53bd65675))))
(br 97
(br 124
(k 8 14 0x1bc21cfd50afc434fd4393a42abc4795e11f0310b90885a374751abe722fcaf16d5155e3ece69a2b67da16af11e5f95f2b9e852942bf14a29cde2951e42d2b57ce5fa672b24968a23d7215303092af28cfa23c24c47a864b47368b91b4bf24c8588f368bf9592b49823e566d42d5c1f64251abca385d9088f36c0e7a28495946af86825c8553c0c29d2eaf15e49a945288123e8e7f85f3fc858a7a3abe2e499254a424e8b2b5fa85fa750873889727b0315f21ce33f2f89e91789a85fe28490cf50d2741c53a50bf55e0da890ab1d4da09b9e9b4fd89a8428a0a43a751ebb27e2849a91740d02852066f538a126613a6d819433d41488a8d1e514a31370327ea15f84393d47d1493a8d5ef3)
(br 104
(k 8 12 0x3cd7ea12ac40522af10a4ea9c488bf2ac2ecf350a9cda14e57c4c872fd3a44d5a3d4ad3aca428d2e24a1e55b2f28d1e2ca81a2651ca50d0a147946244a342cd451bd54e8d1179c9451b50d3a851a3c4b50d3591751abc1ae2ebf488a329c1be321be5284abd5a1aca31eea7085a3c8951afde6a5122449522b2a30f347a9443aa4d20bf48a9448a9c36a5aa92b52623ca70be47a8c51a24a50a3a692b38aa5ea12e1c526a90ce44d768915247ab41523b9d61653cad94a455f05)
(br 84
(k 9 13 0x12d4d4f327e7ac143cc919fc44414b228c94a0a713a8829bc89875909623d60aff8087110596a066f0a14467a96bfd229727a5689d10b3d1eaad075244f342cd50210b035883895af5828bb04f40ab4339225d88156cbe22a713d948f39a891232949d445ac43ed364588b49cfb4888b2147992317435466996853bcc4d5177f8f32b503295093520256ca5057a8ad0674dbce061c44499c1ec870e64d968811ecfa86a44435225193726e674d8f624492ccd0ef30854588b3dab622bf056c967e4166a1e656a243aa5c82a4e5a089338e32d1e69e97479c3449ab44452935856ca511899114a57e4b50d589268a28e75404274d625e9fc44be3b82e93b1138aec1be9a4450544845cbb1141526ad9093507b58d3485c1488a0b3d1294450e5897e2463f09b29359414f54d5654f82cb44960aad07182ab629a3895a6b85c3522af)
(k 9 13 0x7ac151125a5085ccb497bd60a2ed2f88a5c589423d60a2521232958ab622bf09e404be09356ac456c457e1423883a922b142a5c7ea2212f79a14ad2ae2869efd2fa9c3884dbcc91428932228b56afc9aa422144e4d689cb522284931f48d0e2227294650b2d2b68a14e42ca42567733ac5faaf40c5c2e682176b9aca2e79875244ad2bc2b67e2455f0b3cd6215e91071478bb57a245188f48ae60a3ccad14244aec9115a3cd728f0d25890b56cbb4495b48abe22162f30ea1c57697051cb5e63ce222166925a7aa244b666b982a3c4151156afd1656d4f162c1d64aca1c9c95aa788f2beb2ab272232af4897615e894655b4d14e5f89ca334526e7e9235957c5c5f9194bc8f2bca2afd5a56c9795b5791f595d8bf23d23110a0ab28f2fe5a12243a3c4deb2bf888ad924ada455ef340c342ee52529623f45f1772f5385f26a6b1627757824e52ad4057e234b115e3ca048b0bf40858d361a9a924378868f2814795e5fa4492894aed2b9783cca45dcbd1e4f52916294a6d7e6d79889aec911772f1764890a5688197a9c424da4886d978a39b6268f0714dd13408b11026b48856ca453a274790abc7992995891122ad45afe2303))))
(br 88
(br 127
(k 8 14 0x51996a912e578fb51996f91214fd52172ab8bcb41ac4aaae2e284af32df2fd0cbaaac2888b31557dc5d0a0fba3c5e4a32c4a4ee65a6aa98af2167ea91253b8874292565ace7a1dcaf32c92accaa92935937177ea4431e4a26c43a8e6a1098f996b34683ba4224a3e9de7ea913f92acca08fa84a4ac796c049295e45449c947dcb58e4a45491b2510e24df612a8755860a1d372d8bbcc22e90a5d662027b2427da1665a8c808fb92996a290b9facc3eaad8ead)
(br 121
(k 8 12 0x7ca1a8745c63917409194a892c4552495f27d0875365653442e8f3d7c88186a9c8689ec0ca2be50d538a724c458fc5f1f64594f4f638c73e50d12a29d257c8a786d155eb90a54f422cbef940d4e052cb4ab9f97d8e14d54cad0314e51be424c7dc2e5a3ed2529e9ac757c9c45c56a7b0327af908b21eb232c9321c9f0d53850a9c8b2569310d49b2d8e29ec725a4a8a726e068b87d4f5f229c931267314ea526e1b3722e22e1a32df2873f86b2567326e52d3db18f912a174ad22cace69325e8b90d1766e9b125869f2875f833a4c7f0fe55d1c1fe565493d7c94b4ad2386a1d5f09)
(k 9 13 0x1dcb331c4a921639671f18eaf18ecb12612156a4d162fc49972c72bcf665865a1c6f0cb53abe461466f14663abd57271560a765a1cab958959165590f112be2f1312f89892a353d849474bc7ec5d5e0fd8bc4c9792f45ccb86c241f4fb4265e91a2eaf12e3f46f0fd4299687538a15f87b45c659093dcf4928cb53a2efd57d1cea14e9322265a1c17287428a781853c4d09659bc1cc9b21e122143ea5ecb899fc49afc3f9470c6a2a9d096584a54743c9433c5c4395631c4dfaaf95be422c954b94e63a5624c6f5689731ca710d538ac88b9cc350e6397c3ec8b9690d88afc8f89515301969bd221d5170de8ba5c4285332e5e872229fa3ea70c729cea29c8698e5f20a6f48837cb603270a7122809dcb3ab8a78f9974f5c8a731c63896c5c42a233f4397c9f9f27e88ba5c11b3f42b1e5a659bc0deaca2e5a3e48788afe262a49c9faf90a931c31e026f2f8a9139404f6c70c74294643497a26c7659bceb4118e7c8948ea439ac7ca1a9342886a447ca1d96126c751a9c147273a89e8c796843d654d86c9d22fb029cea489bcab0be7ca4d0a156499ac7751c5d5f0b)))
(br 85
(br 124
(k 8 13 0x23c6f07d9e9177ec4c0ff1b45e1b0913d8493d9187d53cd18590b8babc8990352844d96819f4fd3787ea9446c25133f90b4791b1a30b1fb175799c424b942a0621289a9d96043cf6121fa9eb2e275f3f82233d84a275f1fa67478fd27a8b9fc38a2e930d127b09bb8811acdf5b22e3f5a30b57cac29d4a5c8538e2a520ab911342622873f909036c462642d2a43ae51e22e1ac8799c45fe3fd0913ad145c48d394ada2fd57aec829968198e0b90f2cb40e9ea731cde206a510d38842a9ccb43c24fe11a86a94929273890f0910e4a88736946b9479254f4408fe87254a312593c155ef3)
(k 9 17 0xb94a427b4142e6a9faa44a9fa46c5c949fad10a93469a1339acb4899331ee434d409134848fc5c8f9217ab451b0122690a2e28246c4c3d4ea888895293346c858e234a568ab4578af27e8f54857d048d8b92911e8d68aec7f89528e5a56a7a10b8ba82af04ed066aff40886a3caf49c5790f0910e9fa2e63bfe2221c36a3c1f68aaf129639a2ff1318693140cda4590b21d414aae44794757881a3caf3890d3450f0946851cb50d0a33de5a1fe1a7114e9d08b2f94e7b88b344c751d3456457aa4d19f8f78187140d112bd8e7b15e4790e31cd151863a725cd3511a587f23dee8d14e12ac72f8a924e51b451e45d5f0b52bcc638f347846cfc8f4984788d274fd17d4e694a4a98f879cfd171523cd1734cb463b2c275292a6022055a2a5e71f4d8344a947a4c47c444a55a79c7e4e4ac378fec727e6387f8bc44cb8980eb2d378ff3f14145d2e2cd4f1f0f35488fa54a995a6a86a3c51cd23ce3e2a4b365d3d7223c5998e2a6a931e6618e690ad639e4b953c7c4055205f80a2c29d16ad908a722c53ab61a63d3c0f28d8089729e3e11b473f92b2ec1e51b0147b45ea153519fa952a449d133c87d54b1c86880c855263d3c10e90ae52a63893d4d532528e8088d89c5c4a46723e5680976d15787992d2db33a0aa49283e9a666266872768259cd42a64a468bb2b6832104a91af39486926aa0a9a7d1413ebcd52c70ee57952175722e4d22e51b171354fd5e11254d34fd2b6820930da8f54d34fd349295951f202f546b45ff05))
(br 121
(k 9 17 0xa7459092e53703081344c735936458a7272849fc964350ea109521d76af152689370d12ea734d1729d9a9455345c9f75986a4c1fe934b6324b612a890949e722b72d9484594231e4e57cb45691f9cc36b22b695b1cd107f6888b24e6b63a841ac8b53a4f032be9a45256828af146bf1168f15e253175f86b22d8f6311e23ca3638c72a52b26d7f3715217e93688518ff593e9c65a204d11264d91e51916a90a957a0640c45b1ca9346ee7d08b6388b549a25d11e45c7fc957e4ad1740d4e6da685f8a79a86d92c0c47aa53a1468f0849ad26126b945b1c9294d99a12bf14d56606b288f22d7284a9c9294e849f6af869a4478929a57e5788f2fc92abe7e2bc2a64b1115b9692d9b892a4cafa6cd58e29a96a7ebf6888f212bf126c70c784abe1a12a7ba3c6b1ee9b819ec2854e5155e12aa71294aabe2e28b392e45391e5790f09868af21aa586b1bc637ba9e06212a7688af1728b1092e4f68f116a71279c8ff948f72b72f849ad8e8d11e23f1720ad12228fc354e0bf2d1a29322e68a857e22c4797f11284378d14784b5fa4d8e45c24a1a28e2e952a453839a9e8ac757c2c989032bd11a29274c56d103a790398a8f254141eea781a2257d151a40d112bd051268195f254e9334945fd5cac9354e6125656598a8511091a5e712568b94f0ba2abe1af9)
(k 8 14 0x10b25243823caf31a4c8728f1792a0a8d28a818b949885a2f45578a125685abe72fd10b5788590b49a3e5656c25cac1ae2f0b14e9ca0657c4dfa7514e3f945578a721cbf2bd3a22ea117e93117a2abe1a08bd157ea124c53a2eaf7eaec2fd52464a91b5a22543ecaf28cd645cfb5faa65a2329512657be5fa057c95661b58e28eb1ca449c65a23d49354d344a9354fc35c5c579465fbed521ed0b07b5f92a51bed8e1213892afb495672d22e59bf52208106f44c855eb31665f8635194d0df298583c9bc92bed1942457a24d62cc8493492abcf6284814db1c509054992957b455a2e43ed351f73f439093ed5ea9090c94f61ed355f89aa232513f88a127143acc2225c98c2e52a93a089546c5c929254e86312f1724caf7ebe576ff))))))
(br 104
(br 130
(br 82
(k 8 13 0xf685afc3eae44d4859983d56ef7a587ad347acb430e9a49e1b5585a0c359663dc3a9130ba6847d272908f8590b8f90b5f90b61855c7d0b59a265a564f986a442fe162cd0a09185afd2642d5e23c0fe4699d7223ca76098f1f2bd5643447ca45789396c544993f4354e1233f478932157e58c48cfc96875184fb5757c2d872b18e5f8bf11235b0dee1728d43430e5af712d94a4f0b4283051b2917e5cbdd0d12d93c2d261a48d1727b13f5b9730b8fbcc4b98e5b966538c311e3fc2d0a0930b5790b12b5791ec3498b324c53a16af4c8a708f30c2c4b90b3f91e18cab53c7c4b90d47d4e0c30b47a4d72ad)
(k 9 15 0x32d5aff11f32c8fd155ab90c73a8af23d762ed322ec24d8e217015788f2bd772d10b5797210eff2169594142e8eaf5dbf52a0cb3fc4c80845d265f0672fa9e3e2ec96a3f0114f473f90b2ec338ff011fa3fc7c9347ae429cc78f829d33473f8b92ed1ef523e3051f798f532d4d8087a9ac8723d76ff46865c4c31cb34887d3b92665bfc8f82291a930ef0b4782465f468933ac7d4eb956aac809274c616216911491533f85c065a86898ae44c616917e8504638ff0b80976f511b2930b809451fd76af10b80ae44088fa247f2ecba9110b4190b2171f488ff2bd76fd4a8bb2669fc048f8cb5d93f4cd4580bfc98a1a59a3e91085a267f1268fa4475a389332d1f79859b2d1f12644cff2d80ae43f8f742c98a3e59d1d2229aa92647f245762cd1f28c4b6268d9fe02f5469012eca5a4c0be8da2c7c5d90b428bb217278f84a6165f0778fbfd269104891e7b809264fd4b44c4be97455d893d649185abca4a2a4cd2346d2d80897b2dee5043f83c8fe5f46aac1265f1deb67b07f63b2e3e2bd1f5352d0c73a8ff415245388f17d262643b974ff3185ae55ab72025d8adaec48d2b57c053210d53cac8584c5332b53bf50a42c8590d21a9311e86bd54f2b16e0ba37aa4b77b895a154ef325a1aca329cde7f9334aca347c0453a5e7f87724c95bd51ebb468f72ec0a2a914e5d9e51a2ec91c2d1f490b94786f2ddee48cb71d4959574fe166f53a14279fe214be0be8521695cbc8da566f5391b2524c9732b0852e67f0b47a4c1e51e489534aca9aa5264acc74cabd5ac3))
(br 124
(k 7 10 0x21616518f35f8f317c6f2fdeec3146978bf15e87272558bf2bd0e9117e751595b972618a14b57ef385848a1c619d4958bf49965508c396bcdeea516e0d71310e5391e9d61844d5548a1445d22951fe2452a3aaac2fe6a44d0ac38582dd253fc4cff15e15f1361a7442d5e2bc8f7f865bfcaf5ba5576fd)
(br 121
(k 7 11 0x7bb0c8f90147dfe2ed8640490c7d720a17bb0e528d0cb7f84051f0332d1f5c92f3dd8699023c619ae07092e5ee30e52a51422dd354243de064b66ac34681ae5e1ad7ea729eacc7c6188b5c81ed7e5ca4c9596e5f98703a6835b04bf30e6af723e15153e3365988a71fc53b1c1a52653afc34942c3126b9acc2d4b0d)
(br 127
(k 8 14 0x4bcab30c8091394a345d9218f9218091394a64a50af5d8a11b44cc85862bc849d4ab1133ab0c578b7658c32bccb94861abccba6a655a1f6292fb5f8935cd3444d5b17e5cd2c30cbf2beab0b3ee9a1865fa4c3dabd3a8315e4a553242fb2e4fe48526ad52c54242bb4048097735272a3889ace0216f21167135dca51a196484f729282992345f9293685797e9990b0c5c84cc847dca50648a953a10b508a9619567521644cbf61a021065dc5489c04fa9904c522b72ae1616e94c4d7616e59c4e028d09120c63a262457f29858bf2e45f8fe838aa969af5042d8e4e57695558bb176b70953d6165d842ccf3911ebb9aaad1a42cbb216af22a85892a428d5dbd45d8832ecb98a8bb0b72fcb941977157ad344ea16485761ad252e423d769555cd532fd)
(k 9 13 0x15e2aa891fe5a8317207f94a8463abd4aad0832b27515e488eb3915ead52c3406b57c4d32fd07f44896a029131d724b49692d89a2afd0919687722a8312f8a9d496c050b4d4c815e89519153fd344e61a750899689cc3444cb69a915282fd674fd2280a148d92741891b19766d13f4c8994a95527e8352cb40d68331ca329a919c97628e028d94bd4204998a89d22a20ca72fc3e9f64d4d6af4ea64267355da028d7e897a4cc7097ca64a8aa1aa70ea1ad32af568934341ae5e15efb9082e50a835fc554a1468112657a64a685fccc57c850625ec723c90abc2bd3242afe56a50ea2bd3231c499bc8f24251abd4aad146147354682fe2e9314e4797ea10d66397e5194d908832ac9098e75acabd4b0d0acabd3a0a72e69e11eab29eb335468484eb5527298a14a6c545ca0229c5ca028f60cd532fd272608ab4e8478fd43a745c92f5398e51cd51a1b4c72ac25f2ba684797f3313997b1e1a7552855ca39685797e857ed047ea624065a8ad34999462fcc17ecd53213341a949592b529b47ba5e4e58e405468d099369469d94bd616c3)))))
(br 92
(br 130
(br 89
(k 8 13 0x216832ec21e5a8f92310f172464b5118bc4c1eccba3d3cfe2143fa8e4fe172d0fd95c7ccb378a3976870cb809bdfeb111e23d221bcff5885291b213f49153822cb28d294feab0b129c7fa5847d2d5894e05937a345d3fd1e1629c236b13fd1c2164a93a46f713a3d4ff0b08d53c7d222349d217170b5cb4398c7378baf585cfe02b712346c55c7cf948923458a594f85a373940431ef32b53819c51e5a7fac50a47d2d5ba545ba74338bb8584599d62a512b2dc95a169252e3e216a59bcb796a362e2eca3891a9a4e2469f1b12a3d68e3d6723d5762428d80d2c9e88d7acae4acf)
(br 134
(k 9 15 0xf742cbb222445ee24e160de53d163ef327a7b8578ee459d61610a2c8af3ac2c3f94e12a5f4888f29ceb1f9591723ea73dca7853d1e752c8ba22c772fc2d5a090a4a6f7bcfd4f0de538a91de9f1f7988714f1f23c92a2eaf5daac9592b858772bc5798e5f1be3e2468fa56851234ac559264dc7cbead53877256799a49798c47cbfbb88b9797c8892b42a1c17c8742923569be6610e8f869083379265f85a1424cbe8f86f1265f85ab62e1972b26685ce442d8e5f8932ad4ead9392321628c853788542d4b3914e6390b48ceead0af91bce9eb114e32e6624e1de9e6f0eea7858a7116f722f1f0afa5a4e11e770b28ba7c2c32cbe0ef4d93a9f33b88f715b88997330af3d6962bc8dbd69e1eb4fad875acc2e7249523196a2a9f3329f1f79adc3b92648d1b4ad4e2dc63916a50eead0ee2f97e850ad0874da169288830ab45492b429d5eaa70f34ad5224d169d9985fa2cc717e538b128d162c4479d58e8511623d8e9325ab291e569dc5693f9587563bd6160be5fab4ab25e9b07acfe7231c7756c2c4293f88bcdee2227aa9c60a1c53cbc8f5db0c24c85aba222ac88a2dea1172729f17858778d852a6c27622295ea8b12a4787a8d28b52c2d064cc42cf59aa2e13a1dd0b57266f5a9ab33915754e673d0a5248fe6385491663c9c3f8c34cd8ef53ad3422d1a29c9b2c50a2c52a528af23c47d0b8ba14eb45959572560ee8d8bd1453526182931822ca7c9751a77a28610f68b7accd764ad2108b4ad4e4ad8745292ab8751268fa227912688a2c858f64d9164458e85a288510b1fa7ccde6cf)
(br 99
(k 8 12 0x85a944599e61885c043d91f859d422c9a47b3c8fac52a3dd0b08f6788f61cad4b2d14a4aa162c656fd12626d9e1dc9311649b2d620fe53c2c1372326bdc4dacacf1e71598861c2c30d9f2b19e3da16f34792b8fa3414e3dd0b45526f352845bdc428aba1616a7101858a595a4d8630c930ff969268b093999018f9ec1228528cde15e8fd14f63e52749c2c3cd2a519273fd26cb5889312c579ec58a2c5794e29ca545c2d9e7d2165390b52901196f70a4a3cea22c993fc2d6e524479ee2928f859d4428859890b47a9d861167713345b2c919fe429967d08bade8a32d0ba090ba4c7d62ad)
(br 124
(k 8 13 0xcf0b1969fa9509325d625d865ac4ab3f8ab26d9e8d0ee30cb7136cf42895c9d269d12607f6594e5f87b32d5eb133e8e1dc55837d5d4e8514e5fa4ccb15624ccba38ab85abc4b53d42b3e562fccf247490a34f4b0c8616af0f72c68acb799f491a165252d8d90b899135d90b0af85aac4eb0c2a4851fd1a4eb3e5613da2c8c928931269d9ec9de68f21617f0b4989326d9e16e679268b12a20d0a52843a0d270b32e8e266a725a2ad0a23d2665c2c55bdc23d3a0bb1742b3e56214999217ba164cd2167a4c7bb2de630c4eb3c1753a33d1a7707f2fd323cd3392a2e9332d7731)
(br 84
(k 8 13 0x9d12622d254ebccbb06f799221748d49880bfc29b4780a161f63eaf3a80ba29a34faaf1332672546a3d76ab2028f898a2e165394108d45bdd1f42ca7488932152d4451f998859d485a74499973147e424550147c968ad98a3f0b8badc2ed1a2ec93568872dc6f1ea5f2fc404bb4adeb214e84ad26539768d0855390b4ad26ad126404f32ecd21a6429d9889d2ec569dc4e94e850874e94e5dc44fac30ea10b37a2e61cb492cf4ba202691d479976a53e85d9dc5247b579f455976a4829aed2b96cc4559261565d9f4ee53c7c5d842a9b33496568f46898a4a888f73acacf329298aeca4a3e3ccbb98c853acf)
(k 9 14 0x16e274ad5889d679645893a67895c553333cfb1111533cb1468b74e8b721699ac55a1feab0bf998bf85b0c53849ab57eb109d388fd42b3cfa42c13642b3d1b330858595a8910a24d0b56c544894699a76634916e24d2e24cfd4b59e1626196e7aa5c1dd6ecf4e8bf0bf5897c5592658a5d5a13a8d02f99e5f9a53a4695a9313a528934687b99ea519e9d34cb413a8d5bb2e6221c96d3cff12e5fb0c3f8cb7f94f15b115381646149ab57eb10a7498971fca73fe22a53ec8415f0b15e874c83fa4c5fb2c214cb5f86f13293579f4516831f5890b21c4997685abc23541439ea506168f091a0c7d563d5391ea8fb041f562851263e91e23deb256789919ef505b9fd5a4ca4c5b8bf1fe7f58b2c99892916cf3487faec7f1e6bf196b74ccc4528ff202af55893126bf0ff5fb2c65932af589f45b68224cab1566f2dc6796efd998ab0d2cf282b712d2b49d2edfeb19285dafc559e6af2dd331f9089d19e8515a5b9fe93042afc95a165dabd623fc8aa1680abd5615622d6285679f455815a48cfd4796c2d6e2172d16e9d67cc48084999e33e96835d9212753658c9d958932accf2023a906b785c7e2e95))))))
(br 122
(k 8 14 0x1e4952565d95445976c307721e0648566404bb17654dfa452572f4aa646189522cb3a386730e562ccc35da9448a022b61a2b4569d58e0da7ec3444d2f3ab1d862025530d9e1fa48a024d59eb34c8598ad63a572d18e31ca918e3dd9f5995c545dcd43a88b568c7116639d4ab6188b30d9f0d52c2c2956663891404ab264a5026e3ead52b1c55863c7c5dacd4a2ec8abed1f2cd3321a08bb1768b0de4591f485f6cf24263b0c509f61fa5d9f6cf4a8859f6cf59a64639473a91f3ed0b4187d9523ed1659c8576a59abfc5d95a549662b58e2428b5584688d48acc2648b29cfb4693b2111ac714e7dc3429cfb8688b3ee42116f763ab56e28e9d036cad4a51d3ab3256c70755392f4adf70d6784ecbcff2fccf05da354213a877daa43dd3356899a1e564fd762146d67c3495847a9d5a67b1d8711)
(br 126
(k 9 14 0x5da948a94a1767da1aa5456b2b112b97ab23ecbba79474057f3518653cc38094f30d7618e59898a2cb343cd480a553220659aed4a2cc59a4459a1abb16622c9b8083bacd774f07781a1ac35885da034505d5d90345d3c08b4aa5f4f30e6a990c37d94730d0612a694bcc35da948a896acd0da29612064d9767dd3e6a4d5151065da94a3a025d8b3a2a543ed0648a0285acac62ecf18e0bb4f30c29f1f2be2e61c0453cc33b95ebb67867accc74842bcc7808c761cd5325351730ccf2b4bb5292d31c4acdab31762854b211394294b0d18e47d1512b2d8b8a525642514c3244bb052cb62ead86d64868c345c8fc045d91f9cc368a30c30ee68fc354721a912ed01a7cd5630b0909668312650a2e59aed4a28467b1c92acd62156cf24ab1117a5a16831321f51f2cd6291126509961f4a18b8a52c4991614692358563174a899294a7ac566bb9abfc6194e30e6610ac34c616167254c59e08b439864ca2f0b21645a9c495960f631abcfab10ee24d034588f8db3c15ea15899e10a50ac4428bf25662cf459256584a9332145e1683a3844d0a226856194aa710a4a8856191752c2c8b818c9321d5f4792861a161a0af32e8f2589ac65648d1714e484ff4c533351474f59e33c50d1d632511b6788761847b0c9785fa3e8ecf92a74438bf142af4c8af21c938b88f55840e5e8dd3d250ee435273316686c5d9e9512f51cb3818bf4352645c97a9cbf50a9576f9)
(br 134
(br 82
(k 9 15 0x45c444a899a2e22cf0fe5186791f7330d161594292645b0d8f0b085a3cbf7c9592234d0fe4790b45678c70b142b3c8f10abf61cac61a2e7c9171874d16245c875991745ce61613388a2cfb1211624ed65662852d4455945c2c565422af4d5650a4cc6d1fd578b845c9e232b67a0c498fb22c53c9c589eec3888ab1865345f8bf598bb1c9385ab429d864bca71268710e7f2fdf224c8bd6461c4453d4597a22c167aec51a5e7b8970be8728abf5d867a1c43a9f0b06f49d3447cbb0a70b8b9f75919e3ee17110bf88be4678cf4cd7ec3549650bf23c97999473514690a2b5910b9aab28187328ccf23c174e68749d152a10e9327e97aec49a230b12bac96597b3c8189bc9622f70cf25e6797d273329a29eb24cd658899f2122249a8d1629c2fcea58c2ccf14e67d5c5897629eb15b94e4797e07e8b67a844792b5159f110accbdee0c3a8cad9f0322e53853cd49fd669f1f3681ed2e45ac445912214ea23d870b116f70c60de8523ce61623f45a9c18c734782fa851145b3c3d90b2172b398cf256bf25a4d8ef3)
(k 9 14 0x8a88fdc68a1de9ead1339793585b0c4184aa3c9e93a428c647a0c7595853d1e53d82955db3c9198611e954990b45499a2b3d48445bdc8591217d26955b8c34c42734f4c59e959abcc0ee93568b74acbb678bb4e5150ea95a14ac84feb28595812f4f9a8872ad17accfe725054f32d769518e3b94d2f92a0be49997598a8cb13facaac3b85d17d27170ee65d368aad858b71218ad645b824d4e5b93c5f4590332d8e12baccfc29d17a2c7ceead14f49509918429169315f23116b70b75f95f0916f4fa08524af85a3f172729f8c78ad3eb29579ac467935618a723c17cab0a78f97ef3a2ac4998b1928a73dc4594e7514e1646345ac68ab7162534ab928f70beb14bc8f2fe8ac356c4417ec307f4ce6acf9585390e47b0c92a6a99b3d7652c9aa4b3f16598ccde622e2fcaf21299a1d962148f5593349498a8a85126a2b059f2b097b2d0e8b95624c7b24a8ba665d3059ebb08f4c53f22f45859257b8a7adc5b9268f99857caca2a633367bcd2af9))
(k 9 16 0x18e5fac48ba4263917202c74c91f528fb1f68b45c65b1d62ff18e2ed1f90863afc2fcaf5da3f211215da5532528a717e9511f5397f0307fa2d96c758bcc5f951588f71e62fd627d3ee4229c23d86bb25e2fc8f7992f61bde061971f0f631bec29cbf7db0d520fe7dac47d98679bdc28afb5bc7d8f112021fea92424cc5d8625623cc15d933356789513267acc458cf59bfc7f88b20d012ee9f17588908eaff18667861aa66633cc390aec1b52161cae224449522247c4397f1199aa430e22565414a8a11fecb1fe67c4517217982adfe22de7212424ac5c8598679b1c908f363863c2c90bcd2a990ff0cb47e42f34a89347e2e1e6cb63ac436a922c4ab0bf589f47fbee42196479f6b754823deeb730c7dac58f11569212544b5f62fe3ea9152598b3166fb07f28d21a699e8b7f859d36162847fd2c42a5a50c2c43962519594abee2e8312f2fd86534ac86797e8523e9b4912a6391e30d7e3dd9f2d8584795263b0e232b1212a5862fcb30fe52cbf99c5c3ea4a389325b6222ce9b217f9351ef2b08b2b94b4ccce254ff1709d4cc859ebb222a487dc464242d2a42cff4458ead2229a8b128e9219efb19e3ec44534be7f84699d9ea19084995b590bb11e9346cd52a10f355344e847a349d9ac7c2fc8fa691730c5197e43ccd2bb6c45522b29ac2d4d095d34fa9304597cbfa6a844b9164788f4695b1163bcd4b15)))))
(k 9 15 0xff19e9514e4457e65aa47f9fc1e680bfcc38ba8c1fe79863d6616955081fe84c5e5a9513a444cf28e5aa90a11f5e6c75fa947c96632cb34484ae629310b528ff4dc7c3fe3eb30f34d8b17fb2d2a4b4cb16246a6c1a4b14e8b346bfcc380c144159e0cb43aecb70638fe2057e7317e9b0b75fa1d62f3848f928d8633cbb25e50bcc82a2e678cf95a16212cf5d90b1a43e66b0979afd4b0d05db3d4a0ab65c142954221cab65be626142f932c528b14a8a132df232d66bb7f8202c7949f2a161bf48491711a85b1dfe31c9b8283ec4c86c244a87da4c3ea2d7e45d492fd662cc7da16a4a5cab1567d63bfd620e223ec7436170508ba12934a98e31e0a86bcc4a97e116b142d8eff528fd20aa91628288288997d16230d16288a1a7ec0c28a51c450586a3c8588d1feaa9f6478ff509d65229cf752852a9cf788886a9c3ba8c85a5a4550d88a2d6211a7b94f1114e7ba168582b1d86ad1564c855b1d4a4ac81c8c26cc3958c38097627281139529329531e173567830e022cc955dcd5fe18eab166638bb86adc538993e81765f43ccd3a56841cbe1a63b0c4cc97becc3295064ac5fccd7663b3e2206d1969d55836c2d6e10e9d29cad61aa43f8459fd3a5690b5bacc8599e61885aac4ae027ba16c356b1c5042fc2d5a42cbb5b8295065dccc4acd285a9d9e20c52aeca718ead61c360af5))))))))
(br 125
(br 103
(br 106
(br 122
(k 8 13 0x9ca5c41adc5f8c7598bf122955bca45298e5997a18262cad032f65f0909cbf5660b39ca558e1fa9facc5287bce54248b1c508b30973dcc795a86d65baf6530b0598a15e8a163d2e8e2d6bd958a5274bd28e5ba55762ccbd31c5e9665398f3f858bb26a9faf4c77f82fcda7ea7c4396e4cc4abf53ebd97c642fe662325da565651d66244fd0975093f333dd7a284599295296eaca54f76393d2cc951662dc59b1d2a5fc7c5e97e5ba56f70955b97f2f81c742865e629761e4a1212915f93d4be5651c66c7d2b0a14394f3f598873dd8e1495f9369125e94a322ccf29d27e95897a7e3218f2b244f794a857b11)
(br 98
(k 8 13 0x1472fc874f85897e9f8b94c47d174a9475f85fc95ee672068b84192b179c891516572f22a21e3263bcc4ac9fa29224448ca232f45cf953883444a112f031177ba7d4a079a288dca51148a857a4dc5262a9692dac9b488a4a96a444450b43919495294450b9e821d3f1197d1552c32561ee58cde4a24d034de368f854a4d0397885a229aac492a361f29340e5e4be3f5d3e90331ca72cd1a3048917f0331c20c29489419b53e27ca50ee9163ac4b312e244896384d4dd0e21e5e4944d7baa65a25a9aa444048343897a1c9a9f53e4d89b20c8dcd522b112b23e8d9dc9ba4887236771e69b9baa57b0917e5887725c87548a52cc4b98eb14192517a63c451717a8bc6d222cc92a6ab18084650f35136bd31de6ff)
(br 80
(k 9 16 0x3cc4b98f1911b5ec047b8914057f170f327e2a1629f25451cfeb316226deec79294d4b44f9e6c78c92d2fc5fa7c4a8955b97f1717e458feb31194a90b45deec798a94588b14f9192dc3c8febf2c52a22ca3a6ea79fd663dc8ca558e083a795212b3d81841bdd8eb7135564b7a7935222771ac5f405eebd2022549ac04f240c7baf652bf488549662c57b371525ebdc1e532588b352c5c23deec74dc744a84068a9511b45e969ebe56e02167e3fa370143cf56610e4dd2c8d91f4768a99cf57a24a9aa0d2d4744fd06474feb32369f89799af56245d1b1178e91780d143ce93335f89527af912d4769e1767abd29222e2e45c92c6df2bf48896c64465e64d88ca0d6f4b26a9288cbce5a4d5398eac58eff25e4f50a10643af53a23b2f23b3d548672572f40c88a5e2fc790f32f8ba7c5fbe4978494b92b25e95a3b3d257193caf443853d1d2b4767a24b2b4765ea9a291d25f1727b1108d9dc595fc0c42ca3c6d175fbe4475ee0bb1146e7aa922e46c94c5d11a491d46e024744fc443bc6e7a45c9ec451d405eebd48847c651d137969115ea1c88a1626e2e8ebdd8ec314a0c74f3dd7e0fe591866716240c04918b848a3a80afe0626e8bce4404f62250a11740c04f24451f45ccf45026e73018b9398e9fd6614948c6d1712fa4c444d4ffa79ef1d23b0120220d012e933a7c657acd)
(k 9 14 0xa53e47c88ba6c4dc752ac123ac714d44a0231cfa1224d8e69531c8cc463ab108caa65e2a50ec31194e4b7112619711a58258d25118b917465117cb347c97a45d1f5391b4448d84ec6df20a5a4aec9f13e918bcc512102a51174e94a5f09f88a3ea70b10bb66a744fa96924c50953a2488a3a14b492062e2568ea96062649d7c89f2757a718c8b12645ba442453a589173dd4b0316206d3eac458a4612187171033ecd532274c34c43e92f36c25129f0a74c8ff4ebe64a2c49923a2462e9f02dd231d58c0c3f53210e9f2127fa5c45a6d622c481a7c45ca3c753e7148af60214f1917b1712d8c91798a943e6368592f09d9b5f3478c81fd76a512280ade2ecd11b7c94526292a462eff16e2666a097473de5619a52922b74bd1b8b8b11eea523e9ea5e9dade071d4aafc9b901639451fe2e1174a9625fc948b98e514c7a3c6418e7ec7d2a51c5d8ff175fcc54a254b12371731c589194957e4ecc70ce63c7c8fa8f034aa963a474bd4043698e529525e9254066e87043a6492a968ebf08926ea39f64a31c4dcdc27cfb4780ac6122c463a5429562514c74aa0c46d0e2fe2ebb03fced374fd62514c74c91f214bd4ac05fe11da28fe45dfa9503fc5d1b3f52a22e9580a0422f394e93614e7d8c89b80ac428a7ec7e162ec8fa0dfe236bb12b0129e9d8d2409253f54a678ba259ab3))))
(br 98
(br 121
(k 8 16 0x92c3466c44a29fa66c7c8fbfc7ca1a24b090f9999fb191fb0db38c346c515337cc54a692dacc3454a8a669731113b26725868af14a5c952999fb3b8a8b924a4ad728515e529527188d9e7e7fa1c529f2294775e86b21c775484e91196aa586061cac88cfd52285f2875fd1c2f54a2241ecf9849dd5214588aa5864245e9f31b12d5897a4f4cd7cc444bcb1849592c52f5c888be4a507f88ac59a152873352f514589fd870d4d90d1112eb0c444a54391158c253f3710d979112233721b2f10b27c8d9ac7e8a10b3527a2233d9b9254f65ef91652b29a94b4997c3612a711645511048d64b1254ef0b5794f49453e2a5661a88cac53c65721254b66eb184915465fec7)
(br 96
(k 7 12 0x4e52b1fa27d0b2fccd96c5c639fe22c31e569c99c3c9ee831ee5fa7e2f4d029a7c465fa838b89f20e5e8485393717669feb118e7f881a0d4b2914a40c53b1c5f9729eaa4ea13d66c0c1366952c34c7418cd18f0b0ff2f0a725c9b8489766ac65626e41ac4f7102bf1474de5b091ee5fbd53f1117e9e888ac66e1cc9b979fe4bd7226c4450620d2eb103ac4484a4e5e8da9d9af9)
(br 126
(k 8 13 0x90a3f59102bd11f19e72a51398fa5e90b249c9394bcce11f29ce42553e53e7267ac93925a1dc4f92a539cd656212252c6490a5eb91554055e1a4b14bd724b52f61d657a19c22441d3c9b14e5eaf2425889326e5eb964c5c2ccc73391712f8bce5011665eb255e1634f14e52963030b1a38a7a4602bd6188594b391662bca70cea5819475ea445ea06c97aca4438812f65e4cc81a1a26d7b2f5c8890aaa0d032f25ea525eb926e5297227e5e871724dc4bae4f6b19d84f87b48cfd471064885fa453e17a91a2cbd864cc2f4f73747c27c7b8f87b9bc844f8aca5ca73261a244c95ecbdea09ba5f0d45d633920645c33a2eb39ca459b11)
(k 9 15 0x32426d9286be4949f24344897b2914e9a92b86be6b2c304bac522435f2cd1668197a2730d4dd477cc24548598b1aacd4aaca5224b496ca6024f592ff0b18b8c727c5fc5e8e4b52519aa79f84fbdc13e7f2467ab13366e1378495e61ac4bf08ba6eb13f8d2cd9593f1624fc5c3f98f2b19226ca93a8b925a92a56c31ee5fbd4418eacd9fdfca61ef3b4cd1747c5f99b2b3387729d1714f474dc91122cd1355e99a4dc21d3e61d1e7b091624f458d552264bfe360bd48cf50d21acd1024890d5c99b3b25a1b5331525ea444db267b0921a6697a1ee53a7e1615e53be4bd136752448697a9f9b891152578715e94e9f438bd64d14424893266a28aacce61af5978a4a7c244e2419733f0b93d5399783d53f354863e1728328a7aa7c4f97a66a467e97054923211feb19fa3ec70cd3d67e3265ef71095881dd5ef9172bd2cc4bb1d061eea91624e59a7bacc484f72c65ac71eebd488c74842f64243d14968f99e9354f57b092424257af54f8b90eeaf2cc4f936b106b3b848cf49fd150d4daa593371522fe5a3e47ca06b12cc40d22a99e8a91cca4a1c40e7a915e85faa448acdfe122b12a58612f4f93a4a53f50af5ea2f45e952639668712eb15c81dc8358be4b366d1cf711))))
(br 102
(br 89
(k 8 11 0x3491f64c744d451e6af92071d4884d5fe7ca3a40cf945cce9142c6c29cf74885914ac9298a1294ce2463614eb92449d21a8ca951e27e8d8929ea914ed1c3289fa850d42891122c992cdcf7110f942962494f54691907f42ae43fc953a08b9fd93252168b8698e9f3394a88910b44a0c254f31d5291b2430b0852c69a92c5c8ba36f9172329312073d8d88ca56724ecafa770392c748ca4a7ac4522b70b78f88da1c52962a71631f12246d9337888b717280cde3a26abb0955cc744494a494854db24464c2589129124a26d0a4ac062efd)
(br 83
(k 8 10 0x12125f0d1214a83bc6cb70c922ecb2f868fd1fa8dd1cb293d868c92fc4ccf4e72f81c741eb2f5b892cfc5169292a7b2f818b70b15b9dcaca723048f64cfc4e51d28ac945cbe1b1112f399354484291d609331b21ab73b86490a33bf44e4ce3688ecbdfac12dd16272fd0af4ccd41d499609635bc743b91260b252b1709381881c7481cbd824dd1723281cbd6e0a3c0d3242cd442860a4e670d8d9450859a96523275a2ae43a92b42c3622f9)
(br 92
(k 9 15 0x16e47a6453d0a11d4ae5a8511e8d9e7354e88ba149922e45e229b36be4495ee1cc9dbde223cd114dc7a9fa47535798f588a5c9b8c9264b197ade42274851d45bac44e936c916e2c52e274b110a879f88523dee0ea9b9bc461a26eb713524d324750d5bcbc86bcc2166a4deca51d37399454fc1d5373786c45f226a0e6a79373513755978bf26e4a9924a26d11a2b0458bf44bd393aa8a112992c64ab78ba2c79843c2c4da5e85c5d321199cadcc115e4da348d9e67e91714c90a756e692563dcb781892aecfd5562e998e88523c4962e81a1a7aadc2662e9b6488c8b78ea6486a3ac10af4c893609332450b1b1454ce1af37ca544851945eaa4d65611933a4e3a26cf564842899a429d32c7517122a390d648850ea532643d9064babe3b2f5b818d22a3bfd1743424c8f3a92a04b4bccd0b1d0bf26d0a26f1d47cd6360b14289323c8ba6ceb3523a648eb4512b8589d1ccc92a32b97bd62244484a2217e9785cd48f84da5d2b9b9375bc749085d9796e0ea42a6e6f0d79898afd193d4474d6498f54686b4c9014aabc475014b9112031d9b864d45018ba6c4d442a0d2e4dac5fabd)
(k 8 12 0x2f48e8f58884abccc17c8f5495323cd110958cc744be3a79be43d4e2123174864a09a2424b49c752a995b8710f386a04474e2bd0f334a5e858758ea554abf2068b88eafc8baed2a2071d23a47467116bb8ba664a0994ac744cc5e3645c4962ea51324944ca562e14a6d818a586c75821622bcbf17e994ac848e84deb285589371628752c35e62eca4a4b170bf25ebb7bc0c588f74de3a2c50621c929dc5656337798b12952f25ef745d770d8892b2ec30c9b9a94b1d26a4263a2ed1d4cc6c4b92d7f9458b88da54a58eb044f48f9a94a4cc9acbd1f4dc5452e33cad0d3ddeb112428e8978694a1dcb399cb4a1241a929b92a979abcd7aa1))))
(br 94
(br 92
(br 126
(k 8 12 0x2449d30c9da8e48ac42fe429b8c725c8f17e20e42b78fc2c8d85326cbf9098e2fd1946e8e05fc2e8a23c9b9da5cb78f91b10129937219bbcca98952c58e254bf5b88f09d4794f5ba54b116e9aafe8e274406b2950b0cd4a64dac4405362658e1ec534b85312f4f3d56f219bc74276225b83d4e7114884ebd68e53c9b3d5922631b17f2143452c65e619c13a7acd4a5a795317e7ac0ce6970f5466caa7ade3b2f12f4192f2c2532ab1916297a6e763268a5851925e9b23633919979ce3a1ac831013248329a5e5f0b129a366f03f4189a973ac94b1d2769ac04a69706f1ad1622b214bd06b712e4c8459ad4a4bd354a99e9f17)
(k 9 15 0x1372324ce42ff12280c2c9d9213dca9a1abf99a6f1d1ee9ba623de5a3dd01456431712122e8ca46aa2452b32495993179a9357a8c905fa5e068bd5495a068f13b1ccc333a963a17e913d50d51cc92061163d8de9e2335343498c0c2992641c5e761324a90a6b1e55f1d5bcbc1223a90b4fa3a1a3245645f99c97a7cae2a2022148fa3cb5357f92b4b53526a914862e11c671213587b5fa5c2ccbf3385fccc914ba144acce4cc914ba3c11c358f74f3289353d7eb78ec6c4668e9589d1063d90ab10c7298f631d1e4846d31c5f936912385fd1ce675aa84866f55103979219b91c9da3e25e5e2c5219b9cc8cbde3a18eaa9d48509b3ad161a2644752b26e5e5fa141cd322fd1e3da7426e5e5f8c726cbf3d84dcbcbf479d4266834b9221233f5553218f1d18e5fd1cf6b19a8909ef371219b9922c43dc86aa9b2aabf4ae2a266f72fc48656c3137909375b8bf26ef747c748f9599ba664dd1f909ec48aa22849b2bc913a91d23b33484a39ee914ecbdeb112424fe3e9784687385c7c84cbece234c309d8ccbc3d89761afe8e444b2a0240537219b91926e8cc858e2fd1f4bc4ce42b7296908f92ca80c851695cdc222b14866ec78e8bf0b39064dccd6247c99a57470631ee661b473a2cfd7e2771f0bf4ccfe42972429d87925447926bf99adc9f82f9194bccc4bcad62464a7cad2ac78a85fccc26cbb2128b2f2dca2a433706b2228323e5612f2b9bb1e1af3))
(br 80
(k 9 13 0x474f511e7ab1c475eb3d137849010693ac748c8bf80a7b157f8ff42d174345fc754a4ddeab71196191f4661221c9b24248632c39a8b74ae1a244485332b7a8f526c7a9379ab0c2b94f3392e30c9b23deea50c326c99bd526464f526d4ac124220d4a22f4f48ade3b2f0bb5292221aa51f28bc55356184ddf3154d6122128f2444852e47aec90a2b017f89eaa6a7bfc1c5864889724603471331709626d2612e999a94b3714a48ade3b1b14a3fe6a20c95cdca3a8aff0bba2922c39e84ae2a4bd154f68ac325e8a847cdc36a0e7b0923e979474de7b1d4f89ba930928e97a6ec312f8ca6f1d7b84dd2fa2b0ca586863c7d2f26697bdc21a8f99863a7e3e51e5e19cc7959c42568731e7e52d3d10f2ba389f8f8972dc16c9143d1e5e83063b0d2f95a1a2b31d245ee23c95c248a8c290a653f377ac44ac9fe848ff2de3a3fd2a5244b96f192431d25e4866e5bc354a30c244ce2367761d1c4bc95b4880aa49990cdc978792fc95998bf2128c9752240567101549333790a5e6a294c309fa574d808bf162832566647c619ff3f90a5c9088f20d4ab78a91d1ff2108b25e2ab121a8ca3a475197fa558ef3)
(k 8 15 0x4de3afd24227d0e7f8c78f84cc866e4ddef1104f8884f2b90e4b91d7bcbc4890d5287ba45ea0ff809b480a452110e5b8ff16f1d48a56364747fa3b350cb4513aa523a3dd4b0d23e9f86721e8e7bbd6224ed1d23a58c5d0d1630117680a160ceaf8b8b78ea542de3ef57eacc46c4cc8e9fe919aa8a52c442952e2fbccfa3f4b73cc2dde74986827cf24c83dd6c97897a7cf74948c44a394a4c885d2522fd13b47d2f48addea4542448ebf4ea8a8f33f4a5a8a7ea662dd231d52c6427c4bd1f4fa462221c99a5f477e89d22297a456ef53886723ab70918e839a45ff1b09752858d25194744cc85fe4653547522f31e64894742dea14b4f2dd170f5a78a52c4e7478ebf52a244123478e94745c5491d48addff1b1362c44cc852e51d1d4d55209a9f93f3548bcc0b7a3a463a61bf602bf)))
(br 92
(br 122
(k 7 12 0x12107ed64952cca6b1d4a3f66a4bcfd64c2c5f9037b9030f752819c759ca952ac7608f74349ca77034856e030c7d374ab1c2fc4b96e958fc0d217e845a6622e430d122909fa265212452a1925bd8453a8e2dca7a5d645b9fb5136c0e5f1d23a4ddfa25ebf4e8a529c3da1c1ee4337266f711d2baaa9d53a5555952cbe1a28e87484f75991d2b2873dc648959b41a4db5d43447c74ea4ad331ef4733a958f11)
(br 126
(k 8 14 0x14a2254f2fd3258cd49d88997c442952e8c8b725c97a9cca14f4ccd57f1d1364b4934453a23b2d24c9bc454a11a5288558cec5290a96c2c58843bcd4a64cbc4294b118691d025e9e6513abf8ecbe0623abf13226d92850caa79368d0c92245bc54f2a50a55b8a7a0cc942ac62e8b08d2690a16e8ba64495158ba3488a168ea96424391d16e9d23aa5029c5e9e8558acc4450e12f4f2256209b8bb248aa42f31371d4684de4258c742991f3391ec911d4466ef352b1c42e2a21a90bcc554ba0afa7a0d6f17589172bc9b294217018ba6447c0af29a0d0b17a7ac66a0b79bc8416f019ba764649b8fb1caaa322c45b93669232939d9554653707f4c8535bd3d5e19c0c258a0e9e8c97eb78fc5c5894a51c972dc4c94b4f3285bc5c4796f1f8c8b75fc0e3a95)
(k 9 14 0x792c4f7111359e60cb2d4456f2108dcb56e9587f0ff2f46c49a3ec12768fade2e9508f3392e24c8f25e88a5cf79592f2dd1b8b8b744642a90b74a8b75889ba76a7ade42445eeb30a725d7e272b78f92f2d2a2c95ee16e6522219e372b4668f031824dd47888c1444ce24a88bdd1e3dd2112196a769cd3c45c656e12b9bc453b79b1c23ab323ac72762fe5b175b8c7484a6c5e4a15259c744288ea54ff178d8b116f210b7589ee90acc959764ae3aa92565852b8eb1e2212e90a543e91a8eaa42c487999199d94f95b1de62fcf724a3e4ff476364d52b4ed1f798534ae226d0c94a9662548d96eb12568eafdf27f05fc751154892a548d9e65bac5f33307b889113256e2fc45ced1f12f3f79c853b1526a0b79dbcd92276f32dc79afc9acbdf225ea797eb725e5f9ef251e73517e3f8f799a163a1d47bccd211ee26e6f1d888f73e4429378ea2f1b026e6e937cb045565e9d93b2734f649f24ec9c94c97c642433b97afe3ab712115f454cece325351495649236be67e2c49aab2f91622366b2f4b96e162852844da4e6e284ac9929acfd8ef34a89797f1d13b7b87bc74833265e8f0f72062fc45a6ecb2f8eb044e49dc5d0625f6525f0313397a428c97f3b8eadc1d50a4789596eb14866e8b93b1654dd148e976a9256475366d9793b137457b8959d4c963c445bd4e1174928425ced2e2252b28a99a428b9b897a42446565fa5c88a2a4461616245a6c8912abfb2a1e7e23c29a1c95911485133763bcd4b0d)))
(k 8 14 0x1ff330f74463a6192b0d0c78e986fd0b1928fd0db1d8c91d1e48eac61a3f44ad198fa071d4a89f31c9487f7998e951ee1e4f78b86d8184f8d618c6b47936f76391731c63a4b2b12e7ba068b98f194ac741e64da3365979ef0d50846e2e9512a3eaa488a2e9f036a853e4948ba0671549473dc3fc5d034ac74292714f88ec0d2afd22e8897614f2f7993328a958ec357ea50536564e58f0b528f725e950f714f2f3692f25ebf23ea3a55fb0312f4e54b0d047936a57b80a6799ca952ac78e84dc52ccdee29441a9c5294e9f97c343dd4ac788bd424a4aa963a475090b11372f60a94af8692f2031d7e88688ea54b192a9428b0142d1746815f3721537018e93b4750d52bf56644457cbc9543457b1c6390b474956096e06d8ec0c5b836a55830d97a9c8f91f4a87fa3a95928264fa52d1c51e56873de2214f1f7eacdeac9))))))
(br 127
(br 94
(br 93
(k 8 13 0xc511336982a12cc6a982950cecb25e8999a182a12b466acc9e4f456cbc3d6228cb35139f897a7a3e52a9f33a3c26de62c5131e7211154fd314d5e6954fc5c29eb323e363d4c588897a2a4bdf2c5236b36a8274b1a3c54a3962f92cd96872668987aa84509eac127a1e64289ab444e7e8f8891719b1f4cdaa1a2568ad255aa47a44629423552a5693647ccc8c8ad28533218d85253f50ac468b3418d22426669514999a7f217989fb0ca4a32f315b9a94a99149a2b04c511e4d5322aaa2c7582d10f2536a63567e90ab65e9708ca7a713d4958a899244957c84192b310ea8c8ca5294f123194acb44b489a433324331a791348633150f94acf4f5509132368fcf42662a7a92b310a127c8da563a8accc194609d41c5f260a563b2f6881e68a971aa1e52e911134bd164cc8ea432f41a955ab7)
(br 98
(k 9 14 0xa3a7f2d4dc4e9364b93e53099be50e5f99c438a3a7c99a1df2244b917248d552f2f13e24c49a1c972269f3689f13e979989f1012e69a972cd231b28e649353253e21212a912c6329f4b9f221c9f17e439354fa94a3acc53d228089aacc489734da3a5cf98d821d0621d925d1473e81dd2e47d4759d25221074b23f6317e3bd1d5221c831dd929f88a8c6392e26690a7cc71429729856d2e64c84ce4548a99321518932bc9ea5a99a429f1528495329b218c86324e52978d84dd5e4fa9490aa69fa5e5ead08daa458c653e147012fc405362b49ac0546c72321f61254a7e2a27c438f2a35984451b9e91197aa4a2879246929ac2449c40cb44fcd57e2a69fdaca39e8a4a8e5f194b844d19a2a12a325e83097d1497cf5529f7cb5451864a8ea37c8a3a8c49e169159893a6a691527d216a3a1c21c9ea159221d2748acc97a42f94f9012b41f56220d529f252f963b2c8d89f8892f30c99a3e9f13e28d8e31d7f2d5289345c8babca6a6a8ba7c53d46107334fb1e2af3)
(br 88
(k 8 13 0x32c2aab98895a7991b28e9fc45661194cd5420c3aae6ab11042a56ab1b147439554f98ecb7c865c0495212ad60cb42a6b94284b65f5327aa7aab215691146d665545c92a991555ca149b98ecb7c831d970118ead255831d050972994b8508ada44835ca5c51ace2217297087488954face36404466aa3ca7d9735079a37012329aa5a4663aa126e96a7aad4b9822b5011278eda4569014393ea359b54292266aa5328d722fc4f97e7d2d631c9751a85aa2fc5cc741d52e28d3343c043e9424aa7e3624c4a9273ea7c4f5614650642c3ed1d3e28f2780a1c40516419474050e135b09f53ec7658bf26c7d18e9513e5258e4f5494ba844995e20c8b639214bae5e621249e32466429f1214d81b6ab115ca5c1729790b1d5b15)
(br 73
(k 9 17 0x3448d93f2e5e6af09f9e9192b5468f15a518cb93a2ebf121688f35cadc5ca3a47442d356e2329f47501658a9465aa4648eae5e62e44d64e464b9a6b2c8cb548e9ea5cc44143278c8bf5cbce2a5f0a3d96322b49917e8ba163a23c99202bf1322654280b2e6a4751932c4f8ce43929264ad4756f2f11d5bc6dea32cad15b2f1024cafdaa15a9f1119e850d1c879799a8f9f89b2b43eb2c5189f9ea3c871ea6895ab715a21d968d9177996ebf8a9b45092a344958a9aa42d194451b12d85b2c344bf8d86d65c54d5a384fcbd21445291a25cc56aa265112631b22ab7068c566ecb8ebe420d324d50947c2e54719a3833a663a4251947468a7f295688e9c421d7ef528433ae4909465fab6222fd1d147389429122ead11f454e251d154aa7e360cf1f26e8bc7428b195263e2862a9f79a9428c8abce32244b7354997a8429aa9128ea9835a46b69980901202a311da2a2a7aadc46d7e25f1146d1528a48a931f4668e56c8cd4e3a80b545263e3551526f354fc4cc86b64bc9acf5218cbcd4219b0120220e5e9911d97885a6adc2490a2b71d4cbcda23d5211463ce43190919a9ea246aa2431f7997b54caacce3b2f5c9531534fcd72f28c246025cafc46eb68c8f5454889e745548aacbc85a523ce2b454c91d3d5155cc855a971013b91d4042553e798cd8088bd2d2f8ec65424d84aa7d1d7a89f254515338ecbc16f338eb35a223c974a49528d5ac1)
(br 78
(k 9 15 0x4bc46e3abf1278e893c65ab0104fafcd54be4f0b10e4ec4fc9d11087a3c6cf35fc546a93e43888cdc8a9ab3113e80cb62632cd546c8fbcd7e3544c5e73517268c7423cea5744bd463af5978b732c80b54798878dcf4659aa7993528f3d8dafc8ecbed26d1016a9ea20d0127e5a13f0b46c8093f27172a514788a4e51e36b39a88dc751f1318ea6b018b846e631d0bf1dc8727e5b0b4f5f22cc5ca3c52972bf1ea57cdc526327a95e5f8953d53f270952e5162f8a7ae4d6b71aa80a1c21d4221d724d97f178aa8c23eb3236f94a88fafc79b454a1471b202f324e59b2c17ea568972994466a475274fc94c6c8d8b923e7f117a88f85f9a6024ccc424ea19ebe5aa910f38a89aa2af332e02284d13d48899679c548d89779c04d62aa99444cb045ae696b7858970c64bc6cf31155c85fa449f7ac463f2113d7c9723cd3646d113550e15d2721d7e3545cc44aa9531a221572638ecbc214d6318633ac6c265a22648517572f34b8a6c048ea2a10f533e5aaa108b23c978e94d8a822ea71d1e7155fae56e16e993cd1b25488bd41de3679b453f33)
(k 9 14 0x51a3cd122651ab47a90931d422528ca428ea95a223aa55c8849218ca94b956adc4f9724b8b91728727df20d194a94c95b896a3cd16088ca533f4855b2f12e5284f91e43a9451a5dea21c7316e47a7d4228c8f0a3a3a1cb75c8a313f3ca5c5cb1c20c8b52adc84a329f56c44a49f230497087a292263be5421b49756b5431d0e21ca3b1d4615a6d31c56a8cc113d5551996be53ecb0cd7995a6a8c713e4790ea30bf36a4226d8e15a50c2469196b95195c6388f1365c9b45f51c7c5c9aa28c5cafde68dcce2a46466c244d94d51850d352131c6c669219a9334de3a1a49dc669af3232d54b8953344b91e568c765a8d82136f33548da7e14663d969a11e5fbce6a265aa6d17e5b89b6395e23c5cadc26d023e92ac751831daa3cc8cb1e9aa118ea91aa79a9aa32f89ec9d3f11647afc354c351b1c8736c54468ea2a7334286310e90d4e362436529a9bc75e62b499232a16aa5c93a7e28d2e3456e116a126c9563b04d701))))))
(br 106
(br 99
(k 8 15 0x1131ea167132fe4b5d4b49ca22928adc952d4c626ad024af9a3a3b135095a043a0cf350996a30b3a3993130a1146a54f8a579afc14a4d32d7e89ab5131511d50889cec995682869a43a44c916e3d8a32fc5fb2c8cc4e9a4cab5123d42265fd265a8ea8444ec244e72ad3ac2c2551f599965351d50898a0492a724e6bb1f1398fa2693b2d5b010a92963e4ed13928c12cca53e91714a5089f3cd1315494225465093e52c669a3ccb3468a308754a0c5295291113106a354919424895fa7c454c1518a1266a55fbce5a23e47d25aea8c488aec9512bf1528cc4d5ac526a2ccbf32e4a23f0146432d3e808a4ccde7151426591f1159db2ebb253e9111398facc2666aa109959b2e3a51d3342c19652c95125085290e9f3cd8b1514742ed679cfe5a11f9cc74a993922b3baea7f2522a294919fcb55ab1)
(br 124
(k 8 12 0x659665f8275124ed26bf32c3e91a998bf498c12dcfea14f828d3d59a25931512e6196e21d9628b193256625a9517996a8422e22276629694993a457f0b236089a3a1d178888ccbd1b45c4891311097979478da4d7e13e225194ca1c54add96bb0bf5193d5492f0a359a1d0614646cfeb36488da5e8712f46d0e9332d7624b371194467a750932857e284cb89d344652a8984bd146d2757e1f5473b05b28e8e3f976286668722a1dca192c5d3ec5)
(k 9 16 0xf21ec975085f32d0114b1f44919424aa8c652a258a4647905ba391199a3e892653abf12a438a396d7e132bf7a88da1d96bb0ee4fca52d97e659094653f085629421e4bb65c550e1dc5b2848ab2d32b10a1619764ec51bcc3cc9f2ee2a8713b21d3e48a5d8a2744db04c32c4455e64cc9b24d0e2e33d4bd2ec51113d52d62aee7ea9087668858cd8fadc87419374ec43d1c3ec041b4a39dc7d3e46c9ec550b0da4f4cd51c7d922fc23e9f8988fa7d7e6d034add278089dc7d3ea34e8a392a49d7e2947d51a7c2fca34fa5c28e4e0f254912a3a3a168762849ed224a6d16e4ba8e2b3b0cd25a6da3a168758828f259da6f151155b9474fa031328e28cee4b8afa776f5bc7c47cc94056e21e8f1b3f88da3e9728e51e36875d8991fcb114742d0e8311528b199da6e25e3e1324f50ea393c044e843a258a27a58cdd271962c4c551cecae14628d4a894ec51a663e225091114550ecb46cfe9f1968fa36bb9a89720262a1c1429dc4c50b3602629625711e51493a330143c2c4b8335137a9b50ebb2223262a125a3a3e268d9fe7eb314226b695f83499aa325a28e4a7f598bf06d5fd448c95a5fc45762929f4fc09f51cee9b1944408352c669b2d2324d5258885fd142ed7e6996d458a2b41acbb43b1462a922dc9f15a509fe4ab10c9448b75095a32443aa442a7d8aa30899885da2450a664a28e9f3ccbba4afe2a1629f19a224cd3f87f3bacc0d29d98a6abf033546b32b451afcae1468999ab324aad3fcec438ad4f8971629f276bf2b85ba2497358b130466acc514b258adcfea1808c513b519e6b1166cd226588c5338b179852b15469f132448a54f92d58de6bf0b323aa1609132fe62224a12fcad8aade3f17)))
(br 98
(br 100
(k 8 12 0xa3599a228df224aad90c9c484f628ccb7c9a228c496424967a7b59cdc799462cc8992c5c4862228c9bb2c65ab64a4bc7c93d90c44a38b30fef965947575460892ccfa52c855b259d893911455f2a325e92a6f134869a056cdd4690c440a51a5128d1123bd354648447d4aa356c962e9f22e7c96645c9e87f51e4ab308d9fd3310a3bd1e4af9518d10af8ac5de64544f6368a93d90acc4dc4f9474792be59645c1b5213e8a3a8e2eb326e147171f64a1667d9ebe44d9ea4fcf99eaa62287)
(br 88
(k 8 14 0x9731c5498e751664b58e911f2968969b47d43a7c4b8669669731d0627ea931c9f95551e5ab34883ea1d174f89f122809f24fa1c4893eb38da148a9114b87711788a0df2404a3c9448887a3c4566119a3cb499a763e68f25639353e44392d8bc6c1f52d438a3cb62f111f245c3ebe68e454a50faf9aec953ea30c79691731e024ed170ea2962f2d4fb047c851d4651e0248acc51d06f94385566a4dd279084de4a909f5f33b27a969214d62a2163fa8e7d7ca1d3e24e88cd493a8e09127d135d9dc944ed0127e2a60cb58ecb1121219292188ced295988cc45298b84665b1127e2456609194ceeba0fe8ccee432563ab48a9119685287f60cb427c7f21e8221e53158b9330b643ca4a39159da66224ad9fc942669f6085b28ea7a1e2a45d119fcb58ef3)
(k 9 14 0xc12250921245c5dc542ee9b1940cd45d8ad3054631d175fc44a69131528728eb88a1a68da28ea93e8874e9ee2224a8d9a4494d2bf2bc9e9113eaa5462748d10a4a93a1dc9b46c95820a99ecdc8d0a3c951a28e9a6913b4dd120af3751d66549f43691a1fc97c2c3fd1cfa5da1d96f922e6889f28c4f8af40bce6a3cc5189f9d55a2fde6a91e656b46523ccad1158b9175f8914baa4a69e614747147158ba7e2226ea3a7c518a3a8d3e5dc6c4f89f3189ba8e2f117cb0c318875489159891639132fc4de1699a8e874f866be51724ac70a98b966831522bc875992563a444666a7c8a3cd4f926b178d82feba57926f99289d26e90a2f2d889474cd1922e24e4242c928bf88d1e6a51d8e89a6a7d4631c2a45fb1e5a971294b8971fe2ebb2328a8932748d9282fe22c745e5a25abf12640c669a9f608af23226e8b8ce3f9468990a7c44527909298bacc94b448c844c4e2247c36aba8fc4c54cf644afc56d1f13ea144c864ac75688710f3f08fc9d379aa7c4666ad111a61851d251f4fc5c4384ce226b5193b223335fb1de6a5)))
(br 102
(k 8 14 0xb91623cd720eaa514ab156a5cbf1965c8c9568c92c42ed0b4cd35124044ca22ad2e4f54b94ab70f30f54963e85a651d5b99217e5bc7c4e55b0b52a5479972568ad09752afc25d425fd457609cc752ac18f91d2c4c980c5c88a3a256164760246445d5a20d6e892225b95b0b2ed4a28cb716e8bc950b0a4a15464ac04bb6489ac5c10190c967647e2eb712d4d5468d83f919a3a8e4a28f254d596065a3c953d176a3c66228758acc3063a04d5024ca5d76a12b44cabd861ea4b885c869a9911f4b9262b4c115e8fa5cea4a91f305331d5b90b11b3ce6a26459ce4f38ec7d4ad10b332c445225999719192b916ed1859190b751e32cb0eaaa9558e8994451b10ecb9aae56221c8da5e5c9a2990b996b042555eb708d89ea665e955bb2d76f9)
(br 122
(k 8 11 0x15b114762b2115a8e9118fa16c712e63b0c5d824e23154583a8b790c74bb5487f2ed6623e2dc22e3b11859d4535118aa16ad63a94598c30a4a22524aec4c959c9d616a563b048ea1622697c758217f2922690aee3642c9d2523693b1d17e938bf4bc6c27e2a1fc4fccd39272c78eb054a48449e9b1511b53522236722368d5dca424cbb4885947c529334b3f91363915236bb90c756ed105747c9e94688c2c5b90e7f22646d0ebb59893c6c598af2a62a27c875db2c8d9318f84acc6168e8958aadda2444899461468d2b64a28e231514644d5a226ad88c2d8ec9)
(br 86
(k 9 15 0x1d4609930127247d1132ebab105ba566260893528c3294af32c3a96f1f978b714aaf32e2647ca292b3d133a6cbea6d116e16e9518e2e56f4d3d81d55e40572b712ab14b8c959850ac4934a493c2d4b2112d94a0218e29546c13ce3f1716213ac954888a82a6adc99a020fa9f4c4a515e588feb38fb26421669fac52927e0fec91829fac6770112164852a8c44d152159851a7d831f8b95b294898af90b244c91f64c049093356d4a0fb3b5991f5044b62f474cc0f6bf1dccbaeced821dca1267119fac58f250af648c315ec95489b9fc5c992950b95b8a0a76b746cf3173113fac436afc6194a2c5720de4093eaf64a8e2e1e6a6a4caf1322829da2d62cb0972765566eb745c442de220f345add962a48b8feb30f6535123f84ec7c7f92a7d5ec99084aa9489b0c468bf22321255322431152ae4466769491185a42b112a588858f8f31274ec35cfe4289c955e27690d541fd3f14b3390c9622c9639131269d8c724e9dc855eb715e0b764d063f1b1320feaf64b2da315)
(k 8 13 0x136f94cc224bf27e2e4749f7ca8c2cd178d89b2fe2221cb3658b114751a3cbf2a58645c90c056e23e51c5c25cb745c85e6b90af13eb7448b74a94d0af92a22f90f92bd4610a57a9e6b1fd6f175cb242bcb96584295ec315ec98db4427df263896a769f1764fc5c4f9e6c75f9110fe5893645d13256483692a21d52bf12551b1c2dc89928871165326c8988a0c3e6362fe2260aec45e3606d8ba1cc788b24588979092a10e852425fc45522c58ef35c8bf1335fa7c1fd3eb7053666bf4f9931b68893a4c51e324aa3f1712ac70958b89317ebb7ca842c64ac912e5f8972dca91e64456e8b9085f91145a64444bf8a897a5d76637c9664b496c543f93951c7e2e0eb0b47c5ba4a22e224cde6b163ae46084869ab7859152730b57827d2ac118245de6bf4991309f3a96e54d332f17ef38fb463aa5)))))))
(br 139
(br 106
(br 95
(k 9 14 0x7c889a4cb61616f490894f96f257b8ad2f6025ac27692968a35e9bc29e9ab79489489f2de02978ea44928609669980840b04978c889176810f740a744763e24a4aaecf796a6427c40bce2a8f9ee27602a102bc051f4eaf6629b099277473698242df21ee9fb587f17656c2d1f9787b8de3dd3e7d0de9151893a630108b449f2915bc4c15af75b86291347222a71322dd1227692f74f8a48971e68996c2c98bdc9889da4a070120227451a86931540896a6292a7451b145162a8589128e8ea17c8a3a84205470b22a7c92ec51474bc0440546f75eb0c3ce5a8883e52a8107f9693581a243fa0699a88f32dd191824ba64518b1a05e64c56e898f89a92d2f6d613295448772f5f3312d697895224ad5b8ad51c6616495495ac2264a98addee224b59465bc6602cd07d4e94e2642852b293f8c729e7f26266d2418e87a38369494092a8785834d244aca4a7be4ff2d07f0ff454fd2b1f79822cb51d18a6d204b4844c7d0ba49f204b50a9ca314e4b50e4c51d3f96e52954880e3293de066d2322251f98a04438feb30fe25c7f3193f40d0e955d8a31133facc819b4448a74ca32812d247e3213f92c7c3fc0e5295568892222c48996c64f91f218a44d1cbb29e93153dc3787ea26925153f8cc7d3ea5)
(br 83
(k 8 13 0x528a6cbd8731272a39fa25f39a6c4c3de5e3dcb14fc7446458ce54a9ab3426e5e7b89d18b4d12a58a964e28c2328185a532f13e9fa5ef76191940497ca44dede97a7e93d3452e527bc94fd8989aa244e4fe9fd1cf70fe1dcdf0166d244fc9fc95ee314892b65e28b2927ef78987f1f3513dd9b11153304c94d94624a6098e17d925ba95ee0ad7b8c914b39ca5394652aa50a59798e12aa560860cbd929b8e860a6c80ab42347dae9fa56a24a3ce4529834b4fe26304568c6c919218d124e48946582b70b728e7228a7ea94a3226b744acd9b1f)
(k 9 13 0x245014baf451b04123494052ec30a38993628c4b55297272649fd4a2a44b69e97a5c7f61b14518816188f97a6f4bab42c489c2c5282950e61d3d42f72f913206a525a81acc122a325d7aad378f331429542b10c95296214aa799e26b309dac4f752986224a5252b389ab4fe06352acc9b056a94c6a38fb1c4488cac4898584a9128313a44b363e089a9e8344a9453d2a47cc944847e269da2602cd3f915404a542c29662f70c31194a97e161312fc75ef2f1122249752c7ca3a02224f9488859ee2254f969fb394754a7f5083dd1f988f72c52e910989fd1212a7f5991f4bb342ecb14191f23f03378859ee2ce3e58ce45898e40a064c498ce63e44e228914f4aca4fea556adc44cfa495195291323b515d888c962a2c44a9624648951a9458852cb4b728cfd44c4e3e17a464fb1307f5896b89a6e0224a969fb1324a3fc542de27010b389a3a51d1f52ac42f98625d7a6088a8c244b0d6e16e8952bdd421690c7508b74d9da943f9460a59dc95631517a1fd3661c04449662c53612a324c7899468914663ac54b1f112455314d844c953161864a0d4af7568a4ac4a312a1fa5358947471629791551c7c4e4a992bdc809ee51cf752c9c5d87f97911324a55194511252c95eec323292a021494494b2d13629a5f44c95ee0fab3304928a3a495557672a58fc4d8a9f)))
(br 94
(br 95
(k 8 14 0x2746b11da58949d4569ad0b0b28a94a0228ab98aa4ca299a1ad4a15a8ec5572f725228a9093b318f84997c970715292e992dd2b1269a96e0bea352a7c4b86b52ab6172f14561a264d4c5a3a524d63e4b4334c38ca27477b94915a95ae62b1117251d8a52531476524c451d2435926b90a349a562a042d1d2e24e631d24e24e631580c6c4390b47d3e524cd4990125f0b202899734725223ab985a036921644e8e44cb95691b80cfd2e15e6690f0b598a4a4d1f10da497294c2c4891f28e9595b293cb154a14280b0c9aa56b920210b355cc762afd025d73152630135896a62c318626a98c04e697a39632634f2627c9dc2e4992593f51ca619b3f35a5e162753f042c04954d973150d639a9423b633589d58ce6978f82bc3aae61662842e6a3e656b98ad14404aac56971d2168089b27eb98acc526f3)
(br 79
(k 8 14 0x11540636608957eaec518b77ba0214a9aa8e324aa74889fa9a83ea8cfd869358092ab11fa8f9ee1e48ea5497a6a2de264ad45762551347c525fa609f30b182f73a9624747ecd6023cc31d827ea36254b179cac2ed4a2ecf76194c7e8b18d9e69b8aa846091d799fa3f53a3e4c12947e8c12965e30ca579a74799827e9d616075a29c43ac4c4b982955d82fcbdee4d47ea54b323ac180851c6c61a3afd8ab44404958a828b4d8c94b0b136f73a92115e52a8c9523a52c7c5292af712b0113664c552626d62ad0c9529f225ca5568a52028ad64f90b31dd47278d91547c8aa3e28d4b3b2427b946c325b1388861c5461be417c8fa0d46565193e52aa5798a510e4fd22146a534d242bcc32452e5991f52c64598b38988752b25fac5)
(k 9 16 0x15aa30be8fc44254b95282963a1274556ae52f2f22218621c6f5cc0422c97037d3e2aa35cac44b86f5c8ad52b15fa06f5cc0417d72b11725294f51b15e6c71767b82e4d7010a556aec5cbdc80853572750fd5ca761625ab97b97e9e03a97d721f22fae59256c2cbb12a568a55cbde5e10614649b459ac119a4765f310fd4a9a256849ab4d15cc563eb716212f95a3afd2dc4bd35514bef38591b27ef326e9d92a9abf6020bb97a64a6adc8f866a14a0a3a954d602fd6890109924479a2aec47d7223f459ba4293568912b420285a6bf58a47c3265f0b2321471d8f82dd06bb24e52ad14f325fa2325f798fd106f38f8ad12ba28c3a7bf652c5528514bef312a4748ea4cbb94a16d11e6c57c91b28c10243c2dfac5066cac669514a50f4f7eaed6628c255fabb14626d2b252ac9934f7e89b13641d3de6c51fa256fd8691b08735bf428cb18fbce9eb9093418b935a362544752b217eb443cc4b91a5390849d154646cf34aab62aaf)))
(br 100
(br 87
(k 8 11 0x13b80d345155a85c34949451273b808b14bd139fbf456902cd0817985153f253f468ca69ac518af924a80a36495462250a49428e4b011fb0b5688d214ad0ad2261680a8d9a28aad13e27d0efd21a1229f7e84490a9f56925125ae95b4546a8d8ab31294348fa1a895986b2cc86c2c225664953f1f5691f2a4439215690b51acd8a43485a3f1d68a945c9a210e1133b53d46b3468b91fa3f546d14e8518a38691b28d12b33454a28af3162fd1124951b4694f1fa4ed4aa2a253e276fd68a8d8a1667f09f928895b85d79c84a7a8a9b83fa7c939da8d5b15)
(k 9 13 0x18b110a58690d4452f62a8c5c94a569115989da94a7a76b930d467f0c5388677e89b1867f1fa6299b2f5185190149b358226292b3466b049f88e9b65ead27e3165efd8187ea1aa50e251b141fd2f61ab43f50d97c4ca39eecd88844c3fa955b251e7151255294629582304a556c748e93922626fd15a7e9253f5821829597946cd8fa9c14f031117bc347983fae6231511d51c7d4a2cc4d91f51ae4225155ca9c4491f43489538378ff1542d1f5ca95fa1ee6f1fc295253f4ff030c33fc4452936295471f56b1c53d722e4488935ca561a2ccd103fa156653c44a9f3b8aae5fa131449fc47e62277111a23cd2b1f8aae55a4953121a8f9dc819318fa2417cca7c88d534f944ae447d4d44ab429cde21d3b2167bd3cfe444fd08d44c963eb366adc4a9a212a28c892564a68a962a0a5599825bced1186861c54c124a890e244a94899014292511f9da254ab311f21566d17e8b3515251fa850c17ea4a2548509347e8a92b06021fb1f4462a9b121929ee24b1588b0c2733b8ea4a474fd8591d7b890bf444d121471358c963e0254ce51dc64b1f0a32c4f748677118aa955a2271113622b116191122224ab13de767f52ab42cd224458649c92a2b3b47c3294728f1330d124ed5b1152a8c9f89121503599156193b47cb121c9d8894ee3ea352bf58a9f))
(br 91
(k 9 15 0x94a5e17d3aa110d3f6320971fe3a710ea12d4ee3a5b3fa557e12a7510b151769729e27e328321a44cf7b08869e4f721a95a78f34757e7f50a9422aaf30c61a351d7e8970feb32bc8ab0d5a2727525a9ca2422672f710629b291424dd5e8fce4ff1d0fe4b444cec3fd269b1552b4431c6da691f5291f09558a5c3f97e2763465a7f2fe164ec9797f2d40dee8fa963a534ad23a7ca544ee3a569e64bc6f1a2349427f9ca940fea79d54a4455a4ee3af715e9dc061a2542770b4ac7447616b3049a563ac111a23b0b4050b4d12d085449e74d29f1d85a3ea57e84454f47d4a13b44c45fa8340493a62f31fa0953f9ef4f3443aafe5a8fc747e85f9627f9695e8f9451633b88ab62ab90958ea22242ad34446555177254c95515b2558a269a17268a342149585a3e999884663a9503ccbb9690b8ea5532d113a888b94943de3a954cafc49622a7609192244081d4b70b4aafc25f117b827244a04953fcb4af8583fa54812263ead13923aa69d4a6a26164e496d35eed15288e9fc404d242d34fd17f2d0a5a296f8e9fb1f1ee8fc456615e9551c2aa578fed11e6bf96c2df2cd)
(br 97
(k 9 14 0x1e63e546d112688b04888858d9827984fb45471510110ab122315638a8a0297455a22c4525429f29d82fd10b45486bdd3e24a8c89f50c7497a521e4b192a32fd1630d5387f10336a9c4c91b28cea4550b79afc859ee19cfec75c8bf04e65a9f519e618251a7cbf2be3b0b3dc1263fafe371568a943f429e23259f8bf4482e4ff2d4462a31c3f92d3dd154f91557b454a0499031d3f65e1fa92a8b2f88a9c3dcaaa4ac7889fc22b2d40e3a4b492bdd15528f788a7d82ad25e6892544492a955a056bde5f033e54e25cf908129542568a568c2d01578ad3f4528a538bccf74057ecd21a948492e62228e53e52810da40ac5fa27d4615a7f1467995abf222688f340abc216f328e6a1471388a7d121473de8a9f24448c6c5453e14e8194962fd252222af1fc9f44ab4549364d5114f88157bce7e0fe4f8b1569471b29e58bf458842942bf0feaf40bcc5797e0ada2afd5252495d653f118a815a7f40a9c5195a2227f79afc0d67f22a97a0d5a12c8379835ca44a672a368952af081a22893f9fa799152728c89354892a6f4d44cb4a387d2262b4928f1151a7d4a27c3fc6c2be724e4a3c949ca8e9bc453ea30a34f8a14457e14b4557bcdf2c5)
(k 9 15 0x6f27c66844a7c4facd8a05f14d3ec52e54aa3089a7d8a66852a7c668935c89d9fc6f27d4b0d56cbc4550d47456a4c29a2a4bd4d86a3a9f5299ac114a146af1214b6b222425ca529a7c569126f9cc4d8a2bd9a4b49dcd4a50bf9695e6f24d72fd22a608518519f64b1311124cd151abd8a0539f5830d13e236af2e61a6089b2e4af08a9f55e9f51b142154e0a751ce58acd5885fb0460ac4cd0444934f97ea392b145f88ca9c92afd8215ea362ca45f94e334435a22bd8b395192d176145979469f9cc35830b14e5f82852a9f2fd822fc49d3b6297e9f51851b145fae6221464fc9c2fda31d8dc554af90a56381270b47e3aa55f842a2a4ac74508255a250c763e2562a1154a9fcb16388fc750d1424763e952c54e01fe9f152970b968b1d163f1d5fa95824451d15a4ac542555e304978ea22fd21a494957e8938aac43f4c71bc21d4249afe1614288b1c7c91d50a22bf8a87e9458eafe3ea55c89aa228915240be44482fc566a7cc9c15f4d13e57cb64eb111f31c42ca763895a335921646ca4f94a85323e85a0d5216c3ca0d02afa28a321c0bf2d85a7c50a9c2fa1653abe4ea5628f924b5109596c2c4da9eb198258c9b9fc7c968888c5ac9a51d8f843a044c5594990ed114f3f92e43a5616a510b4aa4a588954b8a12b4a4b144fcc5ac93517e62d661695528c57cabd9af3))))))
(br 123
(br 106
(k 9 15 0x27ebd0a917f03202bd84a4c899ea284892b4f56381ecbe5fc4d1f81adc29f136385fc4d7a1134fcfead2fe06c3141305ea1eb352930312a629035697a9689f40cbd7ac7c4f84f8da52ab60613ec195c96132f115569ea2dc2fa7c53666bf808f50bd568a5509eb3b276509eab70f52866ec314a4de2a989ea32d3747e035363830d431505fcecbd4f987019a83057a9da3d2f0ce3d480af68e0c9529828f9da5e9f9589e88f89a9ead17a808932dd5a4ac9ecbd4fb4a5c52d5a4ed7e23c4ecdabfa684bd36c324a8fadc4d91ec727625652bf7aa9423d425f93b0b79dafcda18620d6ea163b06071d04ed13255f8c350852ced8a30cbb2fdea3144f92f61bd424462a1e2627a916184fb04c92ba6d15a917acfd522b44fe5ac518660cf42b65e2b4bf9d86d60856cecc39fc9606112475424b58a26ca55693b12556cfcc17aa7c2954247dea27689a955ab72eea3a6e9fb0d8e12e912269f0752fa0654c749fa2a30e7aad0f627e124fc4bcbd86c523e978a94a52f9f89f1538ea8582f55ec44378f5978c1478935f8c532d2f23c47a5f2b14a2b586314c925a6d7a862cb45d9873d48cfd522ec4ad2f2f12e27e91508bb6297c50909569354ac56d34c14fdea8f12d4a496a533f48848ca55a3d47ad4e3a95afd7a050a1d6f9892b56843d1d6f7aa3c6288f56837ab444d5a8f252a77acfc84a3a44d1d253314889dcc54a4a51d7aafd8f0b)
(br 136
(k 9 15 0x10d0971d48786b34639475f92d12d8994b3b4f89119a7b4bc89a7d0ec50bf86829e5f0d276c77a91d21a25f1911ebf8ea9431e76276c78fa5ef522a459131173b86a0623d8ead5c8afccd3b15b2f0bf9da5f0323eb366adc5f862a7cbfa387a95a534ad0bea362a7e6e19a7aa9c1fd4ead0b97a99a27d8a1124ca7d5a530c54887f2fd5a7b9f85c99a6287f0daa756c0c7aa3aa927e5ec311533572166cd16644a961a1669ed149da9481b3463890b0e7b1509dcf4891d68a27c8f28a9dcbd4b0d568c327e97a1c568be61a124f6269f628a529c4789dab53e0ad9da7e5f0d09f2b497a9c56a3e7ea927e8facc0fe47a95725384fcdd1f56b1deac91135d95a3250e21c7b2ecc92f8244bb509965c8f55155a26e659724dc744dab49e9728a6483d4a9c654229572978e97e5e24c295425691d4557207b5997deab78f8a49273b0b92b51f9dadc969193d66a3d66e0bf3721b3bb7913232b923294bd67f0b026d829fa84b92b68a23aa19a8b921aad528a4b053f7acbd1e42d1316e172978587ab2c48c4cf73b30c61861c665a9992989d1c9aa763d497296661213a9ec1eceaa589a3f1d5f8424c326e6a52a841d54aad0594db145098a1eca530536f51374bd8625e9bc348fa5f198e899a5f1917e5991e790f6499765f8754d87b62aa4c97a97c868a5618a54563a13a530be4dcbc8f09b9984bd1fba984549d49d9f9ec3265e8ca9426e6e1933b8fc55ea710569d68a1930d4654a4dc4b94c48a8e64a8c246e22b592a39ed8a47c3d94647ccc4c953217ac4d3ebd)
(k 9 16 0x43481ab4c121acb0f5608f508f9da943e9ea57d3b52ce55a9f0ad2cd9a2551512a5eacd7224f0d22698a3f037aadc14b2b5697229cb906d988a752ab606045a969aad052d355b0329acb093196c14a94b3b09ea558252af61a29c9f1164fd344996e4fcecbd1315b8a69b54f037acbc4f83064b03af863ce69e28456c0e8e1fc21af52f5829f9b8bf053c35829f93814a9f56942272c17ac3417d42264855c860a6c5f4faf41825f5087f29a23c955a25d7229aa50a5568ad15acd2953331052cc4a6c94f54f4dac153c0e5ec30b33363a4d45ca3b155890d314549a259bd59221c8e8ee4748ad1d8e51d668f28e29f538e9478aafd7a3150d1a23d58ec31091eab34f909126f5212949a2a547af46389ba9ea398e59a3c8ea8e24d5abf5eb2c2ce426391d0f51d63ab9868cd1274cbd451e5a7aa95a224e56a7c29327b788b2ce9e8f0f52a6b98e93e2e4429c4f54887124448516b956afd7ab7a689fb443d5829f0f5608f556b1c485720951d5731d276a58685281d63a52a2d730d31c93a52d17a94f0f5a7b459ab715a1fd9a32c295472d6292d4ec2ce9e2953ea309522cb3a7adcc132e1ab1090ab63a26213ea323d4a60a7f3b8692b21b2716e4f96f639331d14f59a7f297ab26720cb9aac4c91a2cd18627c9d8d14fadd4a294875346294a95ced6208f2dd7227d4b3b64c342961a61815a9f9dc344fd526895b2964bd42b429cad2e2ecc92792b2f8325724650d528c97aa2d2b478849197aa3c939ea5f4faf65f0b)))
(br 99
(br 121
(k 9 14 0x2e45ec04c515a4cd7210ebf2bcb962c444497e2c4c512a58ab41ee662c4d53e4febf9d95e6185897a889ac4a8c52950e588bd5fccd73150be17d8a23d5a689214a5494348aa1a4456196a429496d7e0d143afc5697e89988ad10e254b1399293db155e0e2ad345862222c4a5acc341d464a5443a961a2c4897ec8423caf4a962295312b2566232b22257a250e15e7b16252a1d7f155cc2c86890a944f986ad88852986ad2e42e63a6aa4b09212444a58ec3562173111254b562267114fc258a30d0925a0be60a54b11ad7b1d808ad212c52b32b1aa7eca430d5a6894b47852ce661ab43ab4452ac53f1d85cdc15ea58e9196a857c945e9ab195891d3549aa3abd80868a9426aa126ab92b4ea2551d58af4538a55095a2b67ed5858224871acb1a6a3ab915ea71962c54ed512b4a8a129e8cae4d62e562bd05b992b9294af4a96227c858c92954eaf90ab62a13e5ecd49f858a255e069239492fa7c524beaf52cb44b54a7c8a52bc9fa6c643065b090a35e962438ad4f8812f440ac55e2bc1bd46578954f94e6952c558b27)
(br 133
(k 9 15 0xb929456ac4c323a4a93b30c86c7562b7186354b71291d546c321eb22f4d50d53a992f517a86ab4872de268f0ad314f5888c3254878a8a71a25e9d63a4b42b62b0915b1d5885ea8462a245e98625a5b2f54aad053224755298a7e996d100eb2da6a943ac7582648755ebd6269f1922e4c55898631462c44fd2b4cb4f8fd43868bd43d435a2572568952948968cb4344ad3d83ab454b1d5babc13ec5588569ea9f0759aafd7a182a5142bd2b42e45cbd4d15b95aaf0b71eacb5e82256ea56887929c892c55a112b13e58a9f0a532d620f69f0d25c9d57abfa68648c95687510a50a7caf52c344f82961a32c6097e5a9f58b148691364bd6720c32dceaa11226494289404325123abd4ad122809f2244a5a483148948cb43abd4de1d465a450143afdab2705cac65a252c97a89f2b4294c99dc3415ab1529872d2f46497af5608b91930d0b15c8c386ab411f135683d91e755caf44393e2c452676a5122b93db1423d295699244c478f6bf5ebd6222e494ab413f2d89a76b115e18a534f88727c989ed7e44cb90a5a4a527547af47a9213d91ec97e82023fa84b3202bf4394c4057e568ad5284a55abf7a9ec619ea3d52a438f5294875f8991d48730e268f6acfc6285bc7498cd57a324b109dab6ba68a944f9960f6659467596b14226ad28d92f59c823d72bd47444ca36488f0f647cfd7af5888bf2c4a3162730a36297e4c53f56a4456a524ca944a8ad2957e4d546f50a78984c9f4912957e3245f11298a4444a954657262528957aaddaa2f4c9192b92bc5699229275a3a9428dea5289714a5ca8d7a132af29c52912a36495c648f55ea7c224a311294a55ea17a64a3b5b4c5720caa1224f52e4ad52addfb1f)
(k 9 14 0x112c92c44462a5e86728ccb62be46495251d7e3f8659fca3afd620a5a3afc7f62b546091f568418fb3b5891f3d54e04cc54c18f9133fc0417f538fa9c40d5a50996538a132e6e4542b4a19da963eb16a862962898bd7accc18a56ac4fe53cdc3554e1aa52a246a94aa113b52ab5623d513226bd62d1c7a91354c449633b5683d57f531ea8ad7c629ea44cbf2c67e26c568a362a962b3b6a8ad0f53d8f54262ac55ec7e223545eac49297a6a9132f488843afe4aa5a3c5432e6e14aa3939090bd2947d6aa4b13a3b15f29f15a7c921889113e45095ad53f82b55e6ac760214a1155c94a899fd5b113e411152ab6120a12b4ff2989852ab63ad558858a028eb5458be64e22498ab42451256a9444d5a7ebd4262d580813ea12be9da52ad52b55631d07ebd582276a30a556ac62b118fadc28dea7e89fc4488b055a24ea3c4daa1eb1144c15b136a87f29c5e95b2188cdc2b4a76ac9e2a3f4a11257c93f88ae45194e9ba22ad58892cdc7eaf456a3a93b5602c3)))
(br 95
(br 147
(k 8 14 0x56d2653a5ca54548e96222b6721a9aab64d6621f62a274848f2937aa7d7a2ce292b14d4f54253ebd3043d57a0eabd295a215a5caf45c912cd9085ea445cc7417a8b5cab61ab7a68bd19a294b18685ba2d3f5ea445ea422b2b12f61aad1ea629622932d43486a12f512a1ed964ccd57a9f97c2c122bd3356e25acd10b96a8a62af4182955890d53c765e23b290b727d425e84ea4ca4946bda3c5429a5ea7d46c58d94713a52b04b118628d3ec592be429e122949994e4ed268fa7c96c2e5647c19b012b5122c44c9bcb721cda4054951c2d661ea46d22932dc56a02c320230c9312661c06571d0b14fa6a9fcbc658cb48a022b5692467e959010f65b99691a4c2d7a18a2b54994a029347e0619aa711966a8c4994e14a6785cac5e852c552653a7c16e50cf54e4b4bd13a44d243b9265e9433d85a45f2d5)
(br 151
(k 9 17 0x6a99a991e6d127c629aa2233f5e93e7313f5e89f7cc4c14acd14ac57c8f914d62a7daa1eac55e8d12f44fb1586670509634713a1fb4762a957a4ac9f18ab104f89127d333f3681d67f473d8849322e5fb2b0b69f52af6160d14cb3440b1462ac442d194258a42d9a42e1a424cd435a2a5798bb13e589b4222bb4f8bb81a244ccbb4fa06a56a8d5222c50f3628cd226d55dcf44258a13a96a95ab2914a2ab112957a0daf3628992959a1024aa94a16ac2c888a125aa56a8675e888a959b477ca1c5691315ab9869137e8a12b4b913e9d0913d93e424f5ad89f1ee26c508528e92658912b5729307b9f824d728b22624d733f568f544d3e44427dfa9fc4e8e24c6b95c2d7a2c45493e06750d1d7ac54744453e13e535ec2d8642c86a9425616cd126265624ac3a9635585af44f852d158251b15f213e2e51d68bf41730b528b958c34345323450d52b34485724753a12b094756212652cecaf0a6c385af5e622284d242f89d65cd488a128ea3f030cd8ca1285be48ea12474be315861ea751425890962a44f31629fa485095a9327596bd09592c637991947458977094f9472ed0b266859771943a55aa9709f13f11475863f429612c51623054b0d79843582a509f89892a7a86bce12c5132cd7c885a328fcc51d4248ca2252c998e88ec7e124443d4db194266a9f1194459a4fc2467a4ea7e26534cd84be5aaa72226a9f242d7a0bd436166d2226aa246697af94585e9ab29818f51133d616bd1f2d54f88891385af49490e5e85ec2d9af9a38bd334a697b0d0bd4b8bd52c444a51f81b555a12e9d345210a599c343054e8f8a514ec394c0c2659a588a594be63ab7)
(k 8 13 0x196971724fcf6528cb4bd1c4b8a53d513a3a7c2cca54557ab70475474990b315e82bc915994b4843a98b455287b9faf6222ccd1172b105c9eca5a390115f2914b490d63dae52e2e529253315baf5fb0b20612236d1c32e76975e93b29c9aa4a26a997ed1c4ad35af87aa27475e88aa7f47196979dc453e14a3da52475353d4a528cfd4cacc263614993f3d9663d449b349fa452ebd8586695325d22bd060d4e3b035bb542259a2e51d5889b1124bb35aa28a8ea9c31a5d4a0b74c94acd9091d2764d63aa54f858a3aa53155216f1d05bc2d32cd23aa56883f67e28c678a99a52d1c8a94ab713b8c8cda49962c49d4a8564a99fcc495c7434b360228a98bf48086b8589895d3b352571d126588932c6421cd3b155ca5d7af3)))
(br 91
(br 143
(k 8 13 0x2e4a50b97e93b66c4489a7685a5266b544a99a254d508327d76a55089159879d3c859e7195c92f3f46683d65295262cd7ec2c5095a1fa48a55ea66b541aa52a84ad2e4f232d9b11a9af4978b3668bd1d45ea545ca95fa22aaf294454fd4a9155eae442d2acd7984555aaf15aa522a3f5665eae4598ad2cc4eae57af51253d566cd88c841eb2f369666085989556a942f56660c7460cbdab031668a92f17a52c744c97a8eb344fa72f50ea4c8b3649315ebf6160974ac74499128eae4a52ca85921406828eb35e6d1)
(k 9 15 0xcb202b309124d1f03126122775894e07ab267aa70a72552299ac460c061a4e44994f4d90c74668b98a9016890117a578a12b53f1590bcc325ea3d4876a8245aa7ad3c244b347b2c5092a535ea9f5e84e67a14aa3a6bd4658c11d53ebd22a29af54fd9da22bca7af4a51964f8a1196ad3455f1509d6595ecd908bd15ec914a2b73b6495b1d63b391492f45c912f5a795e14ad10f2bd2c53f4d86c2c86848a85aa6688a91eb904aabd7a66b45262445e885a3daaa1122495924951579ae53a334a129e57ae562355154348ea1a6a90366a3c5293d6aa7d4ef90bb2b4b919a52982a78183aaeda21ea2e53abd21a0bf2981cc4c16482e5fa6695b030ad5c8b929cad668a12e49dab54a1eac19ec347a8f54e852a84ad5daf6220a54fa847eae4a399224596f50ad14a4a8ad5eae5fa12daa97ab92b48c8992f6aa9566c8425b674859a2145e92a3ac85fa4e451acf274a5ead10c1888895295530456a95623d4909eb31305922c51115e7ab2497089c453b4593ea53a8688a55ca2d0e2e41d4ad5c889139429d5a2a5172b1a683d53e2b52e2149d52d546694abb09f2f982c95ec36162749f244bb1ea971828ea84ad112224f514ab150894c4c5dc2458a5c5da955b036a868ca44a972294c6344bb0cb4ab250f0d10e5c95e2e53a1949527a4a88352a8444e8a475094ab4576bd04393d46532955d962065aaac4a29922f6ab0b5c92d4e55508952d094aaeda227a4f61a6508525597191135159681a254ecd095226894899a04899acb89a233d226848cd65884a1e228913a5299b19538948c64fa9449431cf6269150b55f32f))
(k 9 14 0x4267ac53344fbf4818a940e5e44c89bd46592f95913255331d4f8c5132cd12b9789f88bd426566fd85b24474a28738e9fb2f608f52449891d60cbd520e694cbcfd047a5f4528dea4c53f48aa41b4a33f532b385895aa71d1ea8493123a7eb053689cbd3ed50956a98a5c8c1314b92c48a98a1fa8ea958295958b990bcc2e4c52b49797256a5d262362c52ec52b53e1a226490af46288ac855b3b88a7c3449f29d4b2f64865946c53f4548cb14aa327efd688cd13b3147f4f8aefd598888a57e932b353b242b52e4fc2b4ea4bca362d149f88f4be8a90a5e221ea56a9497a5dfabd858a2b14cd22a52a9c254a2c848a9219fae57a09b9faf59a9779852a4c2954e4555a455a2c30c93164a19aa711551b444943bb2494ce546c561866a9c3248da7d46c597be40cdadc85920a56898a9f2cc668c362be546344f5242ad0bd6898a4352156a7e5e27c8a8ad59b25970b0a5628a5668b12944550247d0b52cd53e0b18a8a2cb54ac554864c54cd908b93344ea7a668cd4f49ec54a6c668a27c53a167751b15f227e90c2c12a9390c550123a9a824e3256c8456a8e2ab913d4d52a29b194568a295224549ebe546c55ebce4eaf))))))))
(br 127
(br 101
(br 104
(br 94
(k 9 14 0xab16e4397ea10f2429229f1f26093d4861651cad27e2a930aba433585841afc8727e2a9d09ab3467a389507519d9b474f849a74b343854c9fa292b233e43386997c556ebb26a2ecad8a9154d566f709f4749c89598bf61613e43a745684c9f33d4f9fe2a116b70fa875d894c55ef1316646d2144c672464852989a1cb75d85d93a8f21c7ea7cc113d368874e967558911fcfd4fcc44391d4a4fe0fe3b8f29f4eace16226b37b83253e950f75d91d19241adc59e6226c879ea6e9f3fa6436a423f9fa9d8abd48a96624cbb27433c8c3aa3a5db045c976649278ec544e9eeb3479155f8829fc82a4d230b9475264744cd4cff150a1244feb35b8c10858a84ab3582930f2454c118298d5c46bf52133aec48a746696e4149cc749b1a5821445866e7d1a62a7f4fc7c4e88b5b8bb42d0e3d5054d53e54c536a73b4d4276423fa7e2a1568f1568726a9f6084862a82cec7ba4255e273910a4891e216994393e44d3b46cff3d1212449d9fd0e7bcd56701)
(k 9 15 0x23ecd17648e021fe3f052323342ee4705808568c166a4f1d0c14695293c163e2550b0874aaec8c84d4874ac6576cd7ca7c09ca6a754fb34f58590315a305153aa7e8e0fe89a4624289bd48986d8da430507f59982cda3c04255356688ed1c8ed5deb0b3b848cf42ce8d80c1411ac180b348a912af2028a880b358223f05448910ef214ea7e4e2744fc544d59a4a5eb0b08d7a9296688d82c050e23e829ea8d08ebf6164762a950752662a455251330580ab58eab043aec9f9e8b98e8f72ec475525cc7c598554c9215cc051a23442c98c7d158e8892e60a26f1542df2957e8359224f9062444f922809746da6a64948bb828bb4542ecd3318ea5425339476167b84c4da9911e47662a95d81ae4323242488feb380a35ea40480901a6a642f88d3d8f759ca4fd0a6a167329ab94cc5426291cf576858938f91f2ce0247c35a268fa662b1d1ee8088ea6459a363e455010998ac7d5e3dd0112a49933155cc155a24c6b2028f08fc1489a4b4d4ca244f49289ea65eb675d88f8088ea0a9f8fc8c25291859ee2528ea44ad80acc2ec6b4a9393dc4aaee26f966adc80859c064a3dc6d1254dd5e5c9fc49d5e4f90143c844a86b4584cc855e4f90147d3723eb73dcfead8a8b7454f722692a622dc3ea7e7abb09f809eead8284ec5410e9f5d87721d3b1313e57848912af27cce13ead5bc7dfa2bcb710e7f0fe950ab27cb32a4599567d9e8af27e262ac8aa62b74ac2c918b7136b90d63face7a49cfa2dc3fa26b346c0412a9f339131153f6cf234391313d98a556ebb22a42d13599294c51554bddeac9))
(br 146
(br 124
(k 8 13 0x5db045590e2ccb9468875db2416f3d91a361dcb3a1cc79d864c566e1f5190a23a822a547d43c4c4fc6e8eb115e5983f9f53e5482bcb22fd1363d1d4264843a641459ea650e5ba2446e5a0d7452467a955d91312f5ba84a388f5daa5eed50519275d588b32a43e8c744d1b3aac68e234892a57607f2ee2a870fb1348c8d93b44e7b570a6a9eaa9547d9dab6c727a15ed5308af28ca91552b83f9d6b6b13ecdc3ea321a429a1c549627d8a8871f6420c12c4a68711a69152589f6261a4549627d8dd1d3e4ec48c4d8a619d773b8aa1c8d835c4e7b57097962909f53e8a95d1ae7b3714658a42254518694fa262a27e2621c9f8dd1d92c5)
(br 99
(k 8 13 0x7bab42655a8a8f523497a76ad7b8ad80adc568ad46b04235662128e90e956088ca54a3ae5fa23f234543eb043eacd5ab120a0ad27d131109b54c1498890a26891e4fa8d5582b6133b02bd1e768093b21d222455ab310e3eb041e689464ad9dc543f53e1ec9f21ca79fde68089156c8d62c516648c56a5e908b12a60b5b2274762882c8e0229a426633b14798c4dee09989cc43d84c9ed5e15a58a65054f856a25464dc8c4c883448950fa8d1629956ace3e0874495a2933b3eac40eaad1f692a12a41b6762bb3b3ea8e80844d62b307f9dc855a991422b4439b47d588af54bce2ad5)
(br 129
(k 8 15 0x246b7304aba5e9bb243cece0fe912b49ba7d664bd2307f56cde52b108f2364e0f6af2cdaa58937648b10c92c4ff054f52707d6a99258858c24c93fcdd3ec50cd354c19784e92ac92c64620a9ea7c4e92a1f5232cd62224b36aa1eae4c41fa89a8a7b235baec2b5aa649629884fac4c960857966d5324b1132b886a98a6696256c8cc1b1899a9a7e6e4c44fb064e17225499328d5132cd415120c27b099218c67f56c8c56cc56f1f14116660c74989831f0a92451f2755856cc42b51f59b356e19a912ecad305622dc3dab45baa5aaf7)
(br 144
(k 9 13 0xab23e4159ab71053f4c54a916b112ac911b3ea0a27679ac447d6e47d4749d625dc159a4ecab4158a9f09d5c8c9569016687bc4daa2ac548ada8e8964a7d8b4d04693af38298a2dcc52b4a11013dd5a21c44d16f75da64a96a82b53a9f13a6aaec2ddaa1273e8f29f56c042446f1565d9527d4fb1593310b746879a2d3213e8d628a98b3d05e6951012b67679a2c2a4fa9f5885c96e9d1e6ad1014e833a248d6284c8f3454c55a9f0af2dd5aa910e4c51f5ba559217e990872fcfab117ea117e5bab4648b12748fab4f22b532508a3a4e7928e5e66e93a64fa9f0995796ea96ac54568cd3150e10ec54f88d275013356e2dc2b69ea3c4c44877488808fa5dd6d9a405472ed0e2b44e99b015bced624ec8fa5457a2a16e3b8ff3b80962ad11a2b65d8fe7d0ee914f83cd1cbb46d1343b1592284ad0994ec0412a8764b14264b721e2a1e4cd0d266adeb6b10ad264ae4e4c9264794f96f1f0952cea7a650ebb0ee1e56e2ed0f1b22a5da3e0ee8d13a9927c265766296287a3c4daab3)
(k 8 12 0x3344fa75050c54f95a7ba3466adc82848d0e9125a414fa9f6285b90e912ec88aca51e0a9f6682ad0566a7c4fadd5ab11460873fa3421d1abb7a88fa148fa268d7e87ea5a3ea1d2724e1f51b48d0e531dd8a16f1513ec50fab156b2449ccd4f856b356e27cc916ead8a827cb756c7d3a51cad14643a7c1e51a568953eb258a12a875d83ba4e7d0d266adc4f84f9771546d133e99a8758b5430479b1556588af6a8829722358b0124425448b1448976cd3f50eb10bb469012ed32588c5404bb43b55664048fa0a9d176cd066a25660f29d146b32fe0251c8da1d76d5043acc8fa7a4cc8daa222b33051b23e21d7723669397eac4888a98295519b271128cd1e3648c82a468dd5d272ba66a7b3784b153f35)))))
(br 132
(k 9 12 0x2c50518a5892a66849e769f2dd5ad51394797648d1531851c8c88c544ab053e24e5bced662cc62a622ce7a1e4b326d5a9f12a454b356adea6bd10556a6e0ce318d5414f6ad5b8c9192c50c536af6621ab3753c669ab575984f9558ed5d83031154c57a273234c5aa12d6a97a911aa5897a26c7d82a7d8a2c4bd1631d4543d8fe62955525630507b112a391885d56628a89959b555ac71038e846eab356291d1ee18a9f2cd6335668cd1765898b351574de1648e3f03152568ad588b12242c676ad62b1daa31447d625d83b98e43cd58b230bb43863c763e475357bb045d8912ec4aa6a6aa7d6227c4393e9162acc28ee22869a21c5a5e6f79a82e55ab718a4d90e9fa98ad3cd8f155ec642c466946ad6a84f966b10abac646938b159b566a45448d62c524e2649cac646d56392d142c1123968608f75998ea68508791966c5066c8e7298b5449e9652e629e94d54e771522a3048caceae7b87722a59cf4bf9387f31cb1157a78abd3ece8791cd57b01)
(br 76
(br 122
(k 8 12 0x80976b7093a370116f0b989b4859ee147394c602c109ea1d762dc87809eeb30ae5f87f7b83ea7cc92ec3eb047bacd0e5149890e359b4989fd6f15182669ee2468daec9eacdaa19b0b176f74048590148d0b438b37bd3d7b352464748b8a880add6648c91aed9a4045dc8c438bb20d6e1f53f152025b93eb35e81853d59a1c918af21d67013ddab21157236918cd5bcf41f47b8991343d1d7621c354c996a53671926a98275262439314a97eb723294b361615a894c48ca3ac110e5ae4e19287a7acdef03)
(k 9 15 0x5baccc10b95f8b09fd5b1516f31142354bd988bd5ccd420a9f668d559935414d598820d7abf2bc9ba4e9f0d26487f5cade2b211725e9aa2dd5a06356a0ab7918b96085baf4325ee5bc1663030831d57222ab9127315e85f913316a87b9631d1630511d91a62d52825987f4ee431556b1c589315e8896a898b541f4b3378b93f917155691d4147ba3ead0893063e1ed77550bd10ed559cf45e8bb82cc606254989292af0b91af4cd04fa6cbf5e87d2e55b15115569234545790eb39e9152b49d3dcbb98b564227cbb3dc3f83fcf53e4f5771502dd76951f67acd098aee7a28e9f2ee2ad57cc4c5c95a31c4984ab0458acc21c85b1d62f996d54589536084790e7baec54d0eb159848bdc1be3ab11ee5b90ebb7cd1424cf79b8bb10eb1166f7a7cd426c879887ca3c9f1768731caa3cc5b9eebb348a331cad3cd73155e8c11824fcd49ac84918a7cd5830312a09fab96ebb3dd1e28eb10954396ebb1573b94f4396f0baabe59a27c5dbe5031159089f7ccdc8ac9c13b1542cbb9094749e068708f858b32f48aac50b1031b8598deaebb4388fac58f4f6ac6413ec99084ee9a63c555a1949d2e44588b1dc3ea7c59ae53a13f4f2e55b2131e0a48d2710e1ef3b49d7e28eb39dc5da625ad5d44e2a8749d3f210af9092127c8f9395d2ceabc84ee0ef2143acc2626d5f9274541f6bb235887d22566247412468fce53156b1daa16660d544e64647d1b10e4c53963c8ea629f230ee56ace43052ba9083fa4e9f31e4628c8f2428759b542fc87518fe52d534c58e1fd4f48d2724f3116bae87d3de9b3b90c548f84f6ce8731e462fc7722a8723ef79d88aa1655e468713b8abdcc7a7cd57b01))
(br 69
(k 9 14 0x26eb12742cd62ad059ca4f95b93758b343dcc7ada462c493166f79baf46a851d0ebd354b74e85b8d53e515438b71aac7978b7919ad6217a275aa870f95e9216aadd7619ab11f259af5ef4f1665e9924645bc8459c90d3d6f235d91d10ec90c92ed0e1ad6e6387f0fe63cbc90a5e63ced23aeaf62a2cccd15a54b548e9761f55a59af481b25eef517a1ab358a85986497b31a7c142f4c9a6c542b4b12fe8e0fa50c545dcc4b34396e0b1b3a9f157bb564218f15938414f5649621fcbb5ea1d27079d757a09d829626ad9d4f90adc5e8792c5aac791c04355124e89d16e63c0421d8e5bac4d62f46a97a56c542dcc76a9153057b011aa82a2a81856c564227afd7cac4fe484588f56487d5e9aa87242255f2b75d88aac47ab248aaf414256c862ad5192464b92863a669aaf97b85b9aa254b92528aab501589fc405921f5016a9291aa8ac847b58d1c7ca42192953d4d54392112af95baec14759b25ea2c59a2a5153e5316abde8215a808ad7b82b65280c84b33e59ab709f2b62a27cb7121599218ad1ca3b1e023e48ac04ad7b8f52b47d0d23c9f28722a7cbdc4e92a569527cadd76bd0f95b87cc868e152ad8a89d2a4224a998ab5ee2445e9394e9a4535234e55a7918e8980b54455724555a80887454f916f23358c70ad638b95ec54f9aa90110e63c8c669faf90fd13ebd17287909f248d2f15b3b63c54fa12a912eca38896ac045b98ead59ac6bb13)
(br 62
(k 9 15 0xf36296264aa466a0a6ac0c2b9eeb308966882a744ecff152c53922a82a24c96a84d905569648291588a428914682a42a90b390b258a9f082a2ab1568aaac5052b58a2c4448f2ad6ab1c27cd51fa6ab2512354ee22a9f1dd5a4545888764855a24a92168fa8ec94fb144553e1dcad59b56421aabb0d543982b13de062b456b145c9054555a1214fbf4ad62ac46291f4555ad5638d50af26d922af0b51d3ec57cc4c0eec55483b95ac50c524f054f90eb115ac909f9391b44cee46d0ed559844e0a455232b562c511348d62226891e55ad563c0491889bdd6622290a2427d1221cf7a4acc85a26c7628c760859ce4406467911359a25aa49d2344c859ef0364bd4146635e84551f42ecebd3e462c0d563e4bd226b15f85db5441552c508aaae4248d154863e20b2180ac489962828c547c829ab0190b242a4c9629313d5019183d486a94de2abd16262be53e4844153f1b17a64a363263b0b28e5f87e99a5e9ab2185c4c1fd7a085aa4c991af45897a316161e4b1324893fc853f013b8d520a7eb24829ab0316228ec564862acd156ac842ee5a2ee42177498aaf417a58a7e2a0533fa7d8af918a2ec62acdaa4549cc2cbb5e88dacc4faed92f50bb2c6424549aa9aabc8c3253e6d3057b0143921054af4c98ea42f51521e6633057a324c1819671f14d6497a5342f56660c76064546497a6ad364235418cab9ec75f3137b91520a5897a6ac049087c972bd08956b545693eb18a83f8d52c48d56c5490d1d8a2c49caf4d58092d0c655c75ef13146112a36a858b54f615a8d18230672671055698a5f5591516244b54456267e9154c552c54fc7d8f4f)
(k 7 11 0xc5166ad0cd19a953153e41515908cd19aad8199c8a95225606f70c75c89566859ac457b24c7568a91ee950b38fa2a63ab5aa1675496651d3f210bb6a931649474fbe44885f4f891a789156b1d8b1318a6a83b95ac53346690ed559827cb191b1424646d563c048a92948d2166972226c762851d671348daa44c89c0d92f5)))))))
(br 137
(br 104
(br 91
(k 8 14 0x1ad9b3906b235fac90f509935bf5922b49e8b347d731d3fc542cd1f9c8bd067949325ca9450a3e758e85794d50ab43faf62a0998ea548e9931523a418d64757e757e8c94a41ae468fa53392729fc75eb0b0599ee522b62a5e85ea3f3923e116a559c959a3241ed660fea525cd620c6388db39accf397abdc11af522a9caf491a5213246bd67367358ad1294150acd122414853faf41393fa457a2449c9fd1a48d2942bd566474167418293b5062b1b0bd7ace63f01097568bd0bd4fc7d2a474ad2f5422f44a95a5ecc42355229afd8ba850615a59d1f4aabc29b177ea8423a9530a7a3f4cd21d1abd1325092a484a147d6746bd4d6bb)
(br 126
(k 8 12 0x59c5459c2c1ed424f54757b1457826cea6745d42bb1ea2ec598d61eb0b3ba668209f44c7c4fb148b8692faee0a27450b153922e284bebb7c863c2c4b8ee9d2ec9897245cc725e731f8eaac1ea9915e568f9509d6162fd171f298942974e88b8bea12bc40c4cbd4fa26542975d85d89727d42f962b0c5c89f10e4e4f93b97e758582fe2a27e6347117a8a631d085b28517ace53a27c8c95a4ca5c2666287266133459cc5d76534f913e7c9858abd15e18f1f03dc7d0aaf2ac42d1a47d0b42acd124944b95e6b1f43b93e4552f1f4e89d1363e9669f09d358f53e95759a1c5e9ea3d4fa265660f5469c47b8fa5d762444dcce9b13a558854da1c2169a5ea2e2142ed124890a9b33833aec912748543a7c524f58a9419093747cf5166859ea5d8ac9)
(k 9 15 0x2f5224044d966c9ababc529015e8f50db1516644c1592970c5406ae405153147b2ce8e9f20a8588fc748ebd53a47cf52f425d7a5f97b5c98f1d0bd18eb9b3b262a33425d675ec544b8b3af50f055d8b32fc2f62a7aa7c5f8f54f99c5351d167297a901829dc6691f29435af62a2ec819acb3252336829ec7e0a4852923aa6ce46197e324d64849159cf5ea978d89f324cd28e64c545299af727a13e43bd51a2bc9f2fd9abb0ee272a3a5eaf358428eebf9889f5983babcbf27e3e9d92a644c94a18ea518e7511f246bd4baec9d8e8b3c5419cd6a522a3258a9f13a5d8bd13635b258a9722a62b1e5e10562a8e9f20a7719217a64b143154a47d925ec5440cbd62c151da7a7245464b153e978d84ca52c30ee275923154aaf09b1294db0dee26cab62b1c3253a7b88d10ac962a7e4aad023536ad638f51eabb4b8cd315152068fc144cd398ebd46288d829ea87115569012b48d62b1d560f54cd1f4b91f3d45cd358e5fa727518e2851f3fc7422c1434d8a98a9b638c54bab54a09ca3a6b3a95a1671b55e021ea6120a8d5da5c55a025da1d7a14a31455c7d1b254544959a8a846542a5629eb4d24a8abe41862abd06691a691de767a8ad3363e5ec143b8f55988b91abb508a913b398fc753ec1)))
(br 98
(br 97
(k 8 13 0xad0fe4db544bbf41ed5e5f8c9444fd4b8d529b1115b29478ad2fc888bb7ea5c949295693115b29a389751d295da3cdb030a17e8af6aa222522164a8f14a23d42354fd57a0e8e44488a3caf648af08122ea17ea5c4e942444a140a3d76f9088cdcf619d17418ad1f28ba8d7e3d464c452ea915a24483578835f8d53e5292164dcdd1e0752451e42c6c5dc444890b41976fd4baf4494ad3f4579434d15ec91233a8af2869ad50c91468926e9a55c4642089a68899791ebb2ac9e905989119b9ee9b8186908f48c6425c5f51aa57a192fd3549fa8f110fd4c499d35366728e2e46c4453d2997e12e8b94d0a10aa133bf410a674d888a257651e36d50bba3a6e8f11e46cab44a8df29f)
(br 139
(k 8 12 0xc90f9298534da7c338a6ab16226d3e3251a2ec9b08d2c52eab0674da7e22ad0875d89b5889b2327c9761f28d25b1153536534f88c95a2674d1f5366718e414f94453e5355b040ad2ed12ab166c9a09192e42cd2ec95889d25c648bd27637a94ab5d94c276a55d9365599df2325193e47c99247d565d8872d98496a3e0bfabd2667111561a4893254d112c13e536674fbf4578295128c94d3e101aba1c9f5f8d6222a52bc7f2020fe32204953e57e294a933a1c9f5d95d534999bc3dd333ec444c4f933864a7c872996b37a3536d50637ca462667b8c74c4f941a1c192fd3069e8c86929447caeb323e999ee5f44a7c224c13e53ebf9d8ad2f4929fab12665692346602d509da5cde4ed234c53343b25361fd1f23232512569ad56a3)
(br 146
(k 8 13 0x630c6f90f9558bb2c57f0318298a9a444a54c42b5374d908ab2ec16e763d9565d97cbf7ca7c4fd520c931abcbf7c8bf23ead1122bd5ad515ac9122b15983ec6d3f23633c84479768d8bf33be53f471aa3545597626d933f5489b07e8fb4758937214f826eae9f0854db24649aabb0b1356325fd1d6609997d1bab8611f5369f1129e936c90d537aec4f8b33d8b317e9f8d8599bd77477ca1c2a4b388856acc1b55b035285f95ab358823d77032a5aa2cc5584da1daabb7c8ad17e692220f7119093b2e29fd36068916228f3f88c6455936a917e574f655854d341b6775d4d817e6929ced7617e7b2ee8ef94fbdc355064f8af35843b54368893e4ea182f9308af214fa9f4d8214c14da7c27c8d4dab556c7)
(k 9 14 0xd514d10efd25aa695711449929f12e17e630ab26d0a6acfd0e0bf4bc4469106c94faf42ad1e2952e17ac94f46489e31bf4d543890bf5154f42765e97c9b7ecc53ef91050f94fd35823d6226ab1c7c8bd0d6c7568524b127d2ebd17a1450e33be4528894f99210ec95982b512a51214b512b163863a7c4d99cbf7cd05fa2a49f1eebd09b5ebe4c705da1d6647caf0f2f5908448897a9ad8e246af7cd05aa6f10b8ca5a7c827e434d27a96c14f98d92d41435b1c2b60b0309f2f62af99783d4694f98e829f2a518eb1097599214fb25fa3e431d1a18f3b51d242ce927ccf43385ebe50e63c644f4f927b4d819ea464f95ec85aa1719ec446a89721c9f88c843567e4b864c45ee46cd54442949788aa488b253ebd09b4189764898a146aaf49ec453ef91495698213b3e50e9b6ab1e662e5111aa7ea5a156cdab88725e360c264bf51146e7eb315a1625599225d5ab315a7aa7e22294b109b0beab44a7cc97e8b327c7913e57b25ab2115a60856a94bcac5fa10e3aa6c79225aac70d5a3854a148d9aa7eabc15689aac453e15ed515626cabcf55efd64be6827d))))
(br 92
(br 94
(k 8 15 0x1f32f0eb471163f66e20d2e2658e22cf55bc743e8c7458c7619214cab43d51e5b8f5488c30952951645532b74193322a9930d5a21cb715a3e51e5bccc4798ec33ac2c3e4ee3e50e23d2e1ad6e4e43d6671125a5fbf44cd2214592b7458334b78e9f26b1ea4565a8b10e5bc2c4890b41afd322221ac8ba3a3c4d90697618889fa9b47e2e9d06b554b34882cec2aabf5061fc9716655459d860a910652cc7e8bf97be6aa8292f8aa0d3230cf92cc4391d7cd548f9670507ed3d0631e3b155188ab1c459178fa5d5ab1096b24194ad96a2f1d35812a775191e28d2e28d6628cc92b54b2d11715a954b88badd662dc8f2b54b1d08f2dca2f59c8c315a1d63aa515d8e91d4c986f588bdc1ad3245a2e21461d9461923a6bd40d6b79f8b38bc16720ee972cca78972dc4151a5c63a8f99cfe3701)
(br 124
(k 7 10 0x2c48b9325faec11f334de224fe4af71552eeba8e88f2fc2164a83132bb474c94ec543256e888851ee95163558eb3444a3a214af64889244c985825d1761a0c910d63e92547b253a46464c54a8c742550664cf44f5922142c8d6af2868f2510a22e5d4ad556222c8f14a4a99c8a94a2ad2a9724a4e8b3529034aa1c99c5d76fd)
(br 99
(k 8 11 0x1052021d63a952b48d1ee80a2c2b5164cc2c26dfa4142849b8e9d44d9428d7a8414993ba2c3a91a6b2029b56b0c2dc42e5aa37a84cc7d0b7e8224ee8b26c29af54494d8a9ad5ac90d64d8304994dc7435ab4569fac98a81adea751eac907ad34d6ad0d653cb34588b15a990ea2853133b0d371d7b8992b44b5ea22e3a7585a942dc53cd6a38e8b30d6b7146a506b5ba360a1f50b15b92a0a8a9ad5a2b66b22d0b24a24aaac55060dec959cedfab1)
(k 9 15 0x176a530c82a0222e3ab7101474b15b8c119221d62fd0f796ade9e12acd4545896f0512d10b015bbd6824542ec9d2c5230523627a649b47ba456ef521658bf5320a543aec5596ef70fd438f75bac64a22282adc5b976a50871eca3122b7928a32de0ab1045cb5ea4b59a47d0b2edfa3f51f10ebb16eb192b2692b3111618ad3d56e28cb75291d23ab712e5f96e4947aa3eb70bf8fab682a515a7eac45696ec905da3e7bc947b976f515b15a08af0773fade3a994a8cd14a4cbd4649622829915ab10ce5195aa57bc9447532528971dd924ec4a94b2d58bf42fcf63f4f54484c956f54b88725d4b112625f87ea24a5358c94748e899255fb0b40492ac4ee2b5252955588825cb2f77aadd1614a58992fd19a2559252a8c6487ac74c9404b145adc42dfa17741475017a8b78aa6567210b1aa8952963a18256aa2bb1625596f1f1428f8b72ad9a47461c443ea3eb156bde4a55464a3b1f14a4aaec928a14454a5992ab17e88d474b107d4488507eac512609deaa16e9d98ccc649622a4449dcb35596f1f05baa69a28c5b9dc5ba55572be730182c5c3d8bf25cb7528972dd92414c95594725c7ea3ea510a21d327e91f5bacd6220a992b44a9667b0fd4388725cf6c904cbd4a7a62a3bf50ea50fd438f52552e1ea829651f47aac51c475ea6d47b0d760c14c55a4c54b1d1922dcc18ebd421c8f5d95a16623d834f11f3f8ec95ef03))))
(br 95
(k 9 15 0x2744a90b0d28b4eadc25501829033e47ca32957e95ab1085a8c7b3a8a31ed5a45c81a2e7c9853e2844f92e43c0d175da9444a2e819292169947d1740c3dd16b35b8225429f45c8f9ee20d77030b72425ba74bb3de4a2ee2eb35288c8fdaac2c60a22f71124a94a224954caedf2cd092ac5014c8aaa8e8096d1213144ccc26d131f23e9988998c0426c8b9288b2749da2662f725a2cc80a628725a989beaebb8b8bb24a4cc7c9284da77256082ecad9dc9512f78184554251d0b4e8aba77475882ce4b572af175dc648a8a10a14ecf245acd6227c18c839dacc8b4e9171675707aa7e8e3d423aceae7b5d89b22d15106a507d2853e285167b7ba664218e50c544fb0428cb745a2e818791642c9828b4f84596ead1170127d669d12a2c89b1ee3e29542305153e84f9f48b59ac47b8569f4a3a2d66136519f451a5e8b638989428f93b7ba02a38ba244f9163de0613daba1d668baee9228ea126252c91448c31324aabca13ac2c509471f4a1928a52849d98bdc4f52a23c4c91687978575574ea3c9e9174eace4a98aedf2d506acf4f54f894a2d5a8089b11e8b07eb0e16a50b7252a390851b54fd2671ba4c54355867bbe4ea22c45d364590b16c8ba6cb31d0c32b87cb54fd4a90325d152cdea831ea22c6ac5e621ea99598a1255f2911864c8f70b3a49f295132f52d8f73d5169f09f8d9151a499243196ac053a1069922c7ea5e8dc54aba36b322a1432f9e8fd11641cbd1baabe562bd)
(br 122
(br 89
(k 8 12 0xc12945b90e63a3e21d76c90875db545e863977256482950ebb13f80977416a9bc4b9ee0fec7445824e4bb3dd7a202770612253d5da028721680b1daa5050b404247411fb2543aec88bdd927d1117b8914056e42d01202b7608a323cb75e85b9114e4c2f714724b3f47aec1ef4f968b70dec792a25924752d12143aec9c9419fa43016aa2c13a80ce57a1014f50ebb6a9253dd1528292a2501648c92744a52e0fd6acf52943aec475824b592f7818f72ec8dc04202875db564299)
(k 9 14 0x3dca90f752b1c4f87bcee063dc9ea668754aec5d87eaee0647d0163b2464a025d8c347c2949db564a8ebde064544fa3af723b0163b04406722ed018c8a354831e2aa33544393e458bb3eb048aa7e8f9989f22a9fc044f8c16aacebb1764fbdd3218297202c718259d46f713a809768f61af481929177036191d2943aa22a90da4c8bb03eb1e72f78ec0d820eac301edeec35bc842dcc17bc0c0d7397b9824b4812a512c76a84bd1d63976c13547e9826a851c058e8b1aa9fccc6089d4051e2744d9d4bb4b894a72f74058ec310622a7f4fa0223c9fa06972dd76995ea8442c5bbdc1bd1ebb6a861a66f7648c34445d8898f89d88a529904cbdd865d86b2850147d6ed590929176505831f252609922773923b3f11e8e88f92d35aaf78188d96f4929e61ca44b8ee4451526661ca4fe1d45792e5b9ae7f0b08ca7294d3c4469294ccc994b8995baec4789cc8cc13b88b5b890a93331524cd752f01028e7294a85162acee1f412e539ca851f4d851a5cb7358809f4359369907d406726aa228b47bdd7a0eea30be3f8618fa7744aac324d52f8753dd15273010796aa24fa1fc8950a2c47e02266bd3544fd42c37ba6c3dd4a1f444b0d560a354ccd2f0a3305ee80ce453e9a8aca57a24a97a168fa2429b2961bdca6c059210b4069a896a9ad8ead))
(k 8 12 0x26498a3f1760c146096e485324162ebd1055356e037a5d1210ab13bc6cb7a084fb043bade2ecd13627458cecee5e89d07d3bac48da7ec923631d0a8fa268213e26d0e3bc84abb1d322244494d8ccecbb07710ea39da6e2ed51178e8c38290520a4295f4d0af9fa431b6488fa8ab13241dcb720ab1236c9a0acc304a147c64962b3a293982c5d9a5944c53295085a6929326371d18612e59d26360c3359c4b39cc14192972de37155e830c994fa84af2ba619dc29277192afa0932b309b1673b3b84da7cb72cd42176b357c5c598c39890b26e3e1acb35782ce2e4cd1422d122668135d3542c718659863a2ca31b6321dc8f1ee63c54abacca6a626d4caf5aaad))))))
(br 143
(br 104
(br 121
(k 9 15 0x1055c9ec335825ea7c33460c1636b70bd90844adc7e97a974a9231fa8920234972c109322475ada5e0a2742e60a4e63a524b99aa52c166aac5b94a0951728d8299a52adcb60a97bb14b93d8fd18b3d262918369123f9dcb725eb70512ecd559032dc81a5c8185eab46697a9fa2bdd768f11e334a50fd5c99a7755882b0446a3a7e96340e0a66aac8e99a828b94c9924746912a80a357abb20a2f45e9925cc144e5564e5354757acd3bd6d2e19b29253051fa152669727782d942b4adae60a56d9b4122f1d5b9ac2e5fa17297668fd1824bb356e19b354746292e3351260c153e0d6975e9192930507b94c9482a3ab952afc5e9674145297af7478fd2f42f5728ea957e4148ea949089e9f4fd2b60ac909d1dd179a8b90d2c982856c959ca763abd4b83de0abb20a255fac10a982a6ec50f710a5191861528953dd0560af53e9b)
(br 91
(k 9 15 0x4c4325fa5e9e452e3a27b2932498982bd475ea0c149c75fa9513b515821ec39972c14983da5480a3464bf5130513294a0a08e9d526ab60b344a8c95694a32541475055ca7a254cd203053b91d334bd2030508d334b6f74f8bd192fd28240652cd066a24ee26291d5d3f05a48a5234cd3f466a0a80aac334fd8297abb12a7ec2ece3f454a4485926ad0c149c7498a46bb81a3c7e99a8297a52882b34b8a16bd4f88aaf60224d0b8eafc11a529015ec84f723705052ce616cd3f8f52370520afd0a54893ecd44acc235ea0a52e5331556826577254059a10146bd4928809268d9c846c9446ce646cd948ada467542c5ca2aad0692643fa56a646aed015e8a2a828d1314a5231736546859c6e8297ab44c92a46aee0a11b4be2aad2f42e4959e89525ea9a657a1335346bd44e53d578d24e49ca7b231124cc5572fd648334ee4158f3342c4c91a15264b1d2a5cd2d171317e899928bd97d4e3a6b)
(br 100
(k 8 11 0x2e56712e56c8aae55e6b22a63a6c23a9b4a91a5293a13b2f2473d0a58ec151f2524a1673d7a8266bb2f4f62a27a93a7c22a855ea7a9782c6c1155792e6b0ae3f8c53390554d034b98e9b9789793f1508aa7a7b4b93f058d8415667b15e6b2ac27e669084f99d173f90163a6e4aad1764855e31d5682844c152e09d8ecbd3d0979ec164627a97a5c2acd2579728f0ce4152154d2e25e2e2b58e9b8a9652cb211534b88ba7c7b9dc1566fd)
(br 94
(k 8 13 0x2ec9e9ac859769504999c91358933dd3622af725d7605f49aec20a90d6d2e6b05cc551d9b9ee4ba6d5b2f08f07766a7e6611d46a3cfe13f1d07aa6d3e950bb9abdc2b71d27d564a4a492b355db34559364a57705ab846aec4b9ac8e87f569760e29b9fd3e9b97b04122bf24e5ca3c1499ac9d1e4da7d4a242994f4479764fcd44049f3bc15664d494c158249e2a3d5150c13a9224e5762553f3512122b495697648529809494fc152f1b26218295a8897c75210bb4acc6f223c9f15e46d3e11d9ba6cce1acbf4bd4c989de322542ed1e3bc8c35a420ef5b66a5c8599ab39c88ca0a8aab4305154da7cbb2422fd669118259b344893f31090a5d764553e69a4856c542fc9723cd64d9229d06b4b8ad8aa4d72fd)
(k 9 13 0x4749196662a345d86d62854d5c7f19d1b0533423d764758e1766718f054693a66a641724aa6459ca5ea2533d2358a4d4b36684c91a2659a974544bace0b1b0999288db3466c9652172753344792e63a55258e863c8cb32828a89759c6e0aad23a4a54117625e0228299c963a8d0714d972ad82855d3a3f9dc48eae4d636971259489951480ca4928755cd060a0ce8d0be5c9d66a40c81a4d018ea3d9ac112a304b3668cd9c8774f4cd08f5d98e954c89108f46aed7222e9531cb91664cd2ecd8e88d27c629a427cee4ba2419c9731d1a3ba6411ebb2b52e48cceb982bf46391d5f8358c74dc7572274cd17f1d09f4693a2fe3a1acab66a3e4a2fc5fb346297e2fd9a6718a274cd5f8cd59a442757e66847966cd82a7e3612e478c75f93a23d9a7509b63835b1d2624c972068f14b2e5263da16bf3ac74828bf4e917213058e90b16d9a9f6086b25e13663cbd731517233431d36f71ee26cb363a3653251269c83f92e63a6e5e42d9b1d0972bce29098e5986394531d36712ce122cd3212e6b2429b5cc155aa5)))))
(br 98
(br 139
(k 8 12 0x30419d3ed53f40faa958992052a253f1533e2220c4c52252a7daa2329f166c97ea8c222f34f8fd14a296aba94c6d54187e9bc4bb549f59aec91a220ad27ca75728d82192b127dfa14c7bcc466b05e612f3b59aac569052c48a95182cce2212137d4d3b0c9998979d94daa0b14bcec998215929f9d99dfa266fd266d533c4eb04609ab310bb27cad60929252c97e901325ab23ab867d2c5e9626acec5e8b3588c72f54aad24a15ca59bdab010a595d9e3f4dec9518c14c45f9ef3313e5194127d625249d7bc8de69b)
(br 132
(k 8 13 0x294b11ee8dc1419aa52c48299a9f9dc446784f9b44049f51a341ed4658ab67625e0ad513626d49568b345411eb32b693058d818d673d19e33cb382858ab4bb14641a7e2b498890b20c9b0f2b316625c51b3cb3858b34d8f725cb35dd25aabd020cb3aecee4a20c9b1664d8b35890555c955a08992ac415b3b26e4b2915b056088593645692ad88856c149b059d249b5684a906a31ed2f1465f8579eccf4193659c96bb3b25e1d65b0b6ab1c2ed064d8bb177051925d863c8d56ad9284796255e533d1225995b058d8968ad98c158209b97d14a59ee5f9051d52a26e5f2d24667c95ab03)
(k 9 15 0x13d236799fac927a8a921648bd40c9f0b33d936772425ea5c1fb3b3db1e32d52623cc528b358bf572263030977e8b36ac85920b31c68e1dd5b1b13626e06f313b23cf63248f166794db5426e064f9661ec9f63bf69305216156bb6083d9014d977196a84d95677152f779cd4456226a8b127c8daacf35489dc444567625d561dc9782c6d661664fc6c28d125c95264c44559052253e54992ad13b598f264b56423049db558e29264a7c4f966c1354f337d04888bb294d50bf66b048a41488982f722260b34b6354c14e880976c13544ebcc588775599e24e3bbcc2f907114f9f552294c912efd3546a9113eaa41ef05568777e9aa0fb15296223541de227d549929f908971111a4eeab0d52b52ebb26e7ba6c26de62ec678eef312e3bc6c679563184bc553f113eaa433cee1e6775586f4dae43dca6418ee19e7725d36c95e9152b4829564db0490a0a54936d54458f330cf829626a8cf5c9924f45b11260a46cd11b449829d088a0a52ab512989113562b210674d9313bb253e4f43b97e4da740f67727d565883da365dafc4fa6d4a1ecb1679f4146a55f87d4f99f2154877047a7cad55bdc15a7b9086a963151626ac868e0af3d947213b8a4a3c3259e4fa8c9e95a7b93cec64a52252b11055589f245622a5ab473b8569924fd264f1b598d52b49f3246793e59993270ce7b8ad59891c14b14a498b24eeab26227ca5355eebb2523cca9c1529326621f4770ad529626a94579bde469b818b12949f0fa54b54fd29294ab45894a5c8b1354fa1aab356cec2b54a0f27d6aa6c8093e294531f52956aad8f25)))
(br 122
(k 9 13 0x33cd527c26c4d992a560852b05723544db255ac706b8884b9ae6a22321568771829f0cf51897d7582c74d833c9fa9a6d92272ad3f51b5caf4549722e4d5909392e52115a28d724dd4d7a15a59ae497b2481b042ce7264b56826f166678a0c0c568eac711d63aac1464dc758ecf6089daec27d772117660c0c3b89f4bacc136c12cc80ab67233e32c76a835976d546d2f17e518ad35976a91825195a176973dd6739111908609ac834047ba029b9a9012ed53335e8ad09b60880ab4b36a9fac728303649f43358219ad55987d35552166a533d7233c2a4b3528b767ae46791b59952d5908569ec5287d6a9929b192ab17215b5d648fb3b638cf19eb9156678ea82863ce54ac1272183391bd362a4f72dd76d51364a99e5db2607252668ca8a26659c467a28c5d9369f25e7ea36bf23ab79882757e668bf26d829f09f7b8cf5c93d13ebf6aacc55c9f858f75d91b336ba1ef3999af66a2dc5f96ea5454cf2cc2ed3e67b344b85ba951533e96244ad12f0127cb38d8cf27d363dc9727c41add76bd050a5d7a25c9b5d8bb23697176a50bb4ba7d7e26caf2ec5daf59e2027725c67ced66d59089b06b5697e3246493ec14dcdc6796e2dd92668b3166cf6aa0c4797e2fcee2edee354c919e64982753348eadeba1231ed7659b54c1182b7a0a54a38f646ea648e5e4bd392de3a1ee33a3c9ca7a14aa196a5cbfa7855d2a97c8cc1a0ae427d826487bd3c67d5d5654e36282c14c44ab3c3551e4fbdcb75dc960699)
(k 9 17 0xc720663ae63aa523a31dfab11628d9e6bd13e5ea063b82ee06cf4b98ed507e9e7038e90b26ca291d52a2a6b5e92d46cfd5145c67b0325ab8c84c76a92f1725ebcc4eccd31d0628b0b26cbb4ab566a2948ea542631d8198eb925e4f9e654c8ac6d0b5baf44f8a52168eb3d7a4d4abc7606cdaea648e91522b1b5e93b31c5899ebd40dab0923a3362279812b1d67d2dfa1e6bb055e5a8367d2d3b6ac5c19f2516e9982864a8cc111d50556b73ce2e24a79a428bc15524958e4d4242979a89a9dd56265174dbcc8289b8ac6d7a0994d972c11624c89927d1760a744f99ecd1322ed3a2644ca74cd90849676a3297573ce2e42c92a16b12171d63b544ed3226eae26de64a5312a684b3d158daf57e09f4c59325064cc64b0507b4f89932662d51256489b6ac54b2a4660a3a5252129333828f32931b8aaf48a88ea2af313f255590535482c8c24ac93cc542c64a52e3a5160ac14d858c95151831d24b0522abd136579314a848a5d7ad55dc5c42c7d5897a4a67256c27299a59eca29330b1233ca6daa2427b132485929b2ae4ac7568cd22e96a6abd11766ce4a0a12135abac5054d97624317051c5e8a90a6509056d156259d4645d9a58caea6643399d93942616d50d53b8d53351235536505535690504eac4a31ecee0faa3449362757e3244d97e33c9d3ba6642d514626457b2642ad0ad90b3677252124169216e192ad3568f2590c6d6701))))
(br 95
(br 128
(k 9 13 0x20b1734468a428bb347aa5245e3a0cd9dc5e0a45d9e26b0945d0547562c10adab499909a25b89d2b4c718ec128460b156213a56a6490c145c98a66b3c4e95a1b43cab58ab19dc9418a56b0c66adc2cd5ab123a99908b11631515a66c74455262c676a7c162e314499ea66adda31b04cd3a9f60899b0c8ca7d8a1329513ecd908ad22ac56384753ecd13ec5688ad17661962c50c18eb362ef315b8a88aa148ac26764ce164d52104ccd4d71d23a1ac9b8accc4d59e908b127e2b3b45de627d5345c23e8e215a249c35adc87a9a2f151266184cd5462b453e30caaa6235a644d8d662b46a64c62e97186266422aa99a9853e3b318bb3c949a284867ced324850909127e7ad1adace36bd092a4e6d476122133b8c93749c8ca4e92ced1b5991513161c6c49c4bcce3a8d899c75318aa6423699a062a4cc59c7459c9e6b09067a2ac34244c8cf61d4e6e45440b0c51c266b195e885c9c2f4f5132a18e8bd8accd8e17a8aa9a2cc5999f6b27699d3516133a69e44c4a15e9a587490bd85867a86761eaad274b10cd3d96667a864a2b49d0f34b845af59ea161c6456c6b28aa6a852e2f53b2862a276f528422cd62d68b50af59e18cbb276a2de66246cb3aaf3b2769f59a66422d625d7b33035dcc51d9c67a866a19ebd2d6a6a84af9bd2c204991774f98c6c4b85b43a66089418895996c9b2b9154c44554298a2c9b7b8af5d8589666d142cd048942690d248a669a2666abd67cee2ed5)
(br 122
(k 9 16 0x12f46d86bd236d112a2e58e284b90f68da9452a0c9f16e8dc75a216f371a24598f2f25e68ced330ada993f1b5ec5425e41a3a99236c35e88e9871b6882dcad266432f3f4689115ecec5e89f68c6e2a14a12e8b6ac844c8998e8aacbc929831d46d4ad11aa2aafd8a8918da223f44bd3e3abd07ea5d1656e369f99a7416ebd1fad1418a5354c71314ca66bd16e52b45221dc8b1314ca530356852b04d10fd444f28caf53e30ca50fd81a6427e367eb4426566d5099c448cb5422e6efd4183f5166887120d33312cd224551b0f238c449aa6244515a4bf53ebd4e8c129e46d4a47583030fa6ab1c464fa28cd5252fd619161f47eb0d4a46d113f43e9175331e2abd036a5f154756e51c8eade3647582475fad13ac2c689159d84cc643e8c7999034cc75821358eccc3454b3b9288b294c718e4fb04cd052cdd3261a66bd8884f95b491038e95b4c4a590a65aaf723285a362cca4b1e82222a918256a22c7998c16890b46c8da227e91b444a94f87944531485292368593f4956ccc485157eb457a03cc844fc6cfb491473d8ad358bd85c65aa56c9722a8c9aa14abd88cdc4a47eaf62a88ccc3a91526e97c657a2b6530b04fd6d5a0bd90a6a1de535ba3c6d86c50d55e84cb3481a42d5206b91154c84cc2dfa2769bc65aa88af50611166a2c28516d52cc8ca2213299ca52785af492c0d22132d52cd03099146c30995ba2e6e2bb378590b26c88a2e66bd8eb3c7e8a940d7242d1b4cc8d8c5286669f1578dc0d82265030b3889034cb34c16788882b5228b4ce4227cb38dd244843ecd52e43859c6e4b1923a42e3227e368184f95759d1c98bdc4fccc4953d5993f1b90a65aabb)
(br 140
(br 155
(k 9 16 0x2f4c517a45d8b111172e91744b548b89922d7a68bf46292d608c5146bd88921186f925aa6c5daa0a14cbe462c5c45af4d17e9d42962217a7cc459a4458a3e433d1dfa9106aa4c49af62a335117b9093446aa6d8a9f062ca62e16249c543154a4bcfd8a9ad7aad18668a2e3452628562294f91f2c17b8a5334d52227e9aabd67c7409347a6d8a2b65218b1130445ab5ef030d54e833a7cd5628d522a4da745e8bd2cc9f6a95ab115a51cad528912b5624f8a38b8bd15ad5848c168b14ae1aa7518a911258a86ac2460b458a9f10384a2ead49862be45899a62c452512e0fa4f3ab559f3b08b5e8d160861af6222f4f91f34b02ba643bb0df2756a92f14a66b04618a29f59a2f58b114f8d52ba4c4b32965a28e2aa2af431545a69ab035691135488cd4d18ec2c8b9a2568d17e835936f711d296c39ab3d7a1ac296c31f57acf6a8a5ab6c308f296b69f06acd6121eea533d86bd0c3a5a770345c5e8a29ef4d52b458af3)
(br 173
(k 9 14 0x26a53433af642d50bdaec442a48aa12bd3455e09f85af45e93f4b17a132bb318a69e6c5222bb4fd5cce216bd3444c91579c852e4548aa430b5b86a97b1542c35525798aac557ab11351ade65eb158f2f0d57ca42848b719a8eb05a32705ecf44467a2433d4969a2f4f39ab153e0f390d3462cc5291626697a3153e1a2c579cd4ee1a35527cf35b854d7aad1f245468cf57a9f938f94d4679114c8970adaea4d7b531a21ab215ea5228416cfa5e99a75162668975ea466a77125629214d410a919ab45253a8d54453212a8acf416d2b355ea7c6aa523466a162ad27c9192ace8f1b1276a84fb564235515a78bd3542f5e619f5711262b1dab3584863c54274cd4fb04b73cda24849098ea50c17c8a92cd9e28a9098f4d528f358b145995749df21b452a747993e5d9f642224b10a527cfac563b5467922355761826aaed3ecd17649daa588c52c58e31499166b1142628bb2c566d590ab64b3b)
(k 9 13 0xd54bc93c0c3f4bba88fd35462a8e8e4446abce6a14b1114679b14cd083628cf4abf652354b73dccf12230cb13555a6b93d2c2665a17b314d42b90e84833be5872d6a83e58617a63a95332d8889f02559a9f96be48ab444ca9b2116e438ce4d5313e428d2a58d07154faf45e93e27d5ac797c2c6a9253553a3552562915314629222c4c518ad541acc948f38a892d54f362a6cae31479a4b290ad929e7154994d15ad525ed185866a6462bcc2958a66b042cd4a58ab49e9032ce1240cf92ccad2427c9674792a2ed55d8b70da98b54a324a910f988a4a1467519dab4719a6088f19daabb09ac257a2f5aaf367cec1ab2d5d8bb09b79bde061e62eccf315fb29a5831e966b09750aee5e4d44d69248490a1d7ad526a6aa920f925cea8b26a19e2a9f5ecbe162065957b311036a90b1ad7b3d4a42ec3567acfa68cf2ce5357262598f3358bd858bd3cd9eb712f16729a492f4a57a16f5962a67af42646767c845d99e3f4bd58be65b478d8d51f26aa744b54a5e8c76ab146698a294b716ebd17aad8a8832b5ab0b0c5335f2335322b56217315036cb58256b149a9f259b354a4849084b98569369a5aabb14a12325304f3628a54a460cd460be59a1231b3cd7a0ab9b6aa83206f310624a6d484d2bb6ab3e774f)))
(k 7 9 0x3e576fd15e509ee26576cd09f7c88db0cf34ca742744ec6df2414f961b1419af33093b1066d8a84da37154cd3a40c2128f2853e2129f1ede73b7b8336133b40c9389fa3c6c1a49d4fb049d93b66a2e8dbcd8aa5))))
(br 89
(br 128
(k 9 15 0x7ba3c1ddaacf08d8299a5697a7a8f5414d5a4adc3dc7f478cd2f422e85a6a34669eb415baac2f4d547aec6687f33daa19ed55e8c14949095767b55373720a2f4f50b126af75e99b0908f19b575eb45823d54122a829397ab456e2f49098eaba65411575899b096a86698eaf3d4688d52c66b5792d6c212bd8a9ea22e853d59a484689fe0a2f45ea8c2f66ab10b18cb3505608465473528acd3d4ad8ada66420ad3fade2f059c88f1fc66adccf05b99f677a95a991469ea4207f56c5d2166b2427c8c936a362921668909dc90add5ab109f23c25521344feb7b3c164a494b5a4b15036ac436b34ab9473592c6416e950ae33cb6a3b39194959b0922aa299a17667d14584ad3fadc4385f678cf2da8ecf170b7b38690d2b113e4396e7912a56b264a0fe5319f1914628d9e5ba2cbb2baa2a6b378b8b115cbb0792b90e3bb3d33216acec1a285668cd345ea3449a9eabd0f53456e344bd9bb36723144aa3a464d19aaf4b3bd4849a2cd608bd4744eecf2111d588a39e8c721ece31c35abc770776789d94d0f6790a6426b274ed375899a0bdabcd49ac8d27b3c25ab0b1259fa9208568ab42659268bd447aba849a2bd0cf92932d59e892a9268d5c234b1928bd68a459a264b72f5490977a89ea5297252775e96ed1829471055eb44414d53d4ee9913268ade431b)
(k 9 14 0x11b09f7cbf48da8e26f032f55a5d81a46e1fced06d5162147378889f2ec5dca5fa09fa3cecbb6ac5c4f866cd636276832ec27d62bd17a2f562ad6ac24244f65593e2ac448d223cfd236a33ea7df2122669ee8f11b4893ea315ead528a3a8c46d0e51ca367a449dab44ec57b793bad9eea3a7d621621ee8f3b146609629f11214aaf3c962ad13d43aedab250bd9099a19a46e7abd5d84fc6cfd628a519ab70bb2de9a4d672bd7b82bca55689f4ec5415ead528f94153e4251b4847e95b0564b1464aec2b56e26cbb4f8ad2de06f792b442de2a19e5bc946ac659a2de0a4445d8d14f99e9918aad19eb719e5db5642133573f4549a2b73548cb342b49aa66321333f8ea4ef78592718292bdc8c88ec95ee90d5c4c921a09579284885f64bdda2b7919211dcb724e3b96f2513e20ac12652e2449f3b96ed18d8d5157270d162911494c96783550f195d89f21c2ed0e8f12531d924fa8c1fccf64ade2b3b1ee19b2567892b3c55bdd6e156f74f9153dd5a1ee8f2dc5b9467e8a30feb792c559221c3264a7e9257ba3d77231763551156923648ad294b711155a52c9a086a85da1dfa952e53230491bf5a30bb387bc7462854b55763559e314668691ed2231daacf1aa2f466a42d543aee320a3648c95b851b258f250fafd8acec0feb78a8d56282e49ea656f1d09fa2d6ec967823cc97e9aa975dc8c335fa475aa3543f652cd1aaa34b85eb04172bb91a52fd19a5db550e0d59e89cca59b3f0a0a528ea567e9915266b456e07d8e8912b653397bc2c3f97a4f8bd132ad17a910bd8598a9f21662b242e532265aa324d56687d132d590aed2e42cc51aa2644a9523f532d59ea42bb4391522a85a6433616d15bc6e9ef5))
(br 155
(br 122
(k 9 14 0x314648d5325164caa44747ec54808ad888cf4fe3a8ab0e9619f1119e80cd516264c327f4b0791aca3619644c8794bc4fa8d873585af46198a7b8c12f48b172990b92b4f2252ad35b0e17031334585ec0454b247ea7e764047eb269622c5b9174b8e91512ab714a4e5015ea3ac123a5e8af64bf616d10c93de223251d688d545466c457a1a2629727b15a6a8c333d7233d7a8b9082dd86a90fa22ab74c986bd19e0a988ae4ad618bd33d6e8b1155bb46962e45c98b211151196ab3d16bd1725e8931fd6ed19d8c53de0618664972324c362aa45b8fa2dcb94cc0c5689f5184fa8c33d42d52b4fa15a9f33c4a972b74581fd42978a166a5c5ba94334a350b3d322b4d51426acf426b114fcbccd61af42bdfa40c1b6528aa1c8a94298a54cd5bb461683182628649f499099bdd3ec35484fbdd0133c3dd16618fd4459eb9048b54fa61b16420ad27d826a986f78185292f3f5931508f5c9831d6886ac046abdc809827e9aacf13b8084fc8d3b8a8f722acfb5a6433e423594608b338c14fc8d037bb0c8a9157e84fc5582d10ad3249f7e8a30cf6ac8447942f78e93d28cf718a5b5432188ccd7a9b)
(k 9 15 0x3e4a38f73da7c4895a42d3e799f47993e3cd7a26a54af5ab090569e66b1ab0b818a327df228c488792455a33d5b799ad7ac30425aaaf19ea3044522bd47b0c849867ba589f0d52955e678f92943dac53f251032b4bd6ac25179d8d510312e67af5ab090bd569aac3858cf15b3dcf69f79a0c889aa27c205aa15d5b3dd7a7d17a3dd3ec3568c327c61af51740c14a679f57a30e06f779a6c54a4a66861d94a6847b363a8aadc0852667e479ac47a2c214999fa6e3a0c351a3c4aa42cf9abcd7a0af92b248e9922846b1428b1173b1929b6ac844ee4a3262a6a92515e50b5537170c3b28f330c1ac8f79a563a2966b8a8b123b0b1328f0b12652e479ac0ab3d8c85f0ae972124c9b63a2662a9b6aaf55a13f3b13ead09f9aa328bbcc2329f5795a29b195eb5454919212d55ea3c2c4c35491922a8cb557a35642494b5946d53ce2e9b62c045c97a4545297ac5064ced3e57c955a232c542cc92f5fa14ab91ee66b0c80af44653ec57982f66252d3b50c541659b0123a8a9fb0b5b8f327a4f4cd8c9ee3f4bd8aa7c4557b0122a8188aa4cc59e884a4d9a7b81fb4b8a8ad66a4c3354a79b14f78c88ed2c56bdc3ccaf8eb36027b0a14ecbd8a8bd7b83250aad16ecd0cd8ea2abd80a2c608c1628958ea2a7ec2d1e4a50108f4a54af713a80c7415ec9928a5608f72e4509eec315ec956c5445592fd04fc55263cdee1eec13ce02bd14a64815f2164c955a27d82325fa14b2545c4f97a295262f5ef1979b1536d1))
(k 9 15 0x6b18e494c13562ecf1aa609faada7c90a064857a2f58e25c6ab1cd67bab445c60a1d3e2b48bbf57a45c5ea5c876aaec3b9ee21d3e1dcf75e8773de063de2ef30c54f84f8a964b14ee13e2a59279b1481aed0e3152913f158b8fd2b44152156b158e081c155ac30618f703568c530de6a57b8c322ebd13e2f55a14a5eab4f335b1425d863153e45c90a5c7ea1d7abb1e64bcf35ebde32d10c12162e68863aacc113a23d1a132c796867c5cd142ae60a11e344fb050c18282060a7f1ad933113e45c98b1d92852855a31c63a85aa12548467992305627d30cee304f3192305627d9faa424ac92b4ab3bb44588549de0a1dcd5908f335482b050e9f182679aac713e6a8f32b4c1236d51aa85a48b104fd24a6d5508a313ead13558b044f99e33ca6d59dc5d8a4642b60b1726a8ea2a3460ac11ee389190a236a66420d315485091099ac658ad5091b3cee7ba2ef30da3143160a6d3044858acf3b89f4fd0e0ada99ab3d41456c852e0d3214751519f058bc6d7b01)))))))
(br 123
(br 101
(br 121
(k 9 13 0x81b543452ebd21a15b056887ccac82c7d8a0a92ee430512154c55aa9b21a40c4ccad2e11f0d7c895a4281c05aa0994acacf923f03053a55630d11595a06d51334ac81c7e0212f45a3e320a94b9827ccce1abd4dc744ec7f4bc2c656c98685361ab121ac910d64b455a44495be486892975113fac45488724454a3e1ac96290314f558a69f56225e6f56b1c3791e1cd8ea912b5586f23d52f924e11e5fcad8f016a89985f8c947c56564564f01050a5e5e2857e1374be6a970c72569b97c551f1908f2fe6622a255f2bf958a12b43066e9b126c70fe48a5c7ca2a54a3e5f0d5ec248892b16f0331e3a4652b47c8f3e57a40cbd156f9222589f325628bf23c95a430113317f2144863cbc378be47ccdf3251a21a34528268c852e40d2116ea915a46b4662345831f828a0c7c47a4af925e1333b2b7418fc843e69e4b89512a9910949af57e264498debd13ac947cac2fc5ea3e5623e5ec78a895a6eb7a3c589371f228a934bcac49ccd7abf0549bd1e1226f4b9623e48f31c215a2974988f266459a228ad156a5d932f256325a260826e77418ac7e1ab911d80898c0cd192840582bd0ad2de0ad111e15d7e23d565b983038f8476668fadc1f4b999a124ada24dd2f1a32bb4af440cc48f895ccc7f5e81f536499fd62c125e26c8f4ad562567f58be61acd)
(br 133
(k 9 15 0x55b24bd8684c6670d22a5ea0ad15c8d513386ae63a1375ec661221ac903eaad92c52ae9692b8a932435152bac53eaf45598e4f5f2d5898b923a1d656c11a2b710954895aa4c798b5449cee2ae560914cd1d66c9282a6851952c12cc9ba8f153e8abb054d45532455a2bd7a893b4484c643543ba32bd84c4c5e854b54c92769baf6122cd034c92722abd166c968bd6de8f0b35e84a5f2cd13d28443b15f2d525659c74648ad325661fc6f1626a87d5ea1e5715898ad0ad53562c516ecd0b93444089118259a1e6a5bc251ebd8c875475290ad8188f252989bd52d508f5487f599291662cd2b3ea3d5623c7d15795aa4d140cdec903eaac94accfe06716d927d1020fab3649ed1e25c4ad1e3eb051507f959279aacd0ebd08aca427cc5a213994b4566b77ad3c05b91e6d5494ef5648d1056a5d7a1b4a929d924c56ef5818ad2f456c342a4ad6a8ad5ebd58e3350d10509d68c357225ca918aa77ab240fa7317d2e4790e142cd22af5135455422851f0949af4d595cbc819f2688d14359a4356207d2663a95da42dc95a4d7251c95a4cfb153e4899f28a9470fb157ac446888f8c8569227d3461a1331d16e9113224cfaad7ad357a09998b1c98942f918e4a51d40d2e98bd5aabf)
(br 91
(k 8 12 0x23f012272123f030934ac344be1a81bd431e3a8a898a5e8fb1e1223b2111256a3ac7898f54951347e06d5084ae62a2e4bd334d5898cd8c863ab4d511f59b364a44c2fd5b4529d2586886a3d2f2428698e57d67137ac443d53109d98c365e33463966b98f8495a263a3c90cc4908b9335a223ab963c7c3d4b9a68d198c367608b86912434c711ad198ae417e8b868434f6ad68b36664950d4c48686495a512a57f98cbc2e456b36631f81c145c9aa8c9152c61a2e4d54646485e97e3b0d998476bea797ebd14249450cf522d52629c931a38bf8eb3626f9)
(k 9 16 0x40462cad0d25660a2a88af45c94658b24455624557ad516295a1a25664b1429f15ac92b324fabd35626f9088a328f2fe662f454c14f9058a4eb982afe561830d47c959828a8c13d42b62b1f88af4869314563ec905fc1509a6895a428fc1509988bf17a4758f1f8ab542845eac57ef99da4c628a731e3e19ac18688ca56c51369598e5392b4245388b4da56cd43c35f2434455272b21abb0977a88f85f95a5d26ad13d0a4a4e12ad608bb2b62a15b333061a334c58c856b05157ac4450a321371117688a1c959bc4897611e26e6f098e826cfe47c26569386be57a1731512b18a56c0cd184868c55731f15a2a4b13452217a56c2417a5f3e4979595a3e5a2b94990912a45a5668ae50f0d1a22f51621a81a5d5a40c95a4c95a3d524348753bd5922a4c74245e98e84c54958894558e2edf32512131d0998bd4589033e5767aa1dab2f2663542f4c535592f98991314ef51018ea5689b5431c7ac841f58f259987d4c44b9128a88992b1657052768ca56354cd12b0fb2164b1626f9a788ea227c83e9931111d4dbe61b3311d3e9aa7cc4c18f1d0f528f2563c148ebe6663d42f4fa988f54951562967053e65631d1d23a508fa669aa4ad8af989d3cfe17b3344c6a83d69f1d82cac3d5136ac0c257051ea95b55528692b5e88e993130c537cadf33b478bd2a69da54ad0ad639158eb546292b0fe4bb24fa4483c9cd5a5c859cacad6685cb25310c937af4c71529098f259dc145497a2f4c76096618f3b8ac463eab))))
(br 122
(br 106
(br 137
(k 8 12 0x2acb716e8f0b723cbf8192d11f4d1865bab58ea523e479865b85d9922856e61cfcf63246498eab1033e84f98542c315223f0394add4a1565bc7c5ba3c40d2b4feb20b73ab1e72a160c741133b23ac1638bf1529f9081f4f65d9414cc44c96769f1525388f45adcc39fc443051e14a60a3c30e5a8ecfd523053f5e821d4a60a3cbf062a2cc396a3b3f63c2c539860bb479b4919282a5568f0fa50836b051e2828f29d0962a7e562dc116a1314be4da7c889014c86f1e499a092b84a3d7a29c314a126d7a7f0ab2ecbd3e89b2dcc35085f14ea962a7e4323)
(br 143
(k 8 14 0x2769f0d6bd19256c4f956795e9f43058e27eb731d53250bb2ad3e2ad8ea70c53d8c54d9765b827cad3d97627c94c8d373f5e89f3145693ebd2dcbb908326769f2dc549933123a64b058e1829f14553c8c4993e4a4c953cbe570518e23a9f2dea62acb72f46493f4ca7292a7e761565d939959350c1accfd369f252245339c88f07f4fa6d32bd91c0415d98ab73b638a727d3b0954794e2444dd5d3f2306f4d8a931d4e14e4b11a9b4fcbe57090c15596e09f60a6e5e2acbb23c559ac558914f89f4c85ea54a0c052537a6e4703)
(k 9 14 0x4458242d8631c88a16c356890c458a2f422d526397b110cf24f3b277235e98f0927691c0c116c55489915b095e88763c2d1e31c67af419e4faf647091822b4cf6381f59f33247095e85e9fccf27d871102b4fec310962a7e47034dcdc97911638638c7316430542420a55a7eb7119983e91e4dd8b092a427eb65d898aee0a80c8646252c92ec2b4924c4da0dead489312863b3f23ac785a9c9d9422762f9369f17ac3999212b66392919eb5a0498a6643338284ee6b278489f2f42859e63856b0ccf5e909136ad9e53f338889dc9c5294f4ed9f211259f81ad4a50b3e9f1d8192916910699a7c744d549848ad94833e9e9ba663abd052ab6528eb1e16bf0de24ca7aad1e182993253e17aa1678a509b4fc8ccf0c74f89f17b2f4d89f33d421699199ebd13236b0467b1d1f1d81817a6f91a3c3a9122f4bb91a7c5ecbc5d97acf09f2aca990b144792355847aad234bcde4953ead13e31cc13165e1bc324fa1925f4798a9f91a9e0a1569da468f1126291e2feaba6c62a9cb3862a6eae8f91a7c6097a628295369f23d5a31cc13154f2f18e5e8ab2958acf848c7142cf05f2a495152c95688b42484aa58a265095e8ad63a3c5597660837aecc110ec554837cfd2f63a9e172b)))
(br 136
(br 94
(k 8 13 0x33c1f67e5264f0b13d5c90919e4f9f69233eb723084cee92ad89dc75292932785947027542c313f50b3e3b5b99afc5061619f275051642d354c8a92b4b9848cf1099da7c33c4ca129f93c2c5093e1ec8b56b0d7e22cc727c4fa1233c9f61c8c4f87f23c3a8a53098a47a7e461869f21a47c759f334dcdc09f4dced239c9921764dc8c4787b5f9373b4c82feb62f9ecab126558549c4612653e9b9984d2a6b984c7c07d47d048f8ad26c84accfe525090eb5d479ee460a33e9fc8f55859a1c7f0a9459322bb3f3ea3c519290a93a94948d1d1d3dafe162ccac8a9aea3c48afc3f97e47a65095b87908f62b244797e639368b1362951e15275192c53e83b97e79324c33326617ea12cc9b908b32fc9b3093a99123a4c253e0a15d87f56cfc4fc3b8a6615098a0ff234da7c22d5a4fafd8713)
(k 9 14 0x27c2cca7a9a464ed234fc7c8698e43492b1e265f85d9b44fc354e27c4ccf50d4744ca7566424a70869533f8997e8b08b89b1c4788ea2d0b9f93952cab8facd7229c539724e91a40822e7f25216a748acd9ab70a56389b4f84d91d52b1d722670d2169990b4cd9a62a7d7e2451d42c1432566925424995cc8d66cf0a99fa5e25f0d21acd26691a5ec54f91d2b4315528698f2f10d6090d5c98a4355a7f17231486ae506cf086a84c585887284cd14d42b154e33d234da7e6e4d52910d8e95b335f84761a2b58e474c516e4f54cfc90a1abf054cfd428699a4858a9f89b0c2ad0b538c323e47ccc21c41a7c8f99986c505d93d576166d24485917339fa9d520834fab4c309f3ec7c27c8f4589f3e9871313f27e262169f9384fd6e5e2dcab8fa9e1a23e22d1ea51868f89f424c389ab485a268fa9d8e33d29293271671412f9f423cfaa7a4c8c91c7c4f9278689f1ec8f9fc4d66c9))
(br 130
(k 9 15 0xa7a0652cc98694f56c23cb348c2da32710913eadb456723031c9f61ccd2724e30c51b24b7a7c2d23539270cf9388f1fc4a4fe4354919d22b70b72f87d67a8e9f0b1465756e212b7b3c8d6624c2468f46aac3f8ab478c937c2c48d92998a584a7e57390b7216c923a17254c356e48c63c745696f0d64d6d4e11ebd12627c9364ab65604cab4f64993e9b0ad49863ab4f611f3b4fb241ad7253881b25a2b78fcbc999463249f2fc36946b385842d92a7868266a99f852b0cc92de1a49d675b13240c295865596f0d5390d31d03478b759d3e3a19a62a7cd10d14f88f27c7fb3ace462469b2cc9189385a3c53849c750b47b248e9665384cd348ed5c29cb985d3d1eab101266c947891dfc2d98e8f9c93131454c3410c5f8590914e8096e468faba7c2b31d4d8c7255722e612cf0cf2e51e4d82f99b7953cbe561bc91a7c5dd4e13f3591aac4c646b70d62b430a7d365b8a764cbe3ec111e27f1f5b98640d2b9188f91e9511ea931d4a04ea2e0663a3d9e246cf13f8191d91add6615ac333c5fadc2dd4e5697e9f2460d3236789d22481a456eb36684c49b619b413aa76191f4fcd491acc9d8ad14666c717e2fc9dda4b647c5fda456c24da4ed8f0311e2cc8f4f88ea549f67cad822fc91acc9d93b5dc7c4c54e5fb0da325)
(br 133
(k 9 15 0x23d0d21a0752457a8b31d1eb93448699a49d2929f3168a9c1171d8699a2644c68ea56889910935c9d295eafc6697a2f498a5ad1a382457b092655a2449929e9fae63ab318e40c25cde3f855a2d1f0d26e95a269f0feb314e5991347b1d9212e3f87d0f25f4fc4c53cfeb329a425279b87ba784c9448c8758e9f6268f5e831c9f6499e294cf5ecdc2961a6884fc359227c3f91e295234f9f57b1303ec4d4f5e94f67acd462328ecfc5294d4a5a34f1a22f8a73464e50442a134d4642fa7f291725ec769eb31a26388ed3e1a2148e9fc96a4496b1e7f135bce45e88f9ba2627ac911ebd43412a8f5e99f359585e92b67cd6321fc9f095a559e4fa0c9f8ab2650d4fa9c9b8c7898cf95a3c5e88f4cace3a27cd1084a7cc75ea3c5b956818c94a9a2193374f98ea70a523e6a29c2ad5a8f648688fb5753cab5ecac4a9a20fa7f23d7a2f4a0c3486c753e13e47c758f1307d2659253c688c93e9fd7ab39c8d12cc4354e5fa942657e4354e1a49959c74344c727e260fa4761b3f13786a7d4ec313e14ac727d1e204849329f5fb3c5689cc4d093451e11e7d09f89a6566bda6b0427d864a5920c79c8534f87d2650956af433d164f98ec9478ad1329f182cf094ab5921a25f1a27119e952e57a8f95868850a1ac14f98f390c7a693294ab4819a256e1ab721a3453f263034ad324f4cd20663a56ad94b254f2f)
(k 9 13 0x13ead0a38990d97a6cbf12f818b789891a8cb717a4ca072f50889a8c53626b715b5395b4dcbe1ab910326656e5f0d5390125f0d9b93f0c7272bd2a67ea12730d89b042fa0223c56d6eb326e8f8a795cbe2a4bcd12b6b31163451f3727297a771f08f4f8186ae9f60a5f2b848359673f22a84b044f90959855d3f095e91f13ea368ce6264ecad40c31e0628e1b1310359a3e116b340d0d89adc435139998648c819033ea1ac32dc47e0663a1aab5383e94eab2dd66c125647e061861a2f4c740c61c35724ac95b1c95c0c0d76160a9b0d53cbe3ac9182212306029b5e884a6cb94944d92f8aa4a19a9f136bd84b06562dc6495b5e96f0911a66c956617f032cc84b245989b979092fd6ebd94939095a6e5e9917eb708d2a2ae8d295958a522e064acbd256b325f034c96eb916e53d66c90a16393b868ab4cc406ae990998cc946389531d1e86ae6562670d22a99a4b2b4d826677035fb063acf)))))
(br 104
(br 121
(br 143
(k 7 11 0xbd08d2b46291a56a7e0a9b0bd04bab68ac9868c92dc1ad2e64926ad0ad9ad2ebd1265ba360ab905c9ac3485c97d1a4fcac2349f2d846cc5455ca6c4693e3d97e2572f2349f4dcee0a2b32b25e9b1723d8b95f87b1a48d27cb94dcee1aa5094a3d762f4a54d8b74a4bd808c117260af417c711aeb2a58686b2b435a94529722e51a9b10117d76112529825b4da7e0acd)
(k 9 14 0x9d52826ceb379aa3c35a129aafc48e1226cbf9ac043e61224e8f2fd4a2946094b099acac0bf96a961609f2fe5aa53241f29b4f97ebd8489ac26020a72fd86f91364797ebd17a26c959390f6ad9ba3c4dc83a6afe5aa58cb1414b2d5f8295264fafe1617ea509f23d7a5fcd61217e95c5e02cd0c394829cbf84be445d037cb0d8a26c98afd096686287f27d0623c7f27d36538c5958b3b352b5fc24478c54d845c38d15f2c55389dbe57f0352c94097a969ea709f30e66bf928cd0de4797eb90c55495a12ead5cb2448536304bf3161266a7c5384d94f316089712f98a9d726384f91a85b1ca294581ae51e23d0313f2d6284fc844f8832593b49c2d7ea51365f8bf21290a6d3ebd95c14818fe4ec3f8b947ccc9691681cbc3fc5d4a5e850cbc45d4a22ea550a074f539093344b66ac33244bc9f48536bd13b458878585b1425e9eeb642d4e1161867badcbc4fcec4793f0b41890a072f09e2f8b69f4da966e30c2e59b051254b62ef91334ed374b9f2bd26e29a7b0f66193e9b9992d3e499a6e2e4cd3f1873726a40e334f858419734d1727cc9676a55f8c51f30933456849ab572c912e2e57e13ec113ef912eb94daf45c89d3153e23453d0e378c13fbe43e66ead8871bd732f0e2304be9f4d860972850935a55997c0d4e14d81a76c7159818acc2c8d96b1484af42175981897b1d459dae51e5342d85f26cc29f05c97485aca9e12c832e6770b24a4d5252e8a8cd449d1582f95fa96570d))
(br 91
(k 8 13 0x11f0d7132268fc5444e5a8aa4a03fa0d0aa52b4c9869132fe7619a2f61a92c4d771703d97c6b2727f27cbf898bf2cc2549ca965b13668a52f45686b5ec4e2a13989af42e69a17b4f29c5ec4e72a586c2c167259697a4bc42d34a28bd9c84893e85a6c4d9a13e8512d45e72a5226bd86be456cadc350142a060cd1ec9f9dc957e24681c956611abb048d7252ab4d63d8cd5da772506b528649ad7214ebb66cbe3f05)
(k 9 15 0xc51772f0bf4a9134e84694242c249b62c941424db150d8982cd1b2b10a44c9dc951ac514242c36120c5abc15191662158b1310b0d66b0442d1786895a1ab99785191eb9091cb5174facc4ad2609d4fa3ca39d8a38bafe4a44c9aa2a0bf27eaecd82cac22ec54689340d3b2525e24cbf9d8a355e2e2af171364191e13b255fced3f0d60a9444c7f4352e29486a6d3e0a595a1a8f14a9f8584693f1311337a6c8b886a7e26f91660c5488c53e85f52a7e270b5184bae485a3e20b09334b995a3c8690327d178f81657315173050b98a88aa4c9f82ab6569b978435052570b4787cc3536a50b3858b3095cbd173fa6c9a0f942c3aa7d1f2b20b1f4a8b30954fa6e030909f8f90d4151e4350509f8f89f9590580c5d3645d0b21682a029f59b34438bb8b8a32ec7f858b34550d42c86c5d3f1360af48a8a5176cd17f0592817e9f7c8bf82c94528a53e58a052c2d3f135ece54629452a6c2fa4a26d4b131154354e2f4c513e3f8bd86a96270b22e21ac79784994a216472553c155a13f0b21a4bd038b90182a6c56892a62ad8289aa64a53e42ee0b254059a20b0386a9c26eae334a592a1a4561614a4fb35f217c7f14286a7d7b1360b0c8f88ba164f92a52a8e2644c4f9871725b0b10b09d9c53e8584c4df3b8bcb626a36284b8fea507f52c2c27d1f8b861b143fa9616a38688f206a70bd17ab98a847ae60a4144f853cc52624e2a22a9386a9412f0549ae55b2b15a1ec414b6a71154154f569ad4a22a935cc7e5ec9)))
(br 98
(br 137
(br 136
(k 8 14 0xa5354c91094797f0b0f93f8d51665495ac90912a4fa84af51e2c47cb544255a48af57e7b17a649254f5aa4cd253d84daf4d53f8d5212bd3251e8714e25ca78f9390896aab4fe28e7510384aecc91095e992ad47aac176872f844ab4fe45cbd11614d45af4f6ad5fb0c2243d97ebd0faad2468b9f36d232a488bd25197cb368a02fa259321136a59660a8a2cbead26e471709b8b85eafe126484ecab51c5d137909fab4a38bc665a246bd171326673f40c4e4a96a8a117d8629cc3244569562b57a7d64c84544a730e4629c9b30c7d908c399be67a27f2d1525f8c94b4bf30ccc85a9c266f9298ab17f3b51c5c4fc2d74542c9ca62fd46c3868ad26d092068b9092447da4a2456aa40bea99191926d4a2ac9fa9b1744b0c3494a3e85294d4ddc4aa2747d29a8528d86a3be64a9f)
(k 9 13 0x2f84da7d4a1667f25c2fa7d7a25c86a7d9206f96a3e4ed3ec90a5378fe8f856cecb34faf5462964a60c5c5899218e8f5e8b132424632bd4f89f0c73790d10b4d4fac42153ec903e97d3e424409927d47af55a4550d60c2c192bd2ad1e2245ecf53e2fc5f90a9f0bf17ea515250c8c4690a50d1d3e2952355a3e4a1fcbf21a4367210f1792a9426d2b3f8cd1f4a529a750cf392ed1eab27a4ae1a45c40a9e9a4f4204a38bc367251c2fd424ee06a592a7d82f90ab478a790855a3d52084a1492a851f2b143214f94d0b69f26cab6384793e3e855cdea94dd045655a17d3ec309f4d8ad2a49147c257a4b49faa4a793f2954e5fc8421d1e5357ec70be4251e1ed095faf61604dd5e47092af31272648c998851a6e461934114f6389f1367fab84f92b5753d473952cb4a3a626084b52a1fcc728ebb392a54a4aca4ab4ab9469b91c9448936518a72029b28cd2304a59c90318e3f97e0b6534f9472d4485f0a7939466f17a9f5494f17ca714e15b3b2fa7d934d8b8c71fc988a526e4a8f2fc8a92b19331a6853a6cc31f67a851564f64230c9c8bf23c9f9da964b0322a26c9d9288730e7aa108f9588f5d89b4f44d986a14faf5f2d5))
(br 143
(k 9 13 0xa309b2e6662e62e15a5dc5613112764255a28309608b1967093d8b9424939721ee13115e8cd0e3092e426a52a3e7615b094ec5255a47a6e472514e4788bc255a292cd14e598e3094fc4557050a528e2e28cbb2127b97845e76a50a755ae48bc2622c924a829011564f86f1a553051564f9029c8959bd53174d84ce7692c4429d931752853aad1111e4453f3b0bd5d8bd4dcbc0ad9db1d03478bd0f65da453b1ccee27ca717a16e7655a3e5616c5693e55b1c27c6f3a95682c0c9baf53723246649318289f8a8bb4884a85baea9c12e565da76835282554a28e465b4dc5e12d50496769f088a4b5b3d9568f26a8b911435259dafc8c92a20495559035da9d4a2ec53e82ab08d5d86d55a9d722ec4967610544c95769f1822e4a547aad9a2f458858a0a88a7323272c126a82a253ecd26a254812a60a11b350892dc153e27c40c5ca96acc481898c145c8b930c366627ca992898ab27f27e2e53a9536f3)
(br 128
(k 8 14 0x26c23e6ac1163253242f4c9568b12fc9b60c5ca7845d2366ac4bd30d5a48c58cee4a0a9a7a6cb160c14828bf8b923091d24d3174d9232065fc5d8617b3702b6765ea3d3e1568f26d9f2b06f33d362f49f07726d625eb3e562b4bd5fc5e12d52328185897c4d5316a9627f8b85098298c5d4e207250bd3b93735434589355ec666e2ac9b1aaa70cd5594e2f460ac5367f20a20466972849b51a2aca92e59222ab908d8ac257a17b096aa3c9f82f51f23454c1848b13059a2449f9b49fb05369f162334918bdaca6b094f8469aa58d3c58c94869595e9aa9ac2536cf9589f3545692b2449b5892b4557b093348bb0d7ef3)
(br 134
(k 9 16 0xb995b3c27ca59dbe49da5e2962e8582957f3b4bd3e0cf9dc5c5e8bd5c98617ab352c2e724ec2f64e96c2d1714e5ecbd92a317a648539bcbd14ecd1174f9665f94e6497aa51035397ec3858bd26c8ba4a496064b57aa50779c8a749556cd052c0d4e5fb0e0aad0a76684d4a55f8a595c5d9e2fc4796252cac2accf92c0e0a11766a1224abf9da7c97aec13f176689f848a55087f1bc831dc54a3c52afe772b7cb044957e22d1719255a9d7223c42d1e9f33c8bacc4954abf042d1ea54f956a79385390b45d66b11764cca745d3ef90bf45c5fccd3ecf6682b53f274bc3fa5e20c9b4f99f371462955abf61c440f93791e6794aa946482a6b2d998bd22d039788528c7f8b861aac4fa6c618a550cbc4d6322865e29458993498ba074f53864a1252a8c56a122770952a7c67888a953ec30a55c8a7a76a545854be4bd324a584a3c2131919e4fc945889f52cb4c22f4a525a54a7cb5a76cf458cf27c3f8a54fd6d6b61a6c26e4a3e4b11164da7c42e0688a9632a79b8c313e5296261c94106a7a964b3b14a30ca59689fb0e6a30ca598c5c1069f6694f4ed4a1ac88a0d861868b8b192a23674dccc538bd276a5848a687b88d2c35dac28cee445070b61cdd7e27e67a0c9529c9a8a74ec2ea85f219f595884dbe4cf5e9930911e3795929aaca6d9e23ca764ae45093e3e5561069f0fe4f99e9b58b349d8ac8d2588c17c9fc2da7c5e982cf4d842552426b3030de4d612bd109accb454854a6e1245ced1e26b0913b479829522e4ee128309f3e677255f89aa9a5357e2174f1c6b30353a9656f3)
(k 8 13 0x4257aa3256c11826197b17081b054a4b43369aad053c0d9ac158842567392b57b0b0cf49cc39285599eb908ba7d0a4d427d4f4d81b3582f909f818bf0bea7619034554d1064d97f2d589152133517e4cd4f4de6a8b856afc4f90985a3e572d14f1873724f25a684f9873708f29e166199f4f9ac0d4a1374fc0c49606a50a5978de206a54799eb91334d94e4f99e207375fb0df202946f8ad3d7222a52a54b924652a6b3784a3c679864bc48e6e9f26ecf84a6c9b93514a954de12bf5ebcc7c97a17a7ca3cf367851d9e79c964e16245ca714eb14fbe47c89f5f89159b3d9a4bc798bd3cd369f26a2f4a93d946cf15a9787ca14ad4fa9c938971ecada8e8e45cbd568999033e66f4579afd8711)))))
(br 128
(br 106
(k 9 15 0x6f8eaf44ee3b032624b8be2f4df1718e3ccc31e640cbd91a6cfe47491a6d3e18e26d3f232062f63af347cdc6498e498de142cd0f2989429b4f8932ac2f4c9559094fcec6497af305ea64c98e99a2f6132347cac5ba2e9184fc8d0304c9fe46bd3e917988bd156c72dc30e4617e2e9f508b717a81c742657a2f6132347c4c24a955ba0a213538e8b727c8aaf67623abd324cd79863a6d3309b63c9423d3e26e062ac8f156524f69b6397b09918b7098c76267d1765ba441bd2e4fb342f477234a391a6e2f1f22652c9893f2b8b8afa7e9ec4e460de26ccd4fb04b703ec8e268eb1d0a3cc79cad2645c91a2f1318248d9b2b50834aec3ce564248ec4c60a6c6496ecd8ba54336563355642513112cd5d8919e6bb24679885212958e99ac14da7c95891a7d3655b1e3ea713b5897a16f2928ef32631709f95a068bced5a2425ec145697b1722e45d5a5357b091165362f1323e04fa663e22d433f3d86b23e8baed2e22f291178f84ea7e7699989032f4a167c7522025a65098ea7cab93e5e8bd51c5c45d022568bcc52a4c51d2842863b3d4f9095ebcc12a5ea663a848a18bb3d3633c84bcc8ea129f0a194a12bd16e304cf8e837c9456c25e7031471436b4f91f285314083f8b645ced6f176692108b50c5c3588bb3d1550af450c0d86bf)
(br 121
(k 9 13 0x7f19a9f23a6499a8f08ec54c94793e23d2212eb107758a0a9f66cac6193e21a7f27d621627f20a9f60823d5227c8f4cc744792b8ac257a9b0b120a9f132bd4d8948815bc74c91173bac48e92582a7d9b1f0979593618eb12f495b24b7a784ee9e4354f5ecacde23a8299a5ecac4144c90abd95a6d9e4ad0d10d4766e4351d23a67c1446a3b1595af44357a53e3b03478216830d0bd4292b1d2831515d9fa8aa0c1447541254bd35adc8e9528191d16f053261a27e91c75054557a8f8fae430495a3ec98694949c5ccac5cc7e0a1728524c4ae1a53e3b030b18e8b11531d5cc7d5aa715a162954d80eead214a0a561ab122a12eb1264b724d5a206b72c4994ac7486a422c656132958fc157245c9da64488cf54a2e454cf4ca6c4ed2b8a842a648f88f959be3ab915b4ed2b4b827e6b2b678399372b8ac249b90599b0d7a45c8192a1224a942694f917424b730d031d04fccd2b86c142e5098ea3e8baf59abf)
(k 8 13 0x474c122a9290318e81b063aad0c1818b7305258bb3408f2de4ab98e824d4259903156599a5731d12a4757ec108ea5566b766b3c599134748ea7445c818ee49c752acd09548c4ae8b1766acd8245ca2c344283789f23e938bb352b1d10a81a2a20731435158b86545440952858ed355ac912323d7245d7e45c8bc4d6609ac2567231669ac5e7212b8ac5c454fa4d9871d0b748e1212b1d4542127f95cd62eb360af419b335f96630cb315b5984093e59c5c8b8b127e570d56b348b94e5988d06f86ac48ba46bd95ae6720bf9dadc24e2e23d5647d6e61a24958c78fc8cb311a5b9234ad0acf0b78b8c32c4cf276b78694723f232dd66cd92826d8e86a468b845ca74fb3466ac42a572cf95d5c4f97253cb127d362dd7f3b0cd59af411aab9282b5929f2f52566855a76b75cc7d8305)))
(br 95
(br 134
(k 9 15 0x2143a90abd5cc7417ab98588b8285eae63aad08190352ae63a0b75cc759e16e891266196e4ad9eb9828cf28cb77cc945282e63ab7828b709b4a93b4ad9a9f22eab92b1065d8a14fc9676a57c8cd216a513b8baec588b9828b9254cd7c84253e8f0954f90682d5d4b2b099d5c3e677254e9334ac7cc952a1619dc944de7612a8327c8f95d5d4b1d67b0444cc35e89da67491e448be44e9824896426f334ed9ea16690b1722e54a8baf442d9a14f0b93a7642c3aa2c7b89adc44cf62254ac3568cd11356ac4a533d76216b11134f9372e51385889a7d16bd24a858b99dadc4967699b3c9fa262b4a32a67b9bb0e3b11162474f92c52a2c47c9332832b58a56124cc3784b33cfa53cac53cdc0d230d966623a20c6b85c646953a2f311f33b2669d91d4ed359594d4766f09528509193e5221f3452966e19f193e52b1d2664ec528b18a85d7ccad2a53442b3cf909aa59bc24243499f8215374999840923454d4678be852163d8d64da966ec35e93323a7ca5440d5a42a22c303ac2d5229f0b4ed3a42c274d23ac74f94aadc1063bc94ba4288aa7e8325c9fa4d5a2dc8a9f2934aac44cd3753e16242cf3e5159d89122e75186854d88bd642da1237a3c4790a9b0ba5690a9395af42168bcc45d86d4dc967e42e6e30ca694588c2c3792a1d57a9b9981bd373342413b1d0dab13e5064dc96763e4515517ccec304ad176ba2c475a29715ac81c94858b685a8c74a795b590c79d89723d7b4d95a95720d240a840d29516e7685adc5688150b0c609098e895a4a898284cd42cf306229f0958ba56f9149257692e52e0b63d9373317284cad9e4adf2bd1122562e20c7c913376192b23a9aa547ca3b378488992a959af3)
(k 9 15 0x4ad72f942cf31e60c35498f1122e81a16b722e818a140d1f95bce3a3cc4987c9f62223c679e72b095d5d9e79cc60612acf22e27c95958499ad8ef31e68bbe5423ce3f1d60a9442d6e45d1d14b1161911257152062634f8b8b909631c955ca96571d79ab404ca96171d3891742d722e42c4fa508e256b0c938ad61a953513226a5f2e43ea949b9989aaa67d26a52a84679625094a2866b5b61c762229f2b15b8f8284bf35998a79f47c94a4da66561361c4952e656a58bc749aa2e4d48ba6e664d66e14b1d4d49aa171595c244d62e02fa866acf0753e91735a96662143ed143e8d6a50ea50cd66ec379af44b61605292b1d81b3c4d606f96088eb3e4a28abd3e51f45d030a752a6aa289128f4561c2c142cf4f87527c5c8a538c757b3388b342e56e1116190b5bc7422eb711750be63ac152885adc98b0d5a2cc2b5671123a445258bb0c4a94a5b8b988be59a1730b15ab328a4f87b2cc858f6a55685c9f230cb93e67a1d633450fa61a963b115e9112f4445092955a17511112a592cec3e45e9f29145adc2f55a52c2c40c8ba43110f68aaf48aa2349568bd17b0b444f99e8f940c7cc447cb0c2ed115289f4adf317929f48e85e9ed6e2b427d83258bc7c888998ea2e4b5155e8a51ec999092d4569229d112dc40d218ea52c317b0b1864ac9f3e80eb4790a52c348be67a243114a452983170f69581227ba39f53ef992a840c34cc863a48452b1e161324e9dc92a56a17c8a3a8c5d8319072b2ec9b52d5c85916b78bcc5ab13))
(br 92
(br 134
(br 121
(k 9 16 0x23ccf2765e9bc28497c0d0e40d1ea511e2965e4946494b3116e6494b331432f14b03a7a9c2952e116a5538b1294c714a2950e9b10352a9c9e30d1124cc925e43a94116a543a6c498ad6492f52a9cbe19288a74932941852630e22184c322d4a9b6793b44433e22bd19e933240c7adcbcd621e162763f33d161848b4da951f37162528a55393f14f43a6c7731c4d9595389b25c779fc0c9e0fa295169717a52845a950e9b08b5285897a52d655b5752e55d4f2f0a54d81f55952c0d4f4f2f8c914ea515a52cecbd3788ea0b0332427e1523fa7c7431e9f598195d535595454529ec79da9425e828483e4df1508b214ea4ea969ebd4784ed4a3ba5c4a98e4ecee9314d5650ea785296c8b9da3cac83b95305426ae3e4a59d9334257a9b67cac5e956378a514a7d12f474d64d9be6613695d162e1bd6e324a523a4acab26e8223aa95649593644d06b68a9bc559f51e234b12dcc9305152954f1f)
(k 9 15 0x55be4093a6cadf240c49cac4994b3b8eb3c3e57a16652af42cd7a20d4b0b0c32acbd2969e59c167211eab30c4996626e5ebd1868c8c34da963a295051569dc5c1bd1e1be9f0b23f2f64a8c529562f50317b2f618c92261ac97a6d4a29a9b8aaf62e14f37ac447af4c914e31cbd47a9429aa75893b45d925ecbe1629d170eec92f442d1e29e5e8fa4c4d94f5385669f0b47a3eab14a4952f40d4ec382ab409595a4d9e24c8d2b413345eae9395b3cc38282aecf959bc11e2128fabb3e56937c9130bf2b29c6192b67a6c9798667a0cab91f29c67a6e5ebb2b54ac11566188597a6194cbe2cd130c34295aa71f8609dc89ab48b91d2b5865328cfe14eab147178f8c31869b2b6a71271f9793b276930b35e875324ad52c2c92a3e4ce16ab47847936929873767c4458883528b35e82c4a52f69eb327e2f69f13858851d445867a2d0622c838ca96222248194f85ace0a29c4a8eb1347c2f4d647835c5e3e05f42a3f394248b5984aa84bd29d3c2a48b42875ad92745d6645e3f198e85ec4d1f11ab325496a3e44c4ea3cb35ed3c4159a2268fce52a8964803f93a2e235b2222ac6b4562f1f0bd8b8a553435af61622c1d5168fa0c8f8a53f9ac8f88c4d5ab7))
(k 8 13 0x23c1ad6f170fe2dcad47c2c478a2ade2e324bd12d8b97ab78582169ab77cb342b456af6162f5f31508ba559214626ca363a958647c45cfe53d1f37a8c8f5e852aacc360850a9c9e88bce6633f052b1d7a50845eae9697a7f59d3c6393f5ea0622cab7ca3c8bc7d6f1d0ad3f8c92b51e23d1f16e8f83ea14753f87c9d51ebd0fe8f84cd6f1947a963a12e47af48f8bd3e4fe0eabd3e51eab0d64586b0cab33f8b38f91eb766c4459a3a1ad1f18e8f5683fc448b84da958e06b26cfea581c75862dc23e761bc2ccce7f1568f8ea95f325))
(k 8 11 0x9f08f8e94a89c2c2f4a585b2447d1355a0a41481b241928f3eaf6162c43f8a54faf4294cd4fb262ead4947c8cd07f21d6210f4f5e9f6162ac20535aba3eb110e3f84ad2b354faf62e424ab19b0b0959fd7a3363f1764b0489a0a24b1f44e3a4747f47c45957138b91353c66a9ca5aae28433c7f9caf69f1785adc2f4cf9ba3e2964e2f4cf49c8599f3716f1f45d9a10a9f324ad14eb710a2b54b0b15a47c9f2b50a47d4a92c5e2711))))))))
(br 121
(br 143
(br 104
(k 9 15 0x2752e609635d88985b343063a15960bf50166a6c628c9828950ad9e92a82aee3a324c53f464c14919034a89f5d89560c75361fa90a348e86b28dfa992462b61a29e8911b237eb24304993255a2242fcc417d572346c157247490c34265296099210b33485730552a9c11aab2630b8292520685af4a31039e85d9970327e4bc050baca542ad0b15b9f8ee5e92abb4790b53c163a40464c3428d0afd04fcd7011830b4ac7405f7ecc52642cd6bd15a1ad7a3f53d3042f64e1ae7f3185849af449a54609d63a0ee65a243ba4c17c6755a9c304ee25d1d9f9ad1b055c8954750d21a8ec2c4f8819fca727e6b85c154a1294aaac85a64133034148292b0b4989f2448d17a94a557731096a661642e5227e0a892caa0901948992563a2644ca3480a7e0ac10892945b8d84bc055617a8ec045ec34b1c0c4c8b7055da3c8e852c761a26460ae4304ee264b99fc743ba360a2242f51d2352f3f0952355651c8c4a51a8eb060224ca31729911759e6260a7e9513f3fa96166b0993193122606405054c45dc8c894fb2d9ab70a714e9f8289abf5055e8992dc5b932fd2742b33f3d8cb4052e25d36bd8e842d1d4ac14519590b7215133118242e633513b1d7ea64414fd2766207d828ca42a4c4c90a9d4baf572284b720682a162dcbb42e7e990778296e40c9487f28e6b0b15b519722b70b5bc15328921a11d5caf6022f49916e4cae60a9711d4987f12aa3859357e849ae60a21a7ecd51d4153e2249527c2e60a0ce3fa5616995bb059a2f494b3426e5a92cbd1d09b25ca7348f63148914e449853e8e91d5cc149da4a5392b242216b33f2a2c15cc34538cd4ecc226e9f45d462b2a8c351d5cc2d4abf)
(br 98
(k 9 14 0x40cfd4154a8a99c415123f505919dc88a1a33437a4f059f9014364649e2b412b62727ecee464fd45a3a4f251375e877225155789aa5681911999039299d4a26a44692c120a892959abf11e0479ac2d3e11f2b40c9f3389b0d54d6022460a7eabcee064c35112c44c4614dc15721114fac59a7725682c9e662224055219a7786cec5497e3bc6c1526f868a94366e9b92b3c255364c49aa249aa224aeb2c126a182b1296b208160d26229b669231fb15029c8d56454779586aa54b122a91b2536296174513627cb19194acd57895c5495a16a517a0de28d070b52cc488834a17290fe26e5e4fa175952b357f17095a554a12c95146cf8584695a58a04a9648fd4d48d20654c148b952d520a11a5f81b2442d0510b7ea565611b458b92b2b49b063a78c94da5467afc38992abc1606a59889f13d589014a89182cac216cf4894b03938b133cc114a64a0a33d63032a572a7)
(br 101
(k 8 12 0x1aa971326a8809fb315ea6c8193225d7a1aa9aa0a89222c1222974fb342553245449933454fa4852b40c95c5532975eae466833607479192b49c2b49d93c84952429f8a8c914581b5480890a259a9f0cd4fa06994babc5e9035789512b0d0c6bd2624cc0d7240420a9f4490598c8491c3492849d57a0a2532264b1c96470366adc0d3054d856c348aaa55e4145693a4ac75821224155215efd4acac20a9b98c85aaa7)
(br 95
(k 9 15 0x4ee3a951038e8474e29f255fa12b99c642996f3b86a9425e568ba060ee4fa65599f89f40d9e28c4ae028ba5467a7c40583034d895bf49f29eb192a7ec5d035288ac05032555ed52022de6220288aa495d667e202996789fcdc9745c133ac9a4a926450c5e03314d8405328ba5c9d8994b92b8bc555e2933323b1704ba6517499174e933216456768ea659f1952af42de3a2dc958da2166a992c5fa82895c754a20ab71178ea955245458bf425e5616e998189b2ed0b8bc742dcde4cc152a1824fe1705216255831d099c753a24a99c752acf0a2ab45ba14cf3b8932dd2ab106b20d4e1365da1717548972dc5da17174aa961a415154d425e770d09bab96e4045bc56826f0972951533e1a7d1033f49aa76622754a40cfd67a2a09d2446d16e859fc7490c14485579887b1b67e67cd43d90a36c56029909352a2a2943890b154d93551435cfc41a9617175eae4506068b99e45d054f9032b29f45daa33c4b99f49282b95e897224a0a2ebd112b7111a490b4ed6ec10614a869a4912a514913a4b936b99983b96eb992b3e1acd)
(k 9 15 0x33423a42d929524b030b644a7c44885a3a9535c5d9ab712a1329528d7a49492c148ba8d922248ba0444a7c91b5448cd540b259aaf25613691a55764142b49d4ab544accfa2abd92414416a31d60a9c28a33e4ab17e8b733d9a13f5b92529d9f055491d24b0522eb11fa414224eefd91a2a99099908998188d4747ea3b0b8badc20a6496321928671dd32cf4a919485311565189766c748ea8290c14484d7150913f5219f93f14735414fd918b128d218aabc4887ea545663a8aac532cf5e9052c45d89d5e87d6487d58c8ca79620f67d64a243b89b37a5c26e468ac5c4d816cba3dabc4d51d415261d464a3a954148298537331364ec82a3442ac6cf253b8259dc4acfa831529b4bb3c35a1612a3b19e44a168317a25499a82a9a79ac48e9e29ea92ac9d9f88933d5e7737adc6796e468ad64921528ad2564da956210556adc8d5489199e7515ac90d690a340eb45568b728b23085a2b3d1b0509748d5a33d0ab13ba9e1ab9)))))
(br 95
(br 134
(br 139
(k 9 13 0x1370fd28d874b29e66a1230c1fd86a52f4f998c6c30d4a26caf498c12954f2b0c12c496a969ebb1868e83153ecd30e22534c1588c50d62c536975e84253e61cd45ed345c97b1d09b61c454b3302556eb92624ad2ecd0b742b063a23ac12b212685a6ae5624cc545339594d56636975ec04608a6c25592e4425829f1025cb0d4a2bc4b54ac110e57926b97c84ce126109549ae562294c3126b907fa7c6c5ca7e2147fa794999a6c618791fcad216120b142a4d732b5ec5431586214c1668af8e84aae462b0c30460a565acd7c8246b2c3474214955b926b9588952a3373e460da443ae49aa56af06960842cd442d6460be5734914b4ac2b6ef37accb54a1e44e94549ae42a58616e83262935cc545cd6b28b672e7635c835ae59a578b1875b3cd58697049dde3a2d3371528352441926b9a6a9497a6e5b8418ff4f12a9b9734518b312ebe57b0b)
(br 155
(k 9 15 0x8eb0495be45389329d72215862149584ac446d7a42495af484a56a5a6830cbd409265ba7424cb75c982b11265097aa58e84d98652c76233317a4cc8da7699b4456a9d4a29452b459a3e49aa66a58485189b3fc6d2b29a889f33d29a88ccd86c5049b3460adcc38e84e8c74298b4d14d84b05620ee7b25630d098da5d7b010a54f83e543251627ca3a7d0a98888f1fd7ac30c5848495f258a74bd26a955c91d3e48ea22a16698677212528a51f252a22c31f252c258a14a42c24c35e91d0f2bd295113e59a9f8d8cd2e4a52f499c44266b9334fa849110b13faf5865d0fa538a28ff516185e94b578485eae51d4466685133294fa5393529612c195b3c688d11334e9334ab3c28a7731d0a10e49d152ab114553cfa1269d68af5724447c97a7d23a7c97ad16693113329a889f2c1439f426661498d21ac832b58a8e8c75ca9c4292d29ea8cd4b2c758208381cc4b2c74a8abb3ba6b454a0811d5a28194a10ea123ca362862a05450b92a59e5152f352957b4d23a315620eecf25d7a29d4a850895897a52ab4244a3628cd162cf2963a2e4b112242b141dd8a89a2c45870b)
(k 8 14 0x2e47c99a4ad72870223679dd254a668b759c8e97a88cad733312b21d725bc942a4cd1114eae50e12b5ea0c28a5d28a8595ae52ec322a99843926b914a688a51a2935ccae16c70c36298266867b3467aa42a59eb9828cd17292a12cf7c884a4c81588524836094966ccc66c94182cf41c244259e8586399ae440c818da42ae616d1528336669f11d3e4bd2c67a8585cb0c5cc262b73212678cb9985c9f4c38585894a5eae42557665c262b670c367a2a30e172b4b8629a2344c14f99e2e527050cb4f926f910a475822bcc362a0431502474b949ac44f90b81885182bb42ece4854545656a55391d2e4a532c2e56242449ae57a4ed4b150a7529592f4539a2a55cc2d8f2f)))
(br 128
(k 8 13 0x84af5626a846d214baf5872b1aa26c8aa3ab95e84aae412ad55093ecd928b917a5c95e2bd271d14211299578bd5cc2d8f3f0995ea0610358bf49aaf572096c2e6a81b1481b5498931629196a9219aaf58631446d3e8189fa68c740cc356b546a850b3e6abd848d140c4954290a06d513118668d64b942636bd66847a7c4c46aa853f2113268cfc638b9172d19f84caf4d52e4c39ac2c25c5eb3d1e265254d453986d550cae3b3711526250c755a304284c30852ec75320da850978ea5562b97e8c31828aac58a30c4096e4c4a14fc759a081a6c249b33429ab12b61261840a8c9f66d249fa6e9ac0c205864d44b936818e88166a84256818aabdaa334849fa4dd2b8e90b9aa5c848712642f936850935c932953563a1263fa6c618a8a0c855cc2e6b311728d93153d36264fd95c557b17)
(br 140
(k 9 15 0x5eb0d0917a7c858b14589866aaf6132b0b144666948b293ec712650b46164ac58c955a3447c91d3e5325299e2067d1f24aa8562b97e9111094b84aa64c37cac44c9a229b454d612132849a3355c8751a29d528a50ea9761c2c858b92553512b85a95321454bc2d864d612cf5e83e4c785a06a50ee28c975e90b81b0c2b4a5063d355a898588923aa69f5624d458af59f096a90312d8590b8192534676a50a59a8a54f896a95a22564fa957a4ad458895728c8897b457c8529366b13f0b14aa781b0c2853b528cf19f595e895a072d6a92d3546aaf66b0962cdc5c8c734468af468cecaf1f26394f3457ab913e295a22564f99c975eb0e1631cf919ebd0cf25d7a68b0c4ac9f31d4a6a8aea95f2186cf2ae61b157b3115b7c8c7256571d7e8b12564749dc558e68a949686d14257b1d2d9a896b1d62c51354f85295b0b0fab13158ed518e578c78a915588a4a6ab3a56674dc9ab1d8a35442ecf3526b2b67af6132f0f9494d529efd95858b5452c4460bf6662b4fd2060d63f54ea57cb56523e40baf9578f96186aa94c184cac51a224ad37a893199a6d8a3f44ce12d50f97e98a3f496be503529032bdab4f5d89ba9ea51f24dc35a634f8e89897ca11d66abd0896197a106bd1754a20650a95824c4c1146a596b142f54612d2e4389720ca79bc31e5a875285ea7422502a314a508a15ea5d8612a4a5f34f57b561717)
(k 8 11 0x82cbcf966a3aa511d819fa9d11d4f60a7ea9c61a3a82887132a127d9a24c8f2849f5e83fcd41fe2e26f2d43b344ee4263c148ba6e5cc754b0b14e668a76193f27ea5858f92f49ba96122f496842e5ac184a94f98bb14356127c8b1819033e47cac458b1c4fb3413e63a26128a8a72bca17cb565e1768f4c4989f25dbf44c91d7ca7413194c0d32132bb82b3442497c1431e5e8ba6f0394a947c8f96184a62f030e243a5a668f9206cd4b66f0952b15a325))))
(br 101
(k 8 12 0x33602202cd90880b345e99a8f8185697a27d9b016890929ca38a940d8a539218ac943166a25705548b13360629e430157c9c435622f4d51525697a21d3ec50c58690d222c54fac61231572404b129c122a96a97a8f16243858c04d514d58b15229f2028a856c05aa22b0122b2562abe4e15a41458c242a4ad84c55aa4546a96256c258b251620895495a58c25aa2e4b15e8f905c8a139cd57b0962c641f2af6282b666b90e62e4ad62c257a424af126b958c365ec7)
(br 104
(k 8 12 0x7cb14bd849356188d28d4b0b21652852c2d016089794b0b4057a2958b2b1256692a0fe7ea66872544694a7cb358a304c512abd17acd80a6c142a58e897892b269eb90f995942c37e8c12e456b2443a961a2069b0f986c244d51a40d9221a8528df2c324a86a958aa723a495fa8690593866a1b0b0cd80a168f23a7ea1aa79badc172fd0fe47ab60214b0d8584b6124be1a85a958a4144155a2e481cbd1d07593a7f0552c2c2e52a13e61a3d5b0120a5590d42c42e4f0552b16562b456c744952a5698b0915a46ae47e88540cc156b0c06b97c2497c0e4a1430925624e6f0b40e3a14f8188e93f2749cae0a40c0c342d6e5e6b86a954ec7)
(br 128
(k 9 16 0x8719a3357628cb133444aed5f170b982935335052b52e12a5ea3d218a8bd2aea4b34549424a9275899ac512a1dd9a21cb11fa49a16950eecd5c91562abe2e13eb112a8288f6aa4447b0c44abc5e9624f8d52f4b18486aa0a58c555ec50951ad7a142b112ebd2f88919258926835790347ae58e10b4a8816690e212d563879414cd254ee4dabc27cc3a58c382aa44f9254255e285862bc5155f0930cee21d36b109731e3a2be0a3250515e3b936b1628c947445ac59a1749a8bb2718f4f4fc82a7e7726c30e8e9398e8f5eae59f2b19a2f4c13353620c66a6d8a30c47b3447ae56e3546a93e2f4d547c243f93e28d1ec30b15697a35423d46bd2c612c516e6487e98aa158858c750b22e6b5e849c750312642d4635af51eb96383ba2c31d632508b2c61a63890c752afd19225d624a8649630d45b34589326191b16266c7521aa90d3f43f55d458639dc8f4cc752a13261c844ca566abd1724d99a4650d45831e564dac64a2e4a9048cd51e4daf427cc74190d4dac61226aa94344d546bd61b159f3709f2c50b848b15c8d56184adaa2150356b1c12a4758f1595abe4e25450a06314c923ab1959fc6098a21a8e97d62314c16a8c92c4fd28a6199258b14949767eb54629623f5aa85a48b118a589aa5f508b147460bf42559258b16074f0958e92320446a558a2ec42942956a86ac251d58a7c1fa8698ac92c42ed2ad59186293649e93410d55dcd62a192629aa872546a98ab195abe2e49c4fc2c93b1d0d18b03042d5cc93060a4141b69ac30851b69ab12344e66b27628c30c32be7a8ec9dab2b23a058a161a63ae5fa21646cd4fd08558c358a1624acad212128e986c76acdd9ea7)
(br 98
(br 134
(k 9 14 0x2373f23677099a6d725795961845911618929454cd725b1b6cf3f55d0f2b116aba0657909232b930caf10a9bad857a9f031364395e5e50942d5e56a714a5c99a2a4bd294266a94dae45c94a0ba9b1dd62cd4584fcac0ff2f28d7a8f1f25493e589dc5e8b13b8b14f87710abd3096f4cd169b849592a45654254cd428eb2b10fea509b5888f51af428e8a07f4dc6d2bacc458646c1de374923628e32294b128c854d858a146093542c2657571871153cdc52a12578a5a790556492abc2bd7a42d4a58ae45e8af426b6109498cf2e6b2a52f484d6ca0c2d1e206a519e52abd4f2f9589da2c0a1979ac798c95aa70cf24d1633cb153ae44392b4f99e294cfac8accac53c8d6217a419ec23d7a529ae5f099bb1c30e166385298621cc31f2cd3ba7c8aa163e455d457cc2ceeaf958951774f088b36673729e53e2aaf4d861ab49b146638a8a96a53f88d186f92c50a544ef4f13627d0e3e45296351a7d5c1f27f61c448a8532ec41c2c9b7c92f2ed0b528aba8af91026392aa595abd4f17)
(k 9 13 0x93be4fd0a5859457c84aa94b1818b130dfb4f14b2672b0a352c2d064bcb126f334d8429b511254b13f54e9f023e8e53a94f9456560fd58a4642d4a3f5f32b0fd2554a28d450b9a7bf5f2a78babc4795e354b1a7852972fd26a589aa5ec265e2132f27c5c94f4cc40cf9a58a197c954a26abd13b5295a5eb56128f9b88495eb104f9f3374be4a4bd82a514a5c9033ed34589112bd4aad25e1272f2c57257bf54ec711b0f998a132f05ca84af7c8951f2859ac9e94d42cceb181d3d4e4245395ef914a20ca757b54538a943b0c4258e30d0e16c5e98e48a0d5e29f4d53ac41757a889f21874d588b92551e088a066d58d354f27115859352f6132f958c328a61c444b53e6ac24619592c6224b6132b2223f51614711618a34f4d54d612bd14e574a785853962b97e858cb428cb196a6abd84b1c1fa8b1263f50e47a9d722a4b14f4566229d2f4a361be66ecf))
(k 9 13 0x14f8582b27785cad5e0852789ca6a52c2eaf4f26642eaf2f2bd4f1725611e93126b18a93330c15eb1222c39f93f15961cbd1f2b8594f0a1a7cbd15055e56a520657ab65f0b53b1c63842a54a922c919dcab95e81a9e9e15e81d9d5715751612618c347a5c3ca2a2f53b0875296d0347b1c4f54f818a51f285aba9c999864ccc34d8c34789d2546d18692a664ee9e9b0da54a3d0e10ea12bc2967630d7a88a3d8e2b6566a34f29a88ccc25ca92157ac327688a66a8858a558f253bcfe5618e8b1869719a255524ea4c22e7609799a2c4e94ac385850b1c619624cc42b0d7a29a8eccd4a9711d99a129395a0c17a52a2e5e0bd445869d9e9451f2fd4cd2a2859a14217485a566b52cbc8594f9788baca558e8f0877c91b5888da4d1a10f5710f114e88cc2d2b2568b52a9c9284a97a6130e7e254bd12aa9958a51d495a8a7ea66f9458cd11623b212c53a669d430eb2850c2953ba6e6ecf)))))))
(br 129
(br 103
(br 95
(k 9 14 0x13b42c42d3b5bc5c4896535677271fa4edaabb2362167cb35827e8a527c6694abb6a8cd15752b04a5bf49da16d58ed3c858d50c3b3c96524451d93cac13d53caeae7e89f4752b978c32132f05cd5d4f1d17a7e8a7426ae9f8d85cc950b18711111495731d0bb5c895976b943cbc0d62dc7572888a53348eae64b274785d94ea544414f575cc1452895274b121253a96af1d6090b4756f0d24a2ee52177572de3a4a4d54ec609ab0b939732429482964ad516e5caf612910994a6164a643550bd948a7a7a771d97bd4668d546c94ade1625ca72de3a1ea66c9453d7a94884986bd0c329d22cd8ec6c3353db5a3630c84af450b361622c61cac50d3e3ad59389aae47eb145b861973357eaf48e9fa12a50c758229d6ecd0de408589429130e6a2856ed58bc047e9aa8ba5e0d5489424c9264c54b578e91d091133578ea12d51328494f2f9588f2dc09914ad54b8cf4f06a9729725d8d072f0831aec625c8fa7bf61649425532528a52659afd0cd295fa414f50cecd12e33a96aec11228484fc5d9a0974cd5dead55d81aca7859092e60b4f080c2d0548c9e371f)
(br 89
(k 9 15 0x4952a444f966a3ca7bf407d3f4ce8dd3d2a19c93c9433d3d4a2c612d50a742484ca5058d92948c64a9f0b06785c5dfa22e92abc82963096ac7c53a362228ea17274786697664c6c64bf69e46c14f4f85bf4335928eade3f0d04763e2c428a9d9de4a8d23a958bae5fa4f4952dcfd5e895c6c5cbf58a12914e8ecad0b1b10a234b1929254aadc14f298592908d94a9e3e16f3f4ee2efd6682cf174a83bc5d4259c8d9dc3b90e35cad32af0268fa774ad324388914795ace7d27d6309147958a12264a4ae12252a112b1913b515424aa262ecd6ac0446a3a29cc78292911f49d230566992212bd3248499a64ca42e64b0542c20a8e9934b92c7d6e05eca60264a9f0b4745396e08d66c96521934b8e864a9c1728f538c9334cf4f85c7dfa12195d1c1fa95284ce48d0509d4ac643398f1d3ed3c4a91f66a0a48c8fca5432507952c243f4f29094f4394727b27073242afa3a4e6b28e85a5687808874864a08ed3e4e23a6d29f21a399ca3a5653cabcae16874aa65aaf5)
(br 83
(k 9 14 0x1d48ec64528c18e852c2d0664d3c828a8a7b5788863c451e414a560cac11d4d49ad3d6224a90a967712332636859174f46ae5fa2dc0935ca163614f46ae5fa214956096f1d0a492b36a1b1b4289ea5285495825bac412992a242566baba5582c966c047c9051f32547885a4664c047cc65fa09f42d4a5889ab35f319405820b1414abb35562944f906cd85b043355619b050cdacac4a7a94c985bf452a6a64909336520c9a79c44fa8e8f3060b1b8f85c99b11105a799a414f94464e204911b5868f14a5c8a56690d3345a66a336227ca0a6d31e4ec195b1413d36c7463c157212b0d71d979b40e641c2c61cae5ecd12966a5ec94c847e6a14a6b47e3ab925e94b14918cd8f91f29f0b97b25fa3244a5561b49585b356e18f270c9a5c8c5584a8da63cbe971d06b4a8b6404c94651d03587633cd6af274bcda0d6c9475fb0b06d8283ab1c3f4ea9514a4c9233a9b63a27b1d06dab98f055590d414cd204951013266a979b455d4b9cb1c9a8958e866cd592fd85c7c6186b256162563a4bc97a1cb64fc82c9d2514d27a66cd61656461a123491267829052563b57052a1b579a9928293d30d518ecbcda25f1d28f0563cad82f5)
(k 9 14 0x48506bd1474051e11e294bd1073533d5e160c313283338ef578e897c758ec10a799d7a5792563857986673b84caf4c312f61b1d1ed506725cc760885a5ef54c9110f5416aec146cee19b1d44461cf44bd870b11b06966c963b010c38e8c72665e18f1d4164af547ae425cc760863922b13d44ba94a392f63abdaa0f95c94f49557669052c612c11ea2a4af2ba96ac6121218dd1d86d53b8d50a5245aa4650112a82c2cfb4f10593c944b98e4bcd519b3ba390593c2450a02414cd1c52519b0155925528f9445055cb0d1ec51325e81b495529095e85299b3524a808774ac75335723ac76087720c9ca44a5a5ec719a5e95e9915e265234a557256a852b04578775894afd1925891e2bc8f3587ab1cb70eeab0eebb8e8773d60b251922dc85a3d7a16e4991ecd25ea58e8c72f60b09125668418af25cd6b112aab7ec5c10a775883bcd452d0b3bc752a23c6b5e89519a1cc5599d2a8f0af2af1d3392f2f52e6b2161fa958e9ddea995c8c10af82bf4d51aa19aab7ec5c325562ad9a46d5f2504b93eb113f056084695e54c1448ac5ab090416132b13f0bab98e22f0b7e91722f0b3d45794a25f2b16d0b58c25aa8313585a0a6a8b912aa51730512955b364a1e494b344f94a548a54886acad8f0584a3d8b1f))))
(br 143
(br 106
(k 8 13 0x11728a8ea264951766adca58b76684cd063b23099858cd3f6462130b212ab63855b356e55c66ade2eb3050d1cf68594a1768f0f6379426b0f61ed3237a6e4607b3f9fb230fe7ec2d6642c3090b2acfac1638529131320ca5acc9f941598b391c9491866a0a8959c256ef52163f646978ab6392f48e4a216b30f65149147c8c82a5e2ce1623c55acc82a6e46c784852819e72a51524891a3eb25369f1362cc97a469b4fc2497abe2ec515621215d2131d32af85889495095b8b12dc9b0b11055589f5884fac44c92f05569f45487b5690555a6d8f0924a84b348095a28a7ea5cc7203413e8a2adcc79284bd142c63ac74c84a98a2dc9756d145b8954b95a91095628955895ac784abe46cb09b2eccb8e81ea994253ec1978cb23665c948d997095b88e99a405eaa7a643796e528c760c26164d45da941bc84a7d832f2de2ebf)
(br 100
(k 9 17 0x4942153666bf44c44db364aad22652852c9452cbd362ac9b7eb1489a4215b231ee4a2e41ae46d1246ad978414cd48616b38d8979053da5c9199c91c941dd01569235c9669945c414f642d661372f91b45fa14782c2c48882ab418cfac5a2905345fb2365abc45e2648d17668c52e60a8d923978ab19b0b18a7aa94688cd7ac8cce15e5ca270111d828a2a4a8d7eb440fb053364619b2319b0b7e87e93166c2e363f46d4c52397bd5322aeab09b2ad1ba9c1427c8d2ac8913655a964a295fb172423d4cd295fa1ae370b2164984da7c4da4e632f0cd4152f3f536414cd1366755c8d5a21a12b578e9137e80de49a563b5723a94bf59b0120a24e5e05b37c2c16e0a9f0fa6688936aaeae19b35475faf5608263534dc14a99360faad122958eaac4895f0b15e629098682ad36958e82b53e9b82882c75fb2365a9c68868a964a1a27ac2d1748c15355cc62e2ac3da6e47250f72f5686887b20a9b5cc8dfa11325537011265384fa5ea782893a9e16f560b1c469233052a42d1244c2ae4a44a46cd568245620df054491b2ae02cd5989293f48dfa771fa82a248b8ab1b54e41a26ad5c82be4b2320a891235cab59644d052f45397a950b35e913569250ff1d4a8989fc9329c4aa260ab909356abda2334336168324a5f21220d32b9105082a266291a26953bb4442c92c1512b320a2442ce165da0a5597d2a48c98a5f0512b2966a9deab7)
(br 130
(k 9 15 0x15a9710b598575ea4258a68972914bc6c68bf465a5e25e16bf0d114aad3065e344c52e5fb17126212cb62b1c13652b057e1ed7222629d9a4953d24659d2612ad19a2af3d84b058a14e638cd4fb04334af23a4fa6d4e27cb92bd8f2365ac427c5694ad114a669294258a0f22fd644c99dea6d53898b14d16382b6625286d60a9c62856a9582c713133c5c13757538d163c8e4a1132e54e8bb141728f9189b132cd02fc8d1ab9538a9a8f3163b45fa0fd2968ed117219b47598a5314489facd0a53a99a569227eae67e2b22b5266d3f582a78d9453f426c56c258a0da91a6d8211ab328ec10b12648d4dc8d9aa728e15ac542d479884258a9b2be46c765aac2454e9290925ecd42d7e265092124944fa8309176a74489fc951320cbf07336a9d32cd04190b398b6a7ab98ec17a84249d246995692306d4c9410de258c6994fcc512cd6590904aa44ad4491d0be8d53aac8b841cbe130b27e5690929c56a7b13a3c6c2fcad15a8984844cc5234cb2d7223646ae4cd1728f0fd39a9ccb1125295e8996614e44bf55608959d1e361fb3f48c24ec67ecc4b385a446694a32c59997093f92621665cc523156217572da954ead0306ae7ea9d5614a4aa9c4c572fd858a765c742a52a1522a5ea5f44d224fd5e23c478ee53a4453a3447a64235328966aeda2b7)
(k 9 14 0x34497ab463b045d85cab4d15589ca6a62a7c9199d2f4d894a6a97a6d7efd1665dadc4754a14ea517e4aa65ea45c12a997ad040ee3fa65174a97f1d5c80eb4b5694a272a517257bf52b1d17e27280d042ed399eca40be499c9fb1d4abd5a2344f54045f9a2a514e2cc95658c12949568a2f1d07ad047ec75a20ff2365a642b4a72cc29dfa958084ac249905f224b34aa9dea246952cd9624c770e6469233a9ea8ea9c294ad246aeb3166cb68ca59a32c2b4c132d570d14f45d72fd056982ab53945808a727c4fb044d52953acd96cd0659fa6f19aab4a54e3043067b2984866b041deb2fd8bb156246cbf196202ad3d67218ead2fd73410b75c99615e5ca5c5bacca55f87eafc41addea990b97e8fd6297f1723a23d8a5f891b1c8ea8a9eadd9617e9917ead3044a895335065997eb77ac240aeb38da5e48cb37e8935f931172790bb2f8fe952fc39acc1fe62cb5bb457b0b))))
(br 139
(k 9 16 0x105186528fd57b242cd92bb066a3ac35fca4494fd5791d24acd3f54e42cb329d6e3e4d54dc2f453cded5578c13f458b55374facc608a52c55a30dfaa7628bd304d52b46aaec5bca44749b966cd5b856a3ab76ac2d7f190bfab8c3192d114a58afe5e285315b8fd0fd262b768aee8e3242f8893e5361f29b3f94e9f1560a53354e5dc153ec114a5e8589bc5893e810b19ca960a14e9f14a1fd12c388892a9d92ad056992b130c9f1f89c992b13e4c326e9f338b12f4c31164da7c53b2426d3e5e98627ca764aee5efd098c155a608af0259f4ce41a7daa27c6b26e3e672a77ed1d8a16ecd25e5bc746496f251364bd4e11a61ab459936d557b145e87f6a95a8e976bf94c4c29c5eafc2cd93258d84c69f1d17e334b19182fa6c33466a43312f93144a9cb364c955a12566b24495925898a5eb1c263138e80a7aba559331053662a72cd932566a7cbf6082e4c526ac153d3c5cafc918c19a9354da265fb0c334359355098b4f4d8c18993727d664a5355faf41763e8d625d8b4f4d84fb3430c872c4fa30c5c9866d25cd629a8924ac16698b4f5395518b21898a7236af1256692189a7d66c97e931172fd2168db348e8a17ec4c5e83fae5137e87ea545693785d143fc959ab308ec2dfa4759a4c4fd5eafd6e23625ca12ec6b18227d6248e42c5a7a6c2dd1260c4c2266f2262259a7f5b88db34338b655864ced764dc4d3e5ad1b57acc3588ea05355d866aeed621c53e3a81176359be36276b327e4266f0b5bafdab01)
(br 99
(k 8 13 0x1051aa828d58cb2c6a8b12f492b559618689c7412b61a9e5f056884765ec32f42b54ec9109142c39bb55eb29095a7c7b09f56aac558a74fb2c84865c4d632f8284fbf52512f51d3f137c9190ab8c8ab89d1c27c9397c946585fa7e6e3d65e44e8f096ab147e860caccb8e8c315b2717e659671d2564853659997236ac04808af1aa304d582a3e562dc95a1aaf17a8690929dea9f659110a4c2602d51aacb5f90d17a688d52f5eacb19623d725388f618529fa29e0ac3688bd0a138b0cb932c2b4c161a9deb2b978354c34793f190c34787aa3d72598d5658f53f5a2871ea6497a7e857c25aa950af808a7868af65ac432ca711ec33461a3246199653ca5eb2f0d595a024ad01499094fafe6f0b)
(br 95
(k 9 15 0x49493059c967665916b70b744b0c588a5355263153e213295b84aeeec561c446196e1aac3196b79492b30c24e769f62be45e8c36a82948f8cb545897a6ab2c2e996334d53d6022b430daa7ac0632b7a69297e895b0c61c6622294bd0975e9aa3450952bd430e1a7aa7ca68c38696516f4d7aab47a96224c35a5cb35e8f530d096ac06370b17a46525315f2183016a87cb15014f8b1404cb06abd65280a4c2027ad4e3665a9d6e24a809ac888d59ea032b12989a025ad3d4052623a829b4314e6910f98996d4f1b6180c348a14ad8d982658c314d52b456f0d13e4399610aa50835391d1a30d3a9b45354f450bd98a36196d1a6a456e53c29523096abd43d4c52f45889ed3d555ea463621c1bc4d57a9ea1ed69930c48c25ab0185c9c7aa563e488b0e2604ab34a531626f93557625c6696e568d13d532a71862f62660c4415244ab58a4257a061ab4c162c4c5699660c35621138d996a75bc140fa6297713448b107d43aecf560b54344d53164a2844db140954cb3445b153e5ba9c26488a9d9a274fd13ad543aee26f99e91d09949af48eb0c6a96e30c8eadda3252aa2dcc356a3a25c6292aa56abd4438bd354b72b8bd35495a3a56b0c45a3ab73f865adc2d8cd31536c353977139482954f053f4668cd2e60a106a7106d15282dceaa514e5bb3442b14b920a5cab5862b452ae4c158861aa46596e5695553d2e2b54ab95ec3427b29488b72f42dc93a52bd989b42e4cb3f57a6aa5c48a96aa5345ecc4a6a92a2c9c53996aaa6f2956bd6172f)
(k 9 15 0x3bac50106b6a9113e64a6892b61b143e586a7097b24d57a8d580c2c6696242cb129cc56490131480962996ab2c226b934485a9cb34c8c5202c930c80c2d5a12380ab489b1485acdaa2c448d3a29d5a4958ac910116299a389985b559721086ac4d59e86abd6520c356c1461c4489b558a18a91b560218623cad538ad68c342c63623dab0116682a5e23daaf5858c50929ed8ac92162130b4052e3142667b0191b55969110153853b34d514e294cd68c345cd1e29ca0a3d2a66bd6161096ac0440556a70cd6890d2f4cd3560212aad3246ac05eb0b599294041ea2cdaa82c6cee4051f471474052245956a7898b113d91c0457901479a34719a4fa9c12a5ea3dea538bd334d513e2f51ef5849052bda30b6590b216d109930c1aaa6a525d56c243ab444c899a690e334c994a9c555a28385bd43448ebd42a60a7ca2d4e4147ca0aa712a50886c14f99e84acc4a19497d7713068aed7a0955dbe59a2c466a9c335125693168aee0a116896a8326627cca46895a23daa23c4ccc59abb9285cc143354e3345ea0b3168c2e1a13164a9c2f51e868bd10643522d1a69291121ccda9908f1fd32bd14ec9346630b7ab2e5eb7))))))
(br 143
(br 104
(br 91
(k 9 16 0x24e25626911310ff13262a34287f4aae4518d648cc14ac24848598d73989a940b384d957a4e4ad0775da729527e7594895044a7cad2ed2a99101244ad429012453f48cc14aca4182599fd0a48cc14aaf49c8919484fcd659ce4fea596b342e59233442ae4915e875172ad1729d87589ab33952c3409f66b04ea1fcc7122639ed5705ea448bb36621fc752e4f73902654e35d5d9ac14a91727c899194a9d406b249fe261fd9a51ce54b1d17a1332da08958e896a7cc79782ce5a25662c919a9ea7f298d89e99a7f22666a44c70bd5994a14a5ec4c9e87f5e8a50fe7b8ea545e932cd9f92672f50cd4f84847f46b356615ab96381734996c8c334a517c80ae65a3d42ec9f44b34b9a082fbd4b99eb06ae3d44fb34a525a9eb044f54e294cd245121779ec253b3facc4f5727a8cd368aca52f5ab893d04adca47aa52ac9673d488cd90cfe361215466317044cb5ea15ba0a259a528894f6125466290a7c294b92bd1e2bcd6c797c14899727a89cb34478d691966b919af5b285690aaf27aaaae4899462365a4fc42ace7af5648cd2b29c9d45ebd41ee724c87b17a4c9fc9f9ad72958e93105fcfe7a98c4c44c952267eaf03ba648998b3491a629e96644826a7b315692d0b342cf5928eae60afd)
(k 9 15 0x11e49c74ad5299aa704cb354e2b58ecb14a2cccb264ad15ac112256a9448b354f1b056ae4489724cb351353899638c71dc6299b2357bf4415355994a1ad132427e9dc9786b147899ddfb2302ba2ead3592728d1ea518a5289daae3168e4d435a96b65751833d1c489469099a5714a9aa7e360cd9ca049f26a997eacd5e2949382e509529677516771a389da4eb3809274fc6ccb0af2e4f698966fd5faf45994a29546979fa17252c345750d36bd4294db0522e8d8c59ca8c5288d9b48ea95ea9932c8290d4154aad0c58993541572166997abf54e44c89a7a491fd210f5315661ad4aa309f918538d6ad13e8ba8d4b2f0f514f059f86b20aa75284f8aebd146c527a51bd496a7a9394f0559c6c27cb356b2c9da428988f0d68991318a3ac14ee7b9f88f1ea6b19c2ae7a1d45e8eaf589a0a7729e461ec6f22e9f2b69959bf55e21aa52b45285793b4794ea5829317acbc0f64fab55e1327b24d727abf58ec9))
(br 139
(k 9 14 0x9ab342b49584929414539674566c0444d4a29ccf66b145bae45e8af648abb35822945be8a48aaecd5b864abc6797a44d622c48964b344ed9ea55189aaf45b8b358855ca359d64bd86b36023046497a52a8c96a3a19f550ada0ab2a586add72244242b364abc33a944fb343353e106a53359e09352ac58ec11662cd7a1722b55eb36489f13e8315e15c6f19d3eb352837acc5f45b1d49aced4a8367a8d8b3906b82835906cf8682c2aeac6a560c34cd06b5299ebd5f864cc42bca541b3cad106335260a31b54a8367b058b2f1315b95e0915e92ab74b92912b0927e60c4c23a9528d9eaf192cd5382c4e70913f16e67d16aecd0819c9213349ace6ae4d546af598752646f12aa511d4a8bd48adc8c92a60a625559f2f5f82b672a70c15392e67c245f9315392e67a445f94e4b825d2a59a0d9e146832fc9aa9cdea508328d4a55c23592a3598849dc4aa1283135a7858cd4a59c99c40cbca367abd8ad505296359668af146a52b2cd649595245897b0d5f8b72fcb317acf09ca9daa29d92355231316e2ae51b25662c4c92cd9eaf0a2acd9233cb116656b26b20b2cf2b4b3166d59c811a40b3d2b4594b360209facac49cb544b93ec92440ce51b2566564978ce51b259eaf051b2505a4841cbc4f94e4bc4e7213e34cb5211773394667ce6b219ca394a94272a50a72985999f393bac6b227220602cf94b358a254bd2cc264b159a9c64926c71832f0a7b256660a8c17b5551480c74b0c167eb7077968c9294314ef599c83b9130d9a883979593244a835a568b015bb3d72fd)
(br 132
(k 9 15 0xcf237052022ac28d62cf3e844c051a568cf968ad82b54658cd2fc27d5a20aa760b145f93e0dacd0c1abc154ecb588c512a97bd45155765c147ab34668cd888a9152c597859b1596af6487ac44106a562905294cd7a847b1552c16782b60aa70b153b1457b2c5d95d55e0a1f43994aad2368a8e8f566832d56972955e196934bd7e9514e23c53b2e8a336aeb36acac3b9452452e528f507ac44ef235c89151423c7b28cef2311ea5628416934720224433a8d8a9f1ea1aa790f29128d8a57598ad4044f8cda98569fd66cb10612b294c4c1294d659bd56e3542568340542f512b47ae425daa4151e19c8894a8f2228351b159e0afbdcbc51cfa4c4cf48b55112222945152e931ae5e1269765cad7ebd1725f8ad194950b9919d5962944e5961d55a60ac49c8a55692365af58a32cbf29480860b2d625fab63a0a0d7456d265ec507d256b95e849cad8a2ac3d95e9f2dd5acb8291d2443dab45b92b9192d09d9cd2b1d8c89517a7d16e91988972627313b3d96e912bd5acb0e61d4cf3e95b4c52956895d15378ec04126919885e99f6719eadcec2e9266092b11ead0e657d864623d9e75a28ad2446792767047d86467596b15aa15d6486b5eab46485691e23d4628e275d5ece42f59f110952b60a12a7d648a0cb48299e9dd754a23d7ac125e5652f4a81fd2d4aacc51a9ea62cc48b3ca3cb497cc43c8e61e4899d489cecfb39aeb55eac7)
(br 83
(br 103
(k 8 12 0x354cd09a91aaf1662649fa549163c75aa0c758992af2e5fa1aab31fa8e92b6a9929566c045194a16e7ea34a51395b9820c9469ddfb4f5c8a52029ca22202b17ea14c10c9448c94aadc32566a366c342fdaa4a4bf7e867152d528d5e0b1aca52fd13ec16690d2141bcb132672a309ca7d4ac10b328d5e2cd4ad521a3353e204a532566fda7b146a957608c51fac919a9a93f368c919a897eb053e19aa319b1119a334da26546d519a264b93244e51acda787925464b367efd598c516e7eae44e50255cfd4fb04255820faac9e4cd7e946c986852b04d51827eb240eb354448111daca72a5608950fb39225aa3f4254fac164d758ef5)
(k 9 15 0xf532cfd21a599fa2cd96cd166b90cd3f56655c4cb353e63b0420a55e3aa9435ea07956a342fe228e9d50521a8e93f3060aa914a3d5323f60ab35c894a0b01065a260a27e994a4a54a8a541567210254d31d295562e48982c359ab710d528fd08948cea82ab4c715953dfab35c8a332c15aa586c9c1967eaccde0c1829fa674fc4c51ae58a41456aac82adc4164660891a144190ac16290526a4d55682c8c2266ac165a7c8091b3f60a21b1b3f4c111a48b2d56b366ac48284c91e7d7e98e415960c14e8b956c1482a36cd15e5c99afd8083ec4c7e99656abc1b55ab9334a512a16e65a55225c8b73044aab59a52aac32ce26089fc6d2f56c161a4f50d415110ee59a8c0deb357b2c5794aad15e529564f89ea534f59bf58a2b4c112a66a0a3f466a644a85460a8966b066a9f0ad958ae95d2b4db3f8d83ac8e222b47d60aa4304994d6362dca3336724f51328ccd888cd1333f14666cd5fab30da4494a12e6b28c95b8848cfa5292a8f272ad12ab72269e99ac1558b71c4ad12ac182c349ca2212e6b27294a62a327cab56897c14a2aba756088924d3f304ab4a5fac77ab24529ea36864c147aa3b294885794b291ea997e8891b42fd32a51053f5eac1498cd2465295764bd4c532d563345799a971222659b3125262a964215a4ae3a9115a4a50525d5ec50952af059585baba9506d16cb7abc167ef55487ec4c48e8a9cc74948fd98a72f50a5579314063a4a4224ee992ae264744b87d60ce505272ab7ad758e2641424cce4ce64aaca51194053232464c149937abc44a0219244c060a256a146494a7264c0556cd044b24de5b8b782889946574c84c99c4a912c955bd566d5))
(br 76
(k 8 15 0x35522c720a5e8bd31daaaf07eaf4274ee56b555eb32466787f19e775b8fd5987748c544cd15d2f35a5ca38aeb30ee4069eb71facf5e83baf4ad63ae43f4c75c8b719e9f6693544c1730580c6c476331126226ab92be02fd5e84b966af1475998f1319a5794a33d7a2bca559d3daabf1aa2e40d6cd2e66a142cd2e527315e86aaa466a7c15daab35785fae4cd20a20a4a898c15129f66c856e4143f9234c5222b572bd22657b558ecb1aa2ecaf6785fb34c94f8b72fd5232428cfd5fb54444fd64820cf35707928c95ab99d276ab3c3999247436d0447a5572b7598cd2227ea3646cfd9a91146cfd9fafc2e4bf4b95311e9f2727eacc97cacce55cb399afd3b8404ef671fa88afc51a86bacf0ee3688f48a8a4c53917f297e9453f81fe024a99b39446821457ed3ea64044aab49fafc518899dc83488e6b3aeadd7af5)
(k 9 15 0x3f52f82b24d5236315aa97af4315aa65aac15ac95c8b92c465b552a32d5212e82b25666f16617a8294ac55192f0f6c9569fa2c448e0ac965a7c609fa0ea7b28e2c48982acdaa32ca3c6d2f5eafc26ac50f533ace724144159a648971dd730d8d86711d3252a5497a97608af15e55b14bf00e66a3babd8a5faf43b8a304acd5eb5733acdaa064ae4ef0d0c52c4c92e4eeb37eb3c22248d46c51234fb2d620ad3b952750c565aad921dd0127e91ae44f62251b14488b364946f528a3f92609c9ee273f2941e58ab32b890b253e97ab57a4444f972ad32cc12364c59649d1388862a5c28d1162a95315492f262cb5caf57e1eabd03baf4f562ce42961a2acbd6285291313325ea3249da627a97289af65ead0c98698a11e59b25eac10c5415624c41d4ad91c4c5f95ab95eb2d8e18a59a8c25e1a54966ad0895884a566c564b2c60afc15a5cc859a13f54966b9829ea166f53044a93e3b97e255962ad0559b3415b1b4e67e1d505549393b9574e566b986adcdf41))))))
(br 95
(br 151
(br 122
(k 8 15 0x29cc356c3424e994252256af4618fd689195e85baa4bd10d46425d86b92657a6895355418948fa4caf42b90e5bb4522186a907b24c994b96ebd56cfc6a97a678992a56e0fd68adcd50b92a4eabda3836b44d509fadcda49d093daf44396ecf4884156f0d1294248121b113d89749886ae56ebd56a2c888a52b6aaa8ccb4889395e526127b5685394a94a12910de4a54aad6ab1c868fd688a12641d54a82b148a94ad1618465099ab142aa999ab359e13761c6c3895a68c9c274f311135628b74d5166188b30e22a919e991353693f4899e2462216535518c563c64ad9112b58a67c257a9f)
(br 134
(k 8 14 0x690f2bd344c10a160a54a730c3e4bd4a94ecd32c7c94f5e9177e8a6af5969113b29c835287cadc4aac45b99e10a8b19645dfa955894d1a2854454a835c85cc1482b3c4288134506224b714e854fa9427689a7d465b89f65be59a4fc638c745ed244e7e972948b9a2a69fa88be430c61c4e7e2dd162e42ba8c52ade2e8319a17c836185b94a88aa49fbe6269f5ed541d49522e0a4159a08524d73056189f10317172b7292538c75cc154a2448ca9445b0c8b88520a93445161bd8eb9589490f61ee2624e629122eaf22ac30c353e32a516e30c8b29b174983924c6b0c34298e7512e499854ab95eab432d9a22ec15288894ab93359e226c132c5ca5c898a52e55b1758aec32d9a3054a32c43c443067688a94af19632c9356ae5622b511619116785554553572fd28a8f24268b2c536325cab57b2b)
(k 9 15 0xa5334fd19a7eb0c294b98a85cc55964c4499312b90eb97eaf42f56e639318b8f91fa589ab175d8bd31c6a9fa82d248297b3f29a828aea44889d49895d62a7d7af9a385eb1462c1488bf49b98e284252d5b49f2c51f26a9961fd7b31c3d143155e15ab135542658812957b1517a2f62a3153182a233f9584b59b17088b155208194b34fd4162ec322e2b5053f58e31c8b98ead22263a2efd62ac40b71bd124a92d3694b298b8b12b443a2496a958ed50cb439114f84731c52a229fa48a5456564c44c60a94a962e444284c258a648a8c582a22a90b73694a4ccf6b99faf44f5aa28d115bd7a2f4cb668bd18a27d7b117e8c505727cfa5296ebd8a8c533450b54a094a5baf46a9fb119fbe6ab1304cb0da22c4f95c8c3172b1568c712d5492a63ae4a68c7aaa565353ed1528a51138892d1f4a52770960917484c756ac484b3c88888a7d46222a948452c5d5ac36293f42415b17528a5316123149fd56272d14633c67a44755c96513a27522b913a62b0e6259d3d33c50ac4518a342b161335133a396e3e89924251b455e12b4195a99146d15284e8d6d119e35d3c689d4ad5c835a64a32b45693e9599d86099ae94f21cc39aa7cad2d32b84c557a2429f3444a8b768ca49092a68a951109f4ca224459f3519613e7d5565af914a274759a8cb27c38a745296ecf08b45d465b99675aaaf59a2ab2d2d2b1d34a6a5a284ad336428b27a15b1796a548a94a45c9557896a5496a2d9af919a619133350930c6199b554186698684da52195884abc8ab0d5abd084a269da94af56b1dab19)))
(br 139
(k 9 14 0x43496b1466b3c629194044394b0d588cd31452c3466c059e5310d4059ea30d1828d14c59a25ab3568b315b555e83fc75420839da944e8ea2945ca267596af4244753891256856a14359d65acd8c842af42157acd0cd9dc1602122b913b99a4e2863aa5126ad14a4cd274881fd4b1da58871a2912e50abd86adc569424b54a284c50c7528ad40a24988de3e54b61518245133126259ab44a4893f92d476c2a15b8a11f298af425947490c15098a316622b44095aa344cb6d64d44e94e569434d10ea521221d7a21e5b6b19aa6a5a25aa52bd0644d4f8e857a04a556a8c1134d66852cb4bd418a527695186a18e896b34a556ade322771d186438de5253b40d3461cd4378c39a8bd30c2f587351bc33c899da069aa30cd19a875089119acf166875e95f6b15a2448ea54b30ad4088959d3676508a13344b99e915eade02d51330b95e85d294b750c74354bd99c842c6b22f4d5b58a1314a3528a6a842e67f555bcb626187352bc2bcc36ad249f8b98e85bd3e52474a7ae66abd80833d72bd024572bd9a8c3294f91355897a52ae65a531f24b4244b9a7cd57aa30bd2b47cb0c52c4e5ab786bf4529625e8bd4293753d6e334a7a8c529860d35966a14c14f97630ca518624d72b12f55a1e4429825392aa9035da57a2a248ad293b9ae63a0b9a6c3433cb7668af428b133d2b1d2528687f19e7524e5785b9ae9e850fe49a563abd0c12ce761124b9833ba7c14aaa6e1473b48529a789926e2f69f4d98b56031b)
(br 147
(k 9 14 0x3165b131624ec9352c34265094fbd48295a668689d57a2e4348b94ee3aa50b13bab45c8b968af61a2cc4a5312533f4ca12bd0ea4f89f5183a8ba6d294b348b445c85694ab953969245a30d7aadc2659a86836922f51314cb35a21830d5887d0f549c24992123d532264d14ecc44250e4ad721e47d13ed12a6997ac544553e2c4689d6262e47d3461a1f4d12121224fa8da24ca4deb4d5eb2c4754e849664149f20a94a4448c75a25242467e9aa6456d3ea4c240ee915b859a4449a8d3ed15e848c74b30cd5bb447a8cf2cd3113ed1a98d19faf60229cc317b0117a14a85689829f16630c65b453ea317a2c465add4e13e3b94d862f4499123aadda29186c6c30eaa66830cbd95cb58a1095253ecf15359d961e4a9264a4c253ebd7a8c529443b045c9454b94abd12e44982b7256cf087588f94f8f9304a55b91d27d674ad9ea70ee348ad4ad8a334c5438a92e4a53e57a20c4194e9f1728f28d9ec386c440f6a190850cf5f222d3f292c72629e93f31c36a2eab210bd9885ea867af94888b16b969bc424b65654d53cce659314f6d68795822e521ec6f4cc84378b35bd255a292ad12945843a6b2915b49998934d53224612bd12917a56d26662f4ad84b1dea5ac595495393225ccf08733d436b45c847a8cb8eb1c7a95e47612b31354a5164a58619ec30b34399f6b4c8679673584af602d5)
(br 155
(br 106
(k 8 13 0xcd2bcc352484986bd14f6695e61be4618a726453b34284bda2b0df27504cabc9697b0930d1e2d74518733338cd65cac424af5994d212af0bec35e98ead07530ccf2dd7a31cba65c746094a21c5b90e8b14d5688795c244b656995987d4253128f1515ab34ac4656f3f5e8752458e45422ceb4528b31021d129198d549f844a3ccba2cadf313252a391b26729425224249fc65295687530ccf2dccb8e91d10f3329d0963bd4338af478872646695f0959849bd4af129265fa8763829efd13143dae52334f58ca2c33d31a4a6ac3226618c333e9e9929a9ac257b01)
(br 126
(k 7 11 0x2272b12b668cb44462cc6269f1137c81d62af544cf90b9335331d68adc31d725789594f5650eb9868264ce65caca6ab30d3e626b1202435eacf0b7244a5898a5445ea948f544c3d52295a034d5c85cc345c8b98e85b90f0194bd45ba225856b29286d95727cc4d161f288d545553b310b2ae4af8e96589c04476624a531a59314a4b29abd5324ad154c42dd478abd44c68e5bc4c5e5315cc75a2bd)
(k 9 15 0x47498a32f91138aac42671d989f22e4a7bd43e96f1322627dea878aaf42847d628c56681f50d4b50ec50639f63227d8a86a95624748ec350113ef56784ccad86ac44899a435155c9ea2d6b933431d43133d5324747c8f7131eb153e91522a854d5a22b51d84af5961f2b92328e83ac75a2a52b42cda2cd172294854c9a28486693f8ea15098089f404911a27515a3e4d1a58d1428ad849fe26bd0489534b0cf22a8ed7696994257a4a51d23aa123b3168bd415aa517a22d5ab98a848986ad8c8bd3d43a94a5ed142f5525cccc3d54e688b961d2e3b0d5bd3430d8a3e59a1dc61a12c5212b35e8143358493561af461b14295f22442f986a39ab353e2c4bd56868c748eaf6022f48500ed0abd618a52f460be59a9f0d130d7b010c35893116f4f30d7aad0b95a57a14ab733d4e688bd2e5871d8688ec3413ea5a6a3ad118a1d452ab61a0eaa53353e29427d4a7511d3b93e9968b0c1ec4989961a5cee0b2488b780a6461ab67e0f2d1146c309361a3ab893259424689864ccd53ebd7ac6c4ccc3a2896a8ac36284f9f2c54d4315f3456684fa9499af45e94ac38e8a52568ea8a03fa95872daaaf44fd7a7cb34a48ce4fcf62a5865557a7cb16264ac27ea2af4fb1d0a58e8568eab72f627331451d487588a53356e3359ea70ad4ad8a334c54389f23ca3679450a9aac757ac38684f91d2961ac3099c761acf23613e919fa8aa085f11543d1c434bf1d9991d2b4264672d9469f6186798a9f84af5eb11)))
(k 8 14 0x475425b8cd2f6361455c9868eaf4a28b748b3461b162223aa50a14b8892556e53b345097ac36a8a719a59d7223d8653c446199a29d72fd088cad0e4754ec10b98eade1a3543f41fb4f4cadd7ab916e53b360214e9f26694a3b1109f609724744bca57afd2022028759b544894e23abd4c91d4a69eb77a8a53d489856ac4a5869ea3d44f8c547c4d7b1110d25b13588f52e4478b980a657afd0294de8f898a4ab456ccca77ab558f3f)))))
(br 103
(br 122
(k 9 15 0x18251b142958230d8a22cc35cc345b8b71825b94697dbc609330f297b0d09889f45bc044fe324ccc394b55423f46195ed52122bad5458faa362af46084fb1412a3aa951661ae4c98688e9d4a5186d531484986b963861a7431e5e4aa944bede30daa30d0931e02a105363a8c21261dbc61b1e5e9f5ea3c20d7a2f57223c41cbc5797625e835eb3425ec321d1ec50c76190918ec34789721c774cae6220a52652ab926e132bd17acd9384ca544453566af6ae2942666a55e22bd97a84414874f833cbc80a1d7a264b94a85ea8430e5e82a958e8f6081073313d41892c35e92f63a85ab2b1356a8a51d46b6084cc444fcfd0cf2f4ccd4c91fac50ce334b647505424da1e4671054e8796696c9f85bab901938a550919629b44aa62fd9ab053e10a25ea57e946c5045ce51d5b9fab9095c154a25e82cad02294958e852a32254f2514fb044bdfa234955b845a544a9f58251b261a256c12524ab541930d475820ea95d351d6ac9c21a9f608811d494a45aa3059221a3e986c11863e91ad595cbc3a9fa0d72f28d8a28d9227c9aa228e9d4528fac960835a54444ea40a8dab3763a9c202fd11980b56ce1195ec04c95b86299266c4494bf44660212e56d55383e8991f59266c4464bf491a3a31e56d5ae894a1c6299a64a9c4c9290a5254db2b438cd4754ed52524a52220ab93563a2649564ade9e29c5e99b090bd334ce2f440a6acd3ed3c24484932bd3369ab705e9935b5192b66c449a8a38493d3349e99aa3a7a3a12a9953c66c26562249ea645e99b0980b564eb3)
(k 9 15 0x30ccd0a78d8a788884acdab550d5a782f54613aaf6ad3d6629451af511117578bd61a12d59bce42225652f50a947ca22b911153b35822f44b506a510635a2e8494eaf25e14a8329e42c36acac4a8c73a99229e7d1625287ea54a55ba2c214bd9795e608a12947ea54528aca55fab15bc5c52982c34185ac8f4bd0a52b0c8888750905097459872f529052951ec195845adc63ab7110a124f11458fd20ab73ba0c1de36414c716e77ab866cde231d1fa88b24528cd18ea588cad4e187110c34f84459a28d4a8b30d073911e5c95ec90856188566851d3c3ba6e28e2f57446722bd92a71862e4cd538b92b2c347888a0a97a0c88906b911153b35832b6289c9fb3725627cc9113114ae4e2e48eac457b248d9fa28c2853e8588b366ea70c9938bd146cd2ecc98d8908bd41672b917acd17266c7466b256e27cbb0eec97ed3c0254df3b648c9192a508964b36734f518272b141506b93342252a2559ac95b864abc17ab1a7ae4cd7ec5d670d1821099eadd7a669177e8cd41656354fd17a2f632a31722f612146bd61a3c5c99a2c461aac8287d4a97a19ceeaf6acad8a086add7260c1422e9e085a7c363660b1426e9ed5e1a255465b8a160b34334b942862a0462a555e2e4cd12a28d8eaf9bbf4508cd2bc8e99a57cad2a19a9521261d2466a8435a569a8a31468d3f502af8b8589f4c32bc2055e1d481519092bd633763b554e212bd042ac4bd9bb344257a22e852559ab7109938bd11742b34c59bc6c17acdb3853ae4af0af53b366e10a2557ab92bc2266ecd8bbf42344ae2e9524e8ba841ae6e26f453b887079ab9ae5699578bd2849dcdc49d3f50a9c8c957958a144c5d9a257351573b937438af51a649587da483b9b676b133428d32bd84b556701))
(br 99
(br 101
(k 8 14 0xb13d513132688876a8f50ea5bc4d7a8f0bd7a9621097aaf4b1438f907d21d8ab1050ac532454c50ea62bd61228e9194cfabd89a7c3456e44daa35484b150d58abc20b0d688a09d47ac24995e85ec042a61253bd5aa0536267d15b0958b14247133e880994ad84af4d10816296e0f27d12a4793524cfb095ebd53e1322b43ac35a2b710929d8ab11010f6ad84b555f2705c9a256c140a68715a6f58b142467d4f87d25a628fa9f3289f9585b9fc9f56af43e542629124c4f90de894882354e6f21e561314554e6f56b56260a742562c50af56b544544793f3584af6320ad68adc4892b5c8fa538b956ac41d4912269f2b4fabd86846b445390929d522dc4b9126f56b541d49127c3f93ead848a92b498a2a9f3eaf5eb2f)
(br 137
(br 151
(k 8 12 0x7560b545b8eabd17a48905434bd16e5ebd4ea17aa364ae457885304429bd6221ca35e8a31f227248a1d4aaf6ab1457946272a35296e28d92d10f537844482bd4bd52b0c3454a414bd5cadcfe224a557ab430daa0d5619d57a1aa6f0ea378d6b718219315192a5304ea1aa649d52944b0d5a2b417a6b56b0c2655a64a242f4ad8a8ad828890bd61ab61a116b714ac37a9d5721d49f109212f95742bca9849ad0e56b5422d3ebd62a3c2221bd1158992ad8684cab4c97e8852b60a4142b54b0d0852358664bf5a21d49f0ad37ac4234d6458af378af56b558a0a5869d4d10d64e4ea82b044a54a608379d512d507d7e8ad23e1a2b65227e52a3c7d2730d82b25eaa7)
(k 9 15 0xb117256af4d505e9ad0d56b0c3f5a214a6aacc6194a5f56c5c6285c9d4c55e829612c56a80c13aaf5421d4c952bd4284bd6a8a50eac17aab41d5ea568751ad7ab96186aa1aad07556916f50a51d4a6b0e1ab95b88283aa961a5eae45e884a1daac506f6a96ef521a3d5aa14182c049ca230d619335bab64e8f0bd1f55a304ad1928918244a3ca77a88eb04ad3f4305277a9fa891faa7688b11eabd0bd3e8a12f54aad1f2479ea0d27cce54ac114a7c81a516bd1a2f99bbf47a8b12f47ac9d163e61253c458a9f1460b3568ad344c551ce6962b47eb44225467cb16ae272d55388295b869ea3d56e1dc5f0ee4796cb30b7529ad5b390a77ac444ac37ab58a167097ab564e1aaf507f52a2aad344295ea3e58a316222c4bd20299345fa0d6c52cdaa8727c5c9a21128aab48a9f2b935ade6eaf1421aa60a2256af4b129516344568dec55587abf4629eac118b114f85eae4f5314295667a8a711753b0d72162972aca70a69f628a12ac9f10ac968bf44f87d17262ac54e27c3ea9d86315562c56614eb912e57b24bd15ec307eab35ab430d2e3447a98b394050e284d129cc54f901186b91865cab48291d52b4461bd4fec10775698a0c53796d4e15b1759b56ae0c54faf42726f568757aa66c91ea43a66d50750eaa56097a6486a9e4892f5051aa82ab2415923067275568a51eb113f44694a4c97a1ac6f8289690b393aab572c3478d5202ad0ad458d511264ab586f5086a255a4c5323f4f52b5863d43aab44487aa943cab4ea8b478474fef545d6623c569bc86a0a5e88b1bd5a47445cb5eb410755287f0ea8f56b0c7ead2414fdb0c5cd6b91420fea1559011ea890c94761a753b85694a7f598828a97aa343d6727ea5456939474eaa535b456f3f))
(k 9 15 0x13307556b0c5e93342632c517a15ed5628c935457adc4768a0eaa36ab0d5b011aa3e897b24d505c9d52aa50755ea7c4aadd162dc871aa64d646a9152baad4e57a64cbe122023ab54404d64a4eabd0d6204752f5293c87551ab40d68d5690e5e851c74eab961bd41eab71eac360821d4b0d16e64bd67223ab7325fa31498a770d1864a592f597b44354579eaad1ea569fab93167e1ead51823059215e2bd0ec56ad643d4d1315826a901202b93147eb467f050bd618d54258a18abd504524952e57b0917a389292f48aa527520b49568ad5cb0dea276b92bc29305529154155a3d572c368cbd1f2b057ab5aa0af56c55051831d186fd68882a3ac1242fd2ae31455ac6232b16264852a14af56855a9505608b188c9d1715e6193f3714a25656ae56222256ae456abd924ac88ab482b45872f868ad18a82b0457986fd27e57b5602182c920a57b54578a36193f370c13552a1318ea56c11860c94a4e69c9be56d582cfc1d5821d5294155a12b5688f7eca4435824ad5b056482b6334d1fa568fd5365729415ab2f7aa9c2b49db266e3f4ad356027a84aadc6a98a870b73261a35602043cae12d57ac9d1e192d1068a44ad5b8b7304912b56215a77445930d23a45d2d324434fd4aadd726ac0412a82ae6826886088b5ba5453c159220aa76abd67e1fa80917869eac922e8495a7a89590e952849980b555eb3)))
(br 139
(br 137
(br 87
(k 8 13 0xc9192ad0952f5fa29e6b5bae47eb14a685195ac98685186b5bae4d1828d11a3052c45c9a2c97e8c928c58992fd62a245e93e7e82b467a6ce5192a4956a8bd5190514e418d6ad10d4191d35adc62864a730d2f85bd34d6a368a948283bade1a2252b485fa16f0d20afd6889c8830826ba7a32d52324e5a2a362be4ab95764835af42348927c6f62b254629417c6bb5af453ed6514c5abb25fa18b6b0439dcad408de21d8b571023794f2b4c962a8daab3)
(k 9 14 0x60862b0cbe812945c98a2c5fa1f2c56a9bc86a733f18a86cbc568c11625299297ab61a1f2c32949fb25fa048d34fda7b15ab4925e608813e4b10c57ca3aa57e93f14ac56aa84608d5214a19f8a108566cfd5a06fabab4232cd356af012ae93d3d660eb4d112fd1fb610ad3f6aa55d49b48774b4fdb0859ce425ca52ce3b3b5269e6f2d256896bf505b08fd166434b3ab90d2544aa95422cd4d5ec769e7f1fa2261a21a832726495a6b4290d5082b4fe6b5ecbd722250d1fa9513f3f8a8a5339568544891d4ff398685f1bc96aae53d615e9427f8ea942f64e4b4a6ac30d4c67e2165f0568adc325fa6087d21a989573250a50b355a2f4abb345899255c25dbd7aa317a53d2d5342155b5766adc86a0a19d5766b04224c9968a12144aaf602fd5989d2247cc343063a7ea541fd7a2f55a5b89d6087f1922757aa31123a850ce4feb73061a17aa30fe3aadc34a1a50b063aa519a262599fd0a2cd2d0a586d5d82262611d4348c942a265e2252d1f444acdfb05688c93e464a1464af459834a94b3968b1324f94291929a7cb457b3906497d862c59a17a5317a9728d4a324a114abd97ab43490d2b32d3356210acd7c8419a4a152b043486094a698282955b3914689588a55e8abcfd92284bd2145e94229d0a53052c85422cca74299c4e5a2a37cbf58a9f))
(k 9 15 0xad28c53dfa1d442a24b1978234755097a5312a14d625eab4fe4bcfd57adc6a93e578bd3f4af5cc042b4fd9783497aa5518fd14a8a9f2a357b14306120c55ea8d4a4bd860f95e99252a8c64bf55e1122f62a28d391554e4ff2f52c356ed10fd668a51574bd4ac13f47762852ab4fd14aac88698b57828a520a8aa1a7eb0e5ec168825ebd5682f65f0d7eae46a9054bdfa1f2d51f2fd3bb144542e65ef97eb455f2b15a1f2cd6084d55240b0c848ada2abdaa182cd0b752c748299a4555a3348ec158220ac34747cb35fb2b68856a947e92f56946c32321dd5a3e4b7294b115a851059ca367e9de9eb919a2955a4bd8247442a94272b742b349a852add4213f379f2b1112609f2b708768a950ab9a7d5c8e8d1488c9162857e95a4dd46af8686299b3119ac14fc668cd608c56a8cd434c15b89fb55090ad3f58a6ab0e92314cd18617d62fd0cd2fb55434f10d264a312a44bf5620cd44bf592255aaaf80a9c19a9f6084fb35fa2f4b70bd51982c50a7d152128d5ed58c85296264d3c10aa51fa51982b13269f5716251a3a17a58ab44297aa317afd52829df244a449ca8c6492aad0a7193373f9468d82f4f94ad3eaec10f942942163372557afd66a7c6484d656cd7e88513764ab6360d19ca94bd272c910e1bd934f51abc5889112ac912256a951d17a7eb34fe294a297a9db353e1922757a910fe1fd7aa522a4e91b3f44292a20d4b39a58852f60ab90f99c8989fe762757acd0ee0894f95acd0fd4e5572f922b942942b1a7ade1a19a2f50e9da7eb70bd8e8c526abd84905089609a48d9faaba14a112a82af59a9f0cd9b866bf5925152b6aabe02b3))
(br 91
(br 151
(k 9 17 0x1d51e8b082ab5521129344516a720a11e8b06b23e673f5e8bd1fa6697b5517a23d5582a44c97c8c322c5e94c22d0622cea891110ea5894c29cea8945ce49da0a5eb244595e5eab61b130da488539866d246264c4a587f84a3c3591e4c8a39d46b2b613135e89f05ca94fe1d4bd47a2c5c8ad3258624ea29d43ace4c906f4486d3a889172754787f35ab5171319a438a5a684e516b98286d22423e4612327ada270564a9e1af50a521cbd1594e54a758688b2444ab24192857ea7dea3351522af522b0d418cd035a94cd3a90e0cd2464e9382c344150a115a6a0aaa9d494a0a9127ac9369294143f946368a148d351a20a19c6d4ccc59a2725062a99325fa4e4c986bd54e4b45495b053d40fd45bd672648fd2f464bd6ce6b1fa193053f50a0a27f5ecc4529fa252ad8a89fce5eaa11422e559568f52f592112564eaa50fe14b4d448429234d3abd6730d89b440993fb35f27a84bab466a9e1a3450d0956a9095e93112ad14359abb04c9b453c34bd7ab249e414bd1a257c34416624a8f98c9551f282cc5a22c4a70ead186b3429e1a22a7f17a9168bd53ecb)
(k 9 14 0x84af42559a2bdab212922f4f94795e1525eab53919b119fae46597a428ea3265a15b4d8a865a7caf4fe0ad12425989915b0918259b4490c757a13f2bcd6aab442f53eb366848acc27d972108f19a9f2259659b460a13f2fa9ccb196bd2cdab01196166cda78a7a3c1ac5b1b49122d1f091826486d2444a9469fa089f848c9212d52f464ca69eb3a488f09547a649ca9aa0c4ca093250464a64da48acc668cd354da4885f105a68954163a6d51443898b554d8292a9154a9e7e54c47d9cb312a6684292b3d4144fb354e2bc8f19a9f6596c192895991d324be3256747864cf43ad367e6d19a4788ea55053354e89827d9b31658cd23c9f59a448984697d4e20a9f59a8da2f51722263d45e88f1bdeb4da7ae45e8a6a25eab3459051062b4ee0eead29a7521d0547ae58621c9529a59c14a6a9288905325eb3f0f5a68cb19244bd60a9f0772cd7215ab9326920ea52ae5424745c9530512a54b25eb4f5383ace49f8a34f8a357d345e94d4e50e8f07aa7c56a7275a6c4c33453672a544acc10b4f19a9fab851a0b1d325eaa70a98283aa453e1227557b2da30d))
(k 9 13 0x6acac668b36ac843e59a4acf9828ad53c51c24444ee56a657ab90bd3556617aad9f8b3444cb0c34f97aad356421ab3d061a7d46897c8bd2af1114a0b6a723df259b5442556cb95b14598c95684887751996b119682b254e46cad17a48a3ca361c344f9665684d612b327a82a424a946ad5e88297b3f43428d92b38d94f2644fac490a568690d3153e20ac559b25964acc5109478c34258abd0c9958ad4c8a384acdab01095c2499658cb18a1f43eb159632cad53aa432ca34154f0d0a33354e424a782932b3648cb0a762996a90958493221ccd5394f52546b36a8b32b4a30ea354a362d3c4ad5a1dd8a22b2b4784795a9129ea359c243b91e59a657af5061992a719ab310d538bd27d66918d886c4c86a56a52cc52a445292a97c855a3243e53f3710d7c844c3441b153f1314a20256deb395e86f4e592b35188a9d43aa243a95a435154eb2596d1)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 120 (by decide) [105] [107] (by decide) OMA.W315FirstRed.r_bits120 OMA.W315FirstRed.b_bits120
      OMA.W315FirstRed.closed120 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
