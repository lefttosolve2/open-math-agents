import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1`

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

def rootR119 : Nat := 0x2000000000000000000000001800400000000000000000000000000
def rootB119 : Nat := 0x7ff000000000000000000000000000

lemma r_bits119 : ∀ x : Fin 218, Bit rootR119 x.val → x.val = 119 ∨ x.val = 217 ∨ x.val ∈ ([106, 120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits119 : ∀ x : Fin 218, Bit rootB119 x.val → (108 ≤ x.val ∧ x.val < 119) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed119 : ClosedState 218 (rootR119, rootB119) :=
(br 97
(br 133
(br 99
(br 86
(k 8 16 0x17d1aa328650a224a5ea8b055d0e5a20a5590e44d332d0bd9bc747fc849a2731d14a59c84c2486022ac6f0bda1c8c3791ab33e4688e23353255c7cdb4f248a96521327cd843e52254d262a7f051a048d295633385e9eb053367e334a3578fb0fb490e62dd0deea70a191ef59494d143286422f63a1924cd0c8f96d841e69b0107928e4282a5a41529a2d26464fc548bd3cd142ac9b5084322cef211564d9554587947cb60e4a4336ab2d7c8af1424c88d21d536115250d262a752721925296f29a28cd2322dca594d1416c8b899ef1514655c75422572929b19476061295590f4588848d743a90e559326d1464450ea9145438a55199b1910e979ee898a551d265a21c95aac8e83c99a518cd3499a7e96a96a6879334a3ad8559e4f7334a3abca5ea89)
(br 104
(k 8 13 0x3d47b8855189fca60a525578a8518a13d6864a535abaac489154cabc87992a5ae9f44c99e55887922a14c6525253182864ca5ea8d15e549422248b1134145ccc32146a842bcfa2dca746ce4ce264a912134939526624a5ea8d1f4ea0af3ea644652951a42a580d346791226444a8672454aaca4894884c9364d11e35ca40d7295291355a25932d1264893252875508af1924ca94fa2df4351c44cfd578985495f370935493250cfe0a2a449a64a5022cdea1a1a6ecf29aa3937aba25471d)
(k 9 15 0x8aad4c132460af44ac913269247475156913265a890b5335120cd2ca265605f15eae5355733a263b1908960a562a4898e8ab2a4a514a55a2592f513219c8b0fa793354a3249ba4d035a982273633057b0106699cc9448990cd44c3c44c76321130f20a4fd4b94b25ea126b52424a59aa50f243a6602b3064bdc649827da484099cc15e851a643595ec113933a1e8d0ce87af44488951c743e912cd8c89330428cfaaf3341f54628d02bd808a5a1ebd11e42b0494866ca51ac917a4ce3a949313a9312cd1aa90ea51875325ee66a25eaa714e28c8f67847947194aca7051d34a78c84397a617a8f61e27e579168d0c2398f2bd112cd05199b4d8c9eb0f22a2aca1a2c8f6782ae7f1333498bdd131d2c88b1299c9ac26e2a2f5f24743bb354a3354723a87cfd669311a234cd475323347d2360a3057a14a7d13252a148d94a9c989ea4fe322333f8e96325e8f21c9fa2e56cf2baa693322e26465296694d87896a528d0f59fa26949f48ca52cd9c87b8cd52b3c66a663a89339290d6678a71ad1a5e8fb1525233e5a8913f3de2a949154a4fa8e99a19d7a4548996cc47c8a5136cf41e5355488439468288703d9a902a3139253451566a79a692320a51ca6ba0f2a541e427d24641e3223c8760af444945828abcac9b90c749494a25e98a72671e6c6485194e452ca51621d5ecd809134c51548490a62f9136609132925282a2a576627aa34ac8c1989297a8c124caf15e6b0ce8715e60a8cfb4d18230662257498a8bba9b2394af4958accac9a123593292b1521e8a36099495936623e41a886399570733eaa30444ce5297acb4157312f87fa653914647d659e44cf744c74eaa1)))
(br 87
(br 98
(k 8 13 0x11532539115a29154890587cac9e9ee838911228f122a35e8a32b2a4c569a5248794648cf4508f248ce60b2308d156a52493522f492a445d4ac9a2834c543599241487acc1ca548829522689a4529e5472d1662ae879e67a56421e1f4f1063bd5e0a50d7e4dd4351887cf487922bf21ea39a84569ebf0a3ab82fd3e1f3d44d0a454a2be44e90e46acc28c91aaa0287a969729079204a5a36b212679126c93e94f4f5074888d27e1e47d5283bd5d072dd1b290fa22d4a48c5c48a5a75ad94f8184190e6891a7d0874e91b592955617441d227d0a53b880ca60e8d0752a539a68a314b4b949072962e1e4a941cb343ab68b21)
(br 80
(k 8 14 0x9c90729652f515a96b4434494bd506295222944866a1de967d14a4090ecd809ac7c94a1072143d6619ca34084853294a963a4a4a526494a1d9a2cc9aa52a546a9c90a1e16546039d5d639588156d2443902d12525590f43c662a0819195673156830d2b52460e1a48129241ca36894b26a96a57598ca1df211a7311a8359a742de428794616ca31296894511a3e9a69228c8f102878c90e2a4652910639883107631ccbe4a53f21c84aa86a2048648cb60e574ad09bc6502485ff4d0ff1023b947598c89ba0f593feab2d7c94d4b58275)
(k 9 14 0xcb27aa713f83996107072954f5516a87a3ca594b55e7a4fd4baaa3a0e6418ce49d5ca787acc5391e2d453c3d66650a5264ce4dd468388343c19e1e9d5990f13aa321e529669921e2d946c1539f4478cd5160e6094a2dc81122485327713aa2c1d9629a81243075f93728ea1c3c3c843cf29d266422349366d5ca2d2d6701096a054a274a92650765887a3d072943e84caf51ec15388d55c21d1719cf24755245d927f0992fc798e9358cc3d66f52528390f2523ad2df21165f294a4a425e8751fd1648d21548d454a929484729c519de4645c994a54b4ba18a322a839f2bd20e3e52951a2c24e527c8519d4bd21d0222d924301d6aaf9294ce1f24e9e481518a5a1d2cfa246790f9409924328e2f4a4a32818a9295288cd65137cd2d1e2aea2ca52110e1c48121e6e4324210ea91e4ff6128e43a2e4ed2d662652b1467baf4478479cc5b53851a2c3ca3cea510a38ca9252d2311651697374785b152949cc46952408bf4c97e87150918a9190ea49ca68a515194f55590c1c9ba429483ca3e2a23e7a0a33a8919ec8529aabe44e91d10f292af2149accb2ad16355e5a9c8a3245579e9214e4246473d10b2da39392aea38f948cf4649232da592d13b2117a56494a455af912b90a964b495c8496d2cd6a5aa8933041ad323e5223e4a521d3a671153e53227af948b2c4552251d3f4d643071239e92343e6a1ef239c88aa735b1f2cb9ba8cfa22f4b20b3704382a969110e8283cd5e7b0f11da38932766ea34792d4849089d13b2123b0f23aa391890946ad43cb0c762a511358b88b43d324b434993355587ba2c35ade52a51294b4fe519350fb3d87b0686d1)))
(br 81
(br 135
(k 8 13 0x60ce4276321829caeabd98d1c5098a68843a848f60cdc8c8c5226629b93527b2315a47cdc628d14797e26481274c153cc57a0f99eab46091319316222634b29f23183377a94c4d53952e329488ccd45f94b53cc57a0a5306534b08756cde22fb11d448c53450a3e45f91689305424d5150d153c8d1d1a20fed160cc57a2465590ead316224c45bc745bc8deb431371313a923465315ed1cce4c440912671a234489989fdeecb)
(br 123
(k 8 13 0x2628925aa125ac51126898a50937ab87ab04a1314ca48d4e4a44d9a252543235e87da62890fa98a8450912c50bd91bd4eb3912d11654cf5122fc4ea5a891365fbe437b3cb6a5b3150848e93354c48aa473d10e5ed1c4499f396283e53a5ecd44e97b1528f2d1294499e17f4748d377ccf5a2910a965aae055d1d12cb989422629eccc5095613240ccd7f4f1362657e2951250cddeb1d23a2051196a9a4a54a4bca3a872d28a2a5298ecde2a40cf52f4949123297a489dca7919214b49ec4df2ad)
(br 171
(k 8 14 0x1bc4bcde455352022955a44ca6977506895a7f17a1233555a3e2e294b1c5456be41a280a734b35996cf338a512956be4ee284689124a4eec55b9e4284f52b4205ea50a6c67b44de284ad0e6224b6a714a348f53a8ce8f0de224ce9b0ea29d22809ae961fd5626c529ae6e9d11219ef52849bb441a252cdcce898e8f50ee47a245151d8c894adccf7aa843d512c53a8cf2243294a448652259ec514a8a9f267b45221124706d2062a1b5127ca3ca5956a68793148952875225f27756cb423e320fb190fa47bd43e9ead10fa44a844654e759c87acd433cde3a932234751f57b194a602c1)
(k 9 17 0x1316898b2d18b110c52256e19b2f53bd43453a608653fd126788d334449029d53a847a860a9cfa4c5a233d422358abd2324c460c657a0f930632a1314899692d119a6a5aa10893056e2748ca26c153bd47a8fa628679834507798cb4f550af6727517a4b4968a988cf5124b496d8ca3ac64e54796cc43b84729c8725a4f19d9f5550894a74679634493b491f219d9ebd1427c917679132d6889d11645ec61653b4910f1112310f153c91533af4239129c8894c5153386b67cb58a9116a5287729c8ca526711633b3c338b2c1508a713733c6453ca49484cb3ca514ec19ac5dea0a32303d66b17679479199c26ca73f8509a47a9d51e4a50ec15ec047c94a19c628474ebe44bd394a4ce89508b3c8c8a9f2795e894a9453c8cf914e22d0f1588894a949ca52897a8772b248c543a8fef90f262a94479173f8a91b4508b68133881438a3a94913ba265aad0fe4397e658a6c5c877a8b7b1850a44ad08962a024895b4922e43bd51629ccb3d45e82854f232cc047a8fa29c8c9ea5f93d427505396e379647c93d4221d7a65a44538cb3fab53a3d45bb44a116e8902fa84895b9d40cacfb097e6283ca3c5f99e629946b688bf2dc8744a4437a2e2b3153e50ead9687aa9c21ca77a87f21c2da9d7b016081f4a160cdc5e9ea96afc13af9224c14b4f5a59475fc4c28e8ec54f92244c8eac14b54248c3291d8ca848a9f2c53457a4dc60a9dea1475ec54a508150a257e6b08d448ea13c3790e594e85d2726922475b28509122269b1d2b65a2d73745d677a85b4dc53c8cbf5ea6c48c48912bfa3919474a6cb66ecb33ccc43899875226969b5b850c8c0eac5919dc17a6791b2e8e4a41ae029cc8c8ca52a514b2d272194bd80b066f03))))
(br 123
(k 9 15 0x45a748aa222649b8ead42c91648aac8e8872062210f11205821659aa706b196fb8eaa44e936539474e4c9156529532d4485ba7445512b5252a965cc49aa5a276722da45a749aa2abd2da32cb5222942ad226690796d1d3943d1d98a8429c99a8672132448b3674c467a863a2952314a53cc61e1122626d64a9c19e7287a859a2dc98a725ea849c844b250f98a9d8203fcf446cc54ec913f4d8d629e6250c748e8cb98c3d52f510a7a89b20d425282f4859ec3d4e21c45afc4c9f248a1e4b592a50358e64c4b7355090f7aa9d3a2468acf44f6424f5318a9592465b4707aa626b96853c8e7ac92525766232e7b0f54b447a8895b8f953853ce5064849cbd465cc61e1422256e8717e8b488ab6488322c48a9c909318792d48a1d52c527a96843a6c931264550e5b1212450e539cc8a912445f27f2c9492b33d474a4a72f54088726c53906498de6115643c444767294becda4b494bd4485295f98449a073d10f11458c9224326428ad256a06d1666e9ec7414a993248a409f32d0da0eef91667b296692d115a49154852944e7a9129a41e7a244fb10ec596896d8494a5b4912f65cf62b59157968458ff432aea194bd49e9424dd3d7dc7552ad)
(br 129
(k 8 13 0x2cd3a7f26d962d4794795c62835b44ad112a112124516c59786b315962848f0fa479433f15a50a0247a2d6a284ad202a5669dc40468aa4a1112ad978c121e7347859b349d65a1c56836ab4bf9f847ab646678bf33d4a43d2111d3c8cf90d5d6629a8933c4a5199fa46ad09933d42a5050a1cbda39214a6ae55e6eb36688f10f4789c96d0f43a84b360862974629ac930ba3c923359429b0ca486aeb3112224cf50966875499c4d91e6289b23ca11194f5365091e9d316461429b13d8290e669cc82a9a4748f4da2d1219b2952880a6c4b4f543a858227a8915743d1d44aa47ab044a5198794790a7566b7)
(br 135
(k 9 17 0x142b70a12aa1c569fc5289356882a4c5fa2542671125088ca1e228b14e4c42ceaf3d339162625999c22d124f53149adc499ea3d4dea78288ca7a89232931a27a9fcf21455688da6a849ea3219e62bd06722e62f52327a856a327aacc899ec450ea910553882a0c29e86ab9195b9cc50c675fa2d4220aa714e4399c3e515689fd7a4d55517e43c6429cb79488cbe48943cf6220ae7f6593d405192aa079abd3632a127a8cc445ba2a19d66cbac85099688ab45fb44444cb44cf45997f198e8c52428294322c4599d7ea11a2828831fc675faf41fd7ecb988accd4132bf0b337c16b31d10e48e0b3917a5490e22e33a657f311315fc65ea9d1a2509ea2a4ab9e898a842f54d98a7af582846db446d344d6028c9054d5a20b6a73467abd0899ec4429c9d30a229ebd50ec1147224ce2956e166b74987aab422686224cea1438404893d53ab31214a5967aab4fe29439cfc509ea5ea74439124645bcc50a3fb042ce322cd262cd422626d7a8465314cd1c935e99d4ecd)
(k 9 16 0x894eafc45e6280a6c80867204c17a84cbd493305a2a509eb2444c74cb7a88e9929b0ce8368aa417f49448529f29d305a20f968a744e531688cd80b057a03599a519194a44a748299a8ba26c17aa9c6584397e592f494bd67e246f511565cf53a06f43d0c8f96ab46898a4a437c855a2d490a52ad5f85a8b566ce45f90e4692966a448aa5290ab542344cf0ce414bfa68b59ea24c505fb14d190a744166e2dcad5fa4c338bf838468b54e99cad19e9143a842254262844a0f45568895a9de9223c6898a569b4324ab294a944833a25426288290ea956d145989d6895a2fccf20e9d5083baa58b212620ca3bcc48f6888f568a96287719e8720a55a5244c1d4291968569e4bf077a38772fe0eab33c256a13384ed54c54885aa2b59153450b262a455a878882260a1d50ea90875495a5b96c528ad6685bc14872fd3a6d0b35483348794db4ff569fdea2b441d5abf0895a864a253a3454a262d13155210756afd27491174156a45d7e2748d4384094a5fc5c2d50648c1d9e10767a0c8290767866c1d0e91037c1d7e43ab6caa109eadcbf448a508920e622dcd6a9688c919ea9628830cf5497e6706767a8608767d565e25244afc41aaa32b3e0e915096d564438895fa448cc7462aa41be8641d42cd56cb433a0e67907226675292341c9fa0ecd5689b2b48754bd6668b)))))))
(br 123
(br 125
(k 9 15 0x15f28a9ca842ced7272ad51cb45b94654a6224d03928a3c95420fe63a94a9136509524894d4b58eb71225352d285aea368851d343d9133d14281c955b290a9568ad34535297255094d3057a1533165c3c6ba6232c9ba8ea1928a12dca314a28d42d710e17b4f4dd470f6894f0fe51d0d3714265c955a53451922c5146d10892a4a3628d76895b2d2d2aca5233d29a4a846289f6889b3460228cc756af64715097d2e4a5145a943350c9a2ca429d824896a548c51f5462535d1229d08948b35432528e4d54315a4880ac234693270a368a033514591a6b295e8a10a589a8a890a65b8c5345474714739272296c2ad96c5c96889979239ca6e17b2317a48e067b1528785196b4d10254c8e06899e826ea7d854663a24cb9894732c938895365f0392897d1449d32bd04d6b68993b2c136a533e5e91c0e031d094a8ca72ad8223a4fa8c9143d3a4543ba456a54891a252909d67cd448a5235e6e35e47155082755244cb428e463d855965133d5688952451cf5450ad28e8b2f04e62e8951cd49c9121fc9110ea354cb58a07d4f87d6b89d48d2450a1e6b8592baa29b55b29122304a34f95d879295689fa96ad0adaed1e2651e3a891619b8cfb194b14743cfe268eaa64b11)
(br 101
(k 8 13 0xa967cbc244d7678628a992b3e4f112b26b95a35cad9492535c2a4f65251692ab6220809ae8b44ad4809aea30d1488896baa44493254a521beb2ad97c548aa624c5f30f14d0a3694a5124a6621a2c91597cab41fc5a9526f2dd129899f1d828b70c926ad4a91479b9295fc960e1ae226631d20e112a998ca61f330358a33e9ae898e92f125489af111464e85ea6b3d495325489ac95431d6786495b21152508c94e95a5153392ca462844d155a64c460f03)
(br 77
(k 9 14 0x7a9431145c7ca6a28aad948a197853603291ea80cbc68a0229280d65422a43eab4a17a880d36630590850c944c952448cf50bd47a942284f554cc49894215a50b1c9d28dea5ec063a3d4304a57a9430114d5bcc62f3310158e5e28aa6a0229b0152cbe4207d56cbe2214d4494b2f8ec0c50a664443eca44cd4b94a855a444a582f5a27ad9c889ea7d286d72945e7222444bd44fe4a5693f7a9644fe4a29aa52253f7a9f4a79259fa85318ec4c19e7e40d113d6c63445eab43389d5b91351bd67227b111469ec0c3396e1e51351bd63a3d4d1244898792cf137a91340da33910392851a649d2a5eb1d2064551d5e85191a992044694a4e9e5eb013594b2b33d163099aec764a2ad4b9ec0c28da23452980af4488d144e7240c3faf4775684557b5980d2425e7f4c8ad3c894ab59a608a71fd3a2f4750b244c74ad282a4b1648539adc0546f53e868c15072b668ce50105b8ecb42663a3049d1464ea9602f59889ca3b252624c49d3d6722626726a92a632f80d2c13492c547c9d46692289b1a3a24b29222335ea891d673450ae514ce4e882adca320a5ec1ec615682a2444d46752767214628d9e3bc151580d25424fcbf9031ea56844d256b05456be6722a2854982a232f182a58ad819ec0a115275adcbc1b60a8ad7cce3f87520b5f3ba8daf23)
(br 85
(k 9 14 0x24b1145c5697e92a3a15a5098aa30ad88c1e4e20ea1314d7031127a877568776b854cfc879e58a314a11ae8913a48942ad1aef51af3d0ad15a3ba868a444a18e887d1d5f7ac9452e0a14af587cc46b95a1e60a314d72860288d6cf6111449dc1ea6b1dcf244b142f444c74eea10a6284238b629a24eead5187acc41aebead9f45153d3eab44b68e51e8aa108b528a0c85453cb160f231119288ea16623242d9a6639f5ea252f52972510a22547315f8772227d23aa4a5a22c1de4688a8e7a896b8449394a6920fc5b11277928f5b39f45251d48e5a28e22d7568a54451d15a7a931495f211a4ec94ad3d65235cad88891ce53f153318e9ec5265288a46a3c1ca4848d131da2889304f948e72474ad17e474ee5b24a8a8898e91e8ea350931324a50ad3d4f6838f52b4a10fe8951c8c272593d89d22d924952d4f55228ca2a4a969b492964a944c4409d9eb24ad3d88b8387d2fc88a24ad51be58b13)
(br 69
(br 165
(k 8 14 0x1eaa5103449eaa9091578f9324891dc3262ef55288ba22670ee7b1926bcbd0f54b143d50352862cb47d2643b906193293ea955e0d794c4d1543d52d113e4c840d1144add3abf07ac5d151254e62e495f294c4c5f9eb1119f6b338918cf1eaa58bc04529130f35e861135fa450135c4ec3cf633c3356a8922a6ba02a597a84808ee4bd061ea4728a7a9de8628491bd61e1dc9ccb4579aef91490f6f5a19033d4fa295426bca626145919f3490a562cb44494af58b8a1abc415174a68697a862a1135b9254e68697c5c2a6468a89f44c1450cf652ca622ad)
(k 9 15 0x314ad22ea12528bafc4165e214f52860e8322e2dd2f8283d4a194d1e0e6b0a53e8a2a7aa49f55a20ea92947aa8aad6292f11d2b4c345509114545495b0518ab7098d354568867d254550c1d061eaa9202839eaa51ea3d52d838f525307a2901a4a847a89196a8a8a9923d602d135c8ca48699e8a118a4a542ada295f998c528450be51116f1d9f87cb448ea22ad22e296528ea848ba22c5a7c4c0f94a60e50e0aad12983a0aa15242b652878a928a97ab60a8ebd6664cd2f24e4765f7314a678a599a5e25301839ae064f54d0a14f55b210bf2b55e50c9443c445f9122729e9f49c9159eb5d5a5085fd35eb1d06d274529f5a22649d5f85f9f4378f55fd0c81a22a4b5d5a2864e69e1f3452235da3c9451d4556bd46bd25432989dac15a509eb0512f415eb1d1493d57f1799820e91578c9549e41dd2280992a52228ba2a9ca3a20b494e602a1115a198a508af285110fef527228e2a5094341e5a28b058891141482ce5ea5f10537932773c9452869945c4555e7ad354aad2422b65a2026b8a854b260ad191834642314ad96b243155a4cce42b4f5908c92b65b1704f6429cb155e50be451456cb62f1115a4cd394c5422fc9fa72a17ac76275b))
(br 61
(k 9 15 0xd12b4a13d47a94550c96524961e286a49012b5eb210a1305eb25829012f4f524a80a863b3324f0313d90893146a192925888c90af87c94f51ea648c9244fabf05ba1887a8c43d92af3eb440f537a8c378f9494f557cb25ba1ab4495229c8a3a9f2587943525452fd5aa10ad2d85696546d79484954e569f4d722aa18ec4c1ea0df6b2beb750c1429dea3d5422f45ba86031d99850c8429d0a50cc45ec449895a1464e9f5ea4cd3127e9cbd5431d8982fab4a10ad96a22415ea50b5c6892d4754256a0288880b460a77122808c93e888a2a591224c9f55a53448af4489d58a4e456a029950abc5355a314a13a848ab42c9a2a182adc888b7c4e72284f5445ae41d0544592444f58ea9e475b17a274cda486d7a868d0d5e2b4a1122c95b8809af238a8f52622bd6fa186b943254c5437ac8e1e4b4879af250c52755f4d09cab487b455e990d187a72bd24e524a1988a1272af92be498a72648c97a86495e990fa915f8a5122244faaf07564a1ea928698887abcfa9d689ae22a7d22b315243453b253d542524f5164579f4a4a8436b5d5b2989887992a72d6414bd9189d3eab42b4c94e8c9549252dd22c514f3d672224a39dcbf488915155a87a86234b)
(k 9 13 0x7c888a2515222f943ab44bd0ea12228b9113e626b582d59e60912a197a7c4a6d610723142c1a1abc43d0544982112ac8c164ca44492560c462643d01143652be13ad12b6ef4921e80af51117a2f54919a4ebd60a2f6232f91a9c5f89d3054e48c3e5234356898a758a11a41b0441be542b705f9a27ac144485197ea52f444a86031d0a77a842adc22602a35fc5e661471d0c9969217c899912f58ed7c8e98a1eb1d53b4e264b5113d44b51144911415eaa30d732459e7313295eaa707aa26a94f864a7488a454e1929d28683a455e202405ea790ea911ea88a2546c50ea489394754e2f448d843ca268922644e3a80bd546182549228912f48d8497bd49aa8a96c1d3ea111a5e93a48552284bd4889d1528d1ae852454e2048528683a455e12d6b88d264bd9cc4c2f5226bc545e9226bc145797a7ac0546d191848d7c9f14f430d153cbc9c88964adc16e890b750be692929ea3d48933c7aa96031710116ec528450a24368a72bd22a2b46471524a192a77a8894e49f09d48a8f253d54220c4e9529f246c92466792552a458b110d1968c518a262875099e8e1827cabc9192960a9e72252f5123968a714aaf949f2d10af96b15923e5ae4b45798a4a5434713a27543390a96898ac95bc4e966b)))))))
(br 103
(br 129
(k 9 13 0x3148c8b9c9d46a1142a907d35d3a9facc928d78c8d741e661a25fa1d07979191bc284d6d30a1aa9114f9294d602bf93a2c4bd3e5191628525466e648d6635c4b4491d496c95aea3139a48c52860292cbcd74b0778e94731d07918c5146a120a51a3cbf292a783a922d19e9294f6d66b13e80ace4eab05fa44d78888f0516334747b364628ea10d1a3c765efb1232322f67b273c8a1458871a24494262c9cd79684ccf44644668f1d4c88ec05428b5a86bca44868f27091475164953f2f0672254646507474d745ccc224c54f849e5a48c6f459ad2234459a263a14645b1488a3a896bcf55217f1d25e870599472333d1c91c1c48d663a8c51f53e17f494953d489190d13e8e244cf63b271199383facca391b5d3acb0a15a90e2d49d2455627c5295241c8f55b140c69147824485a2ca60ea1698c519a6093a23b594e443ca52227d7ea10916683c9124b1826b4f8cd49a94628d634490b148ea0a90a8526252a143aa4ce284369225aa4224288a850e3344854262aa4cf470559ed4262996478cb19d7f271425a8a6a7b21b4a6624347a294d16b3db1c1c0f2cb5489eb2d6ad7458ab0f2829014a59a4052935888d1c674bd0e12d1e44a4666735d7c9092997b4d2655a858f2b)
(br 105
(k 9 14 0x4150754a4c475531122e8a911929f45e89f528594e8fb1f69f47553190ff8ca0e8b854cf622891238295731d23889fe14b2b83bd43d55648d1702047da59fe2ea35ec04406564bdf622280c9c80c5c449eb335184fa6c3e9132b22efb52afc8b9824155222a45eaf314282a60a80cac97bed260fd5295227c834ec648e8fa4753b2588841d053a93e8e8c180c8c4c8889b5824153a243074159b2b7aa9c2fe221175fa4488a254620a8394b4ac97bee22915391741c83a4cf505fa452b3489d4b5131152883bd44ae0a83a255628d070a59f66b968839ad7a9114b8b9558292f7da7c3e62a4b60e888870ee8b2ae93a4e0b2b54b144f89f8aa024b480c65150f6404d7277f833a8cff0f2338539ac3599d47018b9170574da2a56c31e429b8ebfc19a83458914dc1e66484a30cd4793947546ff15625a6b48c1c66833d6c52e327a9ac9b51c0646079ac945484cf1524231d217ac44948f23351e55c91484c733c0497896a449697b455f9454cd014a59a22c7913a471f25d2c72390c1e5628e6731c21e233745c516228ecbdf6a1)
(br 99
(k 8 14 0x29c4148ebfd0750a2c828d13d4a19088383a6c5093626e0a888d1a39653f40ea9b50c15119c889344bd4463a2941e44da8cfa8e883a328b26d9aa1136bd80c8c415821161f4f3015288cd5531548809ea90a9449aa5a22234b0ff3d51b210d1549830520e82a027ab354e0bd2c71d97a4219c8b0f31d66c042472d9093328b014a59b07242a5a528ac440f24596467bc88e9acea1848e9d6662c6a599c8b1e602069339174906b4690a43aa62a5ed4b04399d7ac11233b8de33cfc8b94c15432b068a64a9256a146450c46964659afb)
(k 9 15 0x13e53c8c3d88f35d2c42a2283aac224b32ad3a54b2c22479548ff415114e8629acab1122758a80b2e4627ca91ec7f854bfdae2f5313d62e9b1f22a60acb999fc485425a8a3b351d7f9151525acdc2856ad78285489d50c84549565fa444ea2a9ead6221fe88a0a7714267918b51ae2baa447542bf22e31466a0a8996a2221d053342a60a66a4488c8423d3a4059ab5508b565880833a453aa12920ce9d8886765ad57f2b10523e5a23d070d683aa58a405664e51d11d68c1448c1c66c05421224f63aa92629e91d8c89980ad59723939170ceff0d21bd2209e9166c1c8389b908f209183a859aa508289d83afe9217ea4c140ce20c9f494e96566c1d42143051124c53220a9d50c1d96b520e18b05449074d8474d790bfd071074f93713783cb6568ec15422529787991c1c19e4e83c1596a999a2c3fd050bf458d12253b1d0a13297e44c464e35c8cbf4346b6284d122597050a12fcf545891474d71aef54dc5c2fca73d8670cebf35d1629c3f89e2db5d36ff998c52845385b6ba6ccb05ec0596202a19ea8f28e9c94f80889629a219dea6b26e2e445471fa3d60a88ce45e875205421f48960c054e1ea2da6c7a9ac3ca2acb1961fc35996677ac044d8cb44942304597a833a85a3056bd2c8ca026b84044935af5a20f26b2ac3465a88a2d8a23a8c9ac9891d35da30523a4097a19d1701508d14648ebfc62942449a3051162f4cf0165c9e46a3))))
(br 128
(br 129
(k 9 14 0x15e52d142959a5fd5c92860d66af37066d1d663354b271593358333056c9d6649d3728aa6cad4b210af4c93a2bc8ca8ccd5095a4486895a2754d44a8ccd1f6bf5283fd2c56a7a43889112cb66d1d6623ca12748960c3c4e95a598d65153349d0e1e4d306ba3abc4693d7aa4e9d908ad2bc9e88b9b959999354f465d564e9d5f93726e9595c9b9ac45ccc95916274af65d1d9b0708b498b5274d61924cad4938ce9d0a6a4e56285363f49d09b4e98e95d34d6a590cbc246522fc9b6488144866b1c908a166d1c958cd44ccc959f64d98e18ec95a5132fa684ecf4264ab9e99b4759c743c99a27aa59e4274a128289a694b94b34ae116752f44e922ab1297e9218e94b0a195c869a264ad16e559669d9e9e42bc9f659424a49d5991ecd0cb338ad35ca1224c53ba8e8e0cd4587b22d3a51b2c2dcf22dd46668a31426b9e4ea41cb735d3a9b9982cd3a5295a1a663ab4a50f69da6890ab53213acb1dd2731d56791f611c4b659366ba8c659f659a6e638b39497acd3f82448f09d2cb2d5e28c5ab2c52b1497a4251a84ee17acb2cc4a4bd659643f451d36329ed2ccf4713d90cdc7d8266c31d4d44c97b3d65c9c5998209d4ca3d6a274c151b5c9e85ea7e6627caf90c1cd723)
(br 105
(k 8 12 0xa12243b97ac129a5797b1522afb0a12f63a2f62b3317a2b4a10f6bdad8ff41515a592917b15475f7271425e8cd449158e87aa9c56b1d2755e0b2b0a15f99a3d45694750d16421ac579eaa7242a2a4e0a2b436a4256bd4bd17e9099a485fea199c1c1f6893054e3155a182670812931514e3bb069629a89305f6a319a99c1d42066a84912068b0752d5e2663fa6c4086b1fd3315136c141d7b1710528d4e28d055692b063d2d1ead0918289d244f224546c557841d3ac529236a426293347ab428cda14699205fa1acab47a9dea28c9d11e6b22e7f07f47ab451b157a24e8f1ec2bcf63f4578f34d83c841ad7a4f95e2349f53b340eac71deb61dcc74d927102af29c90a967735a8d4323)
(br 87
(k 9 13 0x20a7fc550f22a23c5fa86b649d570a160a2b4ba39152943351e4d48150d6c2964e1ee97474e83fe4229515a59e48389120d4abf4158a414bf08f66a9420d9a43b0419a43a0cbf39c1c6490e21ec90b2a16697e7b53882a3b5743c5fa0b0707982c544a59a5fa952652c476aea59492059a2af1d90a94c11328284094b498bc5445ec645eaf0735caca58cb25247d2cfe0b63dd2d4e16463c84485eb4b21e32c7b0ab62a2e4210290ab49da595c939562b51616422e4282c9d9611a4ebd43d9eab30f6ad1ea3b96193b2e967f3c8cb075479424dd2762d6c08677508671dd961ec40b2d3a1dc5962d1c1ed4b3c88b1658a51d27659fc468fa3da9d4608156a3c3d879205969d2961e48156882c9d967f14246a561662c9434b3da9d9a4d5374153d1224ca6b3926e9e89d16665a646598a91b08cb9ac84a49564551d16568cf4a4cd6b626aa11029d23a3e93a9965c9c26521244a313a489325290367539593d68e28452a9e7ad0c66a3ca79eaa38b9054d53d93d2cd723)
(br 99
(k 8 14 0x2f452d4223c9b1fca5a9d7b230b5295262657a295ea1accd41452c850f1ea52d2d432b0890755097a9b91847ab449ad466a943586b838cd4489952a865619b237d89b0bd24d6a4490523a895086b2854b2b23afb1055097b232ad8c5689b528a5498b3137072964982fccd36a57a9290909ad3614d95c8526a52cc4d929359561ac9b99c1ca491323509e456882ab6461a2a52cd2619a82c1c5291283897a951524266a0b07a4cac5192966c8d42253070f294a942255a4854b2b7aa2c14e7d8c9ea099bfd2351949979f497a46fd5081233ea8d4e9906b20e0a0ea8f518464d72b43a857ac1)
(br 81
(k 9 17 0x13a7f20a49a1e2b2743cad915a4817f1517e894dd8c8a9193d8694d87fd244dab648cd5121ec2e89a894088aafc2dcd68915b3fd128aa6cb29d040a262e45e2a8b5085388b8a1a5c54d63d9174da757a14e6bc750f0bf52c11e968b26d4b177a84e97f1528e6bc3d962333522e9b22e8b09d335124da32591a20d74b5383fc5d36bd08b1129b8bbd583330a52925eb06323043594e29d82a1182bd8b8870898e8a12f62f6314a2862a7922e8e917475355262a9d059508a75eb064e17b471e49d30429e6a29d7b1787bec9e905a59350f63c8692194960d2c378d252cee8b2524c916608a7b98a72528285ba6e9b3349e925909aa9b498b932815085347f8b8c16bd6cb7a2e539ae9b06b23c26a797f8ca1124ca2c359e6827f8b8ad8a53599c7f6b8609326d2054f4b1570f7a89b03ea9d361426896cf535d2c58d4efb1a24794245d36132409ac7b3ec9b53a741ea8f509362743e9f69926d4ec15e9291193a8fe4eaf47703c916772d87f9086b23c7f97a7f4ec9c3c86d27c814eb5d9723)
(k 9 14 0x20b230d64dc5dea22a919ac7b26d7a65a748b88aa2ea722a8ba6d7ac12328aa0e3fc82c8ca690e2fe5282c1c4da965fc5d424745a856b342e99a35a756f230b53792920aa6cbd7e13ab791c1d961ed0705d22ecd91894b360ead0fe33a422e8f2a57aa2c2851e2952648c5ed2c21d432b17a49bec59b2cce3ec5594e21d022ac8941cb259a844791548d4e50966454b35faf425e82ad4b3479154388724d7ecb4e8ab29c4e87dcbc877ea8413d91a3cd60d68f8290ebd608fb2462b4a53cb347d8d15e859c743a99b232b2a4a4b1565a745eb04fe2d4ad19aa514a95a4c94844d2cbf8b88ed65350cd8bd26564d466d954991a84448894e8bf22b4b48d5a2b523598ff21c474ff5fa647f9930508f1327f82c8d6acb45c9c658933eccb33848e0acb45853a0a919cc1fd9628493142a7959f6670ad7a92924d424a43fc8d96796685f94e4d5f691aaea11311ec538f66795a467daf41272b82905334958f67991bd4598b7669315f8838cf2b4ce0a22c1e666a399c325592e8bd66848d9c6bd75593c9fe46cb4e9050b6cd10e6692b8289c9e453b3646f5082a84a7959f620c66a9c53a1cb61ecab3faf5830f))))))
(br 98
(br 105
(k 9 17 0xcf2b94a941acf72303b927498f953d6e5615a19e56933d66612298c9c325eaa791c143e4d63e64e2fc3b97f3f8184b52951cdc538a743cbdf61dc8729c891563f652a528e9ebe6561473d9aca3146ab0d624546bd09153c1647110529aeb62fc529ae9620a94a228922294a94f912c6b9592524a97d34f91f27515e5354a1ea8956ca4578fe1d529338bf13a4a52348abcf62232317b311f288c94368f95eca51e57a3833a242255a8b0573dabc828677ca7c2b4a59481e4893255a6d2f60a2f5f28f938a914788cfc82cc4649427a8ab2a622890a3bb8549427b4ac50946fba3be50e4acf513f888c97a9b4889116486d94a944ad3d4e92b579423ec7ecad0af953c4c7d84b546fb44a6291829696671111373a9ae967da8df20a12769651a4652be41fd4afb94844a4628df34b20a7ccae67170bd898a77d8f90bf7ca84298caa9105459135585f99ca37da253e13e3e55e5394c4394f2f13e8f15e5387952821e8e8bbf5422f4539b55267958a714d50bfc92942fb56c54252a70bd91abd22242a72bd9229e40e8f13127330ad479214b52912290c8d5f5b3d8fd2943b922a90f59992148d1117f29416b6ad459230df290f2ad13f4b4da7ea42c9558a3abc1dd5252859568ad44a4c918bf13a549230539a9c0e6bf2bd26234850e6915392c10d7a52833a4e875487344464bd54e21d1710a81945abd1d5e6b2ae1dc3c9928fad89fa1c43c868e2854eab28e449562b2590f26d0935fa255a1ac82a7a909dd5252a2e5707)
(br 87
(k 9 16 0x20a8ac9d0f22a3d61e51d07196558ff0f13e48a22192fd2460e6b9e887d0c839ac45e22879455b95b83a2c88a0e7b079a692723652cb21e1dd9651cf651e0eab90892be47e93e56c5448c4453c3d4624432d5a9c9924890c65a967f0ea4e4d2324f6a782c8c59a0e2accb1ae4625b23444658f648cea1ed0755c868e26e43c6ba5a9493a6eb315651cf61fca4a7a51d1d962929ed1cd72312635835c868f0794c0c53d162468bc9eb624e9ca52919ec49df28b95b91a528b064c1e227ca5249d0791aacb22467b1060af5b918a3ca61e8b0c93d9f2ab428a3c544facc139339fd3a2b53e51be493a2e5b8b715a8fa3a2c919f23248352aac48a8e8a93d3d5664952d4a54a4e4274bda3cf44968e64a72d17c9ac414ff3e4afca52356833d6c91a9d92246a72de722227cc852507ccf6429297523094cf5257c9217ace68e7ba5c4c566221ee462447924655aa43f5213a8a787b260e484418bf20c35aad3afd15754d2653c3df2444f929481aae6b10a3f50f3987b29696a722241cf9aba063e4a587a4e522aef92ae93a2e49d577cc4c3d94b484bf5285fbf5f3111274fe265f9411d4ab4a493d364307ad9032468982ae4323889ec1572188a2648606a5121398bf9f811cea558ab35c86070717e4467e17e889ceae2af1317b11a5be68e45d29049a2d230513f21945526c621d6317f2745bf429c93548a529c9394c3c10249d361e14f3f0fb270cf637e89f1057e8a1159a6a064273ab8a926ea390ea165be62b2b)
(br 81
(k 9 15 0x8926281a4e0df27ad854922284f516d1329a5c4c14a448898b8910b68989d2e52978a6a24f917aa4c564efb07cc3d962249bc948ac9df763065c147ac5e662b4fd3d465c54a3949516b655a531115a5252224673059185f8892fe4e930ce568ad225aea12b62fc892b69711266f589882a248a9123f4ad7ca46a144491bd44cdaecb87852e27292241a49122652a50a93f8d627b29a3c8e068b1226886bc8d15035bee2a91a46520f691ce4919035287b48d1550b5c4dd4a3ee2a91a44d21233ba44918d64552332a7c8aa46ad1fe1954a3ee2a91b5d5235c4e4c29f0678a9338ba2240e8e3ed0344e721f717455110b7132adae6d26644c8608a43a4491bd4a5a5ab5132d0fa44d2349d0f2fcd222cfb15acb0df232c88a8f6690ad2fe2a593e5422465917a2c82161f3150be5a216e5fa444450ead0f58b8cb8a8f589a0622e93d6c55d1e229f06b25afb4ce2e1432332c9487f93bee2a2852d40e26d72266590332e8e1ea81a2ccb998cb3fc3d129d0d75294735e4613d5864e5b86b1fdaf23828478d71af5b51cee1af492f4f53fd2c272919f26ba58f9adccc19cd63f8948d7a4a94f9a5bee2e11e37a2e438ce1127cccc6b5bce4938a548d3d3f91749eb60de7fd34a53e666ad05f95b2905bc0e5289a694a2f64615aa1214bd7cd1c9c912528a1215f291b5e261fb2945c872f4919961adf7631470f93785d43ccd423fcf93ed7a49c93a1d96ad1165252da58472ac829ff4b898adccd271fe46035c5cff96d2df63ecff0ff2365b5e2a50416f13819f665ca440e52a52423ee2e29efb2ae5ec4e531515635d97231f6ab8ab3ed7a246d765be61e79)
(br 78
(k 9 17 0x4a4f917f070bf49c145fc452306f20cbf7ea4641cd72dc9348d477c8d71fc938282ca1c5f9574788c4c1296b96ef98989797f4d0ad3797f29838fd20f2d26a94bd62e2b27aab444992bf12665ade0a17aff2470520a29d4735dfe24cbd7cc4c4297a56dea52cf92d8f545c5cff33129508bd32dfe4a5f62f45907d68a7cad35df21f32b246ab32e0e48c3e57f2b496222229ea2b2b11e4f94f231424ad7a65cce0a1129f35cc9166246fd44d05444d655864913056592d4a494c5df76729655905659177dc945e8d7358c92b4f65591324df6f93f85597f4d0b65f9562ad431545c5fc4468891324675fbf43e50e2b49f5582fd235594c1c91952648ad2fd26244ad35d4225755888892a4c965c15172714e3d6663d483a4c4a6422af318297ea7398949424a57b132525ecc491a62f52d84c60a94c4c349174a5056b89aa62949a57ea109395c448b93d82bd51644c48cae53a8ea126a9c9139488720c7f98af51127af55589abe45b8b72265fa4eca5eca451d0e3fc45f61fc9187f2de972903d4f27f91c844986bc8cfe27cb799c15970f0b7888559fd122269a444ff59911839795646b9ac4e559939ae7f91907242ff0b735e9a5ec8c339135656f059984f8ff2144488af41ee421fe22aba3852a445999cad08934437ab64e1e5132b93f2942268eb3339fc1668b338ab12295a2e0ebf17e3260e7a8648ce7b266a5a2e26b7093568931ec8b5b87b1ac8b52b5e5303)
(k 9 12 0x5ea9c9f1f2870ff9595665c1c5e95643c4427ca74892b49c14a59f62267b2ac8abee7e1f665a4cf227cab29655c4ccb2b28992f8bbee5a4fc4154b358f72d32e667f1268291116d0e3ed21414ce1267314e5b13d88a52fb10e3faae7e252871fc90a0a94a4cf30f129105339f6774993d24288a0a670898292311133c1cd72d4f849ca494a5e91cf42ccf67d9573f1297d95651cf665cb4ff03082a9281ccc1fd3343e0acb9e84ae7e99c149f84ae8e7791c0c9593e1952299c1c81a0e4d968712047545c6bc4c8b9744a60620f297a9e4284f589933838a13d61e52e228702ca1d2227f2143c7f4cdeb055687ac1d151ae43c452320e6bc4c88a0a445170d7059588720e712cc82a966b898c932c35a7c41522649de472714327b0732e8e4152632cff0f095c8e4288835c8d2f0ef059e86ba0e7920e959ae53030679392b3d62e1946f8387ac5dae41cf543ccdfa8b)))))
(br 138
(br 68
(br 101
(k 7 10 0x13d25f0710723ab745c144397e2fd16494fe11e3fa7435e0a5fa2d6a27c4f531829fd532711148d521fd6d2529da58932627f2d498a760a129a3a757f0f23a3f8fb4f8a3c3c82c8c4c61e58c9d2929ad364e1ff4b9bbecce4392743d3313593bec1e49d4f86d2a4ce3fc8daea3)
(k 9 15 0x18f2b14a51a4422d3a638ab27afb51b5c24e28daf23829312fc44c51d2d52d72cdfe0fea934cc70c7a3a8df65b07fc4d05548d71aec71aea38c83fdaea93e67a0b731d06489ac51bec7cb5da211d89a0a51aa413a7cc4e1e1af136392d1ae9d51c6443d5244d8e1fd0f4e84ec4d46d121e688d750552585792a4a37ccf6ae146ff41429ca527c51b5cfb4d04d5283fdaf1316705548911f69f09ad751cb46b9134166635cfe1f4fb156d751a749184fa751e5981d68ea37d87f16a99a2c99a46a36bcf6928507fcf44c856a2e0f2f16a548b52a66223aa96888b56c166631c2da1e49d0f3ca5aa324e5b98e2d57e1f55a43d66415ae8b899050cf0f17e6ba2c22e26c70ad82b4e5617f0f24e96a8c5697e51b4df6930569477da1e962757e4c60a17f0735c41e5e26507252d7899075f9172930782ccc41e5e29af989961828568ce48a757f27458732865b1e4959f613b29a5843a74c12d91713414458a3aad3abf878fb3e435a0f2f10e5358223a6ba14919686b3ecce4b47fb043e529a593f51df6672d8559751713638a72267da1cbf11e2fe0e252bf21c7cccccf2b0a3c4cce97a7c9788f8992f41d7ead04399e269792f9595ac7699294c4569af4911348899a269d1f5ae48c33c4d5af90c705f99b5d164cd362924ea4445b5cada5bfca192524a42ca53189c3c9692d28e9d48853d2c2754f276b853a761e24d5a18f2d8ebed46a10a33e8914e8fb4ac27e69c16462fc8b34cc795d255a1f695afc8b9f695843aa55d87d2e4a1f6a32467cc3ca2b4e7b11))
(br 104
(k 9 14 0x26610ea135ca593a2c1af2d22e261f2797da8c90a0a22e2625e2860aa995b1c3588b3e835a4e4720c48afe56af126508a18794b1432b09323aa182cfd8e0f6a12f5464c47b21c2d90e752149ea0a87946bd6082c66b91d6c1ee1f4b1f226491a193d247054789a9027348d1d50cad5ea724e51e1e2a43eb044d8bf45a4d2d09f60af456952cb99863c744188eabd4e56d0c49a5a5ecc451e92182a35e92714aa3ca55e7d0f95295a3fd52d789852b0496996a90ad96982a37d9fc44d0e838f91497f9f3136b93741c50a1c3fcb621d42d7252bf1137c87cb5c4da4c35af5fe7f9989f23c7ca1c7f85ea45f33d14265c8450cd63e9f64a51d508fb7cafc4797e658a94a421cbf48be5428b1fe35df2658cb25af97d9fe4e1fa32e43231637c9354f5fa90cac939ff4b1272d895a4ea3be697135788ba7d1d35c2862e93bec488fa292911f5f625299a4e91ab4509f747898930f63ea85aef95183dcac919f229d4748e524a51917ef99aa84129899ee9629e5628ea11f556af0f99ea3a4a662bd1299a85fca68e91b2e1e9d)
(br 86
(k 9 16 0x51b2caf0d37dd84204875095e21d965907b508cb6b9294b51132df74b1234ae222467d1ec40cad5e1e59608f2fe4e698bf57887a3cac8e94982a5297897a1d29a3c4c28dae5bc8d424314221e221f6870a189850df2a143a2e4e46455c444c8f2cb8785fc44a169891b2c3da1f2b10e1f4b643cf74b5795c21c44d27439065b02abe50737a2c23e967b1022e9a635d469b5090f41597330b3549277c8f97d94b4a4ab0b23c953051173cb4c0b30f3c90f549f2fb888a90f2549f3611523e5234934d7a127b08d32cc4c479f35b0c724f6b898a931c87966868b08b7f925016eae7959c4df2152411661f4b5784cd84938796bc8c35e9650e4eff0599e4d7496462642c8de79a1c3c878a993bed967f10f488917c93f274d71a643bed52264a304c96e7e24e8728df6a95e88148c266461530f3dd2c204ea222594661e7ccad5ea705921cbf9396b8789d20ad314ea31611668620ebf21d0550887a8dae8b1ae69a6c97a0a7c88797e8b27652cb9990f2742cabc6ba8c9b10e524fa4152743d6621d424150f6ba2e2610e5fbe505067549054a5114ec3c438913e893a1d4221e87415ae8b11e244993e888c3cf92cabc97a0ad3958a9274549134ec3c4dd3a1f29d93a8c51b4df693)
(k 9 15 0x29459a644d9ae44d66a914644ca3548a691359aa4c1428b357a9c488d76094e4f5494e89d14a7922694a445198e9949887c4cab21f4b1322442ca654f2b578990ff4c8ff3ca759613a9ea6a9909d4ca4c13a934898349122698a7608d317f0f4caf40595fa7652146bf4cb2e6227cd71475710f60a9c518b328d3a5a8a34ca4c52d664ad2652d2b53abc3c8a3256af21ec153af6327d12b43cd7828878b243d7a6f09b5192b43d7f352de5247499cac22e564db5c95a0f0f5484ce566ba1ea914683883c4cbf87ca4959ae4ac915fbe64a26cbf41c578fb5193325313838ab5fd1c478595f83f4b248a1cbf458ac97f0723da641419cd2b52dafd0869a8b29157cac5188b95848cff99a8d36d7a4843b4caf0fa7505a99df22bd2725e8728e9399dfb2b16e2de6644e8e4d4fb51d337cc3c4a53587855c9c7da8e8e10ef91472999b5e3249d0f1363e50f8c84ca92ff43d7e4bca4c160f3309b6386b97e7b51843d8487c6487c1c43a0ebf45c4c09d89c64bf8784ec9d462fd3769bec1be428297e10e88a0ab52a4549052fd3a7387897c14d71118396a872fd1612421dfb2f4841ce0ebf6991321c5ac8457e93052529783eca49990a958f2b49833946609a69910fb289d256c15eca420b579587b8395d474fd32aa4949f212f32a0e95aa51a4a5072fd3b2524658e9635cf628c60c4c3e9fa9127cca34c7b2ae0e2457e1fa9d2421f5221ccbf7eabc91a0a1f488bf642c70fd4785fbf4ce1fa7383b4e5749087608d74e9291f243b0444cbf948872fe6a9d87821cac59d2d3f0fac1638f927495a5291a5efd6987ecad5e2967db04a59f70f07ba594752df6d751c654ea1))))
(br 148
(br 83
(k 9 16 0x16d2319b4b3ec508a12f696284bd95c3c919f64147ab350f9591148c8ca630f166524d13d54a3d51313a5b1c264a5a84f62225b296f5448939ec88893a6a25f62f4464f653512a13d646a30fe52d2b3ee1e2467f0852f4a195c3d9a26d23262689ea929432b112649ea4d8c9284f595b358f3f1232c9a25e9137a8bd44448cd641556a59cc5e942fb939134c4284bd8985097b1321c5eb36967b2ac5287b508a15ea232b2265f8bf5ea22fb8788cbe50f0d62253643cd72b4f7130ad938449a2569ea5ba59372308989a1e2f444a864efb51a7489889344733ee4e44d113eca5889a334b7d9d452cfb50b5d46444a3042d243ecce51a84fa1f4a15ec4c106bd50c158e17a2850b132223343348aa3509314f519146d15e93d0d1509193453d5ec4c5ecc4b74b0bd89aac335425ea2263cac5e88951bee1ec10ad32487964508b3390d187a14f60d727918c924b0f2864e4d613ac92b4f70515a3e8a11f582599231a27ab24a53584195b110d187a94a495a689eac9272878f56488f56c8cf713a5866a3c82a0ea11062fcf635d5c4f6ae24d0b0f20a66b1c2c9213f54217e4917e2fd42fdab905142cd6388f1f4a1879cc35982529052af0f3dd2e56af23a41d421d441d1ac97a9073d4889eb130a97aa73234d8f5485050c9448c97a8914754256c4d5619289246ad142fd0ad88a0a1926d15a36a948989bd69641c8f20e82866be6324c51241d5b5728a8c84ec1483b351256d251106b368890992a49d35c1cea41c891b59af52222951119a97c6490bd5fa31ca948490a747abf448545a49213d496cd83a8656147490856094a274ad44c643251211347295431313d89945529829fc45f6d3)
(br 78
(br 135
(k 8 16 0x1590d12b4fe438ad22547130ff3112528f1981899a8e49a8428672ad131a3b4626166892662b91229aaaa4b474ce32a127ad11664654288a06ada59ec17f4749a464cd2322693b2a2229b3323222627474fc2b6274b81a2ca3a462268728f0781aac508689f48923c5660ea135e068887b22e662b45660e98a843e55ad749cac4796e5ea221127b21e0611e5bc4c872fcae2b4448aad1d5a68c0cfe2cca122651ab45196ebf49bec9b9f64c498a4e560fac92dc892cd31a59071522cade663ec449593356683c0e8e11e224fe6bcf435c6b99c7fa7c9451cc646cb)
(k 9 16 0xcd41424e0a838fd7a856942872fe232b04d99c3d97e0b35b4dadcd78991114b1703fc15af2307f21c67142b79c889344a1a387f223475685ba85af13a5a8c0f583c847a93550bf65625655a7285898344fa3f51e24aaec45432b9f8a3a0b2345c3d94a4e5470f6ad59947294b77cc4e96af192888fd4e468b2482b5c32e0aad918a5a445b1a21bc7c96cab569fc4495a35cad7ca8c648a1488d1225ae14737a85110de5fa4d5a8b898872fc474d77ec64a488934449ab6267f15a5097a344ad2862617b470f652a4e32a37dc9c3251221d077a90720ef52257e10e93bec91c5c478f691c4c48deb1128e4fc7ac8657075092344d0522249bec2c8bf3688b2be430756b4c246f523a2b28b28daf197e8b716e49c9417e6752bd62628c7f0a3899399199c8749c508cb56ade0a16e19a6f56837a44b716e498a137ab57e8b17e117474ad420f64da849356b4e0f33246485332aaf524299d660e15c6f4fcb78e93f304ac9260f655a84cba3c1c4cd1e3f8af2308c907aad64f547542b73a8cb142449a248c89acdeb390d190890c1dea53444c1e272b0b7464a13443454a5ba269a2249b4ae7f1d3387d083aacb79ea244d9120e665d560ea114a91a0ed148899a3a892260fb130fb074391348d0735833a953f15635c1d7ed1649330fe668cd44d1c9307d99e2693b24284fb3da3ab72673f07f1be4f23066d1d5793947484a392757338935bacc9391336895a4d4790865916bf2469b1ea8999a6f99c1d5a4ac3f9473d266152c1294b37e82cd1d471914a59c845694a3458255c3dd2d662dcabacca508b3da574d44c4c26e421ac7f51c8daf03))
(k 9 15 0x20a878c714226d5ad30872fd5a8b83ccc35d072bcd3359664fd0720e6b27a8ca0e93acd16224cd20ed3063a965e9bded370312d6395e1670321ea90d75685b97aa11ae893ca5aa306234672af3d85bc0cc74d93916e338de894bc508f92d96b37850a44c9112ad5fc9c568b741d7f331a21aea5449660cea550b1c5b889107998bfa3a847c912adb5c3d171322241e66cb0ad0733b8a133a9606284d71ae1ec895099c6bc3d5228481ab4226062b49090ea135e7e35e1ea94586894240d1344aa4888a1818474f539a86421bc8b89890a861e21ea166a958e294296061faa5888fd2f60ea1036b36068281cdeb2117f4583ab5a64647d0bd838bf81b44478fa43c21cbfa2c1eee2fc2fce7073e4b2ad57cac43a2624eb310f3f81859942449e61e43d2f1f25291327119938a129a89879e4a6844c4c7c91252c664f2d5185095b110ad9f8a128cad93c65a6fb)))
(br 153
(br 78
(br 101
(k 6 10 0x1230bf8e8b735cb68f74d0ae6ba64bd91c0c9886bcf428daf251ae66cc6470f0735f8bd2de470711d5b8c92dd1224f0f324b79885ba5e8b43e0e1ec7aaf4284ad3dade4705)
(k 9 15 0x3d43d61e24e6f32493829cc2d6acc151f0320e47b4c1f287508893e55a21c7d12d7cab44f90e896b87fa257e20b231ea3d53182a243d60a3fe268cb054e1eb17414f907cc657a7ac3d065b14227d7e22efd1a28cbe429deb055188ca0e8f107509eaa76988934482a3a8b9176bbd4fe13e6bbe47c84494ad77ac5c28489344f57f8a1345f3131124e5eb0511960847b5e4703a59052fc294ce20a6760a0f030f94151e22690a2ea183b4e566b089a0a671d41526f82c3dea43c0cf4d89bfc83a264661ef9044a8d4e087dc627195bc745b8a79591243e0e2a5eb055088f0bd878c989a1c23b13518bd3d61ea76884650f44df21be0a931fe43ca37ca0aa12269187f7f87f82bd45360a2de3a91c0d5a7b0f90912cc155a0b735dfe7cc4c344931a69b0745c56c16921fe839ae8922683b447ca0ead969270d30724e8398c8390f44d077ca1c8c9f23f49ac1ca5be69317131525125694983834c1c895fc154220a2b4d12263b4d1a28cb0492c1c8c913a6a474b14d6ba4249cd78e96b82a0f2b8185735c8710e51891a0ecd21d5a4c5075f9ae9916b3390e2a60f052922965e19c8f41e8e2fe6b177aa2c89a328ba0a41446c5c4acada6a0b07509134bccd1fe224ad82cf48d96883c144be96a4c5dea17b3d0a92f63a5387aa9e470525e17aa77fc4c688f998923225eb173f889a0a8729c4c6af170ba48917959924655b076983c86735d12ff2628e8a7142b791c14164a72de0a7c8a129c13d42b77f8a129cb78ec4c4e69298852c65fa52531829495352d7c85d48c897ac5d4620f134845b8d790bfc5ba430529a5356e6bc742b4592856e28c672434d6bc8e069b))
(k 8 11 0x1472322e83a6c8799a3fccd63cac8292b878449234d9fd9a09bb2c14418e6324893d9234db358f3f23282835b1c46546fd146cd5084c4ca8390595a84899238287b27a9896e1ed11136385b8790f51c657a19a3f547171471343c95a7228cb59ec3798f2b8786d64c15eac113d415123f466be6321130720e44c1526232c1051c4dfaf90d7075082963b1324a908cd1926b91c1c1b5234c9234486d6493123a6b54c15ead3))
(k 8 14 0x2f482cac3f632fb1f65ea74c120a48c5ec14a497af9899fc60898a74c1040b049d16e3daa5ea132c1334a95ec8e961af3f17acd26a5e9ea88a7454d0a24e0a3e57a2a4cd153057aa22679584e9527caf44e983117dc3c2b5f23d51224ef92328eac688a25f644452d32f5296465f6bd9188134493be4444b68911144bec889ea21ed15ec8d3a2232317a2d8bd3d4226ae5b9c9af130b6445f70f60a8c5994b358bf24f6b24e889ff4b3d84ca4e6b1a256a26888afd0ca31ee1e4e44c91e3db260b4b918359213f4f7233045fa47072b2648c1888cd19a7b91c3c2455a43da243cfaf995abc1f311958578a97ac1423d5711918c92a447bd42a5eac110a48dea88a248c9122ae852bc55c44faf989888a5e9b122ab064923214d92155c8c1f5f21227da4a227a94544cae0e10af927e9c9827cc64a29827cc45f6d3)))))))))
(br 105
(br 127
(br 128
(br 125
(k 7 11 0x29aa128f1f28e999262369d3351d50afc668bf335199d8a32368cb3493a36bf5089e99b27658a32324e52544b363eb308e99a81508cd4982b927276589522aa308159b363ead2769a86099f258f85198f3927b274fe324f636292659544e9a465a927d8a88c9931f24ecb8eac409726d6226d46698a850cc53d8d91b45428d431d4c84293a5ad473d4d632bd)
(k 9 16 0x2f483a4ca10b0c7c3eb14a158831e0af53355a1a499524f5132a15f9ec41d622855a29aa15f8bf23a90ab5ea8b19258982132a15f91722f39142995ea6c598995783eb24cd31c82ac4b32bc7a95e50a64f613f59bd45994958a8516414a7a8d391625eccd210b1998cf31e723d4a1909e48f4fd3629e4cc842f58f3949d972305fa84f63346b0c12f63e83a6c2b63f413783199ea313e2328fb0546579ec648c72f62a8c907919418fa6c8fb2cfa2fc5fabc5fa848ca2a0797ac1e464e5418fa6c3b96222aa111550a8d7a2f57e41c7b579aca08ad136b128c579ae465063ecb4c8a13d46790753542bf17e508c749d96b119631c8f7a94d50ab5162846797e5ea8c91a0eaf0cf5fa2c2f582678af2f4d62c451b04af26a9c8eabd3ea3e0aec10bd3b8aecf50a6e2f4b0659923258aad18a3eac41fe4a4cace42242990fa2ba952c5333920a909622cccb66c963e484218a167d3c568bf126cd5784fd1c8719a4853a571424cb3d6613a6696c5999f210fa669b563258c8cd0a6bd2bcb326667afc568cf5f85359a2c2c4ce1126715ed60ae3c9f6ae09729ac59e9b8bcec5697e27ab12f44f57a9b2b4bf15a1d487588ad23eb366d04de19c485627721c56a5c5897a9f262a31362f52e17a9b83ccc668c95793d28ccd568649d53b27a8758d04fa2b4a12253133c4494d8c9dca9aaf270b1498a0ac5361fd6657c1e4a2628927657b2459850b357b39272668ad286422862b498b883b2c1b596ad2cc1973d5793d599ac41d5e509668709327d7a5995e95157598a15e93160a8c07733e769fd764a8ea7ab1090d36769e891a089daf49d98afd331b))
(br 98
(k 9 15 0x1f2a11257cabc1f6922bc691f5f2a31463ed26a9052cdf651ccfb32e924cdf20f590a2b334945491245df23dd2c928898b8b13e9251f4f73b0fa92b2c19689598691128729546fba3a0c19ea32947eac51226267a46a31f64c48db3d461b54abf07d828932fc7d928939e97ab113f48e4a8babe921bcfb0fb969214947dcb68e6d22e7daf5529110e58a4616b3eac43e942bf8a88aa1d8245c58b2c21e2a88bec2273349488a26829f4f621c7eac59644492a2313295f74704b622fb0f67d997254e88aa3e7b23ecb3edc5121053d9966f25a92899a1e2afb548a3a4e21d338b94c4cee24392588852d0f47899ed1b24a3eb2c49d1b4ce4a13d92a5f458885e926bf127a38fe99a1e2afb7ca7c8b87d244f6455960de7b24a1be2acb3c849d248891392891829ec2965a5152d4f622fb146828a3318f2cb4482460a659bc48bed52ad0589ac589ed2e0cb829bcfb0cb90a2632e0aad0b665a224f60a92ac53e11e4f93b46d0e4b9f44395251c8da1d073fc95170fe21e22fb598f909da467b2145c234a5244592c6761ee3e1fc91d1432d1b4f87b4e9f432e0e919ec955ec9)
(br 103
(k 8 13 0x3d932a10a350af45e94228481a2d32b316631d369eaa4254f6519161fcab95cab9dd36b11823d57a22d6206ba5b0453d462d89945cd67daf44652566a3ab150851916995f99c11b50a8d8226c9989b8b9f6a15e847546a10a1a28a324a7f3e919272a18ea6d621f48710ea128c8cc757e75099998476669b4ed4a1374b2764d9f6a15e847863a64f73b0879e99afb5987b0a199dac4554228c3ca6c8b8cd2c31d333dbec226229089922539928bf27eabd54a28d23e99b398cced62831362548da3a9989b8b91b475f6a15e81dcfb2513d5489b9ca55621172c8fb3327b1b0d624df6a508992ac422f35888cd9093345cfb9693526e4a8ea857e91)
(k 9 15 0x14226d924fb0427af94a89b50af47a84fa666213ef52b489b4852912911129f0b2ada4afc2958e2b44d8a9465f64ccc57a324cb14213665ce6463eccb1f69b98af4649464f936c11f6658cb418f54653eb3192598494f29f2652365ab53a0fe639f627cc765ab43a9923349b4fb04102cd1ec63b2d5a1fcc711b66a5d922773d44c4dc1492a0a8bb353eb344c7c21d421f6a15e97e264a11525ebed960fabf07d17efb8c87da4a84ea2744ea645087d4cabc50b04508fabd0fa2f44ba85260fa8524ccb1337ea8512bf4f8a18e88b0a34cd428923649df6931323eca144b1c3e8934d9f6bd23254897971524c67d4489f13e892927f3c8790831ec933eafd32cb56c5423a9947c83ccc8889d2f62b49508c947c8b864c5e3f11059c859a3e85ed56665063f050f6659f6284bd999413241e53644cf7398fc741966f22c658cb24cb232cf27da4c555a0fa598599ee7f3b22693a7efb10749863cfd2319b0750ccc6393e2cc4fa6d821eccb1921de729b91c7c4e9493e8cb2744ca927d4f89956c564a1f4bd17aad08321c9335925206993d94922f1140d16658b30b38bcd4fd0cd9fc967627c5f93e4fd15439b4a323ac77dd1c48d3628ea5a8c9cb1df71f8c866acc48d076497e48d0765843a0cc90ae43a7d667d1522cc1f64659a64599c82dd15213f6324ec59c7c83966cb64a541e4ce2f499838fb3b92e0cb59a7c9b2429d09390a2c839667f0795ea8cfa27ca3276b323e7da5d9a197230ee5e92665c1c445f69748ab49c9920d659bf50e3f491d9d1f222fb488fd13e792149112220a9f3c88fce5facb0854fb24fa4644fb2c9d90eb366a267ab1))))
(br 103
(br 122
(k 8 13 0x838faa120e20a83c8d1145b148c855c1c3f8da7e92726d47019184dc8c92aae0a09d50c9622c11191e53e48d461370541e6628c9b20e28e02a14caf4475054464e137338383e8834ccec94a2e06bf23a9190348d074584fa74a524649d238892981a0ea192891c0423e4e0f290cecce43c0d074cacc99a464ac1fac14a8c16694b26d4723808cd23e30656122c53064669182898289b123271424f58a1467527d8323087628874f5832b88890cbd1125244937330c144cac3f4a2cad016092962c8e0ea7)
(br 102
(k 9 14 0x206951064fa848f91748d42a304a62e91c050a45c41c1d01508418894fbf501113058fa9c45e023e9f64650524a8ea32fb22f018f8829f628f1748e0349232829197d9591f74748e031f53899c644ce331d24b0314f0714e05d4588b4fd1ca2a062e117478e91b25c9b20e8b10aa7081a6a4aa391c0542b103eac451a66323ec948810de5929a7d9cc5e024cc9945c45dfa45e02a34a84cc6507404232a32329b80c5c51d018c89aa5c938ebed42bd0fa3c9320f9a5a031713745dfa45e031b5191b26280a92852567d88ebf494c0636935390740c8ba328ebed4a123172331d08b496530308b1ed230720e53895928a7236fb8e89f2062f0150afc589123ed2a5090740cfb419034147cc5d3e1f6952c49287f7da863a22e3ed1734cec40c7c91c0c26c44a8e3e818a742ac4205367daf49294e3ecbf26e3a51419c7f9dd1c9093ba2a062e4648ba6d071472591a8602b3)
(k 9 14 0x4b440e7a53ac4223250d7179696213a9ec150753b1482a060f992a2ea1968731bc5acbe8b22e8d96d3abf2664ac398d6bf8baf44293a45cf741d056091716d7a4158e1055391f51b048b8fb50af5062368bafc83a2ebd4887bc5cfd4147ba2e82c553e23e4288ba8d42b32fc8da3e4aa0a8ba6a1fcc73f48fa8e46c124646df648d324141be36a38baf6029b063a2c83a069512aa7609620da6b5f9272233b629070853060f2b12a59bec62a4a162fb3f6323dcfd8b8b123244accbf0bf34912c588ced0625b072c4929033ed2a50afc1169d12645cb60e8893b7eb1522232fd08ca862efb1f6928b38cc0c968894642fd13250fd44b1677114fa947d94e5083ed2b8fc043ee764063e22cfb81a55624cd173ec8b9f6a15e85ecc52513b588993ed7b012067d8539f7598087b24e52a15f846606952848c88cc0d2a46542b1262928a7c0cfb8cacc40e5640e768d8a1465f6bf528bd1fa4c51f2ae97cad2382a5482a232505ec8d3248c8fccd622a5395153331df719046e2ebf2c4f77da845f8c75988ba36bf5093526b574ec4baae51c7d621598dbec509573de76995ec05371d)))
(br 139
(br 98
(k 8 13 0x82af5231662b46f5192b4e4f93254e558113397ea14bd4f8bf1472341d221a4a111264cc4429fa2633b2e92d409395154955622c10ce51acc55a5e2ccce51be44451655c1d0f1312b296abaaaa2a93132467ccee22192b3106bf1f2648b12fe92a72acd21ef2b2b4bf1faa72923f5f29f2ad42a520228df221e0e44c808537ca0f4595a362cc4f92f0148c21ca6f99d8a328a4edfa202795194c51d01a2c1d56af)
(k 9 16 0x33646608cd59c944899aad060a1caf14ecd11635a9632fd0b3298cd49d46fb113334d6335162bd5707098a6ca16089f28437a6d7a2630526289c1d7e19ac120e294cd60a854e5248ccec13a4ba6d2a26d5abd14d3360ea158ccc5997e2ccbf32512055a4662bd3252a09b5e9821d483a457e87182ab508af1164db355a0bd2b68b1314259936cd28a8ebf48e89193bed6219b1914a21ca5609926695b4914a5244cd4595c1d9aa109d2b627112322cd2a3354256abd4f2913164982599230c94ecc5361224db252a28b6119b492cd5a193132622ce92cd4484ed6660a845798230450936b1182599494fa259b197e84a962898325393f51267668cd51acc4c5361429f528c94e59ac17dc7c2964e2be4a28ea341427d42bf136bd988a52bd5b150f9306263059a116a714a91a6c28cab3e8a15284fc4d3610f2b26c8f9429f66b044ecfa27ca528df650afe4a22419aa7958a728df65589daaf2b4e536c110255ca34f8a352afe622449b192a50a14f89b2469fa4b355af705097e828972feaa8eaf522274a109d5f9ee51b0490b241ac7f5f8590be6b2d6ab9fe0abd1422048ccd57a156972aeb364c75364ecad20e3f646952cc83a968d8b39dafc8d89b2b6468384fab566c9578b312b50abc142972bc9395ea723ea391ac4284a35f8971fd664e55e81089598a72be0e518bf2ccbd2e8bd2fcaf06b9c912b340a1c305425e889053cad3b25916c12ce8e1fa891391e4899dacd024642b67251a366323679232fd91a7c3596630451afc83912b32367d9de923ec599829b8f8bf2529cacc246520fe8fa8c9116691ac4c19ca6d7a6f1073b8fb1371f5391f568514fd44936abc7c4fa0e4da1566234ad26cb357b259b01))
(br 145
(br 79
(k 9 14 0x11141592f51931320682b345095a44c54568f515665c963e32c66ab6669d1322f5362427910556b24a3a4eb3136c12661fd32bd7a8990fec913295132a33f42ccfe13a990fe7d659e55e0f223d1f64ab40f2cb26cfaaf0571fe4ab318250af59b010cd598cb0cd65a8452ace8e1331d4963e0fa9519aad0af3368f258288f996cd25499c65fa24ecb23e9b09b254a14c8a3a4ecb3eabc4956618d27508909fa6717b3749cfacd80ac43f55e222a312799c15ea45492c4503529414943d6832789b14588a560913404a08f24cbd57a30499af5421114cdea52b2499a4acd568299414cd1ef5222a513b2f4a51f4f5a0a4b1362892c0ca1082bd4de4c4f533532c111e2447f2c4fa44cb14caf536f711647c92c4489b152225711529013f43f63ec94d93309b7b9b44dbf4c508b8988b26e0ac97a90507e96cc94dc7c29f4d80a842267eb06564d8fd8dbd59aa7)
(br 85
(k 8 13 0x628ad7ba943b98e7bc4c227476290144c4498a3f91ec97bbd49ea622bca3a7e9dc7602227393f44e4fd4868e4f52f01192f77aa643158e25c8aa02c7218b115f0104bb258a8a8971de027d358c53248ac7432e0a819454860f471365791b20f4b18b217ac04ff4f1ea2b62a20e7ea54488faad589310c983a544898241d92f57b8bd11e8eb2c3de3a9b0b2324fa4aabc4c86f5e8fd64bd6022b4c920264abc2bd92a511212ec9224793e851a24839e516f562d0452c57c0513051c055e32dea77a390110151d5e910f58092da39fc2bd63458381b6029b14ac57b840d8a80a5480a8c2555eb123b0544c4894a41d36f763c943254a202c132536324910c74465624a9ec45930789a3a404c50fd4b9053dcfe458fd0c67d4890724f0514b47917133686d20e914ab25eaa7)
(k 9 15 0x7bbd4c715a122bd50a5c8f0cd1076694a7f31d6641cf731d362a491274b13350718a4693a315234731d5e18a44d5aa31425291e63acc31464acc66a851a478c532d22af30c9458889ce501202bd315462c48f97aa326d8e274a518ead47901324266a180af4ad4b850ac44e5223f4b124e83c4c2767b2141592c516292866962fd51c6ba78c74859301579f450a0258858b255a1ea97628c52b462a958e24466ab4b1658c71ea529016698e5719251d074059a7a9fd668b18e579222745ebdc6684d9dcaf89ac6721253e92a50ac42857af78e89d3dd922cccd0fb1513666ac482a271f0c74dbdd5a11ead18e2f4f731e3a9b1361424da8d7a47ccb1073f9ee9b56966f50fe23ca12ccf2518a158947121a3bd52735abe029914a31489ab462a94cb4782458aa918ab119a7a862bd57a3d4cd65ab52e202c10f57b84c8d22fbd4cd80af4668f544d7aad0912b6262b49ca45130bd48983017ab148099a17b017ab2d4611f66ac43de5680b042c47a91f66c052e4060e2b50110740666a0bd5eebd4d866ac44e863c95631d22647cb16691f20a83b15eaad141495ea2525ed0483c959b01598c526ca518b13166cd1014d94b08293d7e96d629b66c7c2570512b7e9d43f52b01608751074152280d2c2a4eb2b62bd54e6f)))
(br 85
(k 9 15 0xf78ec0c88a071f10313d90c1c4848753c45ea40480c848aac453cf63b2b2027c8a7445ea4c47745464c04a78ec6c4fa5614f3d0a798bdd9218a53cac52ab4113573b8994954f8394e1dcad1eaa77bb265229c2b4a764bde3a0892ce7ab10c94ad0ec547c6490e4fbdc4f95a6081f67a9d22c1b5ea3e9129164a9e231311595a3e04c94f058acac82c7c648a7809f31b988ad115406827d23256a027ca0a990f74455a48a9c82c964e20f2520e41cf764a6427b1b83a9c1b64e504a74963f0523e7b821e4f0746d4f117a865cac0fa4c993014bc6c8aa03270ad4b93563a8292c7c40636a72062567d5694e3d47d65942f78ed4c2224960af58f8a0890b264b0523292c464e444a522a83abc52d21809218386295792c1e0a22c93a9e22f51ea8a8c93dd4b1d9588ca9ea0c9c458cb4ca0af514a59c76062b492a84459330305ed14ea6494a57923070f764841d0e63a2d8a14d36b254ef50ad3a8ad1493eb15162cc6295b07928609f4a524460dac649827e95a8f08992a430753c442c52a23e7d56821cc77aa2c6490721d127d628c908b649f49109164982f5538911eac10a33e95ec518259b1e4b050fa1f5150a17b94ea5638b113a52ab4a7648639f44854ef559c76274713251e4a31c63a648b498ad15a8ec6463c9456912599273ecf44c8ad2ce4a40c3d912598b392c14fb475881e5eb050f99ea4b1124a51d0e63c4d8a2428ec0d1b11da08c192c9e021827725c4452f410c13bc963e19664c7426c8f8ec0c988cb3e98a8f8cb0fac98ec1456dea458c13e64b11015ac93e9dc9b3d8c115ac91451f32143b14a6222c1222c5282c947c4def3b)
(br 79
(br 151
(k 8 12 0x47d1523e23ef511f8991f82b351247c88bdd4ac922644d1d7d88ca2442a227ccf54e4c4a18aafc26e3e2862a26dee1117ea6c7ea943f5058f88cbf542cd09b47d3d898ae9b62244c50c6dfaf553b047a8f51f7313063e1f62a22a9b23afb7baf4284c94543ec53c7d36c18988c9053f63e8912ea166852525649f51f0c98e91349e4a49e32fb0fd3ecf23f5254659aa152ac4829150f747e771124a459f70352931206192b129d0a3e57a7d08b81942a5142429163e5f6878987d0fa44d0553cac324fa53c6c88b2c88843b0421e5aa589a2deac5)
(k 9 15 0xfd40c2fdf7150bd8c8bd136b113653afd32254b32c45696653b35930122a3d9f6f71ea2c4795ea4a46d4e47cf77dc442ae539ee6732e56266454c533cac3d666929ec99b2e4e07ab14c1334cf2b1ec26357338c153a6c578992259acb8fc14548a71ed9217ea109d5f9e4a914e1f4fb7b8af80b24599f632d253e9133ed42b1a68a12a4b1454ea202334bf7b9627b45489acd321ef134ac4059acb3ed7a3d492c4c7aa2a609d44964e1832b494fb8992b7aa1c7daf62229c93c4493c542cd0a888f714ac15095e1f41ed4242a1c95abd8a3dcc55ec4df233498ac23e64b270cb8fc0c669ea4c597331822987524cb119aa72247ab14ce3d458b34af658cd24d1f2b0539626292e56458cd1f5270b14a87d3355a62d2cf71382d1c3ed1f4e85096747232fd0a5a3a4efb5885f8a1668abd3563190b35897e99097569211f695598972cd62c980825d314cafc7d8fba6af41f4a514afb56b25ee24a295f7470fbadb1414ac17dc7c899f62fca9928629ec62a2c315223154afbad84d88d276d32560bde2224c449834728f030649f5330fa59d1d620fb572662be4b4762c4c80860d1c939292599c9c495824ce631f1364c6ae0c67d3151f3d8c52f488b051ef7828295273ee228d8578fb571162be4a2f4853e9f74789b148893117f2589bddf33b))
(br 73
(k 9 15 0x83a1c4047ac14d72710e2630593b2c45c0c3357e5385fa9448483c154ef517e53b34e62225ac7a99b69829b43360a893e4a593853bd47cb3481a0e7ca22a543892c549299aa50cd5392a3e98af957cac8e88eafd4a24e2b4da2654b1d66bec5391947d155282457e5ebf63640c82d6ccb1231b938974c43dcda8a86d53a6c568929332b26d8e5fa963a2f43eac45f844ac54f1b2625e8895892b47d5b0514b036685f94f1b0bd3e9163145f98b1b53c4422ccb4b91231cad18e62a9e57051124b8bf3154b0314518e62c865618a3155a8b0c992a6c4a4aaa652556b2e67077a85ec649ea33271318d8ad2f456a4eb18cb34142bd2fcad4b8c909594afd4b1d7dcbc4054219244b34a5568a53e55e4fca5588f5202bf2c4244cd82ab66615e58cf4f720b1f23b0115a5782e87e31cf73f58863bdd4a27aaf7cc942c6021ec891ee4bab60b333e8cd232af0898cac49e8a12953f9487aa7b1d18e5fc95ef031ee3ddea25e7a9884dab4af07d3d912b1928ad0f52b4f644cfd318fc14588f71626d142975e8a14c57e25d5f014c81facd5098a22596b119a5889765ab41f29147622476024756240c5891d2cc151156afd1617a5f962988ad4b94b1d056a5ccb588cd5e92714b4525f335fc64314bf52c45f73b)
(k 9 15 0x14228efb5e92b143475f9071f665c9c2857e5ec4c5e88360bd66632c2fcbd50cae2a136c11eabd7b8999167dafc22cfb8988db05eaa32367d83ee8ea3899eaa91f63ee224ad1b22deaa56294b46ccb3ec51c9b3e864a6c7d3ed122f52a2f58a4e4459f74750c4c5e88965907266a3c6542cd589190f989b145284b1fac112b7c9397eb16261f71912995c1d9aa112264a363f5291833d1f695a369cb1627111064a5224ad333dc8da32889d58222c83a22a962913444fd116c564bd54e28444a642855e28ea15fc94a397efb01f2597dc657a5fccc8c89d3364a1fdf65343f4fac12ce7a3f41371364c16662ccfd3ec92c149293f7dc468eb10579674782893c94fb888b302cc94f6142529ec8b29a7ca7efb5f87da4b4548567470962c4b32951614a677db1e26c506697a3346d599836b1f6fd8ca3682c045889b89892a845494ac588bde7687))))))))
(br 101
(br 87
(br 133
(k 8 13 0x87a424d10390d54878737bca41ecc57b92a2c44eb24eeab1560f2954b864a5e069193725d66571664860651a1c809ea25d152ceb2454b3a391d26ea3bd64613d7ac8cb3648f92067b2cdfe51c9728cb3b589085787a464bc0c649214b83e6aa57879cca32ce9e991073e6aa1673d243555692308390a470710eb38082855541c1cf91029710eb38cad413b574850628ea7c860620e0e27aa92641d67aff8a8439fe8328df224283a644c8f655a74828b52730f9e9d646d1)
(br 145
(br 98
(k 7 12 0x163293e490821a7d62c90c640425e569e9eb0f41d5679035a7d9241cf9414a0a6b01454f252c8da9664962ab94d3c4f87d20e96a44fd9d894c1e8a4a5ea18f0543c16f2981a1f4520af5ae90741448adc809922c46b414f90d6c94f8915bbf42c50593a9625425486915bca69e8b14b639074884e95a29db44f8f69128ea793e52cf67d6b91b1461ad23637f83e56ea3a0f4b0f9478f240d0794cf68b25)
(k 9 14 0xfa28e4aa120a9487b0fa9f3c932ad07aaae520f33d47d193d5322b53d4656a0ff0546d0329f0f4542a4339ae0f70f2b9f67a1f53627c7b07f1ee1e5756c7e4a12790947031423e8f70f12987875265ff1521e254a38e9ff1f68a748f8996393d525395a843e4a5a90c87c7d3a2d4fe23e63ab4fd1212b93e26b0f0af214c82ba3f0f9281567d9095d1f68a7482a9614264aac31a7cfa0c73dab5164d4810b7214c9fcf216a812641324eb5cb2638ee68aac494d14e9329f5182064a9d03f9ec8192a8440ad59a12e5ba324960ea11295593e4099224440a8e4a27cab14681242c968a744e9424084eb249155ad49096a4851b58c68c9e3a1a2911a2a3179a787727da3213e907244b51fea30913fece5e6772117916e4251b453a9935c0421ec907955d1d297a816d227b0f223ca32caac9f80880b242b82ba8ef50ae28c053e790d78d9013d546164861654b3dca69e0b235bd4950794f9f42c8fd4fa84949297a84f9f6034116e508a11f6024044450f3f4ea82d1deb5d459074644760682a1e839056ba522c32124307051358f70343e8ef507d13a3ed3e6a27427cf27d9083ba743b87b6b98e7daec05321423f4b31911e4c88123a7710a3a9033d5b88e9643188f2c9f557015a90f2d5451291e5ea4a9748093943e8e4e63f1d2525a8a3132912d4d6264fe14b40d1e40ad50f2ba744e50226cf24c8ff28e7b50b3431c2c92aa3d055632428d0f289e53e123071230343c4cb1cf62d25a98f0116a63c0c18c4790d56264f70f2b9f64ab1))
(k 9 14 0x3ded29720a80acc2c464b1501358b33f8730a192a0def071258fa0e8d8c547c1428392c1c9e98a56c45eef91628a98a47462932b341e0612749622c51671f1258891f82c56a618b0729a43d1f7c9254060e831252660221e7e9f44f48089256c85053eb258ab39da7c809ee4164e4061e3dc3d53268d1e0618a809a33b1ef5318a346034318a8f9ef034b9451ef3b23628f4b46d62324a3992a2c958a7bd4c326524a68f03838285ef2b1a31d29631468a84e60a98eb4687478a8f746c4464a1f58b3b7caac27af747d2e080a0ec651cc5a58837bc947ba1f29838f927647cf7a99ce360f787a3e9711d328459e4a9569a315a182c91668ca51d1ee8fa5c1a34794c1e06b71036292b51c359194ad070109ed4e4ac58384cc645a932ad1279d87f57e37010f2648a915a4851ac992b156647d1b0839ea4295a37257c80fe79569162b49d68d241eda2a907f5682fe3a4898da29909f2647521e7a588a32441e55a808f94898c27c9135b46965fc6e2aff)))
(br 102
(br 88
(k 9 15 0xfb4cd2728e5bc0c9993b4989d5bc3c498ad8ebdc87a06639ef0b20213da3a7cb781925405ee24efb40e3220651d1cbca867d9199da4c7dade1e2669f21e7da4c49ade3624ca33ee1650c4f88b5bccc5a91b49d1642d0f63a4c8d91b4fa16a3ada248090f23b033ee8e43c8ea530320294c6d6e1167dc9d0f46e7611f9db1c45843c65f72724ea3a3f0346dfe21cfb85acc7b892bdd0608b80a523de4b2f8181be169b1ee3f9168712f45a7c639054a516b79994742d291fe4e93f2559c1c4f96e23dae0f29b13a2d536b724a999329f0b716cf24cd3a8f81880a7c2b4f54053e40d37412d28d88f27e1f25136b53394f3d53d13f2729f0311e4d9014953e790993d8c62647d4fa74fe4a43facc808998ca3d8e14f26cce6f125339339391b6ba7d4614723280c9cf68f28e839bc1eb274792720f33b392720b3350a7c41d422530556899a527fa847f9f6ad8c828cfbb19bc82bfe02c70b24d8597a84cd1e9b449474f4aea43293ed3356add1723)
(br 123
(k 7 10 0x41c4c6028789385afc80a0a7ca16276476025353182a168910f44be526b510541cf943825d331d13237ca6164754d087a249194be526ad0914748da3f0120285a3623c85cc63a2066f23a7cad63e894d880ccc38c3c83a448ea1e48a253a4cc3e63692a534323a829f31f0a6a771d44bed5ab7)
(br 133
(k 8 13 0xa32f48da1eb324294ab424c48a028750894863ca4c2a15e8930b263a1c21e36143293e42ca265a25cf26f56898a244489124cc2ad0b639a756f3308ca5d7a21c975696e2f44e93d44c742669d5bc661e23a8c839a265aad07344acca363bec25d262751b5189d18e3da0e20d2ea15e82747ca4683cb666819fc3791b36a5c3c881de4752265ac756a64099226629363898a6a9e9352e1129c893b1b1c7c91215a50a4c89b1c3cce0a32628ca5cea1328ca5cb315af949d5636b5)
(k 9 15 0x15a93c151b43c8c95a20a87a64b52de623ecc72c63cc3d1b5991b0b787a544cc649993d87a36ad7c9053fc4fc8c3fe5a82be4438829f29312b8289ac65f28718e51bfec63fe36b511b43819e770f46d2641482d053e31c819e4929f72d1af1b7facc819059990343e4a2b420d5ac725df643c6390f3392f6346d6ab744c7c41d0343887ace4643d26091a45170312a49c3d6e2b45b85bc0d0507956bfd67250a325e323fd6625d5a43d6efb8f89327c3d92e12f40a1c9f838970b69f91ab425d26438f54faf40f70f253074a87d9e55a0b294c1d0540c39c3d12b799a743fcfb44840d3397a1c81a669f24a49c9731e667da4c49d1b44a0eff5093326c9492e9309b2ca24245167d9231228b3ee06225233ee1e2047108b91a0e5912e45a26669d5b828e91c3c7f3c893bfd13251265b9fefb0438ff63c9491a7610f27272c77fbed1248cff83a856648c25d27191261669350ca447cb34f8fb2cd6e24e8b46dfe0fb22e7281268b32366f11b979fe31e467d12731d428b08fce502fb3188b94a2427cb322cc77f90f31e4625e7fa1c8f9669f369071feb3133a48c71fe7323409e55a12ea11233e8a17d99c4b8ff51907049ca4fa97488919269750c6c2de52465f69d5e8972cc33c8d1b1fe5b96449c643aa0a31c8b28d1b7f84760699a2d1b0d747d364bd8d6e31c970979da36b34989719d1b43a256b01))))
(br 107
(br 90
(k 8 12 0x7fcf451bf49ea92292fd98c143fc8b1ff1b44c542470f11225d930514691c555643d035b8872cd0328c236878cc55fe9d13655a3228d42292a11fe4ec662a46418d4646c9b3d44ac4449562770f49e0a2668da5e5e1461333d59c6dfe25c26e0a589466707f28cc71b1569d91c0482a222262a25d150a38ea228955bdc4052e035c8d133d81899a5c1a47da5a66a333882c9d332224053d8ec0d1620a16303416727d2848e93123f3d82a247e9fe47447c8e07194e94d101445133d07d2849ea2546632064760288859a849928dff55097358974387fa2546fd8d854c544f606266031d29244c149ec45eecf)
(br 84
(k 8 15 0x31cf71ef1109d28e470f0ff4558e1e4b724a494f323878c50b1879a5c96471f4a4cf8187ec542ce7a8aa52b133e362c45bca52f21ef920629b3d87c8c81b3e66454ab33dee6f0c54f827a8999c556e22af70f79dc3c87ccd2646c92a7b0304492afd8da06b720629f2d12efd88b159e8b07aac6464652306f4ac759e1f2f71eeab13b238788e8a32ce7ab10a38cb3dfe9921e246b710343d6f294e93d4648ea25624a455c6c96c458a7b8b73fd231273dd265bca4a38a391aae2a18a58a333322af70a639c6c8da221632dcf6468ec0d9efb)
(br 78
(k 8 14 0x7ba4e91c150f1233c9932521e80a6451a36879eefb1291273b87a0624c1ee4287d3d25829fe1564fd1c286999f65994a4c24c7951bfe2a10f4b9ec51a7c4961eab91ab4405ee87a0621e7b11926479518c91e4fe9f1f687aae4625e9191b7fc94ac84f95682c8cffa4925949f40ff23a4a3294bee2a46c4962af71258287aa37257fa8c24a8c96d1e2847a9f5470367ac411e23f4b574f72387894b3e06247031270f99833d232dc0df609382c3c4bd1d7da1f3319f0345adc81a7a40d2346d9e0f3238a8ab948ff2068db3d1623e8aab4f51ea694645690f1fd63290933e92341449ca5ea799292128c93c149192367c0c4860627d46ff24649c3d32b3)
(k 9 14 0x23701276a9bdc878879e4f72471b3e887a25f6c50898fa02508829131f10fa0c0532b30f99ea0a13e27cff238a86f25e9190d1f13e43ccd8a445152530f21f054983ee228aa76872ac48487ced1622b6b36a4deead0f246ca0c8c456468da24fa2363cc8df621c7f923236ff80a648da4a46d1646c8ea47033fd32cf598918fb48dfe7928e0793ea7e463ec8b7f89e9f63e8923e47c8dbfd0e1f4f54f88923ea3a467955b148a956f710f45a664548abddf6935682972349cfa99b3c88a9a598fb4bcff8a89940d33678929f65d1326d122ad08f1dd562228ad759e404f54953e7d919e455879454879787707f3186b4cc7f3ca7e46264877f81d4438cea1a79f4809fe992467fc959f1b043c6d560dafb24b2f8a91b23a994cc8e8fa36c959ef758a8c4493b4988fa4d014c8415331f45491c049689dc14f912582c8cf2c507ac3e7643d1595bdd561fe4bd13151464550e22491a0a7955b143e51543956f75692324ab309336d341be467f99c445054ecff598b187daec96464150f099569011bcfb23a69e44769a1272f8abdd62c7))))
(br 122
(br 78
(k 9 16 0x5fc1c9999e43ca391d9d3121e93acc4f97e19f0343c43d12f75b90f28c94c1ccf5894733d2959894a0a85b3c3ca52bd13ead25227e4620c94a328f67ac666610794b87919ea358881a4ecf0f29f25d6623a93b3d7e43c81a0e8593987cd43f92f2324e3f9464b8917bc45563dc43cae0ce7b8ff4983883bdd032072967ac4206cf3390f8394733e4eb31298399ebf92840a46ad121ac879a483fa4e520573ca7e464a485a474967ac6667d19e12643ca44fa255a3fccf59834c3cfd2242fe027b99e46d0394a456e4ed0516f29059a4824d7f3394c1c7f96eb308392f4cd2b48e0a49e2259a48a5a4e81907999665240d274ce32cf5889327c909fa4ee1e39adcff54a2c42d0f40d222067f1ee5b2f8e640d3319ea31061659eb110b9893383899c2c4f90648c0d9ebf10767a16b39a843a1667afc8599eb34092712f1b05993c1425e3699c2c5664293a360fe8309ebf15a9799c1c25d073de761fc73a38b325e170f4984f0ae2b60e7f20699a5c3ba0e4b97c2acfe519294b8b12b667279196b1665fc6c598b367c0c21c3f80a1667a8dfe99216678cf11b40e5307559392468d92387cd48da1e46d0f85cc443c2f99ea34cc74818cf48e1683ca57ad1)
(br 84
(k 8 13 0x49c83ccc4ce0f1b05b19ca39e88389b0ce8f919be661195e9e43ba0e59c6d322dcff0b32691240e5240d0fa392399c741d646a3847c8e6624cb794bf516b10b1a5e464ec83cbc948d21ec9f2fc8d16c512e28c58c752da6a5212e63d8cb1907b3cb60a15c8d9dc4752db08ad37a5d321dd0708981a1eb70898e9292265ac768c2c535314995641d6e4bc11f1da691d8292d5a6530b21e98899ca52f83c94de13187899ca60e932ac27a8f8ea5a41c9794a630b4c8a393115b0743c979da4c50d3b87922b7458878df0b2164ee0e93041cee0e8da161073187adda2f7)
(k 9 16 0x19e9922279206918a7bdc85a527910f3cb1448d0b3ca364a89340deec93e8794143e93b36bdd32035c8e370133da2ab1ee4588dc04cf3dda2b70bd11b9da46998081be46790c98da1e43e0a8962879324aba361e61e9985acc99859a24991338dca49d86f97921919e60217a790f2438de990bd3ecce162764465e8b264859bc42d113c8a6d2499af6527d7b88910e829eec9276979338587b91899c8d0b379e58aad0f711a3dd12c5216d15596641c489072ccf3011332527d83bdc2067facd0743d0b3cb1462a162adee8956823a913788593b87a4cfa890b70faab488496c67d09dbdc9d9e4fb3349c1c338933cacc21e37a4cff4487f8bf43e769325f338393b59a2d62c72668d899c9c939fe3390e46d239489f21e6689246b35891b11615a5ea5e372f1312ce36ff02acfa4cac4a0ab468932bd938ad06f26e36bd4bc8e0243c4bc8c2ae2225e467fc6c87a474122c46e5e25c9f91ccd8a111315318daadee2aa94c6c48a6244a52f7123559293790e790c75e9124b8b13790f330ee1f4b32f52e438894c5ee9907ba657e5eb46160bd245013cc9c25f034cc5ec9cf21fa3eac516870995f9110eb0b5ea5c23abd2c6660fa475a2bd11d99ac64e670c58189997a58c0e3a2f6221331d85bdd9ea3)))
(br 127
(k 9 15 0x2463452659a745997e688bf2b4b37d8cf34449bed5224ccf0fb4999c21ccf479660b2bf3ed269d5a9cc6782fe8691c555a1f69348d6233c6797e455f6935a8b1276829fc80b3c8759a2c3453e27c875684fc8c93588730fd1b50745a4d7e27d660799097e7316c49bec598898a8b316c918088967a2d6e282932cc5bbec991663f62a4749167a2c4982459e8b1cc9ea4d6ed15489d33cb30fe9b2aa33e422a67a931361fc6749ac43990133c93a2d26bf0ad284e633cc622c7f1424499d2659a1d6b1b0d12a4b585844a3c7d3145a93a5bc7c2d56f0b918992d420cae4f88b5ba756615792a928cac445afcb3116b72364585091268ce45f8d243c653a49439917194cad4958d1166479a33d8e9254b468adc9ea2d22a967c0c4057e314890b1918797d97e7d4f811f193aa02b517f2567927069919127ca8ec524e1325a97b318d8fb2d647012af0b3b90b0c54063685cc41a66e53449af64e8595317f578dc548f856c54c58d83aad4bd85be49b90193c8c1f4b58da8e2fc46489348fab593b3cce4544488c9329d0fb569e4a0a262a16a890f2c57cc7c8fb3c5994767c0d1b0c52f4b52b62a59925202b5679192631f07f4fa022ccbda395b157dc9d0ea31663e446506b309314b7ca1ca3b18fb15a9996a24918ad59ac63e146fb0992a5a31d14348d1621c439fe5aad8a92d1e424cceb516650d46fb1524756e5697ed1859150b3a3a5628c875692d2b52325166568919f279519f488a2a2cc43922a396bed8a26c9348c91a8c50926518a124c43a64ab63286286ad20eb1958569425d28c4cac6468b0b1919072ccfaa69072470516683d148ca434d569e602c7)
(br 142
(br 77
(k 8 13 0x21620b2309d28e6f0b3380eab52b8df0b0d15eb3d2e4044ec14274898288b2760217ab585a5d6f330cf689294546885bafd1254b3e623243252f572aa68cdc2d56e9bcc6162d4a316ab70fa2f5422ad929780c6c8596e13a85a3eb79193324697c042dd124ec7c2f4ad3e89d5ac2d2f030898f93348e2a16f2f2432380824d2396a643a912b52c62ac36a4c5fa265ad185b1c125a6aa4a6a62b520220244ad6633b4991b15f8095b88ced5646c2266225c8980ccd035b8991295e96a4c91247cf42a4a34c96b318585ba2c28e161be0299237250b7988b1284a982ccd9ef7)
(k 9 13 0x1f48f87854c3d1b7dcf4878bf28e16d10c72de530123e25244ab456cce8dcf616252671595585eda442d47774996f1b80a5c9485fa4c5f9564f4bf5ba761e17e5bccc5f8932ad2e2fd6f1b80851afc9717e4aadc338ab2fcb74ec3c2dcab4a94624ca35fb1c4994f4b8d15bc6e1731163819462ac87a068fadd3a1133d14616f639ea3c5b95651b46160975a9ac0eb1b2757aa38092746d031530f0ab9392a54a24324b1a5447ec6898791f81c948fab419e068d96e11f331332163855d664f0158c8c9594f3e9123f45eca57e16e46c5ba755654a267a2ac31d625f9269918e5b98d29568bd2ac8913e4797e46d2e63a66022ac55aa451849d0b35a8c93a4d7e991268591b5bca5a3150531cc635b86323d5615a948ab2dd1f3d0bd94c052e3ec548ab2a5133d15624d33018a844a4cbf15349ad4959538d95351d4f858939daac4a84ea567a13a95a79295f86311e2565333095948c75344ade62f702f4bf4b96f0b99833891ac4bf45c064e1464999c4f92651cdc566032712a4497e2d4fb9e95550850af6022b2fd0a337c05a2970d14b91622cc62fd262fce6b78d93d06727546d124e4f5564f490b443467b1b4bad453c8b338894052593ac419eae2d4d11a2994b93d4a64ebf2022552f2fe4a2544ea267a22c54943212c69527a44a52bf68ade0617a5aa3c7d1522aca94abeca78fa53e17311395154f81c945b9623ed7a5ac05eecf))
(k 9 14 0x1070bf1624397efb8a8bf4ce1e203691a3079da4c8d9eea7849ab53246d1540df646c224a3c55073f90743a75a2ab0aba7aaa24d3b45856a4cab5a91592c447ba622f4ad0bf2d4ad2f6b3018a82b5ee9783813b2599c1d1513a5897b0140d3e2245aa5d1115a3452e264bd80c54404bf9285e93abf99c1d272f1a246e02486060e6bf8394f20f3325a40d3a41d03202a35eb46522fc94a927d126b507d2fc894ec9622cf1522027925d5a27a8f588b127a6289ec6c4ca7602405a2bd4f8fb0449fe7ab10b59e95a68c544b8fe2b53d3c85a9f67f4ec055628c991628b07d5897b0120683ccc9e89722e02b512e518ab25d6ad167c8c1056793abd2a483926918751924990e9d85ad482a022d6169693a13b0540480c1d16b799880c8c9bc2d4612b82c7d15246224919d6c648c9c922d196c2c4c90b48d6a45c058e12b152c99485fa459f071269d894a459e33e46fd16a6892916ed112e25d6a25d7e5bd55222acb72d5930b0875e88b5b92f2dcc921d6a16b5516b0b4a57e246b52468599ebd51c06364544791b455a30b4e43461667956548b1a769342d6b2b09d5b92f5ac05ee9b)))))))
(br 89
(br 133
(br 135
(k 8 11 0x56ca6aa2fcb5808c7276321f68bc663a10e9312a46489438c72757f3b47e62a51195a89931cf62d49e97a933150e3162e3145a88753cf4498f6bf0f649ab42e68753c668a126ad4663aaf0f64b9292c489438a121c43a24578ce8da4d6a284bd232af1192f56e284df4f1313291228caf8ca1d4e4e5292b42267294c0421e769c8449cc429beaf1907321d7b318b844c741ce77191428f8739dce5f6cd2222de46112c78e94d0955bcec8798857d1c97262874c9471bc55cde972628ca1c54891c4454c7454cc49a4c54ab7a78992549cc1464b343290533abc22c6690a7317a8299d6e47451c6455c6cdf4f13f9c9314e6321a5192a636875389d2c4b488919b578ccd49d95d11369a18cd8dcc62ef5)
(br 100
(k 8 12 0xb74b43396e8514a4ed9a931fe4f63b1114e29cda3fbd44596a265fe0de852026920a9da4d9a22ca7265ea9714a2b53d25c9ead63a7f81567d9ea5ca597e6d0ab5394b8b9fdea55ca712e5acec4d5eb1766c6c4b87fa5c949ea80b348ea434f4587aa5d324056b0308b94a0a8b89920ab549866a9c538bf8b9fdea2349919aa719b1727a829214f59ab58088b29c4b91644d2146c5d8aaf08ea5a4d136668fb2919a8ea5a899892d1171140caf569313fc94b342b4bf57aae81c760227f1d23a27ecd94a9deac7)
(br 86
(k 8 14 0x3d5210c5439fe8e9eaa90f546450ca68acd19ab504caf4b1485fe2845a9f6936688b2ae997aa5c7f87f7a9522642f67a7d4743faaef54b824e428b45d9a08749b356b1b07fc852e1fe974c9451ff214584de528b66843b356b0315751c8d882d3e06ab9bcce4b866a8418b5796bd62e33496bd444c0c66845ce5eb1b43a8c4e84bc847f2b90e17e8724c51890a1c41cf329a2b1516485321fc46a421848da29218d88d25eae578b87c93a49a04995aabc21cc557858a1cab5092d7a8ff44c8e9397fac532524f911543aa48990e66a256a099b0cb45151d4595531452a265a2967f11129a5929a288b9ca7e96a85f6c7)
(br 128
(k 8 13 0x8712f3f11f284fac722e4c96a5ec6c46d465358e9da945a9575190355d3f639032769bc6c6396b3f1325ad5d371d08ea428b9f91d47ca3c8448e9b392428ecfd8e28cbf474518995acf636ff0bf40cce458fe1b50311b4fcda8b1fd824fc4ca2f574b84e50e99296aba9c1e65226c870f27317b29a58a1cc63717518a5a7ea763bd44e98245ca706f4d99c3063e7aa1e96126b53ec948fb9d86d7aa2e7e4e479098d2d4523339509ea8b12950929ab89b8f9297acfd8e485292d60645cb522e3696a8b232a316a2846d2d5160df1722eb729ca5a6e87519644e62e53849a256a678db3446891a4294c1c5ea52f52ae2f4cda5c654e4f4539fe43a8d2131d3252c2059b398b82fd0249964204ae1ad261ac711850f1927a7f86b8ea656aaf)
(k 9 16 0x508a34eadc5192ebd112c716a21c509f43ed5d462246516a4ca6c438de7d63c4c4c94217aa7276321958aaf0b1328b545caba2e6f4d896aae899e89ea54c10bd4da848d98e8998851a74ab98e31cf65089dcfd1334926891425e94e8bac632cd12e4fc4bd3d161a489a048991366a246798e4e9134a4936697aa15389755caba8d32f514a7f89dc659a7a82f6631313144858af632cd11966d5d462425fb1496bd43354f19578c519b3d0a32d5fe66c6496a32f5818ff232cd25af514e8b96aaf25a0fa52ca45ecc52d8999a29cb725a8708b94a5b177a83e58a8757d2c3d63e96857d3e422dc8b2bcfb19a2bd3ab58ccfc27632464f5458ff3d53213b195ac0eaa1424498a21d573ea8c29cb745946484276d65ac6606ff09d8c98aaf0fb4a94232931448af0bd33eaea38cb343390e4b897146b74593229e8f95f4b19a45cfd4ef59ca0c7a8449ea8ca0c5bcdd3a05ba26327ac5e5a464f527a8cb355e16a671322256a4b0f64c94e4656aaf17e224bf98854913119e8889b4b58c87f7aa2e7e0ce50ca355d2e9919a55cce0de674bd3c224979ead60653c9b16abf24251889668b528d7f311115b8cd53cf45bbd4112cd16e5ea6e624dd579e85f9b411644d3d6ea37a99e36252bf25a3e9421332d4fc96a7e6744cc42be7296aae224b7ce451c4d94a6744cb5f7191624493f53bd58f1d)))))
(br 125
(k 9 15 0x1190ce898793d648c513b45a4c49a367f56833c7d155a8276673251254c7cced5b1f12981917476391f096a24ad8fc5c628f245d1d461119ea9c2c51e338fe116ab53b0493a2e5389f33a744e84a51f31d2e2e91a8c55a46c73ec4c8b93e6491b0c74a9471f45e020c7569932915b151172b5461928963c7e2623eb70b74e96a3f9264f4a967c6c192b78f8fe67b1e3a9b0fd43cce499293f96246d9e21efd4b58a49c2261e62c4cb11013f8cf33afd3a46c6733d15405130cf33afd6a25ac516e9d2468b9fc438c5113474ce895bc7d464a4c5089649113e55b1f1012c4f640547230a6324ad2fcf6ab11d8f95a116ad07956ced8a15b3b1171d58adc2528c9132d2c63acf63a9411158a3cae438b121d4e4059e4b88b12656a5c7f09d2fce62fd167b17a5a9628f12d284fe13d5ec054e2d631af63ea39391d222c523acf12d56c5420cc92b52707d5895b393c98220c10ea344d1262ab65b1f14693893a7279132c18fc058e23a569fc80a3ea312667afc8aa3f1317a324fe5189729c875acf636ff06394687a24ad9288ea6b0343cc728e3212681a1f251ff190b78197b1d11b49887ad68dc657aa79e881833c3e769310f9d97a31d0f7cadc2c58e2f6072325a28e4e21cc98dbfc449394655b178f91b10316250b1e32831125088cd1e068dc759e19f1f24a33cbd1ee333f49d03149232bd538a767c6c93a724fca38979dc9e324e53d8dbfc18e722f43fcee1e2ab3b1fb492f64e2f5498dc5c16f3b8183dcec4e8cebd9393717b3d8dc7602cd)
(br 141
(br 103
(k 8 11 0x5fbfe6292853bfe7a4953d33c7451850a956a40c8c912fd112f966a7c918ab97a9b8ba4e27a284bd9ba6e3a2fd3950c5ecf5fe45d3b4749097e224999ebfd6a14a4a94e4f9cc24ca17f8a1538a714e5aa84b28b1fe137498b84296d6226ebf1fe91c654229c872468b9ff4927d12a324a5393d2263a16b072f450a9e46292898b99d9b012522269292851ca5238c84e9745ac453b0b51969f239e844cc45486f4c8b588cf40899ead623197e9494c5192464d9650f645a7633212928cb3422d524c89d2c4993e92326437aa52a1fca316cb522d133d7f899132791253e96c8c936a10999e93d44ad43fd6a3c96224a45a86322853628c5aa2cae9173fe925b44b3602d7)
(br 128
(k 9 15 0xcd25ca523e4f682c917e4853d2fd5e669414ba4c528977a9aeab09ea747aa8ccd9295f0cd4993db7ced1613a518a3a9b5d4eb703266eab96b3d5797e3352e4c53d1324853d64ced3e2d4a735c97558bd19a51c94af9219da2c7a912a75bc744b9ea57937669ae92a825a84f55e5ecdd271364ca0e9392e15e4dcdca0c9d3e22d6f6f358af3d4d70d73dca4aea4a49464ad53f3b13b3d60e93aac5aaf4fe12950893cf5195eb3466942d71595755f66abc92851d354b98a921475352e7a4967ef553c8c16e45557508b75ea8c2dcbd51c75362fd27474a14ed4a2849d85b50a25ae13949d8b4b23b212fd5e4ec1bd12a127294af49da8226d5bab97a57276a0aae4a57a6b07ed2512a76685792e3fca492a433b0895ba425f99a205292657a3354f317ac5c3d51d4b84ccc5395193b4c57e46429c939fa76a0c94538895a94d51ce59a534a6ce40795792725a6cfcae94922f73a6cee42126b528c669925a953438c9a685aa5e765e90c4382da2c979d96a5e9767aff)
(k 9 15 0x3d56e6bc3d031571116981893878d788cec2dc4bc3c4ca7c5b93e4b956c97a93b2f59a4ec992adaf23064add163f8c94b8bf25d0e4c97aff09f17ab78790f1eab71aeab88866992af21e7ebd49921ebd1aeab918bd19a9f0cd7ab5c1fcfd7a95ec97fa9c3f55e2629cbe6264c4fd0c953c45ea2fd212f4ad121a6b25fe2bc9aa6290bfc98a42f58b89dabc3254ef513e12ec927ca77ac8c1fa7d4487d56853abc21cfa9764bfe7ac522e539263d56e24cb747453926af14ecd87913334538a32856ef5098bf5035bc745b90e45cfe45cb75393b49c3cce2ac45adc5789758888c5c7aadd3a5703e9ea9d559273d6463d62e7f09728292c1e765b8a12259a93568496069b29481b344b8fef510e4b83fa1d1757b1449c872ae9713d4c87f92c1e7619a8b5ba4c44ccd3155e2265b1fc6d27afd11a4ab35eaa7649171ecab116b712e438fe7a8b748e06b122e579177ea224f48bbf5eaa76bca46288bb15254654a98a265042c4aa28d4a2f4fb494c44397a4ccf5fe28c5b9febf4f63a45ca50b77cc4d1d0b52b8bd3f87f2d526ff569173fdaf1526a9e87c94f1349c88bd4d75586ba6266a2435ca32266b99b0f94c94668d73d62294a9d6e0996bc3cfd16b110c92b50e4853e27c9366a4ef99d84c96c4656a4ca5c3792ead0de29cb60b5439329dcf52ec907f438734c8b616a872429ea653b4bb5dff1f)))
(br 129
(br 103
(k 7 12 0xa39af234742252d63835e4694d2c948fb3b669521ead70fb3b13e8e929465ae7b1eaab4ec94242677a9216b95624e4eccef52d92535d523fc24b236bd2d463fc55c758e9911223a899ea022ca10f192fe033b2ae7e35d3ab513b48d3a4a5420fd4860ef5119a3b34ff418f50f649cb741e46cd808548896699c29444b3676b78e92752cb48a7c65fa464f553e425acedae8b)
(k 9 14 0x4ebd60a8eadc4d8fa7a99a6b89735ccd08945ade3b3b08ecfd274588b9dbfc6089f669ae19a9f14b51b5cd609f9d97acd3fc8c9e9054755a52cab7a891c1466cf48e8c790bd4304f655c64fa4f44f5fe8ec6460bd53224e66a3a8912127b1d66ab5192328e8cd90bd517471fe91921057c86767b18eaba38485eb0505bcf54f7ac8d164ecaf15aff92b1489aaa224c935cada49133342dd12d79e9193d42fd569d05798f6ba39192af3d15e8398f5527b5d9da4d320d74748ea2d6e35e473d08b558a3a2d6e91bd422caba434956841e76af112cd9e95f0ce6395e45957471173b7aa4e821ae64b04838c163aac579ea43cc96684e9edaf2313a1b54543d163048b3149d2badc22d6e18eaf41c58a0a5f94555d9b3f9da4e4b290f54753219c4eb5cf54149f93b1d5b892a1ca1a830513a44a65fe3d4899eb2506293a44bd56f0519a24ab77a8b70f5929edaf23a594124a8e893a0bfc5a8d75164aa0856adc5a89d92b5e97234d843cc94495a31cb782c4c4b98e4ea0a2de46f512e1334748d8e25d255bc75571f116125639164ebd55647c7a99b250d7b5a2d6e2828b0c14392699145439263349d5b95783c96763349919a5aa2c13b3f92916b727e93a8eab15e35c8b6697e4b96a2753e25d561692d9fa90a2d6f3b8e823e9b4f4f6d73d4669ea8b1329d9563357ab516266863ac4a31362de763db369a07f7a93b66c1cd718e6b9ee97250c717a7f4a8d631d6252d4616e792768966d064701))
(br 137
(k 9 14 0xbda5a7c2b62e45cb5112a74f96c304cd4fa467b1823e95aab1626292625291a9c66a4a17a52deb23539fcf614e9d1233e9eac15589d09d668fa6715649b5c2859a51c7ac8d3a23e9ea7c919eaab60a9cb70f11f4a50e628b54984956f4b358264b527e7d9da4c1fbfcb623a2d49964a2529455362dc35cad44c54b10fac520e2467d60a9c35d12325ea1ae8926d2d3047e5b55b1c3fd6a3fe4a0ad3e96a4f5322d456a662a1927d266525b4994b13e4a62e5b26c929327b4e821e966b0993fd232d8bd4e4929eb0f35c83899235eac9a59ed4e13f4b11a7f9261eb174f96c51d272467aa9cb627c41cada3c94a7a59ed8aaf11f15ead1be2e3144491f58b34d74f8b727d2312d4e4d78b94719b390858c912d75b8bd2bd3f4b35927125abadc4a696d724a7f24e274b18792526527b587d2648895f25a5d1c2dd8a448b749c6096f4b928f510e894cc7c43c7d3345bb5d3a51c3d69739123a5b5c948f591c3d820a1315193d6972357a9cf623f1748c5b98f1d11758ab536a3066c960a20b3f49e92494569fec72330f9d82b64a8ecfd27889212228ea4215b61524c992cfc8ea4b0f10566c9dea23a919ff3f11d48deb0f49c4754b43d6e23acd15e7ab241a5eab7919fe5242d4d3113d556a79e8448c97aa9c55858ab4c991864bd62f272821eb4749883aad4ec712657a770f9488b89fbd56e2522ae42f5a3a0c1f4a58892621c935792345c93a43471173c913297aab43f5ea29c9321d1757b245784855614f3982c8dea20e9325287252b79dc3d8a25a4fd26b71424152731d0f4990f57d1c8ea1e2bd5b231ae56849ab4d79fbfe2a8b)
(br 165
(k 9 14 0x4044f8c75690764931879274ee02a507f29d92276022dc5bc146794f392b429e2282b2429d8301458b718a4e9171567d609fc5b8ab1ecb74e94f2c4838f61ed2a7d60a9e1e26c2f4ce608e6a72b4628b78fc3c1367f0ce5eb3e2e1f4459824b13a609cd4f0151bd427a2c673197e8989ea92949494f553ca427cad51c7c9293e9cb3e0a838928929edeab118e5bc7c92a7a1bcb71edeaa78789ca7aae97ab51468391f63c948fd04283273f916232bd282f551c5c28e3e5251941d424f5074657a1cc8b1ec378f634a8deaa780b346787b3f892adc1573d8f93d7aa9c3d9fe1e4058e0cf1f1fc6693a1eb054a582a727c13a829eb178f90553adc4e96226d427a9129487a9427d3c87a9327980b3d46d70a794a2a2b4c96292733428e82f580849e026b1273598b074f89d0cd1ae8233483bd64b010ad4058e51e0ec512943c7ac05461eb0f1eb394044cb5cc982882ca4928a1325eb0166a9cf6af)
(k 9 15 0x359369d29c4587ea3d079db141f4b54d90135d5626c6b94e7b578f507ab144a5eab188a2a57105a39fc82956a71ea14ef53fe724f4f58eb3c2be3a29cb77f8cf284af19e5bced9a19c970b6b712a58a9deb0145cfc51911414a33d8a31ead71434d5eaa4c062e22280d042bd5a415923d4de314c94062f5b23a3d602cf45883cf4c523b0119e2434962a03179d8ad3250135c29d3a202c13f917203411826b992a74b9010573f5620fab1414fe53b2516f555c9c8288fa8ccd4490533494a2cab53882d244c85b92cec4159a7fa2cab58820a8b57ab58a1ff391124463292c759e15e990cd19acf3fd420ad82946669ed5e8b1aeab0fe0cd92a859e9b80b1c3d4afa086bc7d3215f3d1398fa7af55383145754d27cff018b96c4c9ee764453b2bc5b86f3f858add4ef545853a544f5124e93d2754ed70973c8a74591f1fcc529cb16087f35c972dc2792aa74ebd5570f)))))))
(br 85
(br 107
(br 141
(k 8 13 0x9d86b57c051f06b518a38f91f22e459f7294e923222b553844891c853a7312aaf1ea4a94253cd68fa8e02b722243e4612e91c454e2bc3455e9d29e522bcfd44c5a94f118f88b1ea4ee3a972bc7313a14ef54b86b57c8e02224ad04896a899e88998a027ad4c18d6a7d853cf61f237bb247ea2621e7ea74af21e7ea5ea6112d111f3d4fa405a353518326a697116a90a0a26a6a38882254a98a2a27c5fad9312835b1131535a8e2e0e70f3dc43ce67baa44692a3593d495eeaf27a404f5589ee4f4a6c06423dca787a5c3ecd12b71725a88a034f358fb495eea391b141a2a9398fd11139894a22fd45aa491a22976287d91d48e0297589231cc24603212c4f75a88f85f50c043465a8fbf41fb4944a329ec4546cf)
(br 137
(k 8 12 0x9ea5ac92d44a83e47b4e9f5926885314741b458aaf1ee3b8d6a1856a448929b1c1bc9311f68b253a112b57b87d2568b893254fac5126d1578d112624c794b4f7448fc4994d8e5b1920dea58af4ee1ec90a6c7948224a6c70ad2267eb78a892cfd2715b2113d1f2d12267e93bf49495e15e770f08929b1d8a12a4ed1d4b49dad65acf5124b51156b244f5259d93d88b15ee8b25a1a2798f88955c4b512464d1226528ab1d2647c4654255cab9ad1f44add3a2bd622c4919e43cab452843c7cfa4ea5a24d168915e2bcd655c2fc9d261f43ca1c7b8fb458a1413bc8c494ee4c51256d1c4f622494fb91b15eea3)
(k 9 14 0x1a2143213453ac5222b5141344a76296a2d59e1225ac7c2c458ad602cf9fa5c629621a31f1ea8fa9c47e7e47cf2c54b91f2c56a314d14ec4e58af50f24a92e58c7d3b0f10521ed1648955b830a54d114a242689ed3ac90c91223eb44d6b58089d2d4f509111f0f7a87b809f5621ea6894313a7b3ec843b8d1478479f4d1ad9413463f0f62abc8080f295235a2c529e0a29d251e4af5882c62a2c63f0f23e2555e5351d3cc0686c711543c46a1f01105a5a1e9d5b90f45457c0492892a327d57ac58e14ba389d4b43babeb652e3e7ac5c4292944880a0a8ad24f547cf27d0f53e8f64168e3d496c5496c14d61eb4b22b638fb458a3d45a9ea18b2d68c148b9a25ac9d9ea304b95f010a70f6490163827b0f7aa224eb2488b1d4e0489f5eb1107d9e9eb0f2021dd46c71119098e0f5579528f878891e546c5a08a313a54946c51224c946c79293121f3d4953f044cf53182a2a47602928325133d496228f28d6af70b16785ac55160c949a2c6496a73939431cca70b745a4e1e45462a02952c58e2471543c152c52d4c727ac991c45ee43c639176288aa2ec54ec9c91bdd46fb)))
(br 103
(k 9 15 0x4aac44b62e3e4fd9a8a11cc68a4d114eafc4a94220f2d285a32324a50888d3d255f8bf27b2327b0568c0c4058e2c636214a7c0c4b9ee8187bc0d8f2b4a88189395b1d4242ca32167dbdc7ba7b1b40cb52223ddf6818a385b1c889065188b81ac5122223dd271b1fa80a2253d4253e16a324a3ed257b9253ed6f035f8b742d2728c242ac9a4932856e28c935fc6c2767328e16c72422a469ac97e4b58e4ec58e8e9d92ca3a763ca7f012869ec6d6f0368c7427491246c113a49afe3621655c9124e37631224ad0160c8dee16f0b09168a0f236384edf624ab791bdc49816662929f69d5b9631b02e96ed18583c8694ab4646c78ea6c8d9ee31cf77d8a12fc5b98ed18194d246fd12340dfb270bf26a36bdd825acec40d465a98f1d8085bc2c2d5573ba0e344b55bc0c24a6d6096af70abadcf7858b781a8d061257b90790a8428d124b444c758e9510363850c2c8ec0e4246d0b40d46d110368881a5481b4546bf48a945b89145c60a9c5190528d82d1939111462747d1b5832518a3051e519015bc5dee0d15b92d25a9ad2e2ea32564752ba78a38bbdc8ea565389689cc7e96731398fa8da2c78584a542c7304465398ea529d0c77b894afd3a609234644ec915f98f1da79f428cb7919438e84eac4c19287bafc1e642c5a7a2c6093b1228ec9d7e991064152e519275f92d23e975b83c94723113056089cc2c4e5131d1232963b4606f5)
(br 99
(br 133
(k 9 14 0x91a6c3de9a5e9314e5297a88b3de3a732727b9171323a232839f62622a3a9393254d47513310bd98a3b014d91356ad45a8c5404fa256c518a40d5aa59d891112c90b749a469b98826450a96868f929aaab44d97e28d421d52a276f72fca344cc4819361372357c063a1163eaaaa10fa9589b1467d3a85f9128b48cc41128b3ab1494a5a1f4b614b2d28448912919f252c451651ab6261ee7344c2870f959438e844cb6268b7ad743d826dee7328e62089296c64d94c1e52da189dcc5ee7312da18ad112a5a3a8e3a2b4b72222465a53139a3a8e26fb14d1cc933e8913165a19329484569932d5281348996b2424e7e244c996a6e62297310694c47d3a87d2955b4d25656c544888714a7f56845a25932d8990f23f394c42948ba6ca420e36a2522294952268964cb5ea1ea7344c2be4612a44d1e067b0913a92644adc416a6818892952689d5c224a59d89fa5b670693254a2a4ef213987d27e8b898a10f2359f452afc52a555f43115498a3a729144a8e3ad1)
(br 145
(k 8 13 0x15a5b22c9598a495ef070c18f8892b5eea322a2f6021e52d3dc56895344d250a2c589eea389858a02952847b841bdc8fa8ec63dd92890893dcb1406c640642ad22a40e02d18ea442b48e8a344d5a64c7d12256024047720ea127628ceead7b883a228fa54f75392928c46911458f4348f3010f744890c0cf2ad62a9441d62282486871d8092b10758a034f07751a0f25508956892b41c95a8e80d3ca79013ba5683a2c1f2614688d254fb250a5459011d4834ab458aaf0b78fa2a485318091d4c5070895a9637daddee9b)
(k 9 15 0x87b14f721e8a8a38f9ef31286245472723e9685397e58a2e86406c649d1f51823ead3d9cc4494b6323ea37bc740fa68ca54a8383158249496b460f290a592895c960ef79d8c547d01057c06824b5a27dca64e15a92ca429b25949f44b652d17a84ac508af68d0d4a5894d4b5132947ca685f92aa557c040614a8fa509122b489a6c951f28f2b52bde3b031ee314892b63e82844bde3a4e4ad22c35a3e8924c3d52a5088b56bde524c43ec14988c960a224fd3127e898e8a5a7f257cc7c24e562b5257c84496e3b151f2839253ec499221fd5a649f5123e462a955e31420cc9245a27da25159688907d62ce4c960ca47c8ad4c452a0ef594851cc450512f58ebdea618222e0e2566b0a5569fc87a0e3fa2d8a20f0322d27291f260a7e2de971f1294c52d15b25838fb2d46295a8b5bbde760c57ecfc628a722deac1062cfcda4ac1f5a3318a8b11164e50e3451ac560c14314ad528538c529d5aa51223e94d7aa251631428cfad112264a955e14c5358aa31a3391a23ea25824545095e488c13e8ad52c945354af50faa6cc5ef29125464fa3de623462a1a25aa4ca70d6f7528498a6519a2592b4989a2c9192a51ee64a441aca11f5eef544c768f13)))
(br 91
(br 137
(k 8 12 0x2b4c924b0f0f5648f587b04a90c69111256ad4326428795243d821373148c6c3ed3a628fb3044495ab57bc0c244f750841cc2f71229d4a9213250f6287abdc9d19241b162e5a88da4c296835092ac568abc87926126d12b62a222445222162b3f43d4e0af4a95a6888eb44ad5a83492689126ad15e49b45233f85887a1c3d61ea511a20d4a4aabd8a3d448a245287da75221f6919e84ea5a919889123dea9505323cfb48ab43255ec57ba2c3048dcc5153dd42254a1578a17a8294af62d1c7ac7c578b50f59cb46af0b1ea112c52868ef7418d107b454d157a848d8d1ab9ee1ee8352a263a0a541912c514244a4c629a221d131f12a5088744bde1e0ea3e5314ea54185ee4985f1ed3aa11268591b8f8348c23691c537ba2522a3)
(br 122
(k 8 14 0x1a339808d13258aaf13a304af22444a7602415211bc51a428b14657b458a53c3c13aa4a44609468921ea99289520c891129b182549228f0ea6291245142449366f8b891294af2b457a3c44b151627244a749126d4ef70a591887d0e3a1b4a343c98a9529a789cb04911830f5380d2a350e1f311ee51cb4a59ef298b92d2522467296abc48e7a182752ba8998923476730f68c2c809318586b4b5317b9292024a616137317bc5cde28695286bf0e244b1516136631494e522449cc64a729eb054e4a5012fc8091d94c842252e6090f5488914f2348cf4469266288fa7a5f1ad12a368c6c2763e147237b87ba2682254ad2255523c51c44a4e5285d0c90a46c5458913042464660c2c46e0e9323628e023049128e162829723660a8e3e891825291a43ca344b15a303)
(k 9 15 0xb58587c8d185d8d2225c912d49d648bf484b52425e92a9780c6c1f6634e848c2c27523239c89089d0b6b52c92b2380bdc7d8a324685c3c43e464b616f74187ba2e94c6c8f9ef2342d220918dd244d9131f8082252256c2c87b14879598d9258191b40e43011f65a9228794d8095af79da944a94241c3f5a2831a30f3258a1a301142f7064c8e4a2542427520d2b2368b1606464a7b14185424052a1dc8362c5c80ad6162d42c8f71ad6b011ee8090120ef792a844988345e168182464af709d48c0646952468189c993238b88d2949545b1414a43d2b2312b036284abf4bd8093d4b616d19dabc47e1e808a0a253d2b5010d250a23257b8a308925ec645e9e25c8b9dbddf62228b27a4469f0f17e9ea9ef714f4a8bf508fb22d1268a8e163dca111549b4449ab414669214939e8fb7ba244f5317ba9c50a6228469449012c9264c442da28951afe362fc4eab449b44808a0850a0e7ef79289d2d4d13ee7a2825a9a2738fa260642c484bf85c3c406425fc6c46cabc2d1f44a8c8f93b031425f8a322c98a3e952a51256bdd4a13153834662649133d5a85ec042f56a689f73d4bc6c24e361133d4c6161f65364a9d06944ad646f723e4e8977d9a2112f75ac0d360b2b514a13b2591a54a106b40c5283cd65414ac8e020913da2a7585b455f1d)))
(br 81
(k 8 11 0x11b1271300fb5787a762747098c3d4a2955f0b09911349d04d19489f475138aa02454c520a88a745293a8ebee8f271ea1bc6b1ea7f9491d8a81fdea52cc6021ac87a4ea57d87f1274c529a3b162623a91087d3e6af52369694b43c917aa949690f52ca4a325d9aabe17170a58b852c741b88e52c5e4e818a4c5c9ec7460bd454e3a7a90113244c754b318d917293470f59aa5298d3e161224f5293eab50f13d3e9424f51298c7462a4e2927d28652314a11f64a1431d98d1e26f7)
(k 9 15 0xf5a1c3c7a89b98a0ef704562e7393839c9c4453b39c3c48bdca6fb07c9125b4895a126538a74968e5b8781f4a65b7b83e67e131649f47ca45ee5303e9ea48d1e4e26244d1e1f4310b51e7e2227d7ba1e3d4a112582927949f2932d71148c1d1713089a4f293dd929f8d124a3249168d0d0142cf7528899ea4593b929273d5a32983c0c244f5458f5129539ef1d262809354c5ee474f523b15a1c5c41e52809ef3b12264927ad887253173f8809f33119288c7494bd54e4c51d3d4a57bd4ce627643deb071a29dc9c1224dcc4da4c54af74993f1eea524e22d012b5eb078193d23b150a74590721d3b3fca498931a987d0c93e93148a2e76f789c6c809ee1018d9cc39906f7202859257bc0d4a14729e1e5b09d5094743d8a4450b1453f622a73ea2c1fb27a3841e533b879fc3147f5290f324879fcfaf78983f68e8b43cf70f78bc6d031317b8d14c61f0b7ab0483a2e3151510e3fc9d0722a80c5c4a98a12a7d22d42f73989dbe468a952641c1648b83a4c60845d1e0eb12be17a688b27d2528ea868f1504994b29879114947929729222949668e274a564b144a5ea296832464a455211eb2907ba3c952d4754220c8b62bde26274c5404f72027bb047b94149487922a293ad11ee1ad0f3b94c1e060f74702668f133dbdc7b8f789a364a52151e874f11350e8e4b4912972183b44a1c5e16af))))))
(br 125
(br 107
(br 81
(k 8 14 0x45453b04b12221131b5894ac51011254b51550ccd8246ca49f252ccd8aff1114b5ee15af7236cd588a71e44a64e81a7451e9a456bef76293725a50c9c24b13456924f622f715f51cd67bc0d8214ea7c6c8da323062b4b7f9ec25f4d8d91b3dc8ac5cff5a933639111118a9f252c5c4ce2a22b494463696bfd8a8708ba47010898acb42763253603031627bc45820fd49636772468bcb5031237bc458a9f0ff14a44ca4f94447f92993c550f62a4c2958a44881b165a224a11dd3a2241d5824e83a9126717c63a4a844f5fe9193a3fc94c8d8b2d11d91c0e661131b266404c58d8d1314898aa144488962c44428d24e8448f6919a4a562cb4d61ecc52243d8a59ecc18c8a599c6344a8450c6095b44cf63711538508da8a9197c9291ff2d46496c545365b1d44ccc314da7c91d44c3d26b7)
(k 9 15 0x11513d88a2a26b338cad440e3a2862a16d034ce32b1085182a19984451960a3c7b8191d2744bd8aa913d88b048ea228aad5ee9f11545d128c88ad251950897bde22a71621ee460cd33a9dfec70f229d824cc52b14a733846562c133c6299e6781adc206fd8888c9faa5608ff4d49ac651527681c742267b115a88188bc6d2f54b1444e620cf3ca854ac122a40e024cd036788aa850327a8ac45eeb54f866b04c522e4399e335822546562a847f99e43a1e1ce367b897c6d3f89c454e22688b1480850c4e2aff638a725f1309d9d94f0f2268aa323fc4192a44b3e5a2948cb0442a2429444a7632cf9dccc4e91d9991b4444cd2b1d67c0d6e8b08891158b3e7e33c4454e3fd11679cc5a8d60b59ec454e1292667ac122250ac4fe13d3fb0488942444a13fac59f238d9014558e236304b54b4304cfa4a862a24a9eb04cf88c8dee27a979ff014647fc5433cb78ccec91a5e7f89d33c97bf5358ca3a21cb18aa8425eff25e19b1b4bd4acf6084a912cf2756f2d9993b0f68082b8ff1b0fe7b5891b1edef2313a949238084ec8c4ec7666b781a6c94a1e3de3a88808796a7a25dfb3f88899b3e2a87aa58a3dc669fc8e91562a5d6219a890898cb3c2751113a66c759f0313b4e8853393b45c3d6e93))
(br 99
(br 81
(k 8 12 0x10149c47d125894e224ad26def1d334668ad5889144d8a53881ac22f55b1d44dee6f09b8f8bd809ee0f70d17bd36536b28f23898a106350a24d1294449ee9b8e92d2c44489b91c059ab7089d1e2a304a1a92a6c8e024b450834b165a405831544e662634b2927cd8c21d52294875698b2d1f27907d3aa02c18fbfc6897e449014d8bf3447326e3a4b59a50d3323e96d2dfe33452a521f4eb4918a18a91334eb2d3789531489252a518a4751268a4444b348091d11b4d44901284ea9b5b91947c2b6523e673133343a913310ad3a875244ad44cb50f0b)
(k 9 16 0x33c67ac42b56ef706299c7922af725a48d8a588c5344a12b4897ba456f13080ab4b10f6a79188c88ca3e3aa129d9e103919f2ad5bb34465016681f267c7d9a675389db3cb1856cb6971f0f22b65b335bbfc2b488a958a46513588b12224753b58811264ced5b117ba9458c4c4656228602cd918870ad2b90f3b2225087bced4b1d0438ea44ab65a48d4350b34528a522253568b125aad378b52c4a5129529f28aab50f138588aa1688922808b18ea9485891a8450ac632cd6786740480a9421c67a02cd50ad45f94966a9c1132d8588aa16895087321c43c4d1588ab408756c44a6277233dac5fe0918ea5444c58913859ef114892d66ab4809012c63233cf76898a4ed1319a914492d089859ef1156a956e8b19233952445ee40480b34afbde4629a8fa5a5e85ecce3a2f59a532967b99a59d3f52cf714552e3e405199fb34ae730ad2983a852cb62aad43c4e160c96092d305131f0ea3ca469983a94e270b01fd425ea5b1356c548aa3e5fc05fe12b230bd4b52b3123a4cd0b2732366c048e89c8fd64c7d0ba5864a3b0b25a60a3a64c7e2658cc93e51d1238fa070142d9a8923a80892a02a4c8d151394a943313a8a6a6266ce50147512f75b891a9466942bd1221e4f78eaa419b1d2c6a5c7c8eced0620363202cd262a4bde46245391ef1d99add9e9b))
(br 103
(k 9 14 0x9f2364aa9cf712624d3350afc24428637014baf424666123334b91718301245eeb71167b91b25a8fa54f76091b23685a1cf75a8935f848893808b52c5173f09f51e33330c5a3841ade33030838b848c9622f79da944b858a54d15b8f75a91b3dc4ed2ebf49881a54d10897bad48da6681ac5162f46892a45adcb12fc4f4bf49c6c5b97a24cb72f542236935fbdc688f75a96227a45a543c92ad15b8f72dc46d2e7b89d5ba4d7f0348847ca1588b12fd2f5ea5c1b496a3e952f4d14badc222954b89325d7e445620fd1ccea48a5254a5d7b1b142285621b49529e9d5b9015ebdd371d0b52c45a92358a2e7e0bfa3c545e9625fc76662d44aadcb12fc4b8fe91a6617a7348a6c4cc915b96a2d4975fa4e36ff16e45d195384cad4a75f93f22e8e9338c97e635091d4642de3abf81847e028e9338ca848091240e32b70733fe32466664751945a9d0640c5e88928450a2d6a25e6681c6453844a5d6e2de0612b3d207017bc744a8a15e88ea248ea856a47480bfd7f1b498202978ca173f0b78e85896e2d9422857a978cccc8ea6623a91c05fa2f4b1126b748c6c123258b8b72c4bd8e85097b2345d1d80bdd36cd)
(br 95
(br 81
(k 8 14 0x4e91299c745ec9c6293a7bc4c274f78783c93b294cc16485244a594bde261e52d3dc6684fa94f27bd3422a91948da528992f4757ca764e9311d2960262846d9a46e3a972022465244c9f2b51da6891404f912948a953b2749cbc24d7a9491257cbd1f294a76261ef114bc44c74448914eca54a25f0125e57e671d4d88ea244cd1b97c059ab71274e98a8a94980848d252d7b848ca51540448bdd6e093a2b494894ac514b01113a4bdd3e21f290ad52c54a4c0452bdcc7170b193b19938b1a263649d1b6294716e4991d2454f1b07d2969a14e63b186324d3b278a82f549b19494ec9c536925e898d2d2f539271b8088a88eadd4796a2480a5a9920289860d1e2b4999bfc9693358d014d9472230f4b49894a4d89b5ecce3a232bd4b59a4c52d1475bccc9895a4ce3af78992f4c45bcb412d2f4cf478a8bd8eccdff0b)
(k 9 14 0xd33b9993b39a06910fe5894e42ca7217154e8539ec5393a871624453a9f3e9171313e50e5b9ef3b1ec2769250a5a88c2d231303d8c6a742e868989d4ec3064a29b498aa3aa1112143494ecb666ff16e44c5b9ff335388c9fe2de773340e021131340d177b93315b2d2324ce3a2b4b796c4e16cd1138d9137b85ea9c859fe973dc4ed160c65ec044e8899697b1d4b82c2894c54d9d97b1d7bade6610197a1cf72524be0244d1d9982254d9dc75eeb781a6c939fe8ea365b899a1f4749c8dbdcb79883fd5a871ff2712989a3a98bdc8ea62b73691b0da3f923272270f7c92f46c4c53b49d92345227f528398ff2f23a81a1e1fe6d294f993a74474ff369157c87fc9d2f2dd128b2268e9fe1128b5b8a4c04ff93c6c3691313189c751252bdd6a4fd0f1131b044a2d4f3325a8c91d0f644a2e664751987c2c9fa064764e87839cbcff8dc042b5122767352a6227b1d4c616f7668aacbc46e5e4064e4451909d8cc9cf79da944ce5e9489dbdd324a481a4e7946cac931a9bdd231d21e8c93b2328dcbe024fd3313b8ea330f85b3450d1d4664e16a751011a33da9ab63145ec06aa918dbfd2e93))
(br 81
(k 9 16 0x47c22e85cb51f44b448ba161230baa91722f0b9c848d174be367bd24409fa5553b1f12f4a636bd80a6c2627b508f74483d9f2a11ee988ce899c84cd8a673dd06344a1224629122768ef987852d4e8fa667ba17394d8891a2c53dc629ee9f2530f5289e9fb5f45cbd1152254224c896898a8725a4b6664b5ef0b1f247cbd9898a4484d8dd429d48c4c216809d4a729e9d4a880dcc4994e4e9ef6153d4219407ef742e228190a8fa5423e372fa26a7a851210b96a068fa25a23dca2a82893454a5653d29d1f42caf93a8188929a9d9687529c9d5eccc4068a0328dd13032f69a284bda7bdd371d07b0ce895398a4762a53c5ea9b2f80a3e29d1513db1aaa306731f12a6294d9c9230ba58650a9122f99ea543492248d4d3c9f2c5091474caa11422f6029b1259c91547e0247e3a8999bfc4643d98259808c10f627583015384993b3913af914e27af94ea447c90b0ea9d8ca02c14a90b23b031493286348a831f1332031ba48b199c638fa9c27a52e330b96a061633fe728cd7d17183418fa5512cd)
(br 69
(k 8 13 0x2c54f1b13b4a8a968ccc8c9a26289d3e52a3e55a0f94a9a256ccdfe8712a569a213a952b4f60c7111ef3b1ee1e4b13de769340d1224c0f2892c527337f892a3af74b4770897bc446895a2d4792c5129340e26910b12624f63a809aca718294a2b138d885c4c2c5124752e48c9709e894e91360cec1131d4ecb66645c9dc04998aecee471d0da44c4dee2c5010b1274b3abe898eccc2263af781a6c244ad23a80c8c8aa53138d8c51014d919475633b1a2859988cac444c461e4751311d404d33b18a56c45ee23ab1224808d144d8a572264063af781a940ff44a4d018d90125ea3c6489a3a224c18ccec244ad44919224ad4ecb44a889a9d123e55a939989c9228922ead0892b62f25098a54ad9dc74224c9193458e9238bc05ee0f7528999374d44c744ccad588aea669b8089b7bc8e06cd)
(k 9 15 0x182cd04c5134b18b13528a76699c334c533c0c3c962314b152880c746290a3163f3d2c5fe4b4c10898fc3d9a97050858a5d5a44c7522344b52a4a795a68a5d4a0b301224952061e4b6ad66bdc8191b274b53389ec551d16a1a52f1b7f897bfc226bf131621ec893e6270f40c2c55a6892d0ad9e9631b7fa5c15b3d44e2a22444a8494b4662f748844a9cad0da4491f7cc3d0315a44bdc44a327ca5d9a9310e2728ea26261f31f247016682254e12f5acc63e4752f44e66634e931474cd1157c913474cd44ad52611d325124651d588246466780b344059a2025b58b048e8fd4ccce4a48ea473327a760626253e3b330f2cd272044d754991d8e8a2272540666c11265e818e63494ea4434816677010b236c7512b506d4e9822669d13d44ad63a0da9d2d55a17b3d5251514249cc5224f16a4945e8a30166848a74b598891a2e2932398a77016096dee1ad1f0a2c767628a404b73b91bdc3fd123a91548915465064a5154655a15d5647fd163e9519a94a5e7fa765763e6327a8aa528caf60225a63534b384aa0269aecec96ca43a93a7baf63b331673dd1f8ec0d2e9b)))))))
(br 129
(br 103
(br 69
(k 9 13 0x1acb637bf43793e95a9468a568d8fd4f622d70acca5116b88cccc62a324d602fd52850a1d272228db5d46c1232438fd7a9195287a91952c749d0f721deaa31192d947359062334751b354212e1ad2b93a9490bd58ab10cd276913fd062447715259688a53349cbfc8e9fe7aa440ba918e86d1751d52b451e40468a0c20e42f5629114749fc6c41cec20e328eccdaeb72329388ca75fe1ee911128ca963a232b12248cc059a23280a9490a0aff12e2956f1d68868c8466947194147e87d256899ec448ca0223701508b728da228d3d44c75aeb5242b18a4bf60282a525562249ca7bdcaa88934686b78e894a5e9d8b5ca44a53b2f4ed2321464809228cc2c9da8619d43509464ed6f1d7a88e9231b28c1f5625099c9991da1addfe0246429496519aaa036b125257194cad43fc475229d2cadc838f73392249c673de3a2253e4950b4752980a859abf)
(k 9 14 0x257252645292b7f92b8eb447f9ae3fcd79286b2942452b90bfc90b5da2c50334f795c7466c65421ea6391966a85323dc8710e9d27294a3a9168af431d33508972369111b8e9aea968adc285324752b10b1b6888ec6c1ef1d3fcb72b4e8399ac24636a11f49966afcb092583a324851913b1d68880c8511464405328cc757e4053f27482a3af720ebf1fe8eb465649cff1ef1d0f72db34529fe8eb442464e669fe1a33d8eafe36b51fe1a25bce50510560b5c92a7a9cbfe3e304202f55e9829519a3d57a35cf533582a124a3eb164e28e24ac180a84bf25e31c41ade5248c6390ec112f48da2b79c92f48c31c8797a467930602f523e8ca8e16e47cb68311f3e98e6b9cbfc7a9fe1a30516aff8f81e5625a83d5323e9a2672ce6893d826b91b5e9649501111a7a4a4a52368a442dd275f92f80b345f8c12dca19cbfc5b94349480d3d424f49ac957e27abf27ab768c74232a7ac4fa224449fe29e6b91b05320b21ad033d27a9ac649aa849a88e9ae7a895a8c12dc5bc752368b5e3618b214b5191825b85aa9f1950ce44a9422d602cd2322745fa64d194a5a1f4993446887ba64d135b0441ade723445f9e448d3268b0602f52862f4b7284bf9989d3dd6a0bd3ca843c9eebfa784891250d06b768c7616a3))
(br 91
(br 69
(k 9 16 0x9542c7a9223d92e930e23d4913355a334914aa744a50b3ddea3345193a914489eac50b404f704ec4d1d4894a4752966a247f8c97a8c15788966894c2c85a25074891d2a254549830b12e931225f906f71ea28d22528912963a8968894a669d266b12228e8d1948a94a69a52c2c64a52445212272941bdc8586f2163f4187ba16cd5f94742cee8928a7f885abc85a463a405473dd0b7a8589e4c92368ea259a4756d0c2b4bf26d3a2a4951267b9054752985875aa8b13de9aad3d8f7216ff1194a9294655acd15a1230b3dd36f52327a95a4d9b6462267aab499a749e899b355a7aac426c9566c043d5014a936277234447a97e4dca55af78383d52b0b0f54aac485a664cd2a405369d608f5146cd17e1d87ba16372163f41a44948c9476667b91d85a6c4761643ca37a8af8f742e0a94cfd224951d4a59b4344964488ff14a48c4ccd99866c8d1d1124a95c47522878f52bca48c894a32cd56919475297ad1c92a328e92a2941e48992a3a227499491d8cb355b335883f5622c49552cec48d2958bd49485a89b99c8e32cd2764ee464ee8e14a66cec9b99c76022766686d0461aa45eb230ad9dc4406da6ab65313052a0d3d12f679d93d44ed71d7b8ad2324a51952cec88a32ff20a9690f68bd426c914483de9aad1b4b5244ea1224da260b1d85a3c2b4f64ed12474304e24a94d5693344ca53a5ac528fd43d833b14a28c66a7b334ed131d80b5c4a8f25892320ea5ca494c2c90a7a56856a0e91928a51e49568ced5e41cc111213b2983a4441c41b44ad22652a58992d105a493b9ec8d21091225461232952b45ea24b0504ed34f644889528a3274a560ca5aec5)
(k 9 14 0x669ea247332471f6bb0448c7ab0444cf5a1bde4a2267fa84c59983d48fb5d1394b14949ea47dae8ea25a27b1124049cbfc6bca5820a1a246285f44ce5a2f5475ef1b12a4489517ea114a898e91d7f8891557fa3aa15a84289695f2941b14258a6ca50689475a30b12e25cb6284f6242ff3361608357c1c2bccd2455a5f9431b0c95799a4a5054edae275427b92854a0e4491e2cab4809eea11121651f5691d50c6c2b4a14b8cd23223e7b1d44c2d6a35c5192257c4c89c149fc748c83dabcf7a6894c65139f87a88357ca60f3b0a325dea57a028f85195e4bbd45192e4895e25e031d3fe862fe271b1ea8e96a578ff4745191d54bd69b0b68a4c4be02276522753f252c10896694628d3b238f91f122f544d054747aa3b2f1696692251c8dee123010a325cc15891d0e6cd305131f07aa263ef7a08465429720e9f9eecd27a8c850c75463dd9a35d82b12329e98266a24648609660209f236ba260a11c459a6d563a9d9986ba7458c644e89d64ab4495214651d4e891a3a9d2c63e29a8ec66164951d7ba848583bac4f723ecd0599eb5e468ec0492885a450128489c7c8fb5e9211f82cf5012171909d7f99b2513f8c89d92a7b1d2c91d35cda895a8970954763e6bc8c2d69a27b1d91c2c122f591bdc638832d67e932168e9014751e1ee85ce485c75426b8c9192147239cbd4ff25282b5c2552f1d8fa25a29b))
(br 95
(k 9 14 0xb5ccc46e7e0fe8b83ca460a360ba8b83c049983eb2449e668b588284d6f53343d4d619ab4c95429b80cbc4d860a0e8b07ab050745a766623a4ea2c9b12147536a11ea25e3a6b808489ea8b6285a90745cedee9f2363147aa3a9741c4ba0e4dccc142cd4491d3d52e1eaad4ac9b83868aab1b18f2b52ca4336424ae3a22435a947aa5e37019788ecbc9ea025553d50e524f5a31b0974063626e92c6c7aa4b437ba9444893a7666628264854bc6caf808b393d3ec75ef4d12594a0246525137018dcfc2d48b13a7f31e4a24af788868bd43e9a2a51ee96b1c3687d3454a9d07da0856d164a31da2af94c1e76931433152e149326429d5a44e91651b0666ff0f53fc4a55a286ad28512cd304de25c80b050e0c1509bc23a89a69f42969a99063a969ad10d14054a12b68a965229e7d2d6232f09ec04c99b91d7bc6d363dcb51fe2b4a6a859a8905adde3a64a5e26e4deaaa1a648ead636971a2346763469a3450e1ea68d0d32a54985ddea9706b4ca941a3292028ea654a6f1194c92e568898ebfd470b)
(k 9 14 0x14a44901649820f70562a7c1ee9a1ec44cf6ad6488b628314ad46490b4676a526e879063d490ab59220a8b628c920c7b8834858b3b689ed5e932463fca39fe7b0a79acf7232471b5888dc8d6a27c92a36ff24a46c7b3e94b68c8d8a47d1114b3588f92534492c7c80d3cd74b3dc8c8ca660894396c6b0fa225327b8fbfd82a30999191b13f4ccec405293dcf63dc9f4c86746cdf235889347c484cd91c044989d99a3ead1fe12599a033b3fc244f7233eac59246c58a029f12199a3eff2668f8cd46ca3809ef235a8346524cd628085ac45ef3b1465a8a3948519ae0219ab1276661ec92a8e3e14699146d127c8d9bdef23092a0a9d2c63eff60a6c2c448666c57fa4615ab123e99b14629ae35cff8fc8cf6534c150c7f9ac9925a94a3ad18583458a6ba160f75491349cd758cac345ea7f99b0b4484c8f73eac47aa4ac51fe4dc8357b44f74d19a8784ba1e4cdaf191257bb4468d36762d4629ec3de7643c968f0de3e942688ff0df253458a3b0ce579377b8a1314b51eed1a69ae5621cb513b9bb4423e3268a6616a522615f2924a41bde770749892a64d10997f87b91c7c438f6838c129452a4e5e4947d1aed191bdc49857b5e4701119404f560852d5519405325251919b015a8f5474ff12d9ba943fcf59ca02c123b2368c2d36c7))))
(br 133
(br 81
(br 103
(br 142
(k 7 11 0x4042de324657f2d14e254a75b96a29d8f1f1123e94e5aa33112328087fa652abd1555b97a07b552f69e4dd432234f5f889266abc64bf0b52f6af4f6688953d19266bf7f8bd1ee5b9526f22c994da845f83dd32bd9c8991e4a6bdc4584e97c7ba6cb2b1132919febd99bd49b9ea5a8a56393711b9ba6ca194a4c5374dcb51f25250d1228672f55b855d372da644cc8c4a86948add7ad1)
(k 9 13 0xb71a23453abd12d34a941433390a5a52e32ff12a2f52d8c85e96b1950b349688bafc8c9172c916b11192653a0e71721cf2bd129295163465ab7a585d1cc294995f9625eca44c89d58853a757b1999bd413668c7e962b32d9989b31496afc4baf63618b211332d7f8bd1f23497a950bf94a859a47d1105ba742ea9e8ba588b05934a5e9d99ca4346524a57f2d7a85e92d5fd2496b145f8bd4a8a762cf43e4899eb346288926c26e5ad15b92d5f88bafcd15ecc42245ea666248e221a2b796bd6c69112d245a225a4d345822647d16ed15e847d4f192322d4b79ea24445820ea9b1333d4657a950c74d86b8c94d90a85fe2f44dc7c232a78fa2496a3e45d822533d133195ea54304bd31d360cf574b632a1668912349d29e8b14b8f88fa64d6254d11a2a109acd22d062336b1e48f2468f8d6a73ab0429e6723f5753845a5a53d437bca5a2b7129508f73e8a13dd320da308d23ab04918739787fd2c34d8e3e675384ddef2968af5eb3923631d4226e3e081539331b5e9231822256a5766b1f14217e4ccc57a16a19c5b53932bd9ec6dfe14e2056a46cc1aba848d89560c7c9483e92953b067225453a6d194a636bd668b729c4ab0453b1c14e68c7d8229cd163ce4589398fa2e3144a5224e5024caf44ab36ea0b27d2fcf214eb12fcc74589cc7c2f53223d4f190bd1766b1760d2deb01))
(br 91
(k 9 14 0x2fc1229d2627596a544b626c513a2fe262749b8ea842265a5e95719a529232d1827ca62bd4a8899132d2f58a0ca4497eff0952f5062457f1350984294c14c602295ea23b674c512304911824d92213199cb59a895f87ac8c7ab0531222579eb291eb054a8af0bf225231316248898d3cd29484a69e8344bd58a8b11d5891f16531809015f826e3a44c9b98cb51f4491d23a2bd1d8f844b351d96c6422522a3a3e26c915ecc52a2326113b3112d2f506225231309d4889b8a89b4b9131d5091f2bc20d125fc4d8a182284c52269b2d152449ee2261f3111d556361b4952a54a2871b3dd2e04a9a4c31d44ca5eb170c18097e294cd0b28891d2728e9663e9b448bd2bca2aaaa6bfcaa8c19cc4c4b9131d50ad48f880b057a3dc5551f23f319ca6c4f5ee284894ea46262634b48c8324644983012364ea448aa46a697a677f84d9ecaba3e898e9294c4f9232b117a4ab04ab89cd2c94c3e3e89669394a423b294891b3dd533114b948a19c91b3dd0f989ec418832850a892621acc52322f63f6b14241c4e72c17aa9c29c899c844cb50f5293d22f2d2f5222bc8a9052f67a9112394896d36b22f441a1e622f444cb52339899012aa8d88987cc422523808a5a5ca4225232d04f6a723948409257a02fb14b28d1291ea8420cda46a269b397a895252a5236458953da9c15e815e85ea46628aa4c23f3129b2d4e62e4b5578285fa4c690bf20d22285365d14396a3ea594a263ad1)
(k 9 16 0x1ef132661827d3abfca5a4850a65332268eb443154b1712252bde5a264c11328ba9404d4ca963af77a9bc9a868abcff96a624c61e14b2d2f66619a7a936579fc3e857d1cff4c9d446dea579fec51a25292d66888c75367fa248d95e779b8304fa4cd3cff4b8ad1329aa62ff26a98d1c98c6c3fccd3d6366087d3368f3313557c3d4e44cf52627ac3c4cd3189d1c9e9370993ed3dea50a631d7b9ec46cb54ccff4b8ff43d1b0f6af538ad123312631d26e43e86f508eccd31a3c4dee932027a8c14a8932c5422fd3144cf562844e524dd0ec507b579ea75087889eab156889a4d12465012029b07ba5abf295260c18fa5b313aa54334ee8c97e4da844b4c1988ff47602894c88995e9328e47d317f9ec7fa2644d297a9bc899ea6691323b430c1378f72bd27459494729645983014750f9888917ab1c8c4892f7a99a8b2267abdc48cf6af17a534fa2f5eac19cde43fccd3d5313d912262f922523b187b2251644cf57b84c9ed5e1365e8fa7ace494c05835d5388b23af7232448896284cbfd7e9306f8999a1d4997f8cd44c9b43a841d52a3054224c755f8914751214abf6283a9bd5b2d11d32a325687529d361ed7ebd01bd5a80ca47f8ad284a937c769a06f5497b1d4a66243d82f59990f25a9110e578fa96898c152d488a14b48756c4c183394050f4393940652f50579ed4e44873224bf14aaf49c75a2c7)))
(br 73
(br 99
(k 9 14 0x43a52a50f5254891f562bf1127a85f9ed5e52b14528670cf134489709189a257ea12022a4bd9882957f310ff5895f01aea647b91647498b345ebd6c64d85fb15013351d272f5578f722e265148788911339b199c5288fd154394a72af12f50e528286d25c89336728b1eaa18f597bdef221e44e7e226c66710f9c9f252abc44a9a44e5282a2c4fdeaf7aea9c2594e3e5226488eafd1219abd26c8a9627d113a6a3a1fe89d351d26aa2a9acd33a263220a7d2f464a3244b344b94a44c760220a41cba2247e7d1fe10e26bd0995291944b344854a3dd13335131d50ad45894a1d4997f866a84f53087f9eaa9468cd14af5262508fa3dd6a9b9b91d334b1bd4ff12241cb725a8429c5348b152e232cd20a3dc89a6a764650ef58784c8f79492944a44475123d4fac909b2989b3fcf683d4c7f99a5e9199d829593297a9857f3329a9c9ea7f87cabca59d88a9929cc4cff3d4b6252468a53d69a44e5a4b44894a448e73f8eaa4536268ead4de0f754bd47aa3a475525aa6c4a90e4acc97ba949ca3a54e5a4b515829eeaf9b933123152428a91536d7416a7d3aa034d0449747cabc94a76a54889da95932d0a19ee7e5a93b44c757ed1)
(k 9 15 0x1429715a9115acd21e7f90e6695e3fc2c67f5d1f2336675510e57887489655a3d456abd8a8b0f5878c92626d3e48fa259aa719a4da023e49750911465211531520af90ff54a5c4399a6d5684ed627ba0b1d2628e9171323298b3512b50ff4756a26e914584c56a277314552d48c4c96bd5ee16c56c8441a4496a430723b1512989be55ed1131264a766868c6c9b90e3460e21d9b3305926489c1e66133311331d8dad4fe2bb131073f8daf5226911ea489ff1b43c4c47fc550e1c46d5b89183ccc538245425bd7444a9e7e4fc5bcc453a2666cd1493e52241487508cd0ee7d3684ee7ecd3fc8e875266622b49199c4d12b545866a84b1252ad23a7aaba2327aa636b50e1e2c636990cd3d67e8d9fea716e474b2b353b11966a1e7e4c53b08ccf59a873fe36b50bd669ea5a4b71eb079d82f67acd3d50e5bc5a6c680cbdff334b85b17ab527a9887d2853189a4414d449a3315aa6c3467612e1f4fe4acc532a526250c94a5b074c4da529374ec46d0f4cd0d334bbd48e86b1f67a4a5ea3242554a4ce268da64aea672998b35ee25cf711d4855a8c91b2370723848686ad3d5ee990f795a8e46cf743e86314479fa9c838a194e7b243079f9074de3632441ca5a1cb515277217bb445151927eb1c860e23a90b46862b4d18dad55ebf))
(br 99
(k 8 13 0x264a720298ad45bb4433d4e5a8b76896c5b867d8c3dcfd4e3342a7313aadd6a9714a525014c56e23a751ff0117b314c8a49f48ea0a66c7c7b94b8f9635ecc54e0ea33532570669ef313aadd6a4e54d29a9c88996cc433e72a6c75a32314953450cfd164fcb522d7e13f5393253448ceb3f29a30673576895c56a1cb62763465a264d129e52ad0893054e304752256a2dda339098a5b073e4ea44b2697131922947d2d52e5f8a524652a64548c95bb465a3251d14e1d56a67d548ca0211b132fda26b16a68a3c4054a7d14a4696fa6a762de5b314283ecc433e3b1914e3dcfaad0bf8e8b72d663015e939404ad252c910e67cdc1ad4e2b4fa9714abf7a8568b5cdc868715a9c8e63352e59d2f41e46087695f95c448ea23a891d5a2b707d246d121b3d4333)
(k 9 16 0xb53e9173f0a72967d3dabc10a7acc6c6f715e23aa123b317bc4c25d4a2451d5a8d110eb50816096a224648ced11f54b49429313465a274973dc4044bc666a7fad57a3241624ed654d8ebddea23af710e3d88b1eed12e94a4350ccc28466bd6365784a5eb4910648cc5137b8c12443d522cd0959e95a7a848bd662f75388091256d142960256c843799a912aa98a0c44457de531a79013d4888917ad9c4fe020b182a45ea8f0f7295eb31aec8c47490d548e8f9aa91e98d767e2448f4c5ef134587abdd01048d5b2111f28646913aabda246c44b34474a5cc444b3636578af1b450af52f631125e82267731458a1142b15793d0db317ba0ca29111dc5923657b467a284d12b457c769a3dc68abe0a1a3394749fa37015ec8caa9194c6768888b20d57121aa8759cd2d5e475ef135a898aaa9711db389daa8c112e5fa76628b27a8cad44756ad11ee1d4475314a91d56a7448a24de232aa8c998a5448d9aad2251668cb47b8a7aaa274a527ac1a4c04358c998a543591d4794912b3b98a25164048ea7a895a8ff44c60cc5a2851015a85fcc4f7262c168af47b8e6609022628ebdc21d3a3aaf56a3dda2a199adc46d4e29cf7122975e8d11a31d19a4bc047a8cd458cd539a2915b8162f53451eb70b73a922970d18e8c118266a843faf6022f4d148c6c2f6568e9a2f791858a9c98adc50931538bd3ea5c608f55888b3456ef7418832442328b3456f1d17e22445a54d15bcb44197e25445cc4d15ba1414b2b6083de572912f191ee4bc7562f523229dea12ea79889d688c10feb13eaf412ebd2de3a2c41ee915e9f46097e5b9eed12184e92e45ac44baf4b741a8666cf))))
(br 81
(br 141
(br 103
(k 9 15 0x5b97af904daaab71a2bd48bf45f8a492a2cb0453932948a7918409334d8baf53701202142285a2bd222252a4a9d17345fa34602c513122ad1495f25562222e88d549ea2e7cd8dfa45d2980afd2327262292892544492a9f7e85357a7d2d45e8d2238b61a52617a590fa69286b2a7116928b59bc2550a5eadc5ea4d4f2914f5389b29d7a50c8ca684dce5295e8810de2f4bf40d35431780b348c9364f4cd44866adcbd4a8894645e96e9b5088fa24951128ca84ce13d58a2492a5a5ea844d97a9513d1a4ca44b1424a96a6aa10d2c5a4a7a18b490b27cd953daaafd224c53912621c5b5ecf46097e62931143395ed3602ff1364457e19488cf49b222bf0993fe62bd4a898a7aff4451226c2254e5a8594cafc4d9224caf602224b740448af5a20bf98bfc5b859449372dd365342ccdd7e2fc9ba6d7b0150c746889b345421625bcf54d45c29e9b234751f031d3e9a1034d8b85d2de520fe40c942c4fa2c9034d918909372cac444ade3aa1808d126a8925eb73146093345ca489197a3ad15bcb46896a9b868b04b52d85ad652e94c7dfa224c13144f5354bc7c2621e67b4f26e462d52e85053a6c7d31489a596c318a95a4ca4492d16b358c84cb04b14da85fe27a89254a127ab12921f6321124aa2ca79167d9eb041173d3e9421fb3d44ad4448fda78a79eb1622d7)
(br 107
(k 9 14 0x101444409013de9a3053214d58c043d54e4052e7bb04505153e89bbdd1653b150f2f0a78090f1119ea4a689117abdc132f54a8a7a484ccdeba2bcf568c058214f110ee5369e29dea3d5a3016291116a2643e932b17a835d3d5f014fc8c809290a51ea4fc8d624a4a557c059a10f29454a49eb0160844bd4246523c912a524642912b10f59a94a53d1588a1c526027a8a4d6e229f62c5c47d014492358858bd44c89d224a5cc50f1f0a5a26621124da8692536331524a133314e5ea2846687916cdaf5a6c05820ad8b8c110e793e85953d2429b413ea2e890d653aa58aff05aa25fe1415366f1780a2a2548922cd194840512b504a9132962b4458891d26024a58a4044a4caf544c5eb62249b13626c8b44a1497a32689122c4891125934536a199897901202f51fa96a227aa262f371fe3d4af80c8cd61124548980ad4d116aff44412246b148968ca63e3049491260c04949fe3fd297ad2c8a8a5a1d823fcf65b13d44a22948f58bc3c0f74d4a5424f622404a6cf5297ac8d4eb7)
(br 91
(k 9 13 0x8f92a50853d258aff27aa493d88bd447c5398b237e84ea6d1f3ddf3310f523f317ea2214e62cc5fe19aa77cd544c5123dc7aa25a23348c912494d17cc7cf74a8f90a57f917445ea8962a7c7b99a4a4f9898a5a2437cbc142890b6c153c45ea11250e46a711250ccc5096a52d4f1f7fce48f862d34284c53c87cb143da848949ca62608fb054e9523e896689ea9c4f54f23263177ac3c2157e4493d3f44594f4d2932309d2c92b2902ca76922744ed35431713a3596a53af5362531f1026b18291964358b298afc9189d60a9c3057a2f6468ba52950a492a8524e624a63e896688b29c5292e44b445394d182bd68cbc308aea6d1617aa7a5e6b6889b53d4f230134594d91253cc6921134d12a5ecc4254bf4394c5dea4c44ba466b3145e8bda6a841669a5eafc53d3653d7e8b112b50bd31859334bd5f923304b6a77fc0494879204bd166023dc1e4d62cc0536164bd094a7aa998bd54e4f5293dc5e943948f3011172f4d23d6524a553314a8a525480a4c5489b4a922a7688d13d422e95428f79693d3dc977acc44f5fe80a22345eb434485f912ff26c44a4a44d1798bdc3c913010a92f66268c544e93619477224c2539a21267b224a19a2977aca5431d)
(k 8 11 0x11524f0109998bdd1122a21466af45e932f5808f93d58a3351d3d49ea528ac9c53c4c25c4ca963a28531669ea345495064f0149cbc284ad4762a2927aab450c75ee284c108135a9429af54c94b3180898c5414a89988bd132f535c047a8d13d4a598bdc529eac54fc5c568994ba62449694c427e631717a7aa92a79992714256c5c892329323a56a9e2a24c3dab445d129f628529326088ba949d266f26b2922924097a17c7b2ccce9aa1292a0a4ac513a0b29da697a4486b24c3693af52f49b4ccc602ff))))
(k 9 15 0xa199a8eff0c699818ccf337f80fa853d517334fa743e53e111449f488a451651c3e86922666a3bfcf6c50c64cdfe2bcc1495310a144983333da9c968ee53848d1c7706d45448a1ef90a4d355b3e92289a3a9d169312252942242f93ea622853114dab97aa4a3a88890a62591bdf27d3d91d1f2445167d1f2c54fa2ef714e314f74590e11d5f8629130f22a7c912bfa3a2d2647ca718a8aa5a319ac24e6623aa108950ab62a8b0898f8ad8aa6dfec70f74f9269188fa5a258fd3eb04589233e55e304c54144e96262c5c5898a8fc8cb69f01133143b144c51f43b04b6ffa588aabc455294cd42870ad4bd8a3153e4b0c58b9fe631054bd8a934592315eb112a449a221f41574d111f4c8fa5389d68d2e4622a284898fd2dfec10f90b727222f71f34ba394b7f89294f4b919471ef2368b14f6d707abdcde344a53d646314d10c53d5075518a688d15288966d1c305ea274c5578952259b3908510ad16292d4485aa253ad7a58a143c7bafc6b8a1a3a3f4b05ea0d424a4ff5fccc244a14e8f57b8913d58a6f19a139a599a6708750c3cd74e866d1c439ea66ce428489abb5c2557a21d427ac3d822473921deea7147a5a1e4b6ae10e7ad2c439830f8f848c1533498439aec1538f94144a6724155f20b1f6b87ca0a79142c12be8f4b20b33628bd29a43be42fd2287ca5eed13d8a18c5579eb0f096a262a588af1ac57d1d8a4e4d708948c449ea52f553d2c8797e3148920c48afe923146b93a8996ccc112a54a8f92d729688af4458a48deaf74589d2c494a2a6b1299caaea706fab87fa4739a5c7c60912588bf304f917e890dea14eccc3e6d6919252ae8fcc48fbd4a18ebdd36b7))
(k 8 13 0x23e6f1eaaa9114c54e8a86b29caaa6329456362753b1123253a8599a2c4596a116b124e522b4d12862a52c5095ab53463eaf1f2117291f2948f28f0af3ca5227ea5c953d7cc7ca1568c113aa6be441ced17046d9ca6d6d1661c915a697239c88b0e2cd0f517b3d37a744c4b4a221a6635d44ad63af7050ac45ba22a75a85aa1c5aadd3a22f3322f1d3f87a87ac1cfa50ac45b9431507d88a9c4660e7a93b3d4fa0c94753ab79884fc1d43334583394b53a2aff45d5e475171170695b9273b8ecc48ba221136924d172de3aa17bafc24cf5235fe12d5f8f92da66939487cabcc10b79f94a24b332729f96df29307fa1d6a3d56e3fcf58e8b516a3f51d4b5a2b764a263e27e0b52a5a25b8ea4d232dc1a25b8ebfe2a2fc47a1d2307cb46728e88b3451d91addeec7))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 119 (by decide) [106, 120] [] (by decide) OMA.W315FirstRed.r_bits119 OMA.W315FirstRed.b_bits119
      OMA.W315FirstRed.closed119 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
