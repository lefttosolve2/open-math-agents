import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4`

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

def rootR113 : Nat := 0x2000000000000000000000000021000000000000000000000000000
def rootB113 : Nat := 0x8209e000000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 108 ∨ x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 < x.val ∧ x.val < 113) ∨ x.val ∈ ([115, 127, 121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 106
(br 91
(br 139
(br 117
(br 119
(k 8 13 0x1ac730a34f94572c642461a8a92f4e451c54de0677c9ea8723a245f2a39b827e8af9436462730b3d50d8ca841cd0b8c851c2e2a2b45051f2513f317c9391472d48e1ab524288842a849f2a5f227447aa4d60f93d53e852a56657c2b49d7ccf456943210508fb314f5f27abdce6c90de10b394b4ee272f90f248c367a23a854b421583398989695aa12744ea1462a364218b414b4448919c923429bc3ca7296a3deeab0e50e32d9ea4248d2d7b92d15b454f50d3c8315f286cf498a1af726f213784453a72cf4474f27293b2106b91bdd0a444f54356297)
(br 79
(br 105
(k 6 10 0x53cc5250ff0d0898691d245d24351927239c94fa4f52510a44af4276734090a4f4fab159c145167a0da7d92851a24af9f47f1972f98a1af91ee2cdd20b13ed16620e2ad2c61a2947d2263309)
(br 145
(k 6 10 0xa8c34afcf4869d225d72569434949492972a494e3dea69f93d1d253cc6be7f2de1f2afcf5253e87bd7e622925855f9ec14a495f9ebe543450a13d4539f4b98283ed150d5361319)
(k 8 15 0x4b44f5f27ab242ce7f05272214a39fc648c87d9e97a43486a7a7d5892d4f572266959ac2a4b9358e7194684893d4e5491cb19428fe6320a539cc6b5086b2b482a9c8f5a8448fa6b112488fa1f5621e47d9e98d935f0e63f931284e94b56a1f33d1ee84897d055f7ccc47cc94369764f4f74be824c53dafbd59241c909d30927a9fa67038c93f51c59d8c81812d0ab39fdcc56e5a525194f65e959334acc75f829bc958f59e9093de62243071eab1426821cc890b12cce6711d28697c514be529095c9ac399121724898c73388b93586f21a7aac4bf5f968b32b67327a7aa1b3b27a86ccc358892e4c6282a49e6bf2b82867079509723a51263071599cc99872ae60a4edea224a6ae6126b0b1598e944872c14b15c97e3297)))
(br 71
(k 8 15 0x1be6289850b0c7d2626f9ebe509212f510374a2a1cb3149498a26ad7c8e9849153dc515311f6c22b4b224a9d27a89a84def93d5096487912581a12e91ca8ea7aa4a4af70c92b5f27aa131355d042cd5a2b56a16c3e4c22062a57ce5399bd421caf71cae944d561bc52612f70de84ba43187ad250d59902b14bcb45d8bb476061564bc742a5622a626c92edea12e8144ce98483792e1427981cf413b3d81a12e972c649f8509cc729422d4734e98ebe14254ceca2a32a4a4b634fc9ca7f7327e959330ab2b31d7cb64cd3f0634292218ce6a11334ace69d37840c744659248ccc58e82a2986212819d8712442d6ae5f31884b0c4e9ca5261263afcad2e2a4368a1729533318a548e2395424942ecf50d48cfd5705)
(br 151
(k 8 11 0x2760a0fa62a75924e4c93953750854a24b30f972a85a6871a6284c51423e91d4499c429126b23a6496a779b8c92d4a92e469992b307764b14bea30a11435f648a11524e85b50d7e0a23456a7220a7ca8d12c911564a3a4142695a3ebe672a19b89d192892e47bab44f5497ca85a67f0b3698c52cd3a47442b24b90b36489d2349182b154620a959058e94907d3fa24a4a1592b325626e7f28c738e87d454f564a04959223d47d1dc26acd92f9083cf59632ca39bb95426f)
(br 159
(k 8 14 0xab0fa4691240cdc34d4e21a74a25562448510ad30b2ab51848c8cbb34c18ac90fa8ea866e215a6a31ca21b13414e94484163aa13150d42aac9e77023a4382a15424e8e521a9108582accbb5388693720aa772a84869ee829d2890a77b93d3e5422861a74a4556172868c95998a1d47ab2453b9542851ca5098a8d1d2435a60fae95c93721a77508bd62a45466f02ed12282a756be4b3056d05f2c54348187739612e9558448faf93a44889156c35a61f44e946c52cd9243454a2472a347498a9d0a97498a9182859ab49e9ea1f60ac92062ccde4350542c744f5f21f51310a3ecf60a34c429dd1329e1b3908eba66e4e4f79e8f7988a786b95427f)
(k 8 14 0xe91f44b93a1f522272912262447d9eb254213a55a2482a9cdaf91420c52860a748ec869d25f4b8b9518489ccbb53a042ed4e314b95188924556bd0e93e94a46448c344651a48ba54e425055c8749473720e82ae44bb2c215564dd314654639a9d42e50e91374ad394bc14ea27a8512b82a5c829eaa364acc103559a65912153a06839bc98c26821f33d212e99180bb1d9ea1a2c2892449d92cee0a1f33d0c6314b911aad284f32120e818ad47491b9612e91923a5ca918912a2c94491b544e59cc166e4f53121a9887cce67ad30f7989153dd399eb24435ee3dd0d4e67a89cb4898f93d4569430d44e5a4f593270e5988c94e6920a77cab45694ebb1022b4a17cb245cb967b230f93d67a899153d472c0c5454148dcb09748a11431d17250b9450b249182cdebe7f))))))
(br 122
(br 93
(k 6 10 0x891523e52f2d1521528d908911528d899632313e2ac9728d8227d13529215489758c64234917c93e3e55213e89518c14fc6d2a62658b24315120daf914e9f3152225d623e4909b4a8a255305)
(br 129
(k 7 11 0x166bf14a9f98283105478c12cd7e4152511e174e941c667e5b29292892a92893e49eace0a3166f1b10625c74a0c9da8c749ce32465252769fc760b0b1525284fb25f249d374bb2c25e6e9e891a08915f84898d13294fe5153d1424488f9b52341226b1cdcdeab)
(br 141
(k 7 11 0x9187f1f2a39ba8448946166b10b337a7491951599f2a1398a327437a7c13f4958972b3101485667ca850a4fca8a85530529259a7a9191d0e651a4459c0448ce69f4287328cb393afc214599fd421fc1bd121750d1027d14d98a1a6d489cd4e12273131a69698ea7a854f89ea14b15487c9128111242acc59aa546c9)
(k 8 12 0x1052fc74a0a17cbf15259ac65b0b2024ee122769f0892f9062a49a89b242fc839d883859865a20c40a5c648989d286cb506a919218440a5ca996c2e7ea31421014e942b35f9922cc40513529142268291a1a59a9d5623aafa8442e5e244599828f58b242028f9d996bf398a120248afcab0898588955b2546325010cb64891acc8180cf456a028ca83211524ad0b59ac425b099599685ba421280a067685996bf4bc9c3992e1cc97a0a461cc97968a327ea12952b1ac4bb2d0220c41b24bf14a1fc959ce4614b3b4b9ad3e131648cb4192e23c4555cb455c8c20c974fea290c1552f7))))
(br 132
(br 116
(k 7 13 0x10d5a8859fd7f270893151a5a89f418b35f90585956a31235f9234fbdc468b35194a14a7349d222952b32d3ed30b3828ad2462a29280afcd320d3723221e6f0b0894e95aab13a4654acba6c0c5a440ad3498ea1a9682cd7252b4eba2cd561cce513a56acc8ca6e8185836b944754a8127d9697)
(k 8 14 0x4dc283155f89782ae427ebf3e9731916a2ed1aa689596abf968971934d1ca64d74fa4b410f37818cb4b91b39afd135685f91364a744fa34234ad5fc541f68221d1a4ec158a3242d512468c94098214f1b32d22bf1a71386be49692b4f88109795a7d7212b82be49f628ad32d2b28296a569f9884093ed31122d4ad245f232d2f2d86bdc519ca534529ac3994a4e92e519f50d409661470d39444a86294d686a04b33f91e4ec5988ea9b3b4b95b2109735bdd3e10225d3f1d097a28818a8594869a8d23a236999ee7325d03a689da569772a744fab4a7a56998c125ebe29a730d69791c341cd3a0f34112e8756acd7f01))
(br 97
(k 7 12 0x4752f0507f25c508e50feb34e92ebf9384ecbc29d9213ab3829fc48ce62d4c916a46c14793fa7c2cd3a1422cd3a5939afe3629ca508964a7d77010508959cd3abf9385fa0b0b32d2e18a9d2844292243850a44854f82cd3b01434c53fc1428449e0292a629d39afe361524fb24b541576f9052889548c9539fc9f13a1012ca74a127ce6bf8d842922bf1428713154a0c1b4815f9338fa5d96f7)
(br 92
(br 128
(k 8 12 0x10252c741e53e408975997444922bd12753a3420d22304ce0bd48afce62349f11aa111aab3f82455650cdd05518a113d574ba28cfa5ea448d6996433860afce6414bf12740cc2ab3f83ea0d4624446a9c99a8da61665d2352f6102f556917b865bdc5fa0b1b398ab156f70a182840a857e27cd6415671b3f88d236568bd55a45a62449f2f48111548c7455a168351865a7c484fab30ba24479568fae521665a052e6f156206a13f82fafc59a8546204634b95d4f425d7e7bd3646285030ab4ed4d474c659a5c4097a72a8e3244cf71ca5e90228ca159cf44c54647542bf69855a9c40a8440912a325c57d426996312f3b9face0a85)
(k 7 10 0xd30a12fe36ef09dc55460e555cfc9fc752e13f54a3455a0e9112b4082e8fae5a7a5da7050bf34e4a8aa0a0cb4ee7b1913b1f52f0513d50a0a08b3da0855a5ca38cc75cb03196558d34b523748ab262d31254f557232632d8883f86b4fcec5e8258d7631073b4f91f54a246595632cab8f8451bc22d053995a5e0af7))
(br 82
(k 8 14 0xd30a38dbbc475428c8cb44c8c8d320d633b74c0c0835493ed3475d215a62a632d0e52d8ad358e555c8c5390627d5a55996d388bdc2ed6a395a634d2d519231432d08750b4e7a1caab13965a56d30b62b4a139c8c4e90e568831cd432d7b81a691a34b52868a96cc4558b31f5a725142919a6122ad0de394fea155cf64e40c55a46f728c55a46bb0fa50b4e26f912e25e3a2340d6817bc76c62773d1022ca343dd031d2d865a0437a253a0f259c9c3f8f25990c3de4e899273b9666f0e53bdee1be065d965560a19e913819fc4756aa325e6e46c8da673b07f59c9c1673d93ba439840d367693bdd139189f10289cf44f8a340c740f29f9e89f28e3a89c0c2cc4ea067a4be3b2705091f279eb963301)
(br 137
(k 8 12 0x20241499aadf2a31d27ca021533196854c3455996f964bdc47c80d7c92b05562759703083325f228c6597e44a745fa8602d30bd449822348927a86b24406670514e54b4df2bb07cb2dee32e0632c74a02819f29d102215f2a16993b42d46182a728d767d20232c476822265aab7b87f414cb2027490515a4ecf5257c982ab8190b12d2a512ab518cb10a17d530d2729388297d5281ba4408a32ad7b012166587f10d449bd56f9699234143fb4c919928286f69a1a56be57691)
(k 8 14 0xe6285471b77865d045fc960612e51cdc99a3681afc518975f9d2d38091b1824bcec305a64b12ecb1415e8da6092e81aadee0c5434ab4492ef722a34e72e9107157155ec060a494e924a25b3108f55c962232c65b4c518972d95665cb61af70a30d32ae9a96bdc8d92923e9abf9885d93116556ad156a19e8a12b455afc69889518bf5597c64976559a6710638d95646d2b69a46a78686f1eeab0de0fa869bd4ed31492b73137afe4af908f9e88f7b93f19655a3d7e13f5395a749bc5e886be4f21de7ebf69915434349f22ad3b3d91c064e91))))))))
(br 119
(br 90
(k 8 13 0x216a322a48ce6484b14b8f917b0b519237b8a33dd0389901107454f27322a44a8c58a66972022c632484a32c4839e6830321a48e02f78ea6c50a322631d8a9f228cf71ef3b12e518817bc7602a507325d138686b46c86c84f780919404b144c516465163321859212843ec048694256c4df21425895590c2c465424862b072464bc348a8f225d239094625d237bc063aaf21681a6241d034c5424bd0325f0b8c8ad4744c63b0712f989424c63a56c2e2a26289ab32d0b19fa671d13e3c93f8989b25d632386864cc497c943ea4b131422855b15435f2eb)
(br 83
(k 7 10 0x1230f539a522427391a844895221ce6c91ea2aa4bd237eae443491c050af539afc17b2f23a72d7e361069b0f597c6e32a310d4f6262463a20f1d3d444cc246ce6bf122aba08529ed13192475427326e46f71224348ec1e3244cf721a39a844295a48aae46eb)
(br 146
(k 7 13 0xfa52b045292144d5258abc8993785a8c8f9019ea26908895182b4913965a90c2c48cf99fc4dd6272910c289222a94b43ad124dc8dee47d3f4dc225d63dc872254a15b414898606ab0a389881a75ea202869cc8da16a33dc8ea7655a2a60c0d22bf13a17e9139952244435226093b13182f581840d569113b85a0e81a742e93a23c8756aa5d6c9)
(br 62
(k 8 14 0x8aa42a32425791d51c6c2430b519ee4c51d26294a2285147158dafc7b89c89b1ed0a670de5f939af9ce36c90429ec9b2bc3267a4357e5be42738dc8c485f24a4aac757e1294891d3991d4bc348ec0475a26f9649133ac868a14c4b17ea025ec74395fa86ca6320bd98a2af92524ee3225e62fd12e2c55e2c5d70d0854b87b1ace657873242575ee859d8af2433b2f47927a98bdd370191ccc7a864bacf78890717f1b1ee579d72311b88ac51f098bdceb888eb89d74c215e808f53e626a107ab05d67bb26721431b3ac405363d542f720e8d9eec90f788afc46d218391b7ec64e6284bf0f98da3e46536a31194dabc41d4237bae2a07bc75eac922abf0588f3194d8f550b0444d1d8d9194d89bc65d6a38188cca4728eb1d1ee75c8c4860e4851d81921277038c883c8480bde469b11d81c7d2f41)
(k 8 13 0x20283a5c9c848afc4bc979cd2223a8151a862b1b0978391d8089ca8e26f713928dea8389112f078abac489d64844b93f48ca5ea28426e7e970f56488fa7f6b4e556918ec0c8c88c9929b89915465d60a181c548c9195cbf4899d70d9492d1d689b25f210a8aa063990d75a845184050d5e9ed22bf13675b24a98eb202869ee9b318fd43652978e84b8e6a512eb907ecc51d405ee4e4ad4047ea0286c752e9b09786bae464650323283c54529122fd8a1231d44d42474658d72324694afc9793b918a994a8572fd0c9629313ad1350be42fd722bdf2284216769729a9da9435abe4625c3dca32ca84c98ec04c333)))))
(br 123
(br 130
(br 129
(k 6 11 0x15186ccc558a8b14f654513251670b1a6a7eb58695f504b59e817ebf3f92a6c475259fae44ad3f8ea3e2a495a764dcfe4af523e629ea50c893e495956316764dcfe4b09)
(br 149
(k 7 11 0x1332e44854ef5266eb4241429f1a69d7a9722855e48c53942435a73f28227e432f75d74494a7488419a69f7a8a12449f5c92357ce43e96a425f22bcf508362c248fae45cbad3e20250abc50bac4fcfab972a5c27aa114f0d495d6246a74951f5c891a9deaa9)
(br 79
(k 7 12 0x1233d4998afccc8ecbeb64947ca9290aba730a148ce4809ea8591a6c86a4a4365e34c629125ca5c7a97292cfe3e25e0e3d4729ac8494e5aa6e473b0c3868c37c883c84e515b8e9eb0d3e4de4846194f49919233e4fd5fc6c8e9215c92346c29e46b99e85c94ea1c85ea2e4b50a3be53f3e91e6f14e47b4e4a485250df1b0de6988e9c52150cce1aeb)
(k 8 12 0xb93d483891759078eaf44769a4760e46d3375c34435254890d64be45ca761d70d9994991b942d9ea4d9d619248b0c86a4aeb7c85249e9b1230d16a48b0c9ea1aeb24291a3eb972849512ab27242a6c47d564dae44758a8689192bad7a28455ae43dbd49093d9185923e4aeb54cfc16b3d8e9ea2671d245d611f869d648cc37ab2552122eb4045393a2029d2d45aa153621b332929fc95231d5e8eb1338fa36849d6c911b61c05f210725e7b1d27aeb097136b1284918e9864cdd70d187011239e91d2827d838eba18a126c978fae5ca63))))
(br 145
(k 8 13 0x569924f09126d5b2912b98a4aab18a44d429587d4b53d6484d9573d8098c4f572749ea244833253d49494ab5f22ae7e95aa44ecad2e52526e0e1367d0fa61ba52588893a765913b509366380b9456a0223ac52253a15252525569ec80a3eab48823622eb538569ca80a34b54daf43e9425f9860e63a8bf5ec7480bd509202928e5529ea0fb2184cecf60e657c6c7ea221fe021732184cecd60fa849cc8520e21602a110ab54d85c94f3d4c5252922d64a0d6975c8b553c25d69f)
(br 150
(k 7 10 0x90c1c26e7e30d2783c3409765b0e1a16b0d5e89f9d70d72ca42772b848b91d683ba57a41dcb1d17251c32552c38697a13674b0c31c95ca17aafccd2f46c988bf92a133b4fc444c542142c349c8dcc60e13f25888285d66f1d6b5152488c92449f50b0e1a11a4e9c495a24197534392b55ab612f9)
(br 160
(k 8 12 0x10107380862973094bc7488c8488aa4839fa44d2547cbf172d388848a0e2d5131d80af42625089da85931d83a0209164cc45fc044c556e988b9492907809ea226e9424f59483ec043ecf41f6765f95725888224deab2d444afcb797e44ebe404c92fece7d0811a65596abd808610a5275a6559bdea8f17226cab7ac7c3aa7627e83ced3e1f5ea47c55cf54972a863b0324e8182f523135f85969869a4449d22c99891b12b4e98d4d13ea3a56fd1060c69d11348af57e1230744da64ad57254491b13a7e8c94ae7b135089f4ac89a56ab2222aca389a12c9628d310e1f49d319275597b111424f90e2d4a13197b1b15f1f493cf4c65ec4e02f9)
(k 8 13 0x8e9ea1eb2947613030c614f075095d88b947a98644c7d8887b2ac32d86e50cb61aa65225ce5039a9c9731a0461a7c29e760fa633d92924e636586d55a463b0d086c7c98a1b1b619d611f54cf6262273184be40fa5cc45015e853c452f16a538eb5097b1d23a9d9d69f8682a5961613ecfe7725277098192949429d5675c9c80993137c8426060a748ce47a9d62125492e6d48cae1b2912989891404979f64a4ad1313e95bad0986be480a6222675cce1a4bd3b92c445a9221d64bcad3e2448f27c9592552677092d6061f4b95ec76d2d3)))))
(br 131
(br 129
(k 7 12 0x9e9b13a3997647d2f19232a69018eb248d897c4d764bd1f65b4c1ec9b25ecb8991b26ccb8e8a13a519759bc27d298c9130deeb64ccc25f1d15a4ec4c9b8deeb6487cc9d1d44c439772f69c944050d09d90a26589f4c5282aaab59223f4151d3769c245e9d27c8f94a53b1d27384901252e95282a6afc95f3132530917a2c5cb1d4d915058cee3244e831d0b18694212ebb74ca5d6b5)
(br 124
(k 8 13 0xde91c8464c9c2d61650484b252144e367f127030b2d233326e2465ac31968da4f41508aac85292f56aaf26693891ccd279e86495a18e029b2030b266cb90a5c56853a36464856a2434d1868498c53a1d92bb176494f2284a7439274a446e6292a1d4a17b011f44064ea157899a7ea9133aaa4a9107d9eb2493c045494a21d4ebb8984894b2543612d323642c80c6d422469f21699a5c2849d80922af11248a8abb6193346c8da669faee2705)
(br 117
(k 8 12 0x236949452e6321664b0525a698ad3262a23aa726e97b0d2582a122148e9a6e90a161953059facc7485d93eb51bc4293e1bd2216b1d495773f828448fa91222ad69af42859229d5a41482cfc3f8de69cbd6615ad35e9193249713330ca7509193e8971f57292c153f210916196a2ecb327d2e058ad67f1d8c9434b437abf1b11d6196a549773f12f3382892c9c56ccc568858ecfda70d24a026a8682790a750c8453838ad4a750ac429d4229da6e98e8c925c99b4e224846f1a7330ad1669d2448f69c941d63292ad65e196a12e45e8cb509727d0d39093f9ba9c8685dcfe328dad427cde29c8f69cce0ae5)
(k 8 12 0x22482ae461a848d92e284b969acc5c95e5d9a6bd0a161a124be3249d33162bb919a70d098b4ca18e93350450ac6462829995ea1176d39784cd5ea114e46666b982b9412f378e8af25cbb918972bcbb8292149ca09922e60a7f27e9717284b4d6620a5ac6c0df158296aaf026d073f8289b5aaec4893a13b212173f57b4d7a34c53e362be6615e6b2ce4f3d0af29b0991c8416b273984ccd6a12d55e1213ec8cb55dcbc5aa6634c284a73fc6c6992f3f15f335cc15cb01246434e528472ad4fe13f548c34261a729ec8496672a6c5a8b512241b0e7f0b4b89b9152a5073b22a20ae54ba6c61893b956b0b5789f8a924ee5ad9ec515ca10d93b956b0b698869234cdca22430d53059fa0c869ca971525e89b7293eb50b5122a7548ad25ca572b4d76e9))))
(br 143
(br 124
(br 130
(k 7 12 0x32e7a72a5c1f53e28522af27e246367f06327d334b8a127c4cd1b388fa9157848c6cfe22444a45775910b28e7e99a0628d921473f4cc2a6ab1b27a92c0d2218b41112915dc4c4493a48836d043b8714fa3438a758b09186518712855e5d8bb908c51229d2ee12424c3496364fc958de9d1414ec244ec9606f5)
(k 8 13 0xf289abc89a12bb26621ac31124855b0996a5c48e6613665a3713a084fa5c3c922af10b57cdc8d966c161a842840f26384ab6424254615e81ab4bb4a457976bd89ad4849464bc93a12a313d51c4ebe1094d8a161c851331884c0c15b0981b2caa8a1a0ae61fca39b83d50930eb27f28ebf1b08d4d952bb43b249291b40c928faa38982764b1b7a8a327c912741cd3a4b87d51d7c2455b2913e1cd2e4e98c40d5a42d3a878487f256859969761afc8989c912f581844cdd3113da0c4e6617e9113a48912a30894884e95b41899417ac0c4f54a7aa26bb14a4e87148abe4a15b135a848976891230d0da5291a4ad3af510a81a565d992c517e21c9b90833c0cbb89ab612ab))
(br 122
(k 7 11 0x17f0942c4bc148290561aa41a72f2c5fa5051b8285c966973a42e52e59c16132b13b2a4b382c8420d1316259ca6121054b8c15dcfc978a182c6d870d102369829b89b1a6bb898829b48105f26e7e1b582834dd13379412fca0b4c449661f582c9286a08489f46da68a92767f05928a517e6d2cc1b66e51555536330b06d44c36a6e7ea6c161303)
(br 126
(k 8 12 0x2369f2cc4c6168eabed321a2e5cb231662e5cb052265c931206728c15ec663a2f4e591848b144f9caa12e60a0bd98a248197ac514a548a572a8481905549315e89f4e53172ae4c24148ca470d23a82c0c88a5e91a0ae53eccc5c888a5d7e2e60a20a62d244ad2e6988525e0ab95993123225ca3699235f891a444aeae26c7d9fa5e0ab97292d1632386c245c897aa497c354211350abc972ee4648d2f8c8729669d166a11ca975f8bb14297172246af25d42a9236b30975cb960ac3)
(k 8 12 0xc35dc8d0921a2a65733186848bb58d5e69857b0d53151761a630cb94bcad3b16abb4f97a24aaf2e425e565db0d533f2564ee12999094ce462bca90b14daec5063a5c83eae58620c9b2e612979f8b0ae4a18ab9482915267053e8b524b0b938d34162603ad24cb509734105c9f4b54cd465fc64869334d83ed0573058e85fab50d16232d7f1d1625341b69b1974c2c1c53a454b325c5993e5053f4b9f5722c49d244b926c2449bafc5442c9b32c71112914e8e525c4d9b5634d74c161303))))
(br 147
(br 129
(k 8 13 0x8f4dcc925e32d1ed31223e53a51a265c996bf25e478b332d7eb12320e6a13f4f58e9299b92915a4f542f98991b4bc8dc76026f1f28ea5e44c3e8e5474df19478973057f3323a48912394fe44d1e3e50b378ad1224bcb14e9f43153a6f6487497c771629314a2250b49cbc25e74a253a4bce921aad489bc1746d5494a44d5a3e4ad1f25055a52964fa3e52f42cde8f698599f2ad15a3056293112a308f7a8f5394f93ea7444885a8cab6088f1f5f2915fc94948c57c9411f259b24fe226ab0fac99f919226295d2d3478f947451889305271b12ecb112609f2ab14d4483e96d2e608204e71d59cec5366e15ab31b6ab0b5fc24949257c87723a7cafc74a3c949018e9f27d8491928458942e91255553a9e8818ec054a0de474a13b8ad2fcfd2f0e51631d8ca3dd6b5)
(br 124
(k 8 13 0xa08319675f649a687292a79494354e4050d5acbc4c50d0a1a4a034127e7ea5286a9c436bf254890d202a10fe43a758624aa6a7498ca48784afc57d2f18a50c8e7a23c649a72f9282acd353cc469c96221bd230a748b4e1aeb0b586a0217e97a3e4a4c42457f49406464c4142bf618f52b61349156979495fc965a314af19280a8c8489d61864cc4da12ead3258abf9bc2c3590929d761466f2be7f216af15e75c8d42404ad2ec8095a6315b290af80af56a1fcaf1095dc8c314a15794627ead758ad2247aa3c46912c55dd05560f6558c646cab809fc80a8d7e21a9ea8c6323657dd657d768706f23dd6ab648f513a519f4a096a2f4de0c9af9de4a4fd2faecc50d13d988633e855d7e1aa70a348afc274c65587b256ab4890b2ae0218c86aad9221a7aaa492a7a7aaad768f0f69490e55864d7d2f31a85a713)
(k 8 13 0x4a54e8585f8a51d28f69c944b4ab34cbf326170959869a475b147131928c929475a60fec92ec18caba4a6294a4646a7089a46470986bd495a464b956226c34ad422931d097588c35fcad660bb48e266f172a75e8a14251925646d0b2f522bf12e1dd5548977238684be82a10b1244c15393a50afc50a1b0b72bf42be46186a16492f1a65792f0b12f235a8c9216d30cb5395630d43233b85096b2f07b24e7e284eebf27e9b8a12ae470b728c934d3d4bc2761261afc5f9a6324bf618d33244eafe130b598a748c304af89aac28cfa474ded308dcbd1d37842946b953afc57ad57b01)))
(br 151
(br 129
(k 8 13 0x9dae42beb982a6eeb13665bd4519925f85298da6588af8db0532537131ea3e50109150c143f9365d9475f142fd14a56b4e266f0eb2e67a898445d68ecf50d1365dc4cfa4f4eb1764dc4cde10d405367d2266f648cb5fccc7c8b92f490a75d62f4b10893e536146c575a447aa3a23b5175a74de224b330459ac418273489732b42c4eb2d7e1131d2b44d9123150d4895a3acc54e9bc3ad3e1f2911f27910e4dd5f27b053626e82bad3a7d64844ba4b31521654a2ed5a8f11244d22439bc5991d44cde4fc89be4b2589f5a7250c646d26519153045698250a02f94753628458a2ae90c68ea77015283a62705283150a4a860b1d20a1be829bc95d6b5)
(br 117
(k 8 13 0xc934d670b1135e857e83135088764828627332267d11e13ebd4491342d153ec95a64c52524b152525ec4d6af92563e52b3966e164bd8989b9967d2243966ea11664ad7a2da9172ae450862a457b133788f26c7c9ca6313d2f5373f0909bc7d8ca7e6613af927e2e4891f4489beba1bd76bd4844849fa425969aa64a2e4a11425cc84485424eacc4ac9d5092109e57cad1aa913a74972e56188f0bd4764a8913f929f45497a72ba4549f24747d72a856b05)
(br 141
(br 124
(k 6 10 0x149142c516a1054f8c67d50c0450a02628bd17a3ec14fdaa8bb4e61b130e61a664a24ad5d9413e8bf3243194a43b4d4e0c6a50e65d9469b5acc49c85f993011924e5a70d1525093a86c154ef5)
(k 8 12 0x4648e8a730dcb31262509ca5993128469839c7542b35390528428566bf61d241729f394fa20a7d17e69ae439952a1538731bcbf61cac3e94e262a1142bf61c34618a5398b5325055d905578a6a3b239087d30cc918657ad4619055a9dc5fa0a648af5a8b561a7e1a0d643a845b4fa13e6f14e855f93350ae48296a4557ec372915172890bb454fa53a3428cde112b953afc578c122536b55e86f08750992a70c9294fe292734eb0d6701242868809630513d40912c94fc34d66548a92ce0b2b09f1526d2ce0b2104fb26ae27ede1429f42905324d3548c94149e946d39cc354e20aa90bf59d2482cac2ce0b211820ee4fa9caf50857a84c954c3586f5))
(k 7 10 0x3d450bf44fc82ccd5e3d4fd519053f5762a4f5176fd69c3426d762bc5dcfc5197733808a334c379a6bb7eaf49f946324b54fd76414631775f998cb0a94790d5388744aeda6f91ca4067e16af90e60df05b1cac3e5015acfd5e1f3211f3150f559c94294af7cad5a70b))))
(k 7 10 0xa334cf91863e4bd5187aa12f969c2c728f5123097c8b3172bd2124452398b945e93e59c04f5428488b380af461b946194d314ad84be62b1b27642c8acecfa08da45f26f2d432df27d899210fa74c95ea23665956911f425d968729a24652404ad43c2c3e9821f56657443922ad125ae9f62a55463a6cee1303))))))))
(br 139
(br 79
(br 117
(br 105
(k 8 13 0x9528402fcf4fa7dc15094aac4589123e542163311df3d494fa4953d51457e7a7d07d9ebe5094aacc3987d2f9065153d49451c55f61471f1073184ab458858c3458cc4e24653f3dc86ac4fa22c732327d295d220a7125e20546829f4e9598f70f798c3509568589d297bec86bdcf950ad48690d494fa166f93dc3ea1b054483ea1af722a22c7320e22fb568b1494918df492424f522f92a2588a348c352abd26687a7223a25f3d3eba50d8287121a989f4958485188ac7d0d3cc255acb)
(br 140
(br 93
(k 7 12 0x1647d0551f5627106f589020e6b1326b692846cf439ac4e28f1921f6a35299a890a57a8c91bca92351e3888d33512cb0b11dc6b408cd448791f6829bc973e86b3d471102a0c851ab910f888e227a66c4442ac45353d3e9c5920da66a1b57558634b8849c47d8fb1114d3ea046146a540fa8d9092a205111be0a1bc4460a7aa359aa7)
(k 8 14 0x7a942284509cc3d50aab53ac44a8b1c1d423bc4fcde4bc1ca4c0ed613a4492b032c66a5287988acc3ed2a335422d4951b4a92147ab351e20a811124aa8c2c557338399fa128525a25612970a1429253bcfa4492acd59b243d63e25466a34ce174cd51888a4258a2ca90a145b354e0ba3ea8c3e8799ea5a972d69a87988b3566b919a3d4819c4f206d459c4956488514a66a2d423d4871524e90a3c8daa54188d1034252f1f20aa15cb2c99ab62d491a76ae3a53520a86a3b4920a8ed143ed0fa9883cfeb6abcf50a20e9514226b2d5c9e455e7a9989ed5e6b811d2a54b88f16b2f07d64c16721234cf022867f0521e4e53f7dcbc82b2c8894a64c1d5248cc91422859288c1425e2257c9764c1d9ac3))
(br 119
(k 6 10 0x1153e45c91eab1164b9723349a972975996a1eab923d572d23625cb92c597230b988824ab366997410cb58cc5ea0b52cd9a58cc61b0f2224944295659cc5ea13da089796acc96aadf2c9)
(br 84
(k 8 13 0xf91115c8b95191eab0f9509033e55a7ab2446c90b2df25151b28acb7ac8c08374c467a27b1198847bdce99293515650ce531869211622ac8d9a8cb64cc5eb0f1315e86d505724c56a4f497c95f20bd9aa4a89186e92b41ae8246ae62215a325433d2365cba62a2a264c945d8ad64cc5ea23687176a3186f72c61afb05d6696d5c9d27a865ba4324cb2ea8440a22b99e93910291d449ec461a3a455a24b9222649664b05)
(br 154
(k 7 13 0x424494b908d6688d5cba6068495728c8f7aaac98a0684898c25417ab243a6123350986858c35eb2d1ea4c52b84c8c505517a9113d67a242f52228f928ad29c56c2432d0655d56648cb46bd6622c4569325887b9c56a46cc458832cbbb3c252b5186c3c9893d172e98a87ba7f31868ab1d297ae4216363265ec327a58aedea294978e952b0c3c93146af44a855515312955ac91467488d97ae622fb)
(k 8 14 0x4b505071225560f31121a6f82af427b0f48c5adf7257492d295ea48e122ad0f23efb88ae48da5ec320a2543d65ab94b95611192a247da1e951eab93caec19b250913e9f62463e955d95a0e29524b4159b248aa5a4345e9773d7c87aa1ab0cb48fd16120715cd145d8bd2ec45ae4e24e9933d888b90b93365ae9115528ad2e62264cf46592d528bb42592f5a089edc4f90f93d5766f1d266865a1a84dc45dbe4ba32cdf471f28d8f965c8c1d266a9d7a5d8bb27a7b9c5731107132d76c9989111f63ee3e84ae488a42828b93365ae92124845dcb63ef5087c85ea324bb7c8fb1d2430cb918bb7dc7e222f4bb48e0b3d21e7a92332612324bb7ccc425d865e8659f4892541e67a715dc36a28d))))))
(br 97
(br 123
(k 8 14 0x4c5062fd23a28b51728d172792842e44459296a0ac52fa5c830be44891a628d0e244943353147ebfada2c8f836a0c710fe89988a63a454ae4a10eec533aac286a50b94696b310c99888d2854aa78787aa628d2842d4809ea8d2f8eea51ea79918469cc6291a33485ada2c3d6467c9e57f1b12512e52b162229497808529fca90b29ac044fe6a1127f1cd930d1479a86da1c46620da4b892cfd2d40d24215124bd44294fe25aa5399354bd0427f355388d1fd4a2241b592a754cc5eafb)
(br 93
(k 8 13 0x43d3156c64c6c98a13230ab25d9216a3cc6d09918a6c261f4312343cf25a88925593351335588aa3684d7d9282890cc4435354ac26464f5214d4a8a373129b0987a3499a3a33613190c9538e2448972ac247433fb252a12a48646ab0959eb250562be4254a587890a6219a909b66a52c3c988cda0851908cd80c8d1a10f4b521ab8cf2355905254a1ae44a9435c98b2312aa54b83e4e2c541440512cd0da4252e0f30f4251b80a5592f525a2028d1c4a70d63d5113e4e2c508d1e54a41d2e959e84d4c94491b52c048dc465e0fac93d60afb)
(br 141
(k 7 11 0xe93ec50a46cd0b5415d23d4f950874a0b3f18df6a907d9eaa964b1448d1a648cd5084fd1a7aba5f7350fb24679284c9c08a1324bf14a3cbee6a2fcb92951a1f6b904d7da855273074a0ab9468896489aa46e95a90114af53e5424d4852027aa34c55fa2c8291121e9194af514a8ac051a404b35a90514a5990553bd429ce68ac05922a4b50c68d1e44a96a46a14ad8f59e82251b3174cd5f67f)
(k 8 12 0x91be44d6e29c9ca2329aba6c6fb08ca960e13d50c84284c564c1462afdf256dea8b0f22544abd4f9529050e2b92ae9522556254891c4389e4808a57aa0d9617e8d4644563b350975f99b090a1548509933d4158af912325d721353f5481c4a13c91f575594af545ccc25d2a27467988cd8493142516558cd22c1e66a84a5d9612e548a1234a9668f24bd4b2b28625a9eb2495cd53148eaeab079529524cd23339430aba19e4a54bb2dea405313d5630a7cf51e454f54c686274e5544f5979cdf70f))))
(br 122
(br 93
(k 8 13 0x674d42c5f655974358da2359a43d093eb24388fa484cd3f890d5cd633c8c35a94415127c825522464a8a03053eb24358faa54b84698a5d4d43189735b257e1723e99c33a02909353165a32d4384a366316f659214b6ae8d9ae473b1564b496aac40637231513cc3c7c96652bee7a2ae4209591aac9aa32c915687a468d6683e51a37d1c2a4c548b244660248c8e0a0fa99254b49f236a340ef434698a915f92c12a25632b3294f214a950fb91ae51a3e466a9c7d9f2424672031b91a548c8feb36481e6ae9516221f4325a3cd5d2b191f27111b55e464b5f28d5f9cc225563157e224f9469410f30f3ecbf9a8449f659ae4989f682889a0b14ba0a75492d57cfb46be499a1e4c5358da5a892323f98ab3135848952247d998892547196a5d922128db248ca5a9712d4c43cd0c7e8dc3c4953187a5a8dbed4a87)
(br 101
(k 7 12 0x1313e4ad88c8a562986772d1928cc2443855992893e41e46f64a95460cd8c8813250e314be4d15621c8697d5a5c9e4256ce9ea952f332023386f1e60a5f93d21448cbe52aa5931b0ab2e436912a9258c9152ab2f8a9062d74c22628cac50a235525f458a50cd3a521b59193c94a10d351bc795597d2f0f1922865f242648e921e336b26a794b81be9f5115262b2458c654a20a8d2a482b15f303)
(br 95
(k 7 12 0x122f9135234da2f8ab21bdc14391bde7609aa76630f08f98bddf60f3233e41e53557e467ca343cbbe36731ee326ae3367e43c64bdc8f0f72f84d606f725cfcda3bccd27f4f1353bdee731459fa1e5155b7b97e4618b3f28662c0df28b122429194d4c99f862cec9fbed1b59862c0df2a316b2e8f71e59250c63145466af2323229dad164c52d16b28e5a811ef2314387a060c6737bcd5f697)
(k 8 11 0xa107dc3c545f6f719a54c6ce62129a8a998bdc28b343e8e24fe4652ac516c920a468a5508f70e71b7dae48792e29e4620a51ccc3a52e54c3c90c0c449f221f310e2972ea1d8a3dca940c3ece92ea5c1e61e4edef235c9091521b4976683898a9743ccc429521dd3d4b8a925c509fd9b0f15215a509fca96688fa5c47cc50ef71ee2452e7cc0d92ab1724ecfb518cd1cc3150a3f9574baac3f92e39bee1e18a4d4c92e4feab18a27632fb81905105669e43992d3fa84399463fb2636b3))))
(br 102
(k 8 14 0x46c6c5f95632c8aaae6e878bf22cab32e33030b525c91a1e7921f095d8a12cc84c3c919933f5582064684aec2ad9303a89034cd0f21f1b12355cfc5da2b09246484aa424da4cc46cbb919567aa28a11431b4ce0b510d655898d150353c99a36874584c62222592875d91b08f3e9094aaece75f4693f0799eaa3331769f9491565da56662ecab81d141d47d9f8a31cc979989f966bf2ae073b2a2a49230bf2ac974a8c93ecee9b098cc04648b5284404be8d4587491250a2c96cec2e49aba531848e94c6221cca2a628b80a357e1115ca4a86a0221b5723e626d12a14d729755bdc23731969231432d21e64ce425cb199a1f190b3508b35a88b3dcb5c6d7e22d1b64cc61a146246bf1966f45ccc19d970f0d645bdc5a97e1ce1e56e461cc55d1639afcb364c6e02ef)
(br 92
(br 123
(k 7 10 0x2a47320a4261e44509516468b0a50ff01446624468afb088cc482c2516425054452e40c84a627310544435c268622cfb29a5d1a117011cc88a5ddebf2764451d424446af313691f4c498c445494c2ea22a34496b44488a1d2eab)
(br 125
(k 7 11 0x5fa0b15262a790717f1544505b1cb480851c95d246448c814ed8b2d8294316191c144c5164c49aced46e98acfc8092d8885d8e65d0739aafcb111a54ba6630f22a545010ad235d3159a8a4ac2aec944553f74cd67626a88cbd05a2c0c969115062a44446c0505a282ed1b01455110bf8acd6631b)
(k 8 13 0x196504f28e92b50e130f27a4462a59c6c4b94648d162ce369dcfc48d052ce3707135a09418ea12828814d447503052d25291f83cf63214a4d48d8ab2c59a2aab24a26b159ba0b3b20a11b379ac25d3031968dbbc4593b5193b46cfe2367f0bf778efa78a543a2c8ca8cc23bc2ce367f17e2fc79878bf9f85fc6d0f43a2c55a0a77a8e2a0aba2d7f3321245c3c508b52fdde46c6ce60a5468c6458631968d4749acecf2486133308d6582e91acb2ae624d54d84c3c2cc9ad0ce955cfd2e4dc9d8504f250cd5567f2429ba344fd07276b39ec660610f410da918511e61e4bd3d4856a4760a7f23a474da25d091bcfb1917e8292f254398dabf4169a43d05135bcc8e42263112133543a357701)))
(br 132
(br 57
(k 7 11 0x1012768da56e910d538f709525e02d3568ad434d324669a1f0159b24809d25692a4c487c04e90f73e55a2d5d34338825c9b013a4950f230ab51a4ec2b68a3e4b34acac74a1a11a711f4ad98c6da606b4bc05038cafc5f92a192469a6950a259afe02bb)
(k 8 14 0x17e8b2ec2357e25d962fcb320aa36291b256919374c6d68b079a08e99ba62cb699015dd3c32444b4d5a23695b4d6a59862a2cd314669c5446e6f035f890c05764b1316484bafcbb468818819ad2ec912e51afcbba18bb282bf3245dc158a40c53602bb8c85a9663b17e4556a5992c56962cb2eda73b12a5883ea3440d16d35f9015d8bb62a44405763e48cc054658898b4cc57b8c532dd2a510334d1b5990325d5a434952b5562ac86a02c9464d365856c54f919697196d35f84b62305115a097e4dd416490d69a0af9086be53155bdd8a12a5050562a1af908d6494a9ac057687))
(k 8 15 0x1a6bd1a6bb1311969769839cc497455debf0f740d7ec50d3315ee10f46e622c6730d77b2410e2327358c3c9ea2b1b28c978b551911589d2d3072cbd12bb7d873236b328c51b2c4b96a4d5921126b28c7da1e8746aee020a12d6db1b0398df6d1f636d30c52b5927d87d698ad96a8c4cd92698c55dcf5f20d3569f280b24c57b8e9233031a662bdc0ff1b40c40e32a33dd922bec946577018e8733dc454f93ed4681acc51b1474862c45ee46462c44748c551c55f64f4b525e7ba7a51b15f2d31f28094669b2c3149ec8c4f52ad37c89527b2380aee76a5)))))))
(br 95
(br 97
(k 8 14 0x11520c4063623c7d8fb87acd3a23cf9097bee4e1f2809c636b3508fb09d7dc9c3e52938c6d4e7304eaad92192ab8084eb944ea462766b0105153966c97d85994d80c2c80a22989114293f53ca8a02989b48894f80a628913ab39abee1e32493c049910159a74468f9409f612ac92d94313246c54b8886be501b4c9d3525a9e367f0a1050b26362161eb37a84c4b34e942733349ac5602142c94551b7ca2c4587d49d3a224f950858c28da496429fc409cc39425c6cfe1034339bec488c9204e6cb5386d3e4458e53fd5c449f2cb55bdc7c846a129ac0472993431ea21f3580a3d1626a98c3c489929390187a3e16244e508144535878b52e5cb430c643ce68f7d8a12050b13520602938a13d61e4d464d0dee711015aa359697)
(br 67
(br 93
(k 7 12 0x4bab420a88a24971028dc557212d46e630d12f1110215a44cd68629c998dc559afb1f6868cd3ec66c362a22c64a6a6d226624c50d6088d558369bd1121e1e46da0cd55a335670111b53932568cb4b90d11eab0fa86a9d8211b9390d62a643fa5566f512a1113264e8f5581b4e2911f686a5490a3693a354e1b4599bc84a05320f54c6a31b1412451e8dc9c96a3646e1211e5b25ab492e4f4724e84c455af9)
(br 75
(k 6 11 0x206a9a2cfb42c1ea325f280c9cd39d96b4583d4b99ac3c3966a244e540503277da1653040a6b01102e5325423d480bbd271ea84c0d5acb)
(k 8 16 0x4648c9546598c245f3270849822247ab14f34323d570f0f964a6a468cd7787a91566a84ad12a8095ab38184c59a892cc1b59a1b5eafb878b30a18db045095a46901424fb1427dbe456c44c938a4456874c251260898c6cfb7ca764e7307cc455a72a0264901395350b329b25f60a159bec3d4862daae1e0cd50ace0619240a84445f23e6068aab4424f94350f4045c9314ea0ae513ac953860a54815086d569cc7a942b38d9fc7aa02609018a8f542442e024c5ca2aef564a14568a72b61315202216ad8a87120264a8566cd8d8e92e52526a424f5599117cab446a168c95732e6b01212e5059c06122cd9a3e43facdeac981836cc4217314d603090e6182813250a30606f587a2c7ca2219650c0493a06f9898b123665a9e1211622df6a7046cbb0160a8572d3)))
(br 85
(k 8 14 0x1921fd6622c8f60c0c4291e5189929cff27131369237c836a6582bb21e1327f93853d16b3132c18197c3e57681874c251617681a2cbd115849768787abe48981d0cfe1465da0c5e9fc50d761d286871a192e1289a2d1a2128aa2c849eb0f0f564c0e1622a7ac3dde0da889928f0f72ed1e255466f14323dca50c8f5e9fe4e911226081be4e911de46a15ee244e511a21935b1a4e81d0cfe234e50ee955d93111546ba4a788e9aa2221e85919ee531122071d1b69e43e47434589113572849cde915e89ad3d17150ef48b0425a98b94ba1f7019aa228951ae4518fe4cd161fc809eea185faba2e462c629f352e33f05f9ad8df680a2e2a132479fc23e02bb077a19963d437c051f0322a55d01998b591f019f94323e068b282236021514d6ae8b98bdcda23c4e880ab51e7f2021754f81a2d66cd)
(br 55
(br 147
(k 7 10 0x26442c64a02fb2ee5e2749526636b30326b6737d87a891949ce364345a5638dbecf513246c64cbd22f95da9c7d9ee3ece62cc3692540566ad5da3c56d631d27c9eb5f131b192e362cd011ea2b50d48be576304b3147488b35d891266023049133592337d9011f32d15a64a022548148bee16a3)
(k 8 12 0x86bbc8d9768ac05031a6428cb46e06f70f9699ee81976203332027cb4cbb3dc7cc0d23131a651851c55f27b8b311ead15aa3819760e969ac47cab469976a710d7c8d331582a3488d31f228ca77493c4c6367f196f739c242ec7b9768aa2d5a455421a677c6cbb538c11f63bd0b40c5546b90854588b9985f03beb6afe04fe738d85197c22ca728cbe8526a469de737b8519371974156be43994251b04458feb3818a30f946a9c9fa6576f51ea809157d86495af522afb11951c051632c7a9233bc5091b3f80a2e6611a20b4f8590177a2c82ac64690177a8e364048f080bed5a40519509473f09aa2d5a2168b508e9405471516b8c8fe4fd3753e16b3818a706d7aa65760ad9a8da8f13a325424d4ef56a2deecd))
(br 49
(br 102
(k 6 9 0x2744792e45ab44e864a2d42202485928b1eabb53a347ba1e1ea7da2d5a3ed761134255a8b2ee462ec40d09569428b64a644493a116895088f1fc4e9ccbb599094047508b50b2480aed2e81)
(k 8 13 0x1a693be4649caf7117030b32ed321ee852770349d3a08f22e06f9568d32868aa2ccb2ed4e40474a029d12ead12a2cd3a32c869d34353a04325ee11e4bb94ad74ac4e7092069388b25c17c7345cd562264a129c8b25d02285270974597c5088b48cb325d62738788b1168d132b3116a18087f0e681a2c91846a2cbe0fb58974e69756850966851039d9f67f142539cc5694253a2c9d858a2cbe39a5d920c953a34599274bac43f891a5d574fe7625e4e995dbd4588e5475422b4399013d51322b1d458fb5da0420315458f55da354e1f64d60222cfb88ab47aa4ebb1033ed5a4d5233edca3d4fb5dac480896a4efb728fb5da052eb9))
(k 6 8 0x15a8307a99a953facc2cd9220cb340a5c3351a202cd2457a10b3f2442033f4ab3592074cfe3ab923a8a89796a449fb3502a3))))))
(br 83
(br 55
(br 105
(k 8 14 0x2943e8911f582598ef2cd72675ac2e5ef2f086b05223a498be54a4350114ae98489eba42ce9f051464690f015cc6c43486b252225c852457233aac3dc7ba463a21c3ea6274d3e1210948d74851f2a7ce626cb0b982a2629f1b438b31224394b311230d7caec7c8808a386b04bb0e98da964e2148920a7d22a811d25886393905a2b9572fb1223a448c352a11b310a346c34235cae95a8f91ee5892a245470d60828e0a7d94920b3d74a049e8fae55c91d0ce8dc3c82cad66eb)
(br 119
(k 6 9 0x12743cf714f1cccd87846b356a0cdaf9cd931b21a4785cc84122b19390e8f8784e52725e828f7baac7c956182f9436461cb0d8c85c94d4f582f523647c361eeb)
(br 140
(k 7 11 0xa31568083a51e404c93965e730c1808c164a8df72719a2c44b88f66aaccb7a8b918239bd44b8ce58ce6cd7dc3c21c44b351e27f2f22666a3ca33e96349d6610d66c9df614ab37aaec4fe0a95866acc28d82818e87d8b982a0576334c119c3a69b0915ba08c12eea23369af5878e94153d27eb1907414fbafd144f57241577511825c9055dd4dcaeb)
(br 147
(k 8 12 0x758bb52be4166a58d91328ccd5dc04244ce3dd1eab21a09547aac59abebb16618ebf1b8087bc6c92a7abb2ac8d9014953d5d9575f7c8bb11eab1565d8811ee6698e375f7ab2420267559762ec86a7b018dc8c11eab11e97aee023ac598ce47aacbb7ac3c478202cd324b68f0c93fc6c10ab9749152c7016699d661d2436bf1b17a27295609ee74a3c6355d20349b98c9adcbce62367295f56cbb2f0bd47a5e56d6357e36cd5d860c3448a02132b3102c15d8f5648cd46fb)
(k 8 11 0xe53d57266bec4747dae67243d053ecc948ce71b10f43a3691891cc5f27a92f3d4cd7daec3ec7321a7cce5821f6e55c8748e99fc157a48c66bec48c1576eb0bd758bd5191333472bac7c9ee7aab59628d0533482a1e7da1c43e624161aeb1ea8088dbe662426264f472cc5d75f5da3474866c3484d0475a12334eb86c3d237b90f3dc1fd4a5caac4261ecb10f43aee024dc32e022cd7723172609965d92b46d670f0cb878ab7b8cd5d8afc3466ace36c97a897aec8092f729d2b913f8a89fd8e1acd0b3988bba8859b34bb8d866b25eef5172669762ecb93f87aaecb946badf735)))))
(br 97
(br 63
(k 8 12 0x2020bb317ac3c9b9058792121ef7414234fa86a549650d5158d5b2027b94382d7cb6c911b236f54684ab051b42454bd61e12b3d25e4399a515094ac0466bd592286c90fa86a872382aec11127eafc6e6286a361e1772382bac7ca0a7a9d24048999a7bcc482acce9338e94151e19b0f3e45dc1686ab1053a67e415d615341414c97b94120274a344bcf786b264e1312374564d7c3268b4311a235022248d2549d64c9cb220abb1f2a520450e7246d7687c450a13a66d044361e72a028d0f57b8f54a91166b24328f54351a852e66afb)
(k 8 13 0x192f71921ee817d9563ec72bac415f6bb468fb2ec8c9523ed1aeb4190d3a4bb0e542a6afb4b8f715246bac0e99ab95f6972fcfc50a0a1eb1b07365bdcbb648ad8c956ce71b0ce404c911a52a6a42b94b639452b24e6f727e8da4ebb7dcbc284c94bce97d941203192670523282b2cfb4b8f50f53e6bec917a4a9eb194148a92f254cd93bed760e9938e546bed050a57288d4a88525d031975a3c8693d47a3220a8f4681d73d4392a4459afb08f3388f294e65dc04469313ad52f72c90d4f4758fa50a6286bdc4c4818693d536322333d88bec4c55212f40d3632f54291b05d98cbc950a186a22cd09894a734e8954b8c15dc048d838a8280cf52a1ce5e50442cc59a46e42f514219d5625d9613f54cc50d75898d0df6f79a90519a43acc809ea7ba0447846d3447cd6024d45d996399d74d8c9354648d86a56130f))
(br 85
(br 119
(k 6 8 0x52c3c52886c65d64050d6989ea1d21878b94c4304c987c35ee5310d7593d1d6b1878324bd3f925404f536d05ee8f)
(br 63
(k 7 12 0x898c97a8b97bd047ac3d051ea27f013d4f9898eb34e0a24442a4eb97b88888d9aae475af5d20daf73ac8089d59c9c246e9285ee7d9eb356699c9090d24e878a513ac99fc059a3ec7da130f74884c3c64901669733f82d0c49df2809ea14ae51b4bd1ea9aa4ec97b9d21eac982891284a54d4b32f59a8f)
(k 8 14 0x434e92323bbad431ee334b911aeb82891295f2531ee7c882bdcf9508eb7488ca6aeb7d99c7c852be501698892268299a2e430bac80b34e28b172668e5759de7e5f1ea14a85749ee668304bb2e4f538a2c83a787da0ab90eecd11a3b916f52f88522466a0227464a5c672edea779383893d88a6277116418592850d26b6b3b94c4650a1ee3eed691cd4e223298a7a85698b91d298af51a67758a508b388bd469a76b09a5287d9c5774343c3c4ba1e7d9ee7a99a22610f417b9b485938334ce16280acc952f4d2850f5898eb8287598501669b6320dab52f44399abb468f749ceb09fb36027a8cd848bb75c6445880b367e7b9d7050eba8a6206780b35093d68e12acd2f6223d4eb1ee84b366b0f09522c6d7a87b9b43dcf993a552225cb32668b0daf766b24e28f)))
(br 67
(br 100
(k 8 13 0x2dc9c2cdea7ca8c3bcb6f71f21f50d779664bcb6d30fe77abe2127a9fe6e3bc31d7cb6295312ce1e1f2a5425a71b0cd424f58d9317b9332123bd9b1b1f215a5198bdebe212424cd809eb1b9b9136990142439aba54bd61e8b1334594649d5f7b9a6cb0f51fe36262f5295ee0e651a3c14a7ccece62ccf9519a72f939151cc399a72711b59b348d916f587bec7aa124941fd1331109478ff01212f5af9311fd016991b25f277d8cd19a84c04609358dbd61ebb)
(k 8 12 0x2027f093c04f54257611665c0542272eb1ea84aed071917244c75b9480ae51a41875c44835dc141f57222ab9468a6ae459b34295728d8d846af486906c17584c48b42452c6d1b01236f55dc3c46cf75c92746d76177273dd1e2e498aec5c9fc2955a296027291b395772717a29572f79788dacc235d6bd0f54595f3d636bb12f458a6a6b313d636b987bec3dc435222854af91df0107f80a2c7ca031b09ebe42be6554d230d7793d4361eeb60901102f73bc4f60282c6c72874b95053dc3e91b01b5a2c46e02728e59785365f3187bed724c50d3ec86a225293141c84c6e024c5f67f1317dc3d76d3))
(br 88
(k 7 11 0x173052468288ea2ccb4ada64c50d648a1cc61ef712e49e1e0be8b1ee32e4e8f1414f4e632e4f0f64bd4192cd45847bdd1b19b0f398c943c5255139c6dea13997a7ef79d8489cc970e5072cf582c939a3e4efb07bcecb68d8d333516ef)
(br 82
(k 7 13 0x2dc05194dc939eb0f0e52edf2d327e514f58d935574f58794917669d855d93bec27693cf5921f6f52027dd3434e7634cfb93cf5821924ba1f013d4fb5da541dec92033f458509255abe5a71300fe5b5a88b2ed935f0e62ecff232129743e022033f46df6cd07d9a68b25d7239422e5e236b93fc056ae9142495f2849d249ccd8087aabec92372343c98a56d310193bed8220323256d32227aa0272bed72f7)
(k 8 11 0x2267ab04bb3343fc245d887b04bb7a99b3509fa3660a54f77a85d8e69512af7848bb66b243d592193133356a12a82c244aa0af50fe7a880c9df6cd5d8fb4acbb1012f93f89a2c33646405a6ef5ca3434cbb21a7bb264e1f2d30869f5a6c189847a2a39ad47bb0482aee120ff1b12e7d87344cf764b05ea1a6e93dcfb11d4597c5aa0a9b8f749df641cf73eda72f26e237012ee461748d8290544cf7276e9698f51d3277d9fc8d9164b9237b8f769bbd7281)))))))
(br 119
(br 85
(br 117
(k 7 12 0x47c7c9eab325a60c3443e1b6b25290ad696a82c510d608955e972434f91f296a72a0ad6f74858a7715a3e4f5599722b47cb258a970f228488a82bd1065055ac54389520cde2f44365a3d682c52e4fe1430d4454726ea3a0d1d21ae53ba8c8ea1e21ef5a0886ce486b949ec3d821629e92d89bd49ea5af913d889f27abdd928f)
(k 8 12 0x2e496bd491992324a544d1e3d50d173012c4325227ca033d1722b5eb214b87c9e4c12028ec647a98a8ecb5472709cc353d475224f54a58c7f2028aa3a21ca68b5c84bd049888b25e82b10fe2792e23ca1a1e6211e9780cf45c966608c5304a1a9ea0a5ca665c85eb0f0a52e52e18b3b438b929513518529729724e3e6768765b4c2f4c9448c97c851d04d360850672f91f286b2486b04518976591f2710d64c75224c50f48d411124bb2c11f31368854489d996872452ec912e5191ec17a898c7487a46f529a87a825366291c0491a7a56d3196c457218b411724458b2d0f58790f6284ad6398c3c88cb5928f2761e52e4b546256f969b2d4af7))
(br 89
(k 7 11 0x3ac64a5c698d31d6c94a8cd3ad421931b1a664a1eeb52833592eb47841e3a445538795a3d592eb4b98c1724b5317a99b0b87a4e1424aae464a963621a284d37cce462949509ea86c7433a3647c3c4f61e25a9ca552112b3d7cb25d66f0f9434ad19b018d9392b5d63ad2e0cda0c6c14a54a422a67b417cbad921eb0b19a7ac6c3387947a36eb8793b12529292a629ece4494fa968a59eb25f286bada687)
(k 8 11 0x11b0c57c95386bac0fb015c8b98d90d2f4273477ca1ac575a1c488ad1f2c552907117015c8c52e5d6971d6173153e47ca1aeb1d65cc64263015cb4d0e10d758eb6486f1ea45a9431bae1eb124e878f9405ee435016689ca5a64be454cdf0d75ad51e3345187bb947bc054a19b0f29ef71466690d7bbad6a1ef1d33443d2d7bbd55a6f0d38084ee02d37283d50d9aa22284c552cb496a4e7a8f9445d6c956a1d2ecb)))
(br 123
(br 85
(br 71
(k 8 12 0xbd27a3e6627aa02c91ea7599a52a3412a97649823050e12a7ab25d61ea808fec93054a5042096212a87b24e2971d2a519256962389114abad9b3513d4aa4a29436b36027a8b5226658e2244714ab24bd96864a4436b3464bd425d9a3254b017dc9c2c59a3357a4149ebe449d22276889c4989b59b0d14a75a62f564aa4989825048ec1437a6b0f262c97587721487b04968eba0a1e20aeb64aa50e2a436b251d2122b4c94c6232d12a54c3d4ac5)
(k 8 13 0xd315a3e6723e592c51a6cb0e22e436b2da61f26728ccb62d3c468518f942b24759827c94b3962896a8339141758f933946c954c7c306fe3069e53ccf0f18234d925688fb0c34d0f868712a4d38fb252a324568a92559287629313ec6f1521dd8b0f5c8cd0e221e7143b148f99a62a54989f62a4888eec587a3e314deb9338759015ca54c55186998b4f0f225aad528cd18a874ecc34a88954c7c629870f65a5c1ca64a2586668e507726b24ad19287b154a2348795a72a9572324cd122bd080c8d11468bd2a522b92622f5d6505f260b1475872c8d7239582106eb33592a133860bd4569923b8c132506eb1016495a1dca962a942f4de22e22394a952ae5467f))
(k 8 13 0x3ec5cbac2a4be458a57d8c12f454b15d68715a2958a60891404671f6871463eed66f5ca5c4698a4c50d2e5a60a175c3c529ea75b242a5921eac91530f5287ab250f2a5d6b1050c75011bd0f6688332454a6b0f26a6f758729d22c3278098c50cb43acc70f52ad51e4b469ae44b55a4698b1f2d272886bad6a21aeb202b912aad46901096a5698d3e1286ab5a64150f0872127ca9516ad629bd2ecb0cd5a8c9192614e464a02cd52891a0c7aa630f0e241865434f54ab2552050bae1e11144cc450906eb7d8f923e5090562bad92a94387aa62a92c2b927f5b50c4c61e8fbac4451f4d5522e49aaa4ce2a4731cb3f26b0fa1bec3154a548298a52dd4d438f9310f24254b4387b2d2ec3))
(br 75
(br 135
(br 97
(k 7 10 0x43491cf49ea14629218ca6286c2426b0d27b114a90d12b1166bec4252b5052a828a12a59a4f4cd484416a298a42851664a97309a19092a335262cd414286b95597665c8490a6295cf6aef51565d8b333aae20596478fb2ec5c9667929eb1a864ad0b2eeae47a5457563a185cb2d0b2eeaf219a94d2baa6c842eca5a6b361301)
(br 101
(k 6 9 0x254cd102424e552ba45c82e516b52b4e21d2b93342555af50e95abad1a15af53ad8a6f17253d097490533477808939dc951219aaa5eaab)
(k 8 12 0xeb42c7a9d65cb14669722e4cd3ace22e58a6719a388eb62a3c1cc5f7a9f62b6cd03ccadea84b25d6631ea40455e6af585833ae4cd7d84e58a6710962d5dd6870717a84894a793360212252c04f54a89e9e509758eb5ac38a028f3795311684d0d0ebb0ee2569e938f51217acd45cac4be3ac3892a5c869294b93b88b2fbd6ae2b4435d643592951d643895274a966acca3ab63a490a82797a93112b090f238bd50e2554ac5262405660f2cd7d8f528288c158a314a910a84d0dd2b92987590e2030b2465a9c4a966acc598e94693554ae4175ea42454bd50e4d46f444548ee4f52a5d5cb14ce404951d2a50de06f9ea564e324bef526a2c4e98ca620913892b539ebac2a49a27ea9388a0bd5094a8b54349580b351eab)))
(k 8 14 0x7db34b921c5cc0c3150e318fe478c537831a049b98a6f8e896c455a4851523e37cb462c2592eb056a026f5c890837c55d2b98584b5225685894f37cb5cab97d8b315331ae431c7c3256614ae55c9bdd6d3101085cb63ead438eb20675ad469ab4decb0b15c91f5284ce5a2c4a58cc7dd64852d1f669a0a8509564a5b090892b482a5a952e4fe2951a4b5053ed8a296331f43aec42cb1bee7e2344aa9576266854241032db18c999c7dd6c3))
(k 5 8 0x40c5a9f63ed5a2a454c948ad249564bac08352c745992ac975b0c61875aa4c3418eb30df6bb)))))))
(br 119
(br 85
(br 83
(k 8 12 0x11945490a2ad33dc7c9417b9d651c4288d1ca86a162357091609928f69c4c7ea02868b944d1617321698529367b7b84c5ef114545767f0d75c8c4063a88821e22899fc8ea22f70c188bae823ae3255c4886d6096a8f69848c3475d0c52972759ee472724e182324c148c3626042dad830d758a3c9c1634310b4798a4eb93ae221397b9bca188f89d7c488b12fc3d91f134592123da675d1e3a49c4861aeb24e75d0c93a723054a44d722e4c1759ee470f)
(br 90
(k 7 11 0x9793b2d5e75c342e64225ca5172af939ef011722b489115a1ae4b1486063dc7590325d36b14861a4844bc0c1e5720e28f57c9c5c90349d4af780c742b89b44c52abceb3b8eb2c4404e52b573214bc2c8fa4e909ee1930d2b626f9)
(br 146
(k 8 13 0x122304a53d5170f34ceb1163051eaf14a40dea28dd65783fb4d033ac5f98a2f4c532d2aaf2bcdc28d0f528d309e116b154c3dea1f260ce44c92328af94a94a611ea89aa55e222950f24a93a24288a5552c921ac521e89b05d6226a5182f52269098a60bae067712d456166991144ca3a6f0b758aed1d111d70b8794314665cde06871f20a521d8a57be480c76b23acf98990d147010c311a389e9628f1fcaf1d629829c450d7ca1e772723a53d3f8981e61e3acf5a0c4e8e34c62c0c4c63b0125b0d24e3ad524dc8eda48ed052d30c46761224d89b6097e629ee46f7)
(br 76
(k 8 13 0x21efd0af2461f0d226f91294566e262f587c2c20331699014355e44d2748898bf515528f743c579a7277a889bd5151830d75c8c29af75286995eb128cf765881a4e9122aaf5f8bf3dd931d0af8790f47481c845f947159b87f2be4e4345f8db1d7b85190f484f25f244af2952f4f2260f5699ef131d634deb0321a436630f9490308b988af90c3c87cdc899211a731878eb819dc81a1e9718a405929b8f51230d87bde3b6b10f15a36c0dea3dd277c83c97f27808f549c93a47137e82fd5a808e540647278a84bc3c938a562bf493c045fc0c14b037a927808a562bde3b41)
(k 8 13 0x20297065a5e463f5154fe26d31f2eb0245eb3989bdc438fe4888ea46728a8b929ef514a489731d18aeb4bc3c1ee44df28ea3c7e9017ca3aa3a984a92e3d5227b91c9c899d632dea12e9b196a507abded6918ec0c948b94ae228991350d2b4de3a43427ab9758d389c4443490d0e1e314bf898b91d6c981c768e242eb2fc1d7478ecb4989317a94343c3c759ea28e3b37859133ac86886c84c162abc8e8773de2622286d1dd67b04bbd51d57888a5486ac5d743918eb1731d131476870f1038ecad131ee2a4eb3d43dcc29c877a1c761e4c4f518a3163afd89875bd42e5d7110529de865cc76074702a55ec57b8ee4b8879ef13111a3bacf62bc87bae8723a082e61e4760612ac52468aae55e57246348955284ab155e43d2315b0b5ca5c444f989898c3e16872568191d444f989bde9e8b)))))
(br 133
(k 8 14 0x19caea9e4ca1c3366e334eb8392d2068d8cd8acdd0f43a848389799b374987599b372b90f478eb335293790f4cb24334ae47883ae4eb29a83b34deb50751d721334ae2c4a7ca4669d675264de4b4a1c3d0e972466492e25e1e1630f15a58b264a324669630f4c91b40c5192ea51464bae4819464992d4bb356acb22a9189324294a1e1e2462561e484c1ae91b6695c9b894a428ad3e1e874583ea1c1d66723d0e1cd15334f30f92939475153345092e6599b231ea80c3d322c52119b012ae4b84ca85192ae4bc843a97b016695d6aaf0339d49925aa32bc2e4f54595f0fa3850947150858d89322c9987a06f52e440d1b3791b2bb3424caeaf9b88b15eb50b6991ec818af5a866cfcaf4c95d2e4b5151f256885336031b0b3aa915237019bc0c8a901668b9989317ac3d0ebf)
(br 145
(br 79
(br 117
(k 5 8 0xb3d05962e54ef545445a4a53834e4af729d7b110ee32d2e15f8db354f0d)
(k 8 13 0xa6b34bf20ecb1163d9012031517d3b65a5c26cce455962cf3b244cd2f60eaf0e61fc971ccf62c4bf4595f080d3d2e20d5f330f53c8f52e57e58a2d970f07aab4b92ccfe3d41860253dfab91facd192508b5335669b3388a99aa109cb3602b557858a1490962a90e6404ce2f55ecd838952c4bf15f45880b243e90ab52be9d932a139b354f1b1153f54a46c809fa8da6c4b87d3f68acb57848c6c9717e90c0446562284c55fbf63a09762c844855a599e429c975990d65a5465a363f4ce28e539ce1e1eccb4bafdead31ea668cd5e845ae4f51fa80b34d32f85f98b1d334f518a405115f901445728b4ac29b6f57d7f1b3991b1ac50846d35ea4468a234a1628569430166a2d5e14f1146d0720e5096a5f9ac6997e7b9d853ae4bd202b534d36f7))
(br 55
(k 8 12 0x5747bce515107569624044dc1d72971d669883a03333aca7c3c4343cc066620290d3e1ead10166a1e75ad52ecb033ccc142fd5c9ea66cfd1b0669ee268dbdd16bf24e4fc83c3d1625c83b4d363f50141c20295a096a4cc9e36b30c19387ab061e7b816e270f22639bdc258f52e4e6d395860ccc80bdc8096a2c572d34d95533480aab2719a9b0f743ce64e4cd4da4f5b22a668953dcbf1eeb91725092252602cd39d7c435019391d4062a1ec9b1fa86a02909cd9b4f8d82857226582f53e45a91b5e90f60c35d6a7)
(k 8 12 0x152774cb4c4050d56982244a521a88ab58a3f50707d9ea9a9dc057212a26e423d5014359aad1ca458f512a48bf50199ae596971a693916b31662443d4cd7ba2d5a1fa89a523b9ee8b508912e42859a5ca2c4ce1a7e887a2286ca55a7d4b889a4e58a447b843e8e673dd0a9393349d2ef521a50b3532bf0eb46887a1aeb10f4054a21f0d7aa5c1cdea758f752a85821eb2921e50c4c3f4ad4bac5722023f50d58a5c8788b166022367bc057a8d0b212d1643d1b59846cce2cbf50f0b3015ca859a21e8b24e116694287e95a694b84aab4e6f521e19c597e9272773f46e02b911622e7e19e3626250bf450c05eecd5f88b24e8996223b017ba9499a369b09786a4e1461e2fcb18d893a770144deef509acc61e12e45cfc45c6e1a46c9b1374d27e8d895165ef3b80b3592a7)))
(br 151
(br 79
(k 7 11 0x2f407366c6ca0bad6640c4660eeb65a84207015c8f709b81a36b366819e2b0775ad42a439acc668dea78d9ee1114dace0620eb375b241f2a71ea85454989370ce17d162cce757808a0c54b32af317eb3636334b3045b366f1581afc869fa7b8f73f51510318af788ced4a3150d40c18b1152bde3a0bf539ef0d167037a85e8bd7bc45d6d3)
(br 67
(k 8 13 0x8b3957249d8240c968f9454999b8f919b01a0c6c8abad664550d075ab62b371075cc6596a11d6458eb21a81a2d62101a0c6c938a0c059a7ac0c81a22eb5982d916f70cd8094d15b557c86f15266d7e1b1b53b243d4851731522a33b363622286cec1f37315a80da563a0c6c8ab2e4e12143542c10f545acc4054219acb56c5606bf103598b94d91165913445d646c5ebac3e9724457a9b0b93d606b309b3ad7a3d582455721463f9f45ca2d66759c875983133e49ca36fd0da628c5928c1262aaae54f111525884ee4ec153c35220a189afc8193146459a631b7eae5ca40ca90574fa9b8889b86ac48387bcee223048b26e1a09b60c3636a70eb838f58192786acd92d3)
(k 8 11 0x504cd2364de064441cb253fc1dd6c924e8d89b9fe0675ad426e7f5091b3dceb6491b49ceb0cd80a1af75ab2c588a15c97a1173f49c0b6cd80c6cf75a92719a3789144cf92dc6c2dbdd92a72067b8eb838eb5e90313188bdca0c1d7220f151ef0d5a8bd1314d9d6b54790d14ab523288a2a83ae54ed303f59a8a8a789a2e7e699370e69fa9e3616a28d1277818405127c8f91cd4f3b2d25396a2cd690b380dcc9ad8e831b202868da448998ab2e4ebf)))
(br 79
(k 8 14 0xd33ac579a6fd0d37ec7d031d70f41c3d9d6f711d9ba3e2bcd33ae5634d0f40c69bae4a3ac69cad4f1121a2bcd3809313ac69cadee3de0e34c7b99a5f9cc5fa32574854e6b68b13911669a15625f99acb14e6593908b5897a5acc6b6eb87865b24a0841ca53ad16b165c3c52b4e06435077c8b93aca3192f72fc32c58972eb879a65f9d48182e6628b87892b25d6871a6959361e4d375af6234719a46e1a05a99d9b1b80846562d38191b40cb10c98db360e14ea121a80ad4c911b80a06bf21a1ee02d37b87bc1c9b96a4dcf764937485a65fc6df234c41d9269bacf714a75c0c4b858bac8192eb3649035f91f40cf72427ba0725699f45f91b69a9e233b)
(br 73
(br 157
(k 8 12 0xad7585b19c7f59b24d327e7c966202b3236f9578f740d62bf0b16484dcfec925d6641d255792721a7cc6c7ca1a3e622f70b38dc0d7e25c2f51ef7236f90f7529362bd622bc9b2c64b11699f43dc4bacd9221b2722686bdc809f31b12f035f87ba37010bf8ec0da6990bf818b1838d34661a20f0320f2720f1b196b59318da0ef78090d41d137cad4809f249c88bdc3d9f31b5f84bc9c4455f2dbdc14a839cebf1b64883abc5f92f273ac2d97f1b8c9192431108f88a1b270bf98912529d67cc6da6a7)
(k 8 13 0x34e06f5127a08a1314659a622c735fcc61efd0f740d925f88b32c5395eeb87c3416a5fc3eb61ef0195a06162d32cc879a6af08b32e1e93afc93a0e22ceb87a9e521a6b9047bdd96b52cc879a64056aaf2268792b32e4e4c5eebf3a880ad453b24579970f24e2c61e4860e81b4c878cb93afd3221e7bafcada06d317e579ee819a72b1035a9a69b262879a686bad7b1d21e648b35f9a62ccd3325d615e65c3cc9092bad0ed30a398966bf3e85cb4c649a6870b987abc4761e89afd1649c93afcc934c20eb921cbdad9d70f53c442fc87256bd88a0e1164852751afe26f9))
(k 7 11 0x12559c0d07092ace06f5053b9632fd057cce3249d7e4d52529da649d0314ef714ed364c3483a369685ea731315980c6da646d7e09d93afc295666115a5f90714a93c6d667d1ee9394d2bf0d8da9d92f915e2cd921827cabc91275035f823d524e8b33154b276984babc59b2481afc49d4a262b14d8f740c2bd3b2792b4cfa15f7bb24578738dafc7ba4e8db4d4f11)))))))
(br 123
(br 97
(br 79
(br 141
(k 7 11 0x6f838fb75a47054048ea228285ea9b4316fa19367991c844c60244505a19054d9115490111a5fcc5fae529a1425abecc998a3a262fb889434bc524de499935f82c3444895284bf142a77a8878a7afcc61a2541bd4e5fcc4a17e931324fb2fc3edd6bd88cd4434de5a83ecc501434c56492d2bf0d3f54231498bf57ef9)
(k 8 16 0x4760e51507998c5152b90a91fa0c31622828c583d164641c224b9968c99ba1e5fc44878c59ba0f1d0b93150d87cbed624b054742f57f1120a8ec1c3160a44498c866f2f20e88841ba4c5848468f3114057a314910793e98abd82c8eb68b23a43480a1af920f1d5a8979bd118294d1015a9d44056a992025aaf42f491286724f4f54299a54c16469b0c59b96b415118f8972251d26311125444cef9998404b93584d989d25099c5162284a3e42511929217a9113f6635791aac41e3e43486bd487a1b311ca43e6a869ce5e4345597b358893539480af49a905729ce46fb2464165e27b1127a98c8488c351a21af9445053ec4a97253c3c64853c851a4251114f0505c9e622bd38c8e862ac86af491a1a889253d50d87a5491a9e6a12f7ac3d0d2464d525435125cc44a1a4a2e4a1978f54f52591c1552eb))
(br 69
(br 95
(k 7 11 0x10d19305157111325e9562f50d629fb1d125436d62846121486a5ea6a1c3c9aa7e475110fd50cd6631313544a631b07ea84c2142738dbe426274a02975a91b50c48b155e43d0120305202f950843c98a13019a9fa629842866a7e98a853355723)
(k 8 12 0x2a4c91566f111435932f1564354211a9520e75a85530f13f90a221565ccfd0d8e929445014760e2133f9193515220ab92ad8a2e687211439ea0298b949a84a4e2695a9570d87a5c978e5918a58782e5caa5308bd29418b2344972ab9c9011570d668a0a471341482a46e518a88a1ac912186a624950d3d444cc4b23150d3d438913319ac3d527f1323954a12938a5d6a4141c61b0f5484192272cb4426869c9ca2128d80c8c869064890d50e024bd2372c1416509a18fa0a9a8c1e1b0f4a8ab1565ec8c54a3a48c144457a2461a2129525ca990c3d8a1074190748e032111b4a51d51dd70d20e8989cbf52280be542af))
(br 59
(k 8 12 0x2bc974148314d2ae4682c0453956c9113909237a9237e841c8462b26221d6b191f64cfe0aa92722e511062bad5f05488bf2d4ab8e8829f65acbc559fc93a46bf156af80af429d293d8489525ac9d9611d3dc9d5651d2f20c88a5e9107b32d525a956c996841e8e64cfd1102da9e720b6a7648a72d6032f7d864a0f1f156474c983cfc9f9ea8ecbe0b0d11b5f91b47d25828a5284b50eb50abc489965a91b50afe8e21aab0fd89a1aa10c528647059c91348d1b23655c9e0217f5b32c8fbac91a262a67b58ceb8f82d4f72786aad92f92363ae3e12d44d96afa391f04296cf623b313e5971316a5fa0b1baf875a5c8da6cab0eb4aabe4621ab532475c1453bee5ee5)
(br 49
(k 8 13 0x18b0520b011d650e124bd357ac3c5590153b2425f0f5791b32c97c3cfb5390540450dd694a5e2866b0f1352bf2753b252b0d0fb868fb8889fd660a12146942f50fb3aea629c8797c3492886a24a1acc1475a6311878438fb5392f0d18a86c4425e3e25ca79fc1592a92224fc57bae0a0a7a9c4488c9475b143ad5e558469135953c361e0bf44aac9b1562260aa78e88295649df6a72bcbf80af4505114355626f13435428291b12789a367f0a193abc93afe0223e8715647dd69711bafa9c4e942bf64be4889f612b3f8791b47e0a4cc3a66a54cdc8791d86cfed6236fd065a9cab64c34899318dbe49ba3e32d1b989d23261b1d23a29e3646cde21aa964c16be15e5fccc2fe224b61b2725a1bd924c57f132024f54386c3c21c7cabd971fa98a9196af20a4351b7da9e5ee5)
(br 39
(br 114
(k 6 9 0x4150d50c2dc4c989f275ccc44dd23ad134ac8c415364c4e94355629dd623f052d68282da9e5f0d7dcfc1d7050fd7c91f82d252a17e55c45d2475055c83ed82a712eb512e75aa61b53)
(k 8 13 0x1f664a9cb50ea97a842bcbf3a95648d059c8a12acb94242ace246bd455b161e156c56489720a4a505878c14fd92a71d682abc3269a244489ec979f92775aae1a9508dabd425a91b5f847d0d3152aab12a62c1486a0aa19c84a895539427112746e1a7f04392e955594ac564be44a61a888fb438ab57889a372d157230f521e1afb25e1eb239fc1672106952e4ab0f63eceb4189514a839aa5c7d95620a94a2295285d687086ca5f665886d7c8775a9e1e31410e89cf5422268762be45089fa867a21c41cfd8b0522682bd42acfb438952accb4b8afb2c98a7efb53c3592a910d445f62ac95578af0f6ab5f8629724aaae720b948aaca716a9b8e81c58a5c8713ad2aab0eb4167a928a1bacc186a9e1ebd))
(k 8 13 0x8714e979f699064a9cfe3ac8357884a0ac943d014b88791a4bcfea72ac82abe1a951053d99649d560cb64a5e3e49d1f3f90d2843151f65a0d5e3f4c51969707b55c9d7ef908911aa79a9fa2bc29e5e7f9c8bf2bc5ca0298a1aab9385fc8c86c9c1fa959ea024a61b0f1f6415971f4bb940c93da5e3e19c758f6978790f0e2ab11f65a0d5e1f62e6523155711121978e53263f0511f4bdca47d930d1f63d8b93150d75c3cfea90f61227b1ca5e99d563f47e92261334a95382ae72f9053c3cc94c90f948649733982a5482889558ab9387da9c2caacc2e51d64d96b48d56bd21a106eb1fa86aae1e43c2aceb879932147c75c8e0aa93f8828b586b9443d233ed328109b3ee5243c64c35561ca29dacc948e0a951361c5567d8fb2ae1e43d2148d1f82aa52f3f))))))
(br 85
(br 145
(k 8 12 0x28497116bf1fa69a7c938d68f9270ee45bf5422548d12a7c952830f9899fa84a228b62abc1d30944e7e3d531284d32a61e3ac424fb9ba7e9b4f8cd44c88c9d7e424f5152b926acd19a1f28b7e9a7130f98f8fe2f454ae4cd4fa6c47d3eeb0fe5fc9efe67053cfcfe5f82f4fe334915fc064e284c519aa70cd45afe2625489a4a389fc87a9c539224459a9f7587cc7c729bc2a4bd3967e7f2022031d5e892ce4852a58a425014459a9f4d9ec485ea3ae622e4c50c590bd462c960a5151f1cb31496223ac928bf2bd16c534c1725fcc4c545bf6262bc57a548f9353f66274830abd8a3a59a9f15a62be61357)
(br 157
(br 79
(k 7 10 0x7162c24a0c7c86a1335038ab4c543612c923e7c9d64868e17266cfceb2e84269b1f48593050b99f9d61ec8fa389b4dd2d9a8cd0e29164c74628cd86a02336622563e1d6669864a4c48199b258493d4950d4c54e2e5311925cbadf711)
(k 8 14 0x19687244a518aaf2fc529725797e17e57cd486c9cb2e521a3e57e192f98fa5489865c355e0fec98faa4294e514ebd226a93f8b93357f3f0c975864cfceb868b92d488a0a7dce488866cfe1ac9548609d70d28f05095494fb29dd7110f64fd4d47c757a424b512514f0d5ece44f6264c61249c84a1e1ac97c93341474a6292c44609d62fcc99fc35ca4f0af86a0212f0d64905111434fe19b0d4451ec9548a726a29e231d17e5791f015e857c4c57c351f17e57c045f9274354ec97c8a70cb9b8b9539fc65abc5cafdca6311f4b90d474f90a94899b0547816cdacd5f9094b54141423caef957cac26e1a425114748ed3d4d19262be40e30d9490d4063a136bd2e4c592cfcfe47460c950914ab51f284a22202b52f63b4123a34cc592c1488bed1e19c48a3c891225cb0484be57f03))
(br 163
(k 8 12 0x8f284eb7a8eb74c4c4c5fb0f12a81c244393f3ae5a1bc49d9226d828f2fdf62bc4c552cd3ae1f0d0eb628770971d67762c3e1a26c50972fd728244f644afc1c466c961e89a028f5e84db147a8b58090106f60bd6828f818d32e44b2bc69bac9b4fc74435368490d668f5334871039fa6cf63d52b2132509f4dc75123ec2bc9b90b14629370d4b8a4a1a27e4b331422a61a4852562c3dd70515b3acee4f90d304eb09f72cc4334af294eb3b9313ad3f2530898a7d038490d44c475254798a506275b2662fe273126286bad1626275cd4669d70d40df711)
(br 169
(br 136
(k 7 12 0x2fc669d68f10d4a88362abc2a51e2f5122a4bd628cd3152a8726223dd69f0870a53e67a86abc47bae6614a7cd3d4189a2c21466cd44fb4e6689847c042b5cb314364ea704395e4fb149aba66e8f864be6630925a9894f14a98a1ceb99a3efb)
(k 8 13 0x8fbd42e4c93adeb130b97e9d30f0649b4b923ef5818fb0d364c7d2b091d648866cfceb968eb7d9093ac75b361e036a569b2707b9f95798b3493884a552e29b279886d60a1d930d0bf324af24eeb8693118b3d262fd27e2b501aecd49aabec918a9e85290ec924e43c05399a9fb4189860c343fab495b140e331568ad2758a24e9186b2612f90eb3d4c9998cd958f543486ca42e5123152f2b8787cb14af2e4f513762a1aeb908cd14144ae47a972668a8bd4cd64d34f98fc149a8b9698af6284ad8b052562467ed310a4ba730f082cfd0f7593549d9a579de1a293274e462c14939013d4b93fd044067e8fb4e060af509d33549c5cbf5ca1d262bac80b043a50d75cd4609d69310115a913d847a4512435823a4c5759bd7a2e418ab94492c62abc99bad3f1d))
(k 8 13 0xe544d0903269b1f7a9250f564c7e130327e25d3f3acc19c9274c4972129399b3f5691349dca1d6bd142c127e3bb34cb8791349c898cb93a441dd0393845d3e668764c34262c99386f32428cde64c9e1a14d64c2449613038f935404e50a5266879ab2626f91019990f3f40df3349cf7015e87b1d65799b35314cb0a77589f1dd3632d22d307b66922c98693143422d421fcc24fd0b137287f197271969b0912949b3d996d32668fa26435494064ec981c744c61e0fb52b1592202c11d222d5aeb5e875ccc254fb75c7d3e49c758af319164c43894e66bad3f33868a7c4c4c50d53c9c4c53e18c7b538bf45ccdca0c54fccc5f9472710d4f5931f7c83064b374cc30c9e0711)))))
(br 79
(br 95
(k 8 14 0x629ec8b3ec7e9f6b923682bd48888b7eb342e4f5308416568dbf59a4b0c53f63a3ed2b4b8fb4ae627c9cc7a99a8883f59a4b8ed4c3f5727a88b6687e88b3ed2eb93d488a6a4adfacd2f8fd037c851a7eae482a029a92b7eb347da42f51f67c88d34d35a687ecae0b0939c8c86a061eda621a8d11d51b14868963e50d3db4c4b86b81a44a198a2872336925434952b4c57c8d3314f611a69ab47da1a95146c54b9ce124350526b232122661a7da5c8ea7f037a848e1288a5c39909243114ba357242511212524f54060a88a359b3b)
(br 105
(k 8 14 0x21331434988a70e6fb9d90f2630d48c2027d1c69a4c9019dc75ea4452312e1b4615292b4c4e73b84898a3e20df7112570975ab407dcd676a588a3a4750f25e9dc35ea48c8191f3992f3b8487d92d92c444d62286cc422cfb8788b3ee1a47d234860af554b144ecf9819095284be1b314244be1a4ee071d4d9094148e830962408e25f9dc35d6b521a80888a1a819ed8a12582a1a40e033f24a62a03234d8121ae9f64b050711e67a2ba7d92c4412a5f9dc35d6bd)
(k 8 14 0xf543486c1448dfaa111d11b2f8791b495117d89da84889fa4ad9a8d9186f246335d6a11f4334a9958a990a360ab909b3ae0a2428893d91bac80a22cd46af442838c35d618482aa5724351d2029286f5661b050a18289b80c8d9ab52764744ed5b0926af5308869fe724d43ee767f3990d22286cd59a21f0d21af554b24839f241cf911166888a2d8a9796866c050d1371d3e56a14b1b0c58484bb163a8b12a4952144572eb878566872b086b3536436363950d9dc1c26e760813ea4a84ced8af90869bd2a57ca9242888f3435cbae0a5044251a5a95d3cd0c8495da1caca1936e520aa93f48490940450bf656cd0929f5367e8ad1fab93c8ad222b90e666c051a5aaf44760a8888d25e124449dc254a212f9048a5e132b7eb1646af)))
(br 145
(k 8 12 0x2e4b53e44750137af49f8b12e4de9711d4056a50cfb6483e602c1066c056abd0fb9fb24fe1923ad82950b166aa4668e975af61e21249c9b80b0440582f9087ba5d6669053f4e647466c0536bd37a9c425134585c9ea66a2e363a49717a4b8f54aac47297a4a8f512939c24cd26262c4d16ad11644cfa3e4e54899aa124e7e9213e47c92b4a9ce127a88e88d25602bd66a9cf6bf0c545a56808eb4ae0a17a7c9ca9b084c84f962a2e0e48480be636af)
(br 151
(k 8 13 0xe55cc14262b945c3c54d721cd075ebec3b8a545b248392180a1a3948b3e44858aeb828242c575a2e1eaf202869031f3011d65cb960a116ad2c592cb086a8c86a1e3e50d64a9ea613188a1b3943cc94589b81b4c6097a5c9111f70d2069b3f82a64ab5136bd4792b48483c3441ceb90854c150f72ae4648c934c839f243dd68b3fab4256eb87a1a1ca86c1cf93fad59647480a1ab50cd8089dd4c8b8891b22c4596e1ac913f4491d839f3050f52c731958a5305318d8549cd970f0f94359643676173051eb0d95b4c4fd075490f19a93c057a304a529283ae5ca3d44fcda44b34938c97ab061afb5392b1d2eb1727c9d7050e92e5ca7ca023e4c186ad55e93)
(br 73
(k 8 15 0x6f43c8f12b4b90525482b94f92262c4b586d7cde2d48b26aa987895ad51ecb1722e43ac975ca2e1e1f32b21a7ca349b5a841d728b172eb242869f31b1433ad732b82abc86875262fd7297a15ee52f6220e6428bd15a5ab964e669a67b1624367e989b422e1a1c4b972a5c2bcb94a8712e5cac19494d2573f82880a4b1b10d8dabc7e91b93c4c8989941657097cafc2132d29e84b24b9083b96beb53f91e0be970b52e6067f11d81a3da62be2f8fb1fcfc34d2a548c943a3d4e17a729017cad48399a41d73055794d4fc4050d21b2b609254150d9fa5440466c367ebd20a8da264fe4ee52228e91da692949451c767e3950d444a09a71d60c0c25b3557848c950d29a92a5aad84be57f3b)
(k 6 9 0xcd2a652a715b1f13923ee582abc2e4ad658e50ad7cb254e3e4395972d1cb055793c0fb5ec047db943fb254e4b41971f72c155e6311f03)))))))
(br 131
(br 79
(br 145
(k 8 13 0x19b2118a2ab2154be425dca7c90986bf430d0a17ab1294b920a7eb0d52414bd21afd668b90fd41596c34b8a912ec519b010bd458cd4d8a933596fd57ccc90886c64fd618f92ccc36483ed36b320a7485093e1a7ca42c3428a52e4143558290d74b0c20af950abd523a48c84255f554696574c845a9fb0d66c6c43480c863630d161faaf48484c35970f1097486696abd415334260246cc309512a9b58c248da1e84ba44a89546bf61a0e95acc4809d2a509546abc4b8e95aae45c90d3f52a2d5d309728628bd38cf44b91a25b0964a543254561c15f209b5aba4474b95a862d5c66d469e234e91d2992f586534bd998d45c98699c1642bb)
(br 151
(k 8 12 0x4846f2ec119669866f4588ca344dad5773f1862d5191970557ccc2ed6a4552533426ebf1d64c0c4460a3953f8c992207151ca9fc656a475212bf1524a8aa43051ca2e4cd908cd9fc64deeb09b30d762ee66222b98192508d32607110a910564aee7f1975bec2a5035c90161996434a89d32140d7621b317d882a333f22a11b3d496230317250d195988540d96e512a5c931153253a6a20fa5cd054d8cc85d70f)
(br 130
(k 8 13 0x4cc549214b88cb95215dae4136858d8fd5dc7411b214fe36999facd0cd16a7daee5a4353f27ea99294324aa990bac24a9093f197338aa2c975c90f4cd9a2e4cd19a9b32d5e494a89522c446ae437b34c98cccdd75305aa7e1f4792d5cab9202cd8d92e0f94fe4a46992334b95ad7c39572975d9152369fd048e87ccde3699030c6507334943f8934da32b557886cb4afc6d1d4942ece5475021cb33888e54fd931975cec8da4a9091b43e6e20c6f4850d2b2f99990f1f286c6c1165dd6e5b3f12d4de3622ceb9f9bc868eb9fa4c969378d8bb3ae7ec9af847df6485173f09780ccd0f011acd37c867e0a7326326f99baea6c3)
(k 8 13 0x27719136b111966a364de42242c916a5e841ced9b1981c042c4798799213b59b24fe2d4afb253630d3b1092d4a79dac42c67e9db3632eb172509038c881c650f66bf44858a3344db0d421c47928490b161e43c6197a669773f8cba46190975833466a5e6672bac33667038c8eb25a8e99a84854d1c5c9539ed0dd721196e524a4f52566a3a495d7038789987da3abe9d986eb648b943ceb1d63ae670d40df711061a5e5a4cd030a79da1261c6d9246d0318a98aec19e36c37d82ecc384bec849f71f17664c94618973ed772d4a8bb30c5d8c37dc94186bb648bb30df71f9e8bb2bc62c244d89ea8552176c962b0e42f9))))
(br 87
(br 97
(k 8 13 0x216fd3a5051192849537a1e102a1748a97587588b25ceb508a174c74416368591b49e4701a4acc628458cd4a9bc8348e324441bd8b057584ce32837488aad48ac1499a4f2380af44152a2a487a1715508a143cac926474df05629058c90b0954baec1bd431d749194748c8bba1c1459916335272ed7b2324f0b80c8450a1697a324be1e133512044ab04a125e9191885a3a5dc6499a168d977057480ea489c6529712f0b1768ec641534794c3c25d0fa1a669fc15d70d12a32c62aee4627b29484434fd94c8c245457e843d661693cb5422032149d6a1faa12360de95286169140462aee0af9)
(br 73
(k 7 11 0x20a4b5214152e202972a61e8b1531b2423152e4a50554bac4148aad48a9530f458b1c14b511dadb4d3641454c3c72892c557ad31cab575cbc729062348382859c55275a8eb4bcec6992748458a433f2363962a90c169e2430534e4a3950d21a56be490ba493c056b0b)
(k 8 11 0x46ccb0b18490f66c3441596e517a334b322c93af64226ccb72c044d98a65a3619659a54913950169a4ef90f9948e58aa464bd3f2cda62cc5c90d66a2c394c58a90166cfe0a12ad325a9099b059287492780acd0d29a4b53f82b9480a4e90a26829a6f95a8e52546599a7719a8b1a6b34cc2c212f996841af50d12ee58c841af42edd70d12e548c55dbe48c888cce3ee5828659d632ceb8ca0a6f22a22ccb9088a9532175cdc43576394549772175c3c18abd2a6b311565b95d618cb35db4e5e26f154841cab3699154860b4f09120d018295326ea39dc72a02b369c961687)))
(br 83
(br 97
(k 7 10 0x4a464c1443df64fe364150f75acc4fcde3ee1e111a9c3dd63ec82cfd76bd105878972edd24142848d1bea70f75c8425ec97da36236a13ee1e43d23136e913f48a1efb4b90f48c4bba4979059fbed764fd1101bd433f8ec645099a1424851b4794c3c9991d244bb2a67f0575c34829273992124690c152e27efb41457d059fb2576f9)
(k 8 12 0x3257675a3c82893be59249df67f1d63ac2a64ae50eb94a3b0d1294157284854b4dd7218791b22c7da5c98a3ad309ea1a90a4b0554bae7e054a32b1153057592f3f9da4c1cafb938cb0a18ea268b87874ae49b32c9fa8a3e50d93beda613c1cdf7271f6bb24286c3c1213f5cab94599649df63f493be45cc850d5db4d0f2f045c8486a43091053a6be1d309869f242480ae6431b2a659c9cfe21229b0974c8466c361e236bd19a659362f5d32123a12eb13a6122464e43d1b66c348da4e2270169be4df23))
(br 75
(k 8 14 0xb912d5cbec0e25cc3d8aeb1167d9d6d321ecb1d62e4eb598f93947ca06bb1f684acc7c9ca46505394f95d87dc9c72bad671f43cec999161d2ad2c472ae5a6434e50c52554af95d87c8e587b2c32d5a5889b59921196e55cb4cdf231ca5a8e50decd0de9b16a7dc9c8f96aeb5988e8f95292110ee55cd3c4364e2b496b9572fb69c2c748c98290b0cd414e94663a1431564bac828e98e9364148eba61643df73f598c902e49562a3353599530f1165350587c048ea0222d7651d0b4767e2ee3ee9908cd41441ba49f894a0b3f4184a65a82c7d2264a1ea91d65b4e91d74921e953a992b3102bb8684aa0b1f21721054a0d014593d485054d8a965ccc4b592809f72709552aedf2c3)
(k 7 13 0x1525ea062f464aa50349cbc81840d9afb1ca4fd5310ee5928fb0de649a7254a8c939692eb978819d6b51d6c90e624aad8189fb25d6fb9d8649f7270deeb1252554a4bd3f75b4e16b3086c3c59b4c2a226cf24692e06fb0a9418b3828f964ced0ebb105324fb9fa1e415251929516a7d9934975887a2cbb5e8b316a87a2c20a958791d4156aeb132bb869050fb42d93272edf2c3)))))
(br 95
(br 147
(br 124
(br 97
(k 7 10 0x1928095eab1561cd2a89cac9298a25d4213b2529a92a54c5848c92461a1424ccf4bd43602fb125404c512ba69faa1338a494792cb51f0b1423f439a747f538afa549915f404fe9d598a13152543486c055f1b)
(k 8 12 0x1f6132b38d88d244995d835abc7a9322655eb30913aa52404914ca8e166f086a54998484aa9c4a92ead284568b35da65ea25ca1488b528c971325194228c9756bd47d897568849f7492654691859ec42451bec5783ba45326f8583d6833b131a0c6c4965b0b059101519dd0348bee5e42484cb4405258dd04858a31661a435ea26612fba3a4c29cfe5192580895648992468d2557624cc948c1ed92424a788d7c81a1a8590323e86d4d0b9293d435fa6f488849234cd7c509014ad324a85099d226f57aac206bb1671b978446822ec632ce4b1f40c324c60e231622ad59892ab607099d837ab4c912abb1415dc4c47a4a57e130355891404598a62ce36496033712256859ab6132d85864aed4721a2b612808d359a073b20286cbc4b8b369c2df687))
(br 129
(k 8 12 0x25c46e7e0b6cd5989760d7c599822ce22872825069a16b01b4888a1a80da480ad47ea03418d872a1efd4950119a48a030d7d88d90d5db045d90d405f6b343cbc2461a424cd598911fab960860a9b5f0659b6ee24cc9afa64504897e836a464a6f8e9090c2c188aac8ea220da599bc86a0287202475357ad753209366c056a12655946c11015550eb3928b315992856ba66aa6cdc448874b8809bc8759d56130b)
(br 125
(k 8 14 0xfd0a364976488a3928a3286021927b30c9f98231cbd4e28c48d56bb0aa3c982c9246858a397a4485c9430e86326462ed1b1eac197a9c28e1697c04ee0a10de9169a134d1ea6192297848a8c1bd22d385cfc85b041ecfe122569ed2e5dc8d2b0d126559864542fc352243d1926a9fc0434d130d9784066aab1019a96cd312280a8e161ce46bd07334c9721a1b6128aced260feb95584291a4a91b48a9d8643444982b91128710d21e869b54ec39785daaca68b561a5e46e5084d867621a38a647ea1a8da84849fa8da558612a7b132618e54049d2549937c6e4623c7b0952646f7a90ed319a4a475264dea3858569926f0b6930de16d26cd17669a1c1fcb62849d39b0e5eb3)
(br 122
(k 7 10 0xf655c8c4ca168999627f1b236c953846d832f42c1ecab53c8d2a157232630b025c9558aecab91c24ef0d23609584a1e7643d569784e86f2ad2b090bb3d86f8da664626a4aa925253124669c06ba9912a80a93092d22b4c9a4c9616b3)
(br 126
(k 8 12 0x2ac84a230b0af245018594e0af80a6480a845392325d5e9161865c8e124bd1109761c2c2bcab85c8d2b0d1561234c63741378a4a16c54353112357c05324ad1b2ad2f0f655c8d4e0712e5013f84ec04ceab27e959018d93aa7222246c54352280abd86bd10e48e82142a0a02af4c87b2ac37a64a4a562648780c2e1226426a49c7692a1111959c495a5484a363c8af509350e72b4e90d48d330161acc3992e578888df3329d095591b2ee5e1667b212ab91848c042cd238c9232ce029d14e4bae586e5)
(k 8 12 0xb32ac13b5f59b0c29d261ca5798472a1aa7558e513a57af4b361c441535dc3d1b8693b2e4af24aa091b32cbb53a1c275968db0dca27f1b5e82650e1cd0d61c6d672f0ab19a61956c98687b30cab728c31ec3395eab5e84c9570909526636c359c8c4266a9284ccfc61a544c8af5a9de1a15e990913393a57b0c6192357ad57a19ab504ca1c6f57c9443c243f92e5793a8d9515243b91e3f89aa74cf555eb0d670b))))))
(br 135
(br 97
(k 8 12 0x495667299c86839a7e628a851d2a7359a1c8ca522f6228493f06d978cd2168f314566aa705cb965210962ace22972464ad2e43612166cd455118c92b858559fc91899286628b15791d74a690e4c453c8d7a7326e4aeaf1512b32d0ba6a5e6b012624044ccc4da4b8cd25c45cc422d3250d5723908872a28c87b50a62a714e50a5e1a2849926a214cd85a1c85a5d66f51ca244af5e93e4445ccd45cb944d6022acb998af4465313889980acc405315e848c049d2e5cb473384fa1a2e5cb311354fc5449a224066ab34393f48c3e90a2166a4d52b39a7c8ca02868992745c8e28598af49f85ca1662e5538a0c8d3544482c24888a19aa7c38a021d52ab31424c891286530d13138a021f69f5cb952efd)
(br 133
(k 7 11 0x2bccd8084d4bef50f6cd2bd662bc2acce4055ecd5ed1c339169292640cae206cd3d48195e9e166cd4555f3717266aee2b8b315cbe57a5c406124052553dea4c459b357a26a2cc8b98c06420fa4cb3492bd60687)
(br 145
(k 7 10 0xb91cb090bd2ad72264ab8485e88d55ae66a142b94249f69c045990d2cd321dcb35085c9cd2e19b0d2f54e20a22d7ab91313e9325354ecd0991730520a734ac253e0956695e99098d75728b10da3c2489a9d56fd0a122d3225c7ea9e1a25499598698a7458955d92c4c61a2666a416425f2429a9cd3e14f31098d5ceea1c8415f573b89f53cd556f5)
(k 8 12 0xf5172669eb3726a2257227e6d2cd9a579dc89a9c7d9fa224b318b158285ec5459b3622872229a9fa3f59a2cc7b7a90308b5cbf429d165dbd63a9f26a125599d490a1a997a853916bd131949318eb95fa1ca0dae543613297d8894fc868fd72a5cb3828cd1f70910da682ed8a5f4c845a36bd7ec743f63a8499a1669fc85eb054f83ed7a50e423d66a712222434382a342cdeac526244c7db3466cc57a3361a1844753189a15cafd55d1c334af46ccb3ecae40ccd32cfb0b18991381a2c36912733b8cd1722f59afd3d43d4fd45c4c669828aabd4e40cfd1031fb154588297d760bd7ecc4e6b920214e730e71b2edfacd16608598a2cbe4c4e6f54f87eaecfb135808bb81c4c1665d917351170d7e8a3cd50d7dcc445a4286903608aeaa2fb59bd50f2f))))
(br 143
(br 75
(k 7 11 0x424f51cab91cc425f2871964a99a445051facb3e8cd1b8e61727aa12bb3ed0e42490a12f50914fe12f99da7c1033f40c59abcae2130343c2c7c96a3949fac6f927e4d51199bf6560a62dcfe1613e72bf47ebe5962449f16a5cb95f6c3)
(br 67
(k 7 10 0x3e48a90930df2734f8cd071508cd3152a731427f59c6c8a96646c732c7157cabc3f460bd61a255ca113051fa88cc47ec553e132335094abf4f559846d8b253ec7ea2a8da649da8f097caec2ee2a1633262b050de7aa12f9559412643962a7cb2c599f2fb1152cd9a5caee5e2b4123097cd561703)
(k 8 15 0x1f29f1097c866cfdfaa31ca598f54fb4c1cd2a598cd1cdfa1cdf2af123559050fafd0997eb3465957091f291bd53e0b369891335460839fbe47aacccd57c2c6993f245465d9ec9f97a59aac7c8b91215d8f98dbd4cd8291b1127caec23ab95d8a346d9a46ce7190829f5761cdf2c5132828959d9222cce6d38483eaec5d91b6692c4aa467c9cdfa9fa399c518b94f855c0c3149520a9120ab94f8952e556bb0bb4f8bb42d1259b34963f4fb24ab311b7abe45dc8ce642c5da06ab8989196658df266c2c919822edf2ab5789f0c22559a9196646df2af619dc27cc372869a7dea21655af4e509892363518cb69a7dfa27c8aa262769f7aa8c558c527f0b308c32ae2aaf7c8cb226ab074a659a7a8c984c2e0737)))
(br 155
(br 129
(k 8 14 0xcb0f544c62c265222643c262222acd1f2f514262c4ea6ab1153e97222c93668f519a7a89abe626931263f5161f28aa02a122ab9336821f355404cd3d532878d8172e58a87aab5f28765cbc4192228ca12ce024252e1217a99a99099234912cccf09558336131512228deaf913533532454f93e91518af90fab38499c5c8c5464b924612974f8ab2c4b310a1fc962b4b67d1ea237357ca2a9902dab6363386b4b87f34d670943cec5a9254569e24a8ca2480acca7c559a495ea4147ca2a994a4888a69325599e4a8dd3c2ccaf3b08d4455a1671b80a1e130b)
(k 8 14 0x142af11955a8c9fa2a4d6624cd1550a2cd30aba2cd391bd42bd26558b598a8b18aab5e851a664cd42ab72bf48a8a17e92b22d8a518c34acab9f93b32da6f913f7285693f217a84651669b95218084fb95fa0f5a3a4c4596687084a34d3315ea9f26a27d8ac37c872c8cb309f61cfc8e891c153ef508b2f4b34993e17a8b27cb343c04598b34985f21d3e91bf50a2cce515e21d161caa1212b38c89f69c044d5235e93efd10e24d5e2b4c584850b1586f98a822e469f895a7e8baf82928b6193b4f92643ace33012629190548d354fbd42629348d7a24d6622a59cad3f4d53efd66c6c848f98998615d5e4b80c28abe4b337abc8499a3e5861317ca44cd30cde8b338992026f1fa80af489a2af951843acc20298a65fabd04cabc488811dcb34cc24ae4550ef96991d3f50114f7e88580af41bd86284b3438ad8abe6370b))
(br 129
(k 7 10 0x20b4f4ec4966a455117eb3441636f544c3057221a8ea244facd9a7a8284b145bf6267726a69850a2cbb7ea2a2b4a17c89aa7ca1202c15c9251723254256a031508ba4a4a809f6b3668ad3250120264b0450a0264890d5446d04fb56be5ea87)
(br 125
(k 7 12 0x439ea96b4c0a372a14bb8ca1646453c34857a97729ca32ed9a61cfc8c94e44429e1af54f90f3313e43843a149aa1a27df2737a8851cd86435354fc43a6ab366839a4cbd0e69f13ef512b4fd26cd21a7ca1c3f92b39b0d4f1b)
(br 133
(k 6 9 0x28c598b366abc598b3335463d44c97ac309930e7ecd4599c2d48512d7ad747e9324056acd1fa3f55ec39f88521acd8d9dc8a9f22cc4299a8b8d9152cda687)
(k 8 14 0x22e7e43519abc5430d17333d45d89a9a6a717669a1e2af906729c42a2a8745843516875dbf43f572669011494d4e6459355dbf44660226a5999dfacd29290a6a7c8eef54f84f96672bf43999b0117a729ea26259af535166e57e850a2c8c9fa9f066a757a4cace0267618bb176404fd98a2a9f202435357e90160a2a8b10d4d4e57e8990cda4b0e02b308ac4cf54d516f9438af04f9672182839b145093f1986bd448d9a27cbd428f5166cd8cc04618c33157a30c7d12643a85ca48c61cfd3e27c771828786bf42ee267abe68e4344fcbb26291a144fd764549f21d175f4693f19aa18cc0411934d3f05908c324c7722c399a69f86bd4455311493d54298cd53e2241cd3e95cc57a30c7d284428e64f98643cc5ca26444af42ec734f9168786bf422d0e55446c050d578737abe54f1b))))))))
(br 135
(br 83
(br 151
(br 125
(k 7 9 0x26a2c5ca2f572730a3ae66a86a1c4350ecd1352630d399312cc98c350ef51ea8089318cb372a1b2721a7e9114350a9aa4e16c9910b4d13986b05ea2a4bd0735e88554cac574bae50da5acde394c142c34a38aeaa28710a214cabd2ecd662c3)
(k 8 13 0x1a71311a21c5daf4de32c8697abb9a84fd76bd2c66588711abd5dd0c5ec659a0de6190e7f1725d99a334bb6190e8d1965d9726197a2e4bb43cd66217a86cf54113d7285d917155ec6421d1621d7735898a9a6abd434cb93c044c57a27c9aa1d72262a92621bd66cd0a19e8b91728d0b343986a198cd430e630d8d80da6761a342f5722359a23587310b12e4c10b645af52617a6f61c4e5630c6f0b99e9138085ca1c6188943a3663351010891b50f3146c3576fd23254830d4298a7c98ace6a29b190b35087f34d833918731868b9304498c6b311ac39082cc50ae4549a6c939a7c34d3234e0a930a1429665489c9bd5e095334a950d344c9533139b0e5632464c142158287458699534d48d3111e918c32a663350d391c84234d398c3596f5))
(br 145
(k 8 14 0x3a456a5453662176992add3210c12c556156715a9354fefa56c342a4d39586193ea9286a8af67a34ca992869a872127e9ea875186884a2624aa975cfc89837d45d70d74c141cebe5795f20a2ed7a6f0bd2ad2b35619351d2bd1572120a2949aaed2ac30bb2ac8d4f8bb1775f5eb369e30ce908d5eb36621862ed5a9521ae90632ae86cd848255827b32c6690d4aaae4e1a7390f75789c041bcab26284c364e20a1826f2cca14acac98c345d956264df21699314849091b98ac552334334f75f05899a5d9827b12acbaf98c3056227d9a1a6b32852a991673d8a12cea7accce6585999eaeab9abd427acd8d95649c84c04f50ab7aac42ae62cd197139a866c0480c249c8cd15695a0bd4398be4259b31272988ab2f68313958469427b32ca8a120f665b0d0994a54b12021966250b361afd)
(br 97
(k 7 11 0x242f523239626fd2424a8a12a4bd4348db94849093061a957d88dcc4e54344898250a3251e7a9523286a622a4b350b35fb2909f254668cda9af4e512b358092b1094a8bd11ba3a559b357d89512ae504f97b3166cadfb1122a758de152f526e2125d24b11a1952eba993f27ebb28672b2c94bac435259fc6c759422e4f52568222a8d80caebf05)
(k 8 13 0xe52ccbd1f67e89893575bed7b1126259a1a21d2712572a1b09222729d286badf6232e518266c35fb292263987adac7ad6d1644d964850d2cc89cfe3617a86ca5211552850d94a4292aa43967ad375c14288fd262fb3ac75d4d0e234cd3ad7a2c4e91620bb4cb4e42f519afd8e87b1728b115459768724234e4a1768d34e56eb23666a12485ea34cfd8e9211a72575d1e0a9f0eb7d89399b011d6fb8884fbd63a26eeb12524a86c851175d0c75b4e0a1d693bec3964e84850ac5722f4b31430d66bf42e519335137e860c35eb1d19a3352a13f31404fb3ae6a0e945ae4cd3ad7a404eb72c46be4c52543472a1afb2622e5ca42450b361afd21a748608ab0d1a7217a8cd19abd395fb1d24249ccd8085e92e5da12669d7357d858b95fb11242468b313d72a42eb698e57ec168eab))))
(br 75
(br 97
(k 8 15 0x1111013897250cd42ad727a9f680acc2e5fa2ce02e50b94f8fd1f73d598b5bf4fb8687d1c489404b972a1c8ca1a14251d830d29a94c244253d9ac45f64445ca1b292228ca1b27141958874a5728c8af86c2448cfb948a0c8e4f3d23e44447cb355c8e7a86d65fa4d4558eb2b0c19c895956fda0c8dea2570b0ea4355723246958c64383dc8d573580a54285ea1e4a0abd097e91988a0212afd0fd4ac447acd53e0a157bf495a464c66af55485092b4abf488bec85bd484c05663ec28652fd4061acd0b3628ab5c9474ac86d0d374a85cd0c25462ae557237a81ed2b4ad344aaac9aa570b80c849e911222c52e288ae4a097309959ca50c22ac590cdc2e51a2e55212a6f4258b2b2870d758a91724a8c5a0cac286a30d28650e47217a853ea32342c859be0305)
(br 133
(k 8 12 0x314b916a2958a2d573030f52958a3ed72a908eba417e86fb5cb9440456ba4c55c895a6a72ae488b35f623e7d92174ae4c9316129506f398f54585caae123a484916a1c06422655208b2d509ab8932ae86b972abc53c993ecbe2d50975893c2480ad59a4242fd3c84d5d7242453d72669d63ae135703d5c95f43498af0cd3a66eeb1cc25501399ea75a3cde3ec62c243f4f5a79371ea8ca033584d5ca7856cd6134343acc908ad2a288aad21848e92d552404475325c96a84ba5ca1ea992d606cb)
(br 145
(k 8 11 0x314c17aa2ceb21245acc404b904318e129513153e02282af11617d334f7a9d7574f8b90eb49e12953daec7e88b908fd3d552434e59385ac144d456d0ce30975880aa28d4d4829217ab145c8e54355efd3789517284890a359b0118a4261a19b4d2666a2be42f50754a8af4259afd084a555e424e548573054fb2c395215c90d4a8b909586bae0a0b366c3452b14436129511f4c66647d3184ae5fa0bf314243a58b410b91c59a5892b352622c4cd3a6130d24e5992a49caf6584c97d8a18a8b287095cc85ea334f513e3d4892e51a3d4cd3892b4f09586abc254cd868cd59c9e02ab)
(br 85
(k 8 15 0x1d7032328698a98895669720cd4ac3612fd01e5330d7a866acce57e886972b181c742e45cbf45cc051639613110cd7e8cd828e92247d9d2ad0898495e52b166e090b14b3436128710962abc868fd3ed66cd1114d6862cce9212c59bbace224e649051f67ec458b092123ee22cd4aa023ed09212fd0cd7ec7475a124b475cd429cddf71111a549097e91162c15735321a819092e5f62329526284b147d8e598ae48499b0d7e8908af1dc8b86bd4485eb0304c972f59092174b14819cafd8e8809d68b424262b93ac569724ab366afb8888ea5b0d1732119a5ca347a972a9172fd11d759ea1bd722872184b160b47)
(k 7 11 0x72ae462bac809ea7d8c555dd6b30a9908b58690572b2c458e92435b1ea335fab95d82ece3437592140cfd659093345d8f6870b97ea02759f62e613531fa808eb3a6135f8884258abb242eb1d66695e23ae518b215cb2c3f48b579090ee2992aaf5d890d0c5c92b2b75d4e0a9f)))))
(br 87
(br 128
(k 8 14 0x26aab0ab17ac12cd2a2cd9ac31668ac14598b3ac8e55290e4998621c95b0c8610e49c4c958cd90bd465c9cb2435210952f6327ece51510ebb24286b3486967273782850f150ee8acac8ab2c44d0ebb9acbc9c89524d9a3954a49d8251d3721c8290ef513539c244fcde2d46f4990ecd242159aac855d9c8aeaaa792f4aaa1e6b2759c2c334cb2ad3e4347e91a954581a7218d956335969f13a1e5324aaccce574aecd5054849519655977130f24ac24ee0f2286ab4a9de4f23)
(br 122
(k 8 11 0x4bc529830b1391a7413bc8c286723ae0a17265d06461965da949c976eb162067abaae83239aa7c3b8778294a91849cbd231330b30e7e5466aa924648c58c2443b0dd62acc348d2f60c3451d76499862ecc318a5c9864e4bb2a68f0518a698d3186a19c87721d532f759272ed8227c629528b095699526709555c9c49cde8284fb2d3255c4c8bb45d0d567791c844990b09550d344f92705182993384c9bc495024ca7cee54d4723675cbca885cd5eb266c2d0eb3)
(k 8 13 0x1a6b91865590ec502ae8677a3aec172e58a90b14285c750959862a4c9e89fa3a1662892c2c5c92ad31564998612b3737b16723142cd8b378a99c4852349472c2556264b51a654c95094f89ea162458b392ecde771d25058a3146998a6f929ca3142a58b2590892d1e1a8775c142eccd5296660887618cd19ab330448d964a5236685999c8749d873d5089128491a544566e9f1264453e599ca7d12a588ee4550e8b0ab27e466089327d67095c91f44c44d533f20a506262ee1293cad8a304e52ac8ea7c394fa18abd2cce537d05090cd33865b952b938b3166e543b0e32212ab0c143b0c2862a599832f08b65a4e163093bc8e1afd)))
(br 67
(k 8 13 0xfb08d8088b7e9154c503263357dae440e022e47d7eb344c66a7ec249295325a92a06494959ad1df684bac5d915559317e84c67b357d88928695425d6c3101668ab096a4b536490d4868ebb2a624ad3a3acdea394b3849154448ab258621b2d05eb4e8f2575c14618324a198b0d160c334e6a46e1b310bbaced359bd5f6234c309aa36022e547435f7315d93d04457a7d30e7b05186f513d40d35889358cbeca1a322f66a2cd9269c95d72f)
(br 155
(k 6 9 0xbd19aab0cd7ec74116b9659670523a20b09334fb598454b333ae4454b333b35575314a0bec57a90520a4cbd59659cbc19e222f498cbccd8092111633cbdea22c599526299e0ac3)
(br 59
(k 8 12 0xbb1767eae481c74699055dc243f8a92cda64952328292c1576f5232265097eb345599616648c24f519655ae432dfacd33832e3a913d5a76307eaed9a1f4997a8b91facd062a6556f52628e9051e5eabba397c16b093d6461325acbc4268f1b3ed663ed0523a2d48d3f4fb98cbc8e9ea84c8d7673084d0e0a1c63a9a85d94d5cc26461325ac14fb9785592a26ab397bd474c24958d3929090bd699532591a5f05ab83c9cc7d96a84aec5597b350b512afb12b095da347d9ea4960aa91ea2432582b4e8eeb)
(k 8 13 0x1facd424f53ac5592575c146688b132b37a91916a7ab4dd72f2021334f7e880a62fd669010ab5cbf6121a64cacc9ab2c2faadea1eb350ad256127ab4dd7230cd7e8b32e44c957237a89a9e44bd1995b3602142a93f4c582b0c40e3a34c8b448589d266aac2c516cb0b1389eabb3ee6232cbb30c659767d865c0e3b4d5288b32cbb2ac156b972a1afd0cb8685da6469aae42f59184bd4390ae45c906a917671106d30bb469526988b81b2dd61970316a5588d9f67359c240e6d3599562a4b32ad8a40d3565bd462905658469534f0e540d222c5165f55ae40be8d2a42fbf5564d596cd2622431b32cab7a8ab196559e4cd8092f7db0c92a7a988c32069aae4cb468ad2d4bd1313892a92acccb69baccf47)))))))
(br 87
(br 143
(br 124
(k 8 12 0x30c9392788a124e52712b097a915508a51864964f11272aba4f134258aab1ea13ec32127eb2d2a32c4e92b392129f6289f2b56a18a6595646d87131869492f2d4c39cc2c9d9564f865cf5871550cdc658f54253e19709142b58590d12b091252d46f868f51c45da5613532125ac2d563d48688f32e164350b2167155a549388f32e1a8d8571dcab21d2185a85872d097559d62ac5e9766187755a56ae44455c4c1bd8242d7a953384dd3f3313eeb2af132ae2668d2acce3ad3321a96c252e9565899bd44fbae5f23048b0e1a132cb30cfa32c43a2684aec7e91eaba3643848ab2a94bb0d2a2a451d234aaedea4ace52669f0ba4fe165ad237eb0d42204a110946d0f4706f30cab4bcac4a86146902bb0cb46eb291856642a09844551a4b9f67625f3346dea2768d11a7184a7d8b05)
(br 126
(k 8 11 0x5eaac4392f054bc3390d39597230e5659058588ca0ae543888b4c88c644d97665c8c8ca23054f9f4868d341458983234a9231234fb35429901be0a69acc5cb96161631944432d2e34c88ced67054f86694a954355632cb90ee339574fd2e9509f5c84bcad2ab30bb3b8bb20c2c5569532d2f0d1965cb9647090719f982314954b859b0494a173f50855e16558955d9dc2859a0eb0b2ec88922ab4a996979192324688cf49191d48d42254bd88b3443cbe320bbabc8c8706f14323446562451172a5e0ac3)
(k 8 11 0x43469b944a81de470d5590b21aab27da75d16634dcb152322550d55aec12ac31d28ca7e56172b1216e97293b2b258c8e1a42e429705dd1d3e6186f4cd0d3945d884d1c6f55a1627c729bd873f4b80712e90288a5e569f2764ed3e61b962b051235483348c9a69595c8e121bc2ed1ba389761cfc95c8c34c699dc48e56974f98643ace0a25ccd3043b92ec31321073f4ad86a9142335054b89969ace1609782a7d0b1d660aac129a3bad421d68751e3282850a5240c6437c152ec325a998a19dc419295352a9784c8e1af5)))
(k 8 12 0xd35dcbc284b580b0c30d0188aac1dd0111a6f5d84cc05962a486a544a9ca2550d284eefd0ee1dd2b0155c8c34d760bb6286f50d044443d65680d04b547d7c19d2b2355be497a4630c86c8ca08869666f48d86a17e8d327e59cec9fa1b2f17a86897ad566c30255326fa4859a7e6f5e8c386c8e0221a8095ab504357680a1d664248762b4c4388744d86a17cc6c5c92a256f9628b31ca7c96699166405f2c3508e92f466946b33e56a2844bc350915a50a1a92be484bd65a5545e9cb134342869262a1af913284bd410d61a6465aacbd3b861a644caf56701918a9434b30889267d928a15a9254258af91233e4ee11eb59f8bd2644c9bc8759c05a70b))
(k 0 0 0x0)))))))))
(br 124
(br 91
(br 130
(br 122
(br 139
(k 7 12 0x12d25a11f96c2e7ea303251e50cb6161532d65b1ca1a7e2573d123a1a36122574d0892c54b2596aec4ad3e26f2d25b2ba693f92890b14b08a9a8b265eeb26e90837992eb32e5e16a3e94a5dd8c23c835dcfc6ba764b0312231546284c53f8a2a932f4dc11eb1a4a5e9bdbce650c90cdc64c96062fc3eb24a7a4a9bb1d520c992d3495c3413c7f958c39f94929f5197a6f1d429251432d25b230e6439bd771b)
(br 143
(k 7 11 0x12e5d974216833e8832ed6b4d0b12a49d619c5251255d8bb95c8442d2b578851864da9a979f892c2d8e123255dc2425f5d9093f2949da09215056a1c49ed36120bba6a7b632869ec249d4fe4b0325296a269b9472ecb0b264b1b)
(k 8 13 0x8d848a16184e8fa8f92c6c8591324a84c8dd61fca32443b93e732a63646c92c2e0640c92c2c424c35098b1b63cdc34e7e53a1215f4713b5713b3f9284965a9cb4c2764a2129293e6eeb8585ae7f1d4842ec5f9a76b9fc9606d70b506fa0a932585913282a291348d1d34e7290a6490c9449541515398993958646b575890aa2a90c33917e2cda610a6d2a423ce69f2ce9e990732a57e6488f2427d434b369a9ca6aa213e73a491d5350d42901535515486128c779cad63644c69a9437a74aea564f895b14ce4894932c1fcfb1369a645f9924accb69a9c4f992535498ead434e562c63a64c96072f)))
(br 107
(br 129
(k 7 10 0x4fe3e8992b42e6e2531f14e276132ba492b27f1d2131f1395dc5e7aa123e9093f4ae3a4dd4326f398b82649d959c53784b149b83f8de5d9373d217378f85094a55d1b1f15f3d9273f95b44858bb5044d9765fd0e3e3ac8493b0b9b81ee565dd7c628418e2995e94a24cd31a67b4edae7f25)
(k 8 12 0x929a35b47d171093b8ab9fc4c5593f8995745513959234dc932acbda0c4c8fa3f5a2316127310197a3e0fb2d4e64a95d8e16af14348e0e2c6ab9dc224a1a48d1abcae3e1432d0a5284fe37d8e2e4944952141c1c9283f8a14796caba1c5d1348e7ebb03ec9442b44bb9fa4622a9ccae2e4ad2f425154e43e8e26483ec953b3f899214e49d121a3859a094753e727d4349694f28ea7a76730124a84892a965a8ab4616d321a8089f0be3fcfd4e4fc3fb161225b4717e2727d4fd5c4c9226294a4ecfe4a27f410712767f2515e2bcd3979414967f398992d0d32fc6f4f8af3bc948084293b2192cbc9c932316122ce4b378584fe9a9ccf495851cdc6f9788f14a4f5427f28e72c5091316730d2424fd32489214fd3a5054a13a4c91f3f62c962eeb))
(br 117
(br 151
(k 8 13 0x6587d2341f5ca999b8428bb4ca36261ca5da942684fcbb6d8ead45a91764a76921972344d410c9396c3179ea8423d225e848a748e86f48af44b68278a951227481d849fa5b410d32fd3e64c84fb2514a4e8915e8a915e37af4fa234a51554daf45e8b22f5362f50a7d0ee56d554f9be660959bce53e91acb13abf136113551f4b33797ebd4c85fa742cd553797ebd928bf26cb3a249693a1663a8f13a8ea84b08a992a72429f56b0103e9bc1cd3a52966565b44e9f59244c4c8a1264aa45d2544d4a6f48d762ba71534a4a6539081a749938d44575559bc863ac5)
(k 8 13 0x9138a9a9e839c74914696a2aa1febeb5c6d2372a8411b550a94e89946a844eace370111b8e89d42592c51324896a2cc8e9f53a2569d62c948082bc9f9cc761a27e4a4cd392669cc34a397f258d859a7caf1454252ebf9589cb145094f3d07d9c89fa1c04a184febb01584fa62c9646f70de2bf2b4793e4b442a731d5293a1ca8f584ab872d7e669fd347b91d10aa52be6d1f5cb399e84e67e325393fcdc13b33a68a19ccf44e4fe47cad8a1772d1454f94d48945091add363b3325a9e89fa28d323d5fa6cac51542448fa0a3378fe4f9c4915e8959bc7f62ce61a05962cdc8f1a6adaae224b30d3b09214e4de7da3a7c4889d4496129cfa3251e1645193ac911ebb62cfe4b17))
(br 132
(br 98
(k 7 13 0x4cc3e84fb1d03b0cdc27d3250850c7c8bcaec33d2568e8ab42c618236db0327af739cace22ec4753d8193d5dc7c95bdd9627425d969f4766f43046a7e6e1ccbb4c82ee831f0e289cfc959925be3a2362b373f8a4cad3f4de071b10b0ff1b9b9ee34494a7aa18fbf4648a3c2eba1ce06147aea764213e5d9ee89295a325)
(k 8 14 0x4e9472ec95a764217e732150338895bdc308f73994c2750b909227f06497f438f92b32c9b2ab0b9b8c99fc0cfb2507e9231b51c22a7f8dc7408d3990ebf8db966e4741ce3685a46e52ecab267038f91b12e5dcb45da068dc743f90a3952e2c75f5dbf6560fa46d4a428a31cc81a36c746863c8c42c6dfb3708ed0c81b94da282cb40cfa31ca1aecab2261cd8e1cd7f034692b7ec7eaa3dc959965d8cb2ed562ec55d6116339dadcacb81c7c998a521d565d91d27cbb2065db9597179ea841fe3e2373726e41a263990e27a8548c5c95bdc95956439369ba261371d2ed6255513525231f4694353537125519254fc7c2363e9b09f8fabc4ad968988558422b1b4fa3b4d9b9f56a23e9f4749ecac4f52225cf74f88fc0e3b4323b1b0ab27a9f1568dc76de42c55c7cf7ae895cf51d81c954ad1))
(br 137
(br 141
(k 7 11 0x69d1c31e9e1225dca6be24a7d24a8f57e7f07103a3881d7d7664c7c7e87f8e91d468fd1158ea36aa31caf1fcbf808a147da228d032727f62cdc7e84294aa72d63a26e43a36aa0778ea3431d0a54a742fc5d9beaabd0fe648a35e89c9bd8e7d8089140450c7480a3a7d6884396d4d99c8ea4cbf099aaa727d628809525dd1480922245e240577490de69ce61b2f)
(k 8 14 0x9cd3c7e8af9ccdc978c72be724bd175d891a3ebb31c63a3eaf8a91f106c723ebb7ed5c48e8a53e728b8276730d34468a2a7d97b4c858d1217419788e98b390d149536c7062a1b3985abc2ad0b48b4c31592bb7887d315370c35098a272b09f64a9d18620c6728d8a4ada30b7ecfc47d3f4d9561971747d2e07947c5d1f0afc5cdf2f12564cfd7614262aec92a5e9b26e4bb2d8e4bc226aa4be1a156bd2751e912943d92f659f5a60b53148d18a5ea0c509a291406d69b11a23602cb2ac97aed5f330c5494bb14a3eb2e2e54499a7a2451d68bf49fc963e1a29113a7d0d13eb4c344fa274914989113a7d3dcac9b0851fcd38e89b64b2c2250e45cde69aee5f03))
(br 142
(br 97
(k 7 12 0x13713f99bdc9b863a14972ee7f0717695838996974de671f24a09f3e90ac71fe6e1fb338f840686bb13e28485639771b8391b21a9289f80ccdef5f0e59b85dcfc629a3338f8398f63796f3bc6e0e18b49404296733d27f257bc8c3dd9612b4350150ad410b434e542a53157604299cc74f8d1314ff370774f8852ec2e9cd1e20278a74a526492a14ff5f0993f82ea74b139afe3717)
(br 87
(k 7 9 0x24abb1a292aaccb21a32e7a92a02f714296a7e534cb9992d4cca4bf5a2314a118a977bcaca295695883b45255d93365c8c4ac63d3dee4fd4729f238385e9553eb444558e68a84c59b84ad6ac526ed11a2a7c345e8aaaf4e68a88d5dc065f1b)
(br 77
(k 7 12 0x91c05250c5344be10aa11e48d4fcdd0310113e81957259989ca0240e4b5f8d89fc9646f709f48d8e27dee1015396a92d7c31e734f8d880a4b5f0b5265255ddae7f070714b96a4cda24ccf7558a6ccd2581c7c9f9235d92363890b14d10fb0d22a2be9f28c67132c74294d08d4c8a742d5442d2577018d9250cb56cfb0d061284cec529257d5142c05ee34468cf427e6324cb637c96072f)
(k 8 14 0x41d378d88d1ee5dcf6661cc398735da353d8b8a4c6cc7a7a8428b2b7b8f70e71799838844a74a122c5c9c9f45fa643b9462ed1aa78dc341cc8d9573940c2fce244bc53a27e8d9f57b2511b236d34e9434cd070ab42bdc13a6f478995fc6d7b0125699a5ea1896a7ebb838ab2ee3e45d2f47e0628cbb1cca494f538739ba863640c2c838a1b1b494df171635dc1c5d9253f5571f5eb4481a728d8f7659a64485b04cd263e4e62f631378d8ada3717a4b1c638c7a79174bd1f237373985da067b92e639bc6392e9fb1b2d421327ea042ecc74ca858a50ca8897a1ccd0711e28cde659762cc8f2c6a7a858f1b0c732ce64b93f4f54527b5142bde0247c47d0751cfc4cd96c724a83b4c4acab32e3e32e5e0b73f92c0c9b87f26e733b91a4052505d2f8973751c6da2a5))))
(br 97
(br 162
(k 6 9 0xe58dcdc9085293ac72ee462bc689429f15f012ee3707086ce63634468cf646f713a4ada20b2639f44e636998bf4cc9795a7602196f72ee7a46d2b142448b13ead61b17)
(k 8 16 0x11246d42b5050bdd92958af0ff1b4fb144056a06f2fd3e3391f10b173fc6c9989d8db1c64a02f725901314c213f1f45c99a3e8bbde7a0b263c5dca7d1ee40446d179cc34aea7246d1778c953d4e9ca91027e67230de1ccc31b8387f196a498432d3f3d3963e47c809cb1b7b8479cc830b6419fc7b98e32d2e42d1b3f9762ea50a92850a46caf2ec970979cc344b9f446d1f2468fcf4ba4e51b86a858a0638d9ee42c34958b0a7e3e8685192a027d5a90124a0a30b0b89f4a31b4f90d495221398dc35256491b959331ee8bce6024b12b8f91f48def3d3953a4dd1b266968639772d4ce4a25a771a250a02489be370712d4e448c963649426d3f3d91bdcb087d6393d4296124ac7214c627b6127a8511e50b1cbb1702ea844bb453e284d1488c527aa15dc7d4b59))
(k 6 10 0x1f58e18f378d92b7b8bb282cb83a8418e7d8586393e5a9f49d1763b9528d8dc040faa98d85dc1cafc6c80a7438af66646d2b5ac349189baf636d1))))))))
(br 95
(br 122
(br 141
(k 8 12 0x9d1224eb048a87398ab42047323c7f4ec9424e9fa4493a3ebe0fb15122368fa29d0946cc6aa10939a342b47d39a44939bd3440d6a2d481ac4a9728b52a55a1424c4a153a3442542495627d1553e95553ab523291424887d54901206e54e897abf030fab356a1c2d84890ea127435966ad2a4fe49d4620496a444752d4e9494b4a28ada4945224b486a343ea453e4d07d489ca56ca45264e1f66292858c944e95a58d265a8f39c5c8e9014764e34c5999c569fe460ce51a7d01152ad4766e10d3e95aa90ef27e6e97c545366e15ab597c0eaa99)
(br 117
(k 7 12 0x10942ca3a2625a8ad0d2591bbc5492985a2681cfc24ae58a84c9f44b87348ab49d2361224b218183bc24a6c552913325858b09f4a1316273722622a81a26a1274de2b49d9291d4548ad34204595191f295a8a924a90a3b030b5339a7154ccbc60a7e4747d6994d538a1c542b501b0c2cb095b13a084051e634a4728638ed3440502995a856a3c55a4455a3a9d2d22b6825aa664b27)
(k 8 13 0x2c6619294b69b0b22e2ae2612d44e2e4cc2e7ea3086c5ca1c8ca35594126496a524ca8c849ae35c58d2eada084bab456ad65b4d1415693a51c96172716a6582d66f0913e6bc542d69a0ee59c944696b4d4cc9e16d323e5064e9b9372631f0554fb4d488a0cfd5a6bca44266e0daada096b27056d04de3e963575554c93e5acbc49e8235e6f258594307d2d5a615a8d15a91398ad264ff2f16a45d1a11a489655a27c89a44698fe99216973ecdd9703)))
(br 98
(k 8 15 0xf740c49c6c5ea8cfb1308b9332709bc9cb63bcc1b1a5cafc0e5649ca326f03858a3072a35472923a27e2b1713e998d8275ca4fc6c8189d2864f2b15f8198c4de563be3729398e542c6489d72c6d0f092563f6160978b8674ccaca6c2e4e2855b7b8a6a84474fe9915f283173f90e788fd11f95d348739a7636c3117958e6112ab44c24e7755c5d4657c9915a4c93b2542e06d722a45440e3a8a98c4bca56a23aa12758614156c548191b4be2b1d4c8217419390b818c922681b5de29d23a2828f0c67f5692740dae99928a324681cfc91bdc57e3625e56ef11257cab246874e91d4b8874a4949cc94a8cab4691d4ccde12eb)
(br 114
(k 8 13 0x126b111148af440e564248bb0e3675a742349d8484ec248d99717b088ba44a923a9d1d6bd8895f474a97e9171038bb2493a068bad48daa440d278b9318e96140c4393128c6ebe9d23a6b89175af64a7d11d81875a9c8da3e7d8a89390346e631d35e2e08dcc6be57434d973d8b9c42066d0db318ba4e32e3e4de374d12721e36fd84a842ae060f62fd24a70b31eebf258d9254ac37aae2e2572711748917938a3acd0e28e8745ce71b2820c72b10e21e6ecb24eabaf8cb4de2f0384856ce7172229292984c0dae1962632753a4b111223e94f15246157239bc25d6ad17a558ab8b88713a56c5c47af6360a949e369d619ae22a92c0c88c9c2449d92c8caf90e27498a34915ec6dd701)
(br 90
(k 8 10 0x41c3434ca341c948a90392ab432e068dc74476c6898d30a34fc6e2a2b51d09f28ebf258190d4964e13781b2c8192593cac45e3a2850d4953e2855b1b39c2421b4d85898a1b4d1014e9014cc964e4948bb2dee13a508774cc7423e2e4cc0445ce69f8db0c8aa4a869252369594591c353e30499133552073127e5364f0d113258e9154942252e4798c3ca655a21a928818e98c0e6a744af423e4a4952f8ea6602eb)
(br 94
(k 8 12 0x3ec4c4c89981b5c43532eb0eb2227d98895992549e31324488932eb86d1445e7a5261a11f1b80881a36ad22e45e37018e88194615b418da447d898569f439c5d030fa54b4dae4041f66ea715a246034175c5411b3f9a6519f62646c4fe37031ee6992b1eeab81c4c3ded2a09568594742cb1aae3e46c86cac38aacdf274890b1524e9cc9f93a5053785c0c20699274ded36b854a243f94699065808e2505129d13f568d7389123ea444e8ad35c874c898d0555448993ed848093e1fca34c901203271129bc0d3a156891467d489bdd725)
(br 86
(k 8 13 0x8ec6c6b8998ec0c5390d4cbac48952424e6236f11e21ed5313425ee2cc57d17166ab48bdc7895f3c56631887244ca21c4cb5c59a448a7f15f9592b46e2e7393895941859566d15685acc47d5659c748f865c7c959573faac4c4deaa246bf0907faf89385b5e0623c3da44938fa53859a448a51e1287122ab07f2192f4de0625f0346de242cb0a9af11533587959d064e9975c944c91b37a3e24b0b46d1f5488da656623699132b38e8911f4658fa970915592f65c0d1b8981be2e7f217036b840cc7110634c91aa125ca09321c56691848a6a447d24693a6ea71435064e53541978432a46312eb39ba6442e86958992cc639bc25d715)
(k 7 12 0x1429147481b5c86a3a89a1345048c4d1d35d4315091424959f66244d092132b475421d6a90c98995f30c9980c9c34d1b8991b619d62ac998e9961a12748c5c871444ae4e10f2707393b26375f0738d9d7232562c58634d276b8eb3190e55cb47591d8dbc46b8489af5f24e81a651d3e89f3c4439569144bf64a9d)))))))
(br 105
(br 122
(k 8 12 0x43c2c92a125189d90c6c3ea7f1324281892d3e16d7115435039ea421ac9ca4a7d43491895c96be86a9c0fb3957a844f68e4e44e8fb25a0925afa3e27270b58d87d286061431d2462614286c6d032a235993132884354e18d6b1b1825a92b50c0c549423949f5ac2e9a11aa71254794ea52848684b54a5947842c7542b59482ce1689a06a521681a7431e2642d0344e827d22685a0725236a7438a150460ac31b0968d99643c0c3f87d11d42a84ce1d68f48c4c3fa561ca878187d27566504a34fc2d332f)
(br 114
(k 8 12 0x41c3f53a51c6c2743ca94b59798cbd23614acb8391b3ae5e872364fc7f758b52a49789e9e50ea565c5c489d6478914242665eeb5985e93b2f4844750a4eac5ae45c4ea1c8b927a0cf4858793263a57827d7a4cc2dae17b151670b45dd72f17a4e8d749d33213ec9435c4be2aeb23690c266e35c91a43098385191b58cdc8ecbc84a5a8ec1e92043a9e5f1b25f031ae4bcc632d0f070e24289321e5e0eb9b8a353dbcfe1ccbb32c58bad3f1798897c9d0922a4be3b031093d8d7295764851d65c1c4292632d0e3ae7e35c4dd0aeb1cd233f8eb4fc5e7aa11429e8928a190c1c41d43275786f23dd60fa9d272a10a92649d48e0e2ee2f3d28c2ed7a4ec85af01)
(br 90
(k 8 15 0x42d06d10f72c62f3120e80abc8b84fc5e623de02eb1075d8a129ad193c244193e95a2615f2f44da280c545e8eb32e2e0bd839f6021f426f2f3dd133193244d318ba944793e44e5eeb2aa44cc655483c0532af5082947d8bac48b90757cbc1f51b1368c741292f51741a95a23ad13484a69135ed544bdd652cc5121a32f3dd1e3dc2c53a64c4c89946193134e93e510eb4f92f3dcc74d13e8992f27dd71711347af4fb2513a6497a325398b864c9d1724f4d1ce1213a8924e7ba9c7ba3c4952b4e4b23de033f27dd61394062658c9c2863a4fcbd5f0d)
(br 82
(k 8 14 0x10646d3efd10744ebe5e87f20d328bc742c88ba068327c4793e6198842a0c42b5c5ea2e9f17a43966220bd21d1e5917a31a0c3c86b21c794292f378872cb5d82236819ae9f13f1721d632522241c85cbcf71ee29e5f1146c35cbbac8fb137e878cb444e8218c8327cbb9892f44de2fd0bb4bc5dc4e6245ca08bb3ad0e3ccbc75bdca0c4d221d6959772f28f133de22bd92a249787d8991714e4393210ed78bcbe7a4cc8994e84d7c4265a75ca47ba26ab0c7899ee0fa759fe5e9913144cf706b9ccf4fe27a4b08526f399e98d3f178e81f65e89cc45da2a89cf5faa110a554b335c760fe42accd78b93d3dc41a4a46e0e6f9689ec5c9f09bc2d2b97a261f5179eb5e2a236a3097af92d9488325c8d8bac448a524c97a2047d1fe2f2f0ab3f9174182ae727f5083f92f5f0ff373ec4e3ad1)
(br 94
(k 8 13 0x3ec4ceb06f4cb5c44889113171527d86889a648ba4e4391746d27519ee4347d89a4489995a3450fa4cd1328cf7808890716b9122cc898b9bc35e66a286ba2733aa9f61a147131fad768a148b84cacc938a0a66268f808eb35d1322f0d44860c3475893badae89c04fa27a2265eaf0a33ec4c214794fb5da31522e85a5e1f50d378f72151e236a33de3a132d123c428fe29eab379416891e9107f4c9467d899211772f0ab489771305d9694b64e9186b4497a268f5784fc5c9f93ef71922bd220fb114fcbc45d3e2749927e5eb3759132744c93a3ed84978af89913484654c881a3d3a6f20e81a6611e650d627cf27d3467a24eb313e7d9783ed544c93b5f89a15af25)
(k 8 14 0x43c4c37b5c13e992067d195421770912243c4da3450438fb1335d43151695547f27cfa44dae13f0944c4ac9f84b45621ef0910e11d4c9fcfb1307d89b5d428523a28448a3a7d899ae3ac8907bc04afc4cc64050e7d15643a5e2ae462acebafa9c37a3a4fc95cbd2357e264749f75c5c3e9178e880a3aa73dc57c50cfe3a14f454fc5dd629c7d2669fc5dae858695f4bc4ad4e6f25685a3c57e562248f1dc97a1caf9f5931310143956af3ac29caf1ee899627daf92746cf11e2eb8b8f755c74af95f4e43ecb53f8b95625f3343b5c398819e291898998e8872ac2062cd04a27d6bbf64a9d))))))
(br 120
(br 98
(k 8 14 0x41d0b0de46da2fd0d18dc3490903979ef2510b0834c6b3337e92f22ef792a9483865a7cbb918b58590b2168307968ab64eaf10b51a668d851a2455eea88a368d1a2ad5d8fd23446af4348f731ad4234f25da72d125e31a7e54d2f819ee6f4d89d139869fa4697a8316a929a28dab4285a2bb578fd495171173cab48aa4a1bd0e8baed4b1322a44c77c550d99856cbc89c356a14789bbc89a072f92856cdc3ca265dc345293a2955b258bbac42d0e15f0b4189d6489709fd36429f09790a2643aee0e49490d348d9d69d0bb89c362e27c193134ecf42759246d3f0d7bb0c2be4686851aac92a2a2361abb8f95b15e51c9499a4692aee0e4f4d124251c9606146819ec2950ebb24aeb23e3467eab898a310a3cab475a744ddd65d947150ad28d76274a375c362ed7)
(br 86
(br 146
(k 8 14 0x5554743c4c44da24cb5c21d1e40d1b2bc9b8f91316717758bb41d1740caba8e9fc4daf6d14d8d95622f2f7590740c45d7675cbc37ac5ae17655c7cd710d2071f6597657e3655a1c9d05dd25398686f20c5daae3e2ec6f2adae4589a448babe7ba5e45c819d72f2be4e8eb9fc4ea614d8d9569135c97bae4f3122e8da0623f039e93349ceb1961e53675c0c75c5e5e4cd1b22e2ec64bad573f8989b1224cb2def1d037a1d7644875a1c5d95e6b4c89b10ebb3acf221e2626443a2e50d32d17b8418d743aed62a5)
(k 8 13 0x35ceb26621dfb13079539a29497a20c23c961d6ef319e5331d2266b8eb35d318b8f746d27245315387b8638d93643c4cd76891335ca724e6b8d789b45fa46ccb2acd71033dceb5ea9c3ae721d68da3663178ea14979ee3c896d248fb5c8d89929e5f3109998c4dfa4bc9bc4c4de273111b89b463aa51ee4e475cc62622f2f3dc4c83dcbdd657c4e3ab525a938d73be664dd1f9091f1d7374365e1a227c9f98d5f1f35d2724eeb9e92f043cbd76759e44dd965d85acbdd693abc8590b2ee5f3f1a23bd274fcaacbcde292b0d05559bc6e2715))
(br 134
(k 8 12 0x1a29127c89aed1509f93e994d91b48885cfc4fc6d866ba1445e3a6b88d95f131364f88bd7e3af72362371d35d2744d46c992a74274914d89113e48bae2e2ecb326c834545d906654c91b2ec5193a42842c75ee9b0bb328899c45927d0a27cf2eb538af23a89aec8d2267ba2a912268568af45792f3ac1072768abd460bb8ba3693b0caf3ac8da3e97a4e13a654c8bb3ae2f1d588758594ec74bb13f4db26261869f3244d91761c75eeb5)
(k 8 11 0x992ac5dc5c4c8f7818eb30e2eb58e846d135da95fa15e7b98e0df2f44c44dfa875da9490a267b8758eb89b253a4bcf7075c5d93138ead64a8911b899173dc8dc4e621332f11daac4e2a2ec9493232e0630e2e4bd1f40c4cc4eab1d5a90b4745790f134549d2266b93d0cf1361a1497a26a57ea8489842cce8713661883246266ba650a1af2d0495568dc5d462bd1b89c754a3dd132271515e40d175193789c756a29411b42a6e6221626fd24e89c54528af3c9152d448906a55187f28cbb46caf89c757ad1))))
(br 100
(br 94
(k 8 12 0x27f0747c909cac723ebb1239091f51a5f1b11f4fc9fcbe4b0321a2247d92c9c928f7448f73e885037a2576202b58dcbc80a062ee0f21080a4b3f8391b97937494b58fa8d371d14628d5629e3628ca922aa75d82ed56894891b4fcc723631442c067ebb25e4bd5f8e8a2d7e4b034d91b1370303064a854db1cfb13062a4b2112f859ce4e18a80c544de4289c9606d7042bbd36214b544885113150851f52d4565e44ad60256889a6c8ad042269bc853a2635f071468711850b3751c5d8a49c2758b3722e9f27a18b179092317c6f89cfc18b179e860ce626ef13622e8aa069f15381a6cde14640d3ac59b89d27c4896a574fa9b91cbe4aeb)
(br 85
(k 7 11 0x44e3a3ad279ec5d0902462f1d1b542e511322ea33de3a4cd3f3de1a21a3acd78eccca690e28daf170da42c2542c508fa254623c27f133de3a89759134dad48089b9291726f097289fa3e6ba4ea33de1a4950926cd729a4fcef92bad8a9d1094cc49d0962a1cf54b88fc4e0649c1e51f17212929255acfc9192589887214798bbbdd618a5abadeead)
(br 139
(br 122
(k 8 13 0x50aec4fd42eb07f24485598852443ac59c6d3e4d24e7595f8da3ce63947283f91f5f4dd1b1b09f0de8fafa6eeb35cbc2be7798c54a3dd6284a923498a5a8f14e1f5154352d47cbe3611aa95da1c494bb939097592581c4c1769f25cba5153d46881a0c566371d9b892c9d03093c750a4251abb13d536624fc9fa7c978ebac0fa47c9446cc69a11a7386897a3c4887342a7e3b1baf841859479422ec9738a344bab44788f8d9277591b639f65ab110e5350d23e5d44840a256a0eb2ee7b5f13f7589f5d9378dc750a2168d8358fe37a84c575cfc8f853cc6be1c48396aed1aa3)
(k 8 14 0x7330e375f237232361871baf994938b128e37251ae2071311e49a06d713723a9d2c93742bae4a27b090fe81b5c84bae2aad20692897868ad0973ec3612040c35628f0f74ba258626e2c65b3109f28e620df2f47c95d6b511d8d8b6934717594e25c7baa59647446cc7618c18e88f759f64a2347d1ee91053d363665a1c48d5f3892f23d964be6eeb23a2ee121cc244da1acfa7127f370de4f91ecb75cf542e51d64f91b3acfe46cf724aeb4e9761d69d235464c475a1c1433d2eb0c888eb9e9f52e1767ba7c6184267a8775889b0d7621cfea10f73acd69d01ae7aeb44cfa2ec98bad0e16c3898c75997451d67f61a5c6b93175a8ebe21c899af0308730e367f226439869728c3f84313c359fd421fd3a5352e1bc449743ba748d51bae6e27a872ec6b9fc3acfe9d1ee1ad769f09eaed8675a5e46c5))
(br 67
(k 8 11 0x29cc3426bf1b1365524e26e6648c93d7e37250c725e65c0c84a2693c6c9787d425deeb928639ae939bca708550c262aad084bae468f8bb1772724a84bae2649c496272f24a84c7e0626f4748c565133e925424a75691b5f08d53cbe36f5053a7475aa44ec94fa49c4de2aeb11b838cb8fc254247d0925e84c6c979251f63f037ab948d8eb46c4e6266fa094d4f47d22686a2a6f3be6628cad23675a764a27a86a847b9d68da75864944de362b4a124a9d919fc3de6693a368f2365dc7c999d68dbbe12c5)
(br 49
(k 8 13 0xc50fa44d3a394f52ed043dd13228c5394f52edac122f747883c85134567e44dde2d43dd866b936c518684b94f58fd4c18a314a172c847aa1ab13dc629eb13b28f51ca7acdc7acb4bb471130ef4d9ae75cccfa236f55381f562f531458ab6122c4f75ac8c26d2e212855d9d639449d033ead48a90935ceb49e4aad1ae618eba0b164209bb5d2542ab493a0686ad442542e523e8da06f5588c57bd3426d2e315767587d31462a7499a4e75ab4f20e64dc944250a40e4aad21ab5042c2542e523647d271273e8ad42c6e1211f4d89f9f53f2581bd56226c7793647bac9593675a5e2646c9692786ad43ad42e52124751f46d8612f1375b15ef5f)
(k 8 13 0x1df1b09fb14e5908c38dc1c61a122b6423d4e5589471f18a729ae455d646deb2f125569ca7a849cfb0907d98c1d6b2d1d6394b53154615b25394f5589033ac539315ac6e5f370f7618c74d89b2a92724f2f136a344e4a4546ba2725568ad4051518684a27250fa898f76191b4dc356a0c350c343acd730d0950c5489a1230d0986cc484c444e84ea8e6325628a127b0930c88a12eb7288d8819f4b5236a72ecbc11f49e7a851d649ce6639f61249c3e9231b86ac4869093067a92c4deb5f))))))
(br 145
(br 85
(k 8 13 0x115434e531456a033323e77abc56909628de1a32d425338faec52531435258b9012b5deeb26618b253448eccd5e3d4d715e6b9ea294af35cf22633343c7d761ca809767f14a394c543ce64e125628c528511afc5c8098a4b55aef056c5e2222ac5929e5d73d1ea3d64e6b9174dd3f758c5578af18a2655aeb77c841fe7e4fd5e47ca795f2718a316433f5d89ca4b3f05ece52256bbdd71324a24b1d8082451259c948989192ab496a3a92c057a20c889097e91192ab44d95e495d71d0af92b958af7)
(br 90
(k 8 13 0x2ecf549c9b2bc27c9b8ea2aeb2364d91557880c55d65123a0ce6b0d7277a9d632d5e3d50d0f3151018ac7536992364064e5d82570135a255e4c5017587d21a476031b11d45602eb202bb4daf48e84cc755a083d55331d628cb26c4cb0c8baee622f4af30c2bc9b4c89b5ec76021368dbbc8d8c31cd77177ac8426c359975757a4e4849fbd57627e9cbbc8aa3a0ee9b4c9012029b5ecbdd71325a92898a732d12b4cc7542475a207d4db04579d6cb11abb7a88d25c4b95e8327c5088d4daee1ab120234498c04ad968c518a80a64449363eaf63a26c21536bd264215365b2764af7)
(br 80
(br 76
(k 7 12 0x75a26849134be3b150af49e7a41c4ce024062b2f1d7133de3aa513e2ec89ab4ca4f431d5a5dc4e2a1de4fa6c3dd3ec32ed0a2ec959773d52bf44f95e4753d0da49e7a3ae3a6735c83608a52b41fe266d27d76f51767b8732b4d722697aecde1cceb7788d9d663ab444d4abb17675b5cfe4bc9fa365dc844dbdd3ec522a5551556915ae9fa3d5498e927514f54767ae5)
(br 139
(k 6 9 0xeb425451ae938d74251a2b5011965d9d73d52c5456856a1e1a32c6baec378feeb9eb14203435d8b18dbd490a8a4c4196a598ce6ba32cf5968cb1aebb26e65bac65a967ae5)
(k 8 14 0x41c43501999a2454c53d4bb2f1457e85dc25ea72ac4a2909629caf721a4bdea8a92b32cbb7ec4c395227a8f744c98a26fd52907454fd4847a9fb133e88687d8aab477bf441e427b962e51d6c5162405eea5998f522a304f78e9faa55391322aad1138aa94579eec56889ec543e9d70d13d5692f4554a3ddcb011ea17660c75153f54aa70fe32d5e7594535d627bc24849155692746c89c554a4753d2373762b46be63075cdcad899134261a49c428ad2ed4ab13ddfa485431766bbad8a30d0946deb2910a80933424d15693d20c63c04d7127638c73ea1231caf49da2ad8a88d45423522650f748a149ea943ea12455a2ad7e8af1de1f4c357bad1b7a886d5cfd4e422ac7848f72bda2ad35d8a13a3e86f56982237317ed048f8cb3ad5e3ac63b2cdf3320e2b5967ec25ca87)))
(br 70
(br 94
(k 7 12 0x2670d09b3089b2b4e654880b5d1325a7ea1d7626ca72b46bb450b550bb1f6622ec5da6c5da9e1a3dc4d89b89aeda3450d72444db061a35c9b2a68b9de8780888a032f4841bc7d4895f2715e5db5c24299a18bb1e4af9ebac2ee7e57c4d5b150871ee9b808d73ac46cde8bcc55ae52266b9d61cc46e62a2a1d7635d3a4f95e0e67d264899135d9847bb4536c5)
(k 8 15 0x3142b4b1316667d1ea62c24a71fa26d8ad121a2a4b17a8579765914ea91133e8712c612c75686f2ba89a7a7d6289eb15a3290a74257675884a22c5212bb21a7a84d9d709629b453aa6a609b72b1437a1253aec9e3ac20d8a65abca0858bd4c58494ebb3b8973acaf3043dd1b3ad5ac5778628bb869bc3151556931729f4292e54555a4561a394bb62c258e2aafd176c568a1c8d9d625cc70ad7793eeb65856c54e510e1833d52b1444c9fcf54a585525688358bd5771718e4fd1b215458688918ead0f70d64d97713a2b45fa22475a264f85d9371363ab62a21349155759af0172858c6c1acaf5493ebb7a8bb1065d85f4db1c75a4e3bce67707f25c4daecd67ba7d8a99))
(k 8 13 0x1132ed32d11121368586a7426d82304fa3053af50cb7a8609327d1369d80b946592d4f47d1363ec551d808cb7a913475a2a514a4262a425ca44d094d8aa8f5a08f596a1c485eb1723e8b9fa6f14a23e6d31e2a1b5ea3acf572a657644c2be1299ca4849ca4258e3adde87087849ea898ef75c5c8e9ea2bd098a8eb72a659624e8489e9a5fa852948e8bb89c55a2ad20e88a1241d093c856aeceb899ee2bcbb2267ba6ceb3189b090a26513e9a2ad15a41e7aa594844d967d1965db0c1f55aeb0819e8f2a58b89e9faa50989e53ae502be4f411578fc26162133365917242a0bbdd668ab43f5120e23cc24d15686f4243cc5d4abb438f70ad89c2c4751363b2c49d0e2b51d9088131e26bb3ad32c5)))))
(br 150
(br 90
(k 8 13 0x22e224a16193654c6c4d98697216838a12b55d25e3eaf039c5dea0baa16191f41d36bb05ec06362029b5d9254064e0fe3bc63608bb1b7a9012029b28485936d120ea98c6cb09f68a02bd5787a91545e4b4124a81304a48c19ba842257b0175cbc60880901309f57a3d5251367ad35123d54d1741f4a23d4eb8bb0542273171568dc7480907271762ee4f0915649e3685abc4bd0b778bb8fa6da2a312f8d9273d43452e9394d49577098f8d113e7d1ca49d0729858bb0bb508af25c832eda329838164bb478a349cbb41bd4419d611eeb659f46588f20d76a114d398a349c9752b462eb121a20602295a2196a1345012e8659f484b469a2bc8bd74a9101448a568c9e4a25ca9212256af93b455af7)
(br 85
(k 7 13 0x2bd271ea8685da9468ab61290856c5465a94f212e454509a2a53d55e4350915ad15dd4d0e274a52f452b45471f23e3464e4fe4214ad151c2c92a662f5d6294449a2bd0bd379a2ad5d87295a9714a1e5ae2f4a51ae84ab699ab50ebb21a9c8f2eb9e925394f5908f53449d1254493935da2a514abd51c5c4255a4ac43c5d4a22f2512593c057af7)
(br 75
(k 7 11 0x24e8e986fd23a75ab48fa7b1504fed65da57098f8b11de30e3e878592b2ec56b2c2b5634d8bbd442d5a47c85ca485a1cfa6187a9221d739304faa10b1759eaad8bb9488a4e8390930cd18f856c7d07588a1345ee1971f15a68c1c56c2e5241c426a71f23e2b6130b438cb3d4d11824c5494f495a176d9ca84509a22eccb9e9ee0debb58ab62ea5)
(k 8 13 0x12b0de61c0449c839debb468439bcc324e8e9ae35d0e8d32bf46b9d68eab431d1a45e7a49c3e8de8d1ae7597468c765f1521621c6323685b1cfa087609771f49c43c2e122c51b15e4ec7d864848d88d5dc74758588da638dcdcef0b128e9a838bbd458861bf5ee1771f23637a66455a32f20eb13debe0fa379a32f083578835dac4f79490b46c858ad8dbf48da163453397c550e3ac65b1c7a906bb24e759ee3f839cdccb638835dab41bcfe46d8e5d88765a6e41ce443b062ea511f41d1b4386321c85a36c71971f1eea68afc6cc612fa4c6d0b439be8247cf7242237494065f4d2368fa2a872368ad7e6635c36bac60a94234835d87ba94873ad97310bb1b4e241bd62ee5))))
(br 155
(br 90
(k 8 12 0x42e3ee51064fa031522e75c74315ca4254d2ac529d71704dc6da2bd928bd156214689ce36314a175c5e3b591314a5ea34493a0e85a068b9f64a49ca129ad141c186a18d9d7178eac42b525849070895ec9515578994a48dc5d861571f46d03056db637177a91713665c1c4e5554c97a5b62f1b8ec841321fcc65e9371d0fe4569a45532318c58bbd6362c69b07328e361ce163959613d36f58182f6430742d150bd1a25ea7c638ac6d5e3951b1cb174949ca031d0816294d4754226c2ea855a224339f6031575cbc95a720633eb06022852132d5a20c5ec04484a16287d68ab62a1154e65eeb46e3b13)
(br 85
(k 8 12 0xe531617271a22bd03929eb1f12575c5c9388aabd338f829672eb8b87295a62b2c22ef5426be424f58fa1e073d17a474d7077a3e892363aa51554894abd6890942d0315e4e97b3923e272eb8bc7475b943444f8bb5d8aa30af77925454f58f8ad818f535c142c52b444af672eb8bc8412f3340e22143179c8202a53155f3318aeb8e856d5c57ce62a49d033adea0a11064aed6c557ccc62835d12c568a8c8fc0dfb13)
(br 114
(k 7 10 0xb12368aa134d24e8f9033ac75c6e5e47d1b15f0790962632428a853612cb8f81bd09acd7c3ae832f8d897c54a0a9b0985a1c4763e588425971f9e875c548dc765e197093ac9ed1c83d4d2f23683c7642990c707f35c6e9e212cb216c7398a2a9b1b2ba2b53d53612cb439ae21c51cfc519216089ecbd966f0a34f672399fdd717)
(br 122
(k 7 10 0x4c98684a2681a6c57a4e426072b252a6917819130639f49957cbe2a25343536130b12f85a262273f4c9131134cc851d60a12618c11829fd362eeb0c14c94d21c4fa669e51d4d849132c48761846d149fd34304730e6618c685acc762f1b)
(br 98
(k 7 12 0x256659d71309fce5d717117959d627e0e0fead1b49f65c24a6856b441be2eeb22ed715ec3b687595e6193e5d2368a0af56cbc4bdd63ae2f3d5286b95b1322f3d84c5493885a372f9890b6b93d8486bd7c3fa6626fd2268491b6891361884bacd130e521948fa27152272b25f1b25e89bad322367f25d1335c4bb0c778de225393fbae2f1d)
(k 8 11 0x34529265172128ba149ea5e46e262c52f23713af90744ceb9481fe3675c4d3231d330c19cbac97c6e2ea516d3e894a2e853051a8e9011ae7d2348b9014cc765e47d030c6c132caf95eeb1d72f20675c5e7a25eaf22eeb06357c4c89c2422e4cc6e5e21c42d5f290cb3fa6626c711d9785189b455b151134751a35d1d08daac4cca2372f49cd715598c4d1d0fe6ba8b094289b42d3d23b2f0c6438c72363e9fc56abd33138a89e9092375f4390346d3d4cdbc18e2631e6235ccb9e9f54afd))))))
(br 85
(k 8 15 0x44c51a4215f21958bb3ae26ef202928e58a8e54947ac252181925202a30c52b64b218589cbd43153a1648f314d75e89d4fd5b25212112bd294a9b14defd89c9c44e66939ae7594f32e12048aed5a5e93d28d4b271135688728d1352c0c224d74e58a10e3f8f25956bae4a27aa50ad92bac53cf29f8ded74262a49d310489bd7b2520235e4aa3484849ae7590965927a7cf5ca206234895da1c75a4e496071311aa311b217ac5c2ee1244ccb99a4e2ecd722685c9c5e833c4d5b0392841976c5050aee7aa518a8d0bb24626bd11a5eb5c6b8659ac8784a26ad8a93928c9094689c9c6086d8aa1255e26bb11a44d5a60c0deb1f08ba06914057a42450c4dfa24e8bc05ca1638bc944962e57cac8bb958af7)
(k 8 12 0x1090bb90ab48fa2e83a12c50cb1ef4d8f9073dd2f8d87d274bd07d659d75d2b47bd362f3112f3de3630e2f01242979274263e17b2f808bb4045d9271f602bd216ad89c544d913318f79486f8b8eb057a66431356875b1452c5c7b8ad89d7d3a2bc449273eb0c42d27578ad1f5d72f0c38ba06f7a689b1eea514ad10bb93a4220cbb899ee891ee57a26225d648475a072f44c80a06f74d9f57b2524e176998f8bb8b85da131f0bb8fc0c4957717908579d632e52454eb49d330b0ad3952b75c5c65c0e5e1333924e81a0d012ec26451368cb31ab626f5))))))))))
(br 97
(br 131
(br 98
(k 8 13 0xa1152c909b7b91628576d711b399162544aa26a15da3c474fb908b582921414e627f051239ea0aa120ab5458919c4485f691a5490ad486a421c4859ea0a4f52ac95d8f113d54a848db244750ab57ba7c2567e25513326664848ebdc8ec4c9520ad7458672267508564a54d74d84fc1527859292da9ec85277d8753249f0c9909378ea3ef765921242509c452a3a7ec4c1f691a0a5d9e891c261a213237ea55769712725d1e1760eb4547543230971be728ec14a28971be7246d234f85ec8d76f126e9f843cf5769cbece250494bc45296a246754b86750ce44bc74508a125e0a48d1b78a7d96af)
(br 126
(k 8 13 0x7521c3a9bc5d893c251f41842d0e5d1ee7537a54658bb24f0b41a94434ea2854a22c93aed3327e93c2d2a9714a8686597685688bb1224f9768721a754a85d9964aa5cc7025597334b845d7dee639bc1d4872652aaf14a3dcbb21c994aa7d432311b13a57c9e1a48da22a435e4a9d9e86f20c20cfb0d28aa1588af2845e94b31152528af35d3b2589bc491857bc49ca669fac5063c49129431eb6b13788fa0c3c53a589bcd738848dee5d8b157a0c2963e2ec9f91a5c27cd7388a7294af4889ed5491ce5626f4a91d2268ea36932364192e9ea942ab3f8e9338f9558d9bc28a9f2ee7b23508c746cbb2668325c46e5a4951d9f9bca2c8da305)
(br 130
(k 8 13 0x13d4e3ed1e2153f1b11e4fa2c9710a2469f2be4fc6c6b93e37cfd1627c5e9bc5e94a8b2744f9aef10a548d3e857b88f21a852f4a514aa163899c7cc9202a50913248f19c719f93d43501999bd2e27c57d234fa1464a3d769b12e0c95398f251065d9930d18f012f828506c712232d92978f865a0ca15786491238c944999291c35012853ea913e07196aaaa125a94c352e10190a5a9c89ca5b2347d3f5724294cfd5e4e54547d3710d509a33f638af0c9286b29f14553d5e53d3f2327e27cafa79be370b)
(k 8 14 0x8d9764c8c6a132448d37509929b07d9e2af4388ea8449cea4bcb4639094b95efb085b1d1ec915ef1588973244286f0a737d7e4af17b8a915f0b22e5489f0e27526c0e309a3aee8616260cfd2785a5c968a999a4e2a50b49d432315223e4e4a5274b8970e24fcbe22e71479944795293a857642c4b8de50c9d5efb1522168f939ee26ccb42d2e26ca911f275db252b0d0a949d5e4952d0d792c858e0f32548454860995372d0835791f275d8d115e2bd0e19485589ef0d78af47d90d474bb4051e25449d3147ac49393e24289ce52757c94938972bd630d8584fa2c47aec5892a3063a3049586a5c3063a23a854fbdd36197314047bc347ba7d52b5))))
(br 123
(br 101
(k 8 12 0xc58287e98b1d18a5ac36be6f1057e90d5494123b0562abc192c53f6820bf98b943f95ec59b91d192c578c4c378fe18b375785395e3f98c829e2770de829e2475015a9ca64a2ebe152771fa2d4fd395528b5fc6c24497998c62d4a9106af15658d527f19272a1c20ac529592505054b5ca545331cb4127a999ca8ec147ecb49e97a9c7c25d5225d8a105395524cd391cb414158a978f85a93d4c52d72aa57f17)
(br 126
(k 7 11 0x254c5444338f617ed755c4c92a631b10d5095b55886a5e662ac0d74a9ca97b59ee3e1bc4e92a50898b949f54afe372d13624a4a98a8b5f82fd1713508952844e4e5474a62625fc7489a62e53db1556244b128ea90c513ae55fcc6372309134468d145793e48a3b2591859a451d8d89726c35d2a1c58a52542ab13e72c6e3f05)
(k 8 14 0x5042a5ca1fca0a7d8b230a3a46bd246a0b1552bf10d405525064eb51438b8af97caf27e6642462c76470516a2d62645d1d35e0a49d430cab586bc42a493abc54a7d6a3145793e62942734e4a98284c63a869fc86abc98a1a9f788f123a86c9c4060a86aa48e8a94fb157e13eb5324929258e84e6be7f27c4f9be1af1122509a20de9f4764a1dc3f96c6f86c150b1b26a4a935215e22ac99529230ab9bb252d1925f9f449c96aa5572513748c7b5597f017288f9ecf124a24a72d0d272a4f6bf5e84f89f3393d515571ee4604d4ea7c8f9ee82ab1565491d156d712e45a369f4cafc4f5524f84fcdd5612343aa4a523e91aacf6c90ab3f93d495372f53e1fc54afcf6f162c442866e284bd0af80b964612b254348e88e9fe47015a852c04e50b593a8626aa72d4958dc3592c1)))
(br 107
(k 8 12 0x12723ebb18e5dc144141e4febb9fa4efb11352bc478a4ebf17e18aab898f19990b22e9fbed8e18aab44c9fbed7642ca5216b1162f12fc96aac4e94a2ecad84ec26be7358bee4e8f02ad1f2d9392d4f455c754a11eab2fdca23ebb047cb58efb2fd7a156970bf5489555c9c505567d9e2bb62c4443562528b1296161ca5287f4aaec9b42e4627a89c548fa16f55092727418e2a1fe2ea50c74da2e85bd5924550d27e50896c2d62c704dc550d0ff179faec23d0b928a58a83cc04a6a54a52c5ca08f53a5447ac61b277db045d8bb5585d2967a25d7e31c50aee0a055a3e4f2d2fd05858294ab9fc142ed1e2764e116a913a2da9442aae7ef1033aa478a7516284ab93afe26fd)
(br 99
(k 8 12 0x8550c6cc1394fd1429d1111371b7daf4608c17288dbec7dbd53a0729c437a228992a02fb5ec8464976444c125a78a3e2e2f4e50e593a3c939ea49e1ac1445f61cab329c7a8f572a3c5294e434f51c51ec90858687da6e857aa8636324bd25a25a8f64bd409796a3deae5858a148cf17eac47e84754a7ab04fd50850b045293a8f64847af41c44c4eb0b9fbf5e3131528587dcfc9fad921424fe47d1742d1e1e4a10a8a6b3f53df62ec8bce6be8f1622f4e21be1a294a921ab17a9a21f64f8df3f47c3791d4fcdd42858d8d10919f627250a54fd3550c7dfb05)
(br 95
(br 126
(k 7 10 0x399527714739a1c46cee32d1b43abc6592b0b70b9fa5c09da0c4e5628e8f24a51d8a678590d0ea98a1a28e7d0b3af9c64a9d25643451e8349282a4a1b5f48a545095f95a3ac50a0d7d494a84ed7ca962b963727)
(k 8 15 0x8bcfceb10b3ed3a314bd558fb42d5e0c924d3a58cac5e96a1ca809935f1665ed1d174ebece6275d7270f18b88ac7d5e47dd6314b524c6296b3513a5e92b475015aabc9a867a3bae4e990e68aa8e17a5a94262c5438a4a3258af18b8b128424b475e98aaf216599251ca95a6ad421c7dd344950139af68e0b24b256599cebe21a72a4a738ba764e3d4c52f50d08bad4fe27d8b1510d85a6af122a629ea3d5623166a1ea58a2e2e20a62a1a7a9de3ea91015a98a4057a868bd2d4c58ec9d331b12d9388bc6c7889547c9d3a12d93a548ba3693a75ca47c45cfe859531b22a51d579292aeb089a3e1a4aa2a25675a651d2bd2d9290172c9d7a073a38a99b88f8bc6c4ad1d4c8ab0bda0abc78a751f2762c442a4fa50a16454b512d54b963e22aa925a5a8a972c7dd61ea86a2a95394b50b53943ebd66e2528b8baa636cb))
(br 139
(k 8 12 0x2627aa1aa90a13242c61a729eafb38b049f8f125cc95497c5e9ca8284a94a5754d4f52572b2452bc4428408c69513a2c27172c967a58bee4e8f1f693a862ac93a7efb4784ec34bd396222463d682ab09d55886a5576c914a3d6424abed823c44aa42c913242c16367f1056291e2acfb48c2d4afb25053c58a8f5d9d60e52947daf577432a448cfb324f15db16223ec508a13252a851e27d85ecdc5ebed0b2118a7d8a9315094c83fa54859e44764a7ab2443552a142c16362a428450c15528b0a562a5c3d5924f50d82bad969f)
(k 8 13 0x10d0952cd6a788677dc9492895bc62648c55bc4a60f1689423c58b1333bf45596a3f542142678590d17a677db041571321a2ae4a43455c95632d10d588fd89bc6164550d2b68588acf486d66bf257da3c4550d5096a2850e344a14945096b0d588b524a495fa86bc6271b0f2236c5508950bb42d2a9710946d2aa19689546c8da1caba5e0a2d4ab25c9aa4e2acfb8889748dfa53095828955a84f905434fd3b90e9550c6d320959a8ab4acfb9382ed2b2d7e94c4a96a1fa7721d431b60913111629115eaac49d0b5882ed2a52bf54242c1d52a85bf52e295253f5572d1761768725dfa8dc144b84ac6d2593bed1e4b4b5153318c518b054fcdc3f542829ca27c4faac9caa64fa858a871ca4150d3961621a95395522544f52a72cb450c15fa4cd5713f3713d394bb4123a1be564cc38cf53f0562a5d971f)))))))
(br 85
(br 139
(br 101
(k 7 9 0x21c8d2a4c51217a85fab6124ee5a18b09152504c962bd666a308f46862c24a0a0a64bd53e2445695246bd57f031de50505628e548847aa4a093b4760ac523a96bbd4af71ca21a9539427e12c543837a9c8ebbd4ad3)
(br 96
(k 8 12 0x4894a1e4872c4be378b5294b11c51f271d652a42435278990e7f0a152b4caf850a1a6f1fc8f938b3434a16988f2828724aa562bdc648c59c8ad8484b523a2c34568bd2b64f2508793947154884896a28c96a3d5b2505aa8aa396a470d17628e72c5758ad2ec15b4193c94344c52b5471511e1d693ab5472d5284e94a5698a47a5c648c949d2d47bac44d21a08a596aeca08bb96a8deaef17649c93a2aad1254064ee5488a19214b6aebb21662c0c47891d0c8f3f864a3c915d88151c9deabf)
(br 136
(k 8 11 0x1d6ef12d5d992122b15fc9c4f59228d7621293b24849ae3addebb212bf56c545191e2ecc934c2557f274883bd2abb7583254626696a3d7693a55af0d12a80846b5d5a27ca324a8f6488d28c40d1a2447f93ab57ee51463951e2fc28dde28d7e5051f13488339469f08742895272d151bbdd629c5688751bbc7ba3d4a22cbb214672b2899334b57693a3daebd10a3394647846c54568bb46cf6122b49289eab5dea31ee8f5285f8e5425153c51ebb34c4f9ca459278682167b334552746a8daec5)
(br 146
(k 8 13 0xd10954f94e6b869a9d4abb0f7528bb34daec52067ba4e1574ec0d277a8bb6bafc5393e5f8c506498a8777bac779411d652bc58a8b14e24e915faeca6192245f6a735d0b08b6bb14ce35c7a90e6b94abb0bf7a94b030fe7797f27a1ab42f454b2478b15ae44c39522bf938969932724e87072a5ac993bd45493f62872a5b5993b5d7615a5ea44a0a0a2b57ef5296062d4ac8e554854d2b2d77aec56882c2d3e12b2d77b24a0a0ac57584894abd282439413c54ac57ba3c23d7a11f410de8728278a958a0ad64bd43261669bad3e23a4754ad114a2a6eb2965abb127488ad345d62d4f752af454c56d048ea7337759413c54ac5778ef1cb1315a1bd7b2715a274ad4fbd57e192274ad5fc9c86aa4d3272938bf498952b49d6493952b15aea3)
(k 8 11 0xa5142295a2415370a169bbc49992d71a2a562c7449c939a6d7648d113ed35a882869bc5deeb0a925592d762c34105435a6d7648a50be57e3e4fb5d8a9d18a4048ab4493a55220ef3c50ac511f4fa55d64054abd1ca3954a0de8ea94b511e5eb964e22ac935e16047bdd7a3c52d5da44869167b8649a31f96badde1e2f7146459237bbac78a9447823e7f1321d1622c871e28f5d8851a4649c546d76290d1a264c544557649d7a24ee524e4252691c557e9109f51851bbe425d843ccc98c0d2764822e46bb40c91c9d7ef504dd7f159f92713f49b148e93f8ab254623cbf48d76d71154a8c53bd4624ed724eef9ea9686ad)))))
(br 123
(br 145
(k 7 10 0x315012025f86ba751d62889bbcbf26278b155b251ca56957628ad1573f90ec59280f71d628b356c961280b04405920858ec048e8a96bc957a0f66097f01153257281fcef52c74e51df255683dc743dcf4a28adabc958b1111f2ce4a24aad27aa160850c4d2711f92942af5f8496728e9824250e5312e3f8de47c9f4d8ef47d09439ed8afd)
(br 175
(k 8 13 0x2fc4cc441ddae5fbf45f9163fab4629922fca0b1462848c9d7ead92892c250d10d64c7c92c4d8249d1f1a7137e81fd8b250c52fe4a98c4c405254357a62ccc2f4c9569666294e2457f2717a12e4fccd8a4cc7e227b23a17e49d8afd18a2b57f258489f21c64b5caf1e264c7c64a727ea4b278692518a315ae57ccc4258a2fe6286a4b2717a4a8fd2958a315331f8885688b8689942499a2d8b1108b34d41629415fbf4569ae394d75fc9626a3084c3425d371d27a3164a80a1aaf998c54950d4c45698a5296a2b4c51227f2fe071d0b5314a58e89b24a874b55a31593098f89993d034044ce1ac907ed753398992e50b5a8886afd014968a40c7799c7626cb)
(br 157
(k 8 14 0x2b48695ac923ea095a505054cb142029b2951e1469d3946ba5a3bcd778ab57e13e5697ea31de49880922d349cde4054a8f5e827d5a51a0737272818a390c1489d04578816b94af162c94969ca27d5a39592404549de282969eca330c9492a6ea75e835d53411aef10f1929254f6826127a27d5a8ec243bc7f2fc8d9ba8235d3e9962c44568d747e4a868b7a131d49427e229292b27e133721288d048e8812c2612a63f0562bf4479424758a2228ea4b0117e494b2ad1252d55b1f284ab946c59b8e522284b1682c10e53f5225290d1fd5e1e2a0c7cef12d9a8e531622af1de4792d4055ea52b8e50f1bdab4633bc3bd5a7291f7ea443f5424050d5a8fd4a9414ad8aaf12d4063a34e268fa94de282829e31f1fa6993c84bbd0ecb)
(k 8 11 0x11d4349a90d939dead12a8691d14f273bd5abd1278689915af150626c5113729095691d8084e683134258a4752b0f647c9e1ac115e29462a1aaf8e8c54dc57cac4b5de4158b1f848e5434c589b2c0d737b163a25ad786850a626098a992621bd8b41898a52b424ca55095ac124e1378eabca0a6ed73791d52b1612fd095489ae5794a2b4d77e9014c5ca2bc8fb5d8a4844c51d4ca13370a9a795f3311e7795f2721223b0962856a65e2316831f2b898c4c57ccc80a1a62c9c7e87eb5d8a1fac584c7d0f11))))
(br 107
(br 126
(k 7 11 0x13f20a47abc428de47b4c93823d02854267ec52be57aec117359f84d5091dd475f93afc19c9f6985058a68abcbf93c2c10e3cb45091a2f113f056292520ad120a3c50533b14bf5781a24fcdcf1888f152b154642437a4a28cbf255322b4c5255a2f10d1426a72d1426881be7696b450944c15771f)
(br 136
(k 7 10 0x2fc62abc2f4c5579235da174f10b28313478c53455e0a362abcae0ad3153231546bf03255b354950d89a3ebf2709128c9f568a36285d95ebd0892548d57b14c213f250975691d4f51ac5848ad2fc254bf5d87727d46c54c821d5a629094aaecaf04391b3762a8da31f)
(k 8 12 0x68c342bf2786bec868af2ef3f6293b1310d62c7c2ec28e7ec57da3e1f7271a31f86872c9c117410f6d19fb16261a2eb8591f17efb1765385da547968c8c1925fc55277d8c98f88f93e5fbac8f97ebb91c250ba1ab420a89a94578678fa1a955d8a949c84a4f0d0a9758eb93a757e4fc89a0a8f97eeb091cfcbe3790949d215faec4fb4d8a2f4c90bd388d364c4c69c2c324b12fe1a21b5f898b12fc68af6172747862c4d0b12119247a47139f82467a7b1668727e3e3c5275fbac2c47d9c66a1169923d8a0f644d1f5f93aed5a18b37082a82c5a9abf1322a86856c4ea61930d15a3261b13afc9caf84f95abf15ac93890d5493915378c34771929f62c7d4725)))
(br 119
(br 147
(k 8 13 0x6f3264b0d44416aa08b596b0468bf62a29c1bd46b5868c529c28d4a5790ed188d9c849a25d84b90e535685698a5360888982a725a69c945d99262c24f622a7ed044950f2d47886ad488b448e92223c775295e294de2b4c543c948e8d1569770951d642ecf6324eb24a7e9927aaed1e2f4fd16aad4e54609d9ca8de31324a24b2d868d325a8f087629925f8c53252e4b576ad16a86b04434ad6098a12b2d5dbf61225c8495e9090d5895c2b4a63161253896ab5a28788cec56d8a43622435fa304d116c4c9a221d5a43582eba183ad7a648eb60a9c6298269a64f723)
(k 8 15 0x444fd04bcb6228aa948abd44b862c44c13f4484954bb2da629d770912a689fa608c16283450988d5d1e48484a2b3755d96af14622a3f48f28ccb8e8c5304cb84d4c6091e65ced5e14a7aa121ea6292a8f57a5d761a205568ce547151922868760c2468c443066f3b75c7c052d0d2ead3f63a5791110e7b1fa12a9721e2a10f15b7b2da622a9290d0a75e8976297f15a1ab486b044385391568d9cf60c1539a367a1c45d7231093052e424f521d46163570878fa6ea308d4347a96a52cb6aecb578b3a1c2b58a971418f8ad28e5a2f4c992d5c455252355a2b539495473775c2c9dabe2575f53c918fd9ddbda628b114e5d61ec85a3ca31d647c94434c54b94efd9f8d31dcaa851c95e2a0ddc2227ea4af10f152ced76494a099339758a56995c86a2a34cbb928d30a752aedfa4c52b8890d4445d9a72564d7eaf13))
(br 143
(br 87
(k 8 16 0x224951a2bd034a766a27495378f152b142557e24e54aecb50ea8e8a0d4c9627287344b547502c524ebd0d15e98aa54789f2fc2964ebd13e13e9d254de4754ac551c944352524ed15e82fe128d0d19c868cde3a3b89527484a353ea362c445289f0cf092652a42484a4a9d15592a12955f88284a9bd63255e86728c414e249de3252aa48c4bc14e249ca548d43096293b48d771234886728c8f8e9252547897705acaf44e92a4153e28495339054789f51b15a2fd1222f4b58684dad5ea48c7ea954208747946a52d5a21464f51ea507741836d051e4e50ea12565d902424ee8d62b0486a427e84fcde2a25e3a1238abf44253ec50c53f6122342049ec58ecdc6890543468bf52a0c29f295094758a979985a94a295fa4ac9f62c26aecb)
(k 7 10 0x2ec4c95a4dd83032be408de25593271039b9153d41ec8faf90b54cc9564df2593a449ba1224ef52269b90d474aac5608ad21295888770a344cdc9dc9e4aeb182648b3568fd30464ab456a12cb8185ec4462b047dab5d62a4c510962c44c1212fd13581ab57687))
(br 147
(k 8 14 0x12abb3445097a688532266762bf45e8b52c6162ecc52f6267e85e98b1388a3c9291d43525688b510d9ca029512aac94a2949588b457a125436b30b27ea9c4d1d62a8c2d65a3d50d7d91313da0a5aa521689ad5a224289b943f626a55084e6274148c51bed8ac1089a2b413eca1c8d8248ca7247097e848c0d1314647a250d1462266e64c2e4a4547ac250d14e31613570913d88190264a449a9f6af479352047d89d84b2547252129aa46fd17a3ac86abd324c4c58494f11af8ad1d6c521285bd50d0914789123d1228ceb8689123c2f4ad23a1aa3af8910b323e028aa1aeb0c5435463951f13a989d314525411b522ad85c943390324a86d4d0b48d22fd37857c34c52f481aa6e517a23e1a4052523dca62c441d65dc96a63ad6639447c9606ad08d728849b472c0c819d6b35690962b0485a2615b0b9294e84bf50ebf)
(k 7 11 0x2135789a8c304fd508fd6285098afd85abc11325858c521250e2aad15a62b0646eb0914c95a304ad132f515b09a187aa74c54448aa423164a88ab4569ca7a892bad8ac13f4ce0ada0a4af51822b682112c592bac4451a27d5b09518ad39410f0b56c240ce3fa1d5a46bd59703)))))))
(br 79
(br 139
(br 107
(k 8 13 0x5ea2c5e98b031523ed055eb1c6489eb2481bed7a192bd628b124aa8a7b2f6988b0c524abd7dc0c5e96282b1e0e8518e34d7e27e5f9a7251257d92569b949ca7e81c157a142829035fa2c4864a1428b97b4d8a9917e4950531421662d753f92afe0675858b24f12170509dcfd0392afc4465a40e4afb63a3c11578b1437a6ec911a26e7da858a1f72f648a924af125ea1c557f3f459251e2c511549642c9098a6e92d0d16bf818bd25ec975896aa472d454326e7dc2c4de161bd377897e4fd3727f257d9ac286fb90937216c918af197850e7f155fa2d8ead07da34a96388a87da7f433fab41c5167da3427e7156aa5924fc56c0c4fd5b1520615b159fa349292d15a46cfdea2767dcfdcaa95f859cec59bac5897efb69820d926990322a81cfd7e8b1924fd7e5bda73b27e4e5032833f2964a1933f90bed8aa3)
(br 117
(k 8 13 0x92bbc2d4f185acc7a931236f5496162d442bd5de42c4bbbd5ac910633878cc491c3445952fb8d90b1e2ef599052550b12d4c5e2ef51af4469927d9111124a942395f72f4c8469bc5a9ca4451afb478a512e951a23ed2a8d0e244aa41a24aad65a2949578bbd46bb10d4944c50da2a2419e8a97b457a1a2509254352ab51a24aaf458a5e4960ab38d82556a5ed25310fb1f57a2233b20b474bd5759c9532139494ee4c4fa4352ab51314f4be778853b9064364a25f2d4f47dc944ec389233f9cc352abd25a4b52a2d662344959e81f57a5a92b3b86819252966ff3b0671befe778ef471392157a5296b5792acd46d321a7aa0a41423e7a98bd6be2144b5513c94a68a5d5a2947ab2410a3ebd592b11165099214a4acb52ead779212c4929ca4c5eac921b0554905435a6cb)
(br 122
(br 101
(k 7 11 0x8b0874858abb08d568c55d863ab65a97202a1863a070b588972355227648d2143aed8b050c59d82a52f3b1464ba1e6611d42ac4568ef58a2c5698aa307d58946a98d843ac4c58195f48c4ba474f0c5918c54bcec57d1a62a1d76c908d2a67648d214b57622aad0409f65aa963847aa49d90ebb8d8ad102a9125a188d98b2606bf)
(br 141
(k 8 12 0x2a477aa254962ad15a4554d4750a51acc8294610e8528d92c5045ab66e21451aa49ba2a549162a546ad648c507d64942a9828a92148a96212e42ad15262a8df6c70a3a6a3a0952d6be77a3e5a09292d1e4750a4951d4cd7e0a14982c349991892a5b05484234ee7319246a1df6bb11a6292d4aa022ec8b1cce20daa992832552c720250887818711d5528b11a7788f549cd5a48caba1c31498a34963148d43aed322ec549cc17d1a8598a54ced46bf)
(k 8 12 0x54c0c2fe163ed52c71de10ac954aec25e8b40d7e12a47ad57699080a3c96a06b3648571cc31677571214552d38b1c85a762170327685c5423592a92fcfd7e1f62556abb10b2eb249090358e16778409f552bf92a8c819330fb97c0c8593b81a8d9225b3b0791c62a549152a5164bcfc45851d06164c5257dc0d7e1422fc9729682969432a5933b2868b115979035f909143159b8bf11639cbe5b0b2424b51540d2192bed8ead)))
(br 132
(k 8 12 0x3445f9a6e51a31516d2ed1a2ed2a08559cdda30522a2fd378e84ccde0ac51466988591c34638e56496a48ca5246e523a2565a86ad5761924bacc43646bb62c1c9e8bf728bb45414abb648bb234a569cf58b1112e5a8b5629152172d1ca8ac8d8e4745ac349eb144f6231564881ad44ba06c509bced2e81a36e5039c6d4222c819e47388c557ead09e9f5a65d89d90ed38688582057f3d69a85ca42c9eb4d4a2fce51233262a72a1c85a955a12e51b24648c943aed8acb)
(br 82
(k 8 14 0x32d2334c1a6889f5466595b2d17a04e9bd46c5788429f71b40c3ee072f2c442d5a62a8d921627ba3c68a8d6a46ccb236b1a8da72507d88d96ab58e2857628496ab4a9658cb69b948a897a0a7b9a6bd92850aee7a40cf7125379f6c74784958e7d176891765ea5445616d1115a483ecb6622567a1f4ae9e2b392b4c34e223c5392da9ec462a5853982868c14c93c64ac551862a8c968c582b1c314de91843a34c5828a196aec9891550892ac4fa1475d22b3d62b4d964f46387db46162367f1f678a8d8b1518e31c3cc0d1b649e325025e16a36593124a3992551c2d8f2d56cec20ab328636518c956851aec28592cb0c93c537638a365ab51a25abb10a5255a589471b11b64bddde069518c250b24519970562931292a111b6898aa31253e842ac54262b2da71d)
(k 6 8 0x50aecbf2c459881c1482c6d255fa7446c819a6cb1a7255fb947791a3790d345e2146b31de8f64838a4aa328e995f87d43482946d124a8dacda6bd))))))
(br 145
(br 101
(k 8 13 0x848f577ab4829fa42482a958a2c5de8b10d116874855a1e250bf48b5887aab448ac5de3d4fd2a47a91543a2d7f1b23e314649231d0a17e9163f54ea521a19250c358a7ec260ebb04ca4a7d7a87aafc52ac5ded3042a355a2ed21628ad72862c14918e8c522a21d2ead8483e8fd50ac4509a646a1c628d1404fa42c8750c154ac702360a729faa1242ad25e9088d82b166e212bb0c53094172d5c4a98a0e243b14fd5089ec44fd4751a315571a31582cce3e434439331507ea8490a366f1b10d4a915528531f58a2727d265ead37790d314629faa12828d29f051ca2848d62846a1dfa82ccc235ca82a1643505628c51a2952c4929a3057ed5e0eaf20a8aa4a24b05456ae2948aa4a2bc974c9a2ad22a84b963e0bf54962f522aa508aabd0e1a3673388ab448b4bab5deeb)
(br 131
(k 8 14 0xbd35c4741fc718ec1592116a50fe255053389e9b5e8870b55ea6c1cac943a420c92d50a78cee0a7f25a86a3a828ad2d58a689cd671b1924757a21d1d26d66152bd0a59ea3a92b15aef71de7e90908b4b942fd12ed128a688a17ed5c4ed1ba090d496aead628b511aa91fa55e8af15eabc2aa8eaf45697ae517a8eb1642106ad3151b1927b15a5e8c557a2c3f4e5508a4ab4c546a6dee1256bc2c35e1aa91cafd5887b272a2abc7e9012853662c741c65a3ee72d782b1c428e50e546af4e2314fd4c93d4b4a9314fd17a9e9fa85528394fd3143151abda29c47e850bf68a99578c9142316421a292d7e0b1b8e91d0a1aa2712652b0d1624abf612bb)
(br 126
(k 7 11 0x414ad4f47b90563c94339de496ae26aaab4463c347bc963646cd13152518a95a7a92bdc33a36efa2abc142468f32f639ee142f70fa46d5a3c64a53b1d4b3118a4152f688d31a6b17788dcdd2563931237255f931495ef1d17622cd310539c6cbb5f92524b1f0ad314e5416168dcdd8e15b3149439afc4ad66d113b4aeae2fe8617f253db15ef09)
(br 86
(k 8 13 0x25ec510b338eb97af4868bd5786726eaf0c98e9eaa78d81e57aa775bbc2f63a27a8ea4abd314d18888ea4ac584bdc212c927ec54b8fb55c2358a5ecbd5e315253446492562c25ee25e8d1253eb25d6d71ae4584cc25ee116a905ad5c549dea77aa12738d833a36ef22284a4af728692b5c55c674596a22d5222e2b2f75afc98a3a4551d888b12fcf79286b925849ec8b2130bab81923cc26167db5c7ba6c1327291b09859f67b9cc8e8f784a2e8623a9b42e5e192a510a8aa2c8a9214bd9213d155091d3ca6e36c7)
(br 76
(k 8 14 0x10b1a7091af3d17a2eeae4258e0719fbadaf050c734cbb8493f04e9ead7549a75775afc1a6d70d350d7aeb0712ccae9f5a662c760a31612f70bb728579d64a97f1f11575bbc495d6495a672b5c8e86bb4e4af75e8bf1a6d723a68bdd8b110a185a1a34cf7988f731cd36b8f731c1253e88d2d602bd315ef5b1ef2b2ee3a216d37a8a12ec405258289faa5ea55e2abf22a778a94557e40492c15ee475051a7256baf5d72f1ea7582a51545bd51d9b898af44757aa70c52fdea2c4bf8ecddde274bd2130d0b13e87d4851a21a9b1a27d3160a2bd425fc758e31475af45f97a62c75ef1b)
(k 8 11 0x1a65ecdc6888ecbd7aa718a4745ac957af717a528a10c95ea6c82a9e3ac717e5d93a17e7d0d32a57f25405ca1ee35cf743b24bb202c75291d064cf51d7ba94d76288dbbcc71a6f70d37789b63cc47794e6390117e3cc95ef1d2deb3aae8f87d344a77782a64abf24ad37bbac1fdd67b925345a6d75e847566c931c8faec34dae212f759976c50d134c6894eeb77890a5e9b3158e20292c7424a7d69badee0f2c71caeb3dc759361373392933455a2d36baf50b11))))))
(br 133
(br 107
(k 8 12 0x1fa7d892bf60ac520e4c9f6bd0bd415920ad96c443dc951f24a8288b8acbd7eeb020e4abd828bd2b59224c4966e8b22a92a3d7f0311156915043a2c9b9cd5b2d5083e95b2522a90a4abd6488487b1ce5ab1485f64848fbf5071474ddf611eb137c960a48496c94444fd494f71f25a8a932116537ecdc2f4ad92a0a969fa15a8b8acbd7ec726a9b8a0aaa3cc868e2f4a3afd1e2432539449642c517a4ccde222543454792c14a3a6ebf7e9151a27287b21d8a34531434478e2214fb255ec44929a2599155f8a0a63250f242b457afd09ba63117e8c54c52590a665ed3)
(br 99
(k 8 12 0x7dcfc37cbc415421e250cbd8a92cdc97925378d131462c144c9a2a19b8c53450d07324cfb256984b525358e70723e83a221e64aa37d88acdd1f1bc96bec8a9154b60ad10c5379f61f4ad6481846f97a24589f5a72552cec9797a24aad2f66e2f5f61fa324d392cec3ee3e97a1c64925699f6bd52cc44b50524afb07b62afe3e1625fbf4e51967e9a292c1492a0a5fb143a94a629ca928bf8aab66f091469b865d065e0cb2e9153895b378d80e73756c24fb8f8b10a33ed5ac925ed307d9d87dab50ebf07d6597e2072f47c164af5)
(k 8 13 0x3c4fb4149289556ad48287da1d5a107053c4fb2763f5393c6b33751b147d9119b88375af4083abc149784b2c18a2d57a146ad65cde3612e5eb25d6242ad444314b19bc6c2f68e2b2b59ba8c969e2cb57bbc4de364953f0b11925aa8e763150e5e851cdc689966f82c6d4a0fb9c90d4167f1f273250fb5e8f168cb482854c166e3c50516a78a0ad137c6c5090d789418292513f7dc858a3c4fb5ed155f070974c840cd39bc951522a979d8c51039bc960a24b05489150ad9bc0cd34391525e92b4c0cf1506756c966f0308b34d52132670ad264519e4cf3b1966991526516879bc6dea24296d0c7aa4b1f0f5455325acbc414ad24299978a925a86bc6364362216a5e9848da8aa992d1dd6bf)))
(br 151
(br 125
(k 6 11 0x17a62c44698a91ce3615aa78184c95b2146c90a5a15269c957b1175afc5da0624b034fd4a266c557c1c998c50c52f516519d669c164222ca334d33868bd3144b57aeb09087d99c957a62b4e22d7)
(br 105
(k 8 12 0x3ac75c54146d716278c764a0bd4dc742c4c52d2bd92b5e1a262fd4348691d09bad89b9db5c10a7d6b966eb92af41371d35eb613d46a6c92aa676c588bdc0fb25888c51ca5e98b1198865a84c507d6384457a5a9f4c57bc963a32c2a596c77ac0c539d628e9bad4a715281a2a997a8628d1315fa314d18a9eb370fa3d5328721a2963a7aa9dde3f4d113268b141f43ea163b0d0bd3153614efd52cc46583da1aa99989b53bd58f1b)
(br 95
(k 7 13 0x8da068d050cdca78dbf4454a78dbbc4ed8e4d4c514e730ad535055a94e205354caa48089ba6487b0c563604c9acce63890cdcc751cec518b529d5a4d5331b031a9c31a1d162b58ecb81bd422b3b63b5c24a4ca7421e064cab4b59a85199656d047aa0a21e2a9926280ad51a4550522c8a92146d15415ea99202b504d6af031cb158fc95524445a93243c55deeb)
(br 155
(k 7 11 0x7ea2a83abc658d1485159da0ec720e18a28d4b3b051b1642d78289db2622284809e25aaf495a76c91425ab163af709b314c902b59325529eac79d8f565c0c3c5fa1fb0518f154b49a9fb31528c51925e98a6896aef07ea9542628a14db1e3a2030515a7e996a111650b143f4798a9e22b4c53f542d11a262ad55e142c70ad6394ec92d5eb1b)
(br 55
(k 8 14 0x46ceb1158db1c63b2c729fabb22a4960e3dd0796ad49a8b52b5363d5de35d8a15a9b18ef53ac5698ad7af90717623a8aab6be8d20e9b1eec51eeef16a2d5363ddde35d8a519d8629dea510383a6ceb1eed75eb247e95a3bd6a1eed76284960e86a2ac51ae63bf6760af35e1b351d6ef18efd4c89510757b1483bf48e9d6ef5e86bc5426dee6388dbdd5e18af76bc343ddaf07afbc483925638c57b82858f1b125838bd315ef3b57846da21ccbb80d441c5ee9b24a68bf4839eec58e8c77a9d631c121adac69b3f57a1f58af73adaf05)
(k 8 13 0xc583abc649e20c992cee3ec7197030f57787ac14c963c6c8d9165d90d41d963f50d455a21ae7a8e514e85176c58ea848d9d6235ae3148db1deb350fd928a75d8f51f58e24a873d59631cbb16130b14d1468bb3148f1768523e8eb2d42a58284951d56b1cbb14a75af4314cb3e8c72eccb4c8cb31cbb5391b1ae63c75a28d0cb63875a54a55d8d162a844955a22252ab58e14f112957a2bcd76291de22bca72025290d4055e758c58ebdc4944057a68c754b075a8ef207071d6d713647c7aa4b039d88b1f43d936a78db1d935f))))))
(br 157
(br 131
(k 8 13 0x1d4950fa689f6bd0fae518a5a9096483e946f17e95f1ee57bc61a0a5649e27d18e648cb2f5e26f0a14a94ad1176b59685a9a3371fa6f1fa968b52026f9ca960b1b2123c4fb998f7167aaa7ac93edca4244a96a62bc61a4e429547312673d7e818b7552d0499cf60b1f20617aa96398a1fa54a0c5e8a535dfa17b39629be0a166589062c4defd18e2bd96ad0ad63976a514a57b15e22a4ef07d2055ec55a88695a3fc6cc717b0317abb14a6baa43f976ef07352a1228daec564c9463a36315ee424d19696a0c584a8c779366ba06b12125abdd9211b92a6cfd31468a5c8698a92ce44064a2348168aee0b1d)
(br 143
(br 130
(k 7 11 0xbb0f6c73dc639ee8f15231e6618ad790830976c584a8c19d7e2be6e7b83eb247a8fa629a28d284495eabf63c6c1a23ea958e25454a94418de4bb148a897999378da355ecb18e123494c8973de661424aaecc5848bd17a831ee6b9be4a31cf735c6395f371bc5995e2bd7665a5da2fd)
(k 8 13 0x3dcfd0c784b2d1b0f746e6eb50cb1af2546e2a394554f5435158da34929378db161222a28deed7236a0bac3951a4f51d62c2622bf2367b86f2d428daf258a862984495d6394a0b15ee7d8888722265a5cc70c56588ab162225cc756d044b925639ef5f1467ba373784b24314961fcc551857ce5962bcbf266a33de4a2bc68bde360a36b94b258a82f5324de4a4dc9721d3d28da2af0a362b5c588d151b1dfa3142f4bf8a899cf58a7d05fc555a2f4832fd2a9913d5762a0faad0fac5909ef2588bc4628a363884b1e4a10990b1c63c542be2abd0a357b1622fb))
(br 123
(k 8 14 0x3f456c8428e1a7ec7435c8f28d3a528713f46f5e86b95e519bd8a2b428e1ac57896a05192dae9d146a51462d3014787b23dae86af42960a54b14b5698ad1aef12a42b48f15a5498aa36b8a1c14d30e651b1613035fc942f41f64ac57890d01ecfad723e4abd1039292554b15a6404629ae7d42472a9d92051b14bd2b5af254757f1116a3c486af482b1cc9378bd14ec914278b44509925ab166e0bd2d546494e64352554bad7f1b)
(br 119
(k 6 9 0xd3929fa23a9eb2cfd4b89ea5b253f577090c5788bf5d8a517ec56985fab4494d196af5d71105dc952109592a1ab1698732127a99d7e1cca91faf10c9338fd69ac47a96a62c842a4ce39afe6f1b)
(k 8 15 0x48434cc5849095687918b0951c946295a31547111a66282a4cead1a6990795aa4aa37a8791468d34c338e651b16131b24a7a95f86892a1a7a952435253ea8cb16987d29c3d54e2eda30d152628fa3fc960a42454a2af55f9050f5314a182aa41f55a629ea3160b159b905454908bd21490aa60a14709147059bc94588c5908ad31547117d8848c9a189b3389d42547250a59294226ca5568a54258a28c1ad7e90ab5eb1b81b1c18a64a86ad8a93f27f0d062a8e6f15928c518a63d8c4858ad33ac478c551cce22142ad3f47ec740f3437d87951c846497e698c92fe863c490b2420a90a7b4f5e962d33d9052fc6297ad3478bf27ec951c941e57a629e224a62c8592146c51154955a793957e23c7b69c4606d7)))))
(br 141
(k 8 13 0x212b53250524232e0a470fdaca42829bd373ec1a33782858b244e64b0516a6297a8289e3155f378e8b510d5d90d4958afb1378ea1a3164ac984c1c3d5091ca215ea7eac44258b219b89b42458bd5920a958bd5f624a80c75093d5a624a9bc745dc249b8de698a914e4da15f6f582b1c284c59ba7221a80a4b5f0b5599422d44da858b378e9d6f714e4c8fd928bb1768724a4960a2b66e738484952d3d916a920a4c8be43aec388a992a6e737a8733c4929258faa5d6bf)
(k 8 13 0x989ae4961234d312d7378ea2c82884a0b251255ec45a69b24a88bac1059bc258e2f4c515a6497e62c25ae0c50d31e64abd99b5e22fb1251a675c45ae34cbf2425f8d34297709062c25a61925fab4bd75c45de0a95f909699e21c4a9212579aec534e0b250bf84bf5ef2b1fa3d4f718a7aa0ad790888946699e282b5e3b0312a3a9ca3ed7a35ca9212c519278a0b3315235d8a1925a98b095dbee4a4b4af13762c243c50562b5e42314bd4fcf725a82aed038ec1c2fc9b32d8e25cbf3d42552e5fc25760629a2f1415fa65abcbb95839577073d407162cf52d445255dc25f6196f10d1569972d17e2fcfb92c2492a1224a72c259221a99495e27dc45d6314648fb63ab4212fb72a3b070d72ede235e0afd23a82b2e071f)))))))
(br 100
(br 67
(br 139
(br 101
(k 6 9 0xad15af51ca40cbb1764bafdea8d0953954e415621433d4c52552b4c12ef55681626093dd64bbd54aef0458f53ad0977a5d5ac5)
(br 81
(k 7 11 0x2cca1434c517753062cddae35ceb2ec6b94e4baf9fc4c4c57594a638294c569cecfb1a662badae49515414e53d54f2f0fe469526288a9ead7315d67d8c55dc7c3ec855e85dcc45d9277db1cbd46846bd442ab5522ed8a8f)
(k 8 13 0x8dacc5e9ca62aec5d87a98b4d4f45d87d52af566850e5236f55f88b46d4246c7591b77bd4bd59857c8db4e1a952f493b944590d8dbd54e12d50b1c3f9de69a9d4a0b34aafc4352a50d4aa75db043adae3adee2127ac6c7a878cde4aeb77849d4b2521211b3fd0d2f52c54a1a3622e5ef5638529cca1a5e5b3ec8a87d9fdeb1b24a8a877c6dea8b539150e62d9517dc9c3ed437ac0c1e5eb1b5fab43d54e455253d57e2fdf6414b37b8389253d5de0daf5549ccb312a5e91a0daf554afe360677a98aef7592546c72bec7110d3d6768d91b7da349294a24b1b7aaa58e314b112a3d4e546a9c7290d4a98a10b257aaa5768f)))
(br 151
(br 83
(k 6 11 0x81a2c3bc4da2d5b0d10349e4abd081c4e4a1a7130d392a8b2786a5440c8b899af1517a4e9a634cf76bc147d8699f52589b94445ca49d039292582a2aa522a4ecfb938cb819032025555f86bbe36f5)
(k 8 13 0x1155fbac4c62286bdd0303390d3face368190740cef23683acda63d50d1037aab482a1a2943dab423cf6a97ac6d8e4450d236f535c22b1b26b035f8ad63c4d174f0ad3162215aeb31cd78a85fb14bd1ea18abf8aab62618f1b2027a98aa332c4552a7ab0418f158d8f581ab4de31488a0ee53d4fb410bb698cb7b90d15acb7788b1a645a6dae44cad15a4157b0117a4e85e9847d4d95b0d0a521ab1236ad37886a26a969bd58f331a6246eb20e45966d36b8bb24e4e8b322d5a13a8f116ad54bac658a188b3ebaccb56c0d7e2a4bb17a3ea6c529365dc0c939524d93b0fa5ea6da7136386598f331665f90d69c9c2f6222fe26eb77c943964e40c46c92c0d5aeb21a2cd0356c9d7e17b111114349e51ccdaefb))
(br 145
(k 7 12 0x15ac7182568ad939ae20aa7425ee494fb14aa725a86c260e7f10d8490722284badae7b925434c11367dab58f1f24e728a72a57a6288ac252712d929277d83992e6384916eb24a7a9523d4aac262a93c6d5a2b5272ec5092756bac8a90d93c6d8215aeb65afc8399626ca50d388a0e65b150d236f53e8f52668dc35161665fc6c5e91b59b4c5fbac89b1e4a24e8dc348d9ee93ab48dbd54eef)
(br 157
(br 119
(k 7 12 0x86b1ccb226609968da0e6f09b8891162846d8f338691329f1b7a9f41bce614a62c9e36758ad65886c9d7e44da60529f5831363c9412e955890759863a4ec132d1b7a886acd8a18b27236b30858d9ee47d2ecb26a49d1b7a893b064ac756c247b941939272f41cc95afc3413ebe93bd636a7)
(k 8 12 0x51c95133ec3e95f37c6c3ed5a7a8b32b64a3ee1a1832521afb47c9c99a428a8a7c960623e26d711baf91118f1b09ecba790d1055398c4161ac747bdc4f64e236e54b6827d893c352d84881927539fe4a24b03103539671b14ebba78a728c93a36b3212bb47c1c24b2759886c25762b5ee2cc30a8dae434284af9c62aad21a305ea0c14daf64a612220ff25569254e546fb0f5435828d85691360a6c8f929f58f1f1150cf2524ac181909212bb1258a88aab48d24ac584bae3e2a49d22a868c5849093ac33c0e4aad0bd0fa40e12ad9298a86c441d725569ca425ea86b064e0d639a4ead0c50c54795b27928c584acca089d2a64a84b1e36bf))
(k 5 8 0x44cfb32c63c6c8dc1c93869b1e368f1278dafc89a0eef)))))
(br 73
(br 139
(br 95
(k 7 11 0x3dc2764ac746c73035c849ce4e95868a1728951426d21642d1b3ee4e7d7ab04398e57bb2c46850a74bd23522254c5127868e61ce3665a35ea2747aa2a8d1272ca12c56ba8c456123151524b031253f947276b845c549746c4592e3f88e39c0c47a168d86d7dc9deaad)
(k 8 13 0x56982fb9395207d60a95a6a7142c71960c169a943e8ad529277aac54e1f6a3146eb14652b4c608a915a59214b151cfdae5f1963d460947270c152b4d4e1668528c80a4a869eac163869b05070c16384ab05a72f6b9bc34dee4dc4fd5a629a6314528599fab5f6a36b850b058e7f10535cc72d865bdc3eb1ceb4183d50553c6c82a36598a965bdc7a94a6ba8c4150d6b9253e83ec954a494c142c538fb1b7ab1c6bbaee60f58d87328cb12964ea70956087aa2b2751b5df68f13723e360fa8f12ead758f724a7ac6d4e698f734c5887bcc4b15a92156bad96ef))
(br 151
(k 8 12 0x35cbf1cac717e6b89d63c9432cd377ad47289b5a95aa70c72368fa7863c0c6b9a7079287d1eaad538ef5a8729eabf12786b5df74d10d7b88d9eecb1278d9d67bacdde304ad2cdae39454bd43ea4aa5638e544c2b4a39398ef518e24efb51b5d7e750eb7b881bd57e26c3ec4c80a4aa520629e36f563869c1c6998aa36bc1423a9b698d37b91b3dceb34dde26d4e5f89126c729034dd2d41515809271827d2264aa56387dc9cf73ac3797ec734daebd)
(br 163
(k 7 13 0x40cd325c44d96f72067b92740cf760a0ed724e49e36c70a92069b23ad35388290d7da8dae30453c6d8f3f2362371d425a617a82b4dae20b2516282c6c054cfe0a5ec94b68dc4d8e196699f452ad5097ba3c16af76594e4251123b076985ec458eef1097b9f624ac78585698265a2c92a8e261cc47c44ad226859f6c115a6297aa3938733c421a913d4ea5ec9e36bf)
(k 8 13 0x7f10d53d8234d1ed711e3dd1360b1c46e6e31dae7bafc49cc7928bf56996ef0d72f9de46d1f072363ecf543447947251ea86a4b1b93913272294a18a9519b90d4964f1b63893c9493890d3e06c16b91d43489a1b39226cb24ea7c6dee08f93c94cb26e3de4f1b7788d9033dd058ed4481b1431e7f2712e7b98e3dce62c51321af78dbbe0e6f09d2d5822764a2fd5a314b52745fab66a31c63c6c6b98f2525a92c1cde23c478c19fb1c478b341cded70eb5998eef24a488a312ead7a8ad6bafcea12589b1c0fa953f91ed71222b5aebf5e88da4ac735c92a266bc1e0b0b))))
(br 133
(br 55
(k 8 12 0x7ab1ccb17e63c6c96c1c09775acdde2cc65982a12743fab44352249deaa35f89b2fc40d5a83acdae16252a3c1628f52acc868a54348d7aa8c4be2a11f2f46dea162165828f92ab58f3b03d51eb1073478d725ef545ab58e0f596a1a9511ea510346dea25ec7529aead598a521a183497a9665088aa94a0bd55ac7518868a17ab04cb0fe45ab424e958684fd274ac34a0ab44565e65a35eaa35fc5c2cdae2364264a8f1074bd2552acd8e13b1b32c4ea8d7f05)
(k 8 12 0x59b5c4e95ac70fb56afc5f9ae63cbc699de47c8f6b8568fb47ac58e25cc735d7e3bc4b8be47b5c7a856c24fb9db1c6b8d7568d76292546deabfa38d71eaa0b1c3d58e49daebf17e6b823e4a7d63cee5e75125639ae4957e2fc7ab1cd797c1477927146eb5f84965ea51f69b6388f26c69accbf6baf444da62d52e1d6b37784bd46f50a396a9489a1225cfb7aab58e26c4a84ac9d5ab36b851b146bab4969f692bd57e0ad6399697097255820fb529fc97568973ad1eb32262b58ea31ae6295a23ccb0fe4bab43a95a1ad1aa37aafe2e34cef14644cfb4db1c255664bd36d70eb568eb51afd7a57))
(br 139
(br 55
(k 8 16 0x3bd42bb09577acc538d7295670712e5d8a15f8869d67a92734dae95598f51ca929ea12afb338fb2ee5e0fe9524a7aa1a918dc9c7abbc21b0921ad74a94ad353b04235160f58da2d7e0ef97a946ba546b94a8b25d663ec46c7ad44fe46dde7353ab45d96614d2c5f6c127a58c944a9ef1b31c3052ab312539afcc625e3960e29636c72ed1a49cf71ef1b0b68d9d6b311b7aaedde2ed8a8f14a14f2f14f1b7a8ad18e5f88f29c39afe36f505da84a58e84a9ce124350789829c971b7a9d75f4688092f9ec542f5150e29548c34759f64f52d3ac86bee5e2bebf8dbd4254915389512a915fc964e29c8694a75a55a649ceb2958aa323a729ea14ef71d63aea697af82b4fa5853952a5d8a0e54884e626b53e93152a9da614a8b04aa7a58bacf752a3c1d6f75a8f55688eccd2d52a5ddecb)
(k 8 14 0xad45b1c2ee0e971271434597d820be8b56a9c177072b52f1f0a125c955d852cf505254f7598bb0f54b92ab310935cf54a89f8fb93cf4f752a9d821d6d731c4f54aa7569fc5086295aeb4a93d2b54a2843fa957615aeb18ad30f560aed2e048a561a4cd2746deac124e8dab54eef2ae25c7a9ae8ba190d24a729f4d712e50903177274abd5821eb03152f765afc4ba8214a8baf9f625c8da4efb4a87dc6e0a7b9273dc2b50d476be82c6c2e95a57cfa8b1253964efb588fb2c458a0b1b0a58dbdc589eeeb598a91caf70a53d553051253e8d645a363d492c9df6b1639052c458bac2627d2956a2a4a562bdd9625aa949c73054c958e7b9252b64e7d092ab58e93b5d7e8f))
(br 145
(k 8 12 0x2ec256127f10959bdc424fe29452af5057ba9c34c6087f5e8fb4255aeb4d8d35987b9fd4ed71ca4054a0a78e8a56bc1e0a26c294fea75e9074042fac4f712735c9b5ecbd5ac717a18b114b8eb26675a5d965982c64aa56384da5424a7d8988da6e3aad1074451b8ea9486a4e2c636f513652af54eef14254860a85ca6288a92735e1a9532c35d094ac44c63d44551b7acb4939968dc34ea3ae0a11648aa4a75e884a547a8e6a72127a9d68b1d65387a9a473848c521a753ea5d5abf)
(k 8 14 0x20eef3dc33afc59b5c729eac729c839ee5f9ae274ad6389b53c74639de29c7ab1c53b5ee6136ef31c6289b92b5ca737847c1cf735c7ab1da631445ab57e34cbf29c62851c9e1ad77dd34699de7b83bc9d7e09b56bd58e3144e88b56c9449e1afb6b8b5394d716a63a6c3f84dc6d8ef553d7c4b4e593976698b334dee26c7ba4eb321abb77886bec9b1ee69acdae2944954a6bab48fa0622c4d91e7d8dbd58e254ad2266ba2c7588b8988b869f4759ae1470d93bed7e7508ea6da65d8c514ab37b852aec7ba4eb3778a912a48a8d7e2a4a311649501478ef56a9434e4a77a6d8e1ee838892564e3dd2577a9451a06639de9b538bf1a6b31a63edd69b1eea76baf4698a528cb37b84dc1d4e226759dca75f84949b80a9426ca78dbd58e0b369c1c5384e98b217da8daf05))))))
(br 94
(br 73
(br 95
(k 8 11 0x63916b118e992367b916ad04cb1c598e95a72a8c458ad8da1c1f56212734d627d4c8fb40493a2624f3131e4a710ef929312c8e543525639f54640d2745445d413ee4ee556a447d9ee77a4e3dd2788892c7429cb237ab493c0636223271e2938c549e4a7ec4c3f4c5399e25052593c6e8e28ec74dc929468dc9e161e2c50f145bf456a02868c762c6c69bec9b90e21a914058f0b1018d8ad406167dc9e5eaf10349d621f6af0d392ac6222bcd33dc2bad392c9c1a6b192c0d3240c22e2685abdfa1f685abcf70e63f87dcbd5f2712245c0d5ad7)
(br 105
(k 7 14 0x2ca949b0eb26cfe24a80c751ef70878d88acbc244fa4a91d1e268ce58b177588ec1d1b4dbbc4d860c9472a4a893154ac7023a92c0e768bb04fd41cde3f80f74153725819f73b42d1e0b13ec947115b4ed0b92a3c1be0e7da6e5ed71254464e162ef24ac78d92741c12b013e868c9482c051e3458b1ba38a2c1c58b5c9286bc94fac7858265ae11e35cfb2563c2d1b1aefb08ed6d3631e1624ed77dc1e5eaf)
(br 125
(k 6 8 0x72a36529d62964ea71174be4e758829438a91749d3f92a3e06d7083a5f3f6b851c950742c435256b9ca4352580cbe4eaf)
(k 8 13 0x4dbdc7b9d6ef125938a37794a3bdd64d841d37250f74dc766ea722a1eeef928a33dc5892524a37c054660c9c8590b9c92f1be4f079690b45477a17250fa49c3ec2d82d104aa17276087d51c066eaf1ee28d0346c8dc1c26e3af73ad4e21a435232f06f8087148c6c314a99da3620e17075787d1070d4048eb158e106378f70de8ba170347c946389cc2d5f071ee2bd8a1c491928af68bf5af0511d7b88bc6cf72228dbadde10d75bbc7591e3addf1711b2947ba6e3a1371d2955b2f53853a2f0d13652b158e3bc88bdc86c9c7b8f777a6f1b05ac364e1be370710d9391d49cc518b1124efd8988b839378dd1c938d11a28383868c166f0b1fa9e8b58688aa3a9e8b586c9cfd688d16285b22646e4e6f56cbd5ef1))))
(br 67
(br 145
(k 8 15 0x10127280bbc7b91f09f2f75827cbda6d70ad8d8f17b85293940536ef09560a0e4bd394cb5da6b30eb97899828ad4544550d97a0f3346890a5a99c1da6bb089315525286f22678a648fbec89a2d5a4c44191a699ed4346c35da6262ad46cbd36c70829fe3646c56a2c97879234febb839017b8eb20af76b91b15a21aad78baddea71a63962211355553115444453975bbd5a6087bcedfa3bcad3048fa4e49ceb77c4468bf4ce11a69c2cfb0fb93aec6095aeb97892a1a22a8d416029930445549435e2454a4c355546ab6361f72711631576791fa85a6693a0c859f618b45458a2c9c5161afd315768d2162cd1b358d1166995db4e0eaf152539271473964aaf7e8eb24434e2a939154952f7583bdd7558dc04d74c822e2ac70fb39c9c93c6c7d94e4591b5492d3964e1f653d64318f27d149555329126e8b8abad5abf)
(br 82
(k 8 12 0x62aec839fad72445791b13247a6cdf0120e419aed11ae18a444cb1f23d8e15ac512d83a5f2722a93c2d5efb1073f52a2ed8a41da21bc8ba4e85933525de7909bbbe1646d438b86f1e65f151322bca73cbf55af10c16b8c13f428dee77c962611ed711ef73be223be3635c4951ec724e12c831ae0eaf858609273ae232522ad107da3d124b50568a44e5112bb25a85898bf53d1a32d0549f65b2588a268ab5e5e1665da644bd76c113962a8e2ed3)
(br 136
(k 8 14 0x9dabcbb09cc4d2daa8eb23e9babe2aad09da36af4cca70a775c5ebe2bd3329d172d85d9d71741c342ee261067d57b14639d61d72f26681a3dae22b1f25a99c1c8fc2d2f57bec28e2e3acc70714db5e5e4bc89c1cf70fb1f65ed74791325e26566eb23624a689d65e9b779271259391b77cec314d13ece23945db16261d75313248accc792cbd5ed322e4953249d0331c494e554b4c549e28190d8da2e26282a2c6c90892d1e8a3150d28f254064f0b0d397a3e2648f9384cace373b578ad1f696aa454b4c4793785869a648f9dc0dae21a92c9c4aa4b1f11f145aaa5b4792c2c1ca8b3ed2556840e825d24aaaa03154ccbdd6bf)
(br 163
(k 8 13 0x2eceb1663f54ed7176af08f5d90d639d66b84cc6d073f55e8d13340d1e35e3e47d0757a0c5d946838af8d8d74d83ddd72f1473941d8a44cd77e9bc2161faa3628fd56b1c2b4c563aee26146ef7590d11f9dc1c75c4ca7c6c56a6e2d890a5b0724ed141c2d5ef114e49492c9d8e2ed3340daefb18e41d0b44dae31c83b5cde3dd07216d71367b9ae4958f134784943164aa375c5c51832c9537137785d9d71318a80a4b1b2024c9a2584c728a4b92c2d5ed31d6938a92bc85a26d34b490bac4890ba0896c2cfb47c9e4a4b4af242eb1ca50447cb64b2756869a4f0b7e8435171321a9292d4955aeb25a808738694192c9e36bf)
(br 172
(br 139
(k 7 10 0x8f11e77bc4d311b56afc34cbf458d35d9f64bcef75d4c629062ede229ca37d8c128da618ead5fcec2ed1e51851bac51aee723c4fb97a0e2cc9d1065da9c7d92746d7e5dab47d8f15d9d6a39d9bc6093a1768f548789f68f3054e23c2467296a2af1236bf5685697610a71316730d4549c9d7051d677b4d464b)
(k 8 12 0x206d7236f71766bc7c5dc1c31cfa1fb1f15f0768bc45791b77b4c9291f49d1b56afc23e4a83bec41d76729ae31d0747d0615a7d11f57b45e22cca3236af6989392739636ad5f82be4e8fc9457c1df65d07eabe3e20b1f338f747c2fd5b2747857c9c415671f206f7518ef3dca4a0292c9e3615f390c557bc493bee0e6f0912b55e5d85d9caaf35df63ec6bbf48a8e58dab57e19c91166d720e89b945495ebb6988dab48390d3a91b43522729ae5db4c5191b338d115e954881ad5e44d8f3b1df1b56976f10ad5fa0e28c93ab55e6bbecdf2f))
(k 7 9 0x46d76a71f6ad28c23d0746d4e2fd5a44c72a72eb5192c758b32ecce3ed1e0d13147d9cbad4683d4c4d97675889bacbb698ad11362aede23ac5db5c5dc9df61ae75ccd132bf1b11549e025d8eb3ddaf5b318d726c6b9e269aecfb24a35cf782a2a608f751baea72f))))))
(br 133
(k 8 11 0x14ad33bc05f97b4d66d71464d8fb34c5692569cbd0552882a3c69cbdaec724e28e2662251e4b274892715a2a5164c8995a8ad28c48aa64b477584cb4c93ac46387f93ab5aebf0a544da6779ae116ad0a551bec97946d36394749c52cdc568b64be6ef11119092797bec1af2544d2f4c892c9d2f47848a032751b4d5e34c96a4aaf3acd70d36b9d623d5e2bc92bad47471a615251d1dd61f44968e4566e9957854b4c4cbad036bc457e57)
(br 139
(k 7 11 0xa7078b149cb4e76a308b56897a36ad5f8899dead5d88dafc3ed8e46d255fc9c49d7ed32365dbbd469104e5e20d19cd4d4769a8dde28cf111b789fc98a34919e2ef53bac1e2a73f878b1d8a3c4b328cbb778a331da6a50a724a49e5ebb7d88f41e0a20693ab57e2fc52aec255821019cc1448517254cacda6d7)
(br 145
(br 55
(k 8 14 0x202c11ae778d7698f73bcce3dc7bb4c6b9eec51663ad7eef3dc9423aacabcce2fcc70bf89bdcf6fd18e5d9663dc759ee305a6d74d8959f6a535c9b1aebb538d721a80a343acbb82905476035134c5dc9c2551aa8a4ec113f89aa23ee4ead20a62aaa2ee4a1775986bf55f2f1de25e589eeef5384154ea5638eb5f8495fb371a6c73dc4742cd2a2cd7f15809455661b2757c6c3154a5982cc9d2d4f17795f6bb4d3618e3fa947ba6d4e0994db4c9298a68939515e2fd2365255946cd61ac3895a837dc9d5f07)
(k 7 12 0x14a4da4eb315f51cee59bbc4c868a4a4f1fc278feeb34d3634d66d70d717d322b43dcbea5458a4a0235e4af741536c70f735c4551aad3f67e1aef7978f72beeb16a78a941ef1146b5cfe4547d14a435d6f177a9c458a92b43ec9993acd222a4315ee33a64939257bab4568ef928af9fca988a9dd62b493a65aebf))
(k 8 12 0x51afc7d9a66383c4fa7dc9d7e91049d22a35fbac49df624ead5f8b3275a6d70bf15aef518bb15ac71466388aa4aa393afd223bcf71058095a3bccea74d851afdd63dceb24ebf3ec58966d36b9bc6388ea6d4e35df63dc4da3c4db1c0859293d36d76991b34d272ae63886a652593a4493b5c549621cd46eb5fc446b98e53880a9c62b1c7eb5cde1a280bdc80a0ea75a8a70991e55ac7788d77d8ef23af713a4289e5d966d71493bd8a0fb1d244d792b1da6a5))))))
(br 88
(br 139
(br 67
(k 8 12 0x24ec73c416c7325abb93afc3ec6bb4d8e0ca9923d7e48c939f63bde325568489aed31a6cb0ad939a6bf08f7d9e26988d34d7ebb4ac342b456cb44788d9bca556bed8e65847a36fb5d8c132c4e91a2a4eb1b206d707393a06ad2868d8c132c93ab65a46e46bb5fbd4093a728f7dab446d1a4e54d5688f1ea52ab65aa16384a95b231275688d47bed766985d9f68f0fb93ab57ee504bdae990de52a8c5488dc3492ce6168f638d12543d50d46a3d7621a92c6c489ae5da657e1a6a53d53914a69aed9705)
(br 73
(k 7 14 0xa735c13d14b2524a20ce59ebd50d93a9c23546d77db0496875a3e0acb1ea244d724ea539447bd65a7890d35c7aaa4729224e48f6bc2e0ac70758fab53940fb2560996a5539053943e942a5639de3045f6bb4c24a6099683474ad3e905394939caad48865b1d1b0c12b4e7031828d839ab5f7277a8a1b0492a3c2d87347c0c729ea3d616c734daebf)
(br 55
(k 8 15 0x1af056887db955a4161a46deac71053d4738dafc6baec8ea1a7a8f518e53c743d4e652aee0acb0c729ca312252aee5e2fca78d8729058e9aec783831d4b1d44ceb14e4b58ef565d7c0e527af54354efb6088f5d90d3d52548cf11ca7a8529ca8f92bed8e4bc53c6c3e925399228f5fc9c14a6b8f54bcb492925729257abecf1272728f5489396bc158e1ae48b1c3d4ad48a2d7f0b24a3c61a14e519f56a4954a197237abbc4f52a0a352c742154a6bc15a22444eb5c53946a5928c132c730cb2554e18e83519f46099625ac132d2a9135e1ad3)
(k 7 14 0x9122d8e2b4a51a65f4b87da44a50d360b5c3ecd760cfc0e53d4a593bed8216a52b05a634d965f53829576971822d4a569a9dde0b53d4a593b047d9a2b30a5788a582872a94829cad723625a6592bd5f6c707ad1ca582b2d1e2b430516658f749e56304cb8e95a7d0a963a062b64e25c9fa2cbe1ca5db045db2c93ab4e6f503ee4e7347b5d7e63))))
(br 133
(br 67
(k 7 12 0xd7046abe4669b0428484a4a95344929a2fd434f5578f177b2c6b8d7929a228469c94698ead17e8d311eaf244d786835e4b053edea3d44c9faa172899109a492f2d25e77c8c4963efb3c55ac72366586bc0e4a18247a748d9d62464e9535e1a28422ceb0d49489a4e49e4a84a55fa46c305d63064e2a637471d681b5dea3d4eb3c425d663d52563c9c78c0d5abf)
(br 55
(k 8 13 0x3bc4950d60996af10d49582d71ea4bd5a72b1c6b848c9d5abf1ea2fcaf5a9ca3d4cb2fc49522c720625d8ed75690731cd720e4b5ae1a6852458f590ad9296a1f6c77a8ad729745f8ad639256bcd6763f42fe4a17f256bab47d996638579f57ef50ad3d4a163b94579cab5a69441e2cb778969f6c126e24a68bf50d83b2d5e1eac16b8af28c970fb4792e651ea910d786b4d8e1970d2b44955efd08b47996f55f9d4254d132cd3578c134dae1f678c3469bf43ed5a2bcd750b958e2b431de23acd72bc9193c344895efd236818b393bd57e99020d3983b2d5e1ea24636699d6264cb57d1c3ad0346d3265cdd7e49468942a2abc7e9ca2447d9cc4c68a4b0924a65bd58e08f63c944b53963c1daf05)
(k 8 14 0x18205f97acda6d7127569ca23dae11f2712d47b5cea3ecd33c46982b64a7aa3df73b0978f9de3ed1e751ae990f535e3e4951f05a387a9af053c46bb4e5ec712e638eb3a8c7978b541469c4c56a0a9116aeb2367598e4b8a69447d9d49993bd68e34cc71eb2720a0ada3c25277aa5daebf1ae579de3f4939ea6bab57e35c7aabcef0ad929eabfa68c73bcaf0c792afc6b9de3d55e4948dbd57f4da38ef1eac71a2af1a6d70f54895a6bafe5e31cd71aebf1a635d275fd345789135d7e4516a2fcd77d9e25d1de34d5e24493bd469b5d7f471f6698f52b4d75fcbd322bc9bafc4345fc952272b1c5fa0e272c797b5e0a93)))
(br 145
(br 67
(k 8 14 0xd31d65994e0e546a555e12f6bc35a6c11a646ceb34dde3bc779a66110d3f52af1069a54a17ece55ecb1098f8d11f630499868cb212fd8f88d414688b2fd0d3234e24cc360e9557909212d1046c1c994ab94f50958393397c348392f7588d08d96b46aead6baec8da4a1a28d658a172872909aaa84508a13a90623576d17e8fd32c8324446aecaba5ed78684962646d1f84b944251a93c3492845a4b578985dc7e12fd24e89bbd5ac70ca1958246d2711ba791b9292784b045db2c5da652a46c698955db2e0a2baeb2ec4350975976c1176cb08d489771b7a8c1728d322ccb46c459258db94495094aaedfa212eb26e59c6c7d8fb425d6971ea3ee5a8d9fa1faa1c7e12bb1099a90946dea72c9d5abf)
(br 55
(br 130
(k 6 10 0x424f535c9b34c759ea31cbb469363ada72f17e2158f1b06bc346bb458e26d132bcd769c1c2ed7e2549b2341f51d83b4d5e0faa563b2c5797e09cc1d5ecb2fcc7508639f45fa564a29cc72bda2fd)
(k 8 14 0x46c339964c636fd0d152895868c718e57b2dfa31dcb0723665886b4e0e5544ae8ad1107a2c346397f317e9d429cc735e1a09160a9c5395ec78d8c134c459f66bb1e0e2bca715e84b1d964343055e2b57e2bd8f1b08b26da707137578af63b2cea1372517e63bf429cd731e1b2f11621a7ab04ad488a742c6c5794e63b2c5994e4b8b54dc1ca35f24a43582182af29cc77e8ef11ac76587ea1aaf31c49e1a235faa78d8a70a72cd82971fa304c6af11a4750d778831eca77eb1e0f3b0bf929823bcc7659278d893c342557e495ef097e82be5ab50ef999a693c34568af6598efd83ca4658f5978f734e4a2fcc713669c961234c49d8e5ac74639a6e5838bf31cd725e8d8c72be0e8d1ae9b0c799a3675bbc5da3625cc72be0f27868d3142bb15e1ecfac724e5dafdfa99))
(k 7 10 0x68a9c0d34d9094b93d8213f27c242fa6456b4576d71662b52e2b46895aa516653b5cbec712e3054e2958eef1421ca97568f749d2a1cd27117133e8ad254569274aacd22414b512ae510d396ba7d8e54d612ad75834e1a95394938fb14372c252ead6b835d2e5dcfc25612658ef60a5eeb28e53c6c5689721a8ea65828dc9deabf)))
(br 73
(br 151
(k 7 11 0x83b2c83b1c658f563cdc7791d7b94e494f5434d157ad47b8fd4358ef11ee579ae23af7659033446bcd4a924a68bf58f0524e1cb273455e434eb21b276bbec1fa72a0aa516a52c754e5785290d0cb92c14fa50c74e56384ac3483c15aed30d349df61faf149e2611a698a77e9cc4363af116a7dc9e36244829eb1d20ae510e488a721d1639ab606bf)
(k 8 13 0x539ae63cfc6b9e235df68f086b4d8e6896aaf1e23f486ad5a6ef10d7b8f18985a95af18d8f581afc8d9253f49cc6c8dcdd8e1214969f036b8bf0fb92c24305f70d10d5fc6e4e1fb37212254d786cb41f4ad43463b5e4af121a2550335e4b057b863bc47ea1ad37788dabccb10589a364163b5110d7d9a23958f2725a788d182bf4ef839bc818cb34dee6b91b6390731cd74795e18ef134dde35ce507393ab57e871fa77868abcef5a849d8f1b18e65bdc65c1e5a24a86b1de220693b5df60fd81a36839bc24a7d8da0eaf1078e9faef699271258492d86bdc1a725031b04e70d93bec72a4a7e8779fb551faf145c4c21ce6788f14b469bee4f1b5f8d3196f735c1532524afd32e2627e6f0fa529ea8f2be36c71fa7d845bf6261ccf18dafe0b47))
(br 67
(br 151
(k 8 13 0x86b1ccb07ec6d8e65cdc2955a2bcad6584ac3437ab576f11ae3dcaf658d7434d15d93b46ccb11a7e88d2a61a928d77a9a25b1ae2750d899ea43486c4d1a7e9bd8f050af35d76fb0d7929a24451b18e9c977137e895142c7728af1662bd2a912ec25ac14ab5e1ad311393a06177112631b0ad25577137e835e9e65a546bc960a13188a26ad2068dd3c81c94fb729130a9a79f71b1f7037a8fd4b42b5f72715224e54a55222557656c6e1abf)
(k 8 13 0x609966f1825da3c23c5693d96f7082aed1ed71e2829ee415af1f0fb34d2a0a13460f2d196f134dfa27295272a512abb8288398295285caaf092a8ccb26e2ce0a69c6cde226f141493bed1e3f4d14948288f32ceb0d5787ebc4fb1af058fb1c46dfa21ac77891b32c1ee268dbf5a6ef1326092746d2a21b1b0bb46d034ac960a31d0325abb24e89a06c132c235771b7a9ca47d1b3bc2561b271d65da360e6f549477c364e24a84c9d1b1cd1c93a068d9bc89a4e426362373781cd55a49d0318249d5a46d274ac34424a756b9622bf))
(k 7 12 0xd731c6b8f729d9624a6b92552ab58ef108eb2dee0929f63af73454e6b87e9a2a50ded710335d1e37bd58f0510d6bbec12b0d41d6609dc94d152acd8ed316a27ef1459a61a71324a3edcb2748851ce554c6c82b1d277a87899c89c9dd6494fb265aebf))))))
(br 139
(br 99
(k 8 13 0x32c8aab432e2a32c6590b51ab65a9711b7aa2a8e8cb898e508b5695d60c565e575159188d9ee5253797ab45265ec1216cb96a8424aa36b8a3629258e857e5ea1c751509dcbe4e1bc4590e7962c955af1062ce54346d5a0e654cb4e54782351e871012b61646925629bd46fb1ae11360996a106f51b463a728d71671d92828e4ad70939bc758ad30a8bd63634e4a2cc7d285320deb35199642c80aa51e474d72ec37a8c5db2c6ba3d8b05)
(k 8 13 0x82a3ca30a13450753b4c3c5053ed1e414d78587885b829f68f28c3dde250ab4fe0de991aea369acc23c1ee7978ab5660def123ad31e27d9a64e469c550ed751b144690e25477b1421cbe3fb5c2573d4758a976991b237231251cb3d9792efb09b98d6a3d48dc56461bdf67f08dc5646ef0fa2564bdaf3d8a8a18eb4d4ec10a35a877ab50e1ea519eeb5478eb3dcad1312863a72850c7582d35383049d9eead779a647491ab58a6f0d34b5de931a6468d39ea5a09bbae2a96bbd5a874bb2c107918857d9a64a899829fdae182d31ea848fb23aa11f6f56086bbc4fb569fd4e20c7aa5c6294e4a8c59eb4dde4bd05072bee5f2712f56923415968d34c5698218ac12b65ed7146315a624aad7892f304cb28e5aef378c5056bc4fb3f88a9e27dab4854693d69a9c3f8f14b50525a7f83946414fb09ed397b5d0ebb))
(br 133
(br 99
(br 130
(k 6 12 0x89b141bd02f528432dea237413f58a788cb509a34712547942495a2910fd4c996e524a838c5285fad70f58d86bc965b01)
(k 8 14 0x28268cbc2b67e3ed4612d56bc43eb4e5e571e2424d1495a61ca96a4b4725a9295df617ccb1a7253786995c929be2622a6f4b44546f3455af10753e95d5552d68847b5e4ad397cec489ca3ec77bc55a35ce514278ab6263f52d06f3455af118a509a2d397ca424a931be821aefd45542788e53f5230fad33c4f23949d3f5462b408b37ab62a2b5ca7ea847ebc43f8ded389a6415a539b92d1e22264b64b39395a6495f7274792544c14359658278b67d51cdd5e0ad96a5c305ea729237ea5aa13c451a2215b5992bee3e46c9bc545092f2d3c5de2b4d10629cac1272ada09a23f4e54c880b9444d5b153f646293413465aa1089d752d1a31556bc49898a7a87d1fa6bb141f596f5a0915688d792b4e5e87))
(k 8 15 0x20ad132c4b4fd414e547b4c16a51c6d96ef0a160996304cb898d32b445b04cb978b534d463144965a41df6c110737b2c3ecf12b8c1344c59386f83a8c2ba0f130d359927378b51259395c939bceb2f9d9070c5519966084b9e25749d5b131227287d9a68f142c132cea3ed5b2f9482b8df1322a116a16099669cbd321a63c4789a283518d1284f14bd5ac507d46a5a4bd0725f3723683a5f2d50b04918ef9692d69b2d0e20ed120e106f134546c5050bf52d8387d0ef41284d123e83142e54050ecb82abc69a0a0d122d5aaf6292f40c9da2622e5eaf18a7ab4d82d7))
(br 145
(br 67
(k 8 12 0x2bcd31ae1eeb30929e5e26892f41d1b3ad42af56b144289d4c8e57e9431ee779ec899154dcbc4688acdd013bd431b56b1c25ead5784cb143c65ead638991e28983ccbe22ad6b8809017298b3d4b44a98afd24a44501728913c5faad83aec7b9d63bd153f54e26c3e9a262a344da36a16381426b83cec12efd83a2c97bac2b50150c6d5e35c809257e8fd4955a3f48d62c1d7641cc720e8ab5c48bbda6c11763f66675862a5c7eabc8291a4148d6289898a97235fabb17614c6357b4e0e3143f5422b58a1cb053eabc18a69c56272f15a15ac523666212ad5dc7d8e34ceb1fa8a8a7c5602af107456668d8579434452f1575ab5decb)
(k 8 13 0xb3166ef11f5d9ee30480a0e698ad75b2dde970eb3dc69a5d8259844d05254fe995db5c3dd6a5d88e8958ab5c83a5ebb3f87a9fa3f542c177a9c29d1a3c8793a9014c8a715a167318ebbc474d75989dc45e325405ee0d7409e2c5166d123b0182b1c5795a2bdfa29c62a4e7eabd8211f60b5cc73dc6b8a77b90563c947b98efd3d85d98ead22ac10bb31d5a609d4638c75d8a70bb89b1e2a31c6baee029918e35cc74cc165e304405332f04065ec153966ef04cc760207d429faa13450182b1c29d824058ef78d8c134c1a71d3f582a708b6288b4ec9d98c4747dcf64e27aa17e86b62cdd82af0fb398a73d8a13147ba26ad45b1c1fb056383960b1b69ace0e25c3f4c54b8c53f55e69c1c20ead404d33ad2eef14e4555e22a7edbe26284c582b1d966f))
(br 151
(br 67
(k 8 15 0x1152031b56b1c47d0757880c6d8ec122acb0eb5691b1ca9922615f3b8a92d4e51522b418dab58e0af8aa36ad628819d713081ced8f1508ad3d396394f1b6091326ae518e57c559737101235963f4d7628454fd9d9971f18a7a8a980c6c65953136388d18e539ae5b0eb62a026f5dc144555a28dae2b44b5226b889bf47b8f249cb637c951556ced8e05b1bdfb25132495fa950dec50b646c7ec4cdead5dbc41af051ae93ab5762b4d762bec7a9fa44e0a2bc7a87d89b1e722cc7ab1d2228432e26c7728c109ea4af73ed8b11454454eb6098f136b89292d4498b0720e89b5d76d3)
(k 8 14 0x1a6b316a474c5828b541566444598eb23d8b1d69bdc5d9e22451d2eda6ef0c6789f62cccb2ee0aa71a622a89b4d8234c78913699f6a36285b11378a0a6f226d35db5c929de53915474ad23907454de24abb1273f64aad2d9013d42cda2809ea471ea68a025b1ea809be0a18a40da28dd24cb23aef0b31f63a3ddaf2569b1c11d6394ec19b8c7788a72bcc132d6a7d8b532cc122a4963ac7698cb31c639ef372d463bc4fb18e4299631cd760b4e5232c46d820fa475a2c19bb1c7b9de57ad46285b4dd8ef115e6bbec779ee305ae16a8f5788eb14f522a8eb448e9039dc958ed33a8a735c4062a454f746e3ac7196b518ef11aefb0d76096a5787ec4472c6d151a2629431d63b4d321a259bdc6898aaf18ad70628de69c760e8188eb44f5406361f4a91a2c589b1e0a93))
(br 73
(k 8 12 0x3dc77c445798e7bc6d130fb34d1e34cc77790744d1b578d33d4fd0af31e372db89d492a4e898fb18ed38da1c51883b4cfb9e88ead4f123ad37b865ad4f189a643bc92bde1224af78d87d8fd69c94698d3519ef1d838b518af189ca469966629ee6b9071a262c6d5e1971311e57c6d8f0512d3ed82629666592d1a665ad49288ea866e4748194147c95a6c17b8519a6c50a37d847c4451a071569b05ae0f728d6a69b443456a41ca37db04146fb939053c60ec557878b143dd2ecb236d37787ea3ac11ef2d20628e367bb4c8391d898f744e4af10fd898509a31d838a123ad18d85791ef1206d318a6f92c158f3b)
(k 8 11 0x97658f14157707115818bb898c520a96aee0e3ac8a9fa3f60abb8fb5c2784f968cb196fd34d8247c47dae6362bdc88a3620acb315ee414a12ec8d8f147878acd46c53048a9fa24ac51428d142fd82b2e3e25ae51530520a509825dbf41f73d1e32556b160eaf196838fd8da5a15ac57892744d1146da6ef0ad0f7569cafd8da5a24b1145492892a8dfb13788f708f92c0c244e5acc6c31552394fd08f6bc94fb136988ace423cd74b4adacc948aa5a2b64b117d8cb18afd18a50c6c11e7d789a2489766bc960ac7)))))))))))))
(br 100
(br 130
(br 91
(br 122
(br 62
(k 8 16 0x1fc7ba363ae4a80a14971d634c94aa28ca0289a4aeb9791b8f875c8d1f7baa434cbb8d89ccbdd648d19425017b87f3ac42522d325c5894e80bdd660d39ec6d1f20258bdd532b23e4b91f3dd662cc9b2a442d1b44cdaa115249566b19fb1c25d7631cbb8488ea033b2032b152cb7b91d1672d10936850932489cca959cf6365354513f091424b92f25eab9233d4953e54d45d717139638a12c5766989798f398d9452573f4a446d4248ce5ef0d22e4bca1c9566092d465e6724b0975939464a89632525242d2f9cc349c9595754258925a8c767e47c8d884cde328f9378b89fd464a9f081a8c7495a6e2ce4ab1125a8cbe9b03)
(k 8 15 0x1332f0814ca7cc312f8d9ee54861c8d1f09930e7e264c3a4c6d6609959c6c4f986f711ba4bae2f3d13d8da5642d2f9fa062569f29b038489fa7d2f04b4fd34848d78d8a8c6ca8bde5f3d8b89fa2ef11178da129492b9ca85866d236061cbe931b29261bdc29250a032f202d74c8a161cfd6630d8e12e4edee122b3285d73f15140889122b3a4c6e2e1499da5e2a2a4a467f17266071d08da5af109f30e5a2ee3b518b87bc35031764b85db0cdb175086d1662c32d8594d8e88d9c436d353f174889ca7c48acc8ec0c4e6364e5ef0d4cb145882fcfd0208f9f9b55220c8f1b43ad1e850daa91ee8d85b46cd79f8d73142fa3dd6818b817e7e811e240c749ca3a05f9fa04f1a69b60646d3f058cfd1e4c82fbdd2e71272891a67ba360ee1b67a5f9fa061ab5))
(br 117
(br 98
(k 7 11 0x9d24c4fd393bc2c478b2264910fa97274df1d1259fa161033f27292c5e3a4748ed244c93b210e64c9364853a811b65f0323a61a4a205214c884c5c2667f0b26e9fb0c2669226c36d86bb2f48acc4d93942c51cbe2e12f4da4481a764a1fcbf24a839bc5fc2c5f9214d8485032fcdd23206bfb089fa9244ea23337cbd32bd)
(br 94
(k 7 11 0x1ad039797e13e81a7e9127e9b6b827cc691598909051d166911174fa5f114484450a992064be7e9b13f38881cbd17a8903888bb90a7cfb2525e137332a899a4a9fac89b112b50d75467f2507f2a32f3596648442cfdae998e897a7e9926c7b9339095d1373317642953259fa7cfb01)
(k 8 12 0x8927aa111e30d1724278c951222f191ee90c048b890cbd3f45ebb253ea7c1957e4789eb0d422271925623e7f01494faa9212a483ec5e322244093f4dc409532fa89174be42889f64b0320234dee1f5ae2028f1012c67e7d5488e91d92a3c8912e548d72a3254f9f62e24a8924a7d81ad44be6e4860e1b49d266922b2852366f1f5091398e8cb4e9512442be7f3999709368b08df2f13b4bec284a7cfb179e8508849c48ba15233d151195222a291215431d11e32c8550a744e899a453e509362d4912f84dad442aa4a891741e7a91388a125c9b9b9f632e5)))
(br 128
(k 7 11 0x4f966176894fcb35ec6c908bb9fc1c20e97a657ac722e6392f5e84fd76bd13f4bd32c74d854b4c4ae5e8b8a925ebd9faec54a5c97b1cfb1307d548791f53e46c3e912f712b3ea5c25cfaa931d3ac311d8b9170e64fd155aa7cb30449fe2a2649b27d0a29e9f11f1739af6361664fc6c59a428acec4ecb45a8b52745ea163a16a3e90b1b4fcfda6d7)
(k 8 12 0x48c342467f190b31363ecfe3309081c7481a764a1a69130c29da68da06d70b22669fda48bce5131d2462748ba463abd1121773f46d861373f2b31b6bad61a17a9b0a35ea069122e16a48c6d3e16a7b81b5c4cc9d13346e1a914f89159b0d8af101ed07a8b967a4ad33157178c94941d4d514a6ccca4c6c8da765ece61a52481d4481a9286a2f39628959971912b4f92b59b16121ca63ccc31e6616663c765e31e475b0e59e92d51539868a122472ace92166e553c6c8689772b2d86f7))))
(br 131
(br 97
(k 8 12 0x7b5acfcbb14e628975abdc445534b94e2eceb25e2e23cbb3de1a9510b316365d8142859fc65d607d4d98ab507d2153662aee4211e25ce2b5132bb86a7c404978784fb149ba870118b3d3ec6698a678d88da7f1907da453e4bb15ee2432f21e9704aa7f19428e29f04ad0e92314669c4959fa3dd6b30952dac5908879ec97bee1a3dc9fa26aca74879eecd538afcfc4ac7c9f8e29b21b0b21e8fa2ecb242eb4b843636528679fd3c3e94232c7162d64eb4faa45092a15f9fa44952761a3349519a9d808a14947d8833ed9a3ed2b0d26627e5a1ee5f015489693a4ad247dcfe16474951064b922429333ed1ecd1ee7da7632c7)
(br 117
(k 7 10 0xe523a5a9f692823b3f47ace769309321d5210a5ab5d7a7292127290bec5469290c94478b5338fe9359cbc4949f9495aa4a6f59c2c2be9f9fcafa5e6f5991d2c4629fd2e15258aec96919a488ecfe4a2a32f0df3f4b52ab347c5ca491d4b6028c9199991516d97c844bc4f50b3f59977197d90b3341be16954f4245579ca662d4b32ee7f198b88baec9f87da5522b30e23eaa490a7e5492185af64a9f)
(br 107
(k 7 10 0x9f31cbd069bc52ab318e4f8d312af1405669919a13acd08da7e7e855e84ab4c48d3669acde32509e9fd6646d4642d8e216b369c5c1e30d1a6bd07f43d3f80accf612f3f0f13fc6c9d8e28c92162bdd3eb51ee4349f519a64348d9ee9f5a8d35e84fce53f09f9faf58efb)
(k 8 13 0x58aec315769f07d5daa413f178d84b602a39facc7b93f5184fe029f5daf4e5078c952a509331433f8cb1c47893538bb8b83da2ebb13f45d76a75e9ca1a66f2369342d8f131a62d6322cc9f6284dad414e7f8d8a4c6c5dcfcf7599374b53f25b4963a943dca331cbb5291b18e69c54bb4daf6031d0869139f9ed520a9465ee3f9ec4bcfe9b11b43a8d7a1ee7b07354c6c3e9329b4f88710ebd0c7171254d8891259dcfd2145e029f5d87129c0fa9f4dc949d851a7e3687892a6c1bd1e1466f539174bcee7f0108f8dbec7dbdd662cc3fa9c7da3c6f07f5394f43d362a44794f1912380a6e5e7b08f80880aa5193e8a92ed4213b929f44292354cfb014da7c4d84b9426f59c2d8ecd))))
(br 101
(br 123
(k 7 11 0x8c917464c54bc2458878c35035a91954823e2eb522eab4489590eab1528ec5d2ef505faa66622e5e2a642a54a98f8b5254c514f17232e54490d2a454a870f04fa99ca54c7c998f3174bb0c2c4c318658a562e5351d3d4c5819ca1ec8fb0c8092b163177aa3d52a50b1908b530dca08ec651eb511947ac62e43c9345c46d213f9335fb0d52eb)
(k 8 14 0xc3296021192a6668da3dea11b47602a51162952ec30a5968a528c14b0161a5e66214a98d8a58190112f3b1328c98a875dbd49ea4a10ab17a8a1142bb08ea3d0a4eac6321f5a6284929f552eb4fc5c295862244295222d622724d9dd772308b2156280a95ea07d528794aa12771763d562698a124a7d54c5dd627c4faec498f63d616b523a8494a2a2b52945462e5f2129b7aaac348a54f8a1485114a9ca1d4868f5629ca7128450a4288a549693a729f552c34b886a6c8a94a1f43ec3647134240faa94e92a72b0c5352a5290345cfa1525a92af12c61af553c3c1f62684845aa4f115297254e56182329aac5161170f13f1b549772312a2068b9f552977a83e87d4f986a9162395424ea1c1f5524d4a94f895a869761c3c2c50e284a961cddd6bf))
(br 136
(br 97
(k 8 12 0x8db5c56e371709787a2eeb2863ad522a4719abdc6382a53a66c3de210f0f1579ac5dd72508f4cc47c6e2e6b98e53c4a99b351674314f8d8972a63e3ee5e7b7bc3445c4b9774321e9b22e3ae1e2cc977bcd52a21e7b98ea74e847c5cc726c6b9ee878f718f0f3d9170951b4ff0f47cd54a31c9a98f0f2669190d4d65ef713a3e94a9954c0445cc799a3613347c5dd612f1f19a4a8c729d3a31d4b2f13e27e5e224bf999170ebaba7d1f41a15ef1921e5f88da95ae2a5214d50d152599edeec5)
(br 79
(k 8 11 0x808bb4491e2547db1547170fb62bdc8c8f7868479370f0a79dbdc4e91e429531780b347ba4a25a9ebdd8b090912661a808869c48d9fc8da6d2a2547b9a6b35285462e7dc6c8ca2b03119ae93d4d5f6f75e88aa54892447baac8d9a67baf58ad717a405528c89ac6d014942f5f72f6b901023c3ba66a743ab8bb264b32a22f4a934e427da3c961e4d4999339ac047d8bf39667197b87f0cd2f66a5485ea247d69c947d8fa6b966255462747128a4ea54239067d47c662eeb)
(br 61
(k 7 12 0x4aa12c71d63ae4a31ceb80c3c62891c059a166c58488caac9ea32bf75bdc2f43fa9c8facc63a1a3ed2ab19d887d4c4aac4a710187a36699eeb39191f17a86c8c8fcec3dd7e8fd1d56d716610154b341dd4617a71254459f4a89ca7754bad7e23280a1acd53829e1a9290d24aa980b358e43462a5452b1c638c753af4878669c4d37bacdaf2f)
(k 8 14 0x5994e3357e991665f83dd664058ea5479a435cb35f8954b8a5276b33ad1eb11521e236a55662a43ae2eb34791f19a4e98b17518c71765f84d92aa563c4c2029b6391917b014354e5f90d1ef1914a54c0566cd04daf54a46d0f07134d16f759b5c12b1917b015984961e495a6b36b84cacc2f4e24a8faa95fbae5e4246ba1eeb45c0faf1335672519a40dae35dee3dc47c5dd71916647c356287092c3c8f598b35f8d73dc59c5c31ceb8ba3c80a12295ae20292acdd70f10f3dd6633444b5d46bfa98f711e5fa1e75d1c4f61e5f91912566acceb47c5d620bd6b854c058ea50f7669aeb30d73360315119598b32f5aeeb97a4c6b8e57b90987847b5c35dee75afc84c3e8e254438fef709587b5c75afc8f8d73ad7ea310187875ccd1f7b8d7334464c57ba948cbae2e8fa990935c11ef78c88f86b3419b178cbad62ab))))
(br 81
(br 151
(k 8 13 0x1e2953144054b1d112cd11931522f50d35995b7dbac2cdea10346d66871bd9aa707b89853cfc9facdea14e4edf73f11640d3f499194fa248bc5485a4a7d8509be2eb366850b3433516494fb3b9ec929f69f75afc6288eb15015281530d5aa9c892947d94e3ed3e22c86bed0eb37a9172645ebec9f1ea18b179e89523cb310ec58cb4dd6f7085c050d668bf29c957a866c062a23a4abd4a48b19294e42e02cd598549361529159bd4379e2952164d91e1bd670152b1c3ad62202a523675b356619afb0f746e9a202b52c480bec62afe7f0d0bf34e362b6d37bacc539a65fb1cf61ee7dc342c67e75c5c52b1d2645cb5112fb0bf3ed2a46ceb3ed6a7116623c9521a715ab4c7b9178d9217db153ed7)
(br 139
(k 8 11 0x267014f4c51bc7aa1a698d3315271d1a638ac4478cd3d57f0b08f2cdea23c69ace022cce2294cd2fcbb44859926449c47594a6b9fc4f5d66bb4d2a294871ea8ea246ba127162a7c62a264648eb154a14f0d4659a18b3d465d62321dc55a558a690d355c748c94238ac5ae35c4e94a66a1a8913d7590d4f49eb4dae9523a6bb153f3917e3d4cd4f82553ed72a24f51d8d9e242e5af50c7428464cab1438892453ecd598699bc9516285a3c8e962d70953152258a02254a934c9db15e29f5293f23a8f090a55f6244d35991934dae4644756a7119aa947a7dd725)
(k 7 11 0x9f89f59d1c974899a46c75aac1133b8da7c4ca1221296aa2eb92c2e6ebf23e0f652c6d2624afb47c3891e4ac6d3e42419afb9fce52585b1c6391f59892c4c5fc0d2647d560b53ee328e89fcee4b0347c2d4e212a7b6998a2fcd3314992068a94a47ad6771b4fb5c7aa423d4eb8c9191165e93ec58e863cec1c4c56b9d6294b59da7e36f7)))
(br 76
(br 151
(br 99
(k 6 11 0x35ca528452c9403e99aa7389ecb3b0a4226aa72a5e30d1363e945275861235ea6d0b6ba3a12ac30615ea6c23e26a942d4b01)
(br 107
(k 7 13 0x215660bd8593662a7c7aacce62fc62bed171b0f62f53621685598a7101544f2b33983989b42c04f145c3c5e96627d8af708719c459bd7a1c49b0733890149536bd4f88b27d7e21e7326c2a30f486ba5ec2d66eb07a9d69f5a81f4fb7b9d69f5e8554953d2c29cbd566d3)
(k 8 11 0x11d0f14058619d3940566f50871de021de4aeb0a4bd4894558630cf5598a4bd478a423eea22cda72575c5c7584aa948088762aa4629529f618a91ec5498a34d017a9012a490b14d375a1c2458a1f6f53ada69f59bdc16e063991b5483ea1a7db0cfe3eca95d87d2cda61fcd324a86a6c4066a4dc4c5483ea7ca94d9a6f587880a9478b347aacc3ecfe5482cdeb1b1ea66bee6ac37ba9c0cea940c3150e8b18abb8986713b01152f1618f11e30d242a16689ac6d2314e10b4954cfc5490187848d2606b37a8a12cc38a7c42d9a19a8b30d5230d662a53e772065e8fe2547d215524858a062d450154c8c9f9aa1dd6bf)))
(br 141
(br 79
(k 8 15 0x2f6165498a670f533c7c3acbf27a9baccc333886bd4eb135435ea84c8cc34387f2134710d4da124366b2353c3c12a86b0df630e02c70b37a8a9669d62445498e274cd9aa9d86f721a62a120549f43fa253a1f6869fd2aa724480c5480a7b57619254359a29c45976315224d54f232248598ab37a82f567490d359c95d7171162549d3ec39c8d4e17c9198c4a98b2b2023890d4a923629ec474e24ab4d6a2149189b9e9cc368b52163a22f019eb4d661cc2ace462a443152538d44759f7211233987d42c057ad7)
(k 7 10 0xbf31c2cdae63cec438f54254e2ccbf7b8a72fc26cd39eacdae4950d4058f23069acdae13701638f731d2623c69a9c29da66f18e938bc748b85250d37acdae1af0163c2c1ca7f256be12b352a43e9ca3ed0d4a9fe2e3144aaa4a714a54917539fdee10ab311645d0ea95f8909fc851cc8797e0be3fc5d4a8b0ce458e626e7ab36b89519a5da430d1f6a10a29fd0f54c058ec3))
(k 8 12 0x7d7a99af10b31f5eb010ee4fd2b47bac0f17a99abb4487340cbb34d663ec7d2cc54a3dd71713aab8cd9089f474c39f91d698a8c745d9f69f8183e91d44d3a27d9af114a4e9eb0187a9c3362e9987aaa4b30f5334ce9f243175d885b347aace061ea668b361bc61e27ca1a1c5993e438a91f4c52ccef4718631556212a8c2d673775afc809e23c6ae23e87b0c9f90f38b34f618701528475e280a9566c722e16652bc58e166f16986193f48cf629617011663d89522d5631c8b61bc61e2d4a503db4e7685ace0621ebd2fc43e1643c85a3e2eab0ce5f8d38e90f85acc4861695a2e45c5a97b239fa7dd6d7)))
(br 71
(br 146
(k 8 13 0x58952c746c12ac7a8c3d1713e2554e1f5522eca910f63b35633f21e2a30f1871b8b869c6ca8c3dae23285952b163a9445e36214a9878a96391f0a7a4c3c85b1c21f0b13f1ba8a3317488c718e42ca98bc6c1f6a210a4d336930f58acc2958e13f63b0c2968ed70f54f96254587178d8d7266a38c39fb1e12fb18e31e6627ed711d30cfe85953178d8a52ecd716a164810fe69a55662154a0f64f9f552f51668690a27ebd186c727d3618f6954b361f0115234dae2a58e1a69f8d8b313b9fb1e3e0bb4f8f5294cd55d1c1fc9b2a4f631d4b2f16626c4da958ec387861aaca727c3e9868e8711fd9ab313e6191d5587f314a98d87f186c52a61e1fc3eaa58ea58bbc416a26b013c4ee9f0bba7d2f9aa1e1e0405a6b59fa7dae216b52441764e9233f8ca1616a7112a54a46a2274a978a7e2eeb)
(br 139
(k 7 12 0x3ac1c4a966bec618a52c4eb30df695042bad62508fe1d6c3389533d071186a74487db356635cc314e8918666acde30d16a5889f31d4a31d522c4a938859c3459976549e32d10a388fe5d9533d4a85299b3507d13e6da6aa54ef50a99e9765f90935c1c692f54f852ac34925586c51661af154f9861271d27ac33f86694b2f22a7a94a9f54a1701)
(k 8 12 0x28f494043ea1261a1c3d4eb4253e6184256687a3afc4e5354f85467a2ce92f59787f0cd7acd586a713b3ad3e3d49a952cd2953b53866ad466bec3354e2a4cd5a8f53adf72f59bdc50cc561861ad458a3269986a7868a529d7a4353517a62afc4e68e26e5e15b75cbd479abec3ed7a0c361545015ab4d3ed721a8c8d7152a510d4667ec37d8b10faa9152951761f55209338ac43eaa59a186a109f539f6a936cfc7d98630d4e3ed2ab311da48fb142c39c952a57a8cd13ea92321f4a754cbd0b10d97b0e02c7)))
(br 107
(k 8 13 0x21c7b50afc2c52a29516c314223af54045ea56d22c5011e230cfe21ca49eda6952323fa867ab307d0f14aad453e4697af4f625ebd4384f5e2b361a6c8e89166925476d213578c95090913f9a7179e9190f645c2d7e1f4a12544a98c7113d4ab4d621f480c5c4fe03255e8d309a9ec047126c369015e89f8f301909f427b35319361b4fe2c49fc05a6955a84aad43887d1b4c6255a6b10fa4a8e244af5f65240e26d47542f5050cf49da493536bec9abc5869f)
(k 8 13 0x1ca34d359eaccc3212728b361cdc495095989161a1c5d8eb30cbb4a85488ebb5088eda4fb0eb3d66b3d2031512a2564a42dea1eb519ea449e8cd47602bd0eb9e8eb92a02d359c5c2a49f5083ee9a3edd654a1c9f4a8afbec9345c9eb0c8b85ecbc52632cd0b1a4bd5f6524e529278cf586871d68b9863ac0c65fa4bd5f69f59bdc42e8e8b9ee4bd0e10e916188c8879ea55623ad3a42cc328e7b9ec819158b8cd59a1d4213d7ad1cf70eb3d51640cfa7da2e8726e4f5ee394b345d0ec354937176873dc3d68e471225e8c39b88b8bc2c618c35993522d473ddd617a8b9f9c44e9d64fcbb7aaa53ebf1520a93dbd53e494f517a1eca53e9f7014d81f74d58b0c2c4fa8f8da7dbd52a187231160bb25bd4cd4f9866d080aec9b4f831a7c9b61a95421f6f503fa55f6729eac31362849b7db341224dd25ea80c7566c7)))))))))
(br 136
(br 119
(br 98
(k 8 13 0xbf2ec1a72f3dc86afcf6b3176598b3132b77b8bd24e995fc741ee7b10e4583d9f52ead5f976116f734d5640cbb5bc4c2772d9e9271664fc0c4f90ed313ebb978d32ee2613b3da7c3d88745acccb1354753245aadeea50e53dd032ed6e5589ec5d3b1264fab44edee81adc5ba448596e731965b84f4e2ad55a1d2e10ecb1eeb71214faee0e21c475cabf3dc1ce3a394fa9927a0f7272ee5a9509f5f9ee42ce621e7ba152725d0ead59834d2e5dc4c56a3a2ae5af709f3981b55a1b6c6ab4b9635dcf54b09)
(br 114
(k 8 12 0x55bdc55c5c0f6f7afa1ea713717a43b4e062aaa789897a1c9f2dc4f91a4ec257e29c44acc2a48575addee7d0bf5496242859a44eb44cbf5e927166eb48475afc40d571344896c4c83967090ab9693aeb4a869bac16f5575c843047b53c4c276eb4f8eb5b8b384afcfb2524e759273ae5e4749d96eeb5f883aa493aad170528fa7b81a9e2627c8e9d6b32dc4756655a2c898cb52847aacb775c5c9c91d49e8246e8aa77bc642656646d4e1ed623dd651ec3dac5564c455d163a0f6bf2ec3d91e4caac40d82514a29269dc6d223042c9ecfaa78988dac5211824c87b53c4d370d)
(br 134
(k 7 12 0x32c43a9cab24abd13b9294e8b8a755a541330346d6e49d5624f255ec74539524948b26469a068da9d3a31c97123a2a2d5a40cc725c81a2d2a0a723cb7988a72dd129d1162ee2e53a55221824992e12ead458973dafc3048f46d163dcafa468b25cf6a712eb712d5baecfb1320629e3647d234bc91c8416e4bac67634e5f0318e1e4b153c6e3a22c63a6490a0657e36a725a7897655da62aec181c96269b)
(br 94
(k 8 12 0xa927c9513169976a50eb9ea62898bba7a6c166eb4a8b0ab54b170ad758759772f1ee9f52898a6c2fe62eb0ad6984d8f72f42d8e5da953240c25f0398a6c4be06878ab21e7b7ba954f35085498b74d8854f8d32ed4a4c5010b731e3693d542fcf775cd45d98e7ba953226c2b4f22ac9e9edeea553c745f84d9f56e25e89aec44d2f5dbae5a20eeb1d6bf8783d9762fdd72f93827eae5bbac2cd224d93734d4a2fdd63ac9b14a759e45bb044db4cfb2f2622dcfaa2c4e0725)
(k 8 15 0x23ccb24c498b13dd3e6323623c449edee1a645a4c36a7d634d09f3e89f5d89f23c84b1d660b193a068d9ee7b53cec4bc80bdd669908f25d03898a714f1914f017baac4be061a72f938528fb038990f49d0327a89a9463859558c785b0440d3665a77070734c95351c81cee0eb3848cb09383a2eb322eab16655a3c90a5e15cf1254a3a2d562caa0d1d3d4bd66871e283a5e2134741d1790a7c085a3d564221d52b709910a9f2a4fa3c49959afdd6125a69327b236b70bf92859afeab3b42c4068a57521aaa4a7d25e2748b25d6289842acc55d56429b28a424999a87f25c4ba2c5fa429924216e4fa14975892b5fc26aa44c1f6babf92bac978a77b9261a625dd687a068dac5133186d27af7a687f1a67ba7c9731c81a4e7ba36a79d86d5753244cf755a963aad)))))
(br 123
(br 98
(br 97
(k 7 13 0x32c9927c5b50a4b90d489375ac4dd0a4b98c4d50a4b9353227c9e8f67f10a93afc974aacc23665cc42fd1665c4e2e45e5a4c66a32c7d9ec998684c53f1b06398a2c4192e5f9ec1ed2ecba6aa44b9964c83bb2e2ea51164b9573f84c61e7da329b90f2633772d342552e919673d2424dd2372c750a0a94aafc54a1b1f3d8549fd96ab)
(k 8 13 0xa32cc32dca86adc132b317f0d26eadaf53e0c623c634cb9453ce218eb6bd5bc7411f1722d56146bd5b87b121394f67d5fc4c988ab2dc9d90e41ce69f90865aad2309f43922978ba0613e55cdc8ba6a712556709054a1d462644c9f73b26a1ac9ba2e664d6124d5f6ad2360e241ccd419d9167daa48d8d6504f64589ec35357daf53e3ec8b0852263b2109f28c9ba268b44884a7d2e98cd43b93e549164bc3556d71663ed560f6d70fb3b22c54bed3e2cc5199659a1c22d7a2648b3ed52ab08345a124ec7b2b5f69f9a898a6eab1197da7e0627c4fa8c1f72f4393eb312d5051eab12d5492e43b2e2ea5))
(br 114
(k 8 12 0x2ac55a2c4394a46a9c46c7b32d4a10f9ab2d4e55b0c4698630d271835f5387f1c5661ecb332c65b0c61d75521524e93f5b29c5495f47d22cb10a57eb62a596eb5b9f429cfa29cab4b455856e5f5d53a964e16e6329417c714594ebd14e52aae3a22eab22e478fabf8989f11eab17e55a2c5b9f45188f5583ea3d6f177585294e3ad3e8d12a4c4539573513e5fd15129d14e5993e4b55d948eb8b9f44e89f2fd0b1d61c644c53346456d6e2bf1b5388badc53545afa9d9612abf22e8f29d5727488ab17e55d7c4baa6262fc54b2cb71525994e4f865cc57e4e5458fc65870d)
(br 134
(k 8 13 0xa7c4ca3a5ed707dace5e55b34304418c753a2438af5222f40f6bfafa34d315b5eade261944f96e89618ad2fca72ac9706547847a44e21c55ab366d1496abe234a90aa7da6422d5b44c2aa9ebe968932a4a77dab5ae2fc8ca9c896185395629d2e2a5667115b2cc2aa9ebe2cdf6ad66cd455855a5c5fb06264cd2d12655aa5270ab5392f4591b7dcd5ae27c8ba3e4faac8b9f62ac34c5d2f27d1e4bcf6b341d9a097334f7352268f97e47d561332f7ddad8695)
(br 102
(k 8 12 0x1561c56622e8f5284794f171664194e38d745387159af68b1908da285ea9cb317a2f455965458ba3d4a2f48b97ab342c0427cfe2cc9fa284f967458184b54a1f67ba29fd8e54ab48c9014658e8b9034042cc5589f919ed7b19a2848cf6a70f675a7cab087388eb1ecfeb3276232b311eab75823d5697156eb10a0d3093ad1eb303faccab47a96e614aa72ac3facd7b179ea5412eb329c8ba3d622fc8f54855a5c478f6a522e878bf2adf6eb23e8d95223c7b3f92f30c7b4dc97d7ce2b31864b8a730c8f52871598b32acc375c652a0ab8fd7c4594f3718e59bec1ed521ae7f4f88b9fc57d26439568b9c5673d14e2cca7438bf0daa92cd264bd5b44ca78b88b2cd56425170daa74fcc55b35)
(k 8 12 0x2ccc727c8b2ac59a03450b34c8759ae8b2cd2613d45bac759376ba646b91f75ced3e35d57351266188f559012b456a1253ced3e5748dcd51926b0163897b4c57e6b0146606a51133ac45b5c6bb1d2a4650131c2a4d39ea331752857e67011d68cd1449e0213e47a2c47a9e32a58e847b043ec9929c53b04aa27a8ca9c53a4c9f11226f5b42aae3ad70bf898557d8959e8ab2fc8ea7e02eb113af89f9b9f60be9f1fc3990f3fa567a113479124aa2c1cd1e0e72f3da9e321f6c70c63facc7d93b3da9c3d8a9478feab1f69f80a966abd)))))
(br 128
(br 102
(br 99
(k 7 12 0x24a9f1255e82f4f72553a7443c7f5987b2145e93343d0a51d4d3645445d865922ebd47a944bcea294a292643d2f4d994f625c87a4c30e367da1ce22369f095c957b2f24a46e2b1747aa41d4538a738af4f62949ba4e97a1eb3498fb438a74f88791e8761893c548aa4f25534548b338d162e951168584dc3d0b2bf2f3d91b2368b26291bed0e10d3ca6d0b45d3ead)
(k 8 13 0x277254fc0c4f8b1c5433c954e12ac310a9f29e560fb250ab4be4aa781c3c27dd687a4e13ead10f49cf649d1547aa449cf649d1e9521e93a16561531508797a4eeb08b5690a4aace0623699aa4928b3a2c9e1abf09f75842c952d8792746c8d92593a561a29cb3146bf14617b2542a7e06d711b28cbb1fd4e5f92743cbb1531b4784fa8c9995f8d852c94afc564e2f49527e1e8f218bb0b3978fe5f8954fa8c46d0f9ea8a09559c3e4a46d2743d4a49ca513e8d23645aa62a8f2c846d0f59b5c9192e59afc87a365450f928b34cd1ba2a7d0b17))
(br 94
(k 8 13 0x1273ac3e87f52b5c46d3e3ae0e4d45287d4abae1e042b4d3f333ac1f68f10a9f8bc6c42842d4d4a4ac3daf3d0a5a79174788ba94eb4fa8c0c79ac0c41ea71506396f5581c753622e4d61e9f17640d3640c43c3cfe2ee4ea726a8a91b2ee4e0fe46d034d9ae3ac75288a842d4e4a2566b0f026ea72392addd642c2de2f1b26a26ea70f13e2cc9f9abac8d87da7dd654d3587a2c21d524551b4f9351375352b1daf2f18e46d2735c43606b710ec797863cd51b4b496a6b2747c4c4587f156a8a3685262a91522630f5589ac5442a253e8b6b8852a496a2a958878188722a99a5a9f9acbc4d6da42c4ccd6630f0b34cc9dd6bf)
(k 8 13 0x1279a84fb5e0644c4ccbd8e3052d1ae639074f88d8ba8c1866bcd61e21e4793e8d26a4a9fc4f9ae27e36a98bcf441d3e539ae22c3f9533d8b8994b58f2f8aa9443d2740c93b1d4a41cb7206878b393afdd616608b53cd62e4d53e4bd8ea517e4d4b797897a7ca9afe1e83bae2a17eb317f0325e4db1e3aad135819861671b40d6e08dd7d235693a9b30d8e236c38b8255872f0a714e63d3cbe31c9547c4c4d53a5152a27586bf939131533346d0325a9ac9daf0d)))
(br 125
(br 102
(k 8 13 0x10d1d7172c6819318d91725f330a8c965f03838c3039a558655c94478ce39c641cd2a2ce4b0922a81861a3c8d2c62e2c7472b66b3187a9c8da065989a8bd2a64a4aa1dd63ad251d6958f87594ebd2a44895256acc598c34bc9ad1dd6958784ecc459a2b032b686a631b8bafc43c7f4a96224c97a1d5223d0f5e91b40c8bc3d4e4ec90a1b2f16317518eb1d695045bad0ea928d7e22f0f21eeb55b5c217352362a62e8a858c5e6a85cc55a10e528f6955163222c8f42c32851c5cae23d628710f38838a652ac320e535532bb47879ee4a45ca7c1e1ac7)
(br 134
(k 5 8 0x41c18a4ac5e3663b0c9092f2fcab0f23151669a7e6620f3b51e064bd4709162d3e36d7)
(br 98
(k 7 10 0x34cb1a0e4f61e27b178db0c49451d5343cf56617692c860f091664d4adc5e3645451e1eb384afc43d7a21d52236a9618295170f55845e7a90c6c5688b5ec0c908a597b4d3e46d0303da2d565488b56c557e2668da7c4fa5f2124227e2a8dc5c535154fc0d46d7)
(k 8 12 0x8195d8798ea509514a9f2ce1e83843c858f091472430726a548a2cbd2169c5d3e43d2f51d7eeb13e6389a94a9f14b2f998bf1562962e951d6a931e1e81907126c122e9792f45d3eeb90b5c4be1e14f0f12ac752852ab49543c51d5a10e4fcbd2abf758eb0bf8792f8dcc481a362561ea56b8c712f4fc0c4be06574bf87cc420e34d4a9f998a914a55a144bcf67387883a7cbf81b5c2bb2fa38a90a3a29530bf6b97b4e2e2a60e2432f25e90a7dae1aea39c46baa57eeb92af435c895e885af4838c313eeb8b860c5c48af5af3d4a813d8bb4d3e21f3d5398ea517e63c240a569cf62e8397eeb13e27e4234d232ac548fe29d1a69c5c45dd68d91769a7e7a247095b50b43d175fb5d5b15))))
(br 120
(br 134
(k 7 11 0x2268e94563c8c315226190b6384952ab35fc9c4959a13269d16471f08f588b15fa5e4b539246254c511669a352f458982ed6ec56194549c255673566c5caa83eace4a167254d59a25c8ba36b324e8dc8d2a14717152c323681a9e97a2e8b1175196e9162b5c58831e772529e5e555250a99d9369525ac534dae12e27d76c561896a5493c959b07)
(k 8 13 0x599564c8b348d4e27d2183b348190b638c79686392129e0f1517e639274be071daa8cd04dc863a1369566c3e7aad04f98f2f4d47d2554a44d5d0ab6bcac41c939a67d6b94a75c5c6b8bf2dc8fa2ea28fa9f75c845994a4bc97adc21cb797afdd62fc870a5a09631717eb707d34e429f6bc0d5a206a727cb3055c0d3640cc71ae63a6eba43c4fbad0710ab390ab4818ad638ad599c46b8d775917598a50632ac9f3cacc5597e4fbae1e2cc8745c4da7e0e9566c94839072dc4a9525eafe4e17ab712ebf89855cac458a927cfb2108b55a0f170a592c0dae16654afc2ce1e5fcd427e0e494cb87c844d6da1527d2764a83c5d86c5))
(br 117
(k 8 13 0x950b392890a47254f88aa429f8f865cd44a8b35f8a3c853f25878af96e504418e24ad7d3f3d8bab443e4ae51ae5b897afe2625eb70cd4fb5c669ca196e522c9997afc4bd7e17ee53e8e565c3e6217ecd07d43d7ee58c9190ad97adcd703eced0e2f40e69d3eb956e0bd2b6aa871ca27ca31cd7ab797afc97a2e55d7e6bc3e4b0304fc959a454439265bc949524ab322a1f49992a7d5a294994242650956c544ed3f25818d3047e32950ad5292b5f9ea4acd0afcf52a2a4b72a6d356c562e4cd25043b4e4ab30898a854e5ed392adc4f4fa133154b55a45d2a43e4a9f5e89f2267d2668bc64598bb0fabd4f82ce5ed35bc95cb07)
(k 7 11 0x13734e5f3146498a129f1173fa5e1633b4bd3f0721258865c9453c3498c765eb714e8e8cb0f643a9cb198c3c659260e67d31453c34cb5b931559274be3a25e8bcc4868933eb06262cc316773712e62c5e12bf)))))))
(br 133
(br 122
(br 91
(br 95
(k 7 12 0x2651730c8ba124750d4ca8c43451acc5990d51c5e5e2ce4b2704caa67e29e7b7790d1531729286a2eb33f8b323a96c5d0d51c6c25b2f24b271863e91d4ccfd6615d3da449292984a1484a5ddeeb06d9d83f92e4d11a56a3b3f8b9412128d252a0ab4c213e85234468ab36a44de27e7f0da599d64750d9f9826526f1523a91505322cc77a6e929829320cfb03)
(k 8 13 0x96bac1f5521d7175090d4cb94a08eb9d93f18f153ae521e31b4fc4dd8f1526eeb8b90d34ceb4ca3445d8e4ec434fb2911f17508639d669a3d3f11b40d3f0e6eb379039bc5d3e5b4609ca93a0648e7e2cce569d743fc35325d27e778ab25ca916a609e24fc9f98339429524bbbdd627e86aa5a626c9ca5cd363c4c50917628895a8b523e49d6672a6427f4346d0b178e858522c526444ad61a2ea26e52b518e72c244bd3e9908aa625f4f89bbad4223e9f31d131746a8c98a1225d1f2873f968a4cbc98a5a28e4b5918e5192f41c18b54950946d2d2365992e23aef75d551324e1826f6392e23aef75a3c379064bcfe7610a6f1527d2d48198e43553312372315a48d0ab325e77bac77a5e5246c41c9c214deb30c73e946c11264f86f47bac9688f0e6ada1a5e2eb1))
(br 99
(br 96
(k 7 11 0x4e53149415e1237889a5c733e9872d0972bab4295162c4a56186b8e68b56d241bcc3969425288f0e68b569b425cbf24a933e82c4bfae9f44b91ead1b61249d3f7d89524d1b0bf93a7e77a3c5288fa0cbc979399fa8cdf3b0b161858b0d2e12ab10d71ccdead1628987397a95162fc4bac425cae24f2f54cde955989517ea112a1cd0d474fab114244d1e4aa95261d4a54351d092a928f37ab54717)
(k 8 13 0x58c7459b34254b161854d250f8b8952a42a4fa47566b12264ec87c74399532d58a964a8f19a23e4f87b5fb3612495f64e5250b392cbcde1f73923f250b34aa4b2f949394941666fa0a4b2f3a837a94a112e5091ea912f37acc2345f8a9664bafe2ea323e23efb27ecd44e728d88fa1f4319b392832f21e4549ccfe82849f6571490614794639d065e43d2f2833f9c9bf06093afca4cbe832507f0924e9fbec4766e4c64a46d254dc6d84939495f69f1464de3612a36c565e2c44551f4125f31929be7647cef2832f2827dcfc4be2a4ba349f9de97a949293f47cef2fca4cbe822733f7d9ec4e64e779399f823cda4b69341979be5217ea321e8b14639a5c5191e456360e68f151505ae39a2ca3979bc8da5e4b92f25e2a46e7e17c8ab5d162945f25d4625f3125f1539a7e2ead))
(br 107
(k 8 12 0x1350cd4f97f0308b1cd3f17045c3cd3529d613e4557f178da3c1f57e1530f40c54bad9a20659a1abf3363621b1b49c549670f97a6443cd349d663acd34f896aa2794a52a43503116ab12e2f9273f850c6cde87acc45dd645e369f6685987f22e2f0f13e4bd2559bac24e870313e599154589aacd0d3dc6d7e25c475494292eb312e9f58ab445d16588a111745ab57e3ec7da4c95a066f2067521a9921e24c8b5fc5d2a12e4c8338e64b49d2a4d0932366f9d88794137a562e4750d4c9e566c1)
(br 95
(br 141
(k 6 9 0x5493b26566670a34c84553f3b13e335469933cdc8192524c6f0ce9959c9c2a5462444f4f8ad2a427a7c9a95256cfcda1fca313e2ba456624c8b28d822e35b0994690b69085254ad78d662b17)
(k 8 12 0x4bc5c9b8c193c0c3c62e26517608ad1f645986ab23a3be6230ccd9aa642f98216d97178792926341283151174bb2c8b87d2bb06061ec8b23e4b5de974dc3bd03338aec175d0c45877518292b3a0c9e7640c2ce8228df7279481de7e8abad0f115ae8eb3bc0c1470d3b8938186759c9d3224c548499b4b3569827f2628a9821e2a0a64ad2da9f9f8c327e1e8b2a2ae9668a9824b5159f9152ccc193a8e2f2f0338ee7923d56334b326260966ef4c8852a447c544788f45acc2b50ac18b856932b303ec3d32ef75850516ad2a45055b1508b56946b308b568fac11321154c99d5a304fb37818eb146810c18ba54a912a5187d4c87d47ace4f25))
(k 8 12 0x4d966568c34ab043e88f5588f50e2ecb1626683cb34fb569962b45d0fe398ee2b4ab27292a5eb333a5449556cd4c866c0d0f10321eeb5995a4b4fb51cbc8a915146b381847b0c4c87347ace1e16656cbc2ae5a56a8c98a82cd75c94668de19a918793725442b35871b2368192e2951546c4bd3d46cb8ba7c4ec97a6487d5cce1bc668df1b25a23a5699d6225a9aa82ad66c3e2e3052e11775a3c23c7f7592ead1d68192ec1559032465298240d2e9509b23c678789f81ac596ef)))))
(br 128
(br 102
(k 7 12 0x2aeef2f51710f1bd662f53ed717ac71422f53ebf1025150a4492a9290d4ecbd45c9b909939458bc6c9b8952a4b32f64e2ce2f255f92f28a2cca592c5c5faf58ea312511b8e92f46e8a43e4b174f84dccf3b2371725dde1f63ae8b3b45c22cea14645d162f1b13749d562ce2f255f88492f15c6fa0cb4a09f74514a16652c94de1cd3f1763ab48b89b28c9f5e89f3bcc3968ef1d62f6369f31e4b07)
(k 8 13 0xc132d2f09759c1cb735cef20e6b8eb77cec879aeab052c5d3e40c9f1d6a95b87321e81a6ca53adde40d2f13b3ec85ae16f0331c638c76084ac3cef2fd67091de45d3e2658ea512f2cd6e1570f41d3e23c22d32b35f8b712ab32fddeeb56c942fd6641d3e2fd321de93c95561f62e1024fc5c8ba43070fe41d1b4fa26d711b4dbbd6a1174f88f2658ea352c746998e081adc979092aef11325532c74d91709d5fc9c93a5e24e994ab1d861324e903183274ac9463cbc2644ca7d2f5a93b4ac6daf0d131638b77587f43c5b9354c90a9f6b8c720640e769398ea51255bbac639d614b2d2eb5e5e24ea53ac1664fc94fa52b5d2a25eb723ac713e4b5274758ea516eeb51875adcd725e47b1e2613e27caa994b48ec6c5988598842d1d3749eab2521e93a1a9684cc3427d0b1d8d89d262a908f3491b49e3a8592b5d7ebd))
(br 120
(k 8 13 0x63a0e294eb8bcb42f60f1511d52877c756a22ea311b5fa659a4b42157e65c74fb3113f3ac94d0d7e25e8b4fc77a63296381d58ecd1deeb0ef0eac76685eb1d4b411d66683ad66ef1a69f20ec752c5e5a41d0f226c713e227074bd8ea525e8797e484b583847c1c97cc62eeb8a88fa6ec70c7668bf242ab75bbc4dddf1b17e334a317f4346e2e334a30be9bd0d8f318eab44f8c35f85eafd46658b709f5ba3446ceb5f96ebd21e16e47c5dd627d4aad8a9072dc518ef89ce4778ef1d6bf3eab444c56badde8b0ad28cb78984fa8d4a25cef12e51addd71709f8384bc5d6e12eb75fb0e5ac518e22c31e0efb11b47889a54c55181bd1351b156f1717e9948846d6ab7147071327db1d3646cef143568a38dafc22d46265171df4327f3956b1c2d52e5547da558f076683362f0709d5b89783c9c4bcb15b97f1b31d870d)
(br 119
(k 8 13 0xc744c5595513ac54956e4852f182ab1665087d90ade32eb055a64292b775b164258c7458892adcab2f42de36b52362b440d1b5aa66431d4d83064ac7898972068dafc4955a27f2148d32c766c347290307390bad8a4b4509d625c7313255bae42156eb58c745f98ecd5698212ec50e7431cb03658bf23262b944dd5a62c745f8ad63b36362dccd05757e911cd8a484b15699ab31622b49963a9440d6e2fcc756b0490913485565f856afd215bbae4b09)
(k 8 13 0x1098ba7c8e8b184adc4957e13f258b85064aad878bf0ad92a6eb79785baf4a4a42b30add065e47c5c5e92f909418ba7e0e11792a7c92adc16ec5a0a2e5062a282c58e8b512d5bc5e322cc9f0c51f65eb792c1dca16e2b4c55f903484956bd0c8ea2a72c6c5b82b68f2140d7e26f0314756c85af2584bac1872786898a4ea38a88ac1c28e2ad31ca8a84cc264b0f4f9094543362b0f091518cd43459c264b275f9150bf1cd830d04a890d0d3945ab42555a5eb062b0f22ad36b8e54345189b334d756c541473f669ca45c47c9c6188b28d9b3f86ce44e447c9c2558612b2166cfe1a26c6ba761fc86a3e4e9513f988a593a8c0dea39fb362b070a32b28f938116bf6bab45faf62a2ccc372849e7648532ad84851c5cbd22a296129966c958efb)))))
(br 139
(br 122
(br 101
(br 79
(k 8 14 0x4c4568916294b09454528a56188929546424792942b4f215a71316120791b66aad80a1c3c94ac34bccc9193d0fb3b06d46a6a8ca1e021354ba1e5a11a52c062a1444292a18b333ea5cb0a9aa584aec215152950e618852a515338a5455460fb2306791abe4b26a6297e406be875dc6c2660f277adcf57625c295628b0a625aee9e12ebf0ad10a54a9516b12f852a2c528f29761c3c978564be43cd52e12280a34a93154a283433162a2fc37897358ce25d3ca1a9e5f0ad2366a8ca1e6303232988588989c67a8529458a545896e7d262ad84856cbc5da5423d0a4a95a4c44250a339533d3eac61eeb)
(br 95
(k 7 13 0x1224695a7349c87a142868b31aa4428fa22d5a1234353d1b031565395a2ec8f549b45395a113aba1ec3548875dc8c568e59396e15a46cc50154c544652a18cfa40c8ea155611e86a55461de7d084bbc31c9cfa86a556221a9510f319de8b56b04518ef5688d438e5282f726e98c0d6e234b721e99aa58697)
(br 119
(k 7 13 0x971024898211f0fa0a542124aa5d6a2dd5223a3487987a5d565043bcc499a37010954baa61cc8b2ec304fa4a98a97a0c254b3d0a98da4e75cbc13d4589e8f0e6c15295a23d520e6991d6a95b889304435594520248a351d13b24d6a4256e55d052ef7047c3cbe0c64322cbb5283ea1a8f2ed82126b729a9e92b87a3dd6b1)
(k 8 15 0x62aaca091a2ac8d2a5869515a5885595a692343061ab1378b12b4a5978ad16a56a34c512d61aa4af91a15a55d7d8a6f18a30cab2688d2a4c552852b0e870f4b88ca944b9264c90225c81468fa1ca36c648d52ad42554a11a216328124e46a32957591d43582b11415364e2d6322958aab0eb5363253458cc4eb87aa51ef70728da711168d2a69e26f039782b66a8b16a1e54ae5162a90de619628d8789712e5dd7d0f25e2c61f27262a93e91b11b3dc1ce4ec1afcbc9789561923305630f8681b582952944092a1ee4a962b521ec131c9c0e6b53686d52886b052b1922a5192e255768d08d1f46d98a2aa947a9c7b91b40c44bdceb0a7bdd0272a5cde46c8aaec97162eb1414b9d672952f74788f2628ac6c11ea998bdc0da54891729ce6221e2b030e54c88f54bae5eb7))))
(br 96
(br 91
(k 7 10 0x12740d4e4c9033dd426d0eb3dcb1478eb40c2066d8ea1af71d640a8d12b51ee4bcc32c69a4bcb116650b0e7a2c42ae068dafc54607131228cbde3a850e6818a0bdc9fc0cb649c23d2f534b6f79592d30c7b97f1d10d49ac63644c89a64b1759132c5767d)
(br 119
(k 7 11 0x55e76f704aa3e7649c9dbde5e7346c5890f43a2c8d831ac516bf12f3991625b2f116b18d89512a7b9628f11b87a1dd6b31414a8995f850afcde4f47d43562bb24e5d821a9127c9c759ee8514e5faec49d5a9729875a1c5d9d7130d253682f70972152756ac51eab)
(br 140
(k 8 13 0xa0bdcbf4bc30dee5fa5e2fd2f17e63a09f46397e44d86588eb97cb41664ed4e5d987494a8bb9ac340a72fa047d7b97e2fd2a29ca30875dafc75956f72b85594a53bdd86146d724e81a1ea709a14e952e89529cfb750bb3ed2abf10a29cfa3acfb4abdd6243c498a77dbdceb07328df675c9e5f4d11e29c3e90f42a3d6251893aad2b7b88192e24cb1459767d14255a157e17e8b2cca728c53b0c9fa1e939ee75a4e5f1d)
(br 147
(k 8 14 0xa4c74b18d9f6a717e830eb3facc59a1a8d9d64f4ad12b0d21b3b7da8c5196211e7d2157ebb0b39797e2cca38d9d60da4aa9c34962bf5da1c1cd7e23c63c954395851a9c434b1afb1c86a5a5895110a36da63abf8d9d62824c4518e70d97962a70a31ce5e588ad1b682bf7da4c25475ac43acfb3f8fb47bdd662be87cac3dc2774d39ac51efb1ee27afb58c6d4e2547294a4aa9d761cc1628f39becab89916295a1aed7e6305f1c5622951311e56ac54e1fc7da3dee0fe51ab423cd28ea157eab)
(k 8 12 0x10af746cc306f53cbc97c3ca692b3dd1b9ec04428c34a94a294fa43d5b251772d23625cbb87c741870f4b9ae2c4ad63863ac4a32ec58aad1e0ad2ad0b3113d58c244bd5b150ab87c757e27e63c5463977091868e8c39e97f1b1562ad2e21c955d88717655afca99869542c3c5fa568d9f661bdcff4314a30c5d986634a8b317ea12ac3dd1ea58e8972ee1a11649afc4aacc23d8ea51577baac3dd865045db0eae21ec32fcf78d87340e5ea736851a545197e978bf58a2c43b1c75822d1b5fa4cc22fc963ac8d9d68b519567f2824aa2635ca710d1cd16c75888e87358a2d035f98d5b35)))))
(br 91
(br 141
(k 8 12 0x2a4549ca2a51ac30a94683ec8d374f8a926ea7b0d0f3d0be7591217c7f0eb509666f8e84297cb326e6290a894fa8c8ea5213e61d34a7c76623be5a4b52923a1fd864fcc6be91bdc988a92062a3684551a42a8c214a8a129126915479cd3e214234fe214e6a96188aa344c9fc398a337a4459a2a858eafc8ea6e4de628a8911525244891f4d514e65662b312921be9af186842a7ca91498ea24b327a54c56032f04791a489cebe29c399769f919d608143522549f48ea1566b1)
(k 8 18 0x4bd136389bcbd130e63fafe0617e4184d39cc437906897b9034fc4189a9fc549fa2442acd462c45fa26454a99fa8c72a1289b1c4be7e2aef15066213d414ba46f73585fa5f0325a368c691bdc2c5666386d034bbe9a977ba3c0851f566369cb1d5f836c75ee122970fab3588a32c64a454b3119a6a826d97cfcb73b0b325d6225a84ac5136388348c971124192e919cc59884d04a49deb14ba9a9796def2b0895185fd360618c8f7b889c9cf707bad69a56c0e8207f21472a457f0316a5690a48bde3aab27e4384c53e89519622268992854b0c8acf45493e4b89f44a8c2852eb1a6aec4c49fd243b88d50cdd464dd624f427b3f50cdc20562ef84898bbdee28c47c4e4a24a2cc51b14ada49299bc0c2a526204a951c4e5eeb))
(br 141
(br 81
(k 7 11 0xcd16654ab435ca73f853aa51e8d0a1a9efb47ac43143aca57daa5ae4dd8e2a489454b353cbc152b138935235126388d394955fa4c528bf29e6a1628a94ac72ce4e31c63abf1509563a94eb469bc5698a758ad3154a24b5f166bfab885234eb2245498aa52788d2a43590a38b152225b4904f38cc456aa41c66280d0c1c6620e34978b162a9f)
(br 86
(k 8 12 0x35cef0de0c68f21d66454cd45b1c3bd1618e398da598b145d5ca6ab246c550e23a6d2cc8ec5526bf12a548952a50e8e9622c429562874583692ab506d9a8a577a2c34836d865ea949a9c544fe2a2a5334a92bf15638671fceb49842cd5150c27d9fd6614ef7334bf26a639154fd7e5f0f21e4a2369351b54a870bf3366aa8b5ceb45846952263351d7516b93cafa87151de2c4a50da258791a9f7319aa9ce69f)
(br 76
(k 7 10 0x4f91e5289554b0c454cd4faec3148d4fafc779253e8c53be7a254ef86acc1eeb330d1e2a447952c32cc879f6112ef66aed3e17679152f70ef2be9f5db354e27cb3093539665496c5984d4da4b4faec17cd74f8a961a2d7e3509f61824efb98bdc7bc7566eb)
(br 71
(k 8 13 0x4bc8d12a8091554afcbb19a9e8a9254ef4065e8eacc2ccde2d47d1b4a54984f5669529454b34d216a7916af78e843aed1aa711611afb5498e22c5250a54b1d4a3dc732141cd0f9e99a9687d86aa422e1aef598ef75ac43797e18abf788498c654b1cbb1cebe2cc2fa2c12d0ebb0a7368ef52966731deeb879314541f46d86aa429e628d21a368bb46cd5f69f046c065e2844f94e8d668b12cd7e3344aa1436912759c4529fc53866a9cbb36866a9d121fc732154a75a34a4b161e19c7f085948a7988a690b5f8aa345d86d6684fd47b4cf4cd42cd5f6c3)
(k 8 12 0x22aa91fcbb0fb4f4be878931a4c30d261cf51d3f8f71228777acc52898a2aa94386f13d54a1d66d714a589524049530d2f2c41be4ecd47566c708b21d4212236a462362a875484a93d58a1c438fec31629359afc45542284b3166950a598a2b2f2c42ce62f709a22e7e1cd761173f2ee2abfa6898bbc599433566895284c50716292a50b0c5086d4aaec459153995745576bf2ae368fe123497798ab39e8b31e459bdcb11668aafe3a9f)))))
(br 146
(br 86
(k 8 14 0x1f6a7286599f6bf13ed71f65f9562acbf3ec5f9f67359c9c399624f9662a4bf0e69f0e6b37d8479e43893e2c566671664f9fd565044fa1c4fcbc538ab2cddeb10c24d4ef3c4a9454a22ad66bf45c3c5889a9628b16297bed4e2d68aa2c398fe45acd7e4d4a92ac2f91252a2c4d662a0aa2fb4fc0c4593e4484fe7627d5635c9f7dc0cfe3ecb39388727cb354a8c2c5163ed3525e479472737858ceca0962fb22d0e1468a97c458877da244bcfea54fb1c3c56612643c3c4591eab1417da8dae2830f4fca93bca0a5e878f17dd453eeb)
(k 8 15 0x19afb17e4ad662c4bf2cdf6335572714a54896a96262fc93ac4599524fd62cd7db1c4489f24efb59aec8a92d528791527312a669625b5985a94a5d254bf14a59986b1458a90852a566b12fc54501429524062a52cf419ca91fd66cd5584393eb35d9511e222d628a895a89519e974a09e22cea27d1124fc54d8d66cd7dc3c255662773d282a9c4ccd5593d1527d27a978f14a8ef2a59b0f4fbac16b418793f5d89f2fc5397f270ab2ec4aace1eef2e8bb17f0317f0f0b39797f278e83addeb316675aa44a9ca778c3548a93953ebb3e8ab27d273bd350faa921e2ecab9390f77a6b4118627d763ad564d54ef166a648a8a8bee4e40d3f45481a7e14b033c6a27f46497c9c3f8fb93cf4ba9684489f5996a52c0c5996a52c9e3a2a49f2c44c9024a9531517689095276b13788caed3e7dacc598ab6bbad9aa3))
(br 151
(k 8 12 0x1173f29c29ca92d9152a49f45afc5f8a71cc8b9583f8a72dcfdf675b0c75903a08eb3dc54cfc539ef277d880aa498a82c587acc7587b96c6726e95898bdc36d45f673135879357da2d4e0da7f20693893cee2a7304f9b67e8aa2d7e1154fcac4f9aca988ad4cfe12aa1bc51546a2d8e25ac73dd0315295c3c21c9f87bac16e8275c9c4f92afb59ab45f8c721c9f4dc6f22abfad83957f0326280a831518e8905b15a471bd8ea523296ace760b5d454f311120ada8a8a8759bdc2a4892cea2224b37bc9c4667627cbe225af3f7d89f09f9fb5dd6a3)
(k 7 12 0x3ec1170f6b9de1628b4adeeb311e4589723c8b668fb08d87a2d0ec7098a2a3cc0c254439b683093de761c4957d87335c5897c94a7e931628745afc18f093dca0c0e760e6c743cf79588acdc7b9630f131454e277903454bebf35d161ef31283157da7c2161e27cce40c3cc3c5899b274b88749d033f89987981a2a9f5185fccd0310e58c3d16ab)))))))
(br 128
(br 102
(br 86
(k 7 13 0x12a54c6cfb12a4f88f2554b091de0e6ef8d8957d9bc3994645845bbca98d82a66222e1a5f1de8992afcab8fb46e82958a2a7a694bc9f1032572746cf74993f1d4283f91e4fd0d27236ef8489dc0c92a372707322e36ef37acc2ce4e09529612a72069fa1aac49516959f61167d9fc454a5458e69f0e64398e8628c639383ea7c456367da1d52c7)
(k 8 16 0x50afc24e4e77acca28516bebb2aeb377a7c13f5a9b45d5de548e21c56a42acc5490aa59e95f30eafad437885afa963a0d62353e2550b5f14a59952fba288d2a454bec468c754d7e2a2f4a91274a843282c754c541de388febd53a243e89f4284faf493a371d5a8619cc9f23693af487a374d4a94d54acc1fd7a4a89f31d52a592a3c59919232bb3eeea0debb0de5fbee8a8a8710b52c9125289f49e2a8d0b32967a2968a18f418a8a2cde9aa98d8475e28f13ea89fc78a3b2718ea927e2b8898ec664aa309f1bd4625ca314a5aa2a92a7cd60dea727c8f11a54a8e3630d1d45442a4b5f2124fc8d7707))
(br 142
(k 8 12 0xb3a29039a86d8aab48390735a4227d46b50da9097a21a1a73790ab68a928972ccc1243070d3838bb5bc4d6a7d1ee4ba4e788972dc83a3c46d1e9f5ab0c9285b91b4f9566b16e40e4a8dafd7a2dc3591b6188b34d669916e6091623e36a7206699592dd5107d2ccf2d38da7cab10223d5641cb31c48f4fa8d6ad707793eada1a0e14eef8d9330fe77c6cd6264c12b42edde6b8ad4f98e6b2a22375fa49765e25cbb31c97c0e260d64588cb1cb330cb72f25e25ddecb0a71febe9386f77c6dee27c8ca4f491ae1bd8e207252b53f3511e2b4653faf546a5)
(br 134
(k 8 12 0x14522cbb28acb1e32f12a0cb9a9b4b319697568c132c5d96ab715a3052a87a989aa2aad0a339ad42cce64b9158da553e22b1b22ab716e5fb051b0910f49c4e92abf28e4a16e51a3428da69f8d85e96a8b28c459468d14e2656651c9c5985acc51547946a92de5ed711b5b897659827d91b43d279288f3047ba1ecb9a8938fba2a2b2f09f29d771b0398feafc56368f26a23e4e5d9271fd4ec14a823e666b13e4551e60a546096e65bdd6ac3)
(k 8 13 0xc13dc6088744c89a4e9397a9443d1660b5c2a56e11f0f1664ac6d3e25e619034fa745996e2548f6191b2b30334d3e7d13e558fb2fc60c3d1bb592f16ebf152818952fd0a9f9f8c146d2747af5ae13e9d09f54a1e93cf4a324e40c5398f274aab44f9527788710a54b5e1e13b979467f8185dcbca393af54b250a72dc1768246a3c83a7e7a2544a9fc31cb7a0a3c46afc1a73d2fcda9f24e5b91a31cab3f8b72357e47836d0d354fa1d5a2544252a9f05d9e89546a3cb76185183f96e812a51e2153e30460c252b3d0a384a344fa0e3ecab22c2fd531b478a76089f13e6f13e855baf5ae13ead0c7568a34bd7b270991752a27c5091e51acc4c982959e88f224955e8c71a463cbc424ba9aa7d5a7f14635c8f97826a3d7a35c479966ba2c47c6e7aa90a922d9627d46428956089526a9f56a354b15))))
(br 120
(br 134
(k 8 15 0xb318ac311b53b348988b2ed8a4a8a72fcc34e8890e298ad29aacd9a2cd1d1315384fad49512b3559b345493e2c54ed719a5f962c38d8c718ac30bb77b360e8f2264c54d5f85fb5c7b97ec39a9155e88dbdcd75a89ab5d2a16a892542554e7124aa2c9c495394c576ef0ab2464ba9ce22ec618b495576a744cd59a9904be4e952a62fe5e4fb152234c59a0e8aa548dad4a692f27e621594fc6d2f8a8fb46e0ec56b93522c37c6caba4e7f66a8c5f98e698a322d0e0b55384fb15a634e9b310b341da646d6a1a65f41d8a41c9f0e65198e6993f45cbe2b590b392c75ae1fd2f2c45f94e63c744bd6a495458ec9c565498d9394cca4c6d16ef66ab49298a559762f42cc9f51a365db152249c31666a30ab56b4c568a35a8a362c6dae18a5ac6c62aed86b7)
(br 146
(br 131
(k 6 10 0x2540eb4faa4ef3ead43ac4faeca396875976a90d71f53e51c869ac516e30c75adca362a749da261ad1b3ec49b4dae1de47accb71f69f75ab47597629ab313eeb2eddecd)
(k 8 14 0xd72fc6b8fa9097e4aa646294a314a59785fb14fa2c4a58e8bf116c33ad3a8f13e29c6397e5389f5da24951f41c556d74c85a8a727d768909555ab695a36b312aa51deeb47b34528952fc9f31c8dacc1fd66ab668932cc2a4c52965e8b0ce49d2a48516ab6b866a4c8719aab0ef59a7dd6ad14614e4f946d71d6b75a86ba8c6b9d6b7628bf112639ae5f8ab53a644f92a1774d38a8d9a226a91172f11650d471d1469f10e66a241f451c74b127dae21c932ac9f66acc5194e63897b4cc54fa945192f5b92f2a4b74fbad5b03052a8d8a1628f314fa28c51b153a12f51897b4d3eeb05393ed34aa955a2fca731c534eba89fc51ac6a892111281a6c9c31861b1c6191e51a9d124bcc338cd59afb))
(k 8 11 0x20f2d0eb35e0f1508d9471d5288994616ec37bc756a5145296b1d0a309f53a66373566846d4a5ac74fb3112f9483fa5f439886694b07969211d6bd11aa19a6a50b781ad63a2944595697b5ceb0a7a08d7a1bec989a628cc746cfb34dae0d3a0cc5d7078aab427d86478d7518b728c28e7613ed730e3644c4fb0d762ec4eadcb330c47a3e978dea375c1e5a09f1ae61afe36fb0a31c6b248428c9f6b98759b685493f6d98c1e2ac5)))
(br 132
(br 119
(k 8 13 0x19719182282cb988eb3044b5d64b5770732e32b52622cc4baee0ecd046542eb5b8529d7191422fcfb316593112e5896e255773d83b94608599cec21a61f52e758b521567218e858a9507236b366ab41cd6e2d4e5658b715a244872fdca2acad4a8735ab2d2e254992dc8dab56625cd307d2c5ca13f2d4aaee0e2748d0bb46cd42c5162c596234b15da5439ad5830d1762828721e49e82b32955a21a24c9f13e9113ea0a1e7ab31665da945bbae362ac4fa62488ad43a5c4a9ee4c67aa512da99612b6828e8b72944bab67aeb6588ea7b1b0855b966eb08759b4c10f336585696e59cf5d69704f94a4ccf68213e7196aee0ec5)
(k 8 12 0xa6adccb0cb5f9f42959683c645ba0ec506d2cce24352a4354e43425e1ab53156e11943e562d5570d60861a5d1d16a0e7352b4b50871cd6261a55822b46998695186b54bc34478b72448730d2e1869752b1596f710732e324c46594d2dccb5d87d13d40c1e3b195a8958a857c4fc65770711e08525632bb4fb2c13ecb3e9312c41ce3a4fcf49e93d3f89ea8e7f3713d4fb2d42b77284f9c42dc8f25d6641ccb4fc74286821fc8f26a9f98c555a21e9723c47adc0ac9fe6ee55bc6ca082eec295969218e87113757d6ee50c34b91e959ec1d8aeb))
(br 134
(br 125
(k 8 15 0x14d4945fb0460a34598a72cc72b04a3498bb12a305caa728cdf2f1466085398ec172ac4638871cc5fa1e05b53cbe7e29e367f1354faec29cb6398638dbdc7bb1d3221e63a743f97663b945d871234e6254ff1b478265ca589274aa9c47b1c28693b954e14ee52d4953fbdd82c311e34e5e225462c44be629912f98ab61e24aad41c4c53ea38a82f4b538d64b111e51a44564d33153e23d8641d63390a913ea32666a27ca75e858a3ca35a8a34941626dada9a9fa9d5b318d853946d30c328d6b271471560b5c8da72237072652518f394891b2cd072374545497cd5423dc2c8de236a32b42fca728a666b2f053b1d322751b47b0e6223c9388f8dc9431ca7568b347cd562cd)
(k 8 14 0x1824b2bf1b27260aac4ab2c46d465b996c50c153897963613054d5b9565854d30596e516e659823297a2dd27465ca1965bd3459ce58b1d05faa454ed297305962b51d4b6731305a98a9cacc8797e53cc636131afc6d6e14e29c953f87f87c6d8229c72c3c2a5cabf26a50cb52565289a5c4a9ca4b90f53b0596c3135599714c5322c450d6a46d0f9acc55acd1665d9564c86997e59c6c2c52abb1caab608a90d2ab12ab16584c53b2511b98b947b87bce63632e1ec58e89912ead176b711622c972ada65db062622c9893187a471b23656afc22d5a162ad26257d6245a3e36b3087a7d1e4caed9aef))
(br 138
(br 125
(k 8 13 0xc108d30e3650e0ecd091122bd33636146d730c5ea44cd83846a945e91ad711ac360a542446ba4f418d91b3acd3838d707f53b0d8211e8386f60a9483861a3cbf8db35433d1073051a46c469a7075e84c98646c6d076688dcf42967a46b941bcbf11a54a3e360bb28c7f53a360ecd50cc4304914a94a3acc3186b5294ba24f3117ea91ae12aeb35d3ed35e8186894cc842a51e518a723c3fa8d134166c9435d824944fb5ccd90883a3634b5ccd24e8d8a727da6a50c16b92734d4a254a966c968211e51b5c69d4c146d3838c72fc698d2a78d8c717e87a9e874114e31cbf29e8629e0e8d18e3fa7a6994624ad375822e7e56636a927f3518e9fd0c1c546d36ba7e62ad0d35186741d1b618a3236c35f90717e46c8da2cd34fab4254a9a082b4c3410d7214fa8daec5)
(k 7 11 0x56cc42b53e8d9caa91124dd3d5095ab71462b52e224ad2856ed315325f4d9b89ece531af8af8a357cdeb715f37a3e970de92a3e82c5050a96621ae335214d53ead13556cc4282ad4fc94c524a4845694228d8b2f9baddd703))
(k 8 13 0x975d816682c525a9ea856eeb1d632e6289bdc3153229d8212a69a7dd6fb0e6698a55d82ecb712fafa7e627d262891762c52f32cef5b89b996b79ea84519764fd514e49ccbc4293937a8c5b66f215bb15d625e1de858da7331122618c328cab2ddd6c57b8cb29c5f96e608cb529d6a120e6094334d965b9f42dca7182bf3ec94488b775b16071d1d65b95d47461a3aab16eeb6092f50d1d286c30a523ac1478c35fc4c3054a25d6a5496eeb658a53ac989d6b715d475223dc9f529d6cb1273aeba3dcbf8eb060625eeb04e52a9f75a8c4f54e55897a9d4a7582967aa761b05f61773d4ec2eddf1315129ca8a8e071d097659464f8a0a1c96a3a1423ed5e7aa0a7d764b451c7425eb610e35a14629426f23ea73d5bbae0f19)))))))
(br 145
(br 91
(k 8 14 0x13f8db5c6985aa7e372f24b1f04ca463a4cd2e44c8da4a4ca6d8eef04db958e4b477c949391b34dae31d1b2ed870d78c1c0fa9d29aa172c2444d8a475ca2b49d966c584bdc4d9ae61a12264c3424ea9287d4244dc345995263c547798e86953255681de9797f1d4c8eb5509f2fe6635d2f3dcbf4ca146b88db5c9b5389b25eeb4cc548e93f6b93f3bc9fcbc4cafdd7255e83fb5c3bcbc26586759aea91d64fd2f6b92f4daf446cd33adae13235d7b1b136bb08e9f57aeb978eb7ba7c4f43cc76364b45585ecbd371d75bbd6b010f725e1ec92bad7e7baa4215eeb30549373f759ee13e4d8e6b517e7b89f2667a8514e9689921e7aa98dbbe0224b3f02b683390fb2575bbe263dc46d7e7bacc0a1368eb46d357ee5848b144cef49c4f4b144e3ebb0b597b4c53d3f9e9622cd3f1cd7e30c3e90ea713eb52665e77c6e1af5)
(br 131
(br 79
(k 7 11 0xbb3bd8b2d19a1534db358e0678db35df250bb5a82963687bbe4a43c77c6c5eccc999865acb48791b77c959b012430902ed6b218d8cd77877ad477a94c57bc7418aa90b598a12bb8d8734cc66c6dde43c66c6c878cd8dbbc6b8c35db15e30d03e96b1b4ccf7176fb9891b1426296af78e886aee12e5)
(k 8 14 0x1a6f18697a23669c950d21e3fc04f759b5c669522d61a72a5c24a9566854966cd9088db34f123af75e82375f66bc61aa721217a5694b018e84a952ad2f54921e3f95fa4b364a1fc9292a4b59af1869cac71a66585eb4c56886ccc54c959ac74d8a533469a6c5691d528997290d2372566b1d6623a43d1b86a6c8da4aa521e93a3612b0d99898c3c4e8e7332027898e33c6e4acd53bbc494fb6685daa4b34245397659b364207f539665dc057a0faf12ccc514ecd0a5166cd8d9a7257789924ea71ae66c943f976fb0a79388da9d9aef8684ca4a7da12b32edca8725a4ba3a6689b23a9714ecd12ec59087881f9ee02cd638bb31c5392e638c55dbc61ac3))
(br 101
(k 8 12 0x10d8084dc35e2394952a5ea3151d4350110d4abd5561ea869cb1310d315e280c84435ea95618a94344a89b30e1af101e4e33d08b58cc44d9874986bd54e1093ad5a4d54b010eb56a1a62bc4538ad264ab3c8699ca7d13578c352a1173558bd53f0f09bcd55a13e43a85ca49c26a9f24aa975ab60223675cbd270c34584ca34ad2153f0f048c3d5654b9443a663f861cd61e25c53aee4f0d7aafc2b63a2fc34ceeab1163acee2c4ce9f0f2977a91d294b51562b4a94f92e438a92b57ef580826e1e7726669a1c6989b21e6697048a64b54bc9e1aef)
(br 96
(br 119
(k 7 12 0x2157e53853a94969e45057e53ab50e1ec4bd0d39495562b425d572d89bd42cca72ac29e6696a1d7a2945fbae4a2b4b334ca7099a3639a857e5984dc3d1b539ec87a4eab7ac048da5e17e4c9ecab93a2624ebf25c4c4faa711b5f92746d4e872adeb0d)
(k 8 14 0xbf04ac550d0a52c5ca0fe952c61ac36383f97a63c54638ff0d6b915095939af0d21a559d6e55fbec539660c3236a786a54bd2ccfe30c9b17a5692a97895295864550e7f6382f54a2f536a714a4db1c8a92e2f54e25566d712eab095538b32552e274a563b0c8a89b0bb9aa9c5989b29e2ad75e8974544aaee1a8787846e128735c9d109439d6ad5fc045990d2b4b316a9b558729c4136924aa1a55d4372a6d8626ab32de4c4fb0d5382d4954d8b14b88c9f54f0d04f1fe3616d1b0956190e9b07f4a90ed387acdae0bb87cd48dc643ee922660221d2b271195395a21c7f286630c7194ac341f7274652a2556222c7d3ed1322687508fb26e8b55b957ef50a55385594a8da5f018e84d443b4e1e27e7d2b54d8491b4ac4a95b354fe02b37a84ab0d132271d1565fbd45fc65caf7))
(br 86
(br 79
(k 8 12 0x77c748e87d3bd9a75c94589430c325a08a1cac9294f3514e8d988a747446ddf2578bd4788c727e8db5df7151ae07934ca798c3c43d4e6bc6dea3346b89b63cbd1b11b495aed37882ac8ba1c3cd346ddf0d18e7785fbd41f536cd3ae1e136255ea4acab0c253a6d9a17dd70f19a7a9d6f7a19330f64587a99aa74dc3c1ce3af7136c70e6459353bcceeb978d321a7a99aa710a54afc90bdc19b1d3d66e0f2cd2954e334f5475eeef23a26d9ac78dc049a873184cd8083db1df626ad72aebf75827f157db1c21c9b14e7380c3c21e5a22c629ce6af717e22a95495aeeba1890a6a29c9aa1e1b0f31c9aa1a8a90d4d5ea75b5e3709)
(br 85
(k 7 11 0xf50f5475663348726e1af109b42567010cd86a86254bd435e27aa9c809ea424bd75afc2cd0d78816e1e69acd0d7a8bd7db5cf723a89853c4dea3ac539013c50f0f9291d10e4bbd47a90e75c0425d277ac3686ef)
(br 67
(k 7 11 0xf51e30d424fb11b23644d16f13d61e2a4bd1ea8b7b8f52370121e3d6370d77a9c46e1a1530f46e0213301425d61525ebad277d886bd44d60284bad162370d405debf1f61ea8b879097b92724f013d4435e2d73dc49e1a80bbe36b324e8d9ee07d22e4b0f0994d9170d788cd42444cfa84a6ca98cd44e5e8b1528499a93c6e022374f47c8dafdf6c7)
(k 8 12 0x7384bdc97078c34bd4d91b0ff0f34c2549987bc425612f759b5c12ecd3ee1a4944a92e3dc7bbbd16cd8087d92a4cacc77a5c4fd5243e6a202eb7792e405137ba2dea12e7ba4e1c5ae950d73dd274a932b384afc848cd808a97a8f12f5ae4d44352b0917a9b19a5890d2a4bd4dbc454bd61e25444deaa9202bd7b844e4b0f1ee4961ef523a669253ec0426e7e26e1e938f524e5c4a29d932cd8dc35dea704fc954db364a3ee2a24e8d96250d1b90b346bbec979256b892bbd9af1868bf13f6697f4323e2657f253de121fcbf24e49e5e7ba944a91d97a6c928fb0be77c6d253187dd9484a4f2d25ea1c54ea2829297d4f0e2288c29ba6b3602c7))))
(br 76
(br 151
(k 8 12 0x8ebdc26b0f9883358e26daf0f92bc44954f150459aec3043b4daeb32fc4c55259a9c72a3629e562fdd64fd362cc66a9e6a9f87845afca789bd45da4e6b81e61e29e37317a84758f3318f27073538a93358f1b778d7152c72ec46cfe3987b1e58e4d576a778c342f4b36b87baf4bb538eb1d6f55f8d722a8ea958e1d643e263ae4a3ae2abd2364a93b0d11b59bd50e2547aaa48d9eeb308b5f9af0d23a86b1d8622ac3236d717a2f62aeb06bbad7a26d6b1d079879337ba3617cd726ceb9fbd53f01)
(k 8 14 0x176425d6bf1a6425d6d7109434bf22a1ee12cd7d909454bf80b1c5f8d34d4e53349acc5ea0eb35d7a86a1c29cc73e853bd509598c3868a96ba542ee6a3d552bf8084ab5c86c4c4a93e26d8ecd78c3c4ce0218f33868eb27c5997e53878b358e7b0a53b94eab87bbc3349586a0226ab37a8c528495404a72cdee17a5487f9fa6c9fa9c1ee7b1357aa1a8787acdae45490c34cd3dc3de3a86c058e3ec5ea1b013d484833552c7869ee8089faa49aacdea759ec20286aa5160c57aa2d66c35f853bc44394ef5063a963a10abf7ac041cd4e3358f0d7784261a2f602c7125435e22130d8089ea1c86a545db34bf21a9aa9deb0f0bd3d60286b5c7a853bd60286bbc4c4c58e9494d5ea1def580bdd3f1b))
(k 8 13 0x5e8f724af54047a99b0959b5c6b9ee5887aacc84b94ef508eb07da6bd552bf1f614b1d1664db3602c71ea3dc338a17a8f57bacd7e2547883fd35eab36b8fb63b0c5e895285ca3d5013ed6630c525ea80a12b36b8fb3d5010e593935525ea80acd7e0a18abed01638a7bc45997ef51ea92c05de8701f662628cd92bc40b3a4935abd34ce167497b87d30c9aa932543bd61e1eaf735c6bc54bd7d91514d77bd4599ae638ef5f9ef1d24a35e424958e3dcb377b34779ae7b8d78aa4a31c44b5cbf3de3abd808f52030f13f9ab5e129f)))))))
(br 91
(br 94
(k 8 11 0x7398c6c3296af10ad18a992d41214dcc4fa5058ae575c1c989e24c5257590d90898bc4eb8988fc6459c344952275b154624a18a99495de9135c4be6292bad7f0310d282c5489d6f710a242215151deb597c6c63c4c2773f1be0e40c59a066f97a8d3609f10b3f4be366b0998dafdae1465fa6426cad469122fcafaab2f4cc54448fa13e4cafe668525e518409129d2157f2513f4bcf7448a344ca995f9fa072f4dad5d701)
(br 114
(k 8 10 0x4e449d39afc6c8dbbc2569715f3d9671b24a4f636eb77c244ed2e4ec90a658e2769b5d884a84c50b131d7c5993d3e8a3628b127b0950cec4bd2162a4a9975c1c9993b32e5e305318d84eb0c509827d9ca3232c3e94f3b196991424ecfa3156a4cbae0ef71314965e494609323dcab98a8447cef5893f49d1f5f92b47deef5a08eb26442542a8b1442542424b5589830d23e3e8a4bdc97a3ea34c8b15abd428cb1838b1598b51f58325af892afc55bde3303)
(br 122
(br 129
(k 8 14 0x49cef47c8fa8c93a76bf44c4191250bdd3911236a725fa26ad1de32d7e4eccb7ba267d2265f9462cd622248556913122bf182b13ec9495a8e26e7e3dcbf9388117e6d949562c460afc1f682f79d88d4a65ea713b9f91f0ee40cfd4646cc114e1f5373f588a728c9b0b1499464fd3729979312632946c318632f85398cfb4d7bad41febe46d1f4bca0a4b3f8992747c40aba788c1afcbd46075b06bb2f252a48cba0c9c494b68d87710aa375cfd7e47d2b2bb31091afd240cb3e9b4de8fd05ee99)
(k 7 13 0x25c857b897a64132851f67f1b0593e90af7598f76382665ef70f75a9492650b1b77c045d9ee27e672bebb8d92d1e31b13255ce5d60de25cfb3b63c4c2d5139f88ccac78cbc47d134ecfb397b939166464f1a689d9f672f7938b49e2a730c589e2b54ec0f731cc5273c539538c71cc7f61877bc56b5f073988a32447f78a66370d))
(k 8 14 0x8392141e02425ee26e839ef09236485d67bc05662be26d330163849490a15d70124a40521242692ad0b097792140549099599d6988eb8099490a2698a020ef90d5612850eb126b35fa263c65f2525e90c5606ad1071d6f78084fa7e97bac4fd1f4bcf7988d73ae4af113b6babe1ae819f8f74f8811369997c060625e41e43010732ee0e203214bc24988b1848ab0814ccbc4292ef780baddeb52127b84ca76398ab265d7217781deeb5f9ee90c2606c518e7b9de4e440cf1baa733b2ac78a64ca40c63a06ef2062acf644d2f44bc64a484938e7013c459aaa789948083f8f259b5de3255689fc0c51c9c0774dc0ebf2f20644d039f84fb5e36f12be27d86f720629d764b8e620e13d130325d36ef5a89989981a3691186277395349948bdd8b0d))))
(br 97
(k 8 14 0x1253149718abf046e6a9f2ccc798866acc2ed9ac79285a93a24acd2d5322d5970f0bf3354e6bc6e1af118235e3631e26182971962cce560a9c59b5c8da5e60b1c339ae6394e5f8b3394c758d34728a1b94a7608e565aac53878c951b1ae53cbcf28984ba7cb35fa661ef504ca3459c9e3621b1b6b84bd4a66c6d8f011d62bf5b8684f9675b3ae021ca3155f59c3c2fd162fd66484e5434a4a6286cd53e4358e998d90114ef508dc3deab308da9cab9a8b329dea2367f25d6b0d0975994e46e262cca72ae1ae5608c516a628c5989823d4c52d52f0d12e529561310fac1afc354ee565bdc5a98a46cf716a6698aeb5986688da4f4952c058e4644bb161b07)
(br 85
(k 8 12 0x434e529deb0f02b48581c9deabf1094296a728e5435037a9033954af70f187858c3cbf8184894b031037aa4e62b95ee40d2724e5f26c20731405eea577b2c3c5098f829e4ebf818ad40c4850d56bc42d5621aead10a995fbd61e43c52c0c93901528f140c93c044bc25d6ad77d0c4855a47c136ad5ac3e1a0c134c9787c4dea0569c49b31626971eaa78190f1d6589970312f13778ad294c516677bd411f19315ca77c4c528ad244a7a3e3fa95eb0315a3d4c56b99a2f4f548c35ef3902b5eab115acd09d2b4a515a38b35e22cdeaa787893c350124e2cce587bd43064f030713161e9b878d4d0317b0193bad7e2cc4361ef140480a12eb6b8eb27e75c4c5891347875a157e29478bacef0f0b187cdc818ad23e1e29626a72023ac915f89158c9ddf25)
(br 79
(br 157
(k 8 12 0x11b1ae34e36f13bc56a4a32c5dc9433839ab485335671b77c2457c3f82f50a66accceef1463f90d485a6d78dc044bd4777853bd49294ed363862afc86a4234c7b928bfa1ab42c5a61ad7f1b1199f8bf20e9e4e525afa8daf031ea131314f75f34ca3869494c44fd31af87b69c341cd5a5ac065e4345f9de216bf014de36f725e589090853f9765899b1b0975899b03778519255db343bd9b1b2be10b690bd4295b5f66c0e0219b190b58cd248c901afc0c2c612ef0a333602bd13d3e91250962e5758ad14a5a9cb512beef315ef07)
(br 151
(br 94
(k 6 9 0x495d7072a2908ef29e630318a86bdc14e9ec3d03568699de7b86bc48d84dc0ceb83881830d7e369b638eb46dae0ef56a9499a36d73adee3bcd713292bad7f01)
(k 8 14 0x32d0719a528eb729ea434f55ace440d07a7903406663d46bc056a850f187a0640e0f25063c3d037a9394c61a40c699370d7887bbbc40d8e9b80ab47a9de80853b1e0640ceb839ee198f746e6e405035f8639ae7bc34568ad5391b32cfb03698f13d4eb1762b47175ad49e8f186ccc26de275c961e1e2494a731c75996e57ac3c69865c3d1b7a91b77869ab4c51aeb57bc34639ee394a51de69936ad53c0c6597675c1c6693a5288d9d67bbbc1f58e9b56c04a34d20e434599d6e5818eb21f0d7b875c3c9f9d7030f787ce417ea7818a71165f14e7326ceb87cc5ea2423d66b0f16a929314955a29deb031365a97e2d4892fe6a2ecbf3dddf0d7885dbbc6b9ef731d66bafd371038398e6b8eb5f8ad1aeb57bd7e0299))
(br 163
(br 94
(k 5 7 0x15af11e30d1468dc0c35cf72fe37011ee81a364d90f5d8b32252512566c05d707)
(br 76
(k 6 9 0x236f13bc57e36f71ee495d7091ee2fc5ab5e370119a46dee335e246c8dbdc5dafdea4c45fc945997ef575c3c77a1e315462b59a7bc0c5684dc056a3dd8a1eccb2ec9b3adcb07)
(br 166
(k 8 13 0x84bdc4050a26d5acd1968dafc81a8c65a0e5a9075390717675c3e4a15aeb46e12331e277856bae12809ee1969720c7b9aed3818c521a92a3c698d375936ad0f55f8f529562cb87865ac44bacc4d8ad4c5d6b52125aaec81a9e0f6b07aa6ceb162cb8792b28e063ae0e2573743cbf34e36932368f9ee15f5899a7bab4a38187bd7c8c98a97838a517e1967d58bd484b9438ad43c56266c961e7b1de848eb17f1b809ee3d4f11ee78949434e57ac6c3ddeaad0b17ab2e1e19a909eead0f558b2c8c98aa3819252062eddea509b86ad4c50eb7798ae5839441e28b26e1e3d4c710142b5cf78d91b425011ea1a5d70f0a735d6266c0d5a0f5878eb81ac4bf658598d740d5a434e55dc2481a9e0e63)
(k 7 12 0x2073921f250e64d90975c6c84a4b0720243d0328e7243e4a3de366584d95acd3de0f6b0eb147039c84dc3e4a43d9643cf78d91b16aeb83a4c4055a15a5a9eb0f1ef039c83c56266c3e4a3de36494b531475b960e7b15b3ae1e8187ac3c84bad03a191f19a176b17a95b78c3e4a13675c3d9626ceb334c73de3640d0d0a758b960e63))))
(k 7 13 0x1d70f1d7030ef3de061ec435e27aa6ceb87ce48f8c71463d9d6d78184d976ef09b58932f50cd4cbc4eb87c947790940e3ecb03bd9a7babe244cd4c9033dd7a4b27e315eed73d9960bd66b1c90c0d36485390e22d60292cfdd707))))
(br 73
(br 151
(br 94
(k 6 9 0xeb8393186bbc2d4a786bdc29d5a2d43da9e1af10a53adee6b8cd28c6694af75382651e44a9477a9c4c94e9b638a735d7f01)
(k 8 13 0xf740d0110a6095a8b1de43dae19a3eac478a02a563c9432dee23ddeb519a5296a3bcf741e7241c659e30f92843c8dbddca1f58ef56088d9eeef56a9c779ee3bc52bde9e196f7102659a6ef5a9073dc334a580a1b1b09baac0d4e41c729e275c3c5398f03928f73bc81a034f20e3d4f1878c781c9434dee34c86b2ddeb52ba5761a7299a22c45bbd5a26d6a1de6d3954aa728d347b80feb57bb2c4064e40ceb83acdde5f9ae1caf711a4d9a7031ca8da062b5ee2b5a6ef5390d182f51ea4c60678c9472844cfac17aa9d8f3b2062b5ee20eef3de9e43c1f58f039281fd1959996f75a893a0eef1823bc6d56c0c4351972bdc3be2686836ab606f553ca47b856a1e69c0ce52cd4e1470d2cdae40459bd42cca7c6e4f035f8d329cb324e29e06bf778e51cb0d4058e99))
(br 157
(k 8 12 0x809671b0aac05258dc0c89851a86ad07aac4de3d57ec119a5897e51c9606d709ca9c60c4dea28cc1132518939f582bf81b1c81a2640e8649c69a06a721281a26c7929276585899a58d7f2727e2c4cd93abea71ea57e1ac78dbbc93901435a6212ef65851bd53144d0d9c8afc343049acc57f0321ac716a6397e57d4eef8dbdc28d7a2f4e575858a5c5398e519626f1ae63d7e06434bd21ac714ee57b91b49d1316a6394ef70e53392e294e563ac5df07)
(k 8 12 0xbf7ac3c40656f70a36b92b7ba1f030ef81866a9c45afc7ab061f430f73ae263dc53bc4f53ae1e44cf714e2266f6bab46b9d6a381ce4424849d727778eb89872afc5f962c7093d6d6663bc4458b144d36ef3ae1f250bf39422e1af18790d16a5fb95ee0735fc3cf777b2c4343c962f55386088558bd47a97a5288f66c058e434f119b011ca6392759bd57f1b11b32dee29c69c6e0618ae535dd60b169a6ccb3addf07)))
(br 94
(k 7 11 0x8388dcc61aef087a6566518afc351953bdc31c4da9d5a2fcc719a4da9e1af11ae11ea52b4a326d8e3dc274892359b551ef1953853bbc8db5ee63dcd7066a3d4a56936c709391b1b41d9a2d4cd26aa57ba9ebe132a329d7f01)
(br 76
(k 6 9 0x59bdc5d8f759bbc8690f34cf51ef0159b5c1675f7b8bb335de3d4669eb03394b387a9c0ef272cdea4fd270bb9fa3693c3475c05debf07d49426e064961ead788ef09b3bd5af1868569ee5fd7e02c7)
(k 8 13 0xf724ebf11640566d713a0f547b4cef26d5ac70ad31ce587a0e31e02334b5395ee394b315ac77a82273f78ab5dea70a314ab37b88dacc52aedde2027bacdae3bd0109b86a033313a5290d56c958e1dea10c545a8d7e20677d551920277a0e7bd7cbf538e53d4629ea3bcf545d3c7797e3d50163ccc59903518ef136c756c9423dee1370d6bad45a9ca15590a249d668811b477a2c43d1636a3dea31cef4da9ca34d176598b35f88f838a37b8a30a380acdae1f448486bc55aef13177a0e304f14c60725638c71670118ef70df031256694a729ea2b602ef53cec28cb37b89b2ec92acdde4349b1eeb36b8ef3d57e1f451bd49288f1e29b77ab58e232f714a72bbc928c73bcaac0d5af11278695581bd54f29)))))))))))))
(br 97
(br 130
(br 91
(br 114
(k 8 14 0x11e68abc97a6ec715213f4bac5724fd2325da214a8aabc91a2ac71639592b6389b0f72b0a52c5365cc2e7e970b12a499296922a491a64a541aedd31f0b94b842d3252b443e9d2b96389925ca55dc5c529522cc42a3eb15c89f96c6f48da22fc5facc1f62a27c7f23d4b1708f528a959cbc5a8b34e9374e4bb529234cb5e031b1413e89d5988d27474a5e4613a7114a549f4528fa14a4e9bd1e2a57e2a5670104cb2e46e905d13e7d4894948c42c65214eae65e29c7d12e8f14e25d1e9fc344f93353858ad49747ba457ec2429d257d2eb98bbac50d9632e5e8f8274a99f9ec5c91f20da280a96662fcb31a24763280a6e4606f3ea94a1c8c4e93d428a95face3613abf286a72cc5f93f539f429c48afe670d25e5f899a9d3e59c0448e7a25eb310a379f6324849121497a1ae5d6f7)
(br 99
(br 82
(k 7 14 0xb111e4887b984b13ec643090b44de223646e568f58bd4057ce44690a9f8592d95a36f59b85d836cfe72f58990b48c5dc5c9c97713226fda4a844e94909758a82598e88d25e560e64acd68d1f53eb911e2752e5491b47423d432d276930121642d3e42d134963a1369f7b91d4b46f25e02d1)
(k 8 14 0x176598378b73f4ba84b11624bc9fcada24ac95a0c9793f95d2513508a12c57212eb116611b9ca526d9fa85ea850bb4b9524fc971364792b2ee462ee0e4ba6448d2b4dd133e90748d2b41aa5a223a832267a8e98ed6c89cbcaa8739597644d09137ad94997c74db2312b47d137e95b29a9f8af9bcadd31501bc73add648ad153e26d2242c854563a44c835dc1d4247d5514245497bc5364bc744d891cfd2f11d78cde168da7c1fa73918a91d2a18a8e94bcad728d2024d923203075090b16c47cbe9b23e7b1363dc1d722143a926a10b99c90a6f5992b216f525699c052e9d))
(br 104
(k 8 14 0x8b84fb2d2b8f91f26d2b9fa5c13241d3e730674f8fea94687f25e35e7e5b12f429bd237e891a6e9f10d21a8d4f88d80a3b1711a62cbc48d3742b5c14b014765e2ccc59b82254a1649f46cddae7f78c6c3c51b4fa56106fd5092242c8fcac8ea36f12ce9591b83c054aaf04bccd2b8f89f48e5e089404de4fe2691cbc8992325e031747c8fa5e4cc398d72325d3e20e7f074689f1d29723425dfa45d1b44d1a912264bdfaa111f7ea658abb1668b848d0a9b1234694ab1c6d3e1648da7c9188d9fc978ba9602f7)
(br 89
(k 8 15 0x2f60fa9f5cc2c53d5f4be92284a97a897d250d62854c5c2ca024f89f13d23495288fa6e53e4697d2483a3e2850197c351722e22491a4a42b94453a4842fd0b4909d5fcdc2149d6bcfc5493a4fc5c2a656216922a6022e4524a15ca14a97acbcce2a4c51ea5252f45e024fd37788f1406222926f27e8bbc5729d0911aef10df01a4a94ff1b09f8b7234d827491214b72f12f2dc8eb64354908527692b929e3c44e90a48ae6be5b24257e932313d8ea02bf8dbdc7b84ba7d370df3f838a54e4b1a72910a124af18e891214a19ccfc4b896a72971febf2b8b915214a115d5254a2153a6f18a4eafe5eeb)
(br 84
(k 8 15 0x11b04e91a3ec0491bd636176536028d75cbc4b846c055e4bcaf5d85d93e8d75c1c318eb4fbdd1f091913018d897aeceb838bb8f9331d69f405ef0d236758a158cbb172448895a857a25425fc6c4853a2d43fafc5789ea18dbae5e3a44b506bb10622a52a0d5e4bd8c20d5e4bccd1b8fcac23f2b11f4485b5f91f4187120c7d5cc2d2e1071f077509070b578f10b6a71e2b908d3b8cea1256bf8d87b7b8a12461657f2b17e49846abcbf3b83a5728d3fa441c6328d8a19186b18d7e9f75846c8c8fa26a129c3a63e835dcfc2c69cc2ccb4b963085b8a56f514b018d91b0a580b2dee4ac911724489d2d4a527e8d2c8a142a7dd609f1fe028d2841fd2346a9c8fa0d7717)
(br 79
(br 139
(k 7 12 0xe23a4fa530c53a6c6838599697085ad862bc67e10aa13162a9187d434c50f53e9ae62cdd233f86b8a550cdc5397250c8c8aafce71b0bf8dbdc48d3356e1a928a580850a24469324494323142977aaec27a9d10d4e8731fd728d0e2b507d5a8f2488d6234e61cd0aa1af89ea744f5728d2d48695f9e86b1ce32a1918891d23eae43993331a852eeb)
(k 8 15 0xaf1ae294509ea6d97c6c2d450a149da48a1446baeb0fe48c3f6c699a7e91d742c6e950c555e12d74a23634cd2e142294c574d25771f17623675cbd0a5c88d91520cf15790b4b976890cb20c972ecbaa12658a4044cbd446cbb3d4ba3dc91bd4daa111d4cb14839764b8ea17701289f56a41ceb1d662c44449d63152eb94e93320f1b0b997bac25cf725eeb5c9e42163618b0778842a6dee284b975cfc3150197aed1b210bb9fa662ec2ee5f231323894278cfcafc1e3625d33139afcfdd609199d6c226bf1b0910734e5235f99badef0d))
(k 6 9 0x509225a8993fc6c4fd225a836cfd622372f11d369d27acfd42bb0bb8f9393c448d42bb9f8bb83abc57a7e4fe2eeb)))))))
(br 131
(br 55
(br 99
(k 7 11 0x23a8ad6ca288b96c8cfb1294291574c6c4350a66891c35e21af237d8d774d448092f4fc296028bad83a522122cd80d7e361214e529b1cfdf71912d2f73945a3611739919492c645d6e5e24b535ac1d2b12948ea85175b46c56672fb9fbf45be6e1cc80a2c90d8e5e13a52871509594a8715cce434495529595ca7e7f0b)
(br 104
(k 7 11 0x96891789c497bf49b8fb27ec64660210a295172f6bbdca09fa214c5282fd458fd65c3c27caf4a89f46929a287ea174f486820853988d338a145a7c85abe6f1b11b5393e7b87e8e2fb083244957489138c2d5e18b6313eb58c5b1bed2e0e94fa3429467566a6476d627eb6c515e599424fbf4244e2479714fc2d173f)
(br 134
(k 7 10 0xd72cc74a7d0f29e9993927e7e46d0f1265ea7cd778a2c4d91685885cb5f65b523879233a6669721646d637d99646d0b74abc35d6a26c8d5894e122a724c5395950a350a2d4a113646ac59610a4fc8b4bc7496b5c45a4c6693a6289b3157b5938bdc27e662d53913e27c9d2454ecd2341c55f0b09157b167eeb)
(k 8 13 0x3f448d370f15e3f50ba78fd22ebf1b11d4666e97bac5790b3ed2e5acaf8d95943c389425c8a574c751610b390a738b350b19a78b15d73f0d75a91d27457b3457a354211aa135d7226caf2164da5c29c2bceb97c0542cd0eb8c8d785a7566232852348c91238a745b4e2b513a2169746ae53e25c4052e9b15e7b9268093f13f2f75c644b9015793f75c2d2a35c45ae41d52aaf1d6b312e459969f62c8431448bf5363349fc64fd8d8851226689127cd742c6410afb5c92afd314159a4a44e21af494fcce9b7b8fd13e48bed5e35ce91666b887c051e4fdd29b1ee454a4b3603191ee878e99992f46c4893f33a48b323c9c93ee99fbf48a8339ee9121e7b9c67211e38a467e9082bce2912429f78b151604e4e35357b15d6bd))))
(br 82
(br 139
(k 6 9 0x29c7d90b4cb1c11d45ba67e2ee3e971167588b8d95725c8aa325492eeb658eb1a30b1492373d509a28d106a942a7c25a97858c77da3627d1d29d250fb25e3349042cfe32831224ba55d68f)
(k 8 11 0x20c8790f58ebe4c9d2972368f90a9f05aa3dd623d1643c3bbed5e15f4fc6c8dc3c2d51e4fbac27c91406c28fabe92b31d610a9f4596122afb3ad5e21e8f1d29f13eeb14e4faec8fabe92106e923c6124474bc67ebd1333d90158c999e49d4d9f627c8f4048d08f80c644bd395ca4afd4590b282788fb25ec2b915f9caa23cc9435c9f4b8d74e49f7dc667e23c7d8d778ae48aa5a7ea5415f3bc6d2d7d9394bc42d2b2d7ea842729b879394650b4790b4cc0692c708f042a36367ba7ce61ee73214a911f0b13e3d8fb47a358e43c43d1ac71068f26e658854650b4188546a7d163ec8e98a4b53f85a848c93f85a0d5e3dd5f23a8793f43ebe4fa2c8aa5afb32d2ed1))
(br 145
(k 8 14 0x202c7090a9d7617a90c75ee1428b139406669b242bb63cbc177334b81ed772d4cd8e7bc7c524bd4d8a7acc5486759a6c8b2ed0e12a86a6d532cd4e196a9196d12cca78fdac8d1434d28b4b94907b5daa4fd125a9a9e234bd9ec99a4a6d8f0f10f474abc0443a44258abc3d1d4049145c6ca798e48501abc2cfb3887d976176a145a347d976a91a2fd10190c2d32117014344592ad165abc9091b4cc26e932d484f246c236a3330b94698a54cb5a27e83cc6c1e63655cb963c2c2859a5ea6c68aa45791639976554d12ed2ec52429991b17a792368790abb9e93d52474b44bb96a34fdac8a48bd9e9d2790cb46b44fd4e42f48d8d9d27ed5457e36789fa435d2bba2868c3c5e9fa74c6c26e924057a90bde3a9f)
(br 136
(k 8 13 0x43ca1cb48093f3313e6b976879335485e8bd4d89f46db46b93e27d1a2ed2f435c90f25c8793e8d0bb7daa5a21769f2bc87a5d8b21027dd657976fb25e8608f27c5d99675abeee83998f73ee5f0d13e27d2e13e8b23e4fa6cfb6388332c4e6c6fb5788326e7dcbc6bc7c459214bcb1c7df69f7b92f7586392ea911a2342c962429f45792e955488d62a2c2f57262833af6029b286eb87d4c4b84b539b1bed8e25cb1bed7626697a7dd717)
(br 73
(k 8 14 0xc732c4bc2c8784fc2d2e4bd5b12f0b6393f31d5f631f613efb7ba1e25d0b639cc9798e7b846b1c7ba7caf9b83de6e9f05c942629a2fd8e93e6bcfd2e25cd71fac732e1e8b042a7ce66383c8e29f31c8e18eaf08d688235d27890a671ccf29f9b88bce4236e239873afa7df631d3f27e8698f5f87c6c2728f8b862d4c48566a9abe6e3145497b490fb2551f1708d578794fc865e16b3909f41c2c4790a4f50d78a3457b142795e4faa67eeb)
(br 46
(br 172
(k 8 15 0x12f3f2169284dd8a85cfe4222462a849ba36369f2369289fa730b31642af04785091b2d4e53f1b13e47cfebe0a975a16af0a9316366593f85a7e6e344526362e57a4a9a2fd8790b2a50d18a85c842e61665977174b90c4fd664f8d17e84fa84b94850d3451a10f0f1429f54a14689d22ec8d8e98ecdebe4b5257e8a125c9143c286360d68d7da7c4faed5213e1729f4bcfc5788da853f3785b1c8785995287149af9f69f7b87dacc4fd637da7d8e1970f20c0a99fd8d3efb57887aa50b32cb1bed2e3a468bf5771f)
(k 7 11 0x2365da3c59854c050e4054e18f1d57cdc5791e4bc5390d3451f3f5d88da3daefb1d64fd7625b5f3f58e47cc757a0c4869a2f44590e53aa43155e21d52d11257eb1e8231c14e7b54d4c2a48ea9da229e1a8da884a9a263a34689724a88731d42fd14e2249511675a850ea9a4c3c21675c75664cd5f639334b61a1d70f47487a1e4297))
(k 8 13 0x2cc87a2cbb1421393a67e878858fae5363ed0b59b1c4a9a28697a13a4ab1d0f3ad668f10f42895106bd4d8d120dfa3ad0f2668da3a87b1c87aed1aa723e34441a55fa27495858869a44a9d58a31480a54a18fb9fc34a99332870d54d21bbaf4509d2c746abc66885c853a3f52a3ecfd5e885b34c55084cb34952169d0851c5167eaf5060718da16868bb8b95b42e7f2d0c78b868bc468a16373722aa9a2f3315e334bb4c8c53885db44a142c851a9f)))))))
(br 123
(br 101
(k 8 13 0x46d2f1253d4c5a694a1174375c3c4457e52a1e97c0422e9e5fa5e43d1f20287cbe9a4dca1c3c5790f54cbdd72123a8fa5e50e1e2870f47d2e17e27280a2ebf3313545c3dd70d063214cd2a57e75888ccd351e52e09ad0e1e8fa5d4b170af286975283f92ea912ecd1174ba9602d110d998a997a3e4045fd0c68c7c8ba3a25e7f2fe86404fb5b4484d687170a9344b9a9c7d2e2e425e3f190a9c7d2ed123287a368ba5f015293d2370146425d6a46511549722028cabd4b431335a93354c35d6e5)
(br 126
(k 8 12 0x4a9ec5ae4b4304b8e537cfc5e9caa58c8b1344a592ccc6ba3a8783dc3c92a94b3b591dad852b5df72f09524566394d11ca954b84bdad360f652af4acaa4548a55e9675355805348ace7a9a848a7e7f63097b5a6a52b95f71f0d153872afd5212a5cb954a0a996d7d2f25e931a2a0949214f25fb944a843c9f4299a79688d750cd5671b27a4f67212268cf4489a319728bd15272cf42f672c526b2527a14e42cf525879cad1ac868d0d191354fcd192c3e1215b63833ac45f8ce915e89172c649fc963b23)
(br 76
(br 141
(k 7 12 0x12a6895253a34b52fc3b91629cc61dc5f9428bb58853c4cd68a246295226ca949878a6ca9316221e29ca7c9e9a23c5eb0f3943c66e5fb5e6ab30a950cc5909ca2a4c5a485fcce1a13efb24a7aacd0d0871fe1ec59abac166629a250c3ce51163fb5e6a0d121686629f67f8ba9428b371ea405164fd0e424954307f42cf62e1ae4fbd450e1e6bc94ac9ca6bcf66a56c5499b572b27aa8a668c58ed7e9323)
(br 151
(k 7 12 0x21f430d12a67a929019aa42214a913ecda4c8c9b89fd0c9b0c52854a8b87dac45c52c76be4d459c846b9ca9c96d3d6428ea2e6e4443fa94b60f321125406a262c76475b166578e53f93e4e4b651456d239ace427e4659c84e6fb16a7d8728a98086b4fd0c469f48093efb4a8f540492a02712a5662cd012bc9f5082ce6b0f1fd8aeb)
(k 8 14 0x484032da5176b116eba1c3c4fdf71f0d14489f75871224eb2e843cbfbb853c3d01af9ec5e99a909e26890d80a24eb9a8c752ccc4feb60cf3f7d84e67e52bee87172b63167e4d426d66545f626daf3f33843d0135e6a35d0f4e6935f03fb5eee474d7afcfcf64e51f13610b7b1ce6ad70ee4f8bd489a2c5ab89f1175b13efb3ae8723125167219b880abcbf09b3e98b0f1a24b9d69f99862aacfb18a6890d488c72cdae25dcb6b8f814abd39603511a2c5202909a2728809e4d14fd0e4654d5b48c928b38089abeda256d4f6299c3155675d5c404bf12e9f7dd0e2f11)))
(br 136
(k 8 16 0x9a88727e7b1b4bc8dd0c1069f8c8b9106d19e94392a947d80a94adb6a6abcd63e9b89b3ee8650c9b09f8fa1aab998539728d2fe374d03ea8686a7e663ecbf8d899a7ce58b9391af373ee5f5b0d19eaa24f52521e4fb46868cc8c9a935929338689183ed5e668da7c4fcbe3225ee543c3194a2f4f29fa1bac8f863c061e43c2aca9a6c7ea627a346870f1cb1f9187f1caa2a7a2a45890d54b9666bf0a92ce7a4ce4b0f14a548a5318bf59c7eee394395d72326a3ae4a9ec3c153532ce026bbee5e7b)
(k 8 12 0x7f2fc9f13e5d13e6f152162c7538910deb14a86f688b92d4a9345134d2929ea869b87f2feb62849ba5eafc64489e2689fc9c8a118eb268aa4ba34526b30599fca7878538ded114ea14f868d349bd65436b8d1728689fc143789a27f92c3cfb8ba94508a1c3d4e29cb33f8599425d1ca6f5f8bd14a91287210de52a853eeb1a22721a3596bcd64a1ca394d79ad6e7a1af57145475675fa48d70d7ab828d24e5346be9f8c829268d7eb30f3943957e8b07aa94ff1714e1c57a04f9aa854a68a7e8723)))))
(br 135
(br 126
(br 107
(k 8 15 0x2e4de9104ca72a0d34f61752e175394a62aa1173110bb25e929c92258d0ba08b988a944954a25d1511ea55088d2744fcba8aa849286f1ee92a55cb1c62972314b98a94911ec52e54abd0610c349528975cb94295224c891a484994a91286a99227114af192884cd42732ba9d241766a52cf54224c10b492e94aa109795c448d89326a9d29656f15cacc1c6564d4559767e4bd2b0b94a943358a8bd0851ce6a88a6566d1)
(br 99
(k 7 11 0x4e49ac265624d15273238988990995a5c89c544249395acc4b52a4be26a5a4a841e3354e6aa1665d234a525ef1a4ae453e6a23c7b9f9234bc8dcfe264d459d04455424566b4995b442e4a578899688a09f485a56b30b15994a8f9783d9091412d7513dd3cdeb13452b25)
(br 83
(k 7 10 0x12b4bc2ceb32314a388b329523491135496627ca08a5a4a5454c4d0995a8411b3f22695a75525243fd0d7a72966b9078a7c2a5e32b918b1152f117a5493e719f96725036d0d2b07ba191e719f888cae2a4ad664fd2b28659c948d996898b3accf646d1)
(k 8 14 0xa139462af42232b4d62a91b448aa7e918c55e9cabf0509732b8a8b90fb2591a7c5c9ca162952e4a117262af45cb94458a797d3ed1918b919a5ca84bd0afa7a26d18a91b29ea9c9446e6b1f2468fd9d66870e214c4d4a59eb2d420b24e6ef112230911a52cd5723343c5114eae42e44eb2c8b95a26c554895d244ace2a4b149592b2c45da1ae56650d330b3acc8c24692a8a22526b284c7c3d997131725295e14b394a54258a822e622284b114b49506265a49ea835d223555dc58a235784cad2a2c42ca944b52b2e88f1854b4913d2e90958ae5ca2e4cd5645de57091971314950496c26566f14f27aa7dde57112a2658a8cd6269584a8852557265c268644c1eccb3e92b599ec8da297))))
(br 101
(br 75
(k 8 14 0x4851f48d134e95e33aa40df2380b944b47aa7552689437293c0dec5485d6888294e641abcafcb491859498b92e94a406229d548a53c5a24442e4a5a6935ab875966870172cac5f88d314a92e8b516a5ca6c5c9a286a34274b23e94348e1aa934842d0c91a434d18a295eb394452a8b093a186f11a62a96560c58accc3c50155d399a8831f48d3154a1c4aa8baa9316232bbb849d0c2969a1726917493296af2b1e23c57272cde1650c1a5162ba96d669a889599c939bbcad151394b434972528a546cd602029a360335485eb5791a7c2025d2969a889113444d54d80a228d1a252aa4a0a22c5958a1434a493d3ea1a8d0b24366aa91eac59192b55c11ee59a93995c0616294274d252cd40beab3c90152bd68717)
(k 8 13 0x1fc7592b52a0cd13947594a8b14a9f04d51a895488aa46bbaa57e4ac4d55995c549abac549551e53a14380aab35066d55eb494684066aa4a35432325672a2b374f99c4551e1eaa50b946942234855599c4f51a28552eb4fc5c2a4e5958669fc951eaa9395123954a15301152e58a8d12b2899eaa913a19aacc04f54681e53a433fa7e4648d3750c286bf2b45c958a5a1b940ff5f918468ff5f9587fa1a7c2532baf93e8baa5d6a7))
(br 136
(k 8 12 0x117598a745cc735d4a0e2b366c9450d2e548aac54a55e9666388d6b895aa453af4b335cc73dae45ea2e24a89166719ab1421d5259cb34bd4e257774b94f638b913659af497a95ae46c8a94a27d3743072a7d367d2cc979178da46d74c93350c998d12f6a64cdca9b13a45c45b5c9752cd51f010975493508f55e6b2b808a922e11c8fabcd64a1534ac5c9590aa91722e49529c95a5f672c966274a52551f359e8449729f13592847cd6028725a84a465ca02970a9af4b3438994fa9e86eb)
(br 76
(br 141
(k 7 12 0x1354349ea9a9512b390d72ce92b11ae2a54e598a791c845085d4696631d4a53d5f14e6ba6cc791c0424b354f8892ccbf26a9f9b923089284b3b6cd43fafe2e48cb343854a4ca528686c8c86850a7cb37acd54e13d9aaccd16bbc411e50a7cce0c5286af4950c469cb374384a96686cd44357a4a93e7f2024d61a8d1e25890d9aaa54eeb)
(k 8 12 0x4dd134f49b9239e86bcf626d114e89c3452a4626b23136639539ac56270111648cceb583c5019aa7c167354f99c0cea148e6aa70a545b5e5606735e573950616f52924d58a2828713e5999dea4d49aa1e02eb0a914e6bacd622a6b39081ceb32b153531ae63a944e94b4d0fa438bf8b855977350fa86a6d4e53d8e1ccbb6bc8e0229c8b31c4fa246b98e31d26334f51a2d79acfc252710e2d7274f59aacc689664f8d12cd4e638d16bc8c35d6626d8e31d5235d1d286cd68a95e22cc9f2ae9ba1c4d51f1713e42466cd4e22873554a9dd725))
(br 141
(k 8 13 0xc70a72ed3e72a245a97654463ce54231d6245c2f4e24ea9c68b5de33f19a564cd808a726b1778acc6394d495398b87318f397a8b33447aa9280a4b1735de2a51ca4384d5394a9ca4e61b5f5384e9425a94a58d253d16a78c962eeb1525994a1af351ae63ce41bc5d14e3da367e31ca752d45422cc9522e9a8a735e1b511664a8b30de956bd256211b512cc53c8e4224c92a1a50a7c4d53d123abd24abc9459cdd3e672464f4b959a1c8686f10dacc8ca56883d9273f22e436b27ac8d521273f48ca54f8b7c5c5485b3fd7d66a71425254a14b430d252a6c9ecd566295a2d77888f2841e3572853e6712a4785d55d7e4f542872beaba863c5433f89f2870d4695f27f6b54a9dd685)
(k 6 11 0x2947118e42d66b119a216733356635cc745c859cccd52c04638c50ab6296a71162f52767e0699acad662ccd135c95c5c4db1d4af11534389f2554e3c62eeb))))))
(br 139
(br 101
(k 7 11 0x1eaa51ca2a602bf14a8e9594e51d7489f222529642a4b91728d2953e1168d29a88a757f3580a5c33915142404e946c8c46952234a152a2d3e3024551a54a2c8aa3d7f1b08d23246ae413a4292f3d4688325ca18ca9427506508833186b1f4e952aa53eeb)
(br 116
(br 99
(k 6 10 0x91af41430d428b12cc4fa5c12e5d5c9fd2a14e4fc8d7b350b3509625ec649f89aa2a9f25d7222b1b5389591e9711633a372358a3419d2d9589fcb5f62849593f4fa3636a9)
(br 117
(k 7 10 0x8f07f52cfd1d236234a91fe7e4f51947b9495a4615725233232323c66b2bab919071236bf2b478a087fa4d7e3624c3c8b99a8b95291c9cbee5e25a5d0a93892578cd44693d389532311e27af59187f7da967e9f)
(br 141
(k 8 13 0x1caa910a5e9524548948d1a6714a394f24545b66ae514b1d469fc4389fa64a127e27a9516478bd174990f24d52346a9c2c29aa93153c459a166e53e46a53fb5c14a47259162f4a92cc84a9225a2e67a8d888d111a7949c541fc8b2e879284bd0ce45a366b3f07d0a61b48e8d1e2793fa966e09faa66af51525a88d42d64548a5469cc5662a235125989aa34a7cf54a7f7d8b32a4c50ce459c4a104b3f9e49aa5a0db713d49f8736894b599ea36469f18a16691a2a8b1fc9a2cc9e8a1a4c551e1caa72a46ba2e7ebf)
(k 7 11 0x11d04ca3b432dac6e50ea468849c5632ea7c8e9ca5281dcb9234ba9f3966b0b12db181766b599c8589725294c5b0d19ad65cafb23a1742e97a1c4a14697335084a2a8d4f6e3231434b91ea54f855d0c234b9788479748d50cd423de2a56ba2c54956a1a5e113354451e1622c8ea80a863151e8b2ad2f33))))
(br 76
(k 8 15 0x48478b1c112bb7d8478716ba2c6b93e47aede33f0a99f93948c9fcd53eeb08e9aef15f8bf99852967011e28acac5994b0b639151ae53a24fb14ea55d8fb75cbc12f3580854cac8abed8e47c6b872a136f539fc3e94e4a880a128d315129f22a4551a62a3d7613547c35d7110fb338e50e534552672f8fb478549f5432470d3ecfe0a73f9254e53547bed8e0f19f9663154a8b21c3c5125a94a7f1121fd4afb0a73fc8dae404fb142893ac3b9152cc8e2ce6e1fcc77d9744950d788f1285ea344a12423c9e250bd66e25462912389a25d1a2790e2b50675d8f536966255453148d8aa85f735202629a23c93522a75a35f71118a0ee7f4a94214e7f3c8a735ce54044062a4894e5d46c8d3e4946bbd50110d404d73d5e28a91d4054e549fd7f1b)
(br 71
(k 7 12 0xf12944b556bb0528a555a2de27d9773f12a9f841a742b25d388a2b52953eeb11a6394e3148d0fea731cba29c348f53acba9f9a8eb49846c0478bd54a50c2e94e509151b52652a348a8e535eb61661fd4b7fb195b9f8e51769f31ebf357d88d1668587562a6a8b1667f5fc6c5f92e2c6fb638ab1014698b1512a6291a58a5d764044494f5994a53cdafb8d95149499a6b0d0728ce8513ecd20c9799c65d711)
(k 8 12 0x5ca1a455397db1cb7ac6bb10d28a434419f667194fbac438fb2ccfe02366e5f52a2c870344b6b3529fdae2be394797da4c72976a905d9b9f63ae1a91a345e9a24394a1e269328d72e4d12470d469fd4e0bf590ee5d24c6b9a24d4a550844a84a57acdc5e8fe54886b4421af13d6e21cdaea146c8c388715a8a90bb591592ecd4a5508f5344ac94aa146bed3e42c7f11a21c7527c8d4589d2ccfe4d0933fcfd7f1b)))))
(br 107
(br 141
(br 145
(k 6 10 0x7f1cc12c990891f54a853f8bd2643fba4acd5ce69f090c04c513559bd6b72f03891aa73d86708d2f50a4f4d93e3a4995dc2d50a545d278a7cff3f24231c3fa7ea2216e98a8274a53facc62a7de34f)
(k 8 13 0x9c88b27e6e892571505d89f1dd0afbbbcfc5090e539191fd664bc53cfdf65353f1fa78850d250ab35f91f1f73f31447d669fbf44dd670bac97423d7623c7fb5a5e2cd1511af10b53f916398b378a645a936538b3438b51e2b33f8b50e6a14fa166e116991129d116a113a2b27a975423c532b322a1431545a7d7f3517e1169f44897a9c4697e9f8a878cdc4cafd671105dd35fa0cf63216525fa0cebf9ad6e5e095a4c545092ab30e53469a26aa129e2a474f159a166e167511168a886ba5670b22a59bf69e6f14f378f127c6f1224d62a4d5e27f1163fa640fb2f2f82fa2d3e14244a2cde1e2b30fa9f3fa166e53c2eeef3f4bdf6a5))
(k 7 12 0x711a272a355b4ac1749538852b44e546aac52a6c388b713072a949f2565d8f82e4e2e534626fd0ab4d4a5748a12eeab295fa8b1f6919d208d43c8d6f4fc2967efb97872a4639612394d18a87725c9b16a529fe7ee91ca2ac97688a18a92d2f4e552bf63ebb0fb1e299928fb8888acbc2ee6b3f16b4b97691a122569f9fa2b1f7490b0972967f1322a528970e2295432d4be9a2ae974566a9fc7dfac7))
(br 99
(br 143
(k 7 13 0x58c4fcfdf7251662154a05d59885529355162b5f7dc6c84a2a8dc44728a195a6a0a550d242eb44509a212f571ed73350b72f26a528978ca232ba68516569ac6e2a0971f9747d92e9f9f8bb1767b1ca106b995872d15775791bf42356220d5205dad6b92a4bb2d4245cb952e1525d27e7e254b911a68a22a91fa4688dac88da7cbb9aa862a12eb90d196aa4fb1ca9b04bd669a43a5e3daee46e9)
(br 151
(k 7 15 0x7e9bc4d5d27ec543d51e4c8bb1ca5d96dfaa52c69f94a22a598334aab3a4a1a9fa4c4e49f7acd4142857aa02a5af8a52cce99b90116652a1425485599358aba495a322ee92fd37c6c8a9013d56613750a7c8f0d1789ca80a654b0b12b4950d1158989b8ec05320a8a862755033a86728ec64a8c95fa1428b1525094ebb2a296a6c8ec6dd323)
(br 159
(k 8 14 0x37a3c47bec5c9a24994a284d12e4de918389641f897299f4a11236889d5c9233e942670a14b8e285a3e264a42c4a152cac232929c4b1344f7237dbf44b8e511e4baee6a142671628f3788b0ce9b2ee462d71501755315b5cac5e85b3dc8df6e90a11febe14aa14f87d2cc5993ea1378a109f335392eebe6f47872a564fd7c2862a669bc4764b237e84689aa353f37046a7e6a1523316cbb5f09f5c87d588fd22a8d509bc0fa953789f5091a23553237484f95554cd494a94175664f94a669768a8bb2bc46a7d53591223e84faa66a2cc489eeb21742850a9f4e54b5f1157e87704b469fd5211b157287f23d763d447a8672273351768d3f4df6b04f92285264a9aa8bb8493755549ac89fa7c8df71b)
(k 7 10 0x212fb068a02992a28a966677dc4426c8711a2cd0eaf22a529fc8aa7df626c1a35f7d9fc122a77d853a9542599bc295f6295429f42c6c458b5abe2a4449cc8c4a95219d1b157d8a129c9f2a4b31522e45793ea146c5636e9))))
(br 143
(k 8 15 0x22a2ce6f1b13e26b33958b12e49f728a927c5893ee574a22256a927d96971a272844c6c45636e911a52b2d3e1637d82a5f69f8da644f88f5292b59895873859775791bf4869a2728e617552152629757613f352366f09f2e8de1448d175521bd76899f8e511b4f9ca731ca8daa497aae9faee1354aa84babb52ba4ee244345d2bb1d2176e99aa229f39412abb4c8e565c8c345fa09568aece57499646c559f68d974508a14aa6417511b1b2d3f150fd298918dacd0e13e6883793f3f09f959cb57388bb0e6e557d1efd25643437cad221750d3457617618a9a974a54465685d5c1ce16254a55dd0d3e107572d6532168f72ba48e86f9588ad8dca04698b118ad8c688e234666fd4fb2d2eaf)
(br 155
(k 8 11 0xcb12e2f46f1169f33c2c0ef2191854c8e4a4753f4d4a92f4a8a7e4fc80d457a2344688d58a5c99aa5cb23748426569512195aa43a56a4e952e565bac1d6a995822552674f8a9728489dc9f1627d0674593ea10549ddd6c54c87722d2b0fa509ea9f394958ee458591f5caeb429354fc9592b27e7ea909f9f89f918772a4a775af49f93e48d1505d43bad3f54b95d20ce48cf4770ce4893ef1152e52022a4c5444ce3c4a93ba649e8992a58a0ce990e69f5e8a972ba5671b)
(k 8 13 0x22c4d6564ad7a7289acad0115522a44ba552e545890c447acd53f1b12b555019a89f5e89d72bac7aa3a7da6657890cd44748ec8533230bd3360272c45d615f2b15ee513f4d521aaa021273f5365672c6c888e527e6a1cc8514972a02aaaa646ebab9dc729632468a967013955e27d214d44f952e58d8bd242888909e288d566a9f22246523a48999088aa649d13274aa66b0116244452646468ba3eba552e575a1c579353942f63a3f4e972cfca688ca825d24e7e8acac8c9fa9a8fd39a7e36a7))))))))))
(br 136
(br 120
(br 98
(br 139
(k 6 9 0x2ac9709f2fd173313e27cbf86c6c418bf4884196e38c35254fbdc3366a8a9431af25334f715645a36bfa6845c951f0f12f4f96e2ad1ebb)
(k 8 14 0x25c558851669a9f66c3c43d2759893accab4087ea2a5d0691747b93d3552bf12f1124bafd52d717e6b84f9668713e5496d4eafc2147159b361e21eb32665166e4689720c97bec66a8b37438c64cd5652a7def3521e579563dc8795eb34e90f156d75488a93d83a1c7b9338394f87d347ba1eab4f92d13e5355e7d0bf27cd72a84326cfaa90f741d3e3192341d0e9d1ee12ecb87aad020bb83abc7ba0e41cc641d769f46c8425c59afc4191b32d22af938a92adae13e970b1a1d22af0af46aee0e44c54b5c2cd2f3f97e18d5e910ab99a5e9f7bc349084861e5da7e0e3a51310f0f14521f53434e30757887a4e9bc542464e4d47d2461eb35f90f15e5f87186a449b97246d2328b0738a7deebd))
(br 94
(k 8 11 0x1943dd3e1955e2cd7f4504fbdc334b6bdec63dccb0f59cd447a945f9361ee7b2c9233ac57c1ce23ae6a2fcf708f539642be0e833288f1d6bf41c83916c720e27d66f742c345f98e838839ef3d18e7bc750a3ac63a0e832ec4c907419947b8bf418eb07991bdd3e85a282fe4e4dc9ba7deeb31175397eeb9a8a73dc9aabc9f52ba42567b26a8a99c8c8599e67a2cc95c54ebaaa161e514a57b90f48d0745487a958e1354ad0b0f0939ed222aca742c5448bad7e25efd3a53eb9)
(k 8 12 0x10aa905f9af1b42c34878856b8bf9593d4f843c3d6643d2f22a43e9a8d63ae443cb9aa84f9670f9a85fc9c59bdc2fe4e2fe2e17f273de3a5917e23e2e2be0e1ed077ba0c1ef331665597f2792a443ae0e495358b88da66854d5ee9f86a7445d133dd123dcb331c879ae63bf6324d43de9ac745d721226b93f17475d2a5031c9d6649e2e45c48c8f3ecaf4cb1c87922b3388bf43c9f10f2fc75a7d0a16325514a547c5c8791e4f96252b1c59cd63224b1716653b1c8b8fb2ecaf639254d53e990f74fa2ea574842a4ab30cb7ba9c8b9eeab0bf2bd0224566156854d53e9d10a3295626a8f8bac44953e20c7baacaf2169aa7cbb748a72ecaf38a661acd)))
(br 125
(br 98
(k 8 11 0x9f8aba49689f23643071214b62e21aaf11f90a2e978394f4bdaebb0fe5d95e2cd175f89f11522552bf6bc6c21cbf33a9a25ea225cbba9854d52870fe4ba544d52d4f54d4bb36c61664f60e711214b833c853621d0725e3e22a2fd666699e6a9927a908832353e2cd7e2752e85a7883a7c52b443366e336a6a3ace130f1665592e1fd1f2bd0623697c342fc7f5994b1748917153599a3091526889e4b53559a2f4f8784baaca510e5593748d2ea96b822552428b339afc5e9d222e8fa6e8559a46ab0e642a348ba3ea3a869b9454b446a5b214346bcd4e6283214348494b35b1a5d3ef7)
(br 94
(br 135
(k 8 14 0x59a0e75a545391ea508f5898e11e912bc732ec4fa6c60a0ec74a847b1d4b2d12b4beaa4acb33052a257015288529662fd098996d6aca8e4dc75d0e420b1cc6867128e4c686a98b9593ac0ce9f38871398a723d9a54d8e5619b192b24297666a6c58e0e75aa6a7250fda98fda7a6e0736b98f2b2b35345c1a24aa7c9bb1c86871514a454a51662bcf728e734a9a2cdb191529452b450106ba14b61ae7b398bf33ae69e254af0854a9729f0cd9287b80972bf143b3846a568ea77594f1e453eba9d46ca38479cd6266d8e6335)
(k 8 12 0x4dc8f26afd454a1a428ac1c16390a7e2e08d57c860e25a8aa3d2f6baec0f6b98f89b12a1e5d29f18283abc838b1254a58ba3e5a45d1f48cc109fb197707908cd2562ac70894546d468bb23c46a7d4e57857cdc8a89f9ac7d8e26a6726a4f16252a3c39a7dae0cf472031713e54b5d7f1b101439354f95e4ad4726aaf8f825f35469529f8b85792d4fd0e0eeb23e578954957e0e6b1c94928552966aeb1fa2beba1fa4c9e48d398839e4869a28d42d153e4dd2f4b4a5495358088391b42a7cbf24a9acbdaef7))
(br 102
(k 8 13 0x4acbb28e51dd6bf12f7590d34577070995f93553892c842654e54c4ed34ab4bcad2a54d470852552f4d2a6a3aac4aa1d661152cd0e4cabc9b8954de861372d4d577a78992aea64d452a6b2da3a5da30f1d2494e95992a46c48cbe1a1330f25e7f15259a1c4a8832550e4cabda2f712a5989510ab33f90f21eb310a83a552e15b8d9ef2f10b0f538993dc599531b5f8eb163344958c94f12b639ac3d1f1728626b0fa389d294929c48aba44e94ad10bb348bb46a569a2ccb110f47d06a912aaf438971fc5994a952323fa9c538694e91a495622354a8f8b83cc9453976e921e5d9454550f41b442357641a5532c7)
(k 8 12 0x25a4c51ac710fa1c5c35d074a90f35e6a43cd76883f93f1b23e2f3d26e8382353f1b8bba414e2157f178d84fc1dd623d2163896a87170af8088d4fc6c8093f2f7b88b896a5c57a5a8d83aec23e2e41e42c704fd0e0eeb1320bb46953471534f6b8a926a3f952651828d8bc6c0ca46d3e3653cbf27e2e35c6ba365ef74ac3486a6a1a2af8f84d65f1b6b89553c68852ac5725bca95652b1f6389d2944bd3eb917280a548ca025c92a5382ad72956bcac14ab95884b9668aa1c994ab1c46898a2ab910699428a7cb52b305154ab461e1315ca1480972a52029510a47c872648fd352ad10b328a8d97c34265a240454b451a0e241b45014e92a25f0152cd5eefd))))
(br 126
(br 135
(br 149
(k 8 12 0x2ee9729cd70c729c2e54a53b5cf32f0bd2128d2ad4e264bd1728d20d8e2f4a507f17d728d2adae1728d2945ca4e6b9a49eca41cc9f8498c5364e84aad2e950338beb91e4836385e9e48d2ad4e344aaa544a89594956b94bac4628679393e23c5991a9508f4fa0d8e09fb1aac9e89f98931389667903ecc48ad8c3ed353e8d538628d13169eaf1a262c252ecd24659a2a152831c50109d54ae4215155c98abd9887b2ce4e17a1ed2b234548a90a275522c49d7284690a4e9657b315384c8e24aaa454ae5ae31434a545ca2a429ca6288d2c46b9a4634ad345c98a2c48d4aca462a652ebf)
(k 8 13 0xf74a8c55998227cd73dd4b19156419ee0fe956b9155fc0450e620a55c92b538c8cd294938992f6a69580b1c5992919a87a7a126b8b12fc438a54553e5988da35af3d10a2fcca2aabd3c86baf4c710e97a7d1b315c821d168d0c14397a8ad3d2717e1953a2fcf717ebd22c979ee9f4694b3180cd423485315ee2359a50cc14552a4549ec8c4ecc44293a792468ca624c6d61823da54855da5c12b3d9198226ab998a350e22a9547c608953164625c798acf4418852366553cc532335191633109f10aa798a3429e62795e86519b1513a3899ac522a12f1f91a5556d11a2294b3306324cc54cbc99a5f590a5968bf91d3c65957278081c552bf18ea70bd5f90614a7325ca980a2c58867266a39ed437ba6c5f8792fca98092f53c6c6b94ea3a46a1aac25d3a53d477bb2e62e5))
(br 95
(k 8 13 0x466571f04bc663f3317a2f4b759a2a4c61a4c66a2cd198f88aa7c4c8914aacc8a966a96bc6c0c74d4ba2a5553113b010734652d4ba2b2b5488d9ec42ccb5792b4ea5e1a2bc95c544ae367b5e85884ab15527b041aa596977288c9c49585d729ae9540567270c540566122c5404f60cb98d1cd726249d672d8682f6032d9a862cc4868bd8082e91aa92c6632d12747d2e599275ec6414538af6322ae62122bd80c8dcaf7)
(k 8 12 0xf72bc57c7c3055e7b8f71ee72cc4579eea513a3dd2a7298e2bd7ac18fa0c5e855ca29f7b8c73de3e0e512b0d57c9c17632d0e9557c7c5785392a4ad72bd978d12562127b5da549592921d76b98fb1c47447573316382f68a4aa7da227c954c5011314fb45caf746c8c16663c8c8f0cb9190143616af938639cabb25634489b95775719733176095a6caccb9388799c663e32c5793f3310f130e56593e1eccb8fc6472c8dee9711312d5561a246953450d31626af938aba54438ee2ed2ad10973052357c663e4648698a4fccc3155f2718a4b5194c50172c8c2a6a691c7deeab)))
(br 123
(br 95
(br 114
(k 8 14 0x534d29512d38a527d2623a66e1aea7a63011234cc9ae9a6a3491a1a236622ae324c449ca9289014351a49cc74d262ab12f176590146475c8d6e9d0549eed6ad840a5a6312e46d3e46d3a5111b5ba369a22d1b2de2e2ae5991391a1449d2a469ed56c504a9ee4a86898a8291a6e8d74ac4599d650e4649427d673748d8a2ad2323ab38c88ca4a80aaca70e21f64a8098aa93d85144fcb537ada24b315223a854fc8c5491f4fbadd2bd)
(k 8 12 0xeb4649a8635b8cb23a858ca748c89f4068a21e4fa64a992897232b34a84ac661a152599c42a48d4fba44f8eb87a566acd10a232855588ca16364948ecd6b622f1b04fc750aab0e9a891d8c945a1a2e4627c93a648791d9b91d8ca156623b194b454c48ccd565390154d34a292a92c8c4c8669c47f49d2ab33d8e912b3d4050d21e86c941e5d29693e809254061f3575af41315498c4fc5c27d0abd090a5d235490f59a651622c28932116895ea7c4f88b4c96b5eacd178d843522b32a4f61164852d1524650b35aba2426e91a153e87acc48c8b6b923a39ed56c5))
(br 85
(k 8 11 0x203534b43948b96c4c5e8c57291659cdc394c533a5b170fe2f4a992f0d488bd4363a17a62d0454c65236bc7c5e8c126ee9728e520272ba52a12ee5628c54850d046b14a596a3212ec59bb9596af1ca4c58a968973ae324b4988cd75c66661d7198f8bd14d4c467a991d4b5214d6d6c510ae59b89508ec650abd03cc9519428a974b94c591a7c405190d78c8a580cd435d0a35d53255e9174d49aa3e952460f719a9acd9a48cd71af011666bc6499a4731729572336b0714b9173fa644b826cdd666732d8b0f)
(br 135
(k 8 13 0x26d191333511d8c842a2ceb928a52cc92bae6a1d68ecd51abd1017592546c4a87b50e329b6388cbaccb8b82f5d6950a71eccb4687b32d06a508332d4b2d13641c95a225ceb153310f2b314e759661d6a7469534b906d10831ec53b2d4a4b91f13f4375966959ab348f83ad1b354b6863ac75aa49a8bd3ae8679929431d73511a32ceb9a9cc9aa5a9725a0a5a0a5a7d418d746aa60246c4bd0c1e54a58a6c4d9965894e8d0cb4187b32d1aa9988bd10a3da941e57b1d287312a6a1bae32e513241c8cdad2e2645ca151a8d88d2f446a6536242728a58ba5d96c5)
(k 8 14 0x42a6c5c917528a583a2c39646eb066a1b074592375886d1c6091252d4d96af153658af27c52b95d71f18a8e9ca394b617b359b86b9ca871ae72a6c54d9675a0e3e3148eb9452b34bd1074591775a0d3e13f352530d2f43059675b955e11da2af427e32295d2809014a8a2a7da2cd17a27e2e10a9f68b142f65e3ae3e344c51d22162ea508998a0223f4d7494d68aa47498abd4f9013155ee591a3413ed1668d16288b26c74a6280badca3150d1d64a596e514a72945215176293348d1775a7c45d9609f4ac34cd395d71f8c84d50d9ca3a809ca8b2cc32dcb170cba99668b9fc728e57590d314a9a26e565abc749094d51775a7e5a97))))
(br 128
(br 95
(k 7 11 0x8d91b8b854c63759675593a742ea1a43c93bacaf26e1ed0ea6ccd1a4cc5b91754c6c4ba622569747c3c4ce622ae46598872add7274eb945593a2cd155488f4a92786865c3d3346e2ecd08a9159ac5e6642d357588699a954544c552e58d915394494e53999a8a90c4c5ca5929e9892b75cd61e25a86d543d8af599414b49d75c948d95f1512220d524e95ee52628a9662a49d75cd64ebd)
(k 8 14 0x1ca11ea5669275eabc3353e26abd3965e0c189b955e2dc538bb29d7b2f0e55b9ae7f19a3a4cd45d4a729178aa7c86927255caaf91a34396166b872a644ca3caf9391514d48d2d68b360e434e51d266c5472c662e9719a2f491b950d899ae08d4651f330bd3351947c9e2eab26a2cd173c8c724f2b45c35e7b354a81365dd4d172ae4a159a9a362a115304eb46954759966a870f63e87b6b852cd50b479564d4a1a5eacc551a955e8455354c9e44e857d55314688f2f44b9f42bcfa47a34c71824e91a5ea6eb28708faa91a12e5597499236ba968a92ac95a5caca369a9572846a3c254bd3e96612a52c651e4308f5292715245d1b438a92b15ebd15eab1a28b9e64a5911e25c9f23cb368a6c2941e686952ccf6274952f4a547b1d9b0f))
(k 7 9 0x49ca517657a4e96af44a8d152b3443666938c791a341a31d27cbb6291f27c9ea4f191525dcb59a195194b4458af2ed278c89b162bb96a561a971234f9ca2948b9a3232fc5797ee58f8a18bfa38b19894368b961e485170b14ac3423e9711f4bb459a13e4cd5e830856691f27d2a9786c645ea3a0b98a88d4ad0e4212568b344f51abda9c3e0eeb))))))
(br 142
(br 123
(br 94
(k 8 12 0x5998b0f1d70d1660e2b386bc44961e788b54bc449671b3ac8dbc61a246b5236bf04fa6e36f180a64928ab8c83f936b516a55c661a0af93ad602c10853151a49d192029b5ac1c35cb3878adc8d7e23491aac5987b91afc2cce229cb3409963210a92c3d231662ccce35cb342c657226693aac9aafe0206b9ec6740aac4c87b2cd22bf62bf4538cd2153619a27f594f54942a9c80a7e4605389d0489a032d11a4588b9c99a3050b1914e25b5f404fe4053f23558b108558bf47ea4e49e6b015f82154e7b48c136812468da666a42acc49d3580a95e2e9)
(br 114
(k 8 12 0x40a74b54bccb3a45a91ac1057c64558af8cce58215e52c642c516465234da5cb5840b165a29457b06321fe46ab74874a5caf97f312728cb05968dc4c59a622ac3d54a1ea815c962979687a8972add31315725058afcea55cc64625cb31474fd2eb91274888b1eccb2aca22474140a742ccea2bcab46b0447d96498a720ccb7a86ba3e972ad7257d293ea9632fd1514290d31462bae5e35c73166c509b314f2434c546a163626c5994e29d5646d368525d8229ca7a326b94db5a2c51cf69b020e47317a898a15722058aab097ace9257d4f98c6dfa1d6296635d17e45d4e8525d970f)
(br 134
(k 8 14 0x85236a10a14d89b2850ac10cb304812c4a1af846d2f98a64c1182a19aa74288b13294223665a866acd23646c59b04cb9a88b1329f4dad40a129e6275a163621426ce2b583897a2d96112b560a34459664f8759c60e2ac5a97e8b27c4bacd3212e8165b144b94e1c5162c458946b64fdd631c4d54e8114d23e99dad2f42bd458902b56093f2c44e50ac1335d209f99dac8ba4e99bac398b64cd2775a2f5b5b860a344690ab114258a2c609352a6634e897628bf24c975aa0597192bea78a7ad8a7a690f13e3fd7d6626687dac3f97e7b0448f64e5375fadcbc5794e4f89f43d665fc6d3220d1317f3f2c45994217eaccfd32cd7492f2745fad45397f3124e89a5d9646cb1063a6a7e4f91b59a742fcf626d1b4fad56ef1)
(br 99
(k 7 10 0x4644650a9d0b1748855ca34264ca48cea20e59c3c8ca632342a843c51a3f4b74e87b24c7ea756211b4993a1e5370f6089fba443d66fd236b730542f50fd2c6328088ca46fd50846a9cb30b39aa85d2cd2321f4b97e885264c14d8b915b7ec6429e625b9faf5468c110197bf44dc1cb713710b319ac6d4226b011372509b80adde2a5)
(k 8 13 0x44c1aea14cc6c58b2ce9236535960389bd2e9b83ad44bd3243d962660e226ab74b14304314cee9559d61fd0f2fe3629c4663e87a5c4bafd9615619a7f5a9422857e62a646698a1e27f52ba4878adcd4a9ab7195fb2d171716e46cb741d6a13274c1d8a2848094a4c542fd1fa62880cbd1b52ba44bc629431b7aa122d4e94be0240531262a17ea666a18a52ba4b717f1b8ba7c4bc84b166e3161e57c8396f3f26b2f8c825cc5838c57490f7ea2c6090f4660e4dc972fdd2eb1d247dfaaba98e93f45f9ec80adc5a9353f6332f182314a57496f17ad874a0e7e9447e931495491d27e96f7b4d8b73a5090a180bf6b6750c53f516284b53c5369918a3d582334404fea5315d24d5faab9184cbd4c5284628a1265fabf202b516a62c845a97e87c5ca38c14c525286be265e257ca1132bf7ecd636b3)))))
(br 126
(br 135
(br 95
(k 6 9 0x2e45392ea10a1116996bacc939ae5ae321ae9d2ac39a46a70e29f5c92362af45598a4c491236715e89110b315c825e62b914e4bbd562e5)
(k 8 13 0x29c50a2c6b8a1a4c6c68aec538c735d1616668a653629c35edf498d9e4838ab0ca3aa7455932c54b84eaadae2628d5389f86398a9c2654e5293f55b5c528f53466a9f865d1e629772857c1c49a6247a9c27e7127ed1b2a72d75e823d4a11ebb509d426d72bd1e29887d6892f46d429963c4c294c5097a494ea1598a74657a08da9d1a52a3244ca722681266aa14b1ba4a858e20e8f13e27eab4b94e912aaa4956a113e25d5632d234d54e8d08dd8d254794262a65a2cd1255e9a239422e461d60ed157842ae4505eae52262adcad14b8a1aac5caf492b441567934662182599e64a4c5eae55385dc64aec94177134790653bd44794e1d52539532d10f52aa7ad062653a8414f294294d4a47aa34f611aa75eae58eb1))
(br 95
(k 7 10 0x1351173f0da8a9e29a9af1b27e132d78d8c523280a74a4a02a11d292ac485a369993acc5792e46c9749d3a5c874a6293c6d62e523e246af20291c6e8e09f48e624fdd31b53933141404714fc6dae42c85a374f0b38d9cc80c8e4ebd)
(br 99
(k 8 11 0xe9af9948da26f525e46d0774a267510197a26a520e2e63e748529825893f53d427589a5c9397b56e7e978528734b9072b8f89fa5ebd89c649783abd67e1ea50972972032785bc4529422844b8be41ac53a23480a8421542cd3a45cac69a3a45893ad125e8093f899d2a13a858cc497c043c88d5891f12e579f62629d9ad1106538af8992f80a841a2a76689fa36d1236a7469cae94c866c042368d53ba429d6227c9b74ae57b23)
(k 8 13 0x1193c52312f3a5424b8b1689ca2cc59bc523050932d16685ecadd30b57c9c508d1284608833048f52c65233b820c8f5299719938389a2b11cae9197231d266997194b8958b13a52f3f4cc2bcbb508e91a2b14bcb4588d114a4bb95d3195bc7c0a54bc650b06f78c6dd225f2d1a2729164bccc78c6c459193452e55cfe26d70de9193f4b89c93e832bcbb48d7a194c518a97027d9a8b116979fa4e5dc644b897abe4e8dc8da307))))
(br 120
(br 135
(k 8 12 0x31c639ae8b0bd434d1539ae1a286b358e9b0435319ab354ebb26eeb093a2e815a8eb4e8b35886898e8bb3463a2eb144d4a1d6bf3345897eb317675c5c898bb66b1c3ad7e588a71c59b0d14a2ec48d4e47aac4d54eeb14e63a6d9ad14cc944f890a6a715f91e17a9f1a25997e14259cd53e999b89bcd45993750a143f87f4cafc92a3e2e2f458c3458c5c588b18b8715ecd466936588d14c4b12fc1c61a98b366a9910d8b93e5989fa2e59ae4328b2334e30d5ea154e2ccb122e4e96259bd4478bf1754d0bb3145966b522e68a95af1b075afd3a668bf25c2aa9ea859a7aa7e422bca715e4ea5c8b0cda3a7e1a29c2752e0eb9aa654e57b35a2cb)
(k 8 12 0x74c5c5b91516f3f2e4b174b1c0e95eafe4e18ee9898e924ebf16e2d5af218d863a9431cbb97a6429576b717a49d4ae911a27d0223ce9528bf5b8cd2fc5eba4b72cc6e2f0102be751625fa6636b731e5e2dc9d16a2c4754e87f2fd331b6b8b113ad719a59abc3ba7e57d66bf13a5352524b3f2bf1b07f8da4a9d5fbae4e2d49d2c4588a723d9a5f8bb97a6429d9a588429327f5fc6c639162ac56e6a8b3ae7e14f5f2fe36e90b18d8eb46d6a1621fd7f1b3ad3ab78bc342f5d217ae97584ccd4bd8d90d1a2cb10d8dafc86adc2f57e294bd57ba64e0f5ad8993fafc25e7e8d89923c9749c2f4f5ad8ff1b5fba4898a12cd62295d2938b114ae9758bf8dade2e2c41d5139f9138ba958f0b))
(br 122
(br 135
(k 8 12 0x4c43ae2eb52945990b2ed8e2adcab11024c53a35d175a94a13d9aa9d135096f2ed6227c4f99c3c9425fc5c5c91352913508b311a8f58b1c26c71509621e4b152b5c44cb1af87f14a758c71b49f98a362ea742c6c8997e2cd6227c4fcdc5fc5c5f936468fea70a11e6425f962d78d89a97445966b11ae598a74fcc45a9155797e6b89b53c865e9905a93a45a5c4ea9e1a172bf11548d5629c974cc853e0ab266429f14aa72269716a27c975cafdca29c4f94f211328a92ebf2c62ecb0ab4654e6b9132c5192d52e0f2a721665a5e2e2ed1524224258d0e2e9725e90b5d1635ca71ae5392f2109b265ae4b9e44bac5660794650aa716a14ea52649b3c885a1562d71494de161964dc844d8e2b1a1a5dca224a14650b0f252a6d8ec1)
(k 8 12 0x435424356b1b242eb27e8590b7590d24633a14a70853a932b713e72cde36bf10d7589ca642fdcae9166265cac157889b9486885cfceb72ba52e21608cba616e54bcfcbb5bc7c4667e3066685880d1d2f1ca4fcdc728a15983ca14e94f8b327d332316a2153a5083fc3532bf8db5c8990b44d827490b0b73a67e97c4c236b78989f962b73061737508b142d138cb1c50d8265a4a4cdd23a5213ac859d73f4ce6e0a574a5cbb25e215d2eb25e74cce3212eb718e4ba3cbf4bce99686b93e27d433710a264a18aafe3717))
(br 128
(k 8 14 0x9749c839198b94d24ed145c93a569a8c1246991758e8ba865e22a4bb1e2646c8da4eb312f1774a9418ec141cd6176ab74af43c92f1d69f5b8bb26f1b097455022ed3eb78b897ccc97c9c9797a86827cf3378b9372ee431b6b8994bd1724e46e26bd1764b93e166c1264bd57c860eb51d23a48ca3e2e4649688ac9d42e96391b232eb16b2114a1d4a54b84792ea517675a9d1ad145c4e88f5291529542c70af4689f2bd6abd83b3493875c9c8ba4e990eb132b393c942dd178a9172ce4f1b5a9272371711b8bb2c8ba16284b393ba59a49c2cceb93c948ba4e4cc6c42d9a29c9a966af93ba57abf)
(k 8 13 0x5da4ebd24ea5022da2cd9fa4e0cd4fc6c9399ac791a34539764dd2326c8d4658e2351911685cdd5e22caf45c42e4e27d3f45845cdd5ed152a8426d272365a136bb49e468c88145c2e4af2ee5b210995db458a3454a97099628c52d5662c4cb2dcc511a58ba5ca1a26295f72ba432e1a12ecb162e972afe3e072a9c90a5e86cb17e538bf9bc6c5fc961e21a8cadc9b93d4de1f1b0976284f88f27a9f4bc654ae98b8c53a43362a748294cd599a26f0d15288ac858aaf9ba8442cb73162e5ea1ab510d5a88692e4354f53938d10a758c351a1a2cd1672121a68a3c908f2af62c3ca48b70834792e4fa944f56a4e497315d2818b813f41ce52727293a8a9774a9427e8b52b35a212e9388f25c8b5aac4e9045ac4decd86c660eeb))))))
(br 133
(br 94
(br 126
(k 7 14 0x1f62ac4a4a514b357490197bec8a8e952966f19383450d3a506f109fb1bee0eaf1f6d712a5c84fae5e227c47ac45793f4db35f6c71494054a49c59e62870b998b1c468a53cb5e5e3445cb1d62254b30836892a9f12ac766c3c117479fa362cf3105ccc6cf3524618a6798d1e1e26ab313554a2a59c3dae2bc6704ec04e92e66a6d0ee3f90133c8c46cfe33ace4ebf)
(k 8 14 0xb5908af48e1ae90339ca47c94c1879270869cb2792a644be4ec1121b1c1c9089589323dcb2593ba55e11ec122b0763bec2d447a2ceb8388f1d27f10d74872a1ae95ac6dae19b2d1417490748ca53b9213a4cd598529672f30415b47bed4ae99ac9d5e6384c4e693cbc2bc8b27c95468d75a89acbdca2d45ac864a9918e43892a6b274ab061e3ac54c3c3acb39ac9c4c61e7594119e4e4d5312cd1f2511f1b15575a3616a5495f3593ba57f0113e688c71d6bf808bf2bcc78690f21a47abc38a02314b927d154350a40532bf8d841a2c418cd8d88375a7c4d8b94f8a53ed1ec711318a7196a2a23ca39f6919c48386abe0e1068d9d73509fa2ceb4fc1c9a84fcd6362ce4e2649f75afc41e1a14b279aabdd2f1))
(br 148
(br 126
(k 8 14 0xbf12741d5f0d07dc355e19a74a5c669d24b4fb49c7dc1d2aaf1d2b79fce44bd5f2b074c9d2e1f71f12f2558a4bcb18684ab04a52cdd32757b943061a25efb72966166bf8db5c6b8e535d2e23f2b3964624e8f8e59fa5457a7e11f3f9593f72ac5f628497bd5e2c7052ae6560d762cbc31566bf0814888d5c84ad96970e6c711ed752a56922cc72d5c5294f59b5c4bccd3cb1e4a284b12649735c4388b4b8bf4bdaea90fa508b15cb1e630f)
(k 8 14 0xb5235193350d22e748b73a58a20e8b2cd178a99a50d3f868b772bac9289f98e57c1c25c52c3cd72bcc74ab062a05296a58c3dae49d5e0ea4c91a52a54b163b05ca41c6089783c9c3064e4e5632c73f83abc49d6241d5e182959fb1e1a22a72c9c49d8a49e2a11b2772abdd2fb0c7509a231e2625cb72bdd22424ca84bf3a56a41cbf122b70e9529f487a345b9075797f2d62863c1c2fcc7509a29932c5f95ee966bc425dca25d1e16a4bb95325f8b345c75c352b0b59788d2d42d4b99fa5dd225a9758b956e23c78886a572f44d4258add8e2465fc6daef5))
(br 88
(br 126
(k 8 11 0x1f70d2629684ac9e1a971e2434e58d92b43496b952eb703a8a933cfd1616c8692b274bafc74a7e3ed2d12b2341da209e3c5d3272444ba0e1f7079c9d61a2c71f0954b8f11e2e9a68d1256832795825e5a7dc7c748ab6892d2aa95a4b414ac9dcaaf0d1166bf338b3344e54382aea1cb52b257417aa5495a6a4b5cab94bc3c78891a84f1339272633905b50a1a971a24a8af2551350c8c8fa7e2bc8f958298e68fa3bec50bc4ea47c4bc8c8fa7e4b5355055947bedca047c26aa12e39cb495d05ea950a1a5cda7887143ae423c95a0c961ec7)
(k 8 13 0xc7465e2cd2464fc4a8eb2d75860a3c29b3f83a5c93827f392452b5983abc5794726aacc9caccfd1ec77d824f598396e751068519735196cd0eb5f88f4e4835b89fa0e0eb578c3474823d8f2512a2bcc786b0484ba5f6e51664b5ca3c4e58d9d61d2971671b10da3bad7e32c5b9d33f075a3c340a95bcb63f2b07d89796a3e3ee557825d1e60cb4f116e11efb60cac60823e5ac17db958e25ac11662cce663c6dae2929aa1c9aa5a2af49a6863a945250a39ace4a8f0a9988a939433ace4a9912e18e8525e9a102639661c52a50ca18791c6af4972a5e5ac132e1ef5))
(br 82
(br 139
(k 8 15 0x182f50e5809e243c28582c77acbc18247b1deb1333484897425ea92ba48990f404f11163ed1ed710f3ecf1429969f978f1668119409427894d2e8d8f175a7dd3351ea04fcdd4235d6a196525012551e8d11ea187bd487bec4f8fb43d01478911ea9f4056ef19789932d9a22a72a5d2711e464f14fbadd34d04b91e23cc13358efb8a89bba61209f8dcdc31e2afb16e658c7394d760cb44798e32c854f8cb264c14ac3dea39465b348dcdcfb13e31c9f2e92a66c3e022647da1e80a268f22a96adc13f468fa9f8aba5e359)
(br 76
(k 7 11 0x12518f151ea72a746898ecd0e51014ab1df631c6b98e95878c778bf43953a24e878c797c56ba31d9a4c4e921eb31ae87cace510112f133e913508a4a4afb2852ac77ed047ea2a1ca6bbd56a344c7788ab1fa8aa852a0a157cacd11e2c76684264e9f9cab735c49dcaaf74d340fb285fa72859bf6032712a3459b0f57843d42fd10f7ec0466bc58e21f011f60fe9587bf5af35)
(k 8 15 0x3049588f93bf4959a2182f508f93a7efd63c4c5762a1e260b1dea3edca41cd72dca49e287b1dfb2f1facd1fae924a4e99a31c63bc44ac3dfa1826596f2b0c17a8957eb1c7e8c143deae596d647e850bf5013064e3049f0fd3052a978791b304e909587bf5ae21e4b602c108f8092a1494052a89a3d42fd63cd416eaf12d7a9fac75096a41cc718eb7788af20e5b8f563bc4599a23d58ea11e2b52e87741cd70f1578e575adc3d4fd5090123de2c715e8785bbd4579f6fd598f1549a23d47abc58e08da0bd50172974a220e830c77ea84505fa9715e3d52ecb24e1cb0f4b87f25dae25ca163b052a34478b1c8792b80b2d9a41c72a0eeb1ae2ccd13956f271ca938e57588b1173f839ae4acd13948cc1c689cb1f125598fb3c5a2212fb72c9d5e5174d343f52a304899d28f1a272866c3d2795b2d5e21efd3a5aeab)))
(br 76
(br 154
(k 8 13 0x1374bba51b1e2eb050d5cfb7e90d334f11426892a59bf42d5d2e5091c34fd3b84bbf486ad5670193abc23497a2680a85fa12a2bd9afd7d843512cd78b1c39497ad4fb3f64e8db5c62909455f6788908b52ce5ee58089d2542853e21d5f2f7a8b30d147831e627a9e56650cbc36a2a60966957e84a85f68942fd3c42555e3c5312853ef566c3c878454cd74cfc74c9c59a2b0f7d827dd2cd10665c35e213b2712593a1e75ad60204ba7dd33f23e97a123a67eeb22e978cd92c3c2ce1e1428b19d3e2cca96b9e31b7a8a391b6b97c404d7868775493e6d1274fd524fd3e9712a8f9274eacdfabf)
(br 166
(br 91
(k 6 12 0xf5115869a27298e2030d4547e8af7aa865e909273add3230e57a84bcfd2711eeb74ad4404d13a5fa4840e28748cbce98689fc5deaf11ea3f64e3c4fd0fef58d9154fd21435d6bf)
(br 145
(k 6 12 0xe59099b0f1010e54392a66bd44abf61e9f0f587b5c7aa2a728fd4ad154a825542fd4550d978e59092b1e2d166abc8aa1a4348acfdea435fabf0a1978e54387ea852a142fd3c59ac7)
(k 8 14 0xfb13e3c55ecd13757ba475890a1a77579013d4fd242f145afc3f4142f54f98ecd8790f31c2551a3459aaf7d8af15ee9335e21fca91d67723675a7c7a9fa435e28aa128b15e7589fc34fd45acd7f591ea848fd8790f31df63f442c3486bd5e24250127ef51fa2d450a7c50a54b3395eb0f0fe4b95e3d441d3e63c55422cce55abec86a2a2cd17435eaf1ac9072fc8fa4224b07578a163bec4860ef10e58da4a8acdc33480aa46ba56564958e72915202e590c3ed65d10d45463a1e93c95f63d50115efb1ae87aac8aa1a809eabfaa8971eabfa08fb21efd1d67e84aabdf71522e43e56f550886a2afb272848bf4be2aa0bd56a16b0d45445e5e19b0f95bd5e2810cd4b9f643d4219a7aabde243c74909449094aabd6a12eb512aaf27e7ea2c578f525efd45acd7e93)))
(k 7 11 0x92db5f648c97bae02e51d64bd2587a7e22b2f43d1f21f2b13e75a1f1721ee5aebd492a2a43d177ab349390f68827d7e5bcc67e35d27959ca46c234e54392a669af0f4d89189795c3c7289559c9e1222692a027d1e2166793361e7db44a114222aa12361e48c60967277da558efd)))
(br 70
(k 8 14 0xe541c34517669ca455e21ca8bc3deacb0f1628eb8a9ca45c3ae5ee511597a26c77aadc12aaf72b0405ba5d3f179f92116e49d5e1456b0972ba431c74b955e39491a5552344f5404e92fd6e1ca1829563abc2fd0f41d9613f072bcd727ebf338a13458ea90c7346267489faa57eb73a845692a1254d124e91b950e24698a570f1427292a68c9d56fd02a49f5fa15ea10e9ba2e9f788a6897334e30f0af9394d87c0419a9f87bc5961ae3955f016085c8c52e5e2971e31b0b978bac2a64e284a98d880aa49f75afcd70e5939563949f43abdd225c87b5c4bd72c7078ba64e2558eaf24e6b92ebf033afc5fa1ed71424ab1c3c59697548254bf4bc04669c48997ea13055e751275f8b96383889560ae61e1c4a13055e870aaabe4e6b9013444fae440552bf3346b8714052e9587aadfb35)
(k 8 17 0x2fc5aa3c4bb2c152cd5fba412a50c3d6627474aa4a14bbf47e93a3d52ec11e22fdea43c7aafd96609d221e12e9557c2444d8e6ba1ef518e87b35fb7110632cc14b897508b5306423c46b98e3f55ea11e2b597878b2cfd669d23d48f2027ab2c9fba57f4d080cdcfb3c50f5797e3f62a24ee924efd4b85faa5d624ee9057a548b87bf56625c4e8b97ec3d82059a157ef53c43d57ecb12d43deac10f124ebf66ba412e953355e3ed238f9ae3454916660bd50110ab987bf6e22bc32ce93055e830954b5fa74a5c8a9d2bf04f9755e4e952f11e2658b3455fa1274aabdd2a1a6a1c8797e13ebf78880ad51e25d961065085c99b3f4ba7c628a92859abf748b560c5c49dd6608c543457b35d217e78c9c788cd7ac3d963ec256b22859b2713a5c85ca5d2a2859b0f09587b5dfaab)))))))
(br 154
(br 116
(br 125
(k 8 13 0x13906714ec656440ae58a5297f50dea9f0531625396e8647b9466852a3c529fdca4ad0114e4bb957f2725a0b92a51a9f9f85399d9a2a4a723c2a4f19fa7d7a2f4a711eb172b1c11259d3cad87f27ec73f3390197854bd44b931040a5c8d54942f54fcfd39a1bdc11a5aa7e5e13f5aa7c53b951eeb17e47847b36720febf958bf23c3c96d3d51aa7728e531498ad43fa947acb427ea97a89fbd5e227ef14c62a8d1523aca578af53f1b)
(k 8 12 0x6bdb41af5b9f9d635e37591d6bd0eb46d3ecd0e56391b18227d4258cb423e667584f1fe361d68da7c45b5e7ef186bd425cab3f8a114a8325cab47850c6c1b542c725d3e46cb325d7e232e50b946919528715aa7dd7090be2ac9325c835f8c52f4102971fd56cd296720bfada2c91aac91bad1b4f88b0feab32dcaf704592e54afcab235ca25d0d5b49392e7ba356a23d2715615246a7e4678bdd4a27c4f9eeb52fcab156478f752bc57b01))
(br 101
(k 7 13 0x52b152f0f12e9f12b4ba3612e9f758ab234669e44c4f2205212c4a93351aa70da91afc4f6561322051a8f2969a1c4810f321304a5a1a5e1ef5159919155f81e5ea52a7c8696a46afd2e13a4bafe4e1529f25c7293e2352e790995a8974cd234e891d5d4d46afe1f0120296a3211a3c9a23455252d0c7aa1a4366612e46c345291ae5a1a9e1e1434b854d0e630f13a5ac0440850ce2975a88954b957ef7)
(br 96
(k 7 11 0x8d9d70f868ab465caf70792d48d919392ec14b335ea3e320974a8973ccac2f4ce14a46a5e8647aac4694a5eaee1f0110a5d847847a161eb111ea52ed060a723cc6a55088f43c1632ec3e8627b0fabcac4b54abb4b8bb11e5d89ed5c44973434bc3cabbdd56f5)
(br 76
(br 141
(k 8 14 0x234b50b33ac53cc61af714e176a74f9422cc8f29c2a54e254a79088f58a344297629d9aa187845a7cd70fe5499b0f5fbd46898a448a718a9e93d4aa7cbf8a8bf0b3ac9d610e3f97e53a16630f0e6d70fe47aec468955a8bb1cd429f86839a74bb334549766526215b9fa9e423ad628d0e63399a27d76a17abec3ecf75e99a334f743e623dcbf3364a2fc4fa345990f538b16b93e4c4b35fa744fb35ea176870a78793ef72c453b343fafe1af1)
(k 8 15 0xab11e658796b0d033502389628f93866cc4b18782d663437ba42225cafb0cd7d8fb9086519a7d854a74cb315043acb33cc861ef524e7b8c711f270794fbddf63ecbb2ac4a9ee6514a79878919f6f717a4ec9d7e4845fc9c4a9ae22d7f0f2467dbdd6b011ee3dc8b5f81672b3ee1ebf2b67dbdd6a5287dbdc87a4213efb7ba75ea21e4f976890ab879767117611f0f55b459af121e0f2509d70f7a85d9ee9bad4bf29a98a725495758e2a2d4a55dc3e0214a3c8a17b97f0121a3d4a508d80cc51587cac5e99a2573187aeceb788a71ae35cbb868ada760272c9c4fe1a7a8acad44c4a539a74e580aa30f1e272a0214e39b96b6f71e27abadf72f))
(br 71
(k 7 11 0x5a9430f2fc14e8d2943ad1ab11023694a2952a38a861ef517e31466cc45f99a58bd45e887469630d87bc41ae7293f5b968cd4f4d114a66a84409419e89fcf54268a562a0feb50e2bd1425a8bf3c53a8d16675ac61a112a1166758eb2cce6b110a78a95eafb0bd2742ed02b52c61a0a52c636fb05d0e645a74cd58c3dea14a274a57dc9c4c45aacd7a52c3e0217eb52745ab3466a9452ac5e325)
(k 8 13 0x16a29d1a50c3cbf053cc45a94246c361ef70a54f8d714e9f13ea1918a52c41630d0a927e9236cc54e8d10e4f88d2954ea18784f8e545c8c469426d1630ff5787acd7ef510e3f97e2354e2353e13d50a7c6b9ca4fa6250afe2a0b35e962651514c53eb513e53962a11425f94e8d868b12945899427d3a669e43689f5994aa11d62842fccd9fa9cda52a35eafb21e1669d166a53f92b1ea6694a5e8cd3d50d468873fc3d4e14a53cbc46a1c7a8a786ac5ae11a91c342854e314a19bc3c508a74694a3157afb4f8bd1121fd662cc3c549424e9d45093ad718a5ea7d7ef1))))))
(br 94
(br 131
(k 6 10 0x3a4f11154fbec21b1b4f9196b88aad60223de28b08b8c84f94a8b7886ba3c9f7db1c5a88f13f2d1025498b157d8a71153e8e262a7c469458c98a8f78aec435e245478aa53eeb)
(k 8 13 0x29cb9344c54651b10f31cbb3aeb21c48aa9cbf8d8eb13eb574c3443e1a3c446ceb87c353246487c35822fd3927ce574bdc2ee1a16c732741ce1e4fbdc62c5462b942ece538a3e4a3c43898a29d1a21c46a7c5da9eb30d04ad653e2a57f15086c3d0e4350f5390f5f839c3419c73acc553e9921a3884ac551a8f8d8a711b151ee9791e29c8f388c723d1b0d18e28697b954e47c658218e31d3f2d17e0e72747a5610af731ceb4fc944797e29e3621c9f232a77b89f75846a329f232a763b95d2fb1e22d48d87866a2a8d7d8e54557e3ed0f11b5f8bf879fc93c664a2d4e507d7896a5f8b5234bf8dc547d8a0aa57e2627f24e5d8ff595ac95322fc5f8ff271e223c9f5a8e54957f1b1f64943fad566496461e27f52bdcc7748ab4648d04e94a7b9fd5635d6a468fb63d658301))
(br 148
(br 122
(k 7 13 0x1424694a3f98e2a48d53bec102a972afc31ceb52823542588c71fd4afb8da3c7b8e535e5e1fcf107f6b82c51aa953bec1fdaebf8da6431cf77d9d62fcc71f6973a88aa86562ac31cbf46ac4a70995a89fa5a8d58a5c3ed195388ccfd2ea5729aee91ee11b3dc9754b957ecb256395962fe364ac5a88f4bb95d614244d528d15299226a512e47ac576b7)
(k 8 12 0x8d31462a1ab713935d168d85b91f4bcb4334e94b90d3a56eb51771975c1c66895196b525e609970f869191562ddd63aca1a5c46a1ec165c35caf724a27e47e5a97628235829518321062a6636bf14a4698ae98a88f27a92a644f6864f64e46875234a58cb04234994b8f73ad565894d2e4992c48d538a752ba5ca21e5897e7b8bb39472bde5e991624fd7663847cfdd7070a772825d6625d4e812352a11eb513147a3562c186bec748e91d224c58a3cfb255a82fe4b0f12e2151f076290f0eb2ed2e5383a91b47204a547c1d9af1))
(br 160
(br 82
(k 8 13 0xfb13d4bc4fdd693ba5f627c5753d6096e65b95ef1927a49472a3646d3221e93a55833d18e46d1ecd7dc5418e68b34e90b187a3c7bade4a35d0f8abc48c98a32c629cab73067a286cb7b8ae8b79eb95d30910f979d2264cb2ddee0b597a64878979e887a9deecb0bb25e7a32deeb7097266a90ff279eba5ca16e5088f2dd1b2f236938a949d961fd321ac409e5095bcf62a1568798f2511e3de4ae911e4fb2d9b010f143cfe3153221e7bd0c2c5134bc72bdebb1960812375a7ce6394959d629a7d2f0974887a9c24a7987a7c7ba1e27d0f4690f62a5d96256c7196f709f3952b84bac8496289aed6ef5)
(k 8 16 0x879ee74bc4939524ec040a72ec9f4498e68c95e284b349287bcf612c51e226284cf60241c2ed1b4f97efb62863a36fb66c54928688bb62c846889f62c55f6848aca4e84c8c4a8fb1580b945d884a5c4fb3466a2b2f10f27d2ecb6282d612eb2422d5cabb5bbd49299a0bf54a42fb425ca2ec43cd725cba1f5d251cbb35d835d3344b8e575976b77aac412ae984901264cb1015aba59a0974fbed070b0adc3ecf74fba65af108da5a9f74c258a132608eb14f2174bec74c245856e585964c9d23a48d9ee4b976b7a6c05ca18b0704fc1d8af113283982fb16a22ce565932424e55bc062a4acfb22d153ac75858d3576b717e0b240c052e759017b88f0ce45a7ca6a5c25e9a592c61ecb072bac90a5af714e4f8e54bcfdf62567306d2253ecd256970b525d3e29dcaeb84ba5ea8d))
(br 166
(br 82
(k 8 14 0x3a4f701fc8d4788d60a5447b34e98aa32fb25a43c83a1ecd27ee909987bde4a3acbb43c4fdf6e98abc412a74c542c495479d28d314609ef197d83990a65a347f125a8a329526253853cc532609194c4a765bdc42996548c132e32b187bd44a90f9ea32335ee12a7b90f65c647b8e52ec8358addea27c7f22a72c8c4b99b1974c24879093585491b0f4652a23465c3d193c5ee2dce90c17b9d25b9448792a32cb77b9d28d7281aec146a548788f2dde32f12ee98a825e1ecb11a8ca3d9b01)
(br 88
(k 7 13 0xc132c8f2dc25612e91d32512578b34465ee465257d9e23ec6323475c652a25c4b8eb47a0447a4c23dd67b8eb11ebb78add6b0d16e7b896c9c86a35f6e517e4b94223c74a5d6a3948b3ac9709774997472049314e749972346865a37230934c9970f548eb3dd3f12a4992e5db047ba1ecb1d26588b3ac95a5d023ad268f8c8f717e78c6c72bac4b89747aed6ef5)
(k 8 12 0xf50b52368d236b77ac247a9cb0110d1cae9849ee0bb46c5446b96022fc9593e6bad484a028d22a1428d84cfc14e8d2d44aa853e22b3d5baedeb2321a18a3948d53c35ee45423d1ae5809153050118a2d5524aca746cc5097ac3c14ee5868e98a88ab345dbd43450a4eb94a2214bb31c8ab34f550817f2786cac90a4ee90c13fc556a1d2e5236f51ee5f868a14c72e853c6e470d13e3a58e31cc14a93f394c12031b91c551a1d3211ee25e562ccbf48c3416a7f25caca42bb4f97f1562bec1d6a7439ee5f8f79296d25e5f9ee74c947b92b5f95974c356a13e5da1f2566874a5f0d10f35d6a35d0a5dd0c7b825c6d7e3dd3f74aa421cf72fe365daddeaf1)))
(br 82
(k 7 16 0x1d24285585d2c485879f6511e44796e58ad5ca62cf43950f9ec24a1a5e0fefb74ada3dd1b16ee512f46d4e65c3c48e3687c048da1f099ebd41f4cd7d854c6c216a22c5530f7a8b511e63b36032505ba7c46e7a7f80899304cb11af58795d08b808fae97888f142853049513e27e9e93d93a86a73f84ab04e54bba4cd7dc54849f618b07789257a84fbd596424f560827d4262c24f70f762bc47bbd56f2d)
(k 8 13 0x1ef25334749217da12e509296a72a644a96a72a3df6788eb21ef712a25c8f5abece21d265cb44bad4f1548b53c56e1970f0e58dbecf11d32325c4b5d221c87a9c8f8dbac78a5b0746c3443d2d40a46204ea24a98d7487b353d10f509e30d4b4ba24a9921a96ba4cb12e5f865cb5027554843d4e3951e0cea7918a723dd71b1233ae1ecb09fc8e1a1af233ac72a5e5ae9468cb17e91891b5de31b1caeb12e47aed6ef5)))))))))))
(br 94
(br 133
(br 91
(br 90
(k 8 13 0x7790730602a30a311e8ebc5056888f24e6b44c3f91f0528e0211f41c0c23f4192c9dd2a50d17892727e93cbca310d474d71306b0d66183c16023c4224a541c9dd2af242939053a52d4841ae5e0e69f2960a5fc6c4b53982a4210b1b5fb4c57a5e495d25f92f2fd0b27808479cc34d3e7b09f295d28381b5c4f9053a482cbc80926af3bd1213f35a7c92878bbe1a7491d4b52780a8d7eeb242899632033f8293f3c5d226f572033f11d9b83ea63150c32d41bbd464bca34144fa628ebc451bbe3641d3727d3f038b5d0127e0a25b019fcbc4065e1e31d89bbdd61a292c144166e41a8c978838fba6069b)
(br 104
(k 8 12 0x4fcef242779d2af1df0308551a0691a343a55e47c52c048ea2aef5184897252a8ce981aac8a83cc74ab23a5b9f83fc7427d1ad78d92341d3f095b5e9315578d781c14126b92444be5aa53f92123a1fd73058d8b913f82c745c92331296061de9b0fd24f2d62a0a1de838aa448a88342ae424477a0e5aa551848b15051463590541c1c0f2b95693b49d1348a3b1508f8e8b61d491558e941a955ef124e146b913ed713f93abe4289896b5d0710b3f829052bc47e0a244ad97ae4215464c92313049cacb327e5e23a96a2b4911a4c91248d060ad77e85962682a44489554160e13ead8aabc5184bd1fa0a5b0548ae45692f44e5a47d138e90713f1f82a95e2d3)
(br 76
(k 8 14 0x18e8dab66286bf48da4e72c04869ca455deeb1d6e91012b4897e8913bc48c04598b37eb5e3603bb15fa91518315fa86a3a9109bcc50659b5e06494ef21406781a4f254552221a80d550ab3033c550d778329de024068224b019ba8dd6bf059c94892b5d60856bcc4988d65fa26ad7e8bf21442bf45fc9490b9602d31068a8ca0cb311d698c345197f1d8091d4c444c9b98966435d626ceb2bccb452028ea9497a1a25f3744ec22fc5fcdd1398c555a474578ad2fdd74515a0fe41cfe3aa574bc41aed30d790a06bf758bf3c61a18f410919797eeb628f117e2a4f19fbac495d703748a52731307f2fe371d1396986b2fc59b4c738db5c838af9ba7e9792f25f3f5fbae0305)
(br 139
(k 8 14 0x1211ca14ae56bba507030ef5185cba606226ef75aac8091d81afc4fd2f7585fc94e580b4c53441a957241cb33ac8f98ea55682cd2220d4aa314a4f946c7077a1d2251bad8a18a74bae1a146913ac4fae4699d649d8ead8a8b33ac8697275d15151722e62674a963af120234e260a2d6d6120d465154f69c1cb0c548196153da6b35c8d340dae206e940420d7220d3962bc54a4e46bc945c9d33718a74891868e92736b9bcfc3966e495a72f0448fb2569a7dd705)
(k 8 11 0x1151dea313f72a4274c0c41c81b05ca226ef8a8ef227013a6468d11d49d1339602d31debf0c526dd63ac309533f26cc78093f09b9fbac9f9d70374c14938ef8d93144486a2b1b5f88510b1d395a60d390a369fc060b4f15e818546bafd21a90bac75c0c57a068382855e26eb29e136eb49d5e1d282c0e3e44dde615594747c47c617ec4ca7a4e2be0e63a3f2113124429463ab682617e8a51cab981cbc5ca0241c90cbdd705698d73bd270d730842b5d2780b4c448aacc57227dae28cb33ec0c40d274893a25e9f29281a8e4566e93a46c228c97a7c1ed3e7d42bad7f25)))))
(br 95
(br 117
(k 8 14 0x93911a393ea304fd56228aab44fa3a82ba440537518a940cf14555a20a9acbcd71625151d9acddd20f197ab497c449f89f35e5e4766ee9aea2c8a8ef4044068e4166f6b8d85693f1518b05093d066b01978628a31ec9fa3a471d4348ea5291c140ee9f4065e19e8e40dae27f019388328c80a1e6f35748899df551358fba44d51577cc449e6b010f1a3c36229912d0f651cd6021e3314349393242c06364d448e8e4d5296ba6f0524f0d74ad4244ad26b01103aac465e1314851142d0d1f087599351ed164fcbdae4b515214aa8a321602ef2030321e8d901a8cd66e111aa8a0a6602879382a4aaa168a96c44a0a5a5049a2a4e912a3aa8c90891ae95221e4e9915d8788793a4285aac0490921b084cc843499b0f9a9492930f10e408cf2142c168f25)
(br 126
(br 125
(k 6 10 0xc714609aa2e630f4384fcfc22d3e43cc58eb91479f858d56672be1e28d8ecd135558932d85c9ed8e24d5e0ba7b24d47271316392f455a64d49aa2495c548888b215264bd4f9acc61e51c7b24e4ed7)
(k 8 14 0x19b0f172d304fcc57227d9ac71a66387134d3e8a8d359b5c40d1b146d31464fb1d724dc2ac9f33947b1c3c5193ec71265053e27d0f1b6691b0b343d064e0ba911a69318e4c5a69f6b9842e4cd44caf1e26699e8e2361d280a82ab27e7ecd2be6e2e45193ecd6393134d0323689a626d2cc4c515b1a3681cbc4d54f98c3d0e115214f72b10f4326a499152cc2e9b50e4548dcc53f37098cd6822630faecbc8dd1c66a1e2cd31819038d905262a0cd48d89f81c462b4f6ba2c699012b49bb149fc4c3888724d5a5554162c9d223c49b9254358f1516631d2727579414c478c342a90ae9668a0842c7622891264591b20c87a2d5231c4498ad34fcc42228b429358d93522285699371174326288d3e0693acdae99))
(br 116
(k 7 11 0x1e21168745e3649491c161e22e21c6d92cc606274930f6a393ae427de227c8ba7f018d824c832cd3b25878990fe930f13ecf6a39393710b2513f3509bcd53e6d10e26f354f9268913a519174face06cd10f49d121358dcdd0f09943c9d66af04fa1491c352509f42c1636214215665255191c161e15e939385a937459431266d92cc422d324f88b49ace06d7)
(br 136
(k 7 10 0x31d03262215af0f49c63a3626ed78193129ed787a2c436362ba9ab5e1e24b412624bd675593a6451487a6f1d33486c9d664dc2be9ec529eb98abc443d225784fc750346c49946af3e90315f0f46d32ef0d7699153344488b8ab5c31d9a50d4f6bcc61efb)
(br 141
(k 7 11 0x262a7a3a4c51d638244ff1d8bc541058ba1527488a924b2757892a1424d0b315c9271224a85940acc9fa625981bd456a13f252d6aa85668a912522d525988b4fa14988f640d2720aaaa156653d272a646996bc0459a624d63a4569e1ec53d9a8eace8e53d0d26424d9ab59389acc4475225cc5449d2213ea366ace2ef1)
(k 8 13 0x26ac75c898c3dae22f2923b4177c5445d2613f49c75155c95ef11e21ec4fcf7051273d89397d270d4552245478b353e24f352cc939ee022831525a1f61b516b92be6b0103dcfc98c35152e926f1568fb40c899635566315414989154c61af1262a6893abc0a998a2e1e93b5e6a21ed782c05332f1a663a428aa1e2447b2cd311271593831ca3668a357c55de19ac70d331d72668d36bc845ae6266898d74852a453e628f6bc3c14fb594647c5cc74de622cc8f6bc0c7d8874789905ab5cda8f9888f59c9e0325))))))
(br 99
(br 125
(k 7 11 0x13f9090f1fb3f66a6c8aa7e2255a49d8219c9966abc0f13f6c73b49e3e244af22ab922a80a94cd9fa8c5299a4d85c99a5d295461cb214144894a394a6a63475ca8e3e35c3f4a3c959a9b878d74151e7b24e5782b662fd8f849d319099b2519a98c4493a6266bf61e870fd9f92183839907789e5724d48aa0f11146444f13ca96761e478ae4b120f219891141c83a0afd45483c85ae9f)
(k 8 13 0x19aef1319799a25439ab4c54c93145bf41ae952e40e6a5a0b15fb0506095b150cd87a65de26286c8d0f13187856cc50d91a65fa8d2460f24555f375184dc8c3ca955a226950a398a26c5146b926e4be624de3a89ab44bc9f9ba2219a95262c57e91d2471325e4bd4b3156d751628d0d23a4be264151f0111380a544dd23a29454a898a1c958a8951e48752ab53208f80a9452a8c518da8a8a321c9f52ab44f8a50714fae527078bbc428c9f0d752946262a535d3e6104b55b3107998b154a3950f5c85694b2f0889c53197a7dae8b07357a6224aaf24aa544d1e628c5226ad14a956ba65fa455312730713ead15a8e8ad898a32b5728b0af2955a9902553ea551893838a327d5b1778890c9c15eb923d4641e0b1d0af27e4282b5c23cc143c4e02d3))
(br 107
(br 85
(k 7 11 0x414ad1d693868b361e19a5788545c3df71124222d1f08b9babd217587293a2d4a9222853395e45c943094314b51475494291d22eeb48ca59cc161ee902795266a2b573ec8ab455e23f2508fa3a3ed1698204a574ce480a62a0974504bb90b2582898a3a8574a2c339014c59afb115a0a72888cd9ab461efd)
(br 79
(k 7 11 0x90a641f483a0d6a90ba441bf44860efb26e918e926b050809cd3268c8d1a4dd230a59b93147647015ac6c1cb3774845ba5064dc8d22a838282943face6e4c506e95ac0c7483365b073a5063a451e0e838288d2ae405321cb3974ad646eb20a08548d354cc95d64bd1125f21455f611e272858dc160214a12a911c4d1a68d18a8930ba3cdbe632f18a9291568c15fad3)
(k 8 13 0x45ad44bd6aeb20a1d2a523d6b03116152993041d3231531143926671033ac9e7b418953a481ac51a1d280c8ca512a66892ba54a575ac3c439378192f758e912f2f8fefd03ae4a71254ce3fa4c498ad116fd08545ba54a49474c1498bf53287878404ce939d72f1d27f06713a4a94a7f80c3d6a08fc14a48cf2f7e84ac3e027b1824be0e7e8853f54a414fd1317e941416030f4ca1da6b308b46852cbc953349a94ae95a84cbf5a60677eb34458e693cbdf611680c3c8a883838e9265d70508934656d321e93bed26af)))
(br 87
(br 131
(k 8 13 0x41477a02b51324596a2265968bc42360a20a97d042cb45e24bd053c482c04e95acdc9f9de75a0c4952982a4225e592c67ed30e59fa4efb0d12648b145528ad59cdc45c8c4991608ba2ab566797885152d4466e44d4591a2d1a0f1a99de7d1e2758e93b88ac1452bc6a6455ded14183591f49d0645d8df651c830d67724e4852575d4c4064e3ecf1a284894b2528e97b4497a65d6b369a1c4bd2d504a2a5b3748de211fb1d14415219fc55f61053a52688cdc45c8c8ca42b1bed1a0cd80915789d3373eca2c8d6a1f7252aa86cb4788f1869d34725a9c92d78c7c16282c967616af1a292527296b459a47ca2c85d357202414ad789214651d74882cb424e8b217dcfc50525828a3c851f78bad069f)
(br 147
(k 8 12 0xa52cdd30f166418b144d56d1099469136985191ed15588982bace5e990b24be6ac112652a6ae95ac0455561405464555a7488f16687a78e914a9512f3a54aad20274acd321670113559ba56a2265855597c5424dd2b3226979d2a568bc4929fa10192a8e425154d12652ca452963a0c9424d1221c93598b31e280a951e202b351cd5d214640566594d44b6929293f80a944d46534d668714972a0259a4e5efb)
(k 8 13 0x246609d6671463add2345fa770a33b875b44cf47092c8cd17e82668b23788d13a50d4d5d61d6a31237e8749354abad237899e8e1d22cca5788fb7ed14888d17e9d31d9ba7c3352d688d1699f6484cd0ad28e6e0fb4544eaea51d22544fba44aa8da25a9374cbade257046c8c55b45fa28a91acde27d84d546d175a1c438fb3c55a1e2b37486713e1f6674ab447d8f168a6421d4116b4d1a2a52ce4ae96688ab4468ac4265a2cd0cd68a32f127292881444a5292aea4e6ee98e897b4459c94414fa59c043c48790ab4c112982824de3378e87d4e4a992ba5d70f0eb0c32d4555623a3465b47788609d71143475bc5623acf155e262d4f121a78a659aef)))
(br 79
(k 8 14 0x77bc48bc0ceb0738da064750307635a9e438ef39c6de33748c52bec3d892c459a19a77c4442ba49aacefd9883f8cd33d3c445253a68e2666e3a62e738e8ad20a9aa65113a42168e3a6af2575c3c829d277a063a51d87883c14a32368191b83a1ee9528345e28099d0728c46e6e83a1ee96683b9320ef2574c3dd6b51d2455463341673566ba606778b13a4589d211711116e9a7ae474868ac4e988c74254254ced17e91d13a3cc95d2cd879250cd929a31123a92ba48888ab4546ef10d20b2551892d05050e4828a319de33574c5dd6ab0a38b843c44fd4740836887d20d8a4abc54622a8ebc55b175282b66a4a842c6e0b0115a25ead98882c6e1a2cc499f4a592c5dd6d3)
(k 7 10 0x93bc493bec266228e83ea1e261f6fd2929fbc4e552b4c3350e334669471723c8da1e43cf2877888f5a88eac443c0c55cd13b85068f2515a60b450eeb060c4c9cbae2e226a525a8885539672eb3b88ab4443478b16723164a14378cb49bc55a2eb43a8d56ef)))))))
(br 130
(br 91
(br 117
(br 151
(br 92
(k 7 10 0x1ec8d24c5fa7c95a2a9093f899bc4e8af1bd221226f4d89ec8cbf2aa6f4fccc9592925240d85414067e404d727e422fe07250f2468b324c4f9ac3966e959cebe28c959ae93698598e69f13e48a8cdf17)
(k 8 15 0x1435f8732a281a45660bf9fa45ae2ec50e429f176a506f2fd031d13a9986f81a8659a451204fb5ea3170bba88bba0cfca0a221226f2fea3031ae5d8bf34d3f213ec9490a7e1f457ad44845dcfeaa6b9bd122666f11242ad49293227cfb210990fab5af8b59185dd54df3f4d81cd134122a428e6995981cc6b4fccd2513eb509f954d659a657f011324f87f13c46a2e8ea225f16a472073727f2305dc4d17a092b809bd1213a6f5989913e72aa491a3a9d5f85dc4c40c8c8989d91cfd034dba4529172646b9172ccdc4cc8cf21367d26e91a651a122995f89d1518e99cd71254d9214caec3b85dc9513146719f92581881c9541958a38ba44dec5))
(br 139
(k 8 13 0x244931d29297c14e7934cabb0862a44b27f0d72ed123152228c9d1d262a6428d8a91199bc7486bae4a8899a0b14e93f86b922c5434e99fa3455946498e91262cd0259214be11a277515055f4096478a14fe2a30d139a0c946291337089598f1868a8c9539628f174cfc8393d123499c825bc5d35f37c740de2448569acc892465a851d3fb0ac6d7699215444492341379f64a1e2a72cc3786b88a241ac539cebe0f273918931fc4e6be9d9cda62b2afce4f1379c61a07f95d7d23103a3ab64e6be2ce7e6f74878a66586575f0e7230719ea344feb24956f4fd5fa09bd729f)
(br 131
(k 7 10 0x8ea4272cdc2cd4ea0880c74113154b6934137d7c3bace136b534ca3a766f8e9671dd1aaf10d51cde4e49cc6c5acb6be9f25a94a4234e4a4a45dc851a4cd210df254f843437c050a5ddac37a03258e87d137370c5789bc2a5121bc7d5cb4c13959ae4c58d9398ed7e833f)
(k 8 13 0x8d9730113a74b941f4991be3692a444cd7280891629d28d085266362833f929d31d2069c8449264dc748d57839a74995f82e501a08bf92c6c4e56a061214c6234e701ae8612740c263ae9c64b234f89cc4c2657e57c6c13244abe7210a9d26c72a66371d2068d9b91d5ac40646b5a9c27271869237489cc6c42c8e02b51398d93727627410d39c84fb4cbf4287b89a061024cc749f91c967ed723a3188ec967e40434e7288c346986b1f57f254f8632cc9f13e59afe361114fae450e7e1ac7d50d3f0111d9f93f25918314f7251253fb4caf07d1cc6b919a69f13229ce613f254287f54afe56f7))))
(br 142
(br 123
(k 7 13 0x7d04ceb25f9c4f6c509d3d95683a3c58cde5f8379ed3a4e481c95568903db4c81afe4a12e2e46d3249556b324644abc06f16eb65f628ab50444a464a166f127a166a28580a9456d49628839c63217c3e96a7120ea7868610ce86a7e6f27eab15f9fc0e4a25f2341c92a0f3f2ce029b14e4f8a74953612c1bd3a4e53e6b13937a6c48aad1226e0e4e440d05013c54a4848dbc451b4c3faad66b9)
(br 129
(k 6 11 0x45c2e68692c7ca1a72346a2496d32f1258fa2e484d197acd150d726c7d4944d9c6a22e525a0922225a214a16a714db448fae5e33f)
(br 141
(k 8 13 0x266b9314838b316d376bb443d9125289f264a5225ae0bfa3a6ed70e22cd332f06f5994b173989b1467d224154de23c37a6c9a2bd121bcfa991175c67a35e921af17ac9c62a20489494afa46698de995d851ae4a72cc4da7c83a2e8f0738b972bf09dcfe0e2cca58b9fc528b3294722d502294b34ccbca78999fa5e47869a3c4c9bc4fda69f208995fb5d0b010aacbe7e2cca58b9175c85994b176889b2ce1af1)
(k 8 12 0x2bc97b4c9c9d297b1c8a93718491345fa2bcc728d39748d331de23a5773f123999595067e27ed15d8629234fe4b51123398d38a976d17e8b31419fae44fe864fdfad10af2ee7ee978c7c286a5998b18bb2ae7f438a9432cca1a950d2b250d4ad113fa1a72b97893f31dd3171225c9394567640536101b1c54b5ac69b57891d6d3b22a2644e6c63a67e6141a6d8e27f5b69881404d11226892d80914749a217d2d80d8ca1c857707))))
(br 107
(k 8 13 0xa0cfc4fc542ae7e4ac55cfe2b132c658d370722e8f8a5247572568bd8e5e4bc8ca4a8bd8d2111fb1ba67ebb27e27e2e2ee0e2e4266261673b8fb45fad30b9538a7316822e52b4fe4a16c2cd3ed312f27d6737688bf26f490664788f3797f172728a9773f17e2fe7e7b0bb16667378995f8632946f57cbc978998b8bb0d62d8e3159fa343786b1bd5e0f66116685455a64dd4f0deb329f1539a7e031b0bb8f8a0c7cf620d3e47c7b25634c38a426f9da7d6647c4f937378a831c6c9b08326e321226d94a345aa4a4944d91b29689ec5c9a21ec9b2edd292d067f03)
(br 137
(k 8 12 0x3dae4a504e5d33f519074fc95a355e4545789b9fa358e2e4992943dbc5a627695cfe06830d323d1f9291f5c9a22bc9fa8c5453997c0d8a48c8f87baaae42fc9c9be668bb14579a61de36d178a448aa6e1acbf9fa0e0f697cfd464fc8d2363590d11b3f4dcbd5e25a2be661ee7f07698a545437cbd8f0122e8f88d2649b0a74c936a59788d06f4491a9b1174bc3fcfe027d0893f8ee1372f37a448a57cd12471f10746c5c44a462071548cde69cbd0ebb)
(br 92
(br 157
(k 8 10 0x499f48f96613f9c9be0e9115e0de917ba244fc7f27272b1e0e3c448b4472d063e7b09d06f4e99e564852b17e37c5c5f85937cfe022045994a870871ee829d1668aa0e937283d8b67910359b4c8a87b9fafc5188fa74f659c7bcfd366f48cbc83a0622f234547bc1d2240c91bde5620e8ac5c74cfe028d20656d1541e6e18e7b1ae461ac3f62a83cdc1a251398f735c8d1a2348a9f47b1ee895f8a331c3e9d30707d6395e58d3f3fc7c9fc0d063447495d9291b3de7301122f11d28f8c74ce0e8d87d24ac547def591d28f9634ce0e3c636294897bd04de9f)
(k 8 13 0x4e5ef2b46c8d8f73a6567d097a149127de247ce9a091f23e74d048fbc4de3a48f985111ee913eccc4be361caa346e0e27c8da5ee512f59cadeea725646e0e1fa911123c91a78a7e3e0de91a7c5293e57cadeed111f55a36958ab4ad1a4ae5e0e72b0b339c6d3f17091a2aaf31d361233f558733f51595899b1cd306f5798e9b83869cac69aae2e25e468de9b08d8baac35956529672b7b8449bc449668724c1bd8e29656598892ce2e3327e9589fa45e24fe027b0fa4565645e028d2928b9150dea5959672f17e378d1445fa13659a448d78a7e374f))
(k 8 12 0x4ae4a80bdc31e92728b5494809bc839fc1c379064fe4a688bb396831f16a3c90e1ac9b9b82ce367bc0444606e920248b44b63448969872ad4496067b96c7292246cf7809bc448fa68b4cf72f13a1f66e29c9ba24f2345a628cd340d063c47bb445d92f8d9397bc04839074de363463f590c23c92234d033dcbb44d04de9f13f9781f48920d3e3a51b3f09f68c563e257014941ac9b4fc8dee2447d20c489ca5dcbc224f2379069f09b20de220d768d8387d0f12ee0f0d08383ba44fc41977077489f7ba242ee0e23695a4444aee5e14a2ed131f246f7177074fb468aaf))))))
(br 79
(br 117
(br 131
(k 6 8 0x1bc9344499838c968e3ec6f9792d46c49a232fafa6c99a42498a75a9254cd06a90b9a08e248490a6711468a55a91526696c4497c85f743)
(br 116
(k 7 13 0x888859a9c488a342e47d88aa4928928e51c56b399185fd1d2f8db5c919234691148d3607d5aa6c446868da38a925a2a55392a5691d5c889492a725a8cbc3e8794c96b433b92f25a444a597d045597f2543821c712a68f2527a9291da1c8d4f0f1033c4b93c9519f8889e2a54fc1f62227a691f4e278d44fe4d52b0e22e6233d4688b0715caad5317)
(br 81
(k 6 11 0x809117dd1c234a95f8d31a6952e65ef712a4e5112e67a2cc272a3a7eb39a9c4a909121566d392888b4c399c449539389227888d88a561b17)
(br 76
(k 8 11 0x45c8bbec1bd62909217dcbc7ba2e0b329cf2f71f6d727e9a94e59c5e370d09aa832b8783797ef7139a39239fb5e362cc91b5c2ee6a4d9ae8d05521f6d9aafc7b91b485ae6f97c042ccee1e46f538b31fca98b83f935389e45392f4d9bdee242cd2864be06710faa95f8951067f14717e41d5d2f4fe6a7125e3dd2f4fe469b6b8f745c4bdee0e2692462eb301be8e77879231524450b477b86f2162e7d04a8e23ec8eae2547d1c6361f47197b5da725)
(k 8 11 0x1012021de434792c3c5a8a4c8d4e5fbdc7d8f1869a60a5a4b4d67170d38b84dd25f61c5219294327ed380b5c879ee1e4d38b8f72be1e4bb9a9a61e637178691b236f714f0f1f72f808d335d172862fcd399bdc1a67d9e867a3879a1c3e4a4f50107da3aaf2511692887173217dd545c9413e895a6b012473d5392f26b470db431a67d92c3c7d93626a8b3ed25389a61e492b4e5ed71563c8ab8085fcce1a1a72f09b559a634ca91c57f4717f3b92bdcf711)))))
(br 107
(br 141
(k 8 12 0x6f1cc0de8b44a0e1bcd35292c1e56652907294b3378892cca56988910aa57d98c5a883c64838e2fd378b34fd7e3f481bec9c90b01699ec4c9a27d8d32fcf63ec7d98c5fcd4b6b4cba1a657acd15378d31a6b3456222826f3ecd352cbc469a65286f1d247cd5111989f9fc9a9cc7491a629074fce28b34c971722229242c566e2cc639ed7e103216d2b31fb071fb15378632027b29442acca488580c55a73b0a7c44f64d469ce4cd4c8737489b2227f0e24d87923622731a28b89d1c4419fa9ed31f62b2714d64a68bdd0b23)
(k 8 14 0x54d070724a7e9214560efb1324fd156884ad3baecfdd222afd7d891a6c2d4839ca2b3b3ee0eaf27e7e89fba62e4853948d5b1fb3b8388ac448abf48ac1df6c709fcbdf64949fa2ad112f9fa2afb7eb4c7d8ba37901918fb0e2bf0fa3db4c69acc1a637a6cfba88808e23eb4e73231f6698d352a3e4a2b6469f61a21f64a86d6da72f1f650d394f4f64953d42901495431ee772388837b1519494fb256b30fb8c8a3cacfb4ee4a10b1968cfdfa48c9c9bc50e42fb83bdc3d9662444e8e33f4791f14152a772509fbed2251ce3197e9371ec8324ad30f234cf6b322f158883cc448bacc4967695cfdd303))
(br 142
(br 82
(k 6 9 0x4040def7928f769a3c8c98a69a8c3dd0746e02852825c86f1074dcde911a66162bf42ee0e8d8bb87a0246da226f0f45de2e9)
(k 8 15 0xfd878c78f9ee09b87d6e0f530f72ce4a214bb45636748bb83c5c3a4fd1ee7e8af4dc1ea6494e91768a9671b41e2e6f1ee2ac9b2ec137018da4a505fa749b4929d24052569892bdd8a7e892bdd367b04dbde4a26c404fad38d887a6d197481c64a68a3ce91a31f7e92e7e1ef253a4929d226e366f598adc3cf70f31b136ad8af3de763f6366f2ee0f4708ab1e363a459a5f1b87834e7725236b37b8a30c58a912315671b3a62e18e31d375b0af31ec64e5ef3b22a4895e2d5371b83a4c31cf78084d83e9669b6998af71a2808a8c9456ea301315ef2f18e2ccc57bc6d320673de6653c641ef395888915e5f94e7b9c6a325112494a787b45fa1e208b38a9d370f1e24db1dd20c5458b54dbdca18b54d98a7e9a31b11a5aaee0f23))
(br 102
(k 8 11 0xfa7f0fa9b2e49189b2363683b442694e0fb45838bf88859c6d1111937c1e1a0bf549231bd367d0de5fa264a5c81e48da190f1be1a47a9c429114ad1b3cacda2f70ab7ba1e454b351846ccc274f647c3c55bde22136851bc4288f54afc4790a8d8d88b46c528de88a6c1bd3646d6448d114690615f1937cee0f010bf1670fa085fa46322473731cf741c234b259a9c8394733246839661e563255c8992248aa462448524695a367959c3c29e4659bdc46c8d20c6fa486f2aa8d8cc1da2fd)
(br 92
(k 8 12 0x18f1f1ee8f95b2ae2e2fe361c4a94bc59a2b117da8c26de22a5f70711b1eeb35391b48cf747d079991515533c8c1ce46f741da220e9120e7bb4491c45f6fd20e41c2fd07a3bee3627e83bee3e91ba48f8a914ef187879639371f71f2367db1c9c8798894a59c5d460f21e62eb322e87a945490f27ec778c8dd211548d0f1f2361e3233394f0f23e52a2a3c646c77e8fd20c7d9fb151263f4fb41aa43a446b151648e361bc91bf4a54dbc60f4f18e19c2c64a7db1c4e646f77e859c5c8bc0caf246c7748c72948bacc1f7119b91f3ed8e3c539203118bc5546222831fa80a23152323dd8a495fa3a5073911ba0a668b8fd68bc60f3b)
(k 8 12 0x698b38d91e12a59b4c4953937b154640d1b74c5c928a33f479146d34a8fb1f4519fa6f62b1c628d14054e18a68c44688448fb113d8955189aa071147c95a6f703a54f1b3f8489a280cfd460fe3ca549c9e2c563859ad577071237d83c6469946c9191548df711099222fb4a93722459949449342264621e2a9568bf420e8e46ca3cfd4ae98f87dacc688951e2d14cc8dee176fb51c4d858e3e1c667157dd4c8c9fb2383892cfc3f51146e2b3724644468bf62a8709cc6cfb9f919146c58a91b91b1c494a1a369991bdc254de388689c5062a468bf4c5128b5a187ea0288c544a8fa62bc4bb46c1e76af))))))
(br 85
(br 116
(k 7 11 0x11d14b3314b0311d468feeb123a18a548e261477ea942768e9b8e93f09b2a67192a475128e918854e63b4375c3c5d8bb4754a23aa525292840c94ce26c6f3b81bd8a4d95325a3bae1eaf15e0a945c8d7224a99c8c96a46286859291d1fc8d53c3dd6bf0a547d5e4fc7ec7d762242d6724951d42916b3047a2dfaa511b1708ed0d0a5dc8e1e4fc9fc8d1705396b23a1c3dd6d7)
(br 126
(k 7 11 0xce438a319c9f86791c94338a9c552343bec8a84899e46d157c7c5c9414758a2e4cd1526694a2c646af9291548da228f1d44d4f0f088bed1f5c895c7e761ecb30e248c64b966847c8f3794f19044d1d1e8f8a8cfd6725067408c2c58ebdc22e7e08f52b4c688851ec8f458d169cfe260464e25cb34859fcadee3dc4fd1569976d18f894ae462d04388b3296832516644b461ed7)
(k 8 15 0x11918b17529d6f705c98a8ea941fe2eeb7b90f0b36694b1721ed71226b8716689da3acd11d38b5cda13648c75122054726c8c9191f671a3b356645c809ec809ae9dd048c98a4892b2331780c754af747c943adee8b91f276f71af174780b9a79128729e1e6b8d78bc54669726bc8c4cdee8790f8bbad1a0cd7b9aeb321eeb588669d66b8eb2a269b5e470f23e47e7627b0f47e46f7202669d643ceb5f8928bf80b345fbadee3acf76bd1cf711)))
(br 73
(br 151
(br 117
(k 5 8 0x2cc5193228c80a652227278ba4254b9699253ed8b0733abc3ec749326f4d869a649cba55ed7)
(k 8 13 0x10343c5ca3a444fd66bdc164a309192a641654e7b7b8b921ec546448a1f254058ea5045c4e1e19b1b23a89c3d7e1198da1f0163d6c1371d478fb1f69b5991d1ef3b1ee9b05b87c4d4e39428e2e89a4451ae440546cd5f8cd21e9b0714059a26c7d316266d1e28087896e26a56388dc3c671e248a02404dac757cfc7291b8091387889cad5e15e87203170b27291b80a9d7e1fb55315192270163c5426dee11387a2d4e2e54624480a269da9453d1345ae446a6d8e16263862a44df6311a37a2c132910de67b1a6cfb578fb1f7451371d69c1c7d97e1fb3f41cfb57816e7e8ac4c58cdf076388d3f463dac83a2a2343791142bf6b68b062c45417ecac19c4e9cc7496eb69b8782d9ec92a64b321e45868bf4b616df73f2764d9f645c1dee2e52541c4ad4a83bdc838859fbeda6d7))
(br 139
(k 8 14 0x4fd0708b28d4e41d8e5fae48a966cd16683b5c889ae53bac638809ca9ca0ea35c90f40468a64a3669076b8a3758b935ceb18e9912275a8c8b4110166a22748b935e0e10a83a2243dd2a775a344e507294eb518eb748eb0a375c94469a71b1d7070d775ba4de35c87a7e40cf78c9073ad1aa71d224636bf4291527280c1ca563c746b8b911ecd35d661caa3172c734cd78389c9074e67e434e987a9c74b5dd6b1)
(k 8 15 0x1031671b22a0defd18a72c6e7ec727e34ceb7d94319c8e87f19d661a2fd8ad3c479fb3f81b5c8d8f6404a7abf258e895a028e9af259f89fa9c8d946af75bdc47875a0d5e23c78abd1a23caf31e3a1e2af15eb143853baca30991f4fe47b1ebe3c47ec5478b1cf710d62bac638af59a1b1b0fd3142be03199c9193149114657b45018a8af31de33f37c1c29e1e206d712563c3c6b9ee494fd3a61f1d52837b5c2fe36f7026cf658c6d9a136e946e3b0f5981a6d77bc941365296d1e629ee44e1e125504b7136b9f6fd22623cc523b0163c6e7e23a46962e9166868a99291b405258890308594a34a974a9c434a357bdc889d2d77588e9a68f1724fd4623a89c3d1621e1c67e8d21ea975a9c69b5c4d8d37587e9bc9ba088d8c575ce49b8e8a90def14689b22c3f61e69c6ceb58abe0f47)))
(br 67
(br 151
(br 117
(k 7 10 0x24546c5048c94c53c87dd253d1232569acc428e91362658aa55d84d9bc2164ad359b5c7d953525a654892d4d4948852522c55185da5469acd32524e50995dc3dd2af0b3aab0154880aa49542813d524e28b1f5caa974892acc54b1481a92e9244525214299ad7152225239ac0532bf)
(k 8 13 0x6f34c1eca4bf57e578d359a448d97e5798f01146549fa41da6e511b3ed22729231f61f69569c1d7634c8d8b37da4491a0ee55cd14ad8bf31caf8a8a30d6af2ee0e20eaf31c7b95f0114e41cde69b943158e83aed4b3b23208954966bf4885f9ec9b8788d8f79da9c7dabcc71f6454b38dafe02345251a2a70a5328de46c0576cd1075798e1ed7e0fe5f9ec5fa2c2a54e63a6e1e28d1b22a8b11545afc45abc4d62a26d4ac780852b1c43cf63a516a707d458f6bf728638f6ada945386f63c543a54e63c8c0f246c3cd3a4a2f075dc4c22d4e5f84589b264ce6f132bf598adacc5997e7b115538fd59a2c2d8a545a6e1e22c21516a708545acdee2958e2943447d52a6c266b6173257eacda607ea64de245a6b30fb8d91387a9c3c901378fb69a9576d7))
(br 139
(k 8 13 0x53966e90bf5483890f3ca2cbb5389559c445d8bb5397e3ad669916675a8c2ed15176b33ae6a0cd51c545dc1c669aeb321eebb58bb177070eb53ba4539662af395153d1af435da66461b45da25071a65dacc5994e434e931546eba99a45f96643d1b0feeb21e8d9d653538bb2fc5d91b2868daecfea713b69acd322ccbb314a9478b90bb89c1c4899ab32947498aeb51d042a49908f44c44e95f9763ac43cd7428e543cd774a2c8da0e43d071af1b4c91ebb5385d99b0718aeb51a345391b5f9762ee0e146cd35cd3599071aee921a74c3dd6b1)
(br 145
(k 8 14 0x1d6d31d6bf0fb5f95efd21e21ebb6b8bf75ba42bcc72ee26668bb6b853c3caf21ebf75a6422d4e34d6628afb57c1c758da35d6635c4d54375c3c6bbdc2bdee8794f6bc6d322fc87a9c359f6af7e8a1bac75afcc723675976d77484589b69acc45a9c53aec4c916265762edf6af839a45c90f35d4e31cf743cd74c8a926c3ae1e43d76a714e5f9015798e1b45da24eba9a66221135f8fb57c64d17e8eb10f75afcc735dd211622e1ea7099458837dabc29d0a2bd32bb83a343f859c05ee29d4f6b8c72ee3e35cbb1aeb31254359a6bb1c5991626d351674f66842a735150d356b8bb1d28b89892c443c91ae975a9e1e0eb2e516a70cd44c92bae1ea95f9ec838bba291f15f0717e5796663cec83874a2cb38793534cfd63d3d7231cf743d9a0bf879ec57c1e2617e8798e5dba5ae3ed114341cc87a14a95fba5d6b1)
(k 7 11 0x4543ace939606132b38dafc2fc59a9e671ec8aa3e0609959afc818a529e2a1fcd359d3e36d72361532355e639af1118e6bbf62b1f080a3c81a8c80a3640e4a8f9ed4a2bdd6f71d62a7013954e1ae729e46ba1a729bc3fbad6629272d7c8fa0d7620c729bc58d663ec7ea0c6fb3d043c46f48919729154e4a923efd41d4c7e8cd2ec37ce632b1088ac6fb3ad065da355f07))))
(br 61
(br 151
(br 107
(k 7 11 0xd352a3c759a658afc5886f52aec5d9198da1e4644054a4cad5ee17cbf1766f7e919123253444f6b6f769acc3dceb1cd1a2466743c3450152a46f7246202a53bbad6a0d191a226716a8f6986716639c3cd33dcb189da9bacde9b18e3ee7e29f231fa9598e6f3ee363f5111bc16e7efb48dee0b6a5242a0a7b5b10252a6b3f24652c747ec4e1ea7)
(k 8 11 0x11d24536d319a59aec40d3626ca51f6808fecd59bdc28d72264a366911264a37582451651c4c24552202a931546eb3bafc878f73791b3de463dcf1344545ef011017bced4a4fc9da9f1b27f071163f4e64dc3d722564553f80c6c5dc1c48e568e86f27ea548d1180bdc7e90d4dc3d9a4fc809cabf1ca8da06294a8a02e5458add1d351723ec8c80a94b61f5770f89a9c48d36464c5404494fa2ed2a62ced4a53c9d2948fa0ea3276a71a653a6d721f5191525f94e4dc34b91524dc059ac7))
(k 8 15 0x8ec949296ab30b55290f27f214c8eb34c20268c3d3f1f99c5a93c75907203390d3a993b253a61e41c3bc95ee6f061929015a9fd3607f26dd30f27ea7c6c41d1b5abdc0de994961e7bb4d66d714f29427280ba67e878e93369e9d5c8d75d83ed72710fb5cc84a7a3e9d4db1c759ae444fd598cd35c3ddd63adaeb11aeb34c8c7092badee8b54afc19a8ec06367e9d223674cfdae31cbb101476365d9fe0e1fb2b1394943fced9a4fdd70124a7ec7488a7ed77b844d7266aa4898732a5d29b0f22d536468e949552eb24a475a274bf45756213a8dd3d9a6b8fd3a6263a5d6495071a2fd0b1429769c93f4f53978ba63b5f29e2a27f26e4a8385c9ae75a3475d45d22cce97e9be1ea7))
(br 55
(br 145
(k 8 16 0xbb2fc274956bacc8b90f25ed7598d75da9c579a6405511aed32c47b9a71d338c71eeaf28ea7b5c35d3669d946b8f735d3669c745390d1ef01579376ba3426d4e3ed0d5793751d5b53daeb18d875afc2a2913b8759f659d44d333901245eeaf18ac71018d9f619d3644d76a71018d89b7b83b925a9a6dd6d797a64244bb97a3619a9b2ed37338670ceaf5f872922af7b8669726729eb33ed4e3ecc563bf47581c63633a6ceb8784e94eeb5f98e3ac4dc3c599194d54e53d371b6bba419a9d5c94a5983fc6d4e2c2a2a731934c8da767dbf55e1e2fd07f538f76b8a9b34a9bf55e2a6af35cf1699c47b95e35c80abcf169a653707)
(k 7 12 0x83ac43160e8f0693151ea513274afc1013154a75b5d32bb1165f810aeb69c1c8c8fee910169a65aeb30d759874ac5d62ccd741c5da7a808eb8691b6ba642e51d35e364754175ba4fe41c81ba6321f643d332829acfd5175ba48daed1aa718a669395c88ea025db35660c59ccec63a44629f653ae48cb360e314f71f65d8fb6991d2ed8ac752827eafce51d394fe23ae946a9dd6a3))
(k 0 0 0x0))))))))
(br 139
(br 120
(br 142
(k 8 13 0xa54345fc043ad3ed122a4054a7583fcc519232f716629cef75c3672a317e81849a157211f0f68823d4611e915fc545a8669723ea4d0ab30ef518a33dd3229d0aa58088524410acd28d4eeb86c6c378d3499663bdd6069a7e1aeba294308b46cd35195946d7f018a880a8c9cc4c80bdd4aad1667589fae4b309f8ab5f53bae6a1fc8cc3c9f14e55bdd4ae90da20643636519ee85598b3236bf8a84890b155c8688835ca8d1311e89859c6d4649dd30112f536022add2f752853a2674c35d6b7)
(br 138
(k 7 12 0x11e51aacc723628e5ebf05f23d2f46e02b707d8098a3bc9f56880c6d1118b074a862aecad2629f2370151835ab4bb43c3e95a9d91b93c065ea517e43e2229c9f8389f1595363629a42d3da701518ab121a091a22e5ea708b43b1c88afc4593f549de9f56834d568d8499d48d29a8535c056eb910e4354621a7f21aef43d4e28a5cc440f27127695acc34549314bddf074f85db14ad15a4fc356eeb)
(br 134
(k 8 11 0x5bc8c2dea625562b30c7087a2c44b791c4c28e5e27c74a22a7918bb839351d21fe23532c42728da55de3a43fa566a9f59b342441e50ead599764c5352a72d16339519314e49ca548390f74946b520e88d1443e36519d335539310d169ce4519d2b50a369a0e1643cab4519c6234511a23739779a64e41e5df4588a544a8b30e2a706f59932958d81c4d39ca3695518b30699fa36a70f29574cd53e0fe77a1c911a45d9312274556a3474a7d6eeb)
(k 8 13 0xa30b32fc8f27e33111165394624566235195d8359762467d45c653f070ab172b7919662724fa8cb72b54a069a94eb4f89547c6c2963213ea562c445c8d3758c534d4aad166758c73ad8ae97d828ec5438deeb0eb77accbb14a4e5461728b5693949b1c3ad5a2ecb90978de9151bad8a2e4c52b4569772f52adc458a34a98a2559a2369da8cbb0ad3cb1d4a14a4abbc56addd69f83cb45984facd4620d012fc7d8a980b1c3c845bed019fa7dd228c59a5451ae427d66d11569c87baae560b998967034fba59a202a310153ba48091e4e4bb40546202a774d044390f405265dcbc2228dbec9cc054640cf774a7d4a10f8da224e5d2a717225efb688254d133a7efb74a7dd735))))
(br 125
(br 79
(br 117
(k 7 10 0xbb4542144a9e41cd0ab58dc348da7ea88e590ba45190651c98a1b450be95176553cc444fe6a7293141e2a28d5141e1a05f42977450799ec54868e94be620f2ad344aa5ccd6228d055ba64a41d1b8a90716b1b8690728cab28a4f62a0e6ad3a4b99aa3622a9024e7f1b8681e55a4a99c4aa8d1b8a85150ad128a8a9c44ed468305fd0b45338a2d1d4610b530be1f442ab4e76b97c9622d3)
(k 8 12 0xa912f8892f5683ec5546d318e15a51c45a73b1598198e4548aa348a91546b1c485061cc9fa2d7ea9568f7207351532d4048394ae50889455223692d051162c554618b2d103629314fca554c949fa362cca54fe073574ae4909078a901444acc553526a54a2a2d4a9234da738d91120e88a0c50e4a2b5ca50e2a732422b47123e4a2b315406364860e1e450e4a1e67a854d6228b81892c0c47a0e106a91ce232d0d71b11a4391b26aaca228f5fc54a1a228d87983c858e2b496a4214e2b114bc8ac6da6d7))
(br 107
(k 7 14 0x121334668839830d58a3c47afc23d5a52aec4bd193991b24f2f5da9c4be361cc8b878399170f5f8992b43691211aa98aa3c8d91ea5638264ada18a58dc3c4692d4d5128f222224a58d9353ac34e6a892961f2f5da1c3064e15aa90f28891a58a148cb043c9cc42a2e1e54c33cfc2c4b639a3e062226775869ac436a0649ce6459a6ad5fa4c1c5165d822e8715568a08a7c5489469630f3ae22ab)
(br 95
(k 7 11 0x24c4390d45526991260da59c6d0ead112598de55a3c8aa8c8a93551489456220ae89045cfe6b010dae50ae46c555a2a4399264fd1735116e574947404e50de49c5546b911b888f731e56147151ef11488369ccab10a29f119aa4e1e11b1124ae912549d662a48d8aa3c8aa8e02cd)
(k 8 13 0x1d615aeb33946ab0ad10a66c3cca1465f1d666c3cf24bda6b302a68325559192ad4a4bcb149c7bc64bb14180a224d4a574aad9a8f0e9878bb3a50115a1cd8211e7374d0426b0139cbe4e43d2721ee914719126a915a51841cfdd335056c3e4251c542c52f5690322e0e4c4a9127277483ca7e5f51b957249cf70e24be1a88aec4be628a921262a0c95d223c93176871267388c3c52a7e4fd4616b2f2350a214872ac6922a8d479410a392c648d37c059a2570d0b12b437aee1a24e3a51b2172cfc468a91268d8dc3dd6a70b147860c554641cad12ae90e6a720e5062aa35c88b404f713ba0a8d4a21a80c6d07202e966858a3ca315a3351e6d08d47a242b48f276a3a0a950ec7))))
(br 128
(br 85
(k 8 15 0x74a8677b950d1a6a1c543352750cfe77c94668699bca528d34749825191f351ee51c643a54398832b946b99ab59e90f86891ade2a1ae77b4c669ae35d1f0f9287bae4d710f92b34272e545572668d36b9444959b19a686b982528cd8ac3c43e4a72c662353119518e928ca94659a34dae9f05f74a1a1d221e2331535ca16e6b99b4d1ae22cd35c99b118a8d71d2b99aa34338ef1fe8633435ccea90cd339fdd20f792a445d8e9494e50d31554b5c245ee458f75491324af73a4fea522a1fca992b351e3943bd7266c542a527479dea55189fae45db5c7b90311f3349e7aa527e2e5ee4fd318193d3de4f2503fa1ca3172bf2183f9a65da1c48afca337c556f4107ba945f947155b8b733477a8e8623c3bd4aa311ecd2fc2328f6688f2dd7f030672dd664651e5c81a4e3196688195b58e328f52bde4a16f333ddd31d)
(br 105
(k 7 9 0x3942ce83250a3166bf18259bde4b1d0bb28d0e5bc4c5f966236935691d4ec8ec6d461ad411671d282e508d54947155bae441cc14e8b34c8bf2ccbb439261fc3fa1c264fe43c6c1ca7f4caeca68999288ea74998dafd6e4ec45c445fadc5f92a144b559c6d3ed7)
(br 95
(k 8 12 0x9796e4785b91f413f84796f411d25b91e731522a519478d71231d5b96e0623c39c8dee282e527e72c544659ab351cec998b7938569d2b93361e19a8f046a7d9ae924659addef2b0c71bd9a146b916a4fb5e6a16a9f5490343c9acfd1526a8ac4491a7ee94686b9038ec9489c46328b22a35cb54f8e51af15468b324e6bb945c99a2cdaf250cd598896b8d7152cd47c56821fc73166ef2dc7796e35d6a24e8f0deb78ad063b1b)
(k 8 16 0xe9172c735c26ac143aec5b9765193e939358991318283a7e7793ea38e84fa2c439522dd4abb6bc64182d79a8d772839c6c45a9c6b86b9ae2ab714e3956e3793ebb9188d916a70956b99abb87a3443483c754e1771d5b8539fc97bbcb727c7491e23cef2ec74a9c2a51e9f13ea32067ba4eb7928b71de5ba8e2b41053a4e5e28ce94fcd412f8d976b7358b32ddee177250b740c648dcdd471d52843d1e176506368f77acc4750a3a5072a29fa8c7791b1b14147aecdea726e59a7d9a21e49e36b311e46d2f4caec748e647447c6cd648c5394a4cd0576b70e91526b1594766e919ce362642e9d27145a7daeb5))))
(br 123
(k 8 13 0x3ac5f956b910f928b75c98b1d14e5f891559465b847aad831924a5f8529d666c9462c755607f75aae5a1412c64aab918cd14e5b82054a6f0e54754a8f55c4e3222cab23255b34295571d18a8e862aae4aeb87ba413e24c42a7d673d7583956e3ad3f231d70f4684fa44b90733353f2319ab35f9130a5519254993f3b22627cb913ead9e8b70b7b1cbc10a793e9669f92bada61ca89304598c189a4427e462c49f59ae4a0a942fc9f8c91947892c3c9f74b343bc74c3c3b96674a7e7a13574a7e4a48d418fbad57110b7236b35f9a623d562dc5b956c10b38d88f55c3c5b983198e8ab34cc1898bf068a7d6a27d7e444e955acd9a15a27e72ab15a4cca8962495a20bf4588ab53e1de58ce51d1694b6729f5192b2b51d1391cce288a7d6ed308726a8da7d66237352d474a354e3a494a72c155c3dd70d)
(br 129
(k 8 13 0x15a9f115a0adc5bad424b414c55a0aba9d6297cd4a99ae1e53f3d1ae4fc96230f14e929565f85fadd72265071315f972b76989895675c941d67153b061e3ac5bae43156f371d63048f55c3c2e56e2dc8da7daed30ad15a47d6eb9a089aab45ca8cb4a82acc6c2e682b798afe2a4dc6b9d655c3c27daed305495a4fb5e62bf8891d146295315ba0e29c21d4ed760cf45381828d43aecab47c4c4c56e55c47a2622bf8cb943acce494e53353e494e55b9251d6e519a495d69f172529d63adcab7a084fb5c72854d04cd3ad3e294eb5b8a0acc2a6829f2ddaf255a92524acd262e511b9a9ca1b4b392b5d7e35ceb0b93355675cf45c9ae18a548fe33ae4cd55893952a727dd725878cd24a27e9f9ab5c418d71ae52a0d1e394b519a6b9bc9a9ca3953552a0d3e26a72b5d7f3b072add4a11f0f1669f66aae32e9)
(k 8 12 0x49c6c46d7e69acca32ec2c51e51aac2ed1b879a71d1465d8c169c4c1670f11d98afe360b38dc3d76cd021c77a993ea32dd562ac5693eb7918ad126589671b17655b061e21cab2220f359444b156a7cab8ad4743b8c543ce6a6a369bac19ab58d8a323a9321da614b4111341c64d35d88b12d39676394d73358e33427d06d745c6427d9a22daeb57489f1d2a72a429e2a86bbc2262a869d2b711528ea9a82c54350e21a8aa1d664450d02b48f2fb18ad1f46ba9c55261470d10d2e5466f22a4850d9f9454844f5cb3915b15a99fc5184f1159897d272f5bb4dd707))))))
(br 85
(br 125
(k 7 12 0x11548ceb22b3757c7c45859cd515339155f95e1764d6074798858cf24ea9c52abd9a1354954f4309b92925113355f8b91772d1364f66b254fd1dd70f08accd375792d11f4f5d8bf4b5d63342bc8b478f7411d6b11354484295c7b5292d75d4e1ed709f405455794d294b30cf235c91f2952326691a1e7b6692d4d47b2943dc8dae2fc9f17f4757c92c8c92c3c12b5f9ac7dd6f7)
(br 104
(k 7 10 0xd749d4aac88f35d2a07f52a2a8f66c3c2c55e6b91328cd71828a8b11594aa7e46af8f86ba545987598ac448d2acd87bf42949ea4aeb4548ed1e1f031238a8eb8788f11a8ea8e4e34c44da69b1a651ae4225822de4649d1d8aabdfa23c3d9365c94aa70f2b72625550143e4a8aa1e06ef)
(br 83
(k 8 16 0x66c0c75b5c4057604e90b555fc05d61d6bf81c9c439763049da6c98a2ab923a7883daec439fe82a5818a09e3130c1a09e32721b2375bbc4653d474e9529726689ea620f29f92838c95d343758b9394cd17266c7450e7a215351d2e598bae8e3a42168e93a4613a4291b471774398bac2ec85a9b5c4d8fe4a9d2a517e7493545516233532350ab913acd80923246eb1434f62aad0798a94a1648a9674f48d0ab923b190a58eba5e20855cac43cb345ca02938cd4785cafc21572b1336634720229663237ec3c4dc3dc9c3d9d610ae5749ae3ac9f86ccebe3c4529d66ba02868d78cccc80a1a514e58cc9c728d7294cd9acdea627c809d23be4b419d8338f73d3f4428779ed4b1d49646f7)
(br 69
(k 7 11 0x51de20fd40d7eb9206879885797efd3c63a2af431e22fe034775c3c999fa233532820953a69a7595ea70187b5c8e9d654d039b810a9f475ae8915e4051ea51d286bae661354b63aa0a2496a82eb8988992575ba489b1646f7)
(k 8 13 0x1d6579ae3353f0f15e8a9232471f7588787bbc1d7331d6a0c4e8e4b5411414b51e633bc44a7e760d74299a9f2baef91bdc7889b8095e47d6e10172a4451b34af048b96028fbad7e43c5f95e23433d4e1e4fc05ae0c5a9a068712a7709b5b84f43889254ef1f1124a8d64d8eeaf19a758869ed22bf13762935314959e8eb868cd3ad1d80a7dee48d2d25b27115778bf3be4e35d41091a6dae7b19a9f87c044dd275f92724e87778a0a6eef5bc0c87947968892469b2769a89d9ecb74dda4449e63a3044d922b35889b4d4599d72108926c913d9465bbbc0f69b3f97f03a0844ccd471133b276eb18a3addf234fbde4a61)))))
(br 91
(br 95
(k 8 12 0x999729384890a7d89bdc0a69ed225ca24244f7237b95724a892aa9bc54488fa4cace073b04cbf5a60ce399a6891726bc545064e6bace072b1ae23a72bdc2169eef3e859a4459b5d320fdaa903a292b8aae54f1b1334f9252153221a475419287372c0c9995553847677555053301938991324f9461f4e703979152367292b48e2aa2a9c0fae581d0424679a2a5a0853ed5607257793321b4513374a02e523a3bce5a09234fc95eeeb)
(k 8 14 0x40cef01e676ef81cf43f55e40ddf1324e3455e1f4e52949f81ba43de8a628e93ddca314749eee59988511d7bd147bb954e27ca33dc89903779ef451eec56884763675bbc74843bbe363465a15e979de873a5ca17275bbc4c9372f2a60faeb77a1e2b011de8f8af1a2b917635a6e5e31c3450ebb89bf414f193468a3458a314aea6dcaf791a342073d9793e8f9d22958a3ac65099c35072cceba294a21c2ee3e779d6b09e62aad057994eba294ae94c8f72062471d7ba6c454a5568ef5ca1b1b22a52aec46d2377bad4ef120639602295ee8f889122418a53acd74fab418d5e44caf28c9f8090d47c52a3c75a7dee7d9981af137ecc440ceb3ca267bab4aa9278a9cb014c9532a72f10e51c049da5f0308ec3481a3d1f9d9d6f79288728d1304fb5c8aabcb997bf45c93b52bdda2d3))
(br 79
(br 95
(br 117
(k 8 12 0x72c6c435358dbec1354ad9ca2d1df71f1529a8aacd44944d60292a66aa87818548d769c94aa945154b9b3892973333c68f357dcbc3d8fba1a4639492aa4d350c59df613138a1d16494a8aab014ccd65e24a854d4155312e66afb0b99abc68f0f12a1a646cf50da28e925b0172891aa49db4e4a2033326692945155f74725a7dcee6af714620c7b90f3dd0a7d9290d2373506781c9448c506af2f33c5532145428f2339ec429233c9cd4eef)
(k 8 13 0x3c487a36ef40c3d8314e67bada361a6629ee76f71ee2a499a367e9de26af11cca9879ee9a26b0f46c45bf48793346d0f63bec3ec8ea2e5f0398863becf73bc4abf4a28f792aa646237011468dbbc43d16fd21efb8aae45990d0753da330f80895c3c456025c87b2cd2b1b7e845c54b38193b24b232cdeecd11622dca34c3d8a0a9f314565f1b7e95325e4bd4739c6c91a2a12339ccd1ba3b1c8da5ed37d84183893cd659cec394d31e6768dcde061f71b4ec7d9354cd374586b1ee76892cc6287d72a4a214737dc8deed7))
(br 105
(k 8 12 0xfd3bcfb1153c468bf63e46dde1f6c70d143bbc3ed5a1f4fb6292d688ef23c79103b4d8e4af752cec4be067d8fd09aa1e5efb28e28efb9790358a6e1e1f4d121e91a3619e5e1ec9919d629b77cc4345fa12f9bbf61e4bca31361f4d1a3ac5de3f456bc50163892acc3bc81c948cd6cf6c518a214a31e4faa52669d9034bd6652901314aec96469b7bc7424b4724b2f0473ee8f0187901494990fa51b45de13b77b44468f205f97a15a33d404216670d0778791f9d87d91826d5afb1f4576b6b397c95eeeb0d146e5e46e024ed1b203478185346c92a7a3ad634703cccc9ac6d4a4d6624d44855a484fb2575cbdf60eb2a90d465018ecd49ea324dd2d68a941ee7625f0dad8fb388a9214428e6fb26c8b9bb14998528f75b0ad9a87d90bae5e16981abaa50faeb9d87991c95eed7)
(br 70
(k 8 12 0x3dc4dcef81cc47ba664ce070704554545ae4464b9a2b3499cee0e3bc97a670775bc48383ca2e2a176793dc83ba63a254bb4559a33443a2cbb116202875d88dbf5012bb034dcbe620f2ad1d28b20274976993449aa564c40cf3d4c6064acd68ea775c3c4592f5d896ba58e4d5150e998a0e116872562ac75c87eae4979ef450f12ee8b070e233a8a1471f41e77155788da5e8b25e8d91541e064f22aaf2b2c73ddae35cbb121838a2a15ef0d15383c544be1e6b868955ef3575bec22ab90857bb351646cf721e515ee8b4d82167af73bdd61fa710fb338eb43a0e7bab43c9ee448cd4d866a6d2a995787dc6c39532429f6eb18a2ba9b72bddae41c7ecad1b1ee3dc86bf53246d4e9b0cd7e9d2315ee8b095578fd455723ddaefb6389531c254cd80c3c72c1d7723)
(br 65
(k 7 13 0x18e99c1c0799dcddae29c8b83c0c22ac73ae3e3adde40c66b1c45abceb83bc451826c9f0326690bac29552af83848e8a83abc8a9155193148d158f91583ae58e04f3c9170320eeb24640d2da3a6e4552d83b1caf6bbec7e8e91e4b91ca9b9888b26e3a4ac9b668a3ba51d0a91317d9fa9d1e4f683ae42a4fd958994db358e23a7dab4e91167dc1d5e24a263039a90757d1dd70f)
(k 8 16 0x1d653bbcf741c838a77791c3dd1b53a2a839073dd032771b59cdc5c9d286853d16327e91b3addf231357891b1edde2cdfa26a4d68f030f65dbbc2c639a0645a568dcbd4e4ad1b3448aa2d72fd9881cd031fd4aa72bc788732bddf5b0fe8c9fa38a2c7e9de78c6c77aee3a13d52a4b191667bcd42627b2cda2fd66883c944c9a2929154954e454e5494e3431473de4a6894753cd429eaa989a228ef79284a95359c944968e918591c4f6a73467aef75c3c4557222b3b23e63d155e22b0721a92bddd618e7b9d681c95156b859d15311ee3d9464a92f3dd5a74a948798eb912f12a5cd9c154e34729e1e214a5155eeeb9a91f15f0715e1e30763a073b14e5ccc440e4a4950ad78c898b1c528358e7234a8d18aabc638f75995551646206c798a2ab92628ab5dfafb)))))
(br 73
(br 151
(k 8 14 0xaf29c4ad4f031531732b6b8adc6445ab68dcc4988856bcad4efd1168dbdceb053b1dfa77886c9e0e7b83dd16af172c715e7ba9e1e8d21e31495ab54a838e941dd61075ca2d8e19c52a2aad53bc43343cbadee3dc4ac45d74b4abb3598c3d4e0652368a80bdc5293d4d5d70f578850c12be565b135989cc2bd16f70779aaa64d438aa55eeb6bbec4d8eb1fc8e8e292a3dee6b868bf41454564b5375c1c83896a94eb6bbed5e1c4b91ef2563895a94eb2b475a6c75936478e5439f44498a56a648d8ad758f74db45ded305b878738d9a635d16116fd3ed5e24f011a68d8e546d4e0e6aec3d16fd21efb0a74593a1a645ab513039887dc3c66c6c8d9fa7dabc43c0d66236fd23701236ef18e438e522ca7aab1b53c0e2abf)
(br 163
(k 8 15 0x11b40d0753881b1d0614ac729de241cf769866bdc81b5df68f1fa839ee3dc465eea53ad07788eb41da6af103538c72bd0621a99256435d6a778851a4a7d24e3149b81a64958f64d90775b45a6ef11e4c50e23af11d63351e779e5660b14dcc49a9163c95b3ed1b42ae422cc1589d211b5991285294529ccf31d081cc55b338f27da36cd26a0ce8520692a6ac14189acf5e24687dcd49ea4a17bbcf2eb538cd0792c63a8b26b1b2022b477a94954d67a2a64aeb57898a648b0e966925314e98e853c0e636b1fa80c6d8f0f21e4b477c9c3beb67dc3c8d8a7a14cd24458919539ce1e2b4b17bd34f646c7db4cf71f6851ee8b0fb878fd8da9c29c8b7e9ee50636af448938fb46d9a6bbdc7b9418dabd66bf)
(k 6 12 0x81c1c939fa83abc3455e63881a0d4eef1de578c707ba4f1d7492a56abd32f12066b8a9abdeefb18e6b9ee09923e82870f675ac4f777b4c14e894549b9aeb3819f649c3d9671b0ad4496703779eebf)))
(br 67
(br 151
(br 95
(k 7 12 0xfb1161328b81cc515081c6cb61331b358d321e7340df6891e215a54a2c2ab13569ae991caa77e91b21e6390f45d4e0246cd32630f7d9ec46c8b7e8af2651b22e0222e067dacc49422c9956d5492b96065549515e698af54c94569252561e2a5af357d8e514192842d9e7a266ab03125569255493353098d0555548894ccd602eb)
(k 8 14 0x50dfa7ba06a71fb1b1fa8198e14af722afd6ba2cbb09aa9438a656657bac3ac42ab50f7b866c042748540d5d98c3d4e1ee75d74cd4050f5788b116a76b843dd6f721ea707356a1eaf0cd5395ebb153879ee5db5cf2fb0953147dab54a26a95758ad21ec548d156388394a46e2aad538c729c539e576f115f395fa778c17b92d3960e2ec2bd5a5dc54eb788eb116c72367ba026ba9c2b5013951675abc31c57c35fa54e02bb91845b1c75abc335313f916262fd4d445c5536a71e2759534d602bb8787ba1ea708b53935314893ad76d70bb4493575abdf68d031532c70c52e54ad77e9077890756d3b0928a545d6d660d1adcd50d04fada77254db5dee26299236a32763e8e519d32b30d19ca6dde21ef72bc225525293129536d77d9310ef2a6d74d835d32f7127a9c1d67250b32bcea24ab32be1e20eb36bb45d6d3))
(br 145
(br 88
(k 6 8 0x1665d8fb63c7c495ee789fb0f0e21a6d11d6954c87ea5582af10d8d9f6bf0d6639ee26e1e1ec9ca1e72a6da68d9d6ef)
(br 70
(k 7 9 0x35c3dd0f459f6c708b22a998088da648b7e86bb1df6bf1f63f4fb63aec19a8b20e87aed2a49c87bf6aa1ee77ab4bba2875a030f23675bbe2aa7202728a0bbc99c36363dc66a8b0745886bf50141d7611577c050d7589997675c7cf741df6af)
(k 8 13 0xbb2cca71314961ec707934d663ad4eef20234dde7d8ef29c72aaaa975afc43cbf4586bc3c4c5ded34d90f3f487bc5761def134c4ca6677afdd61ee83abcbf7d8f734c5dc7c1e59a27a92b4dae938494f2a775c3c3c5d624a68a6da6ef1fa2a2a72a453932ef759f6bf3dd4c5f8af2a49d3388321e77b4d8247d0713675c3c3eceb54afc8d9d6ef5694f47c7890769abc699768d92575c3c46dfabf15e2d936699d634cbf8dbbd323f449e1e7e9de83a0c8f8c53f55efb1614f55a43dd2f10bb31c75a629b878405a29957863a64609329b77b4c2a55a4c9f646cfb7eafc8a1fc395ef1f0f73c9e27e852accc71d698a6da70f079598831e54e2649b69bbc49cef5694e54875c55327d8cd7eafcf741)))
(k 8 11 0x1031035d95f0715e63bbc579de6890341cef53a34434c563841c0cf70f2ef20e0ef41c1e82af3e85dba431cafa294a8aab532f1103839ae7b93340c455471f23e295ee8f63859a2a75c7cf72a65890d46c1d5efb1ae24a8f7b89b20693c948098a40e4a991034db45ded31f67788ad0606237010c7479a6fb101456821af153951b03448fb24eef3d91b3ec569321a6d758c0d6624a8687b099aad0603271f71f10d93bbdd6bf)))
(br 151
(k 8 16 0x1ee3f5aeb307147b1c819ee1cdfa1fa7ba065f1fa738e9033f64e14798bf5723dd9a0e343256a19a2fd6ba9c6b98e3bd071aef7538f72ec4db1c809de7ba9e46404f72ec4a972c713619a4dbf64635deea787a3477852a54ef2e58e21aa2c8c1e5731512b2d8f21e576a553bc4202f70a54d4e64d8989cd9b0f538670e70f2a645bdc92a6aeb116338738787354c8b7ba9daefb16641d362944963a9b3adee49c2cd22529370715b5284cc7536f74784949e9b1322f868a1a26c911a29992d6deeb36b892a3c6295a92a94d72e422aef9287bc95329b63b4c23687d1d5731c8d9a6abc4c599e254e0277c9d2218e93ab439a9e89aa47da8c7e89ac3d2746e621cd1b1fa8b918fd237018aa9d7217286bf40e7478da1efb236939166395254d462349553c059a282a7a1aad2644cc04fb6b8789aead202a928dd6bf)
(k 8 11 0x789a6b30a92647bc94d13b966ef07f528d3598d31ee80c3c7f4db5c19a5f3bc7f4c8cd2e45c99a7b9fc25478ba5730f4592524a4a8f17499a9923efb4db1c2ee0e7b88db5d0719af71eef13f846c044963af715f3ad2a74bc495bf61e0e7271620e679529370f12a58c6c1e54af7085255454551a435e2eb77a9c3de4a3e9167d8335ee8b0f745ac4669aeb34a8c73ac24aeb18b137ba2d522a47b99a75a2c7ba4e6bacd321fa46ddeb921e405537bb349393d495ee46cf777bad4ebf))))))))))
(br 91
(br 130
(br 139
(br 117
(br 79
(k 8 12 0x1194f457cde51a94399e22427337a74358e68d24a7a87aa951243519035d8c214359fc9b4d52d254227a8c9eb5f21a434a139c8d4ebb15248ce519d0a0fa81a74f219c48cd6bb468b12baa10fa1f56208550d34f552aecde12d4f6be515199d8a5999ad2ecb06ba745153a8902d6729fb5ce229b3b4cd574fd4e7d8c899144b5222a510a7894ab30e65a84cd855d58cfad79294932c9d91d1f67229e7f19196538a559cf4475637896a52c95d22c4919459581e4e6a7224a89f676998a91aef19fa749f87353ad61ad3)
(br 151
(k 7 14 0xa132ca496618c958c58e9226ba4c3f8cc6596d022372b2ed5228423d4223dd2cb2e5cb5f146274598b2a362849946812a4e5278a0aa2894e4ff3718a284c55d8132a39cb15661d44e922c535c44865cf5422658abb40865a84e92e5ca6f0e513a74a7a72b5cfa1aea525648aa51229495922a92568c89124c39a767ae55c87f0733fa7566d3)
(br 159
(k 7 11 0x1f4b52744886b9227740b145a89326491629091426f3e89139478b5d3a45048e1aa75d9ae7296144d191af37a0a34448fa35d4a5249ece507508869d2a70f127a7f52acda618c9324a74a42ab10338922b30fe479562ac931fcb21fc9d244a6a4abb37a058b1d0b32063a26ea39c851927371bd222cc72ae5a70b08d358be2ccde122729bd4e21a6b972d34991eb1)
(k 8 12 0x5392250b94b3196628732ed4e518c52ccc68108927462a5d6607b2d4ac284c517cb34b98d023a41e596a1122b972d0432cbb35d023a4a12e5ca4ad3959ac418b2542c8d040c954a4e5422444953937a058b1d9d86ba724689ca063ac59b8e5111a6cac2e4892850946d3995d04244a6a364551b9ba728162c76be7f0e54b933122b309737a058a18a814cede46c74ccc9ece6be0da40ced398588ecec409450df197290d46577330de4ed2e1d224d0254d06bf2b4685b214a915272aed628f))))
(br 122
(br 93
(k 7 12 0x1425a9327d224509326d29425b4d0852e92e504db3f5093215f37c6c638a136cfd4b1d1125293f29a5067f0336865942a563832e5b4d23f234fd528d12e47d3f52ac41134996a4a20248a24a6a4aa5142448fa1f4d72311280996979d850c8ce69f)
(k 8 14 0x9714d96a9416e764752d858ae92e4096654cec4f8610b32fa5ca996c2d473f0c53f94616227b814fc8cb3294e60b19194a811969f0b12457eb342848acc4887f4fb14408a34f966d7788a510159afd531b04051da6ced2e2c49f91858c6d665052f0ab20d4a172ab4bc742463a78acc95a3628cf125e769f6289d12f4750aa514da093b8ea5c47a5e58aa596f7055c952f1ae505698eced66216971ae47676c50a8cbe3acba692529292c746bc6cb1a3b0b9fc0c4693a42d5250884cac9fa121f45c922c596d345493acb4b8a1085508854e9bc1425cc74919da5674a5d6627c8f08d629433725619692a3e3a8096c84848c2d2b1f65a1032d65a5c2c72d4fe5e40d0919658e172f1033de3b3b0a19b91d58e82285232d4ae9a1f496a069fa3c81ace4a47459d25038d9bd4ac7))
(br 107
(k 8 14 0x41874c557e3a4b73b13a224a58e91aab09d11aa523a4eaccfe10b1d4bc8d22a9f22abf5184fcdc1bdca4f8991154fad48d68d3d2f16a4eafce613a5293f53d3746862cdd3e7f0b94eacc3451a13eb94e9cc11ad13f852b465e1a3374f848acd7ea378c6c0b32de9f42cec42d3e3614f4ec2c5aa7e7211a4fad62a2369d10b1d23418e369f9f8235625a8b14ecb491c245a907224b34e83fa054b3916a27695a1681292d152c55d2344b903face7609fa7c049da7e24559a493f53c344fc96369d05993f3b7489f4748da35a2a578b4c46a4a11d44ad61a4bc4894a8d628910898ead45367e5365a8d6883ea844fe3a97ad423e7e8d11a4fe3a72a9602bb13a2849d294998e91a5fd3f1a76f4f88f2fd3f2d8b9494225154697e4553f3726e92cfe361431074d8ea4b3f5d93b50c52c94529668acde1703)
(br 92
(br 70
(k 7 11 0x7f245a632c9faad2e0a5a6cac2969b1d7b852a1469c549fa5e028113f47c96a7ee9a393314af79593d514a544d3f80aa4498f71119da5cd63989765a7c1ad4a42c6b106359bde210934e2b2b22a6b22acb74b1c2a42a4fe5153e738d85494a4b23e5292ecb1524044ee9a9f4b9adee2c32d4743593f27e7fa1d35e2d1)
(br 78
(k 7 13 0xa7acc53d665d0738d996449014ace54b93b4ac37c6d66450a94492b4054a2374f4ed66295cb2f18e448e54b89fa0669cec7bcac2147f698f137c6c3793b699d56652c7424c976391b5991b1adcab10976383987f9da9ed3598f112e2fda70154874c74639a674c1dcb0b0316775d3c47337881946895f8c51f47ba672b126358e70b035944fa3cb2d2e9f)
(k 8 12 0x27c2c5d32d1d283c749e82853d9ca5e3a851d21cca229ca30c740a7c42d462728357d3e518a87f28c4fb1c658a7a8e16d3838cb1969f0d165c7496a3b0b4b9f41f448acd462cc7ba052e272a397848a8c97858a30e940a5e3a53c419433b24422506a3102204ba4fcfa974fb14809ca3965a0fa8310a96b9562344e50a9205a64e5e205937c6e0272d352d85846d2b25692cedef2d0d12a5125d09da8cde28d061accb0d73b21272a5b0b4b9f53e1e43987f1d2a39d9bc3f946831a251a24394d13e87bce49590b9f8cb99ba502970b240502284b172a163aa5)))
(br 82
(br 142
(k 7 11 0x11929a8ca3ed1020ccb9ea058a4ac9caaccb8c836a444188365ac420d9662a064af710231c4f8fe51c6d1347c3586f8d84b28ea32568bc47b84291b4fcde815d8972cc1cd3e3fa8425c5b40873214972ca3d8e45463ccc0df155198e4bcfc2ccfe1226f39839cdc5b1bd471b68c04525a23452e34468a5e662042c6764f666a713e488913facca4846bc67e999498ab45a6e9)
(k 8 15 0x6b18e731a25b18f371d244966d32729597613a813460213d69ba4428daa1729bc7b8c507f20ec6d148a565d8bb196a92669f87f8d8a290b4d7bb4602085b68a1a6c044be2296883a6b44455a681ba5ca8d08f1be0618a5352d68a4468a0de21a31b8089cba4266da9692d41b448198ea172c2c2c9068c8e5508e56885994e41b4dd2b1017ca720e7ad1106c51a66898b257b89b8b392b444466e92b15e24fd331463fc6c20e9af70d6cb0892847da6aee0240c78a06135251f6725253d8ab4dd29f23227ab1235a2256a732dee2452b394698d395996b126e95c2c819a64de16959969f74c243594669869a1d7620c69cacbb0972ee6701468cb2ed6228c80b1c74b4e1713))
(k 8 13 0xf734c20602bb1154fdd2c71d2b122a789d2d123247da22666992e63d65d2e50e969886bc492c0c735fa0e4484052578c6c39bdd0331c58cee2073d3f92b2d33b39b4d669d266638b37bb1499a0634c63b167218e2accb4ba5e46cce0240497a5ad13157634d1d18e5491d4bccc6389d69ce42360e4bc05033e89748d0723a99a064ae5ae9044b4e7278a069d25618ea385976c548c4c1b51d27e2a25e3206da6c548ea5da2344c512262aac344fa344e72b32dee31d2314669a2444c0c72a16344a18e8a358c69a073b4fc54506c6858d36588d42e269708d55a162469772a1c69aba8a88d8186291a979595640c9745616910b35891a4fa3a455ca3444551ac716ad395895b4e1647442d2ee5659cdd309))))))
(br 151
(br 104
(br 82
(k 7 12 0x8aabcc74cc5798e518b73f11a0fe214df4d2cc5b9f8599fcaf23a5b95c6c4cc27d971557832d1399aa4409122bc7f3e9531569ba434d0b46e9a44c69a270bae81dec36311f4dec692a7cb3c0457946d7969674fe3af113e4edca4ee7e10142d1656f70175a73b44e561ee5b24a9eb4c6f44d224edca16c7d08f96e87495463b03)
(k 8 17 0x72b4e173f0fa5089f2458a27d015ac549fa6e2449fc54df070bb8387520e8a9f4895ad14699034d95e2a5033e93346d0334d2226c48850545545fb6740d3f3e914628fd46a06875d84fd323d9267d1151ee065d9a6919581773f86a6c519f48d97626c7d9fa36031313f51881d453246ca894d2ce9303078c6d033d889a847729d768d18e51a368187ea2a969bd76c5488a3246c709991aec9fc0c4558e5188948d7681b143c63681ad53641c3786f4491550b1478ad55f1d0a71a6939591d087519261bd3e7d20e1bcd33d9035985f2ce9e85728f71013da0e850c74d87f4fbc4225231fe3648d07639ee69aa50346ae4292855993210ab35393f4d82034942a2a16a46a7de31b5184dc6f8a89178b1422546203154dad55e4fc5b2366f48d7611b59a4a88a644c88ca1572e523617c8f9fa344fad5a6d7))
(br 114
(br 92
(k 7 11 0xb329434e2b614052113e488968ba875287bced0b0e71b3ad3a3ac698de8fdb45b6368fd7caf1d690a7f073ed041ed222453e27c274f631d3f3f28280a42a33e883cec5093e4e94b1b18e31d424fb2c4e93eeb37ccc27aa4c76061ae7b29469ace36a7)
(k 8 12 0xb33a432dd22ee027d1ee2034d16d7663a84859762944cc2c9fa0e8acecbb508a11423ec1c3786f8091550a9483842cfae92854b4565abc4cd22053d2562918695123219703a4a945d996af508a12c5d31d1412d636294282a53e9321f56a53ba5a62943ea64a70de91a8576d709d809d208d244e7374043691a52b2d424f447a949d12b8093a20695b2d426f3e854afc6f09f6597f0107d0fa65a355232d4a4eba44890a234aa242853e880d5465cf4214913693b4937a86660da3ea92cb0716986f65ba422a909bcfa4e8cb46c05322c28111a4751e7117e2951b478fb0123291ba44048ea3d7e24c8d93d8ea3c0da8ecad1e6f65a856aeb))
(br 129
(br 117
(k 7 13 0xa116ae91125ac945a837a944f93d5da36a21424fcf4f21d49f0ff1d4eb2c9ea2a2a2818e8992d66e14af15849119c9d5444e8929b522245518ed2494a72496c21b51d27692496a2812569bc84dec50fa469114eac62d488a429d95895a7b111eb210911f4a318c734ec953e1512053b251ea3c55192859a74c5a4a64a4ad63abf)
(k 8 12 0xa10a769ba4c50b6378889f5a7251333e94e24a7d4fc538fb159dae4b087da08e21231b1272b0fa7b1029b4e85867e69ba62a34c3a8d35d9f44696a23da6a952c4ca890d2cc2354ea12929d06f92932c54883e932a1274b509099cdec54d8b35c850a872918a9e8b10de8192d4492bc54952c742fcd34c8aed25410df519294e11b518c737141544fa6f0fa1f5965b07d9ca92a0b4d4a34c1f469a96365463aa72568ea72b50a91a637a96a3255069a1bc2f936b50b649566bf099494a748951584fa5c8b92fcb32591b14e5ac752b2f92b1527b89b4e7ef5))
(br 134
(k 7 11 0xd34fc37c1c80907224fa2025da353227d6b451a61772d9185797631cd32ed22f113a5ac067f1304e8bb5ac6e021a693162509964e5a67d405ee2645f9a69d15eb578c749f95e4b53f5d9a613aa72d636d72c29ca421e31b196f74c827d7e2345114681122a969c6c4aca969bdd4e34c8d8d312e7f1d1ee3c4bf8d9a69f1a6214b0ce4f18db5d6af5)
(br 99
(k 8 14 0x8aa0ea2a84484a983a74284918aa0ec509597648a8448ba51a2bc9b272914e83aabc4ca6c5d9e291629150db3f1a626e463162b5d3ec4c23dd23e8b13a5011d280a427d4e91340426d1a990b3aea427d508bb2baa4a44a14858b1d0c51529d92850922c50f68d0a290aba9d379154fc46a56a90b37bd7480c84fab92268e9134ac8ca275d0997ea5b495092b26e8fa4a8e92d89d74509133791378d258a152612baa4881969bd72464546bb252329288ec96ba2e4a0c9656f73e9695452344ca92268e9532b12d89a3b4980a948593f8993f2cc1bd49968f79fa964a4e489919495ef5d484898d392cfcfaf5)
(br 89
(k 8 12 0x42c6b8d72e65606f5cb5e9229602028d0abfa48a390a64a77ac6cf718a2c57e2429d378629bcbf928a4a426f12119d3f42afd32eb040a9d7224b49574256f7ae86f29e9290ae4a493f74b5c3e9322a296d2488d752192bad3a14f191d725132204f73e8b9495d654cac4497274837c949975d254a2ba911728105f48aa49c8a50fa75a76832b122274de0b59450a1465ca149d40c6d4e139b0c6d3349040a8cb94ec85ead3)
(k 8 14 0xc51326296b152ec0faa57eb4ca085fb5cb929692476021a7397ac6c3788969bdc5889d464de1d27ad7532294852ee4a0631cd1ed307d9f90a8a94546ce6bf5abac405766284947d65a74b511aa123ac5578af28cd36b86f1129d1ee8d5c817d33552e4214fa9d758d32aa7b9a7230c58dcfc34d32eb7ac84468fa34c4fa35722024fa748097634d3e7d758d348c2fd323ebadea2771b236f50f5405471314628d222473d0fa5ac65254f93d2745a9328d80bac448fa1f57214f551f4e904c9b47d7aa3d22494af236f51254785897d3d494faeb4fb4c57a2644c5b48dd6bb9f963226bb0fd898428e6a75c8b57ac6cf71727484e91a224fb217ab4c6991a589322fd219284f9f4468fb4127b0111e23cfab15abae56a9)))))))
(br 143
(br 114
(br 92
(k 7 11 0x4748e94258a14a0a948ca424b4b345496a945d276826f2424a521a789e9744ba07612668387b42c85a5e7ee9a09f4455d2a684d9467b2cc9fa06974282ecf51d09f2c67afd529332150327e81a5d3a5555d454638a39fa2a7b2cca0a949dac61eeae8193b1ee7e55d3f85a5cfb0910a4d93e2144fbdcde2163da45a653458a147e9f52ed1)
(br 132
(k 8 14 0x52bf47114a8aa9a2cd1b5f91d45410b4ccda4ed047b3990f4d6583d944b1256c711951646bb2564ccf6cb7ea845093625dfa1faa129ab11d8a1236296167d122b32162c5fa9b9b89712eb138840881d34a2a110a4ba9596d12062ecc79d903998399370342d2e2843b4dc4cd3b5da0c6989f5d92b4b81b54240d3606cb52903106bb1225ad0b3e95e4da5e7e1ccaba7e972a232e9a47692bb9181b47d4f853702818e9615251aa10a1a68a1196d19e89f3ea962ae9)
(k 8 12 0xcb52d7c658cb244b168c8c34dd30b0e91d27d658830c28ab1c83a468ab2d42514910cb4fa167d6888ca8420d7634caf65ba43dd96d152cec99aa22d44adfa2960699a4881d461a12399a843f4faa52d6320508ee2a14b5d5ae7e94a6533097136528fabb9f832d76a599d05d226ce911542dd33713f4c93625d15489155284da341da65fa3f44bd0e0749040abd424c89712f0352b2da31d14d509d2081d05d2a5282a13e841a84106bb9fa06e94c93f0a51ed4150d34282bb9f8a0a953f81ba56a4fd031fa468992069fa363a48cd309a8d48826ebe69c0d4b4923681cdda2d7)))
(br 104
(br 82
(k 7 10 0x25d2b0cb17d2f1d15e9994969865c749ea7c8ea7a65cad2f092566b869cec579a73d4f93d32c69947498ec5429a46a16918487f28cd36bc0c489ae35d1a23692a7c1663ba468246d3ed7968b91a65667ee9282a8c963af113b4f94d2e656f7)
(k 8 13 0x2441443b44c95b2cf628c3ea7c9758c2425d2285962b913650a1634d3ed7091858a14f8a3284911230b0bb449421f52e9f8485192f3f40c9f8f6bb898912850b27c5049f48bc5ae4655924b5109b3d93228d224dc5d9bc57aad12184a34bd24578ea137154c844d77594494109a91212999d49fa652ee98eb141f57625c859627d26c4d91525d373ea7e1207d4ba7d5e8e820512a327c1f5d29b6bad425cfda48ab9b891b1d031fa74cfd3626c2467326d2ee913612e731564ba6c91a684bba64749122206891ccab74cde1234c4252d4db1c2ed1d4d84edd27142d233f8987eb4c83c6c19c8995a6f031a691a2628ce29bcfdae2a48913ef70f64f93634c7f55cfc4b53e3c5362ada67bc8c05f4893e7354c1c53cbe17cb23f63a2ac9b4886b246cb4fa5d728d))
(br 129
(k 8 15 0xb51d2a1c2450e3b332a2a4c945c9963d5324764a4ac3baedd34124ab31224d85dc9495d05ea24abb2baa0cadae1231b32c92a66bb84d3499895a7c4f6568d84a83150d73d5628e834deb4d4fd6a3d4aba7ee9a084f91a58d34aea7ea6ba61347028c973ead49ea9aa51229d02ed974d528b94ed04958970c6a51966d74ac4a68638e72b74a36124a492d0d3d1512c67b4d0bf3f25617d77417a89fafc59cac3793f2c44fd4b4141aec2f9413f90651d3d504de7b6b92b4cd431fa92acc3de56196731225f99d35150598dabf25848b14b92f8bf6bcfe3b6b16a1de129287aa65094956635ca094192bd4554a59bc269a2e4a0bd41b4964dc267f0b)
(br 99
(k 8 12 0x284b929a8eb1462a3274a341733f52923274a529c940e65dc8d155091525d722ec8325c91a2a48dfaa11d291a2a8d62822ae53a2446112e3f4c2b904bcadfaa10929b69af552c2423af18684391541e8a8d1498ea95421968d748a0c744f90946895bf5158e9fd8a992764ed239585ca334d4963a1722e6328123255519469094f90985a84425729292b4ee32b17e89713e204978eb148e8a19691d466661ec95a5e12464536664dd239fdc62a8d7481764bc25d292cfc4ad0646e6e92d35ea7d)
(k 8 15 0x3d4d7589338e98c579ae34cf746deb2b16246a262444ba0dea12283a4af72b2f18e85a932f16bcfc5d869a362c576b57a89fad46ba3b254cde27718a88a324cd722e44bcfc27e975cc8e1228258e12b90e618d0b4b95f8aabc5a8c5294cb84aec4e8d75a91509765c254ad37483a67f4146c25d73097a90948dee424d713a46ae4929259dbd6423dc32d3a5a98aaf11b78b5c485324ed1b48c4b8e22fcfd6af586a7c748d33de564ac9f256a513232cfa8d095a16e93ed155e28e42d225dcfe2608d27c90c2c74d067e46511232f70fea293fa0ba6567d5c85dad434e372b4841d2830be9f2262faed6a4a5214c9215464b3f7aaa4849ea1f5095c91d2c4629730b24af5518b909fa4a57093d4525727a89978b5e3627d1d0c51c6125ccadee49509092bc53ad724af503c6773f92a943c53a524a584825e56fd3eae5a6b3)))))
(br 123
(br 145
(k 8 13 0x57c928d1849ea75cfc3d55272afc95899c05ca2764dcfda213684c652b63a34495ea598af2e5096389b6885c9ea5f3acbf2be563acb9345cab127e5f9192d5ca2949914ab913248b14a12bc9b63c7418b2512562a950914e34cc52fbd484850c7da6b4468b154a315eb3b3d949344578bf1a36739cac5c98a2e5a33b3588ca844958e4fe42c51ca8088d1f453cf68a49612d14d8b5284929f450919494fa7308d1f5524e840d25254056a6b13d4650127f253eb4dd69f)
(br 149
(k 8 11 0x34c4babc84afc4894a5c853b4c2ce125cafc96344b30b3528b35cc74434b369bd4bf3f1562e4d32ae9234e7234cab548f543472c742e96246a3ab94bd3c47468c869a2e4eb5f821aeb69a7c8490975afeae18e54bd454a244869ab4a5c8ea969e3143e9725098b21202629fa92c747a9d70d9fcec6988525d7e2cc97629250fd4ba442fd25599ce1212e69a7c23d5259d3c69cfdea2a49f17e2fa9e9713eb35c9091a62fc74479062fcfc699069f0c73963b4f5285748cb94b655906a508d07d2e4a172c759697578c534c3192e18d293989f284a93dafdd747)
(k 8 13 0xc54ea9425e3a9b0a969bac75d0c395a29488693962cfe4a28aa8863a8e730d2925c93986b963b3b0529723ddae3a4241eed71d928a493d0bfb3c369b1d23a5288698b1d9fc967703202928c734486a4a2dab3c360f3b57872c6432d8e689cab12066898e8d09b8c92118b259da7d7214a9f92ed140c2950392a7e1218a911015f86386869a442fcf7019faa410b0d4657ee510d90863446324364a48431c35a69f758a6a32102c592c0c0d33ea964ac72728cb942264a13e63c044096a1ed627da693f394929a69f75c363b3318e206599a36f1674f2d881dbd4713963d3cde20ec71a2b30c7468d148a029c8d14f878ccd398ec34318a1639a218c83b1c3e9429f2cd72e523a4764b03af87aa7d0304a4be997aacc133afc348f4f94759bad7f1b)))
(br 131
(br 159
(br 133
(k 7 11 0x23a90b4c5c94a13ab972901202a12e58e28c89972c73ad8a02cae5ca54b4c6292d80b1cfb411424760231ceb25d8a474e969a644f875aa475b95a6b514a5c8a52e5134dd8e0b944d06a95188a9e254a0d5e44c8ac75a6d1)
(k 8 12 0xa925c345aed326c3455e0f6d16bc6c106d16ba268eaec3786f9286f494e52a5a6eb1a234d1b2ec46d25638e55da6e3a2ec25e3a5db462634417da2d3058cb51d68aedae4748ca3623256dd31d729534175d7c728bb2c5a207f3dd8c34cf63451b010f6e55c81668246962d36b878acce52a4bb0b1599ca504b154b4dd635caf101428579bc838ab1c4050ad3136971ca90aec42976eb8edac688d66385caa5462d5257586b044aa56a245a27b0d62447d3d91576474475ca7d0e55dad478c944554635d76d1af89f0e58a891294b99c9e2c70c72bca38a8a52e4af78b44de0a9518f14549f474b157b443c51a455cac718e29552235a2404d14651d72aed064043462686cb5292031918a6884694ad180c752f3b))
(k 8 13 0x529414e9d66f14f8da46d32364049d0e95c8e930a36663f64a1771b23b0122a99ba532c7266294b935e362d4404c752c563a13ed712e3798e35c9f42de2a59693323a6bc6c8e9d209ed32edaf2d468d71726b86bc6c972ecc78ea35fa246fd2771513b6386bc8da6475135dcb42e53e32cbb57cceced1054a34b5809a21a34f13a9f11b015c8d12d5378e878c6cbb34dae20246abc99a7dd7211ae9984ec68d3e36d77894314e27d6a92cec5793f3375c344b6162d5194748ea5a8ab46764753b48d760d18ec2ca7c8c3e932455a33b63874c752d29f23699010fed11a31d0639f412c733e9666fa789da9e7f0fa9f68ae434c6fb78d3a7b5e360c750a7c8ca4620e76af15e18e7d4fae666475214b42d45acb6be2d52f4312e23b5f37ced370de2e48f69ccdd6e5))
(br 107
(br 129
(br 159
(k 8 13 0x2d8b52824c9627d69a6f1b1a64c89f142af9ed6a45427d2250cf61224caf9eda22bf3d5884ec4c275d2275fb47a0cac0fab9284539a2a50f50fa7147ad4f61b423c835a9f45ac356229c994248db442046d7a9a2455d2b505b68c351b2927234e36958a1aec9cbac133095085b589a22d5413469a345fb2baf8a4d3539232272b1a4ad4b794db3d047e85ba6b467617c9e8e27aa0c849494c96abf1623d54a4c87b4eb4ed71d0931fca091d529625b0b67b9584c9b4a55d840a74789a31d0b62948f419a67b0911844e964711f5a60966d2157e9f09f3e93a5987d528dab19d8a50b29d1320a324d02bf126d34e88352c74419a67b0b35fac6d725)
(k 7 10 0x4ec75ca4a6cac1ec3693a69cee3a2c6560b6344f6d352a3c1a73b8e8d3534eb90875d7cd395a7c57c8da2a455d68d1662964b0b3f85ac544e962b316623546eb1670b5f8a50e63facc5a90b84c553f37))
(br 141
(br 159
(k 7 10 0x2c4a70a35fa645891a3d946214bb0f6f12c4eeb526e1ac35abceb918b51ac42a2aa35f82c4fa3d56a7b0855a98da69f13a1fc78a744f8f6855384e962d34542fcf64f962853e851a14214eed34cacc5296a8687b2ed420b669a9c2c42857e7b42c25725046991aa7176b510a5da6602e51325288aa7c8a9771d5a8852ed1a2142d9a7157e8fd142529ec3f9a69f1424f93652c749b937a6a35e2d1)
(k 8 13 0x39491901484448318e6b33aedf4908527cada69f21a48ca568abc302eb39a4214639ad61a095bad423ad73092d5ca24a851caa1264788de4252539a7566bf10b504a7a497e2cc2c566bf72852acc4ad1252abda24252b24721172e50853c4fe5191548ce6d14fcdc14a4ed1af1689159585c9bcbf1a2d30bf34cf6344d6890f16886b72a940df3b689cb1522a0e635b45e3234f84f5420de855cd24e510b4ed0ad121616252d250a524a59cbd427d3a52962274a510ab93789d9089d868a568bc5674f))
(k 7 10 0x4b4589321dd6a2d4990ee9d92cfc4e43d9373f5a8509d3494dc4eae612e5042ad4c62149d2d4f6272e5484e61324056b5d4241c56a4ec967e9f09cad4628f14e963259f8af1e28a9769b846ba4e33f68c4c39a42869ca2940e72babc55a2256fd4845cc54295ca4852b4f89d394b959ce4485663f5a225b0172d1da64e45cc950d3942764b214ddd70b)))
(br 155
(br 99
(k 8 14 0x659bc7f48c3a51b151362362aaf1373f0da2029b2e4d12844f9f54a475662cc2853ea514af59c868a35522945293eb90a0c749f7e9caa10fa0fa9f475428d8ac6c24af514a8ac26be18a509253ea944ee13154fc0c928b9284d1212284d1729ce3a2cc7f18a6897c848fa49947130c568a6e7e07d35a94849a31507d5c87ed04d12328ac25424258a730d63983ea94f21fb09264d146a6d3e1362748d5c9a3552468a94a7d0da0fafd3962a1ca6b109a487527eba689ca7352a84489e2689098cb155f0b)
(k 8 11 0x123093d454ae41f67f13146484e610ab927ef5549092e5ca26439c25671b04e8991dc6b46c067e0d68d14e3ea765615278d044cb1446d328482163a991f4919fc2d662449d4748087350a34b10e94e9225090128484ba51a0e6a112ee958c8dcaeb06d5344fc561244cf54263665884d3423612234b972c56763d4454b39d90f098581735f22a74b12348aa329988d276821ce1221319496764252585a443a51a1f4e91d28d8cb95d703))
(k 7 12 0x109314d11a29da1319435250de6989f4263292ae41f4a7a7572166508b6167152ecde3452553e46a58ec046982751e6f11d4e952589f64a84bd4136e946874a34e21bcd348c35936974e91d07d9cd044bc2451d4b257ac4c2960214b392cdea405423d5136281ad1a25cbb4d14a2e93b395c8699fb13273013e848dfb133150d11b8ec053248d151fa978488ebc45c92389bf5a30b))))))))
(br 136
(br 114
(br 95
(k 8 13 0x7d29c2469d2b4164f28d8bc0497856b2d2e5987d60c0c1c4a732c53d4c9e819194b44ed0496a1aa6a34b18b966f71198187ba068f9f4ea3dd0355c7446a366091b7e899a82ad166609f51781b5c206cb3bc81c94e94e840d669d0979b91b40dde8d628ef19659c0c5992b4bac43bcf64ed2e8d56c244051a4c50311a47c055a27442ab64a14165a5e15b4177c0c4ea662164af73e8b12345551b01256ef24e99bdd4e2b456bbe12eb)
(br 105
(k 7 11 0x12528e93a6613a4cc948ba622664a7d22ead97c1c6b9313465e34468a8c10709568af68ac63efd1313e9a22b53121c43931569a2a597892a1a98a7d630313a1176ba7caf51c044c62e2825061657c9d1780898a9a8f2628b8cb93a9493c244793b4fb5e064ccd124e073a0c9da30b097568a75293340d32bb24e9788f99bae0ee9)
(br 85
(k 6 9 0xb38098a68a43272823a51a28ce981a1317137819d61a2af3ae421371dc6b52b4546ef0a999a2e0ef52c044db168214a7586157ccc529d7178c862abc62bbe46f7)
(k 8 15 0x7bb041d5d27baa43bd173e8ef689d2344cb7ba9477a3e9994e47cef6893b3ae2e2bc6094a8bc9cd73bc294c13e94e68bf48b8c13ebae5e49c45d3f0374832ca720d4b274748d853a4468a959623699d7d37310fa53852952cb8bbadee3dc7bc647e9df0d02eca9439f499979ef013a4579d63dcef212e9639015dab449dd27bb1427cef8d84dbf44dbbd8e405761ec6b20c8f83ebbe629b7bb46468d1d60fa7f2be02778ef9088f9d677ab4d1588859766890d5560327424eb7484da2ec50ad1f4aea9676405454c536d17b8f70e9839de24e9db2dee591312474f77a6c27707779271624d9015b4ef52cedeed1062cec2354acb7b8ad11eb175c5e5a3a4f70cb52874b2dd7170818ef7ba6d1a548f752b463297))))
(br 98
(k 8 13 0x1032068b9a21a28bd6d3ef710345cd17b847636ef22e63917779a2f791a348b9a2818346a685a1c8fa8c4258e0eaaf2af1f68c4dfa0a568a2e4ec90a270b2c72b090d8e2e89aee132d7791345c8ea2eef272a289f3bdfad11a28b840c5d971905c677097793b14a77b2e2e08d5693f3b08d56a6da32d7ba5c28c57c4c2252389c7da28185c94b1740c91a2e8facdee22a3f4a568a12af11744e5abb40c9291712f099691d4e497a0bdddeab21a2cc9f7b884c6c89a12f777886a668ba44d72164f91a10b4ecfa4ece6efaac2606bf206226ef40c3695a4ec84578bf44d226bc364a3dcad24e52a75150912e4b209f7ba94d7b08a52ed8f2d0bf46c5dc4d2213ea32ed1b6bc362ef1)
(br 82
(k 8 14 0xef40cf70c713f17277037bb4c3de2e778d78192f1664ed8ef7aebc44cc9193b69bdcf16384e96213b3cc1d3e2adef192324be4af10494fb3b7ba5ed3819033dc8d13284a5cf1109819eeab77869c9c898ab51c04469564b52eef68c748ba465584fcf5076981524fa362f2322eab8092b2130b213171d7230d12eceb40e7a2e48eb4546ab7783be5ead22eb978884c8cf1085d55a227e2e277170872f1094fcde06d374c5447c3ecbda620c9712f3e962d34f85d95f13106b15490109f6997222697226d356c258e2332713d4fcdc141aecc5a72f8188305d96682971e299176a72562e4ad55c25defd)
(br 86
(br 138
(k 7 12 0x4bcbf08ba072f69875a5d7e9f1033ad324bc9969acc778c7132d3978f118e81b4dd26d0d38b8f134e5e3bc9718ef1438f126627e2ed3749271033bcfa53a2e4cc6c35e06d35faa41d66ba3b035fa4612faabad036988b94e8d1d62a49f31d5e9978c8484a5a47cef40d213a5561332f08f6b90b83ba5a6d1)
(br 146
(k 7 10 0x40c90a265d92d75bbcf70a927c58e2f2f759172770328e23c7b9db1cad9d6b30f645dd69f7bb4c2ce4e778cb1ec9f2cdee2a44f9528906721d321331d35ebeb38189923a40d32b315542932ef2462067b90d32a975afc8b9073ae062ecaf17eeb7789b638699d7211a6f71d6bf4f90321a4f8f777c8c5d9a62458f071033dd22b3588899ef2341c6ba3ab32068b9de90a5e40cef5fbad32f1)
(br 162
(k 7 10 0x1073dc3c67aaac0c84a0669acc3c5d280b1c5f875afd4e2fc55cf612ef20625a9734e0ed12ba34c978485fcc4b3819231418dafca7425de23eab23e7ba5e47d2e59b4c4396617265c7ea646c8fbdddf2368bf499a4644cef5f87ba7da6089b1dfb231d64cea231dee27cc757bc53213e77c8c938f27bbc4d3538f11ee779e3132467889f69bae2e25c8d0af7ec8c4b88fa5d0757b4da30d)
(k 8 13 0x869fabf34c2adde3bdfa3f4eb3bcf127a99a5ed386a9c7e9ee3f5a6d11de7e82c65abf34e1a1d32334cf13f493a369991d78c353234c919a71d069a731347646fd689d44b5a234e4241cb3759e2246af3ad2d17f0917f1b778d33c41d75d77afe061de40d7e2442cccb1d78a6411b77bad7e69a9c93a5a81b461a2a5033bc4f9de4b859952869df1b5fd3c1ae93afd6626313638b118f130b36bafcea9921a819dea717e598b144d8e77c248d8abc252d4b8bb5582e5631f0856b9732f69b45fb55))))
(br 126
(k 8 14 0x1aea940489a9e48d624cc34a68d7a0b44819de548a9538ef434a931d3223ea321da21df5d08dafcef40cfaa91330d09b58b44eb5507d2e45f8d397cc6064ed2f48c57aa489a474f29d0977877c8c5493f3329c91a661a276439133ac648faac7ba5e1ccb98fb4c97863c7489aee3e4f8cb26d1b3dddf2368d143e85faa60217e9f11b5faa44be0677a9d73151012651a3bca9095d961a819de40cef46a9c988c78085fa461a993290d20677a267b90d698ef2a5194357e7d3aa742c4fa40cb33bc8117f0d17ea91a6b153854afcd32241aebf54c040ee31c4cd75fc353211b5fbbe122c4699df0912f2fe063dc3dc6ddea75c85cc6d0913ef721226dee9707d5887946cf75cc641f53247e1247d2f6b91f1472f5cb4da285)
(k 8 12 0xef4054517e699e285089bbd7e7507b9e275b29033dd01a2ccc8ea26578488eb274cdd624f013bceb9191d2aa911d6bf78a643bc77a03133ae8b17236819038e9012464e3bdd62ac3bcf740d228e91d27dd6bf11d27dd63ad1ad3a2823a5927dd6bf093c0440c749f75b4d0aa7085a3b2724f033dc40eaa96aae7b87510b1d4b64eeb5f8f707593c042fe4e8b89d964853abada604524eb19d8bf759271135fbae8e910bf75a7c4eda65f854d7f2775c75e325))))))
(br 142
(br 95
(br 129
(k 6 10 0x4ec316124c5690c584d547ad05321f4eb5acfc5c87aa649620cb36bc7c0cb2d682f5a68809eb417e880903555064b271434fca1a769fc65ea29aa1bd5e317)
(k 8 14 0x1270e993bd43d5325abc424b275a9273c532eb074c9dea2d5e249d3f75860a3645527518b949d2ef58ba0408d2fc5dea0e97ac5d720912062af53f5461e2a38d8f510a8ab5da6215d69f005f9ba4532fd22e3e9414cbd5461ea74c5c990997a8ad314f5748997ea4a4318a122997e9412aaa0a65257aa8e4e494265af4909bb5d0b01132f124a4fca34c87f8bbd6363c478ab44fd226bbf44ea4a3e893cfd32f569825d5a62cdc9ba02203414ca4b2775acc3a9322127d2e69a424b52647ad354627442bd422a78d3cf64ca449fa6e1145aa062a274b578a8e3615a1a58b090ea51ad478a7e0ce858a850d56129921228d6a28d331b2125049bc553225c9fa8d6b4d14542c95d6ef))
(br 116
(k 8 14 0x1ca629a25589cb9632464ab3c55e0fa3a96618a5f2e47d72d0509264728245cb1962c5d2f3f039cec1f682849d499728ad454a5106534e6e568868a849701fd424bb968225ce5849a27512e3fa66461152bd5a47caf52b45e32704dcde273378ba85ca2cc8cb958aeb09717c5c9066f1fd4a45e1a22a90b5c3c54b174f823e4f2524e9945c23c9184893a3d32ad08f93a4a8488f4c89f2127f8ba95660af9f8733c4ea555371e4692662aad0752664e14f3fc5de2a56885095f37052d75238fbf4099a4c9d22265421bc938991f67f1fa0bd423d3a688529723ed0452b44ea12f3f1424e8a152ce62e1074115f374cc1dcad3)
(br 88
(k 7 12 0xd12e48fb4c4356a21ae569bac528d172868b9499918a58c90313957a3629606d15abbc12ec75697214a44eaac7395422845993e2958ead2e463a0725395a61a6751a6e568bf48184feea4fceb8bc0d2346839a2e59b1d422347518efd0b31023ab1e5aa1c5c994b8a0c0d1711ee5206cb5abd45c8c77a863c34f54c869972ad09f0a19cb4e32a516623e9af58b96af1)
(br 137
(k 7 12 0x11720eef0b5295e220e0e315fa18afd51b441eb390379d67e4dc7568932fd508f53bc3a932fd4b84b932ad23e9f8a38ba94569a21373f4cbf5e2c700fa759fa4ac77a8ad3d44fda2a5788569424fd5d3e9d49913246b45fad313f8b8968ab9fce5deeb)
(br 144
(k 7 10 0x2bd8a2b5a6eb099918c73452d5689d89f40e86d71a7075ac046895a3acaf62857b14d15a89f9d6c539457ad42d475c26869fa5e5a234d12d46296a142af689d43455e75aac344c7579d69991bbc45c579264d91ad10af26dde50c9b63a655a0d177abd6af1)
(k 8 15 0x1e303434e51cb0745cef0f5172a51ca52c652e22ea578b1c232e546881a0c2872d77aac8f86f20e2ef1528f14048b956ef5ab44928f186892c7dea4fe021648127ec7395722d420e2ea568b4c638265d7373c44a4e675cb5de27e62bac93a6e2cd826392d09f96b14b53887545d72f5404f1131505d625a97282424e6a13c58e2d42ac6f20e7e96a95a2efa68eb464808c5779ca5aa2e20da32d8384265a55cfd0326ee512e2866e78b1c2666e78956d17ed9c1d6c53462e204e524a9cbbc7294ad155846dea812cc46e12ef1ea7eb1c272ef1deeb50b94529fa729015ab466e3f4f513f46deb171177ab1c45e0e7ab945096a5353962bbc729fad19685cc5cb50ab45c9912d9b92d77d354ad17888b91f4fcef0d27cc739445d8e72ae47a9ca24b4d26478c5d3a22eb952acc7296a20c7d52b45a759))))))
(br 148
(br 114
(k 7 13 0xb13a67e2c46ba32295a6e98f85cb4e5f030d3a7884cfc62c5c4b52e69c7d4645c29596b517256a4a0e24094a8f5a932d3978a09328ba5cab24e2049162a345295a2b532d3132234c238ad5d258bd42c412f4f93ba6463a4b11d258ab484ae5a6fd0eb18268c651a3d4eb1ea8bcb5194b8578c575c842358a68a8d56ef)
(br 126
(k 7 10 0x34c4c4d79b8bf15a4c94ad392869cbc7a9aebfa0c0c25ca39f892a95a617252b4e5625cf10994264ebf21252b4d5a206bf087528ad4cb4daeb30992e4928ad4cbd450606d75faa4629ea92857c8d371a72f9589b9a678cbc92a1a12ea536ac55ac7)
(br 122
(k 8 15 0x639662d4b22566ba644cb146bad502206b112e508975f96a8116335d7ea93e9373c4b5172508a14c96ad30d359a06e9081d8d2216b036bafcdb4d0bf3a606212c71639797e4c836afe13033bc7897f17488c7424589d30395824d7f036ba344e44b9f58e778ef8496a12ebf35e2f2d22e4c8b10bf409628310258b5d6b0d17e8192e5789734d0d2263c56259638f112ebf21292932d35993711763bc4b534c639a7131276985ab4e06e92366991b7786124e556c65067e9981afcda3c44cb4c8718e265a7132c60ce992d517938678187d2d4998d8b51069969afd52ad)
(k 7 14 0xef1de2b5398b8910c72bd5aa568bc4778bf1d6265aeb574c942e5060f17497f4d1f5226b94d4c903256ef256c7468eb142d71ae811aea909b74b456a4ac3a5565988bd246d12774b4542910e968a061a2a377a0c69a06d75286bcdc819a6b315e295a6d122e5989145c99639132623a522578ec4d9d49b9d289a95a2f1152484bf3457284a26ef56c5469a0635d035a8ad7789135dd70d))))
(br 88
(br 166
(k 8 12 0x1b50647b5dd3250ef3ae468c91778878abcd71ae77bad6b0d0d76985cb4c34646ef90875c8e1a0c7509d268cdd23074d063ed384b947297234dd2166d3172c726f03988919e29986850972c71724ddd2e58482e50969b95a2fd1254264628493a3e292c784847a7f498ba5e5a20c2e52e4188ba5e5aa5103419f481a1235d4920e2e8d8c8d73bc96b948da0657b2d6a4642b62f2d7887ea453f0f6ef25a2ce4e9712621d274b8ad35d670321a425de3bcf62147d59bad7ef5)
(k 8 14 0x1d325077d564292a5ae50ef91863ab4898ad75c5cb578c3447d1746e6e78a463c5238690329254a1b1b988b5928c72d525292418eb7892f1796bd48690d0a9435035f9a7314c896bd4e98482b58e8689dae5cad39284950a10b25728ead368bf40ea9d9285c9df2117234d5a23ed374c25ca4fc5693732c831de41c7ebb0325f2715d9f89fdb4378833ed76071923e93a465b44b8eb5fd76862ba4ba7cb310e3a852d762e81395d3090b581c943c497599ca3c49763823d82b52fc833c4978bcb5ea044d8f5550889b1d5a40dd2750fa2cd0327643b1d5a4add2a54944960625cf163bd492b4434d5a74927689ea92b95fb41))
(br 82
(br 172
(k 8 13 0x45cab22ea6cdd230eb9b9de569a248e0274c2425f23728aec7d238488bb1cd31414deba5762f0316a35d531b98bd4938ef7589d818ef27c80a04a93456a1a2e9206214615998e54bd5a7251560a96b8e94f9ca8d152729f45998e72ab5a61ca4ace597bd48d9d6ef91812ec58ba7c63ab5e31524a20672c9e8215a80b1c809d2e591881125172819c9496bacca0a4a4f95ac7395a60ea4050ec7265e2fd06f8b89fcc5de24a3058a28da2ef848c549463d24a9395fa1cab524b3b0699d58e54c4c25d8e418814f9caa30d76995d524ad638832b5de72a1c52481395d6639462a451a04e54bc5dea3bc6295ac715a27cad7a8ad4e49f13e9ca058b170736395e29a9151b45e32d)
(br 160
(br 116
(k 6 10 0x47e071923e1974d93c247281b6db1f8192729234cc1ae88fb4cdb039885763f030a12ac4fa5ebb1723e051205a74d93b9612f524e13ab52de978d78fb4e07250d391a4a2a465b964efd)
(br 137
(k 6 10 0x688c734672f1405251a20d6ad638ad77c5432d2e519d612256badde2724da844dbc44d8d6971394ba8c425254b47d3ab4d8ef509b15a438973a9ac80a8c224a11f4ea56b4d8efd)
(k 8 14 0x47d271098fb943bd065353e72c5447de27a88351dde3d5ca80cb4fd25a92869b1ce51ca8783855c55250973a9572d7787acc4788c57789f20deb2d203258b8f139440e7234dcaf58fdd48a8d1918d131cef0e58ac650e0c780b941ccc73addf1512740cda3be2a968c740c63bbeba2bc10e7d45d8e6b72bd446c98b1c7aa63039b82e8f27521c9980bf5421964cbd4929254b4ea4962e4cc056a1d517036ab62a4c549405fa1ac7521c80c5deac72ba2bd5a4ee5ad1789150d156bc43f8e639472d34de394d624a2062a3965a6f18e729f4ea146b3395324b4a4b1c4b5662e47d63b943962a928fb0343bd42b47d9887521c9b9f4997a90392bf5a72f)))
(k 8 15 0x49da6789fb3111f4fdeb191a28b8d14067e2129db4475c5d3e3d63e27ce540484a0ddf2d1317888fa2ef58c884bbc8090977b44779e27ac5e5b751a212d7ac5e323d4fd4544c5fa8ac8c8bcb4759a31950839582f55a8405ea62c5c51a4e2b62ad178856bc4fd050a7ce55a85125b494ad0392843c0cb339532f569cbc8ba2a9288ba1249da315509033048aa4ad15a8425ca68c9ceb91881a12f5212fd1172647d9ba5e9588bd8509509176084de4f0768c54548d724447b060668c95a604fd062bd5b2768c55e245c4962e9f8c1424b58fc0c1a6d78ab4632e9)))
(br 76
(br 160
(k 8 13 0x20693ab440d6ae90eb628c7345130d344da263cc42fd5225e9bafd662fd3eeb22684bbd5b151270ad92bac75bbe4218aeb8a869a4659b5ceb808ef2b44b8ef75b1451c044b9669193775ba612e514d3ae128a9019f825dd2d31d71717f3f4f83a64e9712520292c9d7eeb08aa033f49d7ea324e455019fb4d662129fa8c17e672be2a2fe12eb77892b4c69a1ca306d1bd1f6991f84a4ae90b1cfe6250d2f8a86f2cc6d07dae8da2cc8115a6da6c264e2b64a35c60a0d258fafe061424056a455a72f22a8fa4aa31274fc4ba0ccb84ba5caf503aacc56aa57e24ed1578d32fdae0c10dabf7a9af03206184a36987328e4e24ad36bacc8986d2cc8d938ab34dae62b4493a5e20ed392b94de344a31e31b25f034d88d87aafe4eb324ee5848af49c93a4aa3080a855f2f1234d94669c4d8efd)
(k 8 13 0x4063681b5c49e1a3be2aeb11b98a2af524e9fa423d51581925455df091fa344e98a9ea2d474a5ee592890ad4849d71512f484424db2574a02e50d198bf447c819672798a2af5aab4c074b45a6e510374ad64a0d32fca2469315a93484cfdea1a32f0ad84afc7a8f5396c2849a2e98a8818d169cbd091a263a0640e362fe4f311a274c55fb371a2344ee46c9734d66202fd639de404509315a8b33953f69bd468931405421caf569bf65e10972c04ef9086b9671b21a262b327e4bc35097ac9c2cdead31de3b90934d1535bad7e0d17e9ea84c9c848e54fdead30ee4fa7eeb74c8c3466218ead1d628d5e750d1489d68515eb586831c4dcd69f9793f344c721a68a464e4ddd6ad8a897c0cef206d30ef49c7793f378a877a2f1b98afdeaf1))
(k 8 13 0x689df010c177851a7c4fd3434522ad78b1431c4893eef629491d6bf48437889a128777b1c2198ea956c547795a25eef6284bd82eb8c8315deeb908a6a84c50ef90ab61228c56cbe024849fa4675c25d2e50a3206bfa18e527e75a2b17978899d48709796a2aef11597c0c4565ee50e58a8e596c5ec212f2d0975fa7c97b948991597b1d5a28422a96cfd8e779cac50a18b85d45d024fc63a4f2da488f1431572cbc5192e25c8a92eeb7786d2b4419aeb581afe9a213170da8c89fa06130309fc7d2349e12e574bd46993f5483686bcde2a6f8187d1319786f0a334eaa7d89a841ae264c50ead14221d5af5639013d50972825e872ae4f55395a2fd))))))))
(br 130
(br 85
(br 139
(br 101
(k 7 11 0x3344fbd45cb4c7a851a7c5490ef75ca2427d7266c546983d501468a962a3deea50469530f12113da7a061ec52f89f4382361ef5404d1141878877bb159a404d13144758b0f528c547c628e9394bf0f18a46a7d7297)
(br 116
(k 8 11 0x4699dd6a705f468a551b5c474fe11a5188d69b5d6ad10852949997452c7487a3a8d538a1a3485852a2d1b0f28c46bac46896a5475a34ce17d46d36bae423417d03417a887848889028d5c87594a19d72813463a454970f1205238785f81bd426a065188d0b33f91619ca794c5d4ba067eb94fb142248e9155c88d6bcfd162350b08aa2d1ab94242a48559bd442c8d45b5e1e0b34e91a9111ab93d6062e4d708d6ba2546bf)
(k 8 13 0x23c5c91d5288f75b1434c8eae4c52c4be3347106975b151ed70c56b99a25c0bb4162cfc33503155c8cd2e5d69f0cd3ad8a1a2cd53825576eb18acd4f827de2d33aca18cd314cf0f6b843cf759bd45db5c459ee91b357e09fb15729f172bf11d6293f6ba9417dae2e53eeb51862b5c628e2cd18a8910f3ddea1524d4a958c3c4fc0c4094154919489190b33558bdd9ab310343cf76689da3af762a942a95214b3f4648c93fa89a49f6690b4745493f3dd034162bad1f250a1b354e8f8b92ccd73161e152bb1a23dd66cd3151e3147bacd7e3344e99abf19a6bb148f8953146293a895fa8c529013459a35ccd19af762a3e8243c669d68f0d343daec514335e1eb90b9448c52e62abf468434d16690f5ca5c1197ba1e8f66acc05dcce32cd47bad6235c4abac1758ab9054a3dd615246a3c59a16026897262b353f11)))
(br 123
(br 101
(k 7 10 0x9da6c86a0643d52f5206cd062abe5628246ae45791ef55491d728f581a2443d3b4d90e4359a2069592b62d3d0f47d722a69dc34e50751a66a408de14c7e96e9b2b57a5c8fa1e808af11f2be8280aa65623b1943dca2568f47e06a5)
(k 8 14 0x26e75a7e8c9038eb142c44fb366a2247b3ac4051ecd54840e8280a3c3d9d69f2e5a61ae409533f1525f8952a51f2b08f3da3b030669ee9a0d3352067e9f628759ae57886bad52bf15238b343ac2a4f6cd5f8cd4fb141dd3f27d8aa314a6b8a95f9094cd2b628c54342eaa4958719f9b4a0a9495acd9a8fa38d70b19a8eb3d552bf0d74f952c505f9c55262b36472515e6b92510b0d2471910124b4799aa5d640d722cc59c948cc0c17eeb99a3f0d6688fb3487c24d70cd426664261f4723e92a42334d786a0625c8f9ed3f3b48d8b112122a55e27e59a85ae2cc162715987154c648ca6e9195235d2359a859a0d74b94b2b035d0a1ae85334cf09a9acc8ca46e55c849682cd23a334878fa46b323a848a1204a0aa59a22497212a0a54816bcad8afd))
(br 107
(br 126
(k 7 11 0x13f1a6394d1ab842572e5046a25724258ad19fc4c2132b3948ab46ae2e5a70b212132af28cd34f8d3598973345c92d4a896d4d2b44aecb3095b789fb1c541e27b2357228c97628a366cfda31f12e4e46f528771bc7b4489d24a8533484ae5662e5ca25c2459ab323e958bb96a25a20a5a0b14b91422859a5cacce51668ab46170f)
(k 8 17 0xd372a7f130bf1a2cd5793f3157647da640417666d366a379ec335a2a51a6b30d1529670b1e286966335a3238790d19b214dc86c3c669360bf45b34e26992162cfdd63ac3147189cfc868a568c3d1e27f1347d472521a2eceb7d8eb89a3e19ab3394d1166729a32387c444257e13f254267e34c4e4eba3abc868b1728d35d8e54d57216ad312e78a35a33f898af2ecd316a5794669a7c5a97e246b596c340f72d69896a5496a2469a356ad18f868c545a88d84a2ad31724557eeb858d116a9b1722952368a3447a3e11ea5958e52ec2347b80962b5176d191b4c2469d13b2b598b97288d68c2e1ee9))
(br 135
(br 101
(k 8 11 0xa3a7d1509d234b3a5695256a157846ae468b34f54253f23286a38958e58ea12af448a939485b454a1ead32fc8690962abe46770d37a9036694a3d47a99b0d0d35a99ad108d66a7e46a70cd1d2af4c9033956a2832b48474b96122a46695f0d172e5344a190d999dc1c48d3169e29cd142462d3cb72b1095c9671a2316135757a7e463345491d72ae44a95272abc68a1a247217aa262bce51fad18e9dc629ea3459a4cc17d1ad15ca7c7a94a344e55cc0e8e97)
(br 116
(k 8 13 0xd1314b91d6af15e234c575840bae163d5093ae4610ab3212e5a3afc2edea5c8bb7589197cb905d9ba464c85ca164a84bad7e0de86bd462c745dc2451e1a72bac68a955e770a95d98a16643646f52529189d3164aeb4257e0c225a955dc25a287045a12957e8b91d67aa12172818eacc52885a828129a5d16a1c5168d5ccac7a85aa3573036292d234fd3141fa952365b0918a52c75a29711a4d91d698d1226235d7290d3729a31da382d57669c345ab4646a7)
(k 8 13 0x7a99a75afc3d57eb33143ad9a5784e98aeb15286abc75b357e7719a3361a59a9c758eb3b86299b53438bb3449ab354e1ea66a1b4d07166cfc42da2a50d37a85b66ace8e8f10a3451a62a12166b931454859d1c8f68c059a28e91ae50113e53a4613e5913eb3a3c95d7111662fd423957225c4bc0d8a1728d15ec568847a54a11234a912244894552350afc50ae44b942d10d134a2a4391d504d14bb16262249188759a54578e543a844aaec4b84ba553e72966b913e27d2e59b14629661ed76234953148f96662c8d2ed1848b32569c8b3848a92cc59a12a3a7e92a1125549251ed3e29d66b915224a81102a112e994fb145254127cce53843d25418a89b9e454cce9129d6627d2e14f2591b459afd)))
(k 8 14 0x4fd527298afd0af849132bd41425fb0b0425cb2374bac7e99a4490911a7eae4cd8a96608d4891972ba5d7030206fd9fc4cee40c7e9966d2cc3f67e81c4cce0cd8a967031123f509919098aaed0e4fcbb444cb1d27e9e23a5761fb231d27ec54ce08948e12fd10962976e9109408d2469093ab2d2f2b05dba4ee32d2f0d091468671dc872429fd1e4a11e3390efd176e97d8bb2423a5fb474caa448ca522acb7891525abb2d4225765663ac50778ea95d212f0910e54d2e7524443833c8d09bbaec2548934a160754ba263ac511e3b90e264cb4bb35fad1112346221329512ab91325cb348ea1233b14424ce25e8621c8ea5c67629151329766b45fa27ec51a27ea122e4224712e868c7502c59fa5c62a7715748c527715518345fa97068a1297698d199c8c99a124c843a55a31565a7d5f1f)))))
(br 79
(br 82
(k 8 13 0x18eb91a6d1176216b92558e2a5a30706992ec74a94207d154de4bb1d72fd0c723692b4ca93e89aa92cd19a6398c31e330718efd5087b91b699f422d2b46e32cd68a141f5ee29c37906d16692542c7da0e8dc644aa4afd1faa163a3c4958e15d6bc95a631dea3ac5512e4e5f70b09dbed8efd5c9091532d10645c8db5cfad31a6f768a8c22f091531b43da22130f0b572c1d7614f0f14e59c5c46d0a22e40e3e830fa9ea156ad769ba41f463a06fd5c91942c31c5d0f7a83bc3d0726687a062a5d7174188cc5d0726a8590a28cbb0fa858b91942d8ef501b632eb8ba1ee90e987a0e2e58efd379032ecaf43c2146d10acd8bbac8388fa6e91c658efd5091747c116429f43aeba43d03a687d276839e9b49cc744ed069d8bba5a6cb)
(br 145
(br 101
(k 7 10 0x7d13b450f14eae4266af34d3b1d0bb34e3e4d442b461e23e9ba4a7d638852edd3092165ca4a26e1a21f2b1253e91950b1c87a0ed17eb345d854c6cbb8b81c4f34342c2149533885274ee3354f3587bd44246692aa7878b94f4a912a1e53a66c644ab4e2eeb)
(br 126
(k 7 12 0x12ac70fad118e1769568d14257195f98e729a31d12a1d29d1d250a1419e567d0fb1ccbb92a32955f8a11f442ce64b8bb25c929ccf6956384ba54879ee8568c240b33797e4b9095d99c2fd8e5d92e7b4a8849f6970459c44a9ed2ec74eae42154e4ae4a25663cdca726e31d4f195090731c28a9cb1d2b3e99d721d47d21e495ee5460e7b0fa88a64418b353a15a2cd)
(k 8 16 0xc728a5c9ae8eb445c8c76b90d1a2f7668d117e1c52e952748692568b36227b0f55d88c8e254976f510dab94e7bbad7e638b329c3defe9b94ea1668d12cc731c4636b886bacd7698d135c4357eeb3362235c68a16cd83a1484a3a35d3a3e87d868bb176b5508eb31c4daec4264a9eb4d2a35d1d68884c2c4e8fa90aa43e9178daedea4942a54e1af494dbd44d8d731e16a13459a9912e35da23ec8b04ea2d5285c3c458e61173f54c6c6b94e7d8d784bad7e2e509213192a58e3d50911d84c64a926d7646d2d244c0a5a78a727d10f45c4e4fad729d6aeb24a72c743ea3a1769596c25a6e9)))
(br 136
(k 7 12 0x19ac743c66bdc66b5cd303f4e65da5492a16126bafc5c9033dc3f5a30f668711eed75f9a6b3119668d72e40a97bcee1a68b3507070fd4a842b441ccaf3891f7ea56120d138a55ae2569d9f63dbf47e8e29d5c843d1f7eb44b966a5c4a9070e9464954187d69c5d963dd0f07dba53a4646bbed2a464d73ecbd7e25c9aa329d5c89b133839ee8bc3483941545458b92e41c659aeb)
(br 73
(k 7 13 0x7aa062fe36c7206d70cd1ea66c6d1e335a2257197ebdc748f53a6aa42463bd4cd478e94f5fb0f14e34e1e2fccd7b90f42c335eb1b639ae33463863c64a166bf4db3f0d71b46b90b5ca75d24ec7bc745cc3dfa970fd87a063f5ee4bacc28ce969853c6d9a11d53d1c3a50a6689d33632549a71765bac4fd3a2bc495fab935d8e1fab93ad960faaf35da307)
(br 154
(k 8 14 0x10346c819f6c70d363c7d0f3dc92a3687c246388dafd0af51ee494b910af587b345f99a5186f3ee0647d1b2068d9bc42afd8e3344299ad1236bf7b88d9d2950953990ad169b5c05f42afc4a93ac77a89d5c869841b4c7151ad486a145c9a69d6b826c8f35c8392bdc2ee4b0f668c7424639a68d90974b5c3f542cd36cfc4ad0b1727ac7c7a973177485cc7dfa9708568895274749fa855f89d5c9170994e91b42afdea08ba131b5f91b69a14a36b87710f46cde8f06f8ba8c68a4afd66acc2e62e3d4952e65e0d74ab4c6b837bd54e5cb34388b54a90d4c87a9c43ece63da550abf8d853c3c4f52a19a6f7a9721be1b1765834cbf8db5c215965cc5dd2eb)
(br 64
(br 163
(k 8 15 0x176e91ea2ee3e1eabf19a7a9bc7aa0d8e1ca5ac74cd1d30918ef587892c242931b5fbd441b35ee3dc74c0c1c49b7d8735fc6c74b4dae1724dc744d89b9289b748c77ec241f55213a20cfaa963bd43f58ecd05a9f4bf8c91b3a5a6d79f9ec2567b2ecfb42dd218e68c24cd2e5fa971ee5d8bb33438a14d38d94635c8d976bf1aed374acc688951f472bf57232c7eaee3a1ee8db45ae4950b2a468bf59b071a651828c85869175cb34bb8390f41d1765885952bf10f46d179e8d745e56d32edd2eb)
(br 199
(k 7 11 0x26ccd35c7dc1c959f6519a65dacc379f6698d33ee32eb0c77499a6b90343cf75991d3360e2a46b8de5fc648c9d2d37592c388c7424d774909474d73f52e1faf71a619dfb0f5991d1facd8390f2428ccbc336430775d4c0d641b1dd247d2e47c8db5d6623267236d73ddd624a74aa4929518ebf42edd6345fb1983cec6385cbf52e25c4963a84c3cd7598d7759254b4b935ceb12f1d1a292b360f0b)
(k 8 16 0x4258e6bba47b896ba4fd878929fac726cd70fd34c9b849ea6bd363e7b10f47dd2475fa970fd87a3e8dacc87bac669436b9337589b1a2fd8ec1c31dd2669ae1f6d71965dc744d9facd8391b2ecfb34d661fa699371d10f46d7e63bd4549facd1f68d868c6c8da42fb69b5cf64747a87b7dc8435e7a74b4c7dc65d72f13f63925485ae31c4fe4ad7818eb21ca74dc698e91ea7b9fb1c2fce24d868d353f3ada6d78d834d664bd3424a7e9ed8e3a5af3f8f82fe4aa934c92bf5ee19a9b24aa923a92bf4999f668c660f3b0971a6b33ae764961e25a31c979dd363e1dc971fac79f8e91d297068c75d2b39b83d58e34dae7b1aeb33ae5e344b935ceb16a68c7468b360f0b)))
(br 55
(br 163
(k 7 16 0x2ec75b2c7b90d75a0ecd0c77d9ee5184d99a335ea1ea669ae5526e9a7b1aeb38d99631cbb1af0346dd2344cb3360f191ae4944e9c58e4bc31cf71b3a67e4b8d13356619b3f46e0e43466c1dd70b068b5e5e0d73d966958d8849ae7b2ce4a65826dcb1d12e22e8559c2440cf68db5dd227b1b32c45e7a35d1795ba5d6d30c7848955c8d140d9a424c717e63ae47ba4a8fb367e254b94b82371966b460efd)
(k 8 12 0x2373747c6b9d64cceb66c1c749963360e9b21e3a4cb8fa36d31ee878b325e3e26c4aae468b360efd136668f73f4d326c7a99a236d36bd34f63d4cd35d6610d66a6e0e484d30f790c65d72f081cbc3d6373f638a78d3a69d71b6b88db5c978f87b0a69ee4ad324afd7b8cd1a25c99afd0952147d639a23459b1983cec9c87eb1c53cd166c1e7e1fa8da4ac711e46dd2d719a6396a7da4a68c1e7619ce946ca332c74c1e6e1ea36b1c6998e599d6d727e75c1e5f0b))
(k 8 15 0x3361ea1095bf58e21f2532cfd66a0c40d1b6bad43c6165d87ad0c7ac2e1e1c4a97b8712a636395fabf0e98e87da54819f4e9848d14944a9a31b2068dba5aed30bf34cfb9790f1526b97e69bdc2a58e69bee4a0a97ac3c6bbec38952bf07d255aed38d8d731c549765a93abf11b6bb4dd22fc50b35fa334d717e509a69917e14ea166bf431e3a848d36bba4db3f0fb7b866a6d0b878f72ed7e4946bba5a6b310a788b51ee85688255e2af6593b4757603ea6def0d04dd4241c65fad166c1c6ba1e4bd1b5f874afd522fe164f495ba5a6eb))))))))
(br 73
(br 139
(k 7 11 0x4886747b3412d7dc1ce94bb4c23a5920c43e1a8cbad1ecb0e975874a3572172e56887ba1ea511d478f54f50d87bad962728f1c49912e599197599c54a459aa70b3818e9222cd758eb5184fcbea369b5c4c9ae44487ba52e46c6ba644a93ae91ea66a3d661aed11aeb91f46ba8c37a1ecb0cb7aa3292a3d4a2e4a51d29139496a371d216d783b1c489ae35d322e48e90b84ba52e474f52448188563b5d66bf)
(br 151
(k 8 15 0x1f668a3d9a698478f43d4a5a6a0e7596596f719a3d4464a943522cd959ca294b38e8a5334435371d44e1e0e54363ad383a9c4a972395a21a2a566abc1ea2148b8995ea79f966bf10f6683ebf6261397eae4434de87b3429d259dbd443d721f59a254cd1e28c9f4a090346e9e8d7ad34f611d429d24ed1d0df4f7eae446d0a74bd48791b7b93914268c750f7eb356649429e320de5992bf45c9a2494d3344fa85172a31fa0b2a7494d18e9ca4961e8f0aebdcd38e8f587b2d4a29eb91722e52272cec1bcfd9c9ca272fd87c4c468e92e4e5345fa0fb5b32da71d83b1c1a2cd7d8335f73f57873216b93361e2cccd10a58c5b66b45ee0f70f0de68c1c43e57354650b6389539492aaac73453f18e10af768a946883c4df5b42d8f07698b3335d6d7)
(k 8 15 0x599253f48e9ca9cc6e7ec72263a452a3cbf4fe06d71a27a9039292e18f1b1a24751e5fc0c3d9967ecae9a4dd0d4add61a62fe066bc967ef71a257c2733f395fa6f63c1c092ce5fb3f40c599394367f1b638eb0cd75c4c3d8a547c0dae08f2fd669f8a53ad9617e57c65fb2b11e5f92b11ec72bd4a0cd7da3cbf599d71b7b90d2a4d30e669afcc72227ea2c9b17e639a688869b1dd217ee524ac77ed6c63863c4cf54367e12547b1d4a14ecd59c6c7a90d31e3a1257ab1d4acb1a643596eb878e504aae642242b972b4c86b2c5ca268e9ae57b460f472061258ea122cdeabf87884a4a49452b2deb0f0d12e537273137ecfd8e1ca86cfc8f11d395a2af11d3955ec7838a52cc758bf818a6cae1ee91a663c1daf0b)))
(br 67
(br 145
(k 8 14 0xfd84c3c849aed314e14f72c1cf714e425670f6983984a9cc3ea15a6b325dae57ae435c68c3d4e35c9c9aef721614e4dae6370f5990d2a487b455ecd0d1a2a2612a7b87868a5447d074aa655e25425a95689ec45ce55292a851d21f5666884191a69c3d2a996baec3364a4252a5c8fb29f1b42909284d10fa4ec94a2c3450b35322324be4ad32168d8af4591f5dd5c425a229ecd4264a43d727b7e887a2c4aa5ebb10f699257eae45da36d712d87c25d2c70e57588ba4486aab0f12a59b5c54aedea2ed0935c86bae222ec4aa1aeb090cbe1e5d845a14a92ee36f54c88792f1712e25dea75c349a9a646dae26a8d84b1c8da1e75aa4bb1ae7588d84b95d2424a2a262ee12c70a1898e984b95fabf08b5f8eb21a68d1d395787e9e23f59b4715f3963845d2abf12a52b1d76cb)
(br 139
(k 8 11 0xb92fc4357e34cbb28d73111093d58e39440bd422ed685c257ee91a674a122edae46c85c3c63b5c8daedea29c43d2f1125e42cfb2f8bb37a8c5da3d9ab3022cfb72b4cbb5c82232d469a6bb6b8d71f6bb66c1c12e48c1ca323d6643d4e25eb31f4951524aa3d762ed96eb04bd3da61ee42e1e4f47d69acc34d72494f58db1c234d35c8fabb428b91a2f716634cbb3eb1c0fb3969b5d460f78c9a2cd13b2d9398591b233397db1d1e34c830c769907392ed96a5)
(br 133
(k 7 13 0x12a5490f45afc2fe5e3d61e2127da1e8d34cbfa3b1c23eb97e89aafdd2971037a91f1eb2f6382566a74c2466bd61e264e96bacc21b1b20686ba57eeb11b484fd4b5ca658fb0fb57c359a0fd669caaf34da30721e1d669acdae46c489ae87c9443e4afd2327da4b3932d8ea5)
(br 151
(k 8 14 0x31cbf18ecd17e63bd4729a263b5c2fd1663a06a992ca790f668bf43dea17e2fd8e9929cd13edaf3501bcd34abf58e3f5ee06d9aa1b1b3ddae31cd72370f7a81fb1b37b1c46deb0f10f4d9427dbdd9ab30879ae852a5a265868837a6c911f637ce4d786bdd0f66976242689cab944c59b5da7070d343cf759892bde0625469ae5ca394d743c659a6879ca28daef768892a3ccb464518f73950f479968d1a2a910f92bf432e26d363a941eefb598e921e7da5576658bb43c3ed0a4c997210993ed2ab30e95d8e987c0c7d94246cfb74b957eeb)
(k 7 13 0x14665a947da36b3072c6dd6bf22614a75a3c3a511599d6bf81834d674f09b34e9f4d3ae36d71ae729a2658af3188f81892a3c35e4aa563bdc849fa25c4babcd73dcb32224b94a236b325c7a9ece99a952197098c9197eb1e9b1f11b668af092a555ebb1363ad6615e8354b361a0954caedca1fa72abc6bbdc20c977eaeda307)))))
(br 61
(br 151
(br 99
(k 8 13 0x3a434c34cfb3b9281f5ef1d8c9a2a50d38e8859a6953e8e94e8a746853a141bcfaa514e8d27429cbf95d14689073794f3b0b22749533d3dfab906f28da228d721bd664ec469bd4e2a454b450d06f7bc651ecd26a4d5472d8479f49a89546a2ca787842d1ba3a1e9529d7e1ef1921a6594d39c2c23ca725887cd69a8d37878c2c7d23492aa54af50749bd3a1bd2a1d2d34c88d09ed35187ba36969bca4aa29aa170f2fd1e07ab363687a354ed7)
(k 8 13 0x1d6bb19a4ad1d08b8e9bc7a8f53ae570f65bdc3367e0afc34fb1d344958b34363acd7b88d3f4819a29b0e6459524d4a966bd4548a9458e93f4a96899b1387a9c1f6263f4955c91b2a5ea10a34de2957588dbd56612ab921e46c17e8eb1a3b3f1e25dca492d530f45bd40aaaa5eb3f45977133b895c6ce51ca7a87aaa4fd89c3d4ebf07ba6c3ee7ea3669765f837c84a72fc5aaed2a2fcbb728f71eecd02db35eea70777b81c52166bee7ea32eda22462329a93667378995fc6c7ac3c3793268b4c5384db35a269bdd66d7))
(br 133
(k 7 11 0x23e394de47c1c0e98497222c96aa5eb0f3ae8e4bafc1033b8f87d92eb93d48d9fb7711d83895ae5fa474cd2e6726f9f8d12832508f1be4af5878689259da947ea4b0921a68a1ecd146658fb43cbf47dfab9196f5a3b1c40c87b35360ce6f40c74c3c2750f74b4d6621e83a3d8e10b1b3a57ed7)
(k 8 13 0x394df0743c1a2fd3ae1ebb0de345ee10a952a42a626759ea8b0fd84a268eb447a9a259b361ea71a209e953344b8f766b453621e7bb454e3949512ad15d866c3c68bdc8caec278be13ae937b4d66d70b329e9e1663e9094acec4a9674f35c9e344e947cb92327ea3e0fa68932b329ebf3b139ad8e92aafd9f85c9a253bf68e172234fa8b24a4cacc7e85b46a9ebf1d14a3f59a3c5351d2d30a74693a3c52a41bf5734f2f874a322e4b3698e94648cb449ca7f257ec747e9d239c242cc5299aa79fcec172e94685cba5a6294cd0591e24b9669587906b97ed3c74a0e8791ba7b5cdec712e1357a9dc545d22e5fa97212152a77592125a90aa5ea395fb478783e8fd4ac2446897212957eae58e0958c83f5229592c24eb16654a4af57b8950d359885638955da644a84fdcb0974a5daebf)))
(br 55
(br 145
(k 8 14 0x7dbddd6bf1aeb30d7599a6a70d11aec72ccce3dceb2cc669a2af24275afcc707d699367da9e5e066b453659b5c5dafc45b1c6399aa78da643944c89733b455e06787b454e2cc4a972e55f89c9a292845977138ccbc669771b63bf41d71721ed15389b3ac599371b045e9f1b538d14d868cb52ed325ebb6b8d33ac1498db966e8ba2c6baed7e2ec2e5165dcbc2154e1faa7ae5171b63ba425d6646c59b354e3347eb455e0a7a2d729729caf21a12eb972a6da61671b42c998833f69efb1724884e91a7eae5d28b63c1c5d89bbad16254959a33710d879dd075788bb4ceb11a20e9533abc2d4cd23485869a22bc42bad2b0f538234857e94a1fa8521e8d66a9c2854a8b12a106cd5090d78abd8ecb)
(br 133
(k 7 12 0x8389111d9ca5ae569a5c7494a75852b466e4b8a12541967520d9b0d172e50e666b460eaf1d24595e3d56616674cddd6bf0831a2e92655e132cd4d890c1d2e26425d0ae959b5c344a1255160e50fb9ccfd723ea8c92a72494e61eb0f65a3d4a172fd4b8495ea8f2649fa5ea32724bce6fd5984e4739d9393966eaf1179c9ae72cbc4c8cd3c48e868d31f6a59ccfe0ec7)
(k 8 12 0x13ab935c29d96eb18e4b94e6bb343acd714ecd4c90935cbf14ac71256394e6bb351e2fcc77487ba1e8f3ad96630c7529ee1f675a9c2ed4ac75181aeb366bae0e206bf2267a873849aec774819a8f7ba9447bad97191d651847946a53ae361415461e5db1c8cbdc8c86743d4eeb658a53ac11e7363a5dd21d6a732c8e9ae52b1e0e8d107294bf4589d20e95265661f659a95461967dc1c6bacc428e965a949ea1a518954353f83843e1a9565842923394cd0f11a5acfdd2eb5387dae44b5f675c1c4ae123952b3ed7227b3975ba52ed3)))
(k 7 11 0xa51d66717c8b21e7597669acc1d24c9965f45b1c1ae99116e91165da1ecb9189d59afc2548d2442963a4fe268b748c72fc87b353223aa52fd0f65a9c3ecbb63a7e8797e17d0f2fd3210252cfceb8384fd72d30817aa26c70e6396121cdeabf74a5c1cc916399a336220d788b1e0e087ba4e70911b63bd44ecb646df6cd5991122240b2dd633468acc7aa320e6fb16e4ac723a3a8f53ae1e41b2d4a8f)))))))
(br 99
(br 122
(k 8 15 0x23f0945c4263e37b044fcde2b49f84bf4598fd4b8a0bf4af9ba841038bb2d1a474d74bc645661225ead0dec149432ca18e95efda088b1493dc2484a5ca1060997414963a15a73a495e6fa68fd49425d169f15a7e9cd0e24a8f087458b3294e6ad11649b04cb8bc3c24596458fd32d3e3f52e11d92a3cfd14137ab56632c8b26a869412834765a1c1ac6f1c53a4a91732c23997413ea4d8243cfd21e7e8c132cfd93d048790fae95293c944f95a4a8ad3f52e35c92a9a9112aad93c24f6bf11d5691d7e8438a5978dead32c8999627e7521d294abf68212d52ab62ef121e7888f11e51a9451acc87a4e7b9293b10fa4d3443c96a333f11e4352b492be9a6f6088f28c9fc34879cc51e3e39494c367e879ec2b4e59383d9ce1e8724a47e9a9889dbc4af9fa7dfafb)
(br 126
(br 67
(k 7 10 0xd31a64c469c94919a6d11f67887b91c368e7511f4b94a21a92d1492c26461726d98a7c4ba6e47e4649c98a463dc7df62baa0c4d0906d264f6a0c9d7e48de2ad11f4b884c8d4150892a1b2f69884c7c3dc9df6e50a1256125c884acda24d468972389e43459b4112a3eb4e4a215352944294ab92ba0f2a0ab4719ac96630f)
(br 79
(k 7 10 0xbf131424daa117297196868a5334af5088568852a2c7d5c944528cd2f931494cd12b09398d125435a855e75071284953984bab4a1668a157a6441e6e4252e505e21ec2b54a92972a32de737d898c2492a95a73b)
(k 8 13 0x6992f1f4fd2f26292c3c4aafc4a92e9789787858e3ea3bec4aa4b0f479cc6584597d5a92a9487b341471f698e51cb3f7d82fa2e1e2131f43d2e5fae44dd42434b97885ccbc688faaf6991d5f8b91965ccc4288f2166711f5332587a4c668a12e4aa2e50a2bd094a8af1f6b9728cd10f98a94869a2851a255572e528884a82a13c4688af97b4c11aaf72bec285264b8a547946760e55b5f6b925e8e869cbcbf568b92142f97265a961f3119b0d25e11f535061f25948a123c519f49f87d2866243cd392a945192ecd1a24352a1975550abcea28c4a89539c241ccea255f668883d554286abc5688550b35326f)))
(k 8 12 0x1090bf3d92e14223ccb8792f0952c74498cb4692e32d42cd15e66a3291c346ba1e908879bc871594863e1b4a52ce1e7311e43c9e1208787cd41bd5b2515e1cc7b87c459a41c2227ba393b83a42d70754d67ecd13515e959c86f2560e145350954795f5992c9e1afb0a35c827cdaa528688d555a44caf23a21e26ad86865c3451a0e65a8445e8aaa8fb0eaa332e6ab9090d868a21c9f29441e426faa85f27e6f27cef86ab59af121223a89a2c7b28a8da1e4615b555754d49492c761e09f56a0ed70975683ad360eb915e4e4c12721ee77076bc344f85148c478deb392c25f6e5)))
(br 95
(br 122
(br 75
(k 6 9 0x1230b945a7c9321e8693f779ec3d887a1b0440d1749c81a4f294989bc0c2e63ea3bad3f4f89aab493c3445a350ee913e1668721e1ed0e9f9a92786a06fd)
(k 8 15 0x17c7b9aa7c3dbbc9aa9277952495355264e29f496bacc2ac4ca6a7b548439edde21c43a9b091f498a4a8e84ed047b9aa65660853d982ef10e1f4f6a92dc3c1de86a14a3aa4f1438a93c62e13e89898a65372599c4c8f12a496899dc2b46f27cbf179f827e9a2a456a7c992acbe534992599c5485d48cbe7707924c9f2fc5c60aba465311d3490f7354295278a1e1e8b24e43d0e21c9292b273391b50c4399dae24e470ab9399c47926d71ae5353524a53e6afd87a1d83030a922d326585a92b2735cef60abc7492724e474df0328e419093dbbc569358d9d29f3389aba443e067791c575df2325e4b68e9f28e93c350e24f0d1498490f49d32b318226e8374c0daeeb))
(k 7 13 0x9f11187a3675875c452eef2230312225d7227dd6f10d769a4e43dde81c948d8d73bd03929197884fb5dd2b510e3c49734d1b40c789257dc9d2248c973055e2bc60b4d036b89189749de29918235dd2b575c344fd3e59952818d3898b325612578e9424b91a713152af3b8a91666714192973031565490d4aabe4e214ad434952bc4f92ab94b834c42c3e129f0af93c34929255cc0d0efd))
(br 107
(k 8 11 0xd32d51b2325a9a70d04fc6e3a475a6e500f66da6a7d6a13eb5868973053723a16ac12ce4b0f14a4b83d90ed159b4dcb030b32d45ab463a3459a15669b444b91e579074fad61a21e21a9b5ab0413ead26ae984ae41d3378492d34e0ed172bac334e587843532cd10d72b055e43483b95a6fb0b3209065788da52a92369f4c8972829ac3c4ba7d5a46d0f21ee516a87c0c4352a43d2d72abc968998e84c8df0f4bacd82f5)
(br 87
(k 8 13 0x10721ae904b9d6e928c7ea4a7dc1dcab914613969c1dfa1de3bc72cddd6a33a47590d1064592647c75ca435d3075ab447792b43449d564ab45fa0eea949c8dbbdea3a487bd443bbd4a1a2fd83b2c3d43ee4e83ad61a3f4f5232919277dc352a3d48cc35de2ac2d5eb2d08b7ac3c13e4efb21a7a90f74a6c86a1e20e6f4b8f55a90720e49c9df69572b04869461729f435e21254fa64cb7a8f52e49aa84a92470d09299c92a1e46d17e843c8d2528c43b2dde09f78c84ef344788266aa757dc360ecd)
(k 8 15 0x1ca395fa0fb8fa1c7ea1a6f66843c348ba5a536421d26f45e3ae5698e50e54dbd4cd0e97e88ea6a5f524957a87aab41ce12fd66ace1e970e5758b37e8f51427a9a25cbf5250d188867928a13d4b9344344cf257eaad9a10aeb3f475ad5a61354de3af10ab10974d34428ea26d573133bf42accef565828c2ac97968ab25e82ad265ea28ca12b456ae5e2cd0eb5ab4c295eacb8b8eb1e275b3451b2e0e9f0f54350e509e2394f54b833a2e8390ea111b8ba0e272a321ead26b1b43bc4849394fd095189f9be0e97668519d6e510956890badca86887a1c87a5deac15590923221e6e78878c74cd3d4cf1b09bcc4a53b878b34f53387acdca3c64f143c0c26c78a7d9a19a5a99e3a1364796c8b85aa6e9a677ac3d96ef))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [] [115, 127, 121] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
