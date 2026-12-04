import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2`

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

def rootR110 : Nat := 0x2000000000000000000000000085000000000000000000000000000
def rootB110 : Nat := 0x2002000000000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 < x.val ∧ x.val < 110) ∨ x.val ∈ ([121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 97
(br 126
(br 145
(br 76
(br 114
(k 5 8 0x52c2c5072b12a5195efb15e2b881cbcaf35897b1e3e22d9eb316e4f463c054a5190d3fd629b)
(br 124
(k 6 10 0x29cb31365f852a84b12fccd9599c6f98e0cd5b94adf9587f31d361bf3d25683b346689d6fafd16830b352a44a58af668cd4c4aabfd6241c3fa6d4616238ca5411364596651cc57e75)
(br 134
(k 5 9 0x116834ad645650648a631106392a7f274a3a7e8b41850d75514c4eb290a331602888cd94ab2c9)
(k 7 12 0x18b072fc1fd4e812367f87fa6cbf4589b2fc7fa9cda26c4899280a9d03030a747e561bf2b0a795c3c2bcbf22b2442531b8aba75949010ea6d4e90314e43c3c95b7d022bd0f71acc7d9c62632b3a50623e7b0c9a79c6870e33da572f3a566262cd22ae91c667acc576625193166a9536c7236958f64d83ed8e95d04ea21e6fcacc7418e3131296221fcafa0b1e0295))))
(br 103
(k 7 11 0x752066a20622950b311a429d2c74dae42fdca4087514e819a848a54e5206229d0c74a9093a501409ca27aacc5c7dc0c59936c7136e58884194e19d663ba448109b1de373118f019aa942fd162ed2a2fcfb818bb13643cbb4a9c45d94ea3868910ce6fa2d6628cb31161c53abf26251a6dcab1)
(br 139
(k 7 11 0x2c4bf039afce241d8210f43a0494a6aa09d5663ec488775dd3c729075dd645da574558a5422c835886b2567da0d5e1d4b15987f1628b21423656df5fa7437c58aed060b13bb7cb31bf074584a9d44aa355e1be579ac8f95efb43a846f8df1be33aed0637d1610667579451bf1f3ecfea51223f85da1c3fa0458902956091b1fc8dc3c8493d8daed0aa7)
(br 148
(br 74
(k 6 9 0xaf18243cbb50a3453a3e4f5c6838af2c5762c48d72a1c14b9899b35b88bedbcbf424cda8857aed2bb087b28eba75)
(k 7 10 0x53982588c739572a310218e8d08728dca21ca7ba4a35da05722ec3ba8c5b9468b0fa3fceaf92cc338fe5194f5db95629b14643d0e21d621ec2158e876483366a553142ec66c3d2bb2a15022151509b38d9a23e8374b1d1a21a63a8c31d36305674b17621a7d63966e93aa84518bf458a328ab116238afdf220c51a6d8e2fc87a04879beb11d5664f420536a3256419664dac43887f19c7158afdca9d))
(br 67
(br 184
(k 7 12 0x3b91629efb81871304a1639ca2cc53942530b94d942711426714e8fa8d033513a2073d4089fbec98b1d0d13ae546c4427aaf38922144914e8c51d542f913a2a90d8a8a08e34366b4f21a71cc4ea122531c52a1473172ac4396362327da0f03146e54088c9f7033953a274accd61a26c8fa858ec9)
(k 7 13 0x1225da1e728e5a8a6280898c3c71b0491404e5ac8bb21f5117672d044a93b5940503350c55c90d4893a14f0d40c811752a2bc9b28c9d72c444644ed05451f735818a126a9b6389fa8b655644ecd61a274a372b245399a4a851a9d3a2829eb2542f9))
(k 7 11 0x41d0d07198f15a090d21ae914b019ad3c2756e256952fd5e41ce313abf45907045a4592bf51824592a32841c4674594628c6781ac483a32a54dbfc2565a14657a544a99a74a6c74ace83090a3146a17c8e331c3fd36718879fe9b6396cdf1c6b3528419164dbfd0d16645b8d6331))))))
(br 134
(br 154
(br 88
(k 6 11 0x2bd2740cb0c6ca1a36748a19d5fe21e8b08b336aa5ca5c3a9fc4aabe567111a4e9272369143d2a15e45b34b0a4445cc4ea8f1f64d8ee23c772067fa6ceaa3)
(br 80
(k 6 10 0x8d0cd21d924bca33a51a3a45db34a340954146459773115e51976439be554689d1465d955029508f26c772cd2217651c6e6275)
(k 7 11 0x710e2752226912b23ebb55a04558ab156814a85faacea9117e5788da2d4617eaf07da3645d7cca2fceaa348b244ac74a6d021dd2b2ac439d29b2fd1ab90b329e0211e5388f9ed56690cf20693aacf66fa052a0fb49e02489ec7da3d0e236915f8809647111a2fcea91205469d)))
(br 148
(br 125
(k 6 11 0x50aec31caf8b9079f8999388fa58d7394bb97a1c1a45da045d95e71629429512f5089d6b9ca28ea13a88d2743a8aaa164a8c5d9464e95e49ca74adcab1)
(k 7 13 0x49c58a8eb19d48faec509630f1397f92f29c5f1bc7f31c33672afb1898afc50ba44595e50b35be2c4cd878e9334b19fc66abc454e5589d266a5c5f8af102a166b7c3249d5b9be8b9f8cd2e4878b164a23634c41735d629ca0eaa12c4cd1cab9b2bfe972b))
(br 136
(k 6 9 0xbf335434fc264b17289117e99629551752b2d25e2c5ca25e66a658b392564fe360459a5569524481a369962846ac5cb31)
(k 7 11 0xa1c64eb2b4bc879763edca8bd644e65628b494e49cab2b110e2b3454cc065e237494e49cdc4588992455f598bb242ee3e2ee4e2445f9c7451465f9632504ad15632d4c6362846489d2856e6317e25caf1fd62751beab28a9c8cd516a298a64274df114c62c5313a971545314cd1ca2c5e56f9))))
(br 156
(br 114
(k 6 9 0x40c4142c8e298ac5ff2b0a52e60b192862e49d202a56b92f0af29e86b1958a51054e9c44c94b011724f51eb17dc5c31c52aed339790e2e4fb5184bcad631f)
(br 124
(k 6 9 0x1fe4ec7c459770720f0313383a3ee31175093a45d4a2527fc3d1128b17589292ac8790f53bfd9a15f1743e0b2b)
(br 129
(k 7 10 0x4bc59c9c5d8ff2b0fb2ce4e26d079785c943052c6566723223288bfe57511666b9367da561364154f2b7f85187733bed2b55cfc58545599ae8385089b58bfe568b136414b15992520b196ba0e25e9ec5df613659ac429cd77fc16569d)
(k 7 12 0x41ca7852a6adfa29af2b1111be4b93a57cbce924e4d4a547dbe38e1eb105cca4e387c16560b12764e2748899e7e9708f8babdf6b325e66a0a8f917174e911f2acaf4c94a2948bb2542cd1724453a12671c3d1750c165613a66c4496888a8d3b1f11a4c94a4e8670d6af508a514a6547c5df6c7))))
(br 57
(br 149
(br 130
(br 89
(k 4 6 0x8192987a9cb191187b8c52d456387b87a4f1f)
(k 7 11 0x9912ac127a14c679a87d2568ab10915589124d621f45ba0d32292506669e9dd4a0fb51582af22248a942bd322454560ac52a2bcf91766395f490af8dd04558c74995e2f50d8c22ca2a227fa5c7f89719e9e3943fa568a9358899bfcaaa8b1f559294d44aa4f3d1ca4ad155e71282888bf45881d3d4549df224494ac45f94f41165a0a6aaac45ca069388f73507134cf41c4d258d152a9d))
(br 148
(k 7 10 0x12eb90754b87d1ca7149ac43956245d113fd568d15e324df5b9623e4c93954e3243ea631159a647c98e3fd35388ff10245d1a3acd5be335924d51543d66a10df14e59d2cf22e46b20c6facd624cc7c9cb1b0729c6374b0b1a2b7d7e9d20e35d318793d57438a3622575450b172a34ae9d5fe46c5162e8794b8d9c48d9458bb0457e36879ee6a95)
(br 139
(k 6 10 0x4f5155145167af909d498e50df99d15920b3339d2af1fc4a966df52d049e8589924eb9497a9e6fa96831111547d8e22b638d93db09414068b35)
(br 136
(k 6 9 0x29c9d2fccd0813fe6a46a545fa4e5447c89d5452b534d63e18e6fd9caaa6b1f7faac2cd8e1be8192b3d7f88f9ff3d2034116e5894e2c4a74acc476255ae99)
(k 7 11 0xa49193a919589154ccbc254b18784c956772fe36f90bf37c81a4e1dc81a892aff8c8a12c43ba945094e6ba64559322bcea2bc7f52a545fa745094e5fb2637410a12c5c638e2a1ee3e284a78d97246c539670f13a589671fb885895e4ea544b92657a848faccea1dca71d2bf35c5fc54939016f8958dc7d5735)))))
(br 125
(k 7 12 0x4bc4bd29718b1a031f9ac9c6094184a0a4a511101b1cd63ec7135afa4e3250197c0c4144c94a4ed064e23c828ef5f4be362c4810a59ec15358fb9481ac626a8f4be961fe4e47c939298dd24ee25b53052993493951f4b50ec25045dd160e23e5ccd450511b7cb4648b1728952857729a78979ae72c0c7291f4b11e2ed4327296a9c6e7b17)
(br 141
(k 6 9 0x4bd571537294c5f8a4a96771194797f5372c7c35cc98b945505f30714e839074a894c1cbf7c8a3146529628f29c55a2ebf72d0c82976e3)
(k 7 11 0x6b1432fe026baac6b94e47cd7253074aaec6b857aee0e8b0bb1ae255773d0ab5d9de3e2aa6ba1e8b0a52c4a18b8a194aee0ef917e45dae17717a188b8d74b0a72e5464aaee3ee518e41d163e576e310f3d9311929ac5d2727aa5cbd664552545c99a2c93aad7e49d33262929254d62f4b6b835ccc53cbe0f03))))
(br 46
(br 124
(k 7 10 0x11729cd7146479ff1f0f643d165dc1c2ec5dc1e4b0323e93850c7d76e316250a0e4c8b32c62ea2829e1f5f045d8c7137e22997f9c72b286142bb8f8b1294a109966a0aa7958a12c4cd4160e2ed05718af29c952649aa4a98ac57f1b)
(br 114
(k 7 10 0x6bc3c4797e2ae331710544485519771f1055c90563859b1cb98789ad8463d04a0d162e13255c45ff2b1358ba22988b1928ab8c85894eff2e45f966ab95c0c294b9938a8c163e16321d5629e95a558e2943fac51f418bbec2ae626289928e3e2c4a31631f4785f1dc529628f7d8ab0fa5ca8ca0a62a56b9054d51124a95d053153851b248f8a09fc8b98ac57f1b)
(br 129
(k 7 13 0x7b22ebb2629784164a988b99ac3cc9a7acc80992bf11e7f9054448bcd5728db5c2ee5e2ed1ba0c1c8a93f928a2cbca7ac7358b87f23e4e49435cef6141c509af3d8dbec0df4ac6464c6e8222cc73fc315022fd2aab888a50eaa12cc6f97eab9a82fd5650d8c7108aa8a9363ace0b2b)
(br 99
(k 7 10 0x4649ac7c648a54465a32453e2e264a5a4d05059385c94f50aec45d4b019abec46e82888a121e80d7e6a82b8c9791b14b17a0899156958882354252c5c37d2aab9a91112b4109320e82a126a71292a091fa2ace0b2b)
(k 7 11 0x10f46c752ac1fe366fd0446cfe4595e37d57110284bebb282889fc8aabec62ace305052b5d1e83a5617f2b2830714ad78d8fb286809ae2edf637e56ab26a2ec3fcac1fd4ad7a092b88c6d2a50437d77352566f95918a4ad06223ed2b9aaac8d8c94b911325355da9c4d6223eeb220e7dd8c6fcae82b140c5c52c64abdf6117a2a5cdf1beab1112929aa23054b9356fae48791193b8e56b3)))))
(br 167
(br 24
(br 129
(k 6 11 0x4466224e4ab30a32e5ae5393149d2f599ec4954a4ccb15fa0e4c5668b24a2e5ae53aec8a89323e2e93bec8ca4a22b2f495329b0673a9320a145936ff0a0a2282a4d664db1ca2415732b)
(k 7 10 0x5dc7c5dc1c3b976e511643d8e31d76e30a37288305793a3c3baee2e192af0f6284a52751e23d471f04c94a5347c5d8efb12631caf418af14ac7258c74d895204589d5763fd162cc59b7c37d66af0a1949c6bb12958a0a7fa2e8b09ba59d2294a4a860a0ee33a859ac72882358e6f977291771709363c15732b))
(br 149
(k 7 10 0x3e47fac48cae2a0a943e5c64d58e43c4ac65fe7522a5046f9c663cc6229912a31c5db949588a2a2cc9b29c9516e6f8ceb10a16392acd87ca422c83578972153a5c849916b320d8f1708b589c65c88b0a5284cec71c6afb183392eb912ee30755093252b1d6628a971063dc9c0b26717d2699c0d3b05)
(k 7 10 0x1771f0cd459770710f45976e521e41c5dc7df23350547d8ee303acc437d2725598d721ea726297a4eb33d8d713abf1352964a8f2cd1614e2c53519f113bae5761018acbca0a6a82c953703057b1e4e0b997c0e222644cc14750a382b943960a4c53588b1e3e26a8f1ca9712a23dcaaf172bb053439064b53547b1e2efb)))
(br 178
(k 7 11 0x1766691e19b0f718bb0cda4a6a82c9df6c707197f278d85d99b1b83be48d8a52929ec6df6e522a5d94b454bb0676290f1f71163b36c60c766c6e8a166b133455afca096e88c164e1ae29e1e172c788d2c274ab629422757f2718e45b3488a32df7fcac4d6368aa0e1af1b9e8d749e321af331332f1f727928b958c59c9c4e94a232754d94e3a4c555bfc204911c5562760a4cd165703)
(br 149
(k 7 12 0x9797f1150505236459761be771f6295d24a5425f0938da52639c66766d8caead25045f95f35b0c9c968c537d5d948c520666a32752943d8c72bd264593b05a0951444122b9749af1b13635b7e6aff22e7c89d264a5a08c737c46d7e6f9fe83a2c6f99aaf0cd6395e1adbe8d9481adbf179a81dd425999c4c92641b1c285fe454cd5fa2c66abe0b45)
(k 7 12 0x2020ce51d6dcabf13d4662ed710146472c957e24f3d4648ba4f256bc0c3957e4f4e540daf1b21e8db8c4d5251cb3d8d8519bc948e3a0a6aaf0a0c95493b9414a535b09414a5359e852b1d3571a3e4e4444a5465d9dc9b206205762048f72cf65efb1165667aa28496b32f8193d4b462ca45dc95f307)))))))))
(br 91
(br 130
(br 149
(br 78
(k 7 12 0x297254e527b29f4869af59296485416693343eb246e8a2fe4e6313643dae574850e288b357e8b0889cca709e9387a4eb305947dc623f4b4ccd60d6935082735949c3d27598284ce931ad36c70a78d8b990843d66998089b2e5625546bce4b9514e2264a556622e5)
(br 89
(k 5 10 0x17229ce70f0a742926eb04d8d68523e8321e935090f4cb1c499c60baa12e4b18fa5c8b)
(br 144
(k 6 10 0x26c45a342254ec111a25d36b90688ee45a4cfa26cea38c395267328b0d46ac48fa6e4cd1f8d97247d8ea513f5d92946d4538df246ce321e8f9cda247d8ea1)
(br 56
(k 6 9 0xa2873a599a9cac458a5c4b93963a6c22e1a4a501585f252d2733493d15a24754572a6438c579cdf2075a5ca545236999c61b47319d2635ce58ea1)
(k 7 11 0x2c4a128b1b2bc38d42f915e2be66132af304e62e29326e36d116223aff4344dc6d3225d72e5087ac4a1949c6264a52c4a18d88fa65450837fa94a297e4dac447d2eb97291b2bc971fe2fe369317e7f47c2be36e36883e8ee4da9443d1f22d064da64878938d8939ca858f630d14988da4ce608d8da9ca5236395d6993f8e513244942d1578a5264a126d8e3fcbf4fcaf17e57a4c225321af39529fd1737)))))
(br 141
(k 7 11 0x9910aa18e8996b8b123aa2a857617e6bcfc8e9af3745c34899c626c99294a2a863a2869fc1e1e11f3ba94b128aa15dbe41d572468af305422929e88b23e825d4954a44ce310da8a821de92754c8a787b44668d18e8934d897ab70d89a3e10aa114a5c943392edc6c721a27f5b6b853cfe8613abf0e65053a1cc8b4ca3c9b07f3b88d0de851fe7ea79b8a314e478853ba9463a746885b3ba663ee5)
(br 117
(k 5 8 0x5dc1e7e1ff3745c342761a87acc4751549e6e4dd0f5380875b47c9d6625e93a757ee5)
(k 7 12 0x23ebb04053b1f0f645977071768fb8df22026b1fe879ec22b0120e0e8b6884e8529431d404d65dc7c5db8d8e0d6444bf45cdd0f0775198e5dc7dcb331274ce02878c10da9b15960a2e721ec9b22c99a4f011670f6889d26497a845095f5193a578f72708b9cc3e1a2b61ee020654ca8c9d6bc9c6395e3d9173304da973994c3df313))))
(br 76
(br 124
(k 7 11 0x3942fe4e6f8d713a57c06262bcdf9991f05fc9546d7a59ac4450f6ba0e41c9fa966fafe460ee419af3308335e730f89a2c3fd4644d8e6fa1e9b10f4b95e19a836f90f0a787b34e614b1ccff27111339caaf0ce41b7cd64d87f9ae86cfc3b906629af3322286b7c348fe6bc3d172b0cd83a568984ad9a9b38c475fe87c4c4c56a62afcce26ca32c5cb1b)
(br 128
(k 7 10 0x2cd331ca2bda259c9cdf1be48c3cc4d8e9b23a87a0e574d11376fa730d898c7394732b339166436264357f1591a2c2fe1a1672f72bac22aa2a05be2747387840c4ce963844e5aa523a93d142ce3b15688af0d69d1456fa1e8b8688acbdcb2b)
(k 7 15 0x39419a8e9d5d668c1c22e2610711958a34ac8ac4ce94d887a3aa510b5508b19c759ca1e4f471a0e9bcfe3b1568896a73711173112b22d06454c56488b6b835cd74b0856f98e51a6c9ca468b21f2b20e5fbaceb291926bc44544e34ae7e57a124ac5fc8d16107a8a22cd2fdd71d8689b25e7d2831f11b8fc2428cb194c344acd1a48a19ae7a29c8da6d46257510d6d197c748f8b195c45caff)))
(br 148
(br 124
(k 7 9 0x10a6110f2ed3651146812c20b3212889097e692daa2945a8944e25950f35c4d892c6d7ee540a745a90746d0a18a7107fc7686852128da2725408276272522651a14a2a111341cca2ec50ce56a23e98c6dca44e4ab1)
(br 127
(k 7 12 0x296a30b54d92b50b7c50bac6f93fad8b0b24d743e969589fcadd68113a1c4815a874a727558a2c5c93a1d32b50886a14435bea110d4290d3aa74a1a5643626c94db1c10a9b5c94227e1f5171522a7558b4446895c453a3044dc448ad842354e4ecbd3d3c8459d686a3646ceb22e229d5f8a1d2c50d7eeb46d461833125697ac29cc343488d98c4562e5)
(k 5 9 0x2ccc70b53890b0d046d3ae55fbac7493f43c5f89d669624544751ac52aa7590bae1a285a307)))
(br 58
(br 127
(k 7 11 0x4e498b951912b396864ae5e74c348488fa24a126e2a2631572896a637524e96d84b8ce61ac92625091f4ad8e4548acbda2ed2128a858c55a213158c55cb41137689ca544a8a82852a24ae837530495ba50214339226958e94db1c9c91360b4426d465fb96e31d)
(k 6 9 0xb32264752f869135984dc6d8eed14a8e8eb32450a5eed0e2408a3484e950c761a22b1368c1c60a2a31c95c365e0ba39546899d2a5a0871accd124f0d095ba54228ca160b1e3b01))
(br 49
(br 175
(k 7 11 0x2021430d395fec917e3ae0e2d60210ab9146b5085a1a36a1146c13a5fe21aa164c748d838ad4858698e3ac28e36d183871284c708550b45feed1438ea1e1ad5b2ee3e24f5b20ebb71887a6c5aa5c83a1a7f95e87a848393d4b53987a1a92a76562674315e276662764f2589837cf266946b50811f53647ac451925899456689b90832a3d629d24298a3a9c98a2048fa288926c8f9292144ca342a8636f9)
(br 124
(k 6 9 0x1131624e9431b1ca25d07629c47290f1431362858c6cff1370f5ace41e44b8ff51a256a4ac19b3343e7ac53953b11087ad5365191f13671c6c288ed38cad3a44d0743c90a62a28ff8ec6d4285)
(k 7 11 0x41c434d1838b525a99a7603112024dd3f1424bcae0f1d10d5a9132cd0d4284ad1ba28a18a90ad183bb47289cc4c9cc34e5a9871284c7142d11a341768c52d4e510a26cc9448e54e9143953a50cc7395371cb334ad0365888c7142d1085395725a8e950a063aff)))
(k 7 12 0x68c1d010c743472a4295a96035921a7289b4348db94639cb6564bfc689ca395fe3fc74c054b410774be1a1371b6388b236d183895a2c74b1c95a1e2c672d17fbb446e8a47c276427fa1b2b44ca28958bba1a6e5a98c6eea47d0d2273122683c84556624c68b1b4285093b1f09b5ac3c5199a22ca29f5631b9c85156298a131b1168dc1c42696998af2764e504c98dc4e4af9))))))
(br 98
(br 116
(br 129
(k 7 10 0x2050114e4845ac048cdc4ea4e445c062e40422e028d0ce53d7611e6780a055735095976818c826cce3ed7735908234a53394f23cbf45cd602bd12b1bf474fd36539018b85999d322fc5f9473f99c19c8b9ac049fa9ebb55c443882fd17119597626e4dcee47a94a70df3991e5cacd2305)
(br 128
(k 6 11 0x2ec9749cdf2d4ab20aaf15640a3b2112e5396a1bea54588f578af55c5c9395e257136facc19c205572d4b84795733458ab5d84e62eab11d4694b373fd5ebd)
(k 7 11 0x57c4495a3623aaf295171708194a22555455288b8ec845d8df15e45c6e3a22c5ca5caf0a58d94540aee42bd08f48899a3d1b5291b558578af55cad2a49c5797645aa33314b1b5e808f48ce5be4ae4f1359c148296a5583596337d07115784b95f2b11b98c757aff03fd8d2e0fe4b8971fd762371157cac578ab252af9586694b115dc852a127979054467e9714a48abd6646c90a5c95abc2068a82aed7afb)))
(br 111
(br 129
(k 7 12 0xa5126236a5458d7130a54992f07202459d68d91d8391d404254bd9991d406967b10152a2c8ec6e268f132bf0a510a818e88eae4c623280cd45ca731d3a86696b114753212aa582a6c2044de02869d66a23c81244a3c644b86b48c357a24a811021d5230d2e444e1a998e8102679b89186a662243537274868939ba460ab3)
(br 130
(k 6 8 0x46c9b8a58995b8dc5c46d1e4e91b90a545d91b1769557c344a9762668f48847d448dd052152af44c92222d1e43c116699ace53a26487a749ca461a1233913b2743dd6b3)
(k 7 10 0x40a3317484bd050b3521949512be3b0d0af2662244c8e8266a2cd3aad4af868a8abd7aff15e1feaf3a88b4c8a514a819084751140932b508b8987595abe1a2bc5789d2bcd74b0a54b95f2b102bb2724553995a2e2e2224cafc889329b0ea8e94a4cbac3aa2e8e88126a9d888732754a23aa2a050d4ccad6701)))
(br 131
(br 129
(k 6 10 0x5289b40c74f905dc74f95094e631374e5257c93f22690ce63a751264b840c754e24c97388f94751f1708ebe5115a90112e4593b115289110daca3ac953a6425c80a3d4a2423daed4ebd)
(br 124
(k 7 11 0x4ac339aefb1c68b28a8f93d7f9214f505514f622666ad49f92547a95173311e5f88e9928f2fce62fccd284a533c6c4b87353a36256674d8b5295170f13922e66286362744ae82286731b1053992e18cbd4167266cccf63ed1b4cc7da56516669712acd12e23c875093b3938abc0cd94ccc99a3646ce33f2f842a9c565c656666978f8718793346c509294f490a53454a9c55ebb)
(br 94
(k 5 8 0x80ce5165d91925b014852ea52424b92121576a721a244e24051eaf)
(k 7 11 0x87a5b1122294c5457a368792e5da2b0508564a82948bb176af888bb1c60a15e3ac75114a438d5e52c151721053c75d625aa2a5ca75d847abc64bac4450abb4a888ad482a2247abc47a95171703aca5f645a1e4163606b95a367123695a2d5e4bc25c8594cfc94abd055d8bf0bb40b34468eb210971dc8b5094e2457e102a72be431d27e122af9cc15d70d))))
(br 136
(br 76
(br 129
(k 6 10 0x772544eacc5451b11b5fa054e59a445fa1a22d2ac920a4a87f25c8b5288b5ab5c335f24f5022fc815584797f375999c23aaccad4e2b26b5992a4e44dcfeab25e47ace26e5)
(k 7 10 0x22a968c935e367f22c45a0a12b1b7dc5c43e021033f7dacc3fcfb4b87faac80ace4e3ee370d226998b32ae4e8791d12aa709789aadfee50ab89a7e1573d0be47a2e6619ce519aa52cc92a3aab9392b8784aeaa6697e6715589b9636f9))
(br 71
(k 7 11 0x11b9491355b94868bf2ac2355e4593355c4dca296af2ac99a2e2f01099a2d1b8b86bc6e1b051172ae4e8791712a66aae662bd1723a225caab8dbe499a6e39452a2d1b8b90f14a9114ad7828bf11a67117011124a88b26e7f5fb955703)
(br 61
(k 7 9 0x256ab24f0d15e43636fb24e8d9278685796b2917e46d3389aadcaff24e22c9d2ce5625efb1671f909272a31b86c149991f13b2723f1b43889a3f210978f9ff330af528b34ec9c57913335fe8f97f1b55be453c8986795bfd560b3339225dcbc6bbfe0b03)
(k 7 9 0x24e8daac50d570d08dafd1355b942067e255215d853956952730d8dbec2d4b329e2e2cc87ad4a7438fb47c9391d8d9fc99a4e8dbfd56f9046d4f1516646d4e4ecf62e29c9b833b367e7f1137289b33bfc8e92523a92ccd370d33172afd5703))))
(br 141
(br 76
(k 6 10 0x254e52f4475caff013d4e5fcad138ec0c262a7648cd2a3132fe3b0d0e335d4a3fd1d35c91818938692a122a55ec14334ab2261fe7766ad422d6abf3a92b18c8b0eecd14b0516abf338ab44dcaf9)
(k 7 12 0x2ae2ae50e535ca8a2a8cc4e6a44e3b0311d35e829c89cc4c6b8a548cde065448e8759ca8491868579c438d5e52a457b050e54a912528b5296621cb414c4a22aca52d50238cab3891f1c71314a4e63b0550be450453af62a86931464c9121958a117eab89c76061568eb94475565453153af5fe19a8ea627f9d4988c63b9449d11e43a8447cee4d91e475feab28a4ae3a66a9df285))
(br 146
(k 7 9 0x1170af5e9672721a8bbac285170f0e52be4ef921e6b891285160a548c14f94e9350e259c7414a8b508a526e5148c16a24d4489031d262f972c0c435d621eb31224e9170d14abd829331564e91372c9df209d97c34458bfa8c7422d4233459a4c3b97aa5a8c144797e22c9d6b91d33be44bec21571da8b960699)
(k 6 9 0x39accff05ecc607151312865249df65853181c348692a21a91598a50e352a457b0516645d03408969fd2a8688ebfc758fe4bcb495a0687a2e5999d7a12e75d05cb01)))))))
(br 77
(br 129
(br 76
(br 168
(k 7 10 0x46c4be2691c043265e4f63620f4591c2441e470d0d79e8518d6a59cc444350921b5991a8235d0f396232525e495a2434e51ac3594e46d0d3fa8e731d21a3ed13127378d8339231117eff23a48a4e5e43c5e9a2a50ca63a4e4b05)
(k 6 10 0x1054550d20a8695906758a4cc98a8c984cbc9b90d12705a490526f15a0a731b0ff358fe839418d90197a731d0ae17e9135cd63f86b8cf413454a47541649090e568c743398f050c94763672d052725))
(br 111
(br 73
(k 6 9 0x8189a6e7f27292a3a7706d589214951d5999c24a9d59892b1c772554a23c47acc775a9d45890f4056a87033acd3a26e868b1929b5224950d87a3b05)
(br 63
(k 6 9 0x64cbc8795f8d89a9d50557c4094a2e4eb1da5c4c5589cc8486a13250b13247f1baf9011d4db37162528e91d2b12d486ae4ea294cd13a811b5572b)
(k 7 10 0x4e4e9338b50da95a0eb13192b1b44b8cf5f2429899a2e4a5235d245562433a92b23c669d280a3a5f0a1959624dd2b1b59a6755d1cb3a269f8a88c984dee6e4849c993250db3727264a031317e89c76962e42d4513b8cf5f2829a9fe0ceb98e9d423b5f33aae566b)))
(br 116
(br 130
(k 5 7 0x9fc944e6260ff3f6bc6c44cce2c6b1285225dcbc2ecbe3f8f61627f3888acd4638717fd7ccf2b)
(br 94
(k 6 10 0x1070a5516425164b2b0d64bcfe0ce6b21a909fe564d49ca42a8a130da39d48689ac65fe2d48b26aa39fe36d710d958c74346d41e464ac3ee7e6f8d863c85254365ebb26a959132130d9790d31e4701)
(k 7 12 0x928b32048dc842e51b90a4a750b333aae82a512f86a2a10236d064ab1086a428a9d65e4848714795aac929d6a24943fa827fcac1fd224952133925485772fafbb4a3a7e2473d53c5469e83a032f4fd0e40433cad571125e35d01a794f2373f1154667e632369585be268fa3a7e31c8fa79197f9d6e217680cbd1346c19e8e5d98c434ff9592b8d87f2365c99c52c062675af92b4fd1b11a528fe4899d5735)))
(br 131
(k 7 12 0x273450b19ca23151422fd7285086b24ed9792146515496821425ac345fa8290ae63a48d1d05cafd0b4114658ce6e2750752fd194945fa7f1ba082e4cf378890f91867102c921abb97a1c5d85c99e1e2e45caecbe28c6499d7e14b4123692bb4f925e9cc751f5f14114b1d2b840afc8f3585f23e8e5d90d2731d28297c86da11e6bc6d1d48e32bd)
(br 136
(k 7 14 0x7b17ea328e9ba3c5c9233249d2d4b9ab86bafd3f8d90f1f6bb3265e2ec4050235d167f5190f53c8789d8089564cbcf60b31b69e6743d1e870ce1ac957f8675f94f0d64abfcf619d1b4dd1eab09d27e97a15662ed16144692943953a529ec821fe7b23cdb05)
(br 141
(br 66
(k 6 12 0x2fcbc12bafbb505868769f35f415f6415ae2832516af93e9fc4e6bea39414166e414bd4765e8f2729891d46450c1656465056bbfc23298bfd7a82875246bd21a818e992bf)
(k 7 11 0x538ae6f21a294bd4d6621d4e53e9fc378ae4c50d1f4ff1327e2df0d425059787fafbec829057fb5c828ea5eafc9a8712bf25488a3cd5ca14b989c63a51e724d5392732f26a9cd1df651dae20aa53b5351093b68e3b5059ca366e8f))
(br 146
(k 7 11 0x11d324a72ecb794e5d91d2ee5e17a570faa72ec9abee7e6f116324e535d0260cea8297a1032f44c7299337af9fc0ff5f40838c743892240b957abf049ce51d26ae5a7951425054e4d726ae59b9512a31d97857e27354bc49c161e8f)
(k 6 11 0x1094550d22a9121abb22a454424ff0dafb24648ea1c44250238dd57b0120298a264350a1d5052f4e31d17a9b91672a7e13b2f908ff4fe3217a7f95c5e9fe269194f44e3b39))))))))
(br 141
(br 124
(br 111
(k 6 9 0x19a5f8b17f8b1948a8cc61f2b16266a0b3716d5156210db6cfd5349945678a15dc1c43a7e1627f9586754c338b13fcacda176871fca3a7e5f4a8cf162bb3185d9e5213358f43)
(br 93
(k 5 7 0xa133c9f83fb3e867da0ea317a66a0a33df63ed31af88741451a0a7f2630f33e8685)
(br 102
(k 6 9 0x2648f0754788b5f84a9d4458c6916783e9be7ea309167b1c3793757c94a8b474788b5f99c5392b0f)
(br 66
(k 7 11 0x4344dd132b9554c42bb3c8f518ff6f0b589a0a670ff23d466384314a4b3f905339f4a2a0a07124627394dd31478989d495a630f2461b510ce414871225aa54fe33c8f1fc3fcfd4609cbfd4b1319e47a8d8f43)
(k 7 10 0x2ac7f14b0516a4c9428713f4acfe07538a3d16b103bad4ce3ed0d1dcfe1628f14a994593544c96a6a9114ac926e9a93fa1c754611663a3c98a5623a959fc52b1e869923a2fd222fd92a3a58b51424c56a8714b0507f4c8911fc8b47ac4899454c43ab3c7f20effaf89faf46319ec7a1a8e7261)))))
(br 130
(br 134
(k 6 9 0x28a9ccbd371518ecfc3f9be2158e21576930bba2a72ed1519ba7f111a25891112339334bb37eb6514cd246a335)
(k 7 10 0x28cc7132519844c8995e9431510f6898ecd1d2bb242df14a1af214a921445ca07a7f454257433f8ce852ed7a2863e9fc8f2224cc545091e8514acd68a249ba562749aa84a4a422748d9aae42866a90a958e0ce8f17641ccee90bb33b5ca48ed3febe7d1465d8e32ecce4fcff435e8a1bfd3f0e258d7dcb39))
(br 127
(k 7 11 0x99216227f37ca58df2ad2a172df22a9989850cfb3a95d4610a4a49c9bf1d3aae5d2c70c24750a2451d4e4991194c6a685098c74ea215aee92d85acac4d6631d14542c64e2bd222308a52c6721f6998a9132fd0ad118e519134245f96295a2711308992c4a39c88f2642c5f61633989a8e2a07151ce50ae5)
(br 125
(k 7 11 0x8f4bc4843a9af0d396de770cd4e4df3f1464459a57dca4557a670bd4365e434e921a85678cf19f0d3942da6f51837c25d2bd9faec32546588b13b87709986cfc679323acad2a2949121a8a962756896f252429333f1159a91394d7dca7f0e93368e1d27faf8bb1d27f9f8ed4d476a229122274aed9ec7)
(k 6 10 0x143428bb74af437e86254b56bc84978df2166f0d22a37d2914b1d9089c96274bb42433f37dd31d86842ba4588cf74a2c215154e4ea488858ea8c252438eee967aed7b07)))))
(br 135
(k 7 11 0x10d454a4a969ca2b010c74986771c1431ce308b71a3e0b250a1b1e020b34cc04344b3a1c15c60a74a9632933ca1859b1cb93dc142cd056387f29cb50e2b17fa66571125238d7a21ae321b2b4b92321b2b05f918acc3656715d87cc4c86c8c868e24359f2b45c1c26b0125305598b386852a4c2960acf6384abfc2556a3fd2958be494aec808b17cb3e56df)
(br 111
(k 7 10 0x22295252f91720ee755a8775dc343c9194452a222b5749624642d5d30d9cbfc7fa028a8274919cc14889022729d9ac05660eab90ea52ce5152228e9324e496a569952c049aa1229673056390714a63a3b0190896ae45092305088a75662656b014261b13)
(br 131
(k 7 10 0x1f23fd025e8f9254bd2b94f2b1f23e51d4148590b8c66a42a3a2a21b5b71a2c459235e9294546f9fa8c42838c352a434e35e890c8c2e4e39092d86cbc5c8e2204b974840a1471869c61c51522a416a221653217dcfcbe10942c34a1c8410b292e6424252d86c8c204b90e257abcad9ebb)
(br 137
(br 99
(k 7 10 0x2952120a20ab923aa588a3c7ca0a33c96a12ab0793365a10ae59ca96222032d4265e9920251c82c751e28e1dcd60ea488e2bd2bce5fe4749cbe48aa229cc059ea328e829354845052f48d3596af60251d2f848750a380af5fee9)
(k 7 11 0x8f11f4f11e96bfc479cacf10d2f65a848cf90ba49c9158090190905405a24450502a8ae8b9cbfdca3250134509484849228e8f964c9423c8ea027f868cf90ba45e9f23f8bd3e59e3e4bd7fce42ba3aaf97e0ef397f82c6226367b9696a3))
(br 145
(k 7 11 0x7ca124065ec707dca4cf5d8214bb5ca1c254cd4bd4a99080a9532cf63c444550142497c3576202849fea12f484ae58ee904c8bb5ecfe1a8a82667e5fc45f21770d0815e9d321117154e41395ea1d9ec7808266525ec94e91323ec4cc057b2f24a4c97abf18ecf8488aa3a45602bd0bd8ea12e91ca5ece5fea3)
(k 7 11 0x8ea2223a88ba67e03d992a52e697113a58f2b20a335054c8479b40cecd5594a99888c91a238b9521454425059fc943f8999f98f1151831e2ae91fe5467e15d3f3fc3a521336c6cf63867d3ca8cfd771195880a7f1110d848409de4242511129a3922649af0d9fa8c8491108940c26420ea5ea122db2916d37af67ea386aee5efb))))))))
(br 140
(br 131
(br 117
(k 7 9 0x9d2ed2b0516223d4a29cb1295022ec2967ac94ac5ca2941474fa4dd1e16252d0511474d70314e41494a0a4a4eaa35c93a4b50f0eb39272a328a7158c342555e2449528a9ca354e44448bb51d5183ace56208b9ca3c92a3a7523a19a8f9cc5d4ad1)
(br 93
(k 5 9 0x12b051c71714f51523949218d9c6bd2470d19e506368692114ad74357303)
(br 141
(k 6 10 0x1051397693935e0b0d04890a8b5294e244df11e53ce55e24447923150b93a9233951af44152287a72d119e2f4a528e7508f89a44c935e8303)
(k 7 10 0x2f44e57b332669f93968a1aa321a28d7adf20a86886abc99a1aa35e8af43c28c4eabecf3368933819ec4a8df40d3a40d8233d1320242a7333139999bf5b5e89120a7691a38c8f434ea9512235a4623e66455c6bd5793338c8aa074709d23e66718d1436b73943d624850f48c43d0a43d1ee3105689395e88f8bccca2c0d4a8b))))
(br 129
(br 89
(k 7 12 0x11313a48c14b13950f048aae9f1d0950d29d47824d0ab92c49514f4fe0a27a7b67a74e3111560ab33d3c5c9573fb585390549d3cf64fd11475172f48ed7c9faaeae1574f51c19d5675cdd1ec10918285fd5c671168f58897254a706747d1d7a1234523d4ae9082a455625d7217e9125d7a24c97256a395151caa915890122267cac5ed1d2a095b3e6ab115644d9f111379cc153adf)
(br 83
(k 5 7 0x7b28d1b0a35d8a323dd63ddcc2feae9fa6e6b095669054e91b428bd415832b)
(br 95
(k 6 10 0x12222c936f8d747ac48ea3624472a162211f3310a4893a6b6f9d2ab19e4444c622e52cf1d13ad707549b247614f55e22ab46e2623a4764a1cb3f88d9c9aa0a8897a64cdcd6a3)
(k 7 11 0x1fec112edf0ff74a942c4cd20295889316086774aac25dd23a55637c8d9d2a51168da8c25485305fe67aacee15195bfccf146df35c4c22c48a02df19d567584e4ceab1055192552962eb35838a2c28ca57289ad7e8f1b0809cb112b91d53e664568e20438a8c9767aae268f11e4e9051ed1b1fee911633e368f5291b1f48dbfc8f11b52b3d46d7))))
(br 130
(br 141
(k 7 12 0x3b916bf1355251e3b98f1f38c29ce3868a4a268f14ae36385266e54e868f38ca75ece43a54a1d2a51d2b14982550abf55849afce35788fb0475a154f2b1d228ca58f9c625460af54ebb0a323ea53b89d22aa35f8c1538bd1d48b26eab29c48a229d10a4ea951ee511629c8b2088b122e523e92d7)
(br 117
(k 5 7 0xa32e46fa2e95a2c93a2e30656950a58888f60b949791e56dbe2944788f6089d6fd6e4eb3)
(br 137
(k 7 9 0x254bd34449b946888b72a8c3062a1477b9cb1c41895abcd623c63ba4a367c9c23d164057a14660c05a24e48b1d2ab6394f2bcc11562f49557ba65618e47a9423d5ec110a9c9114e516a372ccc5997a6382cd26adce516df)
(k 7 10 0x889beab2ec88cdc888c7748ab6fd6c3a51137d565dd0c18f0118288b954631cf620d1d22244583015585eaacb9222c75dc7ce3272999259382452a59a941c4b34b95e45ac5d249d33282aea8b1f3fd832b))))
(br 128
(k 7 11 0x394d131c5daf4282ab33d4a11347a457b390759cd3911e5190f227399ab953a24eb326693aac49cd68f24ea34a9131ca4a93949cd68f2267fa3e22cc767a8d4b1108f57946558599d63a12b97bfc5395e51c8d1d0a34692a21f1348cd57a31cb30bb538735994695648912748d1225591ae524e75a2e9588b044452a559664ad1318ea3649450832fd5659cd53adf)
(br 127
(k 7 12 0x11b55c444b94e57b044592e57ba44b95e55b7c2e4b17593f12b27093a56869fbae22254b17494315f2b6fc345184ac4d5e52874846a0d9b2b44d56c714e26a9143c50d63394784292b2913a23d4a4aaae222bc4aa9cab60b442268b06b5794f2b226ab6084ba4f2b74845c4c20d5e55cadbe4e52b1471f09151afc8f8af4d4e26fa3cd71ae87a9e36bd)
(k 6 9 0x236e50b360c745f92a8b8bf04f45e5e8f72966c918e2ed7a29cd71ae53a1486a3e362bcb927444e2a42af464976a0a8e21cbd91a55be254598bb90a95d2ed))))))
(br 70
(br 154
(br 116
(br 129
(k 6 12 0x10114f80a9c22cc1809724051e2949cac433aacee099b0556509d4529570144c4c28547339221e45099e02fb0a380afc518ce41515608a5458a78db5c4594a18f0522d4219d330ceff1fcdf2fd572b)
(k 7 11 0x31e2a93cac6ba5699a2a2f419d72c722e73130a515631d42b9958539dcbf4885894248d24539b5af1b035916bd89a569388fa570547482957119983bb1c959ae8eaf636ff0a32bd426088a9bf2b2fd16266ab0bf99a8c9588389abd7b0123649d3f20245656af0af95c6d2a40457c9d1b5e8ab2bc45521338cf57a858efb))
(br 96
(br 128
(k 6 8 0x71a843ad1e22cbd71abc8f9ae3ad1ea32868f9be45d0324e81c4d1f439272ecdf40cd61a281a3d46ab)
(k 7 11 0x1131571d0ab8f8bd6b8892862671c545c84dd1347b9557111ca9585c9566b0eea12228ea3e2608f5194315445af032366b887a0c6b252a11425cb5e562e4519ac5cb5ca112f50d11998a12e48f49d3c40cb988a24558690d3611c51e448c750850b1d7339898519561dd77332232b0ee4855144c6e3f05))
(br 111
(k 6 9 0x10628d7a5c9292ad430d44443488a3ca18990d286562230d5fc0c3b9131630f4791f15f13418915fc1452942117130a52bd2b2b4191740d1e4ac7f91e1165da2a94ee28c81a757f01)
(br 136
(br 81
(k 5 8 0x3ec3354e4797f031f72923e4ce2623cd72fdfe23cbf819f6ab11e6b847a94922fd163459b05)
(k 7 10 0x81a9caf1035395e871722bdf7290b9538a1a3f3317683528a72fc8957c14898d131e3e49c6898f1fb592747e0246df68188188935cb6a5206b9274958c7a19f6cd7faac40d4e57881a9caf43868a74af15efb948406970329ea5bee2e19ab121eb90f67da6e4ea94639caaf8288ec6d0326ee5066b4503339ca9720272abd568f))
(k 7 11 0x81c745e8ab2bc63a84b17d866ac444a8607150952c4fe579132fe070d1c68981cd627f6b9ca35c3b8c7b0bec2bec3139cc14758a744c75afe06435f634468a06cf2f6020e535e275148431c060a29cbf35c3354e3957e6bc14899ae1c57f030a6539423367a285514851268bee3611d38a02639015ea3c5ea9c22afb63a2480b4672a3)))))
(br 161
(br 130
(br 104
(k 6 10 0x11e7560aacff2719a49d334794e2233371a5c3d8a795c3c23cce2fc8e9ca8f398a52ac4793242a9cff1b11b8e819e7f1d5099aa3)
(br 94
(k 6 9 0x12744d0720241e671711f15e5fc9ea63ee7f5114f0f38c5461a46e921571d1bf29b391d0e258983299f9272731ba9894a7274ac474c0438d5e7130656ff)
(k 7 9 0x4fd1b2374520e41d015190d46c5faadbe20cfb2b22ee8b0760c84908e346e7a37cc12ee8b17242508e24c9d22ed59515832b0b17f89cbfc89a3f511fe75518ff2963623c48a9cbf2c444a56a588839abc7da56ab1464acfb57a549ca9e49d1bb0a3c55a722acff8ea2582e5)))
(br 114
(k 6 11 0x8323e87a9c97a3ca8acebf051b243ad4729868992a253cbf98a8c51b063a2a31d4a4988a7a597e31e269591d4aeceab88bfc8b84ccbd298489909911e7564a52a386bec242a35ea2301)
(br 134
(k 7 11 0x2657e588a35e8519d2ff14674bb58e124710bf2c64664a64e9b29d428da24ac579471d146bb5e8bb23c4e942df0a740839c7542a32ad145190f53887a9d7247542474fb3b63607b1ad4ea13444797e23d462ed0f53af61231c5cb453a8523684894c249492b41ca174a2255aa92f19276c848dcc6ea0715daf48d9be48cff51b268a95)
(k 7 12 0x68bfc68c1c3b5d2254bd83c8446d7a4e5a24acc1074a0e56c7182d17fc742aafb63819aff55a9421e1f556895d071c841fe7e57c6df61572b7fcf4264ab9582bd56fb90d552b111922ae2246cab76a528b91d13f8ed948e9235dd157a1d70f51488d549f8609473f59dd71d68864a3b452aa8ea24445f6d1222e363c24a28519be60b2488a8b2b0c9a2c5d2a22251a95a210fa9d557b01))))
(br 147
(br 136
(k 7 11 0x15ee545426257b950d7fca486a2b1712a72a06255463955e991034294a4a9132fcd723dca11f034540fe81cdd1ee50ff72a562fe07552491f4ad034559a4346892b0171aac4197e4ae1e0d1aec7d9a226e531d03436a305)
(br 116
(k 6 8 0x80c5e7a8ea948690d7690d94895bfd018ed542bcb17dc54224bfaa8c740d0da887fac4ea25457c354305)
(br 111
(k 5 6 0x8fa270918e8f8c745e270520a95a2f0123e2be26959215444ec057f0d)
(br 96
(k 7 9 0x81bb481c748f9c60a138ecb497dc547d90334495aa87d9c6c72f62b090fb4a95651895648d14be3b012c244cd7242fb47ea24851d1f7391a2ed206959397da3eff3a88f35e1e2427728aac92b7fa5495b1c55b454305)
(k 7 12 0x82a02bd2027db44344bd40e02869ae31cd140d0d8990d25447af44350548a02d17d86ba26719ac728e386a067b3ac828af86bed332f23a47c2c69294bee2a16126662a4c5476a5355474476068bcf6122bc992c445d1e7197ec94744aea29cbb61a22f3d1ca68ca44885ea3d623ed2b0ef0d50ce41a2fb9f913176fb8191d86d460b1b)))))
(br 175
(br 130
(br 156
(k 6 10 0x3ad1b35c16252b94a775a373717a8dc1c41e4224ca58b8ff0ef458dbec538ff4c850a2e0e116a528441abdd218e4ea0ca12e5832b)
(k 7 13 0x267131426bcac40c47b1d463eceb2066b4c9133ec958d140e267db052634468b05da31c8eb452152cbc38e7e2ecfb90894a7aa4cae1e22f4510d94cfc2ee7e29e6f2175c1c3ae6e2433f4de0e1febd43626df12b31e2a31d171727f98e94cae664ae06e9060cdca59093f9492921b1da890756d3713768a1a9112183aec22da25fb968a3952b23a28656e9142489ca14f2b7fa66931b))
(br 142
(k 7 11 0x23eeb26e71c6c9c92b6f88997e66cae362f50d4add2ff18244c52cadbe4cd1574c04519ae37d1b4be261331b09e55b0452b7e570302e606775d8484d15f8d147bac458bd3451f1b17e47a1a8dc0d461772b0c65dc6c429a25ebad4e1be40c5c47a73030a39cb454b07)
(br 148
(k 7 10 0x47cbf75cbcdf17e718735563e89c6c8990d9c90d6f90d7491312b2b8dbfc5190d1cb099791574828da2ed0af2865671c5636fb04a9a3551be5dd1612345da1bf2b3eca3a7e9cbae1a484c10fb3ae42a7025d64ff5e839b052a434e945ac44289fa8cbb4a92117c8745a862b07)
(br 118
(k 6 9 0xfb23e0628d8f152268d8e91d27781c847492b839be485398dc344ae1a4c5398abfc515f687823d6250c0e2a0bf64977038486fcad1b0858d94657bee1b2f)
(br 127
(k 4 5 0x98a731546c84a1a4c483ce62b65)
(br 139
(k 7 10 0x1074e5318a8af8693d51612304a2b7d0780871d5c262fb8aa1b1b14580b7c9ca7b07b8b241d33d0bb979be142bb83d16121d2a539460a0e6fd16023ece941cdf869012067db04e937c3ad4e3ad2b58c1e2b59)
(k 7 10 0x5161286a2abd24ca514540e02394c740e2a17f0315e72bec98a661a40c72c2481c5480a9298c36cac9081a435539489a4345808838a71cdf68f8e589d161244d2b40c3955efb8689fa570708f58c0e2b59)))))))
(br 130
(k 7 12 0x20e31df66b88697b5389ce43467a41eb288c7c8d9f62ee0e23638ce588c7c71c1e6637ce59bc8446e7e17adf46e6641d0d9cc746f9d23ec868c172c4e721cb374ce22176951d70d21ed1838fb47cbd31cd123f3f8dca41d7073ece671848ac423cbf5194eff5e88fa267da5ca343c66c6da243d371771f17b3dc4c44d267fbedca1a3132365db8d8e2373711e4763713093898bb88bee072f)
(br 136
(k 6 11 0x1572b14655bed8e156b986853a1c991370d72b5391e4757eab81a140eee91ac9ba3e06a5058a1d29206ab2aa124ad4a1332b66a54949290672fe56ab7f8a58092b25686c7606e5)
(br 142
(k 6 10 0xbd7f9138190140c29dfee54ccbc28dca80872c4cd781b044adfe1426b94e5fcacab92ba3c4e071b1fe44e068092b2fe1adf14223675a8e1a28c9c93242a9c8d916a5818a3295a307)
(k 7 11 0x2366f9371832b3ee5e14aed74c0d0712b27303206c92cabd9785e9cc71aec74a0f0391c048da427f814aed74cc45fa0e6fd16464f43950e39532c928ab2af49b90744e0663bb65f091398d8e941cdf959fe28c5797e2bd7adf0fb5e8fb35ddb1b1033b68b0791c34346361f6c72268db45fe14568bb60e264a2aab1b37ca29a30784844dfedf0b93a92a424b942c1e1b29))))))))
(br 147
(br 56
(br 76
(br 130
(k 6 10 0x55cfe3b511cb3d1662f4b357ce480a5672d142f4c7435461ac4790d662455e15f2555d64436524ac95c0ce59e88db44a8a030d3968a3ed2b9cbfc6ba1e2cdca33466c34e59c86bc3495b464b11)
(k 7 12 0x45d0325e1932f0c93965f297d872ca5ff0d0d7869fe46dca25525166e564c245a9ca21aaaa8b2f64c042a30d344e57f859c952b8187510d97ad6031d0599570392864a032d21257d552a20317202b31af0d11b6bc0d6a23a8f226af12b819d6b32c5cb112364091b919313344451bb2cb480cf52a23a80a56df0a348c6e8a728e54ad1d11bb2ac34705fa76c2810e5b0c464af9))
(br 81
(br 125
(k 6 9 0xf94844ea370d28e3a69f3503fc16063a5059a8bb35e4232464cbc64c9443ce61a1776109e3f91f251624ece5f35f07ca45a240494a6a751f29ab258eaf)
(k 7 11 0x3444460257e36405d6771053e6724143452abd808df2bf1b20657e1a7c9ec3faacef1308144880a0b1f68901344f9101869f3131094151d60c0d56224d11437c95c44df2af1f2a1c7636435d68f1016891d13f54d23052a674c057a12264a3b1b7c90124aa7c7606bf20a254829de1a26a8e9d4cf416061425893b391424ec95f2d7))
(br 80
(k 7 13 0x81a3c819f2fb0fb8b8fb4a9f2105609d2fb63857beceb5994c0816f9d3019a84bc35da304e98e84850659b7df215e2beb2e9242b08c7256b2c182cac3ee1a40cf98483b4f94163e7faac8ea3e36324496a290ab2ed11d4cceb0560843c6c4b9ec8f8732bbec3aa52bb7485a9ec82bacbb6f9dc4d61a44df232582e3)
(br 78
(k 7 10 0x868752c66b051a2ed075578fb58be415f053b49cbe472a1a7cac51f1b0759496231cd1768c726a478deb382b04809da31c3d9d6b38284ad568323c45e56b325647e02bf7cb7c599255548bcd505579021d68f58841656af20ab33d8d14ace31beb3202bf24aaaa6a82a0d5711)
(br 74
(k 7 9 0x212ed0cf6bc4475a3623cbb6f92b20686aedd241582b10f64788f2b86b9952b7490142505608f923dbeb3135554aa3fe5a4b5558492b11e9135cbb8d82baccbf12280a3dbeab1f2135acc041d5f63ed2b35c158241480a56f96f85666b012c480a5705748968919a9745665a5a66aaa9a43951e5f9c695ac622af)
(k 7 11 0x5f9d480a0abd2c458abc40d09409622260ac11018b8589fcaf868849fe06b51054451d81a1a7c90d11754d83055ea1416675828e53ec8997ef96489ac0492be46391b3ed1f055e8ed41459c4476859cd4928ead182b043460a31e227cb34404f98997e4e4304df9ad44f9272216a32582af5569119a215055c8eb588819ca8f07b81b5cb35a8b92c481966b57488ec0d011213965276bec2155658c158297))))))
(br 63
(br 71
(br 125
(k 7 12 0x28caf065488eab122ea50f95a8e552a648b90d4f48aa1ab1163058d886ac4cd147059c884a0b0345dd363105264b1729f22c5a2237391015a9630d3445594a58b94ee283054e4afc9482ba60626482a958f3718e7c9ca14b2548a024f56231d821d452a65a29d14a729f20eeb1868cd29486a2a92ac62ec9)
(k 7 13 0x28cdf275011464453af90f96b886a64a52f4f980d2c2bc9d869ca275f27184ec4e067b10d3e4e5223039b9beab0f9416862c4532073d2fe26718506bf0323a1d4c93945ac757e89be452a3a2554357c14963e4a19c6c740cf6117434f9a197edf1f2828af966073755c6c4dc55c05a24f50111b9bc15ca19aab2e45fa7439622b1869114de06eb))
(br 81
(k 7 11 0xf94cc04346031f10132492c0c928c6f9448bb133013252a405a2fb103449f23ec74a230d3e48dc0d2ad720a086bac6b4cd4e02445130d18e9931b7c888bad1b81afc8e8ada66022528121a996b91f27280c4d5640d1f5d84cc051f75895294295124ad7c448e94ad24689257c8d73fcc986a65f677)
(br 76
(k 7 10 0x1f68313abf0ee3ad06a50fb4392a5fad44e9591a24bdca8912f8092f72a55f622b2b46c8abec8912b80a55c621b010b525622f95fabc3452280838d133eda2672265fc6cee1133b8d6e544888d8c3aa747cb7d06ab)
(br 96
(k 6 10 0x830ed4158efb1a25eb8c4487297a89344d644d0541aac44cee6b9c62c5f6971f61d695c1446e2a82bed6210135c4ce312b45d624a4eafb57a544052b35911719ae3ec68aad069d)
(k 7 9 0xa5274bf14a8916a52a541dd4a5584197eab0ee34506a588a14418f920abd5f88dbe52a3e50547c95a0d4a20c86895925f2bf4eb7c35c831dc3bad52e256af1066b8ee2989ac347595ac52a20441912bd24281a2e4050595a554ae9)))))
(br 42
(br 81
(br 125
(k 7 11 0x8727264929485094365e4e535272f98f8e921b397f9dc828e94e66a49539869397ca3c13d8e0a65ea44953788fa84894390d2c2f921286cbce926a245f33909186c94ee13a3e67275115a0874c566a7ca447cb5c3a57b0147d244e501688571ad8eaf)
(br 107
(k 5 6 0x414ab1022e4c93bc342fcea8288167c0c47cee47a222847713abf23e4af9)
(k 7 13 0x7cce467c04344de2258f1f1554365e405be1f36b57c44539495f22c6912ee0a4e603332be24af9a4c6c80bae3e7721a8e8b09d6024e51d14a5e8eb01ad909414d13e4869f3131399bc0d5640cf91f21f29bd24ee40cf9449d447d3a40e6e2073755a443e66f1d8d880a3b0d40dd68f1257c91141482a1abd22292be52210344ad474af63a2049527474af6022448925592bf)))
(br 71
(br 85
(k 6 10 0x16247582b323e59860cdc82acc86eb26e425053e42fd23039293788835c0d82670ed4450e9babc167059aa2e869f2df)
(k 7 11 0xa580abc6393a45cf96fccc5094a4e8e54055e1caf914b01639016fd2c57889b7d4a404c11354458e8938d3a7b14939881cdcdf5290323b051059ca3af950888c0ced4142fcea1c6b19cbe53a26e89be4e357c6c4d4ed4e859a94689f29d338a12949d2529a9f31f202e33989d28492a958e45d2910174cd43a566570e9639398b9ac86b8d5efb11d2c5055094a1da58a5480b453a40421c1566eb))
(br 96
(k 7 9 0x1f671a0c82acc5988f9670543aac1bc405d68759820e6b01162fb1763ed2b35c155e95082a0d560ce37c15669d1fe40cff8e8418eb37accaf21d9218e37a0c41abc23e5d418ff3baac44cd68fa1e0aa1)
(k 7 12 0x7199a950af55a9431d2b419c69d04a91f3fd42772fd56077528834e9554aaae228513a508bb4052b4a8ee2544ad2aab0335f32b55a7495880cae862f4f98fa9489901156f995a85061f2ab09155a5486841925f29d5f85087b48891275d705050c356195be40eea5489614a8491ed3b0159b7c162b320a80a562ecb17dabd2a08148acd4a20ac720b0d0df40d059586f7dacc4ad2a29506af1017da1d42e9))))
(br 81
(br 125
(k 7 12 0x11f1f25ebfca0a524a55b22a94dbc488fb47479253a5398f8949d4c9434f91d2bd7f92913ab13b4a3a025daf65f4910e6b9254e476cbc8da72ff3b842a5e4158274a4a9135c86ce4c947d7c3450d978d13e63e42515414bd4349cbe5fe99)
(k 7 14 0x60a130314b7c91d82c6c86a0aeb10d3e636474d175d0c404d6405053e511222d1ad89ca2301758f94f482b44afac626af9416b6778dc7c81935415118690308f8dbe68e0751f477638af8697b0523657be6726484e9ac6f8cf416234b077224759c89527622ab80c4c46e1a46e0633c8f7cb5c43505192f92230189a061331d206c925e88c05d6bf))
(br 71
(br 125
(k 6 10 0x344e51424e99cc70a1274ce63d1c1caeb329a244ccd3a4ce3a52e5713a639ac344f9162e53998e13ac71ca73929d31f139162c916343398b52c636e3)
(k 7 15 0x9d10189abc44d5e7b1053e626202df088c0626af35d2c89a0aa1a4a206cd15f372ce223e5beab15647d421cb0535c35c91869ca818e5325f31320b43b08731da7c99a82a74a12ad1245c82b95039e8f94151f1624d60b37688af28e64ac5c71b20680a1a2cc8db960a52d1b8f89d222e543472a1b0523a60a2301ad880b444460282b943949d82c3686eb))
(br 76
(k 7 11 0x72a02b54085fa3f051125fad62264a1c418ff5a92f50a5c638eb8892b3acfb278eb87897c057e0d67ccac80badbeb311b0c782c463e25420e22cd0ef057f89d4457e2fdbeab2221ed2b598f93fdc61ed7eaf)
(br 111
(k 6 9 0x95b3506ab2cc558eb1827ccad6644cbf1f32b57a5489a560af7ccad063ac222952c442cf5f32b598eb1117ccad7e9d)
(k 7 11 0x15657a44598792056a95057cad064ad6671a7435cb34b8b324282ae466a4495558bf2cc55a0d3a2ae3685058a0c2ed6a772cd2e2cc298cd95abd2a0ed90a5c405f6871f6b325659abd42e906f1cd660fb6486f82acc76992875087b1bc71a1d3a5587db8c979dc2e576d74b838d0638d66911da2ce0aa10ff959c68da555ec1))))))))
(br 154
(br 56
(br 81
(br 125
(k 7 9 0x53c5ecbc3790e3fcfc9fc7c8d872ae6522031f1fd56244955e90440e9e4e51117b1b7fa3e23694c342d50e1755694c467e5712589a3e1ca4f2067f9084e4ca8f0fe479fe89346375f04f31e9631cd19c99aaf)
(br 129
(k 7 13 0x11146c448a5a6ea391da79d4304f61d5175f173050feab3b8ed1d4b12363b9649c9ca4e60a808bd8eb051f130ca1950e23b1b3a4ea496be4951b8290d2751b67b5ca78939bae64bc72a3b3d4c48e9af2524a88cdcd622c88aacafc6e26bf)
(br 127
(k 6 12 0x9994f9cc4c435056b97e37d4325282c440f6459dc7298e45d3cea5ece6274b11d47c1ad8f1399aac5f943445398fbac112e92849c99a8f89872a72778f8f92f57e415af1b)
(k 7 11 0x2ad2323a66a863363e2ad7f1b296998ab9c8b4a445fd2c2463f390755fb363713013a8155847b1d7b330bf31860aac9c9d4ee5ebae3e17b3909125d3955ccc3a84e9d2815588f2fd7a4e59f4b10e5c4ea67b7e27010631dcc72f602729392dea89cb3747c7299abf35e364bd1b05d2f6027282e4ef4f9ccce2705))))
(br 111
(k 7 11 0x4ac58901579722365350c4c1925da55621013d917130f645cad42771054ad563e5131f32b50882aad131da7ccad3a831014a97a17aaf11381a02b52269e95675ac4ca284b13ba3c8783bc4c5090f4a8811d53b2b80849d2c4e86548ce4eb828910b113b3da5c4c22c91679274f1562acbda388b2b29d67cae06b323611148aac9d8185593a9182895a2e8986988a7602bf)
(br 116
(k 7 12 0x4cd02a12d44cd2abd16f55972156978f847a2c5eabc559721dd42c789850b5c58943398dc145895e4ad5615e44556c7156bd9987f2bccd31c4aaf636ff0c74acbb88a0216a972bc25622bb908910af95a5424e56a18dbec88a2e3a92b12697599174ac9317646dae416569558848a248ba268d8ff95a5444c8bd3e72989224e4ce45e028f2fd5620b2b0872adda2ed622e4913a933829dd4303)
(br 96
(k 7 10 0x474598bd2ae26908b50eaa12ae3b03113122ab11e7195957a557a0e69521e81a859301236809572572f2674f15e89a591f267132672b4b82ae3f332566bc6ce646c24d2313486062ccd740443d066b96650cac4cd5657881aad12588b32e53a50c4e7305)
(br 136
(k 7 10 0x17eab09155ae4b516640c8b1ff2d1766bc6d56951562acb32bcd29d08799aaf4a97227287a0675acc94a2e43d1b82abd3a103558cd4ba056a43d1b21e9cc148dbec82956ff1ae43c67a78d7394ae99c0d628f)
(k 6 10 0xeb13982ccc459d70f02aa4448a2ca7a669c99d56075a89dd423b4f92c53b031393ec476270376835d627f31caf22703868e50736ba8a4899b511623b91271ce60a27468a54ab284a2a6266ac5f31b))))))
(br 63
(br 96
(k 7 12 0x47413b1328c9588dc451a2a751ca44ce93aca48da3e959467488f1ca8989aac8e91f44ce38aaf49ba3ea19ae08d9cdcb377590f46c87a2431cbd4893a2f5133989847d0f418ee9ba4445556890735891557a548da1e9ca76570503ae0a95539562ac5387b23d5689274d22748ba55921468f254ea0baa711355a4498855aca557b01)
(br 116
(k 7 11 0x1d4a5488bd1ae95a55631b12344c22627215e840c854b010bd22e26246562274b116bd112ab1bf2b968c7102588a72d9bebd8dbfc9fa360af95c5444c853f0a52c6571b4a98efb0ab48a02538951628f4f49f9dc897d8b9202a3a3c9ca022ae8e770a580a26262467b27ebb14a8b46dae25c9314a891015289358a565619a9129c5ea8c95ac57f03)
(br 111
(k 6 8 0x29603131018f8f94065677206b913a44c1fe9580cad4a83125819058da3ea18bd2969bc0c5296305406268f045b3482af52220680a0480a554623cf9415624044ae07252024ad0375c453abf)
(br 81
(br 136
(k 5 7 0x11f44c17eab33df31b13f40844aadf268864ca5054abec979ae7d872a3b2f15667d1e262ae6f03)
(br 146
(k 5 7 0x1dc898dc4c86bec68c14448823ed1335d6223abf2b2fb35c97c4d0303)
(k 7 10 0x2eccd1f6752067da02448fb6890344c2249d81beec24905ebae02394bf44e06395017d9742edf22fc30a3c589dcea3449ba8639626394c92edf640d0d415af61248e535c309a3050e5474d789c0c6b889728773abec8e8b1728a75dbe4bb1b07da3e89ac51e2c489ae4ee47d133ed01226d14e889a3f2114b010a57d8f989b451339)))
(br 71
(k 7 12 0x11744c4ec3ca89ca226b14e8e59bc0c89a9631c3262f4b7da1e43c19b3955c7ca5c5dd623b513956312f51e269d22e828e555cde071116a17a6ba54bf0af4892b05b18791ae95296f90f2294bd4aa265fc0c5c8e5528a4a94af48c166e295922e44497e910ead14e9611f25d15f111a3392862c3039baf43eeea829119e97ed710389c95631b)
(k 5 8 0x1d72b40d3aa709740922528672453ab9082cad035396a52a544a84add6731f7034e9134154a89))))))
(br 96
(br 127
(k 6 10 0xa3255054dca19438da9c81a36d738c4b8e95595e15e87d0c5787b87c054f2b15e12277519015083a9dc9d286721dc585028f38d6a18eab18e23a7735c8f19e06a30b64ea5d1313)
(k 7 11 0x43c5385094e6d6bc6c578af8d89d87cac23c8631cdf358af37d3911e8999c4c639331429c912c7478950eab54e55e2549d6f8bb1224a8eaaf26644e968f077a5a565db7e2e22695a741428b89b1c25c8b95976e387c043594e2ed1b6b85196a952847722428cca9c94b2c33351d6a2849d2ad128f898ab29e5703))
(br 116
(k 7 11 0x11f0af99cac589be4ac8999c4c0ee755c85da569558913515431b25631e665a9330a36395f135ec0437c50b1c44d1d80af6660df5595e95102bd8dbfc7fa5e2432f2434319e7e519212f5762e43aa858e23c8918ea125463a44448774aaee36fb1be2846b15657d46509de2651c97aedf628dae4cc898677dd1d1e5f8811dc6697a892fd4f03)
(br 111
(k 7 11 0x51ae44b8b95850147ad4256b34b8829f27547ac44450d3b9061dc3e562654792b59a44418b1479660694790659c45019e87ca0c1e46b80ace5641495be5014457e9d06124420602b51f2b12e9032031746c8dc4c7c943226b38094786caec2404bf4dc75c7c13a5ad2e03131317c859c4d31808ab7fcae2295)
(br 81
(br 141
(k 7 12 0x4bc44942ff1ca48895245f2245ff1f0e51d60a7f83b8cb611033d16a4393a64a26261cb0540e6e0c966be472c163e8f0763e5039b85da0a66be6b6414ffa1a9c409722560a4fd4754e06d71421aea129d0256d1f2eca11dca74886b976774a85c8811d59a48d1ca747ca3a965708168d7d1e0cdadac71f23e44c8a99aebafa3c7cbfd12fb)
(k 7 11 0x11540d0148440a247db44405f68a8fb89d844ce263ad138085ebadfe4dd1381880c85f65d1f617f4b3ec245f33389823e67132272f1af3f0d7394d653cde072511f44d1e44cd14e844cfb479d54225efb1637d9d71f0b9328752f4ef13488fb15667a5e2adff131f67fc7d133920a7591f23eeb7f844aac5fa0a809ff4b1022ae02404e5828ab7ccce264752f35c97a8f134de0647c82cbc4a8ff44cfdf711))
(br 71
(k 7 11 0x23eeb0b14ea0b3343c19c8b4dd423ac58c4d3b0316a448cd0f93ed033ad62654890f3ac5522c4ddfe8990175abd2a1d6b129687844c4cff998fb2fe0656d3347dd6694ec444a86699d6a1129bc14cd48891538415a2915784595e7521e4595e950730e70540cca91588fb40c13cc77dc3481bb4a58c938e26f91aea297243d9a4e46897523055088938cc9112911c6a13444167a688f971ac53b1b)
(k 5 7 0x2d489172910c93c8a3b35565985d92e815aa5425c97c0caf8991f75880a9cb920a81a25fe9d))))))))
(br 63
(br 161
(br 149
(k 7 13 0x416434b14a4e9054abac415c70f12a558d1528ce20aa57290f3ad3a85096c46c6446962547ca9e1e0e5255ff111f70d12b011fe3993b0575a643ad3f888689ca18c994ac45fe394bd12d4c8bb6497a958093f2c69fa3f211214abad0f82b042f60217a4ad2c5e92b637fa42e913f8891d1624ac44e97f85da5421642a7132bf7c8d729c6b94f391224994a4aaee0b1b0485568309d26556bf7c8a525602df)
(br 99
(k 6 9 0x14b01448af294d68d874a368955c4c80b8c76876a22912543a9ca4aa655e3b49d2648da25562431b0954cc454afb)
(br 139
(k 6 10 0x52cab2ec5f9c6888bd0855391ed12554b1b09535ca71ae96559770109923e96559762fcbb6f8b129ce323a649326fafe36f90c13a6423069618274cf460b967e27b31192485f2394a582d1636fb)
(br 159
(k 7 12 0x5da36950e95da36bd146418729925ea8c995f84cc7443da272c44494c15ec8d4eeb23e0895392152af42954e5fb94a2a3ad18dc14146bb918c93442960ae30b58e99247532bf8dbe40d18ebac74c6d4e46dae71bfc88905449c614ebb32471a561a27aa314e71c6df2264949330d2429ec6c908894f63705728a32523060b211071146da2fb)
(br 49
(k 7 12 0x8f23a892fd2123a80b444048f51be697130959092d0894ac8428d12f934696fb242344e597847c75fe2f4e51cabf0d6404ed4751147b463eeb11e5d858a3dd70f0d13e882c3451a0ae544884d04728e386c44a0c152a2124f5fe2233982b9482c351e0a31feb54ab5c2edf248505609054ca9c869f268889898e59e8445ca9ca74df82a3ea71b)
(k 7 11 0x2eceb2967d97675c8c729a3131761ca68a3dd70f0e548486a13232131f5d9be38e1e1a32f3fc5397f230994164a4951f0f7587c9a28f1fe7ca0aa70df7cafc2f496a72e54794e3fdae1febd3967a1caf95f93e3753))))))
(br 129
(br 149
(k 6 8 0x35ca72fc2759e274a514e5fa1557110ee2ad7edf1725e895588d71567752ba4728d7528b14a86b2c4ab3b8ab5f91b06b23b0d7291d648516bc454e99)
(br 137
(k 6 9 0x476be222d7a988e9af5fa0c94a9a8f312eea9aae4768f391d26f8df9085fd044a94b111af058dcdc2949d358bd2949d5c91e5553914b1d8d872ac5f72f)
(k 7 12 0x9c959445cb2546c1a2445cb25559d68da9c1ca64a3a6b928eb91a3613a4c9ae5e484729932513255c451b9bafc4363a48dd248d378882744eafe7e9b9ae4a8db5c519d228c88a3ca090988cfe4a0752667ea391876ae4416de9fa9cb18d840532a7222b924a82ac65efb)))
(br 125
(k 7 11 0x11343505242425056883ad33091d70572cbc8282d49d2665309728205464c963294161b252422658ee9176265d64bd374fe4251d371473f8692326f2126f2d4fdf21324aabc44aad8f111761d711958a3bb49fc4505868af2acbb638a32c442a9c266562ee5a9512284a25f214658be44292aed415a31b)
(br 141
(k 7 12 0x8f35c86c4c6fbac6b8c73463e8991d0eb4ac4656ff137122e344ce914e4497f1f14e1125152b5d7a6389ba3d1f6895f23e5f9ae71cfc1dd1148cde1b05058cac9c90b133b82162682a2495719052154e25a82c7c82cdce326e4c448cdd0a9cc4d1e42531474959cc9b91195b7d7ef9)
(br 137
(k 7 10 0xab1ca7c8f966a2c7ccac132cd57845a6420b3945a3d4a4dd392255755b1c2032d4862210186a572d485d221a2648f28d7aff9cd2c4164a4050560c3c82882a02a563a4223a80a8cb586852a2c254e952c0656df)
(k 7 13 0x11f43c9ba1e43472c445e9a2729322f48f2664a396226fc244c90d6fa72888869ca991caa509997af4ef018fbac9b97e0bf5ea8c5fcbd1126edf7588eaf4e5435fe14626e8b23e7b4cc441de3e4357edf7c8445d6731ca638a35ece4539c6bb80c8c8fa1e4350f6f90f23e8eb0475a1f110bf2556a52b7c52a22e98088ecbce91563ae5e43cf7111113a54a4455622ceb3bb7dff2b))))))
(br 130
(br 73
(k 6 8 0x21e5f9beb1162518c157b944fd461f6971f647d2ccd57b44236b1399be5190f1f6e50bf2b57a545792b879beb3)
(br 75
(k 5 8 0xe520e71c849ccacb31675916240499cad0f689ca59c44689caff)
(k 7 13 0x5f9cc488ce871423956233a3c46d0e46d1f0f0ab5e9665f8e547bac17b1f45d5659b7c3d90647899728992457a1ca959cd2a2f4954cc68848af6721ce56729744a8e54e99b1111d5e9a252d397293995bfcd62546fd6448c459e25699254872368f71abc35e369988f41e722f64248539445ca0bd394d6eb1ca2f4cf9cc6ea62fc17a919c8634499c6ba1e7ea3)))
(br 124
(k 7 11 0x394e68f8d88723dbe20e6fcacfb4bac409d88d2d8e879beb323e9fa6613b11638cf17cbf23e3610a40c5d1b0cd8ebfdbeab12a10e4b9be955882552e67c1c48506df50aec31e3e46cbb8384bbfdf625c41e7e4f33cff6b842626ab3ec4c539336a663c6d1e2474b4fc9fc6d7ea3)
(br 128
(k 6 9 0x25a950eb2bca34cb94968818ba1a12f2b5989972ad428d8e5983992eb328d2ac906fc5d6a28da21cc47d2c973ac5ab7d671d0eb599561ca9111d5a9ca9925a955789523e8ea3d46bd)
(br 127
(k 7 10 0xab4b87357c447695588b1c8eaf42ae524761255622d1060abc3aaa23aece9fa8e3a28d2925a2bca38ea6622e50fb519564451d27f2924c75c7ce34b89723e4749eeb43c75b7d1e272bd0992ae5b112a29cc743a96a4a8832548f72ca55f0d)
(br 125
(k 7 11 0x1cb0d24231cbb11ea32be1abd1ca2be1ac914649855503217484795ee511ec78484b98e3255e9915e25ca12557675c1c3255e47a8e1b292368393f0bb6791f1b86bb45d8bb5a855d5455c958e6887598e9faacb509721c9e10e55cfcbe67aec4888ba56b15dabd2b11)
(k 7 11 0x23b0d2228eb442228ea52a35f91d3244cc451ee50c94444792f1d8facc2366fa3e1a23eeb1264a91e5fb7d6628cab63bb437ceb2ec47a8c978684b95f1145c3a96216257bacbb88c842be563b6364a5d625c1f55951562af5dc352a2c49ca36a3155888a3768af8ebada23acbb2bc9f8bb908eb2ee1a8ea8d7b07)))))))))))))))
(br 113
(br 93
(br 132
(br 130
(k 6 9 0x10248a7f0347c4fd421f290a850a1f31f4fc7ca154b1b26645e7a40c9ec5e87110f98da1e122a531c9e93d50be63efd0c7242732963eb7)
(br 136
(k 7 10 0xa51d4818fd66964f91f290925a8ccc7791f335213a88fa8ccd52899c1d1f4ad048189f254bf7c92723e952fdde0ef3a8ef4ad552590d1c92892a1d4a4a877a14aaa5a955f84da949545d0366851ae4851572521e306aa9590d0c5691a17e4fc0c39936ef15af945d0a47d0323e55bbc77c5d4a10f212430f4cd1b0877c9df1f1dea1c5d2b3d)
(br 124
(k 7 12 0x2ac870fe43a942963eb709b5a840922a35287117e9156c94a0a764389b254b528a13685aaa864212ac92b57f1b15a5088d45d4a09ba3a827516f2913f3b51845d1f5291f4fd8c7127a1c65ac94a84da54578ea5149b42a845bad64213b4b53d4ab2491a76a1a3ea543c1c4888fa8c93a3e91a554223ea311f519d42263eab2362b2918fa1d4afd)
(br 100
(k 7 10 0xa129dde29c81a2e911de7321d2ac1017f3b81a8d2252c9490a1a57c57d46bf81866a8425582a726ddf1b21a2347f8192545d0d10b214f92d50529434466770327b174a88529450b3450c8490a5a8ba7694a55df07)
(br 82
(k 6 9 0x1faef103250fd77c7c5990f2327a3be0f1724a214b7408812859a2022cd2249503033bd471d077c6d463bd6e40c10e7fa1b1cb311b50ec659bbd5a236c713d8d8b393bbdfb41)
(k 7 11 0x778ef7e84854256bbd6e1556095aef071485df1b21a266811155152a71485df0714577a1afd46ca42041d572a3142cd0ea42c860e060a060725558c1066a42a1292ad77c6c4089f5199a0e64da1643074689095a50bbd6f1d))))))
(br 102
(br 126
(k 7 10 0x10d045c457f030de459254ad1f828b9246229f18e779038288da2c50a9c8a8a329caf8dbee6a31c989f626287a7c0e228d04fd0e5623292d448b0df1b81892d44429463ed0f1b22d8e4d48dd05dea525621d0f29e6f2321f64a9f81925116758686f0ea7d13641c948da2ddeb1)
(br 130
(k 6 9 0x8d2950709f9081ce42a12963627c29d1a4dd1c8cce48193f4388a148d9251de062670724b1f4f8a526c7da358ea3)
(k 7 12 0x58a8c909214751a15938c3562528a749446d4e38c35930710d0819f95643c94504ea192bf1be7643c6d4656886ac44ee1a8aa4ac924a8b8a8a7e771d8389f0a3239412ea1a21c9ba79842366a8688718c5291a4a9ee86a7136519254f9f45f87b4f89b3169e8b88c0c26aa364851ac451b261a1034d90f2f11b45455c85354a8a363c7c486de546062871747ec67f0714aabe22fb)))
(br 92
(br 130
(k 6 8 0x242205212963688a146391f5490790892ced2f4fe062a443b1e36a305899e3e4ad0331e362671f46e76fd)
(k 7 13 0x204759a94aa311ac1162778b12968a28e3b0707d96921a184091a928872ad0a1e427a97d0cf28da1d4aa714a58d3e28725439f60650d350c525f359693508155b16434f7dc4446c63953454690f46c21e1e29cfb8da366a4b5310539f6878dcd54a2947788da5e87819319aa9c4d54697bee221dea54949291f46d2b7dcd562fd))
(br 87
(br 91
(k 6 9 0x414f91de1f277a85063e4ad28458a0d1a41513331364850544c942f6023f51143483c85de2a50d48454c6e0a7d)
(k 7 11 0x4cd8af912a0fb4ce8af962a3492892be68ab109f516663bcc5929237daf4237055086f111779f56244499a4af9234435113e8951f6667da4ab138bf480929445f63f5117791d7c9012cc3a91b43be4ef528fb3e48aa3b015eab41f501222fb2c52a59888a341f5fa88ac5de12b153ec127acc8d354ac057ac1))
(br 82
(br 130
(k 5 8 0x1074951716e4288583a4a7ec7c40d1743c6c2a2f95ba0e1fe371d)
(br 126
(k 6 8 0x9f116b30b14bd667523eab0a1cd61e3ee3e3e63687111505253ee5a57c8fa1e37271de8f91947ea2968a717c6f21e373b)
(br 128
(k 6 10 0x4bc9588781a2f3d10e7b20645d1d42c1c9392a1bc5997a8bc3c24e615e9fe7a22ec7136b313649d1d3faf65ead0bd97adc8c850e7f038e91d4464ea3)
(k 7 9 0x13b92a8c4f9454b5de1e52f28e3b0725a50d3346d357d8a325e752ac464ef2c87b28e6b311258b8fb2781c449793150d2551898cbe3607fa192f1fe4e46d2d77ab62e1df2d13d2b62f1d8392f2ac97a2e3166621e362dc8bbbe5b3112d9292d8bc9e22f9))))
(br 142
(k 7 11 0x8b9fc5eab4a719240d821f2ab56afc2668d49df22326f234ab27c37af60627c752ac4f8debd77a8c4288d51c143e6368188b2d49fc860e0f9202bd5bad65e13e852b47c84f56b1b77adcf23bc2f4de2f5df1b0494df3b6489fa4a8da5e6f5ec0d4624abd0811bd7aa327e2f4a18dade0a9b)
(k 7 10 0xef1bc3f562648519627d88856c95f2bf1257c9822ae22182b17e82f64b0d4551151d6421d46888a92841be067da8d922b4a35888aab4a35ecbc06755d62fd918a3163251fa2f4c92c64b3b037ced9248511589152b57b2f81858bf45e962ad8785abbcf91f68d1f64bdf277b2440cf93ee5e2de4225efb1514bcdef93bd46bd27e819f27e8b577ac6369b)))))))
(br 87
(br 141
(br 119
(k 7 11 0x2f48697b230cd588c17ecd45ea2a4ec529332713256b35fa554a584d0449c58b35fa2b4b784ca434562435095fa4224f414e626f90a5264d193849d21aad0487cf613111415e8d19e95f89888a3456a4c88a657e0a346d56421d438ab48d1a2a528268a659b1d)
(br 124
(k 7 11 0x3149117a5258b1d2ae34445b14555499ba1abd8e9cc8994a5883ed156e44c44eaa86a6c47add7a2f482a64a507d8294ab7638931268f0fab762ce4344c72f67223c998ea564ace616e4cb44bd24a5284b1aceac751c9c5e98a316567d8bd4895aa9)
(br 130
(k 7 11 0x31423542c711238af45e8b752b446897a47672548a93459b0f05b9f49909366bed52212932127da347da562869299638891f42667345112545331d5e88f2f444adc8e99a9924da26719a2fd2a27447a94992849cc54555494694a52532cd63866a64398a18aadda27517a525a2132c711e62a86bd9c8c7344bd8a80e2bda2a2c38a4d5291)
(k 6 8 0x4d460c3c5e87528e6a2f4998ec3449d7a5059a4d61a21c95d7e2284bec938a52659a2c5118687dca42949995d055215aa309956c54a90a525699a084ad049988b358efd))))
(br 125
(k 7 12 0x12f1292958e31cf99282964ec77ec245e92727293cbd32129133594d67327093af6032f518c5335fb0d20a4c862a4ebd9282569959b045653282b1c4ae0aa0b35fb151f27ea4a2533f868cd434d12f62a4e43160a5ea7e43072562de8ac2446932cd9b8d14843fccd96a43371627f88d264ab66caec631c55b3466bf4668a350d8e8d09522d564fb166711)
(br 85
(br 137
(k 6 10 0x8abfd090891a28399822cea22d22bd1f2d151877bfd0160ce43466631495af5ee778f74cc62ce5277cc94779396892d48462ce51618af9146ef938406ced108b62be66711)
(k 7 9 0x3f41332586a1221a99425fa30460c245fa64d188c9c9c9fa4e51d929091097e8bd92c364e066c961afd3045ea1ab795bdc0e3335e85aaf482b456e4751560899c550d1f286c25fa344265de68c9c19ad193cac959f250c8f68cce22ff))
(br 149
(br 91
(k 7 11 0x23482ae4a10b2344ea414b11d9f43dc9689226504b5345fe8290d1a3057ba4c99921414b11ee5b3e8f74149f2964a44c7ca1ab107586bdc88c15a283106448f920282b1cbd3e839a7c7ba0a932227c91382a764a404f95a84555abd4c90120b1520b2149c8c8bd2661a82bdda247490ca5114147d0bd415a23e92e5291d41542830ea4c91d3fd7a82a26666b)
(br 96
(k 6 9 0x1fa7fc447eca48e9fa7b9fe751114a894a56663f5168d1fe7789721e88a55fab115588893c760224f117ea6429dfe3dc6b127b2a6a24f15aca5602bd)
(k 7 11 0x41449ca51119a8b20a46845b35633313e58c94444ff828c50ff62c14cd498949f51a09f3eb3562670cd1fed1889297c888b34ea474255a266c453e2228b1fac746880b1c3f622cd529134548aa5e59a87015eab480a3a8a90d202344cd82c3d15978f91a3053be4a49c82b1c93afc4aa0acd8892728282a22c722a50487a860a8690d88b35fa99)))
(br 157
(br 53
(br 76
(k 5 8 0x11549e02bd1224555a415078e91549e02d11fab324a8ea469f0cd7ea1a8493349e3aef)
(k 7 10 0x2b482bf43e58a66c1c1f58e25d21688ef345551a2779d63a31c20f1d50b460ab721a435fa1fa60bbc7f9f21d60ed19c8fd19b074fac4669090f99cc4d8e3bc8ca8cad2024e6328ea0ab768a947c85196f0d7b88689eab62ad17f89287d24672a3099a7d12b782848ce444adc4ccd18aab45652a34522c180851d5c82889244e33318a9f8c599c560ebd))
(br 77
(k 6 9 0x4342f546569322f486bbcc73dd6f1315750d5a202f75b84693258b35fb231fa25258a0ab7689014352d21a8cce49cc557aff1f2162ef668b12a44667e50501b1c557b07)
(k 7 10 0x3050d212fd101608ab9cdfb2311d82a1218ea386bdc58a0a3448caf62a14a58bbd9a2728ab44bd21a9f0ea50896af4469be1b3f5190d2b22959aef39c1c7ba4e4042f602c124e8ca8c5191e4050d41506b79c901434f90b786bdc4057a689f2404d186bfe5e2650921289be499c1463bde4a18f0918e2c5df1918f1513258c35fa5b)))
(br 77
(br 145
(k 6 9 0x58b34424cd468cd5897a71088b34ea468a1c05155eab47c96223ac7222d13a8d131e5244d211013ebdd7ab7115899257b9114a877c55a23dd155e8ef1de8690d88bf59a99)
(br 137
(k 6 11 0x23cad25e88a34779a2b11051d4f768921454828f7414eb3963adc97a227790f455a220a3a83e8eb4f4de3b3922b2f0fa86c958e9921e96a4254856a032f4962a23c54d22992b4b70faa9a8e72bd)
(k 7 9 0x4351d0d18ca2a4e5154767e7b88ab4454e2abd97bfc5b890a344860ab12528ea22996691d50c9c9532112a4852f3fea7155ec1c94a0a588cd11a5ec1ce23348d2c44960a58af51e19b114a4bd5687ea223360f2912688c944557a8e882b451166cbd330f)))
(br 69
(br 131
(k 7 10 0x119265a24a488ac49977b0448d628ea22444455df1d4c8688ea99949372433f14a3a93f3382b34468cd0e3213a90e1c48d1d65213e7182b147fa8aad8ff8a8489c58a266ff2435323296a436b48d52bd)
(k 7 11 0x213253f451915609197e8cd34622304fd4749ec4666ff2ae0fd948b19ca4b5b0ef2a5325897b334782f5831920b25b5c3c23ca311e608809f29351d6c829195e95a60dae7220a7caf477a64a514656a4e4a4a477a032d1063ac846398b394ce23132227e866bf5ee2a4669529aab48c89aa32bd23602c11324e5152a49aa1acdadbf6af23))
(k 0 0 0x0))))))))
(br 99
(br 82
(br 126
(k 7 12 0x12b1471b146fb22c47d1b5191b7ba4e5052d282a33de1226b1128741669d44f854cc498cd484c461e49d091f6a9808f943ca09444594f47df7111353cc0446cd645a855a870ea42d1911f518e7094f830c94fb4255b3b10946e82889314461e26323446020be9b069185367f25c30898c459a8b56a649c87b91692a8a5995840c9488cac84a2250c7d3e4961f05)
(br 136
(k 7 12 0x10119a51c0c66bec40cfb11d84bbd46236d1978fb6684d984d11de8b899d446d163e50140da22b493a3e81a375f849094e52d46df63ed8a8711e26a6b22d5b1725e49d2a3bd4640d0946e2643c51a2666c244ae5e56c0e4a1664d9e5131dea33363a992669c99a46e2616f374ce1305)
(br 130
(k 7 10 0x2671346468c743d91d7badc899495463a9918a4d8a0a671951835c4d6f390de8f96e2450f4c90a4750f244ba5151d7b8b723c3a8b2612445ba86731b087acc87a6cc54c8b342c9b51881216911038ea72879092073b48acd1e10aaea04a09843f8f74cce642b456f25)
(k 7 12 0x11b09da8e4a28c8f8dc0c44cadc751b479465bbdc7b9591de8fa4696d0451c755a207130aaa92ef8eb36360994ecad4895f0b348ceda3590cd68c764b090f792898cbe363bc25a87a1848b464aad2de122b492a36f70c94e48d8d71d47cbe2e47411ef74d917391164d88b26d5a5bc94474fa499531b89be41ef17425274755a08f4d94653d6f139c849e3b5b16f2b10a6891d4ca6e5f01))))
(br 92
(br 130
(k 7 12 0x9b1a29310f4d862cac62ccd3f11106425260f71f09cc45f72b13f40c953efd149476368591d4e42fe3697a4a8f9f637a457a07e9f64b0347d0b09acee4afb4fa8c13a4fcce4a25f3b8f835cce26243258591d2a450ce6364844b95246d424ed0488ccc3993b2512e2351b54b4656b7)
(k 7 10 0x5ea3af726a8e97b030306aa75127259491b1ef258ec2422649c73aa9d6120ea9f09faaa4a8b914aa87f2aaef49b460626c29e759082acd4859d5469f7dc4419a8d7d92b18b0f0f77da36520c54fbee22fd))
(br 102
(k 7 11 0x1094448e8750ea4891b3b6490b46d330310b489114690b4cc144f9274cbf41a293828fb6482829cc5592fb2369cc154625e2447db263715048a574123f51978a326c938dc15323ec4551ba0a65faa908bc0e224949894225475a0bf42e90b8e90b3f4fbac8fd3ee471512a3ee2a1ec9b3ee4b114c843c6c24e4d953418d8a94d672fb0efaaa8692c2445d3e4d932495357dc4592ad)
(br 77
(br 132
(k 6 9 0x23c25622c921e9907511b4550875415154c9134eadc44cf74c91a6492e46d1d49606226752362aad)
(br 137
(k 6 8 0x5465e3e487c14c98da641931b4c88ea3cef51af41f2c9202bd459a222aa12228f4cab42661a2658a1f49947a5e4b51521aabc6ddeb7)
(k 7 11 0xad4445691b5bbe4688f923681c451556a345b8ad459217db2487888ab60648d0f40d1521e3255256cbd0e46c8dbbd4616f0d7ba649787daa48d992992b50e2072f236ef51af428d9228c40e4a97c1448e4a97bdd32494d108dbbd46829ee995b8f720a185eeb720622d1e40ddea35e8689254cc0c81a8c92bdd5b1d)))
(br 132
(br 86
(k 6 8 0x5151508b928bf8aa644aa2a22a5d1154cc8e52495f211a3ad5481c942fe6f158892750d5514346d2b4524f150717cc959287)
(k 7 11 0x859d44189188a3a8d1fa4751142cfd8f89177a6442c37ced2a4389da3ce6c91054f91d609324ece62071110364cec93a2a9912581c1522bf1fa3f50b6083bd2b111461d54249d190e70b0ea4393b39bbd2ac16485fc9c2fd054890e22295414e70b10b888bf21e4aef101438e6fd4cacc274999289d11d50582a344c0c960d7676f73aa2a2748da860a11d415424c9933b0ef519925093282c2ce6b7))
(br 137
(k 7 11 0x8daa4325016097aa313581a224ec8b46df222d0b80ab4132a923ac10ef304609df3941825bbd0b8e90b80af5464ec4e4f93be36931f277939829054e9ac574f94065e3e5058f91b42ddea35b9f41331b548f911699116bd5683bd7a23a3e682bd414971b0bd416324549977a2c8284b548bd28f058ccec77c2d4691)
(k 7 9 0x50cc14951113b86a2a85a22a310d81a020c95195b257c83da6622bf1f21930d21af99d8f98dcbc3250b479421de6291640d0585a656622c40d155f9ee990835f916bd5688297b192367ba0a266068d1263a9322064b5ebbc3aa0a5e893afd326890392c2d471d)))))))
(br 95
(br 141
(br 72
(k 7 11 0x132c98b8a78ec3454a1afd23a505117e88523a5ea8c98a92998691110a8aa64c984bbc4657a22abd22a99a08a71258c93b8689584a8d9211a8b13293132a7192468ea5e85eced274ca8e3a50c4ad0623030e62b492a8a71234fd818ad17a4ca8e4e4c552f91625384cc0ca4a26545498eaf546504519414cb34a0c4d5305)
(k 7 10 0x81a4c4e9528b1f23be3aa3054a4a45be55a8709b93739a4d6a4c8ef15588c0d5a24a9d2542e94e51c0c1cd4e56bbd930913a3bc73538bd5188ebbc8295a2b63b0349ae42054616aa33a91d4455a11147516a728d1a1033bd467512a5491d4a51145ab53211622d52538425033b1d489a4e9951c0c56bbd92cd))
(br 129
(br 136
(k 7 10 0x1622c4934e93e7d29c3e8b327c4096d2266a6428cfa50d0e0a393d0492d0c2ccce51cdd330b0ff608439fe85274c153840a44254ce2050d4eb35322b42666e286852564f5512524e85a1c7612ab26a4c5358b90b9b89f0a7c759a4c5193f522ab99827cb1264aba799c558fa29eab66d5e568b)
(br 126
(k 5 7 0x99acc2c9a91982ae442e2a9a92546449a6aa0cae0acd11949d568591943656ff)
(br 96
(k 6 8 0x91424b1173351258c8ff8a835ced430b39dc9612c919210b48a05564ca5e24c990855c88148aae871d)
(k 7 11 0x1413264f0909924d231d0b61ac5b5691d2448ea648ea3445522c95191d1269995cbc5597a4ecab8e827e0acd1564592785a4466cac50481668b32ac93c2d231d12266a12c94c90910540932cd20a5eae4213052f616910996689f2f42aea2815c9093bd0b48c744ec9da169966893a333b2130b48b254642448be55b25))))
(br 123
(k 7 10 0x22f1922e59c2414f2b8c839b261a4ac2a656b98289f10a2cd82c91f2ad84d0c1277cc245e9f23151713a39171230d27673059a455727099868c54fb363a2262ae4e912e486b3657250f93d923458ff23286a132755894a82244b12661a82bfc2a60ab911a4c8a982b3656fd)
(br 147
(k 6 9 0x445325bcac152997ec2c23e2e3bcf98488133532ab16e405822de5673109778649230d40492be6760b34cbf6163bc435facd21a5e9f22228ec249977a4556a3)
(k 7 12 0x84c9411a4cc8d0b66bf47fa4a44c8bc0423e6aff8888c89f26646cd22a4ae22ff7eccc17a4fccd726689f4fe12425f22adfa25282c244a59afd85884be4a39f24a4264c24a50a66d1e12ef1df338990d46445c45092269dc545597a4551d77ccdfea3)))))
(br 91
(br 123
(br 77
(k 5 9 0x92c75f223a50d2f80a157a405a26323a91acc12121a145e9ce469f)
(br 92
(k 6 8 0x1a2ff3f468c2425ca0a4a739596612142c7453cac9f5e84fced1b0a54284b5489d9fe6b4bcada305)
(k 7 12 0x319ed1b1292f4f72b082b467613f3b39c244367614582a3a9929c2c499234bda2a0ad19585ecf51d23ab5085235a21a28f5ed145e84fa65f2c5348d11016893e6b1a27b0d18289f344bd54c2f5935d358f9132d12f4b72b3ebfc82966415f210319257052264ae3b015e919233012770924a8d91995c15a2a5)))
(br 141
(k 7 10 0x12b0a53f85c9373f51c757a07f89cac455461fc4acff5f39c75a30509d24cfe47546326120d18ec14828a389af54a0cf3f4dbe48997223a7c97ab517a854d8f943410ac984cf464972142c984c84e644cb90b90fa98a1a9b5ec7546ef)
(br 81
(k 7 11 0x4ed0b0b3346763bc82b46170910b7791d404416169dc25a21df5749c9fa16ff5e9f420a44e033349d06226f913f0540441df244e032d20327216559579da4f0968a94849fe7e92109f9989dc7d0b9fb460ab90bd7f896af5de2f50b1155ebfe7e9b)
(k 7 11 0x829fb1f172588b982c2c41572358f93bd370720aff20a77868c15fe3e47f9093f676ef20a47511415fe4e482c1e76d135852bbc7f9115c98c5cc84689f241c5cce5df1314a5c93e222a52e5a3053d81730568bfd5733216294fd0bd52be4ff9592144d561a313294fd086a22d158bfc44d3255be52e484b342c1a2b17fcace727))))
(br 89
(br 92
(k 6 9 0x43c4e8ab12643b450b0309f81a1240c8ecbd398289f88a8c848f78e88598a3bd570388b0440cf71028296297959221ee4652581c153e4161efd)
(br 132
(k 7 10 0x11d146a51364e893be55a2068721f053dc9d848c0e0aa352c9421d5a21e9b49d4b1110e7b92e21d4640d3d4842664e1330b4ee06a3928294959ec3d271df0388b243a90f3be223dcab8e8f712a51c2c80a1efd21eef4c848d1743a77190f67dc9c1cd2a51c2c25e421cd2a43bbd92c1)
(br 142
(k 7 12 0xa312f4c92e42d472704da16629a32582c3c2460a3c83898a68c147798a19c629a2794dcbd323452f5684c916c5346220779fa94494a79d89b4cb2449d3f9295149d3f9c93b0ce9b97af54618b2f60c0c6498a608c518aa5042ad57a9b9788ca445461e91a069b10d40d228793e21e93d6d1ec53064af7)
(br 147
(k 7 11 0x8a9f214697c5511608f74458a992067d941565fa2ad0b88ac4495f2495ee435150f728e1a7cc96b20f94050daccecfb97af41330d44606495f27b8479470d455f6c90870de2749e7b0d1a893a8f8189944456522fd399012b4fd22e7ea0245cd18ca3dee4644063288a16d120288a167db2546a5)
(k 7 10 0x10f13288c0cf71f6878f90ea56a1f118182465f0d43deed121e10e58c952f8184784ccecdf0351af49f90187837a8d1181b24518fd878f9495193f4779a262c4606405193f5ee24a125649a2a38cc0e76a5)))))
(br 85
(br 96
(k 7 10 0x15508945cd62303222b13dc3f4ff11168c064e45dee1399aa3c2b62244672ef13149c56bbe230911945672ff81a1c3be263f5623fcd122a84a22ef51892a3aa32c488a3a23e4a3be2b1381823e4b0324abd7ba44444ff68888a5c3a87588a8dde4d42f9ff1d1fe344a777c4606b9)
(br 98
(k 7 11 0x22c45c0c7c9124094af70817b87b9fc8b5290d3dc82a3b032067ba7d9a9919a5c9f27d8f97f8cd4590d3e4ef938cd0cd254ce6113a26ca1a6e9e92acd33a64478a3a668f13247a7d9a8b81c44446063fca54a90e09981bfe0a12e1f6a933cfc9fa2c465258289922e23036683fe0b19435eefd)
(br 94
(k 6 8 0xa508f45847c0c8abbda2912e428dfe2943463aff7c91711f138091740c49cfe51c0686ad0a57c9161a2344ce2951345a3e062e482a06a510385959389de91518ad1365292748a3def25)
(br 102
(k 7 11 0x4fe3ad123b0321a4550d7f9ee82ce486889a669fa8e0a23c9f23a1228f58c35ee4152b2b4205724c95a47c7607251fe47c45bec50c8b68bfe6612b3393ad19393512245a3c2b48f45a7c344a77f88ed0c246824268629ea25d3f8a74fae607111f6103054453e1f71181845cac82aa422cf7928eb0d10d7f925479254fc0d62fd)
(k 5 6 0x40c9ca02a31034dab419e06234a54b889c241fe230356852c24328ef52c449fc1546b9)))))
(br 96
(k 6 10 0x3dc8c9fab909da36ef4c89512b192369089da36734abbd93091294d61e818344bd2dc3c95a2a7ec0e5e464ef232bd51888a1efd21e26b3b81917195885ec64fd1a2819edeeff)
(br 94
(k 7 11 0x10306f32606a31931b0992b61e81a36264ad7b8649df1b0c99dc0d471d097c0505879174944c4f31d4660611f1d7b91d3dc7bc6426e3b058da945181a27326e368528e0ab920626e1e26dee3dc58a2d5a23a8acbc459154667739518a322e0eff)
(br 100
(k 6 9 0x11b045bbd9b2519b11206669197fa8c77925819094451d153157f84a9fc3f89ec45de8b529152630f1df1b162454a997c0d36236fb4c50922e9a84aa6d3581c459aad)
(k 7 10 0x2c456bfc2b49f7c9629b1eea50a32b60683846d0a8d15a51c7612039a1cf70f10b1b0b221cef26d5b03889030469e6230f46ca311146eaa4ad0fa1a160ab92223460a13587a07110ba7e90388c153e2063449f82c4477905445a28546877a4c68a956a21e5b3ec8ba2c459231b21e398fd7b82dc3c87a56f746e0a99206236ef117037eab44588b7f9f620cad81886a0a918da8d62cd)))))))))))
(br 89
(br 117
(br 111
(br 130
(k 7 12 0x4f5438789389cd4ad89f2189f35c9cb713e27cab4888627cd65392f2723bcdd271912a488e2264a310b3d1de4e27c86c3d135baf44b92a4889d5b9410919bce51d4a494a3b0d4c880a7243242a75293f125a8a2a90cdc47937465025d0e24891f3928e9f9012466f0d49b1435a264044050d4c93a6b10686d1e4ebf04ab064e24e5250c4d89b62c95194094345c5ec9e1abb)
(br 132
(k 5 9 0x409331d1324fbb41d511474a568894c3d769b4643c8bd43626b7)
(br 128
(k 7 10 0x4f42067655c84938d13163e314d18982047568c4d4b4110f44d2623ebf5591f102274eb132ec2eb154b3502e9cd4a0c6854085fa04d14c8a51a2999b8631d46897e998688fafd571d10249d320e62269331d7c93a66a618c752dc49d7e998688fafd5711)
(k 7 11 0xc190bb455c742fd562545f8ae915e92735111475269b05fc761aa91325e848af45e92b4cc761ac51822ae3a889451028a8eb414441549160cd5631925207558cd5a223e7112996c9d7a12a48af499629131464aa26bd25651c933a977298684ea4c58aec3c93a244955d98ca38b12532f5da6e22fb))))
(br 136
(br 91
(k 5 8 0x4343950d4c87d09d3e94a9982c9c50e1282c3c2653e8797e49d190ea2e50b314367f0b)
(br 133
(k 7 10 0x4365a52d599293121a991a2aba3a4e9f09099d5621a9993afca19325ca530f0d15594394a1b1f068a654609160aac265a30d4385c9d486a6443a3268aad3e4a49488ed0e1a9909d244aaa3a85a1aad7f3f)
(br 77
(k 6 9 0xaf132948ea648b95dcbc8495e4248f6494b212855fc4c19e7e9791e4fd570308aa3d47689764265224d730f)
(k 7 11 0x49d4a55b449fa4f0512baba7e344a7a1c0c87855ab49d68a0a23ea309d8fa3df63449fc1632156b5156d110d5f8e54547568a648b84fae49d3e92b21abf4cc164e631262d493c148fc25035f81d5731f206b111e25c9d8faacaaa0611ee5496869924da24d449d4d2964858ca458c344fae57671))))
(br 146
(br 130
(br 96
(k 7 10 0x8713548a3c48afc4890a1b428a0d3a9f1224288ca15722bb19478629dd2b257194ea4c4acea4ad3a4850ab712b4e93f43c8f498a3afd561551d2e49116ea716f2b4fa045190a2ad22bd0de408bf8596e5758a99)
(k 7 10 0xe240922c5015503412457209f40aed4a10a7112f5da3a8112f3b9362057e915ea8c85887a0417d02914d848d44e22070b13b275f85f94195a7409a774e91e206815fa458a9909d5c89d2e64221a9092195a7442af4e2474d714b485ef2b10b0f132519414ad3b2740942b7))
(br 132
(k 6 11 0x2645593228d031d1cac9039a6592073488a340d457a40e3a23c6497a9994a6c2ae3b191438792989adc11eab688992ae3a94858532e548592264a317294c3c5ca7ca49465b992a3afd7b0b)
(br 123
(k 7 9 0x2142ae262acc12f6171d040ae49d94855902c18e88f3454b1908526a5bd2e264d4d11a260ca46096eb9878a3a7c275564c97abf1730f85bb43163a769465b8246a2c525285b453227c6290a9109fa3840d463aa311642add7b0d)
(k 7 12 0x28c51d4690a7c60a5a90c7d0f09f6095a21498c55324eafc97a1a2b5134366a0a35e993154364e62bec2ae3a529923b4264bd2aea31d09d2b97649cd4e22645faad3621ec11571d11d68a94c98c82ae3a52a3c8ea5e5fa658a1ca8728c2b519a1a7d0f076a64c99bafe1703))))
(br 151
(br 91
(k 5 6 0x2569921eed28301132415daf7286898bd23def09)
(br 76
(k 7 10 0xe58997f0517e475a3010c980a12828bd394d18e90517e68c064e7120244e0a44e12202bd3463a4ad038aa6c8a8f780901203055f91522a8ec05a2a922a5854123ac1272a4a460a2d49712ba299c17f1da49ca8f2741dc6f959ce02c5)
(k 7 12 0x137217da3e8caec4250143901425199db4440cfb5d8e568ac42160276901485f61d49b46612c90812460a1a244ec28180905404fb344bf93901206ed3ec80b44e21f70519309103014751510964a02424eb134daf4818bd8493a22a8e88510a7552962d12128bb251ead0ed424e212b098c84ebb5191f6768df05589011db0542491212955e876c0d0112b7692b37c141be0ac521215d4e5726f82c6526c1)))
(br 156
(k 7 12 0x3dc8090168aac809627b8f764a3c94a0a4dc344b9326333f818345624c89f9eed15ec344c9f7059383ed92405055eabe2622afb1355ec349d9325ec063ea31f68190f40dda32464c0e324d6022573522e2149123df611e7719439cad332731411e934288b45d231982b042570d44c76c3dee21a5ccfc394f73e9332744c2e6ba4852b76c3e0ab7)
(br 161
(br 96
(k 7 10 0x4d52143d192322ac4f93a27d0b2176c2c8e91d1022055735326330315664a6a2ac51a3c4f91ed18ec0464921768ab27e3a276c98c84c956bf10f76a1c769928f2421d65a5163a9f8588f17e855bc248c8b795a1e4a51d4c85bc661248490caddb05)
(k 7 12 0x308e64b8a0a53050e70117e87a270917f0d4c9f443e0227e9493f93a569929e0a2fd0f84a0494a3a89a1e20a9993a3c829057b8a0c1495c050d4c8414e70f5390f2624fe430b2622f4a11cc9d90a52f7768bf44c436430f84a14a8a7e8182766ab12944d5eeed8c91d2d4559350eb1d47b460219276c64649daa0c7c558d147c7612ad))
(k 6 9 0x8993785a071d1495053d8e8a745c45d033d9a889d0494b4464a8a8ea6b177bc649a9371a28f8ec044de1645c3ac763309)))))))
(br 137
(br 111
(br 123
(br 142
(k 6 9 0x4342658a4a50d48c8ccdd7a8b05e8bd52a3c819a877122bf86d2c45a5216ea9244a8a661a264912950225d732b10d4ad322658a2534b5155123d9e2dd729b)
(k 7 10 0x2748cc5d3508b5e9321c52634537291353a9215288b5ea521164d522bd8c852d7b3586ce4a08b99289aac45caf632232812748cae5da3b40e2915ecd61a2648c9f44e8b74bae45b90276a6e532b18a26cd1314275a2a5a089118a14b515d28167a966b01))
(br 128
(br 82
(k 6 7 0x2752b081549354ac8f4db3c459465a93d273414449ccd53ad10ee499270ef357d8c5458cf22e564441792b6791c3ece536c7)
(k 7 10 0x314754ec44344fb0512231d0d16a8121a758e852cea9b12a5a8eb2d0eb398893743c3153a26d8f3982a4c548ea284a982847ad6225151115248cd502cf062d665651539689394acd10a95f87568c355e34406b68c164e4ac4597f0d62d65224752d23c6791141672c7057917394b6228ec353699))
(br 130
(k 7 12 0x426534f47c514fa52c9c30525819279a8cf26b1f479254d53a4952f4d49a8d7276392786a4412f4993625e9db1d4b5181c74a5894ced35a7a7a4ec7b22da221b251a32921a9318e94a1acf4dc3c4897a60863a947d218992c4bd358712441dd194eb0422d220e29d2d6ad99d36c749852a8ca90a51d6a263a44af12f9a8752453624f0d07520923353da759f39)
(k 7 12 0x90a1b0f045cac5491162a6425d7246522bd11162a94ae2744453548b04b913662a64bd358d11323ab149aa2c9a9521231162d2c344ce23b3929f3518f4123b4b3a92f273112a31d4ca6d26276ed07b4e8a8bb51148cd4518a8ced22445354ec649aa1a76852d463aa967c0c9e9414d511a79114d44366a77488cf4d89a937151325297b09568754a4b1222a503aca61a99252889521d4a5222919ab3e72fb))))
(br 123
(br 116
(br 103
(k 6 10 0x2f4b10ab12335a7a8623e971708f26d7b0917a9494b14b3908180aa66afb25a4ae4a26e522a63a99091136a33087ba58a2a62a1a6d0a4b44392240cd552ed)
(k 7 13 0x9bb145b8f6bd04dc7532c711d54c85d1cee17b354a5364b422d7b354a51d5693951c48d2c93a16949479ad844a51d85952ad1da45c642d66a9485acd529a3a6ede4a45ea52244a59ace4968c19a8c194ab42e68260c769e8f12d76a3a11e4292e5a89963a6e530f1254c87b5284ad2a594044dab57aaf))
(br 146
(br 71
(k 7 11 0x4d4f926a2f455ca448cd61a1173526cb7315f33914b9ac3c216a1a9693948b12466ae514526b392075109b81d069e30445d454115b31a5c742331d7282ac8b9cc64ed9a867d2df24e44d9225cd445fcc44a4bda5d861b47)
(br 91
(k 4 7 0xd12643ea745f9729318e5f8c787a6c5fa8c8b)
(br 81
(k 6 7 0x2f47b26afb0d14c89b49d395eabc48a3a1ca9b21a915eafc31d224d48ea6b5b3d91d2143dce53647616cf)
(k 7 12 0x214ca57a4c5e99e9b15e5f84dbe44dbb59e58a7426c0f6418e34f33a459e20c715faac26c915588ca1c8b19e9b52b1c2ad22106b14e895c3cbf0ea76abd26c1282a382b4d64a4f7433888b296cf01cc3522bf8582b4677c8cf345ca215db2915e5f8ed3d89143ce5a1c34ab0ce122f939686c74d92b26c7cafd8a99))))
(br 156
(k 7 10 0x2648ba32c91224c9f6cf2324d5f2d108f458e223c9491e9934536bd1a280847af6328eb049497a10f42a6d322e42528587a6ca5688c72524363a8ca3d16b71a22bc8f5e886a3aaf4c8991f2d16787508b47838a2c7d57af457a64cfb58994a5f6a3)
(k 7 10 0x1a26b1ec86a0287a6c4067a45ced8c9093e442d1eed9890b96867bb4d11da28acf43da319052a447b2f5a3019a838a1c7c9ca7b42c2bccf76a6e52ad05ecd602948b70bd9aa52af358ed1db354a4f612984a328f2fe162533d17a32501464c242d149096a4ac9498485a2bb4358813d956206ab47c76aec1))))
(br 129
(br 103
(br 136
(k 6 8 0x17219d3a2755627a9cd3d477d88f1ee96ef12a4e855d1e4e276721da4ca44b9a8827a7448ae4494d14eb1e9671)
(k 7 10 0x4d45a8c72d5f3314643b6a31d04899d1e5458e4e84d53a7b11da79a28cced473913a21d8e21a63bbc122932d8f6a94c89d13a7d21c1ed533b51cbc2864f0e26748891638ed4e87293b4325e7293a33bbd3249c568b14e893a32ab4899c56922c747868c343e9229d0f74b13a728919a84e53b4f8cced4725))
(br 73
(k 7 11 0x4cb147188afc27460aac929d26fa7a1e49463c45477799c314c14e8e94461a5c9ec2ad8231e1e778990ad2647148aac4ca6d7f43105132a90c13e932c5958d13044bb15f617267132c74dcbc4d84c8bf3ed2cab1329b6283e8674ca6d8e1723ec65828f)
(br 53
(k 5 8 0x12b2b4d138897628638df3b4dcbc28d7a6493b5048ace53230443ae67a4ee324ed36ef)
(br 43
(k 7 13 0x18aa514a3948bb7a449d2567d8674d867274f60ce45bbc4d97ec50d12fe86475de62872a448b4ddbe4a990e59d8a523e720e2fb1533b2769b97a8c22d8a77845b151e18a91274f611e752ac31d367798a99a3c442658e0dea562909212a31e447a2d7ae904192e2651e5b9d92531447bbdf63bd16274b93d8a12e4475ca8aa4a9aa4556c1)
(k 6 9 0x3391eb920a9db1c60ac486860ced8ec912e28cde0f2849833b47af42049174982778c53051eab0c7568bd749822a49b4c8a51824da64466764daf51e43)))))
(br 135
(br 69
(k 5 9 0x4c5d2928a523277d1e728f131749479289b29672b718a24a749832931cce304f61059c9f56e93)
(br 45
(k 7 10 0x27447532c721276a0ac10f9305320f6f968ce47c8a5136cf68929769821c468aa42f51e424d194842b3c67b461a4258e9b4ccbc26dde18e62a64c118a60cacd10934c90a9b82c94828a8c1482c053217226e1abd1370584848612852bcc11deb90f697b3ddae9)
(k 7 11 0x1a23ea5c47855ddf091deed3452ec1232e91825b99e304414fa76add272b12a509325a952264936093a0d15b8d154c157233ca5a4c82ae474a5668c355e7b12e1f2c75687c96a76a12ad15e63a665e2d431cb77cb447c882c355e0caf94158e999c8ed0c768a7242c164a1da8495ebd10d3db3c127054cb1dd29b)))
(br 147
(br 81
(k 7 12 0x212572bc20b554899280a6433dae0aecf809092124353268c145e8af9c9aef917a2059e13af9434a29225295ed14cc06b66b172284759488495ebd1ae5e97e998685fc36020af3e9330d828cf213292123b97f0d0ca2455a9d7c9ec928e90d167c46030b2d61d29c8df231ec609922727d4c98eb6435233e45cca45e884af57252d1cae4f4ad253398f85e99256c9616fb)
(br 87
(k 6 9 0x4c892d1d1e5b0c12b57a5291121d326b08723caefb10d488912122b5f63e50d3ea3d921849d528889117ca759e222e53e49d22a3edca4e5f3291925451132a565fc35327b)
(k 7 11 0x324d13ec809f22ac8f5e992ad0ab1ca82a65a21330d64885a569962c444ad8a1f6792032d21b095eba455885a64d182872a3c258c72f7d8acbeddec112b7c90b8292b5cadc15a529ac33e02264ad7caae869789915a5286324b1f4cbec1230592a230b4784ca94f91064ad4a4ad093ec156ec7)))
(br 99
(br 132
(k 6 10 0x609330b1f22b4ea4c8ad52bbcb72161d49923256a95de0997295b2915a80d06f62b44c94556982c9132f9b7984324999789b3bcb7a78f93247796e9986a5c508756095a828b742ca0bbd3255d9315)
(br 138
(k 6 9 0x92c2c7294185a648e9925053301068b0426cea304d1728af56ca5322a49b49592fb0fa305a226d323ec57a65d216ea11f6c115272a667305)
(k 7 10 0x4444da6452862937114cc0445a4a26d32f90c145933050a323e8e30492a64a32ba3efb04393645d2e223246494f52e229986811f4b67c45f614ad11366288897e1699122504d15292f33d414cce48fa5e9723a6494a23e97d051d4caa6032d22292911474c986864b0467ba447d92a37d8c13a6021dea519e3bd4aa32ddf321)))
(br 87
(br 165
(br 61
(k 7 11 0x20288cb43e68f250f9478f91df09569420f930a6c424ea8a8c1445caef4c953290a574a222027cce5250e294c45a24144d672f93b438c459e9d20ab919224c50b243b6a23884d97f4777a664a748c92be9351e230d)
(k 7 11 0x870ea4ca6cef1362f4a5264d61330d1326095d16438e949d5c4050549860cf4d1202ad35884ab448c92a4e1a994dd0c3e848c95393a8991154c9e4264bd4d9de7d358574590ea314a40592ad880c5407964bbe4b09a390107580a0a9b3ed268f))
(k 6 10 0x4daf496a729924c2f4c992a227b056b25364ec64a6c2b94a649268b0c22f62a7b77c247289cc453a1d251af4c92731186c0490847b1672f9))
(br 81
(br 171
(k 6 10 0x21b2f21abf1151329d688bd3461a0574daf51e17a435329b5fc045b9a22a57ef90de45888a3a3e50d4cd6cf63044b61a84af4d6ef04b5dabd478990fa4787d948b796af5df0b)
(k 7 12 0x4755f51c2bdbc2ba3b0b11e394d12b51117a4c91e43c96161f339548975bc7c474fa84a024945b8d74cc25f2bf15a6b9ca1aeb721ca39cabd2085fa44d739532ef1293d87ca64ed424ae0e2ed24a8112d424e592a22654391ecf))
(k 6 9 0x10b13d344c11ca7cab6861a27d5bc7c609322b44265286b256eef1325e8e53a43eb062a3ec6497b019683ab2474af6128f)))))))))
(br 129
(br 92
(br 111
(k 7 12 0x92a469ecf2f46b07518abd122cfa79ec162cf2f6461facf88bec8e851cf762a7cea1da2c47b4e93e710f6a96787ba4440a5d7b2b1218e86512e48cae6a549fa48451c95a063af71254d522b18caac2064284a3a5852b294b17e80f74747546bd24a1d6ca2ea8f9aac6333b23288a3a2c47b3a88ea94b19d9569b)
(br 136
(br 103
(k 6 8 0x1f425f4f7d99c1e52648882d3d274e9ec5394a262fd14f979099ebbd261d4931ed3a850fb3465e85a4e8f)
(br 85
(k 5 8 0x2d42d51ed109f25cba358674388723cef4291941522c1)
(br 73
(k 6 11 0x1d26709b9296a790673294a1e56a1de87c85314944d85f5dcbd0a8727b170d738895b5dfa42536244484fa9d62c140ad2f60897a1d0a31cf6274794784d862d3e0a749144db44ce75)
(k 7 11 0xbb0ca870fa4ec14479d48b9f65388f21dde628850f21e4ce872168f4da94849da21c959d56a8ba8e20ac123c1e60a7b538790f27120a408f23ab04438a522ec51d5023e99c3e8eaa31ed763b4b51f4848fa555595aa1e169f))))
(br 126
(k 6 8 0x22e60d244ad4f5114e8ba466507d988a727a50c5e6aa51ca0eebb3964a496ca3eca745e6ab107494e5dcf62e13f40a9f49183599293b14a40a9c5dc5e3305)
(br 116
(k 7 10 0x12717ac535c5e9db0f11e53c9b4ad3e5661f0b16a5385519c7905553a066a3eca75ec845897a0a8d3d3725083388f69c87b1d6a32b76c343bc9b5e92376c24769391392acd62e424fb9388149d5913ab150493a1662b0485c264b05)
(br 96
(k 6 9 0xa722e3a84ad6a754f92113e47bdd571d12219c53d0e7e28e754789aa7450d02c54f9093450b053c869ec511d0eb09a18671ec8f0ce3d97e9f1949c1492a3a475059a91d13f25859deed)
(k 7 10 0x49cf6315275594f859dc245564251d4dca08c34f85a771911d7b91d3c9629b1562ae4e4ee3224cf74d90f474e585b4484a1a20abb908ef2f63a20b0d20b2117a8294f9dc644797a1f53f1d9c843cec388bb4dcbc7d8d114f199d93617b1d396168f0e28591d2167d8ca7e4aa3))))))
(br 107
(br 134
(k 7 10 0x192fd1355eba42fe222fe3a85a64325fa10abd748fd4ac9b125476af0b4c8fc21eb2828c97e851d9eb588822e769ca6abd749ec2657e045cd4988e311b5cfd2324a8e932495633b678991232517e4d44aced9e8b42592a3)
(k 7 11 0x92be505286931d2b120a7ea7a0ce50edf0b92a648c93224a9ac6562495272131929e4964f0b10b24e4a27c938cdbe0ac127226a91a76a39285f8812460b257eb3c498bd306160935fa6c464e70ba183bd164d95c1928b17a9b7789b2657e6b13660a4c564e941582223593a5de21c8b222414aed664a995fc2cce4ecc90992bafd4737))
(br 132
(br 77
(k 7 10 0x4748a827d7b3b908bf28abd91ba48c8a590a3adf0c72ae621932117f239bc448e85e99263c2e861ca64cdeb217a9f17a4cafe461de5f95c3463b6f068c754b0b0a340aec4cb2677250c73a891474bb82856a3ad111d88a4a56b1d4a0ae49b1d323bc6f21a8723b3b125408bf3bd8e86a65922444c9d292a042bcdc21c6f519330d23d7b2f)
(br 119
(k 7 10 0x5fa7b1d23217b3d938ed90b04a3a3228eed9094193ba43957a15a1ad7e996482657ec985a3b2522a4f4ad5290d1763dc55255e82f69ebb177217682fd3325649218ecbc27f251927321ec2255412634712a528733aa4b4363885a1c5f91eab1563592685a666f11)
(br 133
(k 7 10 0x1454645fc749b91da1b045598e2fc5fc566f111314dd056089f24e8f5e8bd2d488ab49922a82a457ee924e2948c95ac923a8f20a47502ac855529934f9d94f2b45e9a28f2fe864145f9a27289964d666f25)
(k 7 11 0x27b17045d7e9f76a0b211f288a0b250f6326765d8c93461a2fd571d105b093d4755a2555547505609057489dab2f9325050a555c764a4942ee4b110bf92b24359eea399f051571d38c9c1be245d29d1265da3aa3b060a2c2c12462ae8e515619db7ce909da45be74a4a1bf47a191d7a244ad26ec16483463b253a54b19))))
(br 142
(br 77
(k 7 12 0x1391332f0c929451a04d19d8e5314bf34532102f73457b251327b97e24da2df20a7b9115f86b152bf6faac7b8e54c83a956b5266221bc1be722a26f92af499518ab2642d5264cb443dd22428754154349932c56fc349c8f73455a34622344a120a689e455a0b51156f7928bf28c928a2aa325499e492a5ef74c9051e4990d6ab0a79de5ea1a4dbec7)
(br 82
(k 7 11 0xf720a315ef25444df062a665e3dc68a3d5a19f191467bc2c51bbc3dd1ec5146d1928c56fd145195f4bcdf95851aa69e1474f778a7a572f416c61326fb1453d2b6faa44bd5a28c68c164a6f956a215a51a0b2518a77a64df3c8a7c95eec7)
(br 85
(k 6 10 0xcf68d0c4fc8f688a8b451960c948cb7c233576092b1831911ead928a7c648c9532b6fbdc0ea72b4434633576088ccfc86d4468c9c38d5cef92a224d5110f725a23192a5bebf)
(k 7 12 0x17a4cc9424af762b7c649255e85e99e629a32525680cbd322f47bb15be732763de729793b1ed0ba195117f0b17af792a3c1a2bd51a2210549b14544d64adeebd6f92b32485afc23e8654a16d10d6c512f629a2e54cc3437c3dddaad3d87b648c1498c514f4ad8af71468297e7b8bf60c2d32c7))))
(br 82
(br 147
(k 7 11 0xfd3a49933c92b443b8be7793d414f747892a22415fa671ee8f67aac9c9054c919569413e64a24240af4c5748679570127467976e57ed1417ae9264a32228f2b8c5358e9495ee414fd1926898b2518b1185cdc3d8aa20b2522282a6497a0ad1a88829ec8ca3c48a7280a8d3ac7)
(br 152
(k 7 11 0x37c4299e43cbc5e99f231fb0b45c3ed0b8ba3c495465693246474c2d7a2231924a88c2da2116e922299222df08b889118ca3d8b3708f749be4951137da210174a228b62921464fd4459eab16f9d92b3be5e3bd2bab9214468e21c95232a3a78fd15a565fa8899c3be5e3be227e8aa87b19250ee3f59e51c8c928856fc8519a88df44487c94959354ee1e0f70f4ace64ad0b1be7db3e46fd3c92f495eec7)
(k 7 9 0x18a7e89ebf456c066b1713d7ec8c15a95d0482b46172515224a6f4d8cf2148b26c638f245b15be28a9b2ec3c88b9ab15d3210a2a8e720c764a8e4a0c751a7b410a364ac463977057e85128a812ec5150248b15d319)))
(br 77
(br 85
(k 5 8 0x45519a0a4c3a57b471d2928bf6fcd437e428a8f792bb49ba8e3467e345cb11)
(k 7 10 0x144ed10a9ca4a56b2427ce62b91e23c37a8e1ab121a4785aa3c50b1d2611e6fafc4451ed158837a8c768fac70bf1bd470d649d428d921f276a22d1478a33b439563113261a444769f6c963a1c86a220959b88b86c458a44451c35921268599c793dd8e45463a148aa1a17f0b889d5a299216978ad28e6e26b1546492c2d1e116992723264a4ca8e1abd))
(br 104
(k 5 7 0x15986af492be44365e2f4872049918247aae4b05)
(k 7 11 0x203355142ad7e7496f42d622c4bf728b12f5ef251fa92925192fd1925ecbe1a182f72ee0afb13914725304a0925ac875b2bf56221a5897efd6488cc950d5e8752aa92b3e224e440bf42e8a340c945d8bb51d8b11829f45160242dfa45c64c2e4a4943dcbc929ca2157b592167b9cac98684f97e679ac63a1a959ecab0e9aa9412b33792c2e222565f9ac92bdc92c2e0a99))))))))
(br 125
(br 132
(br 126
(k 7 11 0x1d41466fc8d8e25275194f7255829912a52ca7a6ec72ab3f3ac4494a4a31ce52ee3e1833f3964f051ee20505445be5050123e93b958e22282c7d270829ce8a5ccbd76a51279e92947c5dc8ca0a7b2743894cdc216533f1222774552c7caea1b2751810f3fa2c8ca2ca5ee28a8114b5d13250922e514248c365ec9)
(br 147
(k 7 11 0xf94147114a5e8a5176a3af4f2908a57b8f717a52aee0b6129277a0252886c04ad3957a4349eb959221abd415772f18e3947b90d2e547475e8acb945ed1c5e90ebb7c8c118f472ee0a15a565327921c3e521436b2a364c9414b3d4957a17263a165dcfe0ae9)
(k 7 11 0x33cf719f11105689ee4159edf48c5192e6f8cf2f55a8099217a82c851120a3a9024a5922057b515dcbc3c8c74384cca546748cf15918e8756894aee7b1f888bd25c4a53639aee5eef09f6497619ebb4a4c94158e51dee0bd9fc8c5ec845dc95d251c649764bd2c5d88b2eca61a26397687484e93388751cfe230b)))
(br 147
(br 82
(k 6 10 0xa318adf3f44065e0adb795cbb92925748c718e3995cf70ce97aedfb1709ac84959772574901324acb1cbb7ec2c519224949c9cafd37d8e689254e4a0bf4e928290b7d8a494fd3a463b7d7705)
(br 92
(k 5 8 0x216e9162fd1fa6fa5e9496213e56522df5ec349ca4a4ad392ad827e89a89f95c2dd305)
(br 72
(br 130
(k 7 9 0x37cc717a68a3c6faac31c8f929fa2adbf351d217a55d65822c4bd17a3ab45be4b0c72ad825e97637da25d21a3dcbb7e8acac33574941282809a22eec315202688bd314bbb0c35be1d27713f2b09f37d8a5dd864a81)
(k 7 11 0x2f4f91fa7bcd42c4c908f7b977357e8c956cbb3de4b170c12b2b14d472a6ac97ec2c3f592182a3282fd37d6230472a56c92f455ac458992fd1625857adfac9d3150f90e67795f590af64a3c9a97a64a8e4a22e3de6a4d53b0a64d15eb2c97e8bd1464cb24d19785dbe415c3baecf7acaf5bf0d))
(k 6 9 0x4ec14919593a480b0497b44ae48dee991d2979014792111f258aa0a4bc4c976df86af4508a1518a322aad4384062aad4794512f3ea8b0d2b292c5532c9))))
(br 92
(br 136
(k 7 12 0x23e85cfc498eaaf31c85a8c1756a62a6a528a324c9b3aaec5d8a533c752ed360ce51ad4a518e519d4bb778bb62cb463858a5c4b94c8299ca39f92ba5843b148529576fd25a25ebb25acf4d8a562897962cf7eb7c27f0b0bb28ceaef9683ca95fb31)
(k 7 9 0x12b969eee917631c2eaee6a2ed4a58bf4395467b8519ee26b3f5dc85d217735262a5176b17ec2c3a9ca5d8b19c87b8a3af5469b92897aecf72c5fa09162af5bf0d2721772f18ac19093947c9f92b8fca49cc95fb05))
(br 87
(k 7 11 0x3f50d0c7122c97ec54629fa182fd1bebd8a8d12f61a5718a5e91521afd64a9c5691574894cd5be29497b25facf1822ed376f8769f32512364bf42f49991b7c3f59e5e868a45014c8a14052164cbe1a41535252126fd828df9acac6f9fb238a877b047ba3c77c9462cbc30526175054c8cf31cf7202a919e732ed4a21d2f0e6f764bf62f45)
(k 7 12 0x3dc9f9eee913258bf44fcf79784fd925da8cf79284bd76b17e8f9265bf0d074cad76264c9639253f4e928e7e2c5bf1519e5d84bc548b18f2da58cf2ed374bdbe1becf2ec63976458ce51c2e7f1124a7490b7e91f24b0b519250ce47896a7f418590b47e0afd639056f8df0f74fe6afd1d277c5c4de5a9f8c72edde27edf2ec9ba7e8fb1dfb112427b8f7748c74fe2220295b1cbb7ec2e62a5)))))
(br 133
(br 126
(br 132
(k 7 10 0xb71ae810c13ac4431e4617f553964e26d0f35c38b96521cb374c622992aa948a78e7298fa4b0514987a02728f7105a4c3c93ab30123ee563821e1f4324b4f2931f5da944b852e6e8fb94205225154b3f518514cb3f132c75f9eec9)
(br 107
(k 6 13 0x64c7c4c8c926467a544cba49aa830539c9c929354e92504eadcea4093264d3c509526097473948829cd730f0ea828cf40842ae54abb)
(br 92
(k 5 8 0x11121e7297729176518bb9490f17735528728a6bb5892782c94828c13a66a43cbb2c65317)
(br 82
(k 6 10 0x19e8b31cbb8bcd52d18e51577251019aa223246387739b954f18ea789d4fcae8226a53e574113b4992c9c8790f679764052b2b30f1326795987c8c87bdd8f31)
(k 7 10 0x5318262c142fca6b113e3a99ec91822574158a0a4ac7bc3593170cf1d562495655051164881829f432472976b23dcc914f72a56c12fe82574e52baaaab25fc362282a643dd5a62a2231cf71ee3dd5a18ab787ca42de7e87c45323dc87b3c86aed629b)))))
(br 116
(br 123
(k 7 11 0xb14a4ed10f45a421de4a4959ea512b2464b2721a43c678e693cae4ab9123485255e9234c487c85db0926e26455b044966e9aa8acf132c54884cb1442902bd26acf4d8990479cc85a0af4a5a7e9b921a2b3d4a23c4887723d0a5490c6793e1d4a5479cca310a62a5d731d)
(br 135
(k 5 8 0x90a4ad72421ce4b0923c90a4a9d1314d95d495056bca4848a4c263a475da828a4aee4ab9)
(br 147
(k 6 10 0x84a04488cf52a8c6ba5c3ba564799e7326e13a739589aa82738b82fd2b4fb04b493b4112351928a318a734c91d4961305)
(k 7 13 0x256808ab8ea946b9de2e67e9714a5c8a53b63aa30d72e49d88b67a95de35c53c81a2a95dabb27e045d3e7e9945ced0999f9da9b8e8bb6bc547688f5e99e23b37778a7a7cbf26ecf24aef25e96244872745e8a2c8d214750a8aa04b92429197e2f55a808a517e8114aab8ea2c90a5e7e3bc92892a3b6f9da0477ae451642919435ccfd7709))))
(br 136
(br 118
(k 6 10 0x11d10d90aec455218e93747e12c7016e9b77cb6624863a12e5dbbe134b23a1774f84972172639770943cfc50d1d639730f)
(k 7 13 0x5284a96a55a1a9b9f8295a2c78e9af2d43c5a8e5435611caad4c9a219eb523a99346b22457f2707d90814a4cb1c974dcb4a096a8acfc5889b639730f9892d19e4ccfc4dafc2e69f218e92d287210b9a1c3dae4dc3993750d475712121e870f17e22b294869e15c4c99d3657451c550f3f1374a47ba788f15ca32ec974d9553950f43955394c92ed0f39d2e12ef))
(br 146
(br 123
(k 7 11 0x5250d2ae8eed039a7ccfa287352e9eb915d9485c936bd09e42c168e2f5054a61f0918248916518cf4d886d1419e5fa6e57514292b05ea7ccfa2cdd4f398bf2b623e6e086458e68f2dece9b17e3d96e5043e972278e6c147d3e971d0ab12284af505a382fc9fa0c165625656a7c5057a2b5828f0a350922cf05590c86a8d22bf8e89ba7c8f33dcb27)
(br 130
(k 7 10 0x31c5dae4d728e8e97651c39cdd8f09060cac609734f6ba3a1721727368d0e130f0959ccc74853a4ad6514f95da40ea4ea7d73216085093a4cb5c638a64c88568a94369322644c8e68f2b22057ea319da291a88479944f91ed12fc68cde1327)
(k 6 9 0x17a94c251d1095690947546bb14a8e85fcec9b21c529927384b1c4c4acc250e908d758c3c5ca3a4c4b9476960ef51cb452c857612264d2cbb133154858e2ecc1172d74761eed)))
(br 161
(br 96
(k 6 10 0xa33950f2328e9da3dd0f3b487b460ab91764161ed70952d57a2dc1cd2ac97789d88f3bce6c91467baf68a0eaa38e8f72ec9da8c519ee730ea5697687a1dda28ca5a5cbb1cc7bcdc9fc660b09)
(k 7 11 0x13f82ae482c241db212c45ca3b0539c3c0e70914aed90b1c4151d3448ebb642294ef0998ebb65a1843aa5c4e9728523e53dde7384a8c484345cb29a78993b662214a50855ea0b1984bdc117639465da9451c760276852b44ed7b89731cbb075528ed43a8c98a5a94bde12ad))
(k 5 7 0x25645e331d26f092128ea56ed1da465ae252a348612ef26a2f6126b8c723e3b01))))))
(br 145
(br 126
(br 132
(k 7 11 0x1290ad13ec1889d42b49d5bbe439491458af568569ec6fa2d8e1464ad3d8231c7c9ad4b1228b5f8f72fccf4da64136992288cb946d21a4c9944ca16ca15a87132545414dcbcb2bdc4dd0d2665e8f8916787349d5ea33ab245850140a227285664a2bca33de8b3764899098a8acf309be8b065518e55652b3b07367a6d8e2e4286a098481439595052ac70f9a7a2e8fd1576a5)
(br 92
(k 6 8 0x10f22ebb37d9f3510a21d8b110ce4e89aa45be0cf2537c7d5dac44c6b28c8df8886b4ac33aee2ea5)
(br 82
(k 7 10 0x4051924e15e6fced9e3dcaf37d8b3709fd06763259e37c3dce6c933c339be57867162df40aee2f45099938e937e764651167a74508bb9390f4447b8ae8f8615da1c88b3c1ee1e95a666212b3110e4ac5c51c6676c7)
(k 7 9 0x2827533c358b650d77170b167b7c679014c537434d61925fc34f69916e2ecc7284c53a824546cf21abb5890f3dc3dccf87b1d329b18a255766788b0fa43aa44bcfaa12763a92f28e1a9164886b2451b1c80b3c3593d274c72b30d3dc9c95894cae2a86d1532af))))
(br 123
(k 7 11 0xad37c0b7265f29b639724944dae63b0f18e0a58b9329d93839916e931e3b0110e2bc9f21e960ad3ad0d1d9389d3a45eb04df0855ea8c4e98e7b17a33dd26fa2e320d12fce74b5b81d4855b8bd56d0c8c8bda1ba41a2ad9485c8e6d15e9f20e7518ec953709)
(br 128
(br 99
(k 6 8 0x45d4abb0994d91752cc43a9325f9d233c97a4e4be2a9968c744584565e99132e933d3614aad3a57709)
(k 7 10 0x4549b4244d88b60932af182425d32724e49c8ac25460b70f22c6b92752a8d6e35c5dc9e2247487b5d270459772d5ec25d2812124464e5b87298a2fd5f2735d094c8e91332713b51b454a9d1274257a26c7313693a8c93abd321cc8b17a399366ba8d6e4b45195e2d5772788851976d74740a32ee869b5ec25d30d))
(br 124
(k 7 10 0x93ab493b7c5196e6f8688d74ccbc5e89948976df93c3431e62087a1a5ec75692f2f442a6cd75b91d13163a95bf0f18a43d3627c9104db1d4a7514b26d8e998e90f2edae4c50d21b5b137436b66b0b586aee4f1105fa8e966f895284ad5d92f0bb87d0d362ec35cdc255bf0d9385e81ccd6bd4c8994ed2d6f09)
(k 7 10 0x13f43d4b18f2f27ea58991327b93c442e61e63916e91ae4d84ca6d8e45adc458b909988abcd7a5830a2b5b27e6b33d36a3035a7c87a588717e9f5d93744463a1ae914b5f95e2fc74dbd8e878ad21ee95dd0d36294854545297abb2ea2bcc72ee5ead146638a55dba4254915eb7e3309)))))
(br 123
(br 142
(k 7 10 0x7310a539da5685ca5d822bca89cc4165239a6d332f135182c52de96315195450a0c1ac973054364f2526e5598e14b45a0a2e565350b75ed161ae90912949914a0e6c54ca044c90337182548ea4d94aab808990856796a62a6c0ea5ba153610b514bae42a2996291924b515ea461adf)
(br 92
(k 6 9 0x1d25ba4b2908194bf4244aca157a0eae937c3944d92675a7ade524e5515143ab7c3aadddb0d1264094a22e494ed33aac0bf4f8c9fa936093f2432f47c68c9c4d868a052e4185f49d3d6f05)
(br 147
(k 7 11 0x20c970df86a0a9f32437d2abd21a9921a4e9327b26a192fd8c82d6df7cd14b5ab325203358b8c94d4e91257ca647b0d12b2a3af5f22ac39af66adf86899344206829abf41ad325590d3dc960a9123233c39abc315fa9f0a2be49620d56df8b8fd13268ade0aa5)
(k 6 9 0xc182c644149aa3273608a53e5be294399be557ec5c6481ed22df5e893325330d03aafccf9487eca61e24ced2529abf4769624cadc948759a9dadf8689aa027eb1d4b31))))
(br 126
(br 139
(k 7 11 0x43cbf28288a6adf082a05769f1825d92641493445321224cafca2cbd92af24e57893abcdf6282c66737caf39d157612737a3f0563a944bce99a93588888a7ca7a4e0a18e5dc1511528a558ae48a90d2e4a55d853b24a525286972938795b2ee4ed7)
(k 7 10 0x2bca535c37d762ee4e2edae811f24bd922c4c99ac345d8c9579253049914eb7325af291265792f4ed0552b1c5296237e221d2494ba932c6521272949424e52a782ae47c875888b99494516e4bca452b1e0a0b135e530f14abb5390528a4158ea521a94b5d324453522258ae431e6a88a95bf1f))
(br 130
(k 7 10 0x35c3998eaf1828896e4467e305762651163c7c2e4a51ec6398a998884faec88c7d8209f4e8a52655e6b08357b3dd21cd115bc9c3a4c75287496f0d0993d96ec79385d8bb39d0c9a8c12756f291d25bc35ae1ec31526c1049b15279289b2a5dae91d288a4a306724463e13a73538d749add730f)
(k 7 10 0x49d290a8c464e6fc342a5be2b4a2b7c5689d254a56fcf64f1716e889be26a90b7c9aa7a6bc450235e522bcd71aeb7067a6e62df86c3c32488a658e4447ca22df8684ca2ec7095a2a2edf1d24e89ab7d8f0f5290d1bf4557831e5e31dd2514c56fc5e3a284972748899e5ea543e8d63da6445e22315356f88bc4456622df4a911156df5f888b7c9974a445b8958888ec845d8e663956956f89d74a964f01))))))))))
(br 93
(br 141
(br 107
(br 129
(br 103
(k 6 10 0x2a42c5f65aa543f5119ea0a90a9482a844a8fb549253ed4a8723a5088552a2c1f4a140840cfd478485723a889fc9aa1d6aa3)
(k 7 10 0x1352aea9cc45297a3ed0946cf421cbd24b053d8b12f444c14c7431162f8e94ad612133d3f8a32f445d253fac4e22f48a9158cd05052871113d59551ba853b04ad36cd50f3f15210f3f50e1212a870e29b58afc8890b484137419e892d05d210b3d90ced4a09ba09d53b5884dba57aef))
(br 81
(k 7 13 0x3ed0513b4a5da10f157d8a57eaa49a935a98712dc2d6426316a7f1053b6a28ca6a879f87dc44ed4a8fb27e3f99eed54876cfcb71f62d5dab13bc3453a12292a0c2492a667724a44612a0d4dfa4bc416da9acfdf6e521a33dda1fa750eeaba0829d1a99bf45891b0d9a8fd426522ac52adca1a827588955103492aeaa881a4c363aef)
(br 145
(k 5 7 0x17a52c850d04daf61210a9b86a0eed1638b886d1cb1c5d9e4265e4267efb)
(br 57
(br 169
(k 7 11 0x33557351523f50512b1f3bd5658876c2c4d92b091364ac157ae910d283093ed7a1426d8287797eab88867aac4d887c854ebd76a147ea0a4154220aa75e89558b04a090994a2226cbd2c4a9285da335fab7)
(k 7 12 0x77d548ba576b25677d5c7dac21f676c86a247c5e9ecab9582f4955789567d862e4d5112345594e911da9093544a8494a6a768ab88a55df431054347dcd6a25047dcd692121a0a043960ab721b111f7353b841642869059ad5d16445052fc29e6a82c7c3b60b2f958828fd9ad0c60d262e25e3a6825baf47e8bd74cd497a825b8ab74bb42bd1a5b89ea54e955c45df63))
(br 153
(k 6 9 0x235faa70ed2247ea34eeab0fb23efd558fb3f54e631423351a3a57a41cfd1de7eb3477c84839fae952956222451fa77b3487a7ee90bd83c84c68b)
(br 49
(k 7 10 0xe51da9514e768cd2552184bbc5092a445623b4b12f5d213972a8444a560a2f505162a11125aa56427f084af55e3b59e9b2429a9359f8ed4150f8ba1c1629b5b8bd2c5111624a936ed7482de7abd27b1127a2f5d212a4dad642ed848bd3b511222ad162c17d8284ba9aa051112f9a8cd246228d7e8b12544d92abd14285142538bd57b060b53)
(k 5 8 0x13f394bd052c5c52bbe1621282af41754a46c5cef259fc5e8a721690a95de7b)))))))
(br 77
(br 132
(br 119
(k 7 12 0xad19a1f4f2b70b52ba14e92629d93d9785059a9ea5e852629e93166a5eb73a6a6731da888852be9dba54a64840ba57b03088cc4a5a8b29af94121b454f44094a5ed265e2345091a5ea04a51423e88933ade7ea32829e9d22fc42b345b95542c867e505454f48ed265e93)
(br 131
(k 5 8 0x43457af4e5252919dc3e5212f4b791a2c57cc618e5251850d6d90be5273f2463257f03)
(k 7 12 0x39474af45ec34499022e51a262f940d0d64afc57825642869f2636f97e3e4e52f43e5be630815fc0cc7af8868e95e9f26331e1e1be484fe5fbe45e913059fd0ca0a522f53d59529a191119ef94a4a9a46bd416a24a5051bc91926cf21adfa3882c0cf9434a8af65e5452f28aaaca4909ca18df25ecc4a3a52294bd82c96befb)))
(br 152
(br 125
(k 6 10 0x5048a96a86cd52915377a871121a1267718d0e12a64bbca93e6523e439926770fa49a547eaa59e4357b2f0e651858aa4e53bd264d4499463bce6950e651be6235f)
(k 7 12 0x875387f2fc875a895cbdda1cdbe14ea337c37c5ea9eb72f86818e86df87be47c9419584594f3517ee53e6462c61afd17a2d52b9f8ed2f65e1634116325162b55fc0c2f4b75a8bd2de823a5da3f50d0a53b50a295d21e4649f2cd5b9cea61cc252b13a6a72521aed0755b8549450ab54982d5625297ae914a648e95ea16061da1d56ab70ea434fa1f56ab12948d2061c61a85af546ef))
(br 142
(br 119
(k 6 9 0x2850d14ae91422dc4868a9ca161a15739a7286bb5d2931414f44456b554295b032aa9e8e9a490b928cf2f61aa3)
(k 7 13 0x92be50324a7ca1b5b0ed37d257c8205bf3f8287f24abf81d0c49a862dcdf86849a1424e82e98285fa4cad81cac52926126e995828d232be82e95e8b18ed234929da6324eb73914637e0b5186941728a11dac90cf769c45fa0adf7c9392142bd7a22d4ae91d242946a72d4324c63a526df908519fc49afe0707))
(br 157
(k 6 9 0x43cc61f32537ced63a074321a17ef9436469f864afe07071257e8ed868529da850f24359ab717a4952152ba4e6324909fb4106f6494b2524a86bb606ef)
(k 7 12 0x294f920677943435f2b50e95fa861f282cbe56284e977d04579157786398c429cc5367bec10ea5a0846c34fd9a8fd11afb94903435da14ae90817da160a41c3262afb0b15062a8cc0c7da0626aa0a52ef39bf42dd930d0b583a1a18c8733df6f905fcae8212650d02857dc159a2352312658aa48291a58a54589da7ea1a162e92dcdf828951be8d7c98c0de7d748fb38af55f45)))))
(br 119
(br 87
(br 73
(k 6 10 0x505170e23eced9a8b92b49512a909f6821d2b1486521fa869f2712b62f451112b57e6690743642435d31d0aaab57e5059a505d229642445211c52b09)
(k 7 10 0xb12943aa34967f121529093b51a192bf3a5227b1353b4b1324a5458a52249119a90a34f7330a115f90a9d1a2c4e94890d4445e95aed4a98c2854a2f43d942c927a668a0a22b79092124341445d2a5448aaa129d8ed45e8b21334bf468e92228d2f44851174a952a73))
(br 102
(br 81
(k 6 9 0xa723a6f08133cde3e509504cf630cf4744aca50222467a4449a55f23f4f9424fb4684d6c68ec8495529cc212f94d59e94a3b27)
(k 7 11 0x83a34b13254245d3b26aa0a77030a1429d25b87c9fb571fb5f999cd4a8b0f94487cdad352dd1a08a14329a068590cec216427352824cec4a9ccb764a9c3b87716a84a2e67b18b0cfc7dd7c3a9354759e2b653571559f8a0bf4fbaf8cfabddc7e9f23e56a18c5697275a0d8cbe12a3ba94e693))
(br 92
(k 7 12 0x2341ad1a58a8433e063a4e6a52c64d4ed486760e7170e690ced4aa70a73d9411f735444ed319113ecb507b9da9ced8189a94a88c8488afc3b522e939aac14b090ee4487755c744d6928ec9ceaa3077748849daa09fc77242425d267b1a1e1dd423a4a32fd0f1211daa33a4eea139963484bf14ae90bab107ecce6aa08fb949db451414ce425f9332aeafa86ed74c74be93)
(br 82
(br 57
(k 7 11 0xa2c251113152612226224c5fb2f2225383f56f41445133d0457ea545053d8494927b438e90914184a62f94452aa311d48942888fd19e55a0511228a1c74489433b12b3185ba47c883d8c44a0f5720f5f8e955155a0a5f632aa47e8b5f8485051253a1467a1287ba67721)
(k 7 12 0x3e44265e12b099e83fd8dd341127a0a7b112be4f6c69dc84254e93f853cee665253111b3d2229515ab112298a76e9818952c42f867b1ba52612a3e8fe378f93bd8c7d92b2751d941d28b24d42b5282978a0d0d4990a7a505d2133b1d04a4c752511d50511b1cf612121504d7031433a54e539d87f1d29ec0c506928ea8e4e89))
(br 72
(k 7 9 0xa129cad1521274356afc1f2869bec60857caa4bd39a8c3b4a2284ea67876c2d56e90957c8bd568c9508ad588b10e2bf5582f6834924b1d51c9c2931d126f90eeed508a2a928d22276aac7ca4d5a5e84aa9d9309)
(k 7 10 0x12a74af4468c14ab242dd1a4456a262a0d8d7aa323a94a829d941449493b490ca5413ba842f51217e8d11116f4144ad4bd51848556850895b890add02b5112bd3254e1da88aac4c53d76af4c94a8aaa925550794a04aaa9241e528d1564bd262bf454bcab5bbe44ee0eed3254273))))))
(br 125
(br 147
(k 7 11 0x2b49ea0a4aa84c906f982952b522b10ea3e4fd8b8df82a948ba4639abc22477549031cd4a0ed4d49abe5226356a1c8293d334579bf05a1858a0a7f81aac8f90d14af908f033f8571434937837be44894a5717a668bd4890e52d24eea3)
(br 132
(k 7 16 0x222a3aac829f29313d4ab244395e20e4444ac1456be67e873fd0c2433faa8394284fb213e4ba4398c43a8c931ce8a306922bc6f90a4f546511564a5055095a1cd46670e62555e93a8887056cfd0e7f27a18ea12b652df17aafa1a34415425292a43a9214305087a0a94c972a1afd)
(br 102
(k 7 12 0xab156e928c1ddfa8d1417ea941bcaf29dfac90284a7afc84a3469fb0511a2bce262be456893055cfd5f459273538826a7749916b1295fa1bc7c9cd1a3f53d1fa770b19a838cd5f2ad43cc419c3990f110cef9146c78f84a9cc3f4be8b15a876784d4f9444e6951114d4e256a2d5f63)
(k 7 10 0x40aac82a42a50fe39a343990d3a494c8490c14be931053f606639ca14649cfe0e3955a8712a4589522ca62be8b1428d0c15e907468a14854a95398c11c4ad0f93895aa915a908f9389829549abc7495a1d288a5686444558ad43be51a549fa444a5162911213f94e8d0b12f952931ca2a4e556a1d7331))))
(br 131
(br 132
(k 6 11 0x4fc1fca2af6828ec849dc34e51410934aca5fb172529f8a321a4cc49cfeaaa2d451a28c5294321252cd5b8a3254cd2fc24d2aa17e8909fca72fc5694e87a1be49f8cf0519ad1abf9da8703)
(br 142
(br 87
(k 5 7 0x53af43daa4910c62a4e68d11a5b8c5284e952a468b121628c57c844c14a0ba55293)
(k 7 11 0xa14854e8d1175f8749470d3b8414bea172952930b71428d53b3422d9e234829d2933b8932f55a24cdf039a3516bf3a552152bf518a32a228e728d53a44508a72165ba86923e450ce454ba474b7ee240c82be6a23a4a31464ad1742e0a2f5d27f12b74b7e8229c5a94e8b9165d11733ec73917253943554fa1dc8b50a14498e6df0bd22cfe538936fba642a5))
(br 102
(k 5 7 0x43481a2ec90a18bca486a2f0515e518c5458a52be2e5a8a2c854ef9)
(k 7 11 0xa12c482a94769294154e8d20a4a517414fe4157e22eed1430567a4c45d0d3956252a0a2a50d76a1c4ae0a3a57a7c81f5bf05498950c68d2dced1527ca42939485e9ec22e427c92a73256256427ca4e82038aa4bf1cdf28b918a518c4a8ed468fd529cc2aefd35c8c869053e57e938babc1ad1622ca6284952344690d4a994c61dab10e2f945ce610f171db035c86fbe53f1162bcdf39c5c1fa6b67c0d4b3b))))
(br 95
(br 129
(k 7 10 0x9e8cf2ae636312246881234c9518a0c25572715229ce992885868ad2125aa54a711184a347caa6628714e29d5624d7224cab66a4f2b04a8ad4892cfe1ac19d0264c9d4624440a9c4252a4b0c936952434382e55a4b24a5a97c2b59a2d662254ad84a1d2743)
(br 124
(k 6 10 0x3f8f6910df86858a44ada1e6221e872302368aaf15653b344ac25fa2c5be730e258892b150d5786690f3156a4c425252a453a4a31c9584b25223f4712359aa3)
(k 7 11 0x95a1a122c9235525048bac52aaf26b31256928a0a462f270c54a8435173aa562231d1746992cd10d39593091522a5224a848aacaf99845a2e22d22ab0c540a9c256c157a129517293891172814294174aa4e642472ae4cd1824aabcb14984ed52911023a92549ae42448d63b354705)))
(br 83
(br 149
(k 5 7 0x25441572528a5324b76697c7ea0a37cbd1fac931abc908852dd9a334c97ea0a73)
(k 7 12 0xc937d631f28b97a324c6af2627ca124c48c9fb093187cb349fc25468726a0c539d4c548e52a68ab933437c872a6735e8b721dcb09829310449cd6e7ec2428cb73b8b74495acd7cc7c256422557a10e1cc8752c8443b35f22bc7f0fe6fa765798c848df558df529cc4298251a1e0a15a8d2127f20a5f12a2f60aaf1f220abd14656be612879f88713d399fc82b04ad8b8871313350943cfe0743))
(br 143
(k 7 11 0x2e484a54424fe5ba8439a9416f193e912928b9336662548984a8c868528c95190f09728a51470963bf4113252d5335293312ab5668508a19fc87528cd2dca551a2492887aaab612f925219b359982a6df399472715651b360a10e7349c998a35ab35f228420a7ca84a5a99cc39ccc089438e749829857ca8e1277)
(k 6 9 0xdf14a1d2a90e6a58282835fb1a96071d0a1a2850d7c2154317b19331cd637e893074a4d6b6381ae4818fd484929c52643ce62d51733ec6cd0fe414e6819bf27)))))))))
(br 92
(br 129
(br 131
(k 7 12 0x12121a4ce329092f4ec7ed664ab1232212a511752d164292d0420612538e935d4a628388da40d0cc55a9514e61a56462d3c26c99a7e9f7d94f5192c44a2a462d421dd23a56b3d8892b151a2c8e1a21ceb10e9da6e4aed25e9d95127a7910a60afc5ab36c61e4cd2b4445513c99a5fa144fa8c4f98a46b048a4454556451ce49799e2fccf27c8a1d5db5138842c249ca8275212cf45e431d)
(br 81
(k 7 10 0x1027f53ca708797843cbc43c8c40c9cfe10593a9e894fbec9aa3a8c83a90f3f3fb5c0e3273a96a53c9d93b338c7433e89fb5c319113b51d3aa0b4349886a9f25093a064b05040d0e0a53e23091271832540bb556bf1114e63a3b46ba049a9cab131860a13275591926b2114f97a4f111094fe225d521a18e59cc74eaef)
(br 96
(k 6 9 0x1113b5352844acee2fd5a9314e29cfb1d34f2f89ac85de11b2b49c76d5c6706d205224682fa0527435faac778a191495a4a4968650d1aed5f843bb435a0440b154e22321112a1c15f69f)
(br 116
(k 7 12 0x1250c655c4505021cdb25768ed24f0524e98a56a1c442ace3259f90c48a4a26d621027f52925222b1cbd265521a29ca5909512a30d76826d26b54d46313e75097a6e9e7d93d4d44dc9686878892b58511829e43ed35908499374f0ea3bd4aed13e7d8899c27e8677898a86754f45594a2bf434f8811d537258892349dda2232549e0b09)
(br 126
(k 5 7 0xa716282bed1708788866a5f117dd4417e6bc660a19aa8bee226714a45d624660ae5)
(k 7 10 0x7796a3bdf6ab12b205ae1fdf64f5dea514a4c5438490521df69b081829190db43438bf3bd56a707d2d4ee6b8ed27b09778ab28684c14a1a1d4e7b17e50d4a50c24daf2558a12126cd2fc978c7a1c263a17f432632f0efa1c244990e4894f58c95da294b527a25c850ea4699eba450ef5292faaa7a24ca7929641167a3c92f2a99a1e56b3515643925589b622ad))))))
(br 125
(br 130
(k 7 10 0x18f0913f6312bb1a848b98e58e571125683907868fd63833a7f0754824e830772a1450e4e257275498ee912728b2b286629432865341d1b214f844d0c9f24dcac11079f93f5481fc9b42e7f2147dca63899a4a8f94193a2490c1d3ea3)
(br 136
(k 7 13 0x1211be51cb4429be51cfc7e94f96c5c9f84ae4b0730499b7e960ab1d656df589074d54607595cb5d2494a520e4d9d423f553a93350e4b0926a2d6a229420556c52f8389825f2a299a165326ceb4f90a7c558ab2f89f3a84dcbc90874a429f3ad0cc63a54b24274d0d2f399214fd264bc5592426cd73f8ce7551bbc1356690a8125a3a521a19d48d4d821e9edf1093aba53e48439a1d4a10e3aa9546c7)
(k 7 14 0xed0408f33590ba41272990e519d29f9a843cd529638b11632972bf454a422c452a832172c1c2b4c115b25768669633511a4990e39563297ec5c41dca639de1027ea5eef25e495463ab96530926a468af252e55884692b4fd264850b293b60e4944d4ea72ac4ed0ea4d83a93e0f295192b23428c9b4089b41d2b46ca5bf0d)))
(br 119
(br 133
(k 7 11 0x424425564d53e76b0416abf968b59081d6872184c4427c971cc94a2e939084453e529db43075a1a4e5a3b6670723a9484bd0c9390888c851d848cf2529399ba490a6626b2113f1d298ee4d9113b4476870955872d05094ce52a3)
(k 7 8 0x96c751123a94875a0c8424e524a6225396326b11127298bbf450449ca55a24c8d07551a965e3b4908a31cd02a5748b10814e62f35146588b13050946ca5fa242b123290d048ba32ed039a3457a4c71a2ca60f33))
(br 131
(br 114
(k 5 7 0x232909faa51fab12564fc9f8594e2154321695a4e2e14ea515e4657e9314e505213ea7e6705)
(br 84
(k 6 8 0x315fa4851b294748e88eba642a508121c40a4d6a3a54aed1294adda8b84fd142be8a911179ca86664652b45c4f8ce57cce821268519c99abe4305)
(br 79
(k 7 10 0xa29fb23232465da889fa55d5928ac182ccc495fa1f4e98e8a1bae223b5331453f62e76d8d0b82cac296823153d49622314758e91729c758c5accce0b2123a2d45aa2eeb888a2cac95a4685c95da4860b0d)
(k 7 11 0x25c37d06a520a849097ea84918e660a9c9f828e7e9375876a34929dab122e7696a93958a12343aa8ab191848d4e5fa1442c141db231bf2b4db3c38ac44964296a7e515172d4ed958a3c3d3f75a4c9f93f7587ea172558a8d030d))))
(br 126
(br 149
(k 6 9 0x37c6f8b18786faae16103498bcd443d261acbf0a18bb351a08bcd6c68109b40b95632913e2ac9f538c727dbe4d50f03b94f639ab362f1124a0ce9f396661274542c9a8525427723e83a2d8e2f05)
(k 7 10 0xa74fc7c284b11029f82b94828e55f9ae18c734bc88850a0e0a5899cdf8fc5c578a74f8a320c84a6cbf6384d94e8110e5fa3492ac61a294b172883162bf11a52a9e2f2318e728e584874cd5be27c6fc34e5a789f31d171630d5f88b9530d395ae21c548ee7309f5fa8c49446b7e1a4b62e72a0e3f0b))
(k 7 13 0x43d2d09f74cac74b5c37ca38698e5483aa8cc13a53ebf1ca21a81396520eb1f45e221d23a57ec71be74c35db0921a47cc799933485639593329c45dd70d31d0a35d0b125446671f5184ce86bf286a71172870b5f846947338f9171272aa17333b476a3453b16569f2866b88ba4e568fb95820a58faa42a66631c4da7ca987cac4253e2833f54c2dd305))))))
(br 99
(br 77
(br 125
(k 6 9 0x6f9d212aa588cac908e637c21dbe88cfd470b242749472311a414a7a7f1152888d0d9ecd0a39f94328e4709)
(br 129
(k 6 9 0x29477a9ebd0ad28d4a790a53250533892af5d23bd467d2622fcef519d225f1d14397cc55aed17e14a5ecbdde50c5e90f2f56891af5d309)
(k 7 12 0x26a889fb3133494a2a87a22ef0b716e8b0cfa7c760219228d4a7d04f99f4f2feae5ba2dfa435da1193f54627d6f4f15a749013a67e2b45eba61f4384c8c7e9be3b482c9443d9a5fbf44ed2adf95866adca314686c45de23adf0ad5ec2419a51a964a14b316f9234952984bf44c5be2dc8eb7e428493b2548787bb6870b)))
(br 102
(br 125
(k 7 11 0x952940e335257114a88fc1458cce82a34af88b8bb25420e681a466752bf409589994e9ec5257434ac4556e913553d5650d0e7c909246fd1fa3fc454aad041a1c749fb4f3784495a871f28289553cad9a94f88aae3e295dea3)
(k 7 10 0x833a4ad1f40e6a55bc148190f4990f41bf428546212a32b5f25156354428507097ec7c12b117e9d2135213114abf4e9558325fb231fb0b21303519033e55abf109749092130342d462dd5a3e49296e2855b0923284bf54aef))
(br 82
(k 7 11 0xdf16e889bf0112f56c0c6fa5efd0b793c1428e1637d013f48ec26462f4ab0ab51c04889bf0599917414fd0a32dd12569272de024951182cccd71f1fa12544adc24546ad84844c8484ab442547250959894384c46162b451c94fd0f22b5db110895192f50d5b0981bbc22495415fa28688a54875688294c3f5094452a24ea1c2642829cdbe4448fab490a4a918ef3f63f092164961282c9d46fb)
(br 132
(k 7 12 0x11150c51afc3ec6fd0c19676bf51a446f8fb17e3aa4546950897d8894f96e255d247cef23492a44469de3edbe47cef74a5546bd0fd3a50637cfd3a4ee252a0a0afd2523e52228aa1ca5413992782b7ce97d9030f94a4913ac94fd0fab73a5dea110b7782ec44f93b55617f154684ad0d2f37d7a107231438189191afc4a54150cba2173f50e2237ca2a8d4391bed0ead)
(k 7 12 0x156414bf3bc2bec92f50592bed461f6bd1df1124af91f6ed569111f7053b5d220ca3454918bf3ed461d2fb415062235523e7dcd6c640486bec585f705a8954868fb928bf21afb9a8b0bee0a796f8c5082cccedb1ba47ca0a64a1642dde3a481b257ea32064045fc0ec628c55afe16ad10620d5651855be55a1570195846aa4ad152ab5fb7e3a91)))))
(br 134
(br 81
(br 117
(k 7 11 0x49c9f092a1c4397b235392340dae415354a49aa525ec944894f117dcfc26e861615ecfc8297b277db7c9188d93a4a254b588afc4d5be8897a24aa1af6131f06fc752da184860a5ed667e1da589d490a4b0510937e4292af68e1bf43053a845bad50214255214b5548934a8871fc491d5252dd7b3f9489292976a1c5e8ba2124f40c7cbf2125aa7e7707)
(br 125
(k 7 11 0x25e9fb242432f2533f3b92f31ac497af410ec90a3c9536bd9781d53643b24bd9185eb7c3990e325372f1436f88726e7f0794c242c65aa79de4265e26c58a1e7ecd088c8c94c1e7e13f43a349fa5a72ac65ed71fa928c915658b5c58b34ca1dc41a1c9aaad05488979dc122776fa0d7b27)
(br 129
(k 7 12 0x1270c99d9255ea6c3264a538b14456acd16ad7159a7a4e438a7222b5668871bcb5495362d5ae29c4dbb6a255127488c9475361df25162b56b9e42c4c9475362c5aee5067c1d422056a2770726cb5768a1a1c48bbc9092243c1c9f8912c28120248d665e9b5e925277071365fd0d9309)
(k 7 11 0x6f992bf93a443b97e2d525839292c5decd0ee37e7e2f48896b3f77a6c4892d14efd0ed90c75364b4fd3e59a494a711d80ad4ed6b8205f276ad41fe0e4d86f9cc9b5b99ea10f94ed7e2053f4d87326d4217e318ee651d52217e53d0c9b4ab243ba0e41d064648c9cc37d3fa1a1d4e4bd3f4daf61323))))
(br 111
(br 117
(k 7 9 0x56491cfd1aa72bc27c1566a954089576ad44850241dda20f3f27ea1c9483ca52782a844fe522fe6a17f2946825556bf253077693517e7d89383cfc24e0f390ab205064850f49cc74382aa4558ab2bd223ed3e08ec851343243235385d646fb26b2b41d2abd)
(k 7 10 0x3243a8754bd92fb1924548776c2c438e941506508fb4f8fb20cbf55c9c8297e4f94e5581e686515059fc2d371d08d5f8bd4760e484a7192bf08d2f68b079193510e4697b2f0cf468715ec8cac91a648835e9234fc9df6af0a7488a74a89f0e98c8af1ce86a75e8a741d420ee7523493be426e52979225092f49d2ac92529789f2bc8393af5f709))
(br 91
(k 7 12 0x58a0b0f0bd2c5293e69e242bd2c4a192abc2c61e2a43eac526d708b588f95ab34b78e91fab1a793b7788b2d67e106a90b177a6c58a4dae0794d89fa6c933e8ef45ac477ad59b0b0936b8939590f17a82a9e864ac94a0b3f1295aa1226c8d76d0e0eeb1161d67741d3e2bc1927383c254217a7335c94a225ebaccd53888a241e51ac924a84a847cad43a8fa1153ad3d165aac44265e74af53723)
(br 116
(k 7 9 0x3f46ba0e8b20b252d46bbb4768b116b213f5ae24aa12d59a35c2fdda8393c2c76842536ed50884c751124e16b4384bb53e27c10b1984a9c53e028394384a6d7a20ed758c8c5884d88b5487b53af41f67eb16b85a94f24b3f55c459a0fa4da8427c8ca9cfa6b92f4daf61303)
(br 126
(k 7 10 0x20417eab6bc4457be44391a2bc914c5f2a904ac265215e5554584a55f2a12a220485a865222c40a562222e91a5445a45f2cd17e1f72f2fd5e244a18482aa859ac912b247574592d22ce59288b395f653ca2c1ca2929444fb2b3ed5e1f6778af9592383a2d9ab1)
(br 131
(br 56
(k 7 11 0x1432f0b53ca6c3b56a4ec9dbbc3f93f4350c241235650ebd23a7c9da9354b5c3b5524697a10e4abb4bd4fbac3a8c57c8951238b9457db151a1f74348d7a424fb64abc3e52a508a164b34496b23e923a28454ed0f3254d857a7efb3b52b5907f2bd3640d267d6b91113f94beca2927173b5d608a5aa844adf65aa864ee063ec8b91a6d9ab1)
(br 66
(k 7 9 0x2448710e27eeb2870990af475a124898a2051166a7c474bd908cd3ae2250d0b3bc66a3ac540ad46b936438f94748b9f7051619faa2ed48845c7642a90eb768fb1ce0a26c41502cd67890c249490990bad1aa1)
(k 6 11 0x1d71117a88a246698a811da848e69111a48abc2358a13b46abd09335923ac849d7215ea9c918cda19118598ab5272578b5256ed75aa448d5e3259a50c97a76ef8493b11b2941494a4a85bb5d6a1)))
(k 6 9 0x539f73f55a442567db5ccd5592140d4ec50d7334eb9f90b4ac42cefabc0d1624c8ea7cf2b515e2446ba2c81a9d8a25481a9d9a334d723e5fbad6a7b)))))))
(br 85
(br 129
(br 95
(k 6 9 0x305431fa2562211145ab4c18e925222e9040c95834384a448c893cc6223164a23a29d358cb0453c44244892058256c9686eb24a3e498cd5fa116488754acc4a7b144a94e84d0e2208b48c45d2cd)
(k 7 11 0x3b9fa1ddd2a511622c7b1d253e4a673bb345299a0cd8c98b113048cba69e1097489160a7c4650e418cd3dd3c4949ac650f3fa1a9c31471928cd95a4e294cd043cfd9b1148427c569fe4b09a18569fa74a94af9119fbac56ade6783890f11222e99fa9ecd3393f09aa1e7f2548484c9d46fb0c158892c2546748fd4452127e93a8c92a322770990ba54aef))
(br 125
(br 111
(k 6 8 0xa91d2566430b444284952f62aaf2827ca1627f590a19aabe2a4fc9ea54a127e8982c9c23f358a9210c190a7f2782a22eb21620e4e27e2f4a5a7c2c2257a52c9e422864088352c9df309)
(br 81
(k 6 11 0x5299b47094ba51143cfc1c6224fccc7c93e2530977c9c929f282858d33409cc87446120fe43cfc929f2773bd4a3e59a445d71f)
(k 7 11 0x1532c72b49ca9a4e1d288d8e567312a6299a25475ac47cb355a3ac8b90593abd821af1747c3362e8fd8d331de1c55e4fc9dfa47dd25313f498254cd95bf4e90cd256a52562214a66cadfa4add283b184aa431115ee99999c9f8a12255e1de253214158256c9e1249460c8466cfe1612157b0435ccd9aa523be4efd8b8ef27f211f24853f3313f6b89566cac90c5e2343)))
(br 133
(br 119
(k 6 9 0xe904c62292a8e5a4951113b45ba642a525a51d4311672ade422ae8b485d2d713f47e2212b311073b4fdd228cbf23ae912e3fa947492ed70895192a2232147525749ce8709)
(k 7 12 0xdf0fe67911484e96f890c44fd27ee93ba947eb347e9d2335095b888c2525518a19fb170fd3a5114a85bc14a9c94e95ec244d50544445d2b33a952a3ac7ea9552213055eb7d071f08b37c2a5bf272870948895a2efd66847d52df13f5493f4375afc444e922efd1fa9688ba54bd84d0e3e1ca50e2efd679113a454bf454d0d7ed7))
(br 149
(k 7 11 0x72d0c52b7c49d336b8cd0716bab4b724edfa9c44749be37d5e11f4ad0cb712b1112adf3a54b012523a6328891129cdf8f83bd2a20ca1588df5fabc23e674a9bea50af298cecd28633b5e2efd0bf6b86b99dfa2bd82294cd1831729e3f05)
(br 117
(k 5 8 0x494df35c6f8bf6bc05170bd60a2223a9aaa5be445171be29c83224ada1af6131f)
(br 143
(k 7 11 0xdf9a89f17d7a9105baf5d2d70956f93574a95110df52a22152a533454b5e6afd0c2539826f9171dc3b984a712741b7d4a27d9a304a18cefd1825bc847496ebd84c1427ca6539be12aad0cefd20ab70eea30ce53b7d4a3f4a1ab4a32dd9a2dcfd1413094f116b835d465bc94928a59ec442944ab5d1229c509dce64fbf612f9)
(k 5 7 0x60a7c7e8af6f86f87360c148499afda1afca18f9406223353d33ca1afdfad7)))))))
(br 148
(br 57
(br 80
(k 7 12 0x8290b74862a17158388d10f49b5caf7e84bdda82c1c6b8c957bf5532b20a1d26fc546fc1450d826fc25f6564cd3acaf12646c2457aa499a468b83c846f8b14244ab5c19e56cd7e8b11092be8a3ed338aa341c4fe6fa4e0f1707120e45dfb636b90737c83add5e3f50737c7da4c41d4391ade12f920e7d881256123ed0926707909073a440a8709858fd2864ce5e83c2592ef)
(br 74
(k 7 12 0x4242049332612fb0fb3bd471111f829054bc7591598c45f607129caf7dc851715e5e992ef84b0447d2b829f6e91ae77a162be562bdf6204a9679093ec35c38bed82af2a51a42cfb2567dabd62fd26618245cf938ccd261828d2c6461f3233b6762434322f0b243231153f6c72b0a30e2a9498c1468c116d499c563336b85aa04c9669330eda88a760cad17758c9235173e464bbe1307)
(k 7 13 0x609f441d7e710fd1f2999af075fac48284198a234fa2dc9338abc24ce2d73ae0e3147d10e4c51ad77eaa4256df5e9213bcdf5ba9c58858c7c6bbedca1caeb1f683b5d5242484a9c4bc979be8523612fb5e9073ed0b77a8c778fd3edca3ecdf628729f2b75a840c143be164bdf6a321ee95e8933f441d02a35483a47da7bf46fc3c7ec2c749466fbec38871909237cc1d629b)))
(br 64
(br 145
(k 6 10 0x14341d7a7d1fa43a9c90a0ea121237c50e1288a8df6eb07cc1cbf518fd41d42cd0e941d2a21e90a13073a542444f941c83a4b0951b5c7e9d23ecfd24b09519095b866a8b2143c7cc260e9b)
(br 90
(k 5 8 0x1093e421c8fbacd7519befb07f25e7e3acd7336661d654cfc6bc84f951817d4262bad2707)
(br 46
(k 7 11 0x778ef5e90e3bc43bed4e3bd43091fa8394613383a12ef50b34182fb4b9073ed263047796e74af54e41cfd548a9266c550d0b24a84adc22e16e908f97ec6fd5087ec1c3f8e52a67e1430977bed46d720a0e5519431f848c125e8fa8cdf7d88aa8c42d4654cfc424fbb18849be63a196d58667210a74a8ed50952284a949cac998a149c5e0eeb)
(br 167
(k 7 11 0x17ae985a6c1de5857a7d5185ebed36484ef26d43090c13a52e22ab1484fd1fa60bed0615250a2c74a5c7e9822c56e839983896e7e8ef74a84a91f677ac52641c77bed46d70f93f5623a422f0b33bf5422123a50985bbd46cd)
(k 7 12 0x5ea8c92a0ea1097a8df69b1073d9d226d6e3bd46cd2568f8a3838df20e92a22a37dbac5e8a17781259fa8df7094d9434ac4fd7b0724a889826fbedd60fd41e66928c128df75924b1d216445f683851b95fa7d143096b87ea4a84bbd9b65)))))
(br 50
(br 88
(k 7 9 0x24acd143498c14188324e66d71be35e2ef91827492b3a666929bf0520a748a3266f96692b4851724af96b849aa49545dd70722a5784ab04df09382c1dd61069792ec1182454e3071f27292577a8daefb)
(br 96
(k 6 8 0xd70ef469073ed7aaf29c7592320aa76b884b5cfb1333ee0a41d4384af55e950e51f69575877a35aea3)
(br 56
(k 7 12 0x1f272ab43ed4654bac28691a543edcaa328687a0e41e56858f9394957da4d5a10745df27da4d52d71fa2b4bd2a49192695838a911a5ea545492a937dabc5e9525a90f1fb0b2127ec8e6210991ab4a92d5ae216bd748e937d230fd98c2c3e55a5ac247c89390c1df69b)
(k 7 11 0x21526ad2a46f93642d463f52a3e48b9f626e1285af55a3e4fd548b52b47eaa4a3311de415397d854c156e105424fb53af4a96f826d0abd14642a549196e49ad42dc759ae9320aa60e254bd74c84425464d90742d6a1de752f55a548669433f50784a4d2a2a428c9b5e96a8520a6690784d8441d7ae9908ed095569d426d5a39472c8dfa8d21610b3be4aa384af66261))))
(br 125
(k 7 12 0x4542849599aa69191749abc24d6250846a85fa11aa111141d2ab16085e9629522c31a3448e7e870e55890b1c52a43a4d5a39546d70a327e5f1627f2be221bf155e9caeb16a25ec127b1108d279433fc1d2a304a111a49ab5de37cb5142494e2ad7c8b5013e86979c51aad728a18c2ad12ac110e4da8d7b09)
(br 131
(k 6 10 0x8b74c2c5a921508f991c2428e16162f99185bab4b123464a5446a8666cd13f49a162a64612a832428b0fd4256d53d2a9399b5c76a428b94313fa1a8d7a14376cfd52eb)
(k 7 11 0x19a4bd4324dae334d75b9bf2b12699a461cad7a19bf1724675a4a1f272c8d17a185092ac10499c686ad77c241624a8bf46abc2855ecd778930e28d6b88791912717a2abc5896e49992cd0a92852643d3346b5e563e484afc14e8d2555f2b1097284aa974f2630f95a6e46fd0bf2569b0955694254b5dfa50c3a4a156b3428699a4d5ad719a8893f74a6ddf0b))))))
(br 162
(br 57
(br 131
(br 124
(k 6 9 0x1272f4951720a8bcac678a119e254a14fa1457b7c4a942718bccc5f9beb78bf11adf9d87e9ac29d3f433ec428e2c5438a193d50bf62f23)
(br 139
(k 7 13 0x5793e50eb2a14689f28543409271d01fcdf2beb2a146933142254a1a18952a6665d4f8cd408a9285270505fa7d825490950bb491a0a7699a75ac4a088741501504b141942484778fea721642e42a142843a0490a84829417ea55bea5)
(k 7 12 0x1bf1d149204a98e88ed8e822044556252a55be76cec3b54113357aa495b1a170510952848d0b43a96821024698c91b3e3a0a97dcbca09f72b82c8499a16294ed47676ef07da4685c84758959d90f41528fd5892b09fa194331846a7e76eb8e8b1cec4994b2b256a71828fbec282a58ccce0ae5)))
(br 125
(k 7 10 0x5799a8d2162c6678ba9491a4e97850abccd8bb2412b40a948591747ec6a133c14649da11aaf8b897a9c4aabd7a234a7127a1a7c2569546abe0ac10ed242a543885a124d642a567927829051234dc257ae9109af852c7ca7439152463be5f095e92f49d1f82a8c93a5615e8d15e4be12c921642e12a524e27e87059085294291c25f248457c5497a3e93c14294a7a869585c257adf)
(br 133
(k 6 8 0x17b4f0bd52b7c6fa4a415fa494e912a2957adf0df9aa0afd41c7c4959e242df4953e37e562f69e9b0a12f4a392895608a126c9f21228a944854acf09b84af5d2ef)
(k 7 10 0x37c414fd5fd0c287177e943286fd84bbc468e9528c13a57a26a8d1be74a960245c66cd5fa254a522f431be7ea8719152588fd4fafe0b1f0c137c5297b098fbaca7a3e394bd45e861bf4345df20a584b94f923e162bfa1c5dfb2326608d2963f3b11a6484aa95bf178088aa3f3b0b117e8d578672bd9a58c336c66737d4b177e857853d0ca160c5c608a5465fa74c7e0b2b))))
(br 145
(k 7 10 0x3a42fd2b74c0cf909b2fe4a494c122edf8f88ca9c51afc9ba18bd74c246688ba0ccd4263e37d095392b1174f42536fd24a609156f903455d22068bb35fa1d221d463f54e652167e9dc4fc92af54674a6e12fb23e464fd679be4ec0fe9b74af63a4749996a7da2ef966867a2ea12f4910ee2f517538df41a945a97a1fa8352a1c6794233c7f5ea6e1307)
(br 90
(k 6 9 0x42606ef2031f212fb0ef2fe0685c943ae0284a16b71f223e95bae027db7c2dc878490328d4a242f96683ca13154943147181853cecbd5191749c75d707)
(br 79
(k 7 13 0xfb41c3361683b3c1373f41e421832195a3e93c143f4df52a123f59b1717e588fd37e2e67a0a3f50709560c5c6f9fa83c15221be45ccf7ea54839fab120e4ad1f41dfb05529073f59b3319e2fc669372b3ec242df3ec7d75c1e0a424cd3ae2e931098f93b839f64247d33483bad7ea30a51decd26dfa3bd2b24acd17f2724b0974843d051d24a99c5c8c8f9928a3146718ecee0f03)
(k 7 12 0xfb0bd51c2c74c0c9b17b1d051bbd825099e8b8951f4a71f674a6d7b091f681a0e7c90740d1d74b3458946304b1418a928d7e2fca929e3a20c819debf20a67a762dd7a7d23e8717a2768bb252240cfd43a9c8b9de45cef2aa861241cfd28c42d03749177e90583a859a3ec5ec94b721229df6c10a14063e2a4bd7da56df10345d4211a49c7450c15522768bc556218a5ba5c92a42a35ec1dd65d)))))
(br 132
(br 77
(k 6 9 0x11137c85a06e906fbecef85cb41933f51a1e09164ced050ef51af6172510514b111f25ec95f60bd92a8ce981cbca190f4fdd24399e2dc92ba57b23)
(br 83
(k 6 10 0x3bc192ef978951058ca1c3fc8686c109e9557a4bddee91435e94327f198191920a88a363e77a8c9291a20b2149686df0ef3e4ebaf88fa94c99d92f495233ad7ab7)
(k 7 12 0xa128c8c9129f141ba8a120a921cc8297a5328e161d27e94c7ea7cb71f25ea8e66771f20e6e95e873508749faa337cb752a0c0ee29a553e3a441b7d4a282df20ae950bec7e98208329a95d22f4418e7330a541ced6e282aaa4b272664464a93c0c8ca5a92c2d46ef0b720ae950833df22831f4652577ccc67c8c888cf92c0d46d7)))
(br 107
(k 7 12 0x1050a58ca0b0305ec8602b7017f435893551c0e321228325490a32a7206a382b0414b35998ef92a424d4528c122e6b190c128d625289b5ec96064848fa43358092b49c49e321764b0382ba414c9b52881ac4a5748831f48b9f69529d824cc91a4e4f6664164b035187cd7d6f111355494a2232b42d6e2231f40d46fd)
(br 117
(k 6 10 0xb737c60c141f62240d059292b6fa6c37cc1878c195895a6adf808609472581a9c147258191137e0228cdf053d9e329589fa198ac182afc3ca7e29d8225711455befb)
(br 102
(k 6 12 0x1052dc82905959174163e26df7112224193614a509367f27e56778299fdf624b1f3eea24acfb45bf440e4222a7ea430b243039a8bf3ee22e9)
(k 7 10 0x2072511f80adc8288580890a4b0b4db7c486164861e29cef81ba48ca2e43cdf958a89ca838f8b777bf4609d26f8c137d06304e91253ba8c549053bb7e3e05320d62c113ee9206a377882b0454b7c49606809f23060aa35f8b724274b7c7496e1e4e96f9dc3e64a889d24b4e57ec7c51bbd4b27))))))))))))
(br 117
(br 95
(br 129
(br 136
(br 85
(k 6 8 0x8f1ca2c89147a0ca08e598c9caa91926b73988df86cfc3fa4e10a489168f99c4c2555a1a325aa860bb4a72644cb463a10a48ccc216665b275cb43)
(br 76
(k 6 11 0x24ad725e99a62a1a3c346aa1519fa867f42c813464a9d0a1c2e62ff092d448ec2e7e5bd0b1e551276870d)
(k 7 13 0x1fc729a2575195a8d0b535a669f08326c6ba8637cae275433fa8c45ab51a143519166b20e5c687334f89f26c97a669aa3c2e6566bcf48b5898c4d95a3b4df5184cd169d6484ea0c6fa6c95a2d6213f50d2baf9ac83a5618e873342d3e750a19fd465389fa86959aca7287334f8e54ad63050d6858d721a98b956220f3f50d4e23c7fa2d5a87)))
(br 111
(br 100
(k 6 8 0x26c84a8c8ca2a25492a6ebd519cc8aa3226c8b5484266e6b24a5152584a334351a0448e124264a283450a3a1cd6329d)
(k 7 11 0x95c64aa98a86c0484a42ed0835495a86c748ec1448e1282a1a5062a286811519593f98c363a99091c655a28b1595ac413f54c3454ae5061cc53a0420d530d4592321a912b426b432633f86c7546bd26e90941414a1cd63226a76d564a183332aa20c752166286cfc9a8d12a4ba2a5da305254090b86d0e3aab))
(br 131
(k 6 9 0x15262c552506b64c64242a35e92564925455db2f07f8a864a16423b64a45448a4ac98cd04344ed1da634ed1a28d7a0d6538fe62a05322428d146bd14f3b1a24ad3ba8a661b1d)
(br 146
(k 7 11 0x11d15a60bb4216a34e885a8d7254d3f4acd71da29d034360c146291e18335828ad1a2910a760a063a274154858eb04a1a164766aad76aac048a7448a04d73b51b24558910fa15d23550e640922c92869ab942047da2885a461b1d51af435d464166e978ab54c9b93786a8d36424c93b4849c482a1a326127fa186b11d559fe4e23aa72ad8a156212c951cde1699)
(k 7 13 0x648a79ac643b499424a37f8ed55c74505318a8b58e95a3b51d1da4ee12c922a90a3a39501474fe45521475012133735af42b88ab2501474d69951cbc848a3264ab8e91d1169994f35141424d62ae661acc553c16322c4898d6a3979090a728cab27ddb2119215640a9e6a1ca40a9e0b1914e51844902468ea42bb423cead1264a755c7686c1)))))
(br 81
(br 94
(br 134
(k 6 10 0x9f2131d0d142522262852663b1b23e3463a3465a3465213f612128590c1c90a6250d3f0ea48d0b4590bb3d1d06262852663a4c53548b7c3e9364f9313a8851f475aa8d12063a2ac37a6d2325)
(br 128
(k 4 7 0x12d4851f0d6344b51cd099b8b5425ff2f)
(br 132
(k 7 9 0x12f41c3950248cdc90a263966e929f44bd1d4860e2a32342e4b672be1ccdfa88c911a42b956e37d2585cc46f94546d2f1bf51469250b9baa8a92b7e171f19256885728e526e7fc746498ece4948523e734f87d2055d24a6123a918729ad6e4764a852164964641b7e7f43)
(k 7 10 0x12513150c5cc95db0b1318ea2aff13f94842d063a0b54086b1f5a3491023e91b2cea9a06be15ca9a0617418a87291c9f90c1c4de3a4a5212924894172cdd13494fa264731418dc4c90c1c4290b48c96aa46c9fc741c523251ca4fc868705))))
(br 114
(k 7 11 0x21a2a60e7fc74318ff3ac4505084c45258990926a82a23192a636ab143849fe204c120ea98e841d02b521283a762211b1c4a1a0f2142ae44250a9d141428faa982adc1fe82c6d074454e222732b61213b83c75291171168a344ec75838ff4593b9289113b46c544ecd650cfe732764d87f3993b48a1612c9)
(br 104
(k 6 9 0x4d441ebf1120eed2022249d20295888952e5daab1079490776866a7e2241e3a2ac6f8c18ecee028d1ee21696c442364f9f617158389f9f43ea7c91868854551f4360299)
(br 134
(br 76
(k 6 10 0x12906b4f9296bd842d4758e863105ae4dd444f91b8e9af3119a9884d8fb47419434fe3a286631ac7d4f92d49caecfdaf1113188c044155291)
(k 7 12 0x2d45bca442dbe4f8754056f051521d4d75b9214fbb423b1f28e9fac220e870b6f8ed4f8d714e6fc145ac756e1727527c9112782a6ad74764a810df215024888ea0248a9ced1218ea0248b7d528d0a24fd4722cea35c9d2026bad5021da6fae4952755646925172ed2d53f11))
(k 7 10 0x11911942d0576d0c42d6b1121682c944651d3b5fe1171b7b89d956df809018288cbb4948c912aed8cc1c204c61af1d4c9570126e46eaa0e351a1c167ea90d73353a3b5521ae66a7476aa476a555620295202a94684e90b092cf0b3dc1951a404733dd0aa90df408de3b4839be88c24c637cea9564876c148290b0944485a0b2528282c1d3f21)))))
(br 57
(br 131
(k 7 12 0x2548118c648c9415cb5310d1094959288a0ae55ba7409f2b4590572a9c8a8df88820ac1999be95908b7869a2434a0c541c66705296a1a671172ac49d8689ca6320a76cae8650529414a89aeed1dac9a9842d042c4c972cec1c5ae64ca42de564551972c1666a911d44490c154e12582a3aa79d8ed34488ad48ea42a7a1833d0e3e10a3ad051111f72cec90c16669f)
(br 136
(k 6 10 0x2032323628286a4a2ae63739385ba9e57532ce2c4ab1fe55a7e3e3fd0595ccc14f2b4a92b6884eadcb129c7faadca47d0523e3953599bfd3f43)
(br 96
(k 6 9 0x469cb434fc74475a31909f8e9930114e4a87691b434f846c75a30909f90853a54ab88ca42a7a1a7e56287330b7a1a9dcb05)
(k 7 13 0x20a9f082b95621fea964826d7a64c2472a56ff1ca95a8635c53caea70542c6c15228a85316332b05a94f438eb95fe1ae50d3ebd1fe0e292a7646e5848afa4b2b06372872bdca72a429dca9d959251ef2b24f214fd0e0a54c9d266a980891c944089b274a795892ca5052c5ca2125a9da6b29c9d92582bdd3f4386adc6897a64848af50d8289d1571f4ae02df))))
(br 65
(br 111
(k 7 10 0x17225557212424651d4860e47455cd60282aa44c894a468d8489d2ac8f80b44559298391347d432872313f50d570b84854a04ab82af44ac4cc8e8a23e264ab85d8c4cc8e7e152bd264549224e916ab26296929839518fd8c5e93323a3868a9caf27494a0aa9216ab24a244ba212ab42af4274a9409a298a66870d)
(br 131
(k 7 12 0x1059fca525252d1082c666692b944fe530d4842761a64932242a1c344dae57a434ff4fa14909a272a5623cff4f94709958cee1b1513e909112661a29c992229f68b348aa522b4bd448a2a0b19474459cb15173214f8ed2768f1a290a148ea8a8aa661aa9)
(br 136
(k 7 10 0x950ab4fa14d127e4a4aba1b944fd274e94747c68c9d57011ca1624eb941cb434ad3a9f93c14286ab90855d1c216873f68c2c4cd276893313f43728a1ccc568fa689332795bfc2bc2764e8502f8b631a764e99a3885a667e2bc8f13e8527e969274ea66870d)
(k 7 9 0xff0a9858ed7fc642f5cb092028492744d2b8282ac42a7ddb0b0854f9a309256729274fc1686c110d55848583274f8b923d0d1ca86aac4761a997b91d264c92864da16bd8489389fa4f514cc3449d829f2f60b25))))
(br 49
(br 131
(k 7 11 0x4355e9927c959ca2528ebb468c868613e552bc8ca0ae599aa492856c968a4ae2a1ae420ff371524093b478986289d8ca144f9ca56a3262c5456b348c8ff8aa0a94aa6668b1528a93f42864c55da27ce52f64a6f90118b2b48484b9626214ed0c23945ec850b0937e869b)
(br 136
(k 6 8 0x2544fb448f84eaae26e511e344df4e868c4d5624eb537e1b011564e93343499b9627052569390921a729a327a1822d3f2b15611f3550d3ed113e55b9666ff)
(k 7 12 0x1db0d1522ada22d4d1305ca3b4d18ca1aff2661214faa5da4c89f60c144f9a23955a4340ce9b42af4215364e8857fb956f0915a54880b452b4c86120284a148ea0a848a9af4d1246a980a65372f17a7291d51c4fd0e1a1a31d264c913608191a6d6ebd8484e9330d132bd24e9f82c9491a2644e0a15247d5733135549a286c4e02df)))
(br 41
(br 69
(k 7 11 0x829352ddfe41472c95ef5b1058d9257b90549617371625e8c54c96e22a45652d720ae554c1c94a82ab9537b872d5e662b49917485ad49abdd0d9b87bca50548454a0a2a57a4c994629322430754a04888c57baac4296e445254cc368f1305e93309404ca1bf370f7549f4c5409fe444b70cd859229937e1b23)
(k 7 12 0x549331313246d522f63f330d7404912561a32499549016886ba64b70d78da157a3fc92c1dca0e54750288c1c5497a48c2c5b888c0480c3533239fa6c395011a30b434f721ea6088ccdca86a144caa4eeab))
(br 33
(br 145
(k 7 9 0xbd2b4425015ea9c37d0e4050d5eaa460a1a5ca7c5497a42c80aa5a229caf27ca986a644250d9290d88886c9486c456e11584dce3615b096fa2c4357a27e2227c334ea8b033c250142af56e2a48d9017faf480a22d124a8d93f88c35329b)
(br 137
(k 7 10 0x434ad1a211aaf86a64469326690d5baa44c9926897a4452572842af4990c954972444df869ee569b132475293dc72c155226cad25282aa4a9aba629ae9932858b951e3341ca6f83aa495b7d3a55d3711146d325bd1e1a8b)
(k 7 11 0x5b93785c944c52b7fc4484a0a2662a2659a256ff2570554c6c4a63262a1620a94c64c51a25ec2e2a48494933114159a05d3888f37c152954c1c59cc5838b98f8991ca5cd9c5ca7cd634482b94b910b4251141572415fe9fa19074450508d314a94cca44689f82ae48da22ff959ec495118f84f9ca1c47568a3c92a228da2eb620a475117fa7e86ab)))
(k 7 11 0xbd24495212809a2958af2a61a9927c0b7929098d9be6b9b8858e55bc2488c045b9bf0db98df446568b10a22cbd5b880a128698486c45329b1324cd4704cc6cfe1331b3bd4d562646f932913246fc0442b9441c6fac4993f9ef2b4d9111ecb715284c6c95a1a425014366edf2564ad21a38c59b8992a6530708ab45214368f0b1922528572a1a2dcad21a9992bdd1713))))))))
(br 91
(br 94
(br 137
(k 6 10 0x77434df1218da942e4d69715eab0fa324d68698a0fa45482ce512af1539cc3dae1be6b35d5a8b28c28c9797895984710b9839ee64c8455a1b01578494ed90877869049493986bde1e9b)
(br 131
(k 6 9 0x4f9ac2bcff4589715e4ba6e86531724b8999ad1615e4292e25e866b4d98c4e67e579017f825cfd214350124a1e4811f642e55389f0a09f64292b9572a3)
(k 7 13 0x435014149792384a1642484cbdfe12e42c6342d0e0a27e2430f404214c7051db0d958734fd0dee2bc4760286aceff20a4bd09919fe85cdd469b21e202f73fe662870924223aff7bc06463fc7f9218789b4fd0c1e5fe21aff20290c3dee3fc7fa1e43e434382cace64fc50e12e50a1cfe032323a4f5153946fc766eff51a9c26e422373d1ca92c844dcbe124844dcbe0209b3189929c9f39d0e0ad7)))
(br 114
(br 107
(k 6 9 0x424888a3486822c4c64445cd04ea28292a8e764451d4cc1c26f1d4c94e0e641d464ad267d29c8cc257305)
(br 131
(k 7 11 0xa710b33050c15fe1f5022c505479729324229e3a2664a1f4b99ca8c1413aa84a78ea222171d4c89926e50e42a72df33829cc8a85ad0c3aa4c998eb143a831c84fa23c7d99828d433b92818d3635a74358851d43f9cd46a18492d4944750939cbc96a3a9292510b1d50a8d32c9)
(k 7 11 0x14d051628298c4cdfe2c616829cc298b1414f73193d2a6319948281d5053ed05ef1939d0c1e5fe7b87f9463cc259241484c8c82c2c5196282bfe6e9b04eca423a9397a65fe0e6a1828ff132f7415372b11d7f9ee4048ebfc9b839a16861fe731fe9395c1582a7)))
(br 134
(k 7 13 0x12524aed1027694f0512b20f0f35d020459d4e25448f40ad41d444ad441d2b3a9c6a298a663a0ea9929cb5588a737d2513f83ad62235c6bcdd2b20e1332746daea308793e9b13e8f4c90f27dbe0a258a7d4f43132afa1e43d396fc4e0acd19a8393f10aa728683ad4a8c94df2465153937e268b1326f899919de3a29c3363a95a1e44daf2509ba1a26df1326f9dc9fa6e9593989a2e0ac5)
(br 84
(k 6 8 0x11d11ea50ad83c544e63222e0e14f079087d0fa7709939926a795c144043bc862623aed55414d43158391ec911d257158392145602d7)
(br 144
(k 7 9 0x13a52c4c8290560c1c6f90b64a6c8390143d0560a9c26e89b7e0214f1b4de0a12699c14296827583b1482885608cd4e8cd52b5c416564160e19a53d0cd70ea82c1d0241c82b5c82a9d3a20f11073539ae9593383c15729f)
(k 6 9 0x20a9320288a0a9d11d13b118390f7b8838a760d160a7312588892a22931263049d538a77b8a71dd5f999ce0ab91923b63218c998e83c98c2d4c6cd266221327688eb049d53a667314188a4e0aff))))))
(br 85
(br 96
(br 125
(k 7 10 0xe50d13965256472ca4ed908909a3554f6224848da43050b990c46a28d072c1636888828e5689fe2629c1130572911689fe4343129504fe808d122e81c95217688f11320dca7f82c9c236528091740e0ac5)
(br 137
(k 6 9 0x28e34686831059c9dc0fe831dd7a1dda31f1ca80880a127b98472a2e459a33941abc3de3a9c93311d4d5129c96a938191d2df11404445398b916127394cc142065245e3a184b59abddca8f)
(k 7 12 0x10b1fe82b9442d46d10a34164a28e3a1bf052c633031014250b28da2051dbd03050a38ebfdca2c48ba4a396330581cdca18f740cff163311ee4de0a58a3c829fe06d44923052c49a9ca8ea0607438c9012070562a9c1cc8c932830a790d0c0eeb59aa8d3e21646c249aa87015e8a19cc1de1280a8da31f)))
(br 98
(k 6 8 0x4fe0b0328e8ea3e6bc34e51398287bc74d78691d8184d626f772a3c3951d898a094190b95f6395fe1af1721a6ba660b1b)
(br 94
(k 7 10 0x35cfb1ae5390d3bc7c4d94e7f0e57dbfc4a8d147c8fc95064743463f391f642d098fc94eea30ff8a844ca39ac7e024c51335d1f3ee3622629e3f0122627e3e8ec268640c3fc4c4263e47c9f7da8c8fbde4aad11256a7a4955150e1247d053fd035381c5a21173156cd52714ea3c3494c242a51253c15f6df)
(br 102
(br 136
(k 7 10 0x8ba4f0d21b1321a43423e6aaeb463eff0d12d5259f91e274474fe41cfd4e4348f89c0c4e53d4686fd1d3f4d88f2bf332731f0d75187f1c55b3f2068fa363d8d11dd46106d16fd1e6a2549fc0c7f91e3fb4686fb)
(k 7 11 0x345030d123f35435f61a31923e7dc35fe44cfb82ce47da061033f27e0b2508ea3e1a45d3526b0d7d83bbeca735c86a2e8f8288cb45ff1b029e86d18c9294761a2329b0568a720ec73547633438189b14e27d1f19828d11a240d5b3543490c15f6df))
(k 7 11 0x86ac52523e40c92c2c85d0d1f479f6a32b44a5f628e1a2eb1f2951d80b7c4cca38fa264cc7144df61fe8fa3c71a191f93828d03a1a3e161f6952c5134dc4427ce57d89a94a88bedbe4e4273113fab6261d41d4fead07588b7d6242c84cdd132131f2127688fcd622fb5188f2c490a1a27e22fb12528e5276a230913f2be1a11f1b728a34fc15aeb9)))))
(br 87
(br 94
(br 81
(k 7 11 0x2468d8ff4250d4051aa707a24431a568624480a566a2e5071320a48e1a37c8dc566a3dc56a9d1afb23a1d65290853c7521a58d150494bb672474468eb216fc1c3a876c1c4c8fa38923054044c8e23b52548c3672424fb44c80901899f7350c9a98f61d47d31d0c928ed9cc34c23fd0d1f686cd62a9b)
(br 65
(k 6 9 0x23b4341c95b7c51e4250ce251c38d0dbf0d1523895a255821219588d9c921a3c35be65090aa486a5a948e290d0e0e12351e430d425beb9)
(br 77
(k 6 10 0x4a593130b5a19c43fe5e8da0e21286a0b530fa63a18729bced06135b24495db0d898405ae7da1b5110d2486319ccb4391a648aa1247484a54f7a1884a2a951f6a1bde461726b11b45bee26ad)
(k 7 9 0x1fead0c23fe72c10d73ed8222afb56c6c56899aa58b070fb91857091629ae26df101173054365620b1b48dae14df6105959292e642c510548636485724a490d1ced86d0e0e314a91ca99256244d6485356bc6c6fc342b52e41cdf48ae6267b))))
(br 98
(k 7 11 0x10545d0d1cb2511622d4a2427b0ff3db95924850d3948f21a64872953178e88aa548b9f6a9829c52707126234a5909f6808932369bc860a20a912428989320f4782a361a0bb0510680a9480b2552404a510149c152adf07fb963a8290520a950fb948ff8eb951ac1)
(br 100
(k 7 11 0xfb2328f1821431335c468754dbed4626d013edbf2124a88a0e41cfb6f919445fe9f1fe455f60fb97ab44d626df80841a9420cca47c560ea9047b062620c25313889469b08ccbd1189a3e1226d2b7f892c2492c55f626c278c645525a98a0a7b198ba3c4b9529d13396a2a8ebfe0ee5)
(br 96
(br 111
(k 4 7 0x1352344648d88a0a950835ca7c0eb1949932d1)
(k 7 11 0x12b0512b35cea58c6484a2235e322564fbee428d20a3fd059a8fb0fb49a548b9f6e54691d2c47f8e53451f351ed2c8c8fb0fb889da3ec41a360ab94f8222b923d26750feed265a21326526a41e2241c27c4c9a88d8cc5d268f09382ae44ae228ebfdcb3926a1628f829114ad43257194d52a40426e8f3ac65a24a51d257111324451d20d1b4312b11f134988f46cd45c88f46c65ca61))
(k 6 10 0x2b48f16271047a4cea0eb1158a6c41d6254882a2f1111776a224860b074f9070c68b9213ac441d44660f257687dcd4b54941e919279d6229307547939395466fac5a2b9)))))
(br 107
(br 81
(k 7 10 0x4fd3586bec8aa1aa927c27f118183e88f40ac49f86ad4819623b50340446e2afb54b240fb42592951094ea7e420e68cd04fb4048d82ac85f7057288ca04485254653a9f26aa1840c66764666e4450593a3e06c126a9b8e5978afc4c88c0c20b214a67f073f9054341c48da0e7f7db956223c829fc8cb94a95290d42483bb486a6a3190d4d4a3a87213ac448c81c6333f92a0e21aed93c153eb9)
(br 79
(k 7 10 0x26d3245d1f1122e4153307083a3e2227f1141e1ab509d56b2420a71a8a16243032428383af4415258390b1058cc0c2790b20b19b7c5c82c9d1e2c50142490a322071953c153ac10ed8b91742d2782881ccd272829ec5c40ebe1e527829ee22207194248196266c455a4650907590c441d64a4fd2750e3214f4395c15821db191630d27a66c441834172c84a58bd9099b2527290c160eb9)
(k 7 10 0x2648f88c0c4caa48191113247ac61ab513a4789d819035888f22aad54b244353223b0d5ab1482a1248531878fe41482c6c82a132f4c82bc3c6f16243506819fe0e424848ff1b56af45891b07b2150311206ad5c85291982c0d1b20245d0346c9582a658a4247dc841ce8705081a87053f839c163699212ad5e89520ae50959ce0ab112a9294382a02bd1024fe0a41563192068088ba4c479330382b1582a7)))
(br 81
(br 94
(k 7 10 0x1a25c8b9569292e468c3506415093bc4c2b4b3a7e831a2516167784c7ca193781915475fe474ad8fa9c137b1a8f619a89fa0e0a2b4a2b461234435a7c9195156e6a912c259c5768d1e1afb27227f0d948a720e420839fca445c85524352d2a6324759fca4869a31d033419922e53e3ac868619329192a3c861707)
(k 7 10 0x27d0d4444f94b1d12710e9dcd51d4088fced4b0109f888991367586856c0cd120e4d6071913f112064fc1562cd0fb4254a3ec86a4a90c1d3eb90fb9aa4222a858c69b8188ebfd351377f9250ef194ec0d5ac9))
(br 94
(k 6 9 0x9f212ad1529a98a56c0c918b911d4d54795c36067b103959091644b10968a7e8620b0f629cc212b922aff9e90709f23687092461743ca16870d90883ccc41e4292d0e0a83)
(k 7 10 0x8e94a58a6c889294694a58ae407da073588a357211f43cd44f9a281c54287357f93581c6454a064653f0558b34445054a882a7e42689014166a25490a047f89dcd606b1207058cb0443a3a13f40c36524352110f0120640d171d12186ca51a26a8ec854a23b011061dd9a3363b0d4c939264294e64050f40c844a5324dd1b1233f49c348e937908938cc0e0ac5))))))))
(br 85
(br 129
(br 95
(br 142
(br 111
(k 7 13 0x10255543435121d485478a926ac110288a151ab90715691a2232b28685cc53211e3f97486a0552cd03aa2a9297e7e20c73998819d89ac949fcc6e61d498a0d3b22333a79555141cd0a4551b5910dabcd48585540a2a63c4656504b2a6b31183590ba4993b4ad2540d4492c26869104b369024d4ed34416d0a815c911222d14c865215529b)
(br 136
(k 6 7 0x38a2c858e6c10ca344ea29d0ab91da2154e45ab49284296d4e3bc7108fa7c2d169124e779362a2cd6283a98acd244e24fd4f19b4307566936d12869fc361699)
(br 141
(k 7 11 0x123492575111f412a2629df3109977a2626439a9e8624a9ec9cef18a3fc4c4ccaed681085a5689a4516244c153cd41fc609ce865045cb04ad2665614e852653655ca0d7e26932869594313268d5e62ff)
(k 7 12 0x10b3113271212910aa173214698a262ed22c8caaa9eb44e226229c890e28d39bfc395022eaed344ea1b51a424a742ae453ade204b63890585a4686c109b6891608aa086568912b9518712050a4c422e627156871344930d1858e262a043f8ce9b4c81b61620493344e2b96082a9362d6acd0e127796c23d3145850cbb5924da271182436a27794384c2d2325))))
(br 136
(br 114
(k 6 8 0x16530a144795b27131438ad0fe99a2d2313099cdc99cae8213a48a9c47a2e6a10aa73445392699a2e62ff1254e925234929a55b09)
(br 128
(k 3 3 0x4cc9c22d2313)
(br 149
(k 7 12 0x3f90b31049a668b898ad06b40a664e910676094e688916fae424e994e844ca1a83274ca748b1f8d18d885a2cd12624da2693a9e99339152553114e13a739988322e1622e2b4f6fb349eaa2264c11554c94e9da18a0d7e3629f0b2bea7cccceff)
(k 7 12 0x13262cdc7fcd43fe6ea1ccc3151a428993acc49ea4a29c1d59a8b9a93d10a42e2b3114f6694e3351735b8ab4214759089fc944690a4a9254895b37849fe4dd21040a4687258991b2128dcdc215373f988a1a6e25683091a2b9216ff12a308814ca464f55))))
(br 127
(k 6 9 0x283094648489acc62a415358cb0493a2a257418cbf42668a3b6a24ec29e6a8298b370f733cae32e90a79a8bd3e49998893d05355693526a5cd43a0cc5ca506571b)
(br 154
(k 7 12 0x569cb253f429dfa244a9748912a5be9b0919294624a49516915689324583131822b48f1827e9d33306d4886730656569cb25308ad07340b054e3a45682aab5472522e89a561d4ad92b05da11b86a32912b44351a4650d48cadbeb924a1032551895aa4950da4a94e22a85cc50d45a45fa12219e566125648a2c485190e32b4594e8ba35d24942631726315466c6910e9216714690d455032b6f853c6d5acd)
(br 118
(k 5 10 0x13ec109ba86c14f93156a1c92a6c8ba4e86893d04e982842d3b50546609d52b2165eab64ab9)
(br 73
(k 6 9 0x45c8991324a9b22a7eb35334104c95a7ecc6369087298b134264af914f42513929414653329e8494389c95223f5ca46e5705)
(br 64
(k 7 13 0x115424629092e6322169994eb94268705286868f926f05aaa563e50911993a134172c6c8aa1a8ca0233656df21a9099a5048cc1612e90cd19a85ba68213b66a2684d0cc509f668df19cb9a789f53e130b1324e8994f87f42d3348c9e0a7c93b3e429e770510baaa8674d041ef0566905489d22e58250cc53a4ce6fd66563e5cb25)
(k 7 11 0x424749bf194944652548ac446d27848e512b4292258d16327e849d22e592d042e51318327728e9506570520a7e917748b11f25ea245897a91929214952b6f90943498a57150e9489cb251ca304e995c14bb59))))))))
(br 102
(br 149
(br 111
(k 7 12 0xf90952b62a86cd49a91a19d2b1128e10a3a9ee630aa7b9cc2448daca22409ad3e2bf354450b2428ca2a88a3b4723af7339413e486cd42a9473393b112a2545a27bc74fe9b10d9a93f2b2f719e3a1fc9f11a67888a8c7451ccea89354ec458e831197f94a2ea2224a88cd5192888cd048ccd446c76864551d446b2a7)
(br 141
(k 5 6 0x51c9329c2d4ee50cc553bfc3b93558c5f7d94ecf)
(br 51
(k 6 9 0x1054cc946886b4c885a64d19884fa9e4f5fe996293f2c6a7b3df71111518b114c9164fdf6fd0fb9aa821024aa648b27ea7bee22e9)
(k 7 10 0x14a0e2c5aca6445862a64ad2888b3ec6389f62a66b31108b9f87f27c8b28952fd0fb22e6a12a6113a9922e22e90997f863a0d9e28e888732229d41a653e15ad13ecfe3fcb1a7e4ec448e9638893a990fead53d0c5389d63886a22fb24a88a6cfe0c54cc94fd3a42649d5396a45c453e2a24e917116784594efd232e91414f453d44a21354eb1ca893aa7a1c45fe7b))))
(br 125
(k 7 13 0x1053f68226e6b1b1371509b9aa6311242938992964a1d27e9bf1549e8e831fa0811b53693a6b1b82852637051fb358683f6829ac6e2a26d334c44dcd62292a44454fda08fd0df45c566a049d4637357c8a19fb314943f95f51d9e58e7ea7cd622ad)
(br 137
(k 7 10 0xa0a128f0777f90d2d4fe20d9e2d51f1126ae92124c96a2a2a0c153592845cd5d3550b54787f132cf14a4c95140a3e4a344b522e231d135465fe0ce8316a4e97c7726a7c8b5889c59e2c45a917374788b4243e612b53dcfead)
(br 155
(k 7 11 0x1190fe46d1e22a88a826d6fa6c6f9168c9a22228aa34fd10a47c654e11f1b133111032520a92a2a415358c8812546d88b7d369126a1cc6b4662221686465be1dc8887558c651e232df08182c944c86d1cc6b6f89933c45369f09283ab446d8aac4a5a088da2efd1bf15022cea8f58c666a0df9ac6df226a92d0c1fe868da9c68916998da455254ca3e22ad)
(br 161
(k 7 11 0x1254748e9be5a994848b5888b537e3a4446d92ab4888b58e84464f1d86888ab42d4e31d92b44b1a3684846c14752c5a24d43aac5bf191094150d6f815ab12466adf8c8e90853a68edf9091126a52a0b55928445329f0ce8f11168a124fe4a7f0aa848a5204ca1d4992068219d22df8ea6c9093d1be74c852510a46963194f91949436c6d221228f2324d93e8513e9911a5ab7e3a26b1b44488c95194755aa7)
(k 6 8 0x222748936fc647483b8e63da7c2667e8388b149f93546521749114d44ee6b1909f19e77210934466286c75be26b5514a40c764a9b))))))
(br 92
(br 111
(k 7 12 0x11f1922258a6c86909344848bd76ab64a8e842cf4408eab18c89ac944fc84a08919ac6490c754e2c51d4dd0c84a362b64a10b3d0eab13de32464ad23291539373716244521102489113fac4869598ea32f753846c448ea82888ce60c84e923af741cac4d64a56484d0535908aab4622fb)
(br 96
(br 119
(k 5 8 0x4854f351217d96a68921538fb11eb5344eb1124e1d622ed)
(k 7 11 0x256773ec43a9c29e868d844a9cb63ed2e3383148d88c84e91067d94f05a797c689191db3516a76cacee44482c648c98b1d53bfc20cb595835cdc62cac44903435382064a2064305243117da7c3f489c666a29c26aa33aad6220b551d0d138e82050a4dc409cb193a98442a9e0a2347526a9b9dc4756a81075449b5da2228723a76a8c4dcce46c15a28f))
(br 104
(k 7 10 0x4d99c7525cb5137829051d4972d6221cb372d44260a9192a3c1622c686978c891768b544e3a294aa8aa750ba84c9452a5c44ceab588ab42228e872c96bf1320a4853188becfe4651d4449dc6c10b8e9ca811c68725478e544484a3672c75dea3)
(br 103
(k 6 9 0x23b13414b13dc44e3a465222948994e7dc150b1b26a8e8f724b1376ab41f735588fb82bf44c5de44c24626ef7694f2c438c4c95a9f217d877a154e0ea3dc848dc4d6b11)
(k 7 10 0x3b423e2e8e9192e2a0a3b09a1ab42870977876a6c84bbcfe27e779437fa154e1d46d3eca747c6c5382c513769fd5a474833ed461da912c4a747c944e62e8d84bcae1a0eb318486714e7f27e422567f2568592ba47294e5a93522e5a94f1d4163612546503057e84e4ff1312e14777c850aa709b23cea4fad6221032503ed02679ac850513e27d4e5ac45d2c5)))))
(br 96
(br 127
(k 7 10 0x4144c56282c5448c648e9058cd0c9ba368e94326aad47482a4632a70938da3a474d246462a32f72870553caca09278493549d2b4c6224c62a45474cd632ef1199c8559a91198898d545a9173526b15414d25548cc54a1a33051db35488891c63b13)
(k 7 12 0xa714e9f11127b434fbbc2222b5da8f9b89e91982a4a8fa188d921a1bb44955a20cadaac45de20a888f75be6a7696a8f111728e535bbe268724a889620ed47c95ee3ec7d925465a28f828889da28f1982892a3305a1a3ca724a82becaa874cde2a92bbe120ea4660a8f232a78e88324c3b444c164e22e6a4d6328f1358a93b11735b788fa3bbe2691))
(br 98
(br 82
(k 7 11 0x14e7f13aef3fc778952767fc14cefd07ba27257c93922692d460a514899df1b8ea0244c9ea049588a648c8999883f9df359088b08b3fc4cff888a2d3c89a228b9fe02e924a4c94e1ee614b898a3a80a65522033753c9bc4d168f)
(k 7 11 0xb50ef8ea6474a2239636a7099989fa465d20959889f9ea644c91d4289f555354ea9c4f8ee53ad6226903ecb5358a72d52b113d88dbe453c743ecfe3592b11428b5479250ea348a740cd50526a7fa631174844e231b4941ace90ce9588cc4444339cb25358ff7bc75329b))
(br 94
(br 111
(k 6 10 0x17c959e9d2ff1fe52841632ff04b28d2252c748e94a4391d4952309a1a3c8482b6871b4551d0834590b197f94aa7212fb)
(br 116
(k 6 9 0x4651b49490a36ed18e4b9ee3f8832b50143c4c958a78c91940853c66621067f9089ec5d1380a94909125688f1fcef0c290a6e8e486030923620d0929e32ff)
(br 86
(k 7 10 0x528a7345ff1913752c5c8b9a245c4c44dff1d21213142bb5360f742bb5223bc689fd4b25136539de7d9312c452b449b9f689a451f1b1361fd4a44d2244d1707f52c95f20ff138087fb44a78c8ff44c68a8e3a23a92d2c479253fc4c185362254a43cf61343)
(k 7 11 0x8b23ad11da458a568a0c425de10a3956a9b05ac7502475a2a521244c3de27194591d22d0968a451f250fe7d852d0443a55de3fc1847150cd67f4d93f23aef11da1bfd4e46509098bb4d14d8d152ce45289ba4a9ec250226d62e514a4d90528cef68c74414f74d9f64651611da1a6f0568a451f1b))))
(br 99
(br 77
(k 7 12 0xf709aa3b13a19133de4aad0fb266a23b4fb3448992a993393a4c53784c44779fefd242928fb42492a66263ec7fa22993b656e912144ce92a4937792b50d09256a1bb482b45ff1b090d0d4f438fb035a449f84cde0a4847fcac76a23314a91948525147a1c6c26b19435117fcadd2df)
(br 119
(k 6 9 0x3f443ab4e9052c9452b462249511485da9d10e035d0d131d2b54a133133a5231b041c86864c88351d1d51891748a0c4ce923a92d0d5b09)
(k 7 10 0x236cf1114153276bfc679be1fb053dc4c9dae92328891174b7dfe830994e8e9338e923a9aab4fe46c56c2456b4450d0699117424d1358993ba959e3a5432a29911956b45ff13024b4388a6acf23727488f923692a4f0507f9ba871184850891448f7569fc4c87f569facf37d4afb)))
(k 7 11 0x13626e267f286ff0755884c52788b950e21d4a8f11d77888b950e474fb1133f9dc8ebbc3be3a8f52a8c44cea25498a4e87348929a5f28eab43a901528f9445fe0ea9b8eb7c0d71b28dde7d8fb13251bbc7729c146d18e8753962244ca1c752780a3d4a2648f24aef1254651e56c4d62cf))))))))
(br 137
(br 141
(br 119
(br 134
(k 5 6 0x23e76cec489af3525a98a6a47e7311098aa6af1d)
(k 7 12 0x2b6a9c5472a73290a949dda18a8754c56d7e2b4110a9cc44272d12aeed8c8344eb4327a8511f569cb4b068dbe96304d1adce622099489af4106b1fe97358a87689315e6b1fd5f68d0ca0d5e3aff0439722e526e5286d79485f95b554c4116856bcf6222968aa4ead17ad7a0c242dca0a643f92685959290b5a0c944496b355685a9a3435163a56cbd3449ac9c122adaac7e72f9))
(br 124
(br 149
(k 5 8 0x314a90fe1fd7a668671fd8aff16acf0cd434a14c8675b926af24a689312a30d31532bf)
(k 7 12 0x9bb1c63a244c89963916bf1fe67866cd43366aff2887fb1e86283373fd2618a6519a7718e9b0a19ab44ce334bd085448994db1c9daa69ab452339137a58cd112c50ee50b4424d9abf45844a64d11a25fd5c68cdd8f1d0ff23d7a2643ed0a4cbfd8e26c8f18eff629255fb9433539aa8a998f4307f2fe8327929392149b8e2cd8e8cf1fe15b4394a345231f9ca4ec72fc6896a4588b38b366aad))
(br 127
(k 7 12 0x3443449963a6c7d91668932a903fb44bd9c85f16a8f7295b6b8a93ec5ebb488ad45a8fed13b8ad87f1dc89a3bec47512d16396f4ec2d8ad3053a284fb554d738d1c9e875394adb6aaa6bd2c19aad3b91e23d7e304bf448ad5e9af5b45cd482939a0aaa0feeda58ed284d73a4c5111a88338ff1162a328526a62a32cd18a6b9d2a9a38993b468b347498a49aa42f4d135abc5fa2c549febf2b)
(br 123
(k 7 11 0x3b431d2517e8b8c9da17e8b19ec78ecd474892ba4ed679413157f2b24a9593554e7257e3b2114776866a727508f5e98e5fa466a19e9316aa9132bf8ec34949363b86298335478992d59e0919ac957ee5)
(k 7 12 0x35d21085489af0d07f0ff1f4868218ead35cafb95219491f3446bc8451e730d888b92becd1727f19e5e8a3669dc5695f5311e57a2c0cd46ce444a45d223488b3d5ac79abec94a721fda21a3271a32508f5ece5226b8af0bd3448b44a44d70af5e8cf63917399a8891dc22d7a22d828f21268afc68b3dca344a91d2930a1929da68b3c239ae19b4162afe5644431cbf489ae8ed443f95e67ce61b05)))))
(br 123
(br 116
(br 99
(k 6 8 0x4d95f010ff438955787f4daf44aa8a264a11025ea6e4b2916e216324d89b62c74122af2985499a5512325339392a4ff0ea40a445eabd4735)
(k 7 11 0xcf0a545c843f95e26a9567840c7460c6447502c5139a7860c7467c06973547c5c1d4855c8814d450c759b0d1da08b19d4ac5102cd9a845932c58eaa44948b14b179c85bbfcaf9586111f1711e8b8e8358ee3fa9422e6a8712a44abc96a3a2bcfb2d48b9aa3c297353ba569b80822ceeff2165190a45a3c8b9fd5abd))
(br 146
(k 7 11 0x233174d42f64ef90915e91963866a2c498b94c57e7518e9186d1c3148f9a85bca45e8bd51cd61a18f352dc23c8352936c57cce44653952e2e4c462ce4458914289966877a5d461a4d4b7262c57cc740837c916b75790d67845adcc55fcac1dc8f9397a26cb905ca3d03199489b4644793240b142e6a30b8e927102c57c88f14647abc47a6c23e9693a466ae5)
(k 6 11 0x47af4c713345e3ae51194d58e5e824d5ec1728c72ddf20a6cf17a8f2326285ea3e6ac18b863c050d7d8bd1f26397aad14a6291eb7458c72a43063ae54346398a294c55bbe53339)))
(br 153
(br 99
(br 127
(k 7 11 0x23a2266b0123a3955af923a1ad05396aec1019d5151be51a54852be56e1c4448eec102ea44af4187112252a24d63ba8e6b3920a9589114645091809c66ae914a33935308834d52231451cd53a06933491b7cd4e21439aabb6f55e1711)
(k 7 12 0x9c923111070516e48c048895a1dccd20d6ef924a56a3a9c8b72b43b8d12b539224d6a352871089272d135a8c3398284830cd4e24ea0d231f0fb2662226b1126a48be55a4d505748689f29151b3c2464a88a02bf06b24cea4588b182445013e5465b9ad12404466af050714894226a6146b04222713a87c9f7354451a29f052ea8c2360a7cadd06af))
(br 87
(k 7 12 0x272bd4145ec052127280b44829059ca4a1ec8317e8f88b9441946484bd222d124ae53d841af441a3ad1182e5828a93949c883225d2bd3460203db16225ba245bb45f3670c58885bce5254445497ae98286b1a262c441857ae9809110f61ec2c9ad123446133506b77ccac3951e1264191f051064788f5ec05821122f6730517b0174c5c74888be59a6096e30438a8c62add268b)
(k 7 10 0x45cf91f24ece4689f295adc33495b152a334b713ac57c838ad4b92dda3110ce152ff958c547ccf908cf8b8ff4257ae9047a457a3fda2c119a152bd304b722e305cb0b47874b34bd122c11a27caddfe20b25122184856b99b115fa2c3391633dd222c96ae422d1e5fa457a272809dccf2fda23ec52c0642304b933cbf11e5f9113bbfdca272cd17a4453966c7c1519c9dd9aff1ae48b3df2a3)))
(br 147
(br 81
(k 7 12 0x1aecf21a8f1a2af2229c8c147882a12b9272cd3f9dc5c922286bd848d1274c1424992be0a27468b05098091117f254043455f397cd4c296025682b9ad22245323e4fb24a88c25065f848a0d096784448e831223e5126b57b1c48909569ae3ec769a29d304aa9ae2968f0941884a944e97e914c8869f288ce43a9fd5eef)
(br 45
(k 7 10 0x40476be47cce4848917c8639a30514af94c909394829f2af47c945a99a3bd7223d2b45cef628bf17eed2d4d10f93459a99256809ca77b14fe14ae50a5809f284ab41fd4a99638779ec728bf7c8c577a3d5f11)
(k 7 10 0xcf09ca3d0e3899eaf159515ca2d55a9c9fc5f95e20d9e16e60b44ad15a60932bf3fb1c3bc8bc0472be55a2ab0941482c058220a7ccac829de7ca447cab47cb1c35e0a7cabe4a4ac4497e911de7cab45a9a301256728c1808e577a5c1ca22582912986d688ad404910eee54cb1c4acea434f94888f18a5f9edca2d4d180abe234b)))
(br 165
(br 81
(k 7 12 0x3e45abfc86bbc3fd9a2fd226b8639a277a45824e5257286badd353bd5f1509aa230d7789c9d288cd4768ad88bbc4c9226bc345a8891dd32e57f90b18e295a3411221ff3952cd51d1ca639a31180cb4394d72bdde474e524ad77c8a51399aabe032120268a423b61a16ed77c90b72896a4a9111192a5a94ab45cb5c88b95df09)
(br 99
(k 7 11 0x23f013fcef0c5888af74a0a4e51f7c9fe395de531d29c9f24e44ccb5fe25a7f25252a228b0d642d165377d5c60a3a808688ef0ff014cc465a494809fec110aad0f93fd369972d0c8f95e7c8869d4ad7793923a2169988cb5feb7)
(br 87
(k 7 11 0x41452926f91f2345de990f99c87faf4a19254e526d124284bbcea109779ec8b1f2936badc34602848779f27590862a3c22444ad58a7b72c44344ef8a85f9a235c751172848bbe1212b35b4424d1ae5828bd3442366b391cb1180b041dec148877c25ae2a48b2f602e9)
(k 7 11 0x12977c2410ebd808bd2d4d17cce43fc869f2ef9cadc2dcc54e84db15ca18a5b95aef18b010ef62bfe5a344911dead39613110ed4e8959295051177bfc3fd7b019688897b2d84ba42f4d13960a17d1f23e024acd111a62a16e57f9151111732172c2c4b55556c25dec1))))
(br 99
(br 171
(k 6 9 0x484568418ff394cb942b57f090fe444c15f8c52ddf24e52d7f929484971428510da3a3aa0c54234992855e48ce5de8b0d67c833686f95f9fe11d689addea3)
(k 7 11 0x4947d98274c8451d43889d3092227c9252660a7f8ff444a57dce484896a64e93063a112c1136e980880cb42e8a544c255a494d1136999c96c3be9e12266c2515a392129e4bcb6221fcef748b59fcb5bbe728b26294a6a928f940457bee4225288beca1bfc9aa8654e2301968a526b013e44894acf11241506af0774c8a90d7437dbfc488711ac449427557bbe72a3))
(k 7 12 0x9cc5c849112ddf24ac5f9d45fa443153988982e50e290a0cfe3a46badcc10a3a727524462b5ca67149a2c16b2d16ae57f9217c8345cb050fe90a72f9a9821a96a42751c57e931065f9fc47c2d16109ad9ec3a8e293242968d19ca2a52909485727f17a9e9a26b2529088eb44ad96c2ddea3)))))))
(br 125
(br 81
(br 102
(k 7 12 0xf920ac708d88b443e51e3f51143458ce4ee7513541539908828a91dd6327869117c93926711688416424d62a23623331be7fc9c92a727ea22a7c7d8e830ff37c8f869f2688889436122a20e234f20a4162ad163a44455254867e1352bdf3119986b23caf938a3c3636d70955741c5ff358891513538c45a20719ac6ca18719ac45f2ad)
(br 92
(k 6 10 0x1110909d622ef12182b9424b27868486669f3be2213f7eb94a90d6ef8db5c42e4a3be360e2242713ac34e9a78ca1df0956af493a429c840af5096fa361068916a8129622d1)
(br 96
(k 6 11 0x3bc2347541a7c72912ff22242d7a415a2445de14342cd6c7394ef1de8f7f892a2b593b468c164e910a12264e49e12246364a4fd3bc6397a4f9a3278a89bbbd2134622af)
(br 94
(k 6 9 0x13f336fa0c205064ac24408df3a51f7fa1c42515a791b689593dc4fcef2ec248dbfd5a911d224f0524f09485be23cdf3be4a3bca98da941226b7791b3a51a21a8aa03353fce2af)
(k 7 11 0x88abc80a22a511f9c8e5508a1848df444a111588ab4508f9055b1cd55a85bfd0e41456c44434aa848a1194d182c9c13e3e2b4a61da7cab4d6ff48883222388ed35a247f839a24531ae6aa123688b455e23623f017e87588a5442511489ca80a24404fd8fa363bcff88ab54ac7)))))
(br 153
(br 111
(k 7 12 0x58c5463c1417a68c5468c4562748c72f48da22d182bfc415116082c66b152868dc15116890524e1c66b155eabc42c41c157a0e7110e7211430563a945e9fa34622b91fa15b357c8c726ad18a9394848db460a25735041abe56950e627495a3506c7049cd4ea274af41b4622cd)
(br 141
(k 7 10 0x33868b3ce6b90cf4598e39c2433c8f17d1619f632c65f6387733ce6cd05f23cea27f2b2468a84abc6097a15b352a59a3141c51ebd338d12a5390a72b5789c952e90ee56b358e0f9416ee336bf2b20ae539bfc9095e4844fe6acd458e6d7)
(br 161
(k 6 7 0x2bc908cd63c2c4852e415294855e334e963c245c93f668f9485ae4acf9345fe4ac95a429f0ea66b455e4844d5fe57ba43a8734a8ff5684e97caf41b358f11)
(k 7 11 0x82c5482c940ed11b3563abe2a29642e907fa0cc12e51a85895bfcd762c44828af3362a294b9424cd2be4a33c63bfcaf7485ccd4e57e8ff256908b919a559a98b4f889ec8a88faf5d2334e57e8bd394529ae66a2caf928f91723351657b46228f))))
(br 73
(k 7 10 0x909113f59a33a2c3391747bdc2c521688d160875244ad668c133616df1ca74a424fe0a3e505244ad6692b1729157875294cf304398d1a4ae4889221f288b3e564d5113e55acd98905129689f2ad10568d1ce584872ac5051cac1105959cac51a226b3f7c838c450595b35ff1b)
(br 65
(br 177
(k 7 11 0x314fe6799a6718a60834583052c4435facd3fc9c3f4e98b8e924ec11fa93b34fe22ee9162fd67abc8b9173f874c85093359e22274c2426a5388b363ec720282a1a42d1774886cac47c9c338b947c5c94a0a9ac7dfaf725219b0d13527efd2163fcb59b1119b15958c722a4153586b348299b0b3de4e20a3e612bd1058491166b1e3edf)
(k 6 9 0x8b19ac71822129f23e872bdfa45d1ef708722e7e2bc73958b915acd1ce3edf18e4864e0bd85b7c304df358b1485053fc9ce743))
(br 57
(br 161
(k 7 11 0x45c90a2ecf067adefd4a82665b113f59a425d2212e930642c7066cb61a21a7cc9612425014ac26ab926d3f0b90b7c20a892425f3f837e1a31cef84d6460c84629830535c9c6b895abcd63bce51cac524282b44fe37c60a7a74bbc3a5deff5384dcc4cd19a9113d8bb5d9f1b)
(br 169
(k 7 10 0x7ec5c668fd84c7ca6c722e26b1f0cd8ba3e537e884c7c8ba125374bdc6695e0ff313a87f20a9ab3d22304ef72876b3daf1b09b98a761365c90544613374f89bc949ac6c68c7d220fd7b94c9b19aa722285a2b5911f3f50b4a8895c9372d95850612c730602df)
(br 111
(k 6 10 0xff2d889358acdc9ac6c688cd4258f1f050c158f2704da5b114559a22acd53888ae488b363e26b0d7b86889566a64589ee669b6172b)
(k 7 10 0xf712745def0512d669378495f1125645c8ba6b1f7b888cdc8499b1f20a295ee47d9b2b63858a0b1f13e3bbde4efd19e4263e22ecf57885c851f1fa3366b177bba4446625c882a9511668f7335221fdca6b87f3de4e3a43394a4444acd59a314b93fc7c5899aa73de571b))))
(br 49
(k 7 10 0x88a5c8b0e93f5721fb1766a3c92a3e1d290c2474c45721f2ad115446c72b66858a0a95d8d36df0df1ee90a0a7f5c8771be8f054b7d1f63668cd14edf4d8cf6bc6c415824b884ba48ba22cd6384ad9b0d6f86bb3c26dd209167a6d9ac71213a57223d9a20acd42536415fedf24e17d275c854ba4729a3057f9fe3743)
(k 6 9 0x5733d0b22e90a5d2710b43b1c639be19b175784459ac722e909123dabd9e33484a424459ac7252df85d8c7f99e54d2b6f8244857fba43fcd667b358e0ef7f9d449cf72b0f6d71d2344bd82a455f1b)))))))
(br 133
(br 81
(br 119
(k 7 11 0x244831a276ae450c295325ac465a8a8b53b636ff061569ca419495c892d3d222873128650e232d4a5fe15b1f50c74a4a2b6874920d0e22292a869f20c9bb94e7091255e8458eb3f46d7e20c8d9d27718eff12e3bd3d4a3452d3944bc251b5c855e133721242420d6f2d68d0c68c6ce71d)
(br 95
(k 7 11 0x10522a92b44a3af4338ea425153dc9fb7e9e434d10ea35a0437def359dc747e8c734484af64a31d0d88c9c2f6124c874cd50d20d16ff24a38841d0c715488dc353247d0d07168c6c93c95227e845cd44cc35fecd03ab7d0237ced548711d4495ee7fa14849273de4a6fa457a27e93a45a21c481127769d53eb9)
(br 143
(k 7 10 0x37e029512a2e53e1da9123a80a958e8909f5e852c9cff63ab448a3a2451d49dda24488a9602d10914757a688b5424d112568c9d3e8f12a5492525a8293f84b7d7a17b092e4cd4fa0c5e8d124abd8486397b094392523a8095ac722292b454a49492b457223b252228dbfc84bf59a77)
(k 6 9 0x1da849ca688df103095e8729a2c11fe8da4a424769beffa1af52211d74a4a54e86bd5287549ce510a3aa4a7688ccb5096faf476b45728f))))
(br 65
(br 111
(k 7 12 0x22c234a595aa466a0ad104ace6cd4f82acd552425a2b9286959160ed95ae53e415a2c1242424ff74852c74a0a8e9f8b7496870982af419b27a9a7e4051149430486bde4eb928e93a7e7e9eecd282a3a7f09bd92d4c51f49c4c468b34cf3f10e50cbf170a92f56e4082fa44b93366a76caec62868d44495a4b271a2cd0ed54922b99982fb3516bf)
(k 7 11 0xb7958fd4948f19ab75f91117262bf44153e8fb049592b82adce7270bd304bf488a93bd4a256fd668cd0fd495115f96ed70fd33cb7668e97fcae668b0cf1414f882a7cff62bf43fd8a4cd414959ae913ec11feb79586288b98cad0d08b309214350a3fcb92671d549191172b4359ae91024f91699c957ef7))
(br 73
(k 7 13 0x3f67ecd19a18a314a1a0a66cd7e9d2ff1fe7b885264a1bfd8e4349fb44808cd8eb1dbe9b1173fe367b868b05be8f11d869a20ad66adc7fc6d1626c4750ab9042c36369116e8db35ee3344d8215224b4eac17f9fb430ff26e3a414ff48c6d8e20248c24204c7434d148c74278be8e95a31cd126b0d48b35bebf08b8896e048afd33112dd8e2fce917e74ab421642e510a5f845b15d31d8dbbc5f8ff3bd2ed7)
(br 57
(br 107
(k 6 8 0x1433f4888a0c15fb2713e678cd3a5ff330c52f6a64d445e6b056781173574af4e57f84ca542de87210ed4d57254d435eba5df1b)
(k 7 10 0x335ff111eee91414cdfefd2dc4adbe5656f52d8e0b784b1d2746ea649c63add1b3bc7c345be9b9113f4ff1d2f710d7b9a263b7e5612a4ada22d4b94fb7c42484bf490b7d2a66b1e869b12142490b9686109a9a9711072bfd2a1a31d16ee590a1343638c1182e90d1a18bd315d31d1fe8494390b9636ef))
(br 153
(k 7 10 0x7f9ac5c9ff4324e1ec8b6688f37d720f72b18f437fafc2a474af52e4ad16d719e5c8fd6684b916e97f83a5fe8b1fef70b98b9ff434785488f42ae44c8a79d51622d5a4fb343fd161a2ff47911494dfa78ffa1a457e2227e9d2970479297faf5d266874a4abd26a92a234f5fa2dae53)
(k 7 10 0x486128b86bc845bc25de2129b0875aa12ef9fa5c4da12395fe3fd094388726e424244a8969d5324252242bfd7e2229f0995fbfd9ac703f66a915f8b9424928b93fe5a8ea7c2fd0521e13174786922476a1448a046893e639d440a027fa0a769b4908a917e819f93e2148163c7536df))))))
(br 81
(br 107
(k 6 9 0x1052869f93517f417eaa4849324fccf262a0a22bf7e9fee51da5fc348890d768a49d45263f438499eef)
(br 119
(k 7 12 0x286ff1417ea227c88cbb5fe506126893544484a4ef9282ff5fa4424f41445298491f50d497fab4215151cc98c4439ca6122d494c25fee52862e4bf868bd2fca1a6e73044abc509ce6f1508d204852457f2784874d253d18e5fd0dff1d)
(br 95
(k 7 12 0x153050e654be44c843502f968c9c22b053e48ad15274888b264d18eabc17b05928890ba92a45a2b918e8689993247d8e8688d1c5a2912420e7376889986c760a264d17cb342248d6898e869f256893c14308e693be52222a911cdcb09040b343d8d691638aac7c8b9a8f71cc266ab1f7c9caff)
(k 7 11 0x22c4461a72bf430a122bd1668c140e2af245a22d438b459af91095e9ca424ed869f223a9399b053e5a21cafd3e43455f05a9d0c669722958e1273fd1268b1d222f4d114a6684699dfec7568b93b4b519b0d3e42329121c717696abd20a5287166858d27408e3053e522d147831d4a43572669d4849fa294cd7c8cd524f97fab4ef1f))))
(br 73
(br 119
(k 6 9 0xfd3e472922282e57e9f33109b4297e2fc5cba61b1d1d24454110f295684d90e50ce7297285096a42c84e910abf8ec245b8a0b958a588266929ea635750d7e2143ab149cb1dd2ff)
(br 149
(br 127
(k 6 11 0x18aa718e398b954845ab59a1f2cd5387333466d1d7f330c5334ee22d7e33466a8466952e90993986766b147ba9cbfb18c12fc6297e992d53b4120a3345b9cd4e304b71c57ed11821dd8eed)
(k 7 10 0x3f45490a5fa7f051fa2fe0a7cabc949f2828f94159e20a7c9cd7e579050993aabc505fa2b5f22149982afec6cd1354449fd05fa0becd33c2647166afdf3310cd5f857b34314cd4c95abf7c8c5214b7304cf1828a90a66afc4c899688c1286995fabe0b1d))
(br 95
(k 7 11 0xa1c14ff14382874c158e084b7e8705689114161a494711633fe86997ca448482447198b35f2ad0f998911414f984842b1c8b7fb944f486cfc92d6c5b92162cdc5062f4382838a444d94348a6466ab5f231dff1d)
(k 7 12 0x8f33c689caff37c7e89182891578fd3e448c144d5177e88f8290d315f363668fd18a2b59a44536f99889b0c74da447cab612434d13e482c5c468f94156e62a9c0ee63b35f27b862cfc6fb1e0a9b8ecdc3fda272905869f221cafa990923b050d13e63a56b362e3fc868cd7cb7d4e19b0919e1a3054255e19b053e5be7f98c3e64a68a1219a3363af923b056fcfc668cd7e8df84837e6ae97fb1d3743))))
(br 57
(br 107
(k 7 10 0xb974cd44d5d3530bd5799e504505d22de7b5314e3a57a5bd0ddf0902f5da4cd8c2157a5fd4e3e45d531ca8bd0d9f050e51de8194840c5ce58282559a54afc525438ba6653ae66a14e952648b94eb923e86a2ecd88bf41d335505de16a76c7e564ac53bbe860edbbcae66ff)
(br 149
(k 7 11 0x1518e8df9abdc37ca52dd7a3bcaf629115f8df222bf13588c7d9af90a56297249d7e2bc2448d0e2959aa22bf66bf41da6894eb914ecd8f9173445b846adc816695f4547468c9d7f0523e29c538eecd22222a82bfaf874bbc2dda26f8d13fa6c47d5f68afc82962335bea7a183fba45aa822f4cd316667718a66a86a71165391f68afec6ff)
(br 119
(k 7 9 0x3fd213a42230914eff608c17493544453bfc22ee99a9f3635fa4414eb718a859087fa1446923435f85e97f093fc6297a2457f4374c743f94e3050e4a91d1fb415f89293d8bbf509a9909484950b7848a77fafe86e5)
(k 7 11 0x22c5145c7c9a28ba448b99ee5122728ee9b122728cf318e524267c5d4f432a64cc86a63734590d1f33150e2e143468e94c53350d23172e68b8e8c54348b8fda9cc45560a7c931425fb3722f4372afc7f87f99a777c95518c3454e5fd4d231f))))
(br 153
(br 107
(k 5 7 0xbd4849592b45bfc7292a3a4bf5495e1355495b8bb341765288afd16fd)
(br 149
(k 6 10 0x19f058ea9419e5fa14a9829fab90ee19e77b18f917efd2fb34af0cd2a4669528b5f84299a8b1f2df5388d3f4c5172853343398ceeff)
(k 7 10 0x22ecd3dcdf262ff15e1cb317fafc6f97e37c4897245cf966a3c963e46686b8ec14be0fd8b9f28f57cdc225fe538cd4248499a57c14ff1056f95f1747d0c344c719af97f863c242159af917a3dccd7c98eff568bf3345ebdca994c688829fe8f5e98c1c4bf7fb1d231f)))
(br 161
(br 49
(k 7 12 0x1daaf06bc851d4f622122579366bba46bc85db0912a31d294d5d22bc57b04b9588639750d66bf4588df4d86fa6ca71356fa3d9af905c9fcaf688af37d7a345ca16ac515e6faf52a1aea90feef0febd0ed37d36c774868a3d9aff0729a2b91becd17a0ba7f688cd304bd6fa445e8a3c35a2af4787fae4cd1be91538488cda38d167abc20486d1d9adf4d8bd17a852bdaf05)
(k 7 15 0x5e99e5f99a1aebd429822fd53053f46788f6697ef93fcef0bd2fc4ad02cd7c8a5334a9a2e36a444dc760a0daa706b53cadfedf17a2561be915e92a6b33e0a2a5fa7f848a1c7b1fa8495c224998e899254ea2f4bf345226b77abc3a47fa55de1fe991fe915f8ef095778ff5fa445f8ff425dead438bf33492bf4408ed51dbf0908537d3974bfd36c7))
(k 6 9 0x39484a3286a629119a4d94549d5f2b0fe3a95a1d4ad668669a23dcdf5ea3ca748c7c182b13a5225c891162751fd5eef1213a4cd849fa828fd414669d47ea12829c55ed7))))))))))
(br 125
(br 81
(br 99
(br 94
(br 77
(k 6 10 0x4b52948c1093fd935f35a8e7bc6c0eb1b48e8e26aa3c4d2380ba4af8e5122c95790b22684d1ddf25)
(k 7 13 0x404b9109649ca8f15277848c4c89c2d1e2a482cd4ef0e592c2d72212c922684b95010415832784a2691a0c72ae4cb6121224619a0c84c7c5c961235063895dbe27c5791f0174d3c4350948848c3509649091ff01748a5a4e54a44e58d88312252d1c938a589a12c93964a7711326296c6df224685cb474cd60212e939bf2d0df488ef50cc3458484248b48b7e2a1c4af2e477a943e4e27794185a464aad))
(br 86
(br 82
(k 6 8 0x282fd0d7112467ba3e2261642d1f2ba1c9a9f228709216fda0837caa7ecd60226afd1397fa6c8fbbe22751f27e81ae8691346133b)
(k 7 10 0x3b485c444949a9d622b9222af11345509445062733526af926b1148884c8c9ac6c4c66b15263111ee41909394a1184af294d889ca5091399a8c128653152671157a34a7a7e848ae273352a63e7b95f216df11b919159cbfd3624b1145492a228ad74f92228acd55e24e4e62a92cec46d27afa767b2128a8ae2a5358fa1c7ea2a282fd454308a3119a9d59ac9))
(br 92
(k 5 8 0x92bb5051da49e0a4d50b889d4549364144dc944dc45393a9253f5114f9393f5caa5)
(br 96
(k 6 9 0x13388a548911a808952353e2349564c2420d010e577c4c454ea809caff4c9f457493a1715649da2362242c8d82a444a84891275648ef4c90544488a251aaf)
(k 7 14 0x29499234438839dd6c23942394a52352a1d448e72326528d123649ca3292a424cd3aa6536571a21ec9089b929fb3b64888bf54a6b24a918c93084869f0510d46c4e72f7046ce51b8a868a366a136ff7688726c8aa4446e2acd64901528cd29438ac2ba9d2551311f53f8aa0a47d4a7488fb35fa6714a2650d3e48fc152226d931b1311fb3b52bdcc21fe66a347c9fa80a9512a9)))))
(br 107
(br 92
(k 7 12 0x11e4948924b073fc0c94921828811d4ad20a41686711438da064951b485239f9fd6252b947694aa924221a75949da4fc758889cc343ac45622be164eb1152bbc58a824366a769250fe93c860a2461f47531cfc90a470313531cce229f)
(br 96
(k 7 10 0x20a7f2c42228d91541e52953fb249f22a7ea228289092182a753e10249c1446c451f031623f6524851b82b941f63646e12131504ea0fb4131c556227aaa8954cc248da721026358c5652137af98d290d64fcfe752aa225020d7374aa6622ef)
(br 100
(k 6 10 0x94a8298c5446e2a88cd43f87f8d9354253b030fe49d1e4253a7fbe413f8dc55529088dc560641d1308f318eb117c8751078aa4e7924e9d46e1ab11374ee1a8d89d4353eaf)
(k 7 11 0x10d4cc442554a2661a21b2f243070ea4cc45f22949977abc9f93f8d9054fc9d11f1b8193f1371b08dcbd369393f0ea9d46e6a772ca9aa36a986831a1a82ce482cbd07087528639ac45f224a21e37151594d64a4d6728dc35deb1))))
(br 111
(br 94
(br 100
(k 5 7 0x7f92249d3557c5498a8a29cf74383bcc5224855f0d0a2d0d1a50e1709)
(k 7 11 0x8f294b921a53cfa21745528715783a9a30d5c88d22b0b2869a9f248e7e717f9273fc7fa944961a84ae68e83084b468a1a30947923246af8690d4252713598c55fe49c3ac343ac85255ca7c28b1f11f2582945496122e27cc8d2728b314d5258689a94d072169ab462a911f214b2d494a2a343465b0b84838ca49aa44af2169abfe2aad))
(k 7 12 0x27c23e85cee02a514726a9f88ae4273118689b7c95e22244536f9589724188ac0c88be4b948868ac48fbe55acd09b909114560641d113fdf24d44d9094ec0c49612f95689493591c344dc849aa4286a7d5ec9))
(br 94
(k 6 11 0x13f11b91c3491c848d87b15e968acd4435099490d4264614f2f3a50790853b24ad8d9358aa341bc573082bc567e9b0832021c4564de91569ae7e172833dc569ad3f27212425d28d84ce27553964aef)
(br 104
(k 6 12 0x27c4d460c152915a8093f119ba5e8da4e7f13e7c89127e0a27ce558932711329b212265298a929266362370944e22ef)
(k 7 11 0x8d10146a542568a415729f22a3fd62456521732182b94888569ca8d949411632927227d5aa7c44ea27c95226e54cbbc4d63644450a232928b1b9084c91a3aa6c9ca2b352724fe2afd86841ca29d13b869fe892b53e48413e73130e61c6970927697a461c6530d125afa6b1572b2426c8f16252a0cad1358d91b9089986b25162c490a2a7c9624cce47cab5decd))))))
(br 77
(br 99
(br 86
(br 137
(k 6 10 0xa3cd437e2a8dcc44c8751e54a5ecb4a3c948a8e94444066a3347588b3e5b4f07f4b687230571ad1a21d0115d4a46c7f9de572b2929fd324b51b67ce44957a9485ec066af7)
(k 7 12 0x19a7ba530b13f53cffa59d224a9966c447499a7bc6c88a2a3fc7fa623fe86e913588892d1d3228f4364b363663067b362237e2a83262669098a8df1fc8499b473de361e4cd3de4b032224459a749ee58d033d90919a74a7e425ee5ba19473dc67b363723))
(br 94
(k 6 8 0x10940d1341472bdc7b94789a068f20a7b8cf3dd3244c48d9f31262ff42c6c4865646d09a39094853e1473de6b1348e02e9)
(br 92
(k 7 10 0x21440ba4b19ecdf092c151140a44829da4e43d9bf2d226214737493566d0e22752427683ac960a21ce93149c8e6485be4247f5bd47819d6229f272429296f9353b5057490b46c3a50729415fa0e66f9d450e6acd10a689356f9a4ed1314e52b3589ab368f0388a344150a23e4a6f923415fa1be398f29f0df90885409d622a5)
(k 7 10 0x7b222444ed74a7c90a261ed9ac904566a64b35fa8891374a347fa226683362292cdc669ef2b3983a91564b3646202336731127294a4a67b2626990c94a61a4150b40e4232433e6b01416262530b27e57c542952a7b83fb259b237e8993b505749472947c913828f93b4a3c1532911213f891b351367b2636a9))))
(br 87
(br 73
(k 7 9 0x4ac569920e7374fb7c4bd9a6f9152a4ad264688cadf2dcfc242d74265e41e7e454ad3a4335a24ac444a90554c1e563fc83a22b94fd2c668cd2b52a3147ca0acd226c95483ace52b19a424cd3aab5a31b)
(br 137
(k 5 7 0xe52c49932456992cf11a3353246d7a2a71b37c5764a2c74932324f657e36ef)
(br 145
(k 6 9 0x2c4c91ac5164284b3ce3070b1668a96489527ca967bf45e8f22f52a7b99aad25e3c88aaf52a2f47ea2acf589ee344f93bc7c9a2779cc545ae64c359a99)
(k 7 11 0x67cfc90a1a4366a435927f8cd346232b1929aa22445fe4952120a67c45729f222455219da36444c90f6a711b9abde561925e9ec4ae2292907446429fa1866a64bd1325eb5ce50993fa7c2f51e6f91546c869e4cd4cb244f9ae4951546d2164b3ea67309f908c929e7e4952133cf79d86695ac91bea720e74a224a535445becf3de5683))))
(br 103
(k 7 12 0x7344c7e8bd7485cc455a45cfc54a4624731589312e47797a26a7ccc5629109aa0b5358b5c35d3158b24e64c498aa46890554ae4918e648c7398939244ad89ac4ff1b1fa8288f3361a46d393a6262a456b4476a0a9f5c8569d2b912f91c244bc4d7af715246df219b1b11b6698c455a24888dbe5924dc90a2b3b4f9cc2b5a313588b14a47e84fa347586cd4419a24fc4572df)
(k 7 11 0x22a7cab440a764ac91669fec5236889318a8ff62818df31b13545903237354ac555ac90e641c8698a5ea5e7e1621627f54b24394a97fb1411e852a5165bca739af636133111253f9321fd5a4951b47ac43bc7f8d9254e9250fead58b24429234951b4cb1419c8f92835c95218389a94b42682ef8daf606d7))))
(br 73
(br 87
(br 141
(k 7 11 0x3e4ef43454a24d11de3e466c4466c54669d5a22a6a918a8b1529ab44ef8986299aa922c7c9da52b468b392527c8d1304cd8284a9d4cd18a66be466c15ff2b07cad5a23458222a84bbcfd4d49abe408f3538c459aad08f2b552505354dd164d5417786295a8b14e184711951e4555aa9a28f92421ce7a66bbe12c9)
(br 153
(k 7 11 0xc50f938c246fa1233c426ab292db0583c842b521549f272905484f9394d1279164e525252e977c4c3bdfa23e6a3f46fa0e7323e0a304df41dfe152c924237d0738b144ab0477b4653150398c57f99b2b4a8ff20a29f059a8839d642b94f8c57c866c1466cd5a311)
(br 165
(k 7 13 0x182d10c168ae44c890c1d82950991a32945ca6ad0958b84068b1768a3c92a0a669111215cc14257056099a9525233475889214ae0ad10c182992e5a184a95acd1ca445a2b99a9c448572444df23cad64895c459a2429f2224ae0a2b652950ff23e0a50e52e560a3422a8f22aad6491535c8aab59a41572a9256243051f24860a718389ca0317415d21cb2922e4ad2a90c4490c15824844160264c35bec5)
(k 7 12 0x28a7fa123fe72254d166cbc889fa92884ab65e444710e2c920ab9264324b988a2ead1a244468c15727fb06865b0ca88a1a0cac583a2c256fd869254be120d19cb3447847d4dfa304cd095609ce87458b8689cb294d51724a74a2e26f7121a19114a4869f32509f326a60cb051ce87219b911192516032112280890aa59268c365e21a4a642a920a9a952d12529ba2e26df))))
(br 103
(k 7 11 0xdf22ef71ee8f087848ef2a626444f922aa966c6c336229d222444478a13453b3922214b356fc046f9ee819113e636ad8987311b7c91b88bbe124d419e366f95af915b1166ad47ea224467e44d1199856ca486bb5057b844e725699aef2227694a44d5ad11fa949137689ca451382aa63611b7ecd492bb42a4d18d9fb050d13392e2b49c90683d0cfe2b66a7e93977c4606b9)
(k 6 10 0x4244358aff19246d1556b3441d721074be0b2160888a0ec51fa88a0eb9242c120e8b9f82658a609295ca5e6615ac914ec50812753e19d1ec111e222b107b88a0f210f7054fae606d7)))
(br 69
(br 99
(br 86
(k 7 10 0x11537cff21288a2a8d2f41d2ff37e4687111424c2236953a62aaf0df1be953de46a522a48dfa7c90b88844616778537ec8d4a22efd2167ea3692c249ac54859233fc4592cd122669be1fcaf37d1a37c749158d9bebd2946fa366a23c47c44df8594f51c4e5325294c8f46ddf13)
(k 6 9 0xdf11e6f98aa51136090944515256cd7e92311262cccf60c98aa72530ea264a164b35138d8bd1faa50fd7b9174cd9a89b251eaf))
(br 87
(br 137
(k 6 8 0xad1253a5ee7b14a888ef6097a266ef2a5928f10d2f5351013261ac52b9094350121ac97bb7c314a99b8f615a64d7ea71b)
(br 145
(k 7 11 0xc14449f99a7bbf4539ee7b19e2359a33552434733358a335fb0712219aa119429ca1a29ff3d1fe89648ef1fb453dc7e8ef2a5923f4ef4cb355b1b05ed1612888a78685393753c7167c5433d9b0d9a83259f0d5491128b0d628cf152cd0c966c35fadf)
(br 65
(k 6 8 0x11f1725286cac3f60e3a48bbf59f3b24294892c1e7619f073dc7b99edf958fd1928f8bd4c7e866ac48aa22c92f51f33)
(k 7 10 0x41c8a9fa54a3ca28c5308ef4d62a1de62d0462d4d35669531b025b263612c879b87b959153f5013947eb26761926bc6c839177eced9e3dc7ba3c27c90b266e29e56df09f35d9f070ea3fc95a7b45649af1ba98e9192fd495110bd3262a88a3c7e88d2958b0714a334ea6b96f0cd959135f64c6e6673))))
(k 7 11 0x1ec3f525446668f10b5e9252672120a9d2070d62c1c3be0617b0317a2f62a88ccd1e2f5030779fac10ef66ab59223cff5e98e3642454bfcc12121931b454a8a6b237faf490b144ae224854a6487315b0358b35bea72165391b6b8df2a54a11f1123683847a7e23093348da0e26b331df0388b5d6a1237e90388b7c9288f46e62e91be47b3562cf)))
(br 87
(br 153
(k 7 14 0x405150ef3da0217b2984d0c8a8c782876a132917a469db05a1b0431d921c57a2f60a1f27122666bbd5a0c984bbd1f2511522b350c75862b2918f0546962212ef2a54a20313287214957ae90cd649ca8aa0afd0c91febd8a89519aa927c929febd3460adf0ea6292a6898e37c588df909d41fec53d9bf054f81d5a3433f59f1120a34622445291be66d451a19282b95fa193154a490af490c155307)
(br 177
(br 103
(k 5 9 0xe31122ee922286a56df25a90a560c23999b21a1c1c2c49586911105456729aac4958b98efd)
(k 7 12 0x17a9dca427cbd8ac9c63c8c83a227e8c13f56274c5c12a8d18283ac6522224b51583ac483c8488a0ecd3a883cac74c9e0a3046491560c1c41582415fa2c4a574c9c2952a3060b458b9fc4567641e7e908ef91860c84b10a2cd958b12b4c13a62e1d3215ea9c959fa6f89acad2912995b7e1a28251652324d19aa3e2ef7))
(br 57
(k 6 9 0x1fa3f5ef170df7bcac48453cadbe4a53b4141834f9ca8b177b8b12f468a94829fc829054fa2ef793d0c27b272cef77e884bdd8219e9f1ef5353dbf23)
(br 45
(k 7 12 0xf74f4ec6f8a712e7e4a51717a528bd344ad438e92b4df4f9ac7f9392b0c94e9729f31d177bd0c3dca64fc4255a609d2f7a187bc5d1e09ac359f2b6fd4c0a964a742f61288ae43de86c7568b91ee4ab1d82192679942a59267a7488962b91ee67b1dfa324cf19268bfc6499e4257a651095e9114fae5bf23)
(br 189
(k 6 9 0x3a48f37c889bf4f2422f4c99493937e262a43de5a9ca3e2f5308d294872f4cf9fa0e4d4f94349c8cf2f68a7bd4c5561286cfdbf23)
(k 7 12 0x9ca5b134ac50d5a60a0e7ec8c444fd3a65a94a4a3f45e99329839254443a65317a187f286cf3043f99efd91cfc9298e14fa1ce62e42492b0484bf64641464c3656f710945513334f70f989ce444d8e5ec955a27cc71626897a711cac9608950c94e9729f19a82b1dfa2f5d327))))))
(br 99
(br 86
(k 7 12 0x13ee911522a9cdec6f8dfa7a87273dd03898ef22291bf44ed41496b3270ae40d27359ef4384a1c76915494a1b95324688ab7d251bf135ea44495da7e8bd8489aba51388ae48987527ea1a1e22454f91fb114c899c4592cd)
(k 7 10 0x8d84b7c44892a2612e91052354212582b0482bf418a7b9087b82c44414fa3a87b14e56e9135908c5133a79d27588b7d3eb9132769215e92b828cd7e866c34264bd3261a80c4c93a260974f8fc15bea9))
(k 7 12 0xfd216c11722e5829720f03182305075c9fc09d81b5d621be735e8f71fc5ea6a88b7d723bce90a585b7c40e269ca2a19a9d23e22749fab11294d5be20a9f2f5d227cd114b35336224347bc5d037eae52ecf2861decf2f66620e4f1fa971cc92a86276a1bbcf64788f314bd13ac19e8c11ed12d7819ee1fa4ae1a88ae45c9825ec242e4c5819f22650532552cd172629155ebfdbea7)))))))
(br 129
(br 77
(br 99
(br 94
(k 7 12 0x1393dc47875475471b0ce7ba82e912b4ed4353cc2a8842d4674bbc51afe364e430c75ef2521a98a3a929151471d0c251c94ce4151d496364344e69f1d1518ec95ee9924a43446e82516a3255c89caa30d7f83a642929335125e7f87d77c6e62ed0bf47447d1c64a02404c9b0cbd463250128698c6d3220298cbc8ed0d5a2829541545748568bf51b264b09)
(br 86
(br 76
(k 6 9 0xa29e48ab3488a2ae922a8eaa691a4a7f08ec94f242446e8276a23314a8186134147498c459b0b1da8e84fbb64af7)
(k 7 12 0x27698bb509097cc5da455254c5be26f234c525849d47ca224bd438e9374ac8ed0c88ba4b7a8731769110f2a2c75a2455190d739226465d33512268c75be8d0d61093b4df98942791ee764244762292a62ed14298a72df06b2d9094b942d13aa949b91d496861e4f7222e976898c74288eacd3a5be9f22264892a9435b24a7cd5be24af9445a221337494a7925a1cc5da87))
(br 92
(br 111
(k 6 10 0x12519a5523a20622c519a4add2446427509cc449593bb7cd489a56a1a771d3588eb344ad439aba68e121a1cd4909213acae168d125475313c9462172544d0ea5)
(k 7 12 0x474a7c1482a948e840c94e9828a513e754141d275aaa4a82916230914a28e3a1ee86c6c428f752c960a2150512baa94f51ccd1e6629c86746c3f9de7b23d267510e828eaa588b443c94343a0a14a82c44a7a3a4e94a36c951e495462871b1df230ea1d62227c9382cac3a93a4fc95d2ed))
(br 84
(k 7 10 0x324f71f264a1c7bc14648f720b1b2368290b9dbf54b4111d4154ad10ff47636435d2ed1d266a0a1023dcec6321d9220b1b0a3c6e732120b1d528cd0fd669d2511354e531a1a26872428ca269bc1526df20a86a3a1fb3141495a7698c54689134adbe51c74ce4351d7b90522a82ce495a62a1c744dced8aa3a127374ae0a9122a86b263699)
(k 6 9 0xae91475010c613a6b9d86fa126b15c63468573ab241f463339ee0eb1d25e928712147598b24ae99)))))
(br 95
(br 76
(br 141
(k 6 11 0x2465191128ceb1d24642d0221715103051d465378919fe88d5485c74ae2c48149a442f481358fe1fb410e31d444ae2233785b5c3c8fe1026b262869bc849255e92a575191543552c9)
(br 134
(k 7 10 0xc94047ea2283a5e28b51425472306154501a2cac84889c465628d116489ba76a36bc9428d927e92b40454b265e6f90b1924fd2c85a2cb79fa77a173f88cc4978df4be62468859bc8595c92a5e4bdbea198d4622c649be85cfca1d46231d)
(k 6 11 0x4041ab2428e4ad706fc754e11715475524248a94584c8c3aa12425926bc9429cf79da4685863a1c75468120221715446622d49d84385b5e4a4be3a8f2464be2a4ae2219c33c463aff)))
(br 94
(br 116
(k 6 9 0x4949aa4a2e6421fe5c99e469f0677f8ed5ccac84c0446e8226b194851b45a129292121b252829ac6d6ad7)
(k 7 10 0x22c73212ff48cc911637a1250438cc56a68885a7c5ab5c97c74206829ab964a8f25e8ea4a0ff253b4e2119a094584c8ced42c1c103090ea4dd03417293110242c2592262851c63a5052148c18d0a38c760e4351515c3887168c74539a22048584c042b840a9c86a635337b265e27698a162ba44409231d0e2489615454140b942a20d6c309408811bd0b2125748b264aa3))
(br 130
(k 6 11 0xd73951d3dd0b1ca8e88342a9cb9021253c6d020eb1b68a148f5ca4c1732b495fa4add29f08599dd222d3b1a31b4bd25479beb1)
(br 157
(k 7 13 0x589cc6b0d758a0e2c64a8f1928523a3b53a475a224a8b01ac26c24290737837a464a8108192c2c18d1a1bc63b084ea064aa764a8c1c5019a842ae63a26a76cad6227458a2c13b1913b2551a044e92a548a340c2c495024652524a9d92df0df469da4546f87f352328aa4a9f1be4951533cac33b5d62e9)
(br 67
(k 6 8 0xfa39662b1092b5d62e924a3b4b5838a92d5d2710b12a4ce8f03aad4b9889da3b59285131808b12429aa6286aa592df)
(br 58
(k 7 9 0x9a9be76a7486a26247417f9ae22c2ba5662c92224463a1a31d479111c48f4fad409daac45a20d188a3a8523d262d53eb92863fe6250525117357485acd46ba632538941445254bc7fa233113144d1735479134c5beb1)
(k 7 11 0xed2ba8c689728d1ae649253a4d725ac4929d288a7c3f9be23b254790a93058c95410ceed8388522c678888b19dd23951d24ac95188eae4932c484b25be1da7128276a14958c92c646fd26a48c33cadda58ba452d370c951d0ede33898c267f112024dd354c592326561728d8eb7ee263)))))))
(br 107
(br 94
(k 7 10 0x22ab12328ed0c425059b845a1cb18695a22c84ab33721c3f96a72ac51f2524a478b14861b0709923e629093123c82cfc1d62aefa09211de98a1d0506f489233fac64a1ff3d2464f6828728295416131b24292845c951e085cd51684c65fe4e445cd423d1684c961a23282d049ec24505de9fc9636e9)
(k 7 10 0x4454115aa724682a6447946af8a39d8aca230d4c91b28c9da3e0b251115288aa4a88a3d622370943486c7492a56a190d46e17114cad43f84a9fc8499aef8d9094751522a88a5418d4e84a8dfe3f51942445c953a11146e2aa32368aab49d89d569472558b247e9324151121488905334793964a1fe369953885898a54cd88a656ac5))
(k 7 10 0x4742627522a8cab562cd23a58ae43fa1646431cc5fe495194e9072773722a92a8492a33430e73158b2452a3a21c8eced7229488ae42e53e488a54d55ab166846e6283a1c92aea83cec4ec494f263a19093fd1d135494f33b358ff10e4c8879d99662ad6482063a4051d4690127d4a2544a9ed933b41486a2a82886b35311931b8884ae02336630d202818ea658aa7))))
(br 81
(br 107
(br 141
(k 7 11 0x8f2642b8b52647d3587d53ac41fe4a0b6871de635389296a7f52ae4828b51f4319dea7588fd3fc8892553bbd32c108153892a12ad3f853c65fec91494687f1ad32bf04e992814248ea22995f83987d35a9c91a0a2b4a79ac956221a8acd49094a4cc74a3aae55539a1c456acf)
(br 157
(k 7 11 0x27e4fc949aa7eb509d232ff5688cbfd4ec909ac653a1ac4851935a753e1d48d2c48a87d8ca3a814783f6631503ed062a82a6b197fb04494fd4087d5489fc94e55886b4fae42b8814d47d26ab524ac921a9911d9991d4ca34d6bf0fd92a3223325358b12d48b4792548458c653a26ab532483ac61acf)
(br 69
(k 6 10 0x4353564c6464a1b1d19226ab5869054ec9460c4c1fe77b04bf3a8c12fd3267ccc4c99e1ff154744ec959247521193250fda0a3a4966a7523a9923acf5f94126e9088789cd505475834b)
(k 7 11 0x67ad4b91fe5cd0c5a98227d732724a919214749aba4fd494ea1fab93060a3f525678b51fec10751fe3a82ae4f6264a0a0a9ac544e66a77c844367283c74304bf4ca6a3a5df2320a4c87f2fd0533e6a265057e8993044c99eb177c94d74b))))
(br 95
(br 102
(br 100
(k 7 11 0x2750913a849fe6b10da79fe436268b13109941c369e0d6999b892a66870b0ea4259e0de951c46b4cc6c1bd4e10989a4b554c5431530d6788350e162644666edf23284d0c8cc1c4f93242c7140c94d73b)
(k 7 9 0x13120b192163a4fd35c8d210ff359370ee33d3e171108b9a89333df2ad21246e2a3f4ea2366a22d3b44d210eb1b7c91324b3b0812664b0b1134991a1ad331b82d5433c449226b24a1d6870b4f90d2261d6874b20b0b2261c6871b4988b42d1b4686b216c73fc9d9164454385c344490b3b88d42cd650d3138c6d331d))
(br 92
(k 7 10 0x1258ec6c6324a42e3a72c142430b46d13aa9ca46d0b3b485ad63a750d623a6b3a9251432d4b6758583e96b1d1253ec16769f072ced0a435210cf2524a37ca742c7429e4ae540890d543ddbf1d232e53a90b07d21691929ad3ebd)
(br 72
(br 133
(k 6 9 0x1371118aa462f64b4f17a46d2564cec50d2524b0da7c74748757ea221d5052f4276aa99358e944505222749d4888812f64a83a7c9c649414451d116c93a97a4351d11d434eb5521a41c5532ff)
(br 69
(k 6 9 0x1254cd3748d1b24a48e1a8dc748da2a2f48d20a8113ac98c92541d1b24b0d8ecec1fb23132ef1fa88cdcd6ff2369292713)
(br 141
(k 6 9 0x3445e90213a81849a2cf24c2ab1340943648cf474a195d7a44d261531350d325b1a23e6121a28d2aa8eaf48ea664e192752f4a1a62997f85e993191925e93271137286aaa62c984a36766b)
(k 7 11 0x4951d1271322a91a4a2363a4551d48dfe6b2268ea4a32492d159e4642064a8323254c4c539ef432d8bd192475255e89d4c9c44153e4085056172c948eb7d7a31c8164c649a90d93a2a37d054d4c98c94331d0d8ea34d73b))))
(br 62
(k 7 11 0xbd92cec4c9ff0b2e245a764ed114961650531445fe9f19e7c9198291a24a815e898cec8cc1492be46793349c46264c5053e48dd0423663117fb940818dd0d0b4990b4f8cf54923297590e292a0498bfd7a2167511644cea9da35820d73b1fe9d8ea50cb71b1437fc2d331d)
(k 6 11 0x1cb1548ca1c753b46c46992678e94957a24c8d2f44697ae508d6788d5eb263616a4ea7c24a814e8a74ab244291940af420ac12f440519408c2608e2c935a367709)))))
(br 99
(br 119
(k 6 8 0x7720c2f64e6b1136786097b3935d2c5e8d14e468c7526123394748e9a28494376ab59f1b12256899d5d4750e3b0b)
(k 7 12 0x1ae4a1be6b33e3a2f481296333b06b67a4e43c6c9d90e2aeb3cee3b0b08c86fcd4a5569ae7620b093463610593ccc52b448897a82c26173701f59f1d478df2628ea6aff33cd60dead29e37d5a55d4f8cccc8c88c9f4b633dbf1d08c9f51a4394f379fe232bd67a0c6492515adf9a8893448aa3a84ab51a234424a8b7d223eaf456a72a51bec98c9ae760ee4cbfc8f15a47b3e3713))
(br 103
(br 137
(k 7 9 0x2741f57b0d1ca3593a37d2523a3eaf48ead51f4b0d124a815890d5e88d4650d358a913954ac4549513dce2545098caf51f3b1da3b47295ab59aa228e868ac415d223eaf4668fab5358e5276464fa8489176af4839118ead51f1b)
(k 7 12 0x13b8c9f4df222d122266a3ab523610b68c654a236a58eaf413b5ec66120f6a922c3d8c98dd0d9aa7115445090e71da58a18d139c76362f45ec648da4a1ac8f234bd32632a510d465624950d64b345e85ea34a98d8bd3261b1d9dc1c46e226688dc44e55283e99a23d4b1b8e8a515aa3b356249d1d06b9791d8d898a8b2585c257aef))
(k 7 12 0x11d2944644651f4722a11f358cab562cd2968588ca3a8f29e76b920e116cd5389db344659a9d226ff56b244243fcf742617192123fcf31d22a17284cee33374788c93ba1c248ea32ff23a3da76b95388ca3a538d73b83823a4651da8ccc8ebde7645a3c7f9020a8dbe76a1c651e50c8ec64fa12f3b5c9ae26bd)))))
(br 69
(br 95
(br 141
(k 7 13 0x6ba643e88f489314adfeb119a7f88d20a994acff133134887bbfdca21adf264ff1ef13648c92f48d19218b2b4c522998e88b8bd266827f26f0b22e64a3a9ab3daea923a3fc9898287728873a4c148877b0592a71fe23d7a469154c91d45c99499554c4750f9288ea931ee8592699668989d4bd23484a3a889fa595554953785a65ae22a7ca1288d5484ba464a222366ad726e1f3514d50bb989389cc50ead)
(br 127
(k 6 9 0x1154751902f617099189ea8abd11eabcd495c1632e914198a3291858a166795bf49b9314dd1399899aa28599e5711)
(br 107
(k 6 8 0x93152475114cc342664a9d1524953a6724227e4a4ee1a49490a4af94ec1c47474a4b3526e99c453e445321358cba41c53e56c957a8f)
(k 7 11 0xe30713b53b7cad1330d26286858a744c5bea93e8992b4810e558a3c8695a9d48c4c8390b748e9304778bd3bc8d9dc1c46676df53941444e547447c2d6a23447a64bd085c8d254ea1d5b0911e0c583a0462a3d3e20a27e228509d46992df5384cc742e905475324c51943592df11a0ca8d4888f4f88d2665643592fd3a5521fa92a22c91f24d6229d23d5acd))))
(br 103
(k 6 11 0x1194adbea715252c1c47a0e8db5c23d1121208f52cf63a66c6dde1de9ac6c4d50b47a37116b8d719b1d052c84cd8ebbe0eb50a76f84e6333b4788329c4edde83a3d9ab1)
(br 83
(k 7 11 0xff20e8f2449dcac7fab456892a333f48d0e1ff2b4645894a4653143ab676c925641632c111d324a59d89bb351d82b145289dc66122a5192333713586a332b7faf45287b11143c6d92276829ec13d8cc5c206330552a3d8a444810938c8937e88124d8b0523221dfa46ddec96082051f25232c11179a8a53fc810aa46dae32e90ad318fe4dd1e4ad197fc6d7ad7)
(k 5 9 0x2229962ad47f92b74af44eab4182ff959ec6093a2f61b0718a6084666e6b20a74c2d7a8f))))
(br 95
(br 141
(k 7 10 0x4acd11a2e5132b50ff475821cb11286959cb051de62c750a08162a4532a71ca2a2a0c94871cb052662613291395feb123a505354451d5c836cc51d14e3b86da1d8d9a4c4849ac4a8db43439431be849643f91a8f899fead)
(br 133
(k 6 11 0xb113a1fd627116a851254d5054e8754756a58b046b96a991254453a5cab44dc92c5d72439fe1258b9fdae8f19adf)
(br 149
(k 7 11 0x3a4ad07f88b3c4d572335fa74c14629fa991326095a264ad669ae15a90d0456c7457cc63a99f1109f3890a27583055c89d1114291160a0a4c96dff43082ac4e22750a44cff0ee53ae5822e4ff5691333463bfd332f07d899ae24aed505114757307)
(k 7 9 0x11118b25132fd23adf0cd2e5fb2f18a22f353164a2b5bf1324288a3a4846f98256c76e21932515a9ec7532324e542464b34d74762f4324a8889f2b4c966925236127f92f18adf14e4c95a7fd0d078e88f41dae6b))))
(br 99
(k 7 10 0x2864191b778e90ff3351d3b8cd41a66560834ccac479a223a776f8774cc6e26a90878c9a21ae6e23c92a1268c6e261a276c6dde30476a22e90ed748e9106275ded1889d434622cf0fd13a50ba450b04ee19c4f9fe7b41c1656b9)
(br 103
(br 92
(k 7 10 0x12597bb5051073be5e998714849da189d89c441ecad23a8fa187ec95ae2b447c46264443cc760f4b1510d6d18e83b6a31d839190be6b9fc3abbc2b49d7689d689c6232b13544435c75de3bca73b50544441521548a723da31da192523ad123a98bb65641509222b520ad111e4d5252235156bb6271b)
(k 6 10 0x334d727446d1e15a236cd47d0d2b15a334a547c4e6a294a1a56cd11e474f98dc4d5227456a6a42622286738ec6ddeb5))
(k 7 9 0x1fa6290d415211ff1da189bb3486c74ff35d2c18a996691d838c1334848ad669928718a8ea643152305a1c6c2b592628b16081d63a1d62214385c960b0925641ce247892d0d2b3d9f57222e31444b060b4311e6b1ec23aff18b0d4c8c50f6b90c55c9fec182cad4ed7)))))))
(br 81
(br 133
(br 95
(br 102
(k 7 11 0x94c844453e50c8fc458e475293243a54394a643a9322664f1186bfc9489f9a8c909588a661a1d44f9929963bf474a8215574cccb51d3418e88dc759e204ad11a40c765226315495290e9998e99f89b1375b8dc7532ef0b72348fa04995488ea04a8a649186820e7eb911b48a4c8d06740a65a223a8d0fa8fa1a9963899c1cfd0919990993c953f05)
(br 92
(k 7 10 0xee3b58e779d4898ea31cd142c1482877a1454854cfda3058e8ed37c6fa04ef3aadc47496bb474a2276c9cea0c12764b2782a7c4950237c7b4293f49cdf4195a21286a3a8507b9dc1449d0982c952253c74ccd2511d495eedf25a4b64aed3a8912a492c9d3ebd)
(br 77
(k 7 11 0x1926fa54d12a43252a2046f90a8d265a25488546d0721242502e95ecfc4e895275920df86b248aaf4ea1bec91094764a74af5023248517b1521adf4693124a4c63674af4d108e3f8df48cdf0d4ca2c4c97a17b313a8cf264bd4885ea148daa63aef1290ed37e62756491d4240af47489928ec957a0fa4c4f6670c9a18ce3a95d32c7)
(br 72
(k 7 13 0x18e869a222a8da66e937e6a8d15237d254258e86b248892705345bfc80b1c88bbd8224a6fc359275152475de68b3c445fe37e0245525778514cb0147474c555268893c44328ea4c429d450aa2c761a991a22348134492b1c54c363a18f33898a924ad11be92b1c515254cc364f0510920a84c9e360eb4144e0e4650d0ee3591e44d8f056f886d1d1d21a89a4e576130521263bbe4a2131b41dfebd)
(k 7 11 0x13aed41499102bd2225ebfc4945eb7cf7a9886a34bd458a3a049d778ef1be9291ebd84893af5fe8311e3b5054e98e132ed262bd133117fa7c779824c8d11be815e899bbe26434c1264a91d23a51b98af5ff1d)))))
(br 99
(br 119
(k 7 11 0x3b4a5334b92f45ea229b2328aa12669156088c93142536bd92a229117a2268d2f62a76a221114a51a5ec54cd84ab425a9925333899414a5117f85697b1525ca19ce12e510a9291a136a1222b93a99e344142675ba6d322644dc957a2221eda2cf075a0af55b1d)
(br 77
(k 6 9 0x11b3f45ec941d5055291a425255ec74808f7929a250e2642492c747290980a1e6ecf06125e124651d76833adca94c89989bfc3a90e4c856a3481264479d63a4044ca1a8abfe26df)
(br 71
(k 7 10 0x34509304a0a12fd11139888c064f331ee3060b1d076c9484bf69221325212df8ec7c488bd5c94a14a5e8eab91a276c74948c13a9195ec24e61dab923e47e930943d0c928304ad3acb602495ee24b059993337d053de3b13)
(k 7 10 0x4253273252828df4957a0a6a5334914cc9c72a0256a1c2b4a6ff1fa50e1213ed11921bf0956bb42955afd9d868c7468c048095976ab64e0c9444bda9a87093b5fe6b1a224aad679be22b414cc5c95a2b57adf7f8ff2965c6668290528a9980b7cef13))))
(br 103
(k 7 14 0x9f04653e415a272a3c729a2835288321b0766a26394a915a72b441d27e9be9e83a2d363a51126c396671321a46e2acd77ac48991d2230147a0e2950913784c44334ea4c88923d4b1d77ad46895a89913418405254654a1be913463a84a7c4894a8b47880a42a58391912972c4c52c744754a39503097788d90974cfc23af792875405d283a2c4c9a23964a4748184bbd36bd)
(br 111
(k 7 10 0x3f50511f7ea0a4fcd52113e5c88eca4991063ba43055bc348e89b4d55226d29908cd27e4593f3ba6e1ac92322e61a898a513b52ad60223a3361ab782b443dd0992a3a1fe84a3a9f8c91d10623d23091722e456d1612ed8f88323c23d93531062949147a2c458b996890d3e3a6489125aa525a87569de264a5191414887fca4fb150ff9f92986cb44754a5cc860ebd)
(br 119
(k 7 10 0xa0b943fcfa4d9737147414384ae63acd19a0eab911ad18e868ae5cb29094a371d6890913e4a54141c5486941448814353668c759a9903a666346870941840a0d4a465072626522684a0446e3ad13e88e9ca971098e9ca855c92d4c49fa0c3a67e8dc742132540b9536bd)
(br 77
(k 6 10 0x324099458c947502cd9fc34e53444589922dca2921c48aa04989867f1d1094c50a45532c920ee54057aff)
(k 7 10 0x27e44a944164227da2cd11d9f93f7289fa5a729f4754fae45e9a23443351249da29f8f8728faff11b68a949093e68b360e6b0e62f5fe434bd202d193827da2cd21a7297aff8391d325331922960327899dc44cfa52894c1c41e0b213449fc359a47c849da1be0f3f1da4164e15266cfe0e9f5c8991167689fb35330d3949f9d222b3383af5fe83)))))))
(br 141
(br 107
(br 119
(k 7 11 0x16a76a1a849d43b444c24ea94adc206521fb292530946843c55622d5292ca11265a0bf4aaa7b114cb043a91a282fd528874649ac35622c5333f45bc26521415b86319c6b4756b0906b5ba52fd43532cd1113a9024c91d27b118489919aa71f562cf)
(k 7 12 0x52c1c6097e4ac14325da4651d193151624594e5a9db357f92917e64d0464cd5faa906692288a12c97e854b242548b2a56acf7682056227e812c4a70ee995bb345bae4172b7408cd4cafe0b0d17250d824a498c7498c456e1414c888a64e6c110946afdfa2fcb716ea716f092660ae5))
(br 95
(br 100
(k 7 10 0x1168ea450d18e938a0aa4a0932c766bf4988398de956692d1bcbd22698a4e3f59a75a084c69693a464af906f0998fd258e475310de3ad05f2262a722dcaff2428689fa14911cdca08d4893c92c9c73335f309)
(br 114
(k 7 12 0x5ea1515111779053e52646877c54855e8bd204f954c4c5049e428b72f62a4c4a0a0552ff27617b097f892a12bd429133fc3a99e3fd7aef8a82273745a347fa82bd54a443a91d13b42c156e2a420a6b9d86f1ee264c5fe855eae4928ea5e875234829fe84af50a109408e2bd8a85a881a0af5529b0b920e98bfea62dc933b8849ff2923acf1412d5fe752be7faf5de73)
(br 142
(br 119
(k 7 9 0x68b3466a4c549263451b29282505725682062a66add6a7515a5a95268b3c1d5023451a1ff315050a504f910a39c9522bd22a3a8d1578a94d8b5282989d59a1fe17517151f2869d4358b685246499952299)
(k 7 11 0x10d4145ebfc335265e8910eacd4cbe42044289b4092548af455551938912648d66b449d8961bd36a98283d15e48c9c26536a90815a8811d4714c87168b35f33f0917c9fe3462a21a9b4284ca6c68a344cadd9a09186bdc86a26f910d669364dd230529298bfd528b07fa1433a65361363ea65524dd3120b3319b090cd82b451ac7))
(br 86
(k 5 7 0x445de7522222d114892984a34212cf488750eacf66be45060e7c88b7f8779848aa4612bd)
(br 72
(k 7 10 0xef444888cd7c9d48aa1a7c871688fd1c59b0520a49449cbad17cb3c869fa31c9aa1a8b8893527667d15f22a4c72664266e8b039cd59ad182a34849fa43622282a9065a0a92d124e525530d829272a486a62aa9d52519a549455064f057ca644ec7cc4d099b9053e4e210a4ca4a38c1498a267fbe6aa1ff151a30d127a8a7645c14a0be49390a8ac26c6bd)
(k 6 8 0x21a8b11a4cb1cbd0f9436262f5fe9b1f23e6262f4f97f8bd3e64e7d0ff5eae4133053f58e4161a25a44e82992d5f2cd))))))
(br 99
(br 119
(k 7 11 0xaaa5f132c6a1a3e99bfc5e8ed8689326533262ed7f9d42f62a8891f465da132ed86888a835522315849274e44daf44daa5f2911414a6121fe84af6662f43da963e1258999af922294c259ead10d98a262b4bd848854e45697b157fb944991399850c3513ad835d0c4cd2484a835b448bd2135b33d364cca52f484b3d5a0a5aac25a31d)
(br 137
(k 7 11 0x19e8fd148c96e29536244a59a8f4868cf8ea144daa49aa1a4d44cc35222640fb4733d36af9c8d18e867c65cb0507d26c4daf49aaaaad09ad8666a9979351a3510a94495b552664cd6e3e1a2913349b136bd09199aa59e2dd2708d4486356a3c3a87566a6d5ef91557c9779a864c647cade822727ba653616ef954c5b952994cceeff)
(br 143
(k 6 9 0xb92949899a84a1c9caaa4895b27075394761f5093b4993dbfc21aed5c9053e59a3f54a336128f064c6522464b75c8fd528c92b59a2447e9f2ad939550ba555130908d4d4f948bb49c8b7729f5fe6b)
(k 7 10 0x3347c9facf132849353e5daff064c95097e8afa6c8749ccd7c9ee8f1354242969257d05fa29509112569a2af0ea4250e67b35f2182549947712542533489cb193460a3f4a08cd7c89cd249cc760a7ba3c21275359eeaf0fd3e505929a215acd84b3d3737))))
(br 103
(br 119
(k 6 8 0x1110fa5399a56be4688d11d4fa1d49966844b454b1d072c35369384dc343e95a49522f98990d3e47ca447e9f2ad66ac48e89b4761a39472ca51d8496b08f48bb5f2bd)
(br 131
(k 7 12 0x651fa549bc8e8a9649cc5e9a26b1255e9f2898bd8484cd09a3be59a1397cb24929a2bd8e98c0e58c9faa59d8872945e9ca7d898ad11ec9848ad1097cb259a0c99dc243e923131f2cd0bd3e55a48992af35837be43964ab11da84b2492a12bd4dd4c244a59d872af6124345abe59a1a2bd2d63a8b)
(br 83
(k 6 8 0x17b1d28a32662234a926e3a4d5054359af915e2b454b259afd0f9395925a839c644090a9b1f57b09)
(k 7 13 0x2d4bda9bdc3457b0517a212769a2ad48868cd527578ad66be46896a09168be5095e8689da66be55b1f1f268a3a2f4928bd76a44e516a474fb0d0faf989840922bd8490d226f96685ea44c92b45299b430f958848bb57a5ac4ea624454a945a952cd45a3c425f23348b254d1578869ca1cdf3253456244c8e931648d110a4a52154bb626f90d18ec142468e20a7d9bc257a9b))))
(br 91
(br 119
(k 7 9 0x11307d5ebfc66a1a455113b4bd7f9d440a5226c4356a893a9414c5322d45ad7c5090246ca49968898a9c4268256e629b2128ab457b1d0bd4d8fd5c90d8e9114a42c6a7399314daf6121c53107741cfa5cb05fee5)
(k 7 11 0x64c34bd0c944be48eb4434442ae5cb1f21a5e90d3e4bd27e5555b57b463a3e4bd648ff72c1c3a8ff72857cfee51caff8390d1ff391f23e65e7fc76267717a4bce6344bd20b3f5c8f9669fe1f2ff1f2cd6488f9cc3260ea19073ebfc276858290941cff5eae5caa71053fd7a689137c90d20e7b9febd3a8f925e1c55e7faf42bdf22bd2f4fe0ad18e8849170d08531be450d317faf5923fdca9b))
(br 119
(k 6 9 0xfab1294991324255a5548f1aceac10b1465fe868a09d5f22955a1d43aa948d14268a663acd1fe4255a488912b448c764a1daff435093a88ea3ca5a3a4e5fe4e62755435f2bd)
(br 104
(k 6 10 0x1050a52f5f282cdc20b554347d213435ea6c8685e99af94166e41686a70bd48a3a56848af4994dc4c14a4992305a1a3307)
(k 7 11 0x334c909b1fa9ba9d1364c3466a5422c31a9c31a6e6e1365698e263f5258380ea64a6d173719222d12569411ed371311e192a74d9fb0766be47ca124250d20a325da84d4e86123054243b60a7fa13434d864c2482a13370ff425923fe7f43539532547cab422c3a8fa631ecc28aa6c1da64c34f9318f9a9a3e264e44ec75309534cca9a7eed9cd0c82a4aa28a9a3d0d8ac660ebd))))))))
(br 77
(br 123
(k 7 10 0xbf1527487fa1b3b2de72bd282949dc2151d3964a202bd7491d6f8adaf672631095693228aaed1d1d17a05772af57e2f59e85929452035d1014757a852a5d20918eaf4a507d4687d5e87d4c9350fa50c8cb73aabc3e676ff11a3a932528992027d5eb3e72c7)
(br 111
(k 6 9 0x10540433e032d0b98381ad02c980c846783a9154c99f013fd930d09d11a4cc3602d109a9d4992029cc16b62dcd623a12d3acd51d56c059ec7)
(br 99
(k 7 11 0xbd11a195325eabc415015eb3cef0fa23b4715d32ff1255e9234c89c952997f8bd22cd10bd9c9529980cb49491a2bcef33df233e03211255e9474c8a08bd39533397f8c92a61d47d9caf45e9d297a66025ecaf2529aba472ce60b150bf17aefa3a760d6bd4a45fc14efad9255052f11597b3ef709)
(br 165
(k 7 13 0x3bc445397c9397795a265a2139494c6f9116e56487b10d23ce223cea272753ed1c38892a128f434ea570ea3e939779ac54cef3a9fd7aaf13223cea2d8f65bc1f50d4262242477c564b47318435da3b5093e492c3592809257298cae404753fafc84909395397c87cc94e924b07a99053e42b5f241ce95ec243950140b44485f23e60eed31896c1c5ec25decf)
(k 6 11 0x394d10bf4a9524b5095e905405a20ea37afdcb5319a21a6f15c610718cc557a3950d6484061aaf3fd6e2428a9d44c9fd7e8b0d15b87515240ca49911a4ccc50d5f8e52b72d061a3c257aef)))))
(br 69
(br 111
(k 7 10 0x324bd0a94657b0705b952c98698e324ad233150ee4188ca44d63fce57aff05bc34c72f6730514a5f89dc8592464b763c0421a915f92d4e452c84a29399ac359224474ab4233354793586b2486c757af7)
(br 99
(k 7 12 0x2bc41bfcbf11e29e71578717f84894a7fccc294bd9c8bd74bdcc22f474c14ff8a899a73051d2ff66cd49c838923395e829672bd80852a3c9dabc49afe0a4e49ccedff1909da2483578837fadc5b94a2bcb79490e4c91d4e53351d26ef)
(br 123
(k 4 6 0x15a4791964ce434506b710abf)
(br 153
(k 6 8 0x4e89d336527fbbc648f911ae57f87fadcc177b5c80a0a1ae659485e98d1e4d460bbdfeaf26e4e91e395fe1caff3d877a447d0ff72b5d26bf)
(br 165
(k 7 12 0xff3bc779d4c9056ca5de26a38af4c947abc6491a5e93222a75125648ea4cb3491088cc529469f68e335151f31d2b5013f8f93fd311f2729f50d49afcaf982479351f2cd21ac92dd5e2dcc17f89490d3aadc990f95b9327f20e92a4d7e4a47fb05ded7)
(k 7 12 0xad9ca2abd324909f2cd23464905325ca6887f91f3911f155ec6433526ef10d4999220a7fb94ef60b5c1630d579de7f8d71154e4cd86abc86bbc96bfd1207535c34869a27f0fe49bfca3bbcfab70a9b583eca6b60f64856ed70f94156e7d1217ca0acd3f9251333119b294b42750d3aa5321094a0a7d409fe86c5526bf))))))
(br 61
(br 119
(k 7 11 0x2f49d2225057ab913af927217f1d3e666ff17a4857e2f64f0d25a8e932212b925a9ca3b0d5e8c121b2d3946bc24688bf849c4214cd84a7652424849da5eabc3053a86a664e2732915a72c244ebe6675b10d3b8ff2e50d5f8c12e6722e4cf1727f89986afd222f4aaafccf568c12f4948ea5eafc4a4fa5eb3dca2dcc12e5af4b)
(br 59
(k 6 8 0x1f3270c954a4e52c86c9e223dcf94364abf1a2274ff7c81f5f2bf3fe9620b0d13af993adc649292e642152bf10566adcc986901689093dd7adf)
(k 7 10 0x5caf45f91d83c84d10d7449a2276d73257f0d23e4ce0e6b9572532149d7ef909e6897a172bd6f8af678c93e4bd3456e1a22e57aaf15e424f95eb3c4a952689095eb7d0633c4ac345796ef90ff60972e56bd9c488b7668b75c85e992911a299579ae33472a1a4cabc6897ab914b729f57e63)))
(br 157
(br 99
(k 7 12 0x15af71fe0ad748d11f6728d7ba0c7f9ee1bc573dd7a4cafc54a6a4d63206f1ca7d9ca674f47d0647c6fa357e34447ab4bf7c89c9531f33c1866a54a3cbf7b92c6497a3a52520adf3466a1a2c10d17ca12ad468bd272a53fe321a31f05ece4fa6f992ff4156e6b)
(k 7 10 0xdf1af330a97cb3cf716eab8d1212bd6f8bf7bd4c5e99e2f4d18c8bd3051a54856be4679ee832027cb5ece2fccf10540552df17ef7a98f92f43dd7adf35c6f84090ab91f57a4cafcc65b1be1eecf15ebd9a867b44579676faf6322c4c119e37d22bd468648951729123d7aaf0414f748cd57a405a2df319573dc5787d1ee855caf48e8a52bcdf80b456e6b))
(br 165
(br 53
(k 7 11 0x5cc3464be4e521a688b921a82a12915eb7c254bd2b9264d472ac4729a2991cac912a488df47a0ebd31abc578b119ab52bdf22d5ca205a22022b4fea52bc7d5eb3c3fcee5e8c90eed77c929434b968adc6494a6797a17b1f33c5babdf216f1f33caf37c72b460a1395b9f42b66adf7fb1c638f95e99e2647caf44c93a41d8226448af55e759c8b12e44cb04449413a93294adccf6b858ca460a64bd33dcaef)
(k 7 11 0x4150d1013295abd3945e8c62d59ef92027cb1c1d5054a8ad7c87fb04cf7287cb3d52d719e4957a3fcf90ea3e4ff38cd526bf17a37cc62fc82a02df938ff18ee920a4065adf549dc57962438af5e9324446ba229cbe59eef))
(br 99
(k 6 10 0x1920bd4894b399aa3af714a4d59e4cd1d4d49795f415ec0497a4e24e9cb3d5a4a56e4cc3e923395057af90914265e938979bf190b78f9bed1998cf4bc4eb7e7305)
(k 7 10 0x10111ef72024e5ef5320a7b8bd2dc4ca7602d119e16a8f5ea0a7bb940eed70af5b8af5ec064e254bd3445b9ddbe15f357bc34648bd424f7679272669398d5e20466a74809af273dd6ef90bd8ea529789cabc4f532d7939291af0916e5ebe666ef)))))))))
(br 133
(br 77
(br 99
(br 137
(k 6 10 0x7ba12ad042542ad1162b4c9a5addde15a8e9ca8f2fccf7bc9416e8b15ad108f56a6696296b790a131109996a0a3245693301173110ea64c3456c55fedf)
(br 73
(k 6 10 0x98a427b91d66adc76a363b622b91da88a1c10a88b441d5ef255c8cd24aa1bdd6e6fca49b9fa4251d929bf050ff21e728ff95bdd052566f9decd5b8cd37c86c6d5299)
(br 57
(k 6 10 0xf22659ab71312e6971121e2e62219b0f3fdfa3347eae5bf2b16e3350988884ae4b77ecdc5c83b61eb7172df9092a13eb966884af429572fd084a4abd3b53e24aed878ff72addef43)
(br 145
(k 7 12 0x344ed0b7394be9922292bbc5b8ad2dc92bbe966124a689da4c868ae4a6850ef92a22424a97e884a855a870993f55250ca1c2476a124b62222c997ea373156a54769ca1451db3142686ad21e3f51d7fadcc21a24c9db431da5c9435e94d0a010eba9998bf552f7222264b97e84caa636bf19e46a1216f2577886ca5114c498d046494a505314cc944a64a1d4a598c25facd)
(k 6 10 0x24a8713f43e621beed8e8949da4c9e5ff4b1be2f5db211723f53ebf09f4092b4954a26592cd0ad948569cb294c9095e8b917a4cadc92ab5daf7)))))
(br 111
(k 7 11 0x7b99a831ee2e54528af7669cc62906a7929898732e53f21089a2d928e8a2a2d2d0e644cee44d17314c92b4743b916c994890b360b0d12b45562476264860225325435ee287294360ad112b27c34490a7e867320e4adef13588948a98ebdc27e6a4449f86bf572cf13a20d7231437a270d2c5164a84d61a752642661b2b4150168811d98c353283086b26427bc4d52bf)
(br 91
(br 75
(k 6 9 0x3a61e1d4c986a2c959213dcb19d92b50e5282b949d91314174b34eaef1053de8614398c3c5050941cfdd2bd)
(br 123
(k 7 10 0x39482a527fb44bd0495a25e96d0a21ad1668e521e7fb447faf4e72b0b920a8ec359a21a4996c98a4a8690d0a34492af4e521acd1fe9da82a294566cace69f19a4f90d5f9451faff11a668c2bf91a268b)
(k 7 9 0x20b293fc5fa0a8525241ea7151294ad0241e1acd10d77a127e85e985d221afd66c8c9f893778ff3bd162c472962ff1ae908c935d9aef39c6c8891b9da5224a98bbe9611661117151a23b656735881ce532b8283fd164ac94ad4e6bd74882ae4d124a24b2974bbd9b0f)))
(br 95
(k 6 9 0x19cfd0cee941c839094749199e7e4742a5928e99c937784ca451d132c945c6c6897a4589933447a153e8d89f131589314caa5fa2c48b12b47646bd10619e568eaa450e1a235fe478b55ca7dd2f7)
(br 103
(k 7 12 0x12a7f25c3a410664a2e1afd9f839bf61e0ef989a3231ca4c9a2738d8992b43964a98a1afd21a9aba5eeb11ee0ad3092350d0a39bde4a8390924a84a530f2862a2a2cae26f77487f1518ea6268a13231ae779ce36bd21e27c50d0b2b7b84953174af48dbbe120e682c6c56bdda2b9)
(k 6 8 0x242949ff4317a314bd478e52625893574af5fe0e6bd77c6c77888a54b164921404a962877c6c2160a58c947fa529d892c8e6254d2ba1ba57b0f))))))
(br 99
(k 7 10 0x2dd0f132505faff212528f723b050757b90f435ca3c4950111d3964af7478c10b92de67117f88ecccff15252c05bf1322221c993355244ccd19a4ce27290893459a995bbbc4790a1117f9d5053353ebf)
(br 95
(k 7 11 0xb9335dead2266bac45c99ab50992d4b140883c4c8bb5c77b353a2224ca52b722a25b7188a53077f8435facd9f90915acd1deff8da2c6493e22e2c61b258985b96256ca4689294761a997f899414ad488d1129495a25151d4962f4b1a2855c8829fa45dd29f1a25aa6494a6a237318bab59af710d16256c5e26848968c91d6625ac3464a7498ab59adf)
(br 91
(br 130
(k 5 9 0x424256974f952728f768ae413ef71fb3f43e5621adf89b34d7)
(br 76
(k 6 9 0x37cd13bd0911e3958a44444e2b411cb29475a2ff0b13a61ed70771be7ba0cd78688abfda212545ccd0f262a0c6ddecd)
(k 7 11 0x26e899df091ee7488f44ce988896c1d133dce98ebfc908f274a1ed707390a26749eeb923a266ff88a4222cb537e1a475a232456c75decd08b3dcdf8683b906cd116d7548ff35dca1cab115556b34496563fdcaf768868b34589d21632566c3c3e8a12b612970b16898a1d2cd56a2ddf29)))
(k 1 1 0x133)))))
(br 99
(br 111
(k 7 11 0x218d6c926486a3a21d4ab908d8c8998aab48aa1a9483aca5113251d35adc2649d9ca3a475529311d5b8a90d6ad64862a1d4a1932f2568aa1296d051d445321d31d074cb5393a94b350a51d2819a9518eaa59f0104ee1e286735d0a1266730d5b93521b1b15127487a6f1b499514c90152ce55305)
(br 76
(br 123
(k 6 8 0x1230b730d050911ba2be494a362156f0d139545418d885514c574c7450c935795a5290f23acd2147c9856f25)
(br 141
(k 6 8 0x1414549da230d147aa863112938e9390a177d062aff072d4cfe498bd2a4e59c849ce487d451186c142090e3945bce4c24290d4e53112256d05521d4ad2459af9)
(k 7 11 0xaf2b44bd9272a224445284172ce474aa5fe07557c44a08c529623391d267aa6032d262969312635d4b4415535197901253057483391657be44bdf30115b5b927059c84bc93a8c164b0f0af3965221c94a625ee832f7f8d15045b96157ba5398282dd165798457b3ce580c54988ef92a8a2b494a62a0bbc9badeba282ef2f677ade2a0eb4743cc92827cab59b09)))
(br 91
(k 7 13 0x1928b17b25126456823a4570ea569926b4583ac751568bfc9ca826883fd1668a14c54965222c49636615ebe41119ca1e8b344ea14f1ae728b5ec04529255e8754b8752959a8ac24868408e2bd284d18a947848e94bd258785793a286367d0c28b9cc1442a728e91d9d8ea13a7511d42d144089d3ac96521b48b214a290f929857af7)
(br 86
(k 6 10 0xe91d474a227c91b3a5ee8d22218672a50d647a3674af446c2849129ce5f3251f23e4ea4749abe47cbdd1a3dc3fd0c6b0757ca854ad122a11e509d2751d2bd11e74b3e9e919ef09)
(k 7 11 0xa53e84991d40a0ab921e77af4a592888a0ab92a4a568c6c528f93e86d12664abc3255e5ec561215f098881d592af1021d48182ae4a50ea648e218d224087ba154abd92a3c4251a19e8141482c2572548f72bc1d50f0c2817b95f2522c3aa1e80c257ae9)))))
(br 87
(br 69
(k 7 11 0xcd1bec503e4ea22a7572a3d7e1d59ab108f222446366fc357e11e7566a643fcd624a911d51e45483b95323fc7fd548f56830ab5d2bd1627b888c3480b143ea1ad10d6185eebd3a8bd3448f3a55ab710d395fe7c877c34f9928e5434949fe2661b4b8889922a9699a7516e7d0bd4850d848bd7f9f26b8d835c35bec9)
(br 119
(k 7 11 0x344c910d96a2a84af46899245509434e95e90c5696e4951e5c88f27292a8652869292f5d30f08f3a5622b4689d56e2230d34494b353241c2461b2515ae95e890c1c84c441327b8691e5ec95934b1a24e50f2449aa829c9d5623b51a434d13353216c689c57a184cd4e50d0c2bd2a5920b5aacf54515255d9b41129264d1a9ce5271b)
(br 49
(br 141
(k 6 10 0xc53344c9922c505325be0fac976aa4389222c4a9a1a918a876992909ec749f4c23b552bd0414eb53a18ff3dd053e83e8ea995083e926752461ad117a6288d648ed548d10ea64d059af9)
(br 165
(k 7 11 0xe517ae90ff689caad1a2728f99c8728c986a664a1925fb96222f5d27b0fa2b44e5fe5c9d5a224a7d7cadc2d67274884b96223e64a8f17a7c9ca17b09496430710144656908cf24c86b25524350521b013fda2df)
(k 7 11 0x4bd39495073a44bd397c97a8f0d14ca0e346723464a74ca42f4d197a7274bfc19a99978999c905928bd1dacf74c3472a1a479254e56e1daa908f80af5d2f709abde564ae1a20282ce480c84406762c49995bdd52132ff15350cea4cc35a2df)))
(br 149
(k 7 11 0x494990629ecb7a592e14149c6d9af90b1748b133dbe222cd4ca54569d22c4c96f866ba4194f70d19a1bd9e649f532a91f2828df7f8b7265421d4cf37c58a0a404933aadc46e0a72915414e5369514e4ea9986b442e4f63fc92c35323fcf75686b3dd6e21a992b4649ee3616a7fc04ad20dd2bd)
(k 7 11 0x20cad325211322b59e64aa44be1ef915a0f74b648ad1ed06bd11e495113d95a162bd32532e52429ca1e282cd8d88f2b499728e937cad21a72a652a1bf053b437cdec911e6f9d2b1091394c986a6552126ad0b94195a3aadc455397fa65a216c729925695c2b9c4649f44c9ca569fc5696e83090c1e1e324ad8d9bd7b53)))))
(br 103
(br 111
(k 5 8 0xa9222548d1829eeb111d43c9aa86a89d5da3dced549a2b9)
(k 7 12 0x56b4573110bd84ba41d275394a95e85ea44849da435a2755c8f9244e5344395f29958834672f956c6c425073a474ca4428a9749431f531256e93fc6d0d5e87f34446df2ad11b7ca656234456bb42f612435dae95cc3c7ca5668a862c4bd17a72a3c4d51e95ab64a1625e8b12f4ee95c949a8ad7cb44214a95ebb6363b4a913586ac4a5935958631db2b4291d4d55226aed4baf5d2f7))
(br 95
(k 7 10 0x344a9145504faef132489ca958b1132a97c84c9f50d779fcab87d23c82c368e2f43a922993fa2c2f5ca23b0d4ad3247442b945e9332b8d88ec952b2368b5bbdc4360a4c49d242c523c18d270d8089088b86c745c98a2af2986cadeedf)
(br 111
(k 6 11 0xf7202828c618c864acd6404cd32526475ee24c4c90c4eb24ee3243fd926b3dd170d22286a3a505294762a2050d8088b59d0d8293b50495ca5eed1)
(br 123
(k 5 8 0x4e52521ecd31be4435292532b87819cc685256977fb4443cff23d0a4852ebd29e0aebd7f91e8b)
(k 7 11 0x3e54f3fc9c95a25a7564bbc829f2979fe2b4abb25de1fed10cd979397fbe44e5a22bef966bbccf1b10a668ae19af92f4d13bc861dcd13be8e1052659af912966bbd260c6f925a84af486b448693994bbd2e46d253a4314e9948f9345fe344b13261b3915c9c93994921272f98d88ac94209633986d1d170f)))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [115] [121] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
