import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2`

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

def rootR112 : Nat := 0x2000000000000000000000000031000000000000000000000000000
def rootB112 : Nat := 0xe020000000000000000000000000

lemma r_bits112 : ∀ x : Fin 218, Bit rootR112 x.val → x.val = 108 ∨ x.val = 112 ∨ x.val = 217 ∨ x.val ∈ ([113] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits112 : ∀ x : Fin 218, Bit rootB112 x.val → (108 < x.val ∧ x.val < 112) ∨ x.val ∈ ([101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed112 : ClosedState 218 (rootR112, rootB112) :=
(br 134
(br 91
(br 86
(k 9 13 0x1fe77bacbb1134e95e242d5132bb9f86a9675584a5c9fa6684820e66c52668db567a3148b8fa57b564ea11de0eb3fc5daa24637cbcb15d83fc9c508d521d22bb558ef3143fe128bb552f2d14393a365d8af46d0324a1fd3253aee5e3e51b263038989706d4192ebb58b9c908914869a9689d4b65e1d67f2bc919289746ceb8b853a1496a2e915e91b09197cb420d5277a64a712f44ea64bd5244d2f77c948989f9be5e1b563175dbc421c538fa4f4e91b2368191b77a74e64ed2121c4ca4a7a92f80c6c97c0cfe09b77a27334b490a273f18b094bb2420cca1c47d6a95b494a7292929ae5e1557f9ea7d13f0924e78c944fa9e4212548af43fcf53e94ea98984b8f13ad0a9f58b4c96a121257ccb65648c495e280a133b1f32b3f89f8ef84ced2e45c3e64f2522f013bc9fa5645c809f3255e95240525599fe363fc49e027a859c5de33b24e7ecac7a91722e8ec95e213f1780c6da6264aaa9c2c2910fe9978c9484bfc84a5a1ec738dbbdd6bf)
(br 98
(k 9 14 0x10524251c274e2518384dcfc399469d4b65ef12265fa0eeb12f78a460a15dcbe5aef0ab48d051464fbc45db9d1239d051463ad5ef1488eb27c9b20a26c75abde2911053c522a337c94919e26382cc9f9dbc5462446b4b8a125d7625dd6256419fc41aec1fde29d18e5da7c43864d7c3be36bf448f117677489313e496c5506a3089359d613e915da5c8a1e2c725c3c676a312f35522414f14b54220b3b4faec285aaeb37c5c176894b9224e91350893cac4ba7c5dbbc95976eb968d72eceb20e32142710914bbbd93090fe49d3f26d2e578f9324bf12b7cb9c4f89f2455e13e9d6484fa75aef18d8428da9b27c1cf1b45d1378a441c65e4be2646d3f82a857641c1c67aa1176f127e83c1424542bf75b0c1fc738d9fe779134be063247746c648f2731569731c7f8abc4d2f7caec3fd023b9deeb91890aec5d8777fc9d1b11b44d2f2e9433cc0dce3ad3346c27ce74fe4218cc727e669708bbe4eb99840bae7e39e36bb13a47d2e39d6675c0e0a99)
(br 106
(k 8 13 0x1a65f92c77a068322697aec25e3225ea7698ef5fa144b8ab91883a5e3ae4ea7698aa9f434e56a72ad7e910e7518795d91b28da62ac9b07d51afe662451511277cb64a1a6bf17ea38b842aac51afc9f976e753af43bd362ecef928759065f9a69f17675a5e2e24696a5cd3176e784834d3e85539030bb9fa37052fc8da0651976e7126488ff0e67fbad3ed33eac48293f29e9fbe5a634e2e4158627ee71d624305959055db4d4ea924e51a3627da634c811223992e51bbc3992e3fda69f25e4048340857cbd3e2449728dde6f998eb49c15685245d64749151cfc838f93ad0193b4d4e4fc1ad2f331019da5727256d31016990151898a7b013fc6c7788f958a4abaa8c14d38e8b112e59c153eeb8b89797f1b1059fa4e97236af20e27f1782bad86a1)
(br 94
(k 8 12 0xa912d7f9debb1ce69a142eca37388da7da7150648ab42a749f4483aa8c890ea912753610a9f28d7e1a63bd7e9f1dea307364a6cfb3304fccda6788a92eceb07548bc44f9bc449462fcf14f9168a34c832fc6497ea31e269877c6d7e9f8ac5c898a32a477a3ebb49e5a28c13697cb576ef64828e769189f28e5efd1ae8989f97946f9405a63ac24485699d69f1d63eaa43ea8d7e2449f18e579769b11b49d074890a166791de7ccb4faa373c945f903739e21925fa246497ea9192a39f85d94677a06c96085d9942ac73938ab39e060e72375877c652339d76893c89383c90f55819d6654e88ebac77a07190fd4064e9f89f4fdd6bf07f9e5761e483a7ea381b9c24e9f9d71d38927156759e43ae3b3f2cbc50aa7)
(k 9 16 0x10523282889a8d7e64cfc5492e2a5461de89a8497b258e11350bf5772d1225f8bb25a5fc4c5dbbd424152f44cb4a7aef64c6c58946244bb4b84fd4693ced1b5f8399772746d0364b041fe97a3aa36083698f135088dd6c97c4d5249d2f53b4c39c4c8d74ac9f61afe362aad35887fb4d232fc69cbc80a1c2c6466991b27d2b4057f4d5088ba4ef1414829e220a91aec89b0d425fcfc519e226517226c350854942c32657f1b113508a953b4c1572746d7e29da617669a06a78cb05ea8504be0693a9c97cccee35d6640d8e3c50349cff1832f44499a4e29d3381b2444dfad7b2899c0c63a6490c463a0e2e70898b94ed30d38090348a843fd033bd12c91f28191b34c698ee4bcb15998f2740d2230ce71118bb4e0246c538a754bfcef40d9265a287712e81b1c9b186698c3739deb323230e5a739a6789c412eef6487f9df2d739a644c6392e81b244858e28e7e44e4e81b9c99b4eaa7d06f778979cec730ce24244065ec37ea84ea1427535c77c644c986e723a6b93ef114225e893787ccbd0135c89c748093e6bcccfa24f0135c9f53b4d0a30c6193e972ac35e36f108ec6eb6476264bd4ed37a9110e32110154c6c4058e4d89f404c94490123e42b4c51936c73eccc4cd1b40d12236b363a644465a25c2769f69a266631c69d24548e7018d91d27dd7172664fe0645d0724281a572f69a9c56d2b9f89731e66758c92845b0c7af9bc95b9c73c44789533d8db0e0a9d)))))
(br 96
(br 95
(br 86
(k 8 13 0x62a34087918df499291e4b5266d12d3264a0f95da1cab037917a2bfe928d328fb628438f637ccd2f0bb2d09721e264cd2f539f5ea21c85a2e91a5e554a7525fe29df6511fe30a350a8b25e84a2e24efd292524ca3ebe43249393bee4ab30733d9164b87b14e8b25d6222691a1ea712251c9d5646c88a1475c9c85a5d0e10e1ed2e8b46bbc46c45c3ceb3288b0e63287349dfeebaa955498ff14eeb2a2fb0e6308eb3ecff32d55621cc424e6fb1bc424fe3fce645cd7379851a43d2723645a1625cf6ef1461ece643d16ff24e46d2739bed9295)
(k 9 14 0x42cffa48a39febb5599463c5451889a4d6255ca32767b12264cbd4e1dcc722c9987787a4eab24621e7b3e8ab21e7baba5ea742bd4558892154e29e3a25caf089215163fcf6a71f67a89977aae1e43c8b8ab87bd4f92662ae1eef41849becff22cef292778ef3fccaaf1121bc933ea8c778ef93aac2147f9df552c828df66f24cfa3ec8b2accaa74891f28f0f4bc53c8c48d562aca72c853967234c91af910f558524ca9929e4624e8da1e998bbd4538a78b956fb1460f68b065b4865aaa328153bfd76d507a9f6bb4c89924d220ff3bd22871fe7da4c7f909778ff24df68d57848a4c5d9ae9923546474aed1c1dc8742c3c0968d3b8ff43aec41a3a3bca1a4a7787877a247da34995dc9d56c50b11fe7b15e935392342c4ae463be321de75c8eaab128d0612737a8c7b0733786f0de3dbfeaa2467f9ec97a3646d2f939be32b10ca3acff51e3224eebaaa1d223acff0fb7fa4c4bceb439263ad2f05b4292eff3da9c3d9358b86312e7b9192622c9312e7b7fac61e46c7dc2c7da4c49df2b3126277557f9f6a3123939ea7f87fa5e731ec937dac5ae2168da4eef24efb2760739d9edde12b3992e7b22dfe07f3dc9df6a725e8ba161093d90b4bcdf277d87dccc858f7277fa8d9295))
(br 100
(k 8 13 0x25497946568a30df2f5e897b0d0f45d2aa705ecbd4e518931273d839c9e5ea7126a34ab5c5d956274bd53832a9cad1762ec4bce65d9472753af68a12f44a9e2a12ed31aea309b3ecae40ca322c919ce5e4ed2311190c9c88ccc4ca932f12e4c9f449d0fb392343e5f433da9d2aff1561032ee5e89539131168709b37cbc1f4aa40cca7b12732aad3a21c9390e4baac89a5e49c9aa5f0343a9d5a07d2072f4d91625c4f4afcece64b9f4af92791a1f433da9c49c8da4e21e067d97a1649e2eb34abbc4bdde10e1f70349e632f5392f18645eae45c4592739c665ea725e7f90b8ba8d2a29d2f1de10f97a2dae8b8710f69788bcbce29553d255af5)
(br 125
(k 9 14 0xa316249e5ebb18612aad5984a9bc9351c1c2556228cb34886f234935684aab4bb7f8ff1aa8b9feb12561e971fe9792e09392af43791a49ab4518a3558a349b147f9861cc91b0e862b526959389313b11a5ed54de49a450f145554de12a6f4684aa3526ad83abc619261ccaf24e40e8e9313f49d22c38389515a28d773f24aa1c9e2e09312747429aab10975254761a5452563178783dbad0f49c5d9276aa8c354954886a8974a90b438795ab10958786512b5556977217f893a0612740cde9558927619276aa4415e655eab418c4490a6f5e93349daabb262274486aaa6a543d986851c837af4855d8ff30c5d9bdab0f97a9c7a8af6283dc8d0b30c53bfe421bc46aecaf0429e57aa79787b1174edea62a4d462bc9714f2f0ca26c37a44935ec9424ca75ea142147d3bbd56246d2742c9fbfc2aa6f14657a36928887f8df5590cbc24ec312e7b1a72f539467d097c9d4e51c5c2167e8789fca6062bca393a4d2ad7)
(k 9 16 0x28ebb1f27ac9c56845a1d76ff28e8a9764264eef23e6391342dae8b93b42d17778d71eaad1766b95aa31de55d766bc846b8a9a2d77137fa5c6198e2b4979fed75d83fe929b115355367120c4188b56bbc7584590f433ad5a6ba555e3bc77a9caf0c34d9662866aa555e354aaa5562914743da0e7f858d5dead70ef28695578b3116af438b3116136ef3da9d62ad2861edea7e8b144dfebb4b8af1225d95a53bfc56a4e51c42a4e912b5d6ef55c8c41d4e578254c38fabc48906c718691a162aeb141b5dea14e9110e579564b94ebb1625194ed77f857842ac54f2320629e4eab0b13554e49c479466ac0d574714e51947588b14b91a29d569116245d7abb77c644bc9512f3bc97a26ff4687fa350ebb5688aa2c9b3ac3bd09919867fc84379ea7f9872f5783dc8c7eb0ca3c843d6467f8fd8983db0d2a9725e428ff1ff211535dcbd7a1d6930ffa9a5e7b4a9e54e3ac29cc73da0f2318e5dc5c7e8bb215eac3042b1cbb479364bcbd1d67aa154e791de7f88f31cc3428c331caf4aa344a87b45dde12ac317717099d24f7237a846a6c2348556a2c4d8f6957fa5d623d4fd1fa7ab544d5fa9714938953929294d5aaef0a71dcf621d1aff10353943097a1c8dea2866ac8dde099b5a12770871de128d7fc8424eef0be77a5d5a2f4ad234779fe85478972f4ad0e23fd7a12cee8553ac5570f08592356a5e0e48c41e461768797c3c588876a8950bb43b55f31753841a1efd3d58e2741be5e8590b24b233e92629ca38ba54494538a22ee5a3ea1e5e85bf491845a9e5e49bd5ae40c9513343aac2552e5584aa5d46910874daec155469eb2144c2274945d1a954bab422d2108b46c4c955689b0de4ba55624549551b5dfed3))))
(br 106
(br 95
(br 75
(k 8 13 0xa161c3c095ab8ee66ff09f2d6ad48dfe2b44393f6b8b8752b4499868b9fa779ff6b87a2c4f93f49dde2b49f8b84a93258a0c91a4e8aa13011027787b4aa4496ab496a1269a7dff3b10187a4610ef510f018b898917968a399a77711464cd2743d2da9a7653465febb2665ac5f8b89f30d2925aff06350e6b17878bb0ee40a442ec49a44ee40a9c3a8874888756a5426aadb0c064efb11f45da612a77a44ad4067e07b4895a95222b0c064f0b)
(br 147
(k 8 13 0x7da4c7f9ec4d6a6a3aac509514254e0f64991b43ab47792aa129d22730f20f6fb5388923480a645ea45564ed0b2374f237173ed4248c928638ba133b2a248e7e96c2c8094e4252a25566fb1263bdcf1b569fc1fe93589173ed42568fb53b4c46d2655861c6c61c2cab9188dbbc8da77018a850a45014acad7c89528485a4642dce9959abc42c2abecee2cdce8e8fb12639cf73f1df150ee378524defba3be522254ef0957dbe43dacd5a51c4edce1ecf97dd8c2062e4fd313bc2c42cde2549973ace02a3046aad8a07b2ac6f489b4b35696225e9198c1955e53a044bdf69190173acd32bb)
(k 9 16 0x28c51839c8cf92cd5f5d1232cd5e2cd46cd102598ff4faec5da5e34dfe42cfb2464f8af95a55019f92f48ca18afa6bfe1e21eab1772f15723116ffab87d9570f1862849330cab9f8ab87a2c85a364fe267fa8c85a362ad2b42eba66abc49412e7e62bed3e10ab122556bba39dc98a2a42d5e13f2f698f90997ca264cdf72f26627cb12b49997bfd762cc7ca028b176334bb5984caedf3478d89aa5ebb26a7f9ec2ec5da2e8e3ec4f932bb22e5e22c4f932bb7fcc4203539aa5e22dff1587a1c5d91622c6988745ccdf64fc4595f237782b4f698a468aa2c0f69f20532bb22aaf7f88aa46531128aa4616c8b7fd0c2bce634df627d7654d4d21c44a2a9f45cbc13ebb22ea62ec7322e462ec4c6668b7f9ee1ea70a32847ca7e368784fc6c87a37231167d8a380cfd0a10b13efb45cfc4fd2345ccc5690199a12d31317d92314258cc5170fae90f46c8d9019fa2c4f8fb9fa8c2028b9f8ad284958dacd9a34ca321eef3fc28d7a4c93550c062a27c224914953ec525a488f946ab44fac421df610f1b829514c61e995dc5c9887fcee2a12b45c8c9da5715578fd1632d1094cacc539323f6af2313d4c891c044ed32ffabc55764ac48cf697bec2cc5f498ad2c496096a12b4f70b25685abc276b37d84846fa7932ef40616a304cc8e0212c5f7daee7e524fd14355d3eef11657c8c519494255e485773f45636e7)))
(br 93
(k 9 14 0xd3055d1d2f96a32424618de974be4630c62be60b1f1a68c8cd14666a5f277d837cfe0a1c47ac6451cdf050b314982a26363acb322444a7ec596bec1f32f43a0a58b4d3f1722a919d62634745c96a629786d2666a87314668cd8b94745d2f0f33543a253e1129908382b14b108745ab52e484918f53f68e4065f1326a8b846bf4fb97a1c27e851bd330517acd53c3c8c90f4fdf6256fb9391923282ad66f8b847c9d5e43c4d91efb1120e30f47c5d3e25e968eb99c143d8ad2265e4d53147c3c4d96222552d321e54d4796a669392797bed0e05f1c53ec51f647d2182a6413f8ca3ce2b10da43c87c85234b516ad4b8cd4bc4692f4399b0f146455071910e4cd094fd4666bec4c891d4432c85530553bfc25e8b494fb5e88dcc4489163ecfc3ece323588524833a8ca8b549494853125e1473b4bdff1510157c8d3213ebd14646c7f8ab2fcfe0a991465260a12f96a36fb43aa512264ff3ec8da1e22f2d4b84f9325f2bc9b9fc158a1fd2f0e33f0fb96a12ff10e51a1e45c044047117e7f0356897c54335fb233ec84a2a90905334a34be7eff24250d0e669434fe0b0f5389fc144d86f51912bd11f4bd0ead0a74492f4587d94f2f43aa445849eb72f43837a6c9f3eac447d2313f37cbeaa40cb121cca48c97bed033c90382a6566e7)
(br 97
(k 8 12 0x1f6b324e9f93f4a84aa44835481e9229512aa987a5c8ca0a1431b7d875c148dbee0e33505284759f6bd0711b50e2552eab87a7c25e7e13f41d22fb93882a3c27e6f20d9a4b848cfdf623b3f82c1dd61f675a1c75b349094d48ceb41d2a82d444b8a97a8951194bb35f620a90aa43d8fe37b35d73f19a12eab3eceb4ac261ea71f2758f93ad0e4fd1b3ae8e42ceb4b848c8c48d42f916701938a1122fd1431913375c160e11553cac9390e286954baac83c6c4389741d2a82bae1eaf)
(k 9 14 0xeb15a970ad4bb9c758852a473a8c56a5e7e27e12123779237fccc558ff1c5f62567173cfc8b93f485feeb45a9c4049f5384b9d4ad20a9f8392d13e27e5a46e46a177acc4184ac24a7157298790f8090f48dde20a6d13341c1c20cad27e764b52345a16977f88d95642d1b4ad169526c12a752b533230ef50c54549325092349d0f4a92708b96bfd5a97085a468ba78ad27e9592845cfd3b84c1dceaf13e12b030fa40d5a4aa8dce0eb1fc8b43cd4459d74725aef0a322e4a49df6e75582028751bfc21e6a978877f92d2c69acfd012d6f91d6ff8ba7c3fd3e5187ea1490aa480c542ce6b0345a4a28e2ee76990f22a80846ca60ee724e3e4eb43841c8d0f34e0f330ab404eb8790769859a2aef41dcf25578af2ac578837fc6422c48d16ff9984a96266a2c7fa8e7e1cc56a8e4efb22a48515578ad2429f116af1fea39fb9c1eceb43875a159a4d43d912852a6a219aab06692ae73d8433ad56852a67e2262050e4acd439cab236261950e19494a46ab4aa140e28528a32b1459233fc8aa2ceb57c3d4ebd071414954b83bbad2725c2b64b2d043a2e5248e430f7784c9f67f0f27da5c12f47878772b49f2065f9fa2dce25c4ba7c11756a5e5aef15a27e752b6064849f2b52ee7598e71cf152464850587a5c3bdce28721287054be1f5d0f93ad0e48d0f8389f12aab14748e0e6f4bccc879ce43d0720ee72460b252562ad0743dd62428d21e4d632957fc255ec5))))
(br 86
(br 95
(br 141
(k 8 12 0x39a7c9fa4c1670b48cde3e50942d4749c9c42d6622d23ab825f6b39976b3a3a1c1f72f3d8fd85878acd0e4b4fd3ec39a5e9dbc53ed71e21574fbc64a2ec8580a460be3686d4abd4ba92a2c49f92bc44985f1b48d3793f019f8951224abd4ef08b6695227ce70108ec94954fcde58bc443aed661267f126a32a428f6192bc443aedf31722e848c9928891f6789ed2a77845c96622ec8b918524fe5d94945b147dcd4951465d8a3d256178c95f2e7)
(br 146
(k 9 16 0x10f1d651cfc3edae8b24e3ee2e3edaed3057c9dce1ec7ecc4eb879335643f8e7419563d9165990f579190f39c49ceb9d90fa1d6455e463ae1e4fc5d95f2773d26fa6524e9f85da1e87176e791887a4e919619f9ec4bd4787a4e9f8af39e4689084cfdce93acdf64fc4ee4eb321f237785dc245dcfdf22ac9f21e9f88b5593ea749c878ef43e8e93a1dd75510b8092722e22e8e6d225f61ce448dafb3bd2f45e7e42c93c04ef13f8b94793bed661624cc2eaed0e919184393f47217277585dac4519bc4887344d641cc58aed2748913497ccb4459462cd3f9383d9567f1cc8b878939fc39e7e8b778731fc84a8c87a2df6c903dcbe1e45ce71323793f2f1564f8d354d266d045b265e2ecd39d9ee7e21c7b0d37da7c43d3f8ba2e622771f0b15da4e698bb0de8b9fc5d6611fa4cb489a2e8f83dd86a651df73f06f24d2b3ee8f277c893c442147322ca34fd1dd6f1)
(k 9 14 0x3fc87a4e991ff330f145c5c75a1e23eeb43d0e11622e12ff4b87dd1d3b1f7233fe4e24ea3738a31cc879e28b8ba5449df245de21f48b9cc48e4e7b7d875ccd0f49c4f8c64592b75c25fea71463997675885a4c539ce7b9f93357a5a25296c2c75c8c48e1f174590f1771717621d564ecff3dc9e12ef07fa2c789f691abe423fce7226918bb8bd5e5a45da60ef57a647fa9c3c45dbbe5a69c5e4e45cf13ec2349f6993196bfe662421170196bfc48e4296bbc265e2968a769c9dd7110a39390f10f47d2a89b5c4cc9ea609f22e1f311f64f8a355cfcf9a3880c9d1f739272666988329d1345cc495a4ef97f857a5b2706f93896c0494a55cf3f85845a16404953da5c3995e14519533575d8a9c3d16870fb5791655c9ac0576e71765587aa34874594521f5112f3f22cf6a791bf429c733ee1e27f1742c9fbed46166fb578fb1e3171f64fa9da645ca725af93bc96853d4d175490159a1c23c7b29e7e1b4b357a65760f651cfcaf34d2b0e78093f1ce8b77aee3a06f77aed0f1f67ccb43c52d5da6626a32984574be8d87a2c789ae53b4c1e28b4aa0221e7b538a322dce2545f6bcfed72f)))
(br 100
(k 9 14 0x26681843b9e374925e7108b7dc943c4fe8192e950ea4bce222e4a4fc9d13f3fc1c84a5d2a9b1ae49cfe098c0dfe8735d161ea4ac3c10f433d895abbbc33686ff4baac13f0735c839ae45c8777c6c43c9ce61232ae4e46e2eef24a48dde255f7071ea4ab5cfe21c81b5c97a06e745845e5a84917574bacc4d4f604acfe5e7b8183da54838739ec254f72f2dc0d3a21ecd20f0920e9187b5493e20e692252a9d3984ecc5351354ecbc4ea132713a13a7b9787dcbe0f0325e1549b1df251524dc1d9a12780865175527b4acfcfe3d40e28d4d9560e65927e71246693da552e1cecd44d432467f9ec4f8fb3c4f72f12f8b9170f7237792f7fccc7f9ce0f6e73ee5f030ba26a7b4392f26a979ed2b0f45a9c46dce24ad739c73acc9f29e5e08b92b5c83a5c83a9e42116a725e261e3171f622e9f8d89f97b5c8b9098da4ae7037cbd12a725c0de9b24cfe479174b94f074ab4c4b869a256647a7e3ed4e46d2f095449671712f8da2ef523621e5e4ec9389f9fcbcf6fb6b92746c9724e8d897a2e07310a7818a7236929edf73f081c26863ee5e424f149e4ab37389f252908ab3ee4f4d1a64cd0345cc44b87b538a70a73dbee5f3f7f899a37170e79d936a7237254240fe590de5527e9395c9489da4e9a164711a67a4cd27aa93d2a34d1b4253f92bee0ea3)
(br 93
(k 9 13 0x1e2d71274bd5e538b312d7c9e32f1e27b6bc8c2c4a1d4c29e868da361e55d1b6b853be50143c4b51b22dae22e1ef110f6b95efb97a1c10e8b11321d16a787896c7c43dfa23df6bd21e8b6b95350c90a4af128e4bcb5deab14e4b853cbd1a3bd623e46bac51b21e7d8a778cbcde50d1b4b493a5a8dbeca294592a868da5ef12362c48da1a5f0f43c5c22d1a5586ba2f2d485337d92144da64c4abc8c35e2658b4c519234389758a272d7e822d0e6b94e50c8c07b45a1ca746c3c43a022346f53bec22daed397bfc558974691150d1b4c85785d3f89f9acde9112537a6c3d98a404d68d0fe284651bd161b4468ca37a2cb335a665e2a4ab045e7e26e5b2f4951b37af54624a3692f48d1745a659a1064594628c2fa2e36214b30fa9b22e5e22ca312f45ace4a6f06d22d0a0bf2d3a885a1a5d6254d1f135516af23145ab89993a2e8fc44599233d947251234d61e525258fd0caba3f1b26a22e6213d53087946a68b9186f1952740c809f72d59892cb51b7ccbd0ee7)
(br 98
(k 8 12 0xe266a5c28c9f43896a7d2eff1161fca39392e495272870f43bbc49d037da4a45b9c0de92bc60e1094452f2d0a3928a3236878bbc5de25c97c0dceb310e39cf19288b55897a4292bece7071494d646d0ef14f84fd3e92bec8ba5e3ed1746d3ef151b5c779fe7590b3fd2e25222d4287097424c64588b43a36462352f11675a1ccd8792310e37cbc3e5264fc95e221c831e3257d92f46c4bde32524e8dbedceaf)
(k 9 16 0xff45a9c29d2a22d0eaf0a77591696aac21458a2c3f87b3ad0a25eff45a354e1168941ceb579251fc10f4353a4a851fe438ff21e068b55c3c12b074793e41ceb2423ad0ea907b9fa8c1c51a32a2e485334fdfe1ed074be1e8b5384fc0c96a367310a9a92f9292f538894aa2dae2a47fa5ea7112d70de20d53071257c9594852f449672757bec558a953855966fb29e062aca8a7e41e06a73f859cbc54bf410e3da9cab4292f54c3d1b0a7989298383790f2f59c0d1629f0314f3f24ef941c8186f93acd4646ca90892cdf72757b9c166fb57854cfe2e42cff0de25e6f7dabe0e26a4ed2fac926951334d9562250745bfc4287b92857a25074abedae40d07206fd45c28dfa16297946fd42a4f2573b4c09569c5d3e45dde20e97a2c59c5dce25e91c1c91a0e97b9c9387120c9d9be0efb57838a1c3f95e459941d6872a8b19f83ae8a9fc5c49a470f22291cbd1685037c8cc222f073e52322e91bace29553bc44953e25dfe25dce43ce70f6f110a9f246aa830a15e28b53892bc41c49513f25788877dc1c4392e9188b45c2d8de91c95e2ef598fb1dea13c44d892d4d16e70e7918e7ad92339e361e296a2d258592f3fc9724e73c8c91a5ea99170725eb37da1c87885c9cff7d887c750b78896a6a9fa24a1a5dce930ef0eaff4b89b879257892d4ad1b20f2573a7d5ecd)))))
(br 126
(br 94
(br 125
(k 8 11 0x246858bb97a246694697acc28caf3b90e1473f538a929cb32bc404f659a8e4ebf0c32c66a08b3890aa79785faac4297e43a7c379694c50f2f4488725e152879aafc22e5ea73dc3c4fe5e2369511ebf08b34d3e43cbd1249c87a4f2f4fcf6d70858197646d270bf29d1651cfcf64bd272630346c97a6aaf23657a5ebb44881cfc406065dcbc47a5e2554727598bf29d2746c97aecac95980abe46e72524bd232ccd7459a64a52f252a2a4a7157849a454727d4707)
(k 9 14 0xc718e4bdae48e0ed324663bc4918d77fc3c8da1e4bd23639152a5aebf25a43d0b94880c0e5e2c4cd2fc5fa565620c4d9c45fc0480a5646e71762255634c428e2448d34ac3d3e2030f4b4a35784fb4c4b48589aadae23645a7c22516ab2465495621d3e7b1fea35fccc939ae24697abc9f11548d5e6baae1e41c4bd3e4bd46c725e429134bd0f10b554ab5da621f5309f449f34710f3da572f24ea3c2c11655c3d0e2558f235f88f0e24290f22d1eab0b1388cd448cd2fd0a9f0bb2150e1c56266a6c598cd49d5e2bcd310a8baa887aacaca7cb33ca54a392751e1683a8dcf250bb6b81ed2ac79186ba6c4d6564bd1a55a3c3d8d75591546a561e23d0f10b48d2f57c1c58936c7788b32361c61e2ed6243d2346d9a0be851767197a6c4ae1e1f2b18da3c5991b24e7157a55ce1f249d669109155962549ec5461e9f90f458958da157ec325e49dfe20e834043fd2f46aee46214389e4478e28d162618c3949317f8791168d97898ab32f9197c42917071564f9317fa462347997a24618b12a29f93ac39a8aca6a79978ac959aa9942569aaaa34ac9e45dd46467b8792b4553f41c9788395a5303095c566a2a6520f637d543087b3b994792928d97c3c4055e2147b878af5dc8dce44412b1509d619ce7b87cd426a2c9ee1e40d2b4f88d5dcbc958591c4989ee1e5dc8de2a7))
(br 102
(k 9 13 0x4fd1f2272f3fc63a4e30c999fc2c2ed2e22cff5388095695284285769957883404bb06f49d86a1638ab0ab4a91b54880a1d427b10e25c8b31e165da657f2312f42d124b90b4bd669187729c8db0c871862ce5e4fd478583da5647275f8b32bc57b0e0efb03a90727578c347d1109f98cbc9789593a630b5f94727e4fcec4f9772f13e95a630b0b1959772363857a0c619669115e8d93b92a7e0ef10afaca622fc44a0eafa49319192f7f8ab2c4a914e579569509fa16caa19484dabca71763c55e890e2b12a430d4e16c84a5d561c4793c44491f5527d5e9505d9565727cc32a9432fc55c250a21c932ac9f12ec3097619ed2aa19ac3c50822e7e87c949593e48d3f45a154e08b50ac58e2448b12f2731c509531b2564d83fcfd568dc3d8612b0b153271161223aa2d524fc6c54b1c2173f9389f8da8d7e224789c44ca549d91593a46832468a9132b12555a369585092b35524e211b97d25330f08992a7d5e22cb122a0ea89aa92578a644d6624a62a4d51538a8576e7)
(br 95
(k 9 14 0x31ca914254c4c4c4fb97a46a720253a467c8c71cc3e5ce7faecca46cbb3ed0b40443c4cea7a8378f6a78a9131764598e4bbd56258d0b217011137ca229192708b25cfe175520298a924bd0b2171128b23116ff3d88db9c73c2cff519d48da1629ca6c064621e8b7fc5429e5ea39310a7879ee461f49929c87a2dfef554a345594613e7d1ce4393e1f4653da644fb0e363fc7fccc7fd5c21cc36b9cf1b0c39aa8e1ee5e4c5ff0f186539356b90b73cfc7390f43c8d160832ecee638834590491a627d58893c2c22e8f2f25e4f89761cd484bfc93a5e05d3dcbe1e1ec8b4adfe3ecab2ec8b1ee46a710e49e1654cfb9a88791c044fe92988c321e6b1350a148585198e4b0a331c968d3d897618a3558fb0ea524da3fa655e55c919ff330c36b90b73cfc6191a3dc3d1618e7b11a78a1691a1ce705b4393f4acfe458f642b0e361873548c39cc327e6a27a9ab9e2a2ae466d2124c946f91864fa5c45946b324e739feaa8d31cf1b4f88db9d279589acbd2380821da7290a72589761845d4d0f35879ed424ad0f25625d3e0f64bd452987a8497a16a692e4bd27598852a213469849ee4634df35508da7d0f4bd0b9f8d349d1b7cbc56295)
(k 9 14 0x9f1567d89922dce8515e738af3fce725a45a1dae53a348783790aa797828e132725c51a9dfe02e89e7146cbc97a4e8da8dcea1071918978792721e69a468710a977f8a29c438a15ceb10a7879ae22657a9d1a46c7391b22dae53cbd134282be468d08b838bb7395e2bd4f2f21f13508d739c8d923878a793a1c6b8e759873acd5e39c93bed0f53cbc5382a66b0f6bc4d3a14295a0240532af12e2751b25e0e4d4b325c97a470757bec48caf23e91a5e7e1663f93d4ba7447abe4e24495a8e6baa636e70ca2143dc9c32a5e6a14d4d49aa74f6a722aaf25d424d4978651ec979ad641ee5f490f72954c3d2a095918bb4b89593abc4b8972bdf6495e30712a41d5e1513da52954b8839294ba554f0f05b52e7108ba3a6a8f3a92b12f3f12295c9d1b24683c3d2a49d1b12a4ad170f0ee4baed0ae758b0c9188db9d468985993e46a2ca4a02599769913ea797923247131e27386d87a472f6192343ce710173acc43ce722697a864e255134bb0d3a12a898c39689557bc44f88da5295237136184550ec311a7b97c3c46a2611a991ec958f68db0d2a4043dc3cbb1431b43c8c5193e438a3202a4a55321372f0f695a369561b9d524948592f879e23e5ce59899424388b395b0d42751e287bd4236f97388b78897b4d2312f3dc3d4e1f2e72530f2264194f2350a142365641c7b4189fa7da625cb3257237383d95150cd4958f7298792b49d2f48c43c8391c9487a473578a5562c7))))
(br 131
(br 94
(k 9 14 0xd330c1a68787d64a6d52c70fe458495ae9569acc3f9036b84abc58e9f21e3249d1929d92551495919e58e39c93a06c924697c3cfe27d16a71866b98e1cf1d2443fb24d75990327473a1e789fc276951e5e2c7037b15e28b4f84db9cf109b9fb2443d8e7d90f759e41d6cd4190f4aa7439d3e0792c6669f4191587a2d4e20d2334c75c3c66a2ae71ae2cc6b20c939399afb2169da5e29c20e42c3a3a1ef1579c48aa0631d9246c4594f037388b495a639d2f878c734c97a2c22e5ea712f5792f45b0c8d848d14c963c5de22449d12254b4c4be068da1e8b09135e4e8da1eaf7da3c3c50f499523ac8b2a5863c4e73ecd34d822e7ee71330f33f45bec20de275b0c254792668b78b1d3e48ce706f7883cbac8b7d87140dce9f246739fe3ac4f9fe8b5887dc9c4f9ff333ad9a8325e4bd3f3f8439ce9d4d9f630c3c88d1e6534775849d1d2339d2f45c3d4e8522e7f9174188ba66910f222aa29e62e99a7c56e5e9d9334ee2e6f1339da168ba0de209d9bd5e911277f95e8315e9f7d88b84abc65e49d337fa451d6984a62a26d0b90d3c8ec5c94a428dbec8da2b25738ff45d2509fa6dcea724a628a727c4959a818ff939bc9b4abed92a3)
(k 9 16 0x8b20ca791926b114ea92461ee1e2c4918d31bc6bc8d627b1259da4c97a769f13f0b78a545165e476464ed3382893133aac8d0f77a74788c722caac8c93588a7266832930f54873a2c7d91b73abc739f6758fb879cc7dc9c3eceb878c73ac75c3cd737906852668288b73890cfd0f49df651d0f75a5c2473346d277c90f21e84a5c8da4e87abdf62149110a9f3ed05037cfe530f75a8420e0a25caf7d91b738fb252eb87aa52a44448d1d58a7a97a64919ce2449f7dd148ea4697893ac52f47841ac5321e32f12eb1389d44387d8bb2121d4e25cc718e45a3cd758a1491a1e7392f25e55647277da5443e5e29c9706bb9e435924c485e21d6a7429be7e2449f43e67054eb0c24231e0aa94e893bec246a7265253d8fb61aa4819a640cd32524c98692cfd094d90349c28dcf3f12e73c26760711752f3f34e162473d4949ebbe3624e7334c4f91737a8c24f3b849fdf6b34ab242aa929ed9248c42d42f11ce7d9e254445c860a25c3dc3c548ff3ca0c75a44ca3ecc70f675a7c4fa2d0aa75883ad168f0919f88345a5cc719287932a90c963848b1d3643df60df3f43c4188537a7dd6a76188289fa5df6752468292748c88a8e9da472578821c7992a5e8f7da444960a222951472578a7ca4a4a45d254a8750e29518f2577884a7ea32368f7db25663c484b9c485094ce8e8347426536565f70f09520aa14ca7d5ecd0e74586f519092552e1de97206e78e843986f13ec81b9c6190e49847b0d2a77a5d221f70339c7da5d3e13f1b40c7792a7d9fc4aa5c4fdf6a364845a348d89775c149289fa369f25e91a4586f111675c3c4f9269295b28eacc6d86e713349d0e46d3e8789f24daefb2123c4e71d70f61a3c499053c4de35c9f7da8d5ec5))
(br 136
(br 98
(k 7 11 0x46c559662cd3303051a5e5a578bb8b88189f4baac4faed32ff11b9188da068b24e2ce068da65ce177250bb51c5e5aef11b4f8bf28ca6a46ab1ce63a4eb31ce59a46af92825e8e97b5c91a5e2ce8eef091cb69ee745825d3ea313e2369f51ace2e24eab0bf93accbb2bd86f125a2ce365f8972edfe11b4caedce40c3da2c5daac4492ea36b95efb)
(k 9 15 0xe708b9fea72c8e70af53bfc47c7d12bb0b21472146c51ccd125360275afc2cb1c9084cc04f12be4e07b7fd3480c8e6647c8589980c9c82bfdd639c1ec8580a1e36414f10ef405323dc8c48d32e76383dc8ce71d639e37050e735e36fb618a72ac3fe4ea3097559211e21eddf2714627d3303599e4918c7908ff998ff25eb381a2c1ce3dc8d522fcfb1de3bd5278cf448ddf4d17e77d15671b64a5429ca313e997f82564ea7265de13257882a656627d4f010e74c94eef6387d88f75a9c93abc64a0ac71350fe578b347c064e8db9d869d0fb5f903206a97392d17e93c0493a3e8bbc4fb17e578995dbfd2e10154b1c4049954afc99a4ea714e4aabe461174f89f4caec26455946952a64e27ca713345aa48ca54997fafdd628ca724a3ad1b49e02bf06578b1c64a02a91862ad4e6383ae0a78c5d3e9d123809f614e8fa2ec911b8ba7de29559b34819f627da631ca7156bf236fb0c753bc4ef918ab0ab93a668dafc5f9fed314e4cc4fc6dae34d1b5fbed121a69f0ff7d9453bde2a71165588322d4e55c77c6d3ebf7587dc0c53c9c44cff3bcfb5492f5d897bee362acd32fcff3be4e3ee06891de22efb3be3678a06156a717e78b0e4eb347827dff331a727147859174fcb45f8ef4384d63678c5d3eb312d29dde7f8d314e8d1a69f8bbad4623634df678a3e30ca70ab2a58653c064ebf0bf979e2c720629e4e27b1b40df6d702ae4e63cb64a1e3030c920d3b2753bbcf6bd))
(br 141
(br 76
(k 9 13 0x2ec6f176f10c55dbec5d8a359b244bd4711e44c5d770f09521d9243d76ef10e29f0f51c255f678c9d86284fb13554512f166abc2a64646845a745dbec589522edf62ee468d6198a254b364b5c3bd015089d15291bbd92152ef87854847a3576f982b1c4a8829f29561848cf939916c3262919f2c758828e754ab0c50a468a87527d12cd578a122436a2a3e84fb25124148abbd42cd043b253ec55db9c2850a44d4940552404e722e73a8ef910e80c8d7651ca2c5cd71165d94526826c146542d24458f93bc4c48e4e10a8b28c7f2ee2eef7a88b2026b93e8526aa2a026b83da8d932707f2be7e7c9d6f113e22ca364c5422e8e30c7b87843d1c9fc8e0210eb36b88b22a369fc639ce7b64aa52a4544fa144598eb324e8aa8c9192f4386b28e5f4f89f73aed8a113214945f22e7391739e6222e46fb1ce43e628a88b91bbc5d95e1164fa8e62f1087509464fbad9abf)
(br 81
(k 8 12 0x34cfb0f9a3880bed0b10b51e7e9393afc85bbc4bd334957e3be3224a9326692a7c4d4f72f8283d64f1d405a64bc4abd592c70b17d8fb438d318abf18a4ab253ed71e2324d310e2a4bb7cc158e274c92c4c56b8bb1768d1766f176166bb37bc40e2c5255ea2cde2c918a2cd7afb1660ee955eb4d3e09327d133104aaf4de314bd27e954facc8090b29e9f78c544692a23a9327d8a1647d24a955ebe57f171255e8bf324bb35e7e19aaf095334c99fafc66aed120af2eddecd24abd8a842a744aafca486f4fa3a2c226e5b25a3af45eaedf2e7)
(k 9 14 0x1927b639af2f42c2a4955f878afcbb6b87acec648f596cbc6696254c158e7d12731e762c5cf091ae28e8094d4aafc0f6955f976149399ed7ad7978bf1f2af73bec2c4649ce3e60aa9638f9082a2acd5090554c0427e2a2c4a927df2955f8891b48d0fa4550546aa4b106d648f12030511236beec238a7d76334bb17617a4a9bd3ef13ec808914049f4aafc1b47d5d9524bd0b27d2ac959c5c578a1414c9638bb23264a0ac7378bb25e9aabc58b5df63d46bbc46693a508f558cc4eb16231e0a4ad361e12266a7c6299aa144c4557a22a75a859b011d649cf93ad152e927a6a557e22c274917cac48a9f2af73b0c2fd3e41430d22bf57854afca39a6f93bc27df2e715e2bca95f91751ca3cb562fb5e8af2cd3b1631715ec320a0fab3788aca0a7d64a7c0b28957b9d9a2447917ea91e2b114749a16415863e5ceaf1f622e9f7884fc5cc7828c749c8bbed92b34ac9403ca25f64bcb11ce1e5ae9569a7d7a39c21c9f3eaa44152a12673be51e13e8b50ac58e1d6fb087a46f110e4abedae20a9573aa47c8951f28f7389523daeb16187390f34c8bbec33512e75e8fb5898a9f046b5df6699cea928e1eb0f3ed058b9de43d0520b172032310f7ab0d8e3bc669c5cea15d89fa4448ceb4887b6ba541d68d379ce3d88b619231de405167b28eeb43a843d9254385da1cfa4bc3db9c8a9d62ee4687458759dc6ba2d86a924a1d6777787b3ad2a04a9e4e6eba385d9173f18b153ad021317aac43ad2a809debd1ce639d6a13791731ce749a7d7e85)))
(br 146
(br 81
(k 7 12 0xd30f635d56bf1e27394d4fcb37db247d98e3ac5d99257bec57bc64e3ec9889f5989f75bc62e42d2d1d6f1778af4c47d9933f455cecd031cbf93c2e5a25abf18e17f2d8ba4ed37c92742d2d77859c9d1525a9f93f8abbc9692d93be5ce0b357c9c2ccbf96896a7e9f75c5c17664a6caf9f8b393b9df6bd0ab77992828eb18e6bc4c2ed0e2ed3f177886497657c9c7c93f4fc5c2ac930f2997cb5df6c5)
(k 9 14 0x1ec859f6758eb15f2720aa3c3d56bf15e8793f2cc93be57e166f163ac44be1e93893aac5f94e63aa67e157018a9171e2c71ced30f2849a72759b24648f15f9051e208b8bbc52abf39d6649ceb1166497e82c3c939de4161ebb11675a55561d72d0c339e6aa3a7697bc487c155ec510517657a2e82c3e022ece70f65d92759b25de0ab389933f4c422c58aee2eb3788af4fc538c9599762cd5f2715e9aa2f0f7d855c9c41535558a761c3c4154e4fc5dd6cd0e793a5a2fccd0774595f2f87893b9cd31272ee9247eb32d7c8e712f27d762bdce44d572d1365d92d455570f778d32bc97a2ebb14e59a5a5d9a64bcf92b297acd5f271523c90a334f63344fc5c96cbd130f7daf487a0a43caf7d8af7389faa47f21e43d27a8a7e20c49c8687a3bac879e20f70f21c87c5c7cb5d528b14748e021d7474bc21dd72387854c8daeaf5f8ef12377c3ce721e9f9cf051233d87b2cc4aec32358bc58e1cc4d5492933f18727539fc3987b3c90924e789e5660553dcfd52c71865593f59a2d9243cfb21f051273f87db5ce743d163bc82c3dd617ed720ae75daac3bce7458bf75893b9d056381e5dee71ce24f2f5fbec9fc1576b362843e433f17e48ce72630f3c8a72ed92ef17e5d83d912a78790f57bec6390f5d95e13e1c57622c3eaed9361089aac867e1765798f61918c72ac18ea727caabb98bc45d95606f9f8f30f5383baac51e1e9f1de4d5e2828f2a75fbad9a99))
(br 76
(k 9 14 0x12331440dce39cd722aa30f539cfb51c9c315cf0364acc3c5ce99864a74f139c29cfefb9384f89d538a73fcac9b13f2dbec58a2e1ec31e212a7b19a30ce721e1545b649ed2b3f0653da755222c1619fa55e27b13af95890522a939dec920240d92206792458a49d3ae759b1c7d8859f653cfd63053dacf64fdf70f3f87921cc520210f25dae7e254f27b638e75ad0b2627c90b8a9e444e76858378d7324f7277dcfd4622ac71f68a8259926ba55e33f1e221cd77dccc8a9e21e2955888d255530f45afc27c87a38893e4de485fe31c54a9e464c51509f3be627917e4cd1550a2c3ea2e1c5133bd8e26a7fc3d233ed4e0fe37a84378be9b29dce226f114efb3bd7f3f6692343c1e4553f9033bd162fc81a4e6f21d66e716643d21458bf0fe59b9cd79fbed8abb2025398e14f23618a31528b242bb4557e0b393bec7db9c73b1d3a22af140487a027390f49df6c324248656879274560222daebf4a85f93e878bf5dbfc49d2122c909b57687bec5143eed3352472144bc59aaf)
(k 8 13 0x7fc8473c0c39d77270c7788d75f85daf5ce69c54909e21cf578a8e781812ac97397f6b0789bd8e6989f5f8bf31d930baea2c6b97e456064645dbc4bf77905324d32fdff3317617a6b976f117a44d0580976bf17e7a9e281b24f617a2cd15648bd1373f5dc0dce2ed0505eaecdec919217b3f5db9c1ec8b64976bf7fa9c3e65a0def9788e78a86bcb44fc14f11bc5eb9c4062a78b26b610146d649f17a414f53e5155fa04488f18e905809bc5fa02789ce4544aaccdec99d8bf17e69a7d011155fa022fde2c985862992bf1e2598bd315f26f089968bd8ab9d771713f5f842b9c6f17aff13f5fd1d2227ebf4f8cd09d1672d2be4ebd80893a7ec56b859af443b147393e7c8e759cb4739fe6bcfd762349d053cfd7e5da240bd3149593cfd7e7b24212a6f1e4d393acd92fb)))))))))))
(br 94
(br 146
(br 125
(br 140
(k 8 14 0x12f059a7d771725e83c84305ae24652a2ca32bc57b05ce2429f3360f3317e2fc9f28b5f73a0f1b05393e27daf2f10745ce72ded74594721428978b358a4251b9c26d8247b5d76146bf09b5d89db2546e720eaf66cfc4fd2d0afbbd765e11273089ae9635767e855f8f314ec108b97c1e4208399ec6a720eaf66c3c51d1e35d8256d214b451c9f8ba57451474bd1e40459d1d464ad4760d74e651d490b91c535b6cfca6c844bd23a4a8648c56d3e5594b0fa389f2ac5b28c4d4e36d1354f987639fd7445e8e4fa57454290714e5fa142ce2e4fcb32be5e126b30daaba3a3d9af716657d829f95d11f3d48490abde617e57acd2b4853f9d8770f3c0acc64c846094a56d675d14e47869a94a73d87b51cfe5e07347acc598810e6419bc9360a9c798f71cd1ea511e438b1a54de095539ce6f608e752a8e2f27)
(k 9 15 0x15f271635f9462fcd76988f1129f5d8a334c538de2253ebb908a325e569474fd469f758a0a9209e791beb62c43c87337d668e9f13e54afe362eca335c146799e4dea725e5767a1ae7328cbbaca3c35d1e56837a44ad51afe4f171ae518a9579a60ad97a9c979529f28cd31e654abe6658c2a51e4fd1e362bd630519066f24d5ef335e4f070f3939475f9237b8f36b84494b4114b471365193e52cd452cac2bd9a27ca35fcfdce12f6bb4d27859272fcf71e6a754c21c953369254ca9d6e82a525e668855f8c3334a3afcb14be6b31256a9b04589ee4d57e3c8f7428a0bdd525059b3f87857867978b328c5794727a09bc698e74ed5e5199a831ee519442ccce6992f4595e6521e19487b355e69d4c1e546978a9949272a6833f83bf44bdae1669f17e2cd3ed38b90715b44a3e97aec8fa0ed3908af47c4ec25485648853cd152d4fc5c8ba4307758d723e83a5eaf043b265e3ae8e6bafc8f8a56b8794860e9f9985393e855742ed362950a8ba1ca8a56546a69a88714e4c4eb4fb244c5774f94e579e6bb2f15630536177534bd5e30c42a6b5318283cbd4e53497a86eb41d3f2126611657ddd125766210b4775afc5f8795395ecd8790f13e7918643cd797842a24b5cb4429e53f211aa29d861d659944215d6599e53f177bc446ba5a7b857c9e164fcf98d89f99cd308f599232cea211e51d067ef702a51f414fd7e1ae4aad442b253f1b8b857a24a53ac2bd86a98a58ba1c2ec9b6b88b4fd4e57cbc3ad3f3393f57b349f95e0e68b2bc4486d47aa66a53451e2f3128eeb25e8bcfd0abf0eb9a854d067e4fca58bbde1f01))
(br 126
(br 95
(k 7 12 0x14148c2ad014ae471515a2ae3e22c939eeab127aaa5aa0cad1e25e8b2a426b3f45aadaf130a9989538a8c395854b0c958a72ecbcf608f9fd1c45a7f355585494e7b12a4c55951d77228e243aae470f27e1cca1a4df21671d3e56e27d154fc4abe4b36191f22a475477ca3d3107b5693ed7738c322c874c4b391c6c549460852a693311520e24a95d4693be68e51c29cdc989418ac3ca0987274990f31e470b)
(k 9 14 0x48d5ecd182b11624f8b163cc4a4aa663841ea69b42d3f1f256a39e620ec3a9a168f22685b5c14335d26a5638b92544a972c34f8256825935c45a3d5e4fc35eba8b25e91cad4e7911542d5e2ec66abe3e44dae504a0c4dee29c8999a588b13353f3111219d2a4fd534d53e525ef1f2a651d53338cd44cee43a4e1947953856cef477ba3c1e44fe6a8b899eed787aac47c8f1624c65e9f878b92b44fe271f5b89b1365194ab904fc2c47c3e5e296268910f2470baa84fc3c97c2d1e8fa558e2a7231163d86f4dcbc5191e57c2c28cf628e36b7838a9c3d1b41c4f90b5684f9852a5ccbc2dd4a43d3f55c4dae4bc8987395a5e9da3c48d3655c7c4bd3b4d93e2147b282a53e556d72cdeed31668f84db4e0e143a0d24a1cd4295ae47d4e1e2ec9f2b4d78d8939538fc540c29b69c1c4a541a49239a8a52ac8ba9c3c47d365688f5793e4d5af1b4a89fa6228ef947c6c60a9f0b23699939a4933a9a7f075182ee6222ca39ccb4429e4b9116488a32ecea42ab44fcc11cd27a0a55624fc27e9b29d122a7594a85552b3fa08f34acf31508b998712ce7f070608f2a73d88f2a6d7458a529d7610252d25351633f0a5acd4d370f978539e45d86f2ed3e5554323d5e15e3cc3d4e8911f23c91d0cf223c91d0e822bc8aa0e67aaa559a24f4123e2bca530437be51f1b13f4d89f2ac9fa6e3e294c147c3deee7))
(br 128
(br 95
(k 8 13 0x48c58e6e9dc547b9cf3312651c9c75a4e87927858a942c75c9cd75511643d17398a39386d15a8722d5213b3acce45a9c335169f15a5baa5122a427ce2b513e5190f39d16c921622c9f87d550b310ab2369f42869c5d1b5bb5c28c8aadc4fe3271488b735512236969cc4992327568f7147150c0cdcd7303173793b9fc6c3da3646d0b57c9d2ab31419f93f9385ac9e161278ccac2a6828cc5dee22a8b2ac54e5e8bd6c97a2e61cac42c2e1e2773f0cd2a4448db15a093f4c61f17049cdf4139be6368f)
(br 123
(k 8 12 0x2831d43c9f93f9399a5346bcfd0b190a315251adc4295d214a29f3e9ae2468b9fc9f59887a57474ed1ed30af919f256caec8cf92333f3e93f5750f13e51c5e8621e16e568ba94f9478a0c5c578e62be4f1959b9ca892a1f21c67e9b246839d67ca7ea73e83d9d6852463ad2338a2c43e6a9fa6c919f275a568643ce74fd070ab8ca1e839c458e1ea94784d88f558d34dd3f3f6b8955744fcaf27de647b34798811ec7f4a92f45cd32aca1ab6e747c9d66b5)
(br 102
(k 7 11 0x10715eef0a73395f0f0af29c8f87aac41d174f93f27f0f24e8797645c5d4e23c4a88f2cd0238cfd5e27c75a7ea70933e89523ce223d02b32465290b40abddeb527e8d89fc1c2163687c5d3e49c9fc1c26ccf0f53823c738dacc4fa2e79aedde045a24f61168942a9422f1b42a7c83a9c236594fd2aa31178a8549ecbb938a0c5e360734fc5c4d8f72f87a3d8ec9)
(k 9 14 0xd33260f3316a41d176489da56af4cdce41da7150c92ccab3390723da62ac9db9d5f2715e779ae20ef945da63bc8ba7d931b0b53e95339d072a67b6b85a95657a042ad925a9c51f0f15e49c6b8af47c3d564cd2722e9a91754e830f7391b41c27ea70f45da641c9a8bb11e85a9c3d1b17610a9f8dc5d928711e57893a3c5ba4eb3778b508f8db24d38b8c911e59ad447b4e0e27e83a6c4f9668b0a593a3dce49d1b23622e7ef314a26d0254adc8b96393a368f6b8ef49c75916579a70746c5d9a68dc5d0e1a6651a64595d57c642ccd78aa4e35ce745b248d88dc5e2a15f330b357c9c779af1b4fde6455272a60e7b0d4e2a6722c6183ad52b3d1161cd5e5d87314e4da1443aee1e14abb1f29fabe4e14e4dcfca9a2c95abe2a18e579165da949b96831c2eaee1e8504db1c8b2ee6613e852ee1f750a727c9ba996345c43d1f534585387f4a9ec6b26c4d94ebb2628b9fc54549162a58e23d762a4bb1ae8b9fcb59216c61c3cafa5a87aec4f53343d4e8b1ae4f92d0d75d95f3f15257c9d1e20f330c983cfd366b2662ce4e2a67b26c8b879d61c49fa055e955acbc8b9de20c8da7e9511b778b38b92746d3f839f44796e7795e41d171619fcbce31916e4bd0b77cb479a165393e26d6e13e97a169557cdd6a15e77c9d5623685b1c8a8a0dd67f0722a2cc8f8dc5d9218f271f2a9a170727e2cd3f176990b13b83ccc34cef2773f8395b4ee2f1513f2bd2a4ed1eac8bb97c9dcea3))))
(br 124
(br 90
(k 8 14 0x1ce79a9c0b38ba167393a36698a72cdee8f0eb3dd4e5fa4c39e4234d6227ea72dcd38991d11e3f87f30bcdee9b1ce39e721bc93136b78e8b7418e71eea71de9fadde6a30b0afe367591769859c5dee11f1b3ac7bc1c5f9d669c2cee1671741c83c2d469f1752c8226595390b57b0449cf72ca3e563bc9392785a0eaf2fd06236739a6851ee69a3c1666f30947348f72ca8d3e4cd1b1ce91bdc73c542acb37b88399d5e611ee778f74fe6e4fd3346c9fc55cea30ab5395e2bcab77a6e2acaf73c9de695)
(k 9 14 0x3cc57a7e93b5c2555e938eb91bbc08f3c91238d650e226424ac7c5d93f7595d4e5ee1df571af3f1832724e9cbde83130eb779af0b24e14628d224fd05ee27ca349c56aa63627ca316293ab45b91ea9969413ac2de832146c5595b27898a0c8463cb4a38ad51d531b49e1611f57a44a31d647d22b716e91a5b2b18e2456e51d545495e5bb5e2abf1660ff272cc43aed5a0732149612d16f75391b2b48518e5d86b22dee8d9bd3e10a9f16b9c9e65d1599d92d49cbbad9bd46116a71eeb308f79b1c9791b43aec968f2a3528a306f4bd164bcef51ccc2dcc72aca360c9c42879ae8ab28e4e23cc59cbdc5694a51d361e54151c6e2627c4dabca30d6518aaabc288cb391464fa15173310a9cc6e0e07145a9c9b0f29f05f8f35938a44478af23657cac4d94e90aed6e26d13485e689079cbd134492d46c41a2cc11e4faa50af6089fabde627e8b059609e6afaa8c123c578a593b5c8d8b3938675655ef33ca544289fd0489d552a5548da7ef33ea8e2ae713e499362172d48844cde8f42845d7e7bb54aa96610695976a511559a7e2e10ea589adc24e912ee268f28eaac1d1239caf1ce85a0e8aa3c9392739e2a1bc51a7e2e4e60eb31ce2160f552168b9390f4858383ca3e2ad74a8c735c51b9c1e6ba54946b713e4e50a27679ae8b728e5b171ae1475d5f9214b53f0b14a4d95249d334fd3942c1c549465558e2cca37396e282acc5d3e2948f10ab76bc54fad3))
(k 9 15 0x25ea9a7e9f15f3704f9bd375bb2497a162bd3f1232f5bb4c9095e254a761890a7f2f4fc3c578a3638c928ebf4e52d758cd24698885758f6bf878cd2fca32af198d90f17eeb2bc5fb1c4dd5658d7e0fb3973a8e2a26c85a8caf1234d9d63acf30f1238783393eb38d8b72cdd624c955789787d8ebac46d3f0b51ad426d4e43d1b3f8b77583050a9b2549c8a542953753358ec9046d1ecd217155790b46d46e783bbc779ae0836ba4eb52ad5e294a36391528eadc6c5596657c9dce28c8b242af2424de7e28c91a2e6612b6328caf93ad445d21131afa833f518a728d8ec91554d93b51941485162bc8b99b9e0e49c5d857b5e6629c57b0e4eab121639de146c785b26220f6790ab77a2f15079538af8593614a4f898cd517539e5772f08b73823cf25b22a8b559475d85d9e4a4a2d4e22ca912f45a9d8f1314e31caf2ad268cac4559362bd12272a0abc3caec31e833f177178a89f2be22cd13f4d98e2251f0e744d0d5e176770de558f2b92862ae6f114f8a1d344d9170725e1165d324ab17679a1c553153c861ef31565b8c17385393751918adce6822833f5245b92648e92d383951091d76a2792ba1ae9b0ab1eec6aea3e9229d5d137513ead41d63da7c9b1ae933e8733351246d6b58c334975b47d061e14e8f1179ca8202dd751ee7a3a9411773ce51ec148c23aab4798a2adaf3f13e558f314e4fd562acee8f44941256a1d353f3d8a6bcc576c62ef5da6a3d4a0f6a726cab1ce4fd2b55ce5830f0b3136ef136599af3f4856a48d2f69c1e3209fa1a9c27d0a56eba8b14eeb09fad861a2e465993b48cf62dcc314387a7dd6bf25e1372f9092f9aa2e4ec9ad6c96bad3ed31519ba1e4ce321e72d28f0f9093b2ba5763b2377aae22f7)))))
(br 128
(br 138
(br 74
(k 8 12 0x15eab1565fd34618ab1ec39cab53a14699cea399d54698d31a657b9cab7e8af2ade622ed31fae751d047f84d666a0b9e5e2fe3634c9da0e0e2bcab1634589e9c55ee779c6429cfe18435d4e714594d44495bf429c8ba19ae711868f578979ff1925e1c64e8bafcd306f27e769793329dfe8bcdc7996b2bc71979fae751a3427d0a20e9f1e6c739d463cc1e6c739cd2a3a083f90a9f1533facca0a8e2e1ecf313b839fc1ff5345ec620f3b9fa8d4e0a7798ff39d466927a3cd1739e6a29e5e999c516c90e7a0a5e4d50a23657ce446caf4dc4fb4e72a30d39aa14c20e645d231669bcbccf3d0d3838bf23e3679a6a5d26a8527e35e36698c34bd5f3940897a4623c9f8bc6c8b89fa6c8b7f92f73c1c9fa3639d5ef34d415d1e46cd34f94e6b895a7f2f578ff83ce4e2b5)
(br 62
(k 8 14 0x3347fa8c438d566c3c11e875d93621ccd4f843daa8b08b6ab354e3fd468d1074f9ae5b89f35cb70ac96c5d9162dcb75f43d1e5d9785da0e1fe799c516a735c1773f46cfeb78989b10759a3c9f0ce4593f22daaa76684bc8b4fd4f7311696a0c5393e5bcdd46b513e16a7996f3f4d82d4b79fa6c4788f22d4a1768b539765e31c6198e12b20daa799754e8b8988b1164bd76d5438ef54c379771712f5992f4ceea6714f8ba729995397a2c2ea99d4e5f2d276459033fd074d86f59cfd46e713626c8da7d0e2dc7398e9b8990720ee713b3fc5c8b8eba989f9dbfd46d3)
(br 158
(k 8 13 0x519aa8d2446a848adcf36ba0c48acc39cd73d8ff39d46192815b88b30c45986816aa6c1b552146579a4a9468ab2228dafd2245c57b0d028f0b547857a3d4a16a931aa9b17e53a8c3254e618339756a8f4087f9aeab22e8d917889416aafd2217e2fd3f539ec2d90e2bd1ba68c329e228f2a62d4a797a2e15e9fa9e9a88a8c5195e4d895abd1e2ec51cfcb3a56af53b551a5907b2dca33550235d073cc538bf4588757b551ab922e35447b9d1623255538a7156518da8f5a8ab2fd2221d0739c34cab2bc93a5e8393b54dfe8b8af54dcea35aa3c5595e2d51751afc5d93f51931458eb23d4357a9d1a71)
(k 9 15 0x9b29c46b347ea36bf0a745ea629e9e23682a30a745c2148b5a91b3fac88bafca713e5facea628cab17e6b146668ab5fcc446d7ed7a79c44288d2157e1d48551ae4619598b8459ac46d7ed70bf45cc69e2fcf317645b56828908f5a88f112a72e88f0d34fdae16b3f34d1eab192a78980e33146a9c489314b5414696a8f0af29d1a64a259a14e6311aa0bf41567f9f9a62455ed512d3f89f7589f69adc549263f49dcfd3f1b16a43c97c6d862831b8ba3d7e08da09bc7391b9ba831710a25ebf25a8f38ad43ae6e4fcaf73a9d46350639ec854d87395eb54789b23c5d95ea74388529c9f9a68f898b311aa711afd3cc6196a8f668fd5f88d0de5fccc97a7234d0ab50aa3bcaf25e739ff3f4687f9cf3f42a9d461e65bc4c7e8755b8d342a1c4590a4fc45956857e96ebf10234cea27e45afcd342a8d7210ac913f4d95ee70c72ecb72aca79f8fd698fd21517130699156e888757ea1c469922470f7e9e6cd08ba9855c8dfa34c53bad6ebf44d548d88d458e748d5e294af2cc45a3c57953459869b13623c9f26caf43a3421c9f5986f479334db24235361c45d47ad65e2941e6d745aac7398e5ba6c618d72dd1b34d6a1cf5345a3e263245aacc2be0e7798e9b156648715aa3d9a0ef378e7458715aa6c6988b7396ab302bd6b27558ff69838ad45ad5397a2dce8f5182dd2245aac46d1a459415baa42dc7b698d545a369f11322f5b9aa5e5345acd65645e760b79fa2f418da3c25e8d246821ae6622d1b8ba8d7e4d))))
(br 154
(k 9 16 0x1133dc75afc5f8f72fd571d14e6497f2f0eb4a8eb5f9373ed197ba7c3fcab1ee9f4582ae4ec943d4e40c97c3c43d2d4fa5ef77d90f61a3c6393e5f899bdc5fc3c5fcbd161132564e7bb247bafc1d6bf3dea697c3d4e35c5f95197c3c27e669d8a72ce5ef77d8fb1ef0f12a54afd867b22250e461ee73a2e2639e2e45d1322e21e1f4324e9f8af8787f22cb32bcbb73875c9c87aa57f2fa092f2873311321e1e1532f5f887cbd13739432cdee8b12f88bee5a08b7baac116f78bacc458554392a2468b7ba9c1ec9f7b899bdd0f4587dc9c3d9f70f3ac7587d9ec42a7e1e8b97afd92ad0bf34dee4bc96bddf62fc22682f78e88b23ca72464c432bee5e8724e3ee5e2ac5991a5496855a965691bdc958619fca9215564c5164fc42953317dafe1e30c478bb21e23e7e8b6b8d70a9a0a3deeab08f11e9fb5d56d30ab112a73f9162ad0a23c6ba2d52bf89bf47d96a8c8bb13b272669398e45cc7136e75dcbcd649cbb14a53b1e26045b9e2e8ca473327f274a88f29c45acc9f96691ad416c8b8992d5063a216321fcaf47646ab0ab4493647a7e2be4608b8b9852759b9deef3131899312ce2e17e7ba2c9b1ee9d15e95919274745fc8c4a88b156459f6855fc3c5f9a6112e729d164ec4eaa0c2950b3458f743ce61569d938b38191321e875da268217e57c8c44cfc619f61f6852ee7f0f0b34ea27038c913246f71164fafc87a062cc8f93a7448d4e4bcbf59a056ad51555f9a66488b96899a5b2f7d92d55541207311ee27ee7818b593acc97bae3a25ebf20617f419fa4f3118e4bd3973a945fbae2612f7ba067dcfc3dce7999f6a5206b38c8266f34e5cea51f6324fb08fb5a76e78193b50479a5efb93ace2ea3)
(br 106
(k 9 15 0x17f3121e7bc8c6997f1b1de5f87fa6ecd14e579772f87a064bccd9cc644fe1e2dc06f2cc3d2aaf29e4648e2213e2572f53c3c29e5e51b9c5188b4488b28c87a369f246a742afe62fd139918aa8ff39e63134646994634c4c54ee72fd165dc5c539564d8ab26da63983e9f6a7458a75d8779166b57c8e6644c83c642d53b59c5e064c469be4488fe4ec8c2549d91847ad47d15e95275671916e23d7608d9faed4e21d4629d3a1028f254379029d59c5c2756a69c1e4e1de9b2bc5f9de7b1a7071176988111966a557e1de7d15e815aace373d0bb5a8e799883b9e0623c1bd669d93923136b724e99b9e5e1a6b7206e7898ab0f659ad493b4c49e7e11f2759b9d46102b52ad9a08f44d0435c8c23ed21f45ba2682e706f998a327cfa5051ed31363e8715051eb57b93f2569188f9fbdc449222459a4c55542ccc429671b1122149114e89aa91e24c8959c9d7f1d)
(br 126
(k 8 13 0x25a8b166c31279fbec29e3a850873361e2466b28dce44da614657c9d1143df6246910f691aa445a257e097a9d3398c4c97c4428dce699334fd0b5fc745b98e2ad7e53c8d0a246e71ae57bec978be42d1144a0e91a1c8790f4fc6ba2d562ada71315e43d1d48d4ecd14e22d523ed0b1175344a4611a42aaca72a67ebf32d5441e1e15f5591848d1b4d88a54479ae4cc35cf789a1f41559411333de1f2d7384bdae73cc48d92f87d046b976579462a5277bcb5f6a5)
(k 9 14 0x1070c959848dee7b889110fb5fc6d17519232cde60af41c643fb260e950ab3edee838c93ed46236c922e93a36fb47a943892f899398b85f9df2f45c1c63245df68f8d88ccbcff23645c5c5395f238391316647c5c5791f1b79ad41165d98f13335e62dc22d52bf31cef888733347cabc7bacc2fe3689adc46d9a89bcc8991639c833e9f6a312f7d92f3dc5992751cdebf8da1e2a48b89ab43ee1689899c4d6e14713798a322cfb88d54ea1571146d0f079b1cb728d5239d767d0e74be264be1e1f4a32b637410f717655975e6518ab226e75b873aed5b331ee1ef11478bb4bccd7984be4eaf10ebb5684fe3288bfcf713f8cb9d46fb52859cbd2b3bcf910b3fc205672f8ca264bcf93be36a30a311ef711f2f2fe361ce7fce44dcbe26b70fa1647d9c8e23dd272273f3e51e1c445cfdae17693cbc93a8ccd08f93bdd66f35acb44cde68385fc9d0388893b0c519a65f90349e23553a8d332439e7e97a2c9f9ee8c9134bcf773a9c0d6e72fe6627ed339c8dafe6246c8dcbc48e9e13e51cc62f3f09b2ac9f1d68dafebe3bcbf91ccd93751070e753cec28dcf2f8184bd7ea7938bf39c146e714ebf97adc5199af399d550a2267b9467d11e8109f27e819ee9b27e459eea397927246f7798a71929b0d351c9e0e2fca31ae5ba6e368503da3c81a6c1eca4b9e7e75a6296a8e5e08f9eda47797e2fdae5bcc45991e4dd263644c8f1368189b262a3428a766cfc16e8f9ec9e0e13f9e9ac26c9f23c82f714959a7ea311ecd799c56b1d)))))
(br 140
(br 125
(k 9 15 0x39c8b9ef110ff539222cca728e8f0712a46d07388a50ca4ad162227c7ba071123657bcc3dc5797e7f9e727a6a222560ea362cf49987b9f87b9cf5b12f7ba545784fafe8e13eb34bdee51dae739c44bdee73a8c5f8957b9ce2e5ae858d90325e6bc6c6ba5f3313e225864c65e2fcd72a697a9cf70f0f621c7b9790f61842a242151228eb1accf2954fbde2223f2106725eaf73ccc2ec85739af1b04ea9caf97c3de73525e9a851cbb598c52e54b2f5182255b97d84939af4d26244893b9d667179866c3c34c38aee8eff176d709ea7d7651c5c5288fa2bde222ec7f92f93abc578a35d94ae71621955e1fe9b5a94ad760cb4146bb2070747903206ab166a312d4fd3651aedce43c8da1e7312d4fce72f96644aec45d079ec0d3e13e2ee7e97b9c3fd3d4bc8ba8de6335772712758a5e4fd9a4bc9d58c979773f06744b366b0f5384bd3f330734f89f73c6c5186795c9c9f8853366a214c513e6da6c3d7ed5)
(br 123
(k 8 13 0x11747891a9cc33dc4427c6761c1c1233da5429cf6a5888a727cc38383c5874d24644d1661a2f391868bc458b3d061c468a49d13628f32e513223330b3478b3315465bc5d4a26c7d3cc47c9ccd5acb4839820fa53b0507428b707b23cb353987110cd619a707a2826cfab74bcf30ce499033ec1d6a0899ecab9ca9ab729a59a46f31870708561c458b1d1162156a6184aa3a2ce5e3d8714fa2c97855a153e4cc87cbcf6a717e56d562fcf6c38889c91662a948bacd4629cc314e56d0a890f64f9cea548c61acde630c958478cf03558ab42a9c47ad445c3d956a7478a710ab510ac34d9942acde618ab2066553a242bcde2bd6a324f343c9b11e59cad4e1370f61a558335)
(br 127
(k 8 13 0x9f9aa146b8d32ad1ea510352a2aa315e6bbcc6b8af448a5454fa2bd2ac120e14660c0c2ed830f2063ce1f5d9a9270bf3345fa2cbba6c3daa40c5195e9b2ac81a1e1cf6b9fa2c79a5e48d274fd2f3388d6a92f19ad54493b4bd2719a51cfcfabb8aa9c52853ce62a2ac9b11e1c536bb0ab479361464faecfb155b823d764bd5e23d4613e53aeca33e8af4ac55e62dc8793f3ea9c5d97e34cb74d90f49c519165dcfd4e5f1768999a5f9132c5366d6a8a3038c555e2a71569a6c4fe2a8b838899621d4c951a3c6b8b78994643c69a6ad758a6c87a0654d2f28e2a49d0f6aa9c4554e22c97a4287cd55e9560ad418243daaa726262a8cb640ca334cd618279cb4444f34fcd45194e41c894fb551613d5ba1ca728c4498a9f0894f8c153b557717)
(k 9 15 0x9f1468789528ea3295174793d16ed54f9f451a3627c9b28e0e45c4e9122cd2b416a9bc35c8994646e7a8f608b327e0e166519bc8f0e29f6aa2c4767e5b8a323a8b8390f23ca34d51d13b419ae9fcf582a70a38aa2e2bc8aa8c2b9154fc6d6a28cb730460ccc2dca3a0b545196e13951b9cb7609aa146d5306667d055b0435557274793b13f8ec4ca35bad44756e20c899471d8889ea26ab39c2ed2b73c5582a78191314e51c9c4ec9b538b728d6b0305bad60657b5423caf5a828c67988fa9b0ce519ed4ecd05788d9f54741738a397a171583bbc3bd3a14b1722b2f8584f95e5fad487b0e362271d5b84d57f0f48c8bacc99a2e53a962214e4fb1ca313e27e7e8b0b54aabca292a30d230fa9f5a8c362cf485a764893b2c72f4f85394d459372f87c560ef112139cef8d85ab5ce70d75acbd5e45d1525e5b1464fcdc8bb9d8e28c999de2ee2f3d24e77c4e221ce9f099bbe2aa322ac724e8a885c5642af838a0927a6c546088b22aabb1cd48a94aa4a2e2bc47b0c9b14ebb9acbc24c45573354f89aa2a891aa8aa555e2541728598cd4ada4e1932f4d6871553c84738bb4798e2ec8b53c4caa96a214b58e8af29aa76aac61ef3))))
(br 98
(br 138
(k 8 14 0x16e6abe493a268f91387bcc3c58e5794675c1c5f89b878e781879accb72fcfe2068da7c78a6d8e16ea50f3739e29f5d82fe1683bc5460bb529465d10f4f946d5a09f420d6e0de21592b74d8b72fc871bcbb558bf0ce8d97e850f3739e25fb1c3590ebb4f873a24d53fd070ab43c38b9d2af357848906b70712156ec909f4b44fcddfeab156bf51ccc7ca1e3c444de287bcd8e192f36b889b5427e99cf52a89bcdce21e3ccdef116657b9e0e8b0e73251e39de62ecc719263a3cb7528bb20e255e6e706b6391610e715dbc42ede27fb243e516bf4f8bb262f316e57c9ecde0e7fb247c9febf51c5c17f110854fc1de2355f215ef143c898af4ab9de6c3)
(k 9 15 0x5bc0c245661fc8b569460fb38a44ad578c92b49f90c1c1314fc5d1b8188f3ce1f3525e4bd5a79852a47390b72ae7e91bce263cc22d7e3ed5ead18e779f62945facceb8ba8e172d15e55889d54f746c56c9d7e7d8d739cb71e27dc7c2bc2dd5a1bd3f2148de22428b2bd03738579034f9af217dc1c5b956618c34e8d72fd163c4bf519233c577130f749d7e27cf3116ad2edce28cbb7dc5e7af9064bdcbb40c5d9465f90341d3ef19e90f3dc798ff3dcf14d9fca309f4adfe77aee5a11396bdc4bdee83bc51616ec913ebf25a9e916ab192879312269ea62bb96bfc43d3ef318e1233d5b97e295074fbc6661eebf09f5f89f6489f78cd446c2de46f72ed933d17644dee0a35da35e678cb62e43c43d2d48d5621eab27d7ef717e4f5ee3dcaf83bc58614abb10a2a73d1673578bdc4b53587a0645d764f49eb2499a6e8faadee9f2062069f4589f428ab29576d713e3dd6646c4fbdd0a1ee7b2aa891eeb34587bacd46bf0e65d87bacd07788f12ee5a30cbb3c66aaf7dc4445d4643c0de4e62eb764bace7838ef41d2f28c5da3639cc787c4de620f232fc8391b89b9df244c89bbd0f20e1669d26e5e26c8b15a8d1e49c9aa9d9e89b2ae26e7818af18630d5e3ccc34d93f0f0ad28c9f8d88b30e22bf041cde9d5b84890ab75187b2cd074fb243e636137137984fccd1727a89a2d5a2dcaf6ab9c1d687a076b6a8919f275c4e7248c9f9233e51713798892268b0d5214b39ba46c388aadef1d))
(br 92
(br 126
(k 9 14 0x4aaac3c55569833bc56e9b1565fa7c2dde23fda62631b41dce4557ea30d7558bf21e7baad0a1a6b74e93f48d071a69192b5faab155791517f1341c42cc5466f13e25f0f6389f10ead5f87fafc294d32fe5ec73dcd63dd660953dc9ac4d570f14a5991355b4c549114292d2bb354fe26214a99887fa5f558aafdae8b1ee3dc8a915aaa628d91895c45150f628cc722e63135f881c75ce0855fd548d14a454899113c9eeaa591fe7387b97b5c5f84397e8916297a16aa1ab1321c44afcca214d517e27e7b22e5f154689310a8b286799aeab14a8a92faa8599a9ecf3318785fa1491915958bf13f4be27553d9645190f4565e5f83d9172f476273124e91acde2a708ea56c791885a0e21626c778835d173f10b12b2b3fc9c5493f1b3dd7e41dce47c94a730712a9ad2463888afe5647e7e18e53cae4654d3f12b2b8ad542fcf61ae9d9a80cebf9fa34798a8a96a8d714e4dcbc4d5ae63c4caaac449916bf42cc61ec3073afcd78d8559ec27d4b498794924f0b25e6aa6a52c3e5a17e57cac52a0ead08b52b5c4a8bf29daa52895296930f94907146e702f916b10872d8e645cbe1ea709f97b5c5184fb9cd78d8d51268512645cd61ebf98843abca726234caf8f8894c61ebf12a22442cc57e4c65ed73de22fb)
(k 9 15 0xeb51c0c5f9554c5e70f15a2962613ea522ead85cb47b88ba8ebf7d87fa2cc31fe28d7e579aefbaa89f1a6789f42b5ee28dfe8b1ee6b8733dca34fbed4a27c4bc5fa1e9f7f9e678a2c5f92f878879ed2f78a9c5f8d73d8a32aa3acf32121e75afd3e18c59a62871ae7b1d628cf29f97bec2630f3adf62cc5fbade2c39a898afc15b3d7bc8c3fd168bb4c98c3c4c4eb7fd544f85fcc4f7459872d1ee3dc3ccd4519ef2d4f8f75388548c3990b315fbedab110ef1cf0709d81adc1e54e29cab458f71e449ac55e43c9cb9cf14ebcc49936578f745ab4ca28c98bc4788a373c0ca4bdc739e213a1ed3ec72be1ef30e7a2c1cea26ca30b798a0ea721e28dce5591b5fbbc53956738c720eada26588f2a787bcc838f248d0746bdc50d1f44cf6918c72fc53a263c97f0f14e45ca75bc0e62f14290f045a9caf87bcc28dcf032464dd1f5251283bddab1d10f83851a2ebf20e6ac3dde28ca9a06b71462ac8ba8caf07d51adda7390aaa8d7e9f1162dda6d70a76ac3dfe1871113777a2ea308b5598697a6f0f15e0fa7951a1f077885395e55c8c538a35b93f0d65192a8b6388d1e49557bc48fa2631c53a2c7998c3de715))
(br 86
(br 126
(k 9 14 0x17e17ed79b8d710e51b9cbf98c6c4790e4aeaa6b8559768798c3c87a468dc1c1fcbb34d6e49d7e34c7f10ebb6bc4c5589126c835b93f41c51cc53e1135bcfd2311146d3e51cc57e5246b25a25f2d4d6931f2265048d4b692d721e2c487254bf8f93f3e6262be0f5509f58a265f88db9cbf51cc4df33087b5d2a166e7588ff059cfe168db9c3995242b5d7e43dee01bd66f194a3b4983885a3c6992d5594125f3f3e57ed789869a4687a262ad0eff41c5da36438752156246d46e711b34d0f9789fa1eab89b5c7f90f4391b73885a1e89d7443cbe89aa5aebf98a2c5045fcd62617e78c4c8392a52893b066b0fa4891c444bc9aa46bf2c6570f2468ec1c4595227e7b5fc4eaa44458c8c559e31310a9a89322d2710a8d8988558c3c22e2624697a1495885559173587afe62a712727e93cb6164a410b597386f7b97f358d8bf25af78890f07b87cd48797e34d0f40e5f11aa881cbc29e7e73a8c838bb7394eb126a53afe62fb)
(k 9 16 0x2fca508f1f54b131167da2f0b1272a4bb5395e3dd0b1ef035581ce42f746c45e7b275f8bf2373124e81cf5f61f70b0bb7390624ebf6ac5e5af92663ac599d4593ce2e3fd370e2f717e2cd3f177d8f122d330f7b0a5e3cd3f170af41bed4a176ff146f308344dfe8b10f106448ea43abe6efbaa82fcd34fc5c2ac9ea26d312d4fafdfe325137ba2c3dd2f878eb3dd7e3cc57cf6f764a9c3ae427b8d73dcf622e8fbad330af4ac3c8fa6f210e236cf4969923267af74f8eb17e5398c9b8735f8459c46b1b47364a7c2a5d63291b166f764a1c5f9ee215ae43cf7539ee5efb9a853c3c117237baac21e8b225fe07b9ec8deebf1ee1079ebfc4f53ef7998b71ee4f4f775a7e2ed31ee3dd1e22e3adeed34f87fccd0f3dd4e43cf72667b98444966735fbedab110f908f35e26f71a673c1d16272f713579c3c39e8a42c1d4e2fc69c1c7bcd4699ced58b8e73c483887aacd339cbf32873be446dce29cb187bcc73c0d1a0a373c0d9222651b9c89adc87afc44cbf8791328d2f81a9de28521e29c89b9e073514e43cbb79b566211653bdc5b8eb53917698b373c0c45da673c1c81cd481903b49271a673c0e82d59e90324e244a381c1c798bb2fe1e485278392144ca3818bb216839df270f15f9770f1de6b9130c137a8dcf03a79f43c61e40cf36b88791381cbc89bcdce21473c0e0e8b0f3878e735c42922b781ccc40cca11693c1daa22c9390f15e51c9cbb79a068d2a91325e44cb179c3c89a5e44d2f789cf031131d6b1879cf0742a9eab1d))
(br 74
(k 8 13 0x1074d4f911f6991378a1e47d2b25e4fbec7d9ec3091622df6a530449c6997e8916661a098613e7b15ea52cdf71b14a60c4e6a3ec698bf788a0abdce51ce735df71b2566bc2c4894e1f6a78398224d4b0f94bf428e060e321838ab2fd3917e699f72709f69c0df21e63548d7bc8cbf0aed7dee3ac3da6e1ee46f766b247589988d758d77bd74c24cc5f9af1b13e7f97eeb3dce61d657cac41d5ef31d68d897a3c7b7bb259a23ca70eb41cf29f35e06fb15e3bc48cf63ed3ef7598ef75a0ef18891705395f2b1665395ed773b04779ae2566bb05cf031111375ace41c67245e22c951bfc7f8a33ad924bc579d69d93388a7de2272649aeff6989db0445ec29f324d773c1c37927558af1564ccb557b5c9995ea791893a9c8d916d7648a741de22bd3f15f331334fd461c51608ba097471578a728c45abd82f973bce2b3d)
(br 68
(k 9 15 0xb73cc236fb13ed397a265fb54698fb5f90f34c8d8baa9e1efb1a7131f6bf9a91308b4f952bf96c443a888983039a8668ef3ca7c88a0e79a9c1e4cd4f8bb4cc79c3d0353b9c22d362072f3353ec91e63ce26ab2fd0a0aec3d4e55977130a773b34bf6ac74699072dc53a3627c9b13645a9e0e0bba9a9d82e78188d9828591b83b9cbf20e88c3dde1564bd4ec911685a26e7176638794f956485131165d9e54f0f798f314e739a70711639d0f53cbc1fcbb2a68b53c4c759a645afdff150ab8788db4c2ed36e713f0f97846d3f0f39d9a5f8a52ac9d898bb1ce44daeab1a62ec4eb4e26b719a9f08db4d3ebf998455ae4fb4c5b54a54b9ccd10f638d31419f9fe87aadaf13085455ae2166739cd75491543d1b42d3ebf458a923e87aec738bb6b8bb34d3f2f3348791b10a549570fa4afdf648c48e6b0f040d35b5a5627d1679879032ec378ca4688b3cc3dce10e6ac3df72f11d07923607157389199c97a46959f67987b346a8ff558d51e74108b6aaac499e46aa361f132669398e4544bccb3535422dfe8587afd4efd)
(k 9 13 0x11b7d8fb13e51afcd32168dad5f2d505ba1cb122ea39c8a3085a26a57391363bcde23ccff3bc7990b27dfe77a96232d18e5f82d52f9b8b52365acbdde6b20e34dce17640c9eb55bc4c2d5deb14d823ce740e0e41d035bad49b9061de79979623bd7e853553e445071d6788329e22ecf28579c3c24d113c45bb9d0a1ec93324879cec109b73add6b03538e73c43e5a651c83a067973885a069f2066f24de28535439e728b8ef85842cfc42c6c9f9a673ce60e16e2dc5d9be8ee781ad5471d0a3819fe798879cef33feb616ea920e7f9cea3898c728c788ff2dd6abb7787993e51b9c42c935abbd6647c5bbfc87869a1dff5b0e781819d46b51034393ed37fcdc7f8d37398e04f81976b55bc4c7886725f0720e7fa5eb75a92f14f9ccb46686a99d473f2831b73bbd36088a8e16ef08b16eeb4fbfd7e09f75c1c4fbfc75afc4bc45b55fe071485767979c3c2ec45c1c959065db044f92f5dade0622c9f25f0f0bacfe5ebb7f8a08f246c3de6e7097c3e0e0e30f79bc54f15)))))))))
(br 102
(br 99
(br 128
(k 8 14 0x20a8f21445d2e8290b5fa8c1768f61a9c30d2e5facc8290557846d870559a744943891eaf878b34b848d0f889ec95a3c4be2223c79cfc618df2f8a88f28c9321c919ec85a2e8da4e3ce7e6f92acd920f7113f464a8c4fa3c889fa24c859ee4ab35fa5485915798a2a2b1b41d0b12f5062af3379151fb2310b7eafc4165e7992f48dfab343885bf4f34984de2afd1024a8bb36a3c854f91528a47c1c4ae2af322a4549591bf586a1096c8cf60c379cb52e18691bf4408c379a2e30e47155090b11f1b24a88a7d7e1950714227cfaa31264ad1b4fa3e0a1ec47c6c25f4d8ac1c27e7f23e2af314628a953d91747c4423cca26648e7e329ed2a25e9f9ec21f2f3da3cfb2564aa429c3dacc8f828bb4b84bd0a9b1464bde68913622292c5d1ea911109fc1d2b253d86f4bd460f62d8df2f47acd9225e8f22e79a1542a5)
(br 98
(k 7 10 0x52a644cc0c17ea322a9985a0e4ec92c2e12ef073a3d5e59bdc4f94a44d032730b518a32bc4aacc44d168b8812464aa5888a527e0ef10de4551141d16454a511b2343e1221e9327c78a54445cea5928e712350c244694a4fc3d7624b1142d66f3)
(br 146
(k 8 16 0x11eb106d47a945f94e3c4bf325660f139d1e5fabc64a0a4c52178a9d3214f0f39c59c1562711e282882afd463dd07538bf5991520a7b1e24fd2382aec82882a0ef190a9d3212b39cf70f70f4fe0a1463d965e35b11f190f273a3244d0f78837acd2382d742cd0778c856248cf3247050872629fa7dfabf325527d107539462ecaa976e709abf4f7a0afc43d215395e2430f5dbc42ed0778b25321fabf548f33248788496d0b79909282fd5db9c8783267f0f5dbc54a890fd3dcaf20e30c9f29447a4d5e79878519670b13ef710621c931ee1e4fbf57e2175527e91a2aaf13e23e1e2135579a95ce20eb3424294879ed520de91a6f09246afc4566f36493f22224c9b8789f83abc0f6f38887b83acde295)
(k 9 15 0xb379c2427e367890973884932af25ea715e54b0e1efd20a8a873c4c455df0b51a0e091a666b090cb1d10f4a90b8986f1767d2728b265de19c9995c55e642459a0f391134dcde4986540c749f92630d0315186ae8850cec39c895a0865256132321e89867919662cd2a44c9748d0b357e92d2368190f798a71e6c345e0f1d20e1624fa951d12a52cd5e70922e294a3978a52ce3645c9f236c383c1489873c6d134590f41487a95071cebb09f9a92b8eafd321078ea7d4e24c8f8958da7cf323ee78490525cb312f82c1d86fda4a84206bb29d3226aa728ca514af341de22370341c24d5252932f38a8379355fa642ede2878bb73a95fa091a3448d5275aabf479873a1e8d7e8a939cbf4cc54fa1333505dc3de641dee39e068514642de683bc48d88db9d0b7793f1df2d39d0f79c5423ac30de459136192353a8a8d328369bd234293f0bf36a4e2a11622c87aecbf4c94e550bb226bf4c94e1b586859a889a2c9924687a9d4afd50cc47ba0a619050a5255cf358485fc14c34288ec2cf122e978a58dc1484c0d46065a2a0a911669d294818b3515ee958893b0f64fccd0913f171492568a515394fd498288578b0e0f19))))
(br 89
(br 123
(k 9 15 0x5597f2748c405f64d5932f0c920a81bee5e0877d92e919924f2367dabc4bcfd8625efb0c93f9df233dc1c25688bec5f8c9405f71b27c464fb21282cae4aaba3888a3280919649491e5013250efb978f14147d9414e60b0113d46522097bee7a95649058093f1116a24cb62369f5f89329429522b17dc962e8f13e4dd5612aab30d7e2032f7d91f10249c747d98655c960a257251564a94b0191bf48487dcd622494b58e85ac75114f89aa4b0924b1d4455611145b244fad4889112030343bee5e212a13247da12bf0feab0ab929f684a1e4625a495f669474b1142425927889ea3e9ac4525405f6871e296a7e2ead14992a3a7e8c3494649e3178892b0e21567195cb52305a98b1d3f93f370fe4f87f918ad2965a4ac4fcdd235ac961224652a84476564fca591aac23c7f4a94a11f1b45e8ac911b2831748e7a0ff2309f23e931b9693f45e4a126358ead602f3)
(br 119
(k 9 12 0x8bcb492c74325378d92ef31e6262a1262978e84bce51d8cb545f837b166e2d4bf25e3a27e6f51ca58c93923b1b78a8c2d6364755a23a8cad5ab031178a846e2a9f5a91b91856ad59245c8b93e97075a368f4fad42368f5a84ed3f1b06f47bae4ac98c92324615aeb8b9214fd143ae7613ea9bae2e91c95e3071e685a2e9188ca54a514679c548aa368b91b49e3249e46d55081bd178d86d2552d92ab45048ba8427e939be82958db557e4751741cf30a51759ea56831b1d611ea91079ea563646d1d41e4f2564846d1e49de66f0f34b9254b51d47937284976aa040de91a2daa24e8dc5d1ea523645d0b0db1d5691b2371d42de623b032772746daa931074bdd635606968a0c5c51cdc3e88f3c92d40d5e369f5ac04405928ca6e4ed0b92812e9f9da8f19276c98389aa842366949ad49da3646e2e85afc93a0621c9ed0636c956824e759aab4939359ba8446d274991712f27968a31fc93a5e6eb524e4de36285762172d4f5274bb25e709)
(br 131
(k 8 15 0x1934923675c94829e2af0b58093f46ceb92a7c538eb4f91b0b54fbae0a12547b0cf323646e4a9f7893b3ac61c6c3ad1b80a4a9f64d7c938579469f2967e8189da9c978a79fa7dd649d1b276f340c25e9dd2461a2e8ea4b3f47bad922033f057cfe031b1499d880a3d2529e7eeb828c345c909c49d92185a2e9529c4fde63ae2e27e9f9dc95e26f0619bdd630d5e3c4a31454451546677030af1cd5a12a26d126f1fa81324ce2d443b25471b4fcdc46c78c855f2313e13f84bcc789e6c34d878a02c33cd23459271e28c9172d4c39b8fd3c5194aa033f8585163a90b0c4f919415624663e4dd3b37c5dd6971234864e0ba37ac42e90237b0e7e464244c98cd24889174ec93cbe32950c3489e649d1b6491b8b858c5cc314678bcc3d986c99fc951e3cc42d2f5692179a1c254ea79b0d5e12f43892bad869124e81b254efb)
(k 9 14 0x2ec56a226ac0c6a8479bc51cdd6a2b440a8d92102d528e0b1b07d5d931496361194c61739445255190356bc44b49ecdc85a8cbb5a8bb4b9e2f308cb56062226ac652582bac7d9e21d60deeb9fc143ae7e3c64efb9287da54b11e2155f6875189ca7f19494939770108f1be729f9250df0193bedaaa7216445e63c452a0a91c24c37e879b0c798f3b1a1df614224b1b42cc378bf4618935a92b85c0480909202c35092530c92c450b7892546d2b24b0b0b68da1657e57015abcc21c43bf64621e5e28e164044abf586216fd09ad553d4a8c3a493b92c24a08a0a1693296570179bee4eaf26e27f250a392c5c28e2f1b22246d5b0b7890524e2ee2e45d461bc42e4f0956c9421c9330e8e28cad8bc6c21e5e8dc444267e30c8724c4ac5e36284951554d52556c264ed57d8eb0ad3569224e7f1b09f8d82053e4389535586284ad254df1ba48fb5de7f2f11d5689330ca30f64990ead8d8ab24c4751f2b928c38889724c3888dd0512ad236a111b7da1292a55ab272226a86f51a124442ed1e51c944a92e51b564e3ec5492b41414458e6ad10222d424ab544fa8e37178087721c518878dcdc8d9762ed3e558a1255871f12a4392624484ab556244a4a02a12029561c9dfabf))))
(br 119
(br 93
(k 8 12 0x4b64e6f5097e29d930123646e121455092ec915aa580c5c1931d4551b819154961228c45e36c980a7c4c64a14b255688e890a662b2f14a266628ac6e061ec4494a8ac6c44a2a52c9612e709f8c95a16a5fc545a94f1939e5eff2021f44cb14a18a8a14052e27ca51178a93e4043dc254aa10ad8492780a5e5a2362962f016484b85952ab44d692a1739352b449d2e529424d5134931452c94448e725d5a1bc81263355084c93e40a258b1d0a5928991024cd55421327f23c9f62c561ef3)
(k 9 15 0x48426e1f2514381a0f1d23a43e4b010e79a92e1cd4a2964a12b3d2428ed552583c243de0e354ad4961e496122428eab4878909f60f257883d9d6a312112e593d87d4d820d233ec94259fe91a14a545917059a2bfdd70712e2668325ca145927106eb7fb5632b1080a349351897568f722a116711664652c05aa3dc7309f23a4b73a468b1ee4bd3b43d3e24a7d0c938cc5ce9b83841c2cb5632ff10f929aa9308ea14678391d569196aa7dd6b510e7390111d84b9e36212a10e7848e78589191f85a548987c953223b1b404ff1062031b4966e4652573c2d4612392bc4ff23a91c044494a4b852c6dcf0925a808938e852cb6122d4e792c2d5a095a9c8b8cbfc928b58cc2c23649c66767fa163fe47016a82d69292a6d0b24a28cb52654243c85a4eb5216e762c548a9274b849d0b52a8485a5e5a12e8dd25258784b91252d253d22b2573c248a92e0ff8a94aa1216979685a9164da3445a864701798a38f147525267199da7c92bcc8ea4a8aa3278c2c22e32ff0d58c86a91b3d80a3a43cc592c8c94a1229453b542954f458c89cc2c62ca62a116a13149f08b569429914262a063a0d527e6b4ad549da3c52b164ae783abc46935439312027bbad3e0a13163a4c62a316131b11b3ac7b878eb2be161ee13254c8285ce4fc6c27e5e46e2f0101dd3f1975bfc96a7e1313163b3739e364544852da3bae4b0b5190f08b9665b0b155496171d09f13f2f8ec0446d2623ac5237354951242d2e1ee87a4e8dd6c46dce85cfc85d34f7095693128493a2aff24a236a1989312862a12eb5286330b11628cf62d4d649d0faa871988a2c6c8da9b190f67ba4e1ee371d0b31550c05aabf))
(br 129
(k 8 11 0x354fd133110ad2124cb16227ebfc8ca025289f9888eab50123a88a027b295aaf71aa5a91d2948e9fa88cc55a1314c93353d171162b9ca4a022226ac062e4546d43c8bc15190a1a4a7c56a32877f898a24c5222ad2321433d8a89aa2c4d9b662712228c850cf62a0df1543d1198a0c46e128c88926484a3aad15a4491d38b567e264ad1163795a4c94afd98d25cebb2025897640531455922ed324049523280aee22042a961f3108aa85fe27b150aa45cc5cebb7e827e334527a8ca9443cc93d91d325ce232908731be3a8523a7b4fad60e3fd0f224424879cf1d3dcfc888f13ee2e2229f8791d3f464c45cf312127ea22a523a88bac78837c756a64c1d5aa7)
(br 84
(k 9 14 0x125075afdfe7b815f2b46965f61d6ff23623cbf75bec8bbdd922acbf1d6c992a543fd0f7d898cd5ee25ce710e499cefb5792d25ceb07b27e6af70eb438879ee73cd4f6fb5fab40ab5ace48ba7ec9139519aaa17f850889cc52e285cec3093aae4aaf79c546a88ba8d071173dd1f61b569213f4adee30dd6a71ee4fe3ebf0a35fa264b0517e2ace73ec3ee1f410f7919f673a1ec321e15f0faaafd2a25d2311b4391b4fafd5a27c7d94eaf0879ed2a2bc9f36b0d420a1255cec3061cd4ff8791630c1ce6e73a7e362ac82b9cff48deebf1ce91836aacfb39d4a14f155095a27d2509327e4b4144abe56087a354e4b887a9c3fb9c3da5d2a0f6a725d42c30c34b9494690f55912126fb1f6e7568a72168b14940b0d42af24a46d0f47eb2116c32ae8e30cab21e8fa369f9a94d4de4622b5526e89cc616bf9fbf43fe0e4993e115494f707648455e6ff3dd561e6fb21e24df649d568f2b55e1278d88ac8dfa11653cbd927b07b91a4aab2168da7d7e43cf730c939ee878ad5a986a724624d237d9e643cfb22aab4795aaf2ae87a4e246c32ac9f2467b7e845a7d5a3fc92aac155165aa7d1ebf958a32b44fb0c88a4a2228d22292a7d4656afe2f01)
(br 79
(br 139
(k 8 13 0x879ef2b0ad73a2c6a8f14160e5abac43cf73ad32264f36288123675a169ba144169285a6e99355422370f192eb478788a1829114961eeb53b0c495162254628c98c6d25445e227a8ca2dfe25c354ad99a2c22e669fa8c28e7e2be8f8a8d52b4514e68528e631b809354944bc444c4d64c516d510198c6deebf06ac660a355fe4c5e646cf31058d90979909415aa891fe3c50979b1692112d553862912f3064d6d12528478de7d75c164a454a510aa110a2254a87222928895191d5152542b2602bb)
(k 9 16 0x1317e8fd9b90914262c145692a4dd42fd73c6c78844c94e782949176bf1cf3315e5dc9450b0dfb1f1250c38c88f3164a264c3496631b789372368fd2430d3630cad559768dcc498c95fa136af12aa48ad284c59b836b16624de4aab0893169292aede623c23e47a564af175c3c3147397efd8d8558f68d9d74923731878e7324f11694dd2d5f91f2be9bcf53164ab45587b5f9e2c5889413c43d89522462bc4792d5364fd31559d70f0892958b05928bf3145f98630dd662861afe368524a8fa5e8da3e32f70999ce9ba8473a6ec58a88aaacbb3ae3e4443ad4e2eceba089584b5632ff029aa1a4a62fd2325a987010e7378d850c15d6415113cc5fbf4eb8f84de23334fc2fe22eb7f892bc4a4a4afd0a15796a4457f0124a213494c5257e8af80864aec4065eb575862c44d53f47ec06ce771254c95a355117f857b5450ab60207350abcab7ecdc4fd6392839cbd11808c30c31cec72f7e826a79a9c45d613980a32d544444a92fd7fa9e1e43c62c4457a22f3062cce22ff1aa1f6364551b50853cf64cc458a4fe4b0526242c39c6d7e22453a857622aa114aad24a8957bf5ce1cf1d1cf1905a9932f232ff3d8ff75c3c879ce4c8a114241ab54aaf1fa79a4a6a8c980901988ff3daac3ace78d862cfc893ae4a24b051378ec0444c25aa20b474d4ff7eafdef2b20e8c85dc951222a83a658a43c4158707758e71131f3148f9cf0b061c6d0a1f45d95e891763ecc5324c52556c3c628953145aa4aad578979370f1ce8b28eeb53c1de22ec5da2424b0f55892c1d0f22a83b9d5e9521e3c60ead7982eceb53b5483a2425c9ba32a33ad5628d110f6d55f88aa0ea3156993555e9509fcdd2d9e94d41eaaad14617e87a65760bb82a662283b15ff21))
(br 74
(k 9 13 0x878f13f49fa2dce355253f4648f62328b52a3deeab08f879ee212ff3dd0f56875a4cab212ad5a8808737ec3ceb61a9c2472584a2a0f649c6cd511a4989ad54f6fd50839d16991ee445ce7b29a1fc8b9fa4d5a132399d6c322a9326a918eb53622465fe12584bdceb9d9093fc7fa4e48cff87bf6aa7b5388aa46535fe6722c2768f48e4a7e9253f4f6f755afc738fd3ecf339d26425197f847eaefd1fa80c3cf71257ea7e39e1e264d57b9b646425190f3498f14cc945f91a424fb49bf51218624a67559cefd11173bce2a3c50f126fb0c22baac4d53d88a4ae71f6789422aa929dcf3558753cdce9909ea4a657d90b78925445cead2323fcf79189387887bf4f3212f75591973b554aaf04bbcdce354a4bcc2aaa4bcd2eff21e6a9e63ce2ae7558f119275c1c83907444ad1f592ff0c92b5fe146c98392f30e1efb5381ee5e4fd564fe16f11468890f116ad28daaff1324454e1d7115592f49d3f39d46116871ff7b1273d91175aad5afb5f91943c21c99a2a4b0709ea33155195a2aa8b42e0e12e83c65aaff1075189fa472b13f41e4b0f4c90742cff083d56f68724d5afb21e24dce0d573cf48792573d0c7f915878c33560f552c885a0ef18f9232aa9739c51865234ee495ce4f45599cad4bcfc5553f39cc30fe8d9ea4b077dbcd5f21256459070e6a57d883a3475a4d6a07179a5c21f15799f680a3c2249741df624b0f3ed0775a9d8624c3ed5a8b1aa4955a1f73549546890e6264d52b5172310e2b4a3888fb405aa970a380c557f17)
(k 8 13 0x10514efb23618b1b82857a25e625e2fcaf8d9e62ecf33264b3f7db9c18a975a8e724673ac54e28a46c64893144bc99788997dab55f0705f94f2f0b153c1c16433976419f54ed58c93d20f551d64b94e5560efb56bfc3cd073152e46cfb41c9724aeb478e728c80a3c52b144b87dcf484a0b4973a85760732ed018d94912f016aa844951245602a35f8e70e29728473840c1d014ba3c839e6262e725d1eb1044c719ea02975686aa2515202974783cd4ac5132525e6a12127dab5cebb0e21ab01529266483fd1a3ed4ad55d875a8451a0e285aa59245622d4475eec93c424c877bb9ca28f74fceb92a6a2c642fb56a9c8087db15321194051ad5539151054c9151f73138843a16031b22a48a3a2366f80b55422031509649526895186abfc1ab09475322371d49bdc42e3a4468a132f74fe4af1125379264cd0f0156afd1717))))))))
(br 126
(br 99
(br 74
(k 9 16 0x10b47c4d63eb325e85c1c05721cce37ac459a6445b0e7219e132310b4bd2327ec39c8930bf2cd3323a0c544ec69cbc95c167241d0f456522729ac4c234f1799263c4bf43cf72b4592b23e95897304959eeab0f256e703dc7e6a4ae730561ae48394a43e562a6363c4d325f0f1863d94a30e27059c82953e738c161cac1cec12a45fc9e82415871b1053d93e43c4b9670561c7c2965e46d27a0987139a8a0c6ca0c2c294a1458f35388d20ea161c3e5220a39cad1f2162fce79ac9e13490fa5391b127a0c2d7e4bd1f46d131294ae830b699130b1a0c2de224f4106d1ec45a965f3912b53852cbd1646cd747ca161cd61ef5216186848e72fe830b9390b2170f34c85afc8ab9e5645442c8b30d430f08dacd0e4f8f6bf1418ab9e5e30c5487b529648aa827d2aa3c897b9cd32fe82b30a7a2e5e12737a6487a088b7384cd061607757a6586a191c0430c9f5c849d047b30d5220e5be4741589271364fae4608f6a53c8a0b049f0b5ab67b87cbc5890f46d0e40458c3cf72312659a1e919150f723aa891aa51549e830b5f841d664391541d274104dc3d0f2f080ace4641d0f979ec499324ac2bd2fa0b5d0f52c2c9f1534fcfa59887b053f0de3dc8ca9c1eaab169846d0ba3a5687abc42e82aaa8c87a02114f22b30f42eaab91013ceb221f5d10facc9cf242d2b404478fb0fa0a941cc9fc9e82b1739230a597bcc03dd06863ea965e0b616e7e7b14345c8d630f09f97c1c24d5243cd73cd4a3cc21d172358c4de223eb11627b0d31bd624e5862a48793faa93f9cac4f723186859392c4a9a989327c6f9fc1c91a161cef742e5624cc36bacc8588fa387d216932167b39e5647c499ce85a3e1e1bd3e4bc979ec9f2730b6ba960b25)
(br 122
(k 8 13 0x44d0b1134769eae9f489a9c5d91b27f133e89397713a09132168dacd86202a49870b13f61c4d2f2d029d631d81858d04c38589723416f3f8ea2aa12c492a5aa91414967e969165da9626f116e0fa53a3b2f819258f92f496360a5928a1a0ade261426091352d0425f2b27c5265ed752c9616d326a8d93e46e5e4bc1bc7d50963411532585afc538a14c54345a3626cbb46c17f1d458bf2c64b534f83ea6c8a98252a2c8d889454a5458b9295369f16254847c94b9528529e48d539ee5e2c4274a5979825f9634115230562575492932f2c54b258588f1f43d8b94594f2f0a129516295771312514b31aeac5e625c7ba26a10a1979358989b1edeea9097456267b89b4547b97ae4c10a79fa6a4b982256a798ac5870f)
(br 146
(k 8 13 0x246a3a0af72c6f111b4393ebf0f15492f7c87c9e47cc14e2b11362fcd3aa8498f6a721e9b13f41da6a33c8a326c36c4de227e7b2930782ae44d6de5664e2e6ba43cd727c53885cad666b9475d9bc4f8b335cdeb98284c48f87cbc5dc4c54487d765e5844fc1d23272a8c3e0a17687246978f97996e267d05dc8e262ecd727e0a0d787d4443cb74997ae5e216495a168f2cc85859204b6404aeaed3620a7bcac85a5ef3212bb405667d13e7987f5d91b42d464250f7b879977151770f97a24526161763da1c9b87887d653923f4982ae5ce12f2ccad0f27c4e67ea989f35d2b54cda42d0f3c46b8b32cc16ba27c83a1689b5df27d07b47c4bea2acaba7d879531ec43cbc216930b6bae5a6a5)
(br 128
(k 7 11 0x3dc7bb9c4cafc28d1653ae425c9f45889aecbf4c8f327d4ea112324ea32461e61e475cf2f04da5cd35b87554c4eaa3dc858c38ed24a9a292f2071d49c7bc8c61c4c9791612ec34d9133de570f9aa7442e260bb4fcfb139191342c44ca4c6e5e85cdc7b94109932cd65f23509131eea11e61e1ef2b047994a18a8f7878fb4f0479372f3de1e4bca38ad04938f791c25cea5)
(br 92
(k 8 12 0x10f2469cc4d1d131476aa8521eb0a7243e521a71b1763dc3e62a52261e269cbd0e3c54624d235fc549da5e95a3a96849cae730521e4f90744e5e4542962695bc5e6294b1067215626f14a7b21e461e72b48c25f318a897cc50a1e61f65f3152c3c4c62a48d2f428989f54b13aea2c2fe1e045a250a52c4c1ed1d82ced2620b1d17f1507b97c3d3e226f12263d9770f799351053da943cc4c61e7b958f32235522687cc6ba8d91a9ca4889d54ca48d0f4bd138a93f25749828a90a9919cf452467387925e25e266587cd425e6a48d2b47d524bc59cae93054e9154c5551354fe26970bb8f87b9b50737a8412f131e4a19a92f26ab111713aac3c9591b3de62e716222c7b41e5e1b49789bc4516569f9074ae7243d1309b3d92f1f9a897c1c97a4c150ac3)
(k 9 13 0xb34c8f327d4e2ccde34d6e9d11f738a3152f72f8999b85dbc4d343e2644d4ea5089a742c85f9a70b44df2b121e2fe265b846c4c96afe46a9aa8216bf43d1a5baa62a34c8da16e71ef0f22a4fe1687d6c8790f8acdc176f134d0fae92b2ec91c3e83130f38992f07b2cac61ea7529f44250e4256e41c8dbdc87c4c44d1f4aea7056187c91d83d145491b44d1f7c8f12a60f05468bf29c899a687a0a5fa6425e8ec4d3587897c4d1b47d2b82b0d0a11b47c769922ca71032ee364263f0512d5bc4d4a1867516243d87350c38d86f30e164ae4628cbf22642d7e938aa34264c38da164bc53bdcbf918b78a85d9135fa645893ea7246878a8c3e26c39aa144585b9f446d0e7ba666e176b722c9989858c3c49c4d4ea59893729cb121629e46bf11583883a9d3791c141bd76096a730d53131764551361895c154e8f11f44c2ee266f22a5dc8df29921681a0e41e4e27e699d47c9be26116930b26f8aa8c42e4e58861d24a918735978b1186a9026e46c33aade26153072468facc9782a7447d234ddf24c90b41c44cac5897f23458f94bc4d63e95a47056190730cf30bb379872353858bcc4c8bf45a1c5d8bb22d7e6f2dc16e7e27e45c8ca222d2ec389a16aaa1))))))
(br 124
(br 95
(k 8 14 0x899f55331123849494de3652616213232131f1530b1a65dc4eaa1237b9098d9cc53aa44263e91a26bb8284ccdd132467fa9c24ebb9188b14ebb7fcf62aa1049e168d91b5dcc5322168d916912369f22b2b50b5422b2b9184ba6b3f89a3e4ad0b0d793c4d1f11f28c8493261916a1a38e724ec39593f1ba4884c9c7b9571f48c69a8e2848b2adaf1322644d528a9151ff0993cae7a18655c7d0b2268fa17552262c439d4658952758d8a949e174712630cab548f1555632b27c2ae2685b5e4a950e78da1689884c8c84c7d0b06ba168b9fc4eaa46ca09235551b094a8071286d33d1ff2b9393791c247b88b2ae7e2ec5d946ab93c4c1332739e8284c6e6a47c3696ea394373c9d2306b88b43aeeae16ea91aef19fa4f130a4cb54193c2c7396e2a67e39d164f94739d4642c595264ab9ca0a8e54966b793c6e4aad)
(k 9 15 0x46c95c946ba7412b89a36a59884f8a0c4daea5929f42274925689d5444e56a725689913989f50a46d1352a84236d34491320c9f048d26364fc7789d042069b4ad1b9b8918989f47d067d20a8a92b89a9d42d52566b92b10b8ab5da629c4cc93bce2a92abc49e12424116af266a7798a7147330ba52d05af159e92b2cc958acc56aaaf35e4ae7252929137b90946d15739137f91509383a2685a2b256bb4d2a2162942ca5452a9c839eeb391a5c47d137f88f0cab37baac91a3a4751f4b84d4f7a48a08cb352967b094964e1471d81b9d5ac1039e3689a4aa9099b9e3648cf134e26227270f14156f1f25e47e0ae792a951227ae73fc8fd543fcd710622c6f38b9ca79ec547f8ff6bc4ca49ae46ca4c7dcf050ff39d62555491a6a7978a4c7e0a3fe268511b29e5e2131f82884c7c2e85bc7e5a8320aa79ea26a55091324af125a2bca791c9c43899425255bc7c3c63e116f189b5c14b3d9691391bfc4be3a2c53147d258d8b124e8fa86589472523f3d84b9d5abb058c94fa23ef726b132468fa273d23647ea648c6bc7e7b0520e73898c1cd748e2641c5dc7c8fd260a48d057ba1414982abe3e4160e4b50515e9cc8deed55091349c89bdc2af1f57897142af83907495ef2310e42d2e4952313f1b839ae26b1f46c92c8def0506ba4b278492b8a92712f333de3e27b2315f25839498db9d2ac3))
(br 129
(k 9 16 0x9b1368137a84224de3e8898b20ee83c6e926f50d047a8a54495a23b3b2272b26236c6cfa4ad370ee4790655c4c43a0b4910e20627014c87d27e97cacab53b4c27c4b93f3f559ae39c82adc7393d0973dc153e46d4699b5c23e7b4bb4cfa053e1f3125da6ff1fe4fb5d162228ebc50f256e70ff4dd0f27ee795c1487a765b91d738b721e5ed35390f27c97a9c4bd668db9c46dce26b1b4fb5df6b9098a268b20a89a9c2b43ee9298a950f2f08d97a0a58a7e1e6b897a3ef10a4cbd1f50c142b4a107d5295aa797a3ed35b93d0ce45953131ea1f6620a743cc4b126a8a95798c4d170f099c7d15508a722695a2d730505ccc65e2c63e4541f68245cc626d37f92720225f014f62220b494f636a520a9390197a3ab311ba28651d446d0e58cd55a28c3691b54cbcb142829d1b2f43c2f9731b52cc41527d08d2a65e51a9e6211aa19e94f0ce8728c33832a948d285172f80c55cebb1ea8f8ad0ad89d05fe22a8f856cc626ff1137a8891069ba267da0adc9b8b79e8a0bfcb7898ff42d2ad716e8385dade5ea76984c50eff025e589f48d98a1c89a5dfebb0892e4ad4b87ac4d1eab09585b5c4592a44d560fb41254b17f87d14a4a9e65ea78782c52f87a9cd77d82ba5953a94890d5262a53e9f607988a954eb92924451daa84451b45cc54a10e4791653cbd3d9aab48591b4554626b11257155989ec451553a55cec1)
(br 89
(br 159
(k 8 15 0x2ac3ea0b1b0fa80a5c82a8c406468fa0e0fa4cb5e36d323a808b712e9f39c8b29c2ad1634cab39d2b256b8d325ce722ca70b141437a8dcefb6aae4558a3738d769891b9c4ac2eba2547b994579bc5784a9bc37c2d46e70ad7baae4e0755b9aed3085a5645a4d2ae78a8fb47d2341c39de7151ef1d25a2c63a12ae779c2d2ec11ae7b85b8af25ce23dc579ae5b92f05a492353a84474ca9a88e99c4ba7c8db5e0ab93d53a41c7dcbc5792e25d73056a8539ef2314e4b897839eefb097839237b91b25daf0508ac9d1f48d2e45516e74ab0c8d91b8ea169291d2c412c4b9f6627a86d80a6430c8b2c88dc766a49e921f72780a85aa4d44d5cf274544158673c7c35e5f1b2aa24f499592780c2c3d8a945656116992ae03234a92711f49dce91c2424c93a44a95bc6c498de15278a2ca37392e1466f93c2d5abf)
(k 9 15 0x1ef1d1a69d861c14f734e3b071371af2f69c2c3ee0e1eeab1e6fb15a5052a9e9eee72fe1230497b5c2b49560b9c195ce4b89528cde3ee5eaf0a0c252a56afe17271a649c61bdcd37d84acee12057becf139d2a5fc9c5fb4e1630cf7172d30e752aee0b1f0b735cde61a6e35cbb0956b9766f82837b5cc3788f31ef2f7d8255058589997b5c51a0a2665eb7699272646ba4e950959b8282d74a95a6f93c2c10549dae952b4df2f1424bd5ab75fc6c22ae73ee5e1762ed1d2bd2f69b9e4613e56cdc08b5092aa4a634130e5ed78d830d431b10e2aa9561bec78956d708f12a56abe1230c57c267a3ee5ee70ad7d92f30e36bf938bb34c4aafc8dc942b57e5d9a6fb0fb2fc82b5e36c38f8d315ae713e24eab07b93b9c4593255c8d5abf14e6b9ea0ff238091f17f1b48d2ac37bcd48f8f127a1866ac565ee72feae09f5fc7c82b5c3ec998f8bfabb9d7620ab71e230e0ad70a95b8d72de5ebf8d8b70674f96f2f17e4256f1f21213f2f8d8bf4be16d712a9ea5e82b9da62bc6b87db0d5e2856e73cf473ac430ce79a84d532ad256222b56ebf93873b0441439c256ed30b78ea6a26646213234aafdef2b))
(br 84
(br 159
(k 9 13 0xa71562ad16414e748c499133dc3d4e3dca77d850cdc4f96ef143ce712646d3efb21e4547bc3d1399885929f6ab6bae43edae44d2e0ca46c3d4e35c3d8fe3edee4550f21ef5468b6a701ee465bc4dea973e843e5e7b89739cb782d2443e0a7ba9c5389d29cd712eb727c4d424bc3cd2e6b8a725e1f130e79593e0fa3f8f6a70fa9787c144c4f54961e24b0f82bdd7202d9ee1ea71f6246778fa1e3ee0eaf21ed715e4588d16cfe2ce7da3e7f3db9c47e1e226f343d233d93d23f492ea5d2ac313e6191b47dce10f7a92ab197822d1ae78592b4050f21e82aac87887d665ec322ae7094a569298a030b2e88da7c23e953690f44d0aab11689a36c3051becc39689710aa322e630ba391b4050f39c35e369f10f3b90f3d90f44c87a2ad742aac116d70a73d9170f27d0ac39a873a2c25a26254b9a68aaa54b98595514e5cc3dea1f6488fb2f8968d809ec4ae9a8581ec8b3ec3deac31424a8774961e2e4a0a4a7da54ce22a8d21602ab9191f26e7ac4c4c89f35cfa1f4f60f64fa158651c6d6ebf)
(k 9 13 0x677d9170f2bc7d9ce22e1ea713e558f19294e15697c3d164cd0f13f1b7db5c7d8993ee3e21d2d46c588ad43abe1e27c991428b142a77f88708b42aadae22c438fb5cb54196023ed72a5116ad73aec5891b12e8b4387bc048d9170f3d899c552322a36912af3dc8aa2687a468b55855c3cfb22655e46224979ee1e8b0d75593e2ad0191bdc22d0e7393f1b4291b22693a1e8d9ef23116ff17643df68d891a144b851919d5168712f87a369f56afc8a8509ee1e39d0f458b91136ba8435d164fafe3643ca17b8b91ee87a85aa21e35e26652363dc6ba6ca787bd46b8877383dc7c1962682c3d2eb922635e3625e3e14e7b2269787a853a236539ef0f092bde72808af46c8b87c8c57901739af15045c3daa23e919170f3dcf6974ab0c538f72dcaf15e225eea71ee4695e4f96e22cf755b5d721ae5bc7cff1ce2be1e1425cb9e372f1ae43d2d7f96f131eab11fe17250bfd4e2856e14ab973c157610548d42b71f6d723658a0a46d2ae709573913255ae1310979746750cd4f69d53c3c46a2a4bd05508e748d2aaf61853ae480972851f43fc53a2e1e8d8ff7ba547f94d88895116855593e46cf75ba24889112dcea46e8a3fc9f9a90f21e8b0c39ac6cf742cc445a3630d2a1af0f1864f51aaf0e761c6e221321ed871b5bc54968992b5255782bc8b33d5c57a9e1e415257bc8d7f2b))
(k 9 17 0xd322c0f66f428851394d543879ec7f99d16d708d5686b9bcfb339236aabc3dd1143df6455ce24ce7698f743c6ba4e0e667378f749d26fb1355050b15758e7b1139935505119382ecf62ae757b0428460a4e1e22b3f0853da2b0f55843d628b1fdce09d508fe1093d9ce468a9830f53873c9c43e0243dab2314e73c547d92787911455cec157b0c39d162bd861174724e7890a8f55887a372942c42c15263c485a1485a4c35cf729ce60979870f9a9fea14150a2851193d34f608b55ae4558ea9a91146ab5120fe1dca745c3c1726145bdcababcd31572ac3ba2c534f6a78788b142ab24a7b7b9a6851a610592ac47b7b8539ee1e73918e71ee57a347fa36b12467f8ff89933888d385d74859fe42caacd5110e657d0527276088b0e745b0c930e74993261abc9198673a9c478f6338e74594319c8f57aae2abf1ce2ac98a2e1e14f0f7d8ff2671f3ec3c5f71b6b8fb43c8094e9d0fb4ba5443e2a4ba8412e9d2561eb961850a147394e39d1225cfb43c8fa36e75c91b43d1f50a95764948abfc9288597850a14ad4584550e619fe8555850a15770f0b94b87f986f7559771f0ad28e9fc9498cbe1e3dc1cd0a4ab4cbb0c31cd2a5ca5e3efb1722c4a4a6ea1428855686bcfd154ac6d7e112e72362368eb9deea122a224a19791b58a0a47deed321e7b887a0b1557878c6d151f72f25422e3657c14f76bae4415424a90f5c91f21f2f9890f1425cc162ac30b9295ce16e5294ea111a52ae60a4c4a558aec2e60a0b98fa1e7faedaa4ccd346d35143014284061e8da22854a8d32168b24a525018ea146991b43d0b45bc67e0ad3a90f445aa78a2c1f4b111ab96aaec3e9622dcff20253cd54212f87a17554d55a859884596e43d1b9aa846b976b98aafe569f))))))
(br 86
(br 122
(br 139
(k 9 16 0x7893f7da2c9fa068db24448fb529f26091b3fc46d4a60bed92a31ee22ca30e645cbc43d16f3648c925d0f40c6ba542c48787a2c908504de9592bed82a709f5a9e2504873552e2d4fb60881a369524e81cbc25a8da253ea302565efb438fb4fbdd92b30d52ccf9938f14c521819233c4c97b92d2d4f11ee97b2636b726623c1f68f599f35193a1e06f7c88f598fb39c9d0f1f259a8c3e4b3b5a5e5a0da7c87da4cb7599fc3f8faa1a5c598a9214974fa8e7e25d270a393c2c1cc9758893c9526fb60891cec27e862cc9f92bedee28235c4b7d89f25e279bc972a65b3f1824b858b065a356473324650d257dbdc4c4be0e73512643a14da17d522428e96b9ad0d2f0f16b8796623e7e21d0b2c68697bc51621c9f11e9fa4c24d2a11f2d7c84990e9159c9c09e9f9889159bc417e62919667caa636bf14a3cc8325c4bad43f92e37bc4539433ccff4ba34789065052d4bade421bc4ba4625e5af324678a5ab78988d12f2d14381a36fb15225c96a35170f23e87a8246d1af1438ef0c147879bfc874ba2cb358845a5c96be41fc6f9f86f458b33e636991f259916b11f249d662cc8b6aa8643c47d0447cb582304b325af98da1d7ebb)
(br 129
(k 8 11 0xd343c979ee272ab34ca789cd4878f74bcb78f8b73de373125e3e8f75a9f6324d72d6162dcfb8d869bfc34d2e7b96e53a945bbe6272906b96ef117660c3d621de971dea72720979ccfddeb789827d92a71927896ab7978b7272ab0b3a78b5a49eca794d5a836aac9f0dab7b4b4c5744f9b5924c56ef17bc746b94e5b8d72dd8a2dcff5d8d73bca0add663fcb53edf210f5394177aac9315550556698935abfd8321)
(k 9 15 0x97c9d7e17e6d266214979fa7c92acdee0b597adc21cb764bbc23a91acd92f70b39f848e4ab37793126f250bb37cb5f2bf8dc044fd2b24ef9978a9153277f8d30649a72f59c9c6489569c6dae1af1b49c4592e24c478af4c92a6f9391b193290f64fcb5533f27e8d8a6a4b530a3379273f246a094996ace4ef95f91d17e504b5495472d10e494bf9bc6ddf0b156918ab34c4b9a65f9f45f8f34bd55fe09723da6f729c60afd2a192972ec7fa9c698d3908d34852d1a7259fadc91829e5e7b1253dade7ebf5484e576ff13f5d8ab25ca0aee4e2d636b70505ff575d9354964e8dafdf21472727292bdc3dc3ea2d92a71ee3c4c92d636b724e9993f4cd16247214a52d12f4111612ea310e4ba2cb3553e93524e22e5f2d46d4255c45cbc5bc6d8abf25a55d3949d2d5585052f2d7993f236f114a9f830d052f2d5baeddf1318256cc1172aba38bf17e60a1e5e1829729de654ca98b93068254c5cd04b53dce498b54f31825fcbdfe21ca198255a5c43abc3d95654d0ebf0f64bd1a2366221c7b1e68d3ea9e4618224d72af091cd59260a9c2bd721aea1c8d7e164b51fefb60c852a494b124a4e5fef71564b98a1f6954bc538a77dbdd923dca72ad1b3ec5593197a2c5ad437da5d7f3518a3fd2e3fcc525e7fafe6234cbf9fc853e24c90bfd2324a4594e69ae497897a7da60f73553b240f6a7898ff4d50ebb2169187b3fe421f68d916872367f89910e8b29e5e7b1168d9257da7e6abf54845a42c5304649821921f5827b9192179a9c4588b11ef76488b3dc91c858a22643a4f2548582ab1258993512f4124ab114e0df414d52f2179aec4f9562ae6a2832d496162ac1ee8ba1943929ed1b91afddf0f)))
(br 142
(br 79
(k 8 15 0x1cf1b25c8dc0464bacf93c410657c45d3ce2c573c0c5b96a7890364cbc1d7418b8f16b8c983851daf032067cc5c81993071d70f27c848082d606d75c8839f242ddeb52ad8a206e721281a031720690c1d92a317269ac4738b521e9693f5a8891569773b55724c52b24a7b142eb14924b01309254288fa634d09ba4a632f81ad5a60f92cde683c251109784cb455c3c4f52b81a22e7628818e78bd241fc8b25c89b593946dce4f5399f9312acd4978e799a2e2635f4de0245e92852062026b22cb32027b3ae5e1cf2b2027b8d83d9d73f83ad44589e22283cec8b222abb6a5629241e7f5f39cf6c564bdc2568b7b88fa1eeb1178dc0451d16f71ee8dbe4e646d0f2370107b8887b8dbdc5551f43e1243deeeb4290143c6abdc4463e87bac1d6ef88c2d2e49498c2c54e4b0f0eb3aa4a42c45e2bf)
(br 89
(k 8 14 0x2766f2bc79b5c5d86f8187cc9d034fcfa40d234ac4ad273f45b9c3e52e34cf11a69fa2e84a5cfeb7081b9c81b4d323ad0108b73c0d92324d35bcbc648c92d5ae34c34cf14e9fc8b8eb83a5d6e24d5e2ac24cab48d8a3556e970fe3152ec977c847381167137b9d92a31ae5bac407f9ba4d6a39c478feab08bd2450c068a2464ab76985bb9c4792d3faad8a22e73d25010e74595646d2623c974ccd4478b72ad2ec512e1f51eb564bdcaea4a24b271271b7c822265aa8935abc61639d6324b2746c888e748e4af716eeb23624c7b2ae4eef84848adc971cebb06f8d8b5978c92d54192c9e02bf)
(br 119
(k 8 14 0x16297116ab1d680889a42b5818b52852d7badc739260975ac84818b5758eb4bc4c1ed2ef75b8972dc879d6818714452f1324e4ba8c3f92e45bdd56c507d50d559089d25d032068b8987b12f3da2dee554c550c40d4e4452f131163148f88bdd5605ad2607130857592e1474bc9f5581c844f445d0b492cbdd6ec90f97384bc5c4ba1ef321e2d5e69918aab0b581897969e2b79084bbcc8892d79aac78ade26518f10f34bc3d62bb1564be024fd277c9271435da2493be48ba5ceb84885b9c8b8fa1aa42d25423dd8a8903990a7b7bc8c3dcf651d4355bac8ba5c3ac78cfe5e292e78dbe516494126858587349c5ba169784d0c979431271b0738da4f2fa4a84da444f928b0950425e1649c85a5c5596eeb849f355045d16227c8739ec499cc5ba5e133d1f2878978584b90a398ab93d0c49ce74996f1b84d24b2bf)
(k 9 13 0x937b9ae73842b252ed31cebb0c91927f23dee304354fe47ad5ceab0e7324f1428a4b9daa4840bed3988d5a4bdc4bd3fa4c4d6ab7029cd72fe630f78897a9cd7798918a787bce0e1ae93256314bf89a1eab21ef327e89c8dee355071ce126f36ba8c34c5a9830f498f764a9c79a02bb15d92a36214bb25e0216b3121e36c95e2bf8b91341c1274787a5e24e2ea719224c47aada6f721649b5c97a0e4bd7625ebb226ab628a7ce51b14ef728c1ed4f2f6483a8715acc52f0ab5acf4538974692655c4d82e781a2c9183dd0749abd6a28c57a35ce1ee8193340e26e75581fd424bd6a3ad2eb72bc41d5e3acaf25d6f232062bcb79785bc0e267bb9d8a25eaf11778a46d708525b1f588af4fe423c44cad65e1e325226b536adc38932468da235162448516e2ea642ea365e51b9d7624b271e2126f192c4c47d27a191f48d2792c245da4e49e86116f12bb2792c5c22ebb4c8b55b9171258bc9cf149849c5ce745c6d7ef9))))
(br 146
(br 124
(k 9 15 0x44cf724e7f08f54ad445842bbdd651941939ee35c41c834f8a0c9d2641d2743abdf62bc57c9d1b3ddce13ef70f74fa8c49e5e899ee995a889bbc37abc3be26a30f74fcde28e2e9f16e5187b9be0e3dc3fade268978b147b917538f7578499278ba9c93946d710749d26af7d9333dcb324e2368783abc2771744e722ce4ea373821d137594628d1393bbc9392789b9c9192714d2cad612f755b048f9ae44dde44cab29c44d32b75a8b716eef07b2ae7e45b5c258de5282d8df2f4856e35d2f43887588871bd4717788a521caf06f8bb5df60979466f528519226f588ac9462b2b6cbd4b2d46d0f171461226f5892715350d671f43c25cebb023d7612c9f24cb11f66f45bc62e2465596eeb12624d162acb724ce2f189947177410f74996ef11467b9771715f0b908589464edee11eb15dc5d0b96848c8c8f9f63ee4673276a3a4648dcebb8488b9cebb23ea90b19be2ef11262a4734fa8c28e878b9cefb8d91742c3192f39cf6558552126550484ac72d4381d48947acc2c4aa5aa54df591415585aa55cf350c61768f2445da64de2365791b399175dd04f11175d86315eb347cb50f4715e504f11e2d71e257bed2a1e27f236af59885cdcda0e67515e3fa64a6a82426c2695aa4c29d124c909212b3488995a91754ade4ebf)
(br 120
(k 8 13 0x14ad70c9449d62554aa706f2c48724cda12643d044592222c734aac566bf17e51da62fcd39f89fb4d1228c3fb4d66325d6314c934d4a9f0b18b86bae46bafd2a1ed52315df130699d72f18a5b97e276a54f966f78b9de29cbf2bcb71ee9f09f7b9df4d11f3d8f734d3eb322eeb90c44246ab4a92f4587b8873dd56ef1ee9f62877aac8991307b3ec85161ed5248d3f4aa9c5362297a7d922c46bc844850ea922658bbd763bc9f13f470c927e75a54a93d87310e8b19288bad3f2f036a4e7e27e63175fc3c51923698b92dc97b24799627bace7e2a659adc9f1f664bcc324b7548d345856d6b3ecdec53253f2f908a314e5b9214fbac4f8e727d4658c6c2cdae3ed4e5bb4e2e07d4da9c4a8feb309f90b15df07)
(br 128
(k 8 12 0x29cbb05d90b3136afc39d6a648325123dd273d9d6fb5f864a9c192897dafe2e952825b8f75a84a9eeb5698a32d49abac43e6a8b9cc855f95d10f9a91b8b9cc51875bed7e4aa15929f192324bb3e82152ac947bbc4bd6e28c5b8b54fbdda645d0721e21e7b9f8eb5bcbca3649171d68f22e43e6b3111221e8dc5d0e22443992eb4f887a4f354fcf6fb5faa425e5190ee75d8b713e73a54a313ef7698e74bca322e839de7316e46ddea90a94392a39d4727649351ee96a135d1de9aa2e731ce8baec648f646d0e46d6ea90fb4acbb8ba360f6a90f6b54c89aa1c9aa4d5e0df17283472133536c9d7eb3)
(k 9 14 0x5ba2ed332449d0f559272edce49d0f64bcc4f873c7d2f17f2b9989509f64cbcbb8a8bae6a8bafe1e13e5fc5e5a4bc649570f20e60b5c8f8759668797a2ebf1762ed0e43d26af0ab628eb5f9a620f0f20e8bbac44b4d929f90bec4f8699565fa2c699f6b305fdae5a9f9085f9a69f16e39d665f9945f8bf4f8bf59cb62ef718a5d887b0428cc2939772d18af7559277388512da3bac246b332a5af75f85397f0f0bfa3a0eeb64bbc0a78795e5fbae8e35e16798d312685bece70c122485baeaabf1f6859e649e56b50f6858d714f07799d635c75afe56c94a83dd562947bcfd077db141b4897d92d75afc26aa6bedee27efb3dcf683887cd5d6b521e9fa0e5285fc3d0775b253e2d46b89528e4ec91275db9c27d0b8fa0eeb10e42e4e4860e2edce27ee710b2c4e79da8e51ce79ac9d7efb12da39e65bd5d919234d55d26b2773bdd662ec3f94662832a152731453aee1e294c12ee5aab15e599275188b28d56166b15db9c49d66759761ee8560ad42156a42d3b5365a534c121648baeaa2ab4d2244fa16eb10ec11b4fa30485bad8a0b19d93b73c9c75c2d66bf0fe39d1614b0f21e85baeba3ac7b27d0b398b744c609d6bf4287b182bf27673accab93b25df09))))
(br 106
(k 9 16 0x8dbbd031521ce9aa42ff25a4f66af74fa07331ee7f95587a463dd5625da624281bdc9ca064bbbd8a242ff5d899a42ff246908712266af75fa2c39c43d2145afdfe4d5ee43cb72fddea70f75f91f699033ddce2ecbf468bb39cd32fe6a1eebf13ed339c5d89192ef75f8bf2a49f69a367a1314fafc2cadc17e599893d75bfe5b170f734d2d8b8eb4be6a818b3628ff25ee708da5b3d8ba1d7621c449354ba7c4ba548dacd7efb1497b9fe838bb12ebf8b92b0aac8e56ff3ed2a45c75cac22ea325af72fd8a611a65f9cc4d52d8b81c65b490eb30d5642974f9071379ab14bb16a23ed34de9aaaade062d4ab34cf33ec91a3e9aa5ae71ce2556193afd67090ef91869adcbf8d834cbb12ebf8ba2c34cbf8d8b712ebf8ba7c9791b223275facc7d8b35fa568a21cbf0e7818b910ebb2fe2e8b0bf34c5292ef740e2e3ecd32fe369f22e0fe4790f17938d32fc38d2636b30b35fa567a43d1744c4592a44cdb4108b9ce6b21d160f643b9d66bb0bb25cb38b8b391a4e1f677967271164f92a3ecdb0fa0839c5c4f9170f50afc479de45d23458bf0da4bc5d3e59ad66b010af91884a46f75589f7d93f3ec91abc29c90a5e46485135a917425f6ff5d846e5f37242b50eb1fe268b91355845e4e99a848ba5e473d05dc7c7b92e5d9be2e48495bde132d5b845c5c9888b2ed139eaab210bb8f87baaf2344e6b091769ac6c3ee165047fd261244d1b4266a1ef1327e7bc5e7b2711f1f72785843c9cbb1771f1766f8b93708d8f8a3d0e4f4984cb57ef9)
(br 98
(br 124
(k 7 12 0x5bbc4fb1e27dc841bc8b789337387f3dc972bc8b9193f49c7f8ff38c85f70712f9984badcbf3e9034c8d7156e72fd17130b725e4608b7ba06b373843acca37d9573dc51c9d7e04b0aa6f45a64a5097319168d1f673a1d771723e3fcef93849de6ab9b8ab24c49ddf435f838c1cf37dc242d4fb39e0612777aacbf17e778bf91d0c3be4ef31de4dd7f1b84891aec35cf7919ce49cf779aac938878dafe2735)
(k 9 14 0x1ce558d739d265bc0c0f64fade0606f21c7b599172383c845f9661173f4f91722e2622e9f0af439465facc9f88dafc37a8e828bbbe172d2369991b166f78b88bbdc739e31b77883bc4368b2e73ee060c94f8ef46cdc7bc8c4f9234588b20e9f99bc441d174585f95e3d9c5661648323e714fbee421f6bf0b315689a2dee4dc9b7dc845993e3fc59bdc2ec977d89f22c977bd84b22cc9f79c5c5d9e625ef73cd1616423576f38bbbe5a1cf031ce87a5af70ef1664fbdd92878f75fa6439e0643c9eb9d3f3325e2fc7bb253e22703166f773c5c4b8adb5caf0f6bf45864a5af7206892949e9ee909213de5a974f8e72fc9b84bcb4e2f759bee6b111d66b9117b8f38b8f3222f71e73f294445f6974f8eb146f314a889e6f7598bf24e4baac42d7e7b84bc2e43430ab9388d5d8a9a2f5b4ec89c2d2f11127518a32ee26f37785fc5c3dcd77dc0c3256e579175f84b5ee7dd4ce2b30f79595d25e2e08d88cdc9dbec3ee0eff908fb81a7c3fe868889f1e7494856a44493bcc5287592c6921d1b2d1d63049793d05561d69724e1b4714b92175aac43acd922ac9d94193a2f4309d9828d90c448bc6d7eef9e8d71f66ba2e1edee8b17e48d377bacc6489924d7e558bf3d893a267baac43d2755a1ea621e8bd0c5192743bcc5d88779c6e82ef1ee43c9fbecef9090f5062e4f4559927da1f210fb99a1ebf17e6492d9ba7af78890f45de63ec1cddebf8da7e6b09))
(k 7 12 0x5793e5bc84bf1f63cdee7fa2e2fd3e325663dd1306955b04bf77a5c558c917e9359c9c3d8ff2ac89adceb77966bb2361cebb226b711a91a36bf548f72fdde49c5fc2c7b8c977c6d6701146a481a45977a34b75d897a36751a442686167278da4c548eb2032746d42b70d254a357ef9))))))
(br 106
(br 142
(br 119
(k 8 13 0xa322c40d3eb5146e708127e425188b58a5c4b8a125d161467ba7c42d072e8b33ca4d6aaf08b919234b8a324f075a840abdce4fc58a2e1e43d237ba9c4b9467b94e12e519ee855a93f28f032261b5630f246f745aac25c4c91703738e72855e206a310f4cc8473c4cb592d47a0610a4b94ca3a3e1e88bdd56c52362bc5ac6c5091b4fd155abae0e28c51ccc978a35ac6e02284972749fb9c0dea350963411564fdd60b33f1e5364bca38084dc1c9729244e32eb50ad606206a11425750325cfab54b44e89b5a85ad255d509014bc8deeb709f46c919ec9390aab878172851cd165792f330de73932498f655c9c27c935a8854c885102428e71749c39add431b808589430f1462ac7b878a38da14628a1264a398c543da5e1624ca149c22572509cc5a93e5594d4c61e1427b2ae4685222b5a5deebf)
(br 129
(k 8 13 0x1a6b30f5314b95589334e0e971766297246ceb34c34e92166b580972bb8ba0e9f17225cb98288f202b50ab4bae5a6f713213da7c542fcfd1623c4fa856a18aab608970975aaac5aa7d72143204b51f52e2d49f9f53eb9156484a1c153ec55d8c52322d490d3e7a71112508458de9d0959be0a9962d2427e795a9462665f0125e10249cfd2e2d49d8f228e7e7d4fae566e71624e889a75121467bc05130aa1dd3b49508830e734d3a4fd1f50c4c0f245378ae9bd43011628fae4fa14227af76297305464378b94fb9e662ec5891350bac8d9760b240cf44bcdf4975c144ed42d38b89d2c47bc04c584849ce289a3c978839644ba051f011491467bc05139f9018a93d2048d8f64dd260e4ec9b4b9190819fc4c4e86f16e7f4975a856ab7)
(br 89
(k 8 13 0x2e4998faec5cb4c5a89912e9d6294211f40aec975ccfc8ca3e0de46469c953e2c41bce64ba856f178286f15e4f94e1c692b507f2be6e53a92a106f9b905a4a42972162856ed383bac172a373851b9e1208b73890ae52f3f1235792f2783bcc24b275f8a0c7c2ee7e2fcbb8dc5e0af522e2d57e1cebb22ed317e5c8504f22ec1d1750891b9c1f5761f5171741d6b3f8a89bad48bc1440b4caf0959bd3a698979cd42b711722e7350932bf8d84fcfa97264a10f2b518634e2e9d0f35796e73a8c73cbc5086d4bd1b4cafe4f01)
(k 9 15 0x1e67ba9c58afc2fdee26460a9e1ef50a712ef58790f8393141c6d10f988fa977bae40b97aa5e1e838bf30c12d324eaadee73b1418c8a9766f12d7e13531a9c1bdeabf5887ba6a971354cafd86080c2d2eb90f74bb0c5185cc15014baec23e024b88912d465eac1518459ee80a24a89ee80a5d42bf0f52d4b95193a4fc4ba2b013dd070e6428b2839eeeb50adc5a9825f860b4cf79590141c7bae4c11ee3ddcebf459433cc50e2b015d887a0b250b547c645b986a175a9d031708fa2eb18c8112bb456372b23646c225773b2b64b40c5c112bb232929194f542b78bbae0a47c8d97622cbb9f92f171621b57e30c8dafc5faee2e1f4ada64a71434bb14b990c3dea284b526ebf1162dc4bb0c4592ebf998bf698b916ea12d4d322a42afe36414b917eb55dc5e020816191525d771712184b9c5d83cae64258c3de60b525c8a92ea15bbac5c98b21839012627d284224de4b9ce29da6414d3588aea627d10a4bc056a45d42b70a0a1f355582ad2e894e96a3ad3550b0c5a931284e63d450c0488cc50a56d3b4bafc8396a4853926295d74fa4c445c5d2b3687d4bae4222ab0e642afcf621512839351ecada2c444e2ab4bb15ee9f))))
(br 150
(br 119
(k 8 12 0x3d4225162264aab2cc39e4a4450b4589759889c455d22b4114b2555b148a897998439ee8d1ef0f25c445ee8587921c29bde1eab4590b8bae42ba8aa947baa64a454de1d63ad46073a4be5eea10f79d89127c6f75a5e2eb714646855bd52215e51a448b897445154590b37a358a1572b1261b5570f12e8aa7d7228c97028e2ef99392b8a9bc4b88725d178aa2d42bf1424c4ff5c82069241c5d15292aaafdf21565195e5f8a32fd2f0b146908eb5b8a15fbfe32b5)
(br 124
(k 7 11 0x117519ee5f8379a6bb3dc8f8979eed352adcbf92a242957642d5e2edfe061aa63f0545d6e42d175fbd47f9ee10b4f44ae7a7ac163eaf22ef76185264625e3f05187152622452b47e9241c5d6e5548fa2e46d0b45dea989c442d1b618978bcdc1f6978fa360fb30e3e9709b2785848a572713e978bd257ea1)
(br 89
(k 7 11 0x11f09d2849724a9f8b84595e49576c524a8f84f8dea3176978bae5cf0512530e3e46cbb8b8c32fe16f51d62e4b50f2a52c576698bb13e5db148cad45d8754bac4a4a857e2a53920a97172a31625f94697a132711649d0e27eb9445094650244447d2fa4c1512bb73bec5d8b525d095784bd76fb45492c25cef3)
(k 9 13 0x2d4af1133d5317faec7aafc3d4978792b43c977b8612ec98a5dfeb90ab27448dea97879ce21eab274977bb14418b70837f9f6875d8b74e8398eb7f8eb7b9eab7508b9172c32dc7dafc2963262890c7d053ed72bb4b85f830692fb5da2420df6b91155c97e3acf55ba85462e450b0c58843becff12ef552aec589155189745542bf45c5c7f9090bb8cbfd623fd7e1eb0f0892dd7675bfc3167e3162ae78289cc1462c25ee2c29b98aff073a95f65cc445f9ef0905aafcc57f8e71625fa5c5c96252912bb7dc642edfe274a5187370dab987bd66a2d43fd6abf3d443dea0bea0a5dee0e2bb7f8ae8f743cff4b9c53ac50973ae0a3ac88a1e977b88d0975dcfd3112eeb7fae6421423dcf526afb5cb0c9584ea253125dee14683284977a84bae4a175adc3ecf536898bfc45bd451bed2e3fe2abf1fe978ff5f9627a83ec9a92a1cf54491525c98ab68d0d6a524a891123ecff469c58a3ac25cce51897234a6ff1d6448894392f444e2fb11243c51bed4af55caee2e9f1177d9ce7f895bfc4ae4af75b8fb24af7618ff1870550847c3d17113458838b8877dbfc23e89828972862eb722612e4d50f0f2dc4d61ef7449173dc7b8979bc3c5bc4d42c37a84b9371f26226c91c7e0af711f9ea6207b4c5768d4584faed6aff22e7f843aec8ba8dce7b892cfe0afb05793e4bcccc22ee2e3dc46bfd174590f21ef76188ba7c87a5c87a2ef77dbd572a9))))
(br 78
(br 98
(k 7 15 0x95909054f913445051f281a0d2b022e2695cd612f312b0f1094163e90a229f7b881bec7dc4446607057390f3e44fa1f21445deab27227e321e47120e9f908a0a57057c895c1483a7c4ae0af96190541ceb25c414e29f0f391a0af984abc779057c9190df052ace79583ae070548881cac4ee0a9706f82b9d3eb715e23303739053ecef09bc0e0ae79c8e74150946c73890b9e0a3ee33034f873c9de6b3)
(k 9 15 0x5794e22efb3fd034fc642bca72cd0243ce63e41bcaf23e7ab3938e73de07010fb39c4b9ceb334d2a3fd031ce77aac49d033cdce1d4f377acc779177d8817f9563bd068784f5df3304acdefb4a96677c9c90a6b0f79a9e3208345c3c59bec77a1eab1fe87b4c77893bfc909023ed2b0f53c65eac11122373748c9c8b326889c0eaa48d1b45c40d1f40cac4e48bc0df2919ec15423fc3789cbfcfb031d681bbc599de829d4779fe4848525dd63be0629cef3fc34ce64bbac59c0ce225d0344a7e320f9509130323244da648489c0e0a7d23282a9c465424ed2b46e0b177a88bcfc97c1c81a36575ee2d5033bbbc4cd038c898b4c6b8ba369f1173ca0a49eba4bca341692b311348d428ca9a0b39cc5e0a4ac8ba841a7278bacc81a6e7a8103fcf6262d636103509571316b1ba0893a073d27b1729b1b69813f37a849b136817b88199cf646015ea11f4c7339ec8c3de571707d286731b82be602b71ee7d8ab23e939eefb8487bcd4a11565a9f644c8fbdd43310a1898fb10ea18bcf5f2236fb23e7dbdc95a1e3ee72a11665488bce5f241d171394893ef74acf60a12b0f20e45d1f43d2e9f14e26aa74a8a7598a2a7eeb46d0f4fbec27ca709759abe428b83ed3f0f9abce322371743c0fb05285f2f70f98391b8b9177b9172567dcd61e7321e3de2e9713d7c87da56a7256af4a8b71fc7da3c9a91b9eabd672780825e0a5bc7c8dc5c91a2e8091713f2182bdc156509f6a725d2a29c98aad3e4844194f3154c3deac3))
(br 70
(br 158
(k 9 15 0x718ba07010f38c888abd2ac111348c95a46ef1057b90177ad55622b2b20a3be32202f791a2c41c8a92eff908ff1e715405deb5578ff1d63f92e404f345c5c9f0af938af8a92eef1fe3ad3e415150eb3de0a5995aa54eb90992428b81905445ee4548aa068b7789f15679a56951de7b9fe73a0c7ca566f0f94860e1e6e78aa2d5ec511f82882abe56053a5caf79c1cf7908b52a475a9c758fb40875c14fb88a7e2ec31ee93a2a22d2746c8acac3dd2e8aa7c7b8e69388114e5090e8b8a92f018b888bdc45a5625d154fbfe42222f70a32bc9790a2aff24e8aaaa16a5998c05de147132268b91345e02f722e2ac509471780c9c3fd1f4fa5623c7fa2e45d16a180c55f2bf2228a8ff1057fbd55207d5a8975c88ab9c5a94e8fc653e24673ae552ff908a514a1e68727eff8a8f33fe42a71721f680b9d4a5189f9c52153a042e62a222a53ac829ff1514b0143901454eb389ea232ff90a7c21dfe7aaa62e2e4a5454eb1a612eb98289f22c47ad632ff0a58c84dc667e1bd8209f38b162ae7818ff0fb5397f171157fa4e27ca58bc048291544d7e48cfb7f89f8bb15f2bb)
(br 166
(k 8 13 0x4144a88a9fe9f1337f92aaf080c561ea7829053fc3fc958790f8ac057e415ef2b18a4148cbfd770312962a02404c58aa3240487c644661e7f8a180c557eef0f722a82abd8a20b1f22aff5d9092564253e808c5405771b1769591b116ff80c557ef917e2fe621fea73bc5397e7117e3eb04958c90f13187bcc7790f29c8cabde7073dc4adef05098a9c4ad414faee3225c9f2bc82a9eaaff5c87b89f7fa8c779eeab256aa830bfe32af082a322e61e9f7faed8b21)
(k 9 16 0x8baec8ba36bf0bf8b9237cc2481a63110ef2fe362ec95186f71127c92ebf8bc043153e7787faed013bd7e2fc5fbbd034ac6441c57a16f35c93727cf34ac8445d7627cef3e57e057c9c35a5d7eef0ff5dc0e3243c87afc8b9fe4593e54aec7f92e2870f91ae642f511711677afc5fbe6023e58a3cc77c643cdde2ecbf7cb1422d7e819de1febb236bf7cc068215246c45bfd7f172265190143d7eef989191d6819fe3fd7687891d154179ae6431517e30cbb2fe2e18b178487f9debf8c87dae55240c5f8bf77a071111657982618ff3ec975fc652a2fc5d8bb5fc5c5d880aed7f1b7c85fc5c5dc0c9798610a4bcfd7e29577197a888d142a67e8181cd375f976f940e361770311b5f8c55dbe63e28e7f94ebb11f5caa65617e5d8bf2ed3e4b17e5d9bc5f976ff8bd0412f333ac25e669f9d6bb8b87f9cebb81c660a2a4f9153450bf4f8bf778c310eb954cc62b6d05dcc4c58b855def17808bf48d379092b48d011fe4dc79c8dee8bb16123bc8187ba5f177dae43ee2f01888bb2fc87bcc5fbbc77921117317f812f45a1e630f79ae439cef99a4e2ed46898ff45d41223315fc0427dfe818bf4ddf212987a5691a2c45abc95a1ebf77b162a4045058aa48c32fc448b23eaee03170ff89a228acbc2fca4a02a7202a4aee2f2328a4fc5c98aeba09018acac1373fdd7555c8739ee87aac4fa8c919d6af17e4f9153ad5f2b62c860b5d)))
(br 158
(br 62
(k 9 19 0xe741c46d3e39d77051237391b83c048da4e1170520ab523e39e36bb4f92a17f13446ba0c5236b52cdcf053ce2b2b0a55d9274793910f154591b4e47fc553e4049f5d44f916828a580ad4829e646cd34fe0220279a95162447917ea114a594fc56e21e65da94798a55da1c3ad3f2ee0a7984bae437a849980acc1725b976978086f828b526297295ee2729fa67057585bc04f31a6ff8aa7eba0eb82ccd1b51c8acac0eb4bae4b57f9f60eb5192eb92d475adc2be9f75ace0b39232f304ba856e28c975c8a726e9f28c45a5c69a3693acd6b0111127f197f9197d84f8a34bae47da9447966b5808b308f1be03153ae0abb408c32fcb325c8ca023d0c32ce020de972cc59986eb82d752b170c12ccb7099c049f3cd7260c652e2e4c14450118a3cd83157391b49c9ca4eff20f15146ae86b3dca340c056a465114557eef12e5891f5c88ca0239e2a9f5a82d60e12eeb3ecd38ba7c5c847c56564fa02e7598b916652c0427c8725e0a204598cbfc2962210319406d2103194067e2035d1649798a4da062ae75d88da7ee734c4d92250c5482a222844d9e4d38ad747389f295a61d705ae89f9d69f4056a592323de0a3acbb8b9015aa056f0313e14ec1778bb7f8833ccbb1de2e49f182f38385dae5ff194b879b0427e06b312e4d93eb720627cb113eb97faedce20e7bb047fac47b82048b41a8dfeb96984fbdc4b9169587b25d154f84cd729f5dbfd7e27c4b93ef33dc4fc0c454bb538f3498833cc8c916bb4b8bb4d869a7e4fd77194fbfd6b2109f4b853bec10e37a9e2e83b4d820fe4b982415eea76184554ad31157583ca6f1fb188fc544dcdc3fc8e7e7b9a6a15b8aebdc8b89928657270d34f8d395c557ef9)
(br 46
(k 9 15 0x206779191570159a3c3bcb25c966931e623c977aac4232c13acb3518eb20282aed2e1173bd03418a723de71920a3cc2ee3f054bae428647c551649d66454b3518fb23cb34bc056a810bb82aa479976454f940c8b41855bbd722bc73aec8c91939e2af30b72cc0566a51a67da0a34c4062efb4154e5fa4423d6a3ad461f739404f34b8c530c4b837c062abf45848bfc48875adcaf95c15521ceab10620d015a8deb7819031ce57c1446c8b2be0b2b057c9e328abcc22c973791749c22d86438e71b5fc05660f734e5675891bdcd35390120c9137adc939d61f6979f91f7b88fc144ae3f1557b0cae8aec5e4e15e45cae2abf7ca84548f94068250857ce451c0c809e6978c8d33ec6191b59c04818c134d3f4b8c12fd4641d5f191ee2ce36314b39fa07051e82fcc38bc047f90630c4b916b38088b182a31feaf1829779c6425d7e1237ca448dc052b61c168a2cd01025e2ebf80a849f861c5dd60f655cfe4659c16ba95)
(k 8 13 0x799769b2c4a915e3dcaf61927455015f8a91fe7397e8b1f617f177aacd76991397c9e60fe57a046197e8b80845cac1fcaf4088bafd1701166f38aa84808f320cbb3282ecaf80b9cd33ec809422bcbb8c954405ce698a72dcaf50c5502a51661a6b38b87da9caf608f72031b49d7e22e83bac5f90757c6c54bdc4055f276192313e57ccc739a7170f23ecf38cb047da4622e95c15231d67bbece6548f34064ec311f7b9232436f39845d670193afe8a950f2798b739e060f28b13ea17f8b907b5991b4e4759670305b9e6e3154fa860a1d634e0626b151d683c0c9aa2a81a3cf29f1e65d9074f91740d4252a2e3223c454bb4c94a3dce781a2c5594a4cbbc9a907107150838acdcf22070707bb8a6b1538a7c3d8459acbf3888ba3693dc5353cace02b5)))
(br 62
(br 166
(k 8 14 0x202b720a5096a6992f071f6bf17e21eb12fc8da1e3feba43e728ac144e60af74f89f08cb061ea724e7fa0abf4acac3fd7234c29de70f14e8396e256a3a2c589721856a9f7bc164a9884f92f0705da7c5da9e1ef3053b04bf4a972116519a629d769f5abfe332116a59880a7c28e32ff5d8f504fad4e227f059b8ff41c65015bc0c7b9825985393f25121839fe7bcc56a46c92a62b516a50b4c5a91b50c156e23ef742c85a4f090a1488734fc6c92a57155fbe48796e28cf721e8cb047998291accb74b853c65151f24b91951add42028e2ab792a62f90a72de4205b81add623fd0b51c656a42c2d4a185c3d7eef)
(k 9 13 0x7bd0458873addee45cef3e57e732267bce417f177d8e780aec7793e44c84afc8ba8d021cd397cad42167e18a809b682166bb3e43e4e64fcb35d9b64b0517634ce75996e34d3e89a0a3bd7e146e72fc81a5e3be2645d47394085fc953941492b4df31521e485fe798e75058a16b0f17e2fe1e9f21eef17673bce6244c938b351a274180840d6e5fc4d0f2268b90f2ce5645c538eb4f9672b9c8ff0a727e1e7fbae42b909bc5c4f9672ba0873aec8ba26b72ce722cc5ca5c7b9fea34ae42c510f95859cac6196e5d967179ca2b01829131fe5bc5c87a4616f131665bc8e0b390fb2fd331f6f78b85d97f1717eef87cc41165dc4d7e44da62ec5dac61e117599769910359ac60b217a8fb09f5bb4c9da2e85a1ebf0c32ee1e2dda63bd21739093bcf95fd542dc5bbdda616283162912ec7b9f69f5f85c97e950f78ba7cef1e680acdce17e45cf34bd769f879e44fceb4f8a73dcb7908f714f231a6518b1459773f14e27d6eeb8b8b77c834dd634e7f1727ee759c14598e75187b21e80976e73cd4e41482accef1d69fa4e7bbe51e1eef92ccef498e73dcef4d8908b1a7305759ef1720b0f4fad64b5d))
(k 9 15 0x5d96622b055f8f74149a9578aafd6b0110f44e02156ef2dc898bfa189f98bfc98843cc61ef309f5fc062ab90b92fc2bcd39397eb380891bdd0122e95a42bf82a541e6ab8990f5b6120f377aac116ef5595f0f081a6caf9783cd16ab89b9c7c89177afe2a22e95d045b95e91242242e759891cad5e9582b147b827cf75c98aab878f77d8b9698915f891bdc809eebf2027bb4c7ba02e71725f91e2ad8b0f1ce4250f5f9eefb3c8f31ef011363dd3eb95a86196e123433ed7e7117630c7badd52891433ed7e95034d3f1775acc2ed3e39cb31d6af4a89f2bd22c582c949aa622fc5f9a71343c939177ba1f2517244e4687c84f216e5d8f77d89fa7cbb5fc5c5d97e5cc3c2ecb76997e3dcef55c4e822ec90afc8bacc2de4616ef7928b390aa4878af48b160af51722e4952fe022fdea3d426ca580ae48797e7db14a22e4c52ecc3212808c32ee1e97166fb1018796290909405eeab1765b8b77b92a7a97280b4c84891bbe1e21e8da7c9512e46d768aa6602bfa089926c84a7c5fae56a3ecb516e77a949f03fd3eb95ac8413efb5cac434c7993e97598ef55897242939bc93c950957a547790121e9fbec5abfd3e404ff4248792b93bed2abf8c83fd3eb50f927d7e5889f5a88da1ebb0ab30deea944c945d88dbe57e59c043fd765997e09fbdd6f2554bd487a0e7b880abc7dac4b35fa545988b2328fa5d3e27d0f1f281adcff5d84ac977baac4e4d220c7fa7cc2af4a8bf2bd0348b160b4d)))))))
(br 98
(br 142
(br 124
(k 9 14 0x2264a8ac7d130959d73d051c5dd6266372f1d68dc4d6e0977bb0c215ee51a7c51abc137072cb1b908eb9783fc6ceb89add6a46c46d26c108ac6d2622b1b4fa8c28c8aa649775a36b75f89e97eb728c146f7929273dde7090d72de731355cdc1ee5faad8235cc724a2ee5e8dafd3235cc725e7babc579ae212517baade6186af8383dcfab51d67b8bb20c631dd6a5fa649d28683a5c8da8644dd64251b5fa856f230bf5a927256f7598408de991e6a11e69f5d82ee7e2648d5a4f2f346c5b8b7508bf2cc5a67abb2dd332f8a93d27b4346c5989926d6f2f81825eb338c0c8185aade3657c860e2365fad44e5ee274979992f819518dadc45a6681aae26e7292a6a725749cad64a13e4fd86f71664955f1b4e60e0bf31e5e6f0449764ba3a7cab18e9b91ba3a0e2fe2e93518973dce727c4bafc4f97e758e78188f2fc9f7b88dcdd256392eb30e72ba9cbde4aab0d745ce7928c739e3613f1735c89b1c2ccdee797aed3227c7912e25e7b2ed3e810e218671a68659ca84a895da48e2256c323f33a69092ec84d764a89112524e222440cde71a681dccaa10999ecde719ca742ee7e7b87325ebb8d8bb18e1ccee9d32897d54819773d8a87b9cca6aaa23709a4c0c4fcfe4093ebb95a656f05)
(br 119
(k 8 15 0x1ce9f0995a9076489d73acc73abc25d3241d094eadc1e72784a06ab15624eab7996e818970eb4b932b31ceaf839e4132e75d840dce995983d89973c0d6f2f0e71f5098884f92eb31ceaf8385a99225ea1aab0373acc45a12ab4c82d63625dd7071324e9cf031925ac256f21031d42f35d8eb2ecc718e5d893819d6a11d681a749fa064fe0e88a5d6e444f30b5819d6b755c4c5786492eb34f887a3ca091eeb132479232132d3dc455625cab1394bbac274fa7b16a3ad561d63ece5074bd0425cfa12f3975c8c9ca232d5bbdc3d8f739d3e4947ba2c2155709888f703b9ef4975c2449e127bc452f22a27d0a5dc6d3223675c244450a4bbdd6ebf11345d6e2649306f4265ab7508f3216425769f2164860e9323625d762825975add6a3dc8b91b5bc2488c2d7e1114b921a3c2c8893f5b8597bc4c889e7271e685cdd56a3)
(k 9 16 0xeb4792eb512e50afc8d9e67b8a125d3d544f71264bc15d6b716e25ceb4c9e6bb060bd61e25f0f6b846abe0e41dce11b41d6ac32fcaf28c88aadee25c8aa0e7592eb50e73cd424baec236f5236f74c91b50afc24de64557ea38ba2c4fd158d96e15e5bc860e45d0b43c35d1782a1e2ec854557f1b7a9074bc8ba8de646d1115e5192f496ba2fc88aad0a8904196b4d4e5255b89fc96122fd21889ec9c82bd3b3588a5c8789b9bc1dee9f0995f840ad490b260e24e8dafdea0faa32bd072ace7798b746c12f072de7ee712f5b93d4e4978b8974fc9b8714bc860eeb828aeadc3cd324dd3eb516e2dd320734c947374fb242649f92a3649e22bf27248622e704cc961249e22ab272888eb83a5deeb3089ce5255b88aadcb34c88513e49a8c46d7e89b04455421f52e46e0ab77a89ba4e99c642ee1f2f13a2dcbb50837a8547137989b28460abc798f6a30e759a6439ca35c9115fa7cada56264aec9448cbe0819ca929d3d9bc91a0e0a41d422cc4dc4d1173addeec70ab7b8266932f44ca495d0de3acbb4997949899497bd7d6e0ab4785c966b79f93ea320f131114f92b5b93944556f78c8810f731e5e991ae2329ea7cab7ba8c47e864fc7bcad1f12b7ba3e1d7499fad47ba3f33a68f745c5a8eb8bcfe7216b491321ed6a13a817591ca8a42a49131324ed25d66f97ade0a1324faecab878a4acc265771b023e9e8b265561f49959c444f9724f5212e5670712125e99598b529f1105f9ed0c5aa3d56c113f4e9053dd3e20caaa7a63c4c4fd2fb592b2ed25324f490d0c3ea867144c17e7e24d83495aaddcf03)))
(br 150
(br 119
(k 8 14 0x2362dcab2ede628cab2de72272972ad83130a0aad8279c3c2ccc72bde62bca52ad825751751c2c5188bce5255b84e6828ba8e16f121614a55c2e4a0ff46abc7f9ce8598e5da9446aad822ec4bd76ff5b85d93eff1fe5293e5c5392cc2d464f52f16e22d57130b72288b4689f2dc8d5a92755a8de7152763ac51d470b928bb1feaf28c57946870bb42d46a517e4badc3ac51c9d062269787976ab6093349c5d84e91b2755cf42ee2e9393785a8c5b98e2aca5235771379c24518bb28de625ef7226519135dbcd1648491083116ab40a964a2cc7b85b4badc8da8c518bf4f8a352aee2e29455b045f836a748d55c9c939462357f1511228d4a44d2146aec50d7627d17ad9133dc8d1275d9ec9f9d890d0d3785a5e1311)
(k 9 15 0x1ee4bdaea3097879ae73b045f84b90ea55d888bfc359d6f71925dcbc7a9eec35b91523c3d54abb2fc498fb5287db051a24c8aa357ea345c5c6b90b3edce256bb7f8ab7b90f1055a8f53c57f1b22e7faec5f956f74791727ed713d0c33fe7a718baec97846aee2e8715e27f0944556f77982bc88a5c7396abb9097eff176292bb7f8e72ee3614a8aa3ee73fe5622b1b24abb8bc141f56a4e884d74f1449114b86b46e2e3fcaf212734e656f75b897becff4542949d7dc447b9f71b04fe5ed77d8445094492f6b4fdee2334d445ff212ba2fc8f788bf3ed761f637aed4a4b87d9e692d75391febb25e7e3fcf39887d11a712241115dbfe7a929617a965358ac5d469f0f35d8f30faf10defb518c10fb43bcc28df64947da1c7da8de7275785594675c248f9460c38bbc63630c2459237cbdd7055b9090b78f8bb28d1b8b91185bc448982f511751982fb5f888bcc24d8288bec5dc15ce22e204a5928c927c25d0f175192b2572523695a5e4fc5c4b93a1368fd2522c35bc14389471232392855d7423d572779c2430e6e7da4239cfb49c4e9224fbc47da5e2f117bacc16725478899f49c9769fc956e24a8fa268f24a89a8c8f8bb8985dcbc9da7e2eb714145d470b789172260a51be5f5d858a546e2ea314189a2eb716e8ba5e45d2f87851a5c51afe16c17a859a3c44c4fc5de22cc7b29672a321251c39caeba223477887d49451c5e72b77b8a4a6f0b0a573c44599174954a22a52a2c38aee1f2f12537a6e11b178891984a8c2948d14a7384939889e2f70bb5088a9829fadc8d518bb42c22d828d116e752c4de6c7))
(br 158
(br 78
(k 9 13 0x35c88aac3ce1288abc1cf333de2239c7dbc6360e78dc15091f6739e31195a7c8d93949d4641cf309f79ae5864bcc319246e0a4ba7d6f170488a34f9e6fb8c89c9e2f78891f3ac4ad3e26e72f716e30d172dd223c53f1b828911117ba7c1f6379569593bce12b3078bdc78c6e223cc9f22226b2779aac5756ec984bbc4ec4fc5cff518ef39cd7608ef1df093fd6e1237bb9c559665793efb0ef5bb2420cc927deef18881233dbbd6ec924622dced70ff4b9ce204991c5f60fb8fc45e29f83c8439d6e3ed1744c2de27059c8c14181c54778c1c4156e276f112afb83c7c5bc5d3e41c90a129c9e24264e89adc5bb05ae1397ba4f130a0aac57bee4f0979be449888a65ce3c48d93b83ad48ba0efb39d3e304738779fe9f39d33115585cc1c7f88d9a53ea3305ae265171ce4246f82cac8c9e21bc4c8eb37cbe0a9123278a0a414f17c9053e5ced70959be0a7886f7391b08fc14e27b5aa7d6f03)
(br 70
(k 8 12 0x207053e45fc548a87f22c8aa7df2bb05dc55de1dea53ad158b9170ef2fd7645daf157ca8c13f0545d7e1868bc15037389f22abf1debb4c9033bc4553f1751c6c4554639e065c8eb25d21618909aef91214fbbd5f072365d95e1eeab28caf1fe8a8af83a7e4228c7daee2e22abb2bd1b156f71922aca39bc25de1327da1239d16ab1fe779ae73aee071108dc45153dd3e425114555e09f5ab0ca30a57391910ee73ed3ebb8b91115610eaf918af73c5449d5709779090e745c54848f10e32307199b9e2aaf15e7782bce31573aedf2f3079c255e1cefb3dcbb9083edae1f6d74aa8cbb8b8d706f5db9e061565d9e71113b444bb3cd5709778e72bc40c73c55564555e8324e739ee1279188b73c555ef31173ed4642473c555ed71de919f6425175f8418e31573aedf2c1)
(br 62
(k 9 13 0x1168b9824dad4455f21e6e70c173c0c799ceef5da947b9d65d8c34b87faa69717620c97cdd36b509b97c14528832ed3222a90ad536e7818c11cebb29490a063acbb8aa2284a5dde0818ef2b3fa6426d06977cadc7f89321c35d26958b83db5c9796ab78181656ebf3c5de0d74cafdf2a31e2648759bd2a27ec324475b252e123051d6c95b8974ac5ba44f30978ba423888f25d2ac97b891176990bb4c8fb1ec93489c43ad273de563ecf764a557e1e68b49c9599279bdc25657030f35290327f054caedce39c0f7095f9e2912ecf31254a878c6e224ed172dc9bbce12c977acc0f6f7648255f6f7598f145cef4fc599179fbdd7e192b3095bdd063dd9223ef746dceb73f9161ec5c83892afb59c1c4ee121edeeb74b85f9cf1b2063fe4230ce7389033dd1f07236425eef32664163611b40c160620b5d0f64dc0c3da5deeb75a83e65e4667e7b16a5fa2c9090981917485ef3b13f9b93f4857f1b117599174856aaa88bafcb53fe7e52bed46090c957f1f20644642ff10595a4244606e71f63ee4a5cc5c8aa42818c939cbf888c9236bf84bbd769f)
(br 54
(k 9 15 0xef59a443dce759864c248b55a5446d2b739ee35c45b9e06325dea5073ae53e09545d2e4fad58612e25dde9112e18684a1c3f9ed2ac916a109486069fbed1b38a7d6630ce72449b9f6485ce9f57c1c4f8f74250764911558ab1058f90595a22831ced7578bf1863c50540a2211b82c5c4a9df0964accaf4885fa7ce745c45e0a73b0d07508ab22ec31ee832ecd70f717e73c6d029f13e45cef83b256a2449f35c3dc84bbd66c952a3c1eeb54f83dd3eb5618ef1ce77a2c8f909959097cbdd5639c77c9c2d5df1b22249e12f7598fb13eff0a58888ba95f2e71ceef5d9151f673a329f21212b277d91573acc919ceef246425f62d2a0c55ce529092461c5cf1550be55ef313639d5e1ceb31e67ca0e49df62370773abd26205561ae20ef957bec7c976e71ee73903425deab52b0445441c0d2620d36106972329f083819263dd2e106389ecbb0af839ee6b4fad50220a84c0cef1e230c75c252eb31922ec8b9bc97828f720b1b5fa7d2241509454618bb4fc5c979058b817652f145441c644fd3e52539979cf055a81c60a9f84c0c838838aa2641c47d071517713618eb20abb8b93784be54249d1509b20a6f818e7779373bd430bb89badf33320a414f7599de39c75c15f3250833cc81a866e8c9033e492a7e0b09272504f99192f27e320875dbe44b9769f82c5d4ab7)
(k 9 14 0xab458ab59a3c2dcc1958ef2cde69322a39e0622e7785b96656419e6b5498c31ce3bd035b8d783ad52e810972ec6096e79a0df22134112f230bb7cb9cc9779253bc79a0d162ec979ce454fb7cbcd66a516e4b9762fcbb458a310617641ad502b78190704390245c555ef31d6212839588f20d76b77ca844b9ce5f956424e75d895adc438fe23e8badc82d5d06bb7c884afc25e12ab1566bc0c5b8fb51be4ee1155a92ebf0833ccc98a8e78292b7cadc22ae781aac39e0a0868fc14a17caed02121839eec312e6b9ce39ddeab12e8aafc0f98ba5efb6b83ce13417788ac0c8ac148bbe5cebb45832bec8dc152b2367bbcc9fa4e2fcef8d861c15eec91157c9de22282a068b079c55f282a1dcebb59a64829e27d95e3dd562bca312f11304778f957ce50608f73acc45aac599425a982bf11573982af9588dafc4baac7d9117b8759fc75a5e0eb31fe8ba8d9220eb516abf0f74592eab1ce60abc2fd261f6ff3d8fb3fd56a36b883ad4ab2361fdeeb31ee778b5324f96ba8c5aa5e23684a2a83a4caba09863c483bedf241d1128288a0f1573abde695)))))
(br 78
(k 9 16 0x35caaa7e06a31ee819f61ae4fc0c11234a7dee4bc34a7daefb3fd462d51708b73c0c6bbfd8246c73a5eaf3fc2d53e89bdc4c53e63c3de71923e8d873ce4d718e739397b8ab93bce26f921e1fe7b8c8f73bd561570fa190f324d71f69f8d88ca8c8ba4f591279b83db0632f7186778f96b98f1379c2487992789ce3bc288cef70c9779197b9ec425197fa1e465ee9f226e75590f3dc7bb9c4b93eaf1ce0a29f7bacdf62bd0f39c25e1efb3c47893e578f159bdd87110c78991b25e51c2c35eba5766e3de4678c5c27cc32adef0f9890342cff2bb174d43ee6a24efb43ebb2f28a13eb70f6c118e4fcbeba13ea33066af70a33ccb73058f138c89f2cc6b8599f30344e72a31e27da1e6b8b54fc6c5596a78838ad4f14f9aeb70b75a8f73fd567d8c741a1e2ddaec190bd4256f9a0a9230c879ae7393e779a8f916a779c8c31ce19c9f7b837c0d8eb3186638c727d671b4c826a974fa06ab2bc39cf79c92240c9cbdd3eb30ab1f69f30dee40dfe63d3622464c70c32ccc79cc5c6b850c6e72f91664e572254712e69b218381f69f9ac5c39a071913e7ca920e29f9ac6c27e8927e714f89b87b7dcbd076bc84909f22ac1c6428da329f7b881c651b07b38c85ae1074dce24ed0b8ca266f638a53e44face2f395191f46c8d913aecac9992e31cba0bb4913f4d81c65110974f8e230d7227c3deb631e56325d72fae8518993bd247109f3792eb9a6c8483a369591b136f75991b256f78b895a368ba7c8da2f3f1179fa9b2f8183d9bc37bd495a3689b9d8e46cb0cdc8bd248ba36959c48da5e959af137cce56f05)
(br 70
(k 9 15 0xbf4848c9f23ee42a317e2d4bb28c4fafe927c8d731caf2fc639de7ca8e5240e3227cf13ed0f90c6c28e2e89a628cbcc5f8f514189bcd8e41ca3818282f355c4ca3222bf778f30f3b0c5c4fa1e5145788755d05e6ef137b0a8a446ab034a889aec9ba86d70e75dc6c5186b98f4189bcdf217f310ef5fa0435e3621eef888ef608c943e0e50d3f79873b048fa664cd179bc44779febf2232fa2a54aa8f32fc1469f9bcbe8af917618ebf193375193712b5595e5db9d0f60899b9d0f18257cde2239cc943e0f21b683e516bf1f22fce777aec819134ddf21debf4ddfea31764dcbb0a39bb5df215e910bf5595f2b1cebb77877aec28e06d77fb04578af639463e4c74ac91976ef978f92825dbbc9f899a0b1e26f3ae8f90ab0c122de6c720e256b52568b79abece950f94598610f45ae58e40c37be478bbd7608b79b1c9bbe55f2f1ae20ef13cd8e176f14ddde1af377ca8c4be1e3fc4c98251bbeaa3063227c87abe0f21087a563051b9bc2c5dbfdde26ea311f6b9764de56c146df2bfa6c542fcd727d6a44c89be48b98e87d25215d89fb1d1718f1918e4a9f31513e31d77215181aef14a92b27c31d32bb7cd045d8bb4cc8443d5e27cf94ac95c5443aed7e4ad037b89f40dae4558f4d8d88dbe451c5d1945429ab94f9461129f10fa69c55f218385562a2be0f2105dcce424ce0635c9f31caf95d362305)
(br 62
(br 166
(k 9 12 0x17e95bec95bdcef21e27d0f5f8a52769590743e7e43eba9f7bbc42fcd71ae839ee9f7d8888b1ad60e9f1074fa8de32112724ea35f9e224ebf1211e2f74fc1d6af90f1818c72fe162fe1e17e51c2c2d547039485bbdcb305fc2ebac71ef038cbd41fea38c8ef2430f1463fe43194b8a512eb310790a7c6389f77a8de220e5ba7c41d2e2ec9b5b8b74fc848393e619ae951073fc8b20e7fcfd1b4fa8d6a13785a7cf50a327e16ef1194f8bb77bfc8fa566b8c728c95c6d3ef95fc547b9fe0975ab0c25d720e33f5aa7c4fb1c3dd3e4fd2eb38395b1f31f1f2192b54acbc16a954453f2b10f3de5630c9f9f9f3254786392eb312f59833afc974f98ebb4c87b9fe6bc846bc0c6bbe497a16c710742d1b6391b4660617f1b27f257c8f741c4cd3f7dbfcc72167d9fe839ee6f90a7d464ccbb1465a92ef723620def2b1d625deeb30914e52b20deec72568fa662568fa6eb523f334f92197c0c5192e2567f11b8aa8c974c89f5abe56f05)
(br 174
(k 9 12 0x2d4bf0d72edfe35df235d2b2edce2d47c8a37fafe86c10bf518bf4c8a32e86b8ff40cef5db9d4b2f1194a89f2ccb51cea5978b72ec22ce752b1e2646546f305fa7cd722685ce5462fd131fe8ba06466266709cd6d2b8cbdd6e1765f96a7dc845d96a2dc99132a35fc5414b418b9fe8585998ea397c658216663c645ac55e6f5048a56c75986f44d7635cf71263e4de2326f2953f1716a5f8bf3dc42e6e8c8bb89b1cdf2f519194841331744e828c89f26c4acde63a66432f0de1d7170979fc4cce1731913f2b7bce56f052127d9ee414f7478f7799093e463c14859ee2ed7e648bb3de0ab34c87b8b5415f2b713f738f37bacd36073bcdeeb31323ed05739debb07b9ee0a1f2f3788799e4f7305cec71133ddce39cf982add4a45d091770542c9fbec5fa0b0f2122961e28f5b4fe322b695a768f2764fe56b782bdd3e22ef942c859ee2169f555f2bf1ef192262962e45deef11173e5ae3dc7ba7f174fbec2fcd77d87da769f1edee3dd17758c7126bf2dc8b93b7ba7cd77cc154725)
(k 8 13 0x3dde2a520413eb51f6b38489f28c7bacc3bd1751a95e2950599769927ca3779ee0a359a0e9f7d9e32107bce5ce1cd7e28de21ee4e56e9b28c484bf8d90911f1b4fd4616e617ba7d6af9039d665aa547ca8c39d6e3e547130a3445e27f885c95317793f09f51cddf2bfbe8e712b3ccbb739e2b32d478a8cba41c8f28c859f2f32164fa5f0f11b4fdf2988f99cb9d4b1509511b7ca66822cc1c53f0712f4ec7117684c453e4dadc9792641d6e444714fa8c598c728e2a2ccb74b89fa5f1f4ad435da664216f3f2945462ea9a7e9f2568ba7e810e62a3171660de6d4fcfde29513e1eeb32830716eeb399e2264a311743eb69fa7d77211465b93e4ad4713e51844d05435bc84a1a8f093988da7ca378be64b05)))
(br 166
(br 54
(k 9 12 0x3ce330f087bcd074592735c2bd264fc1d6b150a227caf8c9e22ecb720eb36488aaec4fabcc3186b7508b70ef40d6ea116e4649bc55029f10f19d3e955acbc7d87d956c123264881aede2b7448f127c8c8ef2dde2ab4285ba5c9f1364b93e855a8579571918283ad459956c94ac841f6ab166c3648a5788fb8c8f913f195a91b43c294ab6096f197a82dc9f4184fa152755c644a8b79848ca153eb516a598f35b95610a489445a956674f8b750d4af192bdc7c9ee1f2af18649a8449535789ea455f23d4f742cfb42a7e362bc7f9f687a4cab6082d46ba85f3155bafc2aca57b9fe1864fad4498974fabc1ee9f908788977da7cc99face0e3e47cc7d1113e1029f24d6a26abf61c6c13ebf8d8ab17e55a769f7b8ab31c789769f87c951e41d1f4ac3e45da7d1231d034892b47cdf3313e5d94a1eec74ad232511f46df246e063e440d1e2366b9f9769f40ad49584fdee75a45661771f23e8da56897cb0d6f05)
(k 9 14 0xa12d48d8c3888f387bc43ccff1af035a8853cca37d8fb3ccf761c6464828d7e57becf30895194a43c55bcd2af78c8af28c5f8bb1e69557bec5f95e83ad5f2484909eeab20e31cef3e50aa310743e5ea578c943ecb58d91b0f1459f65aca616878bf3dc45b1c1fed751c0e32f51e23c50f232a0aacb50c387a3297266422ccb716ebb166c9192a50ef3e56e3bd766395e2bcd71f279b1cef45a865e1eac7033c2e1e5dbbc448b750932f95f8b51124cacc50a3278b1c778f340dae2d60e8b51877bfcf31fe2bcc779c6425645bcd5e43cd75f849d0757bcd86a120e3be563fd078787793b57c9d07799aeb51e62fdfec94ac543ed2e25e859f28f5a84adee6ba2c9f91eaf20e3e56e9716e819662ad16a34484cd6f1f16e5dc6c6b8b55bc0cc7508b7176b352855bdc37b5c559765bc0c4557e20cd70833fcad6e2dd76f92929584bb0d924bd76b316e35c8faedf2c74c830def2512f8ca4aa315641d5e51c546b92b5f8fe63820cab929868f5785fb247db5d465517e3fcce4b8ab30dee1fea346d036b90f0f661b24d783ad52b05))
(k 8 14 0xf90a58991314b2f87bc444dce878e71d72f45e32f704fc5e7e758a52ac52a7dee13f3f22eeb87c1440e4214189aecff1cf0397881c64909032be5f1544c909ee4ae5f177a92b48c959099bc6444c84293191d62ed8e81c4eea38915b0cbc3de329186720663cfe261f24dd3ea52462f398291713652c4c75c244d94a8ba1245d2b27e32f70c7898bb8b87cc5dd626ca52569f7bc164ab722684852956f72566b976ff8c83dd36b5424156bf7d8ab22ea57bc664a137211fe2dcc78987fa6cab7b8915f8a597c65eac12122bd0f8c92b18f198a8fb42c93c642949f929eb0f09f45986638c7598a127c1e64aa55d9254655f159792743c7c90f77aec3d56e24cbb1e273a2d4ac7898579565995b4fc6414af189a122ae1e26ca1a94b38cc95eef3))))))))
(br 122
(br 96
(br 78
(k 8 15 0x1dea730c8ba26c71fe0c39c9e72147626858ff0c758c2c3cd8f139687535d1d0d77f9ec31cff45ac447b0c639730b8ca5c779277f9ee29c1be3e29dff410ff53c6606ab1ee9390b1f22ae42ff9c8f74189729cb779823e06b7206f78e91724f0b119485fe1b451a056f036bad45b98e1ae932ac7c93f47d1b8eadc6391d5bcbe0623b4125ed78585cce49120640e42d77fb4c295e645c29de7217f897acd0316661c5dee20696c5c81c643793f8ba5e7fc85aefb1ae35d0a2e4fb4b84bb0e2e1ae35c45df697618c353c846194f354a8799ec79a86ab7785ac2cd311d97a9c16a7da6d2e4394eab818f308b29e5ed321645cc3a190b79a5d8f0f)
(br 62
(k 9 16 0x63c9c2fd767992f2fc97a567dbdd93171f67ba2685c945d8a33ccbb7d8b735c2de5ed33ee062dc5bad42dca32edfed328e5dafe27210b33be824aca0bcc90b5d6a504899ff55216d72ed7e42c6bcbda7151477782cdef3f12a25566bf3be462fc5d95c2ecfba3a7eb127ec31035d9f7418b85b90ea09144d976572a6a0a869f9ec7b895938d781ac5fe3bcc71fe77c0e1622cfb4ac7b91635d47171925b97e2dcbf51bbc85b1c3ddf6b397c6463879a170f7791b42c58c3e0618f2718e42ddf0f928a724e12661cfdeeb312f5296285b1c5da1687bbc20cef5885b94ef728dfe2d4972c4a385c0e3234c77c3c35d667c89b29d6b2f0a54b861698c72cca78c8c35aa54859062dcd75a8d769a8c42d8e2edde35df2bf8ad342a3253dc6b97f1b0a728dae5dc85f625693c5c91a82ef3e45396e1e7234b8b7698bb5fc8626242b735cfb34e063bc5b8f335d4af91de5b9aeb50f95b9aed305ba44d77cafe2b3d0b75f8ef598f93bc8590b6b9deb31fe12ec789add362fc6b96e5fbe4b31135fa1ec7588b31663cd03171e63ce16c716e7fa16ef236858f335e2ef9518d716e34daef91463cd2e5dbbc698d38592f8789789b1d4b2d17e35d3624297b5cbf3dd2559840d3649b5c87b1c598c748489a36f949afd622046f17e40dae63a4d4616a2fcb58bbe446cd37c8d325d8f1308f47d0612eb534e27035b85bc0c8ca045aa1e978adc3de72117e6991391be54f1d)
(k 9 15 0xc915618ed73ed4f1906b9f7194554e5ca9414a51a5c879aed32fc5394659b262a28c6b47c93acc5797e59a2ca721ec30bf3de7e24e7babe5681bee32952060a72fdde8509728ca79fa04939ee126af959de24e06958c92f2fc19d5e4b94e5f87b4bcc36ba562ab51210b279a4c5f92159a648ba464dd238aa04ba035aacd37cc543e63e3bc40adcd78ac0c5a99235ca77dc5d4a40c578b35397e6bc545f8b130df66494b170b534cfb908d71aed32fcb53262a5d4acf414792afe4e1927dcbc2cd927dbdcbf8b925898d33ec5995f410d7818ef2dcbf89ad6421de5f88f7baac24d6a9b07da16935787b97e930fb7ba4ec959a54698ef2dcc718e69a3e269788f24d433ed177ba963216a8dc0c1aeb5979275fc2c25682294b598c3c5297e2d4379de819f6a57b81bd4ac71eeb30f749abc59afd2b19a68b52942adde5b97f130d7699f63bcb735d6b039e9b46b8ab47855abcef35d362fcb31b5261729328c59a5d0222ef90af28dde2c5f2116d30e66f6387c98e77cbc63c4cda8f1fe6b8bb7798e9b10f12ebb7790b25f0f63ae54b2d01e61ec3638c30f781a656e23c24d8ebf58889c0cb72fc4cbdd5611e6ba048b8934bd2145e1e8b0f6798bf13179c3d2661b1d4e12e539af0f0bf4b8bf35c8f5194e146d705949afc87a9d17170bf85acc5f8b711b49afcb2f908f7b92f539ae26c8f5bc0d6b1d)))
(br 91
(br 78
(k 8 11 0x82a5a8ebe482a26973e91322e44e3a2728ea5b1b7ca847ba064ad0344e721473945e370537b1c47d5e12f13273056384765f5b48c91c05137b88ccfd17226f92d4f10c72a67e7c8a927c9cacd722cca99ec1636c320a8f84fc84f97f92147c9fa3f1d818a931c50be62644c3fd133e96b5b11f82a06898b38ecec1f4a97ba2616c5a8fa4b81cae5e41482a3b3f2272120a44e3af91e247cd782a64285f2284d781ad636d3)
(br 62
(k 9 14 0xc72ec5f992324bfb1c9c2ee0a5a9930318e5d854aecc78a8bb9382777544e32a108fd35770511d97a2625f1d82b260667089afd2e226a1325056388ea8447626bf5191548464a32638c954c4d055d8899631923b051194760a89b26073f11d82a2644d7e619132fe4e1de7cad4a9519174042ceb695a3f0512e2849751c4d8e08992c5c48e02898b13264a45d06a905092f4f47c3792f3f89b1c485fe47425d433914b2589bbd772d1665484aeba96a845090705638153259fc15474757e18e7791f476067b18e779314f52d4762e4751381cec14f4d3794d418851335d2a6472b64bdc4f9f2484f95884f9de3e489cdd0563d3c4dcef96a7b1713f16282b1e6e2ee023e626c3508a92729b87f9f9ee9f15220b174f88ecb5debb5a839977052cc44d3f50b1c5989ec153f17226ef2a2a6c0c82917226ef96882cfcef45e7aa964882aa5211668ac5c89bbc23e5a1632d48889a8439ac63af95fc6c8fa364551f25f1312f9ec6d5206ba7e370544c59952f7958ff1397f92389a0aa99084955252a02f70a92960b1b1522bb2f4754252c4d8e56c4bcf695c4c6392da794a44d424c88f27d6b1b7c87c8f71320a7ccf44fe271d11d7b88ecaca0c7e0b4d11d44e7629c5396c4b95cbc2268f5ac6e06d3)
(k 9 14 0x22ac9464266062853f153237bc14589426191b25f157788da2aa129e06285057c8648bf50a0a99050c6e0ac336d34898f14149b5c8f9588bf28c9712eb91f250d2eb12baa895122a862e13e4090534df2a1538bb11350b1c20ac73e5431b17250bdd8611b7cc14f12fc7b87bcc5498b91b3ddde262a4a2606c910244cda25e89b4df2a14cc74819e26993f34e2649492a2f197b923465170617bc960a40cef10592b1c465ee1038fd0427e3725829b69a49cf740d3715e7ba37231ee8dc142370559915414898f74fe0b25549f223c8329c35d1e41a6606d39e91512f63c4c788b33bc44be5563e4c7828f720aa905347b1cb33e5a72504893ef125c36a858e1bc58a0ca15dc5e5aa51a64152f8d8d740840c55de1024dd43150ef50c6df21154f92746d033ba64295062951ea91de4fcf746cef40d025d9e877a843e51e3e542819682167e7b0d323e2ee2f3f2431b23669c0ca6a629fbdd0a9f12e25d4212e5da073f17e8ac6cf742bbc23c8dafc81946438a91b3dc2867f033d8bf4ba04415768d88f69869a3c1fe36bf4c869a3c23e36bf409294e444e72650c39fa3644da685103a690544e725d50be63a25e40dee4ac5dc5c8e85f5dc0c529032a67e34c592edf31b8291b32432552d3152bb89a3c2edf277a069b25e7b8f71271b206bb828f723a1fe56d3093ce6ba9ea5abb89a847b89fad8a93bc7ba7e7622e77a84d711e34e7e9f8dafcdab5)))
(br 121
(k 9 13 0x25af94fe1646d3f7d88c93f5a9f68129c7da5e2e4cc2a4b35aa329b8a97dc6dae0fb97a749512e275132566aa913f4553e12a8d16b9fae45067efb4b91553c844550253840c2c2c5219fbed2f1787b0c53811b1545a9cc38b89544cff29c46d154a8c39791727f1551b5d5249c45c3c8986d4b61eab77927097c567e9393f8da16d723685bbd66c90a57c8f98f858aa42e52e539524d53f218784bac421c9746ae4a708ca5b3b90a7c8990f3ed2d90aa5fe089a35528f16250a02898852948d5ca5c52a3a0a545d75212a4fa3eca91f687a2d1aa71193ed0f0a138cb5fe4b487a154a9f8b9270f925e2e27b15485fe12f3f0db2789ad444d422ac4b91347a356a22ea344d4b2d266938b5908a3a34a5898ff58c648b8a091e2d450d052f2d89b244fd471751a4c84c8993e85d46d051d8987b25c98a4aa558c3ddebb226859354e51d8d91708f58c2c4fd1f1325e8b92f8093726f2f2c6160db3f1871527e9729626a196859a548d146224b32bb15978a0c5626a112ea3ac49896644d2e9d14d9792528f17858b123626a58c88da5496a8c257151531ba6a5b2f15215d37a9495599470b1154683eaa447a965b13649251f49893e47b0c3e92a5887924aa92bc3eac4e6274a92e492a54b161c2c4555e15d9791a5d528529648ea2aa15c8464ba42a942ea5d628b0872555214a590f3435c92d29e93a7e9325a92a95627b15225a9ab0c8d5087d44d4a25ca558aee1ec7)
(br 81
(k 9 13 0xc97b92777aac44d8e2e4c77bcec13f9692a27e6f4e8a51bcfb4163c2c6b88a8f6d7909137c9215c903648a51745acb44f9f576ff017f054f8a563cedee465f61deab8981bcb35fc9c09564afe4ec73be163246493e8aad4414fb5d992a5176649ae09f59b243ed3ebb13ed752cb45f9e2648f95ac742cca58289f7884fd664fdf235e2a9f5f8599bc9f0fb4fa95767d8bc9427264a3a3ec958e3e412b05929054dcfac717ef70b5648b32d5a64557ed74f8779f23e64ebf1dec78582846ba94b382b1c14b0514a8d2d53e3c47c967053789f7daec16a8f2562a2554a4489f13f2d47566c90fa4691d15964c2c64ab29f8a90b0fa9f5991d1f42ba922863a4ca35f2bf8bc6c8e9ae4dc8ebdc7d9fed74f87ba951d5c8f91666f162f107ca745992d7c9f50ea1089aa4fa4e8a94fb4c2e89f1ed022c4de8d07d1ae8d25a3e94d4b6026f8284aa44468fa9f35de246c3ec4c5c92a45a4a3ec2da6a5638b5115809ae5d1f49fa923dc745490b3fe2a2020558bc55426f0aeff7c88aa4ef92a453a4eef31cf68d092c2d170efacc54ff3e97245c8b91b4b61627e96c5cd78ad644556646d157ca04908d742e2aff5aa7d7e14e8d1ae818a78bad446846b1c42d1b178a87da353531cf6bf1ee574ba42cf713e37c5e5a09a792646b94e815a84cc5c2fcc73d8bf31cde5d4aacd932f)
(br 141
(br 76
(k 8 13 0x3e45265e80acc4861e9f13625e7b5989548459c153ed704d27a9526dae23a9ebbc0fb97cf50e4fbdc12f4fcf61cd3f059ea3ad759b244f9de6b90f052cf5f61127f23e0a2a61ed71621f60a9ea7e2ebb0c9828a19b82ceda671fcbb7d84d9424a9b489878fb177051130f5788793f21113171924055e3ed3eb37b848d318ba42b52ec91aa4b36bb0c21cc3548fb459761175aa2c9f2a66222cbb26a4f6c24f60241692526433f1de4f94d54cc4da4c52713f352467b9af211e249d421f5525dbbcf642cc327c85850c0646ef152458919b577178a827e628aa34468a94553e80d348ba2b1d13e1313790e8d8baedf235c8ba0a918ba1bc9b3d0d729aa4c9cdf1d24e49e2a324d74067a950f14552232464cf55245cef5d9f566bf)
(k 9 13 0x4a89fc15a69f5ab5c294b12a5ae26a90d1d174faec9b8897d895284898789d0a19aaa42a4ff1727dee2543de6e1fdf69f14d879f6a96bb0c0fb055294209f649f5522544150f45a856211d46c3c53d1f52c14d32857214319324508f6285f30513e2e53650a622a4b92869b0f61b1c07b879af4d4a811a8eb0d1611b1543c5c22cde1ee8b1f4f643bbd420c9469ecc3064bbe9a875485d89322e7e6d13f3bd35a68d78e9ec6b9de4762f154fafc399de45c5352afb7b88287b5490f589f410b055292d1f43eb255241563250952a5928794924af92cca4a4aa982c5d8e18e26b0fa3a7c4688720a43a355220a8d508f958c5d7631c9a89f11a3e9ee7ea90a3bec85c952ab30fa0fa96ac64a21df6f9095598236629ec049ea55421b47d2028d548950bb96a3af958c5d7e1f26bafc7b8bfa3a4c3e57f0b176698f95f87cafe8e7b8bf27ed36ba7c3dc338e69f5989f5d880a4c599f28aa7d7f175a8599f2bf13f0f046b2576414955a8a12c57f1713a17eb54f93f4552ad70b18c8a127e6f829922ecb187b1d868f))
(k 9 15 0x2ae2a2172759a543252a31c40afcda31c82aec3c58e5fa7c5fa045990b25f0f3db24faa91f22fcc71ee63accf94a8858f187b1c2a61f310c72eca93dcfc31cf7828f722ebb7dacc96be4fab109f2561e7b827cdb17988fb1863dc8b21ed32ed3e6d07d549ee7e27c879af2b3bc27d7e27d77178a91f3bc27d771722e9797f2713ef7598af22ebb34c202935f9a7277cad44f843e5ef7216d75491710b3ec8bcf5672708b55c3c2a5aed364839cb445e0a8992f87bc42a4fa0faa996b2447e0a2572f87a2621e6d1f4369532d85b4d8ea50f78ba2a6199248cb35347ba2e59c156a152d322ebb5285797e6b9762fcef45e2a40430dee5dc5d66b5053c5cef2cd76a51055d8ef22ab330d925ad34ba1eec32ec43d27a4afc43c4593ef7a49023d9667cad63a43c87a7c5984dd1d3ef720a90b5c7890f2bc2561ed727e90a2ef75ab0c2acf143dde8b90f167056baec4d51778887a560a18625c3c9891e49d670113b0f6437b9a645a7c91a168bb5ca391735e46bb5aafcda09faa61e0caa97bb0c33867548a93f88522e82aa5ee42d2369afc4fe462fe2e35c5fc5d662430f193174f887c5ddebb3e84acf92ccceaf15242d66d70f92ccce485ae0f68f26c81acdee1f28a99d2a9f1361a72714e77c0c43a3e3ee2e8ebdd66c9115578a90be54a2c1fd2a23491a629d54a9c54abc19ca79f8a79885092ab53262a9f878b59922ce47051370f2428b94d87bedeec304fcfaa909a3ea7cf62a4b61927b0f70f3f84692136aa4f9216b35784764e8abe443d1542d1e1b50e3daa443df621cd73da7c8aacda64751748c8ec841af21429530f0f64fcdaf110e43e2f1545afe5e99))))))
(br 90
(br 146
(br 62
(br 124
(k 7 11 0x9194a27ee73dd26a7256758591ee83478831ef1d4dadc7983fa6dce5b839e36b14788f41cb713742bdd3ec3049a3dee20e519bca522e83a4d4e26c47966a514647a4dce0a38db9cf74f89f3ac418b24fa3d6ed312a20d2624e8d906b15b84aac45baa51e2131d518eb1cf1b3dc698ad9ce364bdd6b7236474218df638ba1684a8d3ebf)
(k 9 17 0x176f373c047389f5fbec73c14404c224e4e78bdc3cc9f9e8931ee9f368eb1f6f722ca3408939e2c930c64a7d2b071a65d94e5f8d779879b5d8621e83d3479cdc41e0ac94f83251f0511f015baa45291e3dd263cc7ba16799055ba3d52115738f36bacc39cf3648f760a9c42cf660a46618c149afd2a2fc08582cfdf6d721646e0ae703acef0529ce747c3c464f12a475a1475add7e1478ed74a92dda6f74fcac528f749847a947ba9c49a8c6d060a9d6229c5742c7994647b9d4a182a72fd275d458398bb478c11eef345a9c278de4797ea34085dc14f715182cf42a2b0afd0a2fd1e3dd6e6d1761d68f2dc5baee0a5f9ee166bf0fb59aed46810b3829057886497669946fb9fa2a2ec52becf3878989c4b37b86493cf71a67badca375d753e2dc5f94679a2c529625ba3c2de0a34c8d9f6a39b91541ceb2961620e75c15929f5483acb32fd1e51a4cc3236838b378a2a75a7c499923cd0723d865d0a727e0e237071eeb33ad1e16675a7d47054ac5c5f8f3538b751860a9c7988b34dce0f6f353b24738f37bb0d2a35c83b9c6f1471bdae51c6f73b0c166f3304699edae41dcec92dd363cc59b9c839ee7987b3061ea72dc87afd262cc51a1ef122e51bec34cd7519055bbdc7383990afb236f16488b46cfb3dd87071ee4dcfb39d462e4fb6190f5dbcd3f211e626e0e25493bcc3ad279791b3ad2a8f598a93ad6e20e85a548b9cea70f74dadd8222cb71469310b5190b276a3c25d69f5f851b9c28e0251ce784a7c4be02b7051a7e2a15ce727d6614e8ba1e9f212e752bcd76ef))
(br 142
(k 8 14 0x3ad1b4794673069accf947c9c599275392747a045189f69a142fd3253875aaca726223dd6bb1314cafdde4bcf75985391ef71274cafdf265098a0e75b0c36aed1e4c57e2054622d4e1ed0717eeb10f97a0a588d37b8eb1e25dcfd7e6d4f889aac83a9c3690f75aec75875c26862649f98afdde30c93aac5da7c478e7518eb2bd091773f46cf74fa0473a0283a5e2ece734d46575491a739829093c480a13275f884a93277ba65667114626c305ee935990142cf725e519eef341d3eb9)
(br 150
(k 7 12 0x24c77a6c59a3c0da8f17e3251eef1461b51e39cef1cebb2cacc5fbe4f223cb3408b717e4797435cf72fd1e6d54c049c9178a855acc39d0b55bbd1e2ccef4d8eb2cc2ed6e2fc7d9e6bb409b53e71146b9)
(br 158
(k 9 15 0x7b2ad663255d4d53e3dc2ed4a9192759cd533011e6738998b89916273a3dde1ce7b9ec64c1ceb4f880a0aab26a9f292908f149cbb9aa6566710a19f659cacd71ae1bc7b59c05321ee8dacd153ad3e2c47b9f61ec378f6b380a65a660873bcc83b5c1dd5e3fa643cc93c056675a3cc161835c9f418c128c9f3f81cd67071a63c63657e4ed739cf65920a790f33389f39c1ee7e4fb5d466964a542cd4a1769b17e2fce759a722cde65da6484a0e828bf2ee6a1768f5b9092ec45df67b87384afd029f3884fdf69f3bc4d93ed70bb7989f22c579c532b3105379020f2b323717618ab39c9f69a3c4d67e6b81eec2715983789f38acc8a9271ccc359c5d1ebf808295ee9b1ee83a7d72126d3090a46d73db0c09fcd5ce7b61bcc3ad3e1aeab1ee9f6991b49ceb61a3c58b0484a0a425f69c8fb2fc51d177db4d3e7990739c95abcf70f749d1b599f6bf1f61ec9f39d66d38092f5350520b17202839a6a6a0b4713f82a033513f7ba3669c8dae994a9b45c9661e67d97e2a5ae20e5959c0441c5dbcd4e7145880afc649761c602b34c8b3204116a7649865d8f32ec12c7383b25662edde7113252915408eb282bb778409c43990252965661ecaf9f72f107939178aa374154c051e0fb1ee73a3e5624659a647b6b8fb35c22d32b380afc97962162d73d905212d708f59c05ced307b6b88bc1dce0f73f3bd5624e83bbc79b5c5191623da6e7598ef212fb3cc27e7b7dc1d4ec907f2bdf635e027b857bec8dc04eb47845b5c75a3caf8383fb5c4fd16e73dc73a0eaf79b0d2a5d)
(k 8 14 0x39cd723c5991e3cd86f70d72cd32bf0ef08b8b9debf2161eed782acd321eeb33bd3621e85d947d9ee3ecf78b8bf87cd475a8e408eb5bc153e7109f1ee93c056622dae27d1e3ac7397e6b90f47c049f9d6fb21e809aef73cd861ee3dd2780acc4fe02d724e6b9ce7ba3da6126f760a54116d72bc7ba7de6b911e51842d7eef0f16b976b34c8935c834d5e5fbe4ef0f93ed7e779ef2b0eb479f61ed7e20efb3dd870f20e7bbcc41cf3539dec918641c8da7e849edf679b5d2a3dc9b0d75f8f72ecd7599de991f63c50f3ee4258875ade0a13cf134dee4250f3dc7d897471eea98bb4fcd7276f77da04849eeb75fa7c0d779c84bf3dd3eb90b32acc37b9de10b3ee4e7bcac499870f1f6f3579070fb42bdc8788f7bb4d3e2167dcac8f91e7dc3c46df251dd6214737d88f7ba7d7e2428526a91a4f0921290becf36ba54db4d)))))
(br 142
(br 92
(k 7 11 0x1de9b22e819de3bd563dca68e220281484fb1b13d73a1613ae781ce53ea314e485034993f07b81b9d3e07d429664fbdd870704f52e51d0d5617d0f498b315649c0deec114e4b889c3cf712187a9caf27ed74588b25cab24c49bdd66226972adde4bc8790743e7243ce32128ca688138bdd3ef3)
(br 80
(k 9 14 0x8bbbcd70f97792380b9d332f20287891c05ae14658c5dde14749146ef73c6c589020a380b9df21bd6628cb17793d4fbcc8086d25ceb8b84067f5d5244b9d6811624195d8993fa49b6060da75c0c3ad02a30eb80cbc4bdd71377812e0a899b4416da5d2266505d5190397a273104ccbcca3bc1dd1f2f2ec0451a261029927e8597d55f2b722640c89be65e1f2e71039e8f958a7e362067cb9c599ec23df293838839ee27dd71720e1f4f64c441cf54944cdb0320e7b846e7e9c9fc8f898a710a1f4fe47c4e5ef95bb4c759de09991a4eeb7c8f93be9a232a4c141deeb5b857c5459c9d330116e1e33f455274cbe65e3c50112731203151ee3de7a3dceba48bb1cc9ba16029f131525014cacca2a82988bb21692ef0a34996ea68455df434cbe636bf12e25d7e25c80aeceb478879ef350f73ae9280c6c4f62a4bbcd074591b1158da0f0106b9ebcc2dd3d4be2eeb1e68da0ef74f8bf12780cbc3dce2808eb3de93070ba9785d7bbcd6645cbf23e8dc1446c85829ee236b75fcdc79a0e8327e838bb9c8bf8dc4c4797e3dcbf4cc05f2c3)
(k 9 15 0xbf28c29d6707089c863613f2183bdc42d46839075bbbc27ce75190769992073a1e594992164a9d8223ec1242c934c0f659538c94db9d6f031865f88bb4d462271b3dc23d26d38391309cbad4ed32fd6ef90bb4b8eb3dcf34f87bd2566286b781897adcf3779392dcf30a775c1c29af75b9e683a7c609395b8b727e0f031039ca5e27cf7839e6b3b687b9e613eeb83acc9c96e8485ba3ca7839ee2ede71725e5b9e683bbc60a0e26c36a3d6f039e875a87030f7598b78189b77c1c4b9de2ecf759bccca3cc7589cbad6e3dd824fc29ea73983907305e71722e7b98227d3729c53bde0e3dde6b3040a9d828389b20eeb5bc0c9787bace0e205e62fcbb5bbbcfb191de81877c0d17519178281c57e8117e9f2064f838a0566c909f4287d136857c85397e9f09faed4e57a3d02b71023bcd73dd3748e6a1773f0f727a48e72069b15e45516bf32a665e07d5bbbc0815baecc3378c322682adebe69a3c22e7ba7ce23bcf74cacc4553e5196609fa7b4e06d70a323d02234399769f388ef11e6ba7d0a4c5491de7c99532bf8d840a8c47c6c53bbc4f946539370311e524e24cacc46d2738a2e3dd277cb0c3dd277c8a726e0626566d38388f25c9f3e449e5eb31f24bd2759bdc8b88f1e453cbc1f502a3779174bc9959aede701)))
(br 150
(k 9 15 0x1872b1865dc5e0a2725dd24ef7ca84a386bcd65e7b9df1917e7ba562fcf77c8f777c0435c8aa7d721352ed3efb07dcd53e2eddeff8c8a4840aedde2ee6b190f7131529a9f277c56023dc2ec5da7d7305176ef0bb50be497a160babf7c9df018d81a69f8bbec508d74d4ef45d722e4408fb3ad3f173be32ff0d75c820e7a35e92b98bc1439cd7549664bddf0122e3fcef5087fb4e02f99ca8c13ef713b4dc95a0c34cf64d9d65d9c53eff21217eeb11ebb7fbbe3222f050714f952f72568bbfc22651aedfe25ebb8a8bb84bbc525764c555a6828d2fa4c5d059cbe5423dc408fa9589f9f6c2a91398a92f2fe36f925e4be2a9185fced2311f2f8dbbe02b71174b9138a8f77c88bc24f92127cbbd7625c45d2e6ba2c8a9175da7c13b3e93b46a5c8f25ea15dbbc49d5e25ca36b9de49deeb38c8739aeb316623cb35dbbc22d66618ef166e75dcbc24ee7598a927c39e5eef12773acd76a316e4fdaf131f211b47b255235c46d1f27236c359bde02f30d717e6b92eff1ae3ed7f171e67dacc5596e2cde628c799929b2fdfe2bcbf27279a5e16ef8c8af2fcd714625e42ff22a4b8ab7fbbd72c1)
(br 130
(k 9 17 0x2dcc32724bc9ca571748d6e247072dcb68bf41cd77dc6e9a6d11659a7443c45da69f21e7bb5c7b9aec907b6b8d744d1764a8e5e13ef92729d1395789f13e675f8bf30dee0da3da153940daf4d8d8d74e40b321879ae46d231265d27672c304bcf630df721a6b260e95061a2dae24d7e1ae42cfb4fcbc6b89d4fc6d46054c7edb414e45b6829cc5c47e9a1669d9cd241aec327e9a30c9f0714fb5edb2183ae42eca3a6e9f5f88540dee26c534fa9f2068f6b83ac9d4fc5c4ebfc6bc6c35cf68b8c9598952348b9f53f2f5184ce2e90db49c9394567e1ae8b1ee9f5ac7dcfe434d8384adee45dd61d67bcae9a4e845dd75d0eb1a6f795d34fa9f13aa695d13f47cf65893b0be53cfd374fd34fb035bc648b83e51546db65e22a4ad171a6f99c9f56e2db3f3e422e67178387c953410bf3de562fdf223d158ba3422ed322ed79ca7637011664553e6b91744d76454d31668aa2e9f1fe7bb24d74a85f9ef1748c22d7e5d95f158091716640e2627d3f40e2a294648b35d9bc2ed66758759f7395287115f75a55929f8bcbd4627e9f3dc40d354fd3ed70814e4714fa671714a8ab9c5f9ae3dcd70df17598b32bc9b8b3a3a2ebf09f59bdc4553ee7064a7ce730c7b9fa4617448cf64d59b5d2a4fcb322e73c545f95e22dae4fb0c45d7e2cdae1b48173aed429909aa7c59d1d7e27cc97b822a959aa0634e7e9f6b88aa7cbb22a59afcc38b835d2b1573a3e364e47bc7c7bc8c3d86f23d864fc6c1cf2f8aa3639cc38f91546d1f54cfc1d66f24c759158da7d9211f1b08f64bad8640451b5ca769c5e0e0bb36a847d176202bb8d8eb4062a54cac7584793a3ea7e023dd1b1ee75b0cbb50c5c2727d25e739749fa366d50c0d6f3d)
(br 158
(k 9 15 0x117182ef13f2bc5d9de30cbb738a322e2faec73a2d7e57a665e3bc7785dcfd0934e2e8112f48c7d9f91769aa56e246ef1374f859a7c98966bf4c8bf478815bc5e37010d38b9ae0995dcbc5dc6dce39cd76091b4ec4fc5c5da032f5bc0c27da65f8bf5d9330bb9f95e39da75345c132bb7790135c4caee6b2f518ef27c2e8e2810794f95245d030122e176d381a843ca7e848812a49f699f56eff2429d8a93bd03978d322c64a6c698d712a6bb4d3635d17213bdfe3ac9f0a72dda7011ced72364ec6b91f1b3ad2ac98bc1c9185da85ce1aeff14e11aa36bc5d16404465fe73a42142e78baec1e4a37fa0eb94f92745c0fb4d90c1c6b85dcfdce3c94630ce72ec05662e4468fa4c87d29a8d8c89b1f493acdcebb77890a569fd347392b58d4e25625cab9fd349f975aec924e8b8af27e8ba5e0e23ca0975ae45c992364595e5d73b0c505ae779174d5ce18741282e722e8d83b052af3)
(k 9 13 0x25425f0350adc12b438c8c944e02f309f13f2f28c2dd3ebf0ef978ff16eef5fa846997e192ff187070a764986f32ea563212b07087db6424abcd734d1e61e6b9948838c379a543cd732112a3fe427cb06aa27c7797e73c6c2a49f61c1c7784bda6855487fd853eb71fec198847974f91825b8f313eff8c879a4c79a7d732124230c9b9a6b7549f31310727da635d0761a54202e75d9033bcf960880c5cf969a8e721a66ba7c27d197f93f34e0680adc2568630c4faecf20bb411215cd0d164067ef31de40e563fdae79b06ba1de7cafc3e56ea31de28dfe4acef7992183ae44f9033bd463be5e16eef5f849de6971fe43de6930bb7993f83a7c81ade4319a69f48da0e3bd823cd0725e2ee7e3ebfc7985dbce429f1af0325e1f5e6608c15fbbc8da0e30de63bca341c95986f3a68af3fd033bd82958c91735c91a2ebf2764cd2a89c1c4aa26f30fa38cbe022fc255af0712ba685da7ca72be5e89843cce43d195552e5395f4d90bcc6b92157857bcd177f8d78182472179abcab77b05728d))))))
(br 130
(br 74
(br 97
(k 9 13 0x99a46f70a97bc7c1eea9928c74ae030f11b43e6a43e6627b1595b9c4e8c72754e3dd6639cc718e6d54cbc7b887bdd524e8a6bdc9d5c84f9af3f0bf3249f7b98e2e5af4d13e525ae9d8da144bd2b8789ec5dd627f0f22eeb928f9454850bf8b98eb3116488d74e53a3ad0ab118e3e5ceaf8da3c574eb21f350a1879af2305fbacf736b244f9ae649232a51b1ba49231ce87cacaec5c8aa472f12b31e9b1b80864aa48519242875afcc743c558ab87906f754d347387d50cd72cd237b90f15641bdd1775d764a4ccaf17e8b9ae73c6c9c87364891a37010dac954bde7a990852a64a5c8a94681bcdb1b07b99a363246f7bb1c508fb4b8de31c972a5933f0a92e61e35cb9378a92bd0648c5c9bc5d4b84ba9ca964c844ce4a909011be36f9a69233ad1b1168a92e54cfc8d89f1928f75c5c579237bbe67a48cc925c6f2425486bc851f4b975111ae53890b5cde48d2e43c6f63ce49ca3ca2a6687a42246a12469e9f66f9c91113f3d4b9c4aa8c92467b9f739a49333249f8ca153b07)
(k 9 15 0x972cc4e891c6c9fb4d6622e22d71ae8520e7b91b167257384fc6c8392f4fd077dc842cd07908ab9fc944fd1b738e7499254f4834fc5daea31217f869a1e78b5e4a47d0f3fc43d1fa986bcadfe7b1011f6eb3687bbed1f4ea7e222064be7e4948f2728aa8d3f1706f23697b4d3213f1b45d46d72223e88f1ec9f05396cfb3dcbe9a07da7e2f110f645d3f1b13234cfb4f8a7264fb3dcbe7af7054c942428c9be72fba683ee3e91bdc1b53f1b1d68dc5c3ed3e3ae2e97cfe7b0759b242a4f64983dc8c3d8df2f21f0b808b3233111ae1ce3dbdd672506f58858c95261ec41c955223c9925e4fa16af24685a36b380d34da13f1911346515529332f06f13e16ca11666f53e7f01a6c6c8c89f1bd1921697a4701a6c1c3d87b788b37392b4fc3d93e1ed0637bde9a48c47946a5216919ec2467b7ba164fdceb3aec94fa26454a2b1b444919522e5e307468b30da2e4f659c6c4b9671107d4f92610a4ba7e03074eb1c21e90d34909d75da490f0ce6391659c56023c46995f159e91945d2126a7f93d64c55461d6c91ee87aa43e4b37887f21d523dc2ceba549e33f3ad1e44d1751cf42a454a64a32a824cc91f74d9f9ec4393eeb4282a67e7b1e2b310e4bcf68593eebae9f4558d713e6ba14f107b958ab878fb2ce02a94c9b64a1f3251b43d9d685454399528aa344fa2a167494055213e7326e639af152a54635ca318e4bdae7b18e8724c809f6928939fa7d0a0aa27cda732144be031512543aa51f4d09f21e8e7b9ae27e6a0f72f9583edae7b24c9f9f895c55ce10e4caa447933158bcf63626622caf879ef53073bdd1b8b83dccd1b9587b09f8dc54eb2cc9b3d21e75a362cd158b8b33ac51ae6427d04cd1b95cf50154a3622bf))
(br 78
(k 9 17 0x75a3b1723b035b88f4f423a6b92346e7349599524748e9ae48e733d7cc1c8d917758a6c7491a268bce52b35c56e3a9598c4e5ee759498dacca99eadd863e48528c147134acde3e586b71ef075558ea1139575212cd033e84fa24b38b8b335c75a7d4e27ca30eb978a74760629c42a253eb76490723c888a78384bbad6e9f0b79f8b741dd627290c1c8fa5e4f67eb77b9494e636b36189c9c41ed1e30dae1b50750934186539ec4dadc8ba3e7230cb729d0a6520607b97d750a20d37025adebb5b29e727d14a07d51ce51159b9d8f191174f91b1cf2b45d52028ce6568d9f489a368f35df24ad2320e2a67f1b0738dc5d6623a0fa8512f174fadc46d2b45d6ea96482dd07398b74ba7c8391b45c8da7d6ef911748c16e73a4a6b2f7b83c8de738dacc7ba1e8387d4c9775baa58629c2dda60fb1b37acc46d5e34c8bb9d6619445d1348eba48d1b7c9f483a467c986a15b8ac508f93ea145ba5c1aca111b4c91b8ba3cca2dd1b1170f7238396e34e37394b4faa963c0435ca96187b2958e1fe97a2c53aa454b0c4b94ac70a929c9f879fe2a49f2cdce639ee2230cd727c3c6369cacc42b1c9fa2e0cb39a4a7aa91ae30ce73ec34d16ff9c91f3ecb30429bc9ad7a4c860e20e3ee2e1fe97a1c936ba2c73acc45a3646e2e46d217da7c1f4d7529664860ec75193f3ac8f91d46d4d4e67e48d2b40c959d717ae91729c75a36c3a488d9d6c335e42b312baea4273921224de4ba7c3d92e81a722ab3345c1664b924519c9f6ba1cec3a48b339e42c708547c2568dce52d80b1cfa236e727c8bc0446dcf2b61aa56eb9)
(br 82
(k 9 15 0xb3054ace5a89036c0cb306d59a9a9f8c845d2baeacc95aa44191746d3e6bbe64a7d20629c27e3614ed328c7f9fc1cd713228e321ec9f2a602f759b24818a71cf25448e721f35809171ff0322f011ce6bc6c27ca93ec950a1426d1ce6b96635c8fa2ae71ae73c6d433d0a735cf608dcf4de81a04a925e4253f92acdce7d4c88924a7d3fc599191672544901494fae707721e2e45ce759b5d4634c5094e3eb9c3ea4aa91634fc5c536921ce8122e4c9b67a13e739f45089cd054d3e9b63303047cbb2d03f9b53225c832ecf54227f174b602f95baec87a566b95d2bad7588519bcae952d34f88f2465765e7b11e51a7de21e22ce725dcb4478bb4ad675d7388f13247d7442da64ed1b42cde9f0d39ca5ad77c82045b9b69a28cb7ae9254e45d97744e7227cbb92d75ce7d8c86d1f41f50b1b41c8ca9a45cf99688ca6e9f3eadd42237410bb369f254c94378da1849911e6f2690b0bb36c6d420df2f21e958a98da7c54c2cfb4d16e23c39e2aa3458b31528f92899a8c8da4689adcfb2d80b1c21c9729dfe40cb3738b32729aa7b036b8a7a4b2d2358e1a6b311ac783823516a711abb237030e75daa49288b29d1a3eb1d0a2ccc74f47b9ce3ed3e5987393eb38b925638c70bb3c4f241c5daf2d1ae7395235e0635d0b0d7278a93f8b337b9c4fd1b6ba7e2e42c8d93f92b9c25b1754d0e3785db9c6faecbc9ca2a8c94d8d8409532d13b7bd764a9f639f5462a4c71033d0a49bd662a6561026f638b127e2f2d09f8b8d3959414e53d818e72369f639f56eb9)
(k 8 14 0xe745e2229c8f22f1b1ce11f152262f115d88510b1b27aa688acf62f115fc0441d8eb122a22af945d463e5030f94550229cdf1720614eff4f8b19bd471ae53c8df2995d9862331548c899134c91326692f963839a1439e7ea927e91a2b1713721d170de732a602f922e54b0c4f9869182fdf29fa387ca7d3d06f4c90b018b848e9280c5dae3e43e5334973aec8a8bb7cb1e362a4215158eb1e0ea108b31d421876d548e731d3618e9b29c202aaaa57e6b98e0b26bcad4f150ab5f9331ff2b53bac8ba4253666971fe47c1ff4d3b9ce53cad5229cd78198e7b88825d869b2bca708b53c5c45a429f14e42aa430c93428a4c3cd778b1e0eb9))))
(br 82
(br 158
(k 8 12 0x9f818d77c9f42046d81820cba3ece5f2a11fe79a065b881a5cab51822ea36bbfda6b90979cef324e8d9d61ae4fc5c4ab9d470159b24538ff5c8d339cfa12f4d966e70a9202b3739f47f880be51b73a853226c265ceb31feb91de7f859bbc8dc0dce7d5188b94e20537012021a66d818e777902549f44049f8b8811b6060da990f641975f2a15b8e713f73acc29d1a4f8b3285cf1712f8c89b2cc889f5ceef16615e73a645b95e22dce5d50be5e6bb1ce39d2a2042c9027d1354448dd05ae95818958e77991939d767d1e6b91e673a55de35c22daed31ae57857cacf315e0fe7d45d46d773895b9c919ce97a2ed769a55f2c1)
(k 9 18 0x3be625c8ef1335bbe4b992cb450a025ca3460873bcd015d88d982e78190f2ddde3cc79ae477860c3de73149501638b7305f27d0d741e9a3cd560fa4ad1692b5d723c501217072028f202990f139cfa3269a1ec5d46bcd8e2bca71a631ce78c9f4639ae1e6c78ca35829524a3260218f191fec94a8ff2131922e778bb7cc94598b36498f010ef858ef45dfeb99688cb1d0118e3cd829546842ddeb940435e0624ebb7789dbcd8f19096bcd8e5dbc42769fc951979a0235d82166ef1df1925b0122e77c9576e71fe45df2d33ea8c224a129d765c8956083692b190875d98f0f14628d2a7c8f94058e1b446aa576e71fe8186bc95f2d33e8265debb206b718e951e634d6eb90af28495638a328576608f3176639aec15ca344588b6390f0a73be628ca4ae73c40ba8d79a2c798989e6e777877b9e06795d8b9131819febb206b769822dae40cef5db9c7cb4d827dae8950c72edde3be823fd4f1909fbcd921f5e32516e798ff41c6394ef346822daeff6984f98e6b96e6d0ef519f5e2b90c73592a116c72e8bb4686d0d7598a9639759301a68b70bb77c643bdfeb91de112f335cbb0fad31766bd05f32502cdcef30ef2cdcea35d8c90a12ccbaf31251165dadad68da3c378fa64a8d8e31ca93e56f0196cbc5d96e3cd720a0c0cf969adc262e7818f32ddde28c6bb4df2c1060bfcb7818ff3ccb777aec978d37c8f30f96092d534edce85878c94608f13e5a72f10b9fbcebac73e842ae48d8ef79aec8da0e4fde6c706b98f193e835dfe79d757231cd74ab051a2e4b7176ef1e228c97ade0240492a24a111a73a167d79b1e5b13))
(k 0 0 0x0))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 112 (by decide) [113] [101] (by decide) OMA.W315FirstRed.r_bits112 OMA.W315FirstRed.b_bits112
      OMA.W315FirstRed.closed112 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
