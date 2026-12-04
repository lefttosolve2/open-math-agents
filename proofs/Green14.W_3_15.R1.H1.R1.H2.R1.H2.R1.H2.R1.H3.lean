import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3`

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

def rootR113 : Nat := 0x2000000000000000000000002021000000000000000000000000000
def rootB113 : Nat := 0x8009e000000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 108 ∨ x.val = 113 ∨ x.val = 217 ∨ x.val ∈ ([121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 < x.val ∧ x.val < 113) ∨ x.val ∈ ([115, 127] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 135
(br 99
(br 122
(br 100
(br 86
(k 5 8 0x58c2cfb25c8711e29df6730b14792e12f31429ec4bce63ec8d438ef4d6268b)
(k 7 10 0xcd30c4a99a8d11a12aa16191321c9560a944948cd344bcb52a29b194949f83db0e932d1dea4cc51eb110e25d2a334469843d9f51ea925e49cef4a92f08f3ed2b4d369311394652a49ca958d34fa505354553125e4653158d351aa7097a94958c8b1045a44baa51de54a565a4e4859df7523249539549df5f3e82829585cbca7c14da4e49c94196a6b4f283250a99287b77cc45488558d259ab3))
(br 88
(br 82
(k 7 9 0xa12bb2525e9987d30d179695d92d4450d5a42cef26e97a363a42ca911e56a365b4915d9795d4dc56ebb4318292d263a11f2d4dd2f26e972869b1915a234a9979493bcfd2a6b229ca126623ca74be928da683c8e630d2e5911a7788d53b963b31)
(br 75
(k 6 9 0x1194841ccc385885235171d1f6083a6bed86235172d08d45a4c0a145cde3a13f56e82ef0c38ed0e422171d536322eca68be534e6fb0e644ce92fa2ca4a6e50dca46b0e5a5d)
(k 7 12 0x2b49d19639a346594e4b23a96a3209384c9d2f11f2da4854ccd062a42a51e5388b11aa765d1c5390653ca746a4e622aa8f53c3e9f64597c4a91ec39f9eca09254b68e14e7710a87508932828c9ec22d5b4911625845a150249d271d3cacc1963da44933c88549d06c1)))
(br 82
(k 7 10 0x1f4792842a4ef989827b12d50935524a9989830b0c129a60c666a1f6c113985a86b2952a298829e92c123a9ad44929961cd2753cc4f226a9cc6c255865662f0b50cbc97861a84c19a829e5d9ca8445b0437a5e22cbb9fd463b132724e48598b4948885ce54242ca93148d11e5998a9114e3148d89a86a305)
(br 97
(k 7 10 0x2e4a91f65ca844a9434d1424e8fd4a889254a166acc59b045c98244d422e459a7453a265ca85031d1723c9212e94712a66d344abf41773f455425c9768205d255722ec95335433f1424a99b4d19b319aa342cd3a234b35c9524d4972cd4305)
(k 6 13 0x872545cb3417d7222c8357cfc50a42102c574c7490857972cb29e8b74865976cd3f4e912a90ab4b1a9ead91d4b4a1c86d65d0e645a0457a4e822632f27f210e68d99653d76cd9aa342a4bb9f92f05)))))
(br 102
(br 93
(k 7 12 0x2c4a51254a84a91325529ec4a8379353cab5323c4fd2343c64a98a92ad25446b154a8703ca1c5b5684b11ac911a38b0d420ef8e9fa82b447ecc43f65f2558a3c9a83ec4c3891ac39f850a94b11424a8e2c3969315244a93152d0c8727ea3c4c5092ac384a5c7e98a1cc65cc51a9f)
(br 101
(k 6 10 0x4d51512ea90a18a9d2af126222ad212d14b9112855ea524a1fa88cc4a5478a50fa50cc526b115b4cd432f892a6363246989e45c94227506c512d41aa48da788918c99a0d5e9f)
(br 125
(k 7 11 0x8aaa41ec4a89592b0d4a26a7b5688d1fa8a925889ed52444fd1fb2558a3c455355691161935254d1262ad5290b444fd58a5c256929288a91152cb42c54b2521288a2b3339941234c324ab141abc508fd4a895888c342c9aa624465a1e3474fe4a7b5291149492bf56245452922548894ac9592b3)
(br 133
(k 7 10 0x96c24439a22129f25ce62e4c549861d54c510ed159cdc4b45cc247b07150b0d2e1355c9ec4b66e5c9cd3e284c5212b9498b10f6a515a52a6a8ab2567311660b94fcc43d92a4498aa52ccf2294892cd9325)
(k 7 10 0x16264c95151625ca349293f8a8a4b4468c960aa90ad4c94a1e53f588ad2f4424d1aa8499e64ab129662fd266a0852cc5fa262b11a298a9612ef131438a54784f8a52c4a947c94294a94793f313d895314a11433112a3a5315c9ec2844ccc5fa2e6128918a3bd42a5499093447b141425de50ac44e92a50952284957eb0c92b25671b)))))
(br 142
(br 82
(br 88
(k 6 9 0xcb2168f2623c6327d12e1cd2629d0a6587921299a5c8ca62a4a34f6b9097368631ed2fae8972348fa4ab48c89723cca4651b0e6cb53a844791629c39a3d1a2b4a19ed2ed1)
(k 7 10 0x149284f11725994e8d9767927253d965d88a9e24ecfc37d3c316d73745c4c788fd3c57255426f137ea174950822e6f0b688912baa107992d4448943493458b0511a92878a34a795baebf66211ecb22292a628b628cb14e1bd17479333dd6e32f7))
(br 88
(k 7 12 0x13730eaad10fa14e815ca143c95b41c943e883235d21d5250469ed4e0ca7b49a1572bd24a127234fa235735514e3ea152591820c9790d54c188ab4a4972689d21273785925345fb050a74688f08b25d66c36884720c1fb5b3da16975c822d0ab92bd42e5)
(br 94
(k 6 10 0x2e415af120c4c42d722749962c1446a3211a8b62bdc26260a9cfa1869f0bb61a9caf44829d0a8d08b1ed4e4f91d72246f14455a2bd8a7907b22c4fb157227278a2d5ee9)
(k 7 10 0x3a58abb0690f311234e6ad0e550905116f70cb46906e9628e956abc858f7415fa1d51526e4dd2fa4c151a28305116f708b469374fd06e962ae4524a1c8462ba55a414c549462ba423577133e9313a4d131497a2a20c6f62ab52228422b492e913495493cab450d1ae957a6468898bdd13102b914225ea727d728d7e853b041752e1753eb97285c92e8b2731b42d3ac3))))
(br 132
(br 130
(k 6 8 0x2aa62a94b319685a5c9188d3f4c52ed4a11b35246fd4bc4c858fd42d2a3f42ceba11e73a3c2d4a24652a7d8b25)
(br 114
(br 75
(k 6 9 0x4652aa5132b311352ae48889ba928744ce94c8556529544d4aad14390a52989314592928eac943a6c9df64dd2126f2952616b1)
(k 7 10 0x141117374d4439d249563331622c4f6324b1599314654a1ecb3216a51625994a5b27d7426477a955a48d294952a2344cab64244456a65d253456890d0d2a8d42c9287b98bf5627312a41d322cd922554a49459d7498bf413c50907590f7434ad35622554949537858ad2959727))
(k 7 12 0x4453e1e6169913e85a94858834aac4458909ed0e0f72139b24444a59685da1c7ba7c32dee1768d89a966ac51ee143354452a0a14d6268d26aa089726a96b068e4d6869fa55864d47d284888f7262879aab5251eec51234d6aaa4a4a954c8526b295065d7662f70a14c66b13528509a3550fa1f5478ca9424741aaa32952ba48d3f41c9562fd)))
(br 137
(k 7 11 0x14b051314391efd14e18b059c852c14fd54a4c78935505fa4960a5662a22b411e22362b2922b35a7862c147ea0a858d83162b410a13162b3520a629317ecdc72a0a273317ed1ed68b1ca26aa0d3e2a11aaf8281f647052621f682fd588a7c544c66afd15114f493451a525630552b2c53d3f0c52367ea7a2e2a21c50972265a28d10ec582823d627d12ec314158a1c5754f43a95fabb)
(br 97
(br 126
(k 6 9 0x12d68ac49492d4d5a249d2daa92925296d6692950b17dc648a84ca5e4ad65662c4f152c942645ca350e215250a739b941ed7253a956246def31)
(k 7 11 0x5ca63351ee4ac9427ca55cbc41125cc857a12550e1654d652b1525a23642243155c893a752d23485c45a23dc59d652f24e2ce1695928bd294b10795e9627114a539628d98921192468795e8f752cc632e508ba789a9531b1665cc2e6e09d599c44fca53e966a942e4b05))
(br 147
(k 7 10 0x1d3250bd60c549287dacd925e962e51253a4b1658fd3a4748e941af4b17dabc0f755495fa494929fafb72892a4c578f641bed7ab9149496162aa8cb948ca931510ba4bf45252585d652a2ec50e2acb9782e5f653857bee3292bf562a5)
(k 7 10 0x444e50bd74c942f494a352a74c5421cbd2349f4a9ee4e5292532558bf44e6364a60e272b11fa62a7e4b050ad3148d888729cc53838b953e790a992ba57a0a725a224987992bf420c9708342a4dfae5588e510baebf4778a94f9158583ea7c449730b7e91513592bf65e87065a34aec65ca2b665d75faf7056d745cbed2508d1e6ba7d12e5091aa77eac54b31))))))))
(br 87
(br 119
(br 102
(k 7 13 0xc514a6a88e93f494ca840e6b52344a692a14cc844d8e611e990a14caee4e10b2ec5b56942994b90f41162292995084488aa475550a6419723aaa7a929f682fd02ea36821498a91548c895a825a251a10f15508bb0a6cb4bd05324844bd05aa2472158bd455e6a2ec4f6af1b4ce824842b52e44d049a9417aa85322164d51da4a854a194a5524b94f4f54956309)
(br 88
(k 6 10 0x5246a9cab909732c4baedfa848e5355733d127425fa4ce3b1920e9392741d7a5dc9422d2e20c791f4a949c93a95960eea55d9191764bc8582f5)
(br 137
(k 6 9 0x8a97a9b0c12a443c55aa8b0a160887628b6ab0c17a87d2862a2357a3142ea529aa34bd475563d54abb)
(br 144
(k 6 9 0x39c54bb16aab16a49dcb090ad16aa12ec72ae4bb1d02e977414689e8471f5962b48d1f577414c8a189fa65765d8ebd411a4cc55968e897574a714191b2c4bb05ead5)
(k 7 12 0xc52e49497a6aa3a91056af455b14b98a8d52f5662349918a5c9664bb55eb4124e3545ed062a7ab044e95a5297b112528c915a088b2ad8a116d52ac528f56ad6582871418a87d8889929488a344f62a529aacb115a0a225caae4e182d50c19ac6435573417a8a1a5c4ba7c83a644fa16a514a88b14c115650d2d468974faee1295)))))
(br 114
(br 147
(k 6 8 0x2949090e56492c852a74acc3a57a24d82304ee264a508974af566fb22a1125d21d82112bd314999f6c13baac28446974953a4c623474a64a52264aaaceecb)
(br 138
(k 6 10 0x5eae430d17132162048ea35116286f444a56584cd16a560ba46595641a0e22c505ea89b048cb0d2e17a8b539744c8a75293e6098a4fd4329d869508b42d8255c9ad3d862828d4458a87)
(k 7 10 0x1563dd36bd3143bb2c569427aa32a516a50acc9a91d979431f72f52862c760e2f64623abd14e5e88ca9c46ba596a5ae9cc50d16858b128258bd4a1a7e174b13a6831d6094713284aac899492833d918d5a1a2c9ea3ea1a7d962272d1297ecf4294c12c65a90bd41828ba3a871961a5c82a4a948c549519618ab32c4494a4b96c48e5a949239aa2e26232a510f352c5eaa9)))
(br 144
(br 94
(k 6 11 0x8ac940e94489b59d8cce26c8913eb33b89284b27c6fb1a6e0ecd08b2e6864fd439e8a1b55d31d22a4fd1d51dd3130fb8a8a7254c62ecab112fb3b90b0de49bed6727)
(br 102
(k 7 12 0x13f85a05112340979f9c50246a22c30a1918a09d2671de7e8392726a88a345091a634fe2a9924a142b3a8723063a1a5dea74b543ee2a3ee0e3d4236af1524a4dc1c97318929f7073b874a652512ec326afb9faa44d9124389aa9a4d62b1f22a50e469abd4a6a22197159acf6ae2541aab946aeca191f54b2d0b4b92f2ec84a4a9b83a7c2d53685888bed862a4bb09392c2daab3)
(br 106
(k 7 8 0x11d2e52524e16727928a6c9e331513e5d972176b39292d4d45da4f4d8cc248ea4e5695249d156591d234a942c3b967275cba45d8bb1775b4b8a94f45d84ba2d97439191b1522a532bb59927116971324aaed82f5)
(k 7 13 0x19661856692c34a89d92884a35730527e5984a92f59c9e2a41cb38e84a917156593ead0c648d432c51609f93db1a871d45c55821359ea844d5f69f0a1266922664ab31278aa5586b51054f89f4694323415e8246a54b327ca94c84ac8d6225e9f2c411c7d4c9624fc8c50d274cc55961424a976548fb4bcfc8ec55861871d1863ea3a9917693ac582f5))))
(br 154
(br 79
(k 7 12 0x3c491c24f523a84a324654219b1f78905314cd88db447c5cbd67e5985c8811e596f591d048eaf432d9a176cd43c5422aa19e88a97287173054f69e45541132f1444a0a2a78a233d6689ec6612334a7a3e8ca12a1050a358684d449fa47417ad5c1e2cd47692222cd475099e9098c91f50e4af7)
(br 89
(k 6 10 0x222872547ab048da167d8fb668a8cbc1754f1d5da9428305464f134a1649ca7334f78eaf4438cd8d892cbc953361625492972795db54a388729c45bde3625c1da1e1618a5552a92c9df6c3)
(k 7 11 0x2b4d5294f51154c9aa5285594b517ab2c349aa7a9113c54ac51fa468fd455aab9040bd52e3dc892554a8a90544c959fb0c30d8a3ecc37a8fb27e8ab0d4224b3f24afd0aba4c568288b345ca92247419284495138833d05733f48e0a12b494641724abee4e2e49522d4f418a885a9429e7b1588949554c54648aae5e22267bab493a2a556229546582bd)))
(br 159
(br 94
(k 6 8 0x3f474c94415154959a8e99c82a4a28305496261aab9314b594ae98e9dc2a4f12d69b2ee0a564c58a866a6c46aee3b07)
(k 7 13 0x11d0fb3bbd4505157a8295766198b1d3567a7910b4b97613e776285d1254254140b55730509918a816a878b154ae910b6aa0e216c328261a12d54ba54a4972929258e91f496823ed8608150c2daa284f152b348285652b1520f0549586186a0bf4628a561c15150ee83c96262925058a505722ae4b0523e7da5292925a0bf430cfb50897a0c559a1163a65a92b54618d52649f3b8c34bc1492ac5eaa9))
(br 94
(k 7 12 0x1726694b254645364eac81dcb37dc9e5e7b8c18992566bf449e46141b3c9c2eca0966fb93d652a0b993d059a1174189c544a91520e8b24683a7c78ace9e1264693e59ae59a132774545ed165dc1e27050e6246529ccbb455273c8811c59a2e562102b330460a95d31d)
(k 6 9 0xcd16a8118a2859a5ac147e8cd8e85d828fd3342e9ee6299b1d40b0c7ea0a10e37d051d569153056a991fa8293e15a79286e98e88e9e4fb3c58a1e49524e78975860fb939faa13c59aa5)))))))
(br 83
(br 93
(br 132
(k 7 10 0x2949f1a2ad0a1c856a52c7412aef18250cd54a4d49aa829564889bbc98a27352552146bd4688a53462613e81264a51de68a352afd0b39aa422d495235a30523228260a566a0fa5691b470fa4689556d0e42d5)
(br 96
(k 6 9 0x30c5e91752c748e9de5686f3242af21619e57b1522e2e6425eb542f4d58990e1869714aa14abf49a89aa1c958b899356420fb41262a5325def5)
(br 141
(k 6 8 0xa791752b0c52c4c479213e90529542599d31d059c754a26af13a57a44c9aa1dfa55d17485ab3123a153318b864ce5317793118689a866a26b5751e42f5)
(br 60
(k 7 11 0x264a556888a94c35ec945ca261f48d26a8b9173be233d529171134c92744d1a52bbd5a08b3ec4c90b0d7b1517a26ad189c1468826d32d15684da7d6a0e2c35e87d285433a4a7a4eb352c7493a3a13d46d051d8b9314741751a4c9934177846a0b479094f1925293e59d466af5)
(k 7 13 0x9a8d52d47aa36429f0e921d4a173216aacc44ce952986bd1137e91382b4482894bf4f54747a9438ec169244c829ea5d0a57e9a2569ea879a87aa1e2e551d211afd1d2bd02b66b153f50e74a944d4fd43a4274b56621362365f2108d68c145297ae98e890d1c7ea6b2314221e2e77ccdea11ac9262a50c9528fabd356268b)))))
(br 69
(br 137
(k 7 12 0x2949194a1cab123aa5988aba8f2113d8c9fa3f552e5141a78f5262fda3bbdaab922a5a8d1529312948e9aa7ac8562cb23a4bca793968c754a1faef23ae5588a3c64556327eb9442a728abbdaac109aa46f57791590931455cac90692c4f1234c99892374898a6a7b27aa7a6f1d4bd4a454214ca348e23c9633123a98a46e95c93751c9794798b94fabd)
(br 122
(k 7 10 0x3bc7eaa44851a5a92158b2c8e9354649aa331d2664565e3a63ae53bd4a23b192664867a98bbcfd589173bd2108550a1daac10da2b66a12f56cd4368fb192a48a9528d8b86d1f48d72899c65254c45991e98cf5dec9)
(br 132
(k 7 12 0x2cc64c8c1a31d52a0a41dca2329aa1daa125a1925a6a94529aab31ab3124b23ae9842949a9fa8cb557216aa51425aac596354e5246b52b5927316a5884d52155a32d55c850ac49ead59635582851de398c13245895d3697)
(br 142
(k 7 11 0xcb22ac105d46566232f71123e95a79232e95e8e515a50a33173448cba582162a11a272ad458a3596a525e1fa3c9c48da1899a5ea1b548c9fabd24ce62345988ebd294e91ca528976aac6c61c44d4e277898bc515469a4c10f2779fa46a4e9eb916a3054a48ca532cc15885a91a45447829634316331131909f441d2346ba57a9b)
(k 7 13 0x2f5d32517b110f2468876a92949562fd0a4c95235e8bd3f48d68c143550e3960a74c54395923c48d1126095ac93a4b15e88d088a15fa72ac413e3dcd439a4d113c9257487ec94e558af427a878c83895246a1e2a235d21cab111a877eb5572079749e3253544f962468bd28e9792f3d0795ed7632e50c14391774a5f150e5589ee659825ebf54b31)))))
(br 101
(br 114
(k 7 11 0x1d28d26498b244696a325827d09935489a355a4bc55c75829111a4c8f54c5929b11d278609dc46c5d2ea51ea4bd4a6a83dc24f51d2d51ea1763a8c9d2a55a9cc3f5193992e14a1c52164cf52512af5a695550c7d6084a9ea8ca3c9e9f48c8734ad0e2a3544b87d3ca94528da4e9213eb249095d3f4f27ba3662c3)
(k 7 11 0x1053d69a8a8f798b0c4d83ccc4a5455869f07d898b1414d5848d54558651d413a5ea0fb131aac312e19d1a4ebd55215a9b286c34fc846a88ac9d4a2963a1d2a5262939194c4e6d5848d54558630493ac4a930c2ac9393986971092752a2c49d549cdeb1714a424a55687f2448d162b50e6a58e8a530e0a4c49127cb11822348598b0dfad1))
(br 141
(br 57
(k 7 10 0x1deb9324bd16a509862d57a4248b9def564d340fa74af63a848c97ac8c1e3495e850bf450cd519728c31d31d688509f7358b9dea50ef2a5aa152f51a2fd618f53bce56485499474bc4c91864dc9d529e57b31)
(br 63
(k 7 10 0x11321c5ea7c43bbc1dea5608ef6487d44c27e3ae94c57a9b2127a87b5288492f4f5eac943acc1ea72cc6ae14a4dcc53e3d4fb1325e94a344f5468c7311ea1317a9743d69a954692e2e1e2793241e331ab9ed66c3)
(k 7 10 0x294b95abc4619668516661839662c32f4c14d93c425311de54bd592224929f4e90e9428b13a553315e837af49f0bd44a4c2a53e2a5de7b5c864c2453e7254bd4272812453e214a93d926b95989d214a91e245c4da7d0a54cc4394d52f49d8c9570859acbdfa54acd8667)))
(br 125
(br 57
(k 7 9 0x1d31716249dd24c65ee521212a54c5dea3d4495317aac5cac922e3f68651c98d0dcac322a2e5151d23a5e2a593842c84e90b92950a551d2588e94bd52e50e59089f1bdd29d26a7eae250d863a52f529e662bd)
(k 7 13 0x304395d2bd1aa39593271aa2449b72983091aa0b2c9c9b7291a7916a54966063a6c9d829564bd42c7271372f0f272ba57a24e54ba5aab9042982b1af460b9497bd642166fd26af539428e9a9eec6bd3cb0c7291724e7ac849896393b95821314ddeb17484b1b9586971215253d8a9254f5ca35490b966212b211314f64ee58493745d2f7a8c922a7ac5c7ac84528d52964e4bdeae560825d8d867f))
(br 85
(br 63
(k 7 12 0x74a44a58bd6d1350c394d5609924743a5824757a59d3d2752849dfa729aac115a529ca1b5aac943917485232b6c97a986430fda48475a3270d5599de729a2879e87296a6ac24c33d64222e304c972cc5ee23ac12f5d363)
(br 75
(k 6 10 0x1864d88ea6cc92e4eee511a8297b8e846cc5fa294529cab93bb443463a6a9862e434662a1b0d1b170d55c8d5618b930dfab30504d547443378b92bc9ec6ef)
(k 7 11 0x2e4c32cc4c51a8cc5c988b34c66a21298a3b5b44e6e918e90c3325cb319993c2e4e95e93e3243a56ad10e95caf6461ea485aac33445886aa157264b9461891ba4c32e50abd9882853e2e5cac33245caf62a3a45e96ad109126c9e3bb94749ea2f4d53d4e317608f530c5892b270d55c9867117261bf56667)))
(br 77
(br 94
(k 6 11 0x2671d0448fb596193d464829635511a5ad0c789195a9827d182e98e8a930454ac456e4a72ba6626726244d2a749fc10a388673949d20c14b10faf709d37ba63a4d515394b13a66273)
(k 7 10 0xb10e64ba948e88ec8d623a54ab51fa4e8a54f8f5908fd08d215fb316883ca34b122a5293c7f25dcac309d212952b64224698bd5de4654320e7d4c5cac91ea294fd6885893c7758d7b16333728a507d7ab2425dfa7aac5dec1))
(k 7 12 0x74af450dcad107b8633bcf2731fd7a0e74368c74325ca295a21fd7a22ac177c4c8c96677873729213bd821250e71da1a95a3091de0d58cc8499b9498a7299bbd82f50f258a262f5fa10ad14689f54913779133bd2e2f45a8f28c9529f10e23abd3cbbce6b9))))))))
(br 79
(br 97
(br 136
(br 155
(k 6 8 0x5ca6a295a30522e4145ad56f79ab144d52a14b35628a52cc59aada2cd18a216975984dbdc4ba554a4143ea62f754b945ad161a2cd2551a2ccfb42c3ea628b3c85999d56bd)
(k 7 8 0x11f2373d1565d8b91e637311ca2ee6a49531052c6d8b3d8bd3c8c94d92a7a45ce59895927a8cd46cea7ccc659074a8732ed155c93145c98bdc90c1d1a4c48aae48aace870cd989668ac5d5620ad132c7d956659769522a82ae52f43))
(br 82
(k 7 11 0x1f65d0e51433d2ea2c4bca8ab305458cd4bd1d17705a488b68c1c22d1a50931464448fb25292a8bd4508f565cf4f24a8bb32d9b170835093565868b2e0a21665a859a1226a88cb944de5b0929bec29aeccb4aa5c167359b8a198a3c4fd9897d1617d36f7)
(br 154
(br 138
(k 6 9 0x10250d25191e2409724852a5654f50cf45b51233542418a1658fd355733129e504564f2952e4a7a867a19aa110620cf11e48d448cb509766317)
(br 152
(k 7 12 0x9d1ea7e9eea12e43c8894dc7ac5c5ca5cba394f53f50e05f1caad9a7ba34284ba55d0e7b854a75ea21cf76284ba2ebb0a13687920cbeab66a644c98a464e221cf7335125c8c51c47b99a891fab94687bbf542d51563c87918af18b81c5ca793366ebd)
(br 89
(k 6 12 0x58c08166949495374299c970d1219fec6ab1254dcce21c2c4dd0a4dcf23f92e4dc7f25ec6fb2c6af9ee1e51fab87f0ce3fd8e6f1b)
(k 7 10 0xf73d47890938b145da542ed2a9ba840ba8d1e4ceb91258b8bd20aa93c44da36cd9b8bd5b5257b8ab2ec829e284a3223481285eb572f69a890f544909287214a9193c505485722ecfb5091925a8cd0c5c9ea3edaa66cded2106d10a6a10d1558f55da54a1a6e2ee7a8fae67e97))))
(br 64
(k 7 10 0x1ca7e9ea19b498a8e54546691512a5ca5cbaf512efd46d043edfa505ea8488aae5197285cc24f59090912e54966f54662ed51363fa321771741e5e1ca6aae446c9b9fbd642284d13159a26c72a4a62aadef1d)
(br 55
(k 7 9 0x1eb2112ee53f4688b99089717262bddca41c5ca5cf746c7472a424b6be97862ad4729a297ae4a23dd072a285cdeb305236234a12e519908b51fab972b54668e2416a262a3233497bec8b838ab20e38a6deebd)
(k 7 10 0x669ef4d2322359a425ee143093d6434110720f434de427bc7425dea32e0a1ca891f6b30fa4a8ab44967433f83e85dc1d422e52544c144494315548e54551d09fc7d2e3966f05858bd2e5150b9526367d93f50d56b312a5ca5dfb59))))))
(br 93
(br 67
(k 7 9 0x1110f3153f42228d629356a88a9ab1712f5ccd54b31088a365a45c82b445ccd4f2cd1f64c923908712644c9316a9742ea962e2a34f173670ba38838ae5164cd5e6af518a14ac522282b4535999170e2354cd3c844cd4a546d9e861aa9a9e44494a4f5a2224a59aa369f09)
(k 7 11 0x1e4988efbba5c0d5389e4b58e99b070d5474f5426465343bd42f55286acc51512aa522a918792854af58b91d334ef11a8490966c860e73162529722553d8488d1bc7f1cd9a14d3512a669fc4a9cdea24a8aae4589d31d1a24b5df0911a6290977b360f4f0428e274c7437bd67e19a52c7491a6a52bd4f23a4b329612346ae16b232f44954b3f3bc2d63a4b59a84c860e9b))
(br 101
(k 7 10 0x15a5892f0912ea513a458e52941c47d90b54859529ac152eb919a336628ba0e2ac1f4a166ac4414cd508f2b933d3c12ef527a88b355a22ea533414a798bbd5620d166a347908d22a798b83ccc4c583a2c45a3e11a8ba328ba190533666975c97c72826643075681a275668d146ae47a99ab13389894b370ad908a972c1d169b)
(br 89
(br 77
(k 7 10 0x7295a2c484a959a792d44450a444916287da157a173051a31d1a2bd5a8b5344245722e4d13ac14688de12a3e9856abd126b11a23cc459a6716a1573de6a88c24888e256c75a241cf73a5315e85ea226709aa22671593741d111dd8d9a7f)
(k 7 14 0xb5849ea5c99a6721c6899af70d14899a4b86299e9e3bc4450ec519a19ad14250f4321862c24f5081244ce4bae43381e335505114099d8a1494966a88964773fb36c6ab2aea781e4612228584b449ba9ecd43c2c4b94a7a87a94a7fa78c52b2888f19aae462bd45298a7f17297b1bec629223dd4a2d53918af13dd72314ef66868a94f511d4e4f13dd6ab90fd3bcf73c8ef3dd6acd2f81fb493cb350f1b))
(br 102
(k 7 12 0x1094c4da9b1354390c14c9523d0e1fa4691ed10814451a951a2242b5262d146ae440b14be131456d7354447bc8c1ec5c97b3116a4cc566a314b9484d188d8d36671423b9061dc58e3ef713515a23374d9fc5692a21c771fa13f408f2434697d7297)
(k 7 11 0x9ea32748852264a5abdc5886774cc536bd1d226b117b844bde3a26ef711291a1e121028bba42191545a1deac51314d88614c3edfa3451a5f1115ea6c40890c551ab510e4daa4ce115abd3c6291a22a71568da8703162331ab88ecfd319b888cc62e5f458ad2344393548438c743891b312fb552eb9))))))
(br 75
(br 97
(br 89
(br 133
(k 6 8 0x147090d1e32484cd2e6621347a9ca5d12afda4a6e4325a8c9479887a9cb4925434902b9a188eb945cc166e8b)
(k 7 11 0x262a91eb1920a8e992408c92046f119729eb47b1a6c68a3e12a9b16a829aa719e86897254b94d5989ea8c895224711724a95221298a3a4f38a2c269fa394cd6896e86ab088b34e53d68e4d43952a12b3566d1cb6444811ca7a93d255aa26ad54459a531ca444d54a9624443a903356696ec6fb))
(br 139
(k 7 12 0x1cb3726a8e94372b448ea2b490d12b29544515999110b565c245652b15a1cf4196a52a59a454a96a8fb152cb72cc4589ee1031d5a8a6a55aa263470ab2967a8ed0dcb19036a1c696a8cd4c85aa6b3d11eb12345c9432e562e51aa2175958a54ba2c4890e2a132c23d6250a55925445c9ca54ac45887f60a554a1122268647aaca1a6f0b11e53686cb13f4de5a50d3f90bed02f5)
(br 114
(k 7 10 0x127136858b92dd1c908cb98d0c51d437d98c4c57b4d95550c8f173315588fae4f58582d6529525ab11625cc85f73f226152591f48f8c8478faa52c43e8e244aa41e54a58ae6622428c94d8e964609f42e4a92c6d7319b9354752d095a6c849aa43151123dd4a548d52957258cc6868b)
(br 104
(k 6 9 0x3dac49a94a4a452c7452cd6125655751d4314a50d2a6388b3424e7524e95a08758e8958884ab047bcc44a913549733f9abf43348d9f8559733f3793750e221119eccc7bcfd4311665cdd4b05)
(k 7 11 0x4766aa19e88ea0450c9e8d5cad41346d2327d23572d5058a6d359e8851b49d3557226c7d2e51af514da19f64fc326874d4459a6a93f4dc5cd0e0a117432b33f8a8a0c64306834317260cd5ea951ea4a882a75721ea98a6c66becc620af544c89cc5163ec7b93a4f137829aa8a9357aa2e42414d505d414fd4ad24255138a83d9760ab90cd8a8b97ecc4968cd988d51f73590bd67ea9)))))
(br 93
(br 104
(k 6 8 0xb91094abf446c14b513516b1d388889c51acd1fa828874fd9a992122d63a11b1382889a2d2d425fa4fd2d2ca918715ac259ab1)
(br 119
(k 6 9 0x2951d1facd3d44c59a335ea528b515d629b058bf464962f56082d502889921ec4a98d4b4384c9c4d48b4c9625296a8482d5721f533153f42e8def50939f52d7ab268313)
(k 7 10 0x3d47a88d35572870b91f51b131629b109668f52e49fa12cd468cd2330964891bd562425aa9527a8c835687094a845ae49543c5c5a9414259a12a697a82fbd4874c9053f42e47184b343f4ba91bd562031a64bef509593b3449cdeb9063a1a1daab3)))
(br 101
(br 139
(k 7 10 0x3dce90f76aae4286a574c7434556cd262f511166a3a3be1211b217a9091d2f513d84b356a2350b1d31d01fa04a5a1a62d55c9cc264a5728b92adea2adaa0ab6aae4234d53cbd64252519192529aa46cf52a24ca1a62ab66840ae4b511a49a95d327)
(br 119
(k 6 10 0x1417a9a2ab212ad22246909529aab923a09972ab4b5848b523ae51cad55c91d5042b4f299355eb211725289eb24aaa862667b9ea9612244c14846a957417aa543454a4253258d723d452c256acd)
(k 7 11 0x1029b324d511349d6aa9093a94ad8489b5ab942e4cd9a8cd88a0a1024489d388b53949d20537678e8899ec13b674dc754ad111d6884ca12e514ad1559521096ac84286989d2a535612e51054754ad15c9dc0e64dc2472bd56a3f46aa267d2429b1ca90bd55a0adaea12e50f64689bc4c46ba63ad1529131093d93750e3ae520a8eb444c5ca51d4390b55728b)))
(br 89
(br 77
(k 6 9 0x8115a5aa131d216424b58eb34348569a4811d2758eb44728817a9233ed9a22274c750524648c556b71198a3ae568ac47299a1621f46f6692a334ada4d05ea12b7541e12c9)
(br 133
(k 5 7 0x1176aae432662f5086cd1262ac87271ea5c9091aab93348687)
(k 7 11 0x21daab93d4729fa568896a8e532426505475cad14882fbf4266826a94d50562ef1520f226cf484ac5dec97a85ad04b116b1d2825a8712e8b1368891c63a7eb55721ea474d538953171fa38c241c6c64b50993ad44153534882a6a5a9c63a3f50558b459aab0f5334d23d53224ef524e7eb35623d449eba4669a9a9fab924e7e88aa13639ab35aafb)))
(br 92
(k 7 11 0x21681234d51aa46a2c16b1d26a5ab3443b54e212a2f1dc7493f6697d1b1727e7b93f3dc8b6aaa442d4a16a9b8e87dbf4a96ab945a93d528fd4691f10e58cc5aaef088a366a2b5ca12b114d5fa0e2cd23ea190988a34fd8289aab4cd11b053944490246ad482a963ad1)
(k 7 11 0x42427c74a5091728e51aaef7a8fb2d4ef4d8872943d4b2ef0ef9383cac5ea89b955a11a528ad9388d89b943bd0e89bf439642394a58984da95d31d68b041cb31448e522ea544c77a33094a8953bd5a0b14788f4ac5c478b54db94254b1a695a4dd139694150c84a549b9ebbdeac90b1235ea2d498a5a8f3a55227aa1c5c9087146902b54a8fd1fb551139fc1496a128b88d1c49b9fad5a2cd))))))
(br 119
(br 93
(br 59
(k 6 8 0x6688999aa17ab24255fa235eaab09b668989828d285fa089d1d167b12ac17aac499a2218b4750e120fd50ac4cda699225492a131323298a4a8eac5eaa5)
(k 7 11 0x53cabd053529414b1d564f24a99b4316a4851333450d653252a2248466b24a584c1c4c87d5284cbd6424a899132f513d4c54b0966c5c8e8b584836a65ea20f0913264bd52a17a64c1c7e9eb47898849c4a092af52f450859c5deac96689296a2cd9b09109a3bf4465092cc54cc68e8bbd5628f))
(br 85
(br 67
(k 7 10 0x3d62e848e568b04849eac9084d6c50613639eb14395a2848d512a44942e50de84bd59245d091cad16087aa133d141adc4d8a5b0e54245994256bd5922cc53e2aa1608d51298ad3c8ac8d395c818485848857a94f8acf49c915a7c4d8a8b)
(k 6 9 0x113424f516350d23270f54a9313d5631711d424f58b9430f5a0a3b6393835582f590a267f242314c11924c57a60a6c21612b92d8c127a89a944a962272a189ae51677))
(k 7 10 0x2e445ac4484cd569075a9fc669093d592052cc5fa2a5ea66ac4ee9b08ab356a22c669aa164a928e8b7acc4a558a3c459925e9aa3d5274a88488b7ab25620b133a6d1b668912949b09eb261222e93b25ea9510964c8441d36cd3f8d5162cd0b96a99aa1062c24a7bd4cd8db24629aa50909085574f2f564a2d0eb3)))
(br 123
(br 89
(br 67
(k 6 8 0x68bf468992e514a64956c50a52c5ca7eae426cab629491424acd5fa2229b324ab72b0c45855b14c24149ab1468bf50b0914924b353d8b11fd494d5363f492a2e12b41086c39ad8d56cd)
(k 7 10 0x2c4a50f14bd4ac51cac90adc654a4d825a64a52ad8b1d156528b1688c564c247e92f4d8589934928f358d9314955b55b3425ec51e2d1528c52baa5156494e95285aaad36bd8e8c5294c9848c917a49a6c27f2545eb6b1aad9a2c69b137628a90e2cd92aac5494f78c6d867f))
(br 97
(k 6 9 0x3c4344fa989393c58aa50a53e8a562911106e53f662a913f4c552494c54c4d1528a545a6c4493f45d8aab1a254898b944daa4c68b890c1c689aa2a58a2e4a972cc51687)
(k 7 11 0x508a91069e91d92c5d8aa508eb958a314928a0c953f8eba57a9b0a0b15521259fba57acd07144d7a2f53624b1d11629b3135552c5226c952892af492a6218b2552c5d9a8f2121dd52133496627772852a84b9315161aab90a598a12c51522958acd8ba1c4d878a2d5a44c49b35525583356a54a2419ad1588c954cc4988b5689ca163311316ac248c98b1d8ba951ecb)))
(k 6 9 0x8a9e2466928b1f61e2bd3150545b4426cc34584967ea4d8df6b323a2b4cd589921329130c61a2c2d536255872d5e8c92cc32626a99f92541438c75a2bb))))))))
(br 123
(br 130
(br 149
(br 107
(k 7 10 0x2bc538735793f23192689729711b4252a1c64a3244fb354212e91a7c25d3eb32f5a33518e265a23457a12e9f2aca55cbf49c92f47eba27cababc643e492a955e1aca50cd3c56a35c8c6f4f86d2953914240b345aa4a45bc556c5)
(br 87
(k 7 11 0x2ba66d1c7c9669314d8c95d4e58aa50fa508c57cadc528b7315f26f0a93348eb154a0a95bb2cc57ca0c6288d4754a2dd1f196a1315f2ab23e23e6f06f8faac2351d728a17cadd9666a5c22d7a28a50a029907da2a3a8bae878af4b93148098acd5aa4a314a4b361323)
(k 7 11 0xf159af45eadcc50b15b93e8f8a127ea7c05193163aa50854793f9d8b30b168a9468a169e13eb129e25d3eb739c241bc37a4d4a24d661431ce4637cbd4e1571f4b84bcec5f0df4f046b452f1f5b891c64fd12eb747429cd1a2a124b8b7529cc14a73b3ced3eb90a94792e23c314ff4f5582c52e5f1562acff4f598b911e50ac4a914262a9424e9eb3639231fab32ad3ecd)))
(br 141
(br 124
(k 6 11 0xc720211e8faf4c592abc92847966bd8098b1d1529c84e56637d3e4a5254f8f88f868a14a90a568bc5667f1426f0fa4a9353c8de50a7c5990e4fb166ec3)
(br 89
(k 7 11 0xa4cbc6199a8c8cd474c34d64b5f29e35c2b349afb0d0a53de230cc924d356696c5a8cd35da2474afcd64b2310e0d1979628526af16b887668c58e8459365f1491a359549e27f618bd23af13346899aa117a475e266ad53f37)
(k 7 11 0x31ca71625b16a6f0bd29cb730cc630cee17a5c9866f4f854b0c619af21172e51725b84fa34539bd86d1a6a241e2c392822daed118e8d1a262a7c5393ec39b89bb4468cf51972a945089f5b862c74cd6386698b4911d4d58b2557892abc4d56a9293b68a7daf23)))
(br 143
(br 101
(k 5 6 0xa91865cb9452b44579864f4c53454af9068cee0e3949db454a15157cedf263)
(br 85
(k 7 10 0x19a9f12513657cce46bd099b0d2a5cc846b8cd2e53e224951366b986c52e57a282c50e3250c53f8eec32e5533f1ae668c5334d70ceb95a9320c5ac89718a7f54d8d86b315162925324309e2c56b8215433d15942953250c254b1586f9)
(k 7 12 0x12c2d98d5e4748e962635b8bd2dcb90fa5e89fad58a7b4fcec3e5aa05a9c646630e23c60e7c9bd7a48c1bd7a7119a994f87cb1448ca54f89fb3562d11494c9a25a86889d38be468b34debd6b84757a689f26327d6e12f3313f334de06f1593c2e4d1ac98d2f6b619230c34bdad669b)))
(br 145
(br 157
(k 6 9 0xd10f6bdafa9c3fa7eb707b53b1c26e4a2e41f536bd1255e9f2c53198eaf125638bd27ab56b8d76285a9a33d27f2513d3e94262ccc2c846af4fa5098a734d855da2294b95eadcd69f)
(br 85
(k 5 8 0x24a6bcfc9f8616293f8497240462c959a19b35464c56ba7c55dae3e58aaf)
(k 7 14 0x6ba9c63a126698a2d4254fe38af4c56ba7c35cb6b314e62966438a13c46aae42327da2af492a92cd23a84b155e8b13e3445a92516ad16698a9f09f37af5ae27a8caf4cd28659ae42f4cd59b468a09eccd3f6708b5ed7a10b01315f22e5cb5f07d27a80a4aa4adcd75e9664cd3f5b0d792cfe3a3453f24aaf059a15a23458a27f2566a7e129b)))
(br 131
(k 7 11 0x8f669666b8bd2a49cb142dcc599b0cd77c862966cd0df3b13641b5e7f251493968b1906fa48729f2cb09f728c3142cb7ca6cc59b8bd1425cb945895e6397a62be6761868d0a12f5865ad669b0974dadc2766f9c99ac59fc7426c45d0d724fc2392f4313657a6ea18b99fd65860974dcfd378e9430de5ea6daf21)
(br 151
(k 6 9 0xb330c59ae49d8c32f536d713f3e67a3f45e96751928bd17a59d252117af98093f0b340d2450be58b1d15b5263b19)
(k 7 11 0x4f46199b0109b27e120fac32be03210c7394bd3793e6282dd42e516e2858af99e852be440af44fd7a0e642af5f29b0ab2257a2f53d53df2b780c746898e4f83153f3548512344618c54fcd54a1fa53d6e62c7427d0b097c8c32dc62aae7f250ab4f8c3484d14b9353944fb449ac24afa6e72c754b19)))))))
(br 120
(br 142
(br 128
(k 7 9 0x27eb50b50be53cfea561c5c26aa5618af45d9a9f1272958626c52c9d9ab30b7568a7cad3f28b192dc48d3f59cd54ac70748852d51eab9f874a6c2d4fa74a9e4613242cd449e7a9ba7eb55994f5454d0b33f9361ac8f1fd6f3f13f74cd54abd)
(k 6 8 0xa5187251f24dd8e66874b0c8cb1cf952826eb39aba5195ec44116c38b8ad13f9896ac37c8276835bab43f87f2d96e8ca958e53cb9246274b752ba4a2c657b13))
(br 102
(k 7 10 0x254c73453d156649625e9173454b2d057d05325894b250c32cda21625e987493465a1624a54b3f92c1c8b830e2f4d52856b1c8bacd921671b44c41cb34a94b2d5ec0492859c9430d4a30cab59b144b94a49d66e99a859956c53a4619661fc9f55c962f11)
(br 98
(k 7 12 0xa53f93ec3035cde26d6e27c4f84dadcaf4e9bd861bd4b257cc1c2a4d1246bd22ec90a35e8b7246bd74d065a9284dadcab15e26c9d5b9395145693b3f55939514548fb5d52c95f31302e68261aae4a29f1f15661ccc282ab938a5a2c95f224aaf13e1f33322d56d70fe579374fb0c45a4a8b93761a966b11)
(k 7 10 0x31cb79f8c789ca435d4d90a26b11165993e8b8529ecb127d8f1124e49d135b9074442de7f13639314451365be435cc34088b93e27d66c34c8c358889a2e9ab0ca6b454a2bd1313a27c7f49cfac37cad4748ad3447ca0eaf16668b0c68868a6c7d56c4e8a2ad1311159a0e7cabd2a24e45e271929e61c042267f6187f5bb454a2bc74b0c26ec374a9424eb361c066abd))))
(br 140
(br 114
(br 137
(k 5 8 0x32cc926ac323aa72b617a64aae8e8f088d1494d1ca3cd51a4ae3a19645d1d86af)
(br 142
(k 7 10 0x57e469b32c4fdac9ba5f5b25e314bd294c19989192e911274ad5e8fb068a244a1186c1a48285833349c0fb5b57c8e82fd13a4cebe11e4fcceb618252ccc4fc8c3e98665c7e8a49c528c12951a10ac555ccea311)
(k 7 10 0x4bc453e304978fb0c186c19483ec8e8283841957330fa65c7c458fb2388abc30d1a4a54a6485296e2dc9761c7c5b98e629869f88cc415ec1055b04b361ca42bcb361a9450556bd7e82959655a3c468c355abe2327)))
(br 126
(k 7 12 0xc311f62c74306caa2859c9d1f55af48e97a4251a11723aeb1c27d6e30c4192e9f8892308598a468d20c6190a4aa5d6222693d9491d157ad100af2cd035d62a7e3a2bcb9182ab0d1a290ab74690913eb90973052aaf5886525448d5f4511e5c9ae116a957aad7a47420d4f4d156469634729a535518ea7c948a7a684b97b458eabd1f1ae8ecbd4b2b)
(br 94
(k 7 10 0x49c93cb5451514cd0aa291162c7448d5e3058648daf3514115f358989293348e6ad71412964b2715142c7602b5052a3e26294b32bea76bb249191e3055e2bc9f47d1317261c5e2211642b5c9f1aeaf2268e8a593a3e02ab)
(k 7 10 0x2cd2b2b6608535035f56d971728a50b1c535624d49787b2c51e5353ed15294544d2729a11b3524f4d4bc265a47ca723c9722c14b1761a7c959824d4a513e8161ace3ab526a528ab8e848d5e608a134457b054b3516663852cacaec8caecdd3f1d3261215e6488eccd061533355cd42ccb76491a618834f8c323c9f55c5e22c5))))
(br 100
(br 128
(k 7 10 0x2cc54966a5166c30529fc8f5492759b5c49c3da5f35528ab0a789cd5aebd0a55a92725632e2f0913d8b9f24dd239aa954e093a962e7f5591b48425cbe29cab3fc5d86d506ac5cfe548971fd861113fab4a96392f05ac9e5a8f246889458b9fd66cd)
(br 132
(k 6 9 0xad056967359882562eab0e21c4953face7acd1173e4e20e2ad12722d5af998b541865b9566d15661a962e18627557352568b8ab93cf5f210ead26f3d2ba93cb566c5)
(k 7 12 0x3e89561c4c2adaa09eaadaa14e65d7dca96cc54a0a7a68aea9b5f72cc41fdaa62cf498cb58648490cf46b98665cb60e4c4c514130c9ca2d8b3d043aaca730daa568d711643b0d8b3589be49a83fa949ab5e7a166951662633563ab59a11aa70fe8fb0c538c35b92d575667d728a511f1325ac31ae619391854af903faad4a2adae0a943c7c2ce6e7f61cd459a2616f1f26e7f61b958b11)))
(br 145
(br 85
(k 7 10 0x31662a515e8b8c52bc18af957d6cb63f4bd0a17eb343e55ec545c4c92925315f28b8a0a4ac50876288766c5e3e136c52e4cd18ad74f862cf52557c448e9f23562e44e7e30452a268eaf44fd66cd3f8b935c35d1a549367eb353e4746a99aa135d5f0109facc4fd66fd6084fae5aa1fc6b95e951366ba7c3f93eb36686f04da7f5d7c9fc33656af12b7ea7d8b09)
(br 90
(k 7 12 0x49c599171d13645c4c2de26e924aa4868c954a1f4b7898494c5a2a3a9b22c2dc634d8c545c4d5ef914a57896a94af9386aabe262949f1365993ebd6b814a4d9fd66578b34faf4d56685b95ef908b5389fb5d36bd1366687b26dae9f0af19a7f5e91b26d3eb38ec0426d6e2dcde2ccb7334fe12ed709b6bb353e1669b22d2726a22cb395b355f09)
(br 80
(k 7 10 0x29435d3e2955f3509f2be122be7af90b35289f2ccaf9a88ba9602cd05c99a9ac055ed52264c51744df2e50e5a08e531c57a2e2616ec733431e66a513ed58084fb344d602a518e4dd3ec584c74053cd65e5053f318d85998f018e8b731c265364e53d50516af8986396e7f0c533656af0f96293568a7e12fd)
(br 70
(k 7 13 0xd12f48e9114057a1a3111370962a7c7e88b6a88b11d45a6d7aa70d73d93e0fd52cc43a5495698a14a58a15731d42442c4c27d72cd45b1c18e5eab4c52e4832d8315729f46c898c584cacd63e53f0d13150a314d139a7d36b70d57c85cb56122f5112567cbf67a4445466a958d5a4c258a12ac10d79a9274aaf4cd17244d7a66b5602af)
(k 6 8 0x80972a50ad7c966212b309b42adda2fd15e222b768b942132b578849a2b159b3412b5cc24458f93ec055ed5)))))
(br 150
(br 75
(k 7 11 0x14a598e522644d36b52124ed4388a02a55bb440b559c76020e24f8814aaac95abc9a92740962b384845ba4d11571788b3422d17af8f98f8cd26c4ae02a55a8f923f2b23a295f3175b86ac8484cac83b9495a3ef957b2c9992784a221aaf94843a474b56423a63b3f8395b4c62e32c4d86aa6ccb7cc1cfd8f8cb56c3a5173726a729fa2d4e574cfe26c3)
(br 85
(k 7 11 0x98a9452b0c5e8b5938a566c0435d1d295311ae39662a9336663342959b251866299b318bc440c552caeba3164e29462a561fe4eb366c249c95239480a3b2b0c584a231752872d7e620fec50fecd0a562a8c35d7a204e56296c8ecae7f13)
(br 90
(k 7 12 0x52c4c44dd2494d17c8b723caf16f3f11eb32369f80859c0428dae5b94b13ae984162950a55b996d184823d4abd808a530c8da56af7c884a02a50bd2bea3a96031b59c9c0c33f91e5bc4dd230df216f1330cd723689a9602a90d120e41a6e9f14ab38482ce3689af459c7602cd)
(k 7 10 0xd50af0cb5b8b762c1e3ae523a4756652a6216e61cfc6acc4a589bf430ccd8e93f1873552c04167277e9275288d22e8ea4ea56288d2c46391e4ad174f92b578ad3fa959b09031e9f01528c334493c25fa2733122ecb72857b0daaf9))))
(br 155
(br 90
(k 7 9 0xe512f1d1ca344c59a8c58ebe424ee590893be64a49cc51369398af98ec1c4f91b485279e8d72966a3e50792846be4558a730df2236559fd67271665289f619af358ec042c5ae254d13e4de1873f2cc9725659c9c14b1d59b34fe14a5193566c94668a162c753f09)
(br 80
(br 142
(k 7 12 0x30ca747c4c956315020b366cd4d549853b94c52cc9faba9cb1d4a7f04054ac1029cc6c19ea02c315661b15f214acb2adca18652cd4101a7a2ca752bf452b158e6f1ca335369a852b1cb97e90726a839f252c258a9f)
(k 7 10 0x42484a9449df2c520218a3fc4df2d50c3087294fec57ca021fc55c9c469864fb36133503054b358991390b9418af919659cd6123e406f7caad8a6ad046386a8d5529fd8335899413e435d823066231d4a66cd636fd))
(k 7 10 0xe503fb057a2e446ba4c572c74305319a9318ea82fd0c32f52a22d5a1167f62be47ea6a2f4608e95e9667f27e3b010a961a4249443b15f218a8b1353947c8a99ab1586b33f84d9aebd26a72b0c9a8d7067a08a2c37cb14cd4fc44335ae628d590830dab3135c474de49cfec57c87f598cd3153f09)))
(br 85
(br 137
(k 6 10 0x1170c58ea4a90cfc5ea7e2f4c58ba8c6293f4a93f5e8adabe9fb549fbf47ea4abd0de8ba7e2be56c57c96c3e4b926a7eb3435e7e7cb16568b)
(k 7 10 0x19abd49c578fd66cac908b39384e92afd24ed50b393b144a8fd59b3657092624c423d6725938cd1667cb163f1104a92780af522153252d4d53948ea22c55c84bc7c88925548812671162a7c6a8899294f80931404e9ad888c955b629fd860d546ae495314316622ce4b1111e16a8f468a12c68f3fc059b17))
(k 7 10 0x49c2e52e32e4f1d0d58985bcfe4ae9093c960e0c32f64f2589be42cd9a27f139a8bd0c37c85ec6d67270d75eaa48bb364a4fc45a5c9f27ebd15f17457a664eb38ec042ce7a32cb38e9013a44ae922cc9f2e67a30c9f2ce031d4b9172569f2cd9b09)))))))))
(br 99
(br 125
(br 159
(br 130
(br 79
(k 7 11 0x18a50c5485953210c52e62a92a4215ea12e4bd15ec5ac9bc2a5ea20d5e20cb16b88ab148abf490a357281036d6d866b8952e4bd908f52e64a8acd49a88140479928c52e4a14044a97250c2e2aa502e8a6835782fa2c2ea0c525259d9152a69e7b5c8bd1edaf23)
(br 97
(k 6 8 0x25c6f1eb391227497229e6f23d4315494648952748d37a7212f0b2a4bb210953788d2555e13ab308d54a54fe23466a2afd4d51f1b)
(k 7 12 0x2ecb115242c8597d62f50d15482027b47aa5925e854c946897d62cd0be2428a9bd46272fd58ae4246d14047e98b773d915424628a9689eb29468a9146c57c8a924afd588a105f3d8b937ca616a50f64688f5e962d714a2c4a522abd13250b344a9728d458fd0d2a90e28d15291ac50611a8b11aa50a129516b11f8fd2748d334468524e31562af485a94deaf)))
(br 102
(br 100
(k 6 9 0x58a0f2515a30cb192c2428cb38585994654d04549ee4b011412466285823cf6ad12ab384bd42444a9227f598b30fead2eca08f6a9478a5284ad4588591a5f1651564e2851a4c555859bd4715)
(k 7 12 0x274a91d2485ea8aa84578af9aa349292346d0b7e9494950b8a885bf45b542568e94955f090c5468af30d43159aa640fec38ba167e8628af85cb468cd52584949046d252a1ed8a8110b44cc46186f85a862a53459a9a7b28a57a9b0b80a94908af788af42dfa14a4a8cb651534142e020e2a31728d1015194130c8d57a0e2abd0a54961246ca0c95fa24a57c250b0972fc5deab1))
(br 116
(k 6 9 0xe53d422a8d5c95f351724d542549152e4a94688d72b0c26b0972811b3557ab62a99046c25ca28f271274b48d2fc5deab1121495464d53e26a9f6195ebd)
(br 144
(k 7 9 0x1ae992c493b242655e6bc545d9924f84fac5722c42648d8aa8d5e27c9929a96a544ba2e85a7468a3586e515a5d8a8ab4a97c8d72be6a274a92344e91b356184fc5d62f50954f89aa7dae28c7888d8aa7d7249ca93c4459274d48d51c555ebd)
(br 88
(k 6 11 0x3c5250a5568af5092715b5984b9494a4a2a65a0c3a481747e972f93e57cb61684bd42e4f5949272a63627caa95f2725e12fd)
(br 81
(k 7 10 0x9ac243f4f585ca44f87a895528bd5ccecaf0b9288a53ea032737c543f4f58586bbf63608d649254c52952bd62e35cf513b5788d7a9bc6bcd41be5a305014c4ca524a4b053146a9446a762a48d7a9aec98add480852cb6127284fc5c94c2dea2644fa94202a593c245e9531b7e856be4990ca2b6aa1ec5692a629be5aa50e26297213eaf2e506bd17a294d756b262b59)
(k 7 12 0x52986fd3d6530b0fd918832ba7a9faa6a6a6f93c242b8b3116a52bcde1ec52a6a6b20d3f150bd96a022b452b161225b172530b7a850902c32643c4a13e8f156860d544f8a961850974c185d265aa518635d5ac91063888362af62a15e6190152c9c528c13c6530b1531b0ca3d6822f480a92a578c55fb59)))))))
(br 147
(br 87
(br 82
(k 6 11 0x22a8d399864050b24a1353c8cafd80b0eb2950e6b1084a2ac3a4a4a80b34465153985b43895404dea3)
(k 7 11 0xb33052afd0e911a9560b942cd159ab342ab213a62a24a8715a9522ae97283790f150c14ad65fa66a641dd2a478b622a7c9bd4645412d609bd2b593a42548d8a899256472139921202cd3a4c31154851a7c8c128ccd7e9bd06bd19a7e87320dca0e6e53e425a95398f541b050212afd1425cb9646b1))
(br 71
(br 116
(k 5 8 0x50b34455ca4559a990576820a333a6c25ca25b471028ca134d7aac47296241d9abd)
(k 7 10 0x12b1952bf47eb942932d8ba1651d4912da4d3632f521229e9596858c2458be44259252c555a254a112aa52c452892c2562ad7284552a99212b124a80a92a57e898a4af92370112d4ac557b591314962e262b17a9414c5fa29492c5e022940c23248d5492345afc6e2a2849aa641ed5a59b249894268a02a50f541a9292ac612cd))
(br 63
(k 6 8 0xa72a49d33415ae5908ad7499a990b34a95a4544a942e590884accbb66b24404d14a90145450a0268c259aa5)
(k 7 13 0x8aacc265663354a58a1c4b50119252bd62e19252c6c52b062aa32128aa02ac8bd3f4e60c17ed6586294c35989908961af5d21922027b52acd9a294bd19ac91fa6697a3359341232848a5424c18aa34929eaf95184c915283094aacc7e9f28a8b32b5924c94a870f53f6364d4c91353d91aa5848264bd2945e94a95236931b0a54ac24468bd32682c18aa8e9e6f))))
(br 139
(br 102
(k 6 7 0x28c628a546a1c4551a6f22a2ecb3648a922264acd864b515529fc9ca5a9a85294335619624442c5eb2d23696c551a8f)
(k 7 12 0x8da7a8cb1115a792131490c948c93590b94ac88ba7c553eb918253e5a13574a7c589d28f5e8a1a54b148453962e972b0c9085ec864a294478734f952bd09facb165a08ba7ab446d3e6497a16c8b52a552113ea38ab5c234a99894f948e99a94321ca33a62a1d2a91d2408ad2a5f29f04793ea90c1a4c2cc5aca940a9418632e8e74753d1e26e97292a54fac65a27e42f5))
(br 131
(k 7 11 0x29aa5446df2d04fa2c669cd5f2124a90cdc4e466c264a15ef996cec9ca8a4e6be242cd0af7299b09b7c8c5c94a314de4654f479150ad39b94c51ca2cf3b82ae45490562a9492a2ad720a41622173058ad3d3e1ca528bd19ab119a8d458fc3e58a454cd469bc9c883548a3415218aa7d5f33)
(br 155
(k 7 13 0x14643c6c5894a6190f1124218af9121b7a34c3848cd19a8d19afd8da166f20a1127c92ead8499a424e5236f541459b35923344b51b7cc154a19b0944454c8474a0a5994a54c6d867f09a8c5aea945698af984884a960a2e533024afd588c574a0b6f39c26460ba72d047295af94d49185ec04f5285f3059092509aa5e13053f47ccb42b5f321888f535cc34e4318d650aa6369f)
(k 7 11 0x8299b09464294ad1257a8b796c7a9ce5ab107358c161617a2c59b1146666152a58da3c4244fbf416d2a91cb4628f99acce220734fcac324a52349f4a89f1114fa35462359b338a9052e47ea5411ac58a8cd7e82854afd13ec582d26374f))))))
(br 130
(br 159
(br 145
(k 7 12 0x494234912e450abd6e4fcac0852027f5285b98b1d4c8b75896e5610a549de36b3066aa4950a992b145898ad704ed3d5224492a758ab94f8c921268a0212a5f1fc6f92a94294de99599ec3f8d1314cd1fa62ae4be0a17e98acd062a94b97ecae9e14ab92c62625680a84b30715e93ec557a2c12b3b928c532626bb)
(br 75
(k 7 11 0x2e4d711ac30bb619af210d12e51a1a2bb5bc748091d7a91d4ed095c921292a105d8e82ec84a4c760eb92928ebd5870b1662953e0d11f68ab93d56e0b6a13d43e85b84ae40b6b78eb4676084a7d72fd6b87a9425c90c549ec1bd2a5c8a5468a57ea2d872b1625c8a57e9521ad6e1415cc2c30d425c8fa68ade3a1766f14268ade5b13)
(br 155
(k 7 11 0x9d1869920c599623148d52a2c8587e46d0b5ba8c314c35291354885a943454ac359859a44848a7a85ea899f442d66a5166c35b9fc62972284a35b8f91725092b62c749cc2c5096ec3528214f18ea944e94ab93345093a42d2ac3599bc2dc1ae3aa5958a1858669e454a3418c5494a5361a86369f)
(br 65
(k 6 9 0x45dac8ea4b3b12530c748bd629426f458b72826f09558c9677130b97e98a54858942fd3144f942b72a4da2e47e98aaf1864faa4849225797261ade2b2b)
(br 55
(br 137
(k 7 11 0xb7132d115e9516eb915e24461335465db144588e91755859865c96e3148d5da848eaaa2dd1e3d49cc2d420b73b4acbb2730b62a940b9284b69309c99a8a9ad8aa39d91623ce92827c91aa18d8a526a96a857773)
(k 7 11 0x6695e61a9f1b42c2de3685c042dc9db162a1728d0a12e4d19dadcc58e8af172c385c1c10af55986894284ced4a27c932cc5296f4f5c89f27468a944591a295fa14d6ea1619153a4b911a5287122a9561a841dc9552838a2e2ac514a4cacd5f2b16e3445b9f4952e6aa2f4b77489923a97a941fda21c53a4ab0d660f6cd1771d4258b25))
(br 45
(k 7 11 0x7d274a916ea1186b31a28092b44d42a513b89915314b71eaa98d8b1314a92dc4956e6295280a96568f1259d955858932de56af24a1af0127254bd636283254b5350b147d1c5051e9a8952e4a0a84d17ecbe277308f929010c342953258d8494d1529155bc748ac26575f)
(k 6 9 0x505210c59dc94316772f1162dd77131422a4c53e852973255e92f27d9a1c484bd51b1b10995868c1c6886b509ea59cae3a15f2b1a257c063618a2659a5e8b3529e4849666bb264b5f)))))))
(br 151
(br 145
(k 6 8 0x11b14950966cd1fa4ce6ab90fd5c859b35a274d142848da89fa167a8cce3224aa4d44d162c740c925a9d76465350fa5094f511158c98a7ed5d1713)
(br 55
(br 82
(k 6 12 0x46525a8bf48994992cb42ec9ab0c9aa167e98b5d8995d8cce444d3b8ca03150c53d4d14063a928fd8cd8c4958a5247d40633332a24d5493e5421f4a4b35a2233493e6031b)
(k 7 11 0x13aa71353f4c54fae442d33a48cb42e4307132579015e8bd538619aebd2bd2a46c89aec8ca6aaf5086baf4aea66af62814cbb40a7cbd2369329f355cc5411a4ca848ab155e15ec55ebe44052146d3a2c68da1542202c31867a90b66a85922bc8db5d32b3))
(br 45
(k 7 9 0x499e2b1152c915e30d5230d7213557a64c350c543ea021213eac5ea2c5a235caf3d542f919a6b93261892b348db0d92b3119495fa2932596919226c39ca2a2031d49430e7319b1846933490b328692c30a9a7b4636a5)
(br 155
(k 6 9 0x10b197210d1588f5548cb46d4e142f5216d74fbe4335421cac3236cd64acc42c44d1d50b9672314aec65257e8929a33b186688d151c2ccb9687f0c33451a215429f15f14f73a4ce636a5)
(k 7 9 0x1ec315199da8c5894a2027aa275785a2c92a323447d2e4b320ea190d8c167199084699a9332468a9692504d19ac6c8c8b33e49ca5a464f599a963a4ae2a1397aa3b2b1f219ac359880d3c23c9980b0cd152d26375f)))))
(br 131
(k 7 13 0x8aca437ce41be932d0292ab9ccd74fb4445d3e5a9cc8c10b8eb967222d251d28999ad1216c39684fb34c390cdc23ae59ca2a3465b3b29e2474f4f83e88aa33679d8a93169e9f5c85da7d4f618d107d2e41f52e41b44a14faa4c5668f918a8b116234c5378b741b2d5f33)
(br 155
(br 79
(k 7 10 0x1330b98ec2c3442ec263a1e64a444234b7314d73395830972d70fa669e454a3442a8636a507e952469f4d131430d0a54a8636f910939a3629c7d284c51fa62a36b9458394fb0911699a9462b342191699ae59723)
(k 7 12 0x58ae4a528c2368d45a9cc52cc29d1ac311a2e452972b37e8a562a1c958a38dadc4ce46272f908559b0e36284b7314c32344e4cd8dacc314b78e88b46c8c9d9968dbe69e6f035d4ebd0a184a3ab79189d3144c93a5ea9c7a98aa911342c9cc6d6ea17c8d12548090b46da27d12a4e51b61b5c424d6a11322128d3e56ec55290b186528a530d0a54c6d667f))
(k 6 9 0x2132325685a368f0b1050974df0b52837c2df23148d91abc848a52d8de3145296c4698a5c9be2a0a10fea5236925b1fa6f8d87b46e474f)))))
(br 100
(br 122
(br 137
(k 7 10 0x94a323e4a511e978493f4bd418aa344694a1df4f4a860a94a93e91516254cfd1e0bba78bb9f9bca782ecdac39fa3ca0bbd432d0894686f50847cb56225c8f54b344fd1e2133f4b8309ac8f24e5067ea79bd4622b0b2369fcd425e1296bbd164fc7d2848a9f24ad3b9fa3d06ad)
(br 133
(k 7 11 0x96b044baa44fd2737acca0ab44264e0df2d26e26e5d37ab67ea311b4b62e938a0ca5090c34bcb67e46c1f6ba4bc25deb108f529625688b30ca911eb128c4587b47ab4b608f61a943e880a949528e5ab307396a82ad3791b1395292d56a2ca39bcbc4b9624553f0dea325d5a4bcef05f9f9de97095979de15b319f9bd66cd)
(br 132
(k 7 11 0x2948dab45693f46c95987174dcfe778ae8bba6c9ece951272e9275691746a8c4fd1b11a8cc5d274791b29b2777ac44a9423bc49dde95598928e28f12eef588a0cd427e7b959fc5888f3dc9c5992e12f273dbbd5acd)
(k 6 10 0x8dcdc16251d36375f23693c945488f51849c8da4a9e8f588a997cb449d463044695b4197c54938a34be3214666c5c95cbe2a0a35b9de56d6428d522a65a2a4ef49d5b2f15a7788f54b363701))))
(br 102
(br 128
(k 7 12 0x284ad11e17c57e2a2ce7e6f0a118ebe8f8d8a31124aa94a15dc9c90a4613b258ba2222e45d86a50f695acc4392f41cf6ad11752942bba18ad294b32ee4e7f26e1664ad4b259784b8a0ab4df2d9fc2c9ba461672521717166c33f91b11b8aa5a6922a8d9ed1ea915a49d4f4252a4cd095292f50459c2e8a08f5ea9447aa42367b47ab45cd2357cf623695a0ace4aef)
(k 7 10 0x2543dab45da4f2504fd172d56c2c4ec9293161d7e7e30d31968992b415a979fcc497c96171503da3c5187f5295248d6695928459c4929322574f4dd167f0b1988959ee4a8f56c446191a8591e3f85999c997781c66aa1988b10e295162a528285c548591342e6335568204714aacc90a6a1fe7e485de85ab477ac64b09))
(br 114
(k 7 10 0x49459cbc952c44b4a4c55421431745511988a34be32a5058cc62e256224645293f25d3759a5616c321630c7d988b11869d2f47d9288ba8c25ea3a3d86a5186a78c896a947d50c4c1667d92889a3c52bbe322cc77ac4478b377c652a1cc8710e3be427d2c2388b1a6cc40e652a351e4d44a90f4177c654309)
(br 138
(br 86
(k 7 10 0x24f5f53d4611f2753d0f09034c9c8d42d2a29298a350b51837c2e2644cc124e8592792bc5311273fc065ea5089a3c9728cc212a89a3e1212a51a5e7b5391b0f646cad134bd0b458b7c9d5f236399172f12797d3cded7)
(k 7 11 0x8f4bc08726cbd6625e4d25f2d47c044bd1328e5a46a2410e2ec065e06d47b0c37a3626a1060a2241d3f809ec80cbc3f9528cb0e9a107ac9ec4b8df0b18288b0c7893580cbe5a3c511232a4b051a951274652a11b26a3c80a268907f2d91949cde955288f08b4aa9497a264aa9daebd))
(k 7 9 0x8dbe47c9f449d6288a0249de2a50f6888872748f22c47c2df2d70b142d23ae87b3e507242ef398f912a909ee4f0924a4942a64a7d8991109593c04518f14065e11f1722e272d22625f2780880cbd137cc954a2a480a944a84cd4a6b14e9580cd44860242d1314f217cc95aebd)))))
(br 120
(br 126
(br 137
(k 6 9 0xaf1233e55f27045a9445be69f371121be2a5748b9183c95e45d74acd254a0b73b13268c2c52aec8b7ccbc9593b358479264bcecb6127413444bb0e1624638dec2966e2baa5378b12baa54bc2d173f)
(k 7 9 0x455112c431622cd12a5899a1425e94acd9fc8c4c59a0becd30d2e47417e7ecd9bc2c494d1478de465599691518668c2e7e16266caccb42d5f270a59aa7e95891ac461af4476baa58c87b2ec8b1259dab6959bc5792530e7e5b8a898a026f4de172f))
(br 102
(k 7 11 0x1172f4123459a33f529170b33454a5ecfea22964f1d24e49e421fc68a3468b16521174aaf4619a208d45b162ea5968b124e45d8aa592c1c2bc9aa7d7209f4acb483a4f45167357491726e9f62883a649a98a9f04f9fd2a62a964b110a515a4b54a8b9b8a32b4b10ad3f8c54c50137a965e41c8e91196cdd3e2952741d5e40452c4c5691a4c94b311864993e0bf1d44c50b0d173715a5c8a161a5e7f0b)
(br 94
(br 138
(k 7 10 0x1c4a70a516cad35c04b909327caf22d732114a56893132830b68f9f8479325b5782958b3f45c4c15a629bc93a9e899f65a18b4f4592f49d5ea312729e89a4e9dc1cde27eb9116af418b929ea5282a7abcb695)
(k 7 10 0x1272bc4bc9f8bae4c344424f2f5292f98a6f0b21637a2e2b495116c515223d5a519f62605b859f47c94f83a2d5e18b1718a8ca032f11783a2285a542b4c59788b85c4d4a27cb1226a561cb48592f44ca78c89ba7f13217315692342d72748a515a529ac9893353d3752a8c9396e2bcb99aba6031d))
(br 98
(k 7 10 0x42ca792d4fd23132e492abc2562a26a8d8588ab5df22e44ac8b46b5e229f22a0b9978df1513f3e65f258389ba2c45a5b17496224c41be5e4552dacc5c4be5ad185848e7ea7a2c2ba439bca3a4e9f96df32526e23622146d127e8b85cb626a5)
(br 86
(k 7 10 0x24ef916e485325892f52c1c57c44a8a4e5894a1ac8f5bc4c859f22bc95b5e223a5131d25ccfcaf5b8e90fa45c4c97885a2e7e3a64eaf4c92727c93cbc8d12797a26f91134beba087a492b598bc2d4b15121242793a53227713528809e4e908f88ac4a59391544c455d3114690145c1acbb9fa6f135b880c9c14a9789cfc14a8b2c67e4fcde171d)
(k 7 9 0x3ed6499c1c4aa262551b4f4bc404ba42e2642c8d4acfc5088929c89a8488a551a5347cc94faaf1074a94612b194949ac065e27f0b89cb42de02939378585cc448b9425cc2d624944092b2462daee6a68c065e4bc2d91a5bd3d3716e574d185cfe271d))))))
(br 140
(br 70
(br 126
(k 7 10 0x4dc618c352c9c4ee4ea31065795746c6094e29547849a32724ea2c8ddeb106d20e8e28ea0c9d5e1a33b08b88acb470fa439eb4177c4c6b97617a529bc93a3b235384592353abcd71f4f5a08af2942bd82529bd861ecc148da32f)
(br 122
(k 5 7 0x4bc8f54c5c4565ec312e49d2d52a2b130e94c515a08989c4e99a8a33a45792777ac69b09)
(k 7 10 0x344618a368c9d3311247849e9aef2ea8f58c240c396d554509f61cd622bd15e1d33345cd1888609d3351822bab72bdd31d84b1441d3e424c126629aef84a8d1329b2f52857c845c95e6b9872f0de458af6194f135ec54182d1528c15055e25ea52bd86244af1275155f411d293c760e29474a7c538d152bbc30e4eaf888a117457ba46195f35050d05d31d29612e5)))
(br 75
(k 7 9 0x12745e3af50e98eb944a93a3a6bec31ea10772ba63a88a7c44da26185ca12ef4a91d116fd1fa3bcba9513e77a75eab1146618b98e8a3c4c969278e9fab14783c9ac7d2127ea54425ea7eac53e2669d9ed0b266a32168ec4c4263a277097eac5dea5)
(br 80
(k 7 10 0xfd0c38abd47a8f561cd47795e394c397a2620ee574c743bc9f3696615c9f2cd2a24eef7aac44569a30dfa1bcc32729bc762653449cba4cd1b42bd477bf56257430e2b4d0c34e48bd35ea5762b2d20e4ce031d2ba2926f61bf65ea5)
(k 6 8 0x13ec518a618953a53f1118a2549d6189515e54a74c54fa04778ef42884bbc60c9d2a0ef939ec2747d77b05eab124e49cc34a92b24efd588af908c32bc72c1dd228eaf0a79dbbe26bd))))
(br 145
(br 70
(br 126
(k 7 10 0x24f1542428a53c4572b10352847da7a12cd0fa4d54150c4c22295578a794f115c99a2e4a09f4669f21f48733682a1898b1334459771384d54516228ea1244509668a123a7d89b443be264bc574a7345723ebbd6226aa12a4a527d9b31)
(br 132
(k 7 11 0x5245789f552c45bce69aba40bb22e7ead899494d5d3151424fc9f2bd5a07f5d916ad898a1588ad524d14a87f27c41adcb174b949a88b0a54584cd3d3f3faee262dc458e69f74b14529621cc8b12abb4f845d255ecd)
(k 7 12 0x90c74314e907b58976d18eb9424258cb43456290c760e8a85d916e50bb22d5a2bc8722d8b1589be489a2a514a535c35d631d25b13aa91b236a73344a99b155c8cd988d72942551352b942553ecd68822e5b130bb4f95ecd6288b0cb5b94e7f236658b945a7dd311)))
(br 80
(br 88
(k 5 7 0x77c7422e3a2bdf22dc93abe12e5072cde120cb22eab13579414c4256728b46ddefd)
(br 82
(k 7 10 0x49cef8aa6b0113580a62fd0e53361226a5bc062a53d31425fa9f1fa22cbb808a4c04ba2ec7ea2e264049bc2437909404fd4f9093f9852766c748a8fd4b45d93380c748a9498e974879787f21c9ab9443c551d2c298bf626f9)
(k 7 13 0x454fd1ca3bcaf2e8bb89839ab484902e574c741cacb43a26f90cd7e8e58485d03ec25cae93363a3f443b14e57ca7c8483a6122bc8789ab62a1f313087226f91d243cd55b09728154af93c8513073368aae915f1505b9f5d2e53163a4248ecbc4395f137e84f9370de4fb163b0924f1513e8a98a6895e5dbf59a99)))
(k 7 11 0xcd44c83a27550fd4c94a66c044745db345db9532e923a24e6bc744751156b35320849fd5acd529635f17635c35d5b131ca2b63ae90fd56b3532202cd44d4a3f5633f07d1ce126b94a2b62a4045cc2454c459a445072624c4fa1cdd30972865cddfa9f11333532334458d188b945cbf56229c80ccc96b4443a268b11599b2d4aef)))
(br 150
(br 75
(br 82
(k 7 13 0x849a33b42c11f0b98c5c98a6e778859dead3454629230e0f151df09216fd4452b59039d262e1f27ac5d091ca3951f0b3f54242c17e6211e4fc2deb1726e49e93095681ee3b074249bc45a242511212fd4aac45090b56885a4e77a8449d62ad26a32e4e77b461226e2347f95b46220ad849862b5a31d80b342b69d96cbb23ede2af09345de1ea3d4952b4a185d6450a0268cd41faa161a2e68c767f13)
(k 7 11 0xcd45c4459a7aaa4848909a3099a88bbd4d77c87322ef51353ab349bb5e3a0e939c24216691e66ecd26ed788ab43e9a24e839c842ee3ae913f5dc4d5a72851c2c1f67f13085a865249df309216525377c93f89c5deab71137e885a26a12a489a748d7a9ca28445a16b321688aa59ac30b708f27e127556911669134a91d44c42d1347b0dca49c4242eb0e7f0b047b0e7f1321642d3e217494ad1347c5deab1))
(br 82
(k 7 10 0x202cd22a80cbc3f88b8588b7ac4c45df28a8c380917425621970923b0166d7c85884abd620af95c250166861c065e115438c13f91f4f15e08d8ab04fe47cfe265b0a4c55f213f85c552a22b0712729ebb8e9358ac065e53d3f29f272769f91d30c8ba7c5415a7fa7aee261223f8e645c1c8e9614c5498ac24858a7c75df01669bc8596245e5e22f2f1162dcff139c83fc4e4e27c7f4059b37)
(br 88
(k 4 7 0x4796e733344abf4e511742c834ddf2f5)
(k 7 14 0xf518a7ac2c728779ccaf9087d898f5395d31d242748e972a7c167297ab0c226748399768abbd467d0a344a0e28e2aaf8e8f53953e12a9a88f49e2acd2b64251342e7e5984b8abd586810a92ed318980e99ab0c5dd0626f5226fd24e668cd44d770944862c2484c9d82334e93960e10637b34e922620c6f23d9ac309fa9e6f8992974ade2a8d1fa8a8af72880a6f2f2424dd46b730deaf9))))
(br 142
(k 7 11 0x46c68bf42369cc4ccd528f544c7a9cae95b9fc334e53d5622c44ce021fe12cd5287a9ca4b1cc3d4fa52ac4425ca7a8e7215bbbc628fa11b45ab4c56b99a122c11eb21237132127a9cae95b8b742ccd61880a731b12b9fa3713212525fa48b354a6f05d4e6361ccd708580bd4e5908f539472c2c3993952bf5623d465a3683b95d24d4849faa50a584b159a9f)
(br 126
(k 6 8 0x12b3e4b10669be4f0b26a13f315894113f3566c6c1f4a54c5f20c53d56e7f27e315f26fa084592f53a966b13)
(k 7 12 0x44c568ad5293f0908593e9923495a9612cd099c5d2714a37c4df23e410ead4c843ab5621cd1a49ebb4124f4d1f22350e528e94fcd612e514d7c88da42f98b846df26f1294e54a7f899172dc9f30ca0a2ec5858c323446a9489a42f91f2529fc90959528ad1754d58bbca68cd9aa3690a7e12f5))))))))))
(br 87
(br 119
(br 145
(k 7 12 0x2f46a97a9b2ac7aa2c5bc544a99b010a12f4c52d4e64049917ab52d8b522299658b555c9c3151a4052133542405074187d0956a97a66c04b619b0141d1611a25daa79080a0ec16a9010fb075ea546096e83ac483b353612d7cc1c5044bb54f25059b0116e21e4e08b4c95caca7cb70f9a79ea286b287b3c55973316e5399a16e93d54304bd9ed3ccd3e98a24e4a99b015a8fd12a66c05431b)
(br 140
(k 7 10 0x1ab330b58f88b16c6aa56662ecab93d9c24f1d26693bd6120ab93b048fa4e99a5dfab12664b9098da3e29515196b5196830a55d996972ae4f3d060b94f512e60a2b354696249d0b41dab21072c447ad04bb2f441a825ab56ae283578d8abd0460d1e4f13)
(br 150
(br 85
(k 6 8 0x21295484316122d5099f9594868f0b1155ac7c9f8b522eaf132028884e94acb3048eb161218a60c250144d6b27)
(k 7 10 0x19b070cd83866c1d16d5226405096690944c17612cd41a9428d133e86294ac184adc418aca4266c2e8e1271b32c5b1015ea0e4e33490a4c9f2163367683839010f9aec85130e68aa16454b62f4609f28a8bd9fc2d06a35bad43d48fd6535445964d51d6688b202cd2ec4a99a49d0ecb52883b2c83a2c66ad5aa47c8fa233d1ca7a96b2144d6e97))
(br 85
(k 6 9 0x4745ca4a72c842e4a190cac106f58ac7c908f54a46ac86af130774a9965e98a284950792562acb142c14c8953d45cb949ea3ac58491518b0912a51c056b27)
(k 7 11 0x10b2729391313ea38a92766c6ccb2268da2c8485e99b1b8aa275f21689a1211b59c0465c54f99390142451a43155b96c2de1680a1242d338a92122b338393b32e4e830a132cba11250c2440bd59a6a850c2440bd56242d3e20289a16cd498f532d6e97)))))
(br 147
(br 125
(br 94
(br 140
(k 6 10 0x8d282282fda6a54b11234894a72cf4a08a5a6ba428d15304b320e8aa4e82454469554a9bc93a689d2543ba3647210937283958244a0523294ee1bc5054d2da4d672f)
(br 138
(k 7 12 0x92b147c9c478a02535f2a085b236931232da0c8098219d8a1a4a7be4e32b05b4985b37aceb20e2ab11aa09f29314d338b68318a7c9cece952021bd66173615543e48d4a88d62d247c91a9aa8301b389aa3439967410e6f99ea8c6188d38859a548910649946b9a08a32569f99c7180b340f2952248d378954ace6156234df671473f4194312a3e9727928a6b92a51cfd2721)
(k 6 9 0x4945052a5059a97d242b24b24c6f928259dc599466f20c9390c1ca4897bc4e99aa4a394931559fcd6430b25e9293f9e89f93f66cb5250e99fcd61701)))
(br 124
(k 7 10 0x2c42852a58b9422aa12ea94929019a838acc959e90152ab41494f54a958a896a7a95728b12ac9fa4ca57ab044052525a80a4a955a858c94ac95996959929159ea55cac32b24267a4f414359a6a7a956193d27b2b4554ac5)
(br 89
(k 6 9 0x950fd4a84aa02b5314a4a4a23d2acd9aa04505355692f7e8e51414abf5823944abf586991194065e10e913c58a424e9284f14059a232299012d9dc7f1bd86a5)
(br 114
(k 6 10 0x2544ab14c112a7484aa5d150814ab0652225159ab0c8aa7e455861fa9560a6474846522e96182362a8ca548aa32e960a94529821765cc860e4fca50953baee12b1)
(k 7 11 0xc31159aa3460a643f5863f582b114d7e820cac9ce2a8cd35824d54d42d8a1e33522b4d2030b66a941829930e2a2ecc17a8454e9a6a342ac8d1466f9fa659b210ab2c4a55d8e912e8a94afd619352958a27f152c480a94505fa11ae911b498acd59aa9)))))
(br 85
(br 149
(k 7 11 0x45484a2b3d0f945462c4462c265b592322b2952061288ac4446ab2120288a2a5e8834ab343e61231622444954863333132356425899a484b172901314b9242895e8629115ea24336122049aa356a9706299b09446aaa526a88c552a12abd2821e3253cb15f25b)
(br 59
(k 6 10 0x49511404cd247131fa80cfc3c59a6ac8448e1221323898a0a1323226c18cb944066622690a264a23c9511388a028961af4a4a029e8bd9292578a46354f52f4c548682f9)
(k 7 10 0x1111fa88af4448896b982426472124a7a888af52a4953d62be42d4cd8a88ac855218b4130d110ce4189537c057a445130c37e89588c65ca3d491cf44a8b51fb41629eb131125092b017cd9c89a1212a66aa4f924a5aaf60244c4b5424b63e62d2555142aac06173f)))
(br 120
(k 7 12 0x3148aa0e47451c5602bd0a55985051d59c057a7cad4548a5599f325135619232957a334990a4c0682bd30d6612a61d2445626c5495f31b18a23ab3669153f4b361866bf45ac043a63a3a586a529e5a88361c557a4945aa2aa112d4553d4aaf4445154f52a30c9389b15f32b17a15549af68212acd4c83a506bd12e37acd6a0bd3e626c516620d7ae91670161c2c45532133153f552cb)
(br 140
(k 7 10 0x2365db546191b2ecde4051b5aaf43d5622ed7a2cd0912a2cd2ebb12e91b2dab212ce8a8a12596614e48d2a8d1aa52a5d76484e9182c312e91b542867a1ddd2a565b943f57a6a94d528bd30e2258a425051d061a95063952f1174860b54a3c44afd06272b)
(br 145
(k 7 12 0x1014f4732cc33466af466ace025b17a7c880a9ed5334b559c6c16ead7c82b495a4aab0912b4172880ab46692a254c6d559949404b90fab3a547c8d52f642a7088a547e9eb13404fa31495848bd539dd1a394899824f5132ebe427a63255f2729669910190a26b71f21ddcab150aec2542c4d54a98c6a9de422d48316a631ddcacb)
(br 150
(k 7 14 0x3542965672895addf27d10b4acbb7cc246094a8a895c555242d2b598aca55012573d7cb0c5d99614acb2cc42cbba4a7af98480d53f483976b289a569280c2cbb2563a5cacb61a5c2028d4b825d830958885a54e905b42e7e14acd3a657015e8899630b41dca42416d1d5ec041d266af4a580cac5e94b1b0de4bc2d6606096295284b3858b195d242f49558c945ec05f2b5)
(k 7 9 0x9fc2c7a8c184a032b13f49507748518952d90b41cfe02bd2564b8970e64ad3f41b061683b94405250ad284c7138d85b97b254fe160b71348656f91464245ec04b6334354b7099590905b4092637c063624c971be16b3)))))))
(br 131
(br 159
(br 125
(k 7 11 0xf914aac897334df050f9628a982ca415af13a57a1325891abb176bd728c3176bd2842a57ab9828515d2bd1730566c844f9860955e8c390d3529a186f1415ea345e8e9a6a0a416829f30d8a09561d64cd4a45e8bd66c861715058b34a09f2bd4d86199552204a524c409ca3c5f25e9bd8b25)
(br 75
(k 6 9 0x424b516a37b54b70d51730590a3a19aa94743365a335e22e60b21b5a2c4f902788814d9050ba409ca3f1729f468e55baec828908cd96a3a8b5a8f93c42e943053a58622a2860a74b0e830b)
(k 7 11 0x22c5b8b74960a5045bc95e2bb0c59ca2a6688ece485c544e51517acd4da172d5a84948adad8a8b22a24a90af59a9b0e9619726285cc859b0b8285664292a5248525b5a2de26f0bd5b88285ebc505b5aa51648515139454cd5acb4405412d6760e315486d699c144857af14d9150bd3360214ac130ccd50cb4a0ac2809d230eab051d24852d5e8b130cbd66bc61683)))
(br 144
(br 153
(k 6 9 0x5e92b0515a5a8185155aa6c8a952fb5eb5c88a462aaa12ec27c4fa0d52cb25e9b828b115212d36468debd7db34494975a8b708d7daedca48d2d25b196a89b2352316246bed9b09)
(br 171
(k 6 10 0x11f12d45d1c155a2cb61614585ad4c38fa0caca8232c6192d4159a5d94165a7e3e3c5194145a8d5216cd61a132da3a5c13f455a919a08d53361323)
(k 7 11 0x14708b27263a1a5c505054468697bec11b455e9aaa085ed15f639446b561323051d168d61866bc64a09397a8e8b5a8668b5414f14da322d4c309f82b36172f378186a0a7d761aa66a1c9f45d0c82874b0e5a2329ea2e83474b8618cd438c3394bd334ee334b12f516565114fd0df763)))
(br 114
(br 153
(k 7 9 0x12d065ade2b0520a22b3b5e9ab1925a32d1119715828bd505090cb4f9ab3b8ca0c314b117a5cc1536464c52a51622c52ce482aa596414a2c650920a84a8577231f25d85091abb4c96241525464acc557a4654afb)
(k 6 10 0x10514a08b40ad4835ec644b81bd471916a4b8df05b1c7450676a1a3e9784b8deabcee3217b3b7dc5412f5791c24459135092e7d8a10c2b5116296728a9bc4756a973eec65048b2724bad6af2d))
(k 7 12 0x4c986b52b448cfb5da94618bb0df053c5233ed4acd1054662a22d0b2ee5ad520a2468b42cbb232b1bee5a4ec831bca1bee2a495154148286b9c4df19233231432a60a8aa32fb99af427a62ca51f48e0a0fac55164a84884c8c4060a929395a88292f5ace45ebc4de4ed1f4b9f76316a548c385d5e5a3552527a918b792c1441450cf646494a5222bd7db1666f9))))
(br 107
(br 159
(br 125
(k 7 11 0x8b66af429445af59afd071404cd5e89f08b66af63612f4c8369129b5eb364305038ac5ea7e84fc157227c92be58a13258c859b0911a0e2f962854d048d668c12a4f952851cd50510638946142419743e6c22049348e927182b153e071a488d1c602a08c13f42eb145aa0271aca547e8ba25a91d24e3050e21c602a0b3427eb29ac857b15)
(br 130
(k 7 11 0x4d44253efd2dc4f87145a34234b63c48d505561372346c459572b4f92b2469b05b95a2c2044ebc64a2567184aadf2c512e559234ec91c6c25d1655cad3e29566cd038a2e565063616a9b9191b48d41046c56568da2d2511545923203154dad4b614189a4a5b0b5496469b22d064552144c809d2404e2b519a95a2691c9556bd)
(k 7 10 0x95c245b9155ec0484a2a48626ab08d2f4b76085e94ab580866c74f92c6122c4a922cab156bd89cb417a6293655be62a22a79115236b52ad7a95156cd8089b18aab0994d956cd84c8c4a87d9e855c96264f4b946c7cc4dfa33602f1)))
(br 124
(k 6 8 0x8aa9485a3e971eb2306f4a9eafb25a8a899a542569f2555897cb521455f620292cbc379571f22a9e8485070b80d5e0abd23e4be2a217053c44560a8b426ae13655c8c0de278ce958abee66c5)
(br 144
(k 7 9 0x4753eb504b9753e4a891a7cb34ec14264b17a8b15ab0491854c8d325888aaacb12223d4b94960a9f8f880ad4f122a59c15231234cbee5ecd1234555615b4552397c056a0b5abc8c1e4832aeaf15829f6bd)
(br 149
(k 6 10 0x4596b154244b5053992d415169711a25abd828b184c8c424a6cb42e84fc14e31545aac1d26698a1fa9531682ab88a32304cd12a19a8d5cc45f73308a89560915304a545d3df71b)
(br 154
(k 7 12 0x44d2f52b1445489c465a919f6cd0f12d54ab316a234919f6ad8a8fb7e87e91b1510b8aa47572af1b829092228dbed0511b829f6a520b230fb1c52a42c559f76346c71828ab3ed47156292312585cbc4469a919418ac7d9a9f1164056a7d8fb7e89ea3280ad497d8e2a48cab22afb999230de91c1448e0ab53ee36bd)
(k 6 9 0x66c14990fd8da944748d8b597a272d8085994f91c6e0a4641bd670510514b2f8dbedfa3ed0b1054fc7e2abd))))))
(br 143
(br 91
(br 124
(k 6 10 0x14aa12d44493f4f54f508611c4a162c143c62a5894658d2d4ac2ed4262a4b3f0cb5098a92cce0b1d20a8aa7a18e3646cbb2ad0b9fc4c8991591858c2e5a4acbb4849fc6e0af5)
(k 7 10 0x1152c4e91153989720d864cd970505dcfd15176659729782c847e9ea23495b2c8a92e20c9795a7ec382aa491925559137e8832ae16267232562247120c37ae53f151365da4626d0b41878c742ed33448895cd05573f82af41073f4b519859198891504da5c839fa2ae911d65a84456663eae60ae5))
(br 75
(br 97
(k 7 12 0x4443a5cb0b095292f93940e2f9ab85b9fbd6172d0fd4d50b9fbec2cec62241752a44aec9ac2c0e3354fb2c39caeae0634aaec2a5124aaac4a9524fb2e661ca549214a9747ea169a94a9f14242d2a389be7f05256396162ed0b7a92112ae51159aa7cb3b1a6719)
(k 7 12 0x216355363551b3f1764159627f056a9f425582659197ea222a49f1bc509f25c85318d2abb13ecd10e3781855238a0c3891a534fb2e0b3319a142630fd50a7c444f1389fab35d874aa415a54d04f18a83894e0a9f65a648988d2768133425556cb828b13e49fb944cacc9f85ad44f89f7a87c9bc5995d82444a52cc43aa59afb))
(br 67
(br 124
(k 6 10 0x61c2ccb1135d9153144fbf597232168d90b6193314262c559623c46a243f51247b14955dc144a95a658a562bc425b63618fd31462a2af599aac2661e5338ad9d8afb)
(k 7 12 0x1191564458705156235f7151767daaf232322ae0a7d88309528430a225361aac62bee2a45465d5e469f05c8fb4aaec4fb360a2acfb4643ed9a3ec8d5daa420acd559f69f8a91960c842ee0a4164613e61d8df6b31154ccc38c888a26bb13ecb9184ce468ab2c48d2a4489937aee0a454a53148ad8df6e5))
(br 59
(k 7 13 0x1e20ab2ecba6a9bc99176c30c50b6c3548955d99afb82cfc304a57a872c75fa30523246ab3ee221bd351863a57666a242e92aa4a95231fa3163a7abe60b3312d3c6160bb5e8c56a9bc66a652582885c642ecde2948955c16c620ab33e6374705da7c41b34ab828b9177233e8f11372319aab4c80e34d1e513051f2a105d1ce0a85a0c3f5110a944c169a13e1492eaa513059f8f5414255eb2d7caad8757)
(k 7 12 0x5ca7c8312a4d87d1427aa644a972415ea9f5d8b127d97230a11fa4552366a55320952e6470512a2e53f153e56aab2161f32d5a8c12ce3217af97889fa6e464fc9faa49faf5560f92ce0a6f2d41eaf93796a8d16a39646609252d5f2b1246418598d59f9257cc14debd21616c5dbe4b31f2599be0a3e4b37891124afd91a640db059faaccf47)))))
(k 0 0 0x0))))))
(br 119
(br 93
(br 100
(br 102
(k 6 7 0x1be833f0b596a5c508b32d877af8a5284de45c5067f130f6254a1a0c9d2f0912d509172d92745cde2832745d2f01)
(k 7 10 0x4851172a6c25b177c9254b60246d2788a948da5a628bd315f20895283da9c973ec45cb1327a2c4fa1c44852e7d12e959682952b3d0958ca345088d98931af93b51e32465311333da09f5ca2ac1bd4a55cf51362c249e94f4f65a13d93c5d1b808a78e7170d3270ab25e2e5353d93a541dca6a5e4eb1848949294d6128d16224b09afa833d0a1468c10ba6094297a0cb626f5))
(br 140
(k 7 12 0x22e97c748ea048ea12255eb3544426689c75424cd6a146fd1cb0909799c74f50f5abc4d1ab70f58f8e5234fd898a3a35114764eab12e2dc5ba3493aac93a5dfa14d3ec2455bf44baddeab10b54d81cb11468b6379f49b89af4588b727cb15a89f29d1a266a3a2ea31338e9fb2f44c1e54e51c9cde44cb194f2755884cec5891d9ecccb29624f63aa6c9d2ea5)
(br 150
(k 7 11 0x10918a72c74f551a26b713380a128991724e80b351337a943e62e839015e82ea8483c054a137211f28488d204898ea8c3d6823d63b135bad47a9634ed9a16b0915a5aa3e9b3d42ae535691d5ac4d6e424a6ccd3b47c8e8de5ac9d1712a5087b475eb1352a5c1ea9e9fc529eaaca43638b89515a6292aa515a5e9ea52cf64e11156a5c4d51a8ebd418b092291d7aa9626ab)
(k 7 12 0x5bc543f8de4b96211a3ecfd6ef50b749c90c5c3796f137abe45c84cccd277a91b10223d12bd66c048ba0e4b84096cb31fc9f0f9224b38b8f919a892ce4e6f226938892859a974c840a5d6222a8ea7b331121f52f215bc2458d217aa1222af58f892a2aad22a950b123481848c588ae49aa8ef5939153f4b9242424c193bd626ab))))
(br 81
(br 140
(k 7 10 0x13d2667d47425e66fd1ca11a8eb9446dcaa55b849e3b0941c2149784a4ea55ab444ba4e4688a929445ca8d5b824e7da087da6bd56212d85a3699add4a1f4fd4c51314e8da66f514155c9daac107ecce628e91b89847aae4ebd)
(br 150
(k 7 13 0x202cd5e866c054a3353eb510b6aa5c47c84a3b3327f134d87aa3459a2b1d3e43d5f2b58d8e5314849ea2f4d14d95789ad45a9ea9785adc7a8f94763e0425a3494748ab154a7ad8c878593f898285f26ab04bd1a31d22284b142d4d16097a2948762c4e4eab)
(k 7 11 0x93b349919abd2369f22623b334d86f8da9c2367d8a868a6e3a849eab71177a9178484bbd42f56f158984551d5cc2d139f8355838b0bd2e62a3f6124c8b98e85cc450962d8e4eab1ca668b93351d6a884a3ae5182f55b8f51eaf91274ce3a8582f56f1d8dc044292e938a566c256a42d091725ea22304c584c9d5737)))
(br 141
(br 91
(k 6 11 0x894544dc8c62a84474f92f536b51ca898c5849132c442cf5eac9182315f23e59211d3d6de202bd344c5a7c8c7a89ba963a84ad47a8c184b267a0c184ad491982e53d64273)
(br 83
(k 7 9 0x8b16245c8c26e46bd07322c7e963235c891b5491a9582a11aa5e9131cd4a2f47f14a7c9ccde3d46a97a52c0646b507b3f854a72f545abe12327101939fc49cf58092707b9ed3d5f849ccde44452c045353d80bd646c9)
(k 6 9 0x8b045a1daac126e2c4d522d0ecd0fe14a7f8b88ea7ad52f4ce17a529fe4e080cdd3e6766ad44899a3d480b362e14a84cdc8493d7ac5c1eb01979099ec9cfe1ea22d9b0144493845ab48e66c250ec9)))
(br 147
(br 85
(k 7 13 0x529aa3455b49212c502c74156a4462a943e582f58a8c9304659823457a9123a8ba9487808629937b18a6496c21d92a6a3a2d4ad10ec5a0d8e133d0c9728c17ac845e98b13242193090b160992f51fa88a12b92b8a71eb1734509a4872a12b98e8b5159a1c24d1212425eac91ca50e12b92d856c543d6828ec04464d172a3b1106b609921a45a95b412431d65c26c697)
(k 7 12 0x6aa85825a992730909cc9764cac1aa4bc65821ca277097aa5c7aa1273649ec5a9922c45899a6ad8c425926696d2eb315a4556a294b5398212992962ab547846666849ec3c9ca117345098ccf491d654ab92466a83dc8c68a2f2d52992ad19a202cd6a9921ea84c8434612cd49ad52ecb))
(br 153
(br 75
(k 7 14 0x8cb54b15c8f5649ec1ea8e9fb1958919425929b13b84909475153f4d64748cbf5154dadc8a8c98484554b313d45690f09474202a55b845e3280a9480b5572475095696a6f9e8405aab9474324995ac243e55a2d5322e5aaf590852bd5070a0a1dea2d63b013f45bd6791a5b1516e08752cb4c95696b09ac884a6480b5484a02a51013d5159184d8f3236aae43560284ad59acb)
(k 6 8 0x6a94323041b54b18cb046a9625291d3d646b51197a88384b2452962648b122eb5478a10f258c653e10a8a99b230fd5c99a84a8484b250ecb))
(k 7 12 0x8ea12294d519b1d8393785ad484b2442d15529721de121de26ab1ea5889b42daa40509648d11418aae45aa8268c744dc24a08e54259268c4d564750905b5a9ca7a872b4472d0572172e53d48ead43961709202d14dc84859fa4ac7aa3b0b26e12b144d6e97))))))
(br 107
(br 141
(br 125
(br 79
(k 7 10 0x5248297b212c678953351725a8735e88b28d8b1708298a4166a73ad889296df2f082bf5724158a11152b162e222c53f505689054547ea0a3f62a735ed3c4158a22b354156a26a50915469355660ac513582ae48a9352960abd458549fab922a46b15473f)
(k 7 14 0x324b119258aa458b444550522e9e3f5054853597866a0a8f0b58a99e7ebd0fd294b160882cbd9220b2f5ea9c19ac9978c99f8c1294495152064e9ab24b122a404b16691560a346494ac58b8890c9478c53fa95521fac12c43b8fe9f882cfcf6a568a8c539a225ea75e92f21d5229c8a9a22d4b15ea3ce645cb512b4fd174aa9490aa4fec3))
(br 145
(k 7 10 0x99234d658826602bd2a67eb703baf5054853597858b44a92f45497a7f9fa6c2f4c9119a4a6b059785ba6c82a027b9f880a429e94f82b244a96a888b553e0abd3facc5491a8894f8282d66b0562884d449acbd1710590a6b5722e405112a30568d3ce69f)
(br 155
(br 79
(k 7 11 0xbd3145296e5e9665c8bd294730735ea14cd3c851a2428c62a2da2a546c1488852cac8ecfc23573357e85ca249a88d22ca368a9468946b382bc410b055998a334b1398c50858298a5ca9516a10d6475054d5164d4789359ec148c87f9aa8d663a4496b28ec04428bd9c9e2334f113646a151617c6b51c154ab5)
(br 89
(k 7 11 0x33452bf4295faf113d4057a1464595c88a6a872126f66b244952d476024749919ac984ad4a4a7e25e6713c5a97c53972459bc1bd7a64911619fc1867f1f8a35bcfd0a21c6f668a09631f4fc459bc529922949d619fde305)
(k 7 10 0x45ca90a920abd20ad13fadc414fe4bc4256a325eb1739a9c17a893393520a892027ea0a7f9fa6c2d505689013f55217c5a9924458a7f8ba8c60992528669fa829bd7a30460b242350e21cfea5519051053f65eb93048290520b2f9ab243faf54e20a50ae43c67e4e582b52a4429e29f8fe3c48537a95868b)))
(br 55
(k 7 11 0x2dc4e5154599aa521219ab38084fcd45bc5c93a2ebd8a851d2f49d7b0196ad47e9ea3451a27d6a345475287ecbd7b1919a29c9b4a8c3459175e8f5334a799b0913d9386699e5f0159b2466a422de2e26a9f1865bb444f4cda7acdfaf10c92e4c32de4214f45ae53e2e4c32dc2369e16e61d3cfea5688a523e292fda7c557a13d3fc7c132679aa932f1fa22a788f542da44292b3d0a57e8ceb9a4d3d6705)
(br 45
(k 7 11 0x4144d8c90ef0559c7c29e9fb0ca52dd6a166294a19fade0a27f0940492c84a7a7f05649fc3456a589055e9924156e8f0b53465ea78a520284b267e45c5a9e216b2f4fe0ad110568ac42d5524062ec95190516abd0be414fea50b52f9411ec53d2a573fb256647c415674f08fa7c5c648fd7887d16aa0af4429e2d182cfd6f73)
(k 7 11 0x5ea6c64acc9fadc264a527ec9599524149920aa568a8c105528f5415934948429e0b35978bd20aa50c52ccbec99fa2c5a9175297a27e8b0812a5471710153caeb3649fc508cd31466c05e250452d3d3f0b95254a59a7ed18285c8a5454a0cfe028126a7b1358a92f45d35529019fa2c344a54fe0a27ea5809fd6a9f))))))
(br 147
(br 81
(k 7 10 0x16b154067ea918a64be42dc9e0a55ac067ed11622d54a5b85a8b67b64acc4793f115a0c5d2a18a5aa3c80cfd52274ad1172f90947b15f2534669fa2228d62cc48ea9484cfc23d8af968aac1019fb341567f1564915549190cd58c25a2424f54542b4a58ab048493f8ab15f225aa519b010c9448c552982f50c1648c12a460a051b150f56092562be62efb)
(br 75
(k 7 12 0x60b0c212b91094b4e2c95587d8a54465aafc54a0a22fd61cac2547eae48f90147b35562569fc5425a5d4abf586a913d568ab2c5ea3ed820fb9ec548992afd61be47d9092942052a234955cbf44a88d9a962cd20284ad556d11412c4b62125896e5685915424889fa85c7c7e8cd389bd56b3)
(br 63
(k 7 10 0x294186f115f8aa2222a9584b26563f4455f2a50959ed2a45642c930df6a70bd345d24051590856a2a5ac84e98586f1f25296e56b71d252895085c052a4053abd202669d2a55a866a95e215b211f22026f3d85b95a16952024265644501424f685b3592b3)
(k 6 9 0xb122a5ead40b164be51e18264a5a834de16b70d12f4f948484a54de3f47eb0c2b5f254884bd46091f154ab24305eab11f28c84ab048f8aaf5f6a7))))
(br 153
(br 75
(k 6 9 0x3e48ca0e8f23a304b9172ab324c38acfc889fa186fd4455219b116883d4ad8ab24c37cc7c8e8b52ad86294b511a528a54d55b150fb9abf5721728d22a88aa478bf59a9f)
(br 81
(k 7 12 0xc5548a5688b93153f1916e11d8b9a2a514a8a9169f5c88b9a2a527c8ba2a5b93ef962bc422cbe58880b454a2128eb456e29aa0c1c41c553eb520e2231f90a2e1168aab48bbd44396ec57cb24315f23e4be0cd54b2480a32b508d8893d7cb151e33488b153e22e224a568c44185921e2a0c44474c31562be63eab27e90919445a23d515304c57c88a88aa95117eae48c8f94d62a4d4f988b153efb)
(k 7 13 0x3456a60a943362a4be4245488a2aad7cb2419afb478debd29c20d520e97897c8f1f26f529075ab0c8b9f2a7888d3c09eb14d3153e52a2f5d250480c759b1747866c24315f3174567eab055c5496c44a0a6a88c66ae9f)))
(br 159
(br 81
(br 125
(k 6 9 0x315f3091627cc5c19ac94d8649094fad482b366a54c84668f96288d11aa93e54a3148d2043148d8ba54f91015059a46aa5923f5352829ab153f15)
(k 7 12 0x16252b441a28d3e4b196a842de2a25b3508acd53e5bc760225c5bc548b8d15893ecd84ad4295a219a23d5f46b456227c8e89b5893b4fb456a3f5722769f6283092142b456f051131ea62c5df244c0f6b566c86024860a2a5170972835f598a0c0552b51018b88db5a2e2a1f35b44c1fc8d315171784b245acd182866d0418a8f27e2b091925058af98b890a5464be496aa490a5a82b4626ab))
(br 69
(br 125
(k 6 8 0x17b21454414a990a2a4f45a97b212028ab362eab10945d1516a8ac158a484908204e32b8ac15722024d60b212024ae0a24d3590c557a9f)
(br 149
(k 7 9 0x11d50556fd25a29455986f9325e31509f9b96a1729f4b88d22666bf43e67a8999ac55588d04f55b15930907ea952e22b5f2be30d2e7111d5292efd5984691562ad49baf4102714bae53e2ee4f9c45299a4957a475a227d72fd0cd3c515479594fb155705)
(k 6 10 0x8aa94f124292c142e53e55c5c508414ff153c54a3f5522849aad4a920a78a9452952c94190514afd4bc4c454a96192d16b1d4953e4752e19a4b56a78a7c6299a476022f4c57caae2f6b)))
(br 79
(k 6 10 0x264839ea80ad480a0ad12e4415a2425055ccac4049520a8e8e2d14d56a4d447e0afd5c9ec8fa46ab0f5173059087d2848325482ae62afb)
(k 7 11 0x68ad48296a48e1268ac42a56a48e12c9095c248a90966d059242562b31095984aa02b54259223a46c14fb23b095c9090b14d612cd20284c748ea26fd07b5a858b343d9028ead4e22d4b9468b97ec15a2ab12b1357da572147e0a2cc74aa4839f610e56958a92b2ae26c3))))
(k 5 7 0x113135346320f99bc16424d4f98acbc20ad12cd36484f912d82b45571f)))))
(br 91
(br 147
(br 63
(br 116
(k 6 9 0x3d4e514a8a9ea0acc2e6f1d72a8484850b957665c8c14b0b14b09728a56897ab51a2658a545616f1)
(br 144
(k 6 10 0x1f2789928aa3aad12584986b516abd04f5927d344555327c91aad0d63993743a861261b94176f9918ab1431f2e556942bb32e82f5)
(br 137
(k 6 9 0x3148a9fa7aaa42956a4a4f14458a2568d31485cfd117eb440fb015a925454a5558ab295e2bd2169290b2566b2edea2f4873d5563f462bd66e91851aac92c6de2f9)
(k 7 12 0x314fd18b1718a7eb447e8bb2ad8af915a628f950b942cc5ab461218a474f942da32d1a2f152a8c50852a3ca18087a95a62c74a51eac95991d2d4a518a5296b093f5a223a5a947015e91d3f461a3a2b4b50cb40a86822627d21d93097288a8f58bc8c648ad2865a45cc50f2a129e46bb22e26ea1398c92ecadf33d))))
(br 71
(k 7 12 0x78b44e519278be45096a64880a95a25e8c97ccf47a9ca2d5a22bec93c5f2b108d3694a216d12f4de2332b41ba4729138b8c97c88a963173e4b622a17a7921df33d17a1eb417cc4d56bb1965a9ea162f554966294b50569768496b2d58a26f57c874c243a54a2c56b1d3f5a22eccb1092d97685ac48591965ba5ca97)
(br 143
(k 7 10 0x50be4de1ca3bc2c968b18ccad0673192344a0a5af955aec5e9a27c855af4505ea3c4ab62be4314bd295e229556d13b93b4dc3e636859bd66a31fa32cc35062a7a8ad14256c54b51135a913a0bd5f22d485d04ad2e4cb7291d25afd222e568915216e53d56697)
(br 55
(br 159
(k 6 10 0x89922bb0f52b435976a17c8a12e5ca1ca5a94aab2ec5c94a6b6885b30cb93d566971f25e94114b2d14ab5688a132566a3)
(k 7 10 0x5ab44d6971a2809f23e4d6bb0d128246af43bbe577130e55dba43d6828e9665048d475175e90911aa0bf4609662961283c75a2314538eebb14289c6df2a31135d97a212bb42dca1a251c2cab27839cf45e9a2a30d15191578c2c295a25eaac96913a0889a364621d137caee2e9583c4c985a8d674f))
(k 7 10 0x96956d13e4789069185296a3c58ad155c5c39cac648c951acc42cc90bd5c98aab518294d6d11a2618609d4b132612b31e2b94b85aa4cbb1ea14ad15a82948d62af462b4556a31662cc74972e5a08e55aa2e14b1d394fd68a5cbf3f)))))
(br 143
(br 93
(br 137
(k 5 7 0x7cc15a2771eb1746c475e24568245646584ab3260a25d232a5eb3f)
(k 7 12 0x234b17eb4446af4468d158b94494d2f905aa7d7a27cb18b90520b4913e829d2cb728f10ad8bcb5f2a51f2285ca3c5153c8f9394bd3454614a5696af934450b9562395d2266a127e99b1420491a4a4abd0a52c5d2294cb50b9427f2548b460b1d2323e58a3e56a314464e94bc45ca7e8e5068cb6be2249f344e54bd252582b0c415527284695a224ad92cb44b5233892192c544c9224492146d3f92c15f2f5))
(br 141
(k 7 10 0x9b1cc415ca9f9f2afa8c889fa1faf1324c33d5f23d4c31a259ae60a5b2161a31917af17e8c33d4649e3137c8b3454f91cc67142295a2599fe0a6f0f5859fa88872a944d8aca14a9518c33fcfc494d15c986b3828192a3348ff3120b1314692bd5f337)
(br 81
(k 7 10 0x20a8ab9482b44b322e6888ac4c8bbd5f2ab1ca7a87c8838bbd65b0b2d61a2a50d182ae5561ea8ad045045492ed1a2c16760d17ecdc475ca25deb4117a94a42a08ab68c143463a898977acb6173f11d2e55733)
(k 7 11 0x8988bac50544dea3d4e51eab360872d05722271d394fd14a8986b2ad722cd37056888e8b17a9fa234b9828b911d82ba5cb0b6187cc7432d3e5491d7cc54475f268bf432d865c8cb4f89ec75f2196c30e265c744fa7eb968c166697))))
(br 131
(br 93
(k 6 10 0x2c5138ba3c99a7c32512468be142a54f9134792d2125ac742f593254dcfc424fe29e72a95094fc8c4f8a523ab514280c15f24fcb509f969139fc15a24c4509371d2869da470914a4851d4dcfdca97)
(k 7 11 0xb982b2d3e97022ac91258ec14de23abd23ae5ada6c424c94164a16a314a182ce63a425250b95ea0e2b3b11d72a2a0835e9a31d8287d45c62ad444d52d196c2d4644c68a942a6265c91d1d3151062e4a70561c2c7c91d2d50972a6d2f3f))
(br 93
(k 7 11 0x2229f2c421e5af91e2296031d13d406be3952ec30509972d4654a4644ba2b3d5a896a32a31f33d62941162a0a473114b1972c248ca829192d48d3e12191a7e020da9e91b3110e90d042b69e2b6625091f2d0fe2c4e611b4f43c8df2f5047c9456de31d31447bd67f13)
(br 141
(k 7 10 0x212989ea7313d3e58a0ff0972a2a0734f890be4ff377aa84399460c19e9cd1584851b15ea23d86b50f9628c57289eb949ec561211ef925a46a8c2ccbe47ac53d7ab24618c549515988172a551cc52514f51c063af1)
(k 6 10 0x8f3a61216274a948ca7a7ca02b58e88f27e2a26e17dd2ab1ac4b5ea454f5395d2c310b8e9eb139fa5c39484b14f52f4394d1849ea8d1099fc743167ef9559294b498a267a88eb966e96cfe16a3))))))
(br 131
(br 93
(br 75
(br 79
(k 6 10 0x115445231ab2d14a3459a439fc222cd6892319b112950e1413550590ae4d10c64b4a69561a341ca4b5ab091cb1d40a223551d3954b19)
(br 159
(k 7 10 0x4865ab119a72a5a2e60a8d0634c927588729f4b94686a9c44aa35865d19a394b520acd5893b1f65ac9c4265a909091f63a9b6a8f13544b51d38ad5868125a8e88aa4efb7284ab0e2ea505ab3566355f21f466ad48aa0ac34a850a943d9f5cac9)
(k 7 11 0x4250f4349c688d5295f21316494a9b1ec93a126372d7c43c5c4da4e30da2475277c86491d58a6d1349dca23246b0e2e8f1363190e2e459aa23565acd25ac390888b351d08746987056889088730e5ad541430e5b1d7c866a1c8cb0e2e2d4631d24a8f631a9452962b91175297293a1dcb1f)))
(br 125
(k 7 11 0x1f2d52924967ebd1624fd92e51f3271a2355f24644ac9c4fd9258c95cb091921032558915354b1a492508d8ad257a4151168892bc446c562ecd17a17b277c8f94949517a9b234929c67e2562ec32121f35f9392747893af5173e4e51cb2197a9c4552d48686455118f8a514d72ae47296a62891be491b952146c266618a46b0c4558649612810f98b90511a50d362a92a967e9f)
(br 145
(k 6 11 0x9393349df2476432f14a5ea2e0798ec9d097c90516a46b56427f20a2e4cd909ca394a516a315a23162ecd968395422e56a242d5395054688d66d449e97b19212689097c88d72b16669f)
(k 7 11 0xf9394bd1430518a6691f4552d5ebc43c64a4965a2f4e58c85a8b178c94468cd5e91949471589872dafd1c45d1b11101669135492707d9fc4c4967e8bb357a41493a7f251aa5acb462c25f20e292c251372b24509e220a8d88865a848b9cb1925a4b63e4b5259d9259fa67051f258e2e45d259fbc54a9f))))
(br 75
(br 159
(br 97
(br 133
(k 6 11 0x90bc4d51421494ab55f32d4745494a44ccd50827cb32a4a641bedd211ae93c5415c85aa048d25aa53252b151922953e29429a84e90d590ae4df05)
(k 7 10 0x34482a2aa911d4145a94a951e282ae51a1d32d227051e2828e94c6d71554a2c6aa2a8e8d54551d41512454648df214756a2a6b60e9969e3210f19489564c551d0c91f92137c16f69b093a55096a9214259a26c529724aa344a9d266aa62a14154c5437c860afb))
(k 5 7 0x16a7dc9c344c948972324425926b162fb66cec8ea122056212d8ac25929b))
(k 7 10 0x47c9f0d5344f917266c5c335593e5364142a65a8cc5d96c38f86aa0ab90b9469153350554a324151902ed660a66aa596c34fccc3ed863547719a8eb443bb95963343356a61c2c7299a0df636abed6727))
(br 81
(k 6 11 0xf12d41059f92e768593b26d7a6f1f29f915405254253685b24fb19a2d58a8c852ad557858b914a84b15f69f0e5608ad22f1541484b95920b38c9f6b91f637a6d7aa7)
(br 69
(k 7 13 0xf920c112509055cc84f9379213350546506172cd2b4f9394569728d14233488c1586a916228573191ca3c5057cb15969f1626082c53e9b5ea124bc41a467da7d72a720a294cd788cd7d8a53351521242cc58aad492a2a85c145e91362a1641bc58648441b34e924a90a2ef1092b14df051419089bb363a5062a455e36b20a475153791d19a74c550541c2d3f3f)
(k 5 9 0x3e46583052f4f5aaf91824bd92e57da9c0f95293d6a92113d6abe4908b39eb9592fb32d4e7f)))))
(br 83
(br 147
(br 125
(k 6 11 0x60a542f4f2a3146bb29230c6a8d58a9f22ecc17a9cb3d186e9af9fc14a56c541f4ad7cb9452af6b257e7a35452b94bd74a3c3d5821016a9ca7acc636394305aa264a5729ce872f)
(k 7 14 0x12a588ff5f25c5c8849bc11580cbcb1399253d5475f648b51d2bd1922031d4557a6f788731d29e9fe471b12ecb1591933d1eab144d1e087a0a473d485133faac809ea92847be5099e84f5257c9be262267f109404f5649bc394f564a5c478feaba0822556394d54ba3cb18d5848a5899be321f2f53548a8956a93d7a9fe46bb))
(br 141
(k 7 11 0xe53541fd8261bd42ee121cc7f2e4f50fe39c266eb50de3d5359b8c34245d8e6254a33fbd6bec90b930e2a3a451d44f98ebc43f84551b015c8e94561211b3517664aa5eb232be4bcafa5f455c8631cc3965e670e96a874d7dca7f618c930cafaec45592619768d064cbcce15ac927aa44f52f648af98c26aa69751a4b619fdeafb)
(k 7 12 0x558c3658424f564a3c285962957a9f45ccc404f599880b0cf58a82951b354c6122343fb246488744d1a6f0d5395869726a8891e2133d485133faae82494618a598c548093989c75e23d499c751144c5291a2628d6aa3a14a8d11ad547667098c86aae44fa2a90bd4235eb090989424b3fc4e4630cf50e59ca2a90d8df6bb)))
(br 93
(br 125
(k 7 11 0x43a24a118a6a9217285498a7d2362ab917a2d4c57c87289ebe58b594085c943311218a97a8925e6a1129527ac5888b19ac7927e14d2e9552b0c98a420fa44889314b1a492a2c4e34f96898d3e364d4a518a50cf4950c57c84cc866a52b0e7ef5)
(br 145
(k 7 9 0x42427a8d33bd423622808c52028d7ab345a99a2d41f59a8d5c8669ea84ad466a12174991c5ea8d4a909242cd0ba3893233bd542730b9425ca22284a358a13335464ab18a808c57ca35ea294892553520288a342b71146b159a87)
(k 7 11 0xb34d46f0a125586972020f521e6a8d0de2eb16123945c8974ab346193d5c99ac588aac508de2549eb14cd0a125586f90e24a98b093d5563d5311eb1f4bcb498a4a30d8a2e466c96222f41762a92a3aa524a46b3602f114a8e9ea0235723eb552e1aa9752cce124c62319)))
(br 141
(k 6 10 0x815aae4f533429ef166c2c3366e7db1442cc57896aa30bd315225290e7f0f14585ecd4669d2a53145994ab526a294e645a866e44411b5b9fcd47f10288a6a529cdf6c3)
(br 153
(k 6 9 0x16a404c5788a58ca2c5c888ae462bd48898acd2f854b347c8cd889113e516c54387ca053517a7299a62c442d4d55c92a9761aac30d4227a58a96323d4cd11a871234451a8cae42965a8cb0d2ecb)
(k 7 11 0x11566972ab045572315eaa37d858daa2c46296a8aba51642445617410bd90a2afb51ae44c62a17251d3e125652380b35561153d52a3d59a16a729eb4123af174c2c7aa2a2567a1ea811ca13deb35908d50b92a5eb35295d2fb02e66a52bc44d5d33785a2d873f)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [121] [115, 127] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
